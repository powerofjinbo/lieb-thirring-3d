"""A Fourier minorant for the line Nash inequality.

Arithmetic is rational except for rigorous Arb enclosures.  No optimization
or sampling is needed to verify this certificate.
"""

from flint import arb, fmpq, ctx, arb_mat
from math import factorial, isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"


def certify(file=DATA / "nash.json"):
    d = json.loads(Path(file).read_text())
    ctx.prec = 150
    span = d["span"]
    scale = d["scale"]
    assert type(scale) is int and scale > 0 and type(span) is int and span > 0
    R = fmpq
    kappa = R(int(d["kappa"].replace(".", "")), 10 ** len(d["kappa"].split(".")[1]))
    assert 3 < kappa < 4
    assert all(type(z) is int for row in d["atoms"] for z in row)
    points = [(R(t, scale), R(w, scale)) for t, w in d["atoms"]]
    assert len(points) > 0 and all(0 < t <= span and w > 0 for t, w in points)
    total = sum(w for t, w in points)
    limit = 1 + isqrt(2 * span + 6)
    assert limit**2 - 2 * R(1, limit) - total > kappa

    # x = (2i+1)h + h u, |u| <= 1.  Expand through u^(order-1).
    order = 12
    h = R(1, 2 * span)
    rem = (2 * span + total) * (h * span) ** order / factorial(order)
    assert rem < R(1, 10**9)
    N = span * limit
    # For each j, weight cos(t x) by (t h)^j/j! and phase shift j*pi/2.
    factors = arb_mat(
        [
            [
                w * (-1) ** ((j + 1) // 2) * (t * h) ** j / factorial(j)
                for j in range(order)
            ]
            for t, w in points
        ]
    )
    tvec = [arb(t * h) for t, w in points]
    leaves = 0
    depth = 0
    smallest = arb(limit**2)

    def panel(a, k, l):
        nonlocal depth, leaves, smallest
        # Dyadic subdivision of [-1,1].  Horner evaluation over the whole
        # interval, with an explicit tail estimate independent of k and l.
        u = arb(R(l, 2**k), R(1, 2**k))
        v = a[-1]
        for c in reversed(a[:-1]):
            v = c + u * v
        v -= arb(rem)
        if v > kappa:
            leaves += 1
            depth = max(depth, k)
            smallest = smallest.min(v.lower())
            return
        assert k < 30, ("insufficient margin", k, l, v)
        panel(a, k + 1, l * 2 - 1)
        panel(a, k + 1, l * 2 + 1)

    for start in range(0, N, 32):
        batch = range(start, min(start + 32, N))
        trig = [[(t * (2 * i + 1)).sin_cos() for t in tvec] for i in batch]
        sine = arb_mat([[v[0] for v in row] for row in trig]) * factors
        cosine = arb_mat([[v[1] for v in row] for row in trig]) * factors
        for row, i in enumerate(batch):
            c = arb((2 * i + 1) * h)
            sn, cs = (span * c).sin_cos()
            cycle = (sn, cs, -sn, -cs)
            prev = arb(0)
            a = []
            for j in range(order):
                # Coefficients of 2 sin(T x)/x by multiplying by x.
                prev = (
                    2 * cycle[j % 4] * arb((span * h) ** j / factorial(j))
                    - arb(h) * prev
                ) / c
                a.append(prev - (sine if j % 2 else cosine)[row, j])
            a[0] += c * c
            a[1] += 2 * c * arb(h)
            a[2] += arb(h * h)
            panel(a, 0, 0)
    assert smallest > kappa
    print(f"Nash: span {span}, {len(points)} atoms in the cosine sum, cutoff {limit}.")
    print(f"Taylor order {order}, {N} panels, {leaves} leaves, maximum depth {depth}.")
    print(f"Certified kappa = {kappa}.")
    return kappa


if __name__ == "__main__":
    assert __debug__
    certify()
