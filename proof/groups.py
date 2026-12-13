"""Verify the secondary estimate for the compression gap at all scales."""

from flint import fmpq as R
from functools import lru_cache
from itertools import accumulate
from bisect import bisect_right
from math import comb
from pathlib import Path
import json

DATA = Path(__file__).resolve().parent.parent / "data"


def certify(file=DATA / "groups.json"):
    data = json.loads(Path(file).read_text())
    k, L, J = [R(data[t]) for t in ("k", "ell", "J")]
    assert min(k, L, J) > 0
    den = data["den"]
    assert type(den) is int and den > 0
    # Positive step functions specified by their downward jumps.
    X, P, H = zip(*data["steps"])
    assert all(type(z) is int for row in data["steps"] for z in row)
    assert min(P) >= 0 and min(H) >= 0 and min(X) > 0
    assert all(i < j for i, j in zip(X, X[1:]))
    x = [R(i, den) for i in X]
    mass = sum(i * t for i, t in zip(P, x))
    p = [i / mass for i in P]
    h = [R(i, den) for i in H]
    assert sum(i * t for i, t in zip(p, x)) == 1

    def cube(v):
        a = list(accumulate(reversed(v)))[::-1]
        return sum((t - s) * w**3 for t, s, w in zip(x, [0] + x, a))

    # F(z^3) = sum p_i h_j min(x_i, x_j z^3).
    A = cube(p)
    B = cube(h)
    head = [0] + list(accumulate(a * b for a, b in zip(p, x)))
    tail = list(accumulate(reversed(p)))[::-1] + [0]

    @lru_cache(None)
    def overlap(z):
        total = 0
        for t, a in zip(x, h):
            v = t * z**3
            i = bisect_right(x, v)
            total += a * (head[i] + v * tail[i])
        return total

    count = depth = 0
    c6 = 3 * L - A - k
    assert 4 * c6 > 2 * L  # nondecreasing beyond z=2

    def verify(s, t, level):
        nonlocal count, depth
        # Use the chord for the concave function of z^3.
        m = (overlap(t) - overlap(s)) / (t**3 - s**3)
        c0 = k - 2 * B - 3 * J + 6 * (overlap(s) - m * s**3)
        # All coefficients of (1+u)^6 g((s+tu)/(1+u)) must be positive.
        coef = [0] * 7
        for j, a in [(0, c0), (3, 6 * m), (4, -3 * L), (6, c6)]:
            for i in range(j + 1):
                w = a * comb(j, i) * s ** (j - i) * t**i
                for l in range(7 - j):
                    coef[i + l] += w * comb(6 - j, l)
        if min(coef) > 0:
            count += 1
            depth = max(depth, level)
            return
        assert min(coef[0], coef[6]) > 0 and level < 40, (s, t)
        u = (s + t) / 2
        verify(s, u, level + 1)
        verify(u, t, level + 1)

    verify(R(0), R(2), 0)
    print(
        f"Groups: {len(X)} breakpoints, {count} panels, depth {depth}, "
        f"tail z >= 2, k = {k}, J = {J}."
    )
    return k, J


if __name__ == "__main__":
    certify()
