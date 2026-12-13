"""Enclose the tilted shift integral with three power-law pieces.

All piece boundaries and exponents are rational. Integrate a polynomial
upper bound on each panel with rigorous Arb ball arithmetic.
"""

from flint import arb, fmpq as R, ctx
from collections import defaultdict


def times(A, B):
    z = defaultdict(int)
    for i, a in A.items():
        for j, b in B.items():
            z[i + j] += a * b
    return dict(z)


def integral(poly, lo, hi, N):
    # Every branch has the same weight u^34.  Show that X is decreasing
    # with a termwise upper bound on X'(u)/u^(m-1), m the least positive
    # exponent.  This check also applies at zero by continuity.
    m = min(i for i in poly if i > 0)
    derivative = {i - m: i * b for i, b in poly.items() if i}
    powers = [times(poly, poly)]
    for _ in range(3):
        powers.append(times(powers[-1], poly))

    def value(u):
        return sum(a * u**j for j, a in poly.items())

    def prim(u):
        return [
            sum((a / (35 + j)) * u ** (35 + j) for j, a in g.items()) for g in powers
        ]

    u = lo
    prev = prim(u)
    total = arb(0)
    for i in range(1, N + 1):
        v = hi - (hi - lo) * R((N - i) ** 2, N * N)
        upper = arb(0)
        for j, a in derivative.items():
            assert a > 0 or a < 0
            upper += a * (v if a > 0 else u) ** j
        assert upper < 0, (u, v, upper)
        end = prim(v)
        c = value((u + v) / 2).sqrt()
        assert c > 0
        coeff = (5 * c, 15 / c, -5 / c**3, 1 / c**5)
        total += sum(a * (t - s) for a, s, t in zip(coeff, prev, end)) / 16
        prev = end
        u = v
    assert total > 0
    return total


def certify():
    ctx.prec = 195
    d = R(7, 84)
    p = R(8, 84)
    H = R(179, 200)
    w = R(9, 8)
    zeta = R(91, 100)
    dy, dz = d / 6, R(17, 144) + d / 9
    ky = dy**2 + p**2 / 4
    kz = dz**2 + p**2 / 4 + 8 * (dz - d / 8) ** 2
    # Intermediate region of the power tail and then its constant part.
    assert kz >= dz**2 + 8 * (dz - 3 * dy / 4 - R(1, 32)) ** 2
    assert H * w**2 * arb(zeta) ** (-2 * (12 * dy + R(3, 2))) < 4 * H - 2
    assert ky >= dy**2 / (1 - zeta)
    assert kz > arb(dz**2) / (1 - R(8, 9) * arb(zeta) ** R(1, 4))

    # On each interval H(x)=a u^(-m), w(x)=b u^(-m+7), x=u^84.
    edges = [arb(t) ** R(1, 84) for t in (R(3, 500), R(97, 250), R(1))]
    h = arb(H)
    w0 = arb(w)
    data = []
    for m, hi in zip((-8, 8, 7), reversed(edges)):
        n = m - 7
        a = h * hi**m
        b = w0 * hi**n
        lo = edges[1 - len(data)] if len(data) < 2 else arb(0)
        assert 0 <= lo < hi and a > 0 and b > 0
        data.append((lo, hi, m, n, a, b))
        if lo > 0:
            h = a / lo**m
            w0 = b / lo**n

    L = arb(0)
    pieces = []
    for lo, hi, m, n, a, b in reversed(data):
        P = R(m, 84)
        q = R(n, 84)
        assert abs(P) <= p and P - q == d and P + 2 * q < R(1, 2)
        by = P / 3 + q / 6
        bz = 3 * by / 4 + P / 8
        assert by + dy == P / 2 and bz + d / 8 == P / 2
        assert ky >= dy**2 + P**2 / 4
        assert kz >= dz**2 + P**2 / 4 + 8 * (bz + dz - P / 2) ** 2

        def primitive(u):
            return 3 * a * u ** (42 - m) / (1 - 2 * P) - a * b**2 * u ** (
                42 - m - 2 * n
            ) / (1 - 2 * P - 4 * q)

        c = L - primitive(lo)
        L = c + primitive(hi)
        pieces.append((lo, hi, m, n, a, b, c))

    K = 1 / (1 + (L - 2) / H)
    assert K > 0
    val = arb(0)
    for lo, hi, m, n, a, b, c in pieces:
        poly = {0: arb(1), 84: -K * (1 + R(252, 84 - 2 * m))}
        poly[84 + m] = 2 * K / a
        j = 84 - 2 * n
        poly[j] = poly.get(j, 0) + K * b * b * R(84, 84 - 2 * m - 4 * n)
        if lo > 0:
            poly[42 + m] = -K * c / a
        else:
            assert c == 0
        val += a / b * integral(poly, lo, hi, 512)
    s = 16 * K.sqrt() * 84 * val / (5 * arb.pi())
    print("Tilt K", K.str(16), "integral factor", s.str(17))
    bound = R(100151987, 100000000)
    assert s < bound
    print("Tilt: derivative tests passed on all pieces, factor <", bound)
    return bound, dy, dz, ky, kz


if __name__ == "__main__":
    print(certify())
