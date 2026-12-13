"""Exact lens subdivision in the squared lengths of the two shorter sides.
Weights by Green's formula.  Coordinates P,Q refer to sides, V=2P+2Q-1.
"""

from flint import fmpq as Q, arb, ctx
from functools import lru_cache

ctx.prec = 154
Z = Q(0)
O = Q(1)
corner = [(Z, O), (O, Z), (O, O)]


def half(poly, c):
    """Intersect with planes aP+bQ+c>=0 preserving cyclic orientation."""
    if not poly:
        return []
    out = []
    a, b, c = c

    def at(x, y):
        return a * x + b * y + c

    u, v = poly[-1]
    d = at(u, v)
    for x, y in poly:
        e = at(x, y)
        if d * e < 0:
            k = d / (d - e)
            out.append((u + k * (x - u), v + k * (y - v)))
        if e >= 0:
            out.append((x, y))
        u, v, d = x, y, e
    return out if len(out) >= 3 else []


def C(p, q):
    x = (O + p - q) / 2
    return x, p - x * x


def G(r):
    assert r > 0
    return (r + 1) * (r + 1).log() - r * r.log() - 1


@lru_cache(maxsize=262144)
def primitive(dx2, lo, hi):
    # Average of log squared height along this edge.
    assert dx2 > 0 and 0 <= lo <= hi
    delta = arb(dx2)
    a = arb(lo)
    b = arb(hi)
    # roots of a+(b-a+d)u-du² are -r and 1+s
    disc = (4 * a * delta + (b - a + delta) ** 2).sqrt()
    left = G(2 * a / (disc + b - a + delta)) if lo else -1
    right = G(2 * b / (disc + a - b + delta)) if hi else -1
    return delta.log() + left + right


def area(poly):
    # If P and Q swapped or the triangle reflected the area is unchanged.
    total = arb(0)
    x, a = C(*poly[-1])
    for z in poly:
        y, b = C(*z)
        assert a >= 0 and b >= 0
        if dx := x - y:
            total += arb(dx) * primitive(dx * dx, min(a, b), max(a, b))
        x, a = y, b
    return abs(total)


def cut_cells(n, lam):
    # P<=Q half, with P+Q>1.  Powers for lengths squared.
    D = [lam ** (2 * j) for j in range(n + 1)]
    assert n >= 3 and lam > 1
    assert D[-1] > 3 and 1 - O / D[-1] > O / D[1]
    total = Z
    m = [O / d for d in D]
    # j=0 gives lam^-2 <= Q <= 1. Far tail included as i=n.
    for j in range(n):
        if m[j] <= Q(1, 2):
            break
        strip = half(half(half(corner, (-1, 1, 0)), (0, -1, m[j])), (0, 1, -m[j + 1]))
        for i in range(j, n + 1):
            if m[i] + m[j] <= 1:
                break
            cell = half(strip, (-1, 0, m[i]))
            if i < n:
                cell = half(cell, (1, 0, -m[i + 1]))
            if not cell:
                continue
            # 1<= q/p and k=floor(log_lam(q/p))
            for k in [n] if i == n else ((0,) if i == j else (i - j - 1, i - j)):
                s = (
                    cell
                    if i == n
                    else half(half(cell, (-D[k], 1, 0)), (D[k + 1], -1, 0))
                )
                if not s:
                    continue
                vmin, vmax = (
                    min(2 * p + 2 * q - 1 for p, q in s),
                    max(2 * p + 2 * q - 1 for p, q in s),
                )
                assert O <= vmin < vmax <= 3
                from bisect import bisect_right

                h = bisect_right(D, vmin) - 1
                while D[h] < vmax:
                    w = half(half(s, (2, 2, -1 - D[h])), (-2, -2, 1 + D[h + 1]))
                    if w:
                        # Each open cell has a different index quadruple.
                        # Check all cuts on vertices and sum exact planar areas.
                        for p, q in w:
                            assert 0 <= p <= q <= 1 and p + q >= 1
                            assert m[j + 1] <= q <= m[j] and p <= m[i]
                            if i < n:
                                assert m[i + 1] <= p and D[k] * p <= q <= D[k + 1] * p
                            else:
                                assert k == n and j == 0 and q >= D[n - 1] * p
                            assert D[h] <= 2 * p + 2 * q - 1 <= D[h + 1]
                        twice = sum(
                            p * y - q * x for (p, q), (x, y) in zip(w, w[1:] + w[:1])
                        )
                        assert twice > 0
                        total += twice
                        yield (i, j, k, h), w
                    h += 1
    assert total == Q(1, 2)


def weights(n, lam, places=22):
    seen = set()
    for ids, poly in cut_cells(n, lam):
        assert ids not in seen
        seen.add(ids)
        i, j, k, h = ids
        base = area(poly)
        x = area([(1 / p, q / p) for p, q in poly]) if i < n else arb(0)
        y = area([(p / q, 1 / q) for p, q in poly])
        v = area([(p / (2 * p + 2 * q - 1), q / (2 * p + 2 * q - 1)) for p, q in poly])
        # The row includes a factor two for symmetry in the two short sides.
        assert base > 0 and y >= base and (i == n or x >= y) and base >= v

        def up(a):
            z = (a * 10**places).upper().ceil().unique_fmpz()
            assert z is not None and (z == 0 or (arb(z) - a * 10**places) < 2)
            return int(z)

        yield ids, list(map(up, (2 * base, 2 * x, 2 * y, 2 * v)))
