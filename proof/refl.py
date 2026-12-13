"""Exact upper bound for a signed integral of Fourier triangles.

A letter means I-2P. Use real traces, with disconnected terms subtracted
as specified by the cut interval. Coefficients at this stage are integers.
See the note for the interpretation and the Hilbert-Schmidt estimates.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb, lcm
import json
from flint import fmpq as R, fmpz_mat, fmpz_poly
from charge import DATA, combine, G

ALPHABET = "ABCD"
TURN = str.maketrans("ABCD", "CDAB")


def pd(rows):
    # Symmetric input packed by lower triangular rows.
    assert rows and all(len(v) == i + 1 for i, v in enumerate(rows))
    assert all(type(t) is int for v in rows for t in v)
    M = [v + [t[i] for t in rows[i + 1 :]] for i, v in enumerate(rows)]
    # det(x I + M)>0 for x>=0. All the eigenvalues are real.
    assert all(c > 0 for c in (-fmpz_mat(M)).charpoly().coeffs())
    return M


def reduce_word(s):
    out = []
    for c in s:
        if out and out[-1] == c:
            out.pop()
        else:
            out.append(c)
    return "".join(out)


@lru_cache(524288)
def cyclic(s):
    w = reduce_word(s)
    while len(w) >= 2 and w[0] == w[-1]:
        w = w[1:-1]
    if len(w) <= 1:
        return ""
    return min(u[i:] + u[:i] for u in (w, w[::-1]) for i in range(len(u)))


@lru_cache(524288)
def canonical(s):
    # Direction reversal and translation act simultaneously on all sites.
    w = cyclic(s)
    if "D" not in w:
        return w
    v = cyclic(w.translate(TURN))
    # Preferred supports ABC, then ABD, then ABCD. Keep BD if needed.
    return min([v, w], key=lambda x: ("D" in x, "C" in x, x))


def loc(s):
    # Twice the indicated projection (lower case gives the complement).
    assert len(s) == 1 and s.upper() in ALPHABET
    return [("", 1), (s.upper(), -1 if s.isupper() else 1)]


def guards(a, b, basis, clusters):
    # A product in a local square must vanish at each disconnected
    # specialization. Check it before passing to trace classes.
    for row in basis:
        assert row and all(type(v) is int and set(s) <= set(ALPHABET) for v, s in row)
        for cluster in ["", *clusters]:
            d = defaultdict(int)
            for (w, r), (x, t), (v, u) in product(loc(a), loc(b), row):
                s = "".join(c for c in w + u + x if c in cluster)
                d[reduce_word(s)] += v * r * t
            assert not any(d.values()), (a, b, row, cluster)


def gram_entry(a, b, left, right):
    # The factors 1/2 in the two localizers cancel the 4 in the
    # normalization of a reflection moment.
    out = defaultdict(int)
    for (c, u), (d, v) in product(left, right):
        for (w, r), (x, t) in product(loc(a), loc(b)):
            key = canonical(w + u + x + v[::-1])
            if key:
                out[key] += r * t * c * d
    return [(w, v) for w, v in out.items() if v]


def signature(blocks):
    sig = []
    for a, b, U in blocks:
        block = []
        for i, row in enumerate(U):
            block.append([gram_entry(a, b, row, V) for V in U[: i + 1]])
        sig.append(block)
    return sig


def integrated(T, c, extra):
    # Eight times the signed integrand including global squares.
    out = defaultdict(int)

    def triangle(k, i, j, z):
        for (a, r), (b, t), (d, u) in product(loc("A"), loc("B"), loc("C")):
            w = canonical(a + "BA" * i + b + "CB" * j + d + "AC" * k)
            if w:
                out[w] += z * r * t * u

    # 4 Tr-normalization / 8 from three projections, times 8.
    triangle(0, 0, 0, -3 * c)
    for i, row in enumerate(T[1:]):
        for j, t in enumerate(row[1:]):
            triangle(i, j, 0, 4 * t)
            triangle(i, 0, j, 4 * t)
            triangle(0, i, j, -4 * t)
    for s, t, Z in extra:
        assert s in [-1, 1] and t in [-1, 1]
        E = pd(Z)
        for a, b, d, sgn in [
            ("A", "B", "C", 1),
            ("C", "B", "A", 1),
            ("B", "A", "C", t),
        ]:

            def vector(b, i):
                vals = [(1, (b + a) * i + b)]
                if s == 1:
                    vals.append(((-1) ** (i + 1), ""))
                return vals

            end = a if s == 1 else a.lower()
            for i, row in enumerate(E):
                for j, h in enumerate(row):
                    for w, u in gram_entry(a, end, vector(b, i), vector(d, j)):
                        out[w] += 16 * sgn * h * u
    return out


def local(cuts, systems, bands, F, N):
    polys = []
    total = 0
    assert len(cuts) == len(bands) + 1 and len(cuts) >= 3
    signatures = [signature(g) for g in systems]
    checked = set()
    for a, b, (basis, matrices) in zip(cuts, cuts[1:], bands):
        assert 0 <= a < b and 0 <= basis < len(systems)
        clusters = (
            ("AB", "CD")
            if a == 0
            else (("A", "BD", "C") if 2 * b == N else ("A", "B", "C", "D"))
        )
        if (basis, clusters) not in checked:
            for u, v, U in systems[basis]:
                guards(u, v, U, clusters)
            checked.add((basis, clusters))
        # Common coefficient unit 1/(8ND), normalized band averages.
        p = defaultdict(int, {k: (b - a) * t for k, t in F.items()})
        blocks = signatures[basis]
        assert len(blocks) == len(matrices)
        for entries, Z in zip(blocks, matrices):
            pd(Z)
            assert len(entries) == len(Z)
            total += 1
            for i, rows in enumerate(entries):
                for j, terms in enumerate(rows):
                    scale = (8 if i == j else 16) * N * Z[i][j]
                    for w, v in terms:
                        p[w] += scale * v
        polys.append(p)
    print(f"Local squares: {len(bands)} bands, {total} positive blocks.")
    return polys


def transfer(cuts, polys, N):
    # On ABD, normalize the span to one.  dx/(1-x)^2 = |dy|.
    def image(x):
        return R(N * min(x, N - 2 * x), N - x)

    assert R(N, 3) in cuts
    count = 0
    for a, b, p in zip(cuts, cuts[1:], polys):
        move = [w for w in p if set(w) == set("ABD") and p[w]]
        assert 3 * b <= N or 3 * a >= N
        y, z = sorted([image(a), image(b)])
        j, k = cuts.index(y), cuts.index(z)
        reverse = 3 * a >= N
        relabel = str.maketrans("ABD", "CBA" if reverse else "ABC")
        special = a == 0 or 2 * b == N
        assert (j == 0) == special
        for w in move:
            v = cyclic(w.translate(relabel))
            pair = cyclic(v.replace("C", ""))
            t = p.pop(w)
            for h in range(j, k):
                d = R(t * (cuts[h + 1] - cuts[h]), b - a)
                polys[h][v] += d
                if special and h > 0 and pair:
                    polys[h][pair] -= d
                count += 1
    print(f"Transported three-site coefficients: {count}.")


def residual(cuts, polys, N, Q):
    # Q[j] is the net multiplier of q_j, in units of 1/(8ND).
    rest = R(0)
    count = 0
    for a, b, p in zip(cuts, cuts[1:], polys):
        f = {"AC": R(1), "BC": R(N * N, (N - a) * (N - b)), "AB": R(0), "BD": R(0)}
        if a:
            f["AB"] = R(N * N, a * b)
        if 2 * b < N:
            f["BD"] = R(N * N, (N - 2 * a) * (N - 2 * b))
        fmax = max(f.values())
        for w, u in p.items():
            if not u:
                continue
            count += 1
            side = "".join(sorted(set(w)))
            if len(side) == 2:
                assert side in f and w == side * (len(w) // 2)
                Q[len(w) // 2] -= f[side] * u
            elif side == "ABC":
                # Telescope C and charge only CA and CB, even at x=0.
                i, j, k = map(w.count, "ABC")
                rest += abs(u) * k * (i + j) * (i + j * f["BC"])
                pair = cyclic(w.replace("C", ""))
                if pair:
                    Q[len(pair) // 2] -= u * f["AB"]
            else:
                assert side == "ABCD"
                # Expand R=1-2P. Surviving traces have >=2 cross edges.
                rest += abs(u) * 3 ** len(w) * fmax / 4
    print("Nonzero cyclic classes across bands:", count)
    Q[1] -= rest
    return rest


def powers(Q, den):
    # q_j=(T_{2j}(y)-(-1)^j)/2, in the variable y^2.
    n = max(Q)
    a = fmpz_poly([1])
    b = fmpz_poly([-1, 2])
    mult = 2 * b
    out = [R(0)] * (n + 1)
    for j in range(1, n + 1):
        assert b[0] == (-1) ** j
        for k in range(1, j + 1):
            out[k] += Q[j] * int(b[k]) / (2 * den)
        a, b = b, mult * b - a
    return out[1:]


def price(data):
    D, N = data["scale"], data["mesh"]
    T, H = pd(data["field"]), pd(data["angular"])
    assert type(D) is int and D > 0 and len(T) > 1 and len(H) == 2
    c = D - T[0][0] - H[0][0]
    assert c > 0
    cuts = data["cuts"]
    assert type(N) is int and all(type(y) is int for y in cuts)
    assert cuts[0] == 0 and cuts[-1] * 2 == N > 0
    F = integrated(T, c, data["global_grams"])
    polys = local(cuts, data["bases"], data["bands"], F, N)
    transfer(cuts, polys, N)
    Q = defaultdict(lambda: R(0))
    # y T_{2i+1}(y) = q_i + q_{i+1}.
    for i, z in enumerate(T[0][1:]):
        Q[i] -= 8 * N * z
        Q[i + 1] -= 8 * N * z
    Q[1] -= 8 * N * H[0][1]
    den = 8 * N * D
    res = residual(cuts, polys, N, Q) / den
    print("Charged remainder times 10^14, rounded up:", (10**14 * res).ceil())
    return powers(Q, den), R(H[1][1], 2 * D)


def polar(A, s, t):
    # Return coefficients of (1+u)^d A((s+t u)/(1+u)).
    d = len(A) - 1
    assert s < t
    out = [0] * (d + 1)
    for j, c in enumerate(A):
        if not c:
            continue
        for k in range(j + 1):
            v = c * comb(j, k) * s ** (j - k) * t**k
            for r in range(d - j + 1):
                out[k + r] += v * comb(d - j, r)
    return out


def verify_rate(coeff, angular, bound, rx):
    xs, polys, den = bound
    kappa = 1 / (2 * rx)
    # Variable x=Gy, 0<=y<=1. Subtract target and angular costs.
    d = 2 * len(coeff)
    vals = [R(0)] * (d + 1)
    for i, v in enumerate(coeff):
        vals[2 * i + 2] = v / G ** (2 * i + 2)
    vals[2] -= kappa / (G * G)
    fac = angular / den
    mult = lcm(*(int(v.denominator) for v in vals + [fac]))
    base = [int(v * mult) for v in vals]
    scale = int(fac * mult)
    total = depth = 0

    def panel(A, s, t, k):
        nonlocal total, depth
        b = polar(A, s, t)
        if min(b) >= 0:
            total += 1
            depth = max(depth, k)
            return
        assert b[0] >= 0 and b[-1] >= 0 and t - s >= 2, (s, t)
        m = (s + t) // 2
        panel(A, s, m, k + 1)
        panel(A, m, t, k + 1)

    for s, t, triple in zip(xs, xs[1:] + [G], polys):
        A = base.copy()
        for j, z in enumerate(triple):
            A[j] -= scale * z
        panel(A, s, t, 0)
    print(f"Joint polynomial: degree {d}, {total} panels, depth {depth}.")
    print("Exchange factor <=", rx)
    return rx


def certify(rx, root=DATA):
    assert rx > 0
    mat = json.loads((root / "words.json").read_text())
    coeff, h = price(mat)
    profiles = json.loads((root / "angles.json").read_text())
    bound = combine(profiles)
    print(f"Angular charge: {len(profiles)} profiles, {len(bound[0])} intervals.")
    return verify_rate(coeff, h, bound, rx)
