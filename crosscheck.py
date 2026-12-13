"""Optional numerical sanity checks. They are not used to certify an inequality.

The independent evaluations use rectangular complex isometries and SVD,
including intersections of their ranges. NumPy is only needed here.
"""

from pathlib import Path
import sys, json
from functools import lru_cache
from itertools import product
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent / "proof"))
import refl


def adj(X):
    return X.conj().T


def tr(X):
    return float(np.trace(X).real)


def full(rows):
    a = np.zeros((len(rows), len(rows)))
    for i, row in enumerate(rows):
        a[i, : i + 1] = a[: i + 1, i] = row
    return a


def run(folder):
    data = json.loads((folder / "words.json").read_text())
    rng = np.random.default_rng(9571)
    denom = data["scale"]
    field = full(data["field"]) / denom
    local = 1 - field[0, 0] - data["angular"][0][0] / denom
    extras = data["global_grams"]
    allterms = refl.integrated(
        refl.pd(data["field"]),
        int(denom - data["field"][0][0] - data["angular"][0][0]),
        extras,
    )
    errors = []

    def compare(x, y):
        err = abs(x - y) / (1 + abs(x) + abs(y))
        errors.append(err)
        if not err < 2.0e-9:
            raise ValueError((x, y, err))

    for m, n in [(17, 4), (15, 9), (7, 7), (12, 2), (9, 1)]:

        def frame():
            z = rng.normal(size=(m, n)) + 1j * rng.normal(size=(m, n))
            return np.linalg.qr(z)[0]

        X = {i: frame() for i in "ABCD"}
        I = np.eye(m)
        P = {i: x @ adj(x) for i, x in X.items()}
        R = {i: I - 2 * p for i, p in P.items()}

        def proj(a):
            return P[a] if a.isupper() else I - P[a.upper()]

        @lru_cache(None)
        def op(w):
            if not w:
                return I
            return op(w[:-1]) @ R[w[-1]]

        def moment(w, clusters):
            return 0.25 * (
                tr(op(w) - I)
                - sum(tr(op("".join(x for x in w if x in c)) - I) for c in clusters)
            )

        def turn(w):
            return w.translate(str.maketrans("ABCD", "CDAB"))

        def paired(w, clusters):
            return 0.5 * (moment(w, clusters) + moment(turn(w), clusters))

        @lru_cache(None)
        def transformed(a, b, i):
            L, u, H = np.linalg.svd(adj(X[a]) @ X[b])
            f = np.polynomial.chebyshev.chebval(
                np.minimum(u, 1.0), [0.0] * (2 * i + 1) + [1.0]
            )
            V = (L * f) @ H
            compare(np.linalg.norm(adj(X[a]) @ op((b + a) * i) @ X[b] - V), 0.0)
            return V

        def triangle(k, i, j):
            return tr(
                transformed("A", "B", i)
                @ transformed("B", "C", j)
                @ transformed("C", "A", k)
            )

        cost = -0.75 * local * triangle(0, 0, 0)
        for i, j in product(range(len(field) - 1), repeat=2):
            cost += field[i + 1, j + 1] * (
                triangle(i, j, 0) + triangle(i, 0, j) - triangle(0, i, j)
            )
        for s, t, rows in extras:
            gram = full(rows) / denom
            for a, b, c, eps in [
                ("A", "B", "C", 1),
                ("C", "B", "A", 1),
                ("B", "A", "C", t),
            ]:

                def factors(b):
                    term = R[b]
                    vals = []
                    for j in range(len(gram)):
                        test = term + ((-1) ** (j + 1)) * I if s == 1 else term
                        vals.append(
                            (P[a] @ test @ proj(a if s == 1 else a.lower())).ravel()
                        )
                        term = R[b] @ R[a] @ term
                    return np.array(vals)

                cost += 2 * eps * np.sum(gram * (factors(b) @ adj(factors(c))).real)
        for cl in [("A", "B", "C", "D"), ("AB", "CD"), ("A", "BD", "C")]:
            expanded = sum(v / (8 * denom) * moment(w, cl) for w, v in allterms.items())
            compare(cost, expanded)
            for w in allterms:
                if set(w) != set("ABC"):
                    continue
                part = 0 if cl == ("AB", "CD") else moment(w.replace("C", ""), cl)
                i, j, k = map(w.count, "ABC")
                upper = (
                    k * (i + j) * (i * tr(P["C"] @ P["A"]) + j * tr(P["C"] @ P["B"]))
                )
                if abs(moment(w, cl) - part) > upper + 1.0e-9:
                    raise ValueError("residual inequality")

        def directly(a, b, basis, labels):
            d, e = labels(a), labels(b)
            return [
                proj(d) @ sum(c * op(labels(w)) for c, w in row) @ proj(e)
                for row in basis
            ]

        for h, (index, blocks) in enumerate(data["bands"]):
            if h and h < len(data["bands"]) - 1 and h != 1:
                continue
            cl = [("AB", "CD"), ("A", "B", "C", "D"), ("A", "BD", "C")][
                0 if not h else 1 if h == 1 else 2
            ]
            for (a, b, basis), gram in zip(data["bases"][index], blocks):
                pair = lambda x: x.translate(str.maketrans("ABCDabcd", "CDABcdab"))
                D = directly(a, b, basis, lambda x: x)
                E = directly(a, b, basis, pair)
                for i, j in rng.integers(len(gram), size=(5, 2)):
                    trace = 0.5 * (tr(D[i] @ adj(D[j])) + tr(E[i] @ adj(E[j])))
                    expanded = sum(
                        paired(w, cl) * v
                        for w, v in refl.gram_entry(a, b, basis[i], basis[j])
                    )
                    compare(trace, expanded)
        # Per-singular-vector asymmetric angular estimate.
        L, r, Vh = np.linalg.svd(adj(X["A"]) @ X["C"])
        x = X["A"] @ L
        y = X["C"] @ adj(Vh)
        ell = np.linalg.svd(adj(X["B"]) @ X["D"], compute_uv=False)
        for _ in range(40):
            a = rng.uniform(0, 1, n)
            lengths = -np.diff(np.r_[r, 0.0])
            g = np.cumsum(lengths[::-1])[::-1]
            s = np.cumsum((lengths * a)[::-1])[::-1]
            h = np.cumsum((lengths / (1 + a))[::-1])[::-1]
            score = 0.5 * tr((g[:, None] * adj(x)) @ (P["B"] + P["D"]) @ y)
            upper = 0.5 * np.sum(
                s
                * (
                    np.diag(adj(y) @ P["B"] @ y).real
                    + np.diag(adj(x) @ P["D"] @ x).real
                )
            )
            upper += 0.25 * np.sum(h * (1 + r) * (1 + ell))
            if score > upper + 1.0e-9:
                raise ValueError("angular inequality")
    print(
        "Complex tests:",
        len(errors),
        "comparisons, maximum scaled error",
        f"{max(errors):.3e}",
    )
    print("Asymmetric angular inequality and three-site remainders passed.")


if __name__ == "__main__":
    run(Path(sys.argv[1]) if len(sys.argv) > 1 else refl.DATA)
