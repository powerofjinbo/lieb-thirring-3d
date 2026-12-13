"""Verify a tracial identity in a projection p, a contraction q and a weight w.

Each word stands for the real part of its trace.  Reversal is adjunction,
lowercase letters are self-adjoint, and the only algebraic reduction is pp=p.
"""

from collections import defaultdict
from pathlib import Path
import json
from flint import fmpq as R
from flint import fmpz_mat


def positive(matrix):
    # Sylvester's criterion, over the integers.
    n = len(matrix)
    assert all(len(row) == n for row in matrix)
    assert all(type(z) is int for row in matrix for z in row)
    assert all(
        matrix[j][i] == v for i, row in enumerate(matrix) for j, v in enumerate(row)
    )
    for d in range(1, n + 1):
        assert fmpz_mat([row[:d] for row in matrix[:d]]).det() > 0


DATA = Path(__file__).resolve().parent.parent / "data"


def canonical(s):
    assert s.count("w") == 3 and set(s) <= set("pqw")
    # Rotate to put w first. This prevents a pp across the seam.
    i = s.index("w")
    s = s[i:] + s[:i]
    while "pp" in s:
        s = s.replace("pp", "p")
    return min(t[j:] + t[:j] for t in (s, s[::-1]) for j in range(len(t)))


def certify(file=DATA / "cubic.json"):
    data = json.loads(Path(file).read_text())
    a, d, c = map(R, (data["alpha"], data["cap"], data["cost"]))
    den = data["den"]
    assert 0 < a < 1 and d > 0 and c > 0 and type(den) is int and den > 0
    diff = defaultdict(int)
    for w, t in [
        ("wwwp", a),
        ("wp" * 3, -a),
        ("wwwq", 3 * d),
        ("wpwpwq", -3 * d),
        ("wpwqwq", -3 * d**2),
        ("wq" * 3, -(d**3)),
        ("wwqwq", c * d**2),
    ]:
        diff[canonical(w)] += den * t
    sizes = []
    for block in data["blocks"]:
        D = block["multiplier"]
        assert D in ({"p": 1}, {"q": 1}, {"": 1, "p": -1}, {"": 1, "q": -1})
        M = [[(m, u + "w" + v) for m, u, v in row] for row in block["basis"]]
        assert all(
            type(t) is int and set(s) <= set("pqw") and s.count("w") == 1
            for row in M
            for t, s in row
        )
        if "" in D:
            # The factors in every trace contain a trace-class operator.
            assert all(s != "w" for row in M for _, s in row)
        Z = block["gram"]
        assert len(M) == len(Z) > 0
        positive(Z)
        sizes.append(len(Z))
        for i, A in enumerate(M):
            for j, B in enumerate(M):
                for x, u in A:
                    for y, v in B:
                        for s, m in D.items():
                            term = canonical("w" + u[::-1] + s + v)
                            diff[term] -= Z[i][j] * x * y * m
    assert all(v == 0 for v in diff.values())
    print(
        f"Cubic: {len(diff)} word orbits, positive blocks {sizes}, "
        f"alpha = {a}, cap = {d}, cost = {c}."
    )
    return a, d, c


if __name__ == "__main__":
    certify()
