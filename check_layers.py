"""Optional exact check of the angular accounting by finite increments.

Use the lens integrals returned by the verifier. Independently integrate
each term of dL between the endpoints of each nonempty layer and from
the lower endpoint to its midpoint. Use increments of f, b, c directly,
without differentiating f. Check all three values of the resulting
quadratic against the polynomial representation, including continuity.
"""

from pathlib import Path
from string import digits, ascii_uppercase, ascii_lowercase
import sys
import json

if not __debug__:
    raise RuntimeError("Tests require assertions")
sys.path.insert(0, str(Path(__file__).resolve().parent / "proof"))
from charge import G, S, U, DATA, geometry, profile


def increments(entry):
    n = entry["n"]
    z = [2 * x for x in entry["heights"]]
    eps = z[-1]
    length = 2 * G
    den = entry["den"]
    tables = []
    symbols = digits + ascii_uppercase + ascii_lowercase
    layers = [j for j in range(n) if z[j] > z[j + 1]]
    for sequence in entry["patterns"]:
        c, b, h = ([0] * (n + 1) for _ in range(3))
        for j in reversed(range(n)):
            gap = z[j] - z[j + 1]
            c[j], b[j], h[j] = c[j + 1], b[j + 1], h[j + 1]
            if sequence[j] == ".":
                c[j] += gap * U
            else:
                i = symbols.index(sequence[j])
                b[j] += gap * (U * i // den)
                h[j] -= gap * ((-U * den) // (den + i))
        f = [(length + x) * y for x, y in zip(z, h)]
        left = [
            (length + (z[j] + z[j + 1]) // 2) * ((h[j] + h[j + 1]) // 2) - f[j + 1]
            for j in range(n)
        ]
        tables.append((c, b, f, left))
    cells = geometry(n, entry["lambda"])
    full = [0] * n
    mid = [0] * n
    for index, ((i, j, k, h), (A, X, Y, D)) in zip(entry["ids"], cells):
        c, b, f, left = tables[index]
        for s in layers:
            hi, lo = z[s], z[s + 1]
            middle = (hi + lo) // 2
            u1 = min(n, s + 1 + i)
            u2 = min(n, s + 1 + j)
            p = z[max(0, s - i)]
            q = z[max(0, s - j)]
            # Terms with increments linear in the upper endpoint.
            direct = A * (
                (p - eps) * (q - eps) * (c[s] - c[s + 1]) + q * q * (b[s] - b[s + 1])
            )
            by_side = X * c[u1] * (z[min(n, s + 1 + k)] - eps) + Y * c[u2] * (
                z[max(0, s - k)] - eps
            )
            linear = 4 * direct + (4 * by_side + D * f[max(0, s - h)]) * (hi - lo)
            curved = 4 * Y * b[u2]
            reflected = A * (length + z[min(n, s + 1 + h)])
            full[s] += (
                linear + curved * (hi * hi - lo * lo) + reflected * (f[s] - f[s + 1])
            )
            mid[s] += (
                linear // 2 + curved * (middle * middle - lo * lo) + reflected * left[s]
            )

    # The independent calculation used 2 G units for heights, so the
    # increments are in units of 1 / (4 S (2 G)^3 U).
    polynomials = dict(profile(entry))
    loss = 8 * (eps // 2) * 4 * S * G * U
    assert polynomials.pop(0) == (0, 0, loss)
    total = 0
    for s in reversed(layers):
        hi, lo = z[s], z[s + 1]
        a, b, c = polynomials.pop(lo // 2)
        for y, change in [(lo, 0), ((hi + lo) // 2, mid[s]), (hi, full[s])]:
            direct = (total + change) * G
            polynomial = 8 * a + 4 * b * y + 2 * (c - loss) * y * y
            assert direct == polynomial, (s, y, direct, polynomial)
        total += full[s]
    assert not polynomials
    return len(layers), len(cells) * len(layers)


def main(folder):
    entries = json.loads((folder / "angles.json").read_text())
    rows = [increments(t) for t in entries]
    print(
        f"PASS: exact direct increments in {len(rows)} profiles,"
        f" {sum(x for x, _ in rows)} layers,"
        f" {sum(y for _, y in rows)} cell-layer combinations."
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else DATA)
