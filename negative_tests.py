"""Negative tests for the PC-579 certificates, using temporary data only."""

import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import redirect_stdout
import io

if not __debug__:
    raise RuntimeError("Tests require assertions")
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "proof"))
from flint import fmpq as R
import nash, groups, refl, cubic, charge, combine, tilt


def reject(label, function, *args, **kwargs):
    try:
        with redirect_stdout(io.StringIO()):
            function(*args, **kwargs)
    except AssertionError:
        print("Rejected", label)
    else:
        raise RuntimeError("Incorrect acceptance: " + label)


def main():
    def read(filename):
        return json.loads((ROOT / "data" / filename).read_text())

    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "test.json"

        def trial(name, verifier, label, data):
            # Verify the unmodified instance so breakage in the routine
            # cannot look like successful rejection.
            with redirect_stdout(io.StringIO()):
                verifier(ROOT / "data" / name)
            path.write_text(json.dumps(data))
            reject(label, verifier, path)

        data = read("nash.json")
        data["kappa"] = "3.4"
        trial("nash.json", nash.certify, "inflated Nash constant", data)
        data = read("groups.json")
        data["J"] = "99/100"
        trial("groups.json", groups.certify, "inflated overlap lower bound", data)
        data = read("cubic.json")
        data["blocks"][0]["gram"][0][0] += 1
        trial(
            "cubic.json",
            cubic.certify,
            "single unit perturbation of the cubic identity",
            data,
        )
        data = read("cubic.json")
        data["blocks"][0]["gram"][0][0] = -1
        trial("cubic.json", cubic.certify, "indefinite cubic Gram matrix", data)

    words = read("words.json")
    with redirect_stdout(io.StringIO()):
        coeff, h = refl.price(words)
    words["bands"][0][1][0][0][0] = -1
    reject("indefinite local Gram matrix", refl.price, words)
    reject(
        "surviving disconnected square",
        refl.guards,
        "A",
        "B",
        [[[1, ""]]],
        ["AB", "CD"],
    )
    profile = read("angles.json")[0]
    profile["heights"][1] = charge.G + 1
    reject("nonmonotone angular layers", list, charge.profile(profile))
    with redirect_stdout(io.StringIO()):
        bound = charge.combine(read("angles.json"))
        refl.verify_rate(coeff, h, bound, R(6, 5))
    reject("overstrong exchange claim", refl.verify_rate, coeff, h, bound, R(11, 10))

    # A polynomial with positive endpoints but negative midpoint.
    # g(t) = t^2(1/8 - t^2 + t^4), 0 <= t <= 1.
    reject(
        "interior sign change",
        refl.verify_rate,
        [R(5, 8), -R(1), R(1)],
        R(0),
        ([0], [(0, 0, 0)], 1),
        R(1),
    )
    with redirect_stdout(io.StringIO()):
        args = (
            R(113, 100),
            nash.certify(),
            tilt.certify(),
            cubic.certify(),
            groups.certify(),
        )
        combine.combine(*args, pivot=R(1, 5), target=R(6, 5))
    reject(
        "sharp spectral claim with these constants",
        combine.combine,
        *args,
        pivot=R(1, 5),
        target=R(1),
    )
    print("PASS: all ten negative tests rejected as expected.")


if __name__ == "__main__":
    main()
