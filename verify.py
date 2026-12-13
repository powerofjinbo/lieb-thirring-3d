"""Run all finite checks in the PC-579 note.  Requires python-flint."""

import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires Python assertions")
sys.path.insert(0, str(Path(__file__).resolve().parent / "proof"))
from flint import fmpq as R
import nash, refl, tilt, cubic, groups, combine


def main():
    kappa = nash.certify()
    transverse = tilt.certify()
    trace = cubic.certify()
    group = groups.certify()
    exchange = refl.certify(rx=R(28377693, 25000000))
    combine.combine(
        exchange,
        kappa,
        transverse,
        trace,
        group,
        pivot=R(44267359, 250000000),
        target=R(224779, 200000),
    )
    print("PASS: all finite certificates verified.")


if __name__ == "__main__":
    main()
