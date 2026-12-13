"""Assemble the scale-invariant inequalities with rigorous ball bounds."""

from flint import arb, fmpq as R, ctx
from math import prod, factorial, comb


def occupation(d):
    # s^(1/3) has the unit-rate gamma law of shape 49.
    shape = 49
    m = shape + 9
    ell = 2 * shape + 9
    m3 = R(factorial(m - 1), factorial(shape - 1))
    m5 = R(factorial(shape + 14), factorial(shape - 1))
    chi = 2 * sum(R(comb(m + j - 1, j), 2 ** (m + j)) for j in range(shape))
    eta = arb(R(ell * (ell + 1), (ell - 1) * (ell - 2))).sqrt()
    jac = 1 + R(m, 81)
    B = R(1893, 100000)
    D = d * m5 * arb(B / (d * m3)) ** R(5, 3)
    print(
        "Occupation: B",
        B,
        "D",
        D.str(13),
        "chi",
        arb(chi).str(13),
        "eta",
        eta.str(13),
        "J0",
        jac,
    )
    return B, D, jac, chi * eta


def combine(rx, kappa, tilt, trace, groups, pivot, target):
    ctx.prec = 166
    pi = arb.pi()
    Kcl = R(3, 5) * (6 * pi**2) ** R(2, 3)
    rn = 3 * pi / 2 * arb(R(6, 5) / kappa) ** R(3, 2)
    q0 = (8 * pi / rn) ** R(2, 3) / Kcl
    rs, dy, dz, ky, kz = tilt
    alpha, delta, c = trace
    k, J = groups
    B, D, J0, v = occupation(delta)
    M = 1 + 3 * B + c * v * delta * B
    Y = q0 * arb(rs) ** R(-2, 3) * (1 + B) ** 2 / M ** R(1, 3)
    base = (
        R(100, 81) - 1,
        R(169, 144) - 1 - R(13, 6) * dy + ky,
        R(289, 256) - 1 - R(17, 8) * dz + kz,
    )
    C = [x * (1 + B) + J0 * B for x in base]
    assert all(x > 0 for x in C)
    # Rounded inputs to the independent Lean elimination argument.
    # Products a and b in that proof can be set to the cube roots of
    # the two dilation factors before averaging the inequalities.
    assert rn < R(1000007960325, 10**12)
    c_up = (271493086420, 181227190611, 18383150294)
    assert all(v < R(z, 10**12) for v, z in zip(C, c_up))
    assert Y - D > R(949794180794, 10**12)
    assert Y * (1 - alpha) / (3 * M) > R(179029631230, 10**12)
    assert q0 * J > R(929919786411, 10**12)
    assert q0 * k / 3 < R(2274691157337, 10**12)
    print("Rational enclosures for the Lean comparison passed.")
    print("Weighted costs", *[arb(x).str(15) for x in C])
    t = Y * (1 - alpha) / (Y * (1 - alpha) + k * q0 * M)
    K = (1 - t) * (Y - D) + t * q0 * J
    assert 0 < t < 1 and Y > D and K > 0
    print("r_N, q0, M, Y, t, K", *[x.str(15) for x in (rn, q0, M, Y, t, K)])

    def ratio(u):
        A = prod(1 + Cj * u for Cj in C)
        D = 1 - u / 9
        assert D > 0
        return (
            rx * rn * D.sqrt(),
            (((1 - t) * A ** R(1, 3) + t * D ** R(1, 3)) / K) ** R(3, 2),
        )

    # The following elementary bound ensures that the second estimate
    # increases on [0,1] (differentiate the weighted sum of cube roots).
    assert (1 - t) * sum(x / (1 + x) for x in C) > t / 9 * arb(R(8, 9)) ** R(-2, 3)

    assert 0 < pivot < 1
    y, z = ratio(arb(pivot))
    print(
        f"Cut u = {pivot}. Exchange side {y.str(17)}, complementary side {z.str(17)}."
    )
    assert y < target and z < target
    print(f"Certified spectral factor <= {target}.")
    return y, z
