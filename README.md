# A bound on the three-dimensional Lieb–Thirring ratio

Jinbo Zhang · University of California, Irvine · 13 December 2026

[Paper (21 pages)](paper.pdf) · [LaTeX](paper/article.tex) · [Verifier](verify.py) · [Local results](check_output.txt) · [Lean supplement](submission/Solution.lean) · [Research log](log.md) · [Redacted tool trajectory](trace/README.md)

For a real potential $V\in L^{5/2}(\mathbb R^3)$, write $E_j$ for the negative eigenvalues of $-\Delta+V$, repeated according to multiplicity. The submitted bound is

$$
\sum_j |E_j|\ \le\ \frac{1.123895}{15\pi^2}\int_{\mathbb R^3} V_-(x)^{5/2}\,dx.
$$

This is a **partial result** for [Physics Commons PC-579](https://openrsi.foundation/openrsi-physics/#commons/p/PC-579). The multiplier $1.123895=224779/200000$ is rational. The proof has no rank, radial symmetry or sign restriction on $V$ beyond the stated assumptions. The conjectured sharp multiplier $1$ remains open. The note awaits independent review.

[Uyar's preprint of December 12](https://aliuyar.dev/math/lieb-thirring-3d-constant-113/) reports a multiplier below 1.129971171275825. The difference between the two stated upper bounds is 0.006076171275825, or about 4.68% of the earlier excess over 1. This comparison uses upper bounds only. It gives no positive lower bound on the excess of the optimal constant over 1.

## How the estimates fit together

For a finite orthonormal family let $T$ be its kinetic energy, $\rho$ its density and $u=\int|\nabla\sqrt{\rho}|^2/T$. This one number lies in $[0,1]$. Two estimates control complementary ranges.

1. The estimate that decreases with $u$ combines a matrix inequality on a line with a Fourier estimate for the density matrix. Products of reflections in four Fourier subspaces let us keep the signs of terms across 19 frequency intervals. Local squares, integrated squares, and changes of variables between configurations lead to a polynomial in one singular value. An unequal-leg estimate on acute triangles gives a piecewise quadratic angular cost. Together they give the exchange factor $1.13510772$.
2. The other estimate uses three powers in the transverse energy shift and a layer of low-momentum states. A noncommutative cubic inequality retains part of the gap between a compressed cube and the cube of a compression. A separate scale average of the original occupations gives a bound with the opposite sign on this gap. Optimizing the coordinate dilations separately, then combining, removes the gap.
3. At the rational split $u=0.177069436$ the two bounds are both strictly below 1.123895. The paper proves the relevant monotonicity and passes to the spectral inequality.

## Verify the finite calculation

Use Python with assertions enabled. The main verifier only needs **python-flint** in addition to the standard library. It has no network, optimizer, GPU, or Lean dependency. The versions used here were CPython 3.12.16 and python-flint 0.9.0. In a fresh Python environment at the repository root, run

```sh
sha256sum -c SHA256SUMS
python -m pip install -r requirements.txt
python -I -B verify.py
```

The final two lines should read

```text
Certified spectral factor <= 224779/200000.
PASS: all finite certificates verified.
```

The standalone verification uses exact integer and rational arithmetic and rigorously enclosing Arb balls. Optimization was used to find candidates. The inequalities in the final verification cover whole intervals, including the region near zero. The verifier reads precisely the five JSON files in [data](data).

| Data or routine | Mathematical check | Paper |
|---|---|---|
| [words.json](data/words.json) · [refl.py](proof/refl.py) | Positive Gram blocks, cyclic words, disconnected specializations, cut transport, signed pair reduction, remainder, polynomial positivity | Sections 2–3, 11 |
| [angles.json](data/angles.json) · [lens.py](proof/lens.py) · [charge.py](proof/charge.py) | Rational polygon coverage, area integrals, layer assignment and continuous angular charge | Sections 4–5 |
| [nash.json](data/nash.json) · [nash.py](proof/nash.py) | Signed measure on the line, Taylor remainder and frequency tail | Section 6 |
| [groups.json](data/groups.json) · [groups.py](proof/groups.py) | Distribution over scales, concave chords and degree-six tests | Section 7 |
| [tilt.py](proof/tilt.py) | All derivative budgets and the three pieces of the shift integral | Section 8 |
| [cubic.json](data/cubic.json) · [cubic.py](proof/cubic.py) | Four integer Gram matrices and a noncommutative trace identity | Section 9 |
| [combine.py](proof/combine.py) | Added-state moments, rational enclosures, final inequalities | Sections 9–11 |

## Additional checks

Run the first two with the same installation. NumPy is needed only for the third.

```sh
python -I -B check_layers.py
python -I -B negative_tests.py
python -m pip install numpy==2.5.5
python -I -B crosscheck.py
```

- [check_layers.py](check_layers.py) reuses the lens weights and independently sums finite increments of the functions in the paper. It checks endpoint and midpoint values exactly for every nonempty layer of each profile, across 15,413,983 cell-layer combinations.
- [negative_tests.py](negative_tests.py) tests ten bad inputs, including a one-unit perturbation of the cubic certificate, an invalid disconnected factor, and a polynomial with an interior defect. It changes only temporary copies.
- [crosscheck.py](crosscheck.py) compares expansions with direct calculations on random complex matrices using singular value decomposition. These are diagnostics. They are not used in the proof.

## Formal scope

Use Lean 4.24.0 with [Mathlib v4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). From an environment with that Mathlib on `LEAN_PATH`, run

```sh
lean submission/Solution.lean
```

Equivalently, in a Mathlib checkout at the indicated revision with its dependencies available, use `lake env lean /absolute/path/to/submission/Solution.lean`. The [eight axiom reports](record/Solution.txt) use only `propext`, `Classical.choice` and `Quot.sound`. The file proves the asymmetric Hilbert space square, the three-letter word estimate including its finite complex matrix form, the tilt estimates, the square root majorant, and the scalar elimination conditional on explicit input inequalities. The PDF supplies the analysis and the separate verifier handles the finite data. The entire paper is not formalized. The registered checker targets the sharp conjecture. Its gated package was unavailable locally and no official checker verdict is claimed.

The [record directory](record) gives the raw local outputs. To typeset the paper, run `pdflatex -no-shell-escape -halt-on-error article.tex` twice from [paper](paper). The PDF here uses TeX Live 2026.

## Sources and attribution

- [AIM 018](https://github.com/MColbrook/AIM/blob/main/problems/018-lieb-thirring-three-dimensional.md) and [Physics Commons](https://openrsi.foundation/openrsi-physics/#commons/p/PC-579) give the problem. For context see the surveys of [Frank](https://arxiv.org/abs/2007.09326) and [Schimmer](https://arxiv.org/abs/2203.06051).
- [Read and Schulz, Proposition 4](https://arxiv.org/abs/2609.10478v2) supplies the sharp one-dimensional operator-valued estimate.
- [Uyar, preprint](https://doi.org/10.5281/zenodo.25121253) and the [detailed report at ce9e5c531d33](https://github.com/aliuyar1234/verified-math-bounds/blob/ce9e5c531d333fe71c389e4bd579f4eb7bfc1df5/173-lieb-thirring-3d-constant/R3_REPORT.md) give the Fourier and angular approach, the matrix Nash method, weighted moment arguments, and the addition of low-momentum states. See the report's sections 2–4 and appendices E and J. I reproduced its [numerical verification](https://github.com/aliuyar1234/verified-math-bounds/tree/ce9e5c531d333fe71c389e4bd579f4eb7bfc1df5/173-lieb-thirring-3d-constant) separately. The present verification uses a new set of data and code.
- Related background consulted includes [Carvalho Corso and Garrigue](https://arxiv.org/abs/2610.30887) on a gradient correction in one dimension and [Baur](https://arxiv.org/abs/2611.21347) on the one-particle problem in dimension two. Neither is used as a theorem in the proof.

OpenAI Codex (GPT-6) performed the derivation, numerical search, implementation, local verification and drafting under the contributor's direction. The log and tool records describe intermediate failures as well as successful tests.

## License

Copyright 2026 Jinbo Zhang. Original code is available under [Apache 2.0](LICENSE). The paper, writing and certificate data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party materials remain under their own terms.
