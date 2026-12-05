# Contraction Mapping: Case Studies (`arXiv:2512.01050v1`)

## Overview

This directory contains a Lean 4 formalization of Shamanth Sreekanth, *"Contraction Mapping: Case Studies"* (`arXiv:2512.01050v1`), covering all definitions, inductive estimates, lemmas, and main theorems of Section 1 (the Picard–Lindelöf existence and uniqueness theorem via successive approximations and Grönwall's inequality) and Section 2 (the local continuous-time Hartman–Grobman linearization theorem near a hyperbolic equilibrium via Lyapunov-adapted stable/unstable block splitting, smooth radial localization, and Perko's forward/backward contraction iterations).

All declarations live inside `namespace Papers.arxiv_2512_01050` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Mathematical Notes

- **Canonical carriers**: Planar domains and rectangles are modeled on `EuclideanSpace ℝ (Fin 2)`, uniform convergence of Picard iterates on `C(Set.Icc (x₀ - h) (x₀ + h), ℝ)`, finite-dimensional flows and linearizations on `EuclideanSpace ℝ (Fin n)`, `TauCeti.Dynamics.Flow.Basic` (`Flow ℝ`), and `TauCeti.Analysis.ODE.GlobalSolution` (`ODE.globalSolution`), and discrete-time hyperbolic conjugacies on `PaperLib.Dynamics.Hyperbolic.HartmanGrobman`.
- **Formalization notes**: Five minor formula or convention discrepancies in `arXiv:2512.01050v1` (listed in `## Formalization Notes`) are amended in the main theorem statements and accompanied by compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2512_01050/ErrataCounterexamples.lean).

## Section-to-Module Mapping

| Source Section (`ContractionMapping-2.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Definitions 1–3 & eqs. (1)–(4) (lines 38–314) | [`PicardIterates.lean`](Papers/arxiv_2512_01050/PicardIterates.lean) | `IsContinuousAtEuclid2`, `IsYLipschitzOnWith`, `IsYLipschitzOn`, `picardRect`, `picardMaxAbs`, `picardStep`, `IsPicardSolutionOn`, `picardIterate`, `picardIterate_step_bound_eq_div_mul` |
| Section 1, Definitions 4–5, eq. (5), Lemma 1 & Main Theorem (lines 132–156, 317–425) | [`PicardLindelof.lean`](Papers/arxiv_2512_01050/PicardLindelof.lean) | `supNormIcc`, `abs_picardIterate_sub_picardIterate_le`, `cauchySeq_picardIterateCMap`, `tendstoUniformlyOn_picardIterate`, `gronwall_le_exp_integral`, `existsUnique_picardLindelof`, `picardLindelof_nonlinear_benchmark` |
| Section 2, Definitions 6–9 & Planar Benchmarks (lines 519–535) | [`DynamicalPrelims.lean`](Papers/arxiv_2512_01050/DynamicalPrelims.lean) | `IsODEFlow`, `linearMatrixFlow`, `IsHomeomorphism`, `jacobianMatrix`, `IsHyperbolicFixedPt`, `planarSaddleField`, `planarCenterField` |
| Section 2, Block Diagonalization & eq. (8) (lines 542–556, 598–607) | [`HyperbolicSplitting.lean`](Papers/arxiv_2512_01050/HyperbolicSplitting.lean) | `exists_adapted_basis_of_isHurwitzStable`, `exists_adapted_blockDiagonal_similarity`, `expMatrixCLE`, `splitBasisCLE`, `linearMatrixFlow_apply_splitBasisCLE` |
| Section 2, Smooth Radial Cutoff & eq. (7) (lines 583–595) | [`RadialBumpCutoff.lean`](Papers/arxiv_2512_01050/RadialBumpCutoff.lean) | `radialBump01`, `contDiff_radialBump01`, `euclidProdBump`, `cutoffSplitRemainder`, `contDiff_cutoffSplitRemainder`, `norm_fderiv_cutoffSplitRemainder_le` |
| Section 2, Discrete Dichotomy, `T⁻¹` & eqs. (9)–(12) (lines 587–716) | [`PerkoHolderBounds.lean`](Papers/arxiv_2512_01050/PerkoHolderBounds.lean) | `linearSplitCLE`, `hasDiscreteDichotomyWith_linearSplitCLE`, `nonlinearSplitHomeomorph`, `perkoSteepness`, `perkoPsiIter`, `perkoPhiIter`, `norm_perkoPsiIter_sub_le`, `norm_perkoPhiIter_sub_le` |
| Section 2, Contraction Limit `H = (Φ, Ψ)` (lines 632–720) | [`PerkoIterates.lean`](Papers/arxiv_2512_01050/PerkoIterates.lean) | `perkoPsiOp`, `perkoPhiOp`, `perkoPsiDisp`, `perkoPhiDisp`, `perkoHomeomorph`, `perkoHomeomorph_conj`, `tendstoUniformly_perkoHomeomorph` |
| Section 2, Continuous-Time Hartman–Grobman Theorem (lines 519–721) | [`HartmanGrobman.lean`](Papers/arxiv_2512_01050/HartmanGrobman.lean) | `linearSplitFlow`, `perkoFlowAvgMap`, `perkoFlowAvgMap_eq_perkoHomeomorph`, `exists_hartmanGrobman_localHomeomorph_zero`, `exists_hartmanGrobman_localHomeomorph`, `exists_hartmanGrobman_planarSaddleField_benchmark` |
| Sections 1–2, Counterexamples for Formalization notes | [`ErrataCounterexamples.lean`](Papers/arxiv_2512_01050/ErrataCounterexamples.lean) | `contraction_erratum_max_without_abs`, `contraction_erratum_iterate_index_shift`, `contraction_erratum_strict_euclid_sum_ineq`, `contraction_erratum_higher_iterate_outside_ball`, `contraction_erratum_hurwitz_exp_norm_and_steepness` |
| Top-Level Umbrella Export | [`../arxiv-2512.01050.lean`](Papers/arxiv_2512_01050/) | Publicly imports all nine submodules above |

## Formalization Notes

The notes below record five statement discrepancies identified in Shamanth Sreekanth, *"Contraction Mapping: Case Studies"* (`arXiv:2512.01050v1`, `ContractionMapping-2.tex`), together with compiling Lean 4 counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2512_01050/ErrataCounterexamples.lean) and the sharp amended statements formalized in this repository.

---

### 1. Signed Maximum Instead of Supremum of `|f|` in the Picard Step Size

- **Source location**: `ContractionMapping-2.tex` (`arXiv:2512.01050v1`), Section 1, line 146 (and line 160).
- **Note**: The theorem statement defines $M = \max_{(x, y) \in R} f(x, y)$ and $h = \min(a, b / M)$ without taking the absolute value $|f(x, y)|$. When $f < 0$ on the rectangle $R$, this signed maximum satisfies $M < 0$, making $b / M < 0$ and $h < 0$, so the interval $[x_0 - h, x_0 + h]$ is empty and the integral bound $|\int_{x_0}^x f(t, \phi_n(t))\,dt| \le M |x - x_0|$ on line 228 fails.
- **Counterexample**: [`contraction_erratum_max_without_abs`](Papers/arxiv_2512_01050/ErrataCounterexamples.lean) takes $f(x, y) = -2$ on $D = \mathbb{R}^2$ with $(x_0, y_0) = (0, 0)$ and $a = b = 1$, showing $\sup_{(x, y) \in R} f(x, y) = -2$ and $\min(1, 1 / (-2)) = -1 / 2 < 0$.
- **Formalized statement**: Define $M = \sup_{(x, y) \in R} |f(x, y)|$ (`picardMaxAbs`) and $h = a$ when $M = 0$, $h = \min(a, b / M)$ when $M > 0$ (`picardStep`), used in [`existsUnique_picardLindelof`](Papers/arxiv_2512_01050/PicardLindelof.lean).

---

### 2. Index Shift and $L = 0$ Division in the Inductive Picard Iterate Bound

- **Source location**: `ContractionMapping-2.tex` (`arXiv:2512.01050v1`), Section 1, lines 302–312, Equation `(4)`.
- **Note**: For $n \ge 0$, the manuscript writes
  $$|\phi_{n+1}(x) - \phi_n(x)| \le L^{n-1} M \frac{(x - x_0)^n}{n!} \le \frac{M}{L}\frac{(Lh)^n}{n!}.$$
  The exponent on $L$ and the factorial index are shifted by $1$ relative to the explicit cases $n = 0, 1, 2$ computed immediately above on lines 263, 280, and 299 ($M|x - x_0|$, $L M |x - x_0|^2 / 2!$, $L^2 M |x - x_0|^3 / 3!$). For $n = 0$, the unshifted right-hand side evaluates to $L^{-1} M (x - x_0)^0 / 0!$, which is undefined when $L = 0$ (even though Section 1, line 136 explicitly allows $L \ge 0$) and equals $0$ under standard real division by zero even when $|\phi_1(x) - \phi_0(x)| > 0$.
- **Counterexample**: [`contraction_erratum_iterate_index_shift`](Papers/arxiv_2512_01050/ErrataCounterexamples.lean) takes $f(x, y) = 1$ ($L = 0$, $M = 1$) on $D = \mathbb{R}^2$ at $(x_0, y_0) = (0, 0)$, $a = b = 1$, $n = 0$, and $x = 1 / 2$, verifying $|\phi_1(1 / 2) - \phi_0(1 / 2)| = 1 / 2$ while the unshifted $n = 0$ expressions evaluate to $0$.
- **Formalized statement**: For every $n \in \mathbb{N}$ and $|x - x_0| \le h$,
  $$|\phi_{n+1}(x) - \phi_n(x)| \le \frac{L^n M |x - x_0|^{n+1}}{(n + 1)!} \le \frac{L^n M h^{n+1}}{(n + 1)!}$$
  ([`picardIterate_step_bound_eq_div_mul`](Papers/arxiv_2512_01050/PicardIterates.lean)), which holds uniformly for all $L \ge 0$ without dividing by $L$.

---

### 3. Strict Instead of Non-Strict Triangle Inequality for Euclidean Norm

- **Source location**: `ContractionMapping-2.tex` (`arXiv:2512.01050v1`), Section 2, line 590.
- **Note**: Line 590 asserts the strict inequality $\sqrt{|y_0|^2 + |z_0|^2} < |y_0| + |z_0|$ for general $(y_0, z_0)$. Equality holds whenever $y_0 = 0$ or $z_0 = 0$.
- **Counterexample**: [`contraction_erratum_strict_euclid_sum_ineq`](Papers/arxiv_2512_01050/ErrataCounterexamples.lean) evaluates $(y_0, z_0) = (1, 0)$, where $\sqrt{\|y_0\|^2 + \|z_0\|^2} = \|y_0\| + \|z_0\| = 1$.
- **Formalized statement**: Non-strict inequality $\sqrt{\|y\|^2 + \|z\|^2} \le \|y\| + \|z\|$ holds unconditionally ([`sqrt_norm_sq_add_le_add_norm`](Papers/arxiv_2512_01050/PerkoHolderBounds.lean)), and strict inequality holds if and only if $y \neq 0$ and $z \neq 0$ ([`sqrt_norm_sq_add_lt_add_norm_iff`](Papers/arxiv_2512_01050/PerkoHolderBounds.lean)).

---

### 4. Outer-Region Constancy of Higher Perko Iterates $\psi_k$ ($k \ge 2$)

- **Source location**: `ContractionMapping-2.tex` (`arXiv:2512.01050v1`), Section 2, line 646.
- **Note**: Line 646 states that because $Y$ and $Z$ vanish outside the ball of radius $S_0$, $\psi_k(y, z) = z$ holds for all $k$ whenever $|y| + |z| \ge 2 S_0$. While this holds for $k = 0$ and $k = 1$, for $k \ge 2$ the first step $(y, z) \mapsto (B y + Y(y, z), C z + Z(y, z)) = (B y, 0)$ maps $(y, 0)$ with $\|y\| > 2 S_0$ closer to the origin (since $\|B\| < 1$), where $Z(B y, 0)$ can be nonzero so $\psi_2(y, 0) = C^{-2} Z(B y, 0) \neq 0$.
- **Counterexample**: [`contraction_erratum_higher_iterate_outside_ball`](Papers/arxiv_2512_01050/ErrataCounterexamples.lean) constructs $(B, C, Y, Z)$ on $\mathbb{R} \times \mathbb{R}$ with $Y, Z$ supported in $\|y\|^2 + \|z\|^2 \le 1$, showing $\psi_1(3, 0) = 0$ whereas $\psi_2(3, 0) \neq 0$ even though $\|3\| + \|0\| = 3 > 2$.
- **Formalized statement**: Prove global uniform boundedness and $\delta$-Hölder convergence of $(\Phi_k, \Psi_k)$ on all of $E^s \times E^u$ without assuming $\psi_k(y, z) = z$ outside $2 S_0$ for $k \ge 2$ ([`norm_perkoPsiIter_sub_le`](Papers/arxiv_2512_01050/PerkoHolderBounds.lean), [`tendstoUniformly_perkoPsiIter`](Papers/arxiv_2512_01050/PerkoIterates.lean)).

---

### 5. Unadapted Hurwitz Matrix Exponential Norm and Perko Steepness Constant

- **Source location**: `ContractionMapping-2.tex` (`arXiv:2512.01050v1`), Section 2, lines 542–548, Equation `(8)` (lines 598–607), Equation `(12)` (line 676), and lines 690–693.
- **Note**:
  1. In an arbitrary coordinate basis, a Hurwitz-stable matrix $P$ (all eigenvalues with negative real part) can satisfy $\|e^P\| > 1$ in the standard Euclidean operator norm; only after passing to a Lyapunov-adapted basis (`exists_adapted_basis_of_isHurwitzStable`) do $b = \|e^P\| < 1$ and $c = \|(e^Q)^{-1}\| < 1$ hold.
  2. Line 690 bounds $|C z + Z(y, z)| \le c |z| + a(|y| + |z|)$ using $c = \|C^{-1}\|$ instead of $\|C\|$, and lines 676 and 692 write $r = c [2 \max(a, b, c)]^\delta$ even though the nonlinear terms $Y$ and $Z$ each contribute $a(|y| + |z|)$, giving $(b + 2a)|y| + (\|C\| + 2a)|z| \le 2 \max(2a, b, \|C\|)(|y| + |z|)$.
- **Counterexample**: [`contraction_erratum_hurwitz_exp_norm_and_steepness`](Papers/arxiv_2512_01050/ErrataCounterexamples.lean) exhibits a $2 \times 2$ Hurwitz-stable Jordan block $P$ with $\|e^P\| > 3 > 1$ in the Euclidean operator norm, together with $C x = 2 x$ ($c = \|C^{-1}\| = 1 / 2 < 1$, $\|C\| = 2$) where $\|C(1)\| = 2 > c \|1\|$ and $c [2 \max(a, b, c)]^\delta = 1 / 2 < 1$ while the corrected ratio `perkoSteepness a b c ‖C‖ δ` equals $1$.
- **Formalized statement**: Apply Lyapunov-adapted block diagonalization ([`exists_adapted_blockDiagonal_similarity`](Papers/arxiv_2512_01050/HyperbolicSplitting.lean)) so $\|B\| < 1$ and $\|C^{-1}\| < 1$, and define `perkoSteepness a b c ‖C‖ δ = c * (2 * max (2 * a) (max b ‖C‖)) ^ δ` ([`perkoSteepness`](Papers/arxiv_2512_01050/PerkoHolderBounds.lean), [`exists_delta_perkoSteepness_lt_one`](Papers/arxiv_2512_01050/PerkoHolderBounds.lean)).

## Source & Attribution

- **Title**: Contraction Mapping: Case Studies
- **Author**: Shamanth Sreekanth
- **Source**: [arXiv:2512.01050v1](https://arxiv.org/abs/2512.01050) (`arXiv:2512.01050v1`, file `ContractionMapping-2.tex`)
- **License**: Dedicated to the public domain under [CC0 1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode)), provided without warranties (see Section 4(b) of the legal code).
- **Adaptation Notice**: This Lean 4 formalization is an AI-generated translation and formalization of the mathematical definitions, statements, and proofs in `arXiv:2512.01050v1`, with repairs for the discrepancies recorded in `## Formalization Notes`. No endorsement by the original author is implied.
