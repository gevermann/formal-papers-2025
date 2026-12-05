# Optimal polynomial approximants and orthogonal polynomials on the unit circle. An electrostatic approach

- **Authors**: Ramón Orive, Joaquín Sánchez-Lara, Daniel Seco
- **Preprint**: `arXiv:2507.15488` (`2025-07-21`)
- **Compiled source**: `Labuena.tex`
- **Formalization namespace**: `Papers.arxiv_2507_15488`

## Overview

This directory formalizes in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) the mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, and conjectures of Orive, Sánchez-Lara, and Seco (*Optimal polynomial approximants and orthogonal polynomials on the unit circle. An electrostatic approach*, `arXiv:2507.15488`). All formalizations are built on canonical Hardy space (`TauCeti.Analysis.Fourier.Hardy.Basic`), circular contour (`TauCeti.Analysis.Contour.Winding.Number.Circle`), and orthogonal polynomial (`PaperLib.Analysis.OrthogonalPolynomials.{UnitCircle,Jacobi,ShiftedJacobi}`) foundations.

## Module Map

- [`Papers/arxiv-2507.15488.lean`](Papers/arxiv_2507_15488/): Top-level module re-exporting all submodules below.
- [`Basic.lean`](Papers/arxiv_2507_15488/Basic.lean): Hardy space optimal polynomial approximants (`IsOPA`, `opaPoly`, `isOPA_opaPoly`, `isOPA_unique`, `opaPoly_eval_ne_zero_of_norm_le_one`, `isOPA_polyMul_eq_opaPoly` for Eq. (1) and Eq. (2)) and Stieltjes electrostatic equilibrium (`IsElectrostaticEquilibrium`, `sum_inv_sub_eq_deriv2_div_two_deriv`, `electrostatic_of_partner_ode` for Eq. (4), Eq. (8), and Eq. (9)).
- [`InversionEquilibrium.lean`](Papers/arxiv_2507_15488/InversionEquilibrium.lean): Unit-circle inversion `starPoint` ($z \mapsto 1 / \bar{z}$) and Lemma 3.1 (Eq. (10): `eqGen_master_identity`, `eqGen_of_ne_zero`, `eqGen_of_zero_at`, `circleStar_split_poly`).
- [`SingleZeroJacobi.lean`](Papers/arxiv_2507_15488/SingleZeroJacobi.lean): Single critical zero $f(z) = (1 - z)^a$ ($\operatorname{Re} a > 0$) and Theorem 3.1 (`isOPA_singleZeroMul_iff`, `opucPhi_singleZeroMeasure`, `opucPhi_singleZeroMeasure_ode`, `opucPhi_singleZeroMeasure_equilibrium`, `opaPoly_singleZeroMeasure_equilibrium`, `opaPoly_singleZeroMeasure_eq_jacobi` for Eq. (13)).
- [`ClosedOPA.lean`](Papers/arxiv_2507_15488/ClosedOPA.lean): Explicit linear system for OPAs of general polynomials (Theorem 4.2: `closedOPA_linear_system`, `closedOPA_eq`, `closedOPA`, `closedOPA_unique`), Remark 4.1 (`closedOPA_real_selfStar`, `isOPA_eq_zero_of_eval_zero`, `isOPA_inv_eval_zero_mul`), and second-kind representation (Corollary 4.1, Eq. (25): `opaRev_mul_f_mul_circleStar_eq`, `corFun2kind`).
- [`TwoConjugateZeros.lean`](Papers/arxiv_2507_15488/TwoConjugateZeros.lean): Pair of conjugate unit-circle zeros $f_\theta(z) = (z - e^{i\theta})(z - e^{-i\theta})$ (Eq. (27), Eq. (30), Eq. (31), Eq. (32), `twoConjSystem_iff_double_root`, `twoConjRealSystem_equiv`, `twoConjCoeff_solves_system`), rational-angle asymptotics (Proposition 4.1: `propAstys_coeffs`, `propAstys_ghostRoot_asymptotics`, `propAstys_ghostRoot_tendsto_atTop`, `propAstys_period_ell`), Remark 4.2 (`pi_div_three_ghostRoot_limits`), and Section 5 Conjecture 1 (`SpuriousZerosConjecture`, `spurious_zero_partner_asymptotic_of_equil`, `spurious_zero_partner_asymptotic_two_zeros` for Eq. (33)).
- [`GeneralizedJacobiNonHermitian.lean`](Papers/arxiv_2507_15488/GeneralizedJacobiNonHermitian.lean): Generalized Jacobi weight $w(z) = \prod_{j=1}^m |z - a_j|^{2\alpha_j}$ (`genJacobiWeight`, `genJacobiMeasure`, `circleIntegrable_genJacobiWeight`, `isFiniteMeasure_genJacobiMeasure`, `infinite_support_genJacobiMeasure`), non-Hermitian orthogonality on the circle (Lemma 4.1, Eq. (20), Eq. (21): `branchPowerFactor`, `genJacobiWeightC`, `genJacobiPhase`, `lem_nonhermit`), and semi-classical polynomials `semiClassicalA` and `semiClassicalB` (Eq. (22)).
- [`GeneralizedJacobiPartner.lean`](Papers/arxiv_2507_15488/GeneralizedJacobiPartner.lean): Second-kind Cauchy integral `genJacobiSecondKind`, electrostatic partner polynomial `electrostaticPartnerPoly` of degree at most $m - 1$ (`natDegree_electrostaticPartnerPoly_le`), and semi-classical second-order ODE (`partner_ode_eval_zero_of_root`, `partner_ode` for Eq. (8)).
- [`GeneralizedJacobiOPUC.lean`](Papers/arxiv_2507_15488/GeneralizedJacobiOPUC.lean): Theorem 4.1 (Eq. (23): `thm_gralized`, `roots_circleStar_eq`, `opaPoly_genJacobiMeasure_split`, `thm_gralized_opa`), positive non-vacuity witness (`thm_gralized_nonvacuous_m1_n1`), and sharpness counterexample (`thm_gralized_sharpness_zero_root`).

## Statement Coverage

| Paper reference | Lean declaration(s) | Module |
| --- | --- | --- |
| Section 1, Eq. (1), Eq. (2) | `IsOPA`, `opaPoly`, `isOPA_opaPoly`, `isOPA_unique`, `isOPA_polyMul_eq_opaPoly` | `Basic.lean` |
| Section 2, Eq. (4), Eq. (8), Eq. (9) | `IsElectrostaticEquilibrium`, `sum_inv_sub_eq_deriv2_div_two_deriv`, `electrostatic_of_partner_ode` | `Basic.lean` |
| Section 3, Lemma 3.1 (Eq. (10)) | `starPoint`, `eqGen_master_identity`, `eqGen_of_ne_zero`, `eqGen_of_zero_at` | `InversionEquilibrium.lean` |
| Section 3, Theorem 3.1 (Eq. (13)) | `isOPA_singleZeroMul_iff`, `opucPhi_singleZeroMeasure`, `opucPhi_singleZeroMeasure_ode`, `opucPhi_singleZeroMeasure_equilibrium`, `opaPoly_singleZeroMeasure_equilibrium`, `opaPoly_singleZeroMeasure_eq_jacobi` | `SingleZeroJacobi.lean` |
| Section 4, Lemma 4.1 | `branchPowerFactor`, `genJacobiWeightC`, `genJacobiPhase`, `lem_nonhermit` | `GeneralizedJacobiNonHermitian.lean` |
| Section 4, Eq. (22), Eq. (8) | `semiClassicalA`, `semiClassicalB`, `genJacobiSecondKind`, `electrostaticPartnerPoly`, `natDegree_electrostaticPartnerPoly_le`, `partner_ode` | `GeneralizedJacobiNonHermitian.lean`, `GeneralizedJacobiPartner.lean` |
| Section 4, Theorem 4.1 (Eq. (23)) | `thm_gralized`, `thm_gralized_opa`, `thm_gralized_nonvacuous_m1_n1`, `thm_gralized_sharpness_zero_root` | `GeneralizedJacobiOPUC.lean` |
| Section 4, Theorem 4.2 | `closedOPA_linear_system`, `closedOPA_eq`, `closedOPA`, `closedOPA_unique` | `ClosedOPA.lean` |
| Section 4, Remark 4.1 | `closedOPA_real_selfStar`, `isOPA_eq_zero_of_eval_zero`, `isOPA_inv_eval_zero_mul` | `ClosedOPA.lean` |
| Section 4, Eq. (25), Corollary 4.1 | `opaRev`, `opaRev_mul_f_mul_circleStar_eq`, `secondKindCirclePoly`, `corFun2kind` | `ClosedOPA.lean` |
| Section 4, Eq. (27), Eq. (30), Eq. (31), Eq. (32) | `twoConjPoly`, `twoConjNumerator`, `twoConjSystem_iff_double_root`, `twoConjRealSystem_equiv`, `twoConjCoeff_solves_system` | `TwoConjugateZeros.lean` |
| Section 4, Proposition 4.1 & Remark 4.2 | `propAstys_coeffs`, `propAstys_ghostRoot_asymptotics`, `propAstys_ghostRoot_tendsto_atTop`, `propAstys_period_ell`, `pi_div_three_ghostRoot_limits` | `TwoConjugateZeros.lean` |
| Section 5, Conjecture 1 & Eq. (33) | `SpuriousZerosConjecture`, `spurious_zero_partner_asymptotic_of_equil`, `spurious_zero_partner_asymptotic_two_zeros` | `TwoConjugateZeros.lean` |

## Scope & Notes

- All proved results compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Explicit non-degeneracy hypotheses omitted in the preprint statements of Theorem 4.1, Proposition 4.1, and Corollary 4.1 are recorded with formal counterexamples in `## Formalization Notes`.
- Section 5 Conjecture 1 is formalized as the explicit `Prop` definition `SpuriousZerosConjecture` and passed as an explicit hypothesis in `spurious_zero_partner_asymptotic_of_equil` and `spurious_zero_partner_asymptotic_two_zeros`. Numerical figures in Section 5 illustrating root trajectories are expository plots rather than mathematical claims.

## Formalization Notes

Compiled source: `Labuena.tex` (`arXiv:2507.15488`, `2025-07-21`), Ramón Orive, Joaquín Sánchez-Lara, Daniel Seco, *Optimal polynomial approximants and orthogonal polynomials on the unit circle. An electrostatic approach*.

### 1. Theorem 4.1 (Section 4)

- **Compiled claim**: States that for a generalized Jacobi weight $w(z) = \prod_{j=1}^m |z - a_j|^{2\alpha_j}$ with $\alpha_j > -1/2$, the simple zeros $z_1, \dots, z_n$ of the monic orthogonal polynomial $\varphi_n$ satisfy the electrostatic equilibrium system Eq. (23) with charges $\frac{1 - n - \sum_{j=1}^m \alpha_j}{2}$ at $0$, $\alpha_j + \frac{1}{2}$ at $a_j$, and $-\frac{1}{2}$ at the zeros of the electrostatic partner polynomial $S_n$.
- **Mathematical issue**: The equilibrium balance equation at $z_k$ contains the term $\frac{1 - n - \sum_{j=1}^m \alpha_j}{2 z_k}$ and requires evaluating $A(z_k)\varphi_n''(z_k) + B_n(z_k)\varphi_n'(z_k) = C_n(z_k)\varphi_n(z_k) + S_n(z_k)$ with $S_n(z_k) \neq 0$, which requires $z_k \neq 0$ and $S_n(z_k) \neq 0$. Without $z_k \neq 0$, the symmetric weight $w(z) = |1 - z^2|^2$ ($m = 2$, $a = (1, -1)$, $\alpha = (1, 1)$) gives $\varphi_1(z) = z$, which has a simple zero at $z_1 = 0$ where the force term from the charge at $0$ has a zero denominator.
- **Formalized counterexample & repair**:
  - Counterexample witness: `Papers.arxiv_2507_15488.thm_gralized_sharpness_zero_root` in [`GeneralizedJacobiOPUC.lean`](Papers/arxiv_2507_15488/GeneralizedJacobiOPUC.lean) (proving $\varphi_1(z) = z$ and $\varphi_1(0) = 0$ for $w(z) = |1 - z^2|^2$).
  - Amended statements with explicit hypotheses `hz0 : ∀ k, z k ≠ 0` and `hS_ne : ∀ k, S_n.eval (z k) ≠ 0`: `Papers.arxiv_2507_15488.thm_gralized` and `Papers.arxiv_2507_15488.thm_gralized_opa` in [`GeneralizedJacobiOPUC.lean`](Papers/arxiv_2507_15488/GeneralizedJacobiOPUC.lean).

### 2. Proposition 4.1 (Section 4)

- **Compiled claim**: For $f_\theta(z) = (z - e^{i\theta})(z - e^{-i\theta})$ with $\theta = \frac{k}{l}\pi \in (0, \pi/2]$, gives the asymptotic expansions of the coefficients $t_0, t_1, t_2, t_3$ along congruence classes $n \equiv n' \pmod{2l}$ and deduces the asymptotic expansion of the spurious zero $s_n = -2\cos\theta - \frac{(n+4)t_0}{(n+3)t_1} - \frac{(n+2)t_2}{(n+3)t_3}$, asserting $s_n = \frac{\cos((n'+2)\theta)}{\cos((n'+3)\theta)} + O(n^{-1})$ when $\cos((n'+3)\theta) \neq 0$ and divergence of the ghost charge to $\infty$ when $\cos((n'+3)\theta) = 0$.
- **Mathematical issue**: In the $\cos((n'+3)\theta) = 0$ branch, at the right endpoint $\theta = \pi/2$ ($k = 1, l = 2$) and even $n$, $\cos((n+3)\pi/2) = 0$ and $\cos(\pi/2) = 0$ simultaneously, so $t_1 = 0$ identically (rather than decaying as $\Theta(n^{-2})$) and the degree-$1$ partner polynomial $S_n(z)$ drops degree to $0$ (no spurious zero exists).
- **Formalized counterexample & repair**:
  - Counterexample witness: `Papers.arxiv_2507_15488.twoConjCoeff_one_eq_zero_of_pi_div_two` in [`TwoConjugateZeros.lean`](Papers/arxiv_2507_15488/TwoConjugateZeros.lean) (proving $t_1 = 0$ for $\theta = \pi/2$ and every even $n$).
  - Amended statement with explicit non-vanishing hypothesis `hcos : Real.cos θ ≠ 0` (excluding $\theta = \pi/2$): `Papers.arxiv_2507_15488.propAstys_ghostRoot_tendsto_atTop` in [`TwoConjugateZeros.lean`](Papers/arxiv_2507_15488/TwoConjugateZeros.lean) (while `propAstys_ghostRoot_asymptotics` formalizes the $\cos((n'+3)\theta) \neq 0$ branch directly).

### 3. Equation (25) and Corollary 4.1 (Section 4)

- **Compiled claim**: Eq. (25) writes $\varphi_n(z) = \frac{\sum_{i=0}^{d-1} \overline{u_i} z^{n+2d-i} + z^{n+d} + \sum_{j=n+d+1}^{n+2d} \overline{u_j} z^{n+2d-j}}{f(z) f^*(z)}$, and Corollary 4.1 deduces $\widehat{\varphi_n}(z) = -2\pi i \sum_{j=1}^d \overline{u_{n+d+j}} z^{-n-j}$ for $|z| > 1$ using the coefficients $u_j$ from Theorem 4.2 without repeating the normalization $f(0) = 1$.
- **Mathematical issue**: In Eq. (2), the orthonormal OPUC $\varphi_n$ is related to the OPA $p_n$ by $p_n(z) = \overline{f(0)} A_n \varphi_n^*(z)$, so the reversed polynomial $p_n^*(z) = z^n \overline{p_n(1/\bar{z})} = f(0) A_n \varphi_n(z)$ equals $A_n \varphi_n(z)$ (not orthonormal $\varphi_n$ itself) under the normalization $f(0) = 1$.
- **Formalization**: Stated directly for the reversed OPA `opaRev` with explicit normalization `hf0 : f.eval 0 = 1` in `Papers.arxiv_2507_15488.opaRev_mul_f_mul_circleStar_eq` and `Papers.arxiv_2507_15488.corFun2kind` in [`ClosedOPA.lean`](Papers/arxiv_2507_15488/ClosedOPA.lean).

## Source & Attribution

- **Title**: *Optimal polynomial approximants and orthogonal polynomials on the unit circle. An electrostatic approach*
- **Authors / Creators**: Ramón Orive, Joaquín Sánchez-Lara, Daniel Seco
- **Source & Identifier**: `arXiv:2507.15488` (<https://arxiv.org/abs/2507.15488>)
- **Copyright Notice**: Copyright © 2025 Ramón Orive, Joaquín Sánchez-Lara, Daniel Seco
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license.
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint (`Labuena.tex`).
- **Non-Endorsement**: Neither the original authors nor their institutions endorse this formalization or any modifications made herein.
