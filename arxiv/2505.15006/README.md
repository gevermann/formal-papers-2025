# On the Equilibria Computation of Set-Valued Lur'e Dynamical Systems

## Source & Attribution

- **Title**: *On the Equilibria Computation of Set-Valued Lur'e Dynamical Systems*
- **Author(s)**: Phan Quoc Khanh, Le Ba Khiet
- **Copyright**: Copyright © 2025 Phan Quoc Khanh, Le Ba Khiet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.15006 (`arXiv:2505.15006v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Phan Quoc Khanh and Le Ba Khiet's paper *On the Equilibria Computation of Set-Valued Lur'e Dynamical Systems* (`arXiv:2505.15006v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations are scoped inside `namespace Papers.arxiv_2505_15006` and built on canonical Hilbert-space and monotone-operator carriers (`Mathlib`, `TauCeti`, and `PaperLib.Optimization.MonotoneOperator.MetricResolvent`).

## Module Structure

- [`Papers/arxiv_2505_15006.lean`](Papers/arxiv_2505_15006/): Root module exporting all declarations.
- [`Papers/arxiv_2505_15006/Defs.lean`](Papers/arxiv_2505_15006/Defs.lean): Section 2 operator definitions, positive definiteness and semi-coercivity, metric resolvent characterization (Proposition 1), $P$-passivity (Definition 1 & Proposition 2), Lur'e equilibria, Euler discretizations, and standing Assumptions 1–3, 1', and 4.
- [`Papers/arxiv_2505_15006/Equilibria.lean`](Papers/arxiv_2505_15006/Equilibria.lean): Section 3 resolvent formula for $(\mathcal{F}^{-1} + D)^{-1}$ (Lemma 1), Algorithm 1 and weak/finite-dimensional strong convergence (Theorem 1), kernel and Lipschitz structural lemmas (Lemmas 2–4), maximal monotonicity of the preconditioned Lur'e operator (Lemma 5), and Algorithm 2 proximal point convergence (Theorem 2).
- [`Papers/arxiv_2505_15006/QuasiVariationalInequalities.lean`](Papers/arxiv_2505_15006/QuasiVariationalInequalities.lean): Section 4 equivalence between specialized Lur'e inclusions and quasi-variational inequalities (Proposition 3 & Remark), normal-cone resolvent formula (Corollary 1), inverse moduli (Lemma 6), and reduction to a strongly monotone variational inequality (Proposition 4).
- [`Papers/arxiv_2505_15006/NashAndNumericalExample.lean`](Papers/arxiv_2505_15006/NashAndNumericalExample.lean): Section 5 Nash quasi-equilibria (Definition 2), separable QVI reduction (Example 1), composite and bilinear inclusion reductions (Example 2), and Section 6 two-dimensional Lur'e system verification and convergence.

## Correspondence with `arXiv:2505.15006`

| Paper Result | Lean Declaration(s) |
| --- | --- |
| Proposition 1 (metric resolvent characterization) | `metricResolvent_singleValued_fullDomain_lipschitz`, `MonotoneOperator.IsMaximalMonotone.eq_metricResolvent_iff` |
| Definition 1 ($P$-passivity) | `IsPPassive`, `isPPassive_iff`, `IsPPassive.isMonotoneOperator_comp`, `IsPPassive.isPosSemidef_D` |
| Proposition 2 (linear $P$-passivity LMI) | `isPPassive_linear_iff_block_posSemidef` |
| Standing Assumptions 1–3, 1', 4 | `Assumption1`, `Assumption2`, `Assumption3`, `Assumption1Prime`, `Assumption4` |
| Lemma 1 (resolvent of $(\mathcal{F}^{-1} + D)^{-1}$) | `invAddSmulOp`, `isPosDefWith_invAddSmulOp`, `lemma1_resolvent_invAdd_iff`, `resolvent_invAdd_eq` |
| Algorithm 1 & Theorem 1 (weak & strong convergence) | `alg1Midpoint`, `alg1Step`, `alg1Iter`, `theorem1_alg1_weak_convergence`, `theorem1_alg1_strong_convergence_of_finiteDimensional` |
| Lemma 2 ($\ker(D + D^*) \subseteq \ker(P B - C^*)$) | `lemma2_ker_add_adjoint_subset_ker_sub` |
| Lemma 3 ($\langle D y, y \rangle = 0 \implies y \in \ker(D + D^*)$) | `lemma3_mem_ker_add_adjoint_of_inner_eq_zero` |
| Lemma 4 (single-valuedness & Lipschitz bound on $g$) | `lemma4_nonmonotonePart_singleValued_and_lipschitzOn` |
| Lemma 5 (maximal monotonicity of $\mathcal{H}$) | `precondLureOp`, `lemma5_isMaximalMonotone_precondLureOp` |
| Algorithm 2 & Theorem 2 (proximal point convergence) | `alg2Iter`, `theorem2_alg2_weak_convergence`, `theorem2_alg2_strong_convergence_of_finiteDimensional` |
| Proposition 3 & Remark (QVI equivalence) | `qviMovingSet`, `IsQVISol`, `remark_inclusion_iff_shifted_op`, `proposition3_inclusion_iff_qvi` |
| Corollary 1 (resolvent of $(N_\Omega^{-1} + D)^{-1}$) | `corollary1_resolvent_normalConeInvAdd` |
| Lemma 6 (moduli of $f^{-1}$) | `lemma6_inv_stronglyMonotone_and_lipschitz` |
| Proposition 4 (dual strongly monotone VI & uniqueness) | `proposition4_qvi_iff_dual_stronglyMonotone_vi` |
| Definition 2 (Nash quasi-equilibrium) | `IsNashQuasiEquilibrium` |
| Example 1 (separable Nash QVI) | `blockDiagOp`, `example1_separable_nashQuasiEquilibrium_iff_qvi` |
| Example 2 (composite & bilinear Nash games) | `subdifferentialProd`, `example2_isMaximalMonotone_subdifferentialProd`, `example2_composite_nashQuasiEquilibrium_iff_inclusion`, `example2_bilinear_nashQuasiEquilibrium_iff_lureInclusion` |
| Section 6 ($\mathbb{R}^2$ example & convergence) | `ex6f`, `ex6D`, `ex6Sign`, `ex6F`, `ex6_isMaximalMonotone_F`, `ex6_assumptions_1_2_3`, `ex6_zero_is_unique_equilibrium`, `ex6_alg1_converges_to_zero` |

## Formalization Notes

- **Theorem 1 (`theorem1_alg1_weak_convergence` and `theorem1_alg1_strong_convergence_of_finiteDimensional`)**: The source statement leaves the existence of at least one equilibrium point and the Tseng step-size range implicit from the cited splitting theorem. The formalization states both hypotheses explicitly: `(equilibriumSet f B C D F).Nonempty` (necessary for weak convergence to an equilibrium point) and `0 < γ` with `γ * (‖P‖ * L_f) < 1`.
- **Theorem 2 (`theorem2_alg2_weak_convergence` and `theorem2_alg2_strong_convergence_of_finiteDimensional`)**: Similarly, the proximal point convergence theorem explicitly includes `(equilibriumSet f B C D F).Nonempty` and `0 < γ`, which are standard standing requirements of the proximal point method.
- **Corollary 1 (`corollary1_resolvent_normalConeInvAdd`)**: Explicitly carries the Sections 2–4 standing assumptions that $\Omega$ is nonempty, closed, and convex (so $N_\Omega$ is maximal monotone) and that $D$ is positive semidefinite.
- **Proposition 4 (`proposition4_qvi_iff_dual_stronglyMonotone_vi`)**: Explicitly carries the standing assumptions that $\Omega$ is nonempty, closed, and convex, $D$ is positive semidefinite, and $f$ is $L$-Lipschitz continuous and $\mu$-strongly monotone (with $L > 0$, $\mu > 0$), proving both the equivalence with the dual strongly monotone variational inequality and uniqueness of $y^*$ and $x^*$.
- **Lemma 5 (`lemma5_isMaximalMonotone_precondLureOp`)**: Because the single-valued operator $g(x) = P f(x) + (P B - C^*)(\mathcal{F}^{-1} + D)^{-1}(C x)$ is a priori defined on $\mathrm{dom}((\mathcal{F}^{-1} + D)^{-1} C)$, the formal proof extends $g$ to a globally Lipschitz map on $H_1$ via Kirszbraun's theorem before applying Minty's surjectivity characterization.

## Scope Notes

- All mathematical definitions, lemmas, propositions, theorems, corollaries, and examples in Sections 1–6 are formalized and proved under standard Lean axioms.
- Empirical trajectory plots (Figures 1 and 2 illustrating explicit Euler divergence versus Algorithm 1 convergence) are outside the formal theorem scope; the underlying $\mathbb{R}^2$ system, Assumptions 1–3, unique equilibrium $x^* = (0, 0)$, and Algorithm 1 convergence are formally verified in `NashAndNumericalExample.lean`.
