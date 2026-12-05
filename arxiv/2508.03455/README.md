# Formalization of `arXiv:2508.03455`

## Source & Attribution

- **Title**: *Error estimates of fully semi-Lagrangian schemes for diffusive conservation laws*
- **Author(s)**: Haruki Takemura
- **Copyright**: Copyright © 2025 Haruki Takemura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03455 (`arXiv:2508.03455v2`); arXiv math.NA (2025), updated 2025-09-22 (`FSL_main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the mathematical definitions, constructions, intermediate stability estimates, consistency analysis, main $H^s(\mathbb{T})$ and weighted $H^s(\mathbb{T})/L^2(\mathbb{T})$ convergence theorems, and analytical viscous Burgers benchmark from Haruki Takemura, *"Error estimates of fully semi-Lagrangian schemes for diffusive conservation laws"* (`arXiv:2508.03455v2`), implemented inside `namespace Papers.arxiv_2508_03455`.

- **Constructed operators & objects**: Rather than axiomatizing interpolation properties abstractly, the formalization explicitly constructs both the degree-$(2s - 1)$ periodic Hermite interpolation operator $\mathcal{I}_h^{\mathrm{H}}$ (`periodicHermiteInterp`) and the degree-$(2s - 1)$ periodic spline interpolation operator $\mathcal{I}_h^{\mathrm{S}}$ (`periodicSplineInterp`) on arbitrary non-uniform periodic meshes `PeriodicMesh Nx`, and proves from first principles that both satisfy linearity, idempotence (`IsHsProjection`), `(P1)`, `(P2)`, and `(P3)` for $q = 2s$. It also constructs the Cole–Hopf viscous Burgers exact solution (`burgersExactSolution`) and smooth cutoff flux (`burgersFlux`) and verifies all convergence hypotheses jointly.
- **Preprint discrepancies & empirical figures**: Statement discrepancies remaining in `arXiv:2508.03455v2` (operator composition order in Eqs. (2.2) and (2.7), numerator time level in Eqs. (2.8)–(2.9), and the projection hypothesis `IsHsProjection` needed alongside `(P1)`–`(P3)` in Lemmas 3.1 and 3.3) are documented with compiling genuine-carrier counterexamples in [Formalization Notes](#formalization-notes) and [ErrataCounterexamples.lean](Papers/arxiv_2508_03455/ErrataCounterexamples.lean). The numerical quadrature data plotted in Figures 1–3 of Section 4 are empirical plots rather than mathematical theorems; the analytical Section 4 viscous Burgers setup and $O(h^s)$ convergence rate under $\Delta t = (10h)^s$ are formally proved in `BurgersExactSolution.lean` and `ConvergenceL2.lean`.

## Module Architecture

Root umbrella: [`Papers/arxiv_2508_03455.lean`](Papers/arxiv_2508_03455/)

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2508_03455/Defs.lean) | Periodic torus domain `UnitAddCircle`, `periodicLift`, `periodicIteratedDeriv`, $L^p(\mathbb{T})/H^s(\mathbb{T})/W^{s,\infty}$ and weighted $H^s$ norms (Section 2.3), `PeriodicMesh`, piecewise polynomial spaces $V_h^{k,l}$, `(P1)`–`(P3)` + `IsHsProjection`, semi-Lagrangian operators (`diffusiveStep`, `advectiveStep`, `semiLagrangianIter`, `IsGridSemiLagrangianSeq`), PDE solution predicate (Eq. (1.1)), `SolutionBochnerRegularity`, `truncationError` (Eq. (3.1)), partial Bell polynomials (Appendix A). |
| [`PeriodicSobolev.lean`](Papers/arxiv_2508_03455/PeriodicSobolev.lean) | Periodic $L^p$/$H^s$/$W^{s,\infty}$ calculus, fundamental-domain integration, integration by parts, log-convexity $|v|_{k,2} \le \|v\|_{s,2,*}$, 1D Sobolev embedding (Section 2.3), lifting $W^{s,\infty}(\mathbb{T}) \hookrightarrow W^{s,\infty}(\mathbb{R})$, diffusive operator stability (Sections 3.2 and 3.4). |
| [`BellPolynomials.lean`](Papers/arxiv_2508_03455/BellPolynomials.lean) | Integrality of Bell coefficients, Faà di Bruno identity (Appendix A), boundary cases $B_{l,1}, B_{l,l}$, polynomial/Lipschitz bounds, $\Delta t$-scaling, and formal derivative recurrence. |
| [`InterpolationOperators.lean`](Papers/arxiv_2508_03455/InterpolationOperators.lean) | Interpolation stability Lemmas 3.1 & 3.3, optimal $L^2$ error bound (Eq. (3.24)), grid-scheme equivalence (Eq. (1.2) $\leftrightarrow$ Eq. (2.2)), periodic piecewise-polynomial gluing, and periodic Hermite interpolation $\mathcal{I}_h^{\mathrm{H}}$ satisfying `(P1)`–`(P3)` and `IsHsProjection`. |
| [`SplineInterpolation.lean`](Papers/arxiv_2508_03455/SplineInterpolation.lean) | Existence, uniqueness, `IsHsProjection`, and `(P1)`–`(P3)` ($q = 2s$) verification for degree-$(2s - 1)$ periodic spline interpolation $\mathcal{I}_h^{\mathrm{S}}$, plus `uniformPeriodicMesh` mesh size $1/N_x$. |
| [`CompositionEstimates.lean`](Papers/arxiv_2508_03455/CompositionEstimates.lean) | Periodic Sobolev Leibniz product rules, weak Faà di Bruno chain rule, and nonlinear composition/difference bounds in $H^s(\mathbb{T})$ (Lemma A.2). |
| [`AdvectiveStep.lean`](Papers/arxiv_2508_03455/AdvectiveStep.lean) | Contraction fixed point (Eq. (2.21)), $C^{s-1}$ regularity bootstrap, $W^{1,\infty}(\mathbb{T})$ derivative bounds, characteristic bijectivity (Lemma 2.1), and $L^2$ Jacobian stability (Appendix A). |
| [`AdvectiveWInftyBounds.lean`](Papers/arxiv_2508_03455/AdvectiveWInftyBounds.lean) | Higher-order implicit differentiation algebra and inductive $W^{k,\infty}(\mathbb{T})$ stability bounds for $\mathcal{S}_{\Delta t}^{\mathrm{A}}$ ($k \le s - 1$, Appendix A). |
| [`AdvectiveStability.lean`](Papers/arxiv_2508_03455/AdvectiveStability.lean) | Top-order weak Faà di Bruno identity, absolute continuity, $H^s(\mathbb{T})$ regularity and uniqueness of `advectiveStep`, and polynomial $H^s(\mathbb{T})$ stability (Lemma A.1). |
| [`CharacteristicEstimates.lean`](Papers/arxiv_2508_03455/CharacteristicEstimates.lean) | Characteristic bi-Lipschitz bijectivity, Jacobian pullback, and stability of $v \circ X_{\Delta t}^1[f \circ w]$ in $\|\cdot\|_{s,2,*}$ and $\|\cdot\|_{s,2,\Delta}$ (Lemma A.3). |
| [`CharacteristicPerturbation.lean`](Papers/arxiv_2508_03455/CharacteristicPerturbation.lean) | Unconditional $H^s(\mathbb{T})$ closure and Lipschitz perturbation bounds for $v \circ X_{\Delta t}^1[f \circ w_1] - v \circ X_{\Delta t}^1[f \circ w_2]$ in $\|\cdot\|_{s,2,*}$ and $\|\cdot\|_{s,2,\Delta}$ (Lemma A.4). |
| [`ConsistencyHelpers.lean`](Papers/arxiv_2508_03455/ConsistencyHelpers.lean) | Fourth-order Taylor formula with integral remainder, Fubini–Sobolev regularity for parametric integrals, and uniform time-increment bounds. |
| [`Consistency.lean`](Papers/arxiv_2508_03455/Consistency.lean) | Exact fourth-order Taylor decomposition of `truncationError` and $O(\Delta t)$ consistency in $L^2(\mathbb{T})$, $|\cdot|_{s,2}$, $\|\cdot\|_{s,2,*}$, and $\|\cdot\|_{s,2,\Delta}$ (Section 3.1 and Sections 3.3–3.4). |
| [`ConvergenceHs.lean`](Papers/arxiv_2508_03455/ConvergenceHs.lean) | Discrete Gronwall lemma, one-step error splitting, uniform $H^s(\mathbb{T})$ stability bootstrap (Eq. (3.85)), and Theorem 3.2. |
| [`BurgersExactSolution.lean`](Papers/arxiv_2508_03455/BurgersExactSolution.lean) | Section 4 Cole–Hopf viscous Burgers solution (`burgersExactSolution`), PDE verification, all-order Bochner regularity, smooth cutoff flux (`burgersFlux`), and $\Delta t = (10h)^s$ scaling (`burgers_hyp_delta`). |
| [`ConvergenceL2.lean`](Papers/arxiv_2508_03455/ConvergenceL2.lean) | Weighted $H^s$ stability recurrence, Theorem 3.4, concrete Hermite & spline convergence (`q = 2s`), corrected cubic Hermite grid equations (Eqs. (2.8)–(2.9)), and Section 4 $O(h^s)$ Burgers convergence theorems. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2508_03455/ErrataCounterexamples.lean) | Compiling genuine-carrier counterexamples for all statement/definition discrepancies recorded in [Formalization Notes](#formalization-notes). |

## Source Correspondence

| Source result (`arXiv:2508.03455v2`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Eq. (1.1) | `IsDiffusiveConservationSolution` | `Defs.lean` |
| Eq. (1.2), Eq. (2.2) | `semiLagrangianIter`, `IsGridSemiLagrangianSeq`, `isGridSemiLagrangianSeq_of_semiLagrangianIter`, `tildeIh_eq_semiLagrangianIter_of_isGridSemiLagrangianSeq` | `Defs.lean`, `InterpolationOperators.lean` |
| Eq. (2.7), Eqs. (2.8)–(2.9) | `periodicHermiteInterp`, `cubicHermite_grid_equations` | `InterpolationOperators.lean`, `ConvergenceL2.lean` |
| Properties (P1)–(P3) (Section 2.2) | `HasOrthogonalSeminorm`, `HasL2InterpBound`, `HasHsInterpBound`, `IsHsProjection` | `Defs.lean` |
| Section 2.3 (Weighted $H^s$ norm & Sobolev embedding) | `hsStarNorm`, `hsWeightedNorm`, `wInftyNormT_pred_le_two_mul_hsStarNorm` | `Defs.lean`, `PeriodicSobolev.lean` |
| Lemma 2.1 | `memPeriodicHs_advectiveStep`, `existsUnique_advectiveFixedPoint`, `bijective_approxChar_advectiveStep` | `AdvectiveStep.lean`, `AdvectiveStability.lean` |
| Eq. (2.21) (Advective fixed-point equation) | `IsAdvectiveFixedPoint`, `isAdvectiveFixedPoint_advectiveStep_of_lt`, `advectiveStep_eq_of_isAdvectiveFixedPoint_of_lt` | `Defs.lean`, `AdvectiveStep.lean` |
| Eq. (3.1) & Section 3.1 (Consistency estimates) | `truncationError`, `lpNormT_truncationError_le`, `sobolevSeminormT_truncationError_le`, `hsStarNorm_truncationError_le`, `hsWeightedNorm_truncationError_le` | `Defs.lean`, `Consistency.lean` |
| Sections 3.2 & 3.4 ($\mathcal{S}_{\Delta t}^{\mathrm{V}}$ stability) | `hsStarNorm_diffusiveStep_le`, `wInftyNormT_diffusiveStep_le`, `hsWeightedNorm_diffusiveStep_le`, `sqrt_lpNormT_sq_add_weighted_hsStarNorm_sq_le` | `PeriodicSobolev.lean` |
| Lemma 3.1 & Eq. (3.24) | `lpNormT_id_sub_interp_le_seminorm`, `hsStarNorm_interp_le` | `InterpolationOperators.lean` |
| Theorem 3.2 | `hsConvergence_estimate`, `hsConvergence_estimate_uniform` | `ConvergenceHs.lean` |
| Eq. (3.85) (Uniform $H^s$ stability bootstrap) | `hsConvergence_stability_bound` | `ConvergenceHs.lean` |
| Lemma 3.3 | `hsWeightedNorm_interp_le` | `InterpolationOperators.lean` |
| Theorem 3.4 | `weightedHsAndL2Convergence_estimate`, `weightedHsAndL2Convergence_estimate_uniform`, `hermite_convergence_estimate`, `spline_convergence_estimate` | `ConvergenceL2.lean` |
| Section 4 (Viscous Burgers benchmark) | `burgersExactSolution`, `burgersFlux`, `isDiffusiveConservationSolution_burgersFlux`, `solutionBochnerRegularity_burgers`, `burgers_hyp_delta`, `burgers_hermite_O_hs_convergence`, `burgers_spline_O_hs_convergence` | `BurgersExactSolution.lean`, `ConvergenceL2.lean` |
| Appendix A (Faà di Bruno formula) | `bellPoly`, `iteratedDeriv_comp_eq_sum_bellJet`, `periodicIteratedDeriv_comp_eq_sum_periodicBellJet` | `Defs.lean`, `BellPolynomials.lean` |
| Lemma A.1 | `hsStarNorm_advectiveStep_le`, `lemma_s2_advective_stability` | `AdvectiveStability.lean` |
| Lemma A.2 | `MemPeriodicHs.comp_memWInftyR`, `hsStarNorm_comp_le`, `hsStarNorm_comp_sub_comp_le` | `CompositionEstimates.lean` |
| Lemma A.3 | `hsStarNorm_comp_approxChar_le`, `hsWeightedNorm_comp_approxChar_le` | `CharacteristicEstimates.lean` |
| Lemma A.4 | `hsStarNorm_comp_approxChar_sub_le`, `hsWeightedNorm_comp_approxChar_sub_le` | `CharacteristicPerturbation.lean` |

## Formalization Notes

### Statement and Definition Notes for `arXiv:2508.03455v2`

- **Source paper**: Haruki Takemura, *"Error estimates of fully semi-Lagrangian schemes for diffusive conservation laws"* (`arXiv:2508.03455v2`, 2025-09-22; compiled source `FSL_main.tex`).

This section records minor statement and definition discrepancies identified in `arXiv:2508.03455v2` during formalization, each paired with a compiling counterexample on canonical carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2508_03455/ErrataCounterexamples.lean) and the corresponding repaired formulation proved in the Lean development, followed by brief notes on proof-internal typographical slips bypassed cleanly in the Lean proofs.

### 1. Statement and Definition Discrepancies (with Counterexamples)

### 1.1 Reversed operator composition order in Eqs. (2.2) and (2.7)

- **Source location**: `FSL_main.tex`, Section 2.1 (Eq. (2.2), line 107) and Section 2.2 (Eq. (2.7), line 139) of `arXiv:2508.03455v2`.
- **Discrepancy**: The functional reformulations print
  $$u_h^n = \mathcal{I}_h \left[ \mathcal{S}_{\Delta t}^{\mathrm{V}} (\mathcal{S}_{\Delta t}^{\mathrm{A}} u_h^{n-1}) \right],$$
  applying the advective step $\mathcal{S}_{\Delta t}^{\mathrm{A}}$ first and the diffusive step $\mathcal{S}_{\Delta t}^{\mathrm{V}}$ second. This reverses the composition order used everywhere else in the paper: the grid formulation Eq. (1.2) (lines 67–68), the truncation error Eq. (3.1) (line 260), the prose summary in Section 3.2 (line 358), the error splitting in the proof of Theorem 3.2 (lines 443–447), and the proofs of Theorems 3.2 and 3.4 all use
  $$u_h^n = \mathcal{I}_h \left[ \mathcal{S}_{\Delta t}^{\mathrm{A}} (\mathcal{S}_{\Delta t}^{\mathrm{V}} u_h^{n-1}) \right].$$
  In general, $\mathcal{S}_{\Delta t}^{\mathrm{V}}$ and $\mathcal{S}_{\Delta t}^{\mathrm{A}}$ do not commute for nonconstant fluxes $f$.
- **Counterexample**: `erratum_reversed_operator_order` in [`ErrataCounterexamples.lean`](Papers/arxiv_2508_03455/ErrataCounterexamples.lean) exhibits `Ih = id` (satisfying `Ih v = v`), $\nu = 1$, $\Delta t = 1/32$, $f(\xi) = \sin \xi + 1$, and $v(x) = \cos(2\pi x) \in H^2(\mathbb{T})$ with both $\Delta t < \mathrm{advectiveThreshold}\ f\ v$ and $\Delta t < \mathrm{advectiveThreshold}\ f\ (\mathcal{S}_{\Delta t}^{\mathrm{V}} v)$, showing `printedSemiLagrangianStep id 1 (1 / 32) erratumReversedF erratumReversedV ≠ semiLagrangianIter id 1 (1 / 32) erratumReversedF erratumReversedV 1` (since `diffusiveStep 1 (1 / 32) v = 0`, whereas `printedSemiLagrangianStep` evaluates at nonzero points $\pm 1/4$).
- **Repaired formulation**: `semiLagrangianIter` in [`Defs.lean`](Papers/arxiv_2508_03455/Defs.lean) uses $\mathcal{I}_h(\mathcal{S}_{\Delta t}^{\mathrm{A}}(\mathcal{S}_{\Delta t}^{\mathrm{V}} u_h^{n-1}))$, and `isGridSemiLagrangianSeq_of_semiLagrangianIter` / `tildeIh_eq_semiLagrangianIter_of_isGridSemiLagrangianSeq` in [`InterpolationOperators.lean`](Papers/arxiv_2508_03455/InterpolationOperators.lean) establish exact equivalence with Eq. (1.2).

### 1.2 Numerator time-level index in Eqs. (2.8)–(2.9)

- **Source location**: `FSL_main.tex`, Section 2.2 (Eqs. (2.8)–(2.9), lines 146–147) of `arXiv:2508.03455v2`.
- **Discrepancy**: In the second equation of Eqs. (2.8)–(2.9), the printed numerator of $v_m^n = \partial_x u_h^n(x_m)$ uses $\tilde{\mathcal{I}}_h^{\mathrm{H3}}[\tilde{U}^n]$ at time level $n$ instead of $\tilde{\mathcal{I}}_h^{\mathrm{H3}}[\tilde{U}^{n-1}]$ at time level $n - 1$, whereas the denominator on line 147 correctly uses $\tilde{U}^{n-1}$. Differentiating the corrected Eq. (2.7) step $u_h^n = \mathcal{I}_h^{\mathrm{H}}(\mathcal{S}_{\Delta t}^{\mathrm{A}}(\mathcal{S}_{\Delta t}^{\mathrm{V}} u_h^{n-1}))$ gives $\partial_x \mathcal{S}_{\Delta t}^{\mathrm{V}} u_h^{n-1}$ in the numerator, i.e., $\tilde{U}^{n-1}$.
- **Counterexample**: `erratum_hermite_grid_numerator` in [`ErrataCounterexamples.lean`](Papers/arxiv_2508_03455/ErrataCounterexamples.lean) constructs a uniform 2-cell periodic mesh ($h = 1/2$), $\nu = 1$, $\Delta t = 1/72$, $f = \sin$, and the cubic Hermite interpolant $u^{n-1} = \mathcal{I}_h^{\mathrm{H}}(\sin(2\pi \cdot)) \in V_h^{1,3}$ (`erratumGridUPrev`, fixed by `periodicHermiteInterp mesh 2`), showing that the true cubic Hermite nodal slope $v_1^n = (2\pi/3)/(1 + \pi/108)$ disagrees with the printed $\tilde{U}^n$-numerator ratio $(2\pi/9)/((1 - \pi/108)(1 + \pi/108))$.
- **Repaired formulation**: `cubicHermite_grid_equations` in [`ConvergenceL2.lean`](Papers/arxiv_2508_03455/ConvergenceL2.lean) proves the exact nodal value and derivative identities using `periodicDeriv uPrev` ($\tilde{U}^{n-1}$) in both numerator and denominator.

### 1.3 Omitted projection hypotheses (`IsHsProjection`) in `(P1)`–`(P3)`, Eq. (3.24), Lemma 3.1, and Lemma 3.3

- **Source location**: `FSL_main.tex`, Section 2.2 (lines 151–166) and Sections 3.2, 3.4 (Lemma 3.1, lines 371–408; Lemma 3.3, lines 656–679) of `arXiv:2508.03455v2`.
- **Discrepancy**: In the proof of Lemma 3.1 (lines 388–391, Eq. (3.24)), substituting $v = (I - \mathcal{I}_h)w$ into `(P2)` yields $\|(I - \mathcal{I}_h) w\|_{0,2} \le C_s h^s |(I - \mathcal{I}_h) w|_{s,2}$ only if $(I - \mathcal{I}_h)^2 = I - \mathcal{I}_h$, i.e., if $\mathcal{I}_h$ is idempotent on $H^s(\mathbb{T})$. Linearity of $\mathcal{I}_h$ on $H^s(\mathbb{T})$ is similarly required in `(P1)`'s orthogonal decomposition and the error splittings in the proofs of Theorems 3.2 and 3.4. Additionally, line 372 of Lemma 3.1 prints a typographical inequality reversal $s \le 2$ (the stability argument applies for all $s \ge 1$). Note that `arXiv:2508.03455v2` already corrects the norm in Lemma 3.3 (line 659) to $\|\cdot\|_{s,2,\Delta}$, so `hsWeightedNorm_interp_le` matches Lemma 3.3 directly once `IsHsProjection` is included.
- **Counterexample**: `erratum_missing_projection_lemma_2` in [`ErrataCounterexamples.lean`](Papers/arxiv_2508_03455/ErrataCounterexamples.lean) constructs the non-idempotent operator $\mathcal{I}_h v(x) = v(x) + h^2 \int_0^1 \cos(2\pi t) \partial_x^2 v(t)\, dt$ (`erratumNonProjIh`), verifies that it maps $H^2(\mathbb{T}) \to H^2(\mathbb{T})$ (`memPeriodicHs_erratumNonProjIh`), is $H^2(\mathbb{T})$-linear (`linear_erratumNonProjIh`), and satisfies both `(P1)` (`HasOrthogonalSeminorm 2`) and `(P2)` (`HasL2InterpBound 2 h 1`), and proves on $v(x) = 1 - 10^{-4}\cos(2\pi x)$ ($h = 1/100$, $\Delta t = 10^{-9}$, $C_{\Delta 1} = 10$) that Eq. (3.24), Lemma 3.1, and the $\|\cdot\|_{2,2,\Delta}$ conclusion of Lemma 3.3 all fail simultaneously.
- **Repaired formulation**: [`Defs.lean`](Papers/arxiv_2508_03455/Defs.lean) provides `IsHsProjection s Ih` (linearity and idempotence on $H^s(\mathbb{T})$), which is verified for both `periodicHermiteInterp` and `periodicSplineInterp` (for all $s \ge 1$) and included alongside `(P1)`–`(P3)` in [`InterpolationOperators.lean`](Papers/arxiv_2508_03455/InterpolationOperators.lean), [`ConvergenceHs.lean`](Papers/arxiv_2508_03455/ConvergenceHs.lean), and [`ConvergenceL2.lean`](Papers/arxiv_2508_03455/ConvergenceL2.lean).

### 2. Proof-Internal Typographical Notes

The following typographical slips appear only inside intermediate prose derivations in `FSL_main.tex` (`arXiv:2508.03455v2`); all corresponding theorem and lemma conclusions (Section 3.1 consistency bounds, Theorems 3.2 and 3.4, and Lemmas A.3 and A.4) hold as stated and are proved cleanly in Lean:

- **Consistency decomposition (Section 3.1, lines 274–305)**: The intermediate display omits $f \circ$ in the prose on line 274, reverses the sign of $\tau_{h1}^n$ (and writes $t'$ vs $\Delta t - t'$ on line 291), omits $f$ in $\tau_{h2}^n$ (and $f'$ on line 304), reverses the sign and prints coefficients $1/3, 6\nu$ (instead of $1/6, \nu$) in $\tau_{h3}^n$, and prints $-\Delta t/6$ and $z^3$ (instead of $-\Delta t/12$ and $(b-z)^3$) in $\tau_{h4\pm}^n$. [`Consistency.lean`](Papers/arxiv_2508_03455/Consistency.lean) proves the exact fourth-order Taylor identity `truncationError_decomp` and derives the $L^2(\mathbb{T})$, $|\cdot|_{s,2}$, $\|\cdot\|_{s,2,*}$, and $\|\cdot\|_{s,2,\Delta}$ consistency bounds without modification.
- **Section 3.3 proof typos**: Line 556 prints $\rho_h^n$ in place of $\eta_h^n$; line 576 drops $(C_{\Delta 2}^2 + C_{\Delta 2})$ from the preceding display and absorbs $\Delta t^3$ into $\Delta t^{1+\varepsilon}$ (requiring $\min(\varepsilon, 2)$ when $\varepsilon > 2$); line 595 (Eq. (3.85)) compares against $2\sup \|u(t)\|$ without accounting for the degenerate case $u \equiv 0$ (resolved cleanly in `hsConvergence_stability_bound` using $M + 1$ in place of $M$).
- **Appendix A typos**: Line 1115 prints $\mathcal{A}_{s,l}$ instead of $\mathcal{A}_{l,k}$; line 1420 (Lemma A.3) truncates `$h^{2s} / \Delta t \le C_{\Delta 1}$`; line 1441 prints $v$ in place of $w$; lines 1513 and 1517 (proof of Lemma A.4) repeat $w_1$ and omit $\Delta t$. Each corresponding lemma is formalized with its exact sound statement and proof in [`CharacteristicEstimates.lean`](Papers/arxiv_2508_03455/CharacteristicEstimates.lean) and [`CharacteristicPerturbation.lean`](Papers/arxiv_2508_03455/CharacteristicPerturbation.lean).
