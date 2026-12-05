# Neural Operators for Adaptive Control of Traffic Flow Models

Lean 4 formalization of Kaijing Lyu, Junmin Wang, Yihuai Zhang, and Huan Yu, *"Neural Operators for Adaptive Control of Traffic Flow Models"* (`arXiv:2505.07353v1`, DOI: `10.1016/j.ifacol.2025.08.059`).

## Source & Attribution

- **Title**: *Neural Operators for Adaptive Control of Traffic Flow Models*
- **Author(s)**: Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
- **Copyright**: Copyright © 2025 Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.07353 (`arXiv:2505.07353v1`); DOI: https://doi.org/10.1016/j.ifacol.2025.08.059
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, lemmas, and theorems in `IFAC_TrafficFlow.tex` (`arXiv:2505.07353v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering:

1. **ARZ traffic model and adaptive backstepping formulation (§2)**: Aw–Rascle–Zhang congested traffic parameters, Greenshields equilibrium velocity-density relation, linearized 2×2 hyperbolic PDE plant in Riemann coordinates, passive identifier with projection update law, Goursat-form backstepping kernel PDE on the canonical triangle `BacksteppingKernel.backsteppingTriangle`, invertible backstepping transformation `T` / `T⁻¹`, and target systems.
2. **Kernel well-posedness and neural-operator approximation (§3)**: Existence, uniqueness, `C¹(𝒯)` regularity, uniform `K̄` / `L̄` bounds, Lipschitz continuity of `c ↦ (K^u, K^v)`, time-differentiability, and Schur `L¹ → L²` bounds for `K^u_t, K^v_t` (Lemma 3.1); DeepONet universal approximation theorem recalled from `PaperLib.NumericalAnalysis.DeepOperator.UniversalApproximation` (Theorem 3.2); and uniform DeepONet approximation of the backstepping kernel operator on compact subsets of `C([0, 1])`, together with Arzelà–Ascoli compactness of bounded Lipschitz parameter balls (Theorem 3.3).
3. **Closed-loop stabilization under approximate neural-operator feedback (§4)**: Target-system Lyapunov dissipation for `V = V₁ + a V₂` (using the weighted error functional `V₃` with weight `p = (λ r² + 1) / μ` and Krstić–Kokotović–Kanellakopoulos Lemma B.6 integrating-factor/Barbalat bounds), spatial `L²` and pointwise `L∞` `L₂ ∩ L∞` boundedness and asymptotic regulation to `0` for `u, v, û, v̂` via static backstepping and cascaded transport characteristics, global stability estimate `S(t) ≤ 2 (k₂ / k₁) θ₂ S(0) exp(θ₁ k₂ S(0))` (Theorem 4.1), and an unconditional non-degenerate closed-loop solution witness (`theorem_3_nonvacuity`).

Section 5 (`IFAC_TrafficFlow.tex`) consists of numerical simulations, plots, and empirical runtime tables and carries no formal theorem statements.

## Statement-to-Declaration Map

All public declarations live in `namespace Papers.arxiv_2505_07353` and are re-exported by `Papers/arxiv_2505_07353.lean`.

| Source Item (`IFAC_TrafficFlow.tex`) | Lean Declaration | Module |
|---|---|---|
| ARZ model, plant, identifier, projection, kernel PDE, Lyapunov functionals (§2, Eqs. (1)–(27); §4, Eqs. (43), (48)–(50), (76)) | `ARZParams`, `SystemParams`, `projOp`, `IsKernelPDESol`, `backsteppingT`, `approxControlU`, `ClosedLoopSol`, `lyapV1`, `lyapV2`, `lyapV`, `lyapV3`, `stateNormS` | `Papers/arxiv_2505_07353/Defs.lean` |
| Kernel PDE Volterra reduction, `C¹` well-posedness, `K̄` / `L̄` bounds, inverse `T⁻¹` (§2–§3, Eqs. (21)–(26)) | `kernelKu`, `kernelKv`, `isKernelPDESol_kernelKu_kernelKv`, `IsKernelPDESol.eqOn`, `abs_kernelKu_le`, `abs_kernelKv_le`, `kernelKu_sub_le`, `kernelKv_sub_le`, `backsteppingTInv_backsteppingT` | `Papers/arxiv_2505_07353/KernelPDE.lean` |
| Time derivatives `K^u_t`, `K^v_t` of backstepping kernels | `kernelKu_t`, `kernelKv_t`, `hasDerivWithinAt_kernelKu_t`, `hasDerivWithinAt_kernelKv_t` | `Papers/arxiv_2505_07353/KernelPDETime.lean` |
| **Lemma 3.1** (§3, Eqs. (32)–(35)) | `lemma_1_kernel_wellposedness`, `lemma_1_kernel_time_schur_isL2InTime` | `Papers/arxiv_2505_07353/KernelTimeBounds.lean`, `Papers/arxiv_2505_07353/Stabilization.lean` |
| **Theorem 3.2** (§3, Eqs. (36)–(37)) | `theorem_1_deeponet_universal_approx` | `Papers/arxiv_2505_07353/NeuralOperator.lean` |
| Operator `K` (Eq. (38)) & **Theorem 3.3** (§3) | `kernelOperator`, `continuous_kernelPairMap`, `theorem_2_kernel_deeponet_approx`, `isCompact_bounded_lipschitz_unitInterval` | `Papers/arxiv_2505_07353/NeuralOperator.lean` |
| Scalar Lemma B.6, error-system `V₃` dissipation, `ĉ_t` `L¹`-squared integrability (§2 & §4, Eqs. (15)–(19), (76)–(78)) | `lyapunov_integrating_factor_bound`, `lyapunov_isL1InTime`, `lyapunov_isLinfInTime`, `lyapunov_tendsto_zero`, `window_sup_integrable_of_deriv_le`, `lyapV3_deriv_le`, `lyapV3_le_zero`, `lyapV3_integrals_le`, `cHat_t_L1_sq_integrable_le` | `Papers/arxiv_2505_07353/LyapunovCore.lean` |
| Adaptive and static backstepping target PDEs (§2 & §4, Eqs. (28)–(31), (44)–(47), (67)–(70)) | `backsteppingT_c1_pde`, `adaptiveTarget_c1_pde`, `staticTarget_c1_pde` | `Papers/arxiv_2505_07353/TargetSystem.lean` |
| Error `L² → 0`, cascaded transport characteristic formulas & pointwise error regulation (§4, Eqs. (71)–(75)) | `error_L2_tendsto_zero`, `transport_beta_eq`, `transport_alpha_eq_of_beta`, `error_Linf_regulation` | `Papers/arxiv_2505_07353/TransportReg.lean` |
| Target-system `V` Lyapunov dissipation & `L² ∩ L∞` state bounds (§4, Theorem 4.1 Part A) | `approxEpsZero`, `lyapTheta1`, `lyapTheta2`, `target_lyapV_deriv_le`, `target_lyapV_properties`, `state_L2_in_L2_cap_Linf` | `Papers/arxiv_2505_07353/TargetLyapunov.lean` |
| **Theorem 4.1** (§4, Eqs. (39)–(43)) & non-degenerate witness | `state_Linf_regulation`, `lyapV4_norm_equiv`, `global_stability_estimate`, `theorem_3_stabilization`, `theorem_3_nonvacuity` | `Papers/arxiv_2505_07353/Stabilization.lean`, `Papers/arxiv_2505_07353/Witness.lean` |

## Formalization Notes

To make all statements and proofs fully rigorous in Lean 4, the following clarifications and minor repairs were incorporated relative to `IFAC_TrafficFlow.tex`:

1. **Compactness and `C(𝒯, ℝ²)` regularity in Theorem 3.3 (`theorem_2_kernel_deeponet_approx`)**: The source statement omits the compactness hypothesis needed to apply the DeepONet universal approximation theorem (Theorem 3.2) and states uniform approximation over all of `C¹([0, 1])` with `(C¹(𝒯))²` output. In `theorem_2_kernel_deeponet_approx` (`Papers/arxiv_2505_07353/NeuralOperator.lean`), we make compactness explicit via `hU : IsCompact U` for `U ⊆ C([0, 1], ℝ)`—supplemented by `isCompact_bounded_lipschitz_unitInterval`, which proves Arzelà–Ascoli compactness for bounded Lipschitz parameter sets—and prove uniform `C(𝒯, ℝ²)` approximation via `continuous_kernelPairMap`.
2. **Two-sided parameter bounds, weighted `V₃`, and `ClosedLoopSol` / `happrox` formulation in Theorem 4.1 (`theorem_3_stabilization`)**:
   - The source text states one-sided bounds `c(x) ≤ c̄` and `ĉ₀ ≤ c̄`; since the projection operator projects onto `[-c̄, c̄]` and the ARZ coupling `c(x)` is negative, `ClosedLoopSol` (`Papers/arxiv_2505_07353/Defs.lean`) uses the two-sided bounds `|c x| ≤ P.cBar` and `|cHat x t| ≤ P.cBar`.
   - In Eq. (76), the unweighted identifier-error Lyapunov functional `V₃` produces a boundary term `-(μ - λ r²) e²(0, t)` in Eq. (77), which can fail to be non-positive when `μ < λ r²`. In `lyapV3` (`Papers/arxiv_2505_07353/Defs.lean`), we include the positive weight `p = (λ r² + 1) / μ` (`lyapV3Weight` in `Papers/arxiv_2505_07353/LyapunovCore.lean`) on the `ε` and `c̃` terms, ensuring unconditional boundary dissipation while preserving norm equivalence with `S(t)`.
   - Because classical closed-loop PDE well-posedness and uniform-in-time spatial Lipschitzness of `ĉ` are not established in the source paper, `theorem_3_stabilization` (`Papers/arxiv_2505_07353/Stabilization.lean`) is formalized over an a priori classical closed-loop solution `ClosedLoopSol` satisfying a direct boundary-kernel approximation accuracy hypothesis `happrox` with tolerance `ε ∈ (0, ε₀)`. Unconditional joint non-vacuity of these hypotheses is verified in `theorem_3_nonvacuity` (`Papers/arxiv_2505_07353/Stabilization.lean`, `Papers/arxiv_2505_07353/Witness.lean`) via an explicit analytic `C¹` closed-loop solution with `S(0) > 0`.
3. **Time-regularity and Schur `L²` bounds in Lemma 3.1 (`lemma_1_kernel_wellposedness`, `lemma_1_kernel_time_schur_isL2InTime`)**: The source lemma leaves the time-regularity of `ĉ` implicit and writes `‖K^u_t(x, ξ, t)‖, ‖K^v_t(x, ξ, t)‖ ∈ L₂` without specifying the spatial operator norm or time domain. In `lemma_1_kernel_wellposedness` (`Papers/arxiv_2505_07353/KernelTimeBounds.lean`), we specify `C¹` space-time regularity of `ĉ` via `IsC1OnStrip` on `[0, 1] × [0, ∞)` and prove time-differentiability (`HasDerivWithinAt`) together with Schur `L¹ → L²([0, 1])` operator bounds controlled by `∫₀¹ |ĉ_t(s, t)| ds`; `lemma_1_kernel_time_schur_isL2InTime` (`Papers/arxiv_2505_07353/Stabilization.lean`) then proves `IsL2InTime` integrability of this Schur factor for any `ClosedLoopSol`.
