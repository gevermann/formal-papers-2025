module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Reynolds, Sylvia Amihere, Dashon
   Mitchell, Vu Thai Luan, "Efficient and Flexible Multirate Temporal Adaptivity",
   arXiv:2510.14964v2, https://arxiv.org/abs/2510.14964v2. Original paper copyright (c) 2025-2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2510_14964.Controllers
public import Papers.arxiv_2510_14964.FastErrorEstimation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stepsize-Tolerance (`H-Tol`) Control and Accumulated Fast Error Analysis

Formalization of Section 3.3 (*Stepsize-tolerance (`H-Tol`) Control*, Lemma 3.1 and its accumulated
fast error bounds), multi-stage explicit Runge–Kutta counterexamples and sharp repairs for the
proof's one-step Lipschitz estimate, and the three-controller `H-Tol` step attempt architecture
from Reynolds, Amihere, Mitchell, and Luan, *Efficient and Flexible Multirate Temporal Adaptivity*
(`arXiv:2510.14964v2`), under standard Lean axioms.

## Main declarations

- **Accumulated fast error bounds** (`Papers.arxiv_2510_14964`):
  - `lipschitz_add_forcing`, `lipschitz_stageForcing`, `lipschitz_embedForcing`: state-Lipschitz
    invariance under time-dependent MRI forcing shifts.
  - `accumulatedFastError_bound_of_hasNonautoLipschitz`,
    `accumulatedFastError_bound_of_hasNonautoLipschitz_strict`: one-step accumulated fast error
    bound with `χ_i = Real.exp (Λ * (θF - θ₀))`.
  - `accumulatedFastError_bound_forwardEuler`, `accumulatedFastError_bound_explicitRK`:
    Forward Euler (`χ_i = Real.exp (L_f * (θF - θ₀))`) and `r`-stage explicit RK
    (`L_Ψ = T.weightNorm * L_f * (1 + (θF - θ₀) * T.rowSumNorm * L_f) ^ (r - 1)`) bounds.
  - `accumulatedFastError_mri_sum_le`, `accumulatedFastError_mri_sup_le`,
    `accumulatedFastError_mri_sum_le_of_isNormalized`,
    `accumulatedFastError_mri_sup_le_of_isNormalized`, `accumulatedFastError_mri_explicitRK_bound`,
    `eulerMRI2Method_sum_stageLength`, `merk21Method_sum_stageLength`,
    `merk32Method_sum_stageLength`, `fastError_bounds_of_div_eq_tolfac`,
    `additiveFastError_le_of_min_substep`, `additiveFastError_le_of_step_bound`,
    `fastError_bounds_of_substep_le_tolfac`: multi-stage bounds and `FastErrorEstimation` bridges.
- **One-step Lipschitz counterexamples and sharp RK repair** (`Papers.arxiv_2510_14964`):
  - `erratum2_heun_oneStep_lipschitz_counterexample`: refutation of `L_{Φ_{h_m}} = 1 + h_m L_f`
    via `heunTableau` (`5 / 2 > 2`).
  - `tableauCounter`, `erratum2FFast`, `erratum2VExact`, `erratum2_global_bound_counterexample`,
    `erratum2_repair_sharp_bound`: explicit 2-stage order-2 RK counterexample (`31 / 20 >
    2 * exp 2 / 10`) and sharp RK repair (`L_Ψ = 170 / 9`).
- **`H-Tol` three-controller architecture and witness** (`Papers.arxiv_2510_14964`):
  - `htolNextTolfac`, `htolNextTolfac_order_zero_cancel`, `MRIStepAttemptHTol`,
    `stepAttemptHTol`, `stepAttemptHTol_nextTolfac_pos`, `stepAttemptHTol_tolfac_passed_to_fast`,
    `stepAttemptHTol_congr_at_tolfac`, `stepAttemptHTol_indep_ctrlSlow`,
    `htolEulerInnerSolve`, `stepAttemptHTol_merk21_linear_witness`.

## Source correspondence

- Section 3.3 (`main.tex`, lines 308–418):
  - Lemma 3.1 and accumulated fast error bounds (lines 314–387):
    `accumulatedFastError_bound_*`, `accumulatedFastError_mri_*`.
  - Order-0 controller `C^{s,Tol}` (lines 392–399) and step algorithm (lines 400–415):
    `htolNextTolfac`, `stepAttemptHTol`, `stepAttemptHTol_merk21_linear_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2510_14964

open NumericalAnalysis

/-! ### Section 3.3 (Lemma 3.1): Accumulated Fast Error Bounds -/

section AccumulatedFastError

section ForcingLipschitz

/-- Adding a purely time-dependent forcing term `r : ℝ → E` preserves uniform Lipschitz continuity
in the state argument `u`. -/
theorem lipschitz_add_forcing {E : Type*} [NormedAddCommGroup E] {fFast : ℝ → E → E}
    (r : ℝ → E) {L_f : ℝ} (hf : ∀ θ : ℝ, ∀ u w : E, ‖fFast θ u - fFast θ w‖ ≤ L_f * ‖u - w‖)
    (θ : ℝ) (u w : E) :
    ‖(fFast θ u + r θ) - (fFast θ w + r θ)‖ ≤ L_f * ‖u - w‖ := by
  rw [add_sub_add_right_eq_sub]
  exact hf θ u w

/-- Specialization of `lipschitz_add_forcing` to an MRI method's stage forcing
`M.stageForcing fSlow t_n H Y i`. -/
theorem lipschitz_stageForcing {s K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ExplicitMRIMethod s K) (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (Y : Fin s → E)
    (i : Fin s) {L_f : ℝ} (hf : ∀ θ : ℝ, ∀ u w : E, ‖fFast θ u - fFast θ w‖ ≤ L_f * ‖u - w‖)
    (θ : ℝ) (u w : E) :
    ‖(fFast θ u + M.stageForcing fSlow t_n H Y i θ) -
        (fFast θ w + M.stageForcing fSlow t_n H Y i θ)‖ ≤ L_f * ‖u - w‖ :=
  lipschitz_add_forcing (M.stageForcing fSlow t_n H Y i) hf θ u w

/-- Specialization of `lipschitz_add_forcing` to an MRI method's embedded forcing
`M.embedForcing fSlow t_n H Y`. -/
theorem lipschitz_embedForcing {s K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ExplicitMRIMethod s K) (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (Y : Fin s → E)
    {L_f : ℝ} (hf : ∀ θ : ℝ, ∀ u w : E, ‖fFast θ u - fFast θ w‖ ≤ L_f * ‖u - w‖)
    (θ : ℝ) (u w : E) :
    ‖(fFast θ u + M.embedForcing fSlow t_n H Y θ) -
        (fFast θ w + M.embedForcing fSlow t_n H Y θ)‖ ≤ L_f * ‖u - w‖ :=
  lipschitz_add_forcing (M.embedForcing fSlow t_n H Y) hf θ u w

end ForcingLipschitz

private lemma grid_start_le_end_of_succ {θ : ℕ → ℝ} {M : ℕ}
    (hmono : ∀ m < M, θ m ≤ θ (m + 1)) : θ 0 ≤ θ M := by
  induction M with
  | zero => exact le_rfl
  | succ k ih =>
    exact (ih (fun m hm ↦ hmono m (Nat.lt_succ_of_lt hm))).trans (hmono k (Nat.lt_succ_self k))

private lemma exp_grid_mul_le_interval {Λ tolfac θ₀ θF θ_start θ_end : ℝ} (hΛ : 0 ≤ Λ)
    (htolfac : 0 ≤ tolfac) (hθ₀ : θ₀ ≤ θ_start) (hθF : θ_end ≤ θF) (hse : θ_start ≤ θ_end) :
    Real.exp (Λ * (θ_end - θ_start)) * (θ_end - θ_start) * tolfac ≤
      Real.exp (Λ * (θF - θ₀)) * (θF - θ₀) * tolfac := by
  have hdiff : θ_end - θ_start ≤ θF - θ₀ := sub_le_sub hθF hθ₀
  have hse_nn : 0 ≤ θ_end - θ_start := sub_nonneg.mpr hse
  have hexp : Real.exp (Λ * (θ_end - θ_start)) ≤ Real.exp (Λ * (θF - θ₀)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff hΛ)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hexp hdiff hse_nn (Real.exp_pos _).le) htolfac

section OneStepAccumulatedError

/-- Accumulated fast error bound for any `HasNonautoLipschitzIncrement` one-step inner solver:
if `Φ` has non-autonomous increment Lipschitz constant `Λ ≥ 0` on `[θ₀, θF]` with `Φ t 0 u = u`,
the monotone grid satisfies `θ₀ ≤ θ 0 ≤ ... ≤ θ M ≤ θF`, and each local truncation error is at most
`(θ (k + 1) - θ k) * tolfac`, then for all `m ≤ M`,
`‖nonautoVariableRollout Φ θ (v_i (θ 0)) m - v_i (θ m)‖ ≤ χ_i * (θF - θ₀) * tolfac`
with `χ_i = Real.exp (Λ * (θF - θ₀))` independent of `tolfac`. -/
theorem accumulatedFastError_bound_of_hasNonautoLipschitz {E : Type*} [NormedAddCommGroup E]
    {Φ : ℝ → ℝ → E → E} {v_i : ℝ → E} {θ : ℕ → ℝ} {M : ℕ} {θ₀ θF Λ tolfac : ℝ}
    (hΦ : HasNonautoLipschitzIncrement Φ θ₀ θF Λ)
    (hzero : ∀ t ∈ Set.Icc θ₀ θF, ∀ u : E, Φ t 0 u = u)
    (hΛ : 0 ≤ Λ) (htolfac : 0 ≤ tolfac)
    (hθ₀ : θ₀ ≤ θ 0) (hθF : θ M ≤ θF) (hmono : ∀ m < M, θ m ≤ θ (m + 1))
    (hloc : ∀ k < M,
      ‖nonautoLocalError Φ v_i (θ k) (θ (k + 1) - θ k)‖ ≤ (θ (k + 1) - θ k) * tolfac)
    {m : ℕ} (hm : m ≤ M) :
    let χ_i : ℝ := Real.exp (Λ * (θF - θ₀))
    ‖nonautoVariableRollout Φ θ (v_i (θ 0)) m - v_i (θ m)‖ ≤ χ_i * (θF - θ₀) * tolfac := by
  intro χ_i
  exact (norm_nonautoVariableRollout_sub_le_of_hasNonautoLipschitz_of_zero_step
    hΦ hzero hΛ htolfac hθ₀ hθF hmono hloc hm).trans
    (exp_grid_mul_le_interval hΛ htolfac hθ₀ hθF (grid_start_le_end_of_succ hmono))

/-- Strict-grid specialization of `accumulatedFastError_bound_of_hasNonautoLipschitz` requiring no
zero-step identity `Φ t 0 u = u` when `θ m < θ (m + 1)` for all `m < M`. -/
theorem accumulatedFastError_bound_of_hasNonautoLipschitz_strict {E : Type*}
    [NormedAddCommGroup E] {Φ : ℝ → ℝ → E → E} {v_i : ℝ → E} {θ : ℕ → ℝ} {M : ℕ}
    {θ₀ θF Λ tolfac : ℝ} (hΦ : HasNonautoLipschitzIncrement Φ θ₀ θF Λ)
    (hΛ : 0 ≤ Λ) (htolfac : 0 ≤ tolfac) (hθ₀ : θ₀ ≤ θ 0) (hθF : θ M ≤ θF)
    (hstrict : ∀ m < M, θ m < θ (m + 1))
    (hloc : ∀ k < M,
      ‖nonautoLocalError Φ v_i (θ k) (θ (k + 1) - θ k)‖ ≤ (θ (k + 1) - θ k) * tolfac)
    {m : ℕ} (hm : m ≤ M) :
    let χ_i : ℝ := Real.exp (Λ * (θF - θ₀))
    ‖nonautoVariableRollout Φ θ (v_i (θ 0)) m - v_i (θ m)‖ ≤ χ_i * (θF - θ₀) * tolfac := by
  intro χ_i
  have hmono : ∀ k < M, θ k ≤ θ (k + 1) := fun k hk ↦ (hstrict k hk).le
  exact (norm_nonautoVariableRollout_sub_le_of_hasNonautoLipschitz
    hΦ hΛ htolfac hθ₀ hθF hstrict hloc hm).trans
    (exp_grid_mul_le_interval hΛ htolfac hθ₀ hθF (grid_start_le_end_of_succ hmono))

private lemma hasNonautoLipschitzIncrement_forwardEuler_add_forcing {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (fFast : ℝ → E → E) (r_i : ℝ → E) {L_f : ℝ}
    (hf : ∀ θ : ℝ, ∀ u w : E, ‖fFast θ u - fFast θ w‖ ≤ L_f * ‖u - w‖)
    (hL : 0 ≤ L_f) (θ₀ θF : ℝ) :
    HasNonautoLipschitzIncrement
      (forwardEulerTableau.explicitStepNonauto (fun θ u ↦ fFast θ u + r_i θ)) θ₀ θF L_f :=
  ButcherTableau.hasNonautoLipschitzIncrement_forwardEuler_explicitStepNonauto
    (lipschitz_add_forcing r_i hf) hL θ₀ θF

/-- Forward Euler inner-solver specialization: when `fFast` is `L_f`-Lipschitz in `u` uniformly
in `θ` (`0 ≤ L_f`), `fun θ u ↦ fFast θ u + r_i θ` has the same Lipschitz constant `L_f`, giving
the literal amplification constant `χ_i = Real.exp (L_f * (θF - θ₀))` independent of `tolfac`. -/
theorem accumulatedFastError_bound_forwardEuler {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (fFast : ℝ → E → E) (r_i : ℝ → E) {v_i : ℝ → E} {θ : ℕ → ℝ} {M : ℕ}
    {L_f θ₀ θF tolfac : ℝ}
    (hf : ∀ t : ℝ, ∀ u w : E, ‖fFast t u - fFast t w‖ ≤ L_f * ‖u - w‖)
    (hL : 0 ≤ L_f) (htolfac : 0 ≤ tolfac) (hθ₀ : θ₀ ≤ θ 0) (hθF : θ M ≤ θF)
    (hmono : ∀ m < M, θ m ≤ θ (m + 1))
    (hloc : ∀ k < M,
      ‖nonautoLocalError
        (forwardEulerTableau.explicitStepNonauto (fun θ u ↦ fFast θ u + r_i θ))
        v_i (θ k) (θ (k + 1) - θ k)‖ ≤ (θ (k + 1) - θ k) * tolfac)
    {m : ℕ} (hm : m ≤ M) :
    let χ_i : ℝ := Real.exp (L_f * (θF - θ₀))
    ‖nonautoVariableRollout
        (forwardEulerTableau.explicitStepNonauto (fun θ u ↦ fFast θ u + r_i θ))
        θ (v_i (θ 0)) m - v_i (θ m)‖ ≤ χ_i * (θF - θ₀) * tolfac :=
  accumulatedFastError_bound_of_hasNonautoLipschitz
    (hasNonautoLipschitzIncrement_forwardEuler_add_forcing fFast r_i hf hL θ₀ θF)
    (fun t _ u ↦ forwardEulerTableau.explicitStepNonauto_zero_step _ t u)
    hL htolfac hθ₀ hθF hmono hloc hm

/-- General `r`-stage explicit Runge–Kutta inner-solver bound for
`T.explicitStepNonauto (fun θ u ↦ fFast θ u + r_i θ)`: when `fFast` is `L_f`-Lipschitz in `u`
uniformly in `θ` (`0 ≤ L_f`), the rollout error satisfies
`‖y_m - v_i(θ_m)‖ ≤ χ_i * (θF - θ₀) * tolfac` with `χ_i = Real.exp (L_Ψ * (θF - θ₀))`
independent of `tolfac` and
`L_Ψ = T.weightNorm * L_f * (1 + (θF - θ₀) * T.rowSumNorm * L_f) ^ (r - 1)`. -/
theorem accumulatedFastError_bound_explicitRK {r : ℕ} (T : ButcherTableau r) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (fFast : ℝ → E → E) (r_i : ℝ → E)
    {v_i : ℝ → E} {θ : ℕ → ℝ} {M : ℕ} {L_f θ₀ θF tolfac : ℝ}
    (hf : ∀ t : ℝ, ∀ u w : E, ‖fFast t u - fFast t w‖ ≤ L_f * ‖u - w‖)
    (hL : 0 ≤ L_f) (htolfac : 0 ≤ tolfac) (hθ₀ : θ₀ ≤ θ 0) (hθF : θ M ≤ θF)
    (hmono : ∀ m < M, θ m ≤ θ (m + 1))
    (hloc : ∀ k < M,
      ‖nonautoLocalError (T.explicitStepNonauto (fun θ u ↦ fFast θ u + r_i θ))
        v_i (θ k) (θ (k + 1) - θ k)‖ ≤ (θ (k + 1) - θ k) * tolfac)
    {m : ℕ} (hm : m ≤ M) :
    let L_Ψ : ℝ := T.weightNorm * L_f * (1 + (θF - θ₀) * T.rowSumNorm * L_f) ^ (r - 1)
    let χ_i : ℝ := Real.exp (L_Ψ * (θF - θ₀))
    ‖nonautoVariableRollout (T.explicitStepNonauto (fun θ u ↦ fFast θ u + r_i θ))
        θ (v_i (θ 0)) m - v_i (θ m)‖ ≤ χ_i * (θF - θ₀) * tolfac := by
  intro L_Ψ χ_i
  have hgrid := T.norm_nonautoVariableRollout_explicitStepNonauto_sub_le
    (lipschitz_add_forcing r_i hf) hL htolfac hθ₀ hθF hmono hloc hm
  have hse := grid_start_le_end_of_succ hmono
  have hθ_nn : 0 ≤ θF - θ₀ := sub_nonneg.mpr ((hθ₀.trans hse).trans hθF)
  have hLΨ : 0 ≤ L_Ψ := mul_nonneg (mul_nonneg T.weightNorm_nonneg hL)
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hθ_nn T.rowSumNorm_nonneg) hL))
      (r - 1))
  exact hgrid.trans (exp_grid_mul_le_interval hLΨ htolfac hθ₀ hθF hse)

end OneStepAccumulatedError

section MultiStageBounds

/-- Multi-stage additive fast error bound connected to `ExplicitMRIMethod`: if stage lengths are
nonnegative, sum to `c * H_n`, and each stage final error satisfies
`‖eEnd i‖ ≤ χ i * M.stageLength H_n i * tolfac`, then
`∑ i, ‖eEnd i‖ ≤ (c * sup'_i χ) * H_n * tolfac`. -/
theorem accumulatedFastError_mri_sum_le {s K : ℕ} (hs : 0 < s) (M : ExplicitMRIMethod s K)
    {E : Type*} [NormedAddCommGroup E] {H_n tolfac c : ℝ} {χ : Fin s → ℝ} {eEnd : Fin s → E}
    (htolfac : 0 ≤ tolfac) (hstage_nn : ∀ i : Fin s, 0 ≤ M.stageLength H_n i)
    (hsum_len : (∑ i : Fin s, M.stageLength H_n i) = c * H_n)
    (herr : ∀ i : Fin s, ‖eEnd i‖ ≤ χ i * M.stageLength H_n i * tolfac) :
    ∑ i : Fin s, ‖eEnd i‖ ≤
      (c * Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩ χ) * H_n * tolfac := by
  let χ_max := Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩ χ
  calc ∑ i : Fin s, ‖eEnd i‖
      ≤ ∑ i : Fin s, χ i * M.stageLength H_n i * tolfac := Finset.sum_le_sum fun i _ ↦ herr i
    _ ≤ ∑ i : Fin s, χ_max * M.stageLength H_n i * tolfac := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Finset.le_sup' χ (Finset.mem_univ i)) (hstage_nn i)) htolfac
    _ = χ_max * (∑ i : Fin s, M.stageLength H_n i) * tolfac := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (c * χ_max) * H_n * tolfac := by rw [hsum_len]; ring

/-- Multi-stage supremum fast error bound connected to `ExplicitMRIMethod`: under the hypotheses of
`accumulatedFastError_mri_sum_le`, the stagewise maximum error also satisfies
`sup'_i ‖eEnd i‖ ≤ (c * sup'_i χ) * H_n * tolfac`. -/
theorem accumulatedFastError_mri_sup_le {s K : ℕ} (hs : 0 < s) (M : ExplicitMRIMethod s K)
    {E : Type*} [NormedAddCommGroup E] {H_n tolfac c : ℝ} {χ : Fin s → ℝ} {eEnd : Fin s → E}
    (htolfac : 0 ≤ tolfac) (hstage_nn : ∀ i : Fin s, 0 ≤ M.stageLength H_n i)
    (hsum_len : (∑ i : Fin s, M.stageLength H_n i) = c * H_n)
    (herr : ∀ i : Fin s, ‖eEnd i‖ ≤ χ i * M.stageLength H_n i * tolfac) :
    Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩ (fun i ↦ ‖eEnd i‖) ≤
      (c * Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩ χ) * H_n * tolfac :=
  (Finset.sup'_le _ _ fun i _ ↦
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (eEnd j)) (Finset.mem_univ i)).trans
    (accumulatedFastError_mri_sum_le hs M htolfac hstage_nn hsum_len herr)

/-- Normalized-method specialization of `accumulatedFastError_mri_sum_le` using `M.IsNormalized`
and `0 ≤ H_n` to deduce nonnegative stage lengths. -/
theorem accumulatedFastError_mri_sum_le_of_isNormalized {s K : ℕ} [NeZero s]
    {M : ExplicitMRIMethod s K} (hM : M.IsNormalized) {E : Type*} [NormedAddCommGroup E]
    {H_n tolfac c : ℝ} {χ : Fin s → ℝ} {eEnd : Fin s → E}
    (hH : 0 ≤ H_n) (htolfac : 0 ≤ tolfac)
    (hsum_len : (∑ i : Fin s, M.stageLength H_n i) = c * H_n)
    (herr : ∀ i : Fin s, ‖eEnd i‖ ≤ χ i * M.stageLength H_n i * tolfac) :
    ∑ i : Fin s, ‖eEnd i‖ ≤
      (c * Finset.sup' Finset.univ ⟨⟨0, NeZero.pos s⟩, Finset.mem_univ _⟩ χ) * H_n * tolfac :=
  accumulatedFastError_mri_sum_le (NeZero.pos s) M htolfac
    (fun i ↦ mul_nonneg (sub_nonneg.mpr (hM.2.2.2.2.2.1 i)) hH) hsum_len herr

/-- Normalized-method specialization of `accumulatedFastError_mri_sup_le` using `M.IsNormalized`
and `0 ≤ H_n` to deduce nonnegative stage lengths. -/
theorem accumulatedFastError_mri_sup_le_of_isNormalized {s K : ℕ} [NeZero s]
    {M : ExplicitMRIMethod s K} (hM : M.IsNormalized) {E : Type*} [NormedAddCommGroup E]
    {H_n tolfac c : ℝ} {χ : Fin s → ℝ} {eEnd : Fin s → E}
    (hH : 0 ≤ H_n) (htolfac : 0 ≤ tolfac)
    (hsum_len : (∑ i : Fin s, M.stageLength H_n i) = c * H_n)
    (herr : ∀ i : Fin s, ‖eEnd i‖ ≤ χ i * M.stageLength H_n i * tolfac) :
    Finset.sup' Finset.univ ⟨⟨0, NeZero.pos s⟩, Finset.mem_univ _⟩ (fun i ↦ ‖eEnd i‖) ≤
      (c * Finset.sup' Finset.univ ⟨⟨0, NeZero.pos s⟩, Finset.mem_univ _⟩ χ) * H_n * tolfac :=
  accumulatedFastError_mri_sup_le (NeZero.pos s) M htolfac
    (fun i ↦ mul_nonneg (sub_nonneg.mpr (hM.2.2.2.2.2.1 i)) hH) hsum_len herr

/-- End-to-end multi-stage explicit Runge–Kutta fast error bound over all stages of an
`ExplicitMRIMethod`: combining `accumulatedFastError_bound_explicitRK` at every active stage
`0 < i.1` with `eEnd 0 = 0` yields both the additive sum and stagewise maximum bounds in terms of
`χ_i = Real.exp (L_Ψ_i * M.stageLength H_n i)`. -/
theorem accumulatedFastError_mri_explicitRK_bound {s K r : ℕ} (hs : 0 < s)
    (M : ExplicitMRIMethod s K) (T : ButcherTableau r) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (fSlow fFast : ℝ → E → E) (Y : Fin s → E)
    (v : Fin s → ℝ → E) (θ : Fin s → ℕ → ℝ) (N : Fin s → ℕ)
    {t_n H_n L_f tolfac c : ℝ}
    (hf : ∀ t : ℝ, ∀ u w : E, ‖fFast t u - fFast t w‖ ≤ L_f * ‖u - w‖)
    (hL : 0 ≤ L_f) (htolfac : 0 ≤ tolfac)
    (hstage_nn : ∀ i : Fin s, 0 ≤ M.stageLength H_n i)
    (hsum_len : (∑ i : Fin s, M.stageLength H_n i) = c * H_n)
    (hθ₀ : ∀ i : Fin s, 0 < i.1 → M.stageThetaZero t_n H_n i ≤ θ i 0)
    (hθF : ∀ i : Fin s, 0 < i.1 → θ i (N i) ≤ M.stageThetaEnd t_n H_n i)
    (hmono : ∀ i : Fin s, 0 < i.1 → ∀ m < N i, θ i m ≤ θ i (m + 1))
    (hloc : ∀ i : Fin s, 0 < i.1 → ∀ k < N i,
      ‖nonautoLocalError
        (T.explicitStepNonauto (fun th u ↦ fFast th u + M.stageForcing fSlow t_n H_n Y i th))
        (v i) (θ i k) (θ i (k + 1) - θ i k)‖ ≤ (θ i (k + 1) - θ i k) * tolfac) :
    let χ : Fin s → ℝ := fun i ↦
      let len := M.stageLength H_n i
      let L_Ψ := T.weightNorm * L_f * (1 + len * T.rowSumNorm * L_f) ^ (r - 1)
      Real.exp (L_Ψ * len)
    let eEnd : Fin s → E := fun i ↦
      if i.1 = 0 then 0
      else
        let Φ := T.explicitStepNonauto
          (fun th u ↦ fFast th u + M.stageForcing fSlow t_n H_n Y i th)
        nonautoVariableRollout Φ (θ i) (v i (θ i 0)) (N i) - v i (θ i (N i))
    let χ_n : ℝ := c * Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩ χ
    ∑ i : Fin s, ‖eEnd i‖ ≤ χ_n * H_n * tolfac ∧
      Finset.sup' Finset.univ ⟨⟨0, hs⟩, Finset.mem_univ _⟩ (fun i ↦ ‖eEnd i‖) ≤
        χ_n * H_n * tolfac := by
  intro χ eEnd χ_n
  have herr : ∀ i : Fin s, ‖eEnd i‖ ≤ χ i * M.stageLength H_n i * tolfac := by
    intro i
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · simp only [eEnd, hi0, ↓reduceIte, norm_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hstage_nn i)) htolfac
    · simp only [eEnd, Nat.ne_of_gt hipos, ↓reduceIte]
      have hb := accumulatedFastError_bound_explicitRK T fFast (M.stageForcing fSlow t_n H_n Y i)
        hf hL htolfac (hθ₀ i hipos) (hθF i hipos) (hmono i hipos) (hloc i hipos) (le_refl (N i))
      rwa [M.stageThetaEnd_sub_stageThetaZero t_n H_n i] at hb
  exact ⟨accumulatedFastError_mri_sum_le hs M htolfac hstage_nn hsum_len herr,
    accumulatedFastError_mri_sup_le hs M htolfac hstage_nn hsum_len herr⟩

/-- Stage-length sum identity for `eulerMRI2Method`: `∑ i, stageLength H_n i = 1 * H_n`. -/
theorem eulerMRI2Method_sum_stageLength (H_n : ℝ) :
    (∑ i : Fin 2, eulerMRI2Method.stageLength H_n i) = 1 * H_n := by
  rw [Fin.sum_univ_two]; change (0 - 0) * H_n + (1 - 0) * H_n = 1 * H_n; ring

/-- Stage-length sum identity for `merk21Method`: `∑ i, stageLength H_n i = (3 / 2) * H_n`. -/
theorem merk21Method_sum_stageLength (H_n : ℝ) :
    (∑ i : Fin 3, merk21Method.stageLength H_n i) = (3 / 2 : ℝ) * H_n := by
  rw [Fin.sum_univ_three]
  change (0 - 0) * H_n + (1 / 2 - 0) * H_n + (1 - 0) * H_n = (3 / 2 : ℝ) * H_n; ring

/-- Stage-length sum identity for `merk32Method`: `∑ i, stageLength H_n i = (13 / 6) * H_n`. -/
theorem merk32Method_sum_stageLength (H_n : ℝ) :
    (∑ i : Fin 4, merk32Method.stageLength H_n i) = (13 / 6 : ℝ) * H_n := by
  rw [Fin.sum_univ_four]
  change (0 - 0) * H_n + (1 / 2 - 0) * H_n + (2 / 3 - 0) * H_n + (1 - 0) * H_n =
    (13 / 6 : ℝ) * H_n
  ring

end MultiStageBounds

section FastErrorEstimatorBridges

/-- Bridge from `FastErrorEstimation.maximumFastError` and `FastErrorEstimation.additiveFastError`
when `reltolF / reltolS = tolfac`, `0 ≤ tolfac`, and every fast-normalized substep error satisfies
`eNorm m ≤ 1` (equivalently `(reltolF / reltolS) * eNorm m ≤ tolfac`). -/
theorem fastError_bounds_of_div_eq_tolfac {reltolF reltolS tolfac : ℝ} {M : ℕ}
    {eNorm : Fin M → ℝ} (htol : reltolF / reltolS = tolfac) (htolfac : 0 ≤ tolfac)
    (he : ∀ m : Fin M, eNorm m ≤ 1) :
    maximumFastError reltolF reltolS eNorm ≤ tolfac ∧
      additiveFastError reltolF reltolS eNorm ≤ (M : ℝ) * tolfac := by
  constructor
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [htolfac]
    · rw [maximumFastError_of_pos _ _ hM, htol]
      have hsup : Finset.sup' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ eNorm ≤ 1 :=
        Finset.sup'_le _ _ fun m _ ↦ he m
      exact (mul_le_mul_of_nonneg_left hsup htolfac).trans_eq (mul_one _)
  · rw [additiveFastError_apply, htol]
    have hsum : ∑ m : Fin M, eNorm m ≤ M :=
      (Finset.sum_le_sum fun m _ ↦ he m).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hsum htolfac).trans_eq (mul_comm _ _)

/-- Bridge under a minimum fast substep size `0 < h_min ≤ h m` with `∑ m, h m = c * H_n`:
when `reltolF / reltolS = tolfac`, `0 ≤ tolfac`, and `eNorm m ≤ 1` (so scaled substep error is at
most `tolfac`), `additiveFastError reltolF reltolS eNorm ≤ (c / h_min) * H_n * tolfac`. -/
theorem additiveFastError_le_of_min_substep {reltolF reltolS tolfac h_min c H_n : ℝ} {M : ℕ}
    {h eNorm : Fin M → ℝ} (htol : reltolF / reltolS = tolfac) (htolfac : 0 ≤ tolfac)
    (hh_min : 0 < h_min) (hh : ∀ m : Fin M, h_min ≤ h m)
    (hsum_h : (∑ m : Fin M, h m) = c * H_n) (he : ∀ m : Fin M, eNorm m ≤ 1) :
    additiveFastError reltolF reltolS eNorm ≤ (c / h_min) * H_n * tolfac := by
  have hadd := (fastError_bounds_of_div_eq_tolfac htol htolfac he).2
  have hM_le : (M : ℝ) * h_min ≤ c * H_n :=
    (calc (M : ℝ) * h_min = ∑ _m : Fin M, h_min := by simp
      _ ≤ ∑ m : Fin M, h m := Finset.sum_le_sum fun m _ ↦ hh m).trans_eq hsum_h
  have hM_div : (M : ℝ) ≤ (c / h_min) * H_n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hh_min]; exact hM_le
  exact hadd.trans (mul_le_mul_of_nonneg_right hM_div htolfac)

/-- Local-extrapolation bridge for `additiveFastError`: when `reltolF / reltolS = tolfac`,
`0 ≤ tolfac`, and each substep error norm satisfies `eNorm m ≤ h m` with `∑ m, h m = c * H_n`,
`additiveFastError reltolF reltolS eNorm ≤ c * H_n * tolfac`. -/
theorem additiveFastError_le_of_step_bound {reltolF reltolS tolfac c H_n : ℝ} {M : ℕ}
    {h eNorm : Fin M → ℝ} (htol : reltolF / reltolS = tolfac) (htolfac : 0 ≤ tolfac)
    (hsum_h : (∑ m : Fin M, h m) = c * H_n) (he : ∀ m : Fin M, eNorm m ≤ h m) :
    additiveFastError reltolF reltolS eNorm ≤ c * H_n * tolfac := by
  rw [additiveFastError_apply, htol]
  have hsum : ∑ m : Fin M, eNorm m ≤ c * H_n :=
    (Finset.sum_le_sum fun m _ ↦ he m).trans_eq hsum_h
  exact (mul_le_mul_of_nonneg_left hsum htolfac).trans_eq (mul_comm _ _)

/-- Bridge for raw slow-scaled substep error norms satisfying `‖eps_m‖ ≤ tolfac` when
`reltolF / reltolS = 1`: `maximumFastError ≤ tolfac` and `additiveFastError ≤ M * tolfac`. -/
theorem fastError_bounds_of_substep_le_tolfac {reltolF reltolS tolfac : ℝ} {M : ℕ}
    {epsNorm : Fin M → ℝ} (hrel : reltolF / reltolS = 1)
    (he : ∀ m : Fin M, epsNorm m ≤ tolfac) (htolfac : 0 ≤ tolfac) :
    maximumFastError reltolF reltolS epsNorm ≤ tolfac ∧
      additiveFastError reltolF reltolS epsNorm ≤ (M : ℝ) * tolfac := by
  constructor
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [htolfac]
    · rw [maximumFastError_of_pos _ _ hM, hrel, one_mul]
      exact Finset.sup'_le _ _ fun m _ ↦ he m
  · rw [additiveFastError_apply, hrel, one_mul]
    exact (Finset.sum_le_sum fun m _ ↦ he m).trans_eq (by simp)

end FastErrorEstimatorBridges

end AccumulatedFastError

/-! ### Counterexamples to `1 + h_m L_f` / `exp(L_f (θ_F - θ_0))` and Sharp RK Repair -/

section Erratum2

/-- Disproof of the one-step Lipschitz claim `L_{Φ_{h_m}} = 1 + h_m L_f`: on the `1`-Lipschitz
ODE `f(θ, v) = v`, the 2-stage order-2 explicit Heun method `heunTableau` at `t₀ = 0`, `h = 1`
has Lipschitz amplification `5 / 2 > 1 + 1 * 1 = 2`,
refuting `HasNonautoLipschitzIncrement ... 0 1 1`. -/
theorem erratum2_heun_oneStep_lipschitz_counterexample :
    let f : ℝ → ℝ → ℝ := fun _ v ↦ v
    (∀ θ u w : ℝ, |f θ u - f θ w| ≤ 1 * |u - w|) ∧
      heunTableau.IsExplicit ∧
      heunTableau.IsNodeConsistent ∧
      heunTableau.IsOrderTwo ∧
      |heunTableau.explicitStepNonauto f 0 1 1 - heunTableau.explicitStepNonauto f 0 1 0| =
        5 / 2 ∧
      (1 : ℝ) + 1 * 1 <
        |heunTableau.explicitStepNonauto f 0 1 1 - heunTableau.explicitStepNonauto f 0 1 0| ∧
      ¬ HasNonautoLipschitzIncrement (heunTableau.explicitStepNonauto f) 0 1 1 := by
  intro f
  have hlip : ∀ θ u w : ℝ, |f θ u - f θ w| ≤ 1 * |u - w| := fun _ u w ↦ by simp [f]
  have hf_eq : f = fun _ (x : ℝ) ↦ (1 : ℝ) * x := by ext θ x; simp [f]
  have habs :
      |heunTableau.explicitStepNonauto f 0 1 1 - heunTableau.explicitStepNonauto f 0 1 0| =
        5 / 2 := by
    rw [show heunTableau.explicitStepNonauto f 0 1 1 - heunTableau.explicitStepNonauto f 0 1 0 =
        5 / 2 by rw [hf_eq, ButcherTableau.heunTableau_explicitStepNonauto_linear_apply]; norm_num]
    norm_num
  have hnot : ¬ HasNonautoLipschitzIncrement (heunTableau.explicitStepNonauto f) 0 1 1 := by
    intro hinc
    have hb := hinc.norm_sub_le ⟨le_rfl, zero_le_one⟩ zero_lt_one (by norm_num) (1 : ℝ) 0
    rw [Real.norm_eq_abs, habs] at hb; norm_num at hb
  exact ⟨hlip, heunTableau_isExplicit, heunTableau_isNodeConsistent, heunTableau_isOrderTwo,
    habs, by rw [habs]; norm_num, hnot⟩

/-- Explicit 2-stage order-2 Runge–Kutta Butcher tableau used to refute
`χ_i = exp(L_f (θ_F - θ_0))`:
`c = ![0, 1 / 18]`, `A = [[0, 0], [1 / 18, 0]]`, and `b = ![-8, 9]`. -/
noncomputable def tableauCounter : ButcherTableau 2 where
  matrix := Matrix.of ![![0, 0], ![1 / 18, 0]]
  weights := ![-8, 9]
  nodes := ![0, 1 / 18]

/-- Definitional unfolding of `tableauCounter`. -/
lemma tableauCounter_def : tableauCounter =
    ⟨Matrix.of ![![0, 0], ![1 / 18, 0]], ![-8, 9], ![0, 1 / 18]⟩ := rfl

/-- Upper-triangular entries `i ≤ j` of `tableauCounter.matrix` vanish. -/
@[simp, grind =] lemma tableauCounter_matrix_of_le {i j : Fin 2} (hij : i ≤ j) :
    tableauCounter.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [tableauCounter]

/-- Subdiagonal matrix entry `a_{10} = 1 / 18` of `tableauCounter`. -/
@[simp, grind =] lemma tableauCounter_matrix_one_zero :
    tableauCounter.matrix 1 0 = 1 / 18 := rfl

/-- First weight `b_0 = -8` of `tableauCounter`. -/
@[simp, grind =] lemma tableauCounter_weights_zero : tableauCounter.weights 0 = -8 := rfl

/-- Second weight `b_1 = 9` of `tableauCounter`. -/
@[simp, grind =] lemma tableauCounter_weights_one : tableauCounter.weights 1 = 9 := rfl

/-- First node `c_0 = 0` of `tableauCounter`. -/
@[simp, grind =] lemma tableauCounter_nodes_zero : tableauCounter.nodes 0 = 0 := rfl

/-- Second node `c_1 = 1 / 18` of `tableauCounter`. -/
@[simp, grind =] lemma tableauCounter_nodes_one : tableauCounter.nodes 1 = 1 / 18 := rfl

/-- `tableauCounter` is an explicit Runge–Kutta tableau. -/
theorem tableauCounter_isExplicit : tableauCounter.IsExplicit :=
  fun _ _ hij ↦ tableauCounter_matrix_of_le hij

/-- `tableauCounter` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem tableauCounter_isNodeConsistent : tableauCounter.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i
  rw [Fin.sum_univ_two]; fin_cases i <;> norm_num [tableauCounter]

/-- `tableauCounter` satisfies the classical order-1 condition (`∑_i b_i = 1`). -/
theorem tableauCounter_isOrderOne : tableauCounter.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]; norm_num

/-- `tableauCounter` satisfies the classical order-2 conditions (`∑_i b_i = 1` and
`∑_i b_i c_i = 1 / 2`). -/
theorem tableauCounter_isOrderTwo : tableauCounter.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]
  norm_num [Fin.sum_univ_two]

/-- `tableauCounter` satisfies quadrature order `B(2)`. -/
theorem tableauCounter_hasQuadratureOrder_two : tableauCounter.HasQuadratureOrder 2 := by
  intro k hk1 hkp; interval_cases k <;> norm_num [Fin.sum_univ_two]

/-- Matrix row-sum norm of `tableauCounter` equals `1 / 18`. -/
@[simp, grind =] theorem tableauCounter_rowSumNorm : tableauCounter.rowSumNorm = 1 / 18 := by
  rw [ButcherTableau.rowSumNorm_def]
  have h10 : ‖tableauCounter.matrix 1 0‖₊ = (1 / 18 : NNReal) := by
    apply NNReal.coe_injective; norm_num [tableauCounter]
  have h11 : ‖tableauCounter.matrix 1 1‖₊ = 0 := by simp [tableauCounter]
  have hrow1 : (∑ j : Fin 2, ‖tableauCounter.matrix 1 j‖₊) = (1 / 18 : NNReal) := by
    rw [Fin.sum_univ_two, h10, h11, add_zero]
  have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖tableauCounter.matrix i j‖₊) =
      (1 / 18 : NNReal) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · fin_cases i
      · simp [Fin.sum_univ_two, tableauCounter]
      · exact hrow1.le
    · exact hrow1 ▸ Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖tableauCounter.matrix i j‖₊)
        (Finset.mem_univ (1 : Fin 2))
  rw [hsup]; norm_num

/-- Weight `ℓ^1`-norm of `tableauCounter` equals `17`. -/
@[simp, grind =] theorem tableauCounter_weightNorm : tableauCounter.weightNorm = 17 := by
  rw [ButcherTableau.weightNorm_def, Fin.sum_univ_two]; norm_num

/-- Non-autonomous oscillatory fast vector field `f^f(θ, v) = cos(18 π θ) v`. -/
noncomputable def erratum2FFast (θ v : ℝ) : ℝ :=
  Real.cos (18 * Real.pi * θ) * v

/-- Definitional unfolding of `erratum2FFast`. -/
lemma erratum2FFast_def :
    erratum2FFast = fun θ v ↦ Real.cos (18 * Real.pi * θ) * v := rfl

/-- Evaluation formula for `erratum2FFast`. -/
@[simp, grind =] lemma erratum2FFast_apply (θ v : ℝ) :
    erratum2FFast θ v = Real.cos (18 * Real.pi * θ) * v := rfl

/-- Exact analytical solution `v(θ) = (1 / 175) * exp (sin (18 π θ) / (18 π))` to
`v'(θ) = erratum2FFast θ (v θ)`. -/
noncomputable def erratum2VExact (θ : ℝ) : ℝ :=
  (1 / 175 : ℝ) * Real.exp (Real.sin (18 * Real.pi * θ) / (18 * Real.pi))

/-- Definitional unfolding of `erratum2VExact`. -/
lemma erratum2VExact_def :
    erratum2VExact =
      fun θ ↦ (1 / 175 : ℝ) * Real.exp (Real.sin (18 * Real.pi * θ) / (18 * Real.pi)) := rfl

/-- Evaluation formula for `erratum2VExact`. -/
@[simp, grind =] lemma erratum2VExact_apply (θ : ℝ) :
    erratum2VExact θ = (1 / 175 : ℝ) * Real.exp (Real.sin (18 * Real.pi * θ) / (18 * Real.pi)) :=
  rfl

/-- `erratum2FFast` is uniformly `1`-Lipschitz in `v` across all `θ : ℝ`. -/
theorem erratum2FFast_lipschitz (θ u w : ℝ) :
    |erratum2FFast θ u - erratum2FFast θ w| ≤ 1 * |u - w| := by
  rw [erratum2FFast_apply, erratum2FFast_apply, ← mul_sub, abs_mul, one_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

/-- `erratum2VExact` solves `v'(θ) = erratum2FFast θ (v θ)` everywhere on `ℝ`. -/
theorem hasDerivAt_erratum2VExact (θ : ℝ) :
    HasDerivAt erratum2VExact (erratum2FFast θ (erratum2VExact θ)) θ := by
  have hpi : (18 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have harg : HasDerivAt (fun s : ℝ ↦ 18 * Real.pi * s) (18 * Real.pi) θ := by
    simpa using (hasDerivAt_id θ).const_mul (18 * Real.pi)
  have hsin := (Real.hasDerivAt_sin (18 * Real.pi * θ)).comp θ harg
  have hdiv : HasDerivAt (fun s : ℝ ↦ Real.sin (18 * Real.pi * s) / (18 * Real.pi))
      (Real.cos (18 * Real.pi * θ)) θ := by
    simpa [mul_div_cancel_right₀ _ hpi] using hsin.div_const (18 * Real.pi)
  exact ((hdiv.exp).const_mul (1 / 175 : ℝ)).congr_deriv
    (by dsimp only [erratum2FFast, erratum2VExact]; ring)

/-- At every natural number `k : ℕ`, `erratum2VExact k = 1 / 175`. -/
theorem erratum2VExact_nat_eq (k : ℕ) : erratum2VExact (k : ℝ) = 1 / 175 := by
  have hsin : Real.sin (18 * Real.pi * (k : ℝ)) = 0 := by
    rw [show (18 : ℝ) * Real.pi * (k : ℝ) = ((18 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (18 * k)
  rw [erratum2VExact_apply, hsin, zero_div, Real.exp_zero, mul_one]

/-- Exact values `erratum2VExact 0 = erratum2VExact 1 = erratum2VExact 2 = 1 / 175`. -/
theorem erratum2VExact_grid_values :
    erratum2VExact 0 = 1 / 175 ∧ erratum2VExact 1 = 1 / 175 ∧ erratum2VExact 2 = 1 / 175 :=
  ⟨by simpa only [Nat.cast_zero] using erratum2VExact_nat_eq 0,
   by simpa only [Nat.cast_one] using erratum2VExact_nat_eq 1,
   by simpa only [Nat.cast_ofNat] using erratum2VExact_nat_eq 2⟩

private lemma erratum2FFast_cos_nat (k : ℕ) : Real.cos (18 * Real.pi * (k : ℝ)) = 1 := by
  rw [show (18 : ℝ) * Real.pi * (k : ℝ) = ((9 * k : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact Real.cos_nat_mul_two_pi (9 * k)

private lemma erratum2FFast_cos_nat_add_inv18 (k : ℕ) :
    Real.cos (18 * Real.pi * ((k : ℝ) + 1 / 18)) = -1 := by
  rw [show (18 : ℝ) * Real.pi * ((k : ℝ) + 1 / 18) =
      ((9 * k : ℕ) : ℝ) * (2 * Real.pi) + Real.pi by push_cast; ring]
  exact Real.cos_nat_mul_two_pi_add_pi (9 * k)

/-- Exact evaluation of one unit step (`h = 1`) of `tableauCounter` on `erratum2FFast` starting
at any integer time `k : ℕ`: `Φ k 1 y = -(33 / 2) * y`. -/
theorem erratum2_tableauCounter_step_nat (k : ℕ) (y : ℝ) :
    tableauCounter.explicitStepNonauto erratum2FFast (k : ℝ) 1 y = -(33 / 2 : ℝ) * y := by
  have h1 :
      tableauCounter.explicitStagesNonauto erratum2FFast (k : ℝ) 1 y 1 = (19 / 18 : ℝ) * y := by
    rw [ButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, zero_lt_one, ↓reduceIte, lt_self_iff_false,
      add_zero, smul_eq_mul, one_mul, mul_zero, ButcherTableau.explicitStagesNonauto_zero,
      tableauCounter_matrix_one_zero, tableauCounter_nodes_zero, erratum2FFast_apply,
      erratum2FFast_cos_nat]
    ring
  rw [ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_two]
  simp only [Fin.isValue, smul_eq_mul, one_mul, ButcherTableau.explicitStagesNonauto_zero, h1,
    tableauCounter_weights_zero, tableauCounter_weights_one, tableauCounter_nodes_zero,
    tableauCounter_nodes_one, mul_zero, add_zero, erratum2FFast_apply, erratum2FFast_cos_nat,
    erratum2FFast_cos_nat_add_inv18]
  ring

/-- Local truncation error of `tableauCounter` on `erratum2FFast` and `erratum2VExact` along the
unit-step grid `θ k = (k : ℝ)`: `|nonautoLocalError ... (k : ℝ) 1| = 1 / 10` for all `k : ℕ`. -/
theorem erratum2_localError_eq (k : ℕ) :
    |nonautoLocalError (tableauCounter.explicitStepNonauto erratum2FFast)
      erratum2VExact (k : ℝ) 1| = 1 / 10 := by
  rw [nonautoLocalError_apply, erratum2_tableauCounter_step_nat, erratum2VExact_nat_eq,
    show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, erratum2VExact_nat_eq]
  norm_num

/-- Exact rollout states `v_{i,1} = -33 / 350`, `v_{i,2} = 1089 / 700`, and global error `31 / 20`
for `tableauCounter` on `erratum2FFast` with grid `θ k = (k : ℝ)`. -/
theorem erratum2_rollout_values :
    let Φ := tableauCounter.explicitStepNonauto erratum2FFast
    nonautoVariableRollout Φ Nat.cast (erratum2VExact 0) 1 = -(33 / 350 : ℝ) ∧
      nonautoVariableRollout Φ Nat.cast (erratum2VExact 0) 2 = 1089 / 700 ∧
      |nonautoVariableRollout Φ Nat.cast (erratum2VExact 0) 2 - erratum2VExact 2| = 31 / 20 := by
  intro Φ
  have hy0 : erratum2VExact 0 = 1 / 175 := by
    simpa only [Nat.cast_zero] using erratum2VExact_nat_eq 0
  have hy2 : erratum2VExact 2 = 1 / 175 := by
    simpa only [Nat.cast_ofNat] using erratum2VExact_nat_eq 2
  have hv1 : nonautoVariableRollout Φ Nat.cast (erratum2VExact 0) 1 = -(33 / 350 : ℝ) := by
    rw [nonautoVariableRollout_succ, nonautoVariableRollout_zero,
      show (Nat.cast (0 + 1) - Nat.cast 0 : ℝ) = 1 by norm_num]
    rw [show Φ = tableauCounter.explicitStepNonauto erratum2FFast from rfl,
      erratum2_tableauCounter_step_nat 0, hy0]; norm_num
  have hv2 : nonautoVariableRollout Φ Nat.cast (erratum2VExact 0) 2 = 1089 / 700 := by
    rw [nonautoVariableRollout_succ, hv1,
      show (Nat.cast (1 + 1) - Nat.cast 1 : ℝ) = 1 by push_cast; ring]
    rw [show Φ = tableauCounter.explicitStepNonauto erratum2FFast from rfl,
      erratum2_tableauCounter_step_nat 1]; norm_num
  exact ⟨hv1, hv2, by rw [hv2, hy2]; norm_num⟩

/-- Complete Erratum 2 refutation of `χ_i = exp (L_f * (θ_{F,i} - θ_{0,i}))` on a genuine 2-stage
order-2 explicit Runge–Kutta method (`tableauCounter`) and `C^∞` ODE (`erratum2FFast`,
`erratum2VExact`): every hypothesis holds with `L_f = 1`, `θ₀ = 0`, `θF = 2`, `M = 2`,
`tolfac_n = 1 / 10`, yet `Real.exp (1 * (2 - 0)) * (2 - 0) * (1 / 10) < 31 / 20`. -/
theorem erratum2_global_bound_counterexample :
    let Φ := tableauCounter.explicitStepNonauto erratum2FFast
    let θ : ℕ → ℝ := Nat.cast
    tableauCounter.IsExplicit ∧
      tableauCounter.IsNodeConsistent ∧
      tableauCounter.IsOrderTwo ∧
      tableauCounter.HasQuadratureOrder 2 ∧
      (∀ θ_t u w : ℝ, |erratum2FFast θ_t u - erratum2FFast θ_t w| ≤ 1 * |u - w|) ∧
      (∀ θ_t : ℝ, HasDerivAt erratum2VExact (erratum2FFast θ_t (erratum2VExact θ_t)) θ_t) ∧
      (∀ k : ℕ, k < 2 →
        |nonautoLocalError Φ erratum2VExact (θ k) (θ (k + 1) - θ k)| ≤
          (θ (k + 1) - θ k) * (1 / 10)) ∧
      Real.exp (1 * (2 - 0)) * (2 - 0) * (1 / 10) <
        |nonautoVariableRollout Φ θ (erratum2VExact (θ 0)) 2 - erratum2VExact (θ 2)| := by
  intro Φ θ
  have hloc : ∀ k : ℕ, k < 2 →
      |nonautoLocalError Φ erratum2VExact (θ k) (θ (k + 1) - θ k)| ≤
        (θ (k + 1) - θ k) * (1 / 10) := fun k _ ↦ by
    have hstep : θ (k + 1) - θ k = 1 := by dsimp only [θ]; push_cast; ring
    rw [hstep, one_mul, erratum2_localError_eq k]
  have hexp_lt : Real.exp (1 * (2 - 0)) * (2 - 0) * (1 / 10) < 31 / 20 := by
    have hsq := mul_lt_mul'' Real.exp_one_lt_d9 Real.exp_one_lt_d9
      (Real.exp_pos 1).le (Real.exp_pos 1).le
    rw [show Real.exp (1 * (2 - 0)) = Real.exp 1 * Real.exp 1 by
      rw [show (1 : ℝ) * (2 - 0) = 1 + 1 by norm_num, Real.exp_add]]
    linarith
  rw [show |nonautoVariableRollout Φ θ (erratum2VExact (θ 0)) 2 - erratum2VExact (θ 2)| = 31 / 20 by
    simpa [θ, Φ] using erratum2_rollout_values.2.2]
  exact ⟨tableauCounter_isExplicit, tableauCounter_isNodeConsistent, tableauCounter_isOrderTwo,
    tableauCounter_hasQuadratureOrder_two, erratum2FFast_lipschitz, hasDerivAt_erratum2VExact,
    hloc, hexp_lt⟩

/-- Sharp repair verification on the `tableauCounter` counterexample system:
`accumulatedFastError_bound_explicitRK` applies with `L_Ψ = 170 / 9` and
`χ_i = Real.exp ((170 / 9) * 2)`, soundly bounding the rollout error for all `m ≤ 2` and in
particular giving `31 / 20 ≤ Real.exp ((170 / 9) * 2) * 2 * (1 / 10)`. -/
theorem erratum2_repair_sharp_bound :
    let Φ := tableauCounter.explicitStepNonauto erratum2FFast
    let θ : ℕ → ℝ := Nat.cast
    let L_Ψ : ℝ :=
      tableauCounter.weightNorm * 1 * (1 + (2 - 0) * tableauCounter.rowSumNorm * 1) ^ (2 - 1)
    L_Ψ = 170 / 9 ∧
      (∀ m : ℕ, m ≤ 2 →
        |nonautoVariableRollout Φ θ (erratum2VExact (θ 0)) m - erratum2VExact (θ m)| ≤
          Real.exp (L_Ψ * (2 - 0)) * (2 - 0) * (1 / 10)) ∧
      (31 / 20 : ℝ) ≤ Real.exp ((170 / 9 : ℝ) * 2) * 2 * (1 / 10) := by
  intro Φ θ L_Ψ
  have hLΨ_eq : L_Ψ = 170 / 9 := by
    dsimp only [L_Ψ]; rw [tableauCounter_weightNorm, tableauCounter_rowSumNorm]; norm_num
  have hfn : (fun t u : ℝ ↦ erratum2FFast t u + (0 : ℝ)) = erratum2FFast := by
    ext t u; exact add_zero _
  have hlip : ∀ t u w : ℝ, ‖erratum2FFast t u - erratum2FFast t w‖ ≤ 1 * ‖u - w‖ := fun t u w ↦ by
    simpa only [Real.norm_eq_abs] using erratum2FFast_lipschitz t u w
  have hmono : ∀ k : ℕ, k < 2 → θ k ≤ θ (k + 1) := fun k _ ↦ by
    dsimp only [θ]; exact_mod_cast Nat.le_succ k
  have hbound : ∀ m : ℕ, m ≤ 2 →
      |nonautoVariableRollout Φ θ (erratum2VExact (θ 0)) m - erratum2VExact (θ m)| ≤
        Real.exp (L_Ψ * (2 - 0)) * (2 - 0) * (1 / 10) := by
    intro m hm
    have hloc : ∀ k : ℕ, k < 2 →
        ‖nonautoLocalError (tableauCounter.explicitStepNonauto (fun t u ↦ erratum2FFast t u + 0))
          erratum2VExact (θ k) (θ (k + 1) - θ k)‖ ≤ (θ (k + 1) - θ k) * (1 / 10) := by
      intro k _
      have hstep : θ (k + 1) - θ k = 1 := by dsimp only [θ]; push_cast; ring
      rw [hfn, hstep, one_mul, Real.norm_eq_abs, erratum2_localError_eq k]
    have hrk := accumulatedFastError_bound_explicitRK tableauCounter erratum2FFast (fun _ ↦ 0)
      hlip zero_le_one (by norm_num) (θ₀ := (0 : ℝ)) (θF := (2 : ℝ))
      (by simp [θ]) (by norm_num [θ]) hmono hloc hm
    rw [hfn] at hrk; simpa only [Real.norm_eq_abs] using hrk
  have h31 : (31 / 20 : ℝ) ≤ Real.exp ((170 / 9 : ℝ) * 2) * 2 * (1 / 10) := by
    have hm2 := hbound 2 le_rfl
    rw [show |nonautoVariableRollout Φ θ (erratum2VExact (θ 0)) 2 - erratum2VExact (θ 2)| = 31 / 20
      by simpa [θ, Φ] using erratum2_rollout_values.2.2, hLΨ_eq, sub_zero] at hm2
    exact hm2
  exact ⟨hLΨ_eq, hbound, h31⟩

end Erratum2

/-! ### Section 3.3: `H-Tol` Three-Controller Architecture and Joint Witness -/

section HTolControl

/-- Tolerance-factor controller `C^{s,Tol}` using order `p = 0`:
`htolNextTolfac tolfac normEpsF tol σ = iControllerStep tolfac normEpsF tol σ 0`. -/
noncomputable def htolNextTolfac (tolfac normEpsF tol σ : ℝ) : ℝ :=
  iControllerStep tolfac normEpsF tol σ 0

/-- Definitional unfolding of `htolNextTolfac`. -/
lemma htolNextTolfac_def (tolfac normEpsF tol σ : ℝ) :
    htolNextTolfac tolfac normEpsF tol σ = iControllerStep tolfac normEpsF tol σ 0 := rfl

/-- Evaluation formula for `htolNextTolfac`. -/
@[simp, grind =] lemma htolNextTolfac_apply (tolfac normEpsF tol σ : ℝ) :
    htolNextTolfac tolfac normEpsF tol σ = iControllerStep tolfac normEpsF tol σ 0 := rfl

/-- Explicit algebraic form `σ * tolfac * (tol / normEpsF)` of the order-0 `H-Tol` tolerance-factor
update. -/
theorem htolNextTolfac_eq_mul_div (tolfac normEpsF tol σ : ℝ) :
    htolNextTolfac tolfac normEpsF tol σ = σ * tolfac * (tol / normEpsF) := by
  rw [htolNextTolfac_apply, iControllerStep_apply]; norm_num

/-- Positivity of `htolNextTolfac` whenever `0 < tolfac`, `0 < normEpsF`, `0 < tol`, and `0 < σ`.
-/
theorem htolNextTolfac_pos {tolfac normEpsF tol σ : ℝ} (htolfac : 0 < tolfac)
    (hnorm : 0 < normEpsF) (htol : 0 < tol) (hσ : 0 < σ) :
    0 < htolNextTolfac tolfac normEpsF tol σ :=
  iControllerStep_pos htolfac hnorm htol hσ 0

/-- Antitonicity of `htolNextTolfac` in `normEpsF` for positive `normEpsF₁ ≤ normEpsF₂` and
nonnegative `tolfac`, `tol`, `σ`. -/
theorem htolNextTolfac_anti_normEpsF {tolfac normEpsF₁ normEpsF₂ tol σ : ℝ}
    (htolfac : 0 ≤ tolfac) (h1 : 0 < normEpsF₁) (h12 : normEpsF₁ ≤ normEpsF₂) (htol : 0 ≤ tol)
    (hσ : 0 ≤ σ) :
    htolNextTolfac tolfac normEpsF₂ tol σ ≤ htolNextTolfac tolfac normEpsF₁ tol σ :=
  iControllerStep_anti_normEps htolfac h1 h12 htol hσ 0

/-- Exact order-0 cancellation identity: when `‖ε_n^f‖ = χ_n * H_n * tolfac` (`χ_n ≠ 0`, `H_n ≠ 0`,
`tolfac ≠ 0`), the un-safeguarded `H-Tol` update cancels `tolfac` to yield `tol / (χ_n * H_n)`. -/
theorem htolNextTolfac_order_zero_cancel {tolfac χ_n H_n tol : ℝ} (htolfac : tolfac ≠ 0)
    (hχ : χ_n ≠ 0) (hH : H_n ≠ 0) :
    htolNextTolfac tolfac (χ_n * H_n * tolfac) tol 1 = tol / (χ_n * H_n) := by
  rw [htolNextTolfac_eq_mul_div, one_mul]; field_simp [htolfac, hχ, hH]

/-- Safeguarded order-0 cancellation identity with safety factor `σ`. -/
theorem htolNextTolfac_order_zero_cancel_safeguarded {tolfac χ_n H_n tol σ : ℝ}
    (htolfac : tolfac ≠ 0) (hχ : χ_n ≠ 0) (hH : H_n ≠ 0) :
    htolNextTolfac tolfac (χ_n * H_n * tolfac) tol σ = σ * (tol / (χ_n * H_n)) := by
  rw [htolNextTolfac_eq_mul_div]; field_simp [htolfac, hχ, hH]

/-- Result of one attempted MRI step under `H-Tol` three-controller multirate adaptivity, storing
stage vectors `Y_i`, primary solution `y_{n+1}^*`, embedded solution `ỹ_{n+1}`, slow error
estimate `ε_n^s`, accumulated fast error `ε_n^f`, next slow step `H̃`, and next tolerance factor. -/
@[ext] structure MRIStepAttemptHTol (s : ℕ) (E : Type*) where
  /-- Stage approximations `Y_i` (`i = 0, ..., s - 1`). -/
  stages : Fin s → E
  /-- Primary candidate step solution `y_{n+1}^*`. -/
  yStar : E
  /-- Embedded step solution `ỹ_{n+1}`. -/
  yTilde : E
  /-- Slow local error estimate `ε_n^s = ỹ_{n+1} - y_{n+1}^*`. -/
  epsSlow : E
  /-- Accumulated fast error estimate `‖ε_n^f‖`. -/
  epsFastNorm : ℝ
  /-- Next candidate slow step size `H̃` chosen by `C^{s,H}`. -/
  nextH : ℝ
  /-- Next tolerance factor chosen by `C^{s,Tol}`. -/
  nextTolfac : ℝ

/-- Single `H-Tol` MRI step attempt: passes `tolfac` and `ctrlFast` to `innerSolve` on every active
MRI stage (`0 < i.1`) and on the embedded final stage, computes `Y`, `yStar`, `yTilde`, `epsSlow`,
accumulates `epsFastNorm` across all active stage and embedded inner solves, and updates `nextH` via
`ctrlSlowH` and `nextTolfac` via `ctrlSlowTol`. -/
noncomputable def stepAttemptHTol {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : ExplicitMRIMethod s K)
    (innerSolve : ℝ → (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → (E × ℝ))
    (ctrlSlowH ctrlSlowTol ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H tolfac : ℝ) (y_n : E) : MRIStepAttemptHTol s E :=
  let solveVal := fun rhs θ₀ θF v₀ ↦ (innerSolve tolfac ctrlFast rhs θ₀ θF v₀).1
  let Y := M.approxMRIStages solveVal fSlow fFast t_n H y_n
  let last := ExplicitMRIMethod.lastStage s
  let stageFastErr : Fin s → ℝ := fun i ↦ if i.1 = 0 then 0 else
    let Yprev := fun j : Fin s ↦ if j.1 < i.1 then Y j else 0
    (innerSolve tolfac ctrlFast (fun θ u ↦ fFast θ u + M.stageForcing fSlow t_n H Yprev i θ)
      (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i)
      (∑ j : Fin s, M.initWeights i j • Yprev j)).2
  let embedFastErr :=
    (innerSolve tolfac ctrlFast (fun θ u ↦ fFast θ u + M.embedForcing fSlow t_n H Y θ)
      (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last)
      (∑ j : Fin s, M.initWeights last j • Y j)).2
  let epsF := (∑ i : Fin s, stageFastErr i) + embedFastErr
  let epsS := M.approxMRISlowError solveVal fSlow fFast t_n H y_n
  { stages := Y, yStar := M.approxMRISolution solveVal fSlow fFast t_n H y_n
    yTilde := M.approxMRIEmbedding solveVal fSlow fFast t_n H y_n, epsSlow := epsS
    epsFastNorm := epsF, nextH := decoupledSlowNext ctrlSlowH H (slowNorm epsS)
    nextTolfac := ctrlSlowTol tolfac epsF }

/-- Definitional unfolding of `stepAttemptHTol`. -/
lemma stepAttemptHTol_def {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ExplicitMRIMethod s K)
    (innerSolve : ℝ → (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → (E × ℝ))
    (ctrlSlowH ctrlSlowTol ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H tolfac : ℝ) (y_n : E) :
    stepAttemptHTol M innerSolve ctrlSlowH ctrlSlowTol ctrlFast slowNorm fSlow fFast t_n H tolfac
        y_n =
      let solveVal := fun rhs θ₀ θF v₀ ↦ (innerSolve tolfac ctrlFast rhs θ₀ θF v₀).1
      let Y := M.approxMRIStages solveVal fSlow fFast t_n H y_n
      let last := ExplicitMRIMethod.lastStage s
      let stageFastErr : Fin s → ℝ := fun i ↦ if i.1 = 0 then 0 else
        let Yprev := fun j : Fin s ↦ if j.1 < i.1 then Y j else 0
        (innerSolve tolfac ctrlFast (fun θ u ↦ fFast θ u + M.stageForcing fSlow t_n H Yprev i θ)
          (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i)
          (∑ j : Fin s, M.initWeights i j • Yprev j)).2
      let embedFastErr :=
        (innerSolve tolfac ctrlFast (fun θ u ↦ fFast θ u + M.embedForcing fSlow t_n H Y θ)
          (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last)
          (∑ j : Fin s, M.initWeights last j • Y j)).2
      let epsF := (∑ i : Fin s, stageFastErr i) + embedFastErr
      let epsS := M.approxMRISlowError solveVal fSlow fFast t_n H y_n
      { stages := Y, yStar := M.approxMRISolution solveVal fSlow fFast t_n H y_n
        yTilde := M.approxMRIEmbedding solveVal fSlow fFast t_n H y_n, epsSlow := epsS
        epsFastNorm := epsF, nextH := decoupledSlowNext ctrlSlowH H (slowNorm epsS)
        nextTolfac := ctrlSlowTol tolfac epsF } := rfl

/-- Stage 0 identity for `stepAttemptHTol`: `stages 0 = y_n`. -/
@[simp, grind =] theorem stepAttemptHTol_stages_zero {s K : ℕ} [NeZero s] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (M : ExplicitMRIMethod s K)
    (innerSolve : ℝ → (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → (E × ℝ))
    (ctrlSlowH ctrlSlowTol ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H tolfac : ℝ) (y_n : E) :
    (stepAttemptHTol M innerSolve ctrlSlowH ctrlSlowTol ctrlFast slowNorm
      fSlow fFast t_n H tolfac y_n).stages 0 = y_n :=
  M.approxMRIStages_zero (fun rhs θ₀ θF v₀ ↦ (innerSolve tolfac ctrlFast rhs θ₀ θF v₀).1)
    fSlow fFast t_n H y_n

/-- Slow local error identity for `stepAttemptHTol`: `epsSlow = yTilde - yStar`. -/
theorem stepAttemptHTol_epsSlow_eq {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : ExplicitMRIMethod s K)
    (innerSolve : ℝ → (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → (E × ℝ))
    (ctrlSlowH ctrlSlowTol ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H tolfac : ℝ) (y_n : E) :
    let res := stepAttemptHTol M innerSolve ctrlSlowH ctrlSlowTol ctrlFast slowNorm
      fSlow fFast t_n H tolfac y_n
    res.epsSlow = res.yTilde - res.yStar := rfl

/-- Next slow step identity for `stepAttemptHTol`: `nextH = ctrlSlowH H (slowNorm epsSlow)`. -/
theorem stepAttemptHTol_nextH_eq {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : ExplicitMRIMethod s K)
    (innerSolve : ℝ → (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → (E × ℝ))
    (ctrlSlowH ctrlSlowTol ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H tolfac : ℝ) (y_n : E) :
    let res := stepAttemptHTol M innerSolve ctrlSlowH ctrlSlowTol ctrlFast slowNorm
      fSlow fFast t_n H tolfac y_n
    res.nextH = ctrlSlowH H (slowNorm (res.yTilde - res.yStar)) := rfl

/-- Next tolerance-factor identity for `stepAttemptHTol`:
`nextTolfac = ctrlSlowTol tolfac epsFastNorm`. -/
theorem stepAttemptHTol_nextTolfac_eq {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : ExplicitMRIMethod s K)
    (innerSolve : ℝ → (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → (E × ℝ))
    (ctrlSlowH ctrlSlowTol ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H tolfac : ℝ) (y_n : E) :
    let res := stepAttemptHTol M innerSolve ctrlSlowH ctrlSlowTol ctrlFast slowNorm
      fSlow fFast t_n H tolfac y_n
    res.nextTolfac = ctrlSlowTol tolfac res.epsFastNorm := rfl

/-- Positivity of `nextTolfac` when `ctrlSlowTol = fun tf err ↦ htolNextTolfac tf err tol σ`
under positive `tolfac`, `res.epsFastNorm`, `tol`, and `σ`. -/
theorem stepAttemptHTol_nextTolfac_pos {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : ExplicitMRIMethod s K)
    (innerSolve : ℝ → (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → (E × ℝ))
    (ctrlSlowH ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ) (fSlow fFast : ℝ → E → E)
    {t_n H tolfac tol σ : ℝ} (y_n : E) (htolfac : 0 < tolfac) (htol : 0 < tol) (hσ : 0 < σ)
    (heps : 0 < (stepAttemptHTol M innerSolve ctrlSlowH
      (fun tf err ↦ htolNextTolfac tf err tol σ) ctrlFast slowNorm fSlow fFast t_n H tolfac
      y_n).epsFastNorm) :
    0 < (stepAttemptHTol M innerSolve ctrlSlowH
      (fun tf err ↦ htolNextTolfac tf err tol σ) ctrlFast slowNorm fSlow fFast t_n H tolfac
      y_n).nextTolfac :=
  htolNextTolfac_pos htolfac heps htol hσ

/-- Explicit stage and embedding evaluation theorem showing `tolfac` and `ctrlFast` are passed to
every active fast stage (`0 < i.1`), the embedded solve, and the fast error accumulation for an
explicit MRI method. -/
theorem stepAttemptHTol_tolfac_passed_to_fast {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] {M : ExplicitMRIMethod s K} (hM : M.IsExplicit)
    (innerSolve : ℝ → (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → (E × ℝ))
    (ctrlSlowH ctrlSlowTol ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H tolfac : ℝ) (y_n : E) :
    let res := stepAttemptHTol M innerSolve ctrlSlowH ctrlSlowTol ctrlFast slowNorm
      fSlow fFast t_n H tolfac y_n
    let last := ExplicitMRIMethod.lastStage s
    (∀ i : Fin s, 0 < i.1 →
      res.stages i =
        (innerSolve tolfac ctrlFast
          (fun θ u ↦ fFast θ u + M.stageForcing fSlow t_n H res.stages i θ)
          (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i)
          (∑ j : Fin s, M.initWeights i j • res.stages j)).1) ∧
      res.yTilde =
        (innerSolve tolfac ctrlFast
          (fun θ u ↦ fFast θ u + M.embedForcing fSlow t_n H res.stages θ)
          (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last)
          (∑ j : Fin s, M.initWeights last j • res.stages j)).1 ∧
      res.epsFastNorm =
        (∑ i : Fin s, if i.1 = 0 then 0 else
          (innerSolve tolfac ctrlFast
            (fun θ u ↦ fFast θ u + M.stageForcing fSlow t_n H res.stages i θ)
            (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i)
            (∑ j : Fin s, M.initWeights i j • res.stages j)).2) +
        (innerSolve tolfac ctrlFast
          (fun θ u ↦ fFast θ u + M.embedForcing fSlow t_n H res.stages θ)
          (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last)
          (∑ j : Fin s, M.initWeights last j • res.stages j)).2 := by
  intro res last
  refine ⟨fun i hi ↦ M.approxMRIStages_eq_of_isExplicit hM
      (fun rhs θ₀ θF v₀ ↦ (innerSolve tolfac ctrlFast rhs θ₀ θF v₀).1)
      fSlow fFast t_n H y_n hi, rfl, ?_⟩
  have hres_eq :
      M.approxMRIStages (fun rhs θ₀ θF v₀ ↦ (innerSolve tolfac ctrlFast rhs θ₀ θF v₀).1)
        fSlow fFast t_n H y_n = res.stages := rfl
  dsimp only [res, stepAttemptHTol]; rw [hres_eq]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi0 : i.1 = 0
  · simp [hi0]
  · simp only [hi0, ↓reduceIte]
    have hinit : (∑ j : Fin s, M.initWeights i j • (if j.1 < i.1 then res.stages j else 0)) =
        ∑ j : Fin s, M.initWeights i j • res.stages j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < i.1
      · simp [hj]
      · simp [hj, (hM i j (Fin.le_def.mpr (Nat.le_of_not_lt hj))).1]
    have hforc : (fun θ u ↦ fFast θ u + M.stageForcing fSlow t_n H
          (fun j ↦ if j.1 < i.1 then res.stages j else 0) i θ) =
        (fun θ u ↦ fFast θ u + M.stageForcing fSlow t_n H res.stages i θ) := by
      ext θ u; congr 1; simp only [ExplicitMRIMethod.stageForcing_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < i.1
      · simp [hj]
      · simp [(hM i j (Fin.le_def.mpr (Nat.le_of_not_lt hj))).2]
    rw [hinit, hforc]

/-- Congruence of `stepAttemptHTol` at `(tolfac, ctrlFast)`: altering `innerSolve` away from
`(tolfac, ctrlFast)` leaves the entire `MRIStepAttemptHTol` record unchanged. -/
theorem stepAttemptHTol_congr_at_tolfac {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : ExplicitMRIMethod s K)
    {innerSolve₁ innerSolve₂ : ℝ → (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → (E × ℝ)}
    (ctrlSlowH ctrlSlowTol ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H tolfac : ℝ) (y_n : E)
    (hagree : ∀ rhs θ₀ θF v₀,
      innerSolve₁ tolfac ctrlFast rhs θ₀ θF v₀ = innerSolve₂ tolfac ctrlFast rhs θ₀ θF v₀) :
    stepAttemptHTol M innerSolve₁ ctrlSlowH ctrlSlowTol ctrlFast slowNorm fSlow fFast t_n H tolfac
        y_n =
      stepAttemptHTol M innerSolve₂ ctrlSlowH ctrlSlowTol ctrlFast slowNorm fSlow fFast t_n H
        tolfac y_n := by
  let s₁ := fun rhs θ₀ θF v₀ ↦ (innerSolve₁ tolfac ctrlFast rhs θ₀ θF v₀).1
  let s₂ := fun rhs θ₀ θF v₀ ↦ (innerSolve₂ tolfac ctrlFast rhs θ₀ θF v₀).1
  have herr : ∀ rhs θ₀ θF v₀, (innerSolve₁ tolfac ctrlFast rhs θ₀ θF v₀).2 =
      (innerSolve₂ tolfac ctrlFast rhs θ₀ θF v₀).2 :=
    fun _ _ _ _ ↦ congrArg Prod.snd (hagree _ _ _ _)
  have hval_fun : s₁ = s₂ := by ext rhs θ₀ θF v₀; exact congrArg Prod.fst (hagree rhs θ₀ θF v₀)
  have hstages : M.approxMRIStages s₁ fSlow fFast t_n H y_n =
      M.approxMRIStages s₂ fSlow fFast t_n H y_n := by rw [hval_fun]
  have hyStar : M.approxMRISolution s₁ fSlow fFast t_n H y_n =
      M.approxMRISolution s₂ fSlow fFast t_n H y_n := by rw [hval_fun]
  have hyTilde : M.approxMRIEmbedding s₁ fSlow fFast t_n H y_n =
      M.approxMRIEmbedding s₂ fSlow fFast t_n H y_n := by rw [hval_fun]
  have hepsS : M.approxMRISlowError s₁ fSlow fFast t_n H y_n =
      M.approxMRISlowError s₂ fSlow fFast t_n H y_n := by rw [hval_fun]
  have hepsF : (stepAttemptHTol M innerSolve₁ ctrlSlowH ctrlSlowTol ctrlFast slowNorm fSlow fFast
        t_n H tolfac y_n).epsFastNorm =
      (stepAttemptHTol M innerSolve₂ ctrlSlowH ctrlSlowTol ctrlFast slowNorm fSlow fFast
        t_n H tolfac y_n).epsFastNorm := by
    dsimp only [stepAttemptHTol]; dsimp only [s₁, s₂] at hstages; simp_rw [hstages, herr]
  ext i
  · exact congrFun hstages i
  · exact hyStar
  · exact hyTilde
  · exact hepsS
  · exact hepsF
  · dsimp only [stepAttemptHTol]
    exact congrArg (fun e ↦ decoupledSlowNext ctrlSlowH H (slowNorm e)) hepsS
  · exact congrArg (ctrlSlowTol tolfac) hepsF

/-- Invariance of inner stages, slow error, and accumulated fast error under changes to the slow
step controller `ctrlSlowH`, slow tolerance controller `ctrlSlowTol`, and `slowNorm`. -/
theorem stepAttemptHTol_indep_ctrlSlow {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : ExplicitMRIMethod s K)
    (innerSolve : ℝ → (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → (E × ℝ))
    (ctrlSlowH₁ ctrlSlowH₂ ctrlSlowTol₁ ctrlSlowTol₂ ctrlFast : ℝ → ℝ → ℝ)
    (slowNorm₁ slowNorm₂ : E → ℝ) (fSlow fFast : ℝ → E → E) (t_n H tolfac : ℝ) (y_n : E) :
    let r₁ := stepAttemptHTol M innerSolve ctrlSlowH₁ ctrlSlowTol₁ ctrlFast slowNorm₁
      fSlow fFast t_n H tolfac y_n
    let r₂ := stepAttemptHTol M innerSolve ctrlSlowH₂ ctrlSlowTol₂ ctrlFast slowNorm₂
      fSlow fFast t_n H tolfac y_n
    r₁.stages = r₂.stages ∧ r₁.yStar = r₂.yStar ∧ r₁.yTilde = r₂.yTilde ∧
      r₁.epsSlow = r₂.epsSlow ∧ r₁.epsFastNorm = r₂.epsFastNorm := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Uniform Forward Euler inner solver returning both the final rollout state and the additive
embedded fast error estimate (`heun - euler` measured by `errNorm`, scaled by `tolfac`) over `N`
substeps on `[θ₀, θF]`. -/
noncomputable def htolEulerInnerSolve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (errNorm : E → ℝ) : ℝ → (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → (E × ℝ) :=
  fun tolfac _ rhs θ₀ θF v₀ ↦ if N = 0 then (v₀, 0) else
    let h := (θF - θ₀) / (N : ℝ)
    let grid := fun k : ℕ ↦ θ₀ + (k : ℝ) * h
    let val := nonautoVariableRollout (forwardEulerTableau.explicitStepNonauto rhs) grid v₀ N
    let subErr : Fin N → ℝ := fun k ↦ errNorm
      (heunTableau.explicitStepNonauto rhs (grid k.1) h (nonautoVariableRollout
        (forwardEulerTableau.explicitStepNonauto rhs) grid v₀ k.1) -
      forwardEulerTableau.explicitStepNonauto rhs (grid k.1) h (nonautoVariableRollout
        (forwardEulerTableau.explicitStepNonauto rhs) grid v₀ k.1))
    (val, additiveFastError tolfac 1 subErr)

/-- Definitional unfolding of `htolEulerInnerSolve`. -/
lemma htolEulerInnerSolve_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (errNorm : E → ℝ) :
    htolEulerInnerSolve N errNorm = fun tolfac _ rhs θ₀ θF v₀ ↦ if N = 0 then (v₀, 0) else
      let h := (θF - θ₀) / (N : ℝ)
      let grid := fun k : ℕ ↦ θ₀ + (k : ℝ) * h
      let val := nonautoVariableRollout (forwardEulerTableau.explicitStepNonauto rhs) grid v₀ N
      let subErr : Fin N → ℝ := fun k ↦ errNorm
        (heunTableau.explicitStepNonauto rhs (grid k.1) h (nonautoVariableRollout
          (forwardEulerTableau.explicitStepNonauto rhs) grid v₀ k.1) -
        forwardEulerTableau.explicitStepNonauto rhs (grid k.1) h (nonautoVariableRollout
          (forwardEulerTableau.explicitStepNonauto rhs) grid v₀ k.1))
      (val, additiveFastError tolfac 1 subErr) := rfl

/-- Evaluation formula for `htolEulerInnerSolve`. -/
@[simp, grind =] lemma htolEulerInnerSolve_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (N : ℕ) (errNorm : E → ℝ) (tolfac : ℝ) (ctrlFast : ℝ → ℝ → ℝ)
    (rhs : ℝ → E → E) (θ₀ θF : ℝ) (v₀ : E) :
    htolEulerInnerSolve N errNorm tolfac ctrlFast rhs θ₀ θF v₀ = if N = 0 then (v₀, 0) else
      let h := (θF - θ₀) / (N : ℝ)
      let grid := fun k : ℕ ↦ θ₀ + (k : ℝ) * h
      let val := nonautoVariableRollout (forwardEulerTableau.explicitStepNonauto rhs) grid v₀ N
      let subErr : Fin N → ℝ := fun k ↦ errNorm
        (heunTableau.explicitStepNonauto rhs (grid k.1) h (nonautoVariableRollout
          (forwardEulerTableau.explicitStepNonauto rhs) grid v₀ k.1) -
        forwardEulerTableau.explicitStepNonauto rhs (grid k.1) h (nonautoVariableRollout
          (forwardEulerTableau.explicitStepNonauto rhs) grid v₀ k.1))
      (val, additiveFastError tolfac 1 subErr) := rfl

private lemma htolEulerInnerSolve_snd_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {errNorm : E → ℝ} (herr : ∀ x : E, 0 ≤ errNorm x) {tolfac : ℝ}
    (htolfac : 0 ≤ tolfac) (ctrlFast : ℝ → ℝ → ℝ) (rhs : ℝ → E → E) (θ₀ θF : ℝ) (v₀ : E) :
    0 ≤ (htolEulerInnerSolve N errNorm tolfac ctrlFast rhs θ₀ θF v₀).2 := by
  rw [htolEulerInnerSolve_apply]
  by_cases hN : N = 0
  · simp [hN]
  · simp only [hN, ↓reduceIte]; exact additiveFastError_nonneg htolfac zero_le_one (fun _ ↦ herr _)

/-- Closed-form value of `htolEulerInnerSolve 2` at `N = 2` substeps across `[θ₀, θF]`. -/
theorem htolEulerInnerSolve_two_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (errNorm : E → ℝ) (tolfac : ℝ) (ctrlFast : ℝ → ℝ → ℝ) (rhs : ℝ → E → E)
    (θ₀ θF : ℝ) (v₀ : E) :
    let h := (θF - θ₀) / 2
    let v₁ := v₀ + h • rhs θ₀ v₀
    (htolEulerInnerSolve 2 errNorm tolfac ctrlFast rhs θ₀ θF v₀).1 =
      v₁ + h • rhs (θ₀ + h) v₁ := by
  intro h v₁
  simp only [htolEulerInnerSolve_apply, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
    nonautoVariableRollout_succ, nonautoVariableRollout_zero,
    ButcherTableau.forwardEulerTableau_explicitStepNonauto_eq]
  push_cast; norm_num; dsimp only [h, v₁]
  rw [show 2 * ((θF - θ₀) / 2) - (θF - θ₀) / 2 = (θF - θ₀) / 2 by ring]

private lemma exp_neg_quarter_err_le : |Real.exp (-(1 / 4 : ℝ)) - 3 / 4| ≤ 1 / 32 := by
  have h1 : (32 / 25 : ℝ) < Real.exp (1 / 4) := by
    have hpow4 : (Real.exp (1 / 4)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hlt : (32 / 25 : ℝ) ^ 4 < (Real.exp (1 / 4)) ^ 4 := by
      rw [hpow4]; linarith [Real.exp_one_gt_d9]
    exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num : 4 ≠ 0)).mp hlt
  have hhi : Real.exp (-(1 / 4 : ℝ)) < 25 / 32 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hlo : 3 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith

private lemma exp_neg_half_err_le : |Real.exp (-(1 / 2 : ℝ)) - 1 / 2| ≤ 1 / 8 := by
  have h1 : (8 / 5 : ℝ) < Real.exp (1 / 2) := by
    have hpow2 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hlt : (8 / 5 : ℝ) ^ 2 < (Real.exp (1 / 2)) ^ 2 := by
      rw [hpow2]; linarith [Real.exp_one_gt_d9]
    exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num : 2 ≠ 0)).mp hlt
  have hhi : Real.exp (-(1 / 2 : ℝ)) < 5 / 8 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hlo : 1 / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith

private lemma witness_stage1_loc_bound {Y : Fin 3 → Fin 2 → ℝ} (hY0 : Y 0 = ![1, 1]) :
    let fSlow : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ u ↦ ![-u 0 + u 1 / 4, 0]
    let fFast : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ u ↦ ![0, -2 * u 1]
    let v_1 : ℝ → Fin 2 → ℝ := fun θ ↦ ![1 - (3 / 4) * θ, Real.exp (-2 * θ)]
    ∀ k : ℕ, k < 2 →
      ‖nonautoLocalError (forwardEulerTableau.explicitStepNonauto
          (fun θ u ↦ fFast θ u + merk21Method.stageForcing fSlow 0 (1 / 2) Y 1 θ))
        v_1 ((0 : ℝ) + (k : ℝ) * (1 / 8))
        (((0 : ℝ) + ((k + 1 : ℕ) : ℝ) * (1 / 8)) - ((0 : ℝ) + (k : ℝ) * (1 / 8)))‖ ≤
        (((0 : ℝ) + ((k + 1 : ℕ) : ℝ) * (1 / 8)) - ((0 : ℝ) + (k : ℝ) * (1 / 8))) *
          (1 / 2 : ℝ) := by
  intro fSlow fFast v_1 k _
  have hstep : ((0 : ℝ) + ((k + 1 : ℕ) : ℝ) * (1 / 8)) - ((0 : ℝ) + (k : ℝ) * (1 / 8)) = 1 / 8 := by
    push_cast; ring
  rw [hstep, nonautoLocalError_apply, ButcherTableau.forwardEulerTableau_explicitStepNonauto_eq,
    merk21Method_stageForcing_one, hY0]
  let err := v_1 (0 + (k : ℝ) * (1 / 8)) + (1 / 8 : ℝ) •
    (fFast (0 + (k : ℝ) * (1 / 8)) (v_1 (0 + (k : ℝ) * (1 / 8))) + fSlow 0 ![1, 1]) -
    v_1 (0 + (k : ℝ) * (1 / 8) + 1 / 8)
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_; fin_cases j
  · change |err 0| ≤ _
    have h0 : err 0 = 0 := by dsimp [err]; simp [fFast, fSlow, v_1]; ring
    rw [h0, abs_zero]; norm_num
  · change |err 1| ≤ _
    have hexp_nn : 0 ≤ Real.exp (-2 * ((k : ℝ) * (1 / 8))) := (Real.exp_pos _).le
    have hexp_le1 : Real.exp (-2 * ((k : ℝ) * (1 / 8))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ (k : ℝ) * (1 / 8) by positivity])
    have h1 : err 1 =
        -(Real.exp (-2 * ((k : ℝ) * (1 / 8))) * (Real.exp (-(1 / 4 : ℝ)) - 3 / 4)) := by
      dsimp only [err, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fFast, fSlow, v_1]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_add]
      rw [show -2 * ((k : ℝ) * (1 / 8) + 1 / 8) = -2 * ((k : ℝ) * (1 / 8)) + -(1 / 4 : ℝ) by
        ring, Real.exp_add]; ring
    rw [h1, abs_neg, abs_mul, abs_of_nonneg hexp_nn]
    calc Real.exp (-2 * ((k : ℝ) * (1 / 8))) * |Real.exp (-(1 / 4 : ℝ)) - 3 / 4|
        ≤ 1 * (1 / 32) := mul_le_mul hexp_le1 exp_neg_quarter_err_le (abs_nonneg _) zero_le_one
      _ ≤ (1 / 8 : ℝ) * (1 / 2) := by norm_num

private lemma witness_stage2_loc_bound {Y : Fin 3 → Fin 2 → ℝ} (hY0 : Y 0 = ![1, 1])
    (hY1 : Y 1 = ![13 / 16, 9 / 16]) :
    let fSlow : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ u ↦ ![-u 0 + u 1 / 4, 0]
    let fFast : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ u ↦ ![0, -2 * u 1]
    let v_2 : ℝ → Fin 2 → ℝ := fun θ ↦ ![1 - (3 / 4) * θ + (5 / 32) * θ ^ 2, Real.exp (-2 * θ)]
    ∀ k : ℕ, k < 2 →
      ‖nonautoLocalError (forwardEulerTableau.explicitStepNonauto
          (fun θ u ↦ fFast θ u + merk21Method.stageForcing fSlow 0 (1 / 2) Y 2 θ))
        v_2 ((0 : ℝ) + (k : ℝ) * (1 / 4))
        (((0 : ℝ) + ((k + 1 : ℕ) : ℝ) * (1 / 4)) - ((0 : ℝ) + (k : ℝ) * (1 / 4)))‖ ≤
        (((0 : ℝ) + ((k + 1 : ℕ) : ℝ) * (1 / 4)) - ((0 : ℝ) + (k : ℝ) * (1 / 4))) *
          (1 / 2 : ℝ) := by
  intro fSlow fFast v_2 k _
  have hstep : ((0 : ℝ) + ((k + 1 : ℕ) : ℝ) * (1 / 4)) - ((0 : ℝ) + (k : ℝ) * (1 / 4)) = 1 / 4 := by
    push_cast; ring
  have hforc2_k : merk21Method.stageForcing fSlow 0 (1 / 2) Y 2 ((0 : ℝ) + (k : ℝ) * (1 / 4)) =
      ![-(3 / 4 : ℝ) + (5 / 16 : ℝ) * ((k : ℝ) * (1 / 4)), 0] := by
    have hm := merk21Method_stageForcing_two fSlow 0 (H := (1 / 2 : ℝ)) (by norm_num) Y
      ((k : ℝ) * (1 / 4))
    rw [zero_add] at hm; rw [zero_add, hm, hY0, hY1]
    ext j; fin_cases j
    · norm_num [fSlow]; ring
    · norm_num [fSlow]
  rw [hstep, nonautoLocalError_apply, ButcherTableau.forwardEulerTableau_explicitStepNonauto_eq,
    hforc2_k]
  let err := v_2 (0 + (k : ℝ) * (1 / 4)) + (1 / 4 : ℝ) •
    (fFast (0 + (k : ℝ) * (1 / 4)) (v_2 (0 + (k : ℝ) * (1 / 4))) +
      ![-(3 / 4 : ℝ) + (5 / 16 : ℝ) * ((k : ℝ) * (1 / 4)), 0]) -
    v_2 (0 + (k : ℝ) * (1 / 4) + 1 / 4)
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_; fin_cases j
  · change |err 0| ≤ _
    have h0 : err 0 = -(5 / 512) := by dsimp [err]; simp [fFast, v_2]; ring
    rw [h0]; norm_num
  · change |err 1| ≤ _
    have hexp_nn : 0 ≤ Real.exp (-2 * ((k : ℝ) * (1 / 4))) := (Real.exp_pos _).le
    have hexp_le1 : Real.exp (-2 * ((k : ℝ) * (1 / 4))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ (k : ℝ) * (1 / 4) by positivity])
    have h1 : err 1 =
        -(Real.exp (-2 * ((k : ℝ) * (1 / 4))) * (Real.exp (-(1 / 2 : ℝ)) - 1 / 2)) := by
      dsimp only [err, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fFast, v_2]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_add]
      rw [show -2 * ((k : ℝ) * (1 / 4) + 1 / 4) = -2 * ((k : ℝ) * (1 / 4)) + -(1 / 2 : ℝ) by
        ring, Real.exp_add]; ring
    rw [h1, abs_neg, abs_mul, abs_of_nonneg hexp_nn]
    calc Real.exp (-2 * ((k : ℝ) * (1 / 4))) * |Real.exp (-(1 / 2 : ℝ)) - 1 / 2|
        ≤ 1 * (1 / 8) := mul_le_mul hexp_le1 exp_neg_half_err_le (abs_nonneg _) zero_le_one
      _ = (1 / 4 : ℝ) * (1 / 2) := by norm_num

/-- Concrete non-degenerate intended-domain witness uniting `stepAttemptHTol`, `merk21Method`,
`htolEulerInnerSolve 2`, `htolNextTolfac`, and accumulated fast error bounds on the coupled 2D
linear ODE `fSlow _ u = ![-u 0 + u 1 / 4, 0]`, `fFast _ u = ![0, -2 * u 1]`, `y₀ = ![1, 1]` over
`[0, 1 / 2]` with `tolfac = 1 / 2`: computes exact stage vectors, non-zero `epsSlow`, positive
`epsFastNorm`, `nextH`, and `nextTolfac`, verifies the analytical stage trajectories `v_1, v_2`,
and applies `accumulatedFastError_bound_forwardEuler` and `accumulatedFastError_mri_sum_le` to
bound the accumulated stage error by `((3 / 2) * Real.exp 1) * (1 / 2) * (1 / 2)`. -/
theorem stepAttemptHTol_merk21_linear_witness :
    let w := wrmsWeights 0 (![1, 1] : Fin 2 → ℝ) ![1, 1]
    let ctrlSlowH := fun H_cur err ↦ iControllerStep H_cur err 1 (9 / 10) 2
    let ctrlSlowTol := fun tf err ↦ htolNextTolfac tf err 1 (9 / 10)
    let ctrlFast := fun h_cur err ↦ iControllerStep h_cur err 1 (9 / 10) 1
    let fSlow : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ u ↦ ![-u 0 + u 1 / 4, 0]
    let fFast : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ u ↦ ![0, -2 * u 1]
    let y₀ : Fin 2 → ℝ := ![1, 1]
    let res := stepAttemptHTol merk21Method (htolEulerInnerSolve 2 (wrmsNorm w))
      ctrlSlowH ctrlSlowTol ctrlFast (wrmsNorm w) fSlow fFast 0 (1 / 2) (1 / 2) y₀
    let v_1 : ℝ → Fin 2 → ℝ := fun θ ↦ ![1 - (3 / 4) * θ, Real.exp (-2 * θ)]
    let v_2 : ℝ → Fin 2 → ℝ := fun θ ↦ ![1 - (3 / 4) * θ + (5 / 32) * θ ^ 2, Real.exp (-2 * θ)]
    let eEnd : Fin 3 → Fin 2 → ℝ := ![0, res.stages 1 - v_1 (1 / 4), res.stages 2 - v_2 (1 / 2)]
    res.stages 0 = y₀ ∧ res.stages 1 = ![13 / 16, 9 / 16] ∧ res.yStar = ![165 / 256, 1 / 4] ∧
      res.yTilde = ![5 / 8, 1 / 4] ∧ res.epsSlow = ![-(5 / 256), 0] ∧
      0 < res.epsFastNorm ∧ 0 < res.nextH ∧ 0 < res.nextTolfac ∧
      (∀ θ : ℝ, HasDerivAt v_1
        (fFast θ (v_1 θ) + merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 1 θ) θ) ∧
      (∀ θ : ℝ, HasDerivAt v_2
        (fFast θ (v_2 θ) + merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 2 θ) θ) ∧
      ∑ i : Fin 3, ‖eEnd i‖ ≤ ((3 / 2 : ℝ) * Real.exp 1) * (1 / 2) * (1 / 2) := by
  intro w ctrlSlowH ctrlSlowTol ctrlFast fSlow fFast y₀ res v_1 v_2 eEnd
  have hw : ∀ j : Fin 2, w j = 1 := fun j ↦ by fin_cases j <;> norm_num [w]
  have hY0 : res.stages 0 = y₀ :=
    stepAttemptHTol_stages_zero merk21Method (htolEulerInnerSolve 2 (wrmsNorm w))
      ctrlSlowH ctrlSlowTol ctrlFast (wrmsNorm w) fSlow fFast 0 (1 / 2) (1 / 2) y₀
  have hpass := stepAttemptHTol_tolfac_passed_to_fast merk21Method_isExplicit
    (htolEulerInnerSolve 2 (wrmsNorm w)) ctrlSlowH ctrlSlowTol ctrlFast (wrmsNorm w)
    fSlow fFast 0 (1 / 2) (1 / 2) y₀
  have hinit1 : (∑ j : Fin 3, merk21Method.initWeights 1 j • res.stages j) = res.stages 0 := by
    rw [Fin.sum_univ_three]
    change (1 : ℝ) • res.stages 0 + (0 : ℝ) • res.stages 1 + (0 : ℝ) • res.stages 2 = res.stages 0
    simp
  have hinit2 : (∑ j : Fin 3, merk21Method.initWeights 2 j • res.stages j) = res.stages 0 := by
    rw [Fin.sum_univ_three]
    change (1 : ℝ) • res.stages 0 + (0 : ℝ) • res.stages 1 + (0 : ℝ) • res.stages 2 = res.stages 0
    simp
  have hθ0_1 : merk21Method.stageThetaZero 0 (1 / 2) 1 = 0 := by
    rw [ExplicitMRIMethod.stageThetaZero_apply]; change 0 + (0 : ℝ) * (1 / 2) = 0; norm_num
  have hθF_1 : merk21Method.stageThetaEnd 0 (1 / 2) 1 = 1 / 4 := by
    rw [ExplicitMRIMethod.stageThetaEnd_apply]; change 0 + (1 / 2 : ℝ) * (1 / 2) = 1 / 4; norm_num
  have hθ0_2 : merk21Method.stageThetaZero 0 (1 / 2) 2 = 0 := by
    rw [ExplicitMRIMethod.stageThetaZero_apply]; change 0 + (0 : ℝ) * (1 / 2) = 0; norm_num
  have hθF_2 : merk21Method.stageThetaEnd 0 (1 / 2) 2 = 1 / 2 := by
    rw [ExplicitMRIMethod.stageThetaEnd_apply]; change 0 + (1 : ℝ) * (1 / 2) = 1 / 2; norm_num
  have hY1 : res.stages 1 = ![13 / 16, 9 / 16] := by
    rw [hpass.1 (1 : Fin 3) (by decide), htolEulerInnerSolve_two_fst, hinit1, hθ0_1, hθF_1,
      merk21Method_stageForcing_one, merk21Method_stageForcing_one, hY0]
    ext k; fin_cases k <;> norm_num [fSlow, fFast, y₀]
  have hforc2_0 :
      merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 2 0 = fSlow 0 (res.stages 0) := by
    simpa using merk21Method_stageForcing_two fSlow 0 (H := (1 / 2 : ℝ)) (by norm_num) res.stages 0
  have hforc2_q : merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 2 (1 / 4) =
      fSlow (1 / 4) (res.stages 1) := by
    have hm :=
      merk21Method_stageForcing_two fSlow 0 (H := (1 / 2 : ℝ)) (by norm_num) res.stages (1 / 4)
    rw [zero_add] at hm; rw [hm, show (2 : ℝ) * ((1 / 4) / (1 / 2)) = 1 by norm_num, one_smul,
      show (0 : ℝ) + 1 / 2 * (1 / 2) = 1 / 4 by norm_num]; abel
  have hY2 : res.yStar = ![165 / 256, 1 / 4] := by
    change res.stages 2 = _
    rw [hpass.1 (2 : Fin 3) (by decide), htolEulerInnerSolve_two_fst, hinit2, hθ0_2, hθF_2,
      zero_add, show ((1 / 2 : ℝ) - 0) / 2 = 1 / 4 by norm_num, hforc2_0, hforc2_q, hY0, hY1]
    ext k; fin_cases k <;> norm_num [fSlow, fFast, y₀]
  have hYt : res.yTilde = ![5 / 8, 1 / 4] := by
    rw [hpass.2.1]
    change (htolEulerInnerSolve 2 (wrmsNorm w) (1 / 2) ctrlFast
      (fun θ u ↦ fFast θ u + merk21Method.embedForcing fSlow 0 (1 / 2) res.stages θ)
      (merk21Method.stageThetaZero 0 (1 / 2) 2) (merk21Method.stageThetaEnd 0 (1 / 2) 2)
      (∑ j : Fin 3, merk21Method.initWeights 2 j • res.stages j)).1 = ![5 / 8, 1 / 4]
    rw [htolEulerInnerSolve_two_fst, hinit2, hθ0_2, hθF_2,
      merk21Method_embedForcing, merk21Method_embedForcing, hY0]
    ext k; fin_cases k <;> norm_num [fSlow, fFast, y₀]
  have hepsS : res.epsSlow = ![-(5 / 256), 0] := by
    rw [stepAttemptHTol_epsSlow_eq, hYt, hY2]; ext k; fin_cases k <;> norm_num
  have hnormS_pos : 0 < wrmsNorm w res.epsSlow := by
    rw [wrmsNorm_def, Real.sqrt_pos, Fin.sum_univ_two, hw 0, hw 1, hepsS]; norm_num
  have hnextH_pos : 0 < res.nextH := by
    rw [stepAttemptHTol_nextH_eq]
    change 0 < iControllerStep (1 / 2) (wrmsNorm w (res.yTilde - res.yStar)) 1 (9 / 10) 2
    exact iControllerStep_pos (by norm_num) hnormS_pos one_pos (by norm_num) 2
  have hstage1_err_pos :
      0 < (htolEulerInnerSolve 2 (wrmsNorm w) (1 / 2) ctrlFast
        (fun θ u ↦ fFast θ u + merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 1 θ)
        (merk21Method.stageThetaZero 0 (1 / 2) 1) (merk21Method.stageThetaEnd 0 (1 / 2) 1)
        (∑ j : Fin 3, merk21Method.initWeights 1 j • res.stages j)).2 := by
    let rhs1 := fun θ u ↦ fFast θ u + merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 1 θ
    let h1 : ℝ := (1 / 4 - 0) / ((2 : ℕ) : ℝ)
    let d0 := heunTableau.explicitStepNonauto rhs1 0 h1 y₀ -
      forwardEulerTableau.explicitStepNonauto rhs1 0 h1 y₀
    have hd1 : d0 1 = 1 / 32 := by
      dsimp only [d0, rhs1, h1]
      rw [ButcherTableau.heunTableau_explicitStepNonauto_eq,
        ButcherTableau.forwardEulerTableau_explicitStepNonauto_eq]
      simp_rw [merk21Method_stageForcing_one, hY0]; simp [fSlow, fFast, y₀]; norm_num
    have h0_pos : 0 < wrmsNorm w d0 := by
      rw [wrmsNorm_def, Real.sqrt_pos, Fin.sum_univ_two, hw 0, hw 1, hd1]; positivity
    rw [htolEulerInnerSolve_apply, hinit1, hθ0_1, hθF_1, hY0]
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, additiveFastError_apply, div_one,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_mul, add_zero,
      nonautoVariableRollout_zero]
    exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg h0_pos (wrmsNorm_nonneg _ _))
  have hepsF_pos : 0 < res.epsFastNorm := by
    have hsum_nn : ∀ i : Fin 3, 0 ≤ (if i.1 = 0 then (0 : ℝ) else
        (htolEulerInnerSolve 2 (wrmsNorm w) (1 / 2) ctrlFast
          (fun θ u ↦ fFast θ u + merk21Method.stageForcing fSlow 0 (1 / 2) res.stages i θ)
          (merk21Method.stageThetaZero 0 (1 / 2) i) (merk21Method.stageThetaEnd 0 (1 / 2) i)
          (∑ j : Fin 3, merk21Method.initWeights i j • res.stages j)).2) := fun i ↦ by
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceIte]
        exact htolEulerInnerSolve_snd_nonneg 2 (wrmsNorm_nonneg w) (tolfac := (1 / 2 : ℝ))
          (by norm_num) ctrlFast _ _ _ _
    have hemb_nn := htolEulerInnerSolve_snd_nonneg 2 (wrmsNorm_nonneg w) (tolfac := (1 / 2 : ℝ))
      (by norm_num) ctrlFast
      (fun θ u ↦ fFast θ u + merk21Method.embedForcing fSlow 0 (1 / 2) res.stages θ)
      (merk21Method.stageThetaZero 0 (1 / 2) (ExplicitMRIMethod.lastStage 3))
      (merk21Method.stageThetaEnd 0 (1 / 2) (ExplicitMRIMethod.lastStage 3))
      (∑ j : Fin 3, merk21Method.initWeights (ExplicitMRIMethod.lastStage 3) j • res.stages j)
    have hle := Finset.single_le_sum (fun i _ ↦ hsum_nn i) (Finset.mem_univ (1 : Fin 3))
    simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at hle
    have hpass_eps : res.epsFastNorm = _ := hpass.2.2; linarith
  have hnextTolfac_pos : 0 < res.nextTolfac :=
    stepAttemptHTol_nextTolfac_pos merk21Method (htolEulerInnerSolve 2 (wrmsNorm w))
      ctrlSlowH ctrlFast (wrmsNorm w) fSlow fFast y₀ (by norm_num) one_pos (by norm_num) hepsF_pos
  have hexp_deriv : ∀ θ : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * θ)) θ := fun θ ↦
    (((hasDerivAt_id θ).const_mul (-2 : ℝ)).congr_deriv (mul_one _)).exp.congr_deriv
      (mul_comm _ _)
  have hv1_deriv : ∀ θ : ℝ, HasDerivAt v_1
      (fFast θ (v_1 θ) + merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 1 θ) θ := by
    intro θ; rw [merk21Method_stageForcing_one, hY0, hasDerivAt_pi]; intro k; fin_cases k
    · change HasDerivAt (fun s : ℝ ↦ 1 - (3 / 4 : ℝ) * s) _ θ
      exact (((hasDerivAt_id θ).const_mul (3 / 4 : ℝ)).const_sub 1).congr_deriv
        (by norm_num [v_1, fSlow, fFast, y₀])
    · change HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) _ θ
      exact (hexp_deriv θ).congr_deriv (by norm_num [v_1, fSlow, fFast, y₀])
  have hv2_deriv : ∀ θ : ℝ, HasDerivAt v_2
      (fFast θ (v_2 θ) + merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 2 θ) θ := by
    intro θ
    have hforc2_th : merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 2 θ =
        ![-(3 / 4 : ℝ) + (5 / 16 : ℝ) * θ, 0] := by
      have hm :=
        merk21Method_stageForcing_two fSlow 0 (H := (1 / 2 : ℝ)) (by norm_num) res.stages θ
      rw [zero_add] at hm; rw [hm, hY0, hY1]; ext k; fin_cases k
      · norm_num [fSlow, y₀]; ring
      · norm_num [fSlow]
    rw [hforc2_th, hasDerivAt_pi]; intro k; fin_cases k
    · change HasDerivAt (fun s : ℝ ↦ 1 - (3 / 4 : ℝ) * s + (5 / 32 : ℝ) * s ^ 2) _ θ
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (3 / 4 : ℝ) * s) (-(3 / 4 : ℝ)) θ :=
        (((hasDerivAt_id θ).const_mul (3 / 4 : ℝ)).const_sub 1).congr_deriv (by norm_num)
      have hquad : HasDerivAt (fun s : ℝ ↦ (5 / 32 : ℝ) * s ^ 2) ((5 / 16 : ℝ) * θ) θ :=
        ((hasDerivAt_pow 2 θ).const_mul (5 / 32 : ℝ)).congr_deriv (by ring)
      exact (hlin.fun_add hquad).congr_deriv (by norm_num [v_2, fFast])
    · change HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) _ θ
      exact (hexp_deriv θ).congr_deriv (by norm_num [v_2, fFast])
  have hfast_lip : ∀ t : ℝ, ∀ u w : Fin 2 → ℝ, ‖fFast t u - fFast t w‖ ≤ 2 * ‖u - w‖ := by
    intro _ u w
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (norm_nonneg _))).mpr fun k ↦ ?_
    fin_cases k
    · simp [fFast]
    · have hcomp : ‖(fFast 0 u - fFast 0 w) 1‖ = 2 * ‖(u - w) 1‖ := by
        simp only [fFast, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.norm_eq_abs, ← mul_sub, abs_mul, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      exact hcomp.le.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - w) 1) zero_le_two)
  have h1_stage_eq : res.stages 1 =
      nonautoVariableRollout (forwardEulerTableau.explicitStepNonauto
          (fun θ u ↦ fFast θ u + merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 1 θ))
        (fun k : ℕ ↦ (0 : ℝ) + (k : ℝ) * (1 / 8)) (v_1 0) 2 := by
    have hv10 : v_1 0 = y₀ := by ext k; fin_cases k <;> norm_num [v_1, y₀]
    rw [hpass.1 (1 : Fin 3) (by decide), hinit1, hY0, hθ0_1, hθF_1, hv10, htolEulerInnerSolve_apply]
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add]; congr 2; ext k; norm_num
  have he1 : ‖eEnd 1‖ ≤ Real.exp (2 * (1 / 4 : ℝ)) * (1 / 4) * (1 / 2) := by
    have hb := accumulatedFastError_bound_forwardEuler fFast
      (merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 1) hfast_lip zero_le_two
      (by norm_num) (θ₀ := (0 : ℝ)) (θF := (1 / 4 : ℝ)) (θ := fun k : ℕ ↦ 0 + (k : ℝ) * (1 / 8))
      (M := 2) (v_i := v_1) (by norm_num) (by norm_num)
      (fun k _ ↦ by push_cast; linarith) (witness_stage1_loc_bound hY0) (le_refl 2)
    rwa [show ((0 : ℝ) + ((0 : ℕ) : ℝ) * (1 / 8)) = 0 by norm_num,
      show ((0 : ℝ) + ((2 : ℕ) : ℝ) * (1 / 8)) = 1 / 4 by norm_num, ← h1_stage_eq, sub_zero] at hb
  have h2_stage_eq : res.stages 2 =
      nonautoVariableRollout (forwardEulerTableau.explicitStepNonauto
          (fun θ u ↦ fFast θ u + merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 2 θ))
        (fun k : ℕ ↦ (0 : ℝ) + (k : ℝ) * (1 / 4)) (v_2 0) 2 := by
    have hv20 : v_2 0 = y₀ := by ext k; fin_cases k <;> norm_num [v_2, y₀]
    rw [hpass.1 (2 : Fin 3) (by decide), hinit2, hY0, hθ0_2, hθF_2, hv20, htolEulerInnerSolve_apply]
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add]; congr 2; ext k; norm_num
  have he2 : ‖eEnd 2‖ ≤ Real.exp (2 * (1 / 2 : ℝ)) * (1 / 2) * (1 / 2) := by
    have hb := accumulatedFastError_bound_forwardEuler fFast
      (merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 2) hfast_lip zero_le_two
      (by norm_num) (θ₀ := (0 : ℝ)) (θF := (1 / 2 : ℝ)) (θ := fun k : ℕ ↦ 0 + (k : ℝ) * (1 / 4))
      (M := 2) (v_i := v_2) (by norm_num) (by norm_num)
      (fun k _ ↦ by push_cast; linarith) (witness_stage2_loc_bound hY0 hY1) (le_refl 2)
    rwa [show ((0 : ℝ) + ((0 : ℕ) : ℝ) * (1 / 4)) = 0 by norm_num,
      show ((0 : ℝ) + ((2 : ℕ) : ℝ) * (1 / 4)) = 1 / 2 by norm_num, ← h2_stage_eq, sub_zero] at hb
  have hmri_sum : ∑ i : Fin 3, ‖eEnd i‖ ≤ ((3 / 2 : ℝ) * Real.exp 1) * (1 / 2) * (1 / 2) := by
    let χ : Fin 3 → ℝ := ![Real.exp 0, Real.exp (2 * (1 / 4 : ℝ)), Real.exp (2 * (1 / 2 : ℝ))]
    have herr : ∀ i : Fin 3, ‖eEnd i‖ ≤ χ i * merk21Method.stageLength (1 / 2) i * (1 / 2) := by
      intro i; fin_cases i
      · rw [ExplicitMRIMethod.stageLength_apply]
        change ‖(0 : Fin 2 → ℝ)‖ ≤ χ 0 * ((0 - 0) * (1 / 2)) * (1 / 2); simp
      · change ‖eEnd 1‖ ≤ χ 1 * merk21Method.stageLength (1 / 2) 1 * (1 / 2)
        refine he1.trans_eq ?_; rw [ExplicitMRIMethod.stageLength_apply]; dsimp only [χ]
        change Real.exp (2 * (1 / 4 : ℝ)) * (1 / 4) * (1 / 2) =
          Real.exp (2 * (1 / 4 : ℝ)) * ((1 / 2 - 0) * (1 / 2)) * (1 / 2); norm_num
      · change ‖eEnd 2‖ ≤ χ 2 * merk21Method.stageLength (1 / 2) 2 * (1 / 2)
        refine he2.trans_eq ?_; rw [ExplicitMRIMethod.stageLength_apply]; dsimp only [χ]
        change Real.exp (2 * (1 / 2 : ℝ)) * (1 / 2) * (1 / 2) =
          Real.exp (2 * (1 / 2 : ℝ)) * ((1 - 0) * (1 / 2)) * (1 / 2); norm_num
    have hsup : Finset.sup' Finset.univ ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ χ = Real.exp 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
        ((Finset.le_sup' χ (Finset.mem_univ (2 : Fin 3))).trans_eq' (by simp [χ]))
      rcases i with ⟨i, hi⟩; interval_cases i
      · change χ 0 ≤ Real.exp 1; dsimp only [χ]; exact Real.exp_le_exp.mpr (by norm_num)
      · change χ 1 ≤ Real.exp 1; dsimp only [χ]; exact Real.exp_le_exp.mpr (by norm_num)
      · change χ 2 ≤ Real.exp 1; dsimp only [χ]; exact Real.exp_le_exp.mpr (by norm_num)
    have hsum_mri := accumulatedFastError_mri_sum_le (by decide : 0 < 3) merk21Method
      (H_n := (1 / 2 : ℝ)) (tolfac := (1 / 2 : ℝ)) (c := (3 / 2 : ℝ)) (χ := χ) (eEnd := eEnd)
      (by norm_num) (fun i ↦ mul_nonneg (sub_nonneg.mpr (merk21Method_isNormalized.2.2.2.2.2.1 i))
        (by norm_num))
      (merk21Method_sum_stageLength (1 / 2)) herr
    rwa [hsup] at hsum_mri
  exact ⟨hY0, hY1, hY2, hYt, hepsS, hepsF_pos, hnextH_pos, hnextTolfac_pos,
    hv1_deriv, hv2_deriv, hmri_sum⟩

end HTolControl

end Papers.arxiv_2510_14964
