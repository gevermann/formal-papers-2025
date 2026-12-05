module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2511_11122.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.ExpDecay
import Papers.arxiv_2511_11122.BellmanProps
import Papers.arxiv_2511_11122.CostAndLipschitz
import Papers.arxiv_2511_11122.DecayExtraction
import Papers.arxiv_2511_11122.Gronwall
import Papers.arxiv_2511_11122.TailExpIntegral

/-!
# Variational and Objective Convergence Rates

Exponential convergence rates for the discounted value function and objective values along
optimal, quasi-optimal, and sampled quasi-optimal trajectories from Yuyang Huang, Dante Kalise,
and Hicham Kouhkouh, *Non-Convex Global Optimization as an Optimal Stabilization Problem:
Convergence Rates* (`arXiv:2511.11122`, `main.tex`), verified under
standard Lean axioms.

## Source correspondence
- Section 3.1 (`main.tex:511-547`):
  `shiftedValueFun_le_exp_of_isOptimalCtrl`, `valueFun_sub_le_exp_of_isOptimalCtrl`,
  `valueFun_sub_le_exp_of_hasValuePL`.
- Section 3.2 (`main.tex:554-708`, `\label{cor: vertical 1}` and Hölder corollary):
  `exists_subseq_obj_le_exp_of_isOptimalCtrl`, `liminf_obj_eq_globalMinVal_of_isOptimalCtrl`,
  `obj_sub_le_exp_of_isHolderObj_of_isOptimalCtrl`.
- Section 3.3 (`main.tex:756-920`):
  `shiftedValueFun_le_exp_add_of_isQuasiOptCtrl`,
  `shiftedValueFun_le_exp_add_of_isQuasiOptCtrl_of_cost_zero`,
  `exists_subseq_obj_le_exp_add_of_isQuasiOptCtrl`,
  `exists_subseq_obj_le_exp_add_of_isQuasiOptCtrl_one`,
  `obj_sub_le_exp_add_of_isHolderObj_of_isQuasiOptCtrl`.
- Section 3.3 (`main.tex:940-1024`):
  `shiftedValueFun_le_exp_of_isSampledQuasiOptCtrl_and_ae_quasiOpt`,
  `tendsto_lam_mul_valueFun_of_isSampledQuasiOptCtrl_and_ae_quasiOpt`,
  `exists_isSampledQuasiOptCtrl_not_exp_decay`.

## Formalization notes
- **Section 3.3 (`main.tex:761-765`)**: Assumption `(C)`
  bounds the shifted cost functional almost everywhere on `[0, ∞)`, whereas `t = 0` has Lebesgue
  measure zero. Passing to the limit along a sequence `t_k → 0⁺` in the full-measure set yields
  the unconditional prefactor `1 + ‖η‖_{L^∞([0, ∞))}`
  (`shiftedValueFun_le_exp_add_of_isQuasiOptCtrl`); when `(C)` also holds at `t = 0`, the paper's
  prefactor `1 + η(0)` holds verbatim
  (`shiftedValueFun_le_exp_add_of_isQuasiOptCtrl_of_cost_zero`).
- **Section 3.3 (`main.tex:868, 876, 898, 919`)**:
  integrating the differential inequality `dJ̃/dt ≤ -(K - λ) J̃ + K ε` from Theorem 3.4 gives
  `K ε / (K - λ)` rather than `ε / (K - λ)` at `main.tex:868`, so the sharp residual factor is
  `1 + λ (K - λ)⁻¹ = K (K - λ)⁻¹` (bounded above by `1 + K (K - λ)⁻¹`, and by `1 + (K - λ)⁻¹`
  when `λ ≤ 1`); in addition, multiplying `(1 - exp(-λ δ))⁻¹ ≤ 1 + (λ δ)⁻¹` by `λ` gives
  `λ + δ⁻¹` rather than `λ (λ + δ⁻¹)` at `main.tex:898, 919`.
- **Section 3.3 (`main.tex:940-1024`)**: the proof at
  `main.tex:954-959` applies `\eqref{epsilon in proof}` for all `t ∈ [τ_i, τ_{i+1})`, which
  requires inter-sample a.e. quasi-optimality rather than `(C_Δ)` at the discrete times `τ_i`
  alone (`shiftedValueFun_le_exp_of_isSampledQuasiOptCtrl_and_ae_quasiOpt`). Without inter-sample
  quasi-optimality, discrete `(C_Δ)` alone does not imply exponential decay even when `0 < θ`
  (`exists_isSampledQuasiOptCtrl_not_exp_decay`).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2511_11122

variable {n : ℕ}

/-! ### Running-cost tail-integral representation -/

private def shiftedRunningCost (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)

private lemma shiftedRunningCost_integrableOn {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα : IsAdmissibleCtrl M α) :
    IntegrableOn (fun s ↦ shiftedRunningCost f x α s * Real.exp (-lam * s)) (Ioi 0) volume :=
  hα.costFunctional_integrableOn hlam hf.shiftedObj x

private lemma shiftedCostFunctional_eq_tailExpIntegral {lam M : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n))
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsAdmissibleCtrl M α) {t : ℝ} (ht : 0 ≤ t) :
    shiftedCostFunctional lam f (ctrlTrajectory x α t) (fun r ↦ α (r + t)) =
      tailExpIntegral lam (shiftedRunningCost f x α) t := by
  rw [← tailExpIntegral_shift, tailExpIntegral_def, shiftedCostFunctional_def,
    costFunctional_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  simp only [shiftedRunningCost, sub_zero]
  rw [ctrlTrajectory_shift x hα ht hr.out.le, add_comm r t]

private lemma shiftedValueFun_le_tailExpIntegral {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα : IsAdmissibleCtrl M α) {t : ℝ} (ht : 0 ≤ t) :
    shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
      tailExpIntegral lam (shiftedRunningCost f x α) t := by
  rw [← shiftedCostFunctional_eq_tailExpIntegral x hα ht, shiftedValueFun_def,
    shiftedCostFunctional_def]
  exact valueFun_le_costFunctional hlam hf.shiftedObj (hα.shift ht)

private lemma setIntegral_shiftedObj_le_exp_mul_tailExpIntegral {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα : IsAdmissibleCtrl M α) :
    IntegrableOn (fun r ↦ (f (ctrlTrajectory x α r) - globalMinVal f) * Real.exp (-lam * r))
      (Ioi 0) volume ∧
    ∀ t ≥ 0,
      ∫ r in Ioi t, (f (ctrlTrajectory x α r) - globalMinVal f) * Real.exp (-lam * r) ≤
        Real.exp (-lam * t) * tailExpIntegral lam (shiftedRunningCost f x α) t := by
  have hcont : ContinuousOn (fun r ↦ f (ctrlTrajectory x α r) - globalMinVal f) (Ici 0) :=
    (hf.continuous.comp_continuousOn (ctrlTrajectory_continuousOn x hα)).sub continuousOn_const
  have hInt_obj : IntegrableOn
      (fun r ↦ (f (ctrlTrajectory x α r) - globalMinVal f) * Real.exp (-lam * r))
      (Ioi 0) volume := by
    refine integrableOn_mul_exp_neg_of_abs_le (B := fHigh - fLow) hlam
      ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    have h0 : 0 ≤ f (ctrlTrajectory x α r) - globalMinVal f :=
      sub_nonneg.2 (hf.low_eq_globalMinVal ▸ hf.le_apply _)
    rw [abs_of_nonneg h0, ← hf.low_eq_globalMinVal]
    linarith [hf.apply_le (ctrlTrajectory x α r)]
  refine ⟨hInt_obj, fun t ht ↦ ?_⟩
  have hInt_run := (shiftedRunningCost_integrableOn hlam hf x hα).mono_set (Ioi_subset_Ioi ht)
  have hmono : ∫ r in Ioi t, (f (ctrlTrajectory x α r) - globalMinVal f) * Real.exp (-lam * r) ≤
      ∫ r in Ioi t, shiftedRunningCost f x α r * Real.exp (-lam * r) := by
    refine setIntegral_mono_on (hInt_obj.mono_set (Ioi_subset_Ioi ht)) hInt_run measurableSet_Ioi
      fun r _ ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    simp only [shiftedRunningCost, shiftedObj_apply]
    linarith [sq_nonneg ‖α r‖]
  refine hmono.trans_eq ?_
  rw [tailExpIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [← mul_assoc, mul_comm (Real.exp (-lam * t)), mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma abs_shiftedObj_ctrlTrajectory_sub_le {M fLow fHigh L θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hHol : IsHolderObj f fLow fHigh L θ)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα : IsAdmissibleCtrl M α) {t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) :
    |(f (ctrlTrajectory x α r) - globalMinVal f) -
        (f (ctrlTrajectory x α t) - globalMinVal f)| ≤
      (L * M ^ θ) * (r - t) ^ θ := by
  obtain ⟨_, hL, hθ, _, hhol_f⟩ := isHolderObj_iff.1 hHol
  have hM : 0 ≤ M := hα.nonneg_bound
  have hsub : (f (ctrlTrajectory x α r) - globalMinVal f) -
      (f (ctrlTrajectory x α t) - globalMinVal f) =
      f (ctrlTrajectory x α r) - f (ctrlTrajectory x α t) := by ring
  rw [hsub]
  have hdist := norm_ctrlTrajectory_sub_le x hα ht (ht.trans htr)
  rw [abs_of_nonneg (sub_nonneg.2 htr)] at hdist
  calc
    |f (ctrlTrajectory x α r) - f (ctrlTrajectory x α t)| ≤
        L * ‖ctrlTrajectory x α r - ctrlTrajectory x α t‖ ^ θ := hhol_f _ _
    _ ≤ L * (M * (r - t)) ^ θ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hθ.le) hL.le
    _ = (L * M ^ θ) * (r - t) ^ θ := by
      rw [Real.mul_rpow hM (sub_nonneg.2 htr), mul_assoc]

/-! ### Optimal variational convergence -/

/-- Along an optimal control `α`, every forward time-shift `r ↦ α (r + t)` (`t ≥ 0`) remains
optimal from the corresponding state `ctrlTrajectory x α t`. -/
lemma IsOptimalCtrl.shift {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hopt : IsOptimalCtrl lam M f x α) {t : ℝ} (ht : 0 ≤ t) :
    IsOptimalCtrl lam M f (ctrlTrajectory x α t) (fun r ↦ α (r + t)) := by
  rw [isOptimalCtrl_iff]
  refine ⟨hopt.admissible.shift ht, ?_⟩
  have hcon := (bellmanMonotoneFun_const_iff_isOptimalCtrl hlam hf x hopt.admissible).2
    hopt 0 le_rfl t ht
  rw [bellmanMonotoneFun_zero, bellmanMonotoneFun_apply] at hcon
  have hIoo : (∫ s in Ioo (0 : ℝ) t,
      ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) =
      ∫ s in (0 : ℝ)..t,
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s) := by
    rw [intervalIntegral.integral_of_le ht, setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [hIoo] at hcon
  have hsp := costFunctional_split hlam ht hf x hopt.admissible
  exact mul_left_cancel₀ (Real.exp_pos (-lam * t)).ne' (by linarith [hopt.cost_eq])

private lemma shiftedValueFun_eq_tailExpIntegral_of_isOptimalCtrl {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) {t : ℝ} (ht : 0 ≤ t) :
    shiftedValueFun lam M f (ctrlTrajectory x α t) =
      tailExpIntegral lam (shiftedRunningCost f x α) t := by
  rw [← shiftedCostFunctional_eq_tailExpIntegral x hopt.admissible ht,
    shiftedCostFunctional_eq_costFunctional_sub hlam hf _ (hopt.admissible.shift ht),
    shiftedValueFun_eq_valueFun_sub hlam hopt.admissible.nonneg_bound hf _,
    (hopt.shift hlam hf ht).cost_eq]

private lemma tendsto_lam_mul_valueFun_of_shifted_exp_decay {lam M fLow fHigh C ρ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hf : IsNiceObj f fLow fHigh) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hdecay : ∀ t ≥ 0, shiftedValueFun lam M f (ctrlTrajectory x α t) ≤ C * Real.exp (-ρ * t)) :
    Tendsto (fun t ↦ lam * valueFun lam M f (ctrlTrajectory x α t)) atTop
      (𝓝 (globalMinVal f)) := by
  have hexp : Tendsto (fun t ↦ Real.exp (-ρ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hρ))
  have htop : Tendsto (fun t ↦ globalMinVal f + lam * (C * Real.exp (-ρ * t))) atTop
      (𝓝 (globalMinVal f)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul hexp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    have hnn := shiftedValueFun_nonneg hlam hM hf (ctrlTrajectory x α t)
    rw [shiftedValueFun_eq_valueFun_sub hlam hM hf _] at hnn
    have hmul := mul_le_mul_of_nonneg_left hnn hlam.le
    rw [mul_zero, mul_sub, mul_div_cancel₀ _ hlam.ne'] at hmul
    linarith
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hle := hdecay t ht
    rw [shiftedValueFun_eq_valueFun_sub hlam hM hf _] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hlam.le
    rw [mul_sub, mul_div_cancel₀ _ hlam.ne'] at hmul
    linarith

/-- Exponential decay of `shiftedValueFun` and asymptotic convergence of `lam * valueFun` to
`globalMinVal f` along any optimal trajectory. -/
theorem shiftedValueFun_le_exp_of_isOptimalCtrl
    {lam M K fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) :
    (∀ t ≥ 0,
      0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        Real.exp (-(K - lam) * t) * shiftedValueFun lam M f x) ∧
    Tendsto (fun t ↦ lam * valueFun lam M f (ctrlTrajectory x α t)) atTop
      (𝓝 (globalMinVal f)) := by
  have hlam : 0 < lam := hB.lam_pos
  have hM : 0 ≤ M := hopt.admissible.nonneg_bound
  have hInt := shiftedRunningCost_integrableOn hlam hf x hopt.admissible
  have hmain : ∀ t ≥ 0,
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        Real.exp (-(K - lam) * t) * shiftedValueFun lam M f x := by
    intro t ht
    have hgron := le_exp_neg_mul_of_ae_hasDerivAt_le (a := 0) (b := t)
      (g := tailExpIntegral lam (shiftedRunningCost f x α))
      (g' := fun s ↦ lam * tailExpIntegral lam (shiftedRunningCost f x α) s -
        shiftedRunningCost f x α s)
      (δ := K - lam) ht
      (tailExpIntegral_absolutelyContinuousOnInterval hInt ht)
      (tailExpIntegral_ae_hasDerivAt_Ioc hInt le_rfl) ?_ t ⟨ht, le_rfl⟩
    · rw [sub_zero, ← shiftedValueFun_eq_tailExpIntegral_of_isOptimalCtrl hlam hf hopt ht,
        ← shiftedValueFun_eq_tailExpIntegral_of_isOptimalCtrl hlam hf hopt le_rfl,
        ctrlTrajectory_zero] at hgron
      exact hgron
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 ≤ s := hs.1.le
      rw [← shiftedValueFun_eq_tailExpIntegral_of_isOptimalCtrl hlam hf hopt hs0]
      have hpl := hB.le_shiftedObj (ctrlTrajectory x α s)
      simp only [shiftedRunningCost]
      linarith [sq_nonneg ‖α s‖]
  refine ⟨fun t ht ↦ ⟨shiftedValueFun_nonneg hlam hM hf _, hmain t ht⟩, ?_⟩
  exact tendsto_lam_mul_valueFun_of_shifted_exp_decay hlam hM (sub_pos.2 hB.lam_lt_K) hf
    fun t ht ↦ by rw [mul_comm]; exact hmain t ht

/-- Exponential variational convergence stated directly in terms of
`valueFun lam M f (ctrlTrajectory x α t) - globalMinVal f / lam`. -/
theorem valueFun_sub_le_exp_of_isOptimalCtrl
    {lam M K fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) :
    (∀ t ≥ 0,
      0 ≤ valueFun lam M f (ctrlTrajectory x α t) - globalMinVal f / lam ∧
      valueFun lam M f (ctrlTrajectory x α t) - globalMinVal f / lam ≤
        Real.exp (-(K - lam) * t) * (valueFun lam M f x - globalMinVal f / lam)) ∧
    Tendsto (fun t ↦ lam * valueFun lam M f (ctrlTrajectory x α t)) atTop
      (𝓝 (globalMinVal f)) := by
  obtain ⟨hbd, htend⟩ := shiftedValueFun_le_exp_of_isOptimalCtrl hf hB hopt
  have hM : 0 ≤ M := hopt.admissible.nonneg_bound
  refine ⟨fun t ht ↦ ?_, htend⟩
  have ht_bd := hbd t ht
  rwa [shiftedValueFun_eq_valueFun_sub hB.lam_pos hM hf (ctrlTrajectory x α t),
    shiftedValueFun_eq_valueFun_sub hB.lam_pos hM hf x] at ht_bd

/-- Unshifted `HasValuePL` specialization of `valueFun_sub_le_exp_of_isOptimalCtrl` when
`0 ≤ fLow`. -/
theorem valueFun_sub_le_exp_of_hasValuePL
    {lam M K fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hfLow : 0 ≤ fLow) (hPL : HasValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) :
    (∀ t ≥ 0,
      0 ≤ valueFun lam M f (ctrlTrajectory x α t) - globalMinVal f / lam ∧
      valueFun lam M f (ctrlTrajectory x α t) - globalMinVal f / lam ≤
        Real.exp (-(K - lam) * t) * (valueFun lam M f x - globalMinVal f / lam)) ∧
    Tendsto (fun t ↦ lam * valueFun lam M f (ctrlTrajectory x α t)) atTop
      (𝓝 (globalMinVal f)) :=
  valueFun_sub_le_exp_of_isOptimalCtrl hf
    (hPL.to_shifted hf hfLow hopt.admissible.nonneg_bound) hopt

/-! ### Subsequence and Hölder objective convergence -/

private lemma setIntegral_shiftedObj_le_exp_of_isOptimalCtrl
    {lam M K fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) :
    IntegrableOn (fun r ↦ (f (ctrlTrajectory x α r) - globalMinVal f) * Real.exp (-lam * r))
      (Ioi 0) volume ∧
    ∀ t ≥ 0,
      ∫ r in Ioi t, (f (ctrlTrajectory x α r) - globalMinVal f) * Real.exp (-lam * r) ≤
        shiftedValueFun lam M f x * Real.exp (-K * t) := by
  obtain ⟨hInt_obj, htail_le⟩ :=
    setIntegral_shiftedObj_le_exp_mul_tailExpIntegral hB.lam_pos hf x hopt.admissible
  obtain ⟨hval_decay, _⟩ := shiftedValueFun_le_exp_of_isOptimalCtrl hf hB hopt
  refine ⟨hInt_obj, fun t ht ↦ (htail_le t ht).trans ?_⟩
  rw [← shiftedValueFun_eq_tailExpIntegral_of_isOptimalCtrl hB.lam_pos hf hopt ht]
  calc
    Real.exp (-lam * t) * shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        Real.exp (-lam * t) * (Real.exp (-(K - lam) * t) * shiftedValueFun lam M f x) :=
      mul_le_mul_of_nonneg_left (hval_decay t ht).2 (Real.exp_pos _).le
    _ = shiftedValueFun lam M f x * (Real.exp (-lam * t) * Real.exp (-(K - lam) * t)) := by ring
    _ = shiftedValueFun lam M f x * Real.exp (-K * t) := by
      rw [← Real.exp_add]
      congr 2
      ring

/-- Sliding-window subsequence exponential objective convergence along an optimal trajectory, and
identification of the asymptotic limit inferior with `globalMinVal f`. -/
theorem exists_subseq_obj_le_exp_of_isOptimalCtrl
    {lam M K fLow fHigh h : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) (hh : 0 < h) :
    (∃ s : ℝ → ℝ,
      (∀ t ≥ 0, s t ∈ Icc t (t + h)) ∧
      Tendsto s atTop atTop ∧
      ∀ t ≥ 0,
        0 ≤ f (ctrlTrajectory x α (s t)) - globalMinVal f ∧
        f (ctrlTrajectory x α (s t)) - globalMinVal f ≤
          (shiftedValueFun lam M f x * Real.exp (lam * h) / h) *
            Real.exp (-(K - lam) * t)) ∧
    liminf (fun t ↦ f (ctrlTrajectory x α t)) atTop = globalMinVal f := by
  let g : ℝ → ℝ := fun r ↦ f (ctrlTrajectory x α r) - globalMinVal f
  have hg_cont : ContinuousOn g (Ici 0) :=
    (hf.continuous.comp_continuousOn (ctrlTrajectory_continuousOn x hopt.admissible)).sub
      continuousOn_const
  have hg0 : ∀ t ≥ 0, 0 ≤ g t :=
    fun _ _ ↦ sub_nonneg.2 (hf.low_eq_globalMinVal ▸ hf.le_apply _)
  obtain ⟨hInt_obj, hint⟩ := setIntegral_shiftedObj_le_exp_of_isOptimalCtrl hf hB hopt
  have hwin := intervalIntegral_le_of_setIntegral_Ioi_mul_exp_neg
    (C₀ := shiftedValueFun lam M f x) (K := K) (D₀ := 0) hh.le hB.lam_pos.le
    hg_cont hg0 hInt_obj (fun t ht ↦ by dsimp only [g]; rw [zero_mul, add_zero]; exact hint t ht)
  obtain ⟨s, hs_mem, hs_tend, hs_bd⟩ := exists_seq_le_of_intervalIntegral_le_exp
    (A := shiftedValueFun lam M f x * Real.exp (lam * h)) (ρ := K - lam) hh hg_cont hg0
    (fun t ht ↦ by have hw := hwin t ht; rwa [zero_mul, add_zero] at hw)
  refine ⟨⟨s, hs_mem, hs_tend, hs_bd⟩, ?_⟩
  have hlim_g : liminf g atTop = 0 :=
    liminf_eq_zero_of_exists_seq_le_exp (sub_pos.2 hB.lam_lt_K) hg0 hs_tend
      fun t ht ↦ (hs_bd t ht).2
  let F : ℝ → ℝ := fun t ↦ f (ctrlTrajectory x α t)
  have hF_cobdd : atTop.IsCoboundedUnder (· ≥ ·) F := by
    refine ⟨fHigh, fun a ha ↦ ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨t, hta⟩ := ha.exists
    exact hta.trans (hf.apply_le _)
  have hge : globalMinVal f ≤ liminf F atTop :=
    le_liminf_of_le hF_cobdd (.of_forall fun t ↦ hf.low_eq_globalMinVal ▸ hf.le_apply _)
  refine le_antisymm ?_ hge
  by_contra! hgt
  set c := (globalMinVal f + liminf F atTop) / 2
  have hc_lt : c < liminf F atTop := by dsimp [c]; linarith
  have hev : ∀ᶠ t in atTop, c - globalMinVal f ≤ g t := by
    filter_upwards [eventually_lt_of_lt_liminf hc_lt
      ⟨fLow, Filter.eventually_map.2 (.of_forall fun t ↦ hf.le_apply _)⟩] with t ht
    dsimp only [g, F] at ht ⊢
    linarith
  have hg_cobdd : atTop.IsCoboundedUnder (· ≥ ·) g := by
    refine ⟨fHigh - globalMinVal f, fun a ha ↦ ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨t, hta⟩ := ha.exists
    exact hta.trans (sub_le_sub_right (hf.apply_le _) _)
  have hle0 : c - globalMinVal f ≤ liminf g atTop := le_liminf_of_le hg_cobdd hev
  rw [hlim_g] at hle0
  dsimp only [c] at hle0
  linarith

/-- Window-free subsequence objective convergence and `liminf` identification along an optimal
trajectory. -/
theorem liminf_obj_eq_globalMinVal_of_isOptimalCtrl
    {lam M K fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) :
    (∃ s : ℝ → ℝ,
      Tendsto s atTop atTop ∧
      ∀ t ≥ 0,
        0 ≤ f (ctrlTrajectory x α (s t)) - globalMinVal f ∧
        f (ctrlTrajectory x α (s t)) - globalMinVal f ≤
          (shiftedValueFun lam M f x * Real.exp lam) * Real.exp (-(K - lam) * t)) ∧
    liminf (fun t ↦ f (ctrlTrajectory x α t)) atTop = globalMinVal f := by
  obtain ⟨⟨s, _, hs_tend, hs_bd⟩, hlim⟩ :=
    exists_subseq_obj_le_exp_of_isOptimalCtrl hf hB hopt one_pos
  refine ⟨⟨s, hs_tend, fun t ht ↦ ?_⟩, hlim⟩
  simpa [mul_one, div_one] using hs_bd t ht

/-- Pointwise exponential objective convergence along an optimal trajectory under `(L, θ)`-Hölder
continuity of `f`. -/
theorem obj_sub_le_exp_of_isHolderObj_of_isOptimalCtrl
    {lam M K fLow fHigh L θ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hHol : IsHolderObj f fLow fHigh L θ) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) :
    ∀ t ≥ 0,
      0 ≤ f (ctrlTrajectory x α t) - globalMinVal f ∧
      f (ctrlTrajectory x α t) - globalMinVal f ≤
        (L * M ^ θ + (1 + lam) * shiftedValueFun lam M f x) *
          Real.exp (-(θ / (1 + θ)) * (K - lam) * t) := by
  obtain ⟨hf, hL, hθ, _, _⟩ := isHolderObj_iff.1 hHol
  have hM : 0 ≤ M := hopt.admissible.nonneg_bound
  let g : ℝ → ℝ := fun r ↦ f (ctrlTrajectory x α r) - globalMinVal f
  have hg_cont : ContinuousOn g (Ici 0) :=
    (hf.continuous.comp_continuousOn (ctrlTrajectory_continuousOn x hopt.admissible)).sub
      continuousOn_const
  have hg0 : ∀ t ≥ 0, 0 ≤ g t :=
    fun _ _ ↦ sub_nonneg.2 (hf.low_eq_globalMinVal ▸ hf.le_apply _)
  obtain ⟨_, hint⟩ := setIntegral_shiftedObj_le_exp_of_isOptimalCtrl hf hB hopt
  have hpt := holder_pointwise_exp_decay_of_integral_bound_zero
    (mul_nonneg hL.le (Real.rpow_nonneg hM θ)) hθ hB.lam_pos hB.lam_lt_K
    (shiftedValueFun_nonneg hB.lam_pos hM hf x) hg_cont hg0
    (fun t ht r htr ↦ abs_shiftedObj_ctrlTrajectory_sub_le hHol x hopt.admissible ht htr) hint
  exact fun t ht ↦ ⟨hg0 t ht, hpt t ht⟩

/-! ### Quasi-optimal variational convergence -/

private lemma ae_eta_le_eLpNorm_toReal {η : ℝ → ℝ}
    (hη : MemLp η ⊤ (volume.restrict (Ici 0))) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      η t ≤ (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal := by
  have hlt := hη.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hη.aestronglyMeasurable] at hlt
  rw [eLpNorm_exponent_top hη.aestronglyMeasurable]
  filter_upwards [ae_le_eLpNormEssSup (f := η) (μ := volume.restrict (Ici 0))] with t ht
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).1
    ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
      (by simpa [Real.eNorm_eq_ofReal_abs] using ht))

private lemma intervalIntegrable_eta_of_isQuasiOptCtrl {lam M ε₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} {η : ℝ → ℝ}
    (hq : IsQuasiOptCtrl lam M f x α η ε₀) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable η volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hsub : Ioc (0 : ℝ) T ⊆ Ici 0 := fun _ hs ↦ hs.1.le
  have hmeas : AEStronglyMeasurable η (volume.restrict (Ioc 0 T)) :=
    hq.eta_memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas
    (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal ?_
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
      (ae_eta_le_eLpNorm_toReal hq.eta_memLp),
    ae_restrict_mem measurableSet_Ioc] with s hs_le hs_mem
  rw [Real.norm_of_nonneg (hq.eta_nonneg hs_mem.1.le)]
  exact hs_le

/-- Initial-time shifted cost bound deduced from a.e. quasi-optimality by right-continuity along
`[0, ∞)`. -/
lemma shiftedCostFunctional_zero_le_of_isQuasiOptCtrl
    {lam M fLow fHigh ε₀ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : IsQuasiOptCtrl lam M f x α η ε₀) :
    shiftedCostFunctional lam f x α ≤
      (1 + (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal) *
        shiftedValueFun lam M f x + ε₀ := by
  set C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
  have hM : 0 ≤ M := hq.admissible.nonneg_bound
  have hInt := shiftedRunningCost_integrableOn hlam hf x hq.admissible
  have hpt : ∀ᵐ t ∂volume.restrict (Ici 0),
      tailExpIntegral lam (shiftedRunningCost f x α) t ≤
        (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α t) + ε₀ := by
    filter_upwards [hq.ae_cost_le, ae_eta_le_eLpNorm_toReal hq.eta_memLp,
      ae_restrict_mem measurableSet_Ici] with t hqt hηt ht0
    rw [← shiftedCostFunctional_eq_tailExpIntegral x hq.admissible ht0]
    have hv_nn := shiftedValueFun_nonneg hlam hM hf (ctrlTrajectory x α t)
    nlinarith [mul_le_mul_of_nonneg_right hηt hv_nn]
  have hfreq : ∀ k : ℕ, ∃ t ∈ Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)),
      tailExpIntegral lam (shiftedRunningCost f x α) t ≤
        (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α t) + ε₀ := by
    intro k
    rw [ae_iff] at hpt
    by_contra hnot
    have hvol : (0 : ℝ≥0∞) < volume.restrict (Ici 0) (Ioo 0 (1 / ((k : ℝ) + 1))) := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (fun _ (h : _ ∈ Ioo (0 : ℝ) _) ↦ h.1.le), Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_pos.2 (by positivity)
    exact hvol.ne' (measure_mono_null (s := Ioo 0 (1 / ((k : ℝ) + 1)))
      (t := {t | ¬ tailExpIntegral lam (shiftedRunningCost f x α) t ≤
        (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α t) + ε₀})
      (fun t ht hle ↦ hnot ⟨t, ht, hle⟩) hpt)
  choose t ht_mem ht_ineq using hfreq
  have ht_within : Tendsto t atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (.of_forall fun k ↦ (ht_mem k).1.le) (.of_forall fun k ↦ (ht_mem k).2.le))
      (.of_forall fun k ↦ (ht_mem k).1.le)
  have hL_cont : ContinuousOn (tailExpIntegral lam (shiftedRunningCost f x α)) (Ici 0) :=
    tailExpIntegral_continuousOn hInt
  have hR_cont : ContinuousOn
      (fun s ↦ (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α s) + ε₀) (Ici 0) := by
    simp_rw [shiftedValueFun_def]
    exact (continuousOn_const.mul ((continuous_valueFun hlam hM hf.shiftedObj).comp_continuousOn
      (ctrlTrajectory_continuousOn x hq.admissible))).add continuousOn_const
  have h0 := le_of_tendsto_of_tendsto ((hL_cont 0 le_rfl).tendsto.comp ht_within)
    ((hR_cont 0 le_rfl).tendsto.comp ht_within) (.of_forall ht_ineq)
  have hJ0 := shiftedCostFunctional_eq_tailExpIntegral (lam := lam) (f := f) x hq.admissible
    (t := 0) le_rfl
  simp only [ctrlTrajectory_zero, add_zero] at hJ0 h0
  rwa [hJ0]

private lemma quasiOpt_rate_pos {lam K C_eta : ℝ} (hlam : 0 < lam) (hlamK : lam < K)
    (hη_lt : C_eta < 1 - lam / K) :
    0 < (1 - C_eta) * K - lam := by
  have hK : 0 < K := hlam.trans hlamK
  have hmul : (1 - (1 - lam / K)) * K < (1 - C_eta) * K :=
    mul_lt_mul_of_pos_right (by linarith) hK
  have hcancel : (1 - (1 - lam / K)) * K = lam := by field_simp [hK.ne']; ring
  linarith

private lemma tailExpIntegral_le_of_isQuasiOptCtrl_init
    {lam M K fLow fHigh ε₀ η₀ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : IsQuasiOptCtrl lam M f x α η ε₀)
    (hη_lt : (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal < 1 - lam / K)
    (hη₀_nn : 0 ≤ η₀)
    (h0 : shiftedCostFunctional lam f x α ≤ (1 + η₀) * shiftedValueFun lam M f x + ε₀)
    {t : ℝ} (ht : 0 ≤ t) :
    let C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
    let δ := (1 - C_eta) * K - lam
    tailExpIntegral lam (shiftedRunningCost f x α) t ≤
      (1 + η₀) * Real.exp (-δ * t) * shiftedValueFun lam M f x +
        ε₀ * (Real.exp (-δ * t) + K * δ⁻¹) := by
  set C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
  set δ := (1 - C_eta) * K - lam
  have hlam : 0 < lam := hB.lam_pos
  have hK : 0 < K := hlam.trans hB.lam_lt_K
  have hM : 0 ≤ M := hq.admissible.nonneg_bound
  have hδ : 0 < δ := quasiOpt_rate_pos hlam hB.lam_lt_K hη_lt
  have hInt := shiftedRunningCost_integrableOn hlam hf x hq.admissible
  have hu0_nn : 0 ≤ shiftedValueFun lam M f x := shiftedValueFun_nonneg hlam hM hf x
  have hinit_nn : 0 ≤ (1 + η₀) * shiftedValueFun lam M f x + ε₀ :=
    add_nonneg (mul_nonneg (by linarith) hu0_nn) hq.eps0_nonneg
  have hJ0 : tailExpIntegral lam (shiftedRunningCost f x α) 0 ≤
      (1 + η₀) * shiftedValueFun lam M f x + ε₀ := by
    have heq := shiftedCostFunctional_eq_tailExpIntegral (lam := lam) (f := f) x hq.admissible
      (t := 0) le_rfl
    simp only [ctrlTrajectory_zero, add_zero] at heq
    rwa [← heq]
  have hc_int : IntervalIntegrable (fun s ↦ (1 - η s) * K - lam) volume 0 t :=
    (((intervalIntegrable_const.sub (intervalIntegrable_eta_of_isQuasiOptCtrl hq ht)).mul_const
      K).sub intervalIntegrable_const)
  have hsub : Ioc (0 : ℝ) t ⊆ Ici 0 := fun _ hs ↦ hs.1.le
  have hδc : ∀ᵐ s ∂volume.restrict (Ioc 0 t), δ ≤ (1 - η s) * K - lam := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
      (ae_eta_le_eLpNorm_toReal hq.eta_memLp)] with s hs_le
    dsimp only [δ]
    nlinarith [mul_le_mul_of_nonneg_right hs_le hK.le]
  have hderiv_le : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      deriv (tailExpIntegral lam (shiftedRunningCost f x α)) s ≤
        -((1 - η s) * K - lam) * tailExpIntegral lam (shiftedRunningCost f x α) s + K * ε₀ := by
    filter_upwards [tailExpIntegral_ae_hasDerivAt_Ioc hInt le_rfl,
      ae_mono (Measure.restrict_mono hsub le_rfl) hq.ae_cost_le,
      ae_restrict_mem measurableSet_Ioc] with s hds hqs hs_mem
    have hs0 : 0 ≤ s := hs_mem.1.le
    rw [hds.deriv]
    rw [shiftedCostFunctional_eq_tailExpIntegral x hq.admissible hs0] at hqs
    set J_s := tailExpIntegral lam (shiftedRunningCost f x α) s
    set u_s := shiftedValueFun lam M f (ctrlTrajectory x α s)
    have hu_le_J : u_s ≤ J_s := shiftedValueFun_le_tailExpIntegral hlam hf x hq.admissible hs0
    have hη_nn : 0 ≤ η s := hq.eta_nonneg hs0
    have hηJ : η s * u_s ≤ η s * J_s := mul_le_mul_of_nonneg_left hu_le_J hη_nn
    have hKJ : K * J_s ≤ K * u_s + K * (η s * J_s) + K * ε₀ := by
      have h1 : J_s ≤ u_s + η s * J_s + ε₀ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hK.le
      linarith
    have hpl : K * u_s ≤ shiftedRunningCost f x α s := by
      simp only [shiftedRunningCost]
      linarith [hB.le_shiftedObj (ctrlTrajectory x α s), sq_nonneg ‖α s‖]
    linarith
  have hgron := le_exp_neg_mul_add_mul_eps_of_ae_deriv_le ht hδ hK.le hq.eps0_nonneg hinit_nn
    hJ0 (tailExpIntegral_absolutelyContinuousOnInterval hInt ht) hc_int hδc hderiv_le t
    ⟨ht, le_rfl⟩
  simpa only [sub_zero] using hgron

/-- Quasi-optimal variational convergence with prefactor `1 + η 0` when the quasi-optimality bound
also holds at initial time `t = 0`. -/
theorem shiftedValueFun_le_exp_add_of_isQuasiOptCtrl_of_cost_zero
    {lam M K fLow fHigh ε₀ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : IsQuasiOptCtrl lam M f x α η ε₀)
    (hη_lt : (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal < 1 - lam / K)
    (h0 : shiftedCostFunctional lam f x α ≤ (1 + η 0) * shiftedValueFun lam M f x + ε₀) :
    let C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
    let δ := (1 - C_eta) * K - lam
    0 < δ ∧
    (∀ t ≥ 0,
      0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        (1 + η 0) * Real.exp (-δ * t) * shiftedValueFun lam M f x +
          ε₀ * (1 + K * δ⁻¹)) ∧
    0 ≤ limsup (fun t ↦ shiftedValueFun lam M f (ctrlTrajectory x α t)) atTop ∧
    limsup (fun t ↦ shiftedValueFun lam M f (ctrlTrajectory x α t)) atTop ≤
      (1 + K * δ⁻¹) * ε₀ := by
  set C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
  set δ := (1 - C_eta) * K - lam
  have hδ : 0 < δ := quasiOpt_rate_pos hB.lam_pos hB.lam_lt_K hη_lt
  have hM : 0 ≤ M := hq.admissible.nonneg_bound
  have hbd : ∀ t ≥ 0,
      0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        (1 + η 0) * Real.exp (-δ * t) * shiftedValueFun lam M f x +
          ε₀ * (1 + K * δ⁻¹) := by
    intro t ht
    refine ⟨shiftedValueFun_nonneg hB.lam_pos hM hf _, ?_⟩
    have hJ := (shiftedValueFun_le_tailExpIntegral hB.lam_pos hf x hq.admissible ht).trans
      (tailExpIntegral_le_of_isQuasiOptCtrl_init hf hB hq hη_lt (hq.eta_nonneg le_rfl) h0 ht)
    have hexp_le : Real.exp (-δ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith [hq.eps0_nonneg]
  have hlimsup := limsup_le_of_le_exp_add (C := (1 + η 0) * shiftedValueFun lam M f x)
    (M := (1 + K * δ⁻¹) * ε₀) hδ (fun t ht ↦ (hbd t ht).1) fun t ht ↦ by
      linarith [(hbd t ht).2]
  exact ⟨hδ, hbd, hlimsup.1, hlimsup.2⟩

/-- Unconditional quasi-optimal variational convergence and `limsup` neighbourhood bound for all
`t ≥ 0` under a.e. quasi-optimality. -/
theorem shiftedValueFun_le_exp_add_of_isQuasiOptCtrl
    {lam M K fLow fHigh ε₀ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : IsQuasiOptCtrl lam M f x α η ε₀)
    (hη_lt : (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal < 1 - lam / K) :
    let C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
    let δ := (1 - C_eta) * K - lam
    0 < δ ∧
    (∀ t ≥ 0,
      0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        (1 + C_eta) * Real.exp (-δ * t) * shiftedValueFun lam M f x +
          ε₀ * (1 + K * δ⁻¹)) ∧
    0 ≤ limsup (fun t ↦ shiftedValueFun lam M f (ctrlTrajectory x α t)) atTop ∧
    limsup (fun t ↦ shiftedValueFun lam M f (ctrlTrajectory x α t)) atTop ≤
      (1 + K * δ⁻¹) * ε₀ := by
  set C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
  set δ := (1 - C_eta) * K - lam
  have hδ : 0 < δ := quasiOpt_rate_pos hB.lam_pos hB.lam_lt_K hη_lt
  have hM : 0 ≤ M := hq.admissible.nonneg_bound
  have h0 := shiftedCostFunctional_zero_le_of_isQuasiOptCtrl hB.lam_pos hf hq
  have hbd : ∀ t ≥ 0,
      0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        (1 + C_eta) * Real.exp (-δ * t) * shiftedValueFun lam M f x +
          ε₀ * (1 + K * δ⁻¹) := by
    intro t ht
    refine ⟨shiftedValueFun_nonneg hB.lam_pos hM hf _, ?_⟩
    have hJ := (shiftedValueFun_le_tailExpIntegral hB.lam_pos hf x hq.admissible ht).trans
      (tailExpIntegral_le_of_isQuasiOptCtrl_init hf hB hq hη_lt ENNReal.toReal_nonneg h0 ht)
    have hexp_le : Real.exp (-δ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith [hq.eps0_nonneg]
  have hlimsup := limsup_le_of_le_exp_add (C := (1 + C_eta) * shiftedValueFun lam M f x)
    (M := (1 + K * δ⁻¹) * ε₀) hδ (fun t ht ↦ (hbd t ht).1) fun t ht ↦ by
      linarith [(hbd t ht).2]
  exact ⟨hδ, hbd, hlimsup.1, hlimsup.2⟩

/-! ### Quasi-optimal objective convergence -/

private lemma setIntegral_shiftedObj_le_exp_add_of_isQuasiOptCtrl_zero
    {lam M K fLow fHigh ε : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : IsQuasiOptCtrl lam M f x α 0 ε) :
    IntegrableOn (fun r ↦ (f (ctrlTrajectory x α r) - globalMinVal f) * Real.exp (-lam * r))
      (Ioi 0) volume ∧
    ∀ t ≥ 0,
      ∫ r in Ioi t, (f (ctrlTrajectory x α r) - globalMinVal f) * Real.exp (-lam * r) ≤
        shiftedValueFun lam M f x * Real.exp (-K * t) +
          (1 + lam * (K - lam)⁻¹) * ε * Real.exp (-lam * t) := by
  have hlam : 0 < lam := hB.lam_pos
  have hK : 0 < K := hlam.trans hB.lam_lt_K
  have hδ : 0 < K - lam := sub_pos.2 hB.lam_lt_K
  have hM : 0 ≤ M := hq.admissible.nonneg_bound
  have hInt := shiftedRunningCost_integrableOn hlam hf x hq.admissible
  obtain ⟨hInt_obj, htail_le⟩ :=
    setIntegral_shiftedObj_le_exp_mul_tailExpIntegral hlam hf x hq.admissible
  have h0_raw := shiftedCostFunctional_zero_le_of_isQuasiOptCtrl hlam hf hq
  simp only [eLpNorm_zero, ENNReal.toReal_zero, add_zero, one_mul] at h0_raw
  have hJ0 : tailExpIntegral lam (shiftedRunningCost f x α) 0 ≤
      shiftedValueFun lam M f x + ε := by
    have heq := shiftedCostFunctional_eq_tailExpIntegral (lam := lam) (f := f) x hq.admissible
      (t := 0) le_rfl
    simp only [ctrlTrajectory_zero, add_zero] at heq
    rwa [← heq]
  refine ⟨hInt_obj, fun t ht ↦ ?_⟩
  have hsub : Ioc (0 : ℝ) t ⊆ Ici 0 := fun _ hs ↦ hs.1.le
  have hgron := le_exp_neg_mul_add_integral_of_ae_hasDerivAt_le (a := 0) (b := t)
    (g := tailExpIntegral lam (shiftedRunningCost f x α))
    (g' := fun s ↦ lam * tailExpIntegral lam (shiftedRunningCost f x α) s -
      shiftedRunningCost f x α s)
    (δ := K - lam) (b₀ := K * ε) ht
    (tailExpIntegral_absolutelyContinuousOnInterval hInt ht)
    (tailExpIntegral_ae_hasDerivAt_Ioc hInt le_rfl) ?_ t ⟨ht, le_rfl⟩
  · rw [sub_zero, integral_exp_neg_mul_sub hδ.ne' 0 t, sub_zero] at hgron
    have hJt_le : tailExpIntegral lam (shiftedRunningCost f x α) t ≤
        shiftedValueFun lam M f x * Real.exp (-(K - lam) * t) +
          (1 + lam * (K - lam)⁻¹) * ε := by
      have hinit_mul : Real.exp (-(K - lam) * t) *
          tailExpIntegral lam (shiftedRunningCost f x α) 0 ≤
          Real.exp (-(K - lam) * t) * (shiftedValueFun lam M f x + ε) :=
        mul_le_mul_of_nonneg_left hJ0 (Real.exp_pos _).le
      have hK_div : K / (K - lam) = 1 + lam * (K - lam)⁻¹ := by
        field_simp [hδ.ne']
        ring
      have hconv : Real.exp (-(K - lam) * t) * ε +
          K * ε * ((1 - Real.exp (-(K - lam) * t)) / (K - lam)) =
          (1 + lam * (K - lam)⁻¹ - lam * (K - lam)⁻¹ * Real.exp (-(K - lam) * t)) * ε := by
        have h1 : K * ε * ((1 - Real.exp (-(K - lam) * t)) / (K - lam)) =
            (K / (K - lam)) * (1 - Real.exp (-(K - lam) * t)) * ε := by ring
        rw [h1, hK_div]
        ring
      have hdrop : 0 ≤ lam * (K - lam)⁻¹ * Real.exp (-(K - lam) * t) * ε :=
        mul_nonneg (mul_nonneg (mul_nonneg hlam.le (inv_nonneg.2 hδ.le)) (Real.exp_pos _).le)
          hq.eps0_nonneg
      linarith
    calc
      ∫ r in Ioi t, (f (ctrlTrajectory x α r) - globalMinVal f) * Real.exp (-lam * r) ≤
          Real.exp (-lam * t) * tailExpIntegral lam (shiftedRunningCost f x α) t := htail_le t ht
      _ ≤ Real.exp (-lam * t) *
            (shiftedValueFun lam M f x * Real.exp (-(K - lam) * t) +
              (1 + lam * (K - lam)⁻¹) * ε) :=
        mul_le_mul_of_nonneg_left hJt_le (Real.exp_pos _).le
      _ = shiftedValueFun lam M f x * (Real.exp (-lam * t) * Real.exp (-(K - lam) * t)) +
            (1 + lam * (K - lam)⁻¹) * ε * Real.exp (-lam * t) := by ring
      _ = shiftedValueFun lam M f x * Real.exp (-K * t) +
            (1 + lam * (K - lam)⁻¹) * ε * Real.exp (-lam * t) := by
        rw [← Real.exp_add]
        congr 3
        ring
  · filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hq.ae_cost_le,
      ae_restrict_mem measurableSet_Ioc] with s hqs hs_mem
    have hs0 : 0 ≤ s := hs_mem.1.le
    rw [shiftedCostFunctional_eq_tailExpIntegral x hq.admissible hs0] at hqs
    simp only [Pi.zero_apply, add_zero, one_mul] at hqs
    have hpl : K * shiftedValueFun lam M f (ctrlTrajectory x α s) ≤
        shiftedRunningCost f x α s := by
      simp only [shiftedRunningCost]
      linarith [hB.le_shiftedObj (ctrlTrajectory x α s), sq_nonneg ‖α s‖]
    have hKJ := mul_le_mul_of_nonneg_left hqs hK.le
    linarith

/-- Sliding-window subsequence objective convergence up to `O(ε)` along an `ε`-quasi-optimal
trajectory (`η = 0`). -/
theorem exists_subseq_obj_le_exp_add_of_isQuasiOptCtrl
    {lam M K fLow fHigh ε h : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : IsQuasiOptCtrl lam M f x α 0 ε) (hh : 0 < h) :
    ∃ s : ℝ → ℝ,
      (∀ t ≥ 0, s t ∈ Icc t (t + h)) ∧
      Tendsto s atTop atTop ∧
      ∀ t ≥ 0,
        0 ≤ f (ctrlTrajectory x α (s t)) - globalMinVal f ∧
        f (ctrlTrajectory x α (s t)) - globalMinVal f ≤
          (Real.exp (lam * h) / h) *
            (shiftedValueFun lam M f x * Real.exp (-(K - lam) * t) +
              (1 + lam * (K - lam)⁻¹) * ε) := by
  let g : ℝ → ℝ := fun r ↦ f (ctrlTrajectory x α r) - globalMinVal f
  have hg_cont : ContinuousOn g (Ici 0) :=
    (hf.continuous.comp_continuousOn (ctrlTrajectory_continuousOn x hq.admissible)).sub
      continuousOn_const
  have hg0 : ∀ t ≥ 0, 0 ≤ g t :=
    fun _ _ ↦ sub_nonneg.2 (hf.low_eq_globalMinVal ▸ hf.le_apply _)
  obtain ⟨hInt_obj, hint⟩ := setIntegral_shiftedObj_le_exp_add_of_isQuasiOptCtrl_zero hf hB hq
  have hwin := intervalIntegral_le_of_setIntegral_Ioi_mul_exp_neg hh.le hB.lam_pos.le hg_cont hg0
    hInt_obj hint
  obtain ⟨s, hs_mem, hs_tend, hs_bd⟩ := exists_seq_le_of_intervalIntegral_le_exp_add hh hg_cont
    hg0 hwin
  refine ⟨s, hs_mem, hs_tend, fun t ht ↦ ⟨(hs_bd t ht).1, (hs_bd t ht).2.trans_eq ?_⟩⟩
  ring

/-- Window-free subsequence objective convergence up to `O(ε)` along an `ε`-quasi-optimal
trajectory (`η = 0`). -/
theorem exists_subseq_obj_le_exp_add_of_isQuasiOptCtrl_one
    {lam M K fLow fHigh ε : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : IsQuasiOptCtrl lam M f x α 0 ε) :
    ∃ s : ℝ → ℝ,
      Tendsto s atTop atTop ∧
      ∀ t ≥ 0,
        0 ≤ f (ctrlTrajectory x α (s t)) - globalMinVal f ∧
        f (ctrlTrajectory x α (s t)) - globalMinVal f ≤
          Real.exp lam *
            (shiftedValueFun lam M f x * Real.exp (-(K - lam) * t) +
              (1 + lam * (K - lam)⁻¹) * ε) := by
  obtain ⟨s, _, hs_tend, hs_bd⟩ :=
    exists_subseq_obj_le_exp_add_of_isQuasiOptCtrl hf hB hq one_pos
  refine ⟨s, hs_tend, fun t ht ↦ ?_⟩
  simpa [mul_one, div_one] using hs_bd t ht

/-- Pointwise exponential objective convergence up to `O(max ε (ε ^ (θ / (1 + θ))))` along an
`ε`-quasi-optimal trajectory (`η = 0`) under `(L, θ)`-Hölder continuity of `f`. -/
theorem obj_sub_le_exp_add_of_isHolderObj_of_isQuasiOptCtrl
    {lam M K fLow fHigh L θ ε : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hHol : IsHolderObj f fLow fHigh L θ) (hB : HasShiftedValuePL lam M K f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : IsQuasiOptCtrl lam M f x α 0 ε) :
    ∀ t ≥ 0,
      0 ≤ f (ctrlTrajectory x α t) - globalMinVal f ∧
      f (ctrlTrajectory x α t) - globalMinVal f ≤
        (L * M ^ θ + (1 + lam) * shiftedValueFun lam M f x) *
          Real.exp (-(θ / (1 + θ)) * (K - lam) * t) +
        (L * M ^ θ + 1 + lam) * (1 + lam * (K - lam)⁻¹) *
          max ε (ε ^ (θ / (1 + θ))) := by
  obtain ⟨hf, hL, hθ, _, _⟩ := isHolderObj_iff.1 hHol
  have hM : 0 ≤ M := hq.admissible.nonneg_bound
  have hδ : 0 < K - lam := sub_pos.2 hB.lam_lt_K
  let g : ℝ → ℝ := fun r ↦ f (ctrlTrajectory x α r) - globalMinVal f
  have hg_cont : ContinuousOn g (Ici 0) :=
    (hf.continuous.comp_continuousOn (ctrlTrajectory_continuousOn x hq.admissible)).sub
      continuousOn_const
  have hg0 : ∀ t ≥ 0, 0 ≤ g t :=
    fun _ _ ↦ sub_nonneg.2 (hf.low_eq_globalMinVal ▸ hf.le_apply _)
  obtain ⟨_, hint⟩ := setIntegral_shiftedObj_le_exp_add_of_isQuasiOptCtrl_zero hf hB hq
  have hMD : 1 ≤ 1 + lam * (K - lam)⁻¹ :=
    le_add_of_nonneg_right (mul_nonneg hB.lam_pos.le (inv_nonneg.2 hδ.le))
  have hD0_nn : 0 ≤ (1 + lam * (K - lam)⁻¹) * ε :=
    mul_nonneg (by linarith) hq.eps0_nonneg
  have hpt := holder_pointwise_exp_decay_of_integral_bound_mul_eps
    (mul_nonneg hL.le (Real.rpow_nonneg hM θ)) hθ hB.lam_pos hB.lam_lt_K
    (shiftedValueFun_nonneg hB.lam_pos hM hf x) hD0_nn hMD hq.eps0_nonneg le_rfl hg_cont hg0
    (fun t ht r htr ↦ abs_shiftedObj_ctrlTrajectory_sub_le hHol x hq.admissible ht htr) hint
  exact fun t ht ↦ ⟨hg0 t ht, hpt t ht⟩

/-! ### Sampled quasi-optimal convergence and discrete-only counterexample -/

/-- Repaired sampled quasi-optimal variational bound: under sampled quasi-optimality at updating
times `τ i` together with inter-sample a.e. quasi-optimality with relative error
`c = (σ / 2) * exp (-K * Δmax)`, the shifted value function is bounded by
`(1 + c) * exp (-θ * t) * shiftedValueFun lam M f x` for all `t ≥ 0`. -/
theorem shiftedValueFun_le_exp_of_isSampledQuasiOptCtrl_and_ae_quasiOpt
    {lam M K fLow fHigh Δmin Δmax σ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)} {τ : ℕ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    (hs : IsSampledQuasiOptCtrl lam M K f x α τ Δmin Δmax σ)
    (hae : ∀ᵐ t ∂volume.restrict (Ici 0),
      shiftedCostFunctional lam f (ctrlTrajectory x α t) (fun r ↦ α (r + t)) ≤
        (1 + (σ / 2) * Real.exp (-K * Δmax)) *
          shiftedValueFun lam M f (ctrlTrajectory x α t)) :
    let c := (σ / 2) * Real.exp (-K * Δmax)
    let Γ := K - lam - K * c
    let θ := Γ - Real.log (1 + c) / Δmin
    ∀ t ≥ 0,
      0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        (1 + c) * Real.exp (-θ * t) * shiftedValueFun lam M f x := by
  obtain ⟨hα, hΔmin, hσ, hτ0, hstep_τ, hsample⟩ := isSampledQuasiOptCtrl_iff.1 hs
  set c := (σ / 2) * Real.exp (-K * Δmax)
  set Γ := K - lam - K * c
  set θ := Γ - Real.log (1 + c) / Δmin
  have hlam : 0 < lam := hB.lam_pos
  have hK : 0 < K := hlam.trans hB.lam_lt_K
  have hM : 0 ≤ M := hα.nonneg_bound
  have hc_pos : 0 < c := mul_pos (half_pos hσ) (Real.exp_pos _)
  have h1c_pos : 0 < 1 + c := by linarith
  have hInt := shiftedRunningCost_integrableOn hlam hf x hα
  have hJ_step : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      tailExpIntegral lam (shiftedRunningCost f x α) b ≤
        Real.exp (-Γ * (b - a)) * tailExpIntegral lam (shiftedRunningCost f x α) a := by
    intro a b ha hab
    have hsub : Ioc a b ⊆ Ici 0 := fun _ hr ↦ ha.trans hr.1.le
    refine le_exp_neg_mul_of_ae_hasDerivAt_le (a := a) (b := b)
      (g := tailExpIntegral lam (shiftedRunningCost f x α))
      (g' := fun s ↦ lam * tailExpIntegral lam (shiftedRunningCost f x α) s -
        shiftedRunningCost f x α s)
      (δ := Γ) hab (tailExpIntegral_absolutelyContinuousOnInterval_Icc hInt ha hab)
      (tailExpIntegral_ae_hasDerivAt_Ioc hInt ha) ?_ b ⟨hab, le_rfl⟩
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hae,
      ae_restrict_mem measurableSet_Ioc] with r hqr hr_mem
    have hr0 : 0 ≤ r := ha.trans hr_mem.1.le
    rw [shiftedCostFunctional_eq_tailExpIntegral x hα hr0] at hqr
    set J_r := tailExpIntegral lam (shiftedRunningCost f x α) r
    set u_r := shiftedValueFun lam M f (ctrlTrajectory x α r)
    have hu_le_J : u_r ≤ J_r := shiftedValueFun_le_tailExpIntegral hlam hf x hα hr0
    have hcJ : c * u_r ≤ c * J_r := mul_le_mul_of_nonneg_left hu_le_J hc_pos.le
    have hKJ : K * J_r ≤ K * u_r + K * (c * J_r) := by
      have h1 : J_r ≤ u_r + c * J_r := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hK.le
      linarith
    have hpl : K * u_r ≤ shiftedRunningCost f x α r := by
      simp only [shiftedRunningCost]
      linarith [hB.le_shiftedObj (ctrlTrajectory x α r), sq_nonneg ‖α r‖]
    dsimp only [Γ]
    linarith
  have hdisc : ∀ i : ℕ,
      shiftedValueFun lam M f (ctrlTrajectory x α (τ i)) ≤
        (1 + c) ^ i * Real.exp (-Γ * τ i) * shiftedValueFun lam M f x := by
    intro i
    induction i with
    | zero => simp [hτ0]
    | succ i ih =>
      have hτi_nn : 0 ≤ τ i := hs.tau_nonneg i
      have hτ_le : τ i ≤ τ (i + 1) := by linarith [(hstep_τ i).1]
      have hτ1_nn : 0 ≤ τ (i + 1) := hτi_nn.trans hτ_le
      have hsi := hsample i
      rw [shiftedCostFunctional_eq_tailExpIntegral x hα hτi_nn] at hsi
      calc
        shiftedValueFun lam M f (ctrlTrajectory x α (τ (i + 1))) ≤
            tailExpIntegral lam (shiftedRunningCost f x α) (τ (i + 1)) :=
          shiftedValueFun_le_tailExpIntegral hlam hf x hα hτ1_nn
        _ ≤ Real.exp (-Γ * (τ (i + 1) - τ i)) *
              tailExpIntegral lam (shiftedRunningCost f x α) (τ i) := hJ_step hτi_nn hτ_le
        _ ≤ Real.exp (-Γ * (τ (i + 1) - τ i)) *
              ((1 + c) * shiftedValueFun lam M f (ctrlTrajectory x α (τ i))) :=
          mul_le_mul_of_nonneg_left hsi (Real.exp_pos _).le
        _ ≤ Real.exp (-Γ * (τ (i + 1) - τ i)) *
              ((1 + c) * ((1 + c) ^ i * Real.exp (-Γ * τ i) * shiftedValueFun lam M f x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih h1c_pos.le) (Real.exp_pos _).le
        _ = (1 + c) ^ (i + 1) *
              (Real.exp (-Γ * (τ (i + 1) - τ i)) * Real.exp (-Γ * τ i)) *
              shiftedValueFun lam M f x := by
          rw [pow_succ]
          ring
        _ = (1 + c) ^ (i + 1) * Real.exp (-Γ * τ (i + 1)) * shiftedValueFun lam M f x := by
          rw [← Real.exp_add]
          congr 3
          ring
  have hτ_lb : ∀ k : ℕ, (k : ℝ) * Δmin ≤ τ k := by
    intro k
    induction k with
    | zero => simp [hτ0]
    | succ k ih =>
      push_cast
      linarith [(hstep_τ k).1]
  dsimp only
  intro t ht
  refine ⟨shiftedValueFun_nonneg hlam hM hf _, ?_⟩
  classical
  have hex_gt : ∃ k : ℕ, t < τ k := by
    refine ⟨Nat.floor (t / Δmin) + 1, ?_⟩
    have hlt_div : t / Δmin < (Nat.floor (t / Δmin) : ℝ) + 1 := Nat.lt_floor_add_one (t / Δmin)
    have hlt_mul : t < ((Nat.floor (t / Δmin) : ℝ) + 1) * Δmin := (div_lt_iff₀ hΔmin).1 hlt_div
    exact hlt_mul.trans_le (by simpa using hτ_lb (Nat.floor (t / Δmin) + 1))
  let m := Nat.find hex_gt
  have hm_pos : 0 < m := by
    refine Nat.pos_of_ne_zero fun hm0 ↦ ?_
    have hlt0 : t < τ 0 := hm0 ▸ Nat.find_spec hex_gt
    linarith [hτ0]
  let i := m - 1
  have him : i + 1 = m := Nat.sub_add_cancel hm_pos
  have hτi_le : τ i ≤ t := not_lt.1 (Nat.find_min hex_gt (by omega : i < m))
  have hτi_nn : 0 ≤ τ i := hs.tau_nonneg i
  have hsi := hsample i
  rw [shiftedCostFunctional_eq_tailExpIntegral x hα hτi_nn] at hsi
  have hi_le_div : (i : ℝ) ≤ t / Δmin :=
    (le_div_iff₀ hΔmin).2 ((hτ_lb i).trans hτi_le)
  have hlog_nn : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
  have hpow_le : (1 + c) ^ (i + 1) ≤
      (1 + c) * Real.exp ((Real.log (1 + c) / Δmin) * t) := by
    rw [pow_succ', ← Real.rpow_natCast (1 + c) i, Real.rpow_def_of_pos h1c_pos]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h1c_pos.le
    calc
      Real.log (1 + c) * (i : ℝ) ≤ Real.log (1 + c) * (t / Δmin) :=
        mul_le_mul_of_nonneg_left hi_le_div hlog_nn
      _ = (Real.log (1 + c) / Δmin) * t := by ring
  have hstep_t : shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
      (1 + c) ^ (i + 1) * Real.exp (-Γ * t) * shiftedValueFun lam M f x := by
    calc
      shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
          tailExpIntegral lam (shiftedRunningCost f x α) t :=
        shiftedValueFun_le_tailExpIntegral hlam hf x hα ht
      _ ≤ Real.exp (-Γ * (t - τ i)) *
            tailExpIntegral lam (shiftedRunningCost f x α) (τ i) := hJ_step hτi_nn hτi_le
      _ ≤ Real.exp (-Γ * (t - τ i)) *
            ((1 + c) * shiftedValueFun lam M f (ctrlTrajectory x α (τ i))) :=
        mul_le_mul_of_nonneg_left hsi (Real.exp_pos _).le
      _ ≤ Real.exp (-Γ * (t - τ i)) *
            ((1 + c) * ((1 + c) ^ i * Real.exp (-Γ * τ i) * shiftedValueFun lam M f x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdisc i) h1c_pos.le)
          (Real.exp_pos _).le
      _ = (1 + c) ^ (i + 1) * (Real.exp (-Γ * (t - τ i)) * Real.exp (-Γ * τ i)) *
            shiftedValueFun lam M f x := by
        rw [pow_succ]
        ring
      _ = (1 + c) ^ (i + 1) * Real.exp (-Γ * t) * shiftedValueFun lam M f x := by
        rw [← Real.exp_add]
        congr 3
        ring
  calc
    shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
        (1 + c) ^ (i + 1) * Real.exp (-Γ * t) * shiftedValueFun lam M f x := hstep_t
    _ ≤ ((1 + c) * Real.exp ((Real.log (1 + c) / Δmin) * t)) *
          Real.exp (-Γ * t) * shiftedValueFun lam M f x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le)
        (shiftedValueFun_nonneg hlam hM hf x)
    _ = (1 + c) * (Real.exp ((Real.log (1 + c) / Δmin) * t) * Real.exp (-Γ * t)) *
          shiftedValueFun lam M f x := by ring
    _ = (1 + c) * Real.exp (-θ * t) * shiftedValueFun lam M f x := by
      rw [← Real.exp_add]; congr 3; dsimp only [θ]; ring

/-- Exponential convergence of `lam * valueFun` to `globalMinVal f` under sampled and inter-sample
a.e. quasi-optimality whenever the net decay rate `θ` is strictly positive. -/
theorem tendsto_lam_mul_valueFun_of_isSampledQuasiOptCtrl_and_ae_quasiOpt
    {lam M K fLow fHigh Δmin Δmax σ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)} {τ : ℕ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hB : HasShiftedValuePL lam M K f)
    (hs : IsSampledQuasiOptCtrl lam M K f x α τ Δmin Δmax σ)
    (hae : ∀ᵐ t ∂volume.restrict (Ici 0),
      shiftedCostFunctional lam f (ctrlTrajectory x α t) (fun r ↦ α (r + t)) ≤
        (1 + (σ / 2) * Real.exp (-K * Δmax)) *
          shiftedValueFun lam M f (ctrlTrajectory x α t))
    (hθ : 0 < K - lam - K * ((σ / 2) * Real.exp (-K * Δmax)) -
      Real.log (1 + (σ / 2) * Real.exp (-K * Δmax)) / Δmin) :
    Tendsto (fun t ↦ lam * valueFun lam M f (ctrlTrajectory x α t)) atTop
      (𝓝 (globalMinVal f)) := by
  have hbd := shiftedValueFun_le_exp_of_isSampledQuasiOptCtrl_and_ae_quasiOpt hf hB hs hae
  dsimp only at hbd
  have hM : 0 ≤ M := (isSampledQuasiOptCtrl_iff.1 hs).1.nonneg_bound
  exact tendsto_lam_mul_valueFun_of_shifted_exp_decay
    (C := (1 + (σ / 2) * Real.exp (-K * Δmax)) * shiftedValueFun lam M f x)
    hB.lam_pos hM hθ hf fun t ht ↦ ((hbd t ht).2).trans_eq (by ring)

private def periodicSinObj (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  10000 * |Real.sin (z 0)|

private lemma periodicSinObj_nice : IsNiceObj periodicSinObj 0 10000 := by
  have hcont : Continuous periodicSinObj := by
    change Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦ 10000 * |Real.sin (z 0)|
    fun_prop
  have hb : ∀ z : EuclideanSpace ℝ (Fin 1), 0 ≤ periodicSinObj z ∧ periodicSinObj z ≤ 10000 := by
    intro z
    refine ⟨mul_nonneg (by norm_num) (abs_nonneg _), ?_⟩
    calc
      10000 * |Real.sin (z 0)| ≤ 10000 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num)
      _ = 10000 := mul_one _
  refine isNiceObj_iff.2 ⟨hcont, hb, ?_⟩
  refine le_antisymm (le_globalMinVal fun z ↦ (hb z).1) ?_
  have h0 : periodicSinObj 0 = 0 := by simp [periodicSinObj]
  exact h0 ▸ globalMinVal_le ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ (hb z).1⟩ 0

private lemma norm_fin1_eq_abs (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma periodicSinObj_hasValuePL : HasValuePL 1 200 10 periodicSinObj := by
  rw [hasValuePL_iff]
  refine ⟨one_pos, by norm_num, fun z ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_apply : e₀ 0 = 1 := by simp [e₀]
  let k : ℤ := Int.floor (z 0 / Real.pi + 1 / 2)
  let zStar : EuclideanSpace ℝ (Fin 1) := ((k : ℝ) * Real.pi) • e₀
  have hzStar_apply : zStar 0 = (k : ℝ) * Real.pi := by simp [zStar, he₀_apply]
  set u := z 0 - (k : ℝ) * Real.pi
  set d := |u|
  have hu_le : |z 0 / Real.pi - (k : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    have h1 : (k : ℝ) ≤ z 0 / Real.pi + 1 / 2 := Int.floor_le _
    have h2 : z 0 / Real.pi + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨by linarith, by linarith⟩
  have hd_le_pi2 : d ≤ Real.pi / 2 := by
    have heq : u = (z 0 / Real.pi - (k : ℝ)) * Real.pi := by
      dsimp [u]; field_simp [Real.pi_pos.ne']
    rw [show d = |u| from rfl, heq, abs_mul, abs_of_pos Real.pi_pos]
    calc
      |z 0 / Real.pi - (k : ℝ)| * Real.pi ≤ (1 / 2) * Real.pi :=
        mul_le_mul_of_nonneg_right hu_le Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hd_le_two : d ≤ 2 := hd_le_pi2.trans (by linarith [Real.pi_lt_four])
  have hnorm_sub : ‖zStar - z‖ = d := by
    rw [norm_fin1_eq_abs, PiLp.sub_apply, hzStar_apply]; dsimp only [d, u]
    rw [← abs_neg]; congr 1; ring
  have hf_lb : 5000 * d ≤ periodicSinObj z := by
    have hsin_eq : |Real.sin (z 0)| = Real.sin d := by
      have hdecomp : z 0 = u + (k : ℝ) * Real.pi := by dsimp [u]; ring
      rw [hdecomp, Real.sin_add_int_mul_pi, abs_mul]
      have hpow : |((-1 : ℝ) ^ k)| = 1 := by simp [abs_zpow]
      rw [hpow, one_mul]
      have hdu_pi : |u| ≤ Real.pi := hd_le_pi2.trans (by linarith [Real.pi_pos])
      rcases le_total 0 u with hu0 | hu0
      · have hu_eq : |u| = u := abs_of_nonneg hu0
        dsimp only [d]
        rw [hu_eq, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (hu_eq ▸ hdu_pi))]
      · have hu_eq : |u| = -u := abs_of_nonpos hu0
        have hsin_neg : Real.sin u = -Real.sin (-u) := by rw [Real.sin_neg, neg_neg]
        dsimp only [d]
        rw [hu_eq, hsin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 hu0) (hu_eq ▸ hdu_pi))]
    have hjordan := Real.mul_le_sin (abs_nonneg u) hd_le_pi2
    have hhalf_le : (1 / 2 : ℝ) * d ≤ 2 / Real.pi * d := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg u)
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) Real.pi_pos]; linarith [Real.pi_lt_four]
    dsimp only [periodicSinObj]; rw [hsin_eq]; linarith
  let w : EuclideanSpace ℝ (Fin 1) := (100 : ℝ) • (zStar - z)
  have hw_norm : ‖w‖ = 100 * d := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hnorm_sub]
  have hw_adm : IsAdmissibleCtrl 200 (fun _ : ℝ ↦ w) := IsAdmissibleCtrl.const (by linarith)
  have h0_adm : IsAdmissibleCtrl 200 (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) :=
    IsAdmissibleCtrl.zero (by norm_num)
  have hreach : ctrlTrajectory z (fun _ ↦ w) (1 / 100 : ℝ) = zStar := by
    rw [ctrlTrajectory_const]; dsimp only [w]; rw [smul_smul]; norm_num
  have hpw := costFunctional_piecewise (lam := 1) one_pos (by norm_num : (0 : ℝ) ≤ 1 / 100)
    periodicSinObj_nice z hw_adm h0_adm
  rw [hreach, costFunctional_zero_ctrl one_pos, div_one] at hpw
  have hf_zStar : periodicSinObj zStar = 0 := by
    simp [periodicSinObj, hzStar_apply, Real.sin_int_mul_pi]
  rw [hf_zStar, mul_zero, add_zero] at hpw
  have hhead_le : ∫ s in (0 : ℝ)..(1 / 100 : ℝ),
      ((1 / 2 : ℝ) * ‖w‖ ^ 2 + periodicSinObj (ctrlTrajectory z (fun _ ↦ w) s)) *
        Real.exp (-1 * s) ≤ 200 * d := by
    have hcont_int : Continuous fun s : ℝ ↦
        ((1 / 2 : ℝ) * ‖w‖ ^ 2 + periodicSinObj (ctrlTrajectory z (fun _ ↦ w) s)) *
          Real.exp (-1 * s) := by
      simp_rw [ctrlTrajectory_const]
      exact (continuous_const.add (periodicSinObj_nice.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hconst_int := intervalIntegral.integral_const (a := (0 : ℝ)) (b := (1 / 100 : ℝ))
      (20000 * d)
    simp only [sub_zero, smul_eq_mul] at hconst_int
    have h200 : (1 / 100 : ℝ) * (20000 * d) = 200 * d := by ring
    rw [← h200, ← hconst_int]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hcont_int.intervalIntegrable _ _) intervalIntegrable_const fun s hs ↦ ?_
    have hexp_le : Real.exp (-1 * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
    have hkin : (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ 10000 * d := by rw [hw_norm]; nlinarith [abs_nonneg u]
    have hpot : periodicSinObj (ctrlTrajectory z (fun _ ↦ w) s) ≤ 10000 * d := by
      rw [ctrlTrajectory_const]
      have hcoord : (z + s • w) 0 = (1 - 100 * s) * u + (k : ℝ) * Real.pi := by
        simp only [PiLp.add_apply, PiLp.smul_apply, w, PiLp.sub_apply, hzStar_apply, smul_eq_mul]
        dsimp only [u]; ring
      dsimp only [periodicSinObj]
      rw [hcoord, Real.sin_add_int_mul_pi, abs_mul]
      have hpow : |((-1 : ℝ) ^ k)| = 1 := by simp [abs_zpow]
      rw [hpow, one_mul]
      have habs_sin : |Real.sin ((1 - 100 * s) * u)| ≤ d := by
        calc
          |Real.sin ((1 - 100 * s) * u)| ≤ |(1 - 100 * s) * u| := Real.abs_sin_le_abs
          _ = |1 - 100 * s| * d := abs_mul _ _
          _ ≤ 1 * d := mul_le_mul_of_nonneg_right
              (abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩) (abs_nonneg u)
          _ = d := one_mul d
      linarith
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 +
        periodicSinObj (ctrlTrajectory z (fun _ ↦ w) s) :=
      add_nonneg (by positivity) (periodicSinObj_nice.le_apply _)
    nlinarith [Real.exp_pos (-1 * s)]
  have hval_le : valueFun 1 200 periodicSinObj z ≤ 200 * d :=
    (valueFun_le_costFunctional one_pos periodicSinObj_nice
      (hw_adm.piecewise h0_adm (T := (1 / 100 : ℝ)))).trans (hpw.symm ▸ hhead_le)
  linarith [abs_nonneg u]

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` showing that discrete sampled quasi-optimality
`IsSampledQuasiOptCtrl` at times `τ i` alone (without inter-sample quasi-optimality) does not
imply exponential decay of `shiftedValueFun` or convergence of `lam * valueFun` to
`globalMinVal f`, even when the claimed decay rate `θ` is strictly positive. -/
theorem exists_isSampledQuasiOptCtrl_not_exp_decay :
    ∃ (lam M K fLow fHigh Δmin Δmax σ : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x : EuclideanSpace ℝ (Fin 1)) (α : ℝ → EuclideanSpace ℝ (Fin 1)) (τ : ℕ → ℝ),
      IsNiceObj f fLow fHigh ∧
      HasValuePL lam M K f ∧
      HasShiftedValuePL lam M K f ∧
      IsSampledQuasiOptCtrl lam M K f x α τ Δmin Δmax σ ∧
      let c := (σ / 2) * Real.exp (-K * Δmax)
      let θ := K - lam - K * c - Real.log (1 + c) / Δmin
      0 < θ ∧
      (¬ ∀ t ≥ 0,
        shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
          (1 + c) * Real.exp (-θ * t) * shiftedValueFun lam M f x) ∧
      ¬ Tendsto (fun t ↦ lam * valueFun lam M f (ctrlTrajectory x α t)) atTop
          (𝓝 (globalMinVal f)) := by
  let f := periodicSinObj
  have hf_nice : IsNiceObj f 0 10000 := periodicSinObj_nice
  have hPL : HasValuePL 1 200 10 f := periodicSinObj_hasValuePL
  have hB : HasShiftedValuePL 1 200 10 f := hPL.to_shifted hf_nice le_rfl (by norm_num)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x : EuclideanSpace ℝ (Fin 1) := (Real.pi / 2) • e₀
  have hx_apply : x 0 = Real.pi / 2 := by simp [x, e₀]
  have hfx : f x = 10000 := by simp [f, periodicSinObj, hx_apply, Real.sin_pi_div_two]
  have hf_min : globalMinVal f = 0 := hf_nice.low_eq_globalMinVal.symm
  have hx_not_min : x ∉ globalMinimizers f := by
    rw [mem_globalMinimizers_iff, hfx, hf_min]; norm_num
  set u₀ := shiftedValueFun 1 200 f x
  have hu₀_pos : 0 < u₀ := by
    have hnn : 0 ≤ u₀ := shiftedValueFun_nonneg one_pos (by norm_num) hf_nice x
    have hne : u₀ ≠ 0 := fun h0 ↦
      hx_not_min ((shiftedValueFun_eq_zero_iff hf_nice one_pos (by norm_num) x).1 h0)
    exact lt_of_le_of_ne hnn hne.symm
  obtain ⟨_, ⟨β, hβ, rfl⟩, hβ_lt⟩ := exists_lt_of_csInf_lt
    (valueFun_nonempty (lam := 1) (f := shiftedObj f) (by norm_num : (0 : ℝ) ≤ 200) x)
    (by rw [← valueFun_def, ← shiftedValueFun_def]; change u₀ < (5 / 4 : ℝ) * u₀; linarith)
  rw [← shiftedCostFunctional_def] at hβ_lt
  set T : ℝ := max 1 (Real.log (120000 / u₀))
  have hT_ge1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := zero_le_one.trans hT_ge1
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge1
  have hexp_T : 30000 * Real.exp (-T) ≤ (1 / 4 : ℝ) * u₀ := by
    have hdiv_pos : 0 < 120000 / u₀ := div_pos (by norm_num) hu₀_pos
    have h12 : 120000 / u₀ ≤ Real.exp T :=
      (Real.exp_log hdiv_pos).symm ▸ Real.exp_le_exp.2 (le_max_right _ _)
    rw [Real.exp_neg]
    calc
      30000 * (Real.exp T)⁻¹ ≤ 30000 * (120000 / u₀)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hdiv_pos h12) (by norm_num)
      _ = (1 / 4 : ℝ) * u₀ := by field_simp [hu₀_pos.ne']; ring
  set Δ : ℝ := 2 * T
  have hΔ_pos : 0 < Δ := by linarith
  have hΔ_ge2 : 2 ≤ Δ := by linarith
  let z₁ := ctrlTrajectory x β T
  let w : EuclideanSpace ℝ (Fin 1) := (1 / T) • (x - z₁)
  have hw_norm : ‖w‖ ≤ 200 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    have hdist := norm_ctrlTrajectory_sub_le x hβ le_rfl hT0
    rw [ctrlTrajectory_zero, sub_zero, abs_of_nonneg hT0] at hdist
    calc
      1 / T * ‖z₁ - x‖ ≤ 1 / T * (200 * T) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 200 := by field_simp [hT_pos.ne']
  have hw_adm : IsAdmissibleCtrl 200 (fun _ : ℝ ↦ w) := IsAdmissibleCtrl.const hw_norm
  let α_one : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ if s < T then β s else w
  have hα_one_adm : IsAdmissibleCtrl 200 α_one := hβ.piecewise hw_adm
  have hα_one_return : ctrlTrajectory x α_one Δ = x := by
    rw [show Δ = T + T by dsimp [Δ]; ring]
    have hpw := ctrlTrajectory_piecewise_right x hβ hw_adm hT0 hT0
    dsimp only [α_one] at hpw ⊢
    rw [hpw, ctrlTrajectory_const]
    dsimp only [w, z₁]; rw [smul_smul, mul_one_div_cancel hT_pos.ne', one_smul, add_sub_cancel]
  let α : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ α_one (s - (Int.floor (s / Δ) : ℝ) * Δ)
  have hmod_nonneg : ∀ s : ℝ, 0 ≤ s - (Int.floor (s / Δ) : ℝ) * Δ := fun s ↦ by
    have hle := mul_le_mul_of_nonneg_right (Int.floor_le (s / Δ)) hΔ_pos.le
    rw [div_mul_cancel₀ _ hΔ_pos.ne'] at hle; linarith
  have hα_adm : IsAdmissibleCtrl 200 α := by
    rw [isAdmissibleCtrl_iff]
    refine ⟨hα_one_adm.measurable.comp ?_, fun s _ ↦ hα_one_adm.norm_le (hmod_nonneg s)⟩
    exact measurable_id.sub
      ((measurable_from_top.comp ((measurable_id.div_const Δ).floor)).mul_const Δ)
  have hα_per : ∀ s : ℝ, α (s + Δ) = α s := fun s ↦ by
    dsimp only [α]
    rw [show (s + Δ) / Δ = s / Δ + 1 by field_simp [hΔ_pos.ne'], Int.floor_add_one]
    push_cast; congr 1; ring
  let τ : ℕ → ℝ := fun i ↦ (i : ℝ) * Δ
  have hα_shift_τ : ∀ i : ℕ, (fun s ↦ α (s + τ i)) = α := by
    intro i; induction i with
    | zero => ext s; simp [τ]
    | succ i ih =>
      ext s
      rw [show s + τ (i + 1) = (s + Δ) + τ i by dsimp [τ]; push_cast; ring,
        congr_fun ih (s + Δ), hα_per]
  have hα_eq_on : ∀ s ∈ Ico (0 : ℝ) Δ, α s = α_one s := fun s hs ↦ by
    have hfl : Int.floor (s / Δ) = 0 := by
      rw [Int.floor_eq_iff]; push_cast
      exact ⟨div_nonneg hs.1 hΔ_pos.le, by simpa using (div_lt_one hΔ_pos).2 hs.2⟩
    simp [α, hfl]
  have hy_Δ : ctrlTrajectory x α Δ = x := by
    have heq_int : ∫ s in (0 : ℝ)..Δ, α s = ∫ s in (0 : ℝ)..Δ, α_one s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne Δ] with s hsΔ hsIoc
      rw [uIoc_of_le hΔ_pos.le] at hsIoc
      exact hα_eq_on s ⟨hsIoc.1.le, lt_of_le_of_ne hsIoc.2 hsΔ⟩
    rw [ctrlTrajectory_apply, heq_int, ← ctrlTrajectory_apply, hα_one_return]
  have hy_τ : ∀ i : ℕ, ctrlTrajectory x α (τ i) = x := by
    intro i; induction i with
    | zero => simp [τ]
    | succ i ih =>
      rw [show τ (i + 1) = Δ + τ i by dsimp [τ]; push_cast; ring,
        ← ctrlTrajectory_shift x hα_adm (hs := hΔ_pos.le)
          (hT := mul_nonneg (Nat.cast_nonneg i) hΔ_pos.le),
        ih, hα_shift_τ i, hy_Δ]
  have hcost_head : ∫ s in (0 : ℝ)..T,
      ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)) * Real.exp (-1 * s) ≤
      shiftedCostFunctional 1 f x β := by
    have htr_eq : ∀ s ∈ Icc (0 : ℝ) T, ctrlTrajectory x α s = ctrlTrajectory x β s := by
      intro s hs
      have h1 : ctrlTrajectory x α s = ctrlTrajectory x α_one s := by
        rw [ctrlTrajectory_apply, ctrlTrajectory_apply]; congr 1
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with r hr
        rw [uIoc_of_le hs.1] at hr
        exact hα_eq_on r ⟨hr.1.le, hr.2.trans_lt (hs.2.trans_lt (by linarith))⟩
      exact h1.trans (ctrlTrajectory_piecewise_left (α₂ := fun _ ↦ w) x hβ hs.1 hs.2)
    have hint_eq : ∫ s in (0 : ℝ)..T,
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)) * Real.exp (-1 * s) =
        ∫ s in (0 : ℝ)..T,
          ((1 / 2 : ℝ) * ‖β s‖ ^ 2 + shiftedObj f (ctrlTrajectory x β s)) *
            Real.exp (-1 * s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne T] with s hsT hsIoc
      rw [uIoc_of_le hT0] at hsIoc
      have hs_lt_T : s < T := lt_of_le_of_ne hsIoc.2 hsT
      have hαs : α s = β s := by
        rw [hα_eq_on s ⟨hsIoc.1.le, hs_lt_T.trans (by linarith)⟩]; simp [α_one, hs_lt_T]
      rw [hαs, htr_eq s ⟨hsIoc.1.le, hsIoc.2⟩]
    rw [hint_eq]
    have hsp_β := costFunctional_split one_pos hT0 hf_nice.shiftedObj x hβ
    have htail_β_nn : 0 ≤ Real.exp (-1 * T) *
        costFunctional 1 (shiftedObj f) (ctrlTrajectory x β T) (fun s ↦ β (s + T)) := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      simpa [zero_div] using le_costFunctional one_pos hf_nice.shiftedObj
        (ctrlTrajectory x β T) (hβ.shift hT0)
    rw [shiftedCostFunctional_def]; linarith
  have hcost_tail : ∀ z : EuclideanSpace ℝ (Fin 1),
      ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 1)}, IsAdmissibleCtrl 200 γ →
        shiftedCostFunctional 1 f z γ ≤ 30000 := by
    intro z γ hγ
    rw [shiftedCostFunctional_def, costFunctional_apply]
    have hdom : IntegrableOn (fun s ↦ (30000 : ℝ) * Real.exp (-1 * s)) (Ioi 0) :=
      IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul 30000)
        (fun s _ ↦ by ring_nf) measurableSet_Ioi
    have hInt_γ := hγ.costFunctional_integrableOn one_pos hf_nice.shiftedObj z
    have hmono := setIntegral_mono_on hInt_γ hdom measurableSet_Ioi fun s hs ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hn : ‖γ s‖ ^ 2 ≤ 200 ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (γ s)]) (hγ.norm_le hs.out.le)
      linarith [hf_nice.shiftedObj.apply_le (ctrlTrajectory z γ s)]
    have heval : ∫ s in Ioi (0 : ℝ), (30000 : ℝ) * Real.exp (-1 * s) = 30000 := by
      rw [integral_const_mul, setIntegral_Ioi_exp_neg_mul one_pos 0]; norm_num
    exact hmono.trans_eq heval
  have hcost_α : shiftedCostFunctional 1 f x α ≤ (3 / 2 : ℝ) * u₀ := by
    have hsp := costFunctional_split one_pos hT0 hf_nice.shiftedObj x hα_adm
    simp only [← shiftedCostFunctional_def] at hsp
    have htail_bd : Real.exp (-1 * T) *
        shiftedCostFunctional 1 f (ctrlTrajectory x α T) (fun s ↦ α (s + T)) ≤
        (1 / 4 : ℝ) * u₀ := by
      have h1 := mul_le_mul_of_nonneg_left
        (hcost_tail (ctrlTrajectory x α T) (hα_adm.shift hT0)) (Real.exp_pos (-1 * T)).le
      have h2 : Real.exp (-1 * T) * 30000 = 30000 * Real.exp (-T) := by ring_nf
      linarith
    linarith
  let σ : ℝ := Real.exp (10 * Δ)
  have hσ_pos : 0 < σ := Real.exp_pos _
  have hc_eq : (σ / 2) * Real.exp (-10 * Δ) = (1 / 2 : ℝ) := by
    dsimp only [σ]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    have h0 : 10 * Δ + -10 * Δ = 0 := by ring
    rw [h0, Real.exp_zero]
  have hsampled : IsSampledQuasiOptCtrl 1 200 10 f x α τ Δ Δ σ := by
    rw [isSampledQuasiOptCtrl_iff]
    refine ⟨hα_adm, hΔ_pos, hσ_pos, by simp [τ], fun i ↦ ?_, fun i ↦ ?_⟩
    · have hdiff : τ (i + 1) - τ i = Δ := by dsimp [τ]; push_cast; ring
      exact ⟨hdiff.symm.le, hdiff.le⟩
    · rw [hy_τ i, hα_shift_τ i, hc_eq]
      linarith
  refine ⟨1, 200, 10, 0, 10000, Δ, Δ, σ, f, x, α, τ, hf_nice, hPL, hB, hsampled, ?_⟩
  dsimp only
  rw [hc_eq]
  set θ : ℝ := 10 - 1 - 10 * (1 / 2 : ℝ) - Real.log (1 + (1 / 2 : ℝ)) / Δ
  have hlog_le : Real.log (1 + (1 / 2 : ℝ)) ≤ 1 / 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2)
    linarith
  have hlog_div_le : Real.log (1 + (1 / 2 : ℝ)) / Δ ≤ 1 / 4 := by
    have hlog_nn : 0 ≤ Real.log (1 + (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
    calc
      Real.log (1 + (1 / 2 : ℝ)) / Δ ≤ (1 / 2 : ℝ) / Δ :=
        div_le_div_of_nonneg_right hlog_le hΔ_pos.le
      _ ≤ (1 / 2 : ℝ) / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hΔ_ge2
      _ = 1 / 4 := by norm_num
  have hθ_ge : (15 / 4 : ℝ) ≤ θ := by
    dsimp only [θ]
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · intro hall
    have h_at_Δ := hall Δ hΔ_pos.le
    rw [hy_Δ] at h_at_Δ
    have hexp_lt : Real.exp (-θ * Δ) ≤ 1 / 2 := by
      have h1 : -θ * Δ ≤ -1 := by nlinarith
      have h2 : Real.exp (-θ * Δ) ≤ Real.exp (-1) := Real.exp_le_exp.2 h1
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he_inv : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).2 (by linarith)
      exact h2.trans he_inv
    nlinarith
  · intro htend
    have hτ_tend : Tendsto τ atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hΔ_pos
    have hsubseq := htend.comp hτ_tend
    have hconst : ((fun t ↦ (1 : ℝ) * valueFun 1 200 f (ctrlTrajectory x α t)) ∘ τ) =
        fun _ : ℕ ↦ valueFun 1 200 f x := by
      ext i
      dsimp only [Function.comp_apply]
      rw [one_mul, hy_τ i]
    rw [hconst, hf_min] at hsubseq
    have hlim_eq : valueFun 1 200 f x = 0 := tendsto_nhds_unique tendsto_const_nhds hsubseq
    have hu₀_eq : u₀ = valueFun 1 200 f x := by
      dsimp only [u₀]
      rw [shiftedValueFun_eq_valueFun_sub (M := 200) one_pos (by norm_num) hf_nice x, hf_min,
        zero_div, sub_zero]
    linarith

end Papers.arxiv_2511_11122
end
