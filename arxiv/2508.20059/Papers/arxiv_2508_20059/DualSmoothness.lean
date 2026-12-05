module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Le Corre, Julien Cardinal, Ana
   Bušić, "Moment Constrained Optimal Transport for Thermostatically Controlled Loads",
   arXiv:2508.20059, https://arxiv.org/abs/2508.20059. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20059.Defs
public import Papers.arxiv_2508_20059.DualCalculus
public import Papers.arxiv_2508_20059.Duality

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Lipschitz and `L`-Smoothness Bounds for the Rescaled Dual Objective

Global gradient-norm bound (`\ell_\infty` Lipschitz continuity) and Euclidean `L`-smoothness
quadratic upper bound on `rescaledDual` in Section 3.3 and Section 4 of
`main.tex` (`arXiv:2508.20059`).

## Main declarations

* `Papers.arxiv_2508_20059.rescaledDual_abs_sub_le`: global Lipschitz bound on `rescaledDual`.
* `Papers.arxiv_2508_20059.rescaledDual_quadratic_upper_bound`: quadratic `L`-smoothness upper
  bound on `rescaledDual` with smoothness constant `A * M_f^2`.
-/

public section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2508_20059

section DualSmoothness

variable {𝒳 𝒳₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒳₀] {A : ℕ}

/-- Global Lipschitz bound on `rescaledDual` in the `\ell_\infty` (`Fin A → ℝ`) norm. -/
theorem rescaledDual_abs_sub_le {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (w₁ w₂ : Fin A → ℝ) :
    |rescaledDual initState μ₁ μ₂ c f ε w₂ - rescaledDual initState μ₁ μ₂ c f ε w₁| ≤
      (A : ℝ) * hreg.feat_bdd.choose * ‖w₂ - w₁‖ := by
  set M_f := hreg.feat_bdd.choose
  have hMf0 := hreg.feat_bdd.choose_spec.1
  have hMf := hreg.feat_bdd.choose_spec.2
  have hbound : ∀ z : Fin A → ℝ, ‖rescaledDualGrad initState μ₁ μ₂ c f ε z‖ ≤ (A : ℝ) * M_f := by
    intro z
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have : IsProbabilityMeasure (gibbsMarginal initState μ₁ μ₂ c f ε (fun a ↦ ε * z a)) :=
      gibbsMarginal_isProbabilityMeasure hreg _
    rw [Real.norm_eq_abs, rescaledDualGrad_apply hreg, abs_neg]
    have hpt : ∀ y : 𝒳, |∑ a : Fin A, v a * f y a| ≤ (A : ℝ) * M_f * ‖v‖ := fun y ↦ by
      calc |∑ a : Fin A, v a * f y a|
          ≤ ∑ a : Fin A, |v a * f y a| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : Fin A, |v a| * |f y a| := by simp [abs_mul]
        _ ≤ ∑ _a : Fin A, ‖v‖ * M_f := Finset.sum_le_sum fun a _ ↦
            mul_le_mul (norm_le_pi_norm v a) (hMf y a) (abs_nonneg _) (norm_nonneg _)
        _ = (A : ℝ) * M_f * ‖v‖ := by simp [Finset.sum_const]; ring
    have hint_sum : Integrable (fun y ↦ ∑ a : Fin A, v a * f y a)
        (gibbsMarginal initState μ₁ μ₂ c f ε (fun a ↦ ε * z a)) :=
      integrable_finsetSum Finset.univ fun a _ ↦
        (Integrable.of_bound ((measurable_pi_apply a).comp hreg.meas_feat).aestronglyMeasurable
          M_f (Filter.Eventually.of_forall fun y ↦ Real.norm_eq_abs _ ▸ hMf y a)).const_mul _
    have hmono := integral_mono hint_sum.norm (integrable_const ((A : ℝ) * M_f * ‖v‖)) hpt
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans hmono
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hasFDerivAt_rescaledDual hreg hlog z).hasFDerivWithinAt)
    (fun z _ ↦ hbound z) (Set.mem_univ w₁) (Set.mem_univ w₂)

private lemma rescaledDualHessian_diag_le {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (w d : Fin A → ℝ) :
    rescaledDualHessian initState μ₁ μ₂ c f ε w d d ≤
      ((A : ℝ) * hreg.feat_bdd.choose ^ 2) * ∑ a : Fin A, (d a) ^ 2 := by
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  set M_f := hreg.feat_bdd.choose
  have hMf0 := hreg.feat_bdd.choose_spec.1
  have hMf := hreg.feat_bdd.choose_spec.2
  let C : ℝ := ((A : ℝ) * M_f ^ 2) * ∑ a : Fin A, (d a) ^ 2
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let lam : Fin A → ℝ := fun a ↦ ε * w a
  let V (y' : 𝒳) : ℝ := ∑ a : Fin A, d a * f y' a
  have hV_sq (y' : 𝒳) : V y' * V y' ≤ C := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin A)) d (f y')
    have hf_sq : ∑ a : Fin A, f y' a ^ 2 ≤ (A : ℝ) * M_f ^ 2 := by
      calc ∑ a : Fin A, f y' a ^ 2
          ≤ ∑ _a : Fin A, M_f ^ 2 := Finset.sum_le_sum fun a _ ↦ by
              simpa [sq_abs] using sq_le_sq' (abs_le.mp (hMf y' a)).1 (abs_le.mp (hMf y' a)).2
        _ = (A : ℝ) * M_f ^ 2 := by simp [Finset.sum_const]
    calc V y' * V y' = (∑ a : Fin A, d a * f y' a) ^ 2 := (sq _).symm
      _ ≤ (∑ a : Fin A, d a ^ 2) * (∑ a : Fin A, f y' a ^ 2) := hcs
      _ ≤ (∑ a : Fin A, d a ^ 2) * ((A : ℝ) * M_f ^ 2) :=
          mul_le_mul_of_nonneg_left hf_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = C := mul_comm _ _
  let M_V : ℝ := (∑ a : Fin A, |d a|) * M_f
  have hVb (y' : 𝒳) : |V y'| ≤ M_V :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun a _ ↦
      (abs_mul (d a) (f y' a)).symm ▸ mul_le_mul_of_nonneg_left (hMf y' a) (abs_nonneg _)).trans_eq
      (Finset.sum_mul _ _ _).symm
  have hV_meas : Measurable V := Finset.measurable_sum _ fun a _ ↦
    measurable_const.mul ((measurable_pi_apply a).comp hreg.meas_feat)
  have h_pt {x : 𝒳} (hx : 0 < μ₂.real {y' | initState y' = initState x}) :
      ∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y' * V y')) y ∂μ₂ -
      (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y')) y ∂μ₂) ^ 2 ≤ C := by
    have hsq_nn : 0 ≤ (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y')) y ∂μ₂) ^ 2 :=
      sq_nonneg _
    have hbd_int : ∀ y, ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y' * V y')) y ≤
        C * ({y' : 𝒳 | initState y' = initState x}.indicator
          (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y'))) y := fun y ↦ by
      by_cases hy : initState y = initState x
      · simp only [Set.mem_ofPred_eq, hy, Set.indicator_of_mem, mul_assoc]
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hV_sq y) (Real.exp_pos _).le
      · simp [hy]
    obtain ⟨M_c, _, hMc⟩ := hreg.cost_bdd
    let B : ℝ := ε⁻¹ * ((∑ a : Fin A, |lam a|) * M_f + M_c)
    have hZpos : 0 < condPartition initState μ₂ c f ε lam x :=
      condPartition_pos hreg lam hx
    let Ebd : ℝ := Real.exp B / condPartition initState μ₂ c f ε lam x
    have hE_le (y' : 𝒳) : Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') ≤ Ebd := by
      have harg : gibbsLogRatio initState μ₂ c f ε lam x y' =
          ε⁻¹ * dualTilt c f lam x y' - Real.log (condPartition initState μ₂ c f ε lam x) := by
        rw [gibbsLogRatio_def, regLogMGF_def]
        field_simp [hreg.eps_pos.ne']
      rw [harg, Real.exp_sub, Real.exp_log hZpos]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZpos.le
      exact mul_le_mul_of_nonneg_left
        (abs_le.mp (dualTilt_abs_le hreg.cost_nonneg hMc hMf lam x y')).2
        (inv_nonneg.mpr hreg.eps_pos.le)
    have h1_int : Integrable ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y'))) μ₂ := by
      refine (Integrable.of_bound ((gibbsLogRatio_measurable hreg lam).comp
        (measurable_const.prodMk measurable_id)).exp.aestronglyMeasurable Ebd
        (Filter.Eventually.of_forall fun y' ↦ ?_)).indicator (hreg.meas_fiber (initState x))
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hE_le y'
    have h2_int : Integrable ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y' * V y')) μ₂ := by
      refine (Integrable.of_bound
        ((((gibbsLogRatio_measurable hreg lam).comp (measurable_const.prodMk measurable_id)).exp.mul
          hV_meas).mul hV_meas).aestronglyMeasurable (Ebd * (M_V * M_V))
        (Filter.Eventually.of_forall fun y' ↦ ?_)).indicator (hreg.meas_fiber (initState x))
      dsimp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
      exact mul_le_mul (hE_le y') (mul_le_mul (hVb y') (hVb y') (abs_nonneg _)
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hMf0))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (div_nonneg (Real.exp_pos _).le hZpos.le)
    have hmono := integral_mono h2_int (h1_int.const_mul C) hbd_int
    rw [integral_const_mul, integral_exp_gibbsLogRatio_eq_one hreg lam hx, mul_one] at hmono
    linarith
  have h_all_int : Integrable (fun x ↦
      ∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y' * V y')) y ∂μ₂ -
      (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y')) y ∂μ₂) ^ 2) μ₁ := by
    have hmeas_lhs : Measurable (fun x ↦ ∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y' * V y')) y ∂μ₂) := by
      have hset : MeasurableSet {p : 𝒳 × 𝒳 | initState p.2 = initState p.1} := by
        have hswap : {p : 𝒳 × 𝒳 | initState p.2 = initState p.1} =
            Prod.swap ⁻¹' {p : 𝒳 × 𝒳 | initState p.1 = initState p.2} := by ext p; simp [eq_comm]
        rw [hswap]; exact hreg.meas_eq_init.preimage measurable_swap
      have hm : Measurable (fun p : 𝒳 × 𝒳 ↦ ({y' : 𝒳 | initState y' = initState p.1}.indicator
          (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam p.1 y') * V y' * V y'))
          p.2) := by
        have hind : (fun p : 𝒳 × 𝒳 ↦ ({y' : 𝒳 | initState y' = initState p.1}.indicator
            (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam p.1 y') * V y' * V y')) p.2) =
            {p : 𝒳 × 𝒳 | initState p.2 = initState p.1}.indicator (fun p : 𝒳 × 𝒳 ↦
              Real.exp (gibbsLogRatio initState μ₂ c f ε lam p.1 p.2) * V p.2 * V p.2) := by
          ext p; by_cases hp : initState p.2 = initState p.1 <;> simp [Set.mem_ofPred_eq, hp]
        rw [hind]
        exact (((gibbsLogRatio_measurable hreg lam).exp.mul (hV_meas.comp measurable_snd)).mul
          (hV_meas.comp measurable_snd)).indicator hset
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have hmeas_rhs : Measurable (fun x ↦ ∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y')) y ∂μ₂) := by
      have hset : MeasurableSet {p : 𝒳 × 𝒳 | initState p.2 = initState p.1} := by
        have hswap : {p : 𝒳 × 𝒳 | initState p.2 = initState p.1} =
            Prod.swap ⁻¹' {p : 𝒳 × 𝒳 | initState p.1 = initState p.2} := by ext p; simp [eq_comm]
        rw [hswap]; exact hreg.meas_eq_init.preimage measurable_swap
      have hm : Measurable (fun p : 𝒳 × 𝒳 ↦ ({y' : 𝒳 | initState y' = initState p.1}.indicator
          (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam p.1 y') * V y')) p.2) := by
        have hind : (fun p : 𝒳 × 𝒳 ↦ ({y' : 𝒳 | initState y' = initState p.1}.indicator
            (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam p.1 y') * V y')) p.2) =
            {p : 𝒳 × 𝒳 | initState p.2 = initState p.1}.indicator (fun p : 𝒳 × 𝒳 ↦
              Real.exp (gibbsLogRatio initState μ₂ c f ε lam p.1 p.2) * V p.2) := by
          ext p; by_cases hp : initState p.2 = initState p.1 <;> simp [Set.mem_ofPred_eq, hp]
        rw [hind]
        exact ((gibbsLogRatio_measurable hreg lam).exp.mul (hV_meas.comp measurable_snd)).indicator
          hset
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have hbdd_x {x : 𝒳} (hx : 0 < μ₂.real {y' | initState y' = initState x}) :
        |∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y' * V y')) y ∂μ₂ -
        (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator (fun y' ↦
          Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y')) y ∂μ₂) ^ 2| ≤ C := by
      have h_nonneg : 0 ≤ ∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
          (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y' * V y')) y ∂μ₂ -
          (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
            (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y')) y ∂μ₂) ^ 2 := by
        obtain ⟨M_c, _, hMc⟩ := hreg.cost_bdd
        let B : ℝ := ε⁻¹ * ((∑ a : Fin A, |lam a|) * M_f + M_c)
        have hZpos : 0 < condPartition initState μ₂ c f ε lam x :=
          condPartition_pos hreg lam hx
        let Ebd : ℝ := Real.exp B / condPartition initState μ₂ c f ε lam x
        have hEbd0 : 0 ≤ Ebd := div_nonneg (Real.exp_pos _).le hZpos.le
        have hE_le (y' : 𝒳) : Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') ≤ Ebd := by
          have harg : gibbsLogRatio initState μ₂ c f ε lam x y' =
              ε⁻¹ * dualTilt c f lam x y' - Real.log (condPartition initState μ₂ c f ε lam x) := by
            rw [gibbsLogRatio_def, regLogMGF_def]; field_simp [hreg.eps_pos.ne']
          rw [harg, Real.exp_sub, Real.exp_log hZpos]
          exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (abs_le.mp (dualTilt_abs_le hreg.cost_nonneg hMc hMf lam x y')).2
            (inv_nonneg.mpr hreg.eps_pos.le))) hZpos.le
        let m : ℝ := ∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
          (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y')) y ∂μ₂
        have hMV0 : 0 ≤ M_V := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hMf0
        have h0_int : Integrable ({y' : 𝒳 | initState y' = initState x}.indicator
            (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y'))) μ₂ := by
          refine (Integrable.of_bound ((gibbsLogRatio_measurable hreg lam).comp
            (measurable_const.prodMk measurable_id)).exp.aestronglyMeasurable Ebd
            (Filter.Eventually.of_forall fun y' ↦ ?_)).indicator (hreg.meas_fiber (initState x))
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hE_le y'
        have h1_int : Integrable ({y' : 𝒳 | initState y' = initState x}.indicator
            (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y')) μ₂ := by
          refine (Integrable.of_bound (((gibbsLogRatio_measurable hreg lam).comp
            (measurable_const.prodMk measurable_id)).exp.mul hV_meas).aestronglyMeasurable
            (Ebd * M_V) (Filter.Eventually.of_forall fun y' ↦ ?_)).indicator
            (hreg.meas_fiber (initState x))
          dsimp only [Pi.mul_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hE_le y') (hVb y') (abs_nonneg _) hEbd0
        have h2_int : Integrable ({y' : 𝒳 | initState y' = initState x}.indicator
            (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y' * V y')) μ₂ := by
          refine (Integrable.of_bound ((((gibbsLogRatio_measurable hreg lam).comp
            (measurable_const.prodMk measurable_id)).exp.mul hV_meas).mul
            hV_meas).aestronglyMeasurable (Ebd * (M_V * M_V))
            (Filter.Eventually.of_forall fun y' ↦ ?_)).indicator (hreg.meas_fiber (initState x))
          dsimp only [Pi.mul_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
          exact mul_le_mul (hE_le y') (mul_le_mul (hVb y') (hVb y') (abs_nonneg _) hMV0)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hEbd0
        let f0 : 𝒳 → ℝ := {y' : 𝒳 | initState y' = initState x}.indicator
          (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y'))
        let f1 : 𝒳 → ℝ := {y' : 𝒳 | initState y' = initState x}.indicator
          (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y')
        let f2 : 𝒳 → ℝ := {y' : 𝒳 | initState y' = initState x}.indicator
          (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * V y' * V y')
        have hrew : (fun y ↦ ({y' : 𝒳 | initState y' = initState x}.indicator
            (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * (V y' - m) ^ 2)) y) =
            fun y ↦ (f2 y - (2 * m) * f1 y) + (m ^ 2) * f0 y := by
          ext y
          dsimp only [f0, f1, f2]
          by_cases hy : initState y = initState x <;> simp [hy]; ring
        have hsq : 0 ≤ ∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
            (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y') * (V y' - m) ^ 2)) y
            ∂μ₂ :=
          integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) y
        have hlin : ∫ y, (f2 y - 2 * m * f1 y + m ^ 2 * f0 y) ∂μ₂ =
            (∫ y, f2 y ∂μ₂ - 2 * m * ∫ y, f1 y ∂μ₂) + m ^ 2 * ∫ y, f0 y ∂μ₂ :=
          (integral_add (h2_int.sub (h1_int.const_mul (2 * m)))
            (h0_int.const_mul (m ^ 2))).trans (by
              dsimp only [Pi.sub_apply]
              rw [integral_sub h2_int (h1_int.const_mul (2 * m)), integral_const_mul,
                integral_const_mul])
        rw [hrew, hlin] at hsq
        have h0_eq : ∫ y, f0 y ∂μ₂ = 1 := integral_exp_gibbsLogRatio_eq_one hreg lam hx
        change 0 ≤ (∫ y, f2 y ∂μ₂ - 2 * m * m) + m ^ 2 * ∫ y, f0 y ∂μ₂ at hsq
        rw [h0_eq] at hsq
        change 0 ≤ ∫ y, f2 y ∂μ₂ - m ^ 2
        linarith
      rw [abs_of_nonneg h_nonneg]
      exact h_pt hx
    exact Integrable.of_bound (hmeas_lhs.sub (hmeas_rhs.pow_const 2)).aestronglyMeasurable
      C (hreg.ae_fiber_pos.mono fun x hx ↦ Real.norm_eq_abs _ ▸ hbdd_x hx)
  rw [rescaledDualHessian_def]
  have hmain := integral_mono_ae h_all_int (integrable_const C)
    (hreg.ae_fiber_pos.mono fun x hx ↦ h_pt hx)
  rw [integral_const, probReal_univ, one_smul] at hmain
  simpa only [V, C, M_f, sq, mul_assoc] using hmain

/-- `L`-smoothness quadratic upper bound for `rescaledDual` on `\mathbb{R}^A` with Lipschitz
gradient constant `(A : ℝ) * M_f^2`. -/
theorem rescaledDual_quadratic_upper_bound {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (zeta d : Fin A → ℝ) :
    rescaledDual initState μ₁ μ₂ c f ε (fun a ↦ zeta a + d a) ≤
      rescaledDual initState μ₁ μ₂ c f ε zeta +
        (∑ a : Fin A, (-∫ y, f y a ∂gibbsMarginal initState μ₁ μ₂ c f ε
          (fun b ↦ ε * zeta b)) * d a) +
        ((A : ℝ) * hreg.feat_bdd.choose ^ 2 / 2) * ∑ a : Fin A, (d a) ^ 2 := by
  let L : ℝ := (A : ℝ) * hreg.feat_bdd.choose ^ 2
  let C : ℝ := L * ∑ a : Fin A, (d a) ^ 2
  let path (t : ℝ) : Fin A → ℝ := zeta + t • d
  let g (t : ℝ) : ℝ := rescaledDual initState μ₁ μ₂ c f ε (path t)
  let g' (t : ℝ) : ℝ := (rescaledDualGrad initState μ₁ μ₂ c f ε (path t)) d
  have hpd (t : ℝ) : HasDerivAt path d t := by
    simpa [path] using ((hasDerivAt_id t).smul_const d).const_add zeta
  have hgd (t : ℝ) : HasDerivAt g (g' t) t :=
    (hasFDerivAt_rescaledDual hreg hlog (path t)).comp_hasDerivAt t (hpd t)
  have hg'd (t : ℝ) : HasDerivAt g' (rescaledDualHessian initState μ₁ μ₂ c f ε (path t) d d) t := by
    simpa [rescaledDualHessianCLM_apply hreg] using
      ((hasFDerivAt_rescaledDualGrad hreg (path t)).comp_hasDerivAt t (hpd t)).clm_apply
        (hasDerivAt_const t d)
  have hg'_diff : Differentiable ℝ g' := fun s ↦ (hg'd s).differentiableAt
  have hg'_deriv_le (s : ℝ) : deriv g' s ≤ C := by
    rw [(hg'd s).deriv]
    exact rescaledDualHessian_diag_le hreg (path s) d
  have hg'_bound {t : ℝ} (ht : 0 ≤ t) : g' t - g' 0 ≤ C * t := by
    simpa only [sub_zero] using image_sub_le_mul_sub_of_deriv_le hg'_diff hg'_deriv_le ht
  let h (t : ℝ) : ℝ := g t - g 0 - t * g' 0 - (C / 2) * t ^ 2
  have hhd (t : ℝ) : HasDerivAt h (g' t - g' 0 - C * t) t := by
    have h1 : HasDerivAt (fun s ↦ g s - g 0) (g' t) t := (hgd t).sub_const (g 0)
    have h2 : HasDerivAt (fun s ↦ s * g' 0) (g' 0) t := by
      simpa using (hasDerivAt_id t).mul_const (g' 0)
    have h3 : HasDerivAt (fun s ↦ (C / 2) * s ^ 2) (C * t) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul (C / 2))
      convert hp using 1
      ring
    exact (h1.sub h2).sub h3
  have h_anti : AntitoneOn h (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hhd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hhd t).hasDerivWithinAt)
      fun t ht ↦ by linarith [hg'_bound (interior_subset ht).1]
  have h10 : h 1 ≤ h 0 := h_anti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0_eq : h 0 = 0 := by simp [h]
  have hg0_val : g' 0 = ∑ a : Fin A, (-∫ y, f y a ∂gibbsMarginal initState μ₁ μ₂ c f ε
      (fun b ↦ ε * zeta b)) * d a := by
    have hpath0 : path 0 = zeta := by simp [path]
    rw [show g' 0 = (rescaledDualGrad initState μ₁ μ₂ c f ε zeta) d from by simp [g', hpath0],
      rescaledDualGrad_apply hreg]
    have : IsProbabilityMeasure (gibbsMarginal initState μ₁ μ₂ c f ε (fun a ↦ ε * zeta a)) :=
      gibbsMarginal_isProbabilityMeasure hreg _
    obtain ⟨M_f, _, hMf⟩ := hreg.feat_bdd
    have hint : ∀ a : Fin A, Integrable (fun y ↦ d a * f y a)
        (gibbsMarginal initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b)) := fun a ↦
      (Integrable.of_bound ((measurable_pi_apply a).comp hreg.meas_feat).aestronglyMeasurable
        M_f (Filter.Eventually.of_forall fun y ↦ Real.norm_eq_abs _ ▸ hMf y a)).const_mul _
    rw [integral_finsetSum Finset.univ fun a _ ↦ hint a, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul]; ring
  have hg1_eq : g 1 = rescaledDual initState μ₁ μ₂ c f ε (fun a ↦ zeta a + d a) := by
    simp only [g, path, one_smul]; rfl
  have hg0_eq : g 0 = rescaledDual initState μ₁ μ₂ c f ε zeta := by
    simp [g, path]
  rw [h0_eq] at h10
  dsimp only [h] at h10
  rw [hg1_eq, hg0_eq, hg0_val] at h10
  have hC_half : (C / 2) * (1 : ℝ) ^ 2 = (L / 2) * ∑ a : Fin A, (d a) ^ 2 := by
    dsimp only [C]; ring
  linarith [h10, hC_half]

end DualSmoothness

end Papers.arxiv_2508_20059
