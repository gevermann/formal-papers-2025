module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.CriticalRadius
public import Papers.arxiv_2501_04212.QuiescentVariation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Critical Nutrient Threshold `σ^*`, Remark 2.8 Bound `σ̄_g`, and One-Layer Growth `F₁(R)`
Formalizes `ℱ(σ̄)` and `σ^* > σ̃` (`(2.14)`–`(2.16)` in Lemma 2.4), Remark 2.8 (`σ^* > σ̄_g`),
and `W(r, R)`, `F₁(R)` (`(2.18)`–`(2.19)`) from Wu, Xu, and Zhuang (`arXiv:2501.04212v1`, §2). -/

public section
open Filter Function intervalIntegral MeasureTheory Real Set Topology
open scoped ContDiff Interval
namespace Papers.arxiv_2501_04212
variable {f g : ℝ → ℝ} {σ₀ σQ σTilde σBar R r s : ℝ}

/-! ### 0. Internal Calculus Helpers -/
private lemma derivWithin_g_nonneg (hA2 : ConditionA2 g σ₀ σTilde) :
    0 ≤ derivWithin g (Ici σ₀) s := hA2.strictMonoOn_g.monotoneOn.derivWithin_nonneg
private lemma continuousOn_derivWithin_g (hA2 : ConditionA2 g σ₀ σTilde) :
    ContinuousOn (derivWithin g (Ici σ₀)) (Ici σ₀) :=
  hA2.contDiffOn_g.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl
private lemma hasDerivAt_g_of_gt (hA2 : ConditionA2 g σ₀ σTilde) (hs : σ₀ < s) :
    HasDerivAt g (derivWithin g (Ici σ₀) s) s := by
  have hmem : Ici σ₀ ∈ 𝓝 s := mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi, hs⟩
  exact ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt
    hmem).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hmem).symm
private lemma integral_derivWithin_g_mul_pos {u v : ℝ → ℝ} (hA2 : ConditionA2 g σ₀ σTilde)
    (hu_cont : ContinuousOn u (Icc 0 1)) (hv_cont : ContinuousOn v (Icc 0 1))
    (hu_ge : ∀ s ∈ Icc (0 : ℝ) 1, σ₀ ≤ u s) (hu01 : u 0 < u 1) (hv_nn : ∀ s ∈ Ioc (0 : ℝ) 1,
    0 ≤ v s) (hv_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < v s) :
    0 < ∫ s in (0 : ℝ)..1, derivWithin g (Ici σ₀) (u s) * v s * s ^ 2 := by
  have ha : σ₀ ≤ u 0 := hu_ge 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope g hu01 (hA2.contDiffOn_g.continuousOn.mono fun _
    hx ↦ ha.trans hx.1) fun _ hx ↦ (hasDerivAt_g_of_gt hA2 (ha.trans_lt
    hx.1)).differentiableAt.differentiableWithinAt
  have hc_pos : 0 < derivWithin g (Ici σ₀) c := (hasDerivAt_g_of_gt hA2 (ha.trans_lt hc.1)).deriv
  ▸ hsl ▸ div_pos (sub_pos.mpr (hA2.strictMonoOn_g ha (ha.trans hu01.le) hu01)) (sub_pos.mpr hu01)
  obtain ⟨s₀, hs₀, hus₀⟩ := intermediate_value_Icc zero_le_one hu_cont (Ioo_subset_Icc_self hc)
  have hs₀0 : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h ↦ by rw [← h] at hus₀; linarith [hc.1]
  have hs₀1 : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun h ↦ by rw [h] at hus₀; linarith [hc.2]
  exact intervalIntegral.integral_pos zero_lt_one ((((continuousOn_derivWithin_g hA2).comp hu_cont
    hu_ge).mul hv_cont).mul (continuousOn_id.pow 2)) (fun s hs ↦ mul_nonneg (mul_nonneg
    (derivWithin_g_nonneg hA2) (hv_nn s hs)) (sq_nonneg s)) ⟨s₀, hs₀, hus₀ ▸ mul_pos (mul_pos
    hc_pos (hv_pos s₀ ⟨hs₀0, hs₀1⟩)) (sq_pos_of_pos hs₀0)⟩
private lemma hasDerivAt_growth_unit_integral {V : Set ℝ} (hV : IsOpen V) (hA2 : ConditionA2 g σ₀
    σTilde) {U U' : ℝ → ℝ → ℝ} (hU : ContinuousOn (uncurry U) (V ×ˢ Icc 0 1)) (hU' : ContinuousOn
    (uncurry U') (V ×ˢ Icc 0 1)) (hgt : ∀ p ∈ V ×ˢ Icc (0 : ℝ) 1, σ₀ < U p.1 p.2) (hd : ∀ x ∈ V,
    ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun y ↦ U y s) (U' x s) x) : (∀ x ∈ V, HasDerivAt (fun y ↦
    ∫ s in (0 : ℝ)..1, g (U y s) * s ^ 2) (∫ s in (0 : ℝ)..1, derivWithin g (Ici σ₀) (U x s) *
    U' x s * s ^ 2) x) ∧ ContDiffOn ℝ 1 (fun y ↦ ∫ s in (0 : ℝ)..1, g (U y s) * s ^ 2) V := by
  let F : ℝ → ℝ → ℝ := fun x s ↦ g (U x s) * s ^ 2
  let F' : ℝ → ℝ → ℝ := fun x s ↦ derivWithin g (Ici σ₀) (U x s) * U' x s * s ^ 2
  have hF' : ContinuousOn (uncurry F') (V ×ˢ Icc 0 1) := (((continuousOn_derivWithin_g hA2).comp
    hU fun p hp ↦ (hgt p hp).le).mul hU').mul (continuousOn_snd.pow 2)
  have hsl (x : ℝ) (hx : x ∈ V) : ContinuousOn (F x) (Icc 0 1) :=
    ((hA2.contDiffOn_g.continuousOn.comp hU fun p hp ↦ (hgt p hp).le).mul
    (continuousOn_snd.pow 2)).comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hx, hs⟩
  have hderiv (x₀ : ℝ) (hx₀ : x₀ ∈ V) : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..1, F y s) (∫ s in (0 :
    ℝ)..1, F' x₀ s) x₀ := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hV x₀ hx₀; let K := Icc (x₀ - ε / 2) (x₀ + ε / 2)
    have hKV : K ⊆ V := fun _ hy ↦ hb <| Metric.mem_ball.mpr (abs_lt.mpr
      ⟨by linarith [hy.1, hε], by linarith [hy.2, hε]⟩)
    have hK : K ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn (s := K ×ˢ Icc (0 :
      ℝ) 1) ⟨(x₀, 0), ⟨by linarith, by linarith⟩, left_mem_Icc.mpr zero_le_one⟩ (hF'.mono
      (prod_mono_left hKV)).norm
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ ‖F'
      p₀.1 p₀.2‖) hK (mem_of_superset hK fun x hx ↦ (intervalIntegrable_iff.mp ((hsl x (hKV
      hx)).intervalIntegrable_of_Icc zero_le_one)).aestronglyMeasurable) ((hsl x₀
      hx₀).intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_iff.mp ((hF'.comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hx₀, hs⟩).intervalIntegrable_of_Icc
      zero_le_one)).aestronglyMeasurable (Eventually.of_forall fun t ht x hx ↦ hp₀ (a := (x, t))
      ⟨hx, Ioc_subset_Icc_self (uIoc_of_le (zero_le_one' ℝ) ▸ ht)⟩) intervalIntegrable_const
      (Eventually.of_forall fun t ht x hx ↦ let ht' := Ioc_subset_Icc_self (uIoc_of_le
        (zero_le_one' ℝ) ▸ ht); ((hasDerivAt_g_of_gt hA2 (hgt (x, t) ⟨hKV hx, ht'⟩)).comp x (hd x
        (hKV hx) t ht')).mul_const (t ^ 2))).2
  exact ⟨hderiv, (contDiffOn_succ_iff_deriv_of_isOpen hV (n := 0)).mpr ⟨fun x hx ↦ (hderiv x
    hx).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ((contDiffOn_zero.mpr
    (by rwa [uIcc_of_le zero_le_one] : ContinuousOn (uncurry F') (V ×ˢ [[(0 :
    ℝ), 1]]))).parametric_intervalIntegral hV).congr fun x hx ↦ (hderiv x hx).deriv⟩⟩
/-! ### 1. Critical-Radius Growth Functional `ℱ(σ̄)` and Critical Nutrient Threshold `σ^*` -/
/-- Rescaled critical proliferating profile `Y(s, σ̄) = U(s, 0, R_c(σ̄))` on `[0, 1]`. -/
noncomputable def criticalScaledProfile (f : ℝ → ℝ) (σ₀ σQ σBar s : ℝ) : ℝ :=
  shellSolZero f σ₀ σQ (s * criticalRadius f σ₀ σQ σBar)
theorem criticalScaledProfile_def (f : ℝ → ℝ) (σ₀ σQ σBar s : ℝ) : criticalScaledProfile f σ₀ σQ
    σBar s = shellSolZero f σ₀ σQ (s * criticalRadius f σ₀ σQ σBar) := by rfl
/-- Boundary growth functional `ℱ(σ̄) = ∫₀¹ g(Y(s, σ̄)) s² ds` at `R_c(σ̄)`. -/
noncomputable def criticalGrowthFunc (f g : ℝ → ℝ) (σ₀ σQ σBar : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, g (criticalScaledProfile f σ₀ σQ σBar s) * s ^ 2
theorem criticalGrowthFunc_def (f g : ℝ → ℝ) (σ₀ σQ σB : ℝ) : criticalGrowthFunc f g σ₀ σQ σB =
    ∫ s in (0 : ℝ)..1, g (criticalScaledProfile f σ₀ σQ σB s) * s ^ 2 := by rfl
@[simp] theorem criticalScaledProfile_zero (hf : IsConsumptionRate f σ₀) (σQ σBar : ℝ) :
    criticalScaledProfile f σ₀ σQ σBar 0 = σQ := by
  rw [criticalScaledProfile_def, zero_mul, shellSolZero_at_zero hf]
theorem criticalScaledProfile_one (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) (hQBar : σQ <
    σBar) : criticalScaledProfile f σ₀ σQ σBar 1 = σBar := by
  rw [criticalScaledProfile_def, one_mul, shellSolZero_criticalRadius hf h0Q hQBar]
private lemma continuousOn_criticalRadius_mul_pair (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ p.2 * criticalRadius f σ₀ σQ p.1) (Ioi σQ ×ˢ Icc 0 1) :=
  continuousOn_snd.mul ((continuousOn_criticalRadius hf h0Q).comp continuousOn_fst fun _ h ↦ h.1)
private lemma continuousOn_criticalScaled_pair (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) :
    ContinuousOn (uncurry (criticalScaledProfile f σ₀ σQ)) (Ioi σQ ×ˢ Icc 0 1) :=
  (((continuous_evenShellSolZero hf σQ).comp_continuousOn (continuousOn_criticalRadius_mul_pair hf
    h0Q)).congr fun _ hp ↦ (evenShellSolZero_eq_of_nonneg f σ₀ σQ (mul_nonneg hp.2.1
    (criticalRadius_pos hf h0Q hp.1).le)).symm)
private lemma continuousOn_criticalScaledProfile_Icc (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ)
    (hQBar : σQ < σBar) : ContinuousOn (criticalScaledProfile f σ₀ σQ σBar) (Icc 0 1) :=
  (continuousOn_criticalScaled_pair hf h0Q).comp (continuousOn_const.prodMk
    continuousOn_id) fun _ hs ↦ ⟨hQBar, hs⟩
private lemma continuousOn_g_criticalScaledProfile_mul_sq (hf : IsConsumptionRate f σ₀)
    (hA2 : ConditionA2 g σ₀ σTilde) (h0Q : σ₀ < σQ) (hQBar : σQ < σBar) :
    ContinuousOn (fun s ↦ g (criticalScaledProfile f σ₀ σQ σBar s) * s ^ 2) (Icc 0 1) :=
  (hA2.contDiffOn_g.continuousOn.comp (continuousOn_criticalScaledProfile_Icc hf h0Q hQBar) fun _
    hs ↦ h0Q.le.trans (shellSolZero_ge_sigmaHat hf h0Q.le (mul_nonneg hs.1 (criticalRadius_pos hf
    h0Q hQBar).le))).mul (continuousOn_id.pow 2)
theorem hasDerivAt_criticalRadius (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ)
    (hQBar : σQ < σBar) : HasDerivAt (criticalRadius f σ₀ σQ)
    (1 / deriv (shellSolZero f σ₀ σQ) (criticalRadius f σ₀ σQ σBar)) σBar := by
  have hRc : 0 < criticalRadius f σ₀ σQ σBar := criticalRadius_pos hf h0Q hQBar
  have hinv := HasDerivAt.of_local_left_inverse ((continuousOn_criticalRadius hf h0Q).continuousAt
    (Ioi_mem_nhds hQBar)) (hasDerivAt_of_contDiffOn_isOpen isOpen_Ioi (contDiffOn_shellSolZero_Ioi
    hf σQ) hRc) (deriv_shellSolZero_pos hf h0Q hRc).ne' (mem_of_superset (Ioi_mem_nhds hQBar) fun
    _ hy ↦ shellSolZero_criticalRadius hf h0Q hy); rwa [one_div]
theorem deriv_criticalRadius_pos (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ)
    (hQBar : σQ < σBar) : 0 < deriv (criticalRadius f σ₀ σQ) σBar :=
  (hasDerivAt_criticalRadius hf h0Q hQBar).deriv ▸
    one_div_pos.mpr (deriv_shellSolZero_pos hf h0Q (criticalRadius_pos hf h0Q hQBar))
theorem contDiffOn_criticalRadius (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) :
    ContDiffOn ℝ 1 (criticalRadius f σ₀ σQ) (Ioi σQ) := by
  refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi (n := 0)).mpr ⟨fun _ hs ↦
    (hasDerivAt_criticalRadius hf h0Q hs).differentiableAt.differentiableWithinAt, fun h ↦ by
    simp at h, contDiffOn_zero.mpr ?_⟩
  have hd := ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi (n := 1)).mp
    (contDiffOn_shellSolZero_Ioi hf σQ)).2.2.continuousOn
  exact (continuousOn_const.div (hd.comp (continuousOn_criticalRadius hf h0Q) fun _ hs ↦
    criticalRadius_pos hf h0Q hs) fun _ hs ↦ (deriv_shellSolZero_pos hf h0Q (criticalRadius_pos hf
    h0Q hs)).ne').congr fun _ hs ↦ (hasDerivAt_criticalRadius hf h0Q hs).deriv
theorem strictMonoOn_criticalScaledProfile (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ)
    (hs : 0 < s) : StrictMonoOn (fun σBar ↦ criticalScaledProfile f σ₀ σQ σBar s) (Ioi σQ) :=
  fun _ h₁ _ h₂ h12 ↦ strictMonoOn_shellSolZero hf h0Q (mul_nonneg hs.le (criticalRadius_pos hf
    h0Q h₁).le) (mul_nonneg hs.le (criticalRadius_pos hf h0Q h₂).le) (mul_lt_mul_of_pos_left
    (strictMonoOn_criticalRadius hf h0Q h₁ h₂ h12) hs)
private lemma deriv_evenShellSolZero_eq_of_nonneg (hf : IsConsumptionRate f σ₀) (σQ : ℝ)
    (hr : 0 ≤ r) : deriv (evenShellSolZero f σ₀ σQ) r = deriv (shellSolZero f σ₀ σQ) r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [(hasDerivAt_evenShellSolZero hf σQ 0).deriv, zeroVolterraRHS_def, zero_mul,
      deriv_shellSolZero_zero hf σQ]
  · exact Filter.EventuallyEq.deriv_eq (mem_of_superset (Ioi_mem_nhds hr_pos) fun _ hx ↦
      evenShellSolZero_eq_of_nonneg f σ₀ σQ hx.le)
theorem hasDerivAt_criticalScaledProfile (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ)
    (hQBar : σQ < σBar) (hs : 0 ≤ s) : HasDerivAt (fun τ ↦ criticalScaledProfile f σ₀ σQ τ s)
    (deriv (shellSolZero f σ₀ σQ) (s * criticalRadius f σ₀ σQ σBar) *
    (s * deriv (criticalRadius f σ₀ σQ) σBar)) σBar := by
  have hRc : 0 < criticalRadius f σ₀ σQ σBar := criticalRadius_pos hf h0Q hQBar
  have hd_in := (hasDerivAt_criticalRadius hf h0Q hQBar).const_mul s
  rw [← (hasDerivAt_criticalRadius hf h0Q hQBar).deriv] at hd_in
  have hd_out := ((contDiff_evenShellSolZero hf σQ).differentiable two_ne_zero (s * criticalRadius
    f σ₀ σQ σBar)).hasDerivAt
  rw [deriv_evenShellSolZero_eq_of_nonneg hf σQ (mul_nonneg hs hRc.le)] at hd_out
  exact (hd_out.comp σBar hd_in).congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds hQBar)
    fun _ hτ ↦ by dsimp [Function.comp_def]; rw [criticalScaledProfile_def,
      evenShellSolZero_eq_of_nonneg f σ₀ σQ (mul_nonneg hs (criticalRadius_pos hf h0Q hτ).le)])
theorem deriv_criticalScaledProfile_pos (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ)
    (hQBar : σQ < σBar) (hs : 0 < s) :
    0 < deriv (fun τ ↦ criticalScaledProfile f σ₀ σQ τ s) σBar :=
  (hasDerivAt_criticalScaledProfile hf h0Q hQBar hs.le).deriv ▸ mul_pos (deriv_shellSolZero_pos hf
    h0Q (mul_pos hs (criticalRadius_pos hf h0Q hQBar))) (mul_pos hs (deriv_criticalRadius_pos hf
    h0Q hQBar))
private lemma continuousOn_deriv_criticalScaledProfile_pair (hf : IsConsumptionRate f σ₀)
    (h0Q : σ₀ < σQ) : ContinuousOn (uncurry fun σBar s ↦ deriv (fun τ ↦ criticalScaledProfile f σ₀
    σQ τ s) σBar) (Ioi σQ ×ˢ Icc 0 1) := ((((contDiff_evenShellSolZero hf σQ).continuous_deriv
  (by decide)).comp_continuousOn (continuousOn_criticalRadius_mul_pair hf h0Q)).mul
  (continuousOn_snd.mul (((contDiffOn_criticalRadius hf h0Q).continuousOn_deriv_of_isOpen
  isOpen_Ioi le_rfl).comp continuousOn_fst fun _ hp ↦ hp.1))).congr fun _ hp ↦ by
    dsimp only [uncurry, Function.comp_def, Pi.mul_apply]
    rw [(hasDerivAt_criticalScaledProfile hf h0Q hp.1 hp.2.1).deriv, ←
      deriv_evenShellSolZero_eq_of_nonneg hf σQ (mul_nonneg hp.2.1 (criticalRadius_pos hf h0Q
      hp.1).le)]
private lemma criticalGrowthFunc_deriv_aux (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (h0Q : σ₀ < σQ) : (∀ b ∈ Ioi σQ, HasDerivAt (criticalGrowthFunc f g σ₀ σQ) (∫ s in
    (0 : ℝ)..1, derivWithin g (Ici σ₀) (criticalScaledProfile f σ₀ σQ b s) * deriv (fun τ ↦
    criticalScaledProfile f σ₀ σQ τ s) b * s ^ 2) b) ∧ ContDiffOn ℝ 1 (criticalGrowthFunc f g
    σ₀ σQ) (Ioi σQ) := hasDerivAt_growth_unit_integral isOpen_Ioi hA2
  (continuousOn_criticalScaled_pair hf h0Q) (continuousOn_deriv_criticalScaledProfile_pair
  hf h0Q) (fun _ hp ↦ h0Q.trans_le (shellSolZero_ge_sigmaHat hf h0Q.le (mul_nonneg hp.2.1
  (criticalRadius_pos hf h0Q hp.1).le))) fun _ hBar _ hs ↦ (hasDerivAt_criticalScaledProfile hf
  h0Q hBar hs.1).congr_deriv (hasDerivAt_criticalScaledProfile hf h0Q hBar hs.1).deriv.symm
theorem contDiffOn_criticalGrowthFunc (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (h0Q : σ₀ < σQ) : ContDiffOn ℝ 1 (criticalGrowthFunc f g σ₀ σQ) (Ioi σQ) :=
  (criticalGrowthFunc_deriv_aux hf hA2 h0Q).2
theorem continuousOn_criticalGrowthFunc (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (h0Q : σ₀ < σQ) : ContinuousOn (criticalGrowthFunc f g σ₀ σQ) (Ioi σQ) :=
  (contDiffOn_criticalGrowthFunc hf hA2 h0Q).continuousOn
/-- Positivity `ℱ'(σ̄) > 0` for all `σ̄ > σ_Q`. -/
theorem deriv_criticalGrowthFunc_pos (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (h0Q : σ₀ < σQ) (hQBar : σQ < σBar) : 0 < deriv (criticalGrowthFunc f g σ₀ σQ) σBar :=
  ((criticalGrowthFunc_deriv_aux hf hA2 h0Q).1 σBar hQBar).deriv ▸
    integral_derivWithin_g_mul_pos hA2 (continuousOn_criticalScaledProfile_Icc hf h0Q hQBar)
      ((continuousOn_deriv_criticalScaledProfile_pair hf h0Q).comp (continuousOn_const.prodMk
      continuousOn_id) fun _ hs ↦ ⟨hQBar, hs⟩) (fun _ hs ↦ h0Q.le.trans (shellSolZero_ge_sigmaHat
      hf h0Q.le (mul_nonneg hs.1 (criticalRadius_pos hf h0Q hQBar).le)))
      (by rwa [criticalScaledProfile_zero hf, criticalScaledProfile_one hf h0Q hQBar])
      (fun _ hs ↦ (deriv_criticalScaledProfile_pos hf h0Q hQBar hs.1).le)
      fun _ hs ↦ deriv_criticalScaledProfile_pos hf h0Q hQBar hs.1
theorem strictMonoOn_criticalGrowthFunc (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (h0Q : σ₀ < σQ) : StrictMonoOn (criticalGrowthFunc f g σ₀ σQ) (Ioi σQ) :=
  strictMonoOn_of_deriv_pos (convex_Ioi σQ) (continuousOn_criticalGrowthFunc hf hA2 h0Q) fun _
  hBar ↦ deriv_criticalGrowthFunc_pos hf hA2 h0Q (by rwa [interior_Ioi] at hBar)
theorem criticalGrowthFunc_at_tilde_neg (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (h0Q : σ₀ < σQ) (hQT : σQ < σTilde) : criticalGrowthFunc f g σ₀ σQ σTilde < 0 := by
  have hRc : 0 < criticalRadius f σ₀ σQ σTilde := criticalRadius_pos hf h0Q hQT
  have hhalf : (0 : ℝ) ≤ 1 / 2 * criticalRadius f σ₀ σQ σTilde := by positivity
  rw [criticalGrowthFunc_def]
  nth_rw 2 [← intervalIntegral.integral_zero (μ := volume) (a := (0 : ℝ)) (b := 1)]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_g_criticalScaledProfile_mul_sq hf hA2 h0Q hQT) continuousOn_const
    (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg (hA2.g_at_tilde ▸ hA2.strictMonoOn_g.monotoneOn
      (h0Q.le.trans (shellSolZero_ge_sigmaHat hf h0Q.le (mul_nonneg hs.1.le hRc.le)))
      hA2.sigmaTilde_mem (((strictMonoOn_shellSolZero hf h0Q).monotoneOn (mul_nonneg hs.1.le
      hRc.le) hRc.le (mul_le_of_le_one_left hRc.le hs.2)).trans_eq (shellSolZero_criticalRadius hf
      h0Q hQT))) (sq_nonneg s))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_neg_of_neg_of_pos (hA2.g_neg_of_lt (h0Q.le.trans
      (shellSolZero_ge_sigmaHat hf h0Q.le hhalf)) ((strictMonoOn_shellSolZero hf h0Q hhalf hRc.le
      (by linarith)).trans_eq (shellSolZero_criticalRadius hf h0Q hQT))) (by positivity)⟩
theorem eventually_criticalGrowthFunc_ge (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (h0Q : σ₀ < σQ) : ∃ c > 0, ∀ᶠ b in atTop, c ≤ criticalGrowthFunc f g σ₀ σQ b := by
  set σ₁ := max σTilde σQ + 1; set M := g σ₁ + |g σQ| + 1; set δ := min 1 (g σ₁ / (6 * M))
  have hσ₁ : σTilde < σ₁ := by dsimp [σ₁]; linarith [le_max_left σTilde σQ]
  have hg₁ : 0 < g σ₁ := hA2.g_pos_of_gt hσ₁; have hM : 0 < M := add_pos_of_nonneg_of_pos
    (add_nonneg hg₁.le (abs_nonneg _)) one_pos; have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨R₀, hR₀⟩ := (tendsto_atTop.mp (tendsto_shellSolZero_atTop hf h0Q)
    σ₁).exists_forall_of_atTop
  have hMδ2 : M * δ ^ 2 ≤ g σ₁ / 6 := by nlinarith [hδ, hM, min_le_left 1 (g σ₁ / (6 * M)),
    (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * M)).mp (min_le_right 1 (g σ₁ / (6 * M)))]
  refine ⟨g σ₁ / 6, by positivity, ?_⟩
  filter_upwards [(tendsto_criticalRadius_atTop hf h0Q).eventually (eventually_ge_atTop (max R₀ 0
    / δ)), eventually_gt_atTop σQ] with σBar hRc_ge hQBar
  have hRc : 0 < criticalRadius f σ₀ σQ σBar := criticalRadius_pos hf h0Q hQBar
  have hq := ((continuous_pow 2).intervalIntegrable (μ := volume) 0 1).const_mul (g σ₁)
  have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hq.sub (intervalIntegrable_const (c := M * δ ^ 2)))
    ((continuousOn_g_criticalScaledProfile_mul_sq hf hA2 h0Q hQBar).intervalIntegrable_of_Icc
      zero_le_one) fun s hs ↦ by
      rw [criticalScaledProfile_def]; rcases le_or_gt s δ with hsδ | hδs
      · have hs2 : s ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [hs.1, hδ]) hsδ
        have hgeQ := shellSolZero_ge_sigmaHat hf h0Q.le (mul_nonneg hs.1 hRc.le)
        dsimp [M]; linarith [mul_le_mul_of_nonneg_right ((neg_abs_le (g σQ)).trans
          (hA2.strictMonoOn_g.monotoneOn h0Q.le (h0Q.le.trans hgeQ) hgeQ)) (sq_nonneg s),
          mul_nonpos_of_nonneg_of_nonpos hg₁.le (sub_nonpos.mpr hs2), mul_le_mul_of_nonpos_left
          hs2 (neg_nonpos.mpr (abs_nonneg (g σQ))), sq_nonneg δ]
      · have hv_ge := hR₀ _ ((le_max_left R₀ 0).trans (((div_le_iff₀' hδ).mp hRc_ge).trans
          (mul_le_mul_of_nonneg_right hδs.le hRc.le)))
        linarith [mul_le_mul_of_nonneg_right (hA2.strictMonoOn_g.monotoneOn
          (hA2.sigmaTilde_mem.trans hσ₁.le) ((hA2.sigmaTilde_mem.trans hσ₁.le).trans hv_ge) hv_ge)
          (sq_nonneg s), mul_nonneg hM.le (sq_nonneg δ)]
  rw [intervalIntegral.integral_sub hq intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const,
    smul_eq_mul] at hm; rw [criticalGrowthFunc_def]; linarith
theorem exists_criticalGrowthFunc_pos (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (h0Q : σ₀ < σQ) : ∃ M > σTilde, 0 < criticalGrowthFunc f g σ₀ σQ M := by
  obtain ⟨c, hc, hev⟩ := eventually_criticalGrowthFunc_ge hf hA2 h0Q
  obtain ⟨M₀, hM₀⟩ := hev.exists_forall_of_atTop; exact ⟨max M₀ (σTilde + 1),
    by linarith [le_max_right M₀ (σTilde + 1)], hc.trans_le (hM₀ _ (le_max_left _ _))⟩
/-- Critical external nutrient concentration `σ^*`. -/
noncomputable def criticalNutrient (f g : ℝ → ℝ) (σ₀ σQ : ℝ) : ℝ :=
  sInf {s ∈ Ici σQ | 0 ≤ criticalGrowthFunc f g σ₀ σQ s}
theorem criticalNutrient_def (f g : ℝ → ℝ) (σ₀ σQ : ℝ) :
    criticalNutrient f g σ₀ σQ = sInf {s ∈ Ici σQ | 0 ≤ criticalGrowthFunc f g σ₀ σQ s} := by rfl
private lemma sInf_root_aux {F : ℝ → ℝ} {A : Set ℝ} {M : ℝ} (hTM : σTilde < M)
    (hcont : ContinuousOn F (Icc σTilde M)) (hneg : F σTilde < 0) (hpos : 0 < F M)
    (hmono : StrictMonoOn F (Ici σTilde)) (hbdd : ∀ s ∈ A, σQ ≤ s)
    (hmem : ∀ s > σTilde, 0 ≤ F s → s ∈ A) (hgt : ∀ s ∈ A, σTilde < s ∧ 0 ≤ F s) :
    σTilde < sInf A ∧ F (sInf A) = 0 := by
  obtain ⟨s₀, hs₀, hFs₀⟩ := intermediate_value_Icc hTM.le hcont ⟨hneg.le, hpos.le⟩
  have hs₀_gt : σTilde < s₀ := lt_of_le_of_ne hs₀.1 fun h ↦ by rw [← h] at hFs₀; linarith
  have hs₀A : s₀ ∈ A := hmem s₀ hs₀_gt hFs₀.ge
  suffices sInf A = s₀ by rw [this]; exact ⟨hs₀_gt, hFs₀⟩
  exact le_antisymm (csInf_le ⟨σQ, hbdd⟩ hs₀A) (le_csInf ⟨s₀, hs₀A⟩ fun s hs ↦ not_lt.mp fun hlt ↦
    by linarith [hmono (hgt s hs).1.le hs₀_gt.le hlt, (hgt s hs).2])
private lemma criticalGrowthFunc_at_sigmaQ (hf : IsConsumptionRate f σ₀) : criticalGrowthFunc f g
    σ₀ σQ σQ = g σQ / 3 := by
  have hRc0 : criticalRadius f σ₀ σQ σQ = 0 := by
    rw [criticalRadius_def]; refine le_antisymm (csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨le_rfl, ?_⟩)
      (le_csInf ⟨0, le_rfl, ?_⟩ fun _ hx ↦ hx.1) <;> simp [shellSolZero_at_zero hf]
  simp_rw [criticalGrowthFunc_def, criticalScaledProfile_def, hRc0, mul_zero,
    shellSolZero_at_zero hf, intervalIntegral.integral_const_mul, integral_pow]; ring
private lemma criticalNutrient_spec (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (h0Q : σ₀ < σQ) (hQT : σQ < σTilde) : σTilde < criticalNutrient f g σ₀ σQ ∧ criticalGrowthFunc
    f g σ₀ σQ (criticalNutrient f g σ₀ σQ) = 0 := by
  obtain ⟨M, hTM, hFM⟩ := exists_criticalGrowthFunc_pos hf hA2 h0Q
  have hneg := criticalGrowthFunc_at_tilde_neg hf hA2 h0Q hQT
  have hm := strictMonoOn_criticalGrowthFunc hf hA2 h0Q
  exact sInf_root_aux hTM ((continuousOn_criticalGrowthFunc hf hA2 h0Q).mono fun _ hx ↦
    hQT.trans_le hx.1) hneg hFM (hm.mono fun _ hx ↦ hQT.trans_le hx) (fun _ hx ↦ hx.1)
    (fun _ hs hF ↦ ⟨(hQT.trans hs).le, hF⟩) fun s hs ↦ ⟨not_le.mp fun hle ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · linarith [criticalGrowthFunc_at_sigmaQ (g := g) hf (σQ := σQ), hA2.g_neg_of_lt h0Q.le hQT,
          hs.2]
      · linarith [hm.monotoneOn hgt hQT hle, hs.2], hs.2⟩
theorem sigmaTilde_lt_criticalNutrient (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (h0Q : σ₀ < σQ) (hQT : σQ < σTilde) : σTilde < criticalNutrient f g σ₀ σQ :=
  (criticalNutrient_spec hf hA2 h0Q hQT).1
theorem criticalGrowthFunc_criticalNutrient (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (h0Q : σ₀ < σQ) (hQT : σQ < σTilde) : criticalGrowthFunc f g σ₀ σQ (criticalNutrient f
    g σ₀ σQ) = 0 := (criticalNutrient_spec hf hA2 h0Q hQT).2
theorem eq_criticalNutrient_of_eq_zero (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (h0Q : σ₀ < σQ) (hQT : σQ < σTilde) (hQBar : σQ < σBar) (h0 : criticalGrowthFunc f g
    σ₀ σQ σBar = 0) : σBar = criticalNutrient f g σ₀ σQ := (strictMonoOn_criticalGrowthFunc hf hA2
  h0Q).injOn hQBar (hQT.trans (sigmaTilde_lt_criticalNutrient hf hA2 h0Q hQT)) (h0.trans
  (criticalGrowthFunc_criticalNutrient hf hA2 h0Q hQT).symm)
theorem criticalGrowthFunc_pos_iff (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (h0Q : σ₀ < σQ) (hQT : σQ < σTilde) (hQBar : σQ < σBar) :
    0 < criticalGrowthFunc f g σ₀ σQ σBar ↔ criticalNutrient f g σ₀ σQ < σBar :=
  criticalGrowthFunc_criticalNutrient hf hA2 h0Q hQT ▸ (strictMonoOn_criticalGrowthFunc hf hA2
    h0Q).lt_iff_lt (hQT.trans (sigmaTilde_lt_criticalNutrient hf hA2 h0Q hQT)) hQBar
theorem criticalGrowthFunc_neg_iff (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (h0Q : σ₀ < σQ) (hQT : σQ < σTilde) (hQBar : σQ < σBar) :
    criticalGrowthFunc f g σ₀ σQ σBar < 0 ↔ σBar < criticalNutrient f g σ₀ σQ :=
  criticalGrowthFunc_criticalNutrient hf hA2 h0Q hQT ▸ (strictMonoOn_criticalGrowthFunc hf hA2
    h0Q).lt_iff_lt hQBar (hQT.trans (sigmaTilde_lt_criticalNutrient hf hA2 h0Q hQT))
/-! ### 2. Remark 2.8: Improved Convexity Lower Bound `σ^* > σ̄_g` -/
/-- Auxiliary integral `G(σ̄) = ∫_{σ_Q}^{σ̄} g(t) (t - σ_Q)² dt` from Remark 2.8. -/
noncomputable def convexGrowthIntegral (g : ℝ → ℝ) (σQ σBar : ℝ) : ℝ :=
  ∫ t in σQ..σBar, g t * (t - σQ) ^ 2
theorem convexGrowthIntegral_def (g : ℝ → ℝ) (σQ σBar : ℝ) :
    convexGrowthIntegral g σQ σBar = ∫ t in σQ..σBar, g t * (t - σQ) ^ 2 := by rfl
/-- Improved lower-bound root `σ̄_g > σ_Q` of `G(σ̄) = 0` from Remark 2.8. -/
noncomputable def convexLowerBound (g : ℝ → ℝ) (σQ : ℝ) : ℝ :=
  sInf {s ∈ Ioi σQ | 0 ≤ convexGrowthIntegral g σQ s}
theorem convexLowerBound_def (g : ℝ → ℝ) (σQ : ℝ) :
    convexLowerBound g σQ = sInf {s ∈ Ioi σQ | 0 ≤ convexGrowthIntegral g σQ s} := by rfl
private lemma hasDerivAt_integral_Icc {k : ℝ → ℝ} {a b x₀ : ℝ} (hk : ContinuousOn k (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (has : a < s) (hsb : s < b) : HasDerivAt (fun x ↦ ∫ t in x₀..x, k t)
    (k s) s := by
  have hmem : Icc a b ∈ 𝓝 s := Icc_mem_nhds has hsb
  obtain ⟨S, hS, hms⟩ := hk.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
  rw [nhdsWithin_eq_nhds.mpr hmem] at hS
  exact intervalIntegral.integral_hasDerivAt_right (hk.mono (uIcc_subset_Icc hx₀ ⟨has.le,
    hsb.le⟩)).intervalIntegrable ⟨S, hS, hms⟩ (hk.continuousAt hmem)
private lemma hasDerivAt_convexGrowthIntegral (hA2 : ConditionA2 g σ₀ σTilde) (h0Q : σ₀ < σQ)
    (hs : σ₀ < s) : HasDerivAt (convexGrowthIntegral g σQ) (g s * (s - σQ) ^ 2) s := by
  have hm := lt_min h0Q hs; exact hasDerivAt_integral_Icc (a := (σ₀ + min σQ s) / 2)
    (b := max σQ s + 1) ((hA2.contDiffOn_g.continuousOn.mono fun _ ht ↦
      show σ₀ ≤ _ by linarith [ht.1]).mul ((continuousOn_id.sub continuousOn_const).pow 2))
    ⟨by linarith [min_le_left σQ s], by linarith [le_max_left σQ s]⟩
    (by linarith [min_le_right σQ s]) (by linarith [le_max_right σQ s])
private lemma convexGrowthIntegral_neg_on_Ioc (hA2 : ConditionA2 g σ₀ σTilde) (h0Q : σ₀ < σQ)
    (hQT : σQ < σTilde) (hs : s ∈ Ioc σQ σTilde) : convexGrowthIntegral g σQ s < 0 := by
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc σQ σTilde) (fun _ hx ↦
    (hasDerivAt_convexGrowthIntegral hA2 h0Q (h0Q.trans_le hx.1)).continuousAt.continuousWithinAt)
    fun x hx ↦ by
    rw [interior_Icc] at hx; rw [(hasDerivAt_convexGrowthIntegral hA2 h0Q (h0Q.trans hx.1)).deriv]
    exact mul_neg_of_neg_of_pos (hA2.g_neg_of_lt (h0Q.trans hx.1).le hx.2)
      (sq_pos_of_pos (sub_pos.mpr hx.1))
  simpa [convexGrowthIntegral_def] using hanti (left_mem_Icc.mpr hQT.le) ⟨hs.1.le, hs.2⟩ hs.1
private lemma strictMonoOn_convexGrowthIntegral_Ici (hA2 : ConditionA2 g σ₀ σTilde)
    (h0Q : σ₀ < σQ) (hQT : σQ < σTilde) : StrictMonoOn (convexGrowthIntegral g σQ) (Ici σTilde) :=
  strictMonoOn_of_deriv_pos (convex_Ici σTilde) (fun _ hx ↦ (hasDerivAt_convexGrowthIntegral hA2
    h0Q ((h0Q.trans hQT).trans_le hx)).continuousAt.continuousWithinAt) fun x hx ↦ by
    rw [interior_Ici] at hx; rw [(hasDerivAt_convexGrowthIntegral hA2 h0Q ((h0Q.trans hQT).trans
      hx)).deriv]; exact mul_pos (hA2.g_pos_of_gt hx) (sq_pos_of_pos (sub_pos.mpr (hQT.trans hx)))
private lemma convexLowerBound_spec (hA2 : ConditionA2 g σ₀ σTilde) (h0Q : σ₀ < σQ) (hQT : σQ <
    σTilde) : σTilde < convexLowerBound g σQ ∧ convexGrowthIntegral g σQ (convexLowerBound g σQ) =
    0 := by
  set s₁ := σTilde + 1; have hs₁ : σTilde < s₁ := by dsimp [s₁]; linarith
  set c := g s₁ * (s₁ - σQ) ^ 2
  have hc : 0 < c := mul_pos (hA2.g_pos_of_gt hs₁) (sq_pos_of_pos (sub_pos.mpr (hQT.trans hs₁)))
  set M := s₁ + (|convexGrowthIntegral g σQ s₁| + 1) / c; have hs₁M : s₁ < M := by
    dsimp [M]; linarith [div_pos (by positivity : 0 < |convexGrowthIntegral g σQ s₁| + 1) hc]
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (convexGrowthIntegral g σQ) (fun t ↦ g t * (t
    - σQ) ^ 2) hs₁M (fun _ ht ↦ (hasDerivAt_convexGrowthIntegral hA2 h0Q ((h0Q.trans (hQT.trans
    hs₁)).trans_le ht.1)).continuousAt.continuousWithinAt) fun _ ht ↦
    hasDerivAt_convexGrowthIntegral hA2 h0Q ((h0Q.trans (hQT.trans hs₁)).trans ht.1)
  have hg_le := hA2.strictMonoOn_g.monotoneOn (hA2.sigmaTilde_mem.trans hs₁.le)
    ((hA2.sigmaTilde_mem.trans hs₁.le).trans hξ.1.le) hξ.1.le
  have hξ_ge : c ≤ g ξ * (ξ - σQ) ^ 2 := mul_le_mul hg_le (sq_le_sq' (by linarith [hQT.trans hs₁,
    hξ.1]) (sub_le_sub_right hξ.1.le σQ)) (sq_nonneg _) ((hA2.g_pos_of_gt hs₁).le.trans hg_le)
  rw [eq_div_iff (sub_pos.mpr hs₁M).ne'] at hsl
  have hGM : 0 < convexGrowthIntegral g σQ M := by
    have hprod : c * (M - s₁) = |convexGrowthIntegral g σQ s₁| + 1 := by
      dsimp [M]; field_simp [hc.ne']; ring
    linarith [mul_le_mul_of_nonneg_right hξ_ge (sub_nonneg.mpr hs₁M.le), hsl, hprod,
      neg_abs_le (convexGrowthIntegral g σQ s₁)]
  exact sInf_root_aux (hs₁.trans hs₁M) (fun _ hx ↦ (hasDerivAt_convexGrowthIntegral hA2 h0Q
    ((h0Q.trans hQT).trans_le hx.1)).continuousAt.continuousWithinAt)
    (convexGrowthIntegral_neg_on_Ioc hA2 h0Q hQT ⟨hQT, le_rfl⟩) hGM
    (strictMonoOn_convexGrowthIntegral_Ici hA2 h0Q hQT) (fun _ hx ↦ hx.1.le)
    (fun _ hs hG ↦ ⟨hQT.trans hs, hG⟩) fun s hs ↦ ⟨not_le.mp fun hle ↦ by
      linarith [convexGrowthIntegral_neg_on_Ioc hA2 h0Q hQT ⟨hs.1, hle⟩, hs.2], hs.2⟩
theorem sigmaTilde_lt_convexLowerBound (hA2 : ConditionA2 g σ₀ σTilde) (h0Q : σ₀ < σQ) (hQT : σQ <
    σTilde) : σTilde < convexLowerBound g σQ := (convexLowerBound_spec hA2 h0Q hQT).1
theorem convexGrowthIntegral_convexLowerBound (hA2 : ConditionA2 g σ₀ σTilde) (h0Q : σ₀ < σQ)
    (hQT : σQ < σTilde) : convexGrowthIntegral g σQ (convexLowerBound g σQ) = 0 :=
  (convexLowerBound_spec hA2 h0Q hQT).2
theorem eq_convexLowerBound_of_eq_zero (hA2 : ConditionA2 g σ₀ σTilde) (h0Q : σ₀ < σQ) (hQT : σQ <
    σTilde) (hQBar : σQ < σBar) (hzero : convexGrowthIntegral g σQ σBar = 0) :
    σBar = convexLowerBound g σQ := (le_or_gt σBar σTilde).elim (fun hle ↦ absurd hzero
  (convexGrowthIntegral_neg_on_Ioc hA2 h0Q hQT ⟨hQBar, hle⟩).ne) fun hgt ↦
  (strictMonoOn_convexGrowthIntegral_Ici hA2 h0Q hQT).injOn hgt.le (sigmaTilde_lt_convexLowerBound
  hA2 h0Q hQT).le (hzero.trans (convexGrowthIntegral_convexLowerBound hA2 h0Q hQT).symm)
/-- Remark 2.8: improved convexity lower bound `σ̄_g < σ^*`. -/
theorem convexLowerBound_lt_criticalNutrient (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (h0Q : σ₀ < σQ) (hQT : σQ < σTilde) :
    convexLowerBound g σQ < criticalNutrient f g σ₀ σQ := by
  set σg := convexLowerBound g σQ; have hQg : σQ < σg := hQT.trans (sigmaTilde_lt_convexLowerBound
    hA2 h0Q hQT); have hRc : 0 < criticalRadius f σ₀ σQ σg := criticalRadius_pos hf h0Q hQg
  rw [← criticalGrowthFunc_neg_iff hf hA2 h0Q hQT hQg]
  set d := σg - σQ; have hd : 0 < d := sub_pos.mpr hQg; set ψ : ℝ → ℝ := fun s ↦ d * s + σQ
  have hY0 {s : ℝ} (hs : 0 ≤ s) : σ₀ ≤ criticalScaledProfile f σ₀ σQ σg s :=
    h0Q.le.trans (shellSolZero_ge_sigmaHat hf h0Q.le (mul_nonneg hs hRc.le))
  have hψ0 {s : ℝ} (hs : 0 ≤ s) : σ₀ ≤ ψ s := h0Q.le.trans (by dsimp [ψ, d]; nlinarith)
  have hY_lt (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : criticalScaledProfile f σ₀ σQ σg s < ψ s := by
    have hconv := (strictConvexOn_shellSolZero hf h0Q).2 self_mem_Ici hRc.le hRc.ne (sub_pos.mpr
      hs.2) hs.1 (sub_add_cancel 1 s)
    simp only [smul_eq_mul, mul_zero, zero_add, shellSolZero_at_zero hf,
      shellSolZero_criticalRadius hf h0Q hQg] at hconv
    rw [criticalScaledProfile_def]; exact hconv.trans_eq (by dsimp [ψ, d]; ring)
  have hlt_int : criticalGrowthFunc f g σ₀ σQ σg < ∫ s in (0 : ℝ)..1, g (ψ s) * s ^ 2 :=
    criticalGrowthFunc_def f g σ₀ σQ σg ▸
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        (continuousOn_g_criticalScaledProfile_mul_sq hf hA2 h0Q hQg)
        ((hA2.contDiffOn_g.continuousOn.comp (by fun_prop : ContinuousOn ψ (Icc 0 1)) fun _ hs ↦
          hψ0 hs.1).mul (continuousOn_id.pow 2))
        (fun s hs ↦ mul_le_mul_of_nonneg_right (hA2.strictMonoOn_g.monotoneOn (hY0 hs.1.le)
          (hψ0 hs.1.le) (eq_or_lt_of_le hs.2 |>.elim (fun h ↦ by
            rw [h, criticalScaledProfile_one hf h0Q hQg]; dsimp [ψ, d]; linarith) fun h ↦
            (hY_lt s ⟨hs.1, h⟩).le)) (sq_nonneg s))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_lt_mul_of_pos_right (hA2.strictMonoOn_g
          (hY0 (by norm_num)) (hψ0 (by norm_num)) (hY_lt (1 / 2) ⟨by norm_num, by norm_num⟩))
          (by positivity)⟩
  have hcomp := intervalIntegral.mul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (c := d)
    (d := σQ) (f := fun t ↦ g t * (t - σQ) ^ 2)
  simp only [mul_zero, zero_add, mul_one, add_sub_cancel_right, mul_pow, mul_left_comm _ (d ^ 2),
    intervalIntegral.integral_const_mul, ← convexGrowthIntegral_def] at hcomp
  rw [sub_add_cancel σg σQ, convexGrowthIntegral_convexLowerBound hA2 h0Q hQT] at hcomp
  have hcube : d ^ 3 * ∫ s in (0 : ℝ)..1, g (ψ s) * s ^ 2 = 0 := by linear_combination hcomp
  linarith [(mul_eq_zero.mp hcube).resolve_left (pow_ne_zero 3 hd.ne')]
/-! ### 3. One-Layer Proliferating Profile `W(r, R)` and Growth Functional `F₁(R)` -/
theorem IsConsumptionRate.conditionA1_self (hf : IsConsumptionRate f σ₀) :
    ConditionA1 f f σ₀ σBar := ⟨hf.contDiffOn, hf.contDiffOn, hf.strictMonoOn, hf.strictMonoOn,
  hf.bdd_deriv, hf.bdd_deriv, hf.at_zero_level, hf.at_zero_level, le_rfl⟩
/-- Purely proliferating one-layer radial nutrient profile `W(r, R)` on `[0, R]`. -/
noncomputable def oneLayerProfile (f : ℝ → ℝ) (σ₀ σBar R r : ℝ) : ℝ :=
  quiescentProfile f σ₀ σBar R r
theorem oneLayerProfile_def (f : ℝ → ℝ) (σ₀ σBar R r : ℝ) :
    oneLayerProfile f σ₀ σBar R r = quiescentProfile f σ₀ σBar R r := by rfl
private lemma oneLayerProfile_eq_quiescentProfile (f : ℝ → ℝ) (σ₀ σBar : ℝ) :
    oneLayerProfile f σ₀ σBar = quiescentProfile f σ₀ σBar := rfl
/-- One-layer tumor growth functional `F₁(R) = (1 / R³) ∫₀^R g(W(r, R)) r² dr`. -/
noncomputable def oneLayerGrowthFunc (f g : ℝ → ℝ) (σ₀ σBar R : ℝ) : ℝ :=
  (1 / R ^ 3) * ∫ r in (0 : ℝ)..R, g (oneLayerProfile f σ₀ σBar R r) * r ^ 2
theorem oneLayerGrowthFunc_def (f g : ℝ → ℝ) (σ₀ σBar R : ℝ) : oneLayerGrowthFunc f g σ₀ σBar R =
    (1 / R ^ 3) * ∫ r in (0 : ℝ)..R, g (oneLayerProfile f σ₀ σBar R r) * r ^ 2 := by rfl
theorem oneLayerProfile_isQuiescentBVP (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar)
    (hR : 0 < R) : IsQuiescentBVP f σ₀ σBar R (oneLayerProfile f σ₀ σBar R) :=
  quiescentProfile_isQuiescentBVP hf.conditionA1_self hBar hR
theorem eqOn_oneLayerProfile_of_isQuiescentBVP {v : ℝ → ℝ} (hf : IsConsumptionRate f σ₀)
    (hBar : σ₀ < σBar) (hR : 0 < R) (hv : IsQuiescentBVP f σ₀ σBar R v) :
    EqOn v (oneLayerProfile f σ₀ σBar R) (Icc 0 R) :=
  eqOn_quiescentProfile_of_isQuiescentBVP hf.conditionA1_self hBar hR hv
theorem contDiff_two_oneLayerProfile (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar)
    (hR : 0 < R) : ContDiff ℝ 2 (oneLayerProfile f σ₀ σBar R) :=
  contDiff_two_quiescentProfile hf.conditionA1_self hBar hR
theorem oneLayerProfile_gt_sigma0 (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar)
    (hR : 0 < R) : ∀ r ∈ Icc 0 R, σ₀ < oneLayerProfile f σ₀ σBar R r :=
  quiescentProfile_gt_sigma0 hf.conditionA1_self hBar hR
theorem oneLayerProfile_at_R (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar) (hR : 0 < R) :
    oneLayerProfile f σ₀ σBar R R = σBar := quiescentProfile_at_rho hf.conditionA1_self hBar hR
theorem strictMonoOn_oneLayerProfile_r (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar)
    (hR : 0 < R) : StrictMonoOn (oneLayerProfile f σ₀ σBar R) (Icc 0 R) :=
  strictMonoOn_quiescentProfile_r hf.conditionA1_self hBar hR
theorem strictConvexOn_oneLayerProfile (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar)
    (hR : 0 < R) : StrictConvexOn ℝ (Icc 0 R) (oneLayerProfile f σ₀ σBar R) :=
  strictConvexOn_quiescentProfile hf.conditionA1_self hBar hR
theorem strictAntiOn_oneLayerProfile_R (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar)
    (hr : 0 ≤ r) : StrictAntiOn (fun R ↦ oneLayerProfile f σ₀ σBar R r) (Ici r ∩ Ioi 0) :=
  strictAntiOn_quiescentProfile_rho hf.conditionA1_self hBar hr
theorem eqOn_oneLayerProfile_criticalRadius (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ)
    (hQBar : σQ < σBar) : EqOn (oneLayerProfile f σ₀ σBar (criticalRadius f σ₀ σQ σBar))
    (shellSolZero f σ₀ σQ) (Icc 0 (criticalRadius f σ₀ σQ σBar)) := by
  have hRc : 0 < criticalRadius f σ₀ σQ σBar := criticalRadius_pos hf h0Q hQBar
  exact (eqOn_oneLayerProfile_of_isQuiescentBVP hf (h0Q.trans hQBar) hRc
    ⟨(continuousOn_shellSolZero hf σQ).mono Icc_subset_Ici_self, (contDiffOn_shellSolZero_Ioi hf
    σQ).mono Ioc_subset_Ioi_self, fun _ hr ↦ h0Q.le.trans (shellSolZero_ge_sigmaHat hf h0Q.le
    hr.1), (hasDerivAt_shellSolZero_zero hf σQ).hasDerivWithinAt, shellSolZero_criticalRadius hf
    h0Q hQBar, fun r hr ↦ (shellSolZero_isProliferatingIVP hf h0Q.le hRc).ode r hr⟩).symm
theorem oneLayerProfile_zero_at_criticalRadius (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ)
    (hQBar : σQ < σBar) : oneLayerProfile f σ₀ σBar (criticalRadius f σ₀ σQ σBar) 0 = σQ :=
  (eqOn_oneLayerProfile_criticalRadius hf h0Q hQBar (left_mem_Icc.mpr (criticalRadius_pos hf h0Q
  hQBar).le)).trans (shellSolZero_at_zero hf σQ)
private lemma strictAntiOn_oneLayerProfile_zero (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar) :
    StrictAntiOn (fun R ↦ oneLayerProfile f σ₀ σBar R 0) (Ioi 0) :=
  (strictAntiOn_oneLayerProfile_R hf hBar le_rfl).mono fun _ hx ↦ ⟨hx.le, hx⟩
theorem sigmaQ_lt_oneLayerProfile_zero_iff (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ)
    (hQBar : σQ < σBar) (hR : 0 < R) :
    σQ < oneLayerProfile f σ₀ σBar R 0 ↔ R < criticalRadius f σ₀ σQ σBar := by
  nth_rw 1 [← oneLayerProfile_zero_at_criticalRadius hf h0Q hQBar]
  exact (strictAntiOn_oneLayerProfile_zero hf (h0Q.trans hQBar)).lt_iff_gt
    (criticalRadius_pos hf h0Q hQBar) hR
theorem sigmaQ_le_oneLayerProfile_zero_iff (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ)
    (hQBar : σQ < σBar) (hR : 0 < R) :
    σQ ≤ oneLayerProfile f σ₀ σBar R 0 ↔ R ≤ criticalRadius f σ₀ σQ σBar := by
  nth_rw 1 [← oneLayerProfile_zero_at_criticalRadius hf h0Q hQBar]
  exact (strictAntiOn_oneLayerProfile_zero hf (h0Q.trans hQBar)).le_iff_ge
    (criticalRadius_pos hf h0Q hQBar) hR
private lemma exists_slope_Ioi_zero {u u' : ℝ → ℝ} (hd : ∀ x > 0, HasDerivAt u (u' x) x) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∃ ξ > 0, |ξ - a| ≤ |b - a| ∧ (u b - u a) / (b - a) = u' ξ := by
  have hm : 0 < min a b := lt_min ha hb
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope u u' (min_lt_max.mpr hab)
    (fun x hx ↦ (hd x (hm.trans_le hx.1)).continuousAt.continuousWithinAt)
    fun x hx ↦ hd x (hm.trans hx.1)
  rcases lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at hξ hsl; refine ⟨ξ, ha.trans hξ.1, ?_, hsl.symm⟩
    rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr h)]; linarith [hξ.2]
  · rw [min_eq_right h.le, max_eq_left h.le] at hξ hsl; refine ⟨ξ, hb.trans hξ.1, ?_, ?_⟩
    · rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr h)]; linarith [hξ.1]
    · rw [hsl]; field_simp [sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hab]; ring
theorem hasDerivAt_oneLayerProfile_scaled (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar)
    (hR : 0 < R) (hs : 0 ≤ s) : HasDerivAt (fun τ ↦ oneLayerProfile f σ₀ σBar τ (s * τ))
    (s * deriv (oneLayerProfile f σ₀ σBar R) (s * R) +
    quiescentRhoDeriv f σ₀ σBar R (s * R)) R := by
  rw [oneLayerProfile_eq_quiescentProfile]; have hA1 := hf.conditionA1_self (σBar := σBar)
  have hd_frozen : HasDerivAt (fun τ ↦ quiescentProfile f σ₀ σBar R (s * τ)) (s * deriv
    (quiescentProfile f σ₀ σBar R) (s * R)) R := (((contDiff_two_quiescentProfile hA1 hBar
    hR).differentiable two_ne_zero (s * R)).hasDerivAt.comp R ((hasDerivAt_id R).const_mul
    s)).congr_deriv (by ring)
  have hd_diff : HasDerivAt (fun τ ↦ quiescentProfile f σ₀ σBar τ (s * τ) - quiescentProfile f σ₀
    σBar R (s * τ)) (quiescentRhoDeriv f σ₀ σBar R (s * R)) R := by
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (continuous_quiescentRhoDeriv_pair
      hA1 hBar (R, s * R) ⟨hR, mul_nonneg hs hR.le⟩) ε hε
    refine ⟨min (R / 2) (δ / (s + 1)), lt_min (half_pos hR) (div_pos hδ (by positivity)), fun τ
      hτ_ne hτ_dist ↦ ?_⟩
    have hτR1 : |τ - R| < R / 2 := (Real.dist_eq τ R ▸ hτ_dist).trans_le (min_le_left _ _)
    have hτR2 : |τ - R| < δ / (s + 1) := (Real.dist_eq τ R ▸ hτ_dist).trans_le (min_le_right _ _)
    have hτ_pos : 0 < τ := by linarith [(abs_lt.mp hτR1).1]
    obtain ⟨ξ, hξ_pos, hξR_le, hslope_eq⟩ := exists_slope_Ioi_zero (u := fun y ↦ quiescentProfile
      f σ₀ σBar y (s * τ)) (u' := fun y ↦ quiescentRhoDeriv f σ₀ σBar y (s * τ)) (fun y hy ↦
      (hasDerivAt_quiescentProfile_rho hA1 hBar hy).congr_deriv (quiescentRhoDeriv_eq hA1 hBar
      hy).symm) hR hτ_pos (Ne.symm hτ_ne)
    have hξR : dist ξ R < δ := (Real.dist_eq ξ R).symm ▸ hξR_le.trans_lt (hτR2.trans_le
      (div_le_self hδ.le (by linarith)))
    have hsτR : dist (s * τ) (s * R) < δ := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hs]
      exact (mul_le_mul_of_nonneg_left hτR2.le hs).trans_lt ((mul_lt_mul_of_pos_right
        (by linarith : s < s + 1) (div_pos hδ (by positivity))).trans_eq
        (mul_div_cancel₀ δ (by positivity)))
    have hb := hball (x := (ξ, s * τ)) ⟨hξ_pos, mul_nonneg hs hτ_pos.le⟩
      (by rw [Prod.dist_eq]; exact max_lt hξR hsτR)
    dsimp only at hb; rwa [slope_def_field, sub_self, sub_zero, hslope_eq]
  exact (hd_frozen.add hd_diff).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    dsimp only [Pi.add_apply]; ring)
private lemma deriv_add_quiescentRhoDeriv_nonpos (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar)
    (hR : 0 < R) : ∀ r ∈ Icc 0 R,
    deriv (quiescentProfile f σ₀ σBar R) r + quiescentRhoDeriv f σ₀ σBar R r ≤ 0 := by
  have hA1 := hf.conditionA1_self (σBar := σBar); let V := quiescentProfile f σ₀ σBar R
  let Vρ := quiescentRhoDeriv f σ₀ σBar R; let w : ℝ → ℝ := fun s ↦ deriv V s + Vρ s
  have hVc2 : ContDiff ℝ 2 V := contDiff_two_quiescentProfile hA1 hBar hR
  have hwV (s : ℝ) (hs : s ∈ Ioo 0 R) : HasDerivAt (deriv V) (f (V s) - 2 / s * deriv V s) s := by
    have hode := radialLaplacian_def V s ▸ (quiescentProfile_isQuiescentBVP hA1 hBar hR).ode s hs
    exact (((contDiff_succ_iff_deriv (n := 1)).mp hVc2).2.2.differentiable one_ne_zero
      s).hasDerivAt.congr_deriv (by linarith)
  have hVρ (s : ℝ) (hs : 0 < s) : HasDerivAt Vρ ((1 / s ^ 2) * ∫ t in (0 : ℝ)..s, t ^ 2 *
      derivWithin f (Ici σ₀) (V t) * Vρ t) s := by
    let c := -deriv V R / quiescentVar f σ₀ (quiescentShootParam f σ₀ σBar R) R
    refine (((quiescentVar_deriv_sq_eq hA1 (quiescentShootParam_spec hA1 hBar hR).1.1.le
      hs).const_mul c).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ quiescentRhoDeriv_eq
      hA1 hBar hR)).congr_deriv ?_
    rw [← mul_assoc, mul_comm c (1 / s ^ 2), mul_assoc, ← intervalIntegral.integral_const_mul]
    exact congrArg _ (intervalIntegral.integral_congr fun t _ ↦ by
    dsimp [V, Vρ, c]; rw [quiescentProfile_def, ite_eq_left hR, quiescentRhoDeriv_eq hA1 hBar hR]
    ring)
  have hw_cont : ContinuousOn w (Icc 0 R) := (hVc2.continuous_deriv (by decide)).continuousOn.add
    (continuousOn_quiescentRhoDeriv_r hA1 hBar hR hR.le)
  let k : ℝ → ℝ := fun t ↦ t ^ 2 * derivWithin f (Ici σ₀) (V t) * Vρ t
  have hk : ContinuousOn k (Icc 0 R) := ((continuousOn_id.pow 2).mul ((continuousOn_derivWithin_h
    hA1).comp hVc2.continuous.continuousOn fun t ht ↦ (quiescentProfile_gt_sigma0 hA1 hBar hR t
    ht).le)).mul (continuousOn_quiescentRhoDeriv_r hA1 hBar hR hR.le)
  let G : ℝ → ℝ := fun s ↦ s ^ 2 * f (V s) - 2 * s * deriv V s + ∫ t in (0 : ℝ)..s, k t
  have hG_eq (s : ℝ) (hs : s ∈ Ioo 0 R) : G s = s ^ 2 * deriv w s := by
    have hwd : HasDerivAt w _ s := (hwV s hs).add (hVρ s hs.1)
    rw [hwd.deriv]; dsimp [G, k]; field_simp [hs.1.ne']
  have hG_d (s : ℝ) (hs : s ∈ Ioo 0 R) :
      HasDerivAt G (s ^ 2 * derivWithin f (Ici σ₀) (V s) * w s + 2 * deriv V s) s := by
    have hd1 := (hasDerivAt_pow 2 s).mul ((hasDerivAt_h_of_gt hA1 (quiescentProfile_gt_sigma0 hA1
      hBar hR s (Ioo_subset_Icc_self hs))).comp s (hVc2.differentiable two_ne_zero s).hasDerivAt)
    refine (((hd1.add (((hasDerivAt_id s).mul (hwV s hs)).const_mul (-2 : ℝ))).add
      (hasDerivAt_integral_Icc hk ⟨le_rfl, hR.le⟩ hs.1 hs.2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        dsimp [G, V, Pi.add_apply, Pi.mul_apply, Function.comp_def]; ring)).congr_deriv ?_
    dsimp [k, w, V, Function.comp_def]; field_simp [hs.1.ne']; ring
  by_contra! hnot; obtain ⟨x, hx, hwx⟩ := hnot
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hw_cont
  have hs₀_val : 0 < w s₀ := hwx.trans_le (hmax hx)
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h0 ↦ by
    dsimp [w, V] at hs₀_val; rw [← h0, deriv_quiescentProfile_zero hA1 hR, zero_add] at hs₀_val
    linarith [quiescentRhoDeriv_neg hA1 hBar hR le_rfl]
  have hs₀_lt : s₀ < R := lt_of_le_of_ne hs₀.2 fun h1 ↦ by
    dsimp [w, V, Vρ] at *; rw [h1, quiescentRhoDeriv_at_rho hA1 hBar hR] at hs₀_val; linarith
  have hG0 : G s₀ = 0 := by rw [hG_eq s₀ ⟨hs₀_pos, hs₀_lt⟩, (hmax.isLocalMax (Icc_mem_nhds hs₀_pos
    hs₀_lt)).deriv_eq_zero, mul_zero]
  have hdG_pos : 0 < s₀ ^ 2 * derivWithin f (Ici σ₀) (V s₀) * w s₀ + 2 * deriv V s₀ := by
    linarith [mul_nonneg (mul_nonneg (sq_nonneg s₀) (derivWithin_h_nonneg hA1
      (quiescentProfile_gt_sigma0 hA1 hBar hR s₀ hs₀).le)) hs₀_val.le,
      deriv_quiescentProfile_pos hA1 hBar hR s₀ ⟨hs₀_pos, hs₀_lt.le⟩]
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp
    (hG_d s₀ ⟨hs₀_pos, hs₀_lt⟩)) _ hdG_pos
  let s₁ := min ((s₀ + R) / 2) (s₀ + δ / 2)
  have hs₀₁ : s₀ < s₁ := lt_min (by linarith) (by linarith)
  have hs₁R : s₁ < R := (min_le_left _ _).trans_lt (by linarith)
  refine (strictMonoOn_of_deriv_pos (convex_Icc s₀ s₁) (hw_cont.mono (Icc_subset_Icc hs₀_pos.le
    hs₁R.le)) (fun s hs ↦ ?_) (left_mem_Icc.mpr hs₀₁.le) (right_mem_Icc.mpr hs₀₁.le) hs₀₁).not_ge
    (hmax ⟨hs₀_pos.le.trans hs₀₁.le, hs₁R.le⟩)
  rw [interior_Icc] at hs; have hb := hball hs.1.ne' (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2.trans_le (min_le_right _ _)])
  have hsl_pos : 0 < slope G s₀ s := by rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
  rw [slope_def_field, hG0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hs.1),
    hG_eq s ⟨hs₀_pos.trans hs.1, hs.2.trans hs₁R⟩] at hsl_pos
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (hs₀_pos.trans hs.1))).mp hsl_pos
theorem deriv_oneLayerProfile_scaled_neg (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar)
    (hR : 0 < R) (hs : s ∈ Ico 0 1) :
    deriv (fun τ ↦ oneLayerProfile f σ₀ σBar τ (s * τ)) R < 0 := by
  rw [(hasDerivAt_oneLayerProfile_scaled hf hBar hR hs.1).deriv,
    oneLayerProfile_eq_quiescentProfile]
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [zero_mul, zero_add]; exact quiescentRhoDeriv_neg hf.conditionA1_self hBar hR (by simp)
  · have hr_lt : s * R < R := by nlinarith [hs.2]
    linarith [deriv_add_quiescentRhoDeriv_nonpos hf hBar hR (s * R) ⟨by positivity, hr_lt.le⟩,
      mul_pos (sub_pos.mpr hs.2) (deriv_quiescentProfile_pos hf.conditionA1_self hBar hR (s * R)
        ⟨by positivity, hr_lt.le⟩)]
private lemma continuousOn_deriv_oneLayerProfile_scaled_pair (hf : IsConsumptionRate f σ₀)
    (hBar : σ₀ < σBar) : ContinuousOn (uncurry fun R s ↦ s * deriv (oneLayerProfile f σ₀ σBar R)
    (s * R) + quiescentRhoDeriv f σ₀ σBar R (s * R)) (Ioi 0 ×ˢ Icc 0 1) := by
  rw [oneLayerProfile_eq_quiescentProfile]; have hA1 := hf.conditionA1_self (σBar := σBar)
  have hker : ContinuousOn (uncurry fun (p : ℝ × ℝ) u ↦ u ^ 2 * hExt f σ₀
      (quiescentProfile f σ₀ σBar p.1 (|p.2| * p.1 * u)))
      ((Ioi (0 : ℝ) ×ˢ univ) ×ˢ [[(0 : ℝ), 1]]) :=
    uIcc_of_le (zero_le_one' ℝ) ▸ (continuousOn_snd.pow 2).mul
      ((hExt_continuous hA1).comp_continuousOn (ContinuousOn.comp (g := fun r : ℝ × ℝ ↦
        quiescentProfile f σ₀ σBar r.1 r.2) (continuousOn_quiescentProfile_pair hA1 hBar)
        (by fun_prop : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, |q.1.2| * q.1.1 * q.2))
          ((Ioi (0 : ℝ) ×ˢ univ) ×ˢ Icc 0 1)) fun q hq ↦
          ⟨hq.1.1, mul_nonneg (mul_nonneg (abs_nonneg _) hq.1.1.le) hq.2.1⟩))
  have hd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (quiescentProfile f σ₀ σBar p.1) (p.2 * p.1))
      (Ioi 0 ×ˢ Icc 0 1) :=
    ((continuousOn_snd.mul continuousOn_fst).mul ((contDiffOn_zero.mp ((contDiffOn_zero.mpr
      hker).parametric_intervalIntegral (isOpen_Ioi.prod isOpen_univ))).mono (prod_mono_right
      (subset_univ _)))).congr fun p hp ↦ by
      dsimp only [Pi.mul_apply]; rcases eq_or_lt_of_le hp.2.1 with h0 | hs_pos
      · rw [← h0, zero_mul, deriv_quiescentProfile_zero hA1 hp.1, zero_mul]
      · have hr_pos : 0 < p.2 * p.1 := mul_pos hs_pos hp.1
        rw [deriv_quiescentProfile_eq_integral hA1 hBar hp.1 (p.2 * p.1) ⟨hr_pos,
          mul_le_of_le_one_left hp.1.le hp.2.2⟩, ← r_mul_integral_unit_sq (fun τ ↦ f
          (quiescentProfile f σ₀ σBar p.1 τ)) hr_pos.ne']
        exact congrArg _ (intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le zero_le_one] at hu; rw [abs_of_pos hs_pos, hExt_eq_h
            (quiescentProfile_gt_sigma0 hA1 hBar hp.1 _ ⟨mul_nonneg hr_pos.le hu.1,
              (mul_le_of_le_one_right hr_pos.le hu.2).trans
              (mul_le_of_le_one_left hp.1.le hp.2.2)⟩).le])
  exact (continuousOn_snd.mul hd_cont).add <| ContinuousOn.comp (g := fun q : ℝ × ℝ ↦
    quiescentRhoDeriv f σ₀ σBar q.1 q.2) (f := fun p : ℝ × ℝ ↦ (p.1, p.2 * p.1))
    (continuous_quiescentRhoDeriv_pair hA1 hBar) (continuousOn_fst.prodMk (continuousOn_snd.mul
    continuousOn_fst)) fun p hp ↦ ⟨hp.1, mul_nonneg hp.2.1 hp.1.le⟩
theorem contDiffOn_oneLayerProfile_scaled (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar)
    (hs : s ∈ Icc 0 1) : ContDiffOn ℝ 1 (fun R ↦ oneLayerProfile f σ₀ σBar R (s * R)) (Ioi 0) :=
  (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi (n := 0)).mpr ⟨fun _ hR ↦
    (hasDerivAt_oneLayerProfile_scaled hf hBar hR hs.1).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, contDiffOn_zero.mpr <| ((continuousOn_deriv_oneLayerProfile_scaled_pair
      hf hBar).comp (continuousOn_id.prodMk continuousOn_const) fun _ hR ↦ ⟨hR, hs⟩).congr fun _
      hR ↦ (hasDerivAt_oneLayerProfile_scaled hf hBar hR hs.1).deriv⟩
theorem strictAntiOn_oneLayerProfile_scaled (hf : IsConsumptionRate f σ₀) (hBar : σ₀ < σBar)
    (hs : s ∈ Ico 0 1) : StrictAntiOn (fun R ↦ oneLayerProfile f σ₀ σBar R (s * R)) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) (contDiffOn_oneLayerProfile_scaled hf hBar ⟨hs.1,
    hs.2.le⟩).continuousOn fun _ hR ↦ deriv_oneLayerProfile_scaled_neg hf hBar
    (by rwa [interior_Ioi] at hR) hs
theorem oneLayerGrowthFunc_eq_unit (f g : ℝ → ℝ) (σ₀ σBar : ℝ) (hR : 0 < R) : oneLayerGrowthFunc f
    g σ₀ σBar R = ∫ s in (0 : ℝ)..1, g (oneLayerProfile f σ₀ σBar R (s * R)) * s ^ 2 := by
  have hsub := intervalIntegral.mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) (c := R)
    (f := fun r ↦ g (oneLayerProfile f σ₀ σBar R r) * r ^ 2)
  simp only [zero_mul, one_mul, mul_pow, ← mul_assoc, intervalIntegral.integral_mul_const] at hsub
  rw [oneLayerGrowthFunc_def, ← hsub]; field_simp [hR.ne']
theorem oneLayerGrowthFunc_at_criticalRadius (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ)
    (hQBar : σQ < σBar) : oneLayerGrowthFunc f g σ₀ σBar (criticalRadius f σ₀ σQ σBar) =
    criticalGrowthFunc f g σ₀ σQ σBar := by
  have hRc : 0 < criticalRadius f σ₀ σQ σBar := criticalRadius_pos hf h0Q hQBar
  rw [oneLayerGrowthFunc_eq_unit f g σ₀ σBar hRc, criticalGrowthFunc_def]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs; rw [eqOn_oneLayerProfile_criticalRadius hf h0Q hQBar
      ⟨mul_nonneg hs.1 hRc.le, mul_le_of_le_one_left hRc.le hs.2⟩, criticalScaledProfile_def]
private lemma oneLayerGrowthFunc_deriv_aux (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (hBar : σ₀ < σBar) : (∀ R ∈ Ioi 0, HasDerivAt (oneLayerGrowthFunc f g σ₀ σBar) (∫ s in
    (0 : ℝ)..1, derivWithin g (Ici σ₀) (oneLayerProfile f σ₀ σBar R (s * R)) * (s * deriv
    (oneLayerProfile f σ₀ σBar R) (s * R) + quiescentRhoDeriv f σ₀ σBar R (s * R)) * s ^ 2) R) ∧
    ContDiffOn ℝ 1 (oneLayerGrowthFunc f g σ₀ σBar) (Ioi 0) := by
  obtain ⟨hd, hc1⟩ := hasDerivAt_growth_unit_integral isOpen_Ioi hA2
    (oneLayerProfile_eq_quiescentProfile f σ₀ σBar ▸ ContinuousOn.comp (g := fun q : ℝ × ℝ ↦
      quiescentProfile f σ₀ σBar q.1 q.2) (f := fun p : ℝ × ℝ ↦ (p.1, p.2 * p.1))
      (continuousOn_quiescentProfile_pair hf.conditionA1_self hBar) (continuousOn_fst.prodMk
      (continuousOn_snd.mul continuousOn_fst)) fun p hp ↦ ⟨hp.1, mul_nonneg hp.2.1 hp.1.le⟩)
    (continuousOn_deriv_oneLayerProfile_scaled_pair hf hBar) (fun p hp ↦ oneLayerProfile_gt_sigma0
    hf hBar hp.1 (p.2 * p.1) ⟨mul_nonneg hp.2.1 hp.1.le, mul_le_of_le_one_left hp.1.le hp.2.2⟩)
    fun _ hR _ hs ↦ hasDerivAt_oneLayerProfile_scaled hf hBar hR hs.1
  exact ⟨fun R hR ↦ (hd R hR).congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds hR) fun _ hτ ↦
    oneLayerGrowthFunc_eq_unit f g σ₀ σBar hτ), hc1.congr fun _ hR ↦ oneLayerGrowthFunc_eq_unit f
    g σ₀ σBar hR⟩
theorem contDiffOn_oneLayerGrowthFunc (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (hBar : σ₀ < σBar) : ContDiffOn ℝ 1 (oneLayerGrowthFunc f g σ₀ σBar) (Ioi 0) :=
  (oneLayerGrowthFunc_deriv_aux hf hA2 hBar).2
/-- Negativity `F₁'(R) < 0` for all `R > 0`. -/
theorem deriv_oneLayerGrowthFunc_neg (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hBar : σ₀ < σBar) (hR : 0 < R) : deriv (oneLayerGrowthFunc f g σ₀ σBar) R < 0 := by
  rw [((oneLayerGrowthFunc_deriv_aux hf hA2 hBar).1 R hR).deriv]
  have hv_pos {s : ℝ} (hs : s ∈ Ico 0 1) : 0 < -(s * deriv (oneLayerProfile f σ₀ σBar R) (s * R) +
      quiescentRhoDeriv f σ₀ σBar R (s * R)) :=
    (hasDerivAt_oneLayerProfile_scaled hf hBar hR hs.1).deriv ▸
      neg_pos.mpr (deriv_oneLayerProfile_scaled_neg hf hBar hR hs)
  have hpos := integral_derivWithin_g_mul_pos hA2 (u := fun s ↦ oneLayerProfile f σ₀ σBar R
    (s * R)) (v := fun s ↦ -(s * deriv (oneLayerProfile f σ₀ σBar R) (s * R) +
      quiescentRhoDeriv f σ₀ σBar R (s * R)))
    (((contDiff_two_oneLayerProfile hf hBar hR).continuous.comp
      (continuous_id.mul continuous_const)).continuousOn)
    (((continuousOn_deriv_oneLayerProfile_scaled_pair hf hBar).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hR, hs⟩).neg)
    (fun s hs ↦ (oneLayerProfile_gt_sigma0 hf hBar hR (s * R)
      ⟨mul_nonneg hs.1 hR.le, mul_le_of_le_one_left hR.le hs.2⟩).le)
    (by rw [zero_mul, one_mul, oneLayerProfile_at_R hf hBar hR]
        exact quiescentProfile_lt_sigmaQ hf.conditionA1_self hBar hR 0 ⟨le_rfl, hR⟩)
    (fun s hs ↦ eq_or_lt_of_le hs.2 |>.elim (fun h ↦ by
      rw [h, oneLayerProfile_eq_quiescentProfile, one_mul, one_mul,
        quiescentRhoDeriv_at_rho hf.conditionA1_self hBar hR]; linarith) fun h ↦
      (hv_pos ⟨hs.1.le, h⟩).le) fun _ hs ↦ hv_pos ⟨hs.1.le, hs.2⟩
  simp_rw [mul_neg, neg_mul, intervalIntegral.integral_neg] at hpos; linarith
theorem strictAntiOn_oneLayerGrowthFunc (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀
    σTilde) (hBar : σ₀ < σBar) : StrictAntiOn (oneLayerGrowthFunc f g σ₀ σBar) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) (contDiffOn_oneLayerGrowthFunc hf hA2
    hBar).continuousOn fun _ hR ↦ deriv_oneLayerGrowthFunc_neg hf hA2 hBar
    (by rwa [interior_Ioi] at hR)
/-- Small-radius limit `lim_{R → 0⁺} F₁(R) = g(σ̄) / 3`. -/
theorem tendsto_oneLayerGrowthFunc_zero_right (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g
    σ₀ σTilde) (hBar : σ₀ < σBar) :
    Tendsto (oneLayerGrowthFunc f g σ₀ σBar) (𝓝[>] 0) (𝓝 (g σBar / 3)) := by
  have hA1 := hf.conditionA1_self (σBar := σBar)
  have hmem {R s : ℝ} (hR : 0 < R) (hs : s ∈ Icc (0 : ℝ) 1) : s * R ∈ Icc 0 R :=
    ⟨mul_nonneg hs.1 hR.le, mul_le_of_le_one_left hR.le hs.2⟩
  have hgt {R s : ℝ} (hR : 0 < R) (hs : s ∈ Icc (0 : ℝ) 1) :
      σ₀ ≤ oneLayerProfile f σ₀ σBar R (s * R) := (oneLayerProfile_gt_sigma0 hf hBar hR _
    (hmem hR hs)).le
  have hW0_lim : Tendsto (fun R ↦ oneLayerProfile f σ₀ σBar R 0) (𝓝[>] 0) (𝓝 σBar) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    let σ₁ := max ((σ₀ + σBar) / 2) (σBar - ε / 2)
    have h01 : σ₀ < σ₁ := lt_max_of_lt_left (by linarith); have h1B : σ₁ < σBar :=
      max_lt (by linarith) (by linarith)
    refine ⟨_, criticalRadius_pos hf h01 h1B, fun R (hR : 0 < R) hd ↦ ?_⟩
    have hgt1 := (sigmaQ_lt_oneLayerProfile_zero_iff hf h01 h1B hR).mpr
      (by rwa [Real.dist_eq, sub_zero, abs_of_pos hR] at hd)
    have hleB := quiescentProfile_le_sigmaQ hA1 hBar hR 0 ⟨le_rfl, hR.le⟩
    rw [Real.dist_eq, oneLayerProfile_def] at *; exact abs_lt.mpr
      ⟨by linarith [le_max_right ((σ₀ + σBar) / 2) (σBar - ε / 2)], by linarith⟩
  have hc_u {R : ℝ} (hR : 0 < R) : IntervalIntegrable (fun s ↦ g (oneLayerProfile f σ₀ σBar R
      (s * R)) * s ^ 2) volume 0 1 := ((hA2.contDiffOn_g.continuousOn.comp
    (((contDiff_two_oneLayerProfile hf hBar hR).continuous.comp (continuous_id.mul
      continuous_const)).continuousOn) fun _ hs ↦ hgt hR hs).mul
    (continuousOn_id.pow 2)).intervalIntegrable_of_Icc zero_le_one
  let ic (c : ℝ) := ((continuous_pow 2).intervalIntegrable (μ := volume) 0 1).const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (((hA2.contDiffOn_g.continuousOn.continuousAt
    (Ici_mem_nhds hBar)).tendsto.comp hW0_lim).div_const 3) tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
  · have hm := intervalIntegral.integral_mono_on zero_le_one (ic _) (hc_u hR) fun s hs ↦
      mul_le_mul_of_nonneg_right (hA2.strictMonoOn_g.monotoneOn (oneLayerProfile_gt_sigma0 hf hBar
      hR 0 ⟨le_rfl, hR.le⟩).le (hgt hR hs) ((strictMonoOn_oneLayerProfile_r hf hBar hR).monotoneOn
      ⟨le_rfl, hR.le⟩ (hmem hR hs) (mul_nonneg hs.1 hR.le))) (sq_nonneg s)
    rw [intervalIntegral.integral_const_mul, integral_pow, ← oneLayerGrowthFunc_eq_unit f g σ₀
      σBar hR] at hm; norm_num at hm; dsimp only [Function.comp_def]; linarith
  · have hm := intervalIntegral.integral_mono_on zero_le_one (hc_u hR) (ic _) fun s hs ↦
      mul_le_mul_of_nonneg_right (hA2.strictMonoOn_g.monotoneOn (hgt hR hs) hBar.le
      (quiescentProfile_le_sigmaQ hA1 hBar hR _ (hmem hR hs))) (sq_nonneg s)
    rw [intervalIntegral.integral_const_mul, integral_pow, ← oneLayerGrowthFunc_eq_unit f g σ₀
      σBar hR] at hm; norm_num at hm; linarith
end Papers.arxiv_2501_04212
