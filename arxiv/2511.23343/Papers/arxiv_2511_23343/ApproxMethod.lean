module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PlanarHormander.DbarApprox
public import PaperLib.Analysis.Complex.PlanarHormander.HormanderL2
public import PaperLib.Analysis.Complex.PlanarHormander.SingularWeight
public import PaperLib.Analysis.Complex.SubharmonicGluing.Basic
public import PaperLib.Analysis.Complex.SubharmonicGluing.Puncture
public import PaperLib.Analysis.Complex.WarschawskiApprox

import PaperLib.Analysis.Complex.DiskSpace.Bergman
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Group.Integral

/-!
# Preliminaries: Planar `∂̄`-Approximation, Subharmonic Tools, and Conformal Map Estimates

Formalizes every preliminary theorem, proposition, corollary, and lemma of Section 2 of
Adi Glücksam and Leticia Pardo-Simón, *"Simply Connected Wandering Domains of Small Order Entire
Functions"* (`arXiv:2511.23343v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.23343».hormander_dbar_l2`,
  `Papers.«arxiv-2511.23343».hormander_dbar_l2_ereal`: one-dimensional Hörmander weighted `L²`
  `∂̄`-existence theorem for real-valued and singular `EReal`-valued subharmonic weights.
* `Papers.«arxiv-2511.23343».exists_smooth_cutoff_separated`,
  `Papers.«arxiv-2511.23343».norm_conjWirtingerDeriv_ofReal_le_norm_fderiv`: smooth cutoffs for
  pairwise `4 * ε`-separated planar domains and the `∂̄`-derivative norm bound.
* `Papers.«arxiv-2511.23343».dbar_approx_method_ereal`,
  `Papers.«arxiv-2511.23343».dbar_approx_method`: planar gluing-and-correction `∂̄`-approximation
  method yielding the exact `2 + 2 * ‖z‖ ^ 2` constant in both `(A_1)` and `(A_2)`.
* `Papers.«arxiv-2511.23343».ransford_gluing_subset`,
  `Papers.«arxiv-2511.23343».subharmonic_gluing_union`: Ransford's subharmonic gluing theorem and
  its two-set union corollary.
* `Papers.«arxiv-2511.23343».punctureConstC`, `Papers.«arxiv-2511.23343».puncture_lemma`,
  `Papers.«arxiv-2511.23343».puncture_lemma_fin`,
  `Papers.«arxiv-2511.23343».puncture_lemma_real_codomain_disproof`: the quantitative Puncture
  Lemma with explicit constant `c = 3 / 16` and the real-codomain erratum counterexample.
* `Papers.«arxiv-2511.23343».warschawski_near_circle`,
  `Papers.«arxiv-2511.23343».warschawski_arg_pos_disproof`,
  `Papers.«arxiv-2511.23343».riemann_inverse_approx`,
  `Papers.«arxiv-2511.23343».riemann_inverse_approx_rotated`: Warschawski's near-circle Riemann
  map estimate, the `arg(h'(0)) > 0` erratum counterexample, and the direct and rotated inverse
  Riemann map estimates.
-/

public section

namespace Papers.arxiv_2511_23343

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Laplacian Real Topology

/-! ### 1. Hörmander's Weighted `L²` `∂̄`-Theorem -/

/-- One-dimensional Hörmander weighted `L²` `∂̄`-existence theorem on `ℂ` for real-valued
subharmonic weights `u : ℂ → ℝ`. -/
theorem hormander_dbar_l2
    {u : ℂ → ℝ} (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {g : ℂ → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-u z)) volume) :
    ∃ β : ℂ → ℂ,
      AEStronglyMeasurable β volume ∧
      (∀ K : Set ℂ, IsCompact K → IntegrableOn (fun z ↦ ‖β z‖ ^ 2) K volume) ∧
      HasWeakConjWirtingerDerivOn volume ⊤ β g ∧
      Integrable (fun z ↦ ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z)) volume ∧
      ∫ z, ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z) ≤
        2⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-u z) :=
  Complex.exists_hasWeakConjWirtingerDerivOn_hormander_l2 hu hg_meas hg_int

/-- One-dimensional Hörmander weighted `L²` `∂̄`-existence theorem on `ℂ` for singular
`EReal`-valued subharmonic weights `u : ℂ → EReal`, vanishing a.e. on `{z | u z = ⊥}`. -/
theorem hormander_dbar_l2_ereal
    {u : ℂ → EReal} (hu : IsPlurisubharmonicOn u Set.univ)
    {g : ℂ → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_bot : ∀ᵐ z ∂volume, u z = ⊥ → g z = 0)
    (hg_int : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-(u z).toReal)) volume) :
    ∃ β : ℂ → ℂ,
      AEStronglyMeasurable β volume ∧
      (∀ K : Set ℂ, IsCompact K → IntegrableOn (fun z ↦ ‖β z‖ ^ 2) K volume) ∧
      HasWeakConjWirtingerDerivOn volume ⊤ β g ∧
      (∀ᵐ z ∂volume, u z = ⊥ → β z = 0) ∧
      Integrable (fun z ↦ ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal)) volume ∧
      ∫ z, ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal) ≤
        2⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-(u z).toReal) :=
  Complex.exists_hasWeakConjWirtingerDerivOn_hormander_l2_ereal hu hg_meas hg_bot hg_int

/-! ### 2. Smooth Cutoffs for Separated Planar Domains -/

/-- Existence of a universal numerical constant `C > 0` and smooth cutoffs `χ : ℂ → [0, 1]` for
any family of pairwise `4 * ε`-separated planar domains `Ω : ℕ → Set ℂ`. -/
theorem exists_smooth_cutoff_separated :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : ℕ → Set ℂ) (ε : ℝ), 0 < ε →
      (∀ j k : ℕ, j ≠ k → ∀ z ∈ Ω j, ∀ w ∈ Ω k, 4 * ε ≤ dist z w) →
      ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z : ℂ, χ z ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ k : ℕ, ∀ z ∈ Ω k, χ z = 1) ∧
        (∀ z : ℂ, z ∉ (⋃ k : ℕ, Metric.thickening ε (Ω k)) → χ z = 0) ∧
        tsupport (fderiv ℝ χ) ⊆ (⋃ k : ℕ, Metric.thickening ε (Ω k) \ Ω k) ∧
        ∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ C / ε :=
  Complex.exists_contDiff_cutoff_of_separated

/-- Pointwise norm bound relating the Wirtinger `∂̄`-derivative of a real-valued function
`χ : ℂ → ℝ` coerced to `ℂ` and the operator norm of its real Fréchet derivative `fderiv ℝ χ z`. -/
theorem norm_conjWirtingerDeriv_ofReal_le_norm_fderiv (χ : ℂ → ℝ) (z : ℂ) :
    ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1‖ ≤ ‖fderiv ℝ χ z‖ := by
  by_cases hχ : DifferentiableAt ℝ χ z
  · have hfd : fderiv ℝ (fun w ↦ (χ w : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ χ z) :=
      (Complex.ofRealCLM.hasFDerivAt.comp z hχ.hasFDerivAt).fderiv
    have h1 := TauCeti.norm_conjWirtingerDeriv_apply_le (g := fun w ↦ (χ w : ℂ)) (x := z) (1 : ℂ)
    rw [hfd, norm_one, mul_one] at h1
    have hofReal : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    exact h1.trans <| (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_right hofReal (norm_nonneg _)).trans_eq (one_mul _)
  · have hnd : ¬ DifferentiableAt ℝ (fun w ↦ (χ w : ℂ)) z := fun hd ↦
      hχ (by simpa [Function.comp_def] using Complex.reCLM.differentiableAt.comp z hd)
    rw [TauCeti.conjWirtingerDeriv_apply, fderiv_zero_of_not_differentiableAt hnd]; simp

/-! ### 3. The Planar `∂̄`-Approximation Method -/

private lemma setIntegral_ball_one_add_norm_sq_sq_le (z : ℂ) :
    ∫ w in ball z 1, (1 + ‖w‖ ^ 2) ^ 2 ≤ Real.pi * (2 + 2 * ‖z‖ ^ 2) ^ 2 := by
  have h_trans : ∫ w in ball z 1, (1 + ‖w‖ ^ 2) ^ 2 =
      ∫ y in ball (0 : ℂ) 1, (1 + ‖z + y‖ ^ 2) ^ 2 := by
    rw [TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add
      (μ := (volume : Measure ℂ)) (fun w : ℂ ↦ (1 + ‖w‖ ^ 2) ^ 2) z 1]
    exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ by rw [add_comm y z]
  have h_neg : ∫ y in ball (0 : ℂ) 1, (1 + ‖z + y‖ ^ 2) ^ 2 =
      ∫ y in ball (0 : ℂ) 1, (1 + ‖z - y‖ ^ 2) ^ 2 := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← MeasureTheory.integral_neg_eq_self]
    congr 1; ext y
    have hmem : -y ∈ ball (0 : ℂ) 1 ↔ y ∈ ball (0 : ℂ) 1 := by simp
    by_cases hy : y ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem (hmem.2 hy), indicator_of_mem hy, ← sub_eq_add_neg]
    · rw [indicator_of_notMem (mt hmem.1 hy), indicator_of_notMem hy]
  have h_int_add : IntegrableOn (fun y : ℂ ↦ (1 + ‖z + y‖ ^ 2) ^ 2) (ball (0 : ℂ) 1) volume :=
    (by fun_prop : Continuous fun y : ℂ ↦ (1 + ‖z + y‖ ^ 2) ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
  have h_int_sub : IntegrableOn (fun y : ℂ ↦ (1 + ‖z - y‖ ^ 2) ^ 2) (ball (0 : ℂ) 1) volume :=
    (by fun_prop : Continuous fun y : ℂ ↦ (1 + ‖z - y‖ ^ 2) ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
  have h_sum : 2 * ∫ w in ball z 1, (1 + ‖w‖ ^ 2) ^ 2 =
      ∫ y in ball (0 : ℂ) 1, ((1 + ‖z + y‖ ^ 2) ^ 2 + (1 + ‖z - y‖ ^ 2) ^ 2) := by
    rw [two_mul, h_trans]; conv_lhs => rhs; rw [h_neg]
    exact (integral_add h_int_add h_int_sub).symm
  have h_pt : ∀ y ∈ ball (0 : ℂ) 1,
      (1 + ‖z + y‖ ^ 2) ^ 2 + (1 + ‖z - y‖ ^ 2) ^ 2 ≤ 2 * (2 + 2 * ‖z‖ ^ 2) ^ 2 := fun y hy ↦ by
    have hy1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [mem_ball_zero_iff.1 hy, norm_nonneg y]
    have hz_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hy_sq : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hadd_sq : ‖z + y‖ ^ 2 = ‖z‖ ^ 2 + ‖y‖ ^ 2 + 2 * (z.re * y.re + z.im * y.im) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz_sq, hy_sq]; simp; ring
    have hsub_sq : ‖z - y‖ ^ 2 = ‖z‖ ^ 2 + ‖y‖ ^ 2 - 2 * (z.re * y.re + z.im * y.im) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz_sq, hy_sq]; simp; ring
    have hcs1 : (z.re * y.re + z.im * y.im) ^ 2 ≤ ‖z‖ ^ 2 := by
      have hcs : (z.re * y.re + z.im * y.im) ^ 2 ≤ ‖z‖ ^ 2 * ‖y‖ ^ 2 := by
        rw [hz_sq, hy_sq]; nlinarith [sq_nonneg (z.re * y.im - z.im * y.re)]
      exact hcs.trans (by nlinarith [sq_nonneg ‖z‖])
    rw [hadd_sq, hsub_sq]
    nlinarith [sq_nonneg ‖z‖, sq_nonneg (‖z‖ ^ 2), sq_nonneg ‖y‖, sq_nonneg (1 - ‖y‖ ^ 2)]
  have h_le : 2 * ∫ w in ball z 1, (1 + ‖w‖ ^ 2) ^ 2 ≤
      ∫ _ in ball (0 : ℂ) 1, (2 * (2 + 2 * ‖z‖ ^ 2) ^ 2 : ℝ) := by
    rw [h_sum]
    exact setIntegral_mono_on (h_int_add.add h_int_sub)
      (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball h_pt
  have h_vol : (volume (ball (0 : ℂ) 1)).toReal = Real.pi := by
    rw [Complex.volume_ball]; simp [NNReal.coe_real_pi]
  rw [setIntegral_const, Measure.real_def, h_vol, smul_eq_mul] at h_le
  linarith

private lemma setIntegral_ball_one_eq_pi_smul_of_differentiable
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    ∫ w in ball z 1, f w = Real.pi • f z := by
  have h_trans : ∫ w in ball z 1, f w = ∫ y in ball (0 : ℂ) 1, f (z + y) := by
    rw [TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add (μ := (volume : Measure ℂ)) f z 1]
    exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ by rw [add_comm y z]
  have h_int : IntegrableOn (fun y : ℂ ↦ f (z + y)) (ball (0 : ℂ) 1) volume :=
    (hf.continuous.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
  rw [h_trans, Complex.setIntegral_ball_eq_integral_circleAverage h_int]
  have h_avg : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      (2 * Real.pi * ρ) • Real.circleAverage (fun y ↦ f (z + y)) 0 ρ =
        (2 * Real.pi * ρ) • f z := fun ρ _ ↦ by
    have hdc : DiffContOnCl ℂ (fun y ↦ f (z + y)) (ball (0 : ℂ) |ρ|) :=
      (hf.comp (differentiable_const z |>.add differentiable_id)).diffContOnCl
    rw [hdc.circleAverage, add_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo h_avg, integral_smul_const]
  have h_rad : ∫ ρ in Ioo (0 : ℝ) 1, 2 * Real.pi * ρ = Real.pi := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_id]; ring
  rw [h_rad]

private lemma setIntegral_ball_one_norm_le_of_weighted_l2
    {u : ℂ → EReal} (hu_toReal_meas : Measurable (fun z : ℂ ↦ (u z).toReal))
    {β : ℂ → ℂ} (hβ_meas : AEStronglyMeasurable β volume)
    (hβ_l2loc : ∀ K : Set ℂ, IsCompact K → IntegrableOn (fun w ↦ ‖β w‖ ^ 2) K volume)
    (hβ_bot : ∀ᵐ w ∂volume, u w = ⊥ → β w = 0)
    (hβ_int : Integrable
      (fun w ↦ ‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal)) volume)
    {I_err : ℝ} (hI_nn : 0 ≤ I_err)
    (h_weighted_I : ∫ w, ‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal) ≤ I_err ^ 2)
    {z : ℂ} {M_u : ℝ} (hM_u_nn : 0 ≤ M_u)
    (hM_u : ∀ w ∈ ball z 1, u w ≠ ⊥ → Real.exp ((2⁻¹ : ℝ) * (u w).toReal) ≤ M_u) :
    IntegrableOn (fun w ↦ ‖β w‖) (ball z 1) volume ∧
      ∫ w in ball z 1, ‖β w‖ ≤ √Real.pi * (2 + 2 * ‖z‖ ^ 2) * I_err * M_u := by
  have hβ_l2 : IntegrableOn (fun w ↦ ‖β w‖ ^ 2) (ball z 1) volume :=
    (hβ_l2loc (closedBall z 1) (isCompact_closedBall z 1)).mono_set ball_subset_closedBall
  have hβ_l1 : IntegrableOn (fun w ↦ ‖β w‖) (ball z 1) volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).add hβ_l2).mono'
      (hβ_meas.norm.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w _
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖β w‖ - 1)]
  refine ⟨hβ_l1, ?_⟩
  let a : ℂ → ℝ := fun w ↦ ‖β w‖ / (1 + ‖w‖ ^ 2) * Real.exp (-(2⁻¹ : ℝ) * (u w).toReal)
  let b : ℂ → ℝ := fun w ↦ M_u * (1 + ‖w‖ ^ 2)
  have ha_sq_eq : (fun w ↦ a w ^ 2) =
      fun w ↦ ‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal) := funext fun w ↦ by
    dsimp only [a]; rw [mul_pow, div_pow, ← Real.exp_nat_mul]; congr 2; ring
  have ha2 : IntegrableOn (fun w ↦ a w ^ 2) (ball z 1) volume := by
    rw [ha_sq_eq]; exact hβ_int.integrableOn
  have hb2 : IntegrableOn (fun w ↦ b w ^ 2) (ball z 1) volume :=
    (by fun_prop : Continuous fun w ↦ b w ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall z 1) |>.mono_set ball_subset_closedBall
  have hinv_cont : Continuous fun w : ℂ ↦ (1 + ‖w‖ ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity
  have ha_meas : AEStronglyMeasurable a (volume.restrict (ball z 1)) := by
    have ha_eq : a = fun w ↦ (‖β w‖ * (1 + ‖w‖ ^ 2)⁻¹) * Real.exp (-(2⁻¹ : ℝ) * (u w).toReal) :=
      funext fun w ↦ by simp [a, div_eq_mul_inv]
    rw [ha_eq]
    exact ((hβ_meas.norm.mul hinv_cont.aestronglyMeasurable).mul
      (Real.continuous_exp.measurable.comp
        (hu_toReal_meas.const_mul (-(2⁻¹ : ℝ)))).aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have hb_meas : AEStronglyMeasurable b (volume.restrict (ball z 1)) :=
    (by fun_prop : Continuous b).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have ha_memLp : MemLp a (ENNReal.ofReal 2) (volume.restrict (ball z 1)) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq_norm ha_meas).2 <|
      ha2.congr_fun (fun w _ ↦ by simp [Real.norm_eq_abs]) measurableSet_ball
  have hb_memLp : MemLp b (ENNReal.ofReal 2) (volume.restrict (ball z 1)) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq_norm hb_meas).2 <|
      hb2.congr_fun (fun w _ ↦ by simp [Real.norm_eq_abs]) measurableSet_ball
  have hab : IntegrableOn (fun w ↦ a w * b w) (ball z 1) volume := by
    refine (ha2.add hb2).mono' (ha_meas.mul hb_meas) (ae_of_all _ fun w ↦ ?_)
    have ha0 : 0 ≤ a w := by dsimp only [a]; positivity
    have hb0 : 0 ≤ b w := by dsimp only [b]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg ha0 hb0)]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (a w - b w)]
  have hβ_le_ab : ∫ w in ball z 1, ‖β w‖ ≤ ∫ w in ball z 1, a w * b w := by
    refine integral_mono_ae hβ_l1 hab ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hβ_bot] with w hw hbot
    by_cases hzu : u w = ⊥
    · simp [a, hbot hzu]
    · have hexp_le : Real.exp ((2⁻¹ : ℝ) * (u w).toReal) ≤ M_u := hM_u w hw hzu
      have h_cancel : a w * b w = ‖β w‖ * (Real.exp (-(2⁻¹ : ℝ) * (u w).toReal) * M_u) := by
        dsimp only [a, b]; field_simp [(by positivity : (1 + ‖w‖ ^ 2 : ℝ) ≠ 0)]
      rw [h_cancel]
      have h1 : 1 ≤ Real.exp (-(2⁻¹ : ℝ) * (u w).toReal) * M_u := by
        calc (1 : ℝ) = Real.exp (-(2⁻¹ : ℝ) * (u w).toReal) *
              Real.exp ((2⁻¹ : ℝ) * (u w).toReal) := by rw [← Real.exp_add]; simp
          _ ≤ Real.exp (-(2⁻¹ : ℝ) * (u w).toReal) * M_u :=
              mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg _)
      nlinarith [norm_nonneg (β w)]
  have h_holder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two
    (ae_of_all _ fun w ↦ by dsimp only [a]; positivity)
    (ae_of_all _ fun w ↦ by dsimp only [b]; positivity) ha_memLp hb_memLp
  let K : ℝ := √Real.pi * (2 + 2 * ‖z‖ ^ 2)
  have hK_nn : 0 ≤ K := by positivity
  have ha_int_le : ∫ w in ball z 1, a w ^ (2 : ℝ) ≤ I_err ^ 2 := by
    simp_rw [Real.rpow_two, ha_sq_eq]
    exact (setIntegral_le_integral hβ_int (ae_of_all _ fun _ ↦ by positivity)).trans h_weighted_I
  have hb_int_le : ∫ w in ball z 1, b w ^ (2 : ℝ) ≤ (K * M_u) ^ 2 := by
    simp_rw [Real.rpow_two]
    have hb_eq : (fun w ↦ b w ^ 2) = fun w ↦ M_u ^ 2 * (1 + ‖w‖ ^ 2) ^ 2 :=
      funext fun w ↦ by dsimp only [b]; ring
    rw [hb_eq, integral_const_mul]
    calc M_u ^ 2 * ∫ w in ball z 1, (1 + ‖w‖ ^ 2) ^ 2
        ≤ M_u ^ 2 * (Real.pi * (2 + 2 * ‖z‖ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (setIntegral_ball_one_add_norm_sq_sq_le z) (sq_nonneg M_u)
      _ = (K * M_u) ^ 2 := by
          dsimp only [K]; rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_nonneg]; ring
  have h_rpow_a : (∫ w in ball z 1, a w ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ I_err := by
    rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_le_sqrt ha_int_le).trans_eq (Real.sqrt_sq hI_nn)
  have h_rpow_b : (∫ w in ball z 1, b w ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ K * M_u := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hb_int_le).trans_eq (Real.sqrt_sq (mul_nonneg hK_nn hM_u_nn))
  calc ∫ w in ball z 1, ‖β w‖ ≤ ∫ w in ball z 1, a w * b w := hβ_le_ab
    _ ≤ (∫ w in ball z 1, a w ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫ w in ball z 1, b w ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := h_holder
    _ ≤ I_err * (K * M_u) := mul_le_mul h_rpow_a h_rpow_b (by positivity) hI_nn
    _ = √Real.pi * (2 + 2 * ‖z‖ ^ 2) * I_err * M_u := by dsimp only [K]; ring

/-- Planar gluing-and-correction `∂̄`-approximation method for singular `EReal`-valued subharmonic
weights `u : ℂ → EReal`, delivering the exact `2 + 2 * ‖z‖ ^ 2` factor in both the interior error
estimate `(A_1)` and the global growth estimate `(A_2)`. -/
theorem dbar_approx_method_ereal
    {χ : ℂ → ℝ} (hχ_smooth : ContDiff ℝ 1 χ) (hχ_mem : ∀ z : ℂ, χ z ∈ Set.Icc (0 : ℝ) 1)
    {U : Set ℂ} (hU : IsOpen U) (hχ_zero : ∀ z : ℂ, z ∉ U → χ z = 0)
    (hU_supp : tsupport (fderiv ℝ χ) ⊆ U)
    {h : ℂ → ℂ} (hh_hol : DifferentiableOn ℂ h U)
    {u : ℂ → EReal} (hu : IsPlurisubharmonicOn u Set.univ)
    {I_err : ℝ} (hI_nonneg : 0 ≤ I_err)
    (hg_bot : ∀ᵐ z ∂volume, u z = ⊥ →
      TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z = 0)
    (hg_int : Integrable (fun z ↦
      ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z‖ ^ 2 *
        Real.exp (-(u z).toReal)) volume)
    (hg_bound : 2⁻¹ * ∫ z,
      ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z‖ ^ 2 *
        Real.exp (-(u z).toReal) ≤ I_err ^ 2) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ max 1 (‖z‖ / 3) →
        (∀ w ∈ Metric.ball z r, χ w = 1) →
        ∀ M_u : ℝ, 0 ≤ M_u →
        (∀ w ∈ Metric.ball z r, u w ≠ ⊥ → Real.exp ((2⁻¹ : ℝ) * (u w).toReal) ≤ M_u) →
        ‖f z - h z‖ ≤ (2 + 2 * ‖z‖ ^ 2) / r * I_err * M_u) ∧
      (∀ z : ℂ, ∀ M_h M_u : ℝ, 0 ≤ M_u →
        (∀ w ∈ Metric.ball z 1, ‖h w‖ ≤ M_h) →
        (∀ w ∈ Metric.ball z 1, u w ≠ ⊥ → Real.exp ((2⁻¹ : ℝ) * (u w).toReal) ≤ M_u) →
        ‖f z‖ ≤ M_h + (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * I_err * M_u) := by
  let g : ℂ → ℂ := fun z ↦ conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z
  have hχ_c_smooth : ContDiff ℝ 1 (fun w ↦ (χ w : ℂ)) := ofRealCLM.contDiff.comp hχ_smooth
  have hg_cont : Continuous fun z ↦ conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 :=
    continuous_iff_continuousAt.2 fun z ↦
      (hχ_c_smooth.contDiffAt.conjWirtingerDeriv_apply (m := 0) (by norm_num) 1).continuousAt
  have hg_supp_eq : ∀ z : ℂ, z ∉ tsupport (fderiv ℝ χ) →
      conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 = 0 := fun z hz ↦ by
    have hf0 : fderiv ℝ χ z = 0 := (notMem_tsupport_iff_eventuallyEq.1 hz).self_of_nhds
    have hfd_c : fderiv ℝ (fun w ↦ (χ w : ℂ)) z = ofRealCLM.comp (fderiv ℝ χ z) :=
      (ofRealCLM.hasFDerivAt.comp z (hχ_smooth.differentiable one_ne_zero z).hasFDerivAt).fderiv
    rw [TauCeti.conjWirtingerDeriv_apply, hfd_c, hf0]; simp
  have h_tsupp_chi : tsupport χ ⊆ U := by
    intro z hz; by_contra hzU
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1
      (notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hzU (hU_supp hm))
    have hconst : ∀ w ∈ ball z δ, χ w = 0 := fun w hw ↦ by
      have h_eq := (convex_ball z δ).is_const_of_fderivWithin_eq_zero
        (hχ_smooth.differentiable one_ne_zero).differentiableOn
        (fun y hy ↦ by rw [fderivWithin_of_isOpen isOpen_ball hy]; exact hδ_sub hy)
        (mem_ball_self hδ) hw
      rw [← h_eq, hχ_zero z hzU]
    exact (notMem_tsupport_iff_eventuallyEq.2
      (Filter.mem_of_superset (ball_mem_nhds z hδ) hconst)) hz
  have hg_meas : AEStronglyMeasurable g volume := by
    have h_ind : g = U.indicator g := by
      ext z; by_cases hz : z ∈ U
      · simp [indicator_of_mem hz]
      · simp [g, indicator_of_notMem hz, hg_supp_eq z fun hm ↦ hz (hU_supp hm)]
    rw [h_ind]
    exact (aestronglyMeasurable_indicator_iff hU.measurableSet).2
      ((hg_cont.continuousOn.mul hh_hol.continuousOn).aestronglyMeasurable hU.measurableSet)
  obtain ⟨β, hβ_meas, hβ_l2loc, hβ_weak, hβ_bot, hβ_int, hβ_le⟩ :=
    hormander_dbar_l2_ereal hu hg_meas hg_bot hg_int
  let χh : ℂ → ℂ := fun z ↦ (χ z : ℂ) * h z
  have hχh_c1 : ContDiff ℝ 1 χh := by
    rw [contDiff_iff_contDiffAt]; intro z; by_cases hzU : z ∈ U
    · exact hχ_c_smooth.contDiffAt.mul
        ((hh_hol.contDiffOn hU).contDiffAt (hU.mem_nhds hzU) |>.restrict_scalars ℝ)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hzU (h_tsupp_chi hm)] with w hw
      simp [χh, hw]
  have hχh_deriv : ∀ z : ℂ, conjWirtingerDeriv χh z 1 = g z := fun z ↦ by
    by_cases hzU : z ∈ U
    · have hc_hd := (hχ_c_smooth.differentiable one_ne_zero z).hasFDerivAt
      have hh_hd := ((hh_hol.differentiableAt (hU.mem_nhds hzU)).hasFDerivAt).restrictScalars ℝ
      have hfd : fderiv ℝ χh z = (χ z : ℂ) • (fderiv ℂ h z).restrictScalars ℝ +
          h z • fderiv ℝ (fun w ↦ (χ w : ℂ)) z := (hc_hd.mul hh_hd).fderiv
      rw [TauCeti.conjWirtingerDeriv_apply, hfd]
      simp only [g, TauCeti.conjWirtingerDeriv_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_restrictScalars', smul_eq_mul]
      have h_hol_c : (fderiv ℂ h z) (I * 1) = I * (fderiv ℂ h z) 1 := by simp
      rw [h_hol_c]; ring_nf; rw [Complex.I_sq]; ring
    · have hev : χh =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        have hnot : z ∉ tsupport χ := fun hm ↦ hzU (h_tsupp_chi hm)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with w hw
        simp [χh, hw]
      have hfd0 : fderiv ℝ χh z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
      rw [TauCeti.conjWirtingerDeriv_apply, hfd0]
      simp [g, hg_supp_eq z fun hm ↦ hzU (hU_supp hm)]
  have hχh_weak : HasWeakConjWirtingerDerivOn volume ⊤ χh g := by
    have h1 := TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := (volume : Measure ℂ))
      (Ω := (⊤ : Opens ℂ)) hχh_c1.contDiffOn
    convert h1 using 1; ext z; exact (hχh_deriv z).symm
  have hf_weak : HasWeakConjWirtingerDerivOn volume ⊤ (fun z ↦ χh z - β z) 0 := by
    convert hχh_weak.sub hβ_weak using 1; ext z; simp [g]
  obtain ⟨f, hf_hol, hf_ae⟩ := hf_weak.exists_differentiableOn_ae_eq
  have hf_entire : Differentiable ℂ f := fun z ↦
    (hf_hol z (mem_univ z)).differentiableAt Filter.univ_mem
  have h_weighted_I :
      ∫ z, ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal) ≤ I_err ^ 2 :=
    hβ_le.trans hg_bound
  have hu_toReal_meas : Measurable (fun z : ℂ ↦ (u z).toReal) :=
    (upperSemicontinuousOn_univ_iff.1 hu.upperSemicontinuousOn).measurable.ereal_toReal
  refine ⟨f, hf_entire, ?_, ?_⟩
  · intro z r hr hr_max hχ1 M_u hM_u_nn hM_u
    have hU_ball : ball z r ⊆ U := fun w hw ↦ by
      by_contra hwU; linarith [hχ_zero w hwU, hχ1 w hw]
    have hβ_hol : DifferentiableOn ℂ (fun w ↦ χh w - f w) (ball z r) :=
      ((hh_hol.mono hU_ball).congr fun w hw ↦ by simp [χh, hχ1 w hw]).sub
        (hf_entire.differentiableOn.mono (subset_univ _))
    have h_eq_ae : β =ᵐ[volume.restrict (ball z r)] fun w ↦ χh w - f w := by
      have hf_ae' : (fun w ↦ χh w - β w) =ᵐ[volume] f := by
        simpa [Measure.restrict_univ] using hf_ae
      filter_upwards [ae_restrict_of_ae hf_ae'] with w hw; linear_combination -hw
    let M_w : ℝ := (3 + 2 * ‖z‖ ^ 2) * M_u
    have hl2_β : IntegrableOn (fun w ↦ ‖β w‖ ^ 2) (ball z r) volume :=
      (hβ_l2loc (closedBall z r) (isCompact_closedBall z r)).mono_set ball_subset_closedBall
    have h_int_eq : ∫ w in ball z r, ‖β w‖ ^ 2 ≤ M_w ^ 2 * I_err ^ 2 := by
      have h_rad : ∀ w ∈ ball z r, 1 + ‖w‖ ^ 2 ≤ 3 + 2 * ‖z‖ ^ 2 := fun w hw ↦ by
        have hwr : ‖w - z‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
        have hw_norm : ‖w‖ ≤ ‖z‖ + r := (norm_le_norm_add_norm_sub' w z).trans (by linarith)
        rcases le_max_iff.1 hr_max with hr1 | hrz
        · have hsq : ‖w‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hw_norm.trans (by linarith)) 2
          nlinarith [sq_nonneg (‖z‖ - 1)]
        · have hsq : ‖w‖ ^ 2 ≤ (4 / 3 * ‖z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hw_norm.trans (by linarith)) 2
          nlinarith [sq_nonneg ‖z‖]
      have hmono : ∫ w in ball z r, ‖β w‖ ^ 2 ≤ ∫ w in ball z r, M_w ^ 2 *
          (‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal)) := by
        refine integral_mono_ae hl2_β (hβ_int.integrableOn.const_mul (M_w ^ 2)) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hβ_bot] with
          w hw hbot
        by_cases hzu : u w = ⊥
        · simp [hbot hzu]
        · have hbw : (1 + ‖w‖ ^ 2) * Real.exp ((2⁻¹ : ℝ) * (u w).toReal) ≤ M_w :=
            mul_le_mul (h_rad w hw) (hM_u w hw hzu) (Real.exp_nonneg _) (by positivity)
          have hbw_sq : (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (u w).toReal ≤ M_w ^ 2 := by
            calc (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (u w).toReal
                = ((1 + ‖w‖ ^ 2) * Real.exp ((2⁻¹ : ℝ) * (u w).toReal)) ^ 2 := by
                  rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
              _ ≤ M_w ^ 2 := pow_le_pow_left₀ (by positivity) hbw 2
          have h1 : 1 ≤ M_w ^ 2 * (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ * Real.exp (-(u w).toReal)) := by
            calc (1 : ℝ) = ((1 + ‖w‖ ^ 2) ^ 2 * Real.exp (u w).toReal) *
                  (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ * Real.exp (-(u w).toReal)) := by
                    rw [Real.exp_neg]
                    field_simp [(by positivity : (1 + ‖w‖ ^ 2) ^ 2 ≠ 0), (Real.exp_pos _).ne']
              _ ≤ M_w ^ 2 * (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ * Real.exp (-(u w).toReal)) :=
                  mul_le_mul_of_nonneg_right hbw_sq (by positivity)
          calc ‖β w‖ ^ 2 = ‖β w‖ ^ 2 * 1 := (mul_one _).symm
            _ ≤ ‖β w‖ ^ 2 * (M_w ^ 2 * (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ * Real.exp (-(u w).toReal))) :=
                mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
            _ = M_w ^ 2 * (‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal)) := by
                rw [div_eq_mul_inv]; ring
      rw [integral_const_mul] at hmono
      have h_sub : ∫ w in ball z r, ‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal) ≤
          I_err ^ 2 :=
        (setIntegral_le_integral hβ_int (ae_of_all _ fun _ ↦ by positivity)).trans h_weighted_I
      exact hmono.trans (mul_le_mul_of_nonneg_left h_sub (sq_nonneg M_w))
    have h_l2_eq : IntegrableOn (fun w ↦ ‖χh w - f w‖ ^ 2) (ball z r) volume ∧
        ∫ w in ball z r, ‖χh w - f w‖ ^ 2 = ∫ w in ball z r, ‖β w‖ ^ 2 :=
      ⟨hl2_β.congr (h_eq_ae.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw]),
        integral_congr_ae (h_eq_ae.symm.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw])⟩
    have hmv := Complex.norm_le_inv_pi_radius_mul_sqrt_l2_of_differentiableOn_ball
      hr hβ_hol h_l2_eq.1
    rw [h_l2_eq.2] at hmv
    have h_sqrt_int : √(∫ w in ball z r, ‖β w‖ ^ 2) ≤ M_w * I_err := by
      calc √(∫ w in ball z r, ‖β w‖ ^ 2) ≤ √((M_w * I_err) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [h_int_eq])
        _ = M_w * I_err := Real.sqrt_sq (by positivity)
    have h_step1 : ‖f z - h z‖ ≤ (3 + 2 * ‖z‖ ^ 2) / (√Real.pi * r) * I_err * M_u := by
      have h_f_sub_h : ‖f z - h z‖ = ‖χh z - f z‖ := by
        rw [← norm_neg (χh z - f z)]; simp [χh, hχ1 z (mem_ball_self hr)]
      calc ‖f z - h z‖ = ‖χh z - f z‖ := h_f_sub_h
        _ ≤ (Real.pi * r ^ 2)⁻¹ * (√(Real.pi * r ^ 2) * √(∫ w in ball z r, ‖β w‖ ^ 2)) := hmv
        _ = (√Real.pi * r)⁻¹ * √(∫ w in ball z r, ‖β w‖ ^ 2) := by
              rw [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hr.le]
              field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne', hr.ne']
              rw [Real.sq_sqrt Real.pi_nonneg]
        _ ≤ (√Real.pi * r)⁻¹ * (M_w * I_err) :=
              mul_le_mul_of_nonneg_left h_sqrt_int (by positivity)
        _ = (3 + 2 * ‖z‖ ^ 2) / (√Real.pi * r) * I_err * M_u := by dsimp only [M_w]; ring
    have h_sqrt_pi_ge : (3 / 2 : ℝ) ≤ √Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_nonneg]; linarith [Real.pi_gt_three]
    have h_div : (3 + 2 * ‖z‖ ^ 2) / (√Real.pi * r) ≤ (2 + 2 * ‖z‖ ^ 2) / r := by
      rw [← div_div]
      refine div_le_div_of_nonneg_right ?_ hr.le
      rw [div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]
      nlinarith [sq_nonneg ‖z‖]
    exact h_step1.trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_div hI_nonneg) hM_u_nn
  · intro z M_h M_u hM_u_nn hM_h hM_u
    obtain ⟨hβ_l1, hβ_bound⟩ := setIntegral_ball_one_norm_le_of_weighted_l2 hu_toReal_meas hβ_meas
      hβ_l2loc hβ_bot hβ_int hI_nonneg h_weighted_I hM_u_nn hM_u
    have hf_l1 : IntegrableOn f (ball z 1) volume :=
      hf_entire.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall z 1) |>.mono_set ball_subset_closedBall
    have hmv := setIntegral_ball_one_eq_pi_smul_of_differentiable hf_entire z
    have h_f_ae : f =ᵐ[volume.restrict (ball z 1)] fun w ↦ χh w - β w := by
      have hf_ae' : f =ᵐ[volume] fun w ↦ χh w - β w := by
        simpa [Measure.restrict_univ] using hf_ae.symm
      exact ae_restrict_of_ae hf_ae'
    have hχh_l1 : IntegrableOn (fun w ↦ ‖χh w‖) (ball z 1) volume :=
      hχh_c1.continuous.norm.continuousOn.integrableOn_compact
        (isCompact_closedBall z 1) |>.mono_set ball_subset_closedBall
    have h_int_f_norm : Real.pi * ‖f z‖ ≤ (∫ w in ball z 1, ‖χh w‖) + ∫ w in ball z 1, ‖β w‖ := by
      have h1 : Real.pi * ‖f z‖ = ‖∫ w in ball z 1, f w‖ := by
        rw [hmv, norm_smul, Real.norm_of_nonneg Real.pi_nonneg]
      have h2 : ‖∫ w in ball z 1, f w‖ ≤ ∫ w in ball z 1, ‖f w‖ :=
        norm_integral_le_integral_norm _
      have h3 : ∫ w in ball z 1, ‖f w‖ = ∫ w in ball z 1, ‖χh w - β w‖ :=
        integral_congr_ae (h_f_ae.mono fun w hw ↦ by dsimp only; rw [hw])
      have h4 : ∫ w in ball z 1, ‖χh w - β w‖ ≤ ∫ w in ball z 1, (‖χh w‖ + ‖β w‖) :=
        integral_mono_ae (hf_l1.norm.congr (h_f_ae.mono fun w hw ↦ by dsimp only; rw [hw]))
          (hχh_l1.add hβ_l1) (ae_of_all _ fun w ↦ norm_sub_le _ _)
      rw [integral_add hχh_l1 hβ_l1] at h4; linarith
    have h_χh_bound : ∫ w in ball z 1, ‖χh w‖ ≤ Real.pi * M_h := by
      have hle : ∫ w in ball z 1, ‖χh w‖ ≤ ∫ _ in ball z 1, M_h := by
        refine setIntegral_mono_on hχh_l1 (integrableOn_const measure_ball_lt_top.ne)
          measurableSet_ball fun w hw ↦ ?_
        have hχ_bd : ‖(χ w : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (hχ_mem w).1]; exact (hχ_mem w).2
        calc ‖(χ w : ℂ) * h w‖ = ‖(χ w : ℂ)‖ * ‖h w‖ := norm_mul _ _
          _ ≤ 1 * M_h := mul_le_mul hχ_bd (hM_h w hw) (norm_nonneg _) zero_le_one
          _ = M_h := one_mul M_h
      have h_vol : (volume (ball z 1)).toReal = Real.pi := by
        rw [Complex.volume_ball]; simp [NNReal.coe_real_pi]
      simpa [setIntegral_const, Measure.real_def, h_vol, smul_eq_mul] using hle
    have h_rhs : Real.pi * (M_h + (2 + 2 * ‖z‖ ^ 2) / √Real.pi * I_err * M_u) =
        Real.pi * M_h + √Real.pi * (2 + 2 * ‖z‖ ^ 2) * I_err * M_u := by
      have hsq : Real.pi * ((2 + 2 * ‖z‖ ^ 2) / √Real.pi * I_err * M_u) =
          √Real.pi * (2 + 2 * ‖z‖ ^ 2) * I_err * M_u := by
        field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']; rw [Real.sq_sqrt Real.pi_nonneg]
      rw [mul_add, hsq]
    exact le_of_mul_le_mul_left (by linarith) Real.pi_pos

/-- Planar gluing-and-correction `∂̄`-approximation method for real-valued subharmonic weights
`u : ℂ → ℝ`, delivering the exact `2 + 2 * ‖z‖ ^ 2` factor in both `(A_1)` and `(A_2)`. -/
theorem dbar_approx_method
    {χ : ℂ → ℝ} (hχ_smooth : ContDiff ℝ 1 χ) (hχ_mem : ∀ z : ℂ, χ z ∈ Set.Icc (0 : ℝ) 1)
    {U : Set ℂ} (hU : IsOpen U) (hχ_zero : ∀ z : ℂ, z ∉ U → χ z = 0)
    (hU_supp : tsupport (fderiv ℝ χ) ⊆ U)
    {h : ℂ → ℂ} (hh_hol : DifferentiableOn ℂ h U)
    {u : ℂ → ℝ} (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {I_err : ℝ} (hI_nonneg : 0 ≤ I_err)
    (hg_int : Integrable (fun z ↦
      ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z‖ ^ 2 *
        Real.exp (-u z)) volume)
    (hg_bound : 2⁻¹ * ∫ z,
      ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z‖ ^ 2 *
        Real.exp (-u z) ≤ I_err ^ 2) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ max 1 (‖z‖ / 3) →
        (∀ w ∈ Metric.ball z r, χ w = 1) →
        ∀ M_u : ℝ, (∀ w ∈ Metric.ball z r, Real.exp ((2⁻¹ : ℝ) * u w) ≤ M_u) →
        ‖f z - h z‖ ≤ (2 + 2 * ‖z‖ ^ 2) / r * I_err * M_u) ∧
      (∀ z : ℂ, ∀ M_h M_u : ℝ,
        (∀ w ∈ Metric.ball z 1, ‖h w‖ ≤ M_h) →
        (∀ w ∈ Metric.ball z 1, Real.exp ((2⁻¹ : ℝ) * u w) ≤ M_u) →
        ‖f z‖ ≤ M_h + (2 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * I_err * M_u) := by
  obtain ⟨f, hf, hA1, hA2⟩ := dbar_approx_method_ereal hχ_smooth hχ_mem hU hχ_zero hU_supp
    hh_hol hu hI_nonneg (ae_of_all _ fun z hbot ↦ absurd hbot (EReal.coe_ne_bot (u z)))
    (by simpa only [EReal.toReal_coe] using hg_int)
    (by simpa only [EReal.toReal_coe] using hg_bound)
  refine ⟨f, hf, ?_, ?_⟩
  · intro z r hr hr_max hχ1 M_u hM_u
    exact hA1 z r hr hr_max hχ1 M_u ((Real.exp_nonneg _).trans (hM_u z (mem_ball_self hr)))
      fun w hw _ ↦ by simpa only [EReal.toReal_coe] using hM_u w hw
  · intro z M_h M_u hM_h hM_u
    exact hA2 z M_h M_u ((Real.exp_nonneg _).trans (hM_u z (mem_ball_self zero_lt_one))) hM_h
      fun w hw _ ↦ by simpa only [EReal.toReal_coe] using hM_u w hw

/-! ### 4. Subharmonic Gluing and the Puncture Lemma -/

/-- Ransford's subharmonic gluing theorem for an open subset `V ⊆ U` of `ℂ`. -/
theorem ransford_gluing_subset
    {U V : Set ℂ} [DecidablePred (· ∈ V)] (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {u v : ℂ → EReal} (hu : IsPlurisubharmonicOn u U) (hv : IsPlurisubharmonicOn v V)
    (hlim : ∀ ζ ∈ U ∩ frontier V, Filter.limsup v (𝓝[V] ζ) ≤ u ζ) :
    IsPlurisubharmonicOn (fun z ↦ if z ∈ V then max (u z) (v z) else u z) U :=
  Complex.isPlurisubharmonicOn_gluing_subset hU hV hVU hu hv hlim

/-- Two-set union form of Ransford's subharmonic gluing lemma on open sets `U, V ⊆ ℂ`. -/
theorem subharmonic_gluing_union
    {U V : Set ℂ} [DecidablePred (· ∈ U)] [DecidablePred (· ∈ V)]
    (hU : IsOpen U) (hV : IsOpen V)
    {u v : ℂ → EReal} (hu : IsPlurisubharmonicOn u U) (hv : IsPlurisubharmonicOn v V)
    (hlim_v : ∀ ζ ∈ U ∩ frontier V, Filter.limsup v (𝓝[V] ζ) ≤ u ζ)
    (hlim_u : ∀ ζ ∈ V ∩ frontier U, Filter.limsup u (𝓝[U] ζ) ≤ v ζ) :
    IsPlurisubharmonicOn
      (fun z ↦ if z ∈ U then (if z ∈ V then max (u z) (v z) else u z) else v z) (U ∪ V) :=
  Complex.isPlurisubharmonicOn_gluing hU hV hu hv hlim_v hlim_u

/-- Explicit numerical constant `c = 3 / 16` appearing in the quantitative Puncture Lemma. -/
noncomputable def punctureConstC : ℝ := 3 / 16

/-- Definitional formula for `punctureConstC`. -/
theorem punctureConstC_def : punctureConstC = 3 / 16 := by
  rw [punctureConstC]

/-- Positivity of the numerical constant `punctureConstC`. -/
theorem punctureConstC_pos : 0 < punctureConstC := by
  rw [punctureConstC_def]; norm_num

/-- The quantitative Puncture Lemma for a locally finite family of pairwise disjoint closed discs
in `ℂ`, producing a globally subharmonic `EReal`-valued modification `v : ℂ → EReal`. -/
theorem puncture_lemma {ι : Type*} {u : ℂ → ℝ} {a : ι → ℂ} {r m : ι → ℝ}
    (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 ≤ m k)
    (hdisj : Pairwise fun j k ↦
      Disjoint (Metric.closedBall (a j) (r j)) (Metric.closedBall (a k) (r k)))
    (hlf : LocallyFinite fun k ↦ Metric.closedBall (a k) (r k))
    (hu_cont : Continuous u) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    (hu_c2 : ∀ k, ContDiffOn ℝ 2 u (Metric.ball (a k) (r k)))
    (hu_lap : ∀ k, ∀ z ∈ Metric.ball (a k) (r k), m k ≤ Δ u z) :
    ∃ v : ℂ → EReal,
      IsPlurisubharmonicOn v Set.univ ∧
      (∀ z : ℂ, (∀ k, z ∉ Metric.ball (a k) (r k)) → v z = (u z : EReal)) ∧
      (∀ k, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Metric.ball (a k) (δ * r k),
        v z ≤ ((sSup (u '' Metric.closedBall (a k) (r k)) -
          punctureConstC * r k ^ 2 * m k * Real.log (1 / δ) : ℝ) : EReal)) := by
  refine ⟨Complex.puncturePotential u a r m, ?_⟩
  rw [punctureConstC_def]
  exact Complex.punctureLemma_of_contDiffOn hr hm hdisj hlf hu_cont hu_psh hu_c2 hu_lap

/-- Finite-family specialization of the quantitative Puncture Lemma. -/
theorem puncture_lemma_fin {ι : Type*} [Finite ι] {u : ℂ → ℝ} {a : ι → ℂ} {r m : ι → ℝ}
    (hr : ∀ k, 0 < r k) (hm : ∀ k, 0 ≤ m k)
    (hdisj : Pairwise fun j k ↦
      Disjoint (Metric.closedBall (a j) (r j)) (Metric.closedBall (a k) (r k)))
    (hu_cont : Continuous u) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    (hu_c2 : ∀ k, ContDiffOn ℝ 2 u (Metric.ball (a k) (r k)))
    (hu_lap : ∀ k, ∀ z ∈ Metric.ball (a k) (r k), m k ≤ Δ u z) :
    ∃ v : ℂ → EReal,
      IsPlurisubharmonicOn v Set.univ ∧
      (∀ z : ℂ, (∀ k, z ∉ Metric.ball (a k) (r k)) → v z = (u z : EReal)) ∧
      (∀ k, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Metric.ball (a k) (δ * r k),
        v z ≤ ((sSup (u '' Metric.closedBall (a k) (r k)) -
          punctureConstC * r k ^ 2 * m k * Real.log (1 / δ) : ℝ) : EReal)) := by
  refine ⟨Complex.puncturePotential u a r m, ?_⟩
  rw [punctureConstC_def]
  exact Complex.punctureLemma_fin_of_contDiffOn hr hm hdisj hu_cont hu_psh hu_c2 hu_lap

/-- Counterexample showing that the Puncture Lemma cannot take real codomain `v : ℂ → ℝ`:
the strictly subharmonic function `u(z) = ‖z‖ ^ 2` on `ball 0 1` satisfies every standing
hypothesis with `Δ u = 4 > 0`, yet for any `c > 0`, no real-valued `v : ℂ → ℝ` satisfies the
logarithmic puncture upper bound on `ball 0 (δ * 1)` for all `δ ∈ (0, 1)`. -/
theorem puncture_lemma_real_codomain_disproof :
    let u : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2
    Continuous u ∧
      IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ ∧
      ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, Δ u z = 4) ∧
      ∀ c : ℝ, 0 < c → ¬ ∃ v : ℂ → ℝ,
        ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Metric.ball (0 : ℂ) (δ * 1),
          v z ≤ sSup (u '' Metric.closedBall (0 : ℂ) 1) -
            c * (1 : ℝ) ^ 2 * 4 * Real.log (1 / δ) := by
  intro u
  have hu_c2 : ContDiff ℝ 2 u := contDiff_norm_sq ℝ
  have hu_lap : ∀ z : ℂ, Δ u z = 4 := fun z ↦ by
    rw [TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]; norm_num
  have hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ :=
    (Complex.isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn
      isOpen_univ hu_c2.contDiffOn).2
      fun z _ ↦ by rw [hu_lap z]; norm_num
  refine ⟨hu_c2.continuous, hu_psh, hu_c2.contDiffOn, fun z _ ↦ hu_lap z, ?_⟩
  rintro c hc ⟨v, hv⟩
  set M : ℝ := sSup (u '' Metric.closedBall (0 : ℂ) 1)
  set t : ℝ := max 1 ((M - v 0 + 1) / (4 * c))
  have ht1 : 1 ≤ t := le_max_left _ _
  set δ : ℝ := Real.exp (-t)
  have hδ_pos : 0 < δ := Real.exp_pos (-t)
  have hδ_lt : δ < 1 := by rw [← Real.exp_zero]; exact Real.exp_strictMono (by linarith)
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (δ * 1) := by simpa using hδ_pos
  have hbound := hv δ ⟨hδ_pos, hδ_lt⟩ 0 h0_mem
  have hlog : Real.log (1 / δ) = t := by rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  rw [hlog] at hbound
  have hmul : M - v 0 + 1 ≤ 4 * c * t := by
    have h := (div_le_iff₀ (by linarith : 0 < 4 * c)).1 (le_max_right 1 ((M - v 0 + 1) / (4 * c)))
    linarith
  linarith

/-! ### 5. Conformal Map Estimates -/

/-- Warschawski's near-circle Riemann map estimate under the standard normalization
`(deriv h 0).im = 0` and `0 < (deriv h 0).re`. -/
theorem warschawski_near_circle {G : Set ℂ} {h : ℂ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hGo : IsOpen G) (hGsc : IsSimplyConnected G) (h0G : (0 : ℂ) ∈ G)
    (hfr : frontier G ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε))
    (hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_bij : Set.BijOn h (Metric.ball 0 1) G) (hh0 : h 0 = 0)
    (hhd_im : (deriv h 0).im = 0) (hhd_re : 0 < (deriv h 0).re)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖h z - z‖ ≤ r * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r) / (1 - r))) :=
  Complex.norm_sub_id_le_of_frontier_subset_annulus hε hGo hGsc h0G hfr hh_diff hh_bij hh0
    hhd_im hhd_re hr hz

/-- Counterexample showing that replacing the normalization `h'(0) > 0` by `arg(h'(0)) > 0`
falsifies Warschawski's near-circle estimate: the rotation `h(z) = I * z` on `ball 0 1` satisfies
`0 < Complex.arg (deriv h 0)` and violates the bound at `z = 1 / 2` for every
`ε ∈ (0, 1 / 10]`. -/
theorem warschawski_arg_pos_disproof :
    let h : ℂ → ℂ := fun z ↦ Complex.I * z
    let G : Set ℂ := Metric.ball 0 1
    IsOpen G ∧ IsSimplyConnected G ∧ (0 : ℂ) ∈ G ∧
      (∀ ε > 0, frontier G ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε)) ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ Set.BijOn h (Metric.ball 0 1) G ∧
      h 0 = 0 ∧ 0 < Complex.arg (deriv h 0) ∧
      ‖h (1 / 2) - 1 / 2‖ = Real.sqrt 2 / 2 ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 10),
        (1 / 2 : ℝ) * ε * Real.exp ε *
          (1 + 2 / Real.pi * Real.log ((1 + 1 / 2) / (1 - 1 / 2))) < ‖h (1 / 2) - 1 / 2‖ :=
  Complex.warschawski_arg_pos_counterexample

/-- Quantitative inverse Riemann map estimate on near-circle simply connected domains under the
normalization `(deriv h 0).im = 0` and `0 < (deriv h 0).re`. -/
theorem riemann_inverse_approx {G : Set ℂ} {h : ℂ → ℂ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-2)))
    (hGo : IsOpen G) (hGsc : IsSimplyConnected G) (h0G : (0 : ℂ) ∈ G)
    (hfr : frontier G ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε))
    (hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_bij : Set.BijOn h (Metric.ball 0 1) G) (hh0 : h 0 = 0)
    (hhd_im : (deriv h 0).im = 0) (hhd_re : 0 < (deriv h 0).re)
    {z : ℂ} (hz : ‖z‖ < 1 - 3 * ε * Real.log (1 / ε)) :
    z ∈ G ∧ ‖Function.invFunOn h (Metric.ball 0 1) z - z‖ < 3 * ε * Real.log (1 / ε) :=
  Complex.norm_invFun_sub_id_lt_of_frontier_subset_annulus hε hGo hGsc h0G hfr hh_diff hh_bij hh0
    hhd_im hhd_re hz

/-- Rotated inverse Riemann map estimate on near-circle simply connected domains without fixing
the argument of `deriv h 0`. -/
theorem riemann_inverse_approx_rotated {G : Set ℂ} {h : ℂ → ℂ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-2)))
    (hGo : IsOpen G) (hGsc : IsSimplyConnected G) (h0G : (0 : ℂ) ∈ G)
    (hfr : frontier G ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε))
    (hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_bij : Set.BijOn h (Metric.ball 0 1) G) (hh0 : h 0 = 0)
    {z : ℂ} (hz : ‖z‖ < 1 - 3 * ε * Real.log (1 / ε)) :
    z ∈ G ∧
      ‖Function.invFunOn h (Metric.ball 0 1) z -
        ((deriv h 0)⁻¹ * (‖deriv h 0‖ : ℂ)) * z‖ < 3 * ε * Real.log (1 / ε) :=
  Complex.norm_invFun_sub_unit_mul_id_lt_of_frontier_subset_annulus hε hGo hGsc h0G hfr hh_diff
    hh_bij hh0 hz

end Papers.arxiv_2511_23343
