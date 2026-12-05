module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16306.ProbabilityFlow
public import Papers.arxiv_2508_16306.ScoreLaplacianBounds

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2508_16306.MomentDerivIntegrability

/-!
# Telescoping Potentials and Per-Interval Discretization Bound (`arXiv:2508.16306v1`)

This module defines the telescoping potential functions `R(t)` and `R₁(t)`, establishes their
inverse-variance upper bounds (`R(t) ≤ (2 d² + 5 d) / (1 - e^{-2t})²` and
`R₁(t) ≤ (5 d²) / (8 (1 - e^{-2t}))`), and proves the literal per-interval rescaled discretization
error bound (`Lemma A.18`, with the exact `e^{h'_k}` and `e^{h'_k} - 1` factors) together with its
companion `e^{2 h'_k}` bound, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.discretizationPotentialR`,
  `Papers.arxiv_2508_16306.discretizationPotentialR1`,
  `Papers.arxiv_2508_16306.discretizationPotentialR_le_sharp`,
  `Papers.arxiv_2508_16306.discretizationPotentialR_le`,
  `Papers.arxiv_2508_16306.discretizationPotentialR1_le`: telescoping potential functionals and
  their inverse-variance bounds.
* `Papers.arxiv_2508_16306.rescaled_discretization_error_bound`: literal `Lemma A.18` with exact
  `e^{h'_k}` and `e^{h'_k} - 1` factors.
* `Papers.arxiv_2508_16306.rescaled_discretization_error_bound_exp_two`: companion `e^{2 h'_k}`
  per-interval discretization bound derived from the same integration-by-parts estimate.

## Source correspondence

* `main.tex`, Lemma A.18 (,
  lines 960–993) and Section A.4 (lines 1106, 1116).

## Formalization Notes

None (literal Lemma A.18 holds uniformly without modifying the `e^{h'_k}` factors).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff Filter
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Private Grid, Derivative, and Variance-Integral Helpers -/

private lemma twoStepSize_eq_sub (t : ℕ → ℝ) (k : ℕ) :
    twoStepSize t k = t k - t (k - 2) := by
  simp only [twoStepSize_apply, stepSize_apply, Nat.sub_sub]
  ring

private lemma grid_t_pos {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T) :
    ∀ j, j ≤ K + 1 → 0 < t j
  | 0, _ => by rw [hg.t_zero]; exact hg.delta_pos
  | j + 1, hj => (grid_t_pos hg j (by omega)).trans (hg.strict_mono j (by omega))

private lemma grid_t_sub_two_lt {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    t (k - 2) < t k := by
  have h1 : t (k - 2) < t (k - 1) := by
    have heq : k - 2 + 1 = k - 1 := by omega
    rw [← heq]
    exact hg.strict_mono (k - 2) (by omega)
  have h2 : t (k - 1) < t k := by
    have heq : k - 1 + 1 = k := by omega
    rw [← heq]
    exact hg.strict_mono (k - 1) (by omega)
  exact h1.trans h2

private lemma continuousOn_rescaledVariance (S : Set ℝ) : ContinuousOn rescaledVariance S := by
  have hrew : rescaledVariance = fun u : ℝ ↦ Real.exp (2 * u) - 1 :=
    funext rescaledVariance_def
  rw [hrew]
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
    continuous_const).continuousOn

private lemma deriv_rescaledScore_sq_nonpos_local {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) t ≤ 0 := by
  rw [(hasDerivAt_integral_norm_rescaledScore_sq pData ht).deriv]
  have hint_nn : 0 ≤ ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : 0 < Real.exp (2 * t) := Real.exp_pos _
  nlinarith

private lemma exp_neg_two_mul_integral_exp_two_le {t_a t_b : ℝ} (hab : t_a ≤ t_b) :
    Real.exp (-2 * t_a) * ∫ u in t_a..t_b, Real.exp (2 * u) ≤
      Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1) := by
  have hint : IntervalIntegrable (fun u ↦ Real.exp (2 * u)) volume t_a t_b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hderiv : ∀ u ∈ uIcc t_a t_b,
      HasDerivAt (fun s ↦ 2⁻¹ * Real.exp (2 * s)) (Real.exp (2 * u)) u := fun u _ ↦ by
    have h1 := ((hasDerivAt_id u).const_mul (2 : ℝ)).exp.const_mul (2⁻¹ : ℝ)
    refine h1.congr_deriv ?_
    simp [mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsplit : Real.exp (-2 * t_a) * (2⁻¹ * Real.exp (2 * t_b) - 2⁻¹ * Real.exp (2 * t_a)) =
      2⁻¹ * (Real.exp (t_b - t_a) + 1) * (Real.exp (t_b - t_a) - 1) := by
    have h1 : Real.exp (-2 * t_a) * Real.exp (2 * t_b) =
        Real.exp (t_b - t_a) * Real.exp (t_b - t_a) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (-2 * t_a) * Real.exp (2 * t_a) = 1 := by
      rw [← Real.exp_add, show -2 * t_a + 2 * t_a = 0 by ring, Real.exp_zero]
    linear_combination 2⁻¹ * h1 - 2⁻¹ * h2
  rw [hsplit]
  have h1 : (1 : ℝ) ≤ Real.exp (t_b - t_a) := Real.one_le_exp (sub_nonneg.mpr hab)
  have hm1_nn : 0 ≤ Real.exp (t_b - t_a) - 1 := sub_nonneg.mpr h1
  nlinarith

private lemma intervalIntegrable_exp_two_mul {f : ℝ → ℝ} {t_a t_b : ℝ} (hab : t_a ≤ t_b)
    (hf : IntervalIntegrable f volume t_a t_b) :
    IntervalIntegrable (fun u ↦ Real.exp (2 * u) * f u) volume t_a t_b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf ⊢
  have hm : AEStronglyMeasurable (fun u ↦ Real.exp (2 * u) * f u)
      (volume.restrict (Ioc t_a t_b)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  refine (hf.norm.const_mul (Real.exp (2 * t_b))).mono' hm ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hu.2])) (norm_nonneg _)

/-! ### Telescoping Potentials `R(t)` and `R₁(t)` -/

/-- Primary telescoping potential
`R(t) = (1/2) e^{4t} ((10/13) E_{q_t}[‖∇ s_r(t, z)‖_F²] + E_{q_t}[‖s_r(t, z)‖⁴])`
(`main.tex`, line 1106). -/
def discretizationPotentialR {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) : ℝ :=
  2⁻¹ * Real.exp (4 * t) *
    ((10 / 13 : ℝ) * ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t +
      ∫ z, ‖rescaledScore pData t z‖ ^ 4 ∂rescaledMarginal pData t)

theorem discretizationPotentialR_def {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    discretizationPotentialR pData t =
      2⁻¹ * Real.exp (4 * t) *
        ((10 / 13 : ℝ) * ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t +
          ∫ z, ‖rescaledScore pData t z‖ ^ 4 ∂rescaledMarginal pData t) := by
  rfl

theorem discretizationPotentialR_nonneg {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    0 ≤ discretizationPotentialR pData t := by
  rw [discretizationPotentialR_def]
  have h1 : 0 ≤ ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ z, ‖rescaledScore pData t z‖ ^ 4 ∂rescaledMarginal pData t :=
    integral_nonneg fun _ ↦ by positivity
  positivity

/-- Secondary telescoping potential
`R₁(t) = (5 d / 8) e^{2t} E_{q_t}[‖s_r(t, z)‖²]` (`main.tex`, line 1106). -/
def discretizationPotentialR1 {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) : ℝ :=
  (5 * (d : ℝ) / 8) * Real.exp (2 * t) *
    ∫ z, ‖rescaledScore pData t z‖ ^ 2 ∂rescaledMarginal pData t

theorem discretizationPotentialR1_def {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    discretizationPotentialR1 pData t =
      (5 * (d : ℝ) / 8) * Real.exp (2 * t) *
        ∫ z, ‖rescaledScore pData t z‖ ^ 2 ∂rescaledMarginal pData t := by
  rfl

theorem discretizationPotentialR1_nonneg {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    0 ≤ discretizationPotentialR1 pData t := by
  rw [discretizationPotentialR1_def]
  have h1 : 0 ≤ ∫ z, ‖rescaledScore pData t z‖ ^ 2 ∂rescaledMarginal pData t :=
    integral_nonneg fun _ ↦ sq_nonneg _
  positivity

/-- Sharp upper bound `R(t) ≤ (d² + (36/13) d) / (2 (1 - e^{-2t})²)` (`main.tex`, line 1116). -/
theorem discretizationPotentialR_le_sharp {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    discretizationPotentialR pData t ≤
      ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) / (2 * ouVariance t ^ 2) := by
  rw [discretizationPotentialR_def]
  have hc := combined_integral_frob_rescaledScoreJacobian_sq_add_pow_four_le pData ht
  have hv_pos := rescaledVariance_pos ht
  have hou_pos := ouVariance_pos ht
  have hdiv : Real.exp (4 * t) / rescaledVariance t ^ 2 = (ouVariance t ^ 2)⁻¹ := by
    rw [rescaledVariance_eq_exp_mul_ouVariance t, mul_pow]
    have hexp4 : (Real.exp (2 * t)) ^ 2 = Real.exp (4 * t) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp4]
    field_simp [(Real.exp_pos (4 * t)).ne', hou_pos.ne']
  calc 2⁻¹ * Real.exp (4 * t) * _
      ≤ 2⁻¹ * Real.exp (4 * t) *
          (((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) / rescaledVariance t ^ 2) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2⁻¹ * (Real.exp (4 * t) / rescaledVariance t ^ 2) *
          ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) := by ring
    _ = 2⁻¹ * (ouVariance t ^ 2)⁻¹ * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) := by rw [hdiv]
    _ = ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) / (2 * ouVariance t ^ 2) := by ring

/-- Paper-form upper bound `R(t) ≤ (2 d² + 5 d) / (1 - e^{-2t})²` (`main.tex`, line 1116). -/
theorem discretizationPotentialR_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    discretizationPotentialR pData t ≤
      (2 * (d : ℝ) ^ 2 + 5 * d) / ouVariance t ^ 2 := by
  refine (discretizationPotentialR_le_sharp pData ht).trans ?_
  have hou_pos := ouVariance_pos ht
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [sq_pos_of_pos hou_pos]

/-- Upper bound `R₁(t) ≤ (5 d²) / (8 (1 - e^{-2t}))` (`main.tex`, line 1116). -/
theorem discretizationPotentialR1_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    discretizationPotentialR1 pData t ≤ (5 * (d : ℝ) ^ 2) / (8 * ouVariance t) := by
  rw [discretizationPotentialR1_def]
  have hs := integral_norm_rescaledScore_sq_le pData ht
  have hou_pos := ouVariance_pos ht
  have hdiv : Real.exp (2 * t) / rescaledVariance t = (ouVariance t)⁻¹ := by
    rw [rescaledVariance_eq_exp_mul_ouVariance t]
    field_simp [(Real.exp_pos (2 * t)).ne', hou_pos.ne']
  calc (5 * (d : ℝ) / 8) * Real.exp (2 * t) *
        ∫ z, ‖rescaledScore pData t z‖ ^ 2 ∂rescaledMarginal pData t
      ≤ (5 * (d : ℝ) / 8) * Real.exp (2 * t) * ((d : ℝ) / rescaledVariance t) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (5 * (d : ℝ) ^ 2 / 8) * (Real.exp (2 * t) / rescaledVariance t) := by ring
    _ = (5 * (d : ℝ) ^ 2 / 8) * (ouVariance t)⁻¹ := by rw [hdiv]
    _ = (5 * (d : ℝ) ^ 2) / (8 * ouVariance t) := by ring

/-! ### Private Interval-Integral Decomposition Helpers for Lemma A.18 -/

private lemma integral_T1_bound {d : ℕ} (hd : 1 ≤ d) {t_a t_b : ℝ} (ht_a : 0 < t_a)
    (hlt : t_a < t_b) :
    let T₁ : ℝ → ℝ := fun u ↦
      (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13) *
        (Real.exp (8 * u) / rescaledVariance u ^ 3)
    IntervalIntegrable T₁ volume t_a t_b ∧
      Real.exp (-2 * t_a) * ∫ u in t_a..t_b, T₁ u ≤
        (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13) *
          (Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1) / ouVariance t_a ^ 3) := by
  intro T₁
  have hou_a : 0 < ouVariance t_a := ouVariance_pos ht_a
  have hT₁_cont : ContinuousOn T₁ (Icc t_a t_b) :=
    continuousOn_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.div
      ((continuousOn_rescaledVariance (Icc t_a t_b)).pow 3)
      fun u hu ↦ pow_ne_zero 3 (rescaledVariance_pos (ht_a.trans_le hu.1)).ne')
  have hT₁_int : IntervalIntegrable T₁ volume t_a t_b := by
    rw [← uIcc_of_le hlt.le] at hT₁_cont; exact hT₁_cont.intervalIntegrable
  refine ⟨hT₁_int, ?_⟩
  have hint_exp : IntervalIntegrable (fun u ↦ Real.exp (2 * u)) volume t_a t_b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun u ↦ (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13 /
      ouVariance t_a ^ 3) * Real.exp (2 * u)) volume t_a t_b := hint_exp.const_mul _
  have hCd_nn : 0 ≤ laplacianConstant d := (laplacianConstant_pos hd).le
  have hpt1 : ∀ u ∈ Icc t_a t_b, T₁ u ≤ (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13 /
      ouVariance t_a ^ 3) * Real.exp (2 * u) := fun u hu ↦ by
    have hu_pos : 0 < u := ht_a.trans_le hu.1
    have hou_u : 0 < ouVariance u := ouVariance_pos hu_pos
    have hou_mono : ouVariance t_a ≤ ouVariance u := by
      rw [ouVariance_def, ouVariance_def]
      linarith [Real.exp_le_exp.mpr (by linarith [hu.1] : -2 * u ≤ -2 * t_a)]
    have hrew : Real.exp (8 * u) / rescaledVariance u ^ 3 =
        Real.exp (2 * u) / ouVariance u ^ 3 := by
      rw [rescaledVariance_eq_exp_mul_ouVariance u, mul_pow]
      have hexp8 : (Real.exp (2 * u)) ^ 3 * Real.exp (2 * u) = Real.exp (8 * u) := by
        rw [pow_three, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [← hexp8]
      field_simp [(Real.exp_pos (2 * u)).ne', hou_u.ne']
    dsimp only [T₁]
    rw [hrew]
    have hdiv : Real.exp (2 * u) / ouVariance u ^ 3 ≤ Real.exp (2 * u) / ouVariance t_a ^ 3 :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos hou_a 3)
        (pow_le_pow_left₀ hou_a.le hou_mono 3)
    calc (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13) * (Real.exp (2 * u) / ouVariance u ^ 3)
        ≤ (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13) *
            (Real.exp (2 * u) / ouVariance t_a ^ 3) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13 / ouVariance t_a ^ 3) *
            Real.exp (2 * u) := by ring
  have hmono : ∫ u in t_a..t_b, T₁ u ≤ (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13 /
      ouVariance t_a ^ 3) * ∫ u in t_a..t_b, Real.exp (2 * u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hlt.le hT₁_int hint_rhs hpt1
  have hexp_bd := exp_neg_two_mul_integral_exp_two_le hlt.le
  calc Real.exp (-2 * t_a) * ∫ u in t_a..t_b, T₁ u
      ≤ Real.exp (-2 * t_a) * ((10 * laplacianConstant d * (d : ℝ) ^ 2 / 13 /
          ouVariance t_a ^ 3) * ∫ u in t_a..t_b, Real.exp (2 * u)) :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
    _ = (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13 / ouVariance t_a ^ 3) *
          (Real.exp (-2 * t_a) * ∫ u in t_a..t_b, Real.exp (2 * u)) := by ring
    _ ≤ (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13 / ouVariance t_a ^ 3) *
          (Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1)) :=
        mul_le_mul_of_nonneg_left hexp_bd (by positivity)
    _ = (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13) *
          (Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1) / ouVariance t_a ^ 3) := by ring

private lemma integral_T2_bound {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t_a t_b : ℝ} (ht_a : 0 < t_a) (hlt : t_a < t_b) :
    let g₂ : ℝ → ℝ := fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ
    let T₂ : ℝ → ℝ := fun u ↦
      (5 * (d : ℝ) / (4 * ouVariance t_a)) * -(Real.exp (4 * u) * deriv g₂ u)
    IntervalIntegrable T₂ volume t_a t_b ∧
      Real.exp (-2 * t_a) * ∫ u in t_a..t_b, T₂ u ≤
        (2 / ouVariance t_a) *
            (-Real.exp (2 * (t_b - t_a)) * discretizationPotentialR1 pData t_b +
              discretizationPotentialR1 pData t_a) +
          (5 * (d : ℝ) ^ 2) *
            (Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1) / ouVariance t_a ^ 2) := by
  intro g₂ T₂
  have hou_a : 0 < ouVariance t_a := ouVariance_pos ht_a
  have hint_d2_base := (intervalIntegrable_deriv_moments pData ht_a hlt.le).1
  have hint_d2 : IntervalIntegrable (fun u ↦ Real.exp (4 * u) * deriv g₂ u) volume t_a t_b := by
    refine (intervalIntegrable_exp_two_mul hlt.le hint_d2_base).congr (fun u _ ↦ ?_)
    have hexp : Real.exp (2 * u) * Real.exp (2 * u) = Real.exp (4 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination deriv g₂ u * hexp
  have hT₂_int : IntervalIntegrable T₂ volume t_a t_b :=
    (hint_d2.neg).const_mul (5 * (d : ℝ) / (4 * ouVariance t_a))
  refine ⟨hT₂_int, ?_⟩
  have hg₂_deriv : ∀ u, 0 < u → HasDerivAt g₂
      (-2 * Real.exp (2 * u) * ∫ z, ‖rescaledScoreJacobian pData u z‖ ^ 2
        ∂rescaledMarginal pData u) u :=
    fun u hu ↦ hasDerivAt_integral_norm_rescaledScore_sq pData hu
  have hg₂_cont : ContinuousOn g₂ (Icc t_a t_b) := fun u hu ↦
    (hg₂_deriv u (ht_a.trans_le hu.1)).continuousAt.continuousWithinAt
  have hcont_g2e : ContinuousOn (fun u ↦ 4 * Real.exp (4 * u) * g₂ u) (Icc t_a t_b) :=
    (continuousOn_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hg₂_cont
  have hint_g2e : IntervalIntegrable (fun u ↦ 4 * Real.exp (4 * u) * g₂ u) volume t_a t_b := by
    rw [← uIcc_of_le hlt.le] at hcont_g2e; exact hcont_g2e.intervalIntegrable
  have hftc2 : ∫ u in t_a..t_b, (4 * Real.exp (4 * u) * g₂ u + Real.exp (4 * u) * deriv g₂ u) =
      Real.exp (4 * t_b) * g₂ t_b - Real.exp (4 * t_a) * g₂ t_a := by
    have hsum : IntervalIntegrable (fun u ↦ 4 * Real.exp (4 * u) * g₂ u +
        Real.exp (4 * u) * deriv g₂ u) volume t_a t_b := hint_g2e.add hint_d2
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ Real.exp (4 * u) * g₂ u) (fun u hu ↦ ?_) hsum
    rw [uIcc_of_le hlt.le] at hu
    have hu_pos : 0 < u := ht_a.trans_le hu.1
    have hd_exp : HasDerivAt (fun s ↦ Real.exp (4 * s)) (4 * Real.exp (4 * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (4 : ℝ)).exp
    exact (hd_exp.mul (hg₂_deriv u hu_pos).differentiableAt.hasDerivAt).congr_deriv (by ring)
  rw [intervalIntegral.integral_add hint_g2e hint_d2] at hftc2
  have hneg_d2_eq : ∫ u in t_a..t_b, -(Real.exp (4 * u) * deriv g₂ u) =
      -(Real.exp (4 * t_b) * g₂ t_b - Real.exp (4 * t_a) * g₂ t_a) +
        ∫ u in t_a..t_b, 4 * Real.exp (4 * u) * g₂ u := by
    rw [intervalIntegral.integral_neg]
    linarith
  have hint_exp : IntervalIntegrable (fun u ↦ Real.exp (2 * u)) volume t_a t_b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun u ↦ (4 * (d : ℝ) / ouVariance t_a) * Real.exp (2 * u))
      volume t_a t_b := hint_exp.const_mul _
  have hg2_rem : Real.exp (-2 * t_a) * ∫ u in t_a..t_b, 4 * Real.exp (4 * u) * g₂ u ≤
      (4 * (d : ℝ) / ouVariance t_a) *
        (Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1)) := by
    have hpt : ∀ u ∈ Icc t_a t_b, 4 * Real.exp (4 * u) * g₂ u ≤
        (4 * (d : ℝ) / ouVariance t_a) * Real.exp (2 * u) := fun u hu ↦ by
      have hu_pos : 0 < u := ht_a.trans_le hu.1
      have hou_u : 0 < ouVariance u := ouVariance_pos hu_pos
      have hou_mono : ouVariance t_a ≤ ouVariance u := by
        rw [ouVariance_def, ouVariance_def]
        linarith [Real.exp_le_exp.mpr (by linarith [hu.1] : -2 * u ≤ -2 * t_a)]
      have hsq := integral_norm_rescaledScore_sq_le pData hu_pos
      have hrew : Real.exp (4 * u) / rescaledVariance u = Real.exp (2 * u) / ouVariance u := by
        rw [rescaledVariance_eq_exp_mul_ouVariance u]
        have hexp4 : Real.exp (2 * u) * Real.exp (2 * u) = Real.exp (4 * u) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hexp4]
        field_simp [(Real.exp_pos (2 * u)).ne', hou_u.ne']
      have hdiv : Real.exp (2 * u) / ouVariance u ≤ Real.exp (2 * u) / ouVariance t_a :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hou_a hou_mono
      calc 4 * Real.exp (4 * u) * g₂ u
          ≤ 4 * Real.exp (4 * u) * ((d : ℝ) / rescaledVariance u) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 * (d : ℝ) * (Real.exp (2 * u) / ouVariance u) := by rw [← hrew]; ring
        _ ≤ 4 * (d : ℝ) * (Real.exp (2 * u) / ouVariance t_a) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (4 * (d : ℝ) / ouVariance t_a) * Real.exp (2 * u) := by ring
    have hmono := intervalIntegral.integral_mono_on hlt.le hint_g2e hint_rhs hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    calc Real.exp (-2 * t_a) * ∫ u in t_a..t_b, 4 * Real.exp (4 * u) * g₂ u
        ≤ Real.exp (-2 * t_a) * ((4 * (d : ℝ) / ouVariance t_a) *
            ∫ u in t_a..t_b, Real.exp (2 * u)) :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ = (4 * (d : ℝ) / ouVariance t_a) *
            (Real.exp (-2 * t_a) * ∫ u in t_a..t_b, Real.exp (2 * u)) := by ring
      _ ≤ (4 * (d : ℝ) / ouVariance t_a) *
            (Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1)) :=
          mul_le_mul_of_nonneg_left (exp_neg_two_mul_integral_exp_two_le hlt.le) (by positivity)
  have hrew_T₂ : ∫ u in t_a..t_b, T₂ u =
      (5 * (d : ℝ) / (4 * ouVariance t_a)) * ∫ u in t_a..t_b, -(Real.exp (4 * u) * deriv g₂ u) :=
    intervalIntegral.integral_const_mul _ _
  have hbd_eq : Real.exp (-2 * t_a) * ((5 * (d : ℝ) / (4 * ouVariance t_a)) *
      -(Real.exp (4 * t_b) * g₂ t_b - Real.exp (4 * t_a) * g₂ t_a)) =
      (2 / ouVariance t_a) *
        (-Real.exp (2 * (t_b - t_a)) * discretizationPotentialR1 pData t_b +
          discretizationPotentialR1 pData t_a) := by
    rw [discretizationPotentialR1_def, discretizationPotentialR1_def]
    have h1 : Real.exp (-2 * t_a) * Real.exp (4 * t_b) =
        Real.exp (2 * (t_b - t_a)) * Real.exp (2 * t_b) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-2 * t_a) * Real.exp (4 * t_a) = Real.exp (2 * t_a) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1' : Real.exp (-2 * t_a) * (5 * (d : ℝ) / (4 * ouVariance t_a) *
        (Real.exp (4 * t_b) * g₂ t_b)) =
        (2 / ouVariance t_a) * (Real.exp (2 * (t_b - t_a)) *
          (5 * (d : ℝ) / 8 * Real.exp (2 * t_b) * g₂ t_b)) := by
      have hou_ne := hou_a.ne'
      calc Real.exp (-2 * t_a) * (5 * (d : ℝ) / (4 * ouVariance t_a) *
              (Real.exp (4 * t_b) * g₂ t_b))
          = (5 * (d : ℝ) / (4 * ouVariance t_a)) *
              (Real.exp (-2 * t_a) * Real.exp (4 * t_b)) * g₂ t_b := by ring
        _ = (5 * (d : ℝ) / (4 * ouVariance t_a)) *
              (Real.exp (2 * (t_b - t_a)) * Real.exp (2 * t_b)) * g₂ t_b := by rw [h1]
        _ = (2 / ouVariance t_a) * (Real.exp (2 * (t_b - t_a)) *
              (5 * (d : ℝ) / 8 * Real.exp (2 * t_b) * g₂ t_b)) := by
            field_simp [hou_ne]; ring
    have h2' : Real.exp (-2 * t_a) * (5 * (d : ℝ) / (4 * ouVariance t_a) *
        (Real.exp (4 * t_a) * g₂ t_a)) =
        (2 / ouVariance t_a) * (5 * (d : ℝ) / 8 * Real.exp (2 * t_a) * g₂ t_a) := by
      have hou_ne := hou_a.ne'
      calc Real.exp (-2 * t_a) * (5 * (d : ℝ) / (4 * ouVariance t_a) *
              (Real.exp (4 * t_a) * g₂ t_a))
          = (5 * (d : ℝ) / (4 * ouVariance t_a)) *
              (Real.exp (-2 * t_a) * Real.exp (4 * t_a)) * g₂ t_a := by ring
        _ = (5 * (d : ℝ) / (4 * ouVariance t_a)) * Real.exp (2 * t_a) * g₂ t_a := by rw [h2]
        _ = (2 / ouVariance t_a) * (5 * (d : ℝ) / 8 * Real.exp (2 * t_a) * g₂ t_a) := by
            field_simp [hou_ne]; ring
    dsimp only [g₂] at h1' h2' ⊢
    linarith
  have hrem_mul := mul_le_mul_of_nonneg_left hg2_rem
    (by positivity : 0 ≤ 5 * (d : ℝ) / (4 * ouVariance t_a))
  have hrem_alg : (5 * (d : ℝ) / (4 * ouVariance t_a)) *
      ((4 * (d : ℝ) / ouVariance t_a) * (Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1))) =
      (5 * (d : ℝ) ^ 2) *
        (Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1) / ouVariance t_a ^ 2) := by
    field_simp [hou_a.ne']
  rw [hrew_T₂, hneg_d2_eq]
  linarith

private lemma integral_T34_bound {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t_a t_b : ℝ} (ht_a : 0 < t_a) (hlt : t_a < t_b) :
    let gJ : ℝ → ℝ := fun τ ↦ ∫ z, ‖rescaledScoreJacobian pData τ z‖ ^ 2 ∂rescaledMarginal pData τ
    let g₄_raw : ℝ → ℝ := fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ
    let T₃₄ : ℝ → ℝ := fun u ↦ -Real.exp (6 * u) * ((10 / 13 : ℝ) * deriv gJ u + deriv g₄_raw u)
    IntervalIntegrable T₃₄ volume t_a t_b ∧
      Real.exp (-2 * t_a) * ∫ u in t_a..t_b, T₃₄ u ≤
        2 * (-Real.exp (2 * (t_b - t_a)) * discretizationPotentialR pData t_b +
              discretizationPotentialR pData t_a) +
          (6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d)) *
            (Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1) / ouVariance t_a ^ 2) := by
  intro gJ g₄_raw T₃₄
  let g₄ : ℝ → ℝ := fun τ ↦ (10 / 13 : ℝ) * gJ τ + g₄_raw τ
  have hou_a : 0 < ouVariance t_a := ouVariance_pos ht_a
  obtain ⟨_, hint_dJ_base, hint_d4_base⟩ := intervalIntegrable_deriv_moments pData ht_a hlt.le
  have hint_dJ : IntervalIntegrable (fun u ↦ Real.exp (6 * u) * deriv gJ u) volume t_a t_b := by
    refine (intervalIntegrable_exp_two_mul hlt.le hint_dJ_base).congr (fun u _ ↦ ?_)
    have hexp : Real.exp (2 * u) * Real.exp (4 * u) = Real.exp (6 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination deriv gJ u * hexp
  have hint_d4 : IntervalIntegrable (fun u ↦ Real.exp (6 * u) * deriv g₄_raw u)
      volume t_a t_b := by
    refine (intervalIntegrable_exp_two_mul hlt.le hint_d4_base).congr (fun u _ ↦ ?_)
    have hexp : Real.exp (2 * u) * Real.exp (4 * u) = Real.exp (6 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination deriv g₄_raw u * hexp
  have hgJ_deriv : ∀ u, 0 < u → DifferentiableAt ℝ gJ u := fun u hu ↦
    (hasDerivAt_integral_frob_rescaledScoreJacobian_sq pData hu).differentiableAt
  have hg₄raw_deriv : ∀ u, 0 < u → DifferentiableAt ℝ g₄_raw u := fun u hu ↦ by
    have h := hasDerivAt_integral_norm_rescaledScore_rpow pData (m := 4) (by norm_num) hu
    have heq : (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ (4 : ℝ) ∂rescaledMarginal pData τ) =
        g₄_raw := funext fun τ ↦ integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
    rw [heq] at h
    exact h.differentiableAt
  have hg₄_deriv : ∀ u, 0 < u → HasDerivAt g₄ ((10 / 13 : ℝ) * deriv gJ u + deriv g₄_raw u) u :=
    fun u hu ↦ ((hgJ_deriv u hu).hasDerivAt.const_mul (10 / 13 : ℝ)).add
      (hg₄raw_deriv u hu).hasDerivAt
  have hg₄_cont : ContinuousOn g₄ (Icc t_a t_b) := fun u hu ↦
    ((hg₄_deriv u (ht_a.trans_le hu.1)).continuousAt).continuousWithinAt
  have hT₃₄_int : IntervalIntegrable T₃₄ volume t_a t_b := by
    have heq : T₃₄ = fun u ↦ -((10 / 13 : ℝ) * (Real.exp (6 * u) * deriv gJ u) +
        (Real.exp (6 * u) * deriv g₄_raw u)) := by
      ext u; dsimp only [T₃₄]; ring
    rw [heq]
    exact ((hint_dJ.const_mul (10 / 13 : ℝ)).add hint_d4).neg
  refine ⟨hT₃₄_int, ?_⟩
  have hcont_g4e : ContinuousOn (fun u ↦ 6 * Real.exp (6 * u) * g₄ u) (Icc t_a t_b) :=
    (continuousOn_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hg₄_cont
  have hint_g4e : IntervalIntegrable (fun u ↦ 6 * Real.exp (6 * u) * g₄ u) volume t_a t_b := by
    rw [← uIcc_of_le hlt.le] at hcont_g4e; exact hcont_g4e.intervalIntegrable
  have hint_e6dg4 : IntervalIntegrable (fun u ↦ Real.exp (6 * u) *
      ((10 / 13 : ℝ) * deriv gJ u + deriv g₄_raw u)) volume t_a t_b :=
    ((hint_dJ.const_mul (10 / 13 : ℝ)).add hint_d4).congr (fun u _ ↦ by ring)
  have hftc4 : ∫ u in t_a..t_b, (6 * Real.exp (6 * u) * g₄ u +
      Real.exp (6 * u) * ((10 / 13 : ℝ) * deriv gJ u + deriv g₄_raw u)) =
      Real.exp (6 * t_b) * g₄ t_b - Real.exp (6 * t_a) * g₄ t_a := by
    have hsum : IntervalIntegrable (fun u ↦ 6 * Real.exp (6 * u) * g₄ u +
        Real.exp (6 * u) * ((10 / 13 : ℝ) * deriv gJ u + deriv g₄_raw u)) volume t_a t_b :=
      hint_g4e.add hint_e6dg4
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ Real.exp (6 * u) * g₄ u) (fun u hu ↦ ?_) hsum
    rw [uIcc_of_le hlt.le] at hu
    have hu_pos : 0 < u := ht_a.trans_le hu.1
    have hd_exp : HasDerivAt (fun s ↦ Real.exp (6 * s)) (6 * Real.exp (6 * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (6 : ℝ)).exp
    exact (hd_exp.mul (hg₄_deriv u hu_pos)).congr_deriv (by ring)
  rw [intervalIntegral.integral_add hint_g4e hint_e6dg4] at hftc4
  have hT34_eq : ∫ u in t_a..t_b, T₃₄ u =
      -(Real.exp (6 * t_b) * g₄ t_b - Real.exp (6 * t_a) * g₄ t_a) +
        ∫ u in t_a..t_b, 6 * Real.exp (6 * u) * g₄ u := by
    have hneg_eq : (∫ u in t_a..t_b, T₃₄ u) = -∫ u in t_a..t_b, Real.exp (6 * u) *
        ((10 / 13 : ℝ) * deriv gJ u + deriv g₄_raw u) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [T₃₄]; ring
    linarith
  have hint_exp : IntervalIntegrable (fun u ↦ Real.exp (2 * u)) volume t_a t_b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun u ↦
      (6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) / ouVariance t_a ^ 2) * Real.exp (2 * u))
      volume t_a t_b := hint_exp.const_mul _
  have hg4_rem : Real.exp (-2 * t_a) * ∫ u in t_a..t_b, 6 * Real.exp (6 * u) * g₄ u ≤
      (6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d)) *
        (Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1) / ouVariance t_a ^ 2) := by
    have hpt : ∀ u ∈ Icc t_a t_b, 6 * Real.exp (6 * u) * g₄ u ≤
        (6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) / ouVariance t_a ^ 2) * Real.exp (2 * u) :=
      fun u hu ↦ by
        have hu_pos : 0 < u := ht_a.trans_le hu.1
        have hc := combined_integral_frob_rescaledScoreJacobian_sq_add_pow_four_le pData hu_pos
        have hou_u : 0 < ouVariance u := ouVariance_pos hu_pos
        have hou_mono : ouVariance t_a ≤ ouVariance u := by
          rw [ouVariance_def, ouVariance_def]
          linarith [Real.exp_le_exp.mpr (by linarith [hu.1] : -2 * u ≤ -2 * t_a)]
        have hrew : Real.exp (6 * u) / rescaledVariance u ^ 2 =
            Real.exp (2 * u) / ouVariance u ^ 2 := by
          rw [rescaledVariance_eq_exp_mul_ouVariance u, mul_pow]
          have hexp6 : (Real.exp (2 * u)) ^ 2 * Real.exp (2 * u) = Real.exp (6 * u) := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [← hexp6]
          field_simp [(Real.exp_pos (2 * u)).ne', hou_u.ne']
        have hdiv : Real.exp (2 * u) / ouVariance u ^ 2 ≤
            Real.exp (2 * u) / ouVariance t_a ^ 2 :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos hou_a)
            (pow_le_pow_left₀ hou_a.le hou_mono 2)
        calc 6 * Real.exp (6 * u) * g₄ u
            ≤ 6 * Real.exp (6 * u) *
                (((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) / rescaledVariance u ^ 2) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ = 6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) * (Real.exp (2 * u) / ouVariance u ^ 2) := by
              rw [← hrew]; ring
          _ ≤ 6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) *
                (Real.exp (2 * u) / ouVariance t_a ^ 2) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) / ouVariance t_a ^ 2) *
                Real.exp (2 * u) := by ring
    have hmono := intervalIntegral.integral_mono_on hlt.le hint_g4e hint_rhs hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    calc Real.exp (-2 * t_a) * ∫ u in t_a..t_b, 6 * Real.exp (6 * u) * g₄ u
        ≤ Real.exp (-2 * t_a) * ((6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) / ouVariance t_a ^ 2) *
            ∫ u in t_a..t_b, Real.exp (2 * u)) :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ = (6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) / ouVariance t_a ^ 2) *
            (Real.exp (-2 * t_a) * ∫ u in t_a..t_b, Real.exp (2 * u)) := by ring
      _ ≤ (6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) / ouVariance t_a ^ 2) *
            (Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1)) :=
          mul_le_mul_of_nonneg_left (exp_neg_two_mul_integral_exp_two_le hlt.le) (by positivity)
      _ = (6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d)) *
            (Real.exp (t_b - t_a) * (Real.exp (t_b - t_a) - 1) / ouVariance t_a ^ 2) := by ring
  have hbd_eq : Real.exp (-2 * t_a) * -(Real.exp (6 * t_b) * g₄ t_b - Real.exp (6 * t_a) * g₄ t_a) =
      2 * (-Real.exp (2 * (t_b - t_a)) * discretizationPotentialR pData t_b +
            discretizationPotentialR pData t_a) := by
    rw [discretizationPotentialR_def, discretizationPotentialR_def]
    have h1 : Real.exp (-2 * t_a) * Real.exp (6 * t_b) =
        Real.exp (2 * (t_b - t_a)) * Real.exp (4 * t_b) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-2 * t_a) * Real.exp (6 * t_a) = Real.exp (4 * t_a) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [g₄, gJ, g₄_raw]
    linear_combination -(g₄ t_b) * h1 + (g₄ t_a) * h2
  rw [hT34_eq, mul_add, hbd_eq]
  linarith

private lemma rescaled_discretization_error_bound_master {d : ℕ} (hd : 1 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    Real.exp (-2 * t (k - 2)) *
        ∫ z, ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2
          ∂rescaledMarginal pData (t k) ≤
      ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
          twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) *
          (Real.exp (twoStepSize t k) - 1) / ouVariance (t (k - 2)) ^ 3 +
        twoStepSize t k ^ 3 *
          (-Real.exp (2 * twoStepSize t k) * discretizationPotentialR pData (t k) +
            discretizationPotentialR pData (t (k - 2))) +
        twoStepSize t k ^ 3 / ouVariance (t (k - 2)) *
          (-Real.exp (2 * twoStepSize t k) * discretizationPotentialR1 pData (t k) +
            discretizationPotentialR1 pData (t (k - 2))) := by
  let t_a := t (k - 2)
  let t_b := t k
  let h' := twoStepSize t k
  have ht_a : 0 < t_a := grid_t_pos hg (k - 2) (by omega)
  have hlt : t_a < t_b := grid_t_sub_two_lt hg hk2 hkK
  have hh'_eq : h' = t_b - t_a := twoStepSize_eq_sub t k
  have hh'_pos : 0 < h' := by linarith
  have hou_a : 0 < ouVariance t_a := ouVariance_pos ht_a
  have hou_a_lt1 : ouVariance t_a < 1 := ouVariance_lt_one t_a
  have h17 := integral_norm_rescaledTrueMidpoint_sub_rescaledDiscretizedMidpoint_sq_le pData hg
    hk2 hkK
  have hint_mat :=
    intervalIntegrable_expected_norm_rescaledScoreMaterialDeriv_sq pData ht_a hlt.le
  let S : ℝ → ℝ := fun u ↦
    ∫ z, ‖rescaledScoreMaterialDeriv pData u z‖ ^ 2 ∂rescaledMarginal pData u
  let g₂ : ℝ → ℝ := fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ
  let gJ : ℝ → ℝ := fun τ ↦ ∫ z, ‖rescaledScoreJacobian pData τ z‖ ^ 2 ∂rescaledMarginal pData τ
  let g₄_raw : ℝ → ℝ := fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ
  let T₁ : ℝ → ℝ := fun u ↦
    (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13) * (Real.exp (8 * u) / rescaledVariance u ^ 3)
  let T₂ : ℝ → ℝ := fun u ↦
    (5 * (d : ℝ) / (4 * ouVariance t_a)) * -(Real.exp (4 * u) * deriv g₂ u)
  let T₃₄ : ℝ → ℝ := fun u ↦ -Real.exp (6 * u) * ((10 / 13 : ℝ) * deriv gJ u + deriv g₄_raw u)
  obtain ⟨hT₁_int, hT₁_le⟩ := integral_T1_bound hd ht_a hlt
  obtain ⟨hT₂_int, hT₂_le⟩ := integral_T2_bound pData ht_a hlt
  obtain ⟨hT₃₄_int, hT₃₄_le⟩ := integral_T34_bound pData ht_a hlt
  have hS_pt : ∀ u ∈ Icc t_a t_b, Real.exp (4 * u) * S u ≤ T₁ u + T₂ u + T₃₄ u := by
    intro u hu
    have hu_pos : 0 < u := ht_a.trans_le hu.1
    have hsharp := integral_norm_rescaledScoreMaterialDeriv_sq_le_sharp hd pData hu_pos
    have hexp44 : Real.exp (4 * u) * Real.exp (4 * u) = Real.exp (8 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp42 : Real.exp (4 * u) * Real.exp (2 * u) = Real.exp (6 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hou_mono : ouVariance t_a ≤ ouVariance u := by
      rw [ouVariance_def, ouVariance_def]
      linarith [Real.exp_le_exp.mpr (by linarith [hu.1] : -2 * u ≤ -2 * t_a)]
    have hou_u : 0 < ouVariance u := ouVariance_pos hu_pos
    have hd₂_neg : 0 ≤ -(Real.exp (4 * u) * deriv g₂ u) := by
      dsimp only [g₂]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (deriv_rescaledScore_sq_nonpos_local pData hu_pos))
    have hterm2_le : -((5 * Real.exp (6 * u) * (d : ℝ)) / (4 * rescaledVariance u) * deriv g₂ u) ≤
        T₂ u := by
      have hrew : -((5 * Real.exp (6 * u) * (d : ℝ)) / (4 * rescaledVariance u) * deriv g₂ u) =
          (5 * (d : ℝ) / (4 * ouVariance u)) * -(Real.exp (4 * u) * deriv g₂ u) := by
        rw [rescaledVariance_eq_exp_mul_ouVariance u, ← hexp42]
        field_simp [hou_u.ne', (Real.exp_pos (2 * u)).ne']
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ hd₂_neg
      exact div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 4 * ouVariance t_a)
        (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hsharp (Real.exp_pos (4 * u)).le
    have hmul_rhs : Real.exp (4 * u) *
        ((10 * laplacianConstant d * (d : ℝ) ^ 2 * Real.exp (4 * u)) /
            (13 * rescaledVariance u ^ 3) -
          (5 * Real.exp (2 * u) * (d : ℝ)) / (4 * rescaledVariance u) * deriv g₂ u -
          (10 / 13 : ℝ) * Real.exp (2 * u) * deriv gJ u -
          Real.exp (2 * u) * deriv g₄_raw u) =
        T₁ u - (5 * Real.exp (6 * u) * (d : ℝ)) / (4 * rescaledVariance u) * deriv g₂ u +
          T₃₄ u := by
      dsimp only [T₁, T₃₄]
      calc Real.exp (4 * u) *
            ((10 * laplacianConstant d * (d : ℝ) ^ 2 * Real.exp (4 * u)) /
                (13 * rescaledVariance u ^ 3) -
              (5 * Real.exp (2 * u) * (d : ℝ)) / (4 * rescaledVariance u) * deriv g₂ u -
              (10 / 13 : ℝ) * Real.exp (2 * u) * deriv gJ u -
              Real.exp (2 * u) * deriv g₄_raw u)
          = (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13) *
              ((Real.exp (4 * u) * Real.exp (4 * u)) / rescaledVariance u ^ 3) -
            (5 * (Real.exp (4 * u) * Real.exp (2 * u)) * (d : ℝ)) /
              (4 * rescaledVariance u) * deriv g₂ u -
            (Real.exp (4 * u) * Real.exp (2 * u)) *
              ((10 / 13 : ℝ) * deriv gJ u + deriv g₄_raw u) := by ring
        _ = (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13) *
              (Real.exp (8 * u) / rescaledVariance u ^ 3) -
            (5 * Real.exp (6 * u) * (d : ℝ)) / (4 * rescaledVariance u) * deriv g₂ u -
            Real.exp (6 * u) * ((10 / 13 : ℝ) * deriv gJ u + deriv g₄_raw u) := by
            rw [hexp44, hexp42]
        _ = T₁ u - (5 * Real.exp (6 * u) * (d : ℝ)) / (4 * rescaledVariance u) * deriv g₂ u +
              T₃₄ u := by ring
    change Real.exp (4 * u) * S u ≤ _
    linarith
  have hsplit_int : ∫ u in t_a..t_b, Real.exp (4 * u) * S u ≤
      (∫ u in t_a..t_b, T₁ u) + (∫ u in t_a..t_b, T₂ u) + (∫ u in t_a..t_b, T₃₄ u) := by
    have h12 := hT₁_int.add hT₂_int
    have h123 := h12.add hT₃₄_int
    refine (intervalIntegral.integral_mono_on hlt.le hint_mat h123 hS_pt).trans_eq ?_
    rw [intervalIntegral.integral_add h12 hT₃₄_int, intervalIntegral.integral_add hT₁_int hT₂_int]
  have hsplit_scaled : Real.exp (-2 * t_a) * ∫ u in t_a..t_b, Real.exp (4 * u) * S u ≤
      Real.exp (-2 * t_a) * (∫ u in t_a..t_b, T₁ u) +
        Real.exp (-2 * t_a) * (∫ u in t_a..t_b, T₂ u) +
        Real.exp (-2 * t_a) * (∫ u in t_a..t_b, T₃₄ u) := by
    have hmul := mul_le_mul_of_nonneg_left hsplit_int (Real.exp_pos (-2 * t_a)).le
    linarith
  rw [← hh'_eq] at hT₁_le hT₂_le hT₃₄_le
  have hexp_h'_nn : 0 ≤ Real.exp h' * (Real.exp h' - 1) :=
    mul_nonneg (Real.exp_pos _).le (by linarith [Real.add_one_le_exp h'])
  have hou2_le_3 : Real.exp h' * (Real.exp h' - 1) / ouVariance t_a ^ 2 ≤
      Real.exp h' * (Real.exp h' - 1) / ouVariance t_a ^ 3 := by
    have hpow : ouVariance t_a ^ 3 ≤ ouVariance t_a ^ 2 := by
      have hsq : 0 ≤ ouVariance t_a ^ 2 := sq_nonneg _
      nlinarith
    exact div_le_div_of_nonneg_left hexp_h'_nn (pow_pos hou_a 3) hpow
  have hpoly_le : (10 * laplacianConstant d * (d : ℝ) ^ 2 / 13 +
        (5 * (d : ℝ) ^ 2 + 6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d))) *
      (Real.exp h' * (Real.exp h' - 1) / ouVariance t_a ^ 3) ≤
      2 * ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
        (Real.exp h' * (Real.exp h' - 1) / ouVariance t_a ^ 3) := by
    have hcoeff : 10 * laplacianConstant d * (d : ℝ) ^ 2 / 13 +
          (5 * (d : ℝ) ^ 2 + 6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d)) ≤
        2 * ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
      have hCd : 0 ≤ laplacianConstant d * (d : ℝ) ^ 2 :=
        mul_nonneg (laplacianConstant_pos hd).le hd2
      linarith
    have hr_nn : 0 ≤ Real.exp h' * (Real.exp h' - 1) / ouVariance t_a ^ 3 :=
      div_nonneg hexp_h'_nn (pow_pos hou_a 3).le
    exact mul_le_mul_of_nonneg_right hcoeff hr_nn
  have hmid_nn : 0 ≤ 5 * (d : ℝ) ^ 2 + 6 * ((d : ℝ) ^ 2 + (36 / 13 : ℝ) * d) := by positivity
  have hlift := mul_le_mul_of_nonneg_left hou2_le_3 hmid_nn
  have hcomb : Real.exp (-2 * t_a) * ∫ u in t_a..t_b, Real.exp (4 * u) * S u ≤
      2 * ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
          (Real.exp h' * (Real.exp h' - 1) / ouVariance t_a ^ 3) +
        2 * (-Real.exp (2 * h') * discretizationPotentialR pData t_b +
          discretizationPotentialR pData t_a) +
        (2 / ouVariance t_a) * (-Real.exp (2 * h') * discretizationPotentialR1 pData t_b +
          discretizationPotentialR1 pData t_a) := by
    dsimp only [T₁, T₂, T₃₄, g₂, gJ, g₄_raw] at hsplit_scaled hT₁_le hT₂_le hT₃₄_le ⊢
    linarith
  have hstep_a : Real.exp (-2 * t_a) *
      ∫ z, ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2
        ∂rescaledMarginal pData t_b ≤
      (2⁻¹ * h' ^ 3) * (Real.exp (-2 * t_a) * ∫ u in t_a..t_b, Real.exp (4 * u) * S u) := by
    have hmul1 := mul_le_mul_of_nonneg_left h17 (Real.exp_pos (-2 * t_a)).le
    change Real.exp (-2 * t_a) * _ ≤ _
    linarith
  have hfinal := hstep_a.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
  refine hfinal.trans_eq ?_
  dsimp only [t_a, t_b, h']
  field_simp [hou_a.ne']

/-! ### Literal Lemma A.18 (`final_discretization_error_bound`) and Companion Bound -/

/-- **Literal Lemma A.18 (, `main.tex`, lines 960–968)**:
for `1 ≤ d`, valid grid `IsValidGrid t K δ T`, and `2 ≤ k ≤ K + 1`, with `h'_k = twoStepSize t k`,
`e^{-2 t_{k-2}} E_{q_{t_k}}[‖z_{k-0.5} - z̃_{k-0.5}‖²] ≤
((2 C_d + 6) d² + 16 d) (h'_k)³ e^{h'_k} (e^{h'_k} - 1) / (1 - e^{-2 t_{k-2}})³ -
(h'_k)³ e^{h'_k} (R(t_k) - R(t_{k-2})) -
(h'_k)³ e^{h'_k} / (1 - e^{-2 t_{k-2}}) (R₁(t_k) - R₁(t_{k-2}))`. -/
theorem rescaled_discretization_error_bound {d : ℕ} (hd : 1 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    Real.exp (-2 * t (k - 2)) *
        ∫ z, ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2
          ∂rescaledMarginal pData (t k) ≤
      ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
          twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) *
          (Real.exp (twoStepSize t k) - 1) / ouVariance (t (k - 2)) ^ 3 -
        twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) *
          (discretizationPotentialR pData (t k) - discretizationPotentialR pData (t (k - 2))) -
        twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) / ouVariance (t (k - 2)) *
          (discretizationPotentialR1 pData (t k) -
            discretizationPotentialR1 pData (t (k - 2))) := by
  have hm := rescaled_discretization_error_bound_master hd pData hg hk2 hkK
  have ht_a : 0 < t (k - 2) := grid_t_pos hg (k - 2) (by omega)
  have hlt : t (k - 2) < t k := grid_t_sub_two_lt hg hk2 hkK
  have hh'_pos : 0 < twoStepSize t k := by rw [twoStepSize_eq_sub]; linarith
  have hou_a : 0 < ouVariance (t (k - 2)) := ouVariance_pos ht_a
  have h1_le_e : (1 : ℝ) ≤ Real.exp (twoStepSize t k) := Real.one_le_exp hh'_pos.le
  have he_le_e2 : Real.exp (twoStepSize t k) ≤ Real.exp (2 * twoStepSize t k) :=
    Real.exp_le_exp.mpr (by linarith)
  have hR_b_nn : 0 ≤ discretizationPotentialR pData (t k) := discretizationPotentialR_nonneg _ _
  have hR_a_nn : 0 ≤ discretizationPotentialR pData (t (k - 2)) :=
    discretizationPotentialR_nonneg _ _
  have hR1_b_nn : 0 ≤ discretizationPotentialR1 pData (t k) := discretizationPotentialR1_nonneg _ _
  have hR1_a_nn : 0 ≤ discretizationPotentialR1 pData (t (k - 2)) :=
    discretizationPotentialR1_nonneg _ _
  have hR_cmp : -Real.exp (2 * twoStepSize t k) * discretizationPotentialR pData (t k) +
      discretizationPotentialR pData (t (k - 2)) ≤
      -Real.exp (twoStepSize t k) *
        (discretizationPotentialR pData (t k) - discretizationPotentialR pData (t (k - 2))) := by
    nlinarith
  have hR1_cmp : -Real.exp (2 * twoStepSize t k) * discretizationPotentialR1 pData (t k) +
      discretizationPotentialR1 pData (t (k - 2)) ≤
      -Real.exp (twoStepSize t k) *
        (discretizationPotentialR1 pData (t k) - discretizationPotentialR1 pData (t (k - 2))) := by
    nlinarith
  have hR_mul := mul_le_mul_of_nonneg_left hR_cmp (pow_nonneg hh'_pos.le 3)
  have hR1_mul := mul_le_mul_of_nonneg_left hR1_cmp
    (div_nonneg (pow_nonneg hh'_pos.le 3) hou_a.le)
  have hR1_alg : twoStepSize t k ^ 3 / ouVariance (t (k - 2)) *
      (-Real.exp (twoStepSize t k) *
        (discretizationPotentialR1 pData (t k) - discretizationPotentialR1 pData (t (k - 2)))) =
      -(twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) / ouVariance (t (k - 2)) *
        (discretizationPotentialR1 pData (t k) - discretizationPotentialR1 pData (t (k - 2)))) := by
    ring
  linarith

/-- Companion `e^{2 h'_k}` per-interval discretization error bound derived from the same
integration-by-parts estimate as `rescaled_discretization_error_bound`, used in the telescoping
aggregation `DiscretizationAggregation.sum_step_discretization_le`. -/
theorem rescaled_discretization_error_bound_exp_two {d : ℕ} (hd : 1 ≤ d)
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    Real.exp (-2 * t (k - 2)) *
        ∫ z, ‖rescaledTrueMidpoint pData t k z - rescaledDiscretizedMidpoint pData t k z‖ ^ 2
          ∂rescaledMarginal pData (t k) ≤
      ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
          twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) *
          (Real.exp (2 * twoStepSize t k) - 1) / ouVariance (t (k - 2)) ^ 3 -
        twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) *
          (discretizationPotentialR pData (t k) - discretizationPotentialR pData (t (k - 2))) -
        twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) / ouVariance (t (k - 2)) *
          (discretizationPotentialR1 pData (t k) -
            discretizationPotentialR1 pData (t (k - 2))) := by
  have hm := rescaled_discretization_error_bound_master hd pData hg hk2 hkK
  have ht_a : 0 < t (k - 2) := grid_t_pos hg (k - 2) (by omega)
  have hlt : t (k - 2) < t k := grid_t_sub_two_lt hg hk2 hkK
  have hh'_pos : 0 < twoStepSize t k := by rw [twoStepSize_eq_sub]; linarith
  have hou_a : 0 < ouVariance (t (k - 2)) := ouVariance_pos ht_a
  have h1_le_e : (1 : ℝ) ≤ Real.exp (twoStepSize t k) := Real.one_le_exp hh'_pos.le
  have he_le_e2 : Real.exp (twoStepSize t k) ≤ Real.exp (2 * twoStepSize t k) :=
    Real.exp_le_exp.mpr (by linarith)
  have h1_le_e2 : (1 : ℝ) ≤ Real.exp (2 * twoStepSize t k) := h1_le_e.trans he_le_e2
  have hexp_prod : Real.exp (twoStepSize t k) * (Real.exp (twoStepSize t k) - 1) ≤
      Real.exp (2 * twoStepSize t k) * (Real.exp (2 * twoStepSize t k) - 1) :=
    mul_le_mul he_le_e2 (by linarith) (by linarith) (Real.exp_pos _).le
  have hCd_nn : 0 ≤ laplacianConstant d := (laplacianConstant_pos hd).le
  have hlead_mul : ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
      twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) *
      (Real.exp (twoStepSize t k) - 1) / ouVariance (t (k - 2)) ^ 3 ≤
      ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
      twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) *
      (Real.exp (2 * twoStepSize t k) - 1) / ouVariance (t (k - 2)) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hexp_prod
      (by positivity : 0 ≤ ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
        twoStepSize t k ^ 3 / ouVariance (t (k - 2)) ^ 3)
    have hL : ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
        twoStepSize t k ^ 3 / ouVariance (t (k - 2)) ^ 3 *
        (Real.exp (twoStepSize t k) * (Real.exp (twoStepSize t k) - 1)) =
        ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
        twoStepSize t k ^ 3 * Real.exp (twoStepSize t k) *
        (Real.exp (twoStepSize t k) - 1) / ouVariance (t (k - 2)) ^ 3 := by ring
    have hR : ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
        twoStepSize t k ^ 3 / ouVariance (t (k - 2)) ^ 3 *
        (Real.exp (2 * twoStepSize t k) * (Real.exp (2 * twoStepSize t k) - 1)) =
        ((2 * laplacianConstant d + 6) * (d : ℝ) ^ 2 + 16 * (d : ℝ)) *
        twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) *
        (Real.exp (2 * twoStepSize t k) - 1) / ouVariance (t (k - 2)) ^ 3 := by ring
    linarith
  have hR_a_nn : 0 ≤ discretizationPotentialR pData (t (k - 2)) :=
    discretizationPotentialR_nonneg _ _
  have hR1_a_nn : 0 ≤ discretizationPotentialR1 pData (t (k - 2)) :=
    discretizationPotentialR1_nonneg _ _
  have hR_cmp : -Real.exp (2 * twoStepSize t k) * discretizationPotentialR pData (t k) +
      discretizationPotentialR pData (t (k - 2)) ≤
      -Real.exp (2 * twoStepSize t k) *
        (discretizationPotentialR pData (t k) - discretizationPotentialR pData (t (k - 2))) := by
    nlinarith
  have hR1_cmp : -Real.exp (2 * twoStepSize t k) * discretizationPotentialR1 pData (t k) +
      discretizationPotentialR1 pData (t (k - 2)) ≤
      -Real.exp (2 * twoStepSize t k) *
        (discretizationPotentialR1 pData (t k) - discretizationPotentialR1 pData (t (k - 2))) := by
    nlinarith
  have hR_mul := mul_le_mul_of_nonneg_left hR_cmp (pow_nonneg hh'_pos.le 3)
  have hR1_mul := mul_le_mul_of_nonneg_left hR1_cmp
    (div_nonneg (pow_nonneg hh'_pos.le 3) hou_a.le)
  have hR1_alg : twoStepSize t k ^ 3 / ouVariance (t (k - 2)) *
      (-Real.exp (2 * twoStepSize t k) *
        (discretizationPotentialR1 pData (t k) - discretizationPotentialR1 pData (t (k - 2)))) =
      -(twoStepSize t k ^ 3 * Real.exp (2 * twoStepSize t k) / ouVariance (t (k - 2)) *
        (discretizationPotentialR1 pData (t k) - discretizationPotentialR1 pData (t (k - 2)))) := by
    ring
  linarith

end Papers.arxiv_2508_16306

end
