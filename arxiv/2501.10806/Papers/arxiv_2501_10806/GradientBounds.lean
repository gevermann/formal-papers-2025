module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Nonexpansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806,
   https://arxiv.org/abs/2501.10806, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2501_10806.Operators
public import Papers.arxiv_2501_10806.StepSizes

import Mathlib.MeasureTheory.Function.Holder

/-!
# Smoothness Constants, Adaptedness, and Fast Tracking Bounds for Smooth Gradient SA

Constants, `L`-smoothness of the slower objective `J`, `L²` adaptedness propagation, and the
one-step mean-square tracking bound supporting Section 4 and Appendix C of Chandak.

## Main declarations

* `Papers.arxiv_2501_10806.gradSmoothnessConst`,
  `Papers.arxiv_2501_10806.gradSmoothnessConst_def`,
  `Papers.arxiv_2501_10806.one_le_gradSmoothnessConst`,
  `Papers.arxiv_2501_10806.gradSmoothnessConst_pos`
* `Papers.arxiv_2501_10806.gradStepSizeThreshold`,
  `Papers.arxiv_2501_10806.gradStepSizeThreshold_def`,
  `Papers.arxiv_2501_10806.gradStepSizeThreshold_pos`,
  `Papers.arxiv_2501_10806.gradStepSizeThreshold_le_one`
* `Papers.arxiv_2501_10806.hasLipschitzGrad_of_fixedPointMap`
* `Papers.arxiv_2501_10806.gradIter_stronglyAdapted_memLp_two`
* `Papers.arxiv_2501_10806.grad_tracking_one_step_le`

## Source correspondence

* `\label{assu:G-gradient}`, and
  `\label{app:gradient-proof}` (lines 976–1055) in
  `article_arXiv.tex`.

## Formalization Notes

* **Erratum 2b (`\label{app:gradient-proof}`, lines 1045 and 1112)**: the source writes
  `L_J = L * (L₀ + 1)`, dropping `+ 1` from `∇J(y) = y - g(x*(y), y)`; we use the valid constant
  `gradSmoothnessConst μ L = L * (L / (1 - μ) + 1) + 1 ≥ 1` and a strictly positive threshold
  `gradStepSizeThreshold μ L > 0`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2501_10806

/-! ### 1. Smoothness Constant, Step-Size Threshold, and Step-Size Helpers -/

section ConstantsAndStepSize

/-- Repaired smoothness constant `L_J = L * (L / (1 - μ) + 1) + 1` for the objective `J` whose
gradient satisfies `∇J(y) = y - g(x*(y), y)` under `μ`-contractivity of `f(·, y)` and joint
`L`-Lipschitzness of `(f, g)`. -/
@[expose] noncomputable def gradSmoothnessConst (μ L : ℝ) : ℝ :=
  L * (L / (1 - μ) + 1) + 1

/-- Definitional expansion of `gradSmoothnessConst`. -/
lemma gradSmoothnessConst_def (μ L : ℝ) :
    gradSmoothnessConst μ L = L * (L / (1 - μ) + 1) + 1 := rfl

/-- For `μ < 1` and `0 ≤ L`, `1 ≤ gradSmoothnessConst μ L`. -/
lemma one_le_gradSmoothnessConst {μ L : ℝ} (hμ₁ : μ < 1) (hL₀ : 0 ≤ L) :
    1 ≤ gradSmoothnessConst μ L := by
  rw [gradSmoothnessConst_def]
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ₁
  have hterm : 0 ≤ L * (L / (1 - μ) + 1) :=
    mul_nonneg hL₀ (add_nonneg (div_nonneg hL₀ h1μ.le) zero_le_one)
  linarith

/-- For `μ < 1` and `0 ≤ L`, `0 < gradSmoothnessConst μ L`. -/
lemma gradSmoothnessConst_pos {μ L : ℝ} (hμ₁ : μ < 1) (hL₀ : 0 ≤ L) :
    0 < gradSmoothnessConst μ L :=
  lt_of_lt_of_le zero_lt_one (one_le_gradSmoothnessConst hμ₁ hL₀)

/-- Explicit positive threshold `C₄(μ, L) ≤ 1` for the initial fast step-size constant `α` in
the smooth gradient-descent two-time-scale theorem, depending only on `(μ, L)`. -/
@[expose] noncomputable def gradStepSizeThreshold (μ L : ℝ) : ℝ :=
  let μ' : ℝ := 1 - μ
  let L₀ : ℝ := L / μ'
  let LJ : ℝ := gradSmoothnessConst μ L
  let D₆ : ℝ := 6 * L₀ ^ 2 * (1 + 1 / μ')
  let D₈ : ℝ := (L ^ 2 + (3 / 2) * LJ * L ^ 2) / μ'
  min 1 (min ((μ' / 2) / (μ' ^ 2 + 6 * L₀ ^ 2 * L ^ 2 + 6 * L₀ ^ 2 * L ^ 2 / μ'))
    ((1 / 2) / (D₆ * D₈ + (3 / 2) * LJ)))

/-- Definitional expansion of `gradStepSizeThreshold`. -/
lemma gradStepSizeThreshold_def (μ L : ℝ) :
    gradStepSizeThreshold μ L =
      let μ' : ℝ := 1 - μ
      let L₀ : ℝ := L / μ'
      let LJ : ℝ := gradSmoothnessConst μ L
      let D₆ : ℝ := 6 * L₀ ^ 2 * (1 + 1 / μ')
      let D₈ : ℝ := (L ^ 2 + (3 / 2) * LJ * L ^ 2) / μ'
      min 1 (min ((μ' / 2) / (μ' ^ 2 + 6 * L₀ ^ 2 * L ^ 2 + 6 * L₀ ^ 2 * L ^ 2 / μ'))
        ((1 / 2) / (D₆ * D₈ + (3 / 2) * LJ))) := rfl

/-- For any `μ < 1` and `0 ≤ L`, `gradStepSizeThreshold μ L` is strictly positive. -/
theorem gradStepSizeThreshold_pos {μ L : ℝ} (hμ₁ : μ < 1) (hL₀ : 0 ≤ L) :
    0 < gradStepSizeThreshold μ L := by
  rw [gradStepSizeThreshold_def]
  have hμ' : 0 < 1 - μ := sub_pos.mpr hμ₁
  have hL₀_nn : 0 ≤ L / (1 - μ) := div_nonneg hL₀ hμ'.le
  have hLJ : 0 < gradSmoothnessConst μ L := gradSmoothnessConst_pos hμ₁ hL₀
  have hden1 : 0 < (1 - μ) ^ 2 + 6 * (L / (1 - μ)) ^ 2 * L ^ 2 +
      6 * (L / (1 - μ)) ^ 2 * L ^ 2 / (1 - μ) := by positivity
  have hden2 : 0 < (6 * (L / (1 - μ)) ^ 2 * (1 + 1 / (1 - μ))) *
      ((L ^ 2 + (3 / 2) * gradSmoothnessConst μ L * L ^ 2) / (1 - μ)) +
      (3 / 2) * gradSmoothnessConst μ L := by positivity
  exact lt_min zero_lt_one (lt_min (div_pos (by positivity) hden1) (div_pos (by norm_num) hden2))

/-- For all `μ, L : ℝ`, `gradStepSizeThreshold μ L ≤ 1`. -/
lemma gradStepSizeThreshold_le_one (μ L : ℝ) : gradStepSizeThreshold μ L ≤ 1 :=
  (gradStepSizeThreshold_def μ L) ▸ min_le_left _ _

private lemma gradStepSizeThreshold_track_bound {μ L α : ℝ}
    (hμ₁ : μ < 1) (hL₀ : 0 ≤ L) (hα : α ≤ gradStepSizeThreshold μ L) :
    ((1 - μ) ^ 2 + 6 * (L / (1 - μ)) ^ 2 * L ^ 2 +
      6 * (L / (1 - μ)) ^ 2 * L ^ 2 / (1 - μ)) * α ≤ (1 - μ) / 2 := by
  rw [gradStepSizeThreshold_def] at hα
  have hμ' : 0 < 1 - μ := sub_pos.mpr hμ₁
  have hL₀_nn : 0 ≤ L / (1 - μ) := div_nonneg hL₀ hμ'.le
  have hden : 0 < (1 - μ) ^ 2 + 6 * (L / (1 - μ)) ^ 2 * L ^ 2 +
      6 * (L / (1 - μ)) ^ 2 * L ^ 2 / (1 - μ) := by positivity
  rw [mul_comm]
  exact (le_div_iff₀ hden).mp (hα.trans ((min_le_right _ _).trans (min_le_left _ _)))

/-- Step-size threshold ensures the descent coefficient bound `(D₆ * D₈ + (3/2) * LJ) * α ≤ 1/2`. -/
lemma gradStepSizeThreshold_descent_bound {μ L α : ℝ}
    (hμ₁ : μ < 1) (hL₀ : 0 ≤ L) (hα : α ≤ gradStepSizeThreshold μ L) :
    ((6 * (L / (1 - μ)) ^ 2 * (1 + 1 / (1 - μ))) *
      ((L ^ 2 + (3 / 2) * gradSmoothnessConst μ L * L ^ 2) / (1 - μ)) +
      (3 / 2) * gradSmoothnessConst μ L) * α ≤ 1 / 2 := by
  rw [gradStepSizeThreshold_def] at hα
  have hμ' : 0 < 1 - μ := sub_pos.mpr hμ₁
  have hL₀_nn : 0 ≤ L / (1 - μ) := div_nonneg hL₀ hμ'.le
  have hLJ := one_le_gradSmoothnessConst hμ₁ hL₀
  have hD₆ : 0 ≤ 6 * (L / (1 - μ)) ^ 2 * (1 + 1 / (1 - μ)) := by positivity
  have hD₈ : 0 ≤ (L ^ 2 + (3 / 2) * gradSmoothnessConst μ L * L ^ 2) / (1 - μ) := by positivity
  have hden : 0 < (6 * (L / (1 - μ)) ^ 2 * (1 + 1 / (1 - μ))) *
      ((L ^ 2 + (3 / 2) * gradSmoothnessConst μ L * L ^ 2) / (1 - μ)) +
      (3 / 2) * gradSmoothnessConst μ L := by linarith [mul_nonneg hD₆ hD₈]
  rw [mul_comm]
  exact (le_div_iff₀ hden).mp (hα.trans ((min_le_right _ _).trans (min_le_right _ _)))

private lemma hf_lip_y_of_joint
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {L : ℝ}
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) :
    ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L * ‖y₁ - y₂‖ := fun x y₁ y₂ ↦ by
  have h := hfg_lip x x y₁ y₂
  simp only [sub_self, norm_zero, zero_add] at h
  linarith [norm_nonneg (g x y₁ - g x y₂)]

private lemma hg_lip_x_of_joint
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {L : ℝ}
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) :
    ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
  have h := hfg_lip x₁ x₂ y y
  simp only [sub_self, norm_zero, add_zero] at h
  linarith [norm_nonneg (f x₁ y - f x₂ y)]

private lemma gradJ_lipschitz
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {gradJ : E₂ → E₂} {μ L : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hf_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL₀ : 0 ≤ L)
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hg_grad : ∀ y, g (fixedPointMap f hμ₀ hμ₁ hf_contr y) y - y = -gradJ y)
    (y₁ y₂ : E₂) :
    ‖gradJ y₁ - gradJ y₂‖ ≤ gradSmoothnessConst μ L * ‖y₁ - y₂‖ := by
  set xStar := fixedPointMap f hμ₀ hμ₁ hf_contr
  have hf_lip_y := hf_lip_y_of_joint hfg_lip
  have hg_lip : ∀ x₁ x₂ y₁ y₂, ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
    fun x₁ x₂ y₁ y₂ ↦ by linarith [hfg_lip x₁ x₂ y₁ y₂, norm_nonneg (f x₁ y₁ - f x₂ y₂)]
  have hgrad_eq : ∀ y, gradJ y = y - g (xStar y) y := fun y ↦ by
    rw [← neg_neg (gradJ y), ← hg_grad y]
    abel
  rw [hgrad_eq y₁, hgrad_eq y₂]
  have hsplit : (y₁ - g (xStar y₁) y₁) - (y₂ - g (xStar y₂) y₂) =
      (y₁ - y₂) - (g (xStar y₁) y₁ - g (xStar y₂) y₂) := by abel
  have hxStar_lip := norm_fixedPointMap_sub_le f hμ₀ hμ₁ hf_contr hf_lip_y y₁ y₂
  rw [hsplit]
  calc
    ‖(y₁ - y₂) - (g (xStar y₁) y₁ - g (xStar y₂) y₂)‖
        ≤ ‖y₁ - y₂‖ + ‖g (xStar y₁) y₁ - g (xStar y₂) y₂‖ := norm_sub_le _ _
    _ ≤ ‖y₁ - y₂‖ + L * (‖xStar y₁ - xStar y₂‖ + ‖y₁ - y₂‖) := by
          gcongr; exact hg_lip (xStar y₁) (xStar y₂) y₁ y₂
    _ ≤ ‖y₁ - y₂‖ + L * ((L / (1 - μ)) * ‖y₁ - y₂‖ + ‖y₁ - y₂‖) := by gcongr
    _ = gradSmoothnessConst μ L * ‖y₁ - y₂‖ := by rw [gradSmoothnessConst_def]; ring

/-- Smoothness of `J` with constant `gradSmoothnessConst μ L = L * (L / (1 - μ) + 1) + 1`
when `f(·, y)` is `μ`-contractive, `(f, g)` is jointly `L`-Lipschitz, and `g(x*(y), y) - y =
-gradJ y`. -/
theorem hasLipschitzGrad_of_fixedPointMap
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {J : E₂ → ℝ} {gradJ : E₂ → E₂} {μ L : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hf_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL₀ : 0 ≤ L)
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hJ_fderiv : ∀ y, HasFDerivAt J (innerSL ℝ (gradJ y)) y)
    (hg_grad : ∀ y, g (fixedPointMap f hμ₀ hμ₁ hf_contr y) y - y = -gradJ y) :
    TauCeti.HasLipschitzGrad (gradSmoothnessConst μ L) J gradJ :=
  ⟨(gradSmoothnessConst_pos hμ₁ hL₀).le, hJ_fderiv,
    gradJ_lipschitz hμ₀ hμ₁ hf_contr hL₀ hfg_lip hg_grad⟩

end ConstantsAndStepSize

/-! ### 2. Adaptedness, `L^2` Propagation, and Integrability -/

section AdaptedAndMemLp

private lemma continuous_uncurry_of_lipschitz
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup F]
    {h : E₁ → E₂ → F} {L : ℝ} (hL : 0 ≤ L)
    (hh : ∀ x₁ x₂ y₁ y₂, ‖h x₁ y₁ - h x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) :
    Continuous (fun p : E₁ × E₂ ↦ h p.1 p.2) := by
  have hlip : LipschitzWith ⟨2 * L, by positivity⟩ (fun p : E₁ × E₂ ↦ h p.1 p.2) := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    rw [dist_eq_norm]
    have h1 : ‖p₁.1 - p₂.1‖ ≤ dist p₁ p₂ := by rw [dist_eq_norm]; exact norm_fst_le (p₁ - p₂)
    have h2 : ‖p₁.2 - p₂.2‖ ≤ dist p₁ p₂ := by rw [dist_eq_norm]; exact norm_snd_le (p₁ - p₂)
    calc
      ‖h p₁.1 p₁.2 - h p₂.1 p₂.2‖
          ≤ L * (‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖) := hh p₁.1 p₂.1 p₁.2 p₂.2
      _ ≤ L * (dist p₁ p₂ + dist p₁ p₂) := by gcongr
      _ = (2 * L) * dist p₁ p₂ := by ring
  exact hlip.continuous

private lemma memLp_two_of_linear_growth
    {Ω E₁ E₂ F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E₁} {Y : Ω → E₂} {Z : Ω → F} (C₀ L : ℝ)
    (hZ_meas : AEStronglyMeasurable Z P) (hX_L2 : MemLp X 2 P) (hY_L2 : MemLp Y 2 P)
    (hbound : ∀ ω, ‖Z ω‖ ≤ C₀ + L * (‖X ω‖ + ‖Y ω‖)) :
    MemLp Z 2 P := by
  have hB_L2 : MemLp (fun ω ↦ C₀ + L * (‖X ω‖ + ‖Y ω‖)) 2 P :=
    ((memLp_const C₀).add ((hX_L2.norm.add hY_L2.norm).const_smul L)).ae_eq
      (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
  exact hB_L2.mono' hZ_meas (ae_of_all _ hbound)

private lemma memLp_two_of_lipschitz_one
    {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : E → F} {Y : Ω → E} {L : ℝ}
    (hφ_lip : ∀ y₁ y₂, ‖φ y₁ - φ y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hφ_meas : AEStronglyMeasurable (fun ω ↦ φ (Y ω)) P) (hY_L2 : MemLp Y 2 P) :
    MemLp (fun ω ↦ φ (Y ω)) 2 P := by
  refine memLp_two_of_linear_growth ‖φ 0‖ L hφ_meas (memLp_const (0 : E)) hY_L2 fun ω ↦ ?_
  have h1 := hφ_lip (Y ω) 0
  rw [sub_zero] at h1
  calc
    ‖φ (Y ω)‖ = ‖(φ (Y ω) - φ 0) + φ 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖φ (Y ω) - φ 0‖ + ‖φ 0‖ := norm_add_le _ _
    _ ≤ ‖φ 0‖ + L * (‖(0 : E)‖ + ‖Y ω‖) := by rw [norm_zero, zero_add]; linarith

private lemma memLp_two_of_lipschitz_two
    {Ω E₁ E₂ F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {h : E₁ → E₂ → F} {X : Ω → E₁} {Y : Ω → E₂} {L : ℝ}
    (hh : ∀ x₁ x₂ y₁ y₂, ‖h x₁ y₁ - h x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hmeas : AEStronglyMeasurable (fun ω ↦ h (X ω) (Y ω)) P)
    (hX_L2 : MemLp X 2 P) (hY_L2 : MemLp Y 2 P) :
    MemLp (fun ω ↦ h (X ω) (Y ω)) 2 P := by
  refine memLp_two_of_linear_growth ‖h 0 0‖ L hmeas hX_L2 hY_L2 fun ω ↦ ?_
  have h1 := hh (X ω) 0 (Y ω) 0
  simp only [sub_zero] at h1
  calc
    ‖h (X ω) (Y ω)‖ = ‖(h (X ω) (Y ω) - h 0 0) + h 0 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖h (X ω) (Y ω) - h 0 0‖ + ‖h 0 0‖ := norm_add_le _ _
    _ ≤ ‖h 0 0‖ + L * (‖X ω‖ + ‖Y ω‖) := by linarith

/-- Inductive propagation of strong `ℱ k`-measurability and `L^2(P)` membership for the coupled
two-time-scale stochastic approximation iterates `(x, y)` under joint `L`-Lipschitzness of
`(f, g)`, `L^2` initial states, and `L^2` martingale-difference noise. -/
theorem gradIter_stronglyAdapted_memLp_two
    {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {L : ℝ}
    (hL₀ : 0 ≤ L)
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {αs βs : ℕ → ℝ} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂}
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (y 0))
    (hx₀_L2 : MemLp (x 0) 2 P) (hy₀_L2 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = x k ω + αs k • (f (x k ω) (y k ω) - x k ω + M k ω))
    (hy_rec : ∀ k ω, y (k + 1) ω = y k ω + βs k • (g (x k ω) (y k ω) - y k ω + M' k ω))
    (k : ℕ) :
    StronglyMeasurable[ℱ k] (x k) ∧ StronglyMeasurable[ℱ k] (y k) ∧
      MemLp (x k) 2 P ∧ MemLp (y k) 2 P := by
  have hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
    fun x₁ x₂ y₁ y₂ ↦ by linarith [hfg_lip x₁ x₂ y₁ y₂, norm_nonneg (g x₁ y₁ - g x₂ y₂)]
  have hg_lip : ∀ x₁ x₂ y₁ y₂, ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
    fun x₁ x₂ y₁ y₂ ↦ by linarith [hfg_lip x₁ x₂ y₁ y₂, norm_nonneg (f x₁ y₁ - f x₂ y₂)]
  have hf_cont := continuous_uncurry_of_lipschitz hL₀ hf_lip
  have hg_cont := continuous_uncurry_of_lipschitz hL₀ hg_lip
  induction k with
  | zero => exact ⟨hx₀_meas, hy₀_meas, hx₀_L2, hy₀_L2⟩
  | succ m ih =>
    obtain ⟨hxm_meas, hym_meas, hxm_L2, hym_L2⟩ := ih
    have hfm_meas := hf_cont.comp_stronglyMeasurable (hxm_meas.prodMk hym_meas)
    have hgm_meas := hg_cont.comp_stronglyMeasurable (hxm_meas.prodMk hym_meas)
    have hfm_L2 := memLp_two_of_lipschitz_two hf_lip
      ((hfm_meas.mono (ℱ.le m)).aestronglyMeasurable) hxm_L2 hym_L2
    have hgm_L2 := memLp_two_of_lipschitz_two hg_lip
      ((hgm_meas.mono (ℱ.le m)).aestronglyMeasurable) hxm_L2 hym_L2
    rw [show x (m + 1) = fun ω ↦ x m ω + αs m • (f (x m ω) (y m ω) - x m ω + M m ω) from
        funext (hx_rec m),
      show y (m + 1) = fun ω ↦ y m ω + βs m • (g (x m ω) (y m ω) - y m ω + M' m ω) from
        funext (hy_rec m)]
    have hmono := ℱ.mono (Nat.le_succ m)
    refine ⟨(hxm_meas.mono hmono).add
        ((((hfm_meas.mono hmono).sub (hxm_meas.mono hmono)).add
          (hM_md.stronglyMeasurable_succ m)).const_smul (αs m)),
      (hym_meas.mono hmono).add
        ((((hgm_meas.mono hmono).sub (hym_meas.mono hmono)).add
          (hM'_md.stronglyMeasurable_succ m)).const_smul (βs m)),
      hxm_L2.add (((hfm_L2.sub hxm_L2).add (hM_L2 m)).const_smul (αs m)),
      hym_L2.add (((hgm_L2.sub hym_L2).add (hM'_L2 m)).const_smul (βs m))⟩

/-- Any `L`-smooth function composed with an `L²` process is integrable. -/
lemma integrable_of_hasLipschitzGrad_memLp_two
    {Ω E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {LJ : ℝ} {J : E₂ → ℝ} {gradJ : E₂ → E₂}
    (hJ_smooth : TauCeti.HasLipschitzGrad LJ J gradJ)
    {Y : Ω → E₂} (hY_meas : AEStronglyMeasurable Y P) (hY_L2 : MemLp Y 2 P) :
    Integrable (fun ω ↦ J (Y ω)) P := by
  have hcomp := hJ_smooth.continuous.comp_aestronglyMeasurable hY_meas
  have h1 : Integrable (fun _ : Ω ↦ |J 0|) P := integrable_const _
  have h2 : Integrable (fun ω ↦ ‖gradJ 0‖ * ‖Y ω‖) P :=
    (hY_L2.integrable one_le_two).norm.const_mul _
  have h3 : Integrable (fun ω ↦ (LJ / 2) * ‖Y ω‖ ^ 2) P :=
    (hY_L2.integrable_norm_pow (by norm_num)).const_mul _
  refine ((h1.add h2).add h3).mono' hcomp (ae_of_all _ fun ω ↦ ?_)
  have hsand := hJ_smooth.abs_sub_sub_inner_le 0 (Y ω)
  rw [sub_zero] at hsand
  have hcs : |⟪gradJ 0, Y ω⟫_ℝ| ≤ ‖gradJ 0‖ * ‖Y ω‖ := abs_real_inner_le_norm _ _
  have htri : |J (Y ω)| ≤ |J (Y ω) - J 0 - ⟪gradJ 0, Y ω⟫_ℝ| + |J 0| + |⟪gradJ 0, Y ω⟫_ℝ| := by
    have heq : J (Y ω) = (J (Y ω) - J 0 - ⟪gradJ 0, Y ω⟫_ℝ) + J 0 + ⟪gradJ 0, Y ω⟫_ℝ := by ring
    calc
      |J (Y ω)| = |(J (Y ω) - J 0 - ⟪gradJ 0, Y ω⟫_ℝ) + J 0 + ⟪gradJ 0, Y ω⟫_ℝ| := by rw [← heq]
      _ ≤ |(J (Y ω) - J 0 - ⟪gradJ 0, Y ω⟫_ℝ) + J 0| + |⟪gradJ 0, Y ω⟫_ℝ| := abs_add_le _ _
      _ ≤ |J (Y ω) - J 0 - ⟪gradJ 0, Y ω⟫_ℝ| + |J 0| + |⟪gradJ 0, Y ω⟫_ℝ| := by
        gcongr; exact abs_add_le _ _
  change ‖J (Y ω)‖ ≤ |J 0| + ‖gradJ 0‖ * ‖Y ω‖ + (LJ / 2) * ‖Y ω‖ ^ 2
  rw [Real.norm_eq_abs]
  linarith

/-- Strong `ℱ k`-measurability and `L²(P)` membership of `x*(Y)` and `∇J(Y)`. -/
lemma memLp_two_xStar_and_gradJ
    {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {gradJ : E₂ → E₂} {μ L : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hf_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL₀ : 0 ≤ L)
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hg_grad : ∀ y, g (fixedPointMap f hμ₀ hμ₁ hf_contr y) y - y = -gradJ y)
    {Y : Ω → E₂} {k : ℕ} (hY_meas : StronglyMeasurable[ℱ k] Y) (hY_L2 : MemLp Y 2 P) :
    MemLp (fun ω ↦ fixedPointMap f hμ₀ hμ₁ hf_contr (Y ω)) 2 P ∧
      StronglyMeasurable[ℱ k] (fun ω ↦ gradJ (Y ω)) ∧
      MemLp (fun ω ↦ gradJ (Y ω)) 2 P := by
  set xStar := fixedPointMap f hμ₀ hμ₁ hf_contr
  have hf_lip_y := hf_lip_y_of_joint hfg_lip
  have hxStar_cont : Continuous xStar := continuous_fixedPointMap f hμ₀ hμ₁ hf_contr hL₀ hf_lip_y
  have hxStar_meas : StronglyMeasurable[ℱ k] (fun ω ↦ xStar (Y ω)) :=
    hxStar_cont.comp_stronglyMeasurable hY_meas
  have hxStar_L2 : MemLp (fun ω ↦ xStar (Y ω)) 2 P :=
    memLp_two_of_lipschitz_one (norm_fixedPointMap_sub_le f hμ₀ hμ₁ hf_contr hf_lip_y)
      ((hxStar_meas.mono (ℱ.le k)).aestronglyMeasurable) hY_L2
  have hgradJ_lip := gradJ_lipschitz hμ₀ hμ₁ hf_contr hL₀ hfg_lip hg_grad
  have hLJ_nn := (gradSmoothnessConst_pos hμ₁ hL₀).le
  have hgradJ_cont : Continuous gradJ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨gradSmoothnessConst μ L, hLJ_nn⟩) fun y₁ y₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hgradJ_lip y₁ y₂).continuous
  have hgradJ_meas : StronglyMeasurable[ℱ k] (fun ω ↦ gradJ (Y ω)) :=
    hgradJ_cont.comp_stronglyMeasurable hY_meas
  have hgradJ_L2 : MemLp (fun ω ↦ gradJ (Y ω)) 2 P :=
    memLp_two_of_lipschitz_one hgradJ_lip
      ((hgradJ_meas.mono (ℱ.le k)).aestronglyMeasurable) hY_L2
  exact ⟨hxStar_L2, hgradJ_meas, hgradJ_L2⟩

end AdaptedAndMemLp

/-! ### 3. One-Step Tracking and Objective Descent Bounds -/

section OneStepBounds

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_add_add_sq_le_three_mul {E : Type*} [SeminormedAddCommGroup E] (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
    calc
      ‖u + v + w‖ ≤ ‖u + v‖ + ‖w‖ := norm_add_le (u + v) w
      _ ≤ (‖u‖ + ‖v‖) + ‖w‖ := by gcongr; exact norm_add_le u v
  have hsq : ‖u + v + w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖w‖ - ‖u‖)]

private lemma two_mul_le_amgm {θ a b : ℝ} (hθ : 0 < θ) :
    2 * (a * b) ≤ θ * a ^ 2 + (1 / θ) * b ^ 2 := by
  have hdiv : 0 ≤ (θ * a - b) ^ 2 / θ := div_nonneg (sq_nonneg _) hθ.le
  have heq : (θ * a - b) ^ 2 / θ = θ * a ^ 2 + (1 / θ) * b ^ 2 - 2 * (a * b) := by
    field_simp [hθ.ne']
    ring
  linarith

/-- Pointwise quadratic difference bound `‖y_{k+1} - y_k‖^2` in the smooth-gradient iteration. -/
lemma y_diff_sq_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₁ → E₂ → E₂} {gradJ : E₂ → E₂} {xStar : E₂ → E₁} {L βk : ℝ}
    (hg_lip_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hg_grad : ∀ y, g (xStar y) y - y = -gradJ y)
    {x₀ : E₁} {y₀ y₁ m₁ : E₂}
    (hy₁ : y₁ = y₀ + βk • (g x₀ y₀ - y₀ + m₁)) :
    ‖y₁ - y₀‖ ^ 2 ≤
      3 * L ^ 2 * βk ^ 2 * ‖x₀ - xStar y₀‖ ^ 2 + 3 * βk ^ 2 * ‖gradJ y₀‖ ^ 2 +
        3 * βk ^ 2 * ‖m₁‖ ^ 2 := by
  have hy_diff : y₁ - y₀ = βk • ((g x₀ y₀ - g (xStar y₀) y₀) + (-gradJ y₀) + m₁) := by
    rw [hy₁, ← hg_grad y₀]
    simp only [add_sub_cancel_left]
    congr 1
    abel
  rw [hy_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h3 := norm_add_add_sq_le_three_mul (g x₀ y₀ - g (xStar y₀) y₀) (-gradJ y₀) m₁
  have hg_sq : ‖g x₀ y₀ - g (xStar y₀) y₀‖ ^ 2 ≤ L ^ 2 * ‖x₀ - xStar y₀‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hg_lip_x x₀ (xStar y₀) y₀) 2
    simpa only [mul_pow] using h
  rw [norm_neg] at h3
  have h4 : ‖(g x₀ y₀ - g (xStar y₀) y₀) + (-gradJ y₀) + m₁‖ ^ 2 ≤
      3 * (L ^ 2 * ‖x₀ - xStar y₀‖ ^ 2 + ‖gradJ y₀‖ ^ 2 + ‖m₁‖ ^ 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h4 (sq_nonneg βk)
  linarith

/-- Unconditional second-moment bounds `𝔼[‖M k‖^2] ≤ c₂` and `𝔼[‖M' k‖^2] ≤ c₂`. -/
lemma integral_norm_sq_le_of_condExp_sum_le
    {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂} {c₂ : ℝ}
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hM_var : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₂)
    (k : ℕ) :
    ∫ ω, ‖M k ω‖ ^ 2 ∂P ≤ c₂ ∧ ∫ ω, ‖M' k ω‖ ^ 2 ∂P ≤ c₂ := by
  have hM_sq : Integrable (fun ω ↦ ‖M k ω‖ ^ 2) P := (hM_L2 k).integrable_norm_pow (by norm_num)
  have hM'_sq : Integrable (fun ω ↦ ‖M' k ω‖ ^ 2) P := (hM'_L2 k).integrable_norm_pow (by norm_num)
  have hmono1 : P[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] :=
    condExp_mono hM_sq (hM_sq.add hM'_sq) (ae_of_all _ fun ω ↦ le_add_of_nonneg_right (sq_nonneg _))
  have hmono2 : P[fun ω ↦ ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] :=
    condExp_mono hM'_sq (hM_sq.add hM'_sq) (ae_of_all _ fun ω ↦ le_add_of_nonneg_left (sq_nonneg _))
  constructor
  · calc
      ∫ ω, ‖M k ω‖ ^ 2 ∂P = ∫ ω, P[fun ω' ↦ ‖M k ω'‖ ^ 2 | ℱ k] ω ∂P :=
        (integral_condExp (ℱ.le k)).symm
      _ ≤ ∫ _ : Ω, c₂ ∂P :=
        integral_mono_ae integrable_condExp (integrable_const c₂) (hmono1.trans (hM_var k))
      _ = c₂ := by simp
  · calc
      ∫ ω, ‖M' k ω‖ ^ 2 ∂P = ∫ ω, P[fun ω' ↦ ‖M' k ω'‖ ^ 2 | ℱ k] ω ∂P :=
        (integral_condExp (ℱ.le k)).symm
      _ ≤ ∫ _ : Ω, c₂ ∂P :=
        integral_mono_ae integrable_condExp (integrable_const c₂) (hmono2.trans (hM_var k))
      _ = c₂ := by simp

private lemma tracking_pointwise_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {gradJ : E₂ → E₂} {μ L : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hf_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL₀ : 0 ≤ L)
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hg_grad : ∀ y, g (fixedPointMap f hμ₀ hμ₁ hf_contr y) y - y = -gradJ y)
    {αk βk : ℝ} (hαk_pos : 0 < αk) (hαk_le1 : αk ≤ 1) (hβk_sq : βk ^ 2 ≤ αk ^ 3)
    (hα_track : ((1 - μ) ^ 2 + 6 * (L / (1 - μ)) ^ 2 * L ^ 2 +
      6 * (L / (1 - μ)) ^ 2 * L ^ 2 / (1 - μ)) * αk ≤ (1 - μ) / 2)
    {x₀ x₁ m₀ : E₁} {y₀ y₁ m₁ : E₂}
    (hx₁ : x₁ = x₀ + αk • (f x₀ y₀ - x₀ + m₀))
    (hy₁ : y₁ = y₀ + βk • (g x₀ y₀ - y₀ + m₁)) :
    let xStar := fixedPointMap f hμ₀ hμ₁ hf_contr
    let μ' : ℝ := 1 - μ
    let L₀ : ℝ := L / μ'
    let D₆ : ℝ := 6 * L₀ ^ 2 * (1 + 1 / μ')
    let Δx : E₁ := x₀ - xStar y₀ + αk • (f x₀ y₀ - x₀)
    ‖x₁ - xStar y₁‖ ^ 2 - 2 * αk * ⟪Δx, m₀⟫_ℝ ≤
      (1 - μ' * αk) * ‖x₀ - xStar y₀‖ ^ 2 + D₆ * αk ^ 2 * ‖gradJ y₀‖ ^ 2 +
        2 * αk ^ 2 * ‖m₀‖ ^ 2 + D₆ * αk ^ 2 * ‖m₁‖ ^ 2 := by
  intro xStar μ' L₀ D₆ Δx
  have hμ'_pos : 0 < μ' := sub_pos.mpr hμ₁
  have hL₀_nn : 0 ≤ L₀ := div_nonneg hL₀ hμ'_pos.le
  have hxStar_sq : ‖xStar y₀ - xStar y₁‖ ^ 2 ≤ L₀ ^ 2 * ‖y₁ - y₀‖ ^ 2 := by
    have hxStar_lip :=
      norm_fixedPointMap_sub_le f hμ₀ hμ₁ hf_contr (hf_lip_y_of_joint hfg_lip) y₀ y₁
    rw [norm_sub_rev y₀ y₁] at hxStar_lip
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hxStar_lip 2
  have hy_diff_sq := y_diff_sq_le (hg_lip_x_of_joint hfg_lip) hg_grad hy₁
  have hΔx_eq : Δx = (1 - αk) • (x₀ - xStar y₀) + αk • (f x₀ y₀ - f (xStar y₀) y₀) := by
    have hfix : f (xStar y₀) y₀ = xStar y₀ := fixedPointMap_eq f hμ₀ hμ₁ hf_contr y₀
    dsimp only [Δx]; rw [hfix]; module
  have hΔx_norm : ‖Δx‖ ≤ (1 - μ' * αk) * ‖x₀ - xStar y₀‖ := by
    rw [hΔx_eq]
    have h1 : ‖(1 - αk) • (x₀ - xStar y₀)‖ = (1 - αk) * ‖x₀ - xStar y₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have h2 : ‖αk • (f x₀ y₀ - f (xStar y₀) y₀)‖ ≤ αk * (μ * ‖x₀ - xStar y₀‖) := by
      rw [norm_smul, Real.norm_of_nonneg hαk_pos.le]
      exact mul_le_mul_of_nonneg_left (hf_contr x₀ (xStar y₀) y₀) hαk_pos.le
    calc
      ‖(1 - αk) • (x₀ - xStar y₀) + αk • (f x₀ y₀ - f (xStar y₀) y₀)‖
          ≤ ‖(1 - αk) • (x₀ - xStar y₀)‖ + ‖αk • (f x₀ y₀ - f (xStar y₀) y₀)‖ := norm_add_le _ _
      _ ≤ (1 - αk) * ‖x₀ - xStar y₀‖ + αk * (μ * ‖x₀ - xStar y₀‖) := by linarith
      _ = (1 - μ' * αk) * ‖x₀ - xStar y₀‖ := by dsimp only [μ']; ring
  have hΔx_sq : ‖Δx‖ ^ 2 ≤ (1 - μ' * αk) ^ 2 * ‖x₀ - xStar y₀‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hΔx_norm 2
  have hΔx_sq_le1 : ‖Δx‖ ^ 2 ≤ ‖x₀ - xStar y₀‖ ^ 2 := by
    have h01 : 0 ≤ 1 - μ' * αk := by
      nlinarith only [hμ'_pos.le, hαk_pos.le, hαk_le1, show μ' ≤ 1 by dsimp only [μ']; linarith]
    have hle1 : 1 - μ' * αk ≤ 1 := by linarith [mul_nonneg hμ'_pos.le hαk_pos.le]
    have hsq1 : (1 - μ' * αk) ^ 2 ≤ 1 := by nlinarith
    exact hΔx_sq.trans (mul_le_of_le_one_left (sq_nonneg _) hsq1)
  set err : E₁ := αk • m₀ + (xStar y₀ - xStar y₁)
  have he₁_eq : x₁ - xStar y₁ = Δx + err := by
    dsimp only [Δx, err]; rw [hx₁, smul_add]; abel
  have herr_sq : ‖err‖ ^ 2 ≤ 2 * αk ^ 2 * ‖m₀‖ ^ 2 + 2 * L₀ ^ 2 * ‖y₁ - y₀‖ ^ 2 := by
    have h2 := norm_add_sq_le_two_mul (αk • m₀) (xStar y₀ - xStar y₁)
    rw [norm_smul, Real.norm_of_nonneg hαk_pos.le, mul_pow] at h2
    nlinarith only [h2, hxStar_sq]
  have hcross : 2 * ⟪Δx, err⟫_ℝ - 2 * αk * ⟪Δx, m₀⟫_ℝ ≤
      (μ' * αk / 2) * ‖x₀ - xStar y₀‖ ^ 2 + (2 * L₀ ^ 2 / (μ' * αk)) * ‖y₁ - y₀‖ ^ 2 := by
    have hlin : 2 * ⟪Δx, err⟫_ℝ - 2 * αk * ⟪Δx, m₀⟫_ℝ = 2 * ⟪Δx, xStar y₀ - xStar y₁⟫_ℝ := by
      dsimp only [err]; rw [inner_add_right, real_inner_smul_right]; ring
    rw [hlin]
    have hcs : 2 * ⟪Δx, xStar y₀ - xStar y₁⟫_ℝ ≤ 2 * (‖Δx‖ * ‖xStar y₀ - xStar y₁‖) := by
      linarith only [real_inner_le_norm Δx (xStar y₀ - xStar y₁)]
    have hθ : 0 < μ' * αk / 2 := by positivity
    have hamgm : 2 * (‖Δx‖ * ‖xStar y₀ - xStar y₁‖) ≤
        (μ' * αk / 2) * ‖Δx‖ ^ 2 + (2 / (μ' * αk)) * ‖xStar y₀ - xStar y₁‖ ^ 2 := by
      simpa only [one_div_div, div_div_eq_mul_div, one_mul] using
        two_mul_le_amgm (a := ‖Δx‖) (b := ‖xStar y₀ - xStar y₁‖) hθ
    have h1 := mul_le_mul_of_nonneg_left hΔx_sq_le1 hθ.le
    have h2 := mul_le_mul_of_nonneg_left hxStar_sq (show 0 ≤ 2 / (μ' * αk) by positivity)
    have h2_eq : (2 / (μ' * αk)) * (L₀ ^ 2 * ‖y₁ - y₀‖ ^ 2) =
        (2 * L₀ ^ 2 / (μ' * αk)) * ‖y₁ - y₀‖ ^ 2 := by ring
    linarith only [hcs, hamgm, h1, h2, h2_eq]
  have hexp : ‖x₁ - xStar y₁‖ ^ 2 = ‖Δx‖ ^ 2 + 2 * ⟪Δx, err⟫_ℝ + ‖err‖ ^ 2 := by
    rw [he₁_eq, norm_add_sq_real]
  have hβ_le_α : βk ^ 2 ≤ αk ^ 2 := by nlinarith only [hβk_sq, hαk_le1, sq_nonneg αk]
  have hβ_div_α : βk ^ 2 / αk ≤ αk ^ 2 :=
    (div_le_iff₀ hαk_pos).mpr (hβk_sq.trans_eq (by ring))
  have hy_weighted : (2 * L₀ ^ 2 + 2 * L₀ ^ 2 / (μ' * αk)) * ‖y₁ - y₀‖ ^ 2 ≤
      (6 * L₀ ^ 2 * L ^ 2 * βk ^ 2 + 6 * L₀ ^ 2 * L ^ 2 / μ' * (βk ^ 2 / αk)) *
        ‖x₀ - xStar y₀‖ ^ 2 +
      D₆ * αk ^ 2 * ‖gradJ y₀‖ ^ 2 + D₆ * αk ^ 2 * ‖m₁‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hy_diff_sq
      (show 0 ≤ 2 * L₀ ^ 2 + 2 * L₀ ^ 2 / (μ' * αk) by positivity)
    have hc1 : (2 * L₀ ^ 2 + 2 * L₀ ^ 2 / (μ' * αk)) * (3 * L ^ 2 * βk ^ 2) =
        6 * L₀ ^ 2 * L ^ 2 * βk ^ 2 + 6 * L₀ ^ 2 * L ^ 2 / μ' * (βk ^ 2 / αk) := by
      field_simp [hμ'_pos.ne', hαk_pos.ne']; ring
    have hc2 : (2 * L₀ ^ 2 + 2 * L₀ ^ 2 / (μ' * αk)) * (3 * βk ^ 2) =
        6 * L₀ ^ 2 * βk ^ 2 + (6 * L₀ ^ 2 / μ') * (βk ^ 2 / αk) := by
      field_simp [hμ'_pos.ne', hαk_pos.ne']; ring
    have hc3 : 6 * L₀ ^ 2 * βk ^ 2 + (6 * L₀ ^ 2 / μ') * (βk ^ 2 / αk) ≤ D₆ * αk ^ 2 := by
      have ha1 := mul_le_mul_of_nonneg_left hβ_le_α (show 0 ≤ 6 * L₀ ^ 2 by positivity)
      have ha2 := mul_le_mul_of_nonneg_left hβ_div_α (show 0 ≤ 6 * L₀ ^ 2 / μ' by positivity)
      have hD₆_eq : D₆ * αk ^ 2 = 6 * L₀ ^ 2 * αk ^ 2 + (6 * L₀ ^ 2 / μ') * αk ^ 2 := by
        dsimp only [D₆]; ring
      linarith only [ha1, ha2, hD₆_eq]
    have hgrad_le := mul_le_mul_of_nonneg_right hc3 (sq_nonneg ‖gradJ y₀‖)
    have hm1_le := mul_le_mul_of_nonneg_right hc3 (sq_nonneg ‖m₁‖)
    have hdist : (2 * L₀ ^ 2 + 2 * L₀ ^ 2 / (μ' * αk)) *
          (3 * L ^ 2 * βk ^ 2 * ‖x₀ - xStar y₀‖ ^ 2 + 3 * βk ^ 2 * ‖gradJ y₀‖ ^ 2 +
            3 * βk ^ 2 * ‖m₁‖ ^ 2) =
        (6 * L₀ ^ 2 * L ^ 2 * βk ^ 2 + 6 * L₀ ^ 2 * L ^ 2 / μ' * (βk ^ 2 / αk)) *
            ‖x₀ - xStar y₀‖ ^ 2 +
          (6 * L₀ ^ 2 * βk ^ 2 + (6 * L₀ ^ 2 / μ') * (βk ^ 2 / αk)) * ‖gradJ y₀‖ ^ 2 +
          (6 * L₀ ^ 2 * βk ^ 2 + (6 * L₀ ^ 2 / μ') * (βk ^ 2 / αk)) * ‖m₁‖ ^ 2 := by
      linear_combination (‖x₀ - xStar y₀‖ ^ 2) * hc1 + (‖gradJ y₀‖ ^ 2) * hc2 +
        (‖m₁‖ ^ 2) * hc2
    linarith only [h1, hdist, hgrad_le, hm1_le]
  have he₀_coef : (1 - μ' * αk) ^ 2 + μ' * αk / 2 +
      (6 * L₀ ^ 2 * L ^ 2 * βk ^ 2 + 6 * L₀ ^ 2 * L ^ 2 / μ' * (βk ^ 2 / αk)) ≤ 1 - μ' * αk := by
    have h1 := mul_le_mul_of_nonneg_left hβ_le_α (show 0 ≤ 6 * L₀ ^ 2 * L ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hβ_div_α (show 0 ≤ 6 * L₀ ^ 2 * L ^ 2 / μ' by positivity)
    have h3 : (μ' ^ 2 + 6 * L₀ ^ 2 * L ^ 2 + 6 * L₀ ^ 2 * L ^ 2 / μ') * αk ^ 2 ≤ (μ' / 2) * αk := by
      have hm := mul_le_mul_of_nonneg_right hα_track hαk_pos.le
      have hL : (μ' ^ 2 + 6 * L₀ ^ 2 * L ^ 2 + 6 * L₀ ^ 2 * L ^ 2 / μ') * αk ^ 2 =
          ((1 - μ) ^ 2 + 6 * (L / (1 - μ)) ^ 2 * L ^ 2 +
            6 * (L / (1 - μ)) ^ 2 * L ^ 2 / (1 - μ)) * αk * αk := by dsimp only [μ', L₀]; ring
      linarith only [hm, hL]
    have hexp_sq : (1 - μ' * αk) ^ 2 + μ' * αk / 2 =
        1 - μ' * αk + (μ' ^ 2 * αk ^ 2 - (μ' / 2) * αk) := by ring
    have hpoly : (μ' ^ 2 + 6 * L₀ ^ 2 * L ^ 2 + 6 * L₀ ^ 2 * L ^ 2 / μ') * αk ^ 2 =
        μ' ^ 2 * αk ^ 2 + 6 * L₀ ^ 2 * L ^ 2 * αk ^ 2 +
          6 * L₀ ^ 2 * L ^ 2 / μ' * αk ^ 2 := by ring
    linarith only [h1, h2, h3, hexp_sq, hpoly]
  have he₀_term := mul_le_mul_of_nonneg_right he₀_coef (sq_nonneg ‖x₀ - xStar y₀‖)
  have hcombine : (1 - μ' * αk) ^ 2 * ‖x₀ - xStar y₀‖ ^ 2 + (μ' * αk / 2) * ‖x₀ - xStar y₀‖ ^ 2 +
        (6 * L₀ ^ 2 * L ^ 2 * βk ^ 2 + 6 * L₀ ^ 2 * L ^ 2 / μ' * (βk ^ 2 / αk)) *
          ‖x₀ - xStar y₀‖ ^ 2 =
      ((1 - μ' * αk) ^ 2 + μ' * αk / 2 +
        (6 * L₀ ^ 2 * L ^ 2 * βk ^ 2 + 6 * L₀ ^ 2 * L ^ 2 / μ' * (βk ^ 2 / αk))) *
          ‖x₀ - xStar y₀‖ ^ 2 := by ring
  linarith only [hexp, hΔx_sq, herr_sq, hcross, hy_weighted, he₀_term, hcombine]

/-- One-step mean-square tracking bound for the fast iterate error `‖x_k - x*(y_k)‖^2`:
under `α ≤ gradStepSizeThreshold μ L`,
`𝔼[‖x_{k+1} - x*(y_{k+1})‖^2] ≤ (1 - (1 - μ) α_k) 𝔼[‖x_k - x*(y_k)‖^2] +`
`D₆ α_k^2 𝔼[‖∇J(y_k)‖^2] + D₇ α_k^2`. -/
theorem grad_tracking_one_step_le
    {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {gradJ : E₂ → E₂} {μ L c₂ α β a b K₁ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (hf_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL₀ : 0 ≤ L)
    (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hg_grad : ∀ y, g (fixedPointMap f hμ₀ hμ₁ hf_contr y) y - y = -gradJ y)
    {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hM_var : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ c₂)
    (hstep : IsGradStepSize α β a b K₁)
    (hα_le : α ≤ gradStepSizeThreshold μ L)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂}
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (y 0))
    (hx₀_L2 : MemLp (x 0) 2 P) (hy₀_L2 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω,
      x (k + 1) ω = x k ω + polyStepSize α K₁ a k • (f (x k ω) (y k ω) - x k ω + M k ω))
    (hy_rec : ∀ k ω,
      y (k + 1) ω = y k ω + polyStepSize β K₁ b k • (g (x k ω) (y k ω) - y k ω + M' k ω))
    (k : ℕ) :
    let xStar := fixedPointMap f hμ₀ hμ₁ hf_contr
    let μ' : ℝ := 1 - μ
    let L₀ : ℝ := L / μ'
    let D₆ : ℝ := 6 * L₀ ^ 2 * (1 + 1 / μ')
    let D₇ : ℝ := 2 * c₂ * (1 + 3 * L₀ ^ 2 + 3 * L₀ ^ 2 / μ')
    let αk : ℝ := polyStepSize α K₁ a k
    ∫ ω, ‖x (k + 1) ω - xStar (y (k + 1) ω)‖ ^ 2 ∂P ≤
      (1 - μ' * αk) * ∫ ω, ‖x k ω - xStar (y k ω)‖ ^ 2 ∂P +
        D₆ * αk ^ 2 * ∫ ω, ‖gradJ (y k ω)‖ ^ 2 ∂P + D₇ * αk ^ 2 := by
  intro xStar μ' L₀ D₆ D₇ αk
  have hα₁ : α ≤ 1 := hα_le.trans (gradStepSizeThreshold_le_one μ L)
  have hαk_pos := hstep.alpha_seq_pos k
  have hαk_le1 : αk ≤ 1 := (hstep.alpha_seq_le_alpha k).trans hα₁
  have hα_track : ((1 - μ) ^ 2 + 6 * (L / (1 - μ)) ^ 2 * L ^ 2 +
      6 * (L / (1 - μ)) ^ 2 * L ^ 2 / (1 - μ)) * αk ≤ (1 - μ) / 2 := by
    have hμ' : 0 < 1 - μ := sub_pos.mpr hμ₁
    have hL₀_nn : 0 ≤ L / (1 - μ) := div_nonneg hL₀ hμ'.le
    have hcoef_nn : 0 ≤ (1 - μ) ^ 2 + 6 * (L / (1 - μ)) ^ 2 * L ^ 2 +
        6 * (L / (1 - μ)) ^ 2 * L ^ 2 / (1 - μ) := by positivity
    exact (mul_le_mul_of_nonneg_left (hstep.alpha_seq_le_alpha k) hcoef_nn).trans
      (gradStepSizeThreshold_track_bound hμ₁ hL₀ hα_le)
  have hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
    fun x₁ x₂ y₁ y₂ ↦ by linarith [hfg_lip x₁ x₂ y₁ y₂, norm_nonneg (g x₁ y₁ - g x₂ y₂)]
  have hf_lip_y := hf_lip_y_of_joint hfg_lip
  have hf_cont := continuous_uncurry_of_lipschitz hL₀ hf_lip
  have hxStar_cont := continuous_fixedPointMap f hμ₀ hμ₁ hf_contr hL₀ hf_lip_y
  obtain ⟨hxk_meas, hyk_meas, hxk_L2, hyk_L2⟩ := gradIter_stronglyAdapted_memLp_two hL₀ hfg_lip
    hM_md hM'_md hM_L2 hM'_L2 hx₀_meas hy₀_meas hx₀_L2 hy₀_L2 hx_rec hy_rec k
  obtain ⟨_, hyk1_meas, hxk1_L2, hyk1_L2⟩ := gradIter_stronglyAdapted_memLp_two hL₀ hfg_lip
    hM_md hM'_md hM_L2 hM'_L2 hx₀_meas hy₀_meas hx₀_L2 hy₀_L2 hx_rec hy_rec (k + 1)
  obtain ⟨hxStar_yk_L2, hgradJ_meas, hgradJ_L2⟩ :=
    memLp_two_xStar_and_gradJ hμ₀ hμ₁ hf_contr hL₀ hfg_lip hg_grad hyk_meas hyk_L2
  obtain ⟨hxStar_yk1_L2, _, _⟩ :=
    memLp_two_xStar_and_gradJ hμ₀ hμ₁ hf_contr hL₀ hfg_lip hg_grad hyk1_meas hyk1_L2
  have hxStar_yk_meas : StronglyMeasurable[ℱ k] (fun ω ↦ xStar (y k ω)) :=
    hxStar_cont.comp_stronglyMeasurable hyk_meas
  have hfk_meas : StronglyMeasurable[ℱ k] (fun ω ↦ f (x k ω) (y k ω)) :=
    hf_cont.comp_stronglyMeasurable (hxk_meas.prodMk hyk_meas)
  have hfk_L2 := memLp_two_of_lipschitz_two hf_lip
    ((hfk_meas.mono (ℱ.le k)).aestronglyMeasurable) hxk_L2 hyk_L2
  let Δx : Ω → E₁ := fun ω ↦ x k ω - xStar (y k ω) + αk • (f (x k ω) (y k ω) - x k ω)
  have hΔx_meas : StronglyMeasurable[ℱ k] Δx :=
    (hxk_meas.sub hxStar_yk_meas).add ((hfk_meas.sub hxk_meas).const_smul αk)
  have hΔx_L2 : MemLp Δx 2 P := (hxk_L2.sub hxStar_yk_L2).add ((hfk_L2.sub hxk_L2).const_smul αk)
  have hek_sq_int : Integrable (fun ω ↦ ‖x k ω - xStar (y k ω)‖ ^ 2) P :=
    (hxk_L2.sub hxStar_yk_L2).integrable_norm_pow (by norm_num)
  have hek1_sq_int : Integrable (fun ω ↦ ‖x (k + 1) ω - xStar (y (k + 1) ω)‖ ^ 2) P :=
    (hxk1_L2.sub hxStar_yk1_L2).integrable_norm_pow (by norm_num)
  have hcross_int : Integrable (fun ω ↦ 2 * αk * ⟪Δx ω, M k ω⟫_ℝ) P :=
    (hM_md.integrable_inner_left hΔx_L2 (hM_L2 k)).const_mul (2 * αk)
  have hcross_zero := hM_md.integral_inner_left_eq_zero hΔx_meas hΔx_L2 (hM_L2 k)
  have hgrad_sq_int : Integrable (fun ω ↦ ‖gradJ (y k ω)‖ ^ 2) P :=
    hgradJ_L2.integrable_norm_pow (by norm_num)
  have hMk_sq_int : Integrable (fun ω ↦ ‖M k ω‖ ^ 2) P :=
    (hM_L2 k).integrable_norm_pow (by norm_num)
  have hM'k_sq_int : Integrable (fun ω ↦ ‖M' k ω‖ ^ 2) P :=
    (hM'_L2 k).integrable_norm_pow (by norm_num)
  have hint_mono :
      ∫ ω, (‖x (k + 1) ω - xStar (y (k + 1) ω)‖ ^ 2 - 2 * αk * ⟪Δx ω, M k ω⟫_ℝ) ∂P ≤
        ∫ ω, (((1 - μ' * αk) * ‖x k ω - xStar (y k ω)‖ ^ 2 +
            D₆ * αk ^ 2 * ‖gradJ (y k ω)‖ ^ 2) +
          2 * αk ^ 2 * ‖M k ω‖ ^ 2) + D₆ * αk ^ 2 * ‖M' k ω‖ ^ 2 ∂P :=
    integral_mono (hek1_sq_int.sub hcross_int)
      (((hek_sq_int.const_mul (1 - μ' * αk)).add (hgrad_sq_int.const_mul (D₆ * αk ^ 2))).add
        (hMk_sq_int.const_mul (2 * αk ^ 2)) |>.add (hM'k_sq_int.const_mul (D₆ * αk ^ 2)))
      (fun ω ↦ by
        exact tracking_pointwise_le hμ₀ hμ₁ hf_contr hL₀ hfg_lip hg_grad hαk_pos hαk_le1
          (hstep.beta_sq_le_alpha_cube k) hα_track (hx_rec k ω) (hy_rec k ω))
  rw [integral_sub hek1_sq_int hcross_int, integral_const_mul, hcross_zero, mul_zero, sub_zero,
    integral_add (f := fun ω ↦ ((1 - μ' * αk) * ‖x k ω - xStar (y k ω)‖ ^ 2 +
        D₆ * αk ^ 2 * ‖gradJ (y k ω)‖ ^ 2) + 2 * αk ^ 2 * ‖M k ω‖ ^ 2)
      (((hek_sq_int.const_mul (1 - μ' * αk)).add (hgrad_sq_int.const_mul (D₆ * αk ^ 2))).add
        (hMk_sq_int.const_mul (2 * αk ^ 2)))
      (hM'k_sq_int.const_mul (D₆ * αk ^ 2)),
    integral_add (f := fun ω ↦ (1 - μ' * αk) * ‖x k ω - xStar (y k ω)‖ ^ 2 +
        D₆ * αk ^ 2 * ‖gradJ (y k ω)‖ ^ 2)
      ((hek_sq_int.const_mul (1 - μ' * αk)).add (hgrad_sq_int.const_mul (D₆ * αk ^ 2)))
      (hMk_sq_int.const_mul (2 * αk ^ 2)),
    integral_add (hek_sq_int.const_mul (1 - μ' * αk)) (hgrad_sq_int.const_mul (D₆ * αk ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hint_mono
  obtain ⟨hM_bd, hM'_bd⟩ := integral_norm_sq_le_of_condExp_sum_le hM_L2 hM'_L2 hM_var k
  have hμ'_pos : 0 < μ' := sub_pos.mpr hμ₁
  have hL₀_nn : 0 ≤ L₀ := div_nonneg hL₀ hμ'_pos.le
  have hD₆_nn : 0 ≤ D₆ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hM_bd (show 0 ≤ 2 * αk ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hM'_bd (show 0 ≤ D₆ * αk ^ 2 by positivity)
  have hD₇_eq : 2 * αk ^ 2 * c₂ + D₆ * αk ^ 2 * c₂ = D₇ * αk ^ 2 := by dsimp only [D₆, D₇]; ring
  linarith


end OneStepBounds

end Papers.arxiv_2501_10806
