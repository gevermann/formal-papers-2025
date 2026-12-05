module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Otani, Takeru Matsuda, "Wasserstein
   projection estimators for circular distributions", arXiv:2510.18367,
   https://arxiv.org/abs/2510.18367. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18367.CircleScoreDQM
public import Papers.arxiv_2510_18367.CircularMoments
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Defs

import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sine-Skewed von Mises Distribution, Fisher Information, and Identifiability

Formalizes the sine-skewed von Mises circular distribution
`p(x | μ, κ, λ) = (2π I_0(κ))⁻¹ exp(κ cos(x - μ)) (1 + λ sin(x - μ))` from Section 3.3 of
Otani and Matsuda, *Wasserstein projection estimators for circular distributions*
(`arXiv:2510.18367v2`), including its `3 × 3` Fisher information matrix, all six score-product
identities, differentiability in quadratic mean (`InformationTheory.HasLinearScoreOpAt`), positive
semidefiniteness of the Fisher information matrix, and location and joint identifiability.

All definitions and theorems are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 3.3 (`West_circle_arxiv_v2.tex`, lines 507–527): sine-skewed von Mises density and
  `3 × 3` Fisher information matrix.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosSSVM : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Sine-skewed von Mises density and measure -/

/-- Haar density of the sine-skewed von Mises distribution with mean `m`, concentration `κ`, and
skewness `λ` (`West_circle_arxiv_v2.tex`, Section 3.3). -/
@[expose]
def sineSkewedVonMisesPDFReal
    (m : AddCircle (2 * π)) (κ lam : ℝ) (θ : AddCircle (2 * π)) : ℝ :=
  vonMisesPDFReal m κ θ * (1 + lam * Real.sin_periodic.lift (θ - m))

/-- Defining formula for `sineSkewedVonMisesPDFReal`. -/
theorem sineSkewedVonMisesPDFReal_def (m : AddCircle (2 * π)) (κ lam : ℝ) :
    sineSkewedVonMisesPDFReal m κ lam =
      fun θ ↦ vonMisesPDFReal m κ θ * (1 + lam * Real.sin_periodic.lift (θ - m)) := rfl

/-- Pointwise evaluation of `sineSkewedVonMisesPDFReal`. -/
@[simp]
theorem sineSkewedVonMisesPDFReal_apply
    (m : AddCircle (2 * π)) (κ lam : ℝ) (θ : AddCircle (2 * π)) :
    sineSkewedVonMisesPDFReal m κ lam θ =
      vonMisesPDFReal m κ θ * (1 + lam * Real.sin_periodic.lift (θ - m)) := rfl

/-- The sine-skewed von Mises probability measure on `AddCircle (2 * π)`. -/
@[expose]
def sineSkewedVonMisesMeasure
    (m : AddCircle (2 * π)) (κ lam : ℝ) : Measure (AddCircle (2 * π)) :=
  AddCircle.haarAddCircle.withDensity fun θ ↦ ENNReal.ofReal (sineSkewedVonMisesPDFReal m κ lam θ)

/-- Defining formula for `sineSkewedVonMisesMeasure`. -/
theorem sineSkewedVonMisesMeasure_def (m : AddCircle (2 * π)) (κ lam : ℝ) :
    sineSkewedVonMisesMeasure m κ lam =
      AddCircle.haarAddCircle.withDensity
        fun θ ↦ ENNReal.ofReal (sineSkewedVonMisesPDFReal m κ lam θ) := rfl

/-- Set evaluation of `sineSkewedVonMisesMeasure`. -/
@[simp]
theorem sineSkewedVonMisesMeasure_apply
    (m : AddCircle (2 * π)) (κ lam : ℝ) (s : Set (AddCircle (2 * π))) :
    sineSkewedVonMisesMeasure m κ lam s =
      (AddCircle.haarAddCircle.withDensity
        fun θ ↦ ENNReal.ofReal (sineSkewedVonMisesPDFReal m κ lam θ)) s := rfl

/-- Nonnegativity of `sineSkewedVonMisesPDFReal` for `λ ∈ [-1, 1]`. -/
theorem sineSkewedVonMisesPDFReal_nonneg
    (m : AddCircle (2 * π)) (κ : ℝ) {lam : ℝ} (hlam : lam ∈ Icc (-1) 1)
    (θ : AddCircle (2 * π)) : 0 ≤ sineSkewedVonMisesPDFReal m κ lam θ := by
  refine mul_nonneg (vonMisesPDFReal_pos m κ θ).le ?_
  have habs : |lam * Real.sin_periodic.lift (θ - m)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_le.mpr hlam, abs_sin_periodic_lift_le_one (θ - m),
      abs_nonneg lam, abs_nonneg (Real.sin_periodic.lift (θ - m))]
  linarith [(abs_le.mp habs).1]

/-- Strict positivity of `sineSkewedVonMisesPDFReal` for `λ ∈ (-1, 1)`. -/
theorem sineSkewedVonMisesPDFReal_pos
    (m : AddCircle (2 * π)) (κ : ℝ) {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1)
    (θ : AddCircle (2 * π)) : 0 < sineSkewedVonMisesPDFReal m κ lam θ := by
  refine mul_pos (vonMisesPDFReal_pos m κ θ) ?_
  have habs : |lam * Real.sin_periodic.lift (θ - m)| < 1 := by
    rw [abs_mul]; nlinarith [abs_lt.mpr hlam, abs_sin_periodic_lift_le_one (θ - m),
      abs_nonneg lam, abs_nonneg (Real.sin_periodic.lift (θ - m))]
  linarith [(abs_lt.mp habs).1]

private lemma continuous_sineSkewedVonMisesPDFReal
    (m : AddCircle (2 * π)) (κ lam : ℝ) : Continuous (sineSkewedVonMisesPDFReal m κ lam) :=
  (continuous_vonMisesPDFReal m κ).mul
    (continuous_const.add (continuous_const.mul (continuous_sin_periodic_lift_sub m)))

private lemma isFiniteMeasure_sineSkewedVonMisesMeasure
    (m : AddCircle (2 * π)) (κ lam : ℝ) : IsFiniteMeasure (sineSkewedVonMisesMeasure m κ lam) := by
  refine ⟨?_⟩
  rw [sineSkewedVonMisesMeasure_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_sineSkewedVonMisesPDFReal m κ lam).continuousOn
  exact (lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans (hC θ (mem_univ θ)))).trans_lt (by simp [ENNReal.ofReal_lt_top])

/-- The sine-skewed von Mises density integrates to `1` with respect to `AddCircle.haarAddCircle`
for all `κ, λ ∈ ℝ`. -/
theorem integral_sineSkewedVonMisesPDFReal (m : AddCircle (2 * π)) (κ lam : ℝ) :
    ∫ θ, sineSkewedVonMisesPDFReal m κ lam θ ∂AddCircle.haarAddCircle = 1 := by
  have hint_odd :
      Integrable (fun θ ↦ vonMisesPDFReal m κ θ * Real.sin_periodic.lift (θ - m))
        AddCircle.haarAddCircle :=
    integrable_haarAddCircle_of_continuous
      ((continuous_vonMisesPDFReal m κ).mul (continuous_sin_periodic_lift_sub m))
  have hsplit : (fun θ ↦ sineSkewedVonMisesPDFReal m κ lam θ) =
      fun θ ↦ vonMisesPDFReal m κ θ +
        lam * (vonMisesPDFReal m κ θ * Real.sin_periodic.lift (θ - m)) := by
    funext θ; simp only [sineSkewedVonMisesPDFReal_apply]; ring
  have hodd :
      ∫ θ, vonMisesPDFReal m κ θ * Real.sin_periodic.lift (θ - m) ∂AddCircle.haarAddCircle = 0 := by
    have heq : (fun θ : AddCircle (2 * π) ↦
          vonMisesPDFReal m κ θ * Real.sin_periodic.lift (θ - m)) =
        fun θ ↦ (fun α ↦ vonMisesPDFReal 0 κ α * Real.sin_periodic.lift α) (θ - m) := by
      funext θ; simp only [vonMisesPDFReal_def, sub_zero]
    rw [heq]
    rw [integral_haarAddCircle_shift_sub m
      (fun α ↦ vonMisesPDFReal 0 κ α * Real.sin_periodic.lift α)]
    have hpi : ∫ x in -π..π, vonMisesPDFReal 0 κ (x : AddCircle (2 * π)) *
        Real.sin_periodic.lift (x : AddCircle (2 * π)) = 0 := by
      refine intervalIntegral_pi_eq_zero_of_odd fun x ↦ ?_
      simp only [vonMisesPDFReal_def, Function.Periodic.lift_coe, sub_zero, Real.cos_neg,
        Real.sin_neg]; ring
    rw [hpi, mul_zero]
  rw [hsplit, integral_add (integrable_haarAddCircle_of_continuous (continuous_vonMisesPDFReal m κ))
    (hint_odd.const_mul lam), integral_const_mul, integral_vonMisesPDFReal, hodd]; ring

/-- `sineSkewedVonMisesMeasure m κ lam` is a probability measure whenever `λ ∈ [-1, 1]`. -/
theorem isProbabilityMeasure_sineSkewedVonMisesMeasure
    (m : AddCircle (2 * π)) (κ : ℝ) {lam : ℝ} (hlam : lam ∈ Icc (-1) 1) :
    IsProbabilityMeasure (sineSkewedVonMisesMeasure m κ lam) := by
  refine ⟨?_⟩
  rw [sineSkewedVonMisesMeasure_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_haarAddCircle_of_continuous (continuous_sineSkewedVonMisesPDFReal m κ lam))
      (ae_of_all _ (sineSkewedVonMisesPDFReal_nonneg m κ hlam)),
    integral_sineSkewedVonMisesPDFReal, ENNReal.ofReal_one]

/-- Rotational equivariance of the sine-skewed von Mises measure. -/
theorem map_add_right_sineSkewedVonMisesMeasure
    (m : AddCircle (2 * π)) (κ lam : ℝ) (a : AddCircle (2 * π)) :
    (sineSkewedVonMisesMeasure m κ lam).map (· + a) = sineSkewedVonMisesMeasure (m + a) κ lam := by
  rw [sineSkewedVonMisesMeasure_def, sineSkewedVonMisesMeasure_def,
    Measure.map_add_right_withDensity]
  congr 1; funext θ
  simp only [sineSkewedVonMisesPDFReal_apply, vonMisesPDFReal_def, sub_sub, add_comm a m]

/-! ### `3 × 3` Fisher information matrix and score-product identities -/

/-- The `3 × 3` Fisher information matrix `I(μ, κ, λ)` of the sine-skewed von Mises distribution
(`West_circle_arxiv_v2.tex`, Section 3.3). -/
@[expose]
def sineSkewedVonMisesFisherInfo (κ lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![κ * (Real.besselI 1 κ / Real.besselI 0 κ) + (lam / (2 * π * Real.besselI 0 κ)) *
        ∫ x in -π..π, Real.exp (κ * Real.cos x) * ((lam + Real.sin x) / (1 + lam * Real.sin x)),
      (lam / 2) * (Real.besselI 2 κ / Real.besselI 0 κ - 1),
      (1 / (2 * π * Real.besselI 0 κ)) *
        ∫ x in -π..π, Real.exp (κ * Real.cos x) * (Real.cos x / (1 + lam * Real.sin x))],
    ![(lam / 2) * (Real.besselI 2 κ / Real.besselI 0 κ - 1),
      1 / 2 + Real.besselI 2 κ / (2 * Real.besselI 0 κ) - (Real.besselI 1 κ / Real.besselI 0 κ) ^ 2,
      0],
    ![(1 / (2 * π * Real.besselI 0 κ)) *
        ∫ x in -π..π, Real.exp (κ * Real.cos x) * (Real.cos x / (1 + lam * Real.sin x)),
      0,
      (1 / (2 * π * Real.besselI 0 κ)) *
        ∫ x in -π..π, Real.exp (κ * Real.cos x) * (Real.sin x ^ 2 / (1 + lam * Real.sin x))]]

/-- Defining formula for `sineSkewedVonMisesFisherInfo`. -/
theorem sineSkewedVonMisesFisherInfo_def (κ lam : ℝ) :
    sineSkewedVonMisesFisherInfo κ lam =
      ![![κ * (Real.besselI 1 κ / Real.besselI 0 κ) + (lam / (2 * π * Real.besselI 0 κ)) *
            ∫ x in -π..π, Real.exp (κ * Real.cos x) * ((lam + Real.sin x) / (1 + lam * Real.sin x)),
          (lam / 2) * (Real.besselI 2 κ / Real.besselI 0 κ - 1),
          (1 / (2 * π * Real.besselI 0 κ)) *
            ∫ x in -π..π, Real.exp (κ * Real.cos x) * (Real.cos x / (1 + lam * Real.sin x))],
        ![(lam / 2) * (Real.besselI 2 κ / Real.besselI 0 κ - 1),
          1 / 2 + Real.besselI 2 κ / (2 * Real.besselI 0 κ) -
            (Real.besselI 1 κ / Real.besselI 0 κ) ^ 2,
          0],
        ![(1 / (2 * π * Real.besselI 0 κ)) *
            ∫ x in -π..π, Real.exp (κ * Real.cos x) * (Real.cos x / (1 + lam * Real.sin x)),
          0,
          (1 / (2 * π * Real.besselI 0 κ)) *
            ∫ x in -π..π,
              Real.exp (κ * Real.cos x) * (Real.sin x ^ 2 / (1 + lam * Real.sin x))]] := rfl

/-- Entrywise evaluation of `sineSkewedVonMisesFisherInfo`. -/
@[simp]
theorem sineSkewedVonMisesFisherInfo_apply (κ lam : ℝ) (i j : Fin 3) :
    sineSkewedVonMisesFisherInfo κ lam i j =
      (![![κ * (Real.besselI 1 κ / Real.besselI 0 κ) + (lam / (2 * π * Real.besselI 0 κ)) *
            ∫ x in -π..π, Real.exp (κ * Real.cos x) * ((lam + Real.sin x) / (1 + lam * Real.sin x)),
          (lam / 2) * (Real.besselI 2 κ / Real.besselI 0 κ - 1),
          (1 / (2 * π * Real.besselI 0 κ)) *
            ∫ x in -π..π, Real.exp (κ * Real.cos x) * (Real.cos x / (1 + lam * Real.sin x))],
        ![(lam / 2) * (Real.besselI 2 κ / Real.besselI 0 κ - 1),
          1 / 2 + Real.besselI 2 κ / (2 * Real.besselI 0 κ) -
            (Real.besselI 1 κ / Real.besselI 0 κ) ^ 2,
          0],
        ![(1 / (2 * π * Real.besselI 0 κ)) *
            ∫ x in -π..π, Real.exp (κ * Real.cos x) * (Real.cos x / (1 + lam * Real.sin x)),
          0,
          (1 / (2 * π * Real.besselI 0 κ)) *
            ∫ x in -π..π,
              Real.exp (κ * Real.cos x) * (Real.sin x ^ 2 / (1 + lam * Real.sin x))]] :
        Matrix (Fin 3) (Fin 3) ℝ) i j := rfl

private lemma one_add_lam_mul_sin_pos {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) (x : ℝ) :
    0 < 1 + lam * Real.sin x := by
  have habs : |lam * Real.sin x| < 1 := by
    rw [abs_mul]; nlinarith [abs_lt.mpr hlam, Real.abs_sin_le_one x, abs_nonneg lam,
      abs_nonneg (Real.sin x)]
  linarith [(abs_lt.mp habs).1]

private lemma one_add_lam_mul_sin_lift_pos {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1)
    (α : AddCircle (2 * π)) : 0 < 1 + lam * Real.sin_periodic.lift α := by
  induction α using QuotientAddGroup.induction_on with | H x =>
    rw [Function.Periodic.lift_coe]; exact one_add_lam_mul_sin_pos hlam x

private lemma intervalIntegrable_exp_cos_mul (κ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x ↦ Real.exp (κ * Real.cos x) * f x) volume (-π) π :=
  ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul hf).intervalIntegrable
    _ _

private lemma integral_sineSkewedVonMisesMeasure_sub
    (m : AddCircle (2 * π)) (κ : ℝ) {lam : ℝ} (hlam : lam ∈ Icc (-1) 1)
    (g : AddCircle (2 * π) → ℝ) :
    ∫ θ, g (θ - m) ∂sineSkewedVonMisesMeasure m κ lam =
      (1 / (2 * π * Real.besselI 0 κ)) *
        ∫ x in -π..π,
          g (x : AddCircle (2 * π)) * Real.exp (κ * Real.cos x) * (1 + lam * Real.sin x) := by
  have hmeas : Measurable (fun θ ↦ ENNReal.ofReal (sineSkewedVonMisesPDFReal m κ lam θ)) :=
    ENNReal.measurable_ofReal.comp (continuous_sineSkewedVonMisesPDFReal m κ lam).measurable
  rw [sineSkewedVonMisesMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun θ : AddCircle (2 * π) ↦
        (ENNReal.ofReal (sineSkewedVonMisesPDFReal m κ lam θ)).toReal • g (θ - m)) =
      fun θ ↦ (fun α ↦ g α * vonMisesPDFReal 0 κ α * (1 + lam * Real.sin_periodic.lift α))
        (θ - m) := by
    funext θ; rw [smul_eq_mul, ENNReal.toReal_ofReal (sineSkewedVonMisesPDFReal_nonneg m κ hlam θ),
      sineSkewedVonMisesPDFReal_apply]
    simp only [vonMisesPDFReal_def, sub_zero]; ring
  rw [heq, integral_haarAddCircle_shift_sub m
      (fun α ↦ g α * vonMisesPDFReal 0 κ α * (1 + lam * Real.sin_periodic.lift α)),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [vonMisesPDFReal_def, Function.Periodic.lift_coe, sub_zero]
  have hI0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
  have h2π : (2 * π) ≠ 0 := two_pi_pos.ne'
  field_simp

private lemma integral_sineSkewedVonMises_prod_eq
    (m : AddCircle (2 * π)) (κ : ℝ) {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1)
    (G : AddCircle (2 * π) → ℝ) (h : ℝ → ℝ)
    (hcongr : ∀ x : ℝ,
      G (x : AddCircle (2 * π)) * Real.exp (κ * Real.cos x) * (1 + lam * Real.sin x) = h x) :
    ∫ θ, G (θ - m) ∂sineSkewedVonMisesMeasure m κ lam =
      (1 / (2 * π * Real.besselI 0 κ)) * ∫ x in -π..π, h x := by
  rw [integral_sineSkewedVonMisesMeasure_sub m κ (Ioo_subset_Icc_self hlam) G]
  exact congrArg _ (intervalIntegral.integral_congr fun x _ ↦ hcongr x)

private lemma integral_exp_cos_mul_sin_sq (κ : ℝ) :
    ∫ x in -π..π, Real.exp (κ * Real.cos x) * Real.sin x ^ 2 =
      π * (Real.besselI 0 κ - Real.besselI 2 κ) := by
  have h0 := Real.integral_exp_mul_cos_mul_cos κ 0
  have h2 := Real.integral_exp_mul_cos_mul_cos κ 2
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_ofNat] at h0 h2
  have hsplit : (fun x ↦ Real.exp (κ * Real.cos x) * Real.sin x ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * (Real.exp (κ * Real.cos x) * 1 -
        Real.exp (κ * Real.cos x) * Real.cos (2 * x)) := by
    funext x
    have hcos2 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
      rw [Real.cos_two_mul]; linear_combination 2 * Real.sin_sq_add_cos_sq x
    rw [hcos2]; ring
  rw [hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      (intervalIntegrable_exp_cos_mul κ (f := fun _ ↦ 1) continuous_const)
      (intervalIntegrable_exp_cos_mul κ (f := fun x ↦ Real.cos (2 * x))
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))]
  simp only [mul_one, h0, h2]; ring

private lemma integral_exp_cos_mul_cos_sub_mul_sin_sq (κ : ℝ) :
    ∫ x in -π..π, Real.exp (κ * Real.cos x) * (Real.cos x - κ * Real.sin x ^ 2) = 0 := by
  have hd : ∀ x ∈ uIcc (-π) π, HasDerivAt (fun t ↦ Real.sin t * Real.exp (κ * Real.cos t))
      (Real.exp (κ * Real.cos x) * (Real.cos x - κ * Real.sin x ^ 2)) x := by
    intro x _
    have hexp : HasDerivAt (fun t ↦ Real.exp (κ * Real.cos t))
        (Real.exp (κ * Real.cos x) * (-(κ * Real.sin x))) x := by
      convert (((Real.hasDerivAt_cos x).const_mul κ).exp) using 1; ring
    convert (Real.hasDerivAt_sin x).mul hexp using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_exp_cos_mul κ
    (Real.continuous_cos.sub (continuous_const.mul (Real.continuous_sin.pow 2))))]
  simp [Real.sin_pi]

private lemma integral_exp_cos_mul_cos_mul_cos_sub_mul_sin_sq (κ : ℝ) :
    ∫ x in -π..π,
        Real.exp (κ * Real.cos x) * (Real.cos x * (Real.cos x - κ * Real.sin x ^ 2)) =
      π * (Real.besselI 0 κ - Real.besselI 2 κ) := by
  have hd : ∀ x ∈ uIcc (-π) π,
      HasDerivAt (fun t ↦ Real.sin t * Real.cos t * Real.exp (κ * Real.cos t))
        (Real.exp (κ * Real.cos x) *
          (Real.cos x ^ 2 - Real.sin x ^ 2 - κ * Real.cos x * Real.sin x ^ 2)) x := by
    intro x _
    have hexp : HasDerivAt (fun t ↦ Real.exp (κ * Real.cos t))
        (Real.exp (κ * Real.cos x) * (-(κ * Real.sin x))) x := by
      convert (((Real.hasDerivAt_cos x).const_mul κ).exp) using 1; ring
    convert ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).mul hexp using 1
    dsimp only [Pi.mul_apply]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_exp_cos_mul κ
    (((Real.continuous_cos.pow 2).sub (Real.continuous_sin.pow 2)).sub
      ((continuous_const.mul Real.continuous_cos).mul (Real.continuous_sin.pow 2))))
  simp only [Real.sin_pi, Real.sin_neg, neg_zero, zero_mul, sub_zero] at hftc
  have hsplit : (fun x ↦ Real.exp (κ * Real.cos x) *
        (Real.cos x ^ 2 - Real.sin x ^ 2 - κ * Real.cos x * Real.sin x ^ 2)) =
      fun x ↦ Real.exp (κ * Real.cos x) * (Real.cos x * (Real.cos x - κ * Real.sin x ^ 2)) -
        Real.exp (κ * Real.cos x) * (Real.sin x ^ 2) := by funext x; ring
  rw [hsplit, intervalIntegral.integral_sub
      (intervalIntegrable_exp_cos_mul κ
        (f := fun x ↦ Real.cos x * (Real.cos x - κ * Real.sin x ^ 2))
        (Real.continuous_cos.mul
          (Real.continuous_cos.sub (continuous_const.mul (Real.continuous_sin.pow 2)))))
      (intervalIntegrable_exp_cos_mul κ (f := fun x ↦ Real.sin x ^ 2)
        (Real.continuous_sin.pow 2)),
    integral_exp_cos_mul_sin_sq] at hftc
  linarith

/-- The `(μ, μ)` entry of the sine-skewed von Mises Fisher information equals the expected
squared location score for `κ > 0` and `λ ∈ (-1, 1)`. -/
theorem integral_sineSkewedVonMises_score_mu_sq
    (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 < κ) {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) :
    ∫ θ, (κ * Real.sin_periodic.lift (θ - m) -
        lam * Real.cos_periodic.lift (θ - m) / (1 + lam * Real.sin_periodic.lift (θ - m))) ^ 2
      ∂sineSkewedVonMisesMeasure m κ lam =
      (sineSkewedVonMisesFisherInfo κ lam) 0 0 := by
  simp only [sineSkewedVonMisesFisherInfo_apply, Matrix.cons_val_zero]
  have hprod_eq := integral_sineSkewedVonMises_prod_eq m κ hlam
    (fun α ↦ (κ * Real.sin_periodic.lift α -
        lam * Real.cos_periodic.lift α / (1 + lam * Real.sin_periodic.lift α)) ^ 2)
    (fun x ↦ (κ ^ 2 * (Real.exp (κ * Real.cos x) * Real.sin x ^ 2) +
      Real.exp (κ * Real.cos x) * (κ ^ 2 * lam * Real.sin x ^ 3 -
        2 * κ * lam * Real.cos x * Real.sin x - lam * Real.sin x)) +
      lam * (Real.exp (κ * Real.cos x) * ((lam + Real.sin x) / (1 + lam * Real.sin x))))
  rw [hprod_eq]
  · have hodd : ∫ x in -π..π, Real.exp (κ * Real.cos x) * (κ ^ 2 * lam * Real.sin x ^ 3 -
        2 * κ * lam * Real.cos x * Real.sin x - lam * Real.sin x) = 0 := by
      refine intervalIntegral_pi_eq_zero_of_odd fun x ↦ ?_; simp only [Real.cos_neg,
        Real.sin_neg]; ring
    have hi1 : IntervalIntegrable
        (fun x ↦ κ ^ 2 * (Real.exp (κ * Real.cos x) * Real.sin x ^ 2)) volume (-π) π :=
      (intervalIntegrable_exp_cos_mul κ (f := fun x ↦ Real.sin x ^ 2) (by fun_prop)).const_mul _
    have hi2 : IntervalIntegrable
        (fun x ↦ Real.exp (κ * Real.cos x) * (κ ^ 2 * lam * Real.sin x ^ 3 -
          2 * κ * lam * Real.cos x * Real.sin x - lam * Real.sin x)) volume (-π) π :=
      intervalIntegrable_exp_cos_mul κ (by fun_prop)
    have hi3 : IntervalIntegrable
        (fun x ↦ lam * (Real.exp (κ * Real.cos x) *
          ((lam + Real.sin x) / (1 + lam * Real.sin x)))) volume (-π) π :=
      (intervalIntegrable_exp_cos_mul κ
        (f := fun x ↦ (lam + Real.sin x) / (1 + lam * Real.sin x))
        (by fun_prop (disch := intro x; exact (one_add_lam_mul_sin_pos hlam x).ne'))).const_mul _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_exp_cos_mul_sin_sq, hodd]
    have hrec := Real.besselI_sub_besselI 1 hκ.ne'
    norm_num at hrec
    have hI0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
    have h2π : (2 * π) ≠ 0 := two_pi_pos.ne'
    have hκ0 : κ ≠ 0 := hκ.ne'
    calc
      1 / (2 * π * Real.besselI 0 κ) *
          (κ ^ 2 * (π * (Real.besselI 0 κ - Real.besselI 2 κ)) + 0 +
            lam * ∫ x in -π..π,
              Real.exp (κ * Real.cos x) * ((lam + Real.sin x) / (1 + lam * Real.sin x))) =
          1 / (2 * π * Real.besselI 0 κ) *
            (κ ^ 2 * (π * (2 / κ * Real.besselI 1 κ)) +
              lam * ∫ x in -π..π,
                Real.exp (κ * Real.cos x) * ((lam + Real.sin x) / (1 + lam * Real.sin x))) := by
        rw [hrec, add_zero]
      _ = _ := by field_simp
  · intro x; simp only [Function.Periodic.lift_coe]
    have hd : 1 + lam * Real.sin x ≠ 0 := (one_add_lam_mul_sin_pos hlam x).ne'
    have h1 : (κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) ^ 2 *
          (1 + lam * Real.sin x) =
        κ ^ 2 * Real.sin x ^ 2 * (1 + lam * Real.sin x) -
          2 * κ * lam * Real.cos x * Real.sin x +
          lam ^ 2 * Real.cos x ^ 2 / (1 + lam * Real.sin x) := by
      refine mul_right_cancel₀ hd ?_
      calc
        (κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) ^ 2 *
            (1 + lam * Real.sin x) * (1 + lam * Real.sin x) =
          ((κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) *
            (1 + lam * Real.sin x)) ^ 2 := by ring
        _ = (κ * Real.sin x * (1 + lam * Real.sin x) - lam * Real.cos x) ^ 2 := by
          rw [sub_mul, div_mul_cancel₀ _ hd]
        _ = (κ ^ 2 * Real.sin x ^ 2 * (1 + lam * Real.sin x) -
              2 * κ * lam * Real.cos x * Real.sin x) * (1 + lam * Real.sin x) +
            lam ^ 2 * Real.cos x ^ 2 / (1 + lam * Real.sin x) * (1 + lam * Real.sin x) := by
          rw [div_mul_cancel₀ _ hd]; ring
        _ = _ := by ring
    have halg : (κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) ^ 2 *
          (1 + lam * Real.sin x) =
        (κ ^ 2 * Real.sin x ^ 2 + (κ ^ 2 * lam * Real.sin x ^ 3 -
          2 * κ * lam * Real.cos x * Real.sin x - lam * Real.sin x)) +
          lam * ((lam + Real.sin x) / (1 + lam * Real.sin x)) := by
      rw [h1, Real.cos_sq' x]
      calc
        κ ^ 2 * Real.sin x ^ 2 * (1 + lam * Real.sin x) -
            2 * κ * lam * Real.cos x * Real.sin x +
            lam ^ 2 * (1 - Real.sin x ^ 2) / (1 + lam * Real.sin x) =
          (κ ^ 2 * Real.sin x ^ 2 + (κ ^ 2 * lam * Real.sin x ^ 3 -
            2 * κ * lam * Real.cos x * Real.sin x - lam * Real.sin x)) +
            (lam * (lam + Real.sin x) -
              lam * Real.sin x * (1 + lam * Real.sin x)) / (1 + lam * Real.sin x) +
            lam * Real.sin x := by ring
        _ = _ := by rw [sub_div, mul_div_cancel_right₀ _ hd]; ring
    calc
      (κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) ^ 2 *
          Real.exp (κ * Real.cos x) * (1 + lam * Real.sin x) =
        Real.exp (κ * Real.cos x) *
          ((κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) ^ 2 *
            (1 + lam * Real.sin x)) := by ring
      _ = _ := by rw [halg]; ring

/-- The `(μ, κ)` entry of the sine-skewed von Mises Fisher information equals the expected product
of the location and concentration scores for `κ > 0` and `λ ∈ (-1, 1)`. -/
theorem integral_sineSkewedVonMises_score_mu_mul_kappa
    (m : AddCircle (2 * π)) (κ : ℝ) {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) :
    ∫ θ, (κ * Real.sin_periodic.lift (θ - m) -
          lam * Real.cos_periodic.lift (θ - m) / (1 + lam * Real.sin_periodic.lift (θ - m))) *
        (Real.cos_periodic.lift (θ - m) - Real.besselI 1 κ / Real.besselI 0 κ)
      ∂sineSkewedVonMisesMeasure m κ lam =
      (sineSkewedVonMisesFisherInfo κ lam) 0 1 := by
  simp only [sineSkewedVonMisesFisherInfo_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  let a : ℝ := Real.besselI 1 κ / Real.besselI 0 κ
  have hprod_eq := integral_sineSkewedVonMises_prod_eq m κ hlam
    (fun α ↦ (κ * Real.sin_periodic.lift α -
          lam * Real.cos_periodic.lift α / (1 + lam * Real.sin_periodic.lift α)) *
        (Real.cos_periodic.lift α - a))
    (fun x ↦ (Real.exp (κ * Real.cos x) * (κ * Real.sin x * (Real.cos x - a)) +
      (-lam) * (Real.exp (κ * Real.cos x) * (Real.cos x * (Real.cos x - κ * Real.sin x ^ 2)))) +
      (lam * a) * (Real.exp (κ * Real.cos x) * (Real.cos x - κ * Real.sin x ^ 2)))
  rw [hprod_eq]
  · have hodd : ∫ x in -π..π, Real.exp (κ * Real.cos x) * (κ * Real.sin x * (Real.cos x - a)) =
    0 := by
      refine intervalIntegral_pi_eq_zero_of_odd fun x ↦ ?_; simp only [Real.cos_neg,
        Real.sin_neg]; ring
    have hi1 : IntervalIntegrable
        (fun x ↦ Real.exp (κ * Real.cos x) * (κ * Real.sin x * (Real.cos x - a))) volume (-π) π :=
      intervalIntegrable_exp_cos_mul κ (by fun_prop)
    have hi2 : IntervalIntegrable
        (fun x ↦ (-lam) * (Real.exp (κ * Real.cos x) *
          (Real.cos x * (Real.cos x - κ * Real.sin x ^ 2)))) volume (-π) π :=
      (intervalIntegrable_exp_cos_mul κ
        (f := fun x ↦ Real.cos x * (Real.cos x - κ * Real.sin x ^ 2)) (by fun_prop)).const_mul _
    have hi3 : IntervalIntegrable
        (fun x ↦ (lam * a) * (Real.exp (κ * Real.cos x) *
          (Real.cos x - κ * Real.sin x ^ 2))) volume (-π) π :=
      (intervalIntegrable_exp_cos_mul κ
        (f := fun x ↦ Real.cos x - κ * Real.sin x ^ 2) (by fun_prop)).const_mul _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hodd, integral_exp_cos_mul_cos_mul_cos_sub_mul_sin_sq,
      integral_exp_cos_mul_cos_sub_mul_sin_sq]
    have hI0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
    have h2π : (2 * π) ≠ 0 := two_pi_pos.ne'
    field_simp; ring
  · intro x; simp only [Function.Periodic.lift_coe]
    have hd : 1 + lam * Real.sin x ≠ 0 := (one_add_lam_mul_sin_pos hlam x).ne'
    have halg : (κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) *
          (Real.cos x - a) * (1 + lam * Real.sin x) =
        (κ * Real.sin x * (Real.cos x - a) +
          (-lam) * (Real.cos x * (Real.cos x - κ * Real.sin x ^ 2))) +
          (lam * a) * (Real.cos x - κ * Real.sin x ^ 2) := by
      rw [mul_right_comm _ (Real.cos x - a), sub_mul, div_mul_cancel₀ _ hd]; ring
    calc
      (κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) *
          (Real.cos x - a) * Real.exp (κ * Real.cos x) * (1 + lam * Real.sin x) =
        Real.exp (κ * Real.cos x) *
          ((κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) *
            (Real.cos x - a) * (1 + lam * Real.sin x)) := by ring
      _ = _ := by rw [halg]; ring

/-- The `(μ, λ)` entry of the sine-skewed von Mises Fisher information equals the expected product
of the location and skewness scores for `κ > 0` and `λ ∈ (-1, 1)`. -/
theorem integral_sineSkewedVonMises_score_mu_mul_lam
    (m : AddCircle (2 * π)) (κ : ℝ) {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) :
    ∫ θ, (κ * Real.sin_periodic.lift (θ - m) -
          lam * Real.cos_periodic.lift (θ - m) / (1 + lam * Real.sin_periodic.lift (θ - m))) *
        (Real.sin_periodic.lift (θ - m) / (1 + lam * Real.sin_periodic.lift (θ - m)))
      ∂sineSkewedVonMisesMeasure m κ lam =
      (sineSkewedVonMisesFisherInfo κ lam) 0 2 := by
  simp only [sineSkewedVonMisesFisherInfo_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have hprod_eq := integral_sineSkewedVonMises_prod_eq m κ hlam
    (fun α ↦ (κ * Real.sin_periodic.lift α -
          lam * Real.cos_periodic.lift α / (1 + lam * Real.sin_periodic.lift α)) *
        (Real.sin_periodic.lift α / (1 + lam * Real.sin_periodic.lift α)))
    (fun x ↦ Real.exp (κ * Real.cos x) * (Real.cos x / (1 + lam * Real.sin x)) -
      Real.exp (κ * Real.cos x) * (Real.cos x - κ * Real.sin x ^ 2))
  rw [hprod_eq]
  · have hi1 : IntervalIntegrable
        (fun x ↦ Real.exp (κ * Real.cos x) * (Real.cos x / (1 + lam * Real.sin x)))
        volume (-π) π :=
      intervalIntegrable_exp_cos_mul κ
        (by fun_prop (disch := intro x; exact (one_add_lam_mul_sin_pos hlam x).ne'))
    have hi2 : IntervalIntegrable
        (fun x ↦ Real.exp (κ * Real.cos x) * (Real.cos x - κ * Real.sin x ^ 2)) volume (-π) π :=
      intervalIntegrable_exp_cos_mul κ (by fun_prop)
    rw [intervalIntegral.integral_sub hi1 hi2,
      integral_exp_cos_mul_cos_sub_mul_sin_sq, sub_zero]
  · intro x; simp only [Function.Periodic.lift_coe]
    have hd : 1 + lam * Real.sin x ≠ 0 := (one_add_lam_mul_sin_pos hlam x).ne'
    have halg : (κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) *
          (Real.sin x / (1 + lam * Real.sin x)) * (1 + lam * Real.sin x) =
        Real.cos x / (1 + lam * Real.sin x) - (Real.cos x - κ * Real.sin x ^ 2) := by
      rw [mul_assoc, div_mul_cancel₀ _ hd]
      calc
        (κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) * Real.sin x =
          Real.cos x / (1 + lam * Real.sin x) -
            (Real.cos x * (1 + lam * Real.sin x)) / (1 + lam * Real.sin x) +
            κ * Real.sin x ^ 2 := by ring
        _ = _ := by rw [mul_div_cancel_right₀ _ hd]; ring
    calc
      (κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) *
          (Real.sin x / (1 + lam * Real.sin x)) *
          Real.exp (κ * Real.cos x) * (1 + lam * Real.sin x) =
        Real.exp (κ * Real.cos x) *
          ((κ * Real.sin x - lam * Real.cos x / (1 + lam * Real.sin x)) *
            (Real.sin x / (1 + lam * Real.sin x)) * (1 + lam * Real.sin x)) := by ring
      _ = _ := by rw [halg]; ring

/-- The `(κ, κ)` entry of the sine-skewed von Mises Fisher information equals the expected
squared concentration score for `κ > 0` and `λ ∈ (-1, 1)`. -/
theorem integral_sineSkewedVonMises_score_kappa_sq
    (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 < κ) {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) :
    ∫ θ, (Real.cos_periodic.lift (θ - m) - Real.besselI 1 κ / Real.besselI 0 κ) ^ 2
      ∂sineSkewedVonMisesMeasure m κ lam =
      (sineSkewedVonMisesFisherInfo κ lam) 1 1 := by
  let a : ℝ := Real.besselI 1 κ / Real.besselI 0 κ
  have : IsProbabilityMeasure (vonMisesMeasure (0 : AddCircle (2 * π)) κ) :=
    isProbabilityMeasure_vonMisesMeasure 0 hκ.le
  have hprod_eq := integral_sineSkewedVonMises_prod_eq m κ hlam
    (fun α ↦ (Real.cos_periodic.lift α - a) ^ 2)
    (fun x ↦ Real.exp (κ * Real.cos x) * (Real.cos x - a) ^ 2 +
      Real.exp (κ * Real.cos x) * (lam * Real.sin x * (Real.cos x - a) ^ 2))
    (fun x ↦ by simp only [Function.Periodic.lift_coe]; ring)
  rw [hprod_eq]
  have hodd : ∫ x in -π..π,
      Real.exp (κ * Real.cos x) * (lam * Real.sin x * (Real.cos x - a) ^ 2) = 0 := by
    refine intervalIntegral_pi_eq_zero_of_odd fun x ↦ ?_; simp only [Real.cos_neg,
      Real.sin_neg]; ring
  have hi1 : IntervalIntegrable
      (fun x ↦ Real.exp (κ * Real.cos x) * (Real.cos x - a) ^ 2) volume (-π) π :=
    intervalIntegrable_exp_cos_mul κ (by fun_prop)
  have hi2 : IntervalIntegrable
      (fun x ↦ Real.exp (κ * Real.cos x) * (lam * Real.sin x * (Real.cos x - a) ^ 2))
      volume (-π) π :=
    intervalIntegrable_exp_cos_mul κ (by fun_prop)
  rw [intervalIntegral.integral_add hi1 hi2, hodd, add_zero]
  have hvm_eq : (1 / (2 * π * Real.besselI 0 κ)) *
        ∫ x in -π..π, Real.exp (κ * Real.cos x) * (Real.cos x - a) ^ 2 =
      ∫ θ, (Real.cos_periodic.lift (θ - 0) - a) ^ 2 ∂vonMisesMeasure 0 κ := by
    have hmeas : Measurable (fun θ ↦ ENNReal.ofReal (vonMisesPDFReal 0 κ θ)) :=
      ENNReal.measurable_ofReal.comp (continuous_vonMisesPDFReal 0 κ).measurable
    rw [vonMisesMeasure_eq_withDensity_ofReal 0 hκ.le,
      integral_withDensity_eq_integral_toReal_smul hmeas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_haarAddCircle_eq_intervalIntegral,
      ← intervalIntegral.integral_const_mul (1 / (2 * π * Real.besselI 0 κ)),
      ← intervalIntegral.integral_const_mul (2 * π)⁻¹]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [smul_eq_mul, ENNReal.toReal_ofReal (vonMisesPDFReal_pos 0 κ _).le]
    simp only [vonMisesPDFReal_def, Function.Periodic.lift_coe, sub_zero]
    have hI0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
    have h2π : (2 * π) ≠ 0 := two_pi_pos.ne'
    field_simp
  rw [hvm_eq]
  have hcont2 : Continuous fun θ : AddCircle (2 * π) ↦ Real.cos_periodic.lift (2 • (θ - 0)) := by
    simp_rw [cos_periodic_lift_two_nsmul]
    exact (continuous_const.mul ((continuous_cos_periodic_lift_sub 0).pow 2)).sub continuous_const
  have hcos_sq : ∫ θ, Real.cos_periodic.lift (θ - 0) ^ 2 ∂vonMisesMeasure 0 κ =
      1 / 2 + Real.besselI 2 κ / (2 * Real.besselI 0 κ) := by
    have hsq : ∀ θ : AddCircle (2 * π),
        Real.cos_periodic.lift (θ - 0) ^ 2 = (Real.cos_periodic.lift (2 • (θ - 0)) + 1) / 2 :=
      fun θ ↦ by rw [cos_periodic_lift_two_nsmul]; ring
    simp_rw [hsq, div_eq_mul_inv]
    rw [integral_mul_const,
      integral_add (integrable_vonMisesMeasure_of_continuous hcont2 0 hκ.le) (integrable_const _),
      vonMises_integral_cos_lift 0 hκ.le 2, integral_const]
    simp only [Nat.cast_ofNat, probReal_univ, one_smul]; ring
  have hint_sq : Integrable (fun θ ↦ Real.cos_periodic.lift (θ - 0) ^ 2) (vonMisesMeasure 0 κ) :=
    integrable_vonMisesMeasure_of_continuous ((continuous_cos_periodic_lift_sub 0).pow 2) 0 hκ.le
  have hint_cos : Integrable (fun θ ↦ Real.cos_periodic.lift (θ - 0)) (vonMisesMeasure 0 κ) :=
    integrable_vonMisesMeasure_of_continuous (continuous_cos_periodic_lift_sub 0) 0 hκ.le
  have hint_sub : Integrable (fun θ ↦ Real.cos_periodic.lift (θ - 0) ^ 2 -
      2 * a * Real.cos_periodic.lift (θ - 0)) (vonMisesMeasure 0 κ) :=
    hint_sq.sub (hint_cos.const_mul (2 * a))
  have hexp : ∀ θ : AddCircle (2 * π), (Real.cos_periodic.lift (θ - 0) - a) ^ 2 =
      Real.cos_periodic.lift (θ - 0) ^ 2 - 2 * a * Real.cos_periodic.lift (θ - 0) + a ^ 2 :=
    fun θ ↦ by ring
  simp_rw [hexp]
  rw [integral_add hint_sub (integrable_const (a ^ 2)),
    integral_sub hint_sq (hint_cos.const_mul (2 * a)), integral_const_mul, integral_const, hcos_sq]
  have hcos1 := vonMises_integral_cos_lift 0 hκ.le 1
  simp only [one_nsmul, Nat.cast_one] at hcos1
  rw [hcos1]
  simp only [sineSkewedVonMisesFisherInfo_apply, probReal_univ, one_smul, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  dsimp only [a]; ring

/-- The `(κ, λ)` entry of the sine-skewed von Mises Fisher information vanishes: the concentration
and skewness scores are uncorrelated for `κ > 0` and `λ ∈ (-1, 1)`. -/
theorem integral_sineSkewedVonMises_score_kappa_mul_lam
    (m : AddCircle (2 * π)) (κ : ℝ) {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) :
    ∫ θ, (Real.cos_periodic.lift (θ - m) - Real.besselI 1 κ / Real.besselI 0 κ) *
        (Real.sin_periodic.lift (θ - m) / (1 + lam * Real.sin_periodic.lift (θ - m)))
      ∂sineSkewedVonMisesMeasure m κ lam =
      (sineSkewedVonMisesFisherInfo κ lam) 1 2 := by
  have hprod_eq := integral_sineSkewedVonMises_prod_eq m κ hlam
    (fun α ↦ (Real.cos_periodic.lift α - Real.besselI 1 κ / Real.besselI 0 κ) *
        (Real.sin_periodic.lift α / (1 + lam * Real.sin_periodic.lift α)))
    (fun x ↦ (Real.cos x -
      Real.besselI 1 κ / Real.besselI 0 κ) * Real.sin x * Real.exp (κ * Real.cos x))
  rw [hprod_eq]
  · have hodd : ∫ x in -π..π,
        (Real.cos x - Real.besselI 1 κ / Real.besselI 0 κ) *
          Real.sin x * Real.exp (κ * Real.cos x) = 0 := by
      refine intervalIntegral_pi_eq_zero_of_odd fun x ↦ ?_; simp only [Real.cos_neg,
        Real.sin_neg]; ring
    rw [hodd, mul_zero]; rfl
  · intro x; simp only [Function.Periodic.lift_coe]
    have hd : 1 + lam * Real.sin x ≠ 0 := (one_add_lam_mul_sin_pos hlam x).ne'
    calc
      (Real.cos x - Real.besselI 1 κ / Real.besselI 0 κ) *
          (Real.sin x / (1 + lam * Real.sin x)) * Real.exp (κ * Real.cos x) * (1 +
            lam * Real.sin x) =
        ((Real.cos x - Real.besselI 1 κ / Real.besselI 0 κ) *
          Real.sin x * Real.exp (κ * Real.cos x)) * (1 + lam * Real.sin x) /
          (1 + lam * Real.sin x) := by ring
      _ = _ := mul_div_cancel_right₀ _ hd

/-- The `(λ, λ)` entry of the sine-skewed von Mises Fisher information equals the expected squared
skewness score for `κ > 0` and `λ ∈ (-1, 1)`. -/
theorem integral_sineSkewedVonMises_score_lam_sq
    (m : AddCircle (2 * π)) (κ : ℝ) {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) :
    ∫ θ, (Real.sin_periodic.lift (θ - m) / (1 + lam * Real.sin_periodic.lift (θ - m))) ^ 2
      ∂sineSkewedVonMisesMeasure m κ lam = (sineSkewedVonMisesFisherInfo κ lam) 2 2 := by
  simp only [sineSkewedVonMisesFisherInfo_apply, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hprod_eq := integral_sineSkewedVonMises_prod_eq m κ hlam
    (fun α ↦ (Real.sin_periodic.lift α / (1 + lam * Real.sin_periodic.lift α)) ^ 2)
    (fun x ↦ Real.exp (κ * Real.cos x) * (Real.sin x ^ 2 / (1 + lam * Real.sin x)))
  rw [hprod_eq]
  intro x; rw [Function.Periodic.lift_coe]
  have hd : 1 + lam * Real.sin x ≠ 0 := (one_add_lam_mul_sin_pos hlam x).ne'
  field_simp

/-! ### DQM linear score operator and Fisher matrix identification -/

private def sineSkewedVonMisesScoreFn
    (m : AddCircle (2 * π)) (κ lam : ℝ) : Fin 3 → AddCircle (2 * π) → ℝ :=
  ![fun θ ↦ κ * Real.sin_periodic.lift (θ - m) -
      lam * Real.cos_periodic.lift (θ - m) / (1 + lam * Real.sin_periodic.lift (θ - m)),
    fun θ ↦ Real.cos_periodic.lift (θ - m) - Real.besselI 1 κ / Real.besselI 0 κ,
    fun θ ↦ Real.sin_periodic.lift (θ - m) / (1 + lam * Real.sin_periodic.lift (θ - m))]

private lemma continuous_sineSkewedVonMisesScoreFn
    (m : AddCircle (2 * π)) (κ : ℝ) {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) (i : Fin 3) :
    Continuous (sineSkewedVonMisesScoreFn m κ lam i) := by
  have hden : Continuous fun θ : AddCircle (2 * π) ↦ 1 + lam * Real.sin_periodic.lift (θ - m) :=
    continuous_const.add (continuous_const.mul (continuous_sin_periodic_lift_sub m))
  have hden_ne : ∀ θ, 1 + lam * Real.sin_periodic.lift (θ - m) ≠ 0 :=
    fun θ ↦ (one_add_lam_mul_sin_lift_pos hlam (θ - m)).ne'
  fin_cases i
  · exact (continuous_const.mul (continuous_sin_periodic_lift_sub m)).sub
      ((continuous_const.mul (continuous_cos_periodic_lift_sub m)).div hden hden_ne)
  · exact (continuous_cos_periodic_lift_sub m).sub continuous_const
  · exact (continuous_sin_periodic_lift_sub m).div hden hden_ne

/-- Continuous linear score operator `(Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 (sineSkewedVonMisesMeasure m κ lam)`
for the sine-skewed von Mises model. -/
def sineSkewedVonMisesScoreOp (m : AddCircle (2 * π)) (κ lam : ℝ) :
    (Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 (sineSkewedVonMisesMeasure m κ lam) :=
  have := isFiniteMeasure_sineSkewedVonMisesMeasure m κ lam
  if hlam : lam ∈ Ioo (-1) 1 then
    continuousCircleScoreOp (sineSkewedVonMisesMeasure m κ lam)
      (sineSkewedVonMisesScoreFn m κ lam) (continuous_sineSkewedVonMisesScoreFn m κ hlam)
  else 0

private lemma hasFDerivAt_log_sineSkewedVonMisesPDFReal
    {θ : Fin 3 → ℝ} (hκ : 0 < θ 1) (hlam : θ 2 ∈ Ioo (-1) 1) (x : AddCircle (2 * π)) :
    HasFDerivAt
      (fun θ' : Fin 3 → ℝ ↦
        Real.log (sineSkewedVonMisesPDFReal (θ' 0 : AddCircle (2 * π)) (θ' 1) (θ' 2) x))
      (∑ i : Fin 3,
        sineSkewedVonMisesScoreFn (θ 0 : AddCircle (2 * π)) (θ 1) (θ 2) i x •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) θ := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 2
  have harg : HasFDerivAt (fun θ' : Fin 3 → ℝ ↦ x₀ - θ' 0) (-p0) θ :=
    ((hasFDerivAt_const x₀ θ).sub p0.hasFDerivAt).congr_fderiv (by ext v; simp)
  have hcos : HasFDerivAt (fun θ' : Fin 3 → ℝ ↦ Real.cos (x₀ - θ' 0))
      (Real.sin (x₀ - θ 0) • p0) θ := by
    have hc := (Real.hasDerivAt_cos (x₀ - θ 0)).comp_hasFDerivAt θ harg
    exact hc.congr_fderiv (by ext v; simp)
  have hsin : HasFDerivAt (fun θ' : Fin 3 → ℝ ↦ Real.sin (x₀ - θ' 0))
      ((-Real.cos (x₀ - θ 0)) • p0) θ := by
    have hc := (Real.hasDerivAt_sin (x₀ - θ 0)).comp_hasFDerivAt θ harg
    exact hc.congr_fderiv (by ext v; simp)
  have hbessel : HasFDerivAt (fun θ' : Fin 3 → ℝ ↦ Real.besselI 0 (θ' 1))
      (Real.besselI 1 (θ 1) • p1) θ := by
    have hb := Real.hasDerivAt_besselI 0 hκ.ne'
    simp only [zero_add, zero_div, zero_mul, add_zero] at hb
    exact hb.comp_hasFDerivAt θ p1.hasFDerivAt
  have hlog_bessel : HasFDerivAt (fun θ' : Fin 3 → ℝ ↦ -Real.log (Real.besselI 0 (θ' 1)))
      ((-(Real.besselI 1 (θ 1) / Real.besselI 0 (θ 1))) • p1) θ :=
    ((hbessel.log (Real.besselI_zero_left_pos (θ 1)).ne').neg).congr_fderiv (by
      ext v; simp [div_eq_mul_inv]; ring)
  have hterm2 : HasFDerivAt (fun θ' : Fin 3 → ℝ ↦ θ' 1 * Real.cos (x₀ - θ' 0))
      ((θ 1 * Real.sin (x₀ - θ 0)) • p0 + Real.cos (x₀ - θ 0) • p1) θ :=
    (p1.hasFDerivAt.mul hcos).congr_fderiv (by ext v; simp [p1]; ring)
  have hden_pos : 0 < 1 + θ 2 * Real.sin (x₀ - θ 0) := one_add_lam_mul_sin_pos hlam _
  have hden : HasFDerivAt (fun θ' : Fin 3 → ℝ ↦ 1 + θ' 2 * Real.sin (x₀ - θ' 0))
      ((-(θ 2 * Real.cos (x₀ - θ 0))) • p0 + Real.sin (x₀ - θ 0) • p2) θ :=
    ((hasFDerivAt_const (1 : ℝ) θ).add (p2.hasFDerivAt.mul hsin)).congr_fderiv (by
      ext v; simp [p2]; ring)
  have hterm3 : HasFDerivAt (fun θ' : Fin 3 → ℝ ↦ Real.log (1 + θ' 2 * Real.sin (x₀ - θ' 0)))
      ((-(θ 2 * Real.cos (x₀ - θ 0) / (1 + θ 2 * Real.sin (x₀ - θ 0)))) • p0 +
        (Real.sin (x₀ - θ 0) / (1 + θ 2 * Real.sin (x₀ - θ 0))) • p2) θ :=
    (hden.log hden_pos.ne').congr_fderiv (by
      ext v; simp [div_eq_mul_inv]; ring)
  have hsum := (hlog_bessel.add hterm2).add hterm3
  have heq_fn :
      (fun θ' : Fin 3 → ℝ ↦ Real.log (sineSkewedVonMisesPDFReal
        (θ' 0 : AddCircle (2 * π)) (θ' 1) (θ' 2) (x₀ : AddCircle (2 * π)))) =ᶠ[𝓝 θ]
      fun θ' : Fin 3 → ℝ ↦ -Real.log (Real.besselI 0 (θ' 1)) +
        θ' 1 * Real.cos (x₀ - θ' 0) + Real.log (1 + θ' 2 * Real.sin (x₀ - θ' 0)) := by
    have hcont_den : Continuous fun θ' : Fin 3 → ℝ ↦ 1 + θ' 2 * Real.sin (x₀ - θ' 0) :=
      continuous_const.add
        (p2.continuous.mul (Real.continuous_sin.comp (continuous_const.sub p0.continuous)))
    filter_upwards [hcont_den.continuousAt.eventually (lt_mem_nhds hden_pos)] with θ' hden'
    simp only [sineSkewedVonMisesPDFReal_apply, vonMisesPDFReal_def, ← AddCircle.coe_sub,
      Function.Periodic.lift_coe]
    have hI0 : Real.besselI 0 (θ' 1) ≠ 0 := (Real.besselI_zero_left_pos (θ' 1)).ne'
    rw [Real.log_mul (by positivity) hden'.ne',
      Real.log_div (Real.exp_pos _).ne' hI0, Real.log_exp]; ring
  refine (hsum.congr_of_eventuallyEq heq_fn).congr_fderiv ?_
  rw [Fin.sum_univ_three]; ext v
  simp only [sineSkewedVonMisesScoreFn, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ← AddCircle.coe_sub,
    Function.Periodic.lift_coe, add_apply, smul_apply, smul_eq_mul, p0, p1, p2]
  ring

private lemma continuousOn_sineSkewedVonMises_besselI
    {θ₀ : Fin 3 → ℝ} {δ : ℝ}
    (hpos : ∀ θ ∈ Metric.closedBall θ₀ δ, 0 < θ 1) (ν : ℝ) :
    ContinuousOn (fun q : (Fin 3 → ℝ) × AddCircle (2 * π) ↦ Real.besselI ν (q.1 1))
      (Metric.closedBall θ₀ δ ×ˢ Set.univ) := by
  intro q hq
  have hcb : ContinuousAt (fun x : ℝ ↦ Real.besselI ν x) (q.1 1) :=
    (Real.continuousAt_besselI (Or.inl (hpos q.1 hq.1).ne')).comp
      (continuous_const.prodMk continuous_id).continuousAt
  exact (ContinuousAt.comp (f := fun r : (Fin 3 → ℝ) × AddCircle (2 * π) ↦ r.1 1) hcb
    ((continuous_apply 1).comp continuous_fst).continuousAt).continuousWithinAt

private lemma continuousOn_sineSkewedVonMisesPDFReal
    {θ₀ : Fin 3 → ℝ} {δ : ℝ}
    (hpos : ∀ θ ∈ Metric.closedBall θ₀ δ, 0 < θ 1) :
    ContinuousOn
      (fun q : (Fin 3 → ℝ) × AddCircle (2 * π) ↦
        sineSkewedVonMisesPDFReal (q.1 0 : AddCircle (2 * π)) (q.1 1) (q.1 2) q.2)
      (Metric.closedBall θ₀ δ ×ˢ Set.univ) := by
  have hcoe : Continuous fun q : (Fin 3 → ℝ) × AddCircle (2 * π) ↦
      q.2 - (q.1 0 : AddCircle (2 * π)) :=
    continuous_snd.sub
      (QuotientAddGroup.continuous_mk.comp ((continuous_apply 0).comp continuous_fst))
  have hsin_q := continuous_sin_periodic_lift.comp hcoe
  have hcos_q := continuous_cos_periodic_lift.comp hcoe
  have hnum : Continuous fun q : (Fin 3 → ℝ) × AddCircle (2 * π) ↦
      Real.exp (q.1 1 * Real.cos_periodic.lift (q.2 - (q.1 0 : AddCircle (2 * π)))) *
        (1 + q.1 2 * Real.sin_periodic.lift (q.2 - (q.1 0 : AddCircle (2 * π)))) :=
    (Real.continuous_exp.comp (((continuous_apply 1).comp continuous_fst).mul hcos_q)).mul
      (continuous_const.add (((continuous_apply 2).comp continuous_fst).mul hsin_q))
  have heq : (fun q : (Fin 3 → ℝ) × AddCircle (2 * π) ↦
        sineSkewedVonMisesPDFReal (q.1 0 : AddCircle (2 * π)) (q.1 1) (q.1 2) q.2) =
      fun q ↦ (Real.exp (q.1 1 * Real.cos_periodic.lift (q.2 - (q.1 0 : AddCircle (2 * π)))) *
        (1 + q.1 2 * Real.sin_periodic.lift (q.2 - (q.1 0 : AddCircle (2 * π))))) /
        Real.besselI 0 (q.1 1) := by
    funext q; simp only [sineSkewedVonMisesPDFReal_apply, vonMisesPDFReal_def]; ring
  rw [heq]
  exact hnum.continuousOn.div (continuousOn_sineSkewedVonMises_besselI hpos 0) fun q _ ↦
    (Real.besselI_zero_left_pos (q.1 1)).ne'

private lemma continuousOn_sineSkewedVonMisesScoreFn
    {θ₀ : Fin 3 → ℝ} {δ : ℝ}
    (hbounds : ∀ θ ∈ Metric.closedBall θ₀ δ, 0 < θ 1 ∧ θ 2 ∈ Ioo (-1) 1) (i : Fin 3) :
    ContinuousOn
      (fun q : (Fin 3 → ℝ) × AddCircle (2 * π) ↦
        sineSkewedVonMisesScoreFn (q.1 0 : AddCircle (2 * π)) (q.1 1) (q.1 2) i q.2)
      (Metric.closedBall θ₀ δ ×ˢ Set.univ) := by
  have hcoe : Continuous fun q : (Fin 3 → ℝ) × AddCircle (2 * π) ↦
      q.2 - (q.1 0 : AddCircle (2 * π)) :=
    continuous_snd.sub
      (QuotientAddGroup.continuous_mk.comp ((continuous_apply 0).comp continuous_fst))
  have hsin_q := continuous_sin_periodic_lift.comp hcoe
  have hcos_q := continuous_cos_periodic_lift.comp hcoe
  have hden_s : Continuous fun q : (Fin 3 → ℝ) × AddCircle (2 * π) ↦
      1 + q.1 2 * Real.sin_periodic.lift (q.2 - (q.1 0 : AddCircle (2 * π))) :=
    continuous_const.add (((continuous_apply 2).comp continuous_fst).mul hsin_q)
  have hden_ne : ∀ q ∈ Metric.closedBall θ₀ δ ×ˢ (Set.univ : Set (AddCircle (2 * π))),
      1 + q.1 2 * Real.sin_periodic.lift (q.2 - (q.1 0 : AddCircle (2 * π))) ≠ 0 :=
    fun q hq ↦ (one_add_lam_mul_sin_lift_pos (hbounds q.1 hq.1).2 _).ne'
  have hbessel := continuousOn_sineSkewedVonMises_besselI fun θ hθ ↦ (hbounds θ hθ).1
  fin_cases i
  · exact (((continuous_apply 1).comp continuous_fst).mul hsin_q).continuousOn.sub
      ((((continuous_apply 2).comp continuous_fst).mul hcos_q).continuousOn.div
        hden_s.continuousOn hden_ne)
  · exact hcos_q.continuousOn.sub ((hbessel 1).div (hbessel 0) fun q _ ↦
      (Real.besselI_zero_left_pos (q.1 1)).ne')
  · exact hsin_q.continuousOn.div hden_s.continuousOn hden_ne

private lemma hasLinearScoreOpAt_of_haar_density3
    (P : (Fin 3 → ℝ) → Measure (AddCircle (2 * π)))
    (p : (Fin 3 → ℝ) → AddCircle (2 * π) → ℝ)
    (θ₀ : Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (s_field : Fin 3 → (Fin 3 → ℝ) × AddCircle (2 * π) → ℝ)
    (hP_ball : ∀ θ ∈ Metric.ball θ₀ δ,
      P θ = AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ x))
    (hp_pos : ∀ θ ∈ Metric.closedBall θ₀ δ, ∀ x : AddCircle (2 * π), 0 < p θ x)
    (hp_cont : ContinuousOn (fun q : (Fin 3 → ℝ) × AddCircle (2 * π) ↦ p q.1 q.2)
      (Metric.closedBall θ₀ δ ×ˢ Set.univ))
    (hp_int : ∀ θ ∈ Metric.closedBall θ₀ δ, ∫ x, p θ x ∂AddCircle.haarAddCircle = 1)
    (hs_cont : ∀ i : Fin 3, ContinuousOn (s_field i) (Metric.closedBall θ₀ δ ×ˢ Set.univ))
    (hfderiv : ∀ θ ∈ Metric.closedBall θ₀ δ, ∀ x : AddCircle (2 * π),
      HasFDerivAt (fun θ' ↦ Real.log (p θ' x))
        (∑ i : Fin 3, (s_field i (θ, x)) • ContinuousLinearMap.proj (R := ℝ) i) θ)
    (hfin : IsFiniteMeasure (P θ₀))
    (f₀ : Fin 3 → AddCircle (2 * π) → ℝ) (hf₀ : ∀ i, Continuous (f₀ i))
    (hf₀_eq : ∀ i x, f₀ i x = s_field i (θ₀, x))
    {S : (Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 (P θ₀)}
    (hS : S = continuousCircleScoreOp (P θ₀) f₀ hf₀) :
    InformationTheory.HasLinearScoreOpAt P θ₀ S := by
  have hP_nhds : ∀ᶠ θ in 𝓝 θ₀,
      P θ = AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ x) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds θ₀ hδ) hP_ball
  have hP0 : P θ₀ = AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x) :=
    hP_nhds.self_of_nhds
  have : IsFiniteMeasure
      (AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) :=
    isFiniteMeasure_withDensity_haarAddCircle_center hδ hp_pos hp_cont hp_int
  have hs_cont_x : ∀ i : Fin 3, Continuous fun x : AddCircle (2 * π) ↦ s_field i (θ₀, x) := by
    intro i; convert hf₀ i using 1; funext x; exact (hf₀_eq i x).symm
  have hDQM := hasLinearScoreOpAt_continuousCircleScoreOp p θ₀ hδ s_field hp_pos hp_cont hp_int
    hs_cont hfderiv hs_cont_x
  have hf₀_fun : f₀ = fun i x ↦ s_field i (θ₀, x) := funext fun i ↦ funext (hf₀_eq i)
  have hS_ae : ∀ v : Fin 3 → ℝ,
      (S v : AddCircle (2 * π) → ℝ) =ᵐ[P θ₀]
        (continuousCircleScoreOp
          (AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x))
          (fun i x ↦ s_field i (θ₀, x)) hs_cont_x v : AddCircle (2 * π) → ℝ) := by
    intro v; subst hS hf₀_fun
    have hsub : ∀ {μ₁ μ₂ : Measure (AddCircle (2 * π))} [inst1 : IsFiniteMeasure μ₁]
        [inst2 : IsFiniteMeasure μ₂], μ₁ = μ₂ → ∀ h1 h2,
        ((continuousCircleScoreOp μ₁ (fun i x ↦ s_field i (θ₀, x)) h1 v : Lp ℝ 2 μ₁) :
          AddCircle (2 * π) → ℝ) =ᵐ[μ₁]
        ((continuousCircleScoreOp μ₂ (fun i x ↦ s_field i (θ₀, x)) h2 v : Lp ℝ 2 μ₂) :
          AddCircle (2 * π) → ℝ) := by
      rintro μ _ inst1 inst2 rfl h1 h2
      rw [Subsingleton.elim inst1 inst2]
    exact hsub hP0 hf₀ hs_cont_x
  exact hasLinearScoreOpAt_congr_nhds hP_nhds hS_ae hDQM

/-- **Differentiability in quadratic mean (DQM)** of the sine-skewed von Mises family at every
interior parameter `(μ₀, κ, λ)` with `κ > 0` and `λ ∈ (-1, 1)`. -/
theorem hasLinearScoreOpAt_sineSkewedVonMises
    (μ₀ : ℝ) {κ : ℝ} (hκ : 0 < κ) {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) :
    InformationTheory.HasLinearScoreOpAt
      (fun θ : Fin 3 → ℝ ↦ sineSkewedVonMisesMeasure (θ 0 : AddCircle (2 * π)) (θ 1) (θ 2))
      ![μ₀, κ, lam]
      (sineSkewedVonMisesScoreOp (μ₀ : AddCircle (2 * π)) κ lam) := by
  let θ₀ : Fin 3 → ℝ := ![μ₀, κ, lam]
  let p : (Fin 3 → ℝ) → AddCircle (2 * π) → ℝ :=
    fun θ x ↦ sineSkewedVonMisesPDFReal (θ 0 : AddCircle (2 * π)) (θ 1) (θ 2) x
  let s_field : Fin 3 → (Fin 3 → ℝ) × AddCircle (2 * π) → ℝ :=
    fun i q ↦ sineSkewedVonMisesScoreFn (q.1 0 : AddCircle (2 * π)) (q.1 1) (q.1 2) i q.2
  let δ : ℝ := min (κ / 2) ((1 - |lam|) / 2)
  have hδ : 0 < δ := lt_min (half_pos hκ) (half_pos (sub_pos.mpr (abs_lt.mpr hlam)))
  have hball_bounds : ∀ θ ∈ Metric.closedBall θ₀ δ, 0 < θ 1 ∧ θ 2 ∈ Ioo (-1) 1 := by
    intro θ hθ
    rw [Metric.mem_closedBall, dist_eq_norm] at hθ
    have h1 : |θ 1 - κ| ≤ δ := by
      have h := (norm_le_pi_norm (θ - θ₀) 1).trans hθ
      simpa [θ₀, Pi.sub_apply] using h
    have h2 : |θ 2 - lam| ≤ δ := by
      have h := (norm_le_pi_norm (θ - θ₀) 2).trans hθ
      simpa [θ₀, Pi.sub_apply] using h
    have hκ_pos : 0 < θ 1 := by
      have := (abs_le.mp h1).1
      have := min_le_left (κ / 2) ((1 - |lam|) / 2)
      linarith
    have hlam_abs : |θ 2| < 1 := by
      have htri : |θ 2| ≤ |θ 2 - lam| + |lam| := by
        simpa [sub_add_cancel] using abs_add_le (θ 2 - lam) lam
      have hd2 : δ ≤ (1 - |lam|) / 2 := min_le_right _ _
      have hlt : |lam| < 1 := abs_lt.mpr hlam
      linarith
    exact ⟨hκ_pos, abs_lt.mp hlam_abs⟩
  refine hasLinearScoreOpAt_of_haar_density3
    (fun θ : Fin 3 → ℝ ↦ sineSkewedVonMisesMeasure (θ 0 : AddCircle (2 * π)) (θ 1) (θ 2))
    p θ₀ hδ s_field
    (fun θ _ ↦ sineSkewedVonMisesMeasure_def _ _ _)
    (fun θ hθ x ↦ sineSkewedVonMisesPDFReal_pos _ _ (hball_bounds θ hθ).2 x)
    (continuousOn_sineSkewedVonMisesPDFReal fun θ hθ ↦ (hball_bounds θ hθ).1)
    (fun θ _ ↦ integral_sineSkewedVonMisesPDFReal _ _ _)
    (continuousOn_sineSkewedVonMisesScoreFn hball_bounds)
    (fun θ hθ x ↦ hasFDerivAt_log_sineSkewedVonMisesPDFReal
      (hball_bounds θ hθ).1 (hball_bounds θ hθ).2 x)
    (isFiniteMeasure_sineSkewedVonMisesMeasure _ _ _)
    (sineSkewedVonMisesScoreFn (μ₀ : AddCircle (2 * π)) κ lam)
    (continuous_sineSkewedVonMisesScoreFn (μ₀ : AddCircle (2 * π)) κ hlam)
    (fun i x ↦ rfl)
    ?_
  rw [sineSkewedVonMisesScoreOp]
  split_ifs
  rfl

/-- The Fisher information matrix `InformationTheory.fisherMatrix` of `sineSkewedVonMisesScoreOp`
equals `sineSkewedVonMisesFisherInfo κ lam` for all `κ > 0` and `λ ∈ (-1, 1)`. -/
theorem fisherMatrix_sineSkewedVonMisesScoreOp
    (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 < κ) {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) :
    InformationTheory.fisherMatrix (sineSkewedVonMisesScoreOp m κ lam) =
      sineSkewedVonMisesFisherInfo κ lam := by
  have := isFiniteMeasure_sineSkewedVonMisesMeasure m κ lam
  ext i j
  rw [sineSkewedVonMisesScoreOp]
  split_ifs
  rw [fisherMatrix_continuousCircleScoreOp_apply]
  fin_cases i <;> fin_cases j
  · simp only [sineSkewedVonMisesScoreFn, ← sq]
    exact integral_sineSkewedVonMises_score_mu_sq m hκ hlam
  · exact integral_sineSkewedVonMises_score_mu_mul_kappa m κ hlam
  · exact integral_sineSkewedVonMises_score_mu_mul_lam m κ hlam
  · exact (integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)).trans
      (integral_sineSkewedVonMises_score_mu_mul_kappa m κ hlam)
  · simp only [sineSkewedVonMisesScoreFn, ← sq]
    exact integral_sineSkewedVonMises_score_kappa_sq m hκ hlam
  · exact integral_sineSkewedVonMises_score_kappa_mul_lam m κ hlam
  · exact (integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)).trans
      (integral_sineSkewedVonMises_score_mu_mul_lam m κ hlam)
  · exact (integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)).trans
      (integral_sineSkewedVonMises_score_kappa_mul_lam m κ hlam)
  · simp only [sineSkewedVonMisesScoreFn, ← sq]
    exact integral_sineSkewedVonMises_score_lam_sq m κ hlam

/-- Positive semidefiniteness of the `3 × 3` sine-skewed von Mises Fisher information matrix
for `κ > 0` and `λ ∈ (-1, 1)`. -/
theorem posSemidef_sineSkewedVonMisesFisherInfo
    {κ : ℝ} (hκ : 0 < κ) {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) :
    (sineSkewedVonMisesFisherInfo κ lam).PosSemidef :=
  fisherMatrix_sineSkewedVonMisesScoreOp (0 : AddCircle (2 * π)) hκ hlam ▸
    InformationTheory.posSemidef_fisherMatrix _

/-! ### Location and joint identifiability -/

/-- **Location identifiability of the sine-skewed von Mises family**: for every `κ > 0` and
`λ ∈ [-1, 1]`, the location map `m ↦ sineSkewedVonMisesMeasure m κ lam` is injective. -/
theorem injective_sineSkewedVonMisesMeasure_loc
    {κ : ℝ} (hκ : 0 < κ) {lam : ℝ} (hlam : lam ∈ Icc (-1) 1) :
    Function.Injective fun m : AddCircle (2 * π) ↦ sineSkewedVonMisesMeasure m κ lam := by
  let y : ℝ := (1 / (2 * π * Real.besselI 0 κ)) *
    ∫ x in -π..π, Real.sin x * Real.exp (κ * Real.cos x) * (1 + lam * Real.sin x)
  let z : ℂ := ⟨Real.besselI 1 κ / Real.besselI 0 κ, y⟩
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hre : z.re = 0 := congrArg Complex.re hz0
    have hpos : 0 < Real.besselI 1 κ / Real.besselI 0 κ :=
      div_pos (Real.besselI_pos (by norm_num) hκ) (Real.besselI_zero_left_pos κ)
    change Real.besselI 1 κ / Real.besselI 0 κ = 0 at hre
    linarith
  have hmoment : ∀ m : AddCircle (2 * π),
      ∫ θ, fourier (1 : ℤ) θ ∂sineSkewedVonMisesMeasure m κ lam = fourier (1 : ℤ) m * z := by
    intro m
    have : IsProbabilityMeasure (sineSkewedVonMisesMeasure m κ lam) :=
      isProbabilityMeasure_sineSkewedVonMisesMeasure m κ hlam
    have hint : Integrable (fun θ : AddCircle (2 * π) ↦ fourier (1 : ℤ) (θ - m))
        (sineSkewedVonMisesMeasure m κ lam) :=
      ((fourier (1 : ℤ)).continuous.comp
        (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre_int : ∫ θ, (fourier (1 : ℤ) (θ - m)).re ∂sineSkewedVonMisesMeasure m κ lam =
        Real.besselI 1 κ / Real.besselI 0 κ := by
      have hfn : (fun θ : AddCircle (2 * π) ↦ (fourier (1 : ℤ) (θ - m)).re) =
          fun θ ↦ Real.cos_periodic.lift (θ - m) := funext fun θ ↦ by
        simpa using fourier_natCast_re 1 (θ - m)
      rw [hfn, integral_sineSkewedVonMisesMeasure_sub m κ hlam Real.cos_periodic.lift]
      have hsplit : (fun x : ℝ ↦ Real.cos_periodic.lift (x : AddCircle (2 * π)) *
            Real.exp (κ * Real.cos x) * (1 + lam * Real.sin x)) =
          fun x ↦ Real.exp (κ * Real.cos x) * Real.cos x +
            Real.exp (κ * Real.cos x) * (lam * Real.cos x * Real.sin x) := funext fun x ↦ by
        rw [Function.Periodic.lift_coe]; ring
      have hodd : ∫ x in -π..π, Real.exp (κ * Real.cos x) * (lam * Real.cos x * Real.sin x) =
        0 := by
        refine intervalIntegral_pi_eq_zero_of_odd fun x ↦ ?_; simp only [Real.cos_neg,
          Real.sin_neg]; ring
      have hbes := Real.integral_exp_mul_cos_mul_cos κ 1
      simp only [Nat.cast_one, one_mul] at hbes
      rw [hsplit,
        intervalIntegral.integral_add
          (intervalIntegrable_exp_cos_mul κ Real.continuous_cos)
          (intervalIntegrable_exp_cos_mul κ (f := fun x ↦ lam * Real.cos x * Real.sin x)
            ((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin)),
        hbes, hodd, add_zero]
      have hI0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
      have h2π : (2 * π) ≠ 0 := two_pi_pos.ne'
      field_simp
    have him_int : ∫ θ, (fourier (1 : ℤ) (θ - m)).im ∂sineSkewedVonMisesMeasure m κ lam = y := by
      have hfn : (fun θ : AddCircle (2 * π) ↦ (fourier (1 : ℤ) (θ - m)).im) =
          fun θ ↦ Real.sin_periodic.lift (θ - m) := funext fun θ ↦ by
        simpa using fourier_natCast_im 1 (θ - m)
      rw [hfn, integral_sineSkewedVonMisesMeasure_sub m κ hlam Real.sin_periodic.lift]
      refine congrArg _ (intervalIntegral.integral_congr fun x _ ↦ ?_)
      rw [Function.Periodic.lift_coe]
    have hshift : ∫ θ, fourier (1 : ℤ) (θ - m) ∂sineSkewedVonMisesMeasure m κ lam = z := by
      apply Complex.ext
      · rw [← RCLike.re_to_complex,
        ← integral_re hint]; simpa only [RCLike.re_to_complex] using hre_int
      · rw [← RCLike.im_to_complex,
        ← integral_im hint]; simpa only [RCLike.im_to_complex] using him_int
    have hmul : ∀ θ : AddCircle (2 * π),
        fourier (1 : ℤ) θ = fourier (1 : ℤ) m * fourier (1 : ℤ) (θ - m) := fun θ ↦ by
      rw [fourier_sub_eq_mul, ← mul_assoc, mul_comm (fourier (1 : ℤ) m) (fourier (-1 : ℤ) m),
        fourier_neg_mul_self, one_mul]
    rw [show (fun θ : AddCircle (2 * π) ↦ fourier (1 : ℤ) θ) =
        fun θ ↦ fourier (1 : ℤ) m * fourier (1 : ℤ) (θ - m) from funext hmul,
      integral_const_mul, hshift]
  intro m₁ m₂ hm
  dsimp only at hm
  have hm_int : ∫ θ, fourier (1 : ℤ) θ ∂sineSkewedVonMisesMeasure m₁ κ lam =
      ∫ θ, fourier (1 : ℤ) θ ∂sineSkewedVonMisesMeasure m₂ κ lam := by rw [hm]
  have hf : fourier (1 : ℤ) m₁ = fourier (1 : ℤ) m₂ :=
    mul_right_cancel₀ hz_ne ((hmoment m₁).symm.trans (hm_int.trans (hmoment m₂)))
  simp only [fourier_apply, one_zsmul] at hf
  exact AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext hf)

private lemma strictMonoOn_besselI_zero : StrictMonoOn (Real.besselI 0) (Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (fun x hx ↦ ((Real.continuousAt_besselI (Or.inl (ne_of_gt hx))).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hd := Real.hasDerivAt_besselI 0 hx.ne'
  simp only [zero_add, zero_div, zero_mul, add_zero] at hd
  rw [hd.deriv]; exact Real.besselI_pos (by norm_num) hx

private lemma sineSkewedVonMisesPDFReal_eq_of_measure_eq
    {m₁ m₂ : AddCircle (2 * π)} {κ₁ κ₂ : ℝ} {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ ∈ Icc (-1) 1) (hlam₂ : lam₂ ∈ Icc (-1) 1)
    (hm : sineSkewedVonMisesMeasure m₁ κ₁ lam₁ = sineSkewedVonMisesMeasure m₂ κ₂ lam₂) :
    ∀ θ : AddCircle (2 * π),
      sineSkewedVonMisesPDFReal m₁ κ₁ lam₁ θ = sineSkewedVonMisesPDFReal m₂ κ₂ lam₂ θ := by
  have hrn1 := Measure.rnDeriv_withDensity AddCircle.haarAddCircle
    (ENNReal.measurable_ofReal.comp (continuous_sineSkewedVonMisesPDFReal m₁ κ₁ lam₁).measurable)
  have hrn2 := Measure.rnDeriv_withDensity AddCircle.haarAddCircle
    (ENNReal.measurable_ofReal.comp (continuous_sineSkewedVonMisesPDFReal m₂ κ₂ lam₂).measurable)
  have hrn_eq : (sineSkewedVonMisesMeasure m₁ κ₁ lam₁).rnDeriv AddCircle.haarAddCircle =
      (sineSkewedVonMisesMeasure m₂ κ₂ lam₂).rnDeriv AddCircle.haarAddCircle := by rw [hm]
  have hae : sineSkewedVonMisesPDFReal m₁ κ₁ lam₁ =ᵐ[AddCircle.haarAddCircle]
      sineSkewedVonMisesPDFReal m₂ κ₂ lam₂ := by
    filter_upwards [hrn1, hrn2] with θ h1 h2
    rw [sineSkewedVonMisesMeasure_def] at hrn_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (sineSkewedVonMisesPDFReal_nonneg m₁ κ₁ hlam₁ θ)
      (sineSkewedVonMisesPDFReal_nonneg m₂ κ₂ hlam₂ θ)).mp
      ((h1.symm.trans (congrFun hrn_eq θ)).trans h2)
  exact fun θ ↦ congrFun
    (((continuous_sineSkewedVonMisesPDFReal m₁ κ₁ lam₁).ae_eq_iff_eq AddCircle.haarAddCircle
      (continuous_sineSkewedVonMisesPDFReal m₂ κ₂ lam₂)).mp hae) θ

private lemma sineSkewedVonMisesPDFReal_mul_add_pi
    (m : AddCircle (2 * π)) (κ lam : ℝ) (θ : AddCircle (2 * π)) :
    sineSkewedVonMisesPDFReal m κ lam θ * sineSkewedVonMisesPDFReal m κ lam (θ + (π : ℝ)) =
      (1 - lam ^ 2 * Real.sin_periodic.lift (θ - m) ^ 2) / Real.besselI 0 κ ^ 2 := by
  have hcos_pi : Real.cos_periodic.lift ((θ + (π : ℝ)) - m) = -Real.cos_periodic.lift (θ - m) := by
    have hshift : (θ + (π : ℝ)) - m = (θ - m) + (π : ℝ) := by abel
    rw [hshift]; induction θ - m using QuotientAddGroup.induction_on with | H x =>
      rw [← AddCircle.coe_add, Function.Periodic.lift_coe, Function.Periodic.lift_coe,
        Real.cos_add_pi]
  have hsin_pi : Real.sin_periodic.lift ((θ + (π : ℝ)) - m) = -Real.sin_periodic.lift (θ - m) := by
    have hshift : (θ + (π : ℝ)) - m = (θ - m) + (π : ℝ) := by abel
    rw [hshift]; induction θ - m using QuotientAddGroup.induction_on with | H x =>
      rw [← AddCircle.coe_add, Function.Periodic.lift_coe, Function.Periodic.lift_coe,
        Real.sin_add_pi]
  simp only [sineSkewedVonMisesPDFReal_apply, vonMisesPDFReal_def, hcos_pi, hsin_pi]
  set E := Real.exp (κ * Real.cos_periodic.lift (θ - m))
  set D := Real.besselI 0 κ
  have hE : E * Real.exp (κ * -Real.cos_periodic.lift (θ - m)) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    (E / D * (1 + lam * Real.sin_periodic.lift (θ - m))) *
        (Real.exp (κ * -Real.cos_periodic.lift (θ - m)) / D *
          (1 + lam * -Real.sin_periodic.lift (θ - m))) =
      ((E * Real.exp (κ * -Real.cos_periodic.lift (θ - m))) *
        (1 - lam ^ 2 * Real.sin_periodic.lift (θ - m) ^ 2)) / D ^ 2 := by ring
    _ = (1 - lam ^ 2 * Real.sin_periodic.lift (θ - m) ^ 2) / D ^ 2 := by rw [hE, one_mul]

/-- **Joint parameter identifiability of the sine-skewed von Mises family** on
`AddCircle (2 * π) × (0, ∞) × [-1, 1]`. -/
theorem injective_sineSkewedVonMisesMeasure :
    Function.Injective fun p : AddCircle (2 * π) × Ioi (0 : ℝ) × Icc (-1 : ℝ) 1 ↦
      sineSkewedVonMisesMeasure p.1 p.2.1 p.2.2.1 := by
  rintro ⟨m₁, ⟨κ₁, hκ₁⟩, ⟨lam₁, hlam₁⟩⟩ ⟨m₂, ⟨κ₂, hκ₂⟩, ⟨lam₂, hlam₂⟩⟩ hm
  dsimp only at hm
  have hpdf := sineSkewedVonMisesPDFReal_eq_of_measure_eq hlam₁ hlam₂ hm
  let C₁ : ℝ := 1 / Real.besselI 0 κ₁ ^ 2
  let C₂ : ℝ := 1 / Real.besselI 0 κ₂ ^ 2
  have hC₁_pos : 0 < C₁ := by positivity [Real.besselI_zero_left_pos κ₁]
  have hC₂_pos : 0 < C₂ := by positivity [Real.besselI_zero_left_pos κ₂]
  have hprod : ∀ θ : AddCircle (2 * π),
      C₁ * (1 - lam₁ ^ 2 * Real.sin_periodic.lift (θ - m₁) ^ 2) =
        C₂ * (1 - lam₂ ^ 2 * Real.sin_periodic.lift (θ - m₂) ^ 2) := fun θ ↦ by
    have h1 := sineSkewedVonMisesPDFReal_mul_add_pi m₁ κ₁ lam₁ θ
    have h2 := sineSkewedVonMisesPDFReal_mul_add_pi m₂ κ₂ lam₂ θ
    rw [hpdf θ, hpdf (θ + (π : ℝ)), h2] at h1
    simpa [C₁, C₂, div_eq_mul_inv, mul_comm] using h1.symm
  have hsin_zero : Real.sin_periodic.lift (0 : AddCircle (2 * π)) = 0 := by
    rw [show (0 : AddCircle (2 * π)) = ((0 : ℝ) : AddCircle (2 * π)) from rfl,
      Function.Periodic.lift_coe, Real.sin_zero]
  have hcos_zero : Real.cos_periodic.lift (0 : AddCircle (2 * π)) = 1 := by
    rw [show (0 : AddCircle (2 * π)) = ((0 : ℝ) : AddCircle (2 * π)) from rfl,
      Function.Periodic.lift_coe, Real.cos_zero]
  have hC_eq : C₁ = C₂ := by
    refine le_antisymm ?_ ?_
    · have h := hprod m₁
      simp only [sub_self, hsin_zero, zero_pow two_ne_zero, mul_zero, sub_zero, mul_one] at h
      have hle : 1 - lam₂ ^ 2 * Real.sin_periodic.lift (m₁ - m₂) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg lam₂, sq_nonneg (Real.sin_periodic.lift (m₁ - m₂))]
      nlinarith
    · have h := hprod m₂
      simp only [sub_self, hsin_zero, zero_pow two_ne_zero, mul_zero, sub_zero, mul_one] at h
      have hle : 1 - lam₁ ^ 2 * Real.sin_periodic.lift (m₂ - m₁) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg lam₁, sq_nonneg (Real.sin_periodic.lift (m₂ - m₁))]
      nlinarith
  have hI0_eq : Real.besselI 0 κ₁ = Real.besselI 0 κ₂ := by
    have hsq : Real.besselI 0 κ₁ ^ 2 = Real.besselI 0 κ₂ ^ 2 := by
      dsimp only [C₁, C₂] at hC_eq; exact inv_injective (by simpa using hC_eq)
    have hpos1 : 0 < Real.besselI 0 κ₁ := Real.besselI_zero_left_pos κ₁
    have hpos2 : 0 < Real.besselI 0 κ₂ := Real.besselI_zero_left_pos κ₂
    nlinarith
  have hκ_eq : κ₁ = κ₂ := strictMonoOn_besselI_zero.injOn hκ₁ hκ₂ hI0_eq
  subst hκ_eq
  have hsin_sq_eq : ∀ θ : AddCircle (2 * π),
      lam₁ ^ 2 * Real.sin_periodic.lift (θ - m₁) ^ 2 =
        lam₂ ^ 2 * Real.sin_periodic.lift (θ - m₂) ^ 2 := fun θ ↦ by
    have h := hprod θ; rw [hC_eq] at h; linarith [mul_left_cancel₀ hC₂_pos.ne' h]
  have hm_eq : m₁ = m₂ := by
    by_cases hlam1_0 : lam₁ = 0
    · have hlam2_0 : lam₂ = 0 := by
        have h := hsin_sq_eq (m₂ + (π / 2 : ℝ))
        have hshift : (m₂ + (π / 2 : ℝ)) - m₂ = (π / 2 : ℝ) := by abel
        rw [hlam1_0, hshift, Function.Periodic.lift_coe, Real.sin_pi_div_two] at h; nlinarith
      have hm1 := hpdf m₁
      simp only [sineSkewedVonMisesPDFReal_apply, hlam1_0, hlam2_0, zero_mul, add_zero, mul_one,
        vonMisesPDFReal_def, sub_self, hcos_zero] at hm1
      have hI0 : 0 < Real.besselI 0 κ₁ := Real.besselI_zero_left_pos κ₁
      have hexp : Real.exp κ₁ = Real.exp (κ₁ * Real.cos_periodic.lift (m₁ - m₂)) :=
        (div_left_inj₀ hI0.ne').mp hm1
      have hcos1 : Real.cos_periodic.lift (m₁ - m₂) = 1 :=
        mul_left_cancel₀ hκ₁.ne' (by linarith [Real.exp_injective hexp])
      obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (m₁ - m₂)
      rw [← hx, Function.Periodic.lift_coe, Real.cos_eq_one_iff] at hcos1
      obtain ⟨k, hk⟩ := hcos1
      have h0 : m₁ - m₂ = 0 := by
        rw [← hx]
        exact (AddCircle.coe_eq_zero_iff (2 * π)).mpr ⟨k, by simpa [zsmul_eq_mul] using hk⟩
      exact sub_eq_zero.mp h0
    · have h := hsin_sq_eq m₂
      simp only [sub_self, hsin_zero, zero_pow two_ne_zero, mul_zero] at h
      have hsin_sq0 : Real.sin_periodic.lift (m₂ - m₁) ^ 2 = 0 :=
        (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hlam1_0)
      have hsin0 : Real.sin_periodic.lift (m₂ - m₁) = 0 := sq_eq_zero_iff.mp hsin_sq0
      obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (m₂ - m₁)
      rw [← hx, Function.Periodic.lift_coe] at hsin0
      have hcos_sq : Real.cos x ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq x; rw [hsin0] at this; linarith
      rcases sq_eq_one_iff.mp hcos_sq with hcos1 | hcosm1
      · rw [Real.cos_eq_one_iff] at hcos1
        obtain ⟨k, hk⟩ := hcos1
        have h0 : m₂ - m₁ = 0 := by
          rw [← hx]
          exact (AddCircle.coe_eq_zero_iff (2 * π)).mpr ⟨k, by simpa [zsmul_eq_mul] using hk⟩
        exact (sub_eq_zero.mp h0).symm
      · exfalso
        have hm2 := hpdf m₂
        simp only [sineSkewedVonMisesPDFReal_apply, vonMisesPDFReal_def, ← hx,
          Function.Periodic.lift_coe, hsin0, hcosm1, sub_self, hcos_zero, hsin_zero,
          mul_zero, add_zero, mul_one, mul_neg_one] at hm2
        have hI0 : 0 < Real.besselI 0 κ₁ := Real.besselI_zero_left_pos κ₁
        have hexp : Real.exp (-κ₁) = Real.exp κ₁ := (div_left_inj₀ hI0.ne').mp hm2
        have hk_neg : -κ₁ = κ₁ := Real.exp_injective hexp
        linarith [hκ₁.out]
  subst hm_eq
  have hm_pi2 := hpdf (m₁ + (π / 2 : ℝ))
  have hshift : (m₁ + (π / 2 : ℝ)) - m₁ = (π / 2 : ℝ) := by abel
  simp only [sineSkewedVonMisesPDFReal_apply, hshift, Function.Periodic.lift_coe,
    Real.sin_pi_div_two, mul_one] at hm_pi2
  have h1lam : 1 + lam₁ = 1 + lam₂ :=
    mul_left_cancel₀ (vonMisesPDFReal_pos _ _ _).ne' hm_pi2
  have hlam_eq : lam₁ = lam₂ := by linarith
  subst hlam_eq; rfl

end Papers.arxiv_2510_18367
