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

public import Papers.arxiv_2510_18367.CircleMetric
public import Papers.arxiv_2510_18367.CircularMoments
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.VonMises.Basic

import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Uniform-Contaminated von Mises Distribution and Wasserstein Contamination Bound

This module formalizes the uniform-contaminated von Mises circular distribution family
`(1 - ε) vM(m, κ) + ε Unif(S¹)` from Section 3.4 of Otani and Matsuda,
*Wasserstein projection estimators for circular distributions* (`arXiv:2510.18367v2`),
together with its mixture decomposition, boundary cases (`ε = 0` and `ε = 1`), rotational
equivariance, and quantitative `L^p` Wasserstein contamination bound `W_p ≤ π ε^{1/p}`.

All definitions and theorems are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2510_18367.contaminatedVonMisesPDFReal`: density
  `(1 - ε) vM_pdf(m, κ; θ) + ε` with respect to normalized Haar measure `AddCircle.haarAddCircle`.
* `Papers.arxiv_2510_18367.contaminatedVonMisesMeasure`: circular measure on `AddCircle (2 * π)`
  with Haar density `contaminatedVonMisesPDFReal m κ eps`.

## Main statements

* `Papers.arxiv_2510_18367.contaminatedVonMisesPDFReal_nonneg` and
  `Papers.arxiv_2510_18367.contaminatedVonMisesPDFReal_pos`: nonnegativity and strict positivity
  of the contaminated von Mises density for `ε ∈ [0, 1]`.
* `Papers.arxiv_2510_18367.integral_contaminatedVonMisesPDFReal` and
  `Papers.arxiv_2510_18367.isProbabilityMeasure_contaminatedVonMisesMeasure`: normalization and
  probability measure property for `ε ∈ [0, 1]`.
* `Papers.arxiv_2510_18367.contaminatedVonMisesMeasure_eq_add`,
  `Papers.arxiv_2510_18367.contaminatedVonMisesMeasure_zero`, and
  `Papers.arxiv_2510_18367.contaminatedVonMisesMeasure_one`: convex mixture decomposition
  `(1 - ε) • vM(m, κ) + ε • Unif(S¹)` and pure/uniform boundary specializations.
* `Papers.arxiv_2510_18367.map_add_right_contaminatedVonMisesMeasure`: rotational equivariance.
* `Papers.arxiv_2510_18367.wassersteinEDist_contaminatedVonMisesMeasure_le` and
  `Papers.arxiv_2510_18367.wassersteinEDist_one_contaminatedVonMisesMeasure_le`: quantitative
  `L^p` (`1 ≤ p`) and `L^1` Wasserstein distance bounds `W_p ≤ π ε^{1/p}` and `W_1 ≤ π ε`
  between the contaminated and uncontaminated von Mises laws.

## Source correspondence

* Section 3.4 (`West_circle_arxiv_v2.tex`, lines 684–699): robustness against uniform noise
  contamination `p(x | μ, κ, ε) = (1 - ε) vM(x | μ, κ) + ε / (2π)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosCVM : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Contaminated von Mises density and measure -/

/-- Probability density of the von Mises distribution with uniform noise contamination ratio `ε`
with respect to normalized Haar measure `AddCircle.haarAddCircle`
(`West_circle_arxiv_v2.tex`, Section 3.4). -/
@[expose]
def contaminatedVonMisesPDFReal (m : AddCircle (2 * π)) (κ eps : ℝ)
    (θ : AddCircle (2 * π)) : ℝ :=
  (1 - eps) * vonMisesPDFReal m κ θ + eps

/-- Defining formula for `contaminatedVonMisesPDFReal`. -/
theorem contaminatedVonMisesPDFReal_def (m : AddCircle (2 * π)) (κ eps : ℝ) :
    contaminatedVonMisesPDFReal m κ eps = fun θ ↦ (1 - eps) * vonMisesPDFReal m κ θ + eps := rfl

/-- Pointwise evaluation of `contaminatedVonMisesPDFReal`. -/
@[simp]
theorem contaminatedVonMisesPDFReal_apply
    (m : AddCircle (2 * π)) (κ eps : ℝ) (θ : AddCircle (2 * π)) :
    contaminatedVonMisesPDFReal m κ eps θ = (1 - eps) * vonMisesPDFReal m κ θ + eps := rfl

/-- The uniform-contaminated von Mises measure `(1 - ε) vM(m, κ) + ε Unif(S¹)` on
`AddCircle (2 * π)`. -/
@[expose]
def contaminatedVonMisesMeasure (m : AddCircle (2 * π)) (κ eps : ℝ) :
    Measure (AddCircle (2 * π)) :=
  AddCircle.haarAddCircle.withDensity fun θ ↦
    ENNReal.ofReal (contaminatedVonMisesPDFReal m κ eps θ)

/-- Defining formula for `contaminatedVonMisesMeasure`. -/
theorem contaminatedVonMisesMeasure_def (m : AddCircle (2 * π)) (κ eps : ℝ) :
    contaminatedVonMisesMeasure m κ eps = AddCircle.haarAddCircle.withDensity
      fun θ ↦ ENNReal.ofReal (contaminatedVonMisesPDFReal m κ eps θ) := rfl

/-- Set evaluation of `contaminatedVonMisesMeasure`. -/
@[simp]
theorem contaminatedVonMisesMeasure_apply
    (m : AddCircle (2 * π)) (κ eps : ℝ) (s : Set (AddCircle (2 * π))) :
    contaminatedVonMisesMeasure m κ eps s = (AddCircle.haarAddCircle.withDensity
      fun θ ↦ ENNReal.ofReal (contaminatedVonMisesPDFReal m κ eps θ)) s := rfl

/-- Nonnegativity of `contaminatedVonMisesPDFReal` for `ε ∈ [0, 1]`. -/
theorem contaminatedVonMisesPDFReal_nonneg (m : AddCircle (2 * π)) (κ : ℝ)
    {eps : ℝ} (heps : eps ∈ Icc 0 1) (θ : AddCircle (2 * π)) :
    0 ≤ contaminatedVonMisesPDFReal m κ eps θ :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr heps.2) (vonMisesPDFReal_pos m κ θ).le) heps.1

/-- Strict positivity of `contaminatedVonMisesPDFReal` for `ε ∈ [0, 1]`. -/
theorem contaminatedVonMisesPDFReal_pos (m : AddCircle (2 * π)) (κ : ℝ)
    {eps : ℝ} (heps : eps ∈ Icc 0 1) (θ : AddCircle (2 * π)) :
    0 < contaminatedVonMisesPDFReal m κ eps θ := by
  have hvm : 0 < vonMisesPDFReal m κ θ := vonMisesPDFReal_pos m κ θ
  rcases eq_or_lt_of_le heps.1 with rfl | hpos
  · simp [hvm]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr heps.2) hvm.le) hpos

private lemma continuous_contaminatedVonMisesPDFReal (m : AddCircle (2 * π)) (κ eps : ℝ) :
    Continuous (contaminatedVonMisesPDFReal m κ eps) :=
  (continuous_const.mul (continuous_vonMisesPDFReal m κ)).add continuous_const

/-- The contaminated von Mises density integrates to `1` with respect to
`AddCircle.haarAddCircle` for all `κ, ε ∈ ℝ`. -/
theorem integral_contaminatedVonMisesPDFReal (m : AddCircle (2 * π)) (κ eps : ℝ) :
    ∫ θ, contaminatedVonMisesPDFReal m κ eps θ ∂AddCircle.haarAddCircle = 1 := by
  simp_rw [contaminatedVonMisesPDFReal_apply]
  rw [integral_add
      ((integrable_haarAddCircle_of_continuous (continuous_vonMisesPDFReal m κ)).const_mul _)
      (integrable_const _),
    integral_const_mul, integral_vonMisesPDFReal, integral_const]
  simp only [probReal_univ, one_smul]; ring

/-- `contaminatedVonMisesMeasure m κ eps` is a probability measure whenever `ε ∈ [0, 1]`. -/
theorem isProbabilityMeasure_contaminatedVonMisesMeasure
    (m : AddCircle (2 * π)) (κ : ℝ) {eps : ℝ} (heps : eps ∈ Icc 0 1) :
    IsProbabilityMeasure (contaminatedVonMisesMeasure m κ eps) := by
  refine ⟨?_⟩
  rw [contaminatedVonMisesMeasure_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_haarAddCircle_of_continuous (continuous_contaminatedVonMisesPDFReal m κ eps))
      (ae_of_all _ (contaminatedVonMisesPDFReal_nonneg m κ heps)),
    integral_contaminatedVonMisesPDFReal, ENNReal.ofReal_one]

/-! ### Mixture decomposition, boundary cases, and rotational equivariance -/

/-- Mixture decomposition of `contaminatedVonMisesMeasure` into a convex combination of
`vonMisesMeasure m κ` and uniform `AddCircle.haarAddCircle` for `0 ≤ κ` and `ε ∈ [0, 1]`. -/
theorem contaminatedVonMisesMeasure_eq_add
    (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) {eps : ℝ} (heps : eps ∈ Icc 0 1) :
    contaminatedVonMisesMeasure m κ eps =
      ENNReal.ofReal (1 - eps) • vonMisesMeasure m κ +
        ENNReal.ofReal eps • AddCircle.haarAddCircle := by
  have h1 : 0 ≤ 1 - eps := sub_nonneg.mpr heps.2
  have hdens :
      (fun θ : AddCircle (2 * π) ↦ ENNReal.ofReal (contaminatedVonMisesPDFReal m κ eps θ)) =
        (fun θ ↦ ENNReal.ofReal (1 - eps) * vonMisesPDF m κ θ) + fun _ ↦ ENNReal.ofReal eps := by
    funext θ
    simp only [contaminatedVonMisesPDFReal_apply, Pi.add_apply, vonMisesPDF_def]
    rw [ENNReal.ofReal_add (mul_nonneg h1 (vonMisesPDFReal_pos m κ θ).le) heps.1,
      ENNReal.ofReal_mul h1]
  have hsmul : (fun θ : AddCircle (2 * π) ↦ ENNReal.ofReal (1 - eps) * vonMisesPDF m κ θ) =
      ENNReal.ofReal (1 - eps) • vonMisesPDF m κ := rfl
  rw [contaminatedVonMisesMeasure_def, hdens,
    withDensity_add_left ((measurable_vonMisesPDF m κ).const_mul _), hsmul,
    withDensity_smul _ (measurable_vonMisesPDF m κ),
    withDensity_const, ← vonMisesMeasure_of_nonneg hκ]

/-- At `ε = 0`, `contaminatedVonMisesMeasure m κ 0` reduces to the uncontaminated von Mises
measure `vonMisesMeasure m κ` for `0 ≤ κ`. -/
@[simp]
theorem contaminatedVonMisesMeasure_zero (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) :
    contaminatedVonMisesMeasure m κ 0 = vonMisesMeasure m κ := by
  rw [contaminatedVonMisesMeasure_eq_add m hκ ⟨le_rfl, zero_le_one⟩]
  simp

/-- At `ε = 1`, `contaminatedVonMisesMeasure m κ 1` reduces to the uniform Haar measure
`AddCircle.haarAddCircle` for `0 ≤ κ`. -/
@[simp]
theorem contaminatedVonMisesMeasure_one (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) :
    contaminatedVonMisesMeasure m κ 1 = AddCircle.haarAddCircle := by
  rw [contaminatedVonMisesMeasure_eq_add m hκ ⟨zero_le_one, le_rfl⟩]
  simp

/-- Rotational equivariance of the contaminated von Mises measure. -/
theorem map_add_right_contaminatedVonMisesMeasure
    (m : AddCircle (2 * π)) (κ eps : ℝ) (a : AddCircle (2 * π)) :
    (contaminatedVonMisesMeasure m κ eps).map (· + a) =
      contaminatedVonMisesMeasure (m + a) κ eps := by
  rw [contaminatedVonMisesMeasure_def, contaminatedVonMisesMeasure_def,
    Measure.map_add_right_withDensity]
  congr 1; funext θ
  simp only [contaminatedVonMisesPDFReal_apply, vonMisesPDFReal_def, sub_sub, add_comm a m]

/-! ### Quantitative `L^p` Wasserstein contamination bound -/

private def contaminationCoupling (m : AddCircle (2 * π)) (κ eps : ℝ) :
    Measure (AddCircle (2 * π) × AddCircle (2 * π)) :=
  ENNReal.ofReal (1 - eps) • (vonMisesMeasure m κ).map (fun x ↦ (x, x)) +
    ENNReal.ofReal eps • (AddCircle.haarAddCircle.prod (vonMisesMeasure m κ))

private lemma isCoupling_contaminationCoupling
    (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) {eps : ℝ} (heps : eps ∈ Icc 0 1) :
    TauCeti.IsCoupling (contaminationCoupling m κ eps)
      (contaminatedVonMisesMeasure m κ eps) (vonMisesMeasure m κ) := by
  have : IsProbabilityMeasure (vonMisesMeasure m κ) := isProbabilityMeasure_vonMisesMeasure m hκ
  have hdiag : TauCeti.IsCoupling ((vonMisesMeasure m κ).map fun x ↦ (x, x))
      (vonMisesMeasure m κ) (vonMisesMeasure m κ) :=
    TauCeti.isCoupling_map_prodMk_of_measurePreserving
      (MeasurePreserving.id _) (MeasurePreserving.id _)
  have hprod : TauCeti.IsCoupling
      ((AddCircle.haarAddCircle (T := 2 * π)).prod (vonMisesMeasure m κ))
      AddCircle.haarAddCircle (vonMisesMeasure m κ) :=
    TauCeti.isCoupling_prod (AddCircle.haarAddCircle (T := 2 * π)) (vonMisesMeasure m κ)
  have hcoup := (hdiag.smul (ENNReal.ofReal (1 - eps))).add (hprod.smul (ENNReal.ofReal eps))
  have hsum : ENNReal.ofReal (1 - eps) + ENNReal.ofReal eps = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr heps.2) heps.1, sub_add_cancel, ENNReal.ofReal_one]
  rwa [← contaminatedVonMisesMeasure_eq_add m hκ heps, ← add_smul, hsum, one_smul] at hcoup

private lemma lintegral_edist_rpow_contaminationCoupling_le
    (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) (eps : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ z : AddCircle (2 * π) × AddCircle (2 * π), edist z.1 z.2 ^ p
        ∂contaminationCoupling m κ eps ≤
      ENNReal.ofReal eps * ENNReal.ofReal π ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : IsProbabilityMeasure (vonMisesMeasure m κ) := isProbabilityMeasure_vonMisesMeasure m hκ
  have hmeas_edist : Measurable fun z : AddCircle (2 * π) × AddCircle (2 * π) ↦
      edist z.1 z.2 ^ p :=
    (continuous_edist.measurable).pow_const p
  have hdiag_int :
      ∫⁻ z : AddCircle (2 * π) × AddCircle (2 * π), edist z.1 z.2 ^ p
        ∂((vonMisesMeasure m κ).map fun x ↦ (x, x)) = 0 := by
    have hdiag_meas : Measurable (fun x : AddCircle (2 * π) ↦ (x, x)) :=
      measurable_id.prodMk measurable_id
    rw [lintegral_map hmeas_edist hdiag_meas]
    simp [ENNReal.zero_rpow_of_pos hp0]
  have hprod_int :
      ∫⁻ z : AddCircle (2 * π) × AddCircle (2 * π), edist z.1 z.2 ^ p
        ∂(AddCircle.haarAddCircle.prod (vonMisesMeasure m κ)) ≤ ENNReal.ofReal π ^ p := by
    calc
      ∫⁻ z : AddCircle (2 * π) × AddCircle (2 * π), edist z.1 z.2 ^ p
          ∂(AddCircle.haarAddCircle.prod (vonMisesMeasure m κ))
        ≤ ∫⁻ _ : AddCircle (2 * π) × AddCircle (2 * π), ENNReal.ofReal π ^ p
            ∂(AddCircle.haarAddCircle.prod (vonMisesMeasure m κ)) := by
          refine lintegral_mono fun z ↦ ENNReal.rpow_le_rpow ?_ hp0.le
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (dist_addCircle_le_pi z.1 z.2)
      _ = ENNReal.ofReal π ^ p := by
          rw [lintegral_const, measure_univ, mul_one]
  rw [contaminationCoupling, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    hdiag_int, smul_eq_mul, mul_zero, zero_add, smul_eq_mul]
  gcongr

/-- Quantitative `L^p` Wasserstein robustness bound (`1 ≤ p`) for the uniform-contaminated von Mises
distribution (`West_circle_arxiv_v2.tex`, Section 3.4): coupling the `(1 - ε)` von Mises component
identically and the `ε` uniform noise component independently yields
`W_p((1 - ε) vM(m, κ) + ε Unif(S¹), vM(m, κ)) ≤ π ε^{1/p}`. -/
theorem wassersteinEDist_contaminatedVonMisesMeasure_le
    (m : AddCircle (2 * π)) {κ eps p : ℝ} (hκ : 0 ≤ κ) (heps : eps ∈ Icc 0 1) (hp : 1 ≤ p) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (contaminatedVonMisesMeasure m κ eps) (vonMisesMeasure m κ) ≤
      ENNReal.ofReal (π * eps ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hofReal_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hinv_nonneg : 0 ≤ 1 / p := one_div_nonneg.mpr hp0.le
  calc
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (contaminatedVonMisesMeasure m κ eps) (vonMisesMeasure m κ)
      ≤ eLpNorm (fun z : AddCircle (2 * π) × AddCircle (2 * π) ↦ edist z.1 z.2)
          (ENNReal.ofReal p) (contaminationCoupling m κ eps) :=
        TauCeti.wassersteinEDist_le (isCoupling_contaminationCoupling m hκ heps) _
    _ = (∫⁻ z : AddCircle (2 * π) × AddCircle (2 * π), edist z.1 z.2 ^ p
          ∂contaminationCoupling m κ eps) ^ (1 / p) := by
        rw [TauCeti.eLpNorm_eq_lintegral_rpow hofReal_ne_zero ENNReal.ofReal_ne_top
          continuous_edist.measurable.aemeasurable, ENNReal.toReal_ofReal hp0.le]
    _ ≤ (ENNReal.ofReal eps * ENNReal.ofReal π ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow
          (lintegral_edist_rpow_contaminationCoupling_le m hκ eps hp) hinv_nonneg
    _ = ENNReal.ofReal eps ^ (1 / p) * (ENNReal.ofReal π ^ p) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ hinv_nonneg
    _ = ENNReal.ofReal eps ^ (1 / p) * ENNReal.ofReal π := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ = ENNReal.ofReal (π * eps ^ (1 / p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg heps.1 hinv_nonneg,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg heps.1 _), mul_comm]

/-- Quantitative `L^1` Wasserstein robustness bound for the uniform-contaminated von Mises
distribution (`West_circle_arxiv_v2.tex`, Section 3.4):
`W_1((1 - ε) vM(m, κ) + ε Unif(S¹), vM(m, κ)) ≤ π ε`. -/
theorem wassersteinEDist_one_contaminatedVonMisesMeasure_le
    (m : AddCircle (2 * π)) {κ eps : ℝ} (hκ : 0 ≤ κ) (heps : eps ∈ Icc 0 1) :
    TauCeti.wassersteinEDist 1
        (contaminatedVonMisesMeasure m κ eps) (vonMisesMeasure m κ) ≤
      ENNReal.ofReal (π * eps) := by
  have h := wassersteinEDist_contaminatedVonMisesMeasure_le m hκ heps le_rfl
  simpa only [ENNReal.ofReal_one, div_one, Real.rpow_one] using h

end Papers.arxiv_2510_18367
