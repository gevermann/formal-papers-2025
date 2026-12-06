module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Hosseini, Borzou Rostami, Mojtaba
   Araghi, "Service Time Window Design in Last-Mile Delivery", arXiv:2508.01032,
   https://arxiv.org/abs/2508.01032. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01032.Network
public import TauCeti.Probability.Quantile
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv

/-!
# Service Time Window Design Under a Fully Known Distribution

Formalizes Section 3.1 (`FullyKnown.tex`) and Appendix A (`AppendixB.tex`) of
"Service Time Window Design in Last-Mile Delivery" (`arXiv:2508.01032`):
expected earliness/tardiness/window cost (`stochEarliness`, `stochTardiness`, `stochWindowCost`),
Appendix A Lemma 1 (`convexOn_stochTardiness`, `convexOn_stochEarliness`, `hasDerivAt_*`,
`contDiff_*`), Proposition 1 and its diagonal Hessian (`convexOn_stochWindowCost`,
`contDiff_stochWindowCost`, `stochWindowHessian`, `posSemidef_stochWindowHessian`), Proposition 2
and quantile optimality (`stochOptLower`, `stochOptUpper`, `isMin_stochWindowCost_of_cdf_eq`,
`stochOptLower_isGreatest_confidence`, `stochOptUpper_isLeast_confidence`), specializations to
`arrivalTime y`, and a non-vacuity witness on `TauCeti.Probability.uniformMeasure 1 2`.

All results are proved under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_01032

/-! ### Section 1: Expected Earliness, Tardiness, and Window Cost -/

section ExpectedMetrics

/-- Expected earliness `H_ℓ(τ, ℓ) = E_P[(ℓ - τ)⁺]` at lower window bound `ℓ`. -/
@[expose] noncomputable def stochEarliness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → ℝ) (l : ℝ) : ℝ :=
  ∫ ω, earliness (τ ω) l ∂P

/-- Definitional unfolding of `stochEarliness`. -/
lemma stochEarliness_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ) (l : ℝ) :
    stochEarliness P τ l = ∫ ω, earliness (τ ω) l ∂P := rfl

/-- Nonnegativity of `stochEarliness`. -/
@[simp] theorem stochEarliness_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (l : ℝ) : 0 ≤ stochEarliness P τ l :=
  integral_nonneg fun ω ↦ earliness_nonneg (τ ω) l

/-- Expected tardiness `H_u(τ, u) = E_P[(τ - u)⁺]` at upper window bound `u`. -/
@[expose] noncomputable def stochTardiness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → ℝ) (u : ℝ) : ℝ :=
  ∫ ω, tardiness (τ ω) u ∂P

/-- Definitional unfolding of `stochTardiness`. -/
lemma stochTardiness_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ) (u : ℝ) :
    stochTardiness P τ u = ∫ ω, tardiness (τ ω) u ∂P := rfl

/-- Nonnegativity of `stochTardiness`. -/
@[simp] theorem stochTardiness_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (u : ℝ) : 0 ≤ stochTardiness P τ u :=
  integral_nonneg fun ω ↦ tardiness_nonneg (τ ω) u

/-- Expected service time window cost `H(P, τ, w, ℓ, u)` under a known distribution `P`. -/
@[expose] noncomputable def stochWindowCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → ℝ) (w : TimeWindowWeights) (l u : ℝ) : ℝ :=
  windowCost w.aW w.aL w.aU (stochEarliness P τ) (stochTardiness P τ) l u

/-- Definitional unfolding of `stochWindowCost`. -/
lemma stochWindowCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (w : TimeWindowWeights) (l u : ℝ) : stochWindowCost P τ w l u =
      windowCost w.aW w.aL w.aU (stochEarliness P τ) (stochTardiness P τ) l u := rfl

/-- Evaluation of `stochWindowCost`. -/
@[simp] theorem stochWindowCost_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (w : TimeWindowWeights) (l u : ℝ) : stochWindowCost P τ w l u =
      w.aW * (u - l) + w.aL * stochEarliness P τ l + w.aU * stochTardiness P τ u := rfl

private lemma continuous_earliness_left (l : ℝ) : Continuous (fun x : ℝ ↦ earliness x l) := by
  simp_rw [earliness_def]; exact (continuous_const.sub continuous_id).max continuous_const

private lemma continuous_tardiness_left (u : ℝ) : Continuous (fun x : ℝ ↦ tardiness x u) := by
  simp_rw [tardiness_def]; exact (continuous_id.sub continuous_const).max continuous_const

/-- Earliness `(ℓ - τ)⁺` is integrable whenever `τ` is integrable under `P`. -/
theorem integrable_earliness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) (l : ℝ) :
    Integrable (fun ω ↦ earliness (τ ω) l) P := by
  have hmeas := (continuous_earliness_left l).comp_aestronglyMeasurable hτ.aestronglyMeasurable
  refine ((integrable_const |l|).add hτ.norm).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (earliness_nonneg _ _), earliness_def]
  change max (l - τ ω) 0 ≤ |l| + ‖τ ω‖
  rw [Real.norm_eq_abs, sub_eq_add_neg]
  exact max_le (add_le_add (le_abs_self l) (neg_le_abs (τ ω))) (by positivity)

/-- Tardiness `(τ - u)⁺` is integrable whenever `τ` is integrable under `P`. -/
theorem integrable_tardiness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) (u : ℝ) :
    Integrable (fun ω ↦ tardiness (τ ω) u) P := by
  have hmeas := (continuous_tardiness_left u).comp_aestronglyMeasurable hτ.aestronglyMeasurable
  refine (hτ.norm.add (integrable_const |u|)).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (tardiness_nonneg _ _), tardiness_def]
  change max (τ ω - u) 0 ≤ ‖τ ω‖ + |u|
  rw [Real.norm_eq_abs, sub_eq_add_neg]
  exact max_le (add_le_add (le_abs_self (τ ω)) (neg_le_abs u)) (by positivity)

/-- Expected earliness expressed as an integral against `P.map τ`. -/
theorem stochEarliness_eq_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {τ : Ω → ℝ}
    (hτ : AEMeasurable τ P) (l : ℝ) : stochEarliness P τ l = ∫ x, earliness x l ∂(P.map τ) := by
  rw [stochEarliness_def, integral_map hτ (continuous_earliness_left l).aestronglyMeasurable]

/-- Expected tardiness expressed as an integral against `P.map τ`. -/
theorem stochTardiness_eq_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {τ : Ω → ℝ}
    (hτ : AEMeasurable τ P) (u : ℝ) : stochTardiness P τ u = ∫ x, tardiness x u ∂(P.map τ) := by
  rw [stochTardiness_def, integral_map hτ (continuous_tardiness_left u).aestronglyMeasurable]

end ExpectedMetrics

/-! ### Section 2: Appendix A Lemma 1 -/

section Lemma1

/-- Expected tardiness `u ↦ E_P[(τ - u)⁺]` is convex on `ℝ`. -/
theorem convexOn_stochTardiness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) :
    ConvexOn ℝ Set.univ (stochTardiness P τ) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [stochTardiness_def, smul_eq_mul]
  have h₁ := (integrable_tardiness hτ u₁).const_mul a
  have h₂ := (integrable_tardiness hτ u₂).const_mul b
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂]
  refine integral_mono (integrable_tardiness hτ _) (h₁.add h₂) fun ω ↦ ?_
  simp only [tardiness_def]
  refine max_le ?_ (by positivity)
  have hlin : τ ω - (a * u₁ + b * u₂) = a * (τ ω - u₁) + b * (τ ω - u₂) := by
    calc τ ω - (a * u₁ + b * u₂) = (a + b) * τ ω - (a * u₁ + b * u₂) := by rw [hab, one_mul]
      _ = a * (τ ω - u₁) + b * (τ ω - u₂) := by ring
  exact hlin.symm ▸ add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

/-- Expected earliness `ℓ ↦ E_P[(ℓ - τ)⁺]` is convex on `ℝ`. -/
theorem convexOn_stochEarliness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) :
    ConvexOn ℝ Set.univ (stochEarliness P τ) := by
  refine ⟨convex_univ, fun l₁ _ l₂ _ a b ha hb hab ↦ ?_⟩
  simp only [stochEarliness_def, smul_eq_mul]
  have h₁ := (integrable_earliness hτ l₁).const_mul a
  have h₂ := (integrable_earliness hτ l₂).const_mul b
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂]
  refine integral_mono (integrable_earliness hτ _) (h₁.add h₂) fun ω ↦ ?_
  simp only [earliness_def]
  refine max_le ?_ (by positivity)
  have hlin : a * l₁ + b * l₂ - τ ω = a * (l₁ - τ ω) + b * (l₂ - τ ω) := by
    calc a * l₁ + b * l₂ - τ ω = a * l₁ + b * l₂ - (a + b) * τ ω := by rw [hab, one_mul]
      _ = a * (l₁ - τ ω) + b * (l₂ - τ ω) := by ring
  exact hlin.symm ▸ add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

private lemma probMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → ℝ} (hτ : AEMeasurable τ P) : IsProbabilityMeasure (P.map τ) :=
  (Measure.isProbabilityMeasure_map_iff hτ).mpr inferInstance

private lemma integrable_tardiness_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) (u : ℝ) :
    Integrable (fun x ↦ tardiness x u) (P.map τ) :=
  (integrable_map_measure (continuous_tardiness_left u).aestronglyMeasurable
    hτ.aemeasurable).mpr (integrable_tardiness hτ u)

private lemma integrable_earliness_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) (l : ℝ) :
    Integrable (fun x ↦ earliness x l) (P.map τ) :=
  (integrable_map_measure (continuous_earliness_left l).aestronglyMeasurable
    hτ.aemeasurable).mpr (integrable_earliness hτ l)

private lemma mul_measureReal_le_integral_sub {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁ ν) (hg₂ : Integrable g₂ ν) {s : Set ℝ}
    (hs : MeasurableSet s) (c : ℝ) (hpt : ∀ x, c * s.indicator 1 x ≤ g₂ x - g₁ x) :
    c * ν.real s ≤ (∫ x, g₂ x ∂ν) - ∫ x, g₁ x ∂ν := by
  rw [← integral_sub hg₂ hg₁, ← integral_indicator_one hs, ← integral_const_mul]
  exact integral_mono (((integrable_const 1).indicator hs).const_mul c) (hg₂.sub hg₁) hpt

private lemma integral_sub_le_mul_measureReal {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁ ν) (hg₂ : Integrable g₂ ν) {s : Set ℝ}
    (hs : MeasurableSet s) (c : ℝ) (hpt : ∀ x, g₂ x - g₁ x ≤ c * s.indicator 1 x) :
    (∫ x, g₂ x ∂ν) - ∫ x, g₁ x ∂ν ≤ c * ν.real s := by
  rw [← integral_sub hg₂ hg₁, ← integral_indicator_one hs, ← integral_const_mul]
  exact integral_mono (hg₂.sub hg₁) (((integrable_const 1).indicator hs).const_mul c) hpt

private lemma measureReal_setOf_le_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) (x : ℝ) :
    P.real {ω | τ ω ≤ x} = cdf (P.map τ) x := (Measure.cdf_map P τ hτ x).symm

private lemma measureReal_setOf_lt_eq_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} (hτ : AEMeasurable τ P) (u : ℝ) : P.real {ω | u < τ ω} = (P.map τ).real (Ioi u) :=
  (map_measureReal_apply_of_aemeasurable hτ measurableSet_Ioi).symm

private lemma measureReal_setOf_le_eq_Ici {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} (hτ : AEMeasurable τ P) (u : ℝ) : P.real {ω | u ≤ τ ω} = (P.map τ).real (Ici u) :=
  (map_measureReal_apply_of_aemeasurable hτ measurableSet_Ici).symm

private lemma measureReal_setOf_mem_Icc_eq_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} (hτ : AEMeasurable τ P) (l u : ℝ) :
    P.real {ω | l ≤ τ ω ∧ τ ω ≤ u} = (P.map τ).real (Icc l u) :=
  (map_measureReal_apply_of_aemeasurable hτ measurableSet_Icc).symm

/-- Lower difference-quotient bound for expected tardiness when `u₁ < u₂`. -/
theorem stochTardiness_slope_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) {u₁ u₂ : ℝ} (hu : u₁ < u₂) :
    -P.real {ω | u₁ < τ ω} ≤ (stochTardiness P τ u₂ - stochTardiness P τ u₁) / (u₂ - u₁) := by
  have := probMap hτ.aemeasurable
  have hmono := mul_measureReal_le_integral_sub (integrable_tardiness_map hτ u₁)
    (integrable_tardiness_map hτ u₂) measurableSet_Ioi (-(u₂ - u₁)) fun x ↦ by
      rw [tardiness_def, tardiness_def, indicator_apply, Pi.one_apply]
      split_ifs with hx
      · rw [mul_one]
        rcases le_or_gt u₂ x with hx₂ | hx₂
        · rw [max_eq_left (sub_nonneg.mpr hx₂), max_eq_left (sub_nonneg.mpr (hu.le.trans hx₂))]
          linarith
        · rw [max_eq_right (sub_nonpos.mpr hx₂.le), max_eq_left (sub_nonneg.mpr hx.le)]; linarith
      · rw [mul_zero, max_eq_right (sub_nonpos.mpr ((not_lt.mp hx).trans hu.le)),
          max_eq_right (sub_nonpos.mpr (not_lt.mp hx)), sub_self]
  rw [← stochTardiness_eq_map hτ.aemeasurable u₂, ← stochTardiness_eq_map hτ.aemeasurable u₁,
    ← measureReal_setOf_lt_eq_Ioi hτ.aemeasurable u₁] at hmono
  rw [le_div_iff₀ (sub_pos.mpr hu)]; linarith

/-- Upper difference-quotient bound for expected tardiness when `u₁ < u₂`. -/
theorem stochTardiness_slope_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) {u₁ u₂ : ℝ} (hu : u₁ < u₂) :
    (stochTardiness P τ u₂ - stochTardiness P τ u₁) / (u₂ - u₁) ≤ -P.real {ω | u₂ ≤ τ ω} := by
  have := probMap hτ.aemeasurable
  have hmono := integral_sub_le_mul_measureReal (integrable_tardiness_map hτ u₁)
    (integrable_tardiness_map hτ u₂) measurableSet_Ici (-(u₂ - u₁)) fun x ↦ by
      rw [tardiness_def, tardiness_def, indicator_apply, Pi.one_apply]
      split_ifs with hx
      · rw [mul_one, max_eq_left (sub_nonneg.mpr hx),
          max_eq_left (sub_nonneg.mpr (hu.le.trans hx))]; linarith
      · rw [mul_zero, max_eq_right (sub_nonpos.mpr (not_le.mp hx).le), zero_sub]
        exact neg_nonpos.mpr (le_max_right _ _)
  rw [← stochTardiness_eq_map hτ.aemeasurable u₂, ← stochTardiness_eq_map hτ.aemeasurable u₁,
    ← measureReal_setOf_le_eq_Ici hτ.aemeasurable u₂] at hmono
  rw [div_le_iff₀ (sub_pos.mpr hu)]; linarith

/-- Lower difference-quotient bound for expected earliness (closed sublevel) when `l₁ < l₂`. -/
theorem stochEarliness_slope_lower_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) {l₁ l₂ : ℝ} (hl : l₁ < l₂) :
    P.real {ω | τ ω ≤ l₁} ≤ (stochEarliness P τ l₂ - stochEarliness P τ l₁) / (l₂ - l₁) := by
  have := probMap hτ.aemeasurable
  have hmono := mul_measureReal_le_integral_sub (integrable_earliness_map hτ l₁)
    (integrable_earliness_map hτ l₂) measurableSet_Iic (l₂ - l₁) fun x ↦ by
      rw [earliness_def, earliness_def, indicator_apply, Pi.one_apply]
      split_ifs with hx
      · rw [mul_one, max_eq_left (sub_nonneg.mpr (hx.trans hl.le)),
          max_eq_left (sub_nonneg.mpr hx)]; linarith
      · rw [mul_zero, max_eq_right (sub_nonpos.mpr (not_le.mp hx).le), sub_zero]
        exact le_max_right _ _
  rw [← stochEarliness_eq_map hτ.aemeasurable l₂, ← stochEarliness_eq_map hτ.aemeasurable l₁,
    ← cdf_eq_real, ← measureReal_setOf_le_eq_cdf hτ.aemeasurable l₁] at hmono
  rw [le_div_iff₀ (sub_pos.mpr hl)]; linarith

/-- Lower difference-quotient bound for expected earliness when `l₁ < l₂`. -/
theorem stochEarliness_slope_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) {l₁ l₂ : ℝ} (hl : l₁ < l₂) :
    P.real {ω | τ ω < l₁} ≤ (stochEarliness P τ l₂ - stochEarliness P τ l₁) / (l₂ - l₁) := by
  have hsub : ({ω | τ ω < l₁} : Set Ω) ⊆ {ω | τ ω ≤ l₁} := fun _ (h : _ < _) ↦ le_of_lt h
  exact (measureReal_mono hsub).trans (stochEarliness_slope_lower_le hτ hl)

/-- Upper difference-quotient bound for expected earliness when `l₁ < l₂`. -/
theorem stochEarliness_slope_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) {l₁ l₂ : ℝ} (hl : l₁ < l₂) :
    (stochEarliness P τ l₂ - stochEarliness P τ l₁) / (l₂ - l₁) ≤ P.real {ω | τ ω ≤ l₂} := by
  have := probMap hτ.aemeasurable
  have hmono := integral_sub_le_mul_measureReal (integrable_earliness_map hτ l₁)
    (integrable_earliness_map hτ l₂) measurableSet_Iic (l₂ - l₁) fun x ↦ by
      rw [earliness_def, earliness_def, indicator_apply, Pi.one_apply]
      split_ifs with hx
      · rw [mul_one]
        rcases le_or_gt x l₁ with hx₁ | hx₁
        · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_left (sub_nonneg.mpr hx₁)]; linarith
        · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx₁.le)]; linarith
      · rw [mul_zero, max_eq_right (sub_nonpos.mpr (not_le.mp hx).le),
          max_eq_right (sub_nonpos.mpr (hl.le.trans (not_le.mp hx).le)), sub_self]
  rw [← stochEarliness_eq_map hτ.aemeasurable l₂, ← stochEarliness_eq_map hτ.aemeasurable l₁,
    ← cdf_eq_real, ← measureReal_setOf_le_eq_cdf hτ.aemeasurable l₂] at hmono
  rw [div_le_iff₀ (sub_pos.mpr hl)]; linarith

private lemma neg_measureReal_Ioi_eq_cdf_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) (u : ℝ) :
    -P.real {ω | u < τ ω} = cdf (P.map τ) u - 1 := by
  have := probMap hτ
  rw [measureReal_setOf_lt_eq_Ioi hτ u, Measure.measureReal_Ioi_eq_one_sub_cdf]; ring

private lemma neg_measureReal_Ici_eq_leftLim_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) (u : ℝ) :
    -P.real {ω | u ≤ τ ω} = leftLim (cdf (P.map τ)) u - 1 := by
  have := probMap hτ
  rw [measureReal_setOf_le_eq_Ici hτ u, ← compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio, ← Measure.leftLim_cdf]; ring

/-- Derivative of expected tardiness at `u` when `(P.map τ) {u} = 0` (Appendix A Lemma 1). -/
theorem hasDerivAt_stochTardiness_of_singleton_null {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P)
    {u : ℝ} (hu : (P.map τ) {u} = 0) :
    HasDerivAt (stochTardiness P τ) (cdf (P.map τ) u - 1) u := by
  have := probMap hτ.aemeasurable
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  have hleft : leftLim (cdf (P.map τ)) u = cdf (P.map τ) u := by
    rw [Measure.leftLim_cdf, measureReal_congr (Iio_ae_eq_Iic' hu), cdf_eq_real]
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun v ↦ cdf (P.map τ) v - 1)
      (h := fun _ ↦ cdf (P.map τ) u - 1) ?_ tendsto_const_nhds ?_ ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ cdf (P.map τ) u - 1)
      (h := fun v ↦ cdf (P.map τ) v - 1) tendsto_const_nhds ?_ ?_ ?_⟩
  · rw [← hleft]; exact ((cdf (P.map τ)).mono.tendsto_leftLim u).sub_const 1
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rw [slope_comm, slope_def_field, ← neg_measureReal_Ioi_eq_cdf_sub hτ.aemeasurable v]
    exact stochTardiness_slope_lower hτ hv
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rw [slope_comm, slope_def_field, ← hleft,
      ← neg_measureReal_Ici_eq_leftLim_sub hτ.aemeasurable u]
    exact stochTardiness_slope_upper hτ hv
  · exact (((cdf (P.map τ)).right_continuous u).mono_left
      (nhdsWithin_mono u Ioi_subset_Ici_self)).sub_const 1
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rw [slope_def_field, ← neg_measureReal_Ioi_eq_cdf_sub hτ.aemeasurable u]
    exact stochTardiness_slope_lower hτ hv
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rw [slope_def_field]
    refine (stochTardiness_slope_upper hτ hv).trans ?_
    rw [neg_measureReal_Ici_eq_leftLim_sub hτ.aemeasurable v]
    exact sub_le_sub_right ((cdf (P.map τ)).mono.leftLim_le le_rfl) 1

/-- Derivative of expected tardiness when `P.map τ` is atomless (Appendix A Lemma 1). -/
theorem hasDerivAt_stochTardiness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)]
    (u : ℝ) : HasDerivAt (stochTardiness P τ) (cdf (P.map τ) u - 1) u :=
  hasDerivAt_stochTardiness_of_singleton_null hτ (measure_singleton u)

/-- Derivative of expected earliness at `ℓ` when `(P.map τ) {ℓ} = 0` (Appendix A Lemma 1). -/
theorem hasDerivAt_stochEarliness_of_singleton_null {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P)
    {l : ℝ} (hl : (P.map τ) {l} = 0) :
    HasDerivAt (stochEarliness P τ) (cdf (P.map τ) l) l := by
  have := probMap hτ.aemeasurable
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  have hleft : leftLim (cdf (P.map τ)) l = cdf (P.map τ) l := by
    rw [Measure.leftLim_cdf, measureReal_congr (Iio_ae_eq_Iic' hl), cdf_eq_real]
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun v ↦ (cdf (P.map τ) v : ℝ))
      (h := fun _ ↦ (cdf (P.map τ) l : ℝ)) ?_ tendsto_const_nhds ?_ ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (cdf (P.map τ) l : ℝ))
      (h := fun v ↦ (cdf (P.map τ) v : ℝ)) tendsto_const_nhds ?_ ?_ ?_⟩
  · rw [← hleft]; exact (cdf (P.map τ)).mono.tendsto_leftLim l
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rw [slope_comm, slope_def_field, ← measureReal_setOf_le_eq_cdf hτ.aemeasurable v]
    exact stochEarliness_slope_lower_le hτ hv
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rw [slope_comm, slope_def_field, ← measureReal_setOf_le_eq_cdf hτ.aemeasurable l]
    exact stochEarliness_slope_upper hτ hv
  · exact ((cdf (P.map τ)).right_continuous l).mono_left (nhdsWithin_mono l Ioi_subset_Ici_self)
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rw [slope_def_field, ← measureReal_setOf_le_eq_cdf hτ.aemeasurable l]
    exact stochEarliness_slope_lower_le hτ hv
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rw [slope_def_field, ← measureReal_setOf_le_eq_cdf hτ.aemeasurable v]
    exact stochEarliness_slope_upper hτ hv

/-- Derivative of expected earliness when `P.map τ` is atomless (Appendix A Lemma 1). -/
theorem hasDerivAt_stochEarliness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)]
    (l : ℝ) : HasDerivAt (stochEarliness P τ) (cdf (P.map τ) l) l :=
  hasDerivAt_stochEarliness_of_singleton_null hτ (measure_singleton l)

/-- `C¹` regularity of expected tardiness when `P.map τ` is atomless (Appendix A Lemma 1). -/
theorem contDiff_stochTardiness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)] :
    ContDiff ℝ 1 (stochTardiness P τ) := by
  have := probMap hτ.aemeasurable
  rw [contDiff_one_iff_deriv, show deriv (stochTardiness P τ) = fun u ↦ cdf (P.map τ) u - 1 from
    funext fun u ↦ (hasDerivAt_stochTardiness hτ u).deriv]
  exact ⟨fun u ↦ (hasDerivAt_stochTardiness hτ u).differentiableAt,
    (Measure.continuous_cdf_of_noAtoms (P.map τ)).sub continuous_const⟩

/-- `C¹` regularity of expected earliness when `P.map τ` is atomless (Appendix A Lemma 1). -/
theorem contDiff_stochEarliness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)] :
    ContDiff ℝ 1 (stochEarliness P τ) := by
  have := probMap hτ.aemeasurable
  rw [contDiff_one_iff_deriv, show deriv (stochEarliness P τ) = cdf (P.map τ) from
    funext fun l ↦ (hasDerivAt_stochEarliness hτ l).deriv]
  exact ⟨fun l ↦ (hasDerivAt_stochEarliness hτ l).differentiableAt,
    Measure.continuous_cdf_of_noAtoms (P.map τ)⟩

end Lemma1

/-! ### Section 3: Proposition 1 and Hessian Positive Semidefiniteness -/

section Proposition1

/-- Joint convexity of `(ℓ, u) ↦ stochWindowCost P τ w ℓ u` on `ℝ × ℝ` (Proposition 1). -/
theorem convexOn_stochWindowCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) (w : TimeWindowWeights) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ stochWindowCost P τ w p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hE := (convexOn_stochEarliness hτ).2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  have hT := (convexOn_stochTardiness hτ).2 (mem_univ p.2) (mem_univ q.2) ha hb hab
  simp only [stochWindowCost_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hE hT ⊢
  nlinarith [w.aL_nonneg, w.aU_nonneg]

/-- `C¹` regularity of `(ℓ, u) ↦ stochWindowCost P τ w ℓ u` when atomless (Proposition 1). -/
theorem contDiff_stochWindowCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)]
    (w : TimeWindowWeights) : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ stochWindowCost P τ w p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ stochWindowCost P τ w p.1 p.2) = fun p : ℝ × ℝ ↦
      w.aW * (p.2 - p.1) + w.aL * stochEarliness P τ p.1 + w.aU * stochTardiness P τ p.2 from
    funext fun p ↦ stochWindowCost_apply P τ w p.1 p.2]
  exact ((contDiff_const.mul (contDiff_snd.sub contDiff_fst)).add
    (contDiff_const.mul ((contDiff_stochEarliness hτ).comp contDiff_fst))).add
    (contDiff_const.mul ((contDiff_stochTardiness hτ).comp contDiff_snd))

/-- Partial derivative of `stochWindowCost` with respect to `ℓ` (Proposition 1). -/
theorem hasDerivAt_stochWindowCost_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)]
    (w : TimeWindowWeights) (l u : ℝ) :
    HasDerivAt (fun x ↦ stochWindowCost P τ w x u) (-w.aW + w.aL * cdf (P.map τ) l) l := by
  rw [show (fun x ↦ stochWindowCost P τ w x u) = fun x ↦
      w.aW * (u - x) + w.aL * stochEarliness P τ x + w.aU * stochTardiness P τ u from
    funext fun x ↦ stochWindowCost_apply P τ w x u]
  have h1 : HasDerivAt (fun x ↦ w.aW * (u - x)) (-w.aW) l := by
    simpa using ((hasDerivAt_const l u).sub (hasDerivAt_id l)).const_mul w.aW
  exact (h1.fun_add ((hasDerivAt_stochEarliness hτ l).const_mul w.aL)).add_const _

/-- Partial derivative of `stochWindowCost` with respect to `u` (Proposition 1). -/
theorem hasDerivAt_stochWindowCost_right {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)]
    (w : TimeWindowWeights) (l u : ℝ) :
    HasDerivAt (fun y ↦ stochWindowCost P τ w l y) (w.aW + w.aU * (cdf (P.map τ) u - 1)) u := by
  rw [show (fun y ↦ stochWindowCost P τ w l y) = fun y ↦
      w.aW * (y - l) + w.aL * stochEarliness P τ l + w.aU * stochTardiness P τ y from
    funext fun y ↦ stochWindowCost_apply P τ w l y]
  have h1 : HasDerivAt (fun y ↦ w.aW * (y - l)) w.aW u := by
    simpa using ((hasDerivAt_id u).sub (hasDerivAt_const u l)).const_mul w.aW
  exact (h1.add_const _).fun_add ((hasDerivAt_stochTardiness hτ u).const_mul w.aU)

/-- Diagonal Hessian matrix `diag(a_ℓ * f_ℓ, a_u * f_u)` of `stochWindowCost` (Appendix A). -/
@[expose] def stochWindowHessian (w : TimeWindowWeights) (fL fU : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then w.aL * fL else w.aU * fU) else 0

/-- Definitional unfolding of `stochWindowHessian`. -/
lemma stochWindowHessian_def (w : TimeWindowWeights) (fL fU : ℝ) : stochWindowHessian w fL fU =
    Matrix.of fun i j ↦ if i = j then (if i = 0 then w.aL * fL else w.aU * fU) else 0 := rfl

/-- Entrywise evaluation of `stochWindowHessian`. -/
@[simp] theorem stochWindowHessian_apply (w : TimeWindowWeights) (fL fU : ℝ) (i j : Fin 2) :
    stochWindowHessian w fL fU i j =
      if i = j then (if i = 0 then w.aL * fL else w.aU * fU) else 0 := rfl

/-- Diagonal representation of `stochWindowHessian`. -/
theorem stochWindowHessian_eq_diagonal (w : TimeWindowWeights) (fL fU : ℝ) :
    stochWindowHessian w fL fU =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then w.aL * fL else w.aU * fU) := by
  ext i j; rw [stochWindowHessian_apply w]; by_cases h : i = j <;> simp [h]

/-- `stochWindowHessian w fL fU` is positive semidefinite when `0 ≤ fL` and `0 ≤ fU`. -/
theorem posSemidef_stochWindowHessian (w : TimeWindowWeights) {fL fU : ℝ}
    (hfL : 0 ≤ fL) (hfU : 0 ≤ fU) : (stochWindowHessian w fL fU).PosSemidef := by
  refine ⟨?_, fun x ↦ Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ ?_⟩
  · ext i j; by_cases h : i = j <;> simp [h, eq_comm]
  · by_cases hij : i = j
    · subst hij; simp only [stochWindowHessian_apply, ↓reduceIte, star_trivial]
      have hd : 0 ≤ (if i = 0 then w.aL * fL else w.aU * fU) := by
        fin_cases i
        · exact mul_nonneg w.aL_nonneg hfL
        · exact mul_nonneg w.aU_nonneg hfU
      nlinarith [mul_self_nonneg (x i)]
    · simp [hij]

/-- Second-order partial derivatives of `stochWindowCost` match `stochWindowHessian`
(Appendix A). -/
theorem hessian_derivs_stochWindowCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) [NullSingletonClass (P.map τ)]
    (w : TimeWindowWeights) {l u fL fU : ℝ}
    (hfL : HasDerivAt (cdf (P.map τ)) fL l) (hfU : HasDerivAt (cdf (P.map τ)) fU u) :
    HasDerivAt (fun x ↦ deriv (fun x' ↦ stochWindowCost P τ w x' u) x) (w.aL * fL) l ∧
    HasDerivAt (fun y ↦ deriv (fun x' ↦ stochWindowCost P τ w x' y) l) 0 u ∧
    HasDerivAt (fun x ↦ deriv (fun y' ↦ stochWindowCost P τ w x y') u) 0 l ∧
    HasDerivAt (fun y ↦ deriv (fun y' ↦ stochWindowCost P τ w l y') y) (w.aU * fU) u := by
  simp_rw [fun x ↦ (hasDerivAt_stochWindowCost_left P hτ w x u).deriv,
    fun y ↦ (hasDerivAt_stochWindowCost_left P hτ w l y).deriv,
    fun x ↦ (hasDerivAt_stochWindowCost_right P hτ w x u).deriv,
    fun y ↦ (hasDerivAt_stochWindowCost_right P hτ w l y).deriv]
  exact ⟨by simpa using (hfL.const_mul w.aL).const_add (-w.aW), hasDerivAt_const u _,
    hasDerivAt_const l _, by simpa using ((hfU.sub_const 1).const_mul w.aU).const_add w.aW⟩

/-- Positive semidefiniteness of `stochWindowHessian` from differentiability of the CDF. -/
theorem posSemidef_stochWindowHessian_of_hasDerivAt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {τ : Ω → ℝ} (w : TimeWindowWeights) {l u fL fU : ℝ}
    (hfL : HasDerivAt (cdf (P.map τ)) fL l) (hfU : HasDerivAt (cdf (P.map τ)) fU u) :
    (stochWindowHessian w fL fU).PosSemidef :=
  posSemidef_stochWindowHessian w (hfL.deriv ▸ (monotone_cdf (P.map τ)).deriv_nonneg)
    (hfU.deriv ▸ (monotone_cdf (P.map τ)).deriv_nonneg)

end Proposition1

/-! ### Section 4: Optimality Conditions and Proposition 2 -/

section Proposition2

/-- Optimal lower time window bound `ℓ̄ = upperQuantile ν (a_w / a_ℓ)`. -/
@[expose] noncomputable def stochOptLower (ν : Measure ℝ) (w : TimeWindowWeights) : ℝ :=
  ν.upperQuantile (w.aW / w.aL)

/-- Definitional unfolding of `stochOptLower`. -/
lemma stochOptLower_def (ν : Measure ℝ) (w : TimeWindowWeights) :
    stochOptLower ν w = ν.upperQuantile (w.aW / w.aL) := rfl

/-- Optimal upper time window bound `ū = quantile ν (1 - a_w / a_u)`. -/
@[expose] noncomputable def stochOptUpper (ν : Measure ℝ) (w : TimeWindowWeights) : ℝ :=
  ν.quantile (1 - w.aW / w.aU)

/-- Definitional unfolding of `stochOptUpper`. -/
lemma stochOptUpper_def (ν : Measure ℝ) (w : TimeWindowWeights) :
    stochOptUpper ν w = ν.quantile (1 - w.aW / w.aU) := rfl

/-- Global optimality of `(ℓ, u)` solving `F(ℓ) = a_w / a_ℓ` and `F(u) = 1 - a_w / a_u`. -/
theorem isMin_stochWindowCost_of_cdf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P) {w : TimeWindowWeights} {l u : ℝ}
    (hl : cdf (P.map τ) l = w.aW / w.aL) (hu : cdf (P.map τ) u = 1 - w.aW / w.aU) :
    ∀ l' u', stochWindowCost P τ w l u ≤ stochWindowCost P τ w l' u' := by
  intro l' u'
  have := probMap hτ.aemeasurable
  have hL : -w.aW * l + w.aL * stochEarliness P τ l ≤
      -w.aW * l' + w.aL * stochEarliness P τ l' := by
    rcases lt_trichotomy l l' with hll' | rfl | hl'l
    · have hs := stochEarliness_slope_lower_le hτ hll'
      rw [measureReal_setOf_le_eq_cdf hτ.aemeasurable l, hl, le_div_iff₀ (sub_pos.mpr hll')] at hs
      have hmul := mul_le_mul_of_nonneg_left hs w.aL_nonneg
      rw [← mul_assoc, mul_div_cancel₀ _ w.aL_pos.ne'] at hmul; linarith
    · exact le_rfl
    · have hs := stochEarliness_slope_upper hτ hl'l
      rw [measureReal_setOf_le_eq_cdf hτ.aemeasurable l, hl, div_le_iff₀ (sub_pos.mpr hl'l)] at hs
      have hmul := mul_le_mul_of_nonneg_left hs w.aL_nonneg
      rw [← mul_assoc, mul_div_cancel₀ _ w.aL_pos.ne'] at hmul; linarith
  have hU : w.aW * u + w.aU * stochTardiness P τ u ≤
      w.aW * u' + w.aU * stochTardiness P τ u' := by
    rcases lt_trichotomy u u' with huu' | rfl | hu'u
    · have hs := stochTardiness_slope_lower hτ huu'
      rw [neg_measureReal_Ioi_eq_cdf_sub hτ.aemeasurable u, hu,
        le_div_iff₀ (sub_pos.mpr huu')] at hs
      have hmul := mul_le_mul_of_nonneg_left hs w.aU_nonneg
      have hcoef : w.aU * ((1 - w.aW / w.aU - 1) * (u' - u)) = -w.aW * (u' - u) := by
        field_simp [w.aU_pos.ne']; ring
      linarith
    · exact le_rfl
    · have hle : -P.real {ω | u ≤ τ ω} ≤ cdf (P.map τ) u - 1 := by
        rw [← neg_measureReal_Ioi_eq_cdf_sub hτ.aemeasurable u, neg_le_neg_iff]
        exact measureReal_mono fun _ (h : _ < _) ↦ le_of_lt h
      have hs' := (stochTardiness_slope_upper hτ hu'u).trans hle
      rw [hu, div_le_iff₀ (sub_pos.mpr hu'u)] at hs'
      have hmul := mul_le_mul_of_nonneg_left hs' w.aU_nonneg
      have hcoef : w.aU * ((1 - w.aW / w.aU - 1) * (u - u')) = -w.aW * (u - u') := by
        field_simp [w.aU_pos.ne']; ring
      linarith
  simp only [stochWindowCost_apply]; linarith

/-- Under `w.ratioSum ≤ 1`, the lower quantile level `a_w / a_ℓ` lies in `(0, 1)`. -/
theorem aW_div_aL_mem_Ioo {w : TimeWindowWeights} (hw : w.ratioSum ≤ 1) :
    w.aW / w.aL ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [TimeWindowWeights.ratioSum_def] at hw
  exact ⟨div_pos w.aW_pos w.aL_pos, by linarith [div_pos w.aW_pos w.aU_pos]⟩

/-- Under `w.ratioSum ≤ 1`, the upper quantile level `1 - a_w / a_u` lies in `(0, 1)`. -/
theorem one_sub_aW_div_aU_mem_Ioo {w : TimeWindowWeights} (hw : w.ratioSum ≤ 1) :
    1 - w.aW / w.aU ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [TimeWindowWeights.ratioSum_def] at hw
  exact ⟨by linarith [div_pos w.aW_pos w.aL_pos], by linarith [div_pos w.aW_pos w.aU_pos]⟩

/-- Exact CDF value at `stochOptLower` when `ν` is atomless and `w.ratioSum ≤ 1`. -/
theorem cdf_stochOptLower {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {w : TimeWindowWeights} (hw : w.ratioSum ≤ 1) : cdf ν (stochOptLower ν w) = w.aW / w.aL :=
  Measure.cdf_upperQuantile ν (aW_div_aL_mem_Ioo hw).1 (aW_div_aL_mem_Ioo hw).2

/-- Exact CDF value at `stochOptUpper` when `ν` is atomless and `w.ratioSum ≤ 1`. -/
theorem cdf_stochOptUpper {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {w : TimeWindowWeights} (hw : w.ratioSum ≤ 1) : cdf ν (stochOptUpper ν w) = 1 - w.aW / w.aU :=
  Measure.cdf_quantile_of_noAtoms ν
    (one_sub_aW_div_aU_mem_Ioo hw).1 (one_sub_aW_div_aU_mem_Ioo hw).2

/-- Ordering `stochOptLower ν w ≤ stochOptUpper ν w` under `w.ratioSum < 1`. -/
theorem stochOptLower_le_stochOptUpper (ν : Measure ℝ) {w : TimeWindowWeights}
    (hw : w.ratioSum < 1) : stochOptLower ν w ≤ stochOptUpper ν w := by
  have hlt : w.aW / w.aL < 1 - w.aW / w.aU := by rw [TimeWindowWeights.ratioSum_def] at hw; linarith
  exact Measure.upperQuantile_le_quantile ν
    (aW_div_aL_mem_Ioo hw.le).1 hlt (one_sub_aW_div_aU_mem_Ioo hw.le).2

/-- Positivity `0 < ℓ` for any threshold with positive CDF when `0 ≤ᵐ[P] τ`. -/
theorem pos_of_ae_nonneg_of_cdf_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) [NullSingletonClass (P.map τ)]
    (hτ0 : 0 ≤ᵐ[P] τ) {l : ℝ} (hl : 0 < cdf (P.map τ) l) : 0 < l := by
  have := probMap hτ
  have hIio : (P.map τ) (Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hτ measurableSet_Iio, measure_eq_zero_iff_ae_notMem]
    exact hτ0.mono fun ω hω hlt ↦ not_le_of_gt hlt hω
  have hcdf0 : cdf (P.map τ) 0 = 0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero (P.map τ) hIio
  by_contra hle
  exact absurd ((monotone_cdf (P.map τ) (not_lt.mp hle)).trans_eq hcdf0) (not_le_of_gt hl)

/-- Feasibility `IsWindowFeasible (stochOptLower (P.map τ) w) (stochOptUpper (P.map τ) w)`. -/
theorem isWindowFeasible_stochOpt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) [NullSingletonClass (P.map τ)]
    (hτ0 : 0 ≤ᵐ[P] τ) {w : TimeWindowWeights} (hw : w.ratioSum < 1) :
    IsWindowFeasible (stochOptLower (P.map τ) w) (stochOptUpper (P.map τ) w) := by
  have := probMap hτ
  have hcdf : cdf (P.map τ) (stochOptLower (P.map τ) w) = w.aW / w.aL := cdf_stochOptLower hw.le
  exact ⟨(pos_of_ae_nonneg_of_cdf_pos hτ hτ0 (hcdf ▸ div_pos w.aW_pos w.aL_pos)).le,
    stochOptLower_le_stochOptUpper (P.map τ) hw⟩

/-- Existence of a globally optimal feasible window `(ℓ, u)` whenever `w.ratioSum ≤ 1`,
`0 ≤ᵐ[P] τ`, and `P.map τ` is atomless. -/
theorem exists_isWindowFeasible_isMin_stochWindowCost {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Integrable τ P)
    [NullSingletonClass (P.map τ)] (hτ0 : 0 ≤ᵐ[P] τ) {w : TimeWindowWeights}
    (hw : w.ratioSum ≤ 1) : ∃ l u, IsWindowFeasible l u ∧
      ∀ l' u', stochWindowCost P τ w l u ≤ stochWindowCost P τ w l' u' := by
  have := probMap hτ.aemeasurable
  rcases hw.lt_or_eq with hlt | heq
  · exact ⟨stochOptLower (P.map τ) w, stochOptUpper (P.map τ) w,
      isWindowFeasible_stochOpt hτ.aemeasurable hτ0 hlt,
      isMin_stochWindowCost_of_cdf_eq hτ (cdf_stochOptLower hw) (cdf_stochOptUpper hw)⟩
  · let q := (P.map τ).quantile (w.aW / w.aL)
    have hmem := aW_div_aL_mem_Ioo hw
    have hcdf : cdf (P.map τ) q = w.aW / w.aL :=
      Measure.cdf_quantile_of_noAtoms (P.map τ) hmem.1 hmem.2
    have hcdf' : cdf (P.map τ) q = 1 - w.aW / w.aU := by
      rw [hcdf]; rw [TimeWindowWeights.ratioSum_def] at heq; linarith
    have hpos : 0 < q := pos_of_ae_nonneg_of_cdf_pos hτ.aemeasurable hτ0 (hcdf ▸ hmem.1)
    exact ⟨q, q, ⟨hpos.le, le_rfl⟩, isMin_stochWindowCost_of_cdf_eq hτ hcdf hcdf'⟩

/-- Left-tail bound: for all `ℓ ≤ ℓ̄`, `P.real {ω | τ ω ≤ ℓ} ≤ a_w / a_ℓ`. -/
theorem measureReal_le_of_le_cdf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) {w : TimeWindowWeights}
    {l_bar : ℝ} (hlbar : cdf (P.map τ) l_bar = w.aW / w.aL) {l : ℝ} (hl : l ≤ l_bar) :
    P.real {ω | τ ω ≤ l} ≤ w.aW / w.aL := by
  have := probMap hτ
  rw [measureReal_setOf_le_eq_cdf hτ l]
  exact (monotone_cdf (P.map τ) hl).trans_eq hlbar

/-- Right-tail bound: for all `u ≥ ū`, `P.real {ω | u ≤ τ ω} ≤ a_w / a_u` when atomless. -/
theorem measureReal_ge_of_ge_cdf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) [NullSingletonClass (P.map τ)]
    {w : TimeWindowWeights} {u_bar : ℝ} (hubar : cdf (P.map τ) u_bar = 1 - w.aW / w.aU)
    {u : ℝ} (hu : u_bar ≤ u) : P.real {ω | u ≤ τ ω} ≤ w.aW / w.aU := by
  have := probMap hτ
  rw [measureReal_setOf_le_eq_Ici hτ u, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
    measureReal_congr (Iio_ae_eq_Iic (μ := P.map τ)), ← cdf_eq_real]
  linarith [monotone_cdf (P.map τ) hu]

/-- Interval probability `P.real {ω | ℓ ≤ τ ω ∧ τ ω ≤ u}` for an atomless law when `ℓ ≤ u`. -/
theorem measureReal_mem_Icc_eq_cdf_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) [NullSingletonClass (P.map τ)]
    {l u : ℝ} (hlu : l ≤ u) :
    P.real {ω | l ≤ τ ω ∧ τ ω ≤ u} = cdf (P.map τ) u - cdf (P.map τ) l := by
  have := probMap hτ
  have hIcc : (P.map τ).real (Icc l u) = (P.map τ).real (Ioc l u) := by
    rw [← Iic_sdiff_Iio, measureReal_sdiff (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 hlu))
      measurableSet_Iio, measureReal_congr (Iio_ae_eq_Iic (μ := P.map τ)),
      ← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hlu) measurableSet_Iic]
  rw [measureReal_setOf_mem_Icc_eq_Icc hτ l u, hIcc]
  exact Measure.measureReal_Ioc_eq_cdf_sub (P.map τ) hlu

/-- Joint confidence level `P.real {ω | ℓ̄ ≤ τ ω ∧ τ ω ≤ ū} = 1 - a_w / a_ℓ - a_w / a_u`. -/
theorem measureReal_mem_Icc_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) [NullSingletonClass (P.map τ)]
    {w : TimeWindowWeights} {l_bar u_bar : ℝ} (hle : l_bar ≤ u_bar)
    (hl : cdf (P.map τ) l_bar = w.aW / w.aL) (hu : cdf (P.map τ) u_bar = 1 - w.aW / w.aU) :
    P.real {ω | l_bar ≤ τ ω ∧ τ ω ≤ u_bar} = 1 - w.aW / w.aL - w.aW / w.aU := by
  rw [measureReal_mem_Icc_eq_cdf_sub hτ hle, hl, hu]; ring

/-- Extremal marginal property: `stochOptLower` is the greatest `ℓ` with `P(τ ≤ ℓ) ≤ a_w / a_ℓ`. -/
theorem stochOptLower_isGreatest_marginal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) [NullSingletonClass (P.map τ)]
    {w : TimeWindowWeights} (hw : w.ratioSum ≤ 1) :
    IsGreatest {l : ℝ | P.real {ω | τ ω ≤ l} ≤ w.aW / w.aL} (stochOptLower (P.map τ) w) := by
  have := probMap hτ
  have hmem := aW_div_aL_mem_Ioo hw
  refine ⟨measureReal_le_of_le_cdf_eq hτ (cdf_stochOptLower hw) le_rfl, fun l hl ↦ ?_⟩
  rw [mem_ofPred_eq, measureReal_setOf_le_eq_cdf hτ l, cdf_eq_real,
    ← measureReal_congr (Iio_ae_eq_Iic (μ := P.map τ))] at hl
  rw [stochOptLower_def]
  exact (Measure.le_upperQuantile_iff (P.map τ) hmem.1 hmem.2).mpr hl

/-- Extremal marginal property: `stochOptUpper` is the least `u` with `P(u ≤ τ) ≤ a_w / a_u`. -/
theorem stochOptUpper_isLeast_marginal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) [NullSingletonClass (P.map τ)]
    {w : TimeWindowWeights} (hw : w.ratioSum ≤ 1) :
    IsLeast {u : ℝ | P.real {ω | u ≤ τ ω} ≤ w.aW / w.aU} (stochOptUpper (P.map τ) w) := by
  have := probMap hτ
  have hmem := one_sub_aW_div_aU_mem_Ioo hw
  refine ⟨measureReal_ge_of_ge_cdf_eq hτ (cdf_stochOptUpper hw) le_rfl, fun u hu ↦ ?_⟩
  rw [mem_ofPred_eq, measureReal_setOf_le_eq_Ici hτ u, ← compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio,
    measureReal_congr (Iio_ae_eq_Iic (μ := P.map τ)), ← cdf_eq_real] at hu
  rw [stochOptUpper_def, Measure.quantile_le_iff (P.map τ) hmem.1 hmem.2]; linarith

/-- **Proposition 2 (lower bound)**: `ℓ̄ = stochOptLower (P.map τ) w` is the greatest `ℓ`
achieving joint confidence `1 - a_w / a_ℓ - a_w / a_u` with `ū = stochOptUpper (P.map τ) w`. -/
theorem stochOptLower_isGreatest_confidence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) [NullSingletonClass (P.map τ)]
    {w : TimeWindowWeights} (hw : w.ratioSum < 1) :
    IsGreatest {l : ℝ | P.real {ω | l ≤ τ ω ∧ τ ω ≤ stochOptUpper (P.map τ) w} ≥
      1 - w.aW / w.aL - w.aW / w.aU} (stochOptLower (P.map τ) w) := by
  have := probMap hτ
  have hmemL := aW_div_aL_mem_Ioo hw.le
  have hconf : 0 < 1 - w.aW / w.aL - w.aW / w.aU := by
    rw [TimeWindowWeights.ratioSum_def] at hw; linarith
  refine ⟨(measureReal_mem_Icc_eq hτ (stochOptLower_le_stochOptUpper (P.map τ) hw)
    (cdf_stochOptLower hw.le) (cdf_stochOptUpper hw.le)).ge, fun l hl ↦ ?_⟩
  rw [mem_ofPred_eq, ge_iff_le,
    measureReal_setOf_mem_Icc_eq_Icc hτ l (stochOptUpper (P.map τ) w)] at hl
  rcases le_or_gt l (stochOptUpper (P.map τ) w) with hlu | hul
  · rw [← Iic_sdiff_Iio,
      measureReal_sdiff (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 hlu)) measurableSet_Iio,
      ← cdf_eq_real, cdf_stochOptUpper hw.le] at hl
    rw [stochOptLower_def, Measure.le_upperQuantile_iff (P.map τ) hmemL.1 hmemL.2]; linarith
  · rw [Icc_eq_empty (not_le.mpr hul), measureReal_empty] at hl; linarith

/-- **Proposition 2 (upper bound)**: `ū = stochOptUpper (P.map τ) w` is the least `u`
achieving joint confidence `1 - a_w / a_ℓ - a_w / a_u` with `ℓ̄ = stochOptLower (P.map τ) w`. -/
theorem stochOptUpper_isLeast_confidence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : AEMeasurable τ P) [NullSingletonClass (P.map τ)]
    {w : TimeWindowWeights} (hw : w.ratioSum < 1) :
    IsLeast {u : ℝ | P.real {ω | stochOptLower (P.map τ) w ≤ τ ω ∧ τ ω ≤ u} ≥
      1 - w.aW / w.aL - w.aW / w.aU} (stochOptUpper (P.map τ) w) := by
  have := probMap hτ
  have hmemU := one_sub_aW_div_aU_mem_Ioo hw.le
  have hconf : 0 < 1 - w.aW / w.aL - w.aW / w.aU := by
    rw [TimeWindowWeights.ratioSum_def] at hw; linarith
  refine ⟨(measureReal_mem_Icc_eq hτ (stochOptLower_le_stochOptUpper (P.map τ) hw)
    (cdf_stochOptLower hw.le) (cdf_stochOptUpper hw.le)).ge, fun u hu ↦ ?_⟩
  rw [mem_ofPred_eq, ge_iff_le] at hu
  rcases le_or_gt (stochOptLower (P.map τ) w) u with hlu | hul
  · rw [measureReal_mem_Icc_eq_cdf_sub hτ hlu, cdf_stochOptLower hw.le] at hu
    rw [stochOptUpper_def, Measure.quantile_le_iff (P.map τ) hmemU.1 hmemU.2]; linarith
  · rw [measureReal_setOf_mem_Icc_eq_Icc hτ (stochOptLower (P.map τ) w) u,
      Icc_eq_empty (not_le.mpr hul), measureReal_empty] at hu; linarith

end Proposition2

/-! ### Section 5: Routing-Level Specializations -/

section RoutingSpecializations

/-- Integrability of `arrivalTime y` on `EuclideanSpace ℝ A` from integrability of `id`. -/
theorem integrable_arrivalTime {A : Type*} [Fintype A] {P : Measure (EuclideanSpace ℝ A)}
    (hP : Integrable id P) (y : A → ℝ) : Integrable (arrivalTime y) P := by
  have hmeas : AEStronglyMeasurable (arrivalTime y) P :=
    (continuous_arrivalTime y).aestronglyMeasurable
  refine (hP.norm.const_mul ‖WithLp.toLp 2 y‖).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  rw [arrivalTime_eq_inner, Real.norm_eq_abs]; exact abs_real_inner_le_norm (WithLp.toLp 2 y) t

/-- Almost everywhere nonnegativity of `arrivalTime y` from componentwise nonnegativity. -/
theorem ae_nonneg_arrivalTime {A : Type*} [Fintype A] {P : Measure (EuclideanSpace ℝ A)}
    {y : A → ℝ} (hy : ∀ a, 0 ≤ y a) (ht : ∀ᵐ t ∂P, ∀ a, 0 ≤ t.ofLp a) : 0 ≤ᵐ[P] arrivalTime y :=
  ht.mono fun _ h ↦ arrivalTime_nonneg hy h

/-- `C¹` regularity of `stochWindowCost` specialized to `arrivalTime y`. -/
theorem contDiff_stochWindowCost_arrivalTime {A : Type*} [Fintype A]
    (P : Measure (EuclideanSpace ℝ A)) [IsProbabilityMeasure P] (hP : Integrable id P)
    (y : A → ℝ) [NullSingletonClass (P.map (arrivalTime y))] (w : TimeWindowWeights) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ stochWindowCost P (arrivalTime y) w p.1 p.2) :=
  contDiff_stochWindowCost P (integrable_arrivalTime hP y) w

/-- Partial derivative with respect to `ℓ` specialized to `arrivalTime y`. -/
theorem hasDerivAt_stochWindowCost_arrivalTime_left {A : Type*} [Fintype A]
    (P : Measure (EuclideanSpace ℝ A)) [IsProbabilityMeasure P] (hP : Integrable id P)
    (y : A → ℝ) [NullSingletonClass (P.map (arrivalTime y))] (w : TimeWindowWeights) (l u : ℝ) :
    HasDerivAt (fun x ↦ stochWindowCost P (arrivalTime y) w x u)
      (-w.aW + w.aL * cdf (P.map (arrivalTime y)) l) l :=
  hasDerivAt_stochWindowCost_left P (integrable_arrivalTime hP y) w l u

/-- Partial derivative with respect to `u` specialized to `arrivalTime y`. -/
theorem hasDerivAt_stochWindowCost_arrivalTime_right {A : Type*} [Fintype A]
    (P : Measure (EuclideanSpace ℝ A)) [IsProbabilityMeasure P] (hP : Integrable id P)
    (y : A → ℝ) [NullSingletonClass (P.map (arrivalTime y))] (w : TimeWindowWeights) (l u : ℝ) :
    HasDerivAt (fun z ↦ stochWindowCost P (arrivalTime y) w l z)
      (w.aW + w.aU * (cdf (P.map (arrivalTime y)) u - 1)) u :=
  hasDerivAt_stochWindowCost_right P (integrable_arrivalTime hP y) w l u

/-- Existence of a globally optimal feasible window `(ℓ, u)` for `arrivalTime y`. -/
theorem exists_isWindowFeasible_isMin_stochWindowCost_arrivalTime {A : Type*} [Fintype A]
    {P : Measure (EuclideanSpace ℝ A)} [IsProbabilityMeasure P] (hP : Integrable id P)
    {y : A → ℝ} (hy : ∀ a, 0 ≤ y a) (ht : ∀ᵐ t ∂P, ∀ a, 0 ≤ t.ofLp a)
    [NullSingletonClass (P.map (arrivalTime y))] {w : TimeWindowWeights} (hw : w.ratioSum ≤ 1) :
    ∃ l u, IsWindowFeasible l u ∧
      ∀ l' u', stochWindowCost P (arrivalTime y) w l u ≤
        stochWindowCost P (arrivalTime y) w l' u' :=
  exists_isWindowFeasible_isMin_stochWindowCost (integrable_arrivalTime hP y)
    (ae_nonneg_arrivalTime hy ht) hw

/-- Proposition 2 (lower bound) specialized to `arrivalTime y`. -/
theorem stochOptLower_isGreatest_confidence_arrivalTime {A : Type*} [Fintype A]
    {P : Measure (EuclideanSpace ℝ A)} [IsProbabilityMeasure P] (y : A → ℝ)
    [NullSingletonClass (P.map (arrivalTime y))] {w : TimeWindowWeights} (hw : w.ratioSum < 1) :
    IsGreatest {l : ℝ | P.real {t | l ≤ arrivalTime y t ∧
        arrivalTime y t ≤ stochOptUpper (P.map (arrivalTime y)) w} ≥
      1 - w.aW / w.aL - w.aW / w.aU} (stochOptLower (P.map (arrivalTime y)) w) :=
  stochOptLower_isGreatest_confidence (measurable_arrivalTime y).aemeasurable hw

/-- Proposition 2 (upper bound) specialized to `arrivalTime y`. -/
theorem stochOptUpper_isLeast_confidence_arrivalTime {A : Type*} [Fintype A]
    {P : Measure (EuclideanSpace ℝ A)} [IsProbabilityMeasure P] (y : A → ℝ)
    [NullSingletonClass (P.map (arrivalTime y))] {w : TimeWindowWeights} (hw : w.ratioSum < 1) :
    IsLeast {u : ℝ | P.real {t | stochOptLower (P.map (arrivalTime y)) w ≤ arrivalTime y t ∧
        arrivalTime y t ≤ u} ≥
      1 - w.aW / w.aL - w.aW / w.aU} (stochOptUpper (P.map (arrivalTime y)) w) :=
  stochOptUpper_isLeast_confidence (measurable_arrivalTime y).aemeasurable hw

end RoutingSpecializations

/-! ### Section 6: Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Every singleton has measure zero under `TauCeti.Probability.uniformMeasure a b`. -/
theorem nullSingletonClass_uniformMeasure (a b : ℝ) :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]

/-- Identity is integrable under `TauCeti.Probability.uniformMeasure a b`. -/
theorem integrable_id_uniformMeasure (a b : ℝ) :
    Integrable id (TauCeti.Probability.uniformMeasure a b) :=
  TauCeti.Probability.integrable_uniformMeasure
    (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

/-- Witness on `uniformMeasure 1 2` verifying `C¹`, feasibility, optimality, and Proposition 2. -/
theorem uniformMeasure_witness :
    let P := TauCeti.Probability.uniformMeasure (1 : ℝ) 2
    let w : TimeWindowWeights :=
      { aW := 1 / 10, aL := 1 / 2, aU := 1
        aW_pos := by norm_num, aL_pos := by norm_num, aU_pos := by norm_num
        aW_le_one := by norm_num, aL_le_one := by norm_num, aU_le_one := by norm_num }
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ stochWindowCost P id w p.1 p.2) ∧
    stochOptLower (P.map id) w = 6 / 5 ∧ stochOptUpper (P.map id) w = 19 / 10 ∧
    IsWindowFeasible (6 / 5) (19 / 10) ∧
    (∀ l' u', stochWindowCost P id w (6 / 5) (19 / 10) ≤ stochWindowCost P id w l' u') ∧
    IsGreatest {l : ℝ | P.real {ω | l ≤ ω ∧ ω ≤ 19 / 10} ≥ 7 / 10} (6 / 5) ∧
    IsLeast {u : ℝ | P.real {ω | 6 / 5 ≤ ω ∧ ω ≤ u} ≥ 7 / 10} (19 / 10) := by
  intro P w
  have h12 : (1 : ℝ) < 2 := by norm_num
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure h12
  have hnull := nullSingletonClass_uniformMeasure 1 2
  have : NullSingletonClass (P.map id) := by simpa [Measure.map_id] using hnull
  have hint := integrable_id_uniformMeasure 1 2
  have hw : w.ratioSum < 1 := by simp [w, TimeWindowWeights.ratioSum_def]; norm_num
  have hstrict : StrictMonoOn (cdf P) (cdf P ⁻¹' Ioo 0 1) := by
    intro x hx y hy hxy
    simp only [P, mem_preimage, mem_Ioo, TauCeti.Probability.cdf_uniformMeasure h12] at hx hy ⊢
    split_ifs at hx hy ⊢ <;> linarith
  have hl_eq : stochOptLower (P.map id) w = 6 / 5 := by
    dsimp only [P]; rw [Measure.map_id, stochOptLower_def]
    refine Measure.upperQuantile_eq_of_cdf_eq (TauCeti.Probability.uniformMeasure 1 2) hstrict ?_ ?_
    · rw [TauCeti.Probability.cdf_uniformMeasure h12]; norm_num [w]
    · norm_num [w]
  have hu_eq : stochOptUpper (P.map id) w = 19 / 10 := by
    dsimp only [P]; rw [Measure.map_id, stochOptUpper_def]
    refine Measure.quantile_eq_of_cdf_eq (TauCeti.Probability.uniformMeasure 1 2) hstrict ?_ ?_
    · rw [TauCeti.Probability.cdf_uniformMeasure h12]; norm_num [w]
    · norm_num [w]
  have hmin : ∀ l' u', stochWindowCost P id w (6 / 5) (19 / 10) ≤ stochWindowCost P id w l' u' := by
    rw [← hl_eq, ← hu_eq]
    exact isMin_stochWindowCost_of_cdf_eq hint (cdf_stochOptLower hw.le) (cdf_stochOptUpper hw.le)
  have hG := stochOptLower_isGreatest_confidence (P := P) measurable_id.aemeasurable hw
  have hL := stochOptUpper_isLeast_confidence (P := P) measurable_id.aemeasurable hw
  rw [hl_eq, hu_eq, show (1 - w.aW / w.aL - w.aW / w.aU : ℝ) = 7 / 10 by norm_num [w]] at hG hL
  exact ⟨contDiff_stochWindowCost P hint w, hl_eq, hu_eq, ⟨by norm_num, by norm_num⟩, hmin, hG, hL⟩

end Witnesses

end Papers.arxiv_2508_01032
