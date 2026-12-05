module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad Benomar, Vianney Perchet, "On
   Tradeoffs in Learning-Augmented Algorithms", arXiv:2501.12770,
   https://arxiv.org/abs/2501.12770. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2501_12770.LineSearch

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Smoothness for Line Search

Formalization of Section 2.2 of Ziyad Benomar and Vianney Perchet,
*On Tradeoffs in Learning-Augmented Algorithms* (`arXiv:2501.12770`, `main.tex:253-351`).

## Main results

* `Papers.arxiv_2501_12770.smoothLineSearch_robustness`: almost-sure robustness of the
  randomized line search algorithm (`\label{thm:smooth-LS}`, second inequality).
* `Papers.arxiv_2501_12770.smoothLineSearch_smoothness_ge`: smoothness upper bound for `y ≥ x`
  (valid for all `ρ ≥ 0`).
* `Papers.arxiv_2501_12770.smoothLineSearch_smoothness_lt`: smoothness upper bound for `y < x`
  (valid for `ρ ∈ (0, 1]`).
* `Papers.arxiv_2501_12770.smoothLineSearch_theorem`: Theorem 2.3 (`\label{thm:smooth-LS}`,
  `main.tex:256-271`).
* `Papers.arxiv_2501_12770.smoothLineSearch_nonvacuous`: non-degenerate joint-hypothesis witness
  on the concrete probability space `(ℝ, volume.restrict (Set.Ioc 0 1))`.
-/

public section

namespace Papers.arxiv_2501_12770

open Filter MeasureTheory

private lemma hasDerivAt_neg_inv_one_add {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ ↦ -(1 / (1 + t))) (1 / (1 + u) ^ 2) u := by
  have hne : 1 + u ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := by
    simpa using (hasDerivAt_id u).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-(1 : ℝ) / (1 + u) ^ 2) u := h1.inv hne
  have h3 : HasDerivAt (fun t : ℝ ↦ -((1 + t)⁻¹)) (-(-(1 : ℝ) / (1 + u) ^ 2)) u := h2.neg
  have hfun : (fun t : ℝ ↦ -((1 + t)⁻¹)) = fun t : ℝ ↦ -(1 / (1 + t)) := by
    ext t; simp [one_div]
  rw [hfun] at h3
  convert h3 using 1
  ring

private lemma integral_zero_to_inv_one_add_sq {s : ℝ} (hs : 0 ≤ s) :
    ∫ u in (0 : ℝ)..s, 1 / (1 + u) ^ 2 = 1 - 1 / (1 + s) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun t : ℝ ↦ -(1 / (1 + t))) (1 / (1 + u) ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hs] at hu
    exact hasDerivAt_neg_inv_one_add hu.1
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 / (1 + u) ^ 2) (Set.uIcc 0 s) := by
    rw [Set.uIcc_of_le hs]
    refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) ?_
    intro u hu; positivity [show 0 < 1 + u by linarith [hu.1]]
  have hint : IntervalIntegrable (fun u : ℝ ↦ 1 / (1 + u) ^ 2) volume 0 s :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num
  ring

private lemma integrableOn_and_integral_Ioi_inv_one_add_sq :
    IntegrableOn (fun u : ℝ ↦ 1 / (1 + u) ^ 2) (Set.Ioi (0 : ℝ)) volume ∧
    ∫ u in Set.Ioi (0 : ℝ), 1 / (1 + u) ^ 2 = 1 := by
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(1 / (1 + t))) (1 / (1 + u) ^ 2) u :=
    fun u hu ↦ hasDerivAt_neg_inv_one_add hu.le
  have hcont : ContinuousAt (fun t : ℝ ↦ -(1 / (1 + t))) 0 := by
    refine ContinuousAt.neg (continuousAt_const.div (continuousAt_const.add continuousAt_id) ?_)
    norm_num
  have htend : Tendsto (fun t : ℝ ↦ -(1 / (1 + t))) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have h2 : Tendsto (fun t : ℝ ↦ 1 / (1 + t)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop h1
    simpa using h2.neg
  have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / (1 + u) ^ 2 := fun _ _ ↦ by positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt hderiv hnn htend
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt hderiv hnn htend
  refine ⟨hint, ?_⟩
  rw [heq]
  norm_num

private lemma ae_nonneg_of_paretoTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ μ)
    (hξ_tail : ∀ t : ℝ, 0 ≤ t → μ {ω | t ≤ ξ ω} = ENNReal.ofReal (1 / (1 + t) ^ 2)) :
    0 ≤ᵐ[μ] ξ := by
  have h0 : μ {ω | (0 : ℝ) ≤ ξ ω} = 1 := by
    simpa using hξ_tail 0 le_rfl
  have hnull : NullMeasurableSet {ω | (0 : ℝ) ≤ ξ ω} μ :=
    hξ_meas.nullMeasurable measurableSet_Ici
  have hcompl : μ {ω | ¬ (0 : ℝ) ≤ ξ ω} = 0 := by
    have hset : {ω | ¬ (0 : ℝ) ≤ ξ ω} = {ω | (0 : ℝ) ≤ ξ ω}ᶜ := rfl
    rw [hset, measure_compl₀ hnull (measure_ne_top μ _), measure_univ, h0, tsub_self]
  exact ae_iff.2 hcompl

private lemma integrable_and_integral_of_paretoTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ μ)
    (hξ_tail : ∀ t : ℝ, 0 ≤ t → μ {ω | t ≤ ξ ω} = ENNReal.ofReal (1 / (1 + t) ^ 2)) :
    Integrable ξ μ ∧ ∫ ω, ξ ω ∂μ = 1 := by
  have hnn : 0 ≤ᵐ[μ] ξ := ae_nonneg_of_paretoTail hξ_meas hξ_tail
  obtain ⟨hint_Ioi, hval_Ioi⟩ := integrableOn_and_integral_Ioi_inv_one_add_sq
  have hlint : ∫⁻ ω, ENNReal.ofReal (ξ ω) ∂μ = 1 := by
    rw [lintegral_eq_lintegral_meas_le μ hnn hξ_meas]
    have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
        μ {ω | t ≤ ξ ω} = ENNReal.ofReal (1 / (1 + t) ^ 2) :=
      fun t ht ↦ hξ_tail t ht.le
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_Ioi
        (Eventually.of_forall fun u ↦ by positivity),
      hval_Ioi, ENNReal.ofReal_one]
  have hfin : HasFiniteIntegral ξ μ := by
    rw [HasFiniteIntegral]
    have hcongr : (fun ω ↦ ‖ξ ω‖ₑ) =ᵐ[μ] fun ω ↦ ENNReal.ofReal (ξ ω) := by
      filter_upwards [hnn] with ω hω
      rw [Real.eNorm_eq_ofReal hω]
    rw [lintegral_congr_ae hcongr, hlint]
    exact ENNReal.one_lt_top
  have hint : Integrable ξ μ := ⟨hξ_meas.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hξ_meas.aestronglyMeasurable, hlint,
    ENNReal.toReal_one]

private lemma measureReal_lt_of_paretoTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ μ)
    (hξ_tail : ∀ t : ℝ, 0 ≤ t → μ {ω | t ≤ ξ ω} = ENNReal.ofReal (1 / (1 + t) ^ 2))
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | ξ ω < s} = (s ^ 2 + 2 * s) / (1 + s) ^ 2 := by
  have hnull : NullMeasurableSet {ω | s ≤ ξ ω} μ :=
    hξ_meas.nullMeasurable measurableSet_Ici
  have hcompl : {ω | ξ ω < s} = {ω | s ≤ ξ ω}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl, measureReal_compl₀ hnull, Measure.real, Measure.real, measure_univ,
    ENNReal.toReal_one, hξ_tail s hs, ENNReal.toReal_ofReal (by positivity)]
  field_simp [(show 1 + s ≠ 0 by linarith)]
  ring

private lemma integral_mul_indicator_lt_of_paretoTail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ μ)
    (hξ_tail : ∀ t : ℝ, 0 ≤ t → μ {ω | t ≤ ξ ω} = ENNReal.ofReal (1 / (1 + t) ^ 2))
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable ({ω | ξ ω < s}.indicator ξ) μ ∧
    ∫ ω, {ω | ξ ω < s}.indicator ξ ω ∂μ = s ^ 2 / (1 + s) ^ 2 := by
  have hnn : 0 ≤ᵐ[μ] ξ := ae_nonneg_of_paretoTail hξ_meas hξ_tail
  obtain ⟨hint_ξ, _⟩ := integrable_and_integral_of_paretoTail hξ_meas hξ_tail
  set f : Ω → ℝ := {ω | ξ ω < s}.indicator ξ
  have hnull_lt : NullMeasurableSet {ω | ξ ω < s} μ :=
    hξ_meas.nullMeasurable measurableSet_Iio
  have hf_meas : AEStronglyMeasurable f μ :=
    hξ_meas.aestronglyMeasurable.indicator₀ hnull_lt
  have hf_nn : 0 ≤ᵐ[μ] f := by
    filter_upwards [hnn] with ω hω
    exact Set.indicator_nonneg (fun _ _ ↦ hω) ω
  have hf_int : Integrable f μ := by
    refine hint_ξ.mono' hf_meas ?_
    filter_upwards [hnn] with ω hω
    dsimp only [f]
    by_cases h : ξ ω < s
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg hω]
    · rw [Set.indicator_of_notMem h, norm_zero]; exact hω
  refine ⟨hf_int, ?_⟩
  rw [hf_int.integral_eq_integral_meas_le hf_nn]
  have hmeas_eq : ∀ u ∈ Set.Ioi (0 : ℝ),
      μ.real {ω | u ≤ f ω} =
        (Set.Ioo (0 : ℝ) s).indicator (fun t ↦ 1 / (1 + t) ^ 2 - 1 / (1 + s) ^ 2) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    by_cases hus : u < s
    · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) s) ⟨hu_pos, hus⟩]
      have hset : {ω | u ≤ f ω} = {ω | u ≤ ξ ω} \ {ω | s ≤ ξ ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, f]
        by_cases h : ξ ω < s
        · rw [Set.indicator_of_mem h]; simp [not_le.2 h]
        · rw [Set.indicator_of_notMem h]
          push Not at h
          simp [not_le.2 hu_pos, h]
      rw [hset]
      have hsub : {ω | s ≤ ξ ω} ⊆ {ω | u ≤ ξ ω} := fun ω hω ↦ le_trans hus.le hω
      have hnull_s : NullMeasurableSet {ω | s ≤ ξ ω} μ :=
        hξ_meas.nullMeasurable measurableSet_Ici
      rw [Measure.real, measure_sdiff hsub hnull_s (measure_ne_top μ _),
        ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _),
        hξ_tail u hu_pos.le, hξ_tail s hs,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    · push Not at hus
      have hnotmem : u ∉ Set.Ioo (0 : ℝ) s := fun h ↦ not_lt.2 hus h.2
      rw [Set.indicator_of_notMem hnotmem]
      have hempty : {ω | u ≤ f ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, f]
        by_cases h : ξ ω < s
        · rw [Set.indicator_of_mem h]; exact lt_of_lt_of_le h hus
        · rw [Set.indicator_of_notMem h]; exact hu_pos
      rw [hempty, measureReal_empty]
  rw [setIntegral_congr_fun measurableSet_Ioi hmeas_eq,
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Set.Ioo (0 : ℝ) s ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) s :=
    Set.inter_eq_left.2 (fun _ h ↦ h.1)
  rw [hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs]
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (1 + t) ^ 2) (Set.uIcc 0 s) := by
    rw [Set.uIcc_of_le hs]
    refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) ?_
    intro t ht; positivity [show 0 < 1 + t by linarith [ht.1]]
  rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const,
    integral_zero_to_inv_one_add_sq hs, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [(show 1 + s ≠ 0 by linarith)]
  ring

private lemma integrable_randomized_lineSearch {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b rho x y : ℝ} {ξ : Ω → ℝ}
    (hb : 2 ≤ b) (hx : 1 ≤ x) (hξ_meas : AEMeasurable ξ μ) :
    Integrable (fun ω ↦ paretoLineSearchCost b x ((1 + rho * ξ ω) * y)) μ := by
  have hx0 : 0 < x := by linarith
  have hmeas_z : AEMeasurable (fun ω ↦ (1 + rho * ξ ω) * y) μ :=
    (aemeasurable_const.add (hξ_meas.const_mul rho)).mul_const y
  have hmeas : AEMeasurable (fun ω ↦ paretoLineSearchCost b x ((1 + rho * ξ ω) * y)) μ :=
    (measurable_paretoLineSearchCost hb hx).comp_aemeasurable hmeas_z
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((1 + 2 * b ^ 2 / (b - 1)) * x) ?_
  filter_upwards with ω
  have hrob := paretoLineSearchCost_robustness (y := (1 + rho * ξ ω) * y) hb
    (by rw [abs_of_pos hx0]; exact hx)
  rw [abs_of_pos hx0, div_le_iff₀ hx0] at hrob
  rw [Real.norm_eq_abs, abs_of_nonneg (paretoLineSearchCost_nonneg hb)]
  exact hrob

/-- Almost-sure (in fact pointwise) robustness of randomized `A^{LS}_b` (`\label{thm:smooth-LS}`,
second inequality, `main.tex:267-270`), valid for all `ρ : ℝ`. -/
theorem smoothLineSearch_robustness {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {b rho x y : ℝ} {ξ : Ω → ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x) :
    ∀ᵐ ω ∂μ, paretoLineSearchCost b x ((1 + rho * ξ ω) * y) / x ≤ 1 + 2 * b ^ 2 / (b - 1) := by
  filter_upwards with ω
  have hx0 : 0 < x := by linarith
  have h := paretoLineSearchCost_robustness (y := (1 + rho * ξ ω) * y) hb
    (by rw [abs_of_pos hx0]; exact hx)
  rwa [abs_of_pos hx0] at h

/-- Smoothness upper bound for randomized `A^{LS}_b` when `y ≥ x` (`\label{thm:smooth-LS}`,
first branch, `main.tex:262, 284-295`), valid for all `ρ ≥ 0` (including `ρ = 0`). -/
theorem smoothLineSearch_smoothness_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b rho x y : ℝ} {ξ : Ω → ℝ}
    (hb : 2 ≤ b) (hrho0 : 0 ≤ rho) (hx : 1 ≤ x) (hyx : x ≤ y)
    (hξ_meas : AEMeasurable ξ μ)
    (hξ_tail : ∀ t : ℝ, 0 ≤ t → μ {ω | t ≤ ξ ω} = ENNReal.ofReal (1 / (1 + t) ^ 2)) :
    (∫ ω, paretoLineSearchCost b x ((1 + rho * ξ ω) * y) ∂μ) / x ≤
      (b + 1 + 2 * rho) / (b - 1) + (2 * (1 + rho) / (b - 1)) * (|x - y| / x) := by
  have hx0 : 0 < x := by linarith
  have hb1 : 1 < b := by linarith
  have hnn : 0 ≤ᵐ[μ] ξ := ae_nonneg_of_paretoTail hξ_meas hξ_tail
  obtain ⟨hint_ξ, hEξ⟩ := integrable_and_integral_of_paretoTail hξ_meas hξ_tail
  have hint_alg : Integrable (fun ω ↦ paretoLineSearchCost b x ((1 + rho * ξ ω) * y) / x) μ :=
    (integrable_randomized_lineSearch (rho := rho) (y := y) hb hx hξ_meas).div_const x
  set η := |x - y|
  have hη : y = x + η := by
    dsimp only [η]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    ring
  have hpt : ∀ᵐ ω ∂μ, paretoLineSearchCost b x ((1 + rho * ξ ω) * y) / x ≤
      1 + (2 / (b - 1)) * ((1 + rho * ξ ω) * (1 + η / x)) := by
    filter_upwards [hnn] with ω hξω
    change 0 ≤ ξ ω at hξω
    set z := (1 + rho * ξ ω) * y
    have hz_ge : x ≤ z := by
      dsimp only [z]
      have : 1 ≤ 1 + rho * ξ ω := by nlinarith
      nlinarith
    have hz0 : 0 < z := lt_of_lt_of_le hx0 hz_ge
    have hub := (paretoLineSearchCost_bounds hb hx hz0).2
    have hj_le0 : lineSearchShift b x z ≤ 0 := lineSearchShift_le_zero_of_le hb hx0 hz_ge
    have hzpow : b ^ (2 * (lineSearchShift b x z - 1)) ≤ b ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ hb1.le (by omega)
    have h1 : (2 * b ^ 2 / (b - 1)) * (b ^ (2 * (lineSearchShift b x z - 1)) * (z / x)) ≤
        (2 * b ^ 2 / (b - 1)) * (b ^ (-2 : ℤ) * (z / x)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hzpow (div_nonneg hz0.le hx0.le))
        (div_nonneg (by positivity) (by linarith))
    have h2 : (2 * b ^ 2 / (b - 1)) * (b ^ (-2 : ℤ) * (z / x)) = (2 / (b - 1)) * (z / x) := by
      rw [zpow_neg, zpow_ofNat]
      field_simp [(show b ≠ 0 by linarith), (show b - 1 ≠ 0 by linarith), hx0.ne']
    have h3 : z / x = (1 + rho * ξ ω) * (1 + η / x) := by
      dsimp only [z]
      rw [hη]
      field_simp [hx0.ne']
    rw [h3] at hub h1 h2
    linarith
  have hint_rhs : Integrable (fun ω ↦ 1 + (2 / (b - 1)) * ((1 + rho * ξ ω) * (1 + η / x))) μ := by
    have h1 : Integrable (fun ω ↦ 1 + rho * ξ ω) μ :=
      (integrable_const 1).add (hint_ξ.const_mul rho)
    exact (integrable_const 1).add ((h1.mul_const (1 + η / x)).const_mul (2 / (b - 1)))
  have hmono := integral_mono_ae hint_alg hint_rhs hpt
  rw [integral_div] at hmono
  have hI_rhs : ∫ ω, (1 + (2 / (b - 1)) * ((1 + rho * ξ ω) * (1 + η / x))) ∂μ =
      (b + 1 + 2 * rho) / (b - 1) + (2 * (1 + rho) / (b - 1)) * (η / x) := by
    have h1 : Integrable (fun ω ↦ (1 + rho * ξ ω) * (1 + η / x)) μ :=
      ((integrable_const 1).add (hint_ξ.const_mul rho)).mul_const (1 + η / x)
    rw [integral_add (integrable_const 1) (h1.const_mul _), integral_const_mul,
      integral_mul_const, integral_add (integrable_const 1) (hint_ξ.const_mul rho),
      integral_const_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul, hEξ]
    field_simp [(show b - 1 ≠ 0 by linarith)]
    ring
  linarith

/-- Smoothness upper bound for randomized `A^{LS}_b` when `y < x` (`\label{thm:smooth-LS}`,
second branch, `main.tex:263, 298-350`), for `ρ ∈ (0, 1]`. -/
theorem smoothLineSearch_smoothness_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b rho x y : ℝ} {ξ : Ω → ℝ}
    (hb : 2 ≤ b) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) (hx : 1 ≤ x) (hyx : y < x)
    (hξ_meas : AEMeasurable ξ μ)
    (hξ_tail : ∀ t : ℝ, 0 ≤ t → μ {ω | t ≤ ξ ω} = ENNReal.ofReal (1 / (1 + t) ^ 2)) :
    (∫ ω, paretoLineSearchCost b x ((1 + rho * ξ ω) * y) ∂μ) / x ≤
      (b + 1 + 2 * rho) / (b - 1) + (4 * (b + 1) / rho) * (|x - y| / x) := by
  have hx0 : 0 < x := by linarith
  have hb0 : 0 < b := by linarith
  have hb1 : 1 < b := by linarith
  have hnn : 0 ≤ᵐ[μ] ξ := ae_nonneg_of_paretoTail hξ_meas hξ_tail
  obtain ⟨hint_ξ, hEξ⟩ := integrable_and_integral_of_paretoTail hξ_meas hξ_tail
  have hint_alg : Integrable (fun ω ↦ paretoLineSearchCost b x ((1 + rho * ξ ω) * y) / x) μ :=
    (integrable_randomized_lineSearch (rho := rho) (y := y) hb hx hξ_meas).div_const x
  set η := |x - y|
  have hη : η = x - y := abs_of_pos (sub_pos.2 hyx)
  by_cases hy_small : y ≤ x / b ^ 2
  · have hrob_int : (∫ ω, paretoLineSearchCost b x ((1 + rho * ξ ω) * y) ∂μ) / x ≤
        1 + 2 * b ^ 2 / (b - 1) := by
      rw [← integral_div]
      have := integral_mono_ae hint_alg (integrable_const _)
        (smoothLineSearch_robustness (μ := μ) (rho := rho) (y := y) (ξ := ξ) hb hx)
      simpa [Measure.real] using this
    have hηx : 1 - 1 / b ^ 2 ≤ η / x := by
      rw [hη, sub_div, div_self hx0.ne']
      have : y / x ≤ 1 / b ^ 2 := by
        rw [div_le_div_iff₀ hx0 (by positivity)]
        have := (le_div_iff₀ (by positivity : 0 < b ^ 2)).1 hy_small
        linarith
      linarith
    have hge1 : (b + 1) / (b - 1) + 4 * (b + 1) * (1 - 1 / b ^ 2) ≤
        (b + 1 + 2 * rho) / (b - 1) + (4 * (b + 1) / rho) * (η / x) := by
      have hterm1 : (b + 1) / (b - 1) ≤ (b + 1 + 2 * rho) / (b - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have hterm2 : 4 * (b + 1) * (1 - 1 / b ^ 2) ≤ (4 * (b + 1) / rho) * (η / x) := by
        have h1 : 4 * (b + 1) ≤ 4 * (b + 1) / rho := by
          rw [le_div_iff₀ hrho0]; nlinarith
        have h2 : 0 ≤ 1 - 1 / b ^ 2 := by
          have : 1 / b ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
          linarith
        nlinarith
      linarith
    have hge2 : 1 + 2 * b ^ 2 / (b - 1) ≤
        (b + 1) / (b - 1) + 4 * (b + 1) * (1 - 1 / b ^ 2) := by
      have hdiff : ((b + 1) / (b - 1) + 4 * (b + 1) * (1 - 1 / b ^ 2)) -
          (1 + 2 * b ^ 2 / (b - 1)) =
          2 * (b ^ 2 - 1) * (b ^ 2 - 2) / ((b - 1) * b ^ 2) := by
        field_simp [hb0.ne', (show b - 1 ≠ 0 by linarith)]
        ring
      have hb2 : 4 ≤ b ^ 2 := by nlinarith
      have hnum_nn : 0 ≤ 2 * (b ^ 2 - 1) * (b ^ 2 - 2) :=
        mul_nonneg (by linarith) (by linarith)
      have hden_pos : 0 < (b - 1) * b ^ 2 := by positivity [show 0 < b - 1 by linarith]
      have : 0 ≤ 2 * (b ^ 2 - 1) * (b ^ 2 - 2) / ((b - 1) * b ^ 2) :=
        div_nonneg hnum_nn hden_pos.le
      linarith
    linarith
  · push Not at hy_small
    have hy0 : 0 < y := lt_trans (div_pos hx0 (by positivity)) hy_small
    set s : ℝ := (1 / rho) * (x / y - 1)
    have hs_pos : 0 < s := by
      dsimp only [s]
      exact mul_pos (div_pos one_pos hrho0) (sub_pos.2 ((one_lt_div hy0).2 hyx))
    set A : Set Ω := {ω | ξ ω < s}
    have hnullA : NullMeasurableSet A μ := hξ_meas.nullMeasurable measurableSet_Iio
    have hpt : ∀ᵐ ω ∂μ, paretoLineSearchCost b x ((1 + rho * ξ ω) * y) / x ≤
        1 + (2 * (y / x) / (b - 1)) *
          ((1 + rho * ξ ω) +
            (b ^ 2 - 1) * (A.indicator (fun _ ↦ (1 : ℝ)) ω + rho * A.indicator ξ ω)) := by
      filter_upwards [hnn] with ω hξω
      change 0 ≤ ξ ω at hξω
      set z := (1 + rho * ξ ω) * y
      have hz_gt : x / b ^ 2 < z := by
        have h1 : 1 ≤ 1 + rho * ξ ω := by nlinarith
        have h2 : y ≤ z := by dsimp only [z]; nlinarith
        linarith
      have hz0 : 0 < z := lt_trans (div_pos hx0 (by positivity)) hz_gt
      have hub := (paretoLineSearchCost_bounds hb hx hz0).2
      have hiff : z < x ↔ ω ∈ A := by
        dsimp only [z, A, s, Set.mem_ofPred_eq]
        constructor
        · intro h
          have h1 : 1 + rho * ξ ω < x / y := (lt_div_iff₀ hy0).2 h
          have h2 : rho * ξ ω < x / y - 1 := by linarith
          have h3 : ξ ω < (x / y - 1) / rho := (lt_div_iff₀' hrho0).2 h2
          rwa [← one_div_mul_eq_div] at h3
        · intro h
          have h1 : rho * ξ ω < x / y - 1 := by
            have := mul_lt_mul_of_pos_left h hrho0
            rwa [← mul_assoc, mul_one_div_cancel hrho0.ne', one_mul] at this
          have h2 : 1 + rho * ξ ω < x / y := by linarith
          exact (lt_div_iff₀ hy0).1 h2
      by_cases hmem : ω ∈ A
      · have hzx : z < x := hiff.2 hmem
        have hj : lineSearchShift b x z = 1 :=
          lineSearchShift_eq_one_of_Ioo hb hx0 hz_gt hzx
        rw [hj] at hub
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        have hz0' : b ^ (2 * ((1 : ℤ) - 1)) = 1 := by simp
        rw [hz0', one_mul] at hub
        have halg : 1 + 2 * b ^ 2 / (b - 1) * (z / x) =
            1 + 2 * (y / x) / (b - 1) *
              (1 + rho * ξ ω + (b ^ 2 - 1) * (1 + rho * ξ ω)) := by
          dsimp only [z]; ring
        linarith
      · have hzx : x ≤ z := by
          by_contra hlt; push Not at hlt; exact hmem (hiff.1 hlt)
        have hj_le0 : lineSearchShift b x z ≤ 0 := lineSearchShift_le_zero_of_le hb hx0 hzx
        have hzpow : b ^ (2 * (lineSearchShift b x z - 1)) ≤ b ^ (-2 : ℤ) :=
          zpow_le_zpow_right₀ hb1.le (by omega)
        have h1 : (2 * b ^ 2 / (b - 1)) * (b ^ (2 * (lineSearchShift b x z - 1)) * (z / x)) ≤
            (2 * b ^ 2 / (b - 1)) * (b ^ (-2 : ℤ) * (z / x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hzpow (div_nonneg hz0.le hx0.le))
            (div_nonneg (by positivity) (by linarith))
        have h2 : (2 * b ^ 2 / (b - 1)) * (b ^ (-2 : ℤ) * (z / x)) =
            (2 * (y / x) / (b - 1)) * (1 + rho * ξ ω) := by
          dsimp only [z]
          rw [zpow_neg, zpow_ofNat]
          field_simp [hb0.ne', (show b - 1 ≠ 0 by linarith), hx0.ne']
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
        linarith
    obtain ⟨hint_indξ, hE_indξ⟩ :=
      integral_mul_indicator_lt_of_paretoTail hξ_meas hξ_tail hs_pos.le
    have hint_ind1 : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator₀ hnullA
    have hE_ind1 : ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = (s ^ 2 + 2 * s) / (1 + s) ^ 2 := by
      rw [integral_indicator₀ hnullA, setIntegral_const, smul_eq_mul, mul_one]
      exact measureReal_lt_of_paretoTail hξ_meas hξ_tail hs_pos.le
    have hint_part1 : Integrable (fun ω ↦ 1 + rho * ξ ω) μ :=
      (integrable_const 1).add (hint_ξ.const_mul rho)
    have hint_part2 : Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω + rho * A.indicator ξ ω)
        μ :=
      hint_ind1.add (hint_indξ.const_mul rho)
    have hint_inner : Integrable (fun ω ↦
        (1 + rho * ξ ω) +
          (b ^ 2 - 1) * (A.indicator (fun _ ↦ (1 : ℝ)) ω + rho * A.indicator ξ ω)) μ :=
      hint_part1.add (hint_part2.const_mul (b ^ 2 - 1))
    have hint_rhs : Integrable (fun ω ↦
        1 + (2 * (y / x) / (b - 1)) *
          ((1 + rho * ξ ω) +
            (b ^ 2 - 1) * (A.indicator (fun _ ↦ (1 : ℝ)) ω + rho * A.indicator ξ ω))) μ :=
      (integrable_const 1).add (hint_inner.const_mul _)
    have hmono := integral_mono_ae hint_alg hint_rhs hpt
    rw [integral_div] at hmono
    have hE1 : ∫ ω, (1 + rho * ξ ω) ∂μ = 1 + rho := by
      rw [integral_add (integrable_const 1) (hint_ξ.const_mul rho), integral_const_mul,
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, hEξ, mul_one]
    have hE2 : ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) ω + rho * A.indicator ξ ω) ∂μ =
        (s ^ 2 + 2 * s) / (1 + s) ^ 2 + rho * (s ^ 2 / (1 + s) ^ 2) := by
      rw [integral_add hint_ind1 (hint_indξ.const_mul rho), integral_const_mul, hE_ind1, hE_indξ]
    have hI_rhs : ∫ ω, (1 + (2 * (y / x) / (b - 1)) *
          ((1 + rho * ξ ω) +
            (b ^ 2 - 1) * (A.indicator (fun _ ↦ (1 : ℝ)) ω + rho * A.indicator ξ ω))) ∂μ =
        1 + (2 * (y / x) / (b - 1)) *
          ((1 + rho) +
            (b ^ 2 - 1) * ((s ^ 2 + 2 * s) / (1 + s) ^ 2 + rho * (s ^ 2 / (1 + s) ^ 2))) := by
      rw [integral_add (integrable_const 1) (hint_inner.const_mul _),
        integral_const_mul, integral_add hint_part1 (hint_part2.const_mul _),
        integral_const_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_smul, hE1, hE2]
    have hs_ub : (s ^ 2 + 2 * s) / (1 + s) ^ 2 + rho * (s ^ 2 / (1 + s) ^ 2) ≤ 2 * s := by
      have h1 : (s ^ 2 + 2 * s) / (1 + s) ^ 2 + rho * (s ^ 2 / (1 + s) ^ 2) =
          (2 * s + (1 + rho) * s ^ 2) / (1 + s) ^ 2 := by ring
      rw [h1, div_le_iff₀ (by positivity : 0 < (1 + s) ^ 2)]
      nlinarith [sq_nonneg s]
    have hstep1 : 1 + (2 * (y / x) / (b - 1)) *
          ((1 + rho) +
            (b ^ 2 - 1) * ((s ^ 2 + 2 * s) / (1 + s) ^ 2 + rho * (s ^ 2 / (1 + s) ^ 2))) ≤
        1 + (2 * (y / x) / (b - 1)) * ((1 + rho) + (b ^ 2 - 1) * (2 * s)) := by
      have hfac1 : 0 ≤ 2 * (y / x) / (b - 1) := div_nonneg (by positivity) (by linarith)
      have hfac2 : 0 ≤ b ^ 2 - 1 := by nlinarith
      gcongr
    have hstep2 : 1 + (2 * (y / x) / (b - 1)) * ((1 + rho) + (b ^ 2 - 1) * (2 * s)) =
        (b - 1 + 2 * (1 + rho) * (y / x)) / (b - 1) + (4 * (b + 1) / rho) * (η / x) := by
      dsimp only [s]
      rw [hη]
      field_simp [hx0.ne', hy0.ne', hrho0.ne', (show b - 1 ≠ 0 by linarith)]
      ring
    have hstep3 : (b - 1 + 2 * (1 + rho) * (y / x)) / (b - 1) ≤ (b + 1 + 2 * rho) / (b - 1) := by
      have hyx_le1 : y / x ≤ 1 := (div_le_one hx0).2 hyx.le
      exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)
    linarith

/-- Theorem 2.3 (`\label{thm:smooth-LS}`, `main.tex:256-271`): for `b ≥ 2`, `ρ ∈ (0, 1]`,
a random variable `ξ` with tail distribution `Pr(ξ ≥ t) = 1 / (1 + t)^2` for all `t ≥ 0`,
any target `x ≥ 1`, and any prediction `y : ℝ`, setting `ỹ = (1 + ρ * ξ) * y` yields
both the smoothness upper bound on `E[A^{LS}_b(x, ỹ)] / x` and almost-sure robustness
`A^{LS}_b(x, ỹ) / x ≤ 1 + 2 * b^2 / (b - 1)`. -/
theorem smoothLineSearch_theorem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b rho x y : ℝ} {ξ : Ω → ℝ}
    (hb : 2 ≤ b) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) (hx : 1 ≤ x)
    (hξ_meas : AEMeasurable ξ μ)
    (hξ_tail : ∀ t : ℝ, 0 ≤ t → μ {ω | t ≤ ξ ω} = ENNReal.ofReal (1 / (1 + t) ^ 2)) :
    (∫ ω, paretoLineSearchCost b x ((1 + rho * ξ ω) * y) ∂μ) / x ≤
      (b + 1 + 2 * rho) / (b - 1) +
        (if x ≤ y then (2 * (1 + rho) / (b - 1)) * (|x - y| / x)
         else (4 * (b + 1) / rho) * (|x - y| / x)) ∧
    ∀ᵐ ω ∂μ, paretoLineSearchCost b x ((1 + rho * ξ ω) * y) / x ≤ 1 + 2 * b ^ 2 / (b - 1) := by
  refine ⟨?_, smoothLineSearch_robustness hb hx⟩
  split_ifs with hxy
  · exact smoothLineSearch_smoothness_ge hb hrho0.le hx hxy hξ_meas hξ_tail
  · push Not at hxy
    exact smoothLineSearch_smoothness_lt hb hrho0 hrho1 hx hxy hξ_meas hξ_tail

/-- Non-degenerate joint-hypothesis witness for Theorem 2.3 on the concrete probability space
`(ℝ, volume.restrict (Ioc 0 1))` with `ξ(u) = 1 / √u - 1` (`b = 2`, `ρ = 1 / 2`, `x = 3`,
`y = 2`). -/
theorem smoothLineSearch_nonvacuous :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (ξ : ℝ → ℝ),
      AEMeasurable ξ μ ∧
      (∀ t : ℝ, 0 ≤ t → μ {u | t ≤ ξ u} = ENNReal.ofReal (1 / (1 + t) ^ 2)) ∧
      (∫ u, paretoLineSearchCost 2 3 ((1 + (1 / 2) * ξ u) * 2) ∂μ) / 3 ≤
        (2 + 1 + 2 * (1 / 2)) / (2 - 1) + (4 * (2 + 1) / (1 / 2)) * (|(3 : ℝ) - 2| / 3) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp [μ, Real.volume_Ioc]
  let ξ : ℝ → ℝ := fun u ↦ if 0 < u then 1 / Real.sqrt u - 1 else 0
  have hξ_meas : Measurable ξ :=
    Measurable.ite measurableSet_Ioi
      ((measurable_const.div Real.continuous_sqrt.measurable).sub measurable_const)
      measurable_const
  have hξ_tail : ∀ t : ℝ, 0 ≤ t → μ {u | t ≤ ξ u} = ENNReal.ofReal (1 / (1 + t) ^ 2) := by
    intro t ht
    have hset : {u : ℝ | t ≤ ξ u} ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / (1 + t) ^ 2) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, ξ]
      constructor
      · rintro ⟨hξu, hu0, hu1⟩
        rw [ite_eq_left hu0] at hξu
        refine ⟨hu0, ?_⟩
        have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
        have h1t : 1 + t ≤ 1 / Real.sqrt u := by linarith
        have hsqrt_le : Real.sqrt u ≤ 1 / (1 + t) := by
          rw [le_div_iff₀ (by linarith : 0 < 1 + t)]
          have := (le_div_iff₀ hsqrt_pos).1 h1t
          linarith
        have hsq := sq_le_sq' (by linarith [hsqrt_pos]) hsqrt_le
        rw [Real.sq_sqrt hu0.le, one_div, inv_pow, ← one_div] at hsq
        exact hsq
      · rintro ⟨hu0, hu_le⟩
        have hinv_le1 : 1 / (1 + t) ^ 2 ≤ 1 :=
          (div_le_one (by positivity : 0 < (1 + t) ^ 2)).2 (by nlinarith)
        refine ⟨?_, hu0, le_trans hu_le hinv_le1⟩
        rw [ite_eq_left hu0]
        have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
        have hsqrt_le : Real.sqrt u ≤ 1 / (1 + t) := by
          calc Real.sqrt u ≤ Real.sqrt (1 / (1 + t) ^ 2) := Real.sqrt_le_sqrt hu_le
            _ = 1 / (1 + t) := by
              rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by linarith : 0 ≤ 1 + t), one_div]
        have h1t : 1 + t ≤ 1 / Real.sqrt u := by
          rw [le_div_iff₀ hsqrt_pos]
          have := (le_div_iff₀ (by linarith : 0 < 1 + t)).1 hsqrt_le
          linarith
        linarith
    have hmeas_set : MeasurableSet {u : ℝ | t ≤ ξ u} := hξ_meas measurableSet_Ici
    rw [Measure.restrict_apply hmeas_set, hset, Real.volume_Ioc, sub_zero]
  exact ⟨μ, hμ, ξ, hξ_meas.aemeasurable, hξ_tail,
    smoothLineSearch_smoothness_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hξ_meas.aemeasurable hξ_tail⟩

end Papers.arxiv_2501_12770
