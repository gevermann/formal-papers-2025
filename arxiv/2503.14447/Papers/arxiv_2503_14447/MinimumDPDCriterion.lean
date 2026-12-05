module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2503_14447.DensityPowerDivergence

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Minimum Density Power Divergence Empirical and Population Criteria (`arXiv:2503.14447`, Section 2)

This module formalizes the empirical and population minimum density power divergence (MDPD)
criteria and surrogate objectives from Section 2 (`\label{sec:2}`, lines 135–188) of
`TestWaldLL.tex`.

## Main declarations

- **Empirical DPD objective & criterion**: `empiricalDPDObjective`, `empiricalDPDCriterion`,
  `unnormalizedEmpiricalDPDCriterion`, and their `_def`/`_zero`/`_pos` API.
- **Maximization/minimization equivalence & `τ → 0⁺` MLE limit**:
  `empiricalDPDObjective_eq_neg_empiricalDPDCriterion_sub`,
  `empiricalDPDObjective_le_iff_empiricalDPDCriterion_le`,
  `empiricalDPDObjective_lt_iff_empiricalDPDCriterion_lt`,
  `isMaxOn_empiricalDPDObjective_iff_isMinOn_empiricalDPDCriterion`,
  `unnormalizedEmpiricalDPDCriterion_not_equiv`,
  `tendsto_empiricalDPDObjective_zero`.
- **Population DPD objective & strict optimality at `θ₀`**:
  `populationDPDObjective`, `populationDPDCriterion`,
  `populationDPDObjective_eq_sub_densityPowerDivergence`,
  `isMaxOn_populationDPDObjective_iff_isMinOn_densityPowerDivergence`,
  `populationDPDObjective_eq_self_sub_densityPowerDivergence`,
  `populationDPDObjective_le_self`, `populationDPDObjective_lt_self`,
  `populationDPDObjective_eq_self_iff`,
  `populationDPDObjective_zero_le_self`, `populationDPDObjective_zero_lt_self`.

## Source correspondence

From `TestWaldLL.tex` (Section 2, lines 135–188):
* Eq. `\label{W1.1412}`: `populationDPDCriterion`, `populationDPDObjective`,
  `populationDPDObjective_eq_sub_densityPowerDivergence`, `populationDPDObjective_le_self`,
  `populationDPDObjective_lt_self`.
* Eq. `\label{W1.1413}`–`\label{W1.1414}`: `empiricalDPDObjective`, `empiricalDPDCriterion`,
  `isMaxOn_empiricalDPDObjective_iff_isMinOn_empiricalDPDCriterion`.
* Eq. `\label{W1.1415}`: `tendsto_empiricalDPDObjective_zero`.

## Formalization Notes

* Eq. `\label{W1.1413}` on line 160 of `TestWaldLL.tex` (`arXiv:2503.14447v1`) omits the averaging
  factor `1 / n` in front of `\sum_{i=1}^n f_\theta^\tau(X_i)`, which is restored in Eq.
  `\label{W1.1414}` (`empiricalDPDObjective`); refuted for `n = 2` by
  `unnormalizedEmpiricalDPDCriterion_not_equiv` and repaired in `empiricalDPDCriterion`.
-/

public section

namespace Papers.arxiv_2503_14447

open Filter MeasureTheory Set
open scoped Topology

private lemma tendsto_rpow_sub_one_div_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun τ : ℝ ↦ (a ^ τ - 1) / τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log a)) := by
  have hderiv : HasDerivAt (fun τ : ℝ ↦ a ^ τ) (Real.log a) 0 := by
    simpa [Real.rpow_zero, one_mul] using (Real.hasStrictDerivAt_const_rpow ha 0).hasDerivAt
  have hslope := hderiv.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ _
  simp [Real.rpow_zero, smul_eq_mul, div_eq_inv_mul]

private lemma tendsto_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun τ : ℝ ↦ a ^ τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : ContinuousAt (fun τ : ℝ ↦ a ^ τ) 0 :=
    (Real.hasStrictDerivAt_const_rpow ha 0).hasDerivAt.continuousAt
  simpa [Real.rpow_zero] using hcont.continuousWithinAt.tendsto

private lemma rpow_one_add_le_add_rpow {u τ τ₀ : ℝ} (hu : 0 ≤ u) (hτ : 0 ≤ τ)
    (hτ₀ : τ ≤ τ₀) : u ^ (1 + τ) ≤ u + u ^ (1 + τ₀) := by
  rcases le_or_gt u 1 with hu1 | hu1
  · rcases hu.eq_or_lt with rfl | hu0
    · rw [Real.zero_rpow (by linarith)]
      positivity
    · have hle : u ^ (1 + τ) ≤ u ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
      rw [Real.rpow_one] at hle
      exact le_add_of_le_of_nonneg hle (Real.rpow_nonneg hu _)
  · have hle : u ^ (1 + τ) ≤ u ^ (1 + τ₀) :=
      Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
    exact le_add_of_nonneg_of_le hu hle

private lemma tendsto_integral_rpow_one_add_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : α → ℝ} (hh_nonneg : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hh_int : Integrable h μ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hh_pow_int : Integrable (fun x ↦ h x ^ (1 + τ₀)) μ) :
    Tendsto (fun τ : ℝ ↦ ∫ x, h x ^ (1 + τ) ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x, h x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ h x + h x ^ (1 + τ₀)) ?_ ?_
    (hh_int.add hh_pow_int) ?_
  · refine eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) ↦ ?_
    exact (Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable
      hh_int.aestronglyMeasurable
  · have hmem : Ioo (0 : ℝ) τ₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds hτ₀)
    filter_upwards [hmem] with τ hτ
    filter_upwards [hh_nonneg] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
    exact rpow_one_add_le_add_rpow hx hτ.1.le hτ.2.le
  · filter_upwards [hh_nonneg] with x hx
    rcases hx.eq_or_lt with hx0 | hxpos
    · rw [← hx0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      exact (Real.zero_rpow (by linarith)).symm
    · have hcont : ContinuousAt (fun τ : ℝ ↦ h x ^ (1 + τ)) 0 :=
        ((Real.hasStrictDerivAt_const_rpow hxpos (1 + 0)).hasDerivAt.continuousAt).comp
          (continuousAt_const.add continuousAt_id : ContinuousAt (fun τ : ℝ ↦ 1 + τ) 0)
      simpa [Real.rpow_one] using hcont.continuousWithinAt.tendsto

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : α → ℝ} (hh : ∫ x, h x ∂μ = 1) : Integrable h μ := by
  by_contra hni
  rw [integral_undef hni] at hh
  norm_num at hh

/-! ### Empirical and population DPD objectives -/

section Objectives

/-- Empirical DPD objective $H_{n,\tau}(\theta)$ for a parametric density family `f`, tuning
parameter `τ`, sample `X : Fin n → α`, and dominating measure `μ`. At `τ = 0`, it reduces to the
average log-likelihood. -/
noncomputable def empiricalDPDObjective {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Θ → α → ℝ) (τ : ℝ) {n : ℕ} (X : Fin n → α) (θ : Θ) : ℝ :=
  if τ = 0 then (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (f θ (X i))
  else (1 + 1 / τ) * ((1 / (n : ℝ)) * ∑ i : Fin n, (f θ (X i)) ^ τ) -
    ∫ x, (f θ x) ^ (1 + τ) ∂μ - 1 / τ

/-- Definitional unfolding of `empiricalDPDObjective`. -/
theorem empiricalDPDObjective_def {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Θ → α → ℝ) (τ : ℝ) {n : ℕ} (X : Fin n → α) (θ : Θ) :
    empiricalDPDObjective μ f τ X θ =
      if τ = 0 then (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (f θ (X i))
      else (1 + 1 / τ) * ((1 / (n : ℝ)) * ∑ i : Fin n, (f θ (X i)) ^ τ) -
        ∫ x, (f θ x) ^ (1 + τ) ∂μ - 1 / τ := by
  rfl

/-- Evaluation of `empiricalDPDObjective` at `τ = 0`. -/
@[simp]
theorem empiricalDPDObjective_zero {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Θ → α → ℝ) {n : ℕ} (X : Fin n → α) (θ : Θ) :
    empiricalDPDObjective μ f 0 X θ =
      (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (f θ (X i)) := by
  simp [empiricalDPDObjective]

/-- Evaluation of `empiricalDPDObjective` when `τ ≠ 0`. -/
theorem empiricalDPDObjective_ne_zero {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Θ → α → ℝ) {τ : ℝ} (hτ : τ ≠ 0) {n : ℕ} (X : Fin n → α) (θ : Θ) :
    empiricalDPDObjective μ f τ X θ =
      (1 + 1 / τ) * ((1 / (n : ℝ)) * ∑ i : Fin n, (f θ (X i)) ^ τ) -
        ∫ x, (f θ x) ^ (1 + τ) ∂μ - 1 / τ := by
  simp [empiricalDPDObjective, hτ]

/-- Evaluation of `empiricalDPDObjective` when `0 < τ`. -/
@[simp]
theorem empiricalDPDObjective_pos {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Θ → α → ℝ) {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (X : Fin n → α) (θ : Θ) :
    empiricalDPDObjective μ f τ X θ =
      (1 + 1 / τ) * ((1 / (n : ℝ)) * ∑ i : Fin n, (f θ (X i)) ^ τ) -
        ∫ x, (f θ x) ^ (1 + τ) ∂μ - 1 / τ :=
  empiricalDPDObjective_ne_zero μ f hτ.ne' X θ

/-- Normalized empirical DPD minimization criterion corresponding to maximizing
`empiricalDPDObjective` when `τ ≠ 0`. -/
noncomputable def empiricalDPDCriterion {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Θ → α → ℝ) (τ : ℝ) {n : ℕ} (X : Fin n → α) (θ : Θ) : ℝ :=
  ∫ x, (f θ x) ^ (1 + τ) ∂μ - (1 + 1 / τ) * ((1 / (n : ℝ)) * ∑ i : Fin n, (f θ (X i)) ^ τ)

/-- Definitional unfolding of `empiricalDPDCriterion`. -/
theorem empiricalDPDCriterion_def {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Θ → α → ℝ) (τ : ℝ) {n : ℕ} (X : Fin n → α) (θ : Θ) :
    empiricalDPDCriterion μ f τ X θ =
      ∫ x, (f θ x) ^ (1 + τ) ∂μ -
        (1 + 1 / τ) * ((1 / (n : ℝ)) * ∑ i : Fin n, (f θ (X i)) ^ τ) := by
  rfl

/-- Unnormalized empirical expression omitting the `1 / n` factor in front of the sample sum. -/
noncomputable def unnormalizedEmpiricalDPDCriterion {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Θ → α → ℝ) (τ : ℝ) {n : ℕ} (X : Fin n → α) (θ : Θ) : ℝ :=
  ∫ x, (f θ x) ^ (1 + τ) ∂μ - (1 + 1 / τ) * ∑ i : Fin n, (f θ (X i)) ^ τ

/-- Definitional unfolding of `unnormalizedEmpiricalDPDCriterion`. -/
theorem unnormalizedEmpiricalDPDCriterion_def {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Θ → α → ℝ) (τ : ℝ) {n : ℕ} (X : Fin n → α) (θ : Θ) :
    unnormalizedEmpiricalDPDCriterion μ f τ X θ =
      ∫ x, (f θ x) ^ (1 + τ) ∂μ - (1 + 1 / τ) * ∑ i : Fin n, (f θ (X i)) ^ τ := by
  rfl

/-- Exact affine relation between `empiricalDPDObjective` and `empiricalDPDCriterion` for
`τ ≠ 0`. -/
theorem empiricalDPDObjective_eq_neg_empiricalDPDCriterion_sub {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Θ → α → ℝ) {τ : ℝ} (hτ : τ ≠ 0) {n : ℕ} (X : Fin n → α) (θ : Θ) :
    empiricalDPDObjective μ f τ X θ = -empiricalDPDCriterion μ f τ X θ - 1 / τ := by
  rw [empiricalDPDObjective_ne_zero μ f hτ, empiricalDPDCriterion_def]
  ring

/-- Ordering equivalence between `empiricalDPDObjective` and `empiricalDPDCriterion` (`≤`). -/
theorem empiricalDPDObjective_le_iff_empiricalDPDCriterion_le {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Θ → α → ℝ) {τ : ℝ} (hτ : τ ≠ 0) {n : ℕ} (X : Fin n → α)
    (θ₁ θ₂ : Θ) :
    empiricalDPDObjective μ f τ X θ₁ ≤ empiricalDPDObjective μ f τ X θ₂ ↔
      empiricalDPDCriterion μ f τ X θ₂ ≤ empiricalDPDCriterion μ f τ X θ₁ := by
  rw [empiricalDPDObjective_eq_neg_empiricalDPDCriterion_sub μ f hτ,
    empiricalDPDObjective_eq_neg_empiricalDPDCriterion_sub μ f hτ]
  constructor <;> intro h <;> linarith

/-- Strict ordering equivalence between `empiricalDPDObjective` and `empiricalDPDCriterion`
(`<`). -/
theorem empiricalDPDObjective_lt_iff_empiricalDPDCriterion_lt {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Θ → α → ℝ) {τ : ℝ} (hτ : τ ≠ 0) {n : ℕ} (X : Fin n → α)
    (θ₁ θ₂ : Θ) :
    empiricalDPDObjective μ f τ X θ₁ < empiricalDPDObjective μ f τ X θ₂ ↔
      empiricalDPDCriterion μ f τ X θ₂ < empiricalDPDCriterion μ f τ X θ₁ := by
  rw [empiricalDPDObjective_eq_neg_empiricalDPDCriterion_sub μ f hτ,
    empiricalDPDObjective_eq_neg_empiricalDPDCriterion_sub μ f hτ]
  constructor <;> intro h <;> linarith

/-- Maximizing `empiricalDPDObjective` on any parameter set `s` is equivalent to minimizing
`empiricalDPDCriterion` on `s`. -/
theorem isMaxOn_empiricalDPDObjective_iff_isMinOn_empiricalDPDCriterion {α Θ : Type*}
    [MeasurableSpace α] (μ : Measure α) (f : Θ → α → ℝ) {τ : ℝ} (hτ : τ ≠ 0) {n : ℕ}
    (X : Fin n → α) (s : Set Θ) (θ₀ : Θ) :
    IsMaxOn (empiricalDPDObjective μ f τ X) s θ₀ ↔
      IsMinOn (empiricalDPDCriterion μ f τ X) s θ₀ := by
  simp only [isMaxOn_iff, isMinOn_iff]
  refine ⟨fun h θ hθ ↦ ?_, fun h θ hθ ↦ ?_⟩
  · exact (empiricalDPDObjective_le_iff_empiricalDPDCriterion_le μ f hτ X θ θ₀).mp (h θ hθ)
  · exact (empiricalDPDObjective_le_iff_empiricalDPDCriterion_le μ f hτ X θ θ₀).mpr (h θ hθ)

/-- Counterexample showing that omitting the `1 / n` factor in `unnormalizedEmpiricalDPDCriterion`
breaks equivalence with maximizing `empiricalDPDObjective` for `n = 2` and `τ = 1`. -/
theorem unnormalizedEmpiricalDPDCriterion_not_equiv :
    let μ : Measure (Fin 3) := Measure.count
    let f : Bool → Fin 3 → ℝ := fun b ↦
      if b then ![1 / 4, 7 / 10, 1 / 20] else ![1 / 5, 2 / 5, 2 / 5]
    let X : Fin 2 → Fin 3 := fun _ ↦ 0
    (∀ θ x, 0 < f θ x) ∧ (∀ θ, ∫ x, f θ x ∂μ = 1) ∧
      empiricalDPDObjective μ f 1 X true < empiricalDPDObjective μ f 1 X false ∧
      unnormalizedEmpiricalDPDCriterion μ f 1 X true <
        unnormalizedEmpiricalDPDCriterion μ f 1 X false := by
  intro μ f X
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ x
    cases θ <;> fin_cases x <;> norm_num [f]
  · intro θ
    cases θ <;> simp only [μ, integral_count, Fin.sum_univ_three, f] <;> norm_num
  · simp only [empiricalDPDObjective_pos μ f one_pos, μ, integral_count, Fin.sum_univ_three,
      Fin.sum_univ_two, f, X]
    norm_num [Real.rpow_two]
  · simp only [unnormalizedEmpiricalDPDCriterion_def, μ, integral_count, Fin.sum_univ_three,
      Fin.sum_univ_two, f, X]
    norm_num [Real.rpow_two]

/-- Right-hand limit of `empiricalDPDObjective μ f τ X θ` as `τ → 0⁺` equals the average
log-likelihood `empiricalDPDObjective μ f 0 X θ`. -/
theorem tendsto_empiricalDPDObjective_zero {α Θ : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : Θ → α → ℝ} {n : ℕ} (hn : 0 < n) (X : Fin n → α) (θ : Θ)
    (hX : ∀ i, 0 < f θ (X i))
    (hf_nonneg : ∀ᵐ x ∂μ, 0 ≤ f θ x)
    (hf_density : ∫ x, f θ x ∂μ = 1)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hf_int : Integrable (fun x ↦ f θ x ^ (1 + τ₀)) μ) :
    Tendsto (fun τ ↦ empiricalDPDObjective μ f τ X θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (empiricalDPDObjective μ f 0 X θ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hA : Tendsto (fun τ : ℝ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, f θ (X i) ^ τ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hsum : Tendsto (fun τ : ℝ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, f θ (X i) ^ τ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / (n : ℝ)) * ∑ _i : Fin n, (1 : ℝ))) :=
      tendsto_const_nhds.mul
        (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_rpow_nhdsGT_zero (hX i))
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn0] using hsum
  have hS : Tendsto
      (fun τ : ℝ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, (f θ (X i) ^ τ - 1) / τ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (f θ (X i)))) :=
    tendsto_const_nhds.mul
      (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_rpow_sub_one_div_zero (hX i))
  have hI : Tendsto (fun τ : ℝ ↦ ∫ x, f θ x ^ (1 + τ) ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    conv_rhs => rw [← hf_density]
    exact tendsto_integral_rpow_one_add_zero hf_nonneg
      (integrable_of_integral_eq_one hf_density) hτ₀ hf_int
  have hcomb : Tendsto
      (fun τ : ℝ ↦ ((1 / (n : ℝ)) * ∑ i : Fin n, f θ (X i) ^ τ) +
        ((1 / (n : ℝ)) * ∑ i : Fin n, (f θ (X i) ^ τ - 1) / τ) -
        ∫ x, f θ x ^ (1 + τ) ∂μ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 + (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (f θ (X i)) - 1)) :=
    (hA.add hS).sub hI
  have hval : 1 + (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (f θ (X i)) - 1 =
      empiricalDPDObjective μ f 0 X θ := by
    rw [empiricalDPDObjective_zero]
    ring
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [empiricalDPDObjective_pos μ f hτ]
  have hsum_sub :
      (1 / (n : ℝ)) * ∑ i : Fin n, (f θ (X i) ^ τ - 1) / τ =
        ((1 / (n : ℝ)) * ∑ i : Fin n, f θ (X i) ^ τ - 1) / τ := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  rw [hsum_sub]
  field_simp
  ring

/-- Population DPD objective functional $H_{\tau}(\theta)$ relative to a true density `g`, model
family `f`, dominating measure `μ`, and tuning parameter `τ`. -/
noncomputable def populationDPDObjective {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (f : Θ → α → ℝ) (τ : ℝ) (θ : Θ) : ℝ :=
  if τ = 0 then ∫ x, g x * Real.log (f θ x) ∂μ
  else (1 + 1 / τ) * ∫ x, (f θ x) ^ τ * g x ∂μ - ∫ x, (f θ x) ^ (1 + τ) ∂μ - 1 / τ

/-- Definitional unfolding of `populationDPDObjective`. -/
theorem populationDPDObjective_def {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (f : Θ → α → ℝ) (τ : ℝ) (θ : Θ) :
    populationDPDObjective μ g f τ θ =
      if τ = 0 then ∫ x, g x * Real.log (f θ x) ∂μ
      else (1 + 1 / τ) * ∫ x, (f θ x) ^ τ * g x ∂μ - ∫ x, (f θ x) ^ (1 + τ) ∂μ - 1 / τ := by
  rfl

/-- Evaluation of `populationDPDObjective` at `τ = 0`. -/
@[simp]
theorem populationDPDObjective_zero {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (f : Θ → α → ℝ) (θ : Θ) :
    populationDPDObjective μ g f 0 θ = ∫ x, g x * Real.log (f θ x) ∂μ := by
  simp [populationDPDObjective]

/-- Evaluation of `populationDPDObjective` when `τ ≠ 0`. -/
theorem populationDPDObjective_ne_zero {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (f : Θ → α → ℝ) {τ : ℝ} (hτ : τ ≠ 0) (θ : Θ) :
    populationDPDObjective μ g f τ θ =
      (1 + 1 / τ) * ∫ x, (f θ x) ^ τ * g x ∂μ - ∫ x, (f θ x) ^ (1 + τ) ∂μ - 1 / τ := by
  simp [populationDPDObjective, hτ]

/-- Evaluation of `populationDPDObjective` when `0 < τ`. -/
@[simp]
theorem populationDPDObjective_pos {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (f : Θ → α → ℝ) {τ : ℝ} (hτ : 0 < τ) (θ : Θ) :
    populationDPDObjective μ g f τ θ =
      (1 + 1 / τ) * ∫ x, (f θ x) ^ τ * g x ∂μ - ∫ x, (f θ x) ^ (1 + τ) ∂μ - 1 / τ :=
  populationDPDObjective_ne_zero μ g f hτ.ne' θ

/-- Population DPD minimization criterion obtained by dropping the parameter-independent term
`(1 / τ) * ∫ x, g x ^ (1 + τ) ∂μ` from `densityPowerDivergence μ τ g (f θ)`. -/
noncomputable def populationDPDCriterion {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (f : Θ → α → ℝ) (τ : ℝ) (θ : Θ) : ℝ :=
  ∫ x, ((f θ x) ^ (1 + τ) - (1 + 1 / τ) * (f θ x) ^ τ * g x) ∂μ

/-- Definitional unfolding of `populationDPDCriterion`. -/
theorem populationDPDCriterion_def {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (f : Θ → α → ℝ) (τ : ℝ) (θ : Θ) :
    populationDPDCriterion μ g f τ θ =
      ∫ x, ((f θ x) ^ (1 + τ) - (1 + 1 / τ) * (f θ x) ^ τ * g x) ∂μ := by
  rfl

/-- Exact relation between `populationDPDObjective` and `populationDPDCriterion` for `τ ≠ 0`. -/
theorem populationDPDObjective_eq_neg_populationDPDCriterion_sub {α Θ : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {f : Θ → α → ℝ} {τ : ℝ} (hτ : τ ≠ 0) (θ : Θ)
    (hf1 : Integrable (fun x ↦ f θ x ^ (1 + τ)) μ)
    (hfg : Integrable (fun x ↦ f θ x ^ τ * g x) μ) :
    populationDPDObjective μ g f τ θ = -populationDPDCriterion μ g f τ θ - 1 / τ := by
  have heq : (fun x ↦ f θ x ^ (1 + τ) - (1 + 1 / τ) * f θ x ^ τ * g x) =
      fun x ↦ f θ x ^ (1 + τ) - (1 + 1 / τ) * (f θ x ^ τ * g x) := by
    ext x
    ring
  rw [populationDPDObjective_ne_zero μ g f hτ, populationDPDCriterion_def, heq,
    integral_sub hf1 (hfg.const_mul (1 + 1 / τ)), integral_const_mul]
  ring

/-- Decomposition of `densityPowerDivergence μ τ g (f θ)` into `populationDPDCriterion` plus the
parameter-independent term `(1 / τ) * ∫ x, g x ^ (1 + τ) ∂μ`. -/
theorem densityPowerDivergence_eq_populationDPDCriterion_add {α Θ : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {f : Θ → α → ℝ} {τ : ℝ} (hτ : τ ≠ 0) (θ : Θ)
    (hf1 : Integrable (fun x ↦ f θ x ^ (1 + τ)) μ)
    (hfg : Integrable (fun x ↦ f θ x ^ τ * g x) μ)
    (hg1 : Integrable (fun x ↦ g x ^ (1 + τ)) μ) :
    densityPowerDivergence μ τ g (f θ) =
      populationDPDCriterion μ g f τ θ + (1 / τ) * ∫ x, g x ^ (1 + τ) ∂μ := by
  have heq : (fun x ↦ dpdKernel τ (f θ x) (g x)) =
      fun x ↦ (f θ x ^ (1 + τ) - (1 + 1 / τ) * f θ x ^ τ * g x) + (1 / τ) * g x ^ (1 + τ) := by
    ext x
    rw [dpdKernel_ne_zero hτ]
  have hcrit : Integrable (fun x ↦ f θ x ^ (1 + τ) - (1 + 1 / τ) * f θ x ^ τ * g x) μ := by
    have hmul : (fun x ↦ f θ x ^ (1 + τ) - (1 + 1 / τ) * f θ x ^ τ * g x) =
        fun x ↦ f θ x ^ (1 + τ) - (1 + 1 / τ) * (f θ x ^ τ * g x) := by
      ext x
      ring
    rw [hmul]
    exact hf1.sub (hfg.const_mul (1 + 1 / τ))
  rw [densityPowerDivergence_def, heq, integral_add hcrit (hg1.const_mul (1 / τ)),
    integral_const_mul, populationDPDCriterion_def]

/-- Relation between `populationDPDObjective μ g f τ θ` and `densityPowerDivergence μ τ g (f θ)`
for `τ ≠ 0`. -/
theorem populationDPDObjective_eq_sub_densityPowerDivergence {α Θ : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {f : Θ → α → ℝ} {τ : ℝ} (hτ : τ ≠ 0) (θ : Θ)
    (hf1 : Integrable (fun x ↦ f θ x ^ (1 + τ)) μ)
    (hfg : Integrable (fun x ↦ f θ x ^ τ * g x) μ)
    (hg1 : Integrable (fun x ↦ g x ^ (1 + τ)) μ) :
    populationDPDObjective μ g f τ θ =
      (1 / τ) * ∫ x, g x ^ (1 + τ) ∂μ - 1 / τ - densityPowerDivergence μ τ g (f θ) := by
  rw [populationDPDObjective_eq_neg_populationDPDCriterion_sub hτ θ hf1 hfg,
    densityPowerDivergence_eq_populationDPDCriterion_add hτ θ hf1 hfg hg1]
  ring

/-- On any parameter set `s` where the constituent integrals are integrable, maximizing
`populationDPDObjective μ g f τ` is equivalent to minimizing
`fun θ ↦ densityPowerDivergence μ τ g (f θ)`. -/
theorem isMaxOn_populationDPDObjective_iff_isMinOn_densityPowerDivergence {α Θ : Type*}
    [MeasurableSpace α] {μ : Measure α} {g : α → ℝ} {f : Θ → α → ℝ} {τ : ℝ} (hτ : τ ≠ 0)
    (s : Set Θ) (θ₀ : Θ) (hθ₀ : θ₀ ∈ s)
    (hf1 : ∀ θ ∈ s, Integrable (fun x ↦ f θ x ^ (1 + τ)) μ)
    (hfg : ∀ θ ∈ s, Integrable (fun x ↦ f θ x ^ τ * g x) μ)
    (hg1 : Integrable (fun x ↦ g x ^ (1 + τ)) μ) :
    IsMaxOn (populationDPDObjective μ g f τ) s θ₀ ↔
      IsMinOn (fun θ ↦ densityPowerDivergence μ τ g (f θ)) s θ₀ := by
  simp only [isMaxOn_iff, isMinOn_iff]
  constructor <;> intro h θ hθ
  · have h1 := populationDPDObjective_eq_sub_densityPowerDivergence hτ θ (hf1 θ hθ) (hfg θ hθ) hg1
    have h0 := populationDPDObjective_eq_sub_densityPowerDivergence hτ θ₀
      (hf1 θ₀ hθ₀) (hfg θ₀ hθ₀) hg1
    linarith [h θ hθ]
  · have h1 := populationDPDObjective_eq_sub_densityPowerDivergence hτ θ (hf1 θ hθ) (hfg θ hθ) hg1
    have h0 := populationDPDObjective_eq_sub_densityPowerDivergence hτ θ₀
      (hf1 θ₀ hθ₀) (hfg θ₀ hθ₀) hg1
    linarith [h θ hθ]

/-- At the true density `g = f θ₀`, `populationDPDObjective` at `θ` equals its value at `θ₀` minus
`densityPowerDivergence μ τ (f θ₀) (f θ)`. -/
theorem populationDPDObjective_eq_self_sub_densityPowerDivergence {α Θ : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : Θ → α → ℝ} {τ : ℝ} (hτ : 0 < τ) {θ₀ θ : Θ}
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f θ₀ x)
    (hint₁ : Integrable (fun x ↦ f θ x ^ (1 + τ)) μ)
    (hint₂ : Integrable (fun x ↦ f θ x ^ τ * f θ₀ x) μ)
    (hint₃ : Integrable (fun x ↦ f θ₀ x ^ (1 + τ)) μ) :
    populationDPDObjective μ (f θ₀) f τ θ =
      populationDPDObjective μ (f θ₀) f τ θ₀ - densityPowerDivergence μ τ (f θ₀) (f θ) := by
  have hcongr : (fun x ↦ f θ₀ x ^ τ * f θ₀ x) =ᵐ[μ] (fun x ↦ f θ₀ x ^ (1 + τ)) := by
    filter_upwards [hf₀] with x hx
    rw [← Real.rpow_add_one' hx (by linarith : τ + 1 ≠ 0), add_comm τ 1]
  have hself : populationDPDObjective μ (f θ₀) f τ θ₀ =
      (1 / τ) * ∫ x, f θ₀ x ^ (1 + τ) ∂μ - 1 / τ := by
    rw [populationDPDObjective_pos μ (f θ₀) f hτ, integral_congr_ae hcongr]
    ring
  rw [populationDPDObjective_eq_sub_densityPowerDivergence hτ.ne' θ hint₁ hint₂ hint₃, hself]

/-- Population DPD optimality for `0 < τ`: the population objective at any `θ` is bounded above by
its value at the true parameter `θ₀`. -/
theorem populationDPDObjective_le_self {α Θ : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Θ → α → ℝ} {τ : ℝ} (hτ : 0 < τ) {θ₀ θ : Θ}
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f θ₀ x) (hf : ∀ᵐ x ∂μ, 0 ≤ f θ x)
    (hint₁ : Integrable (fun x ↦ f θ x ^ (1 + τ)) μ)
    (hint₂ : Integrable (fun x ↦ f θ x ^ τ * f θ₀ x) μ)
    (hint₃ : Integrable (fun x ↦ f θ₀ x ^ (1 + τ)) μ) :
    populationDPDObjective μ (f θ₀) f τ θ ≤ populationDPDObjective μ (f θ₀) f τ θ₀ := by
  rw [populationDPDObjective_eq_self_sub_densityPowerDivergence hτ hf₀ hint₁ hint₂ hint₃]
  have hint_ker := integrable_dpdKernel_of_integrable hτ.ne' hint₁ hint₂ hint₃
  have hnonneg := densityPowerDivergence_nonneg hτ hf₀ hf hint_ker
  linarith

/-- Strict population DPD optimality for `0 < τ`: when `f θ` and `f θ₀` are not `μ`-a.e. equal,
the population objective at `θ` is strictly less than at `θ₀`. -/
theorem populationDPDObjective_lt_self {α Θ : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Θ → α → ℝ} {τ : ℝ} (hτ : 0 < τ) {θ₀ θ : Θ}
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f θ₀ x) (hf : ∀ᵐ x ∂μ, 0 ≤ f θ x)
    (hint₁ : Integrable (fun x ↦ f θ x ^ (1 + τ)) μ)
    (hint₂ : Integrable (fun x ↦ f θ x ^ τ * f θ₀ x) μ)
    (hint₃ : Integrable (fun x ↦ f θ₀ x ^ (1 + τ)) μ)
    (hne : ¬ f θ =ᵐ[μ] f θ₀) :
    populationDPDObjective μ (f θ₀) f τ θ < populationDPDObjective μ (f θ₀) f τ θ₀ := by
  rw [populationDPDObjective_eq_self_sub_densityPowerDivergence hτ hf₀ hint₁ hint₂ hint₃]
  have hint_ker := integrable_dpdKernel_of_integrable hτ.ne' hint₁ hint₂ hint₃
  have hnonneg := densityPowerDivergence_nonneg hτ hf₀ hf hint_ker
  have hne0 : densityPowerDivergence μ τ (f θ₀) (f θ) ≠ 0 := by
    intro h0
    exact hne ((densityPowerDivergence_eq_zero_iff hτ hf₀ hf hint_ker).mp h0)
  have hpos : 0 < densityPowerDivergence μ τ (f θ₀) (f θ) := lt_of_le_of_ne hnonneg hne0.symm
  linarith

/-- Equality characterization for population DPD optimality when `0 < τ`: `θ` achieves the same
objective value as `θ₀` if and only if `f θ =ᵐ[μ] f θ₀`. -/
theorem populationDPDObjective_eq_self_iff {α Θ : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Θ → α → ℝ} {τ : ℝ} (hτ : 0 < τ) {θ₀ θ : Θ}
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f θ₀ x) (hf : ∀ᵐ x ∂μ, 0 ≤ f θ x)
    (hint₁ : Integrable (fun x ↦ f θ x ^ (1 + τ)) μ)
    (hint₂ : Integrable (fun x ↦ f θ x ^ τ * f θ₀ x) μ)
    (hint₃ : Integrable (fun x ↦ f θ₀ x ^ (1 + τ)) μ) :
    populationDPDObjective μ (f θ₀) f τ θ = populationDPDObjective μ (f θ₀) f τ θ₀ ↔
      f θ =ᵐ[μ] f θ₀ := by
  rw [populationDPDObjective_eq_self_sub_densityPowerDivergence hτ hf₀ hint₁ hint₂ hint₃,
    sub_eq_self]
  have hint_ker := integrable_dpdKernel_of_integrable hτ.ne' hint₁ hint₂ hint₃
  exact densityPowerDivergence_eq_zero_iff hτ hf₀ hf hint_ker

private lemma populationDPDObjective_zero_self_sub_eq_dpd {α Θ : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : Θ → α → ℝ} {θ₀ θ : Θ}
    (hf₀_pos : ∀ᵐ x ∂μ, 0 < f θ₀ x) (hf_pos : ∀ᵐ x ∂μ, 0 < f θ x)
    (hf₀_int : ∫ x, f θ₀ x ∂μ = 1) (hf_int : ∫ x, f θ x ∂μ = 1)
    (hint₀ : Integrable (fun x ↦ f θ₀ x * Real.log (f θ₀ x)) μ)
    (hint : Integrable (fun x ↦ f θ₀ x * Real.log (f θ x)) μ) :
    Integrable (fun x ↦ dpdKernel 0 (f θ x) (f θ₀ x)) μ ∧
      populationDPDObjective μ (f θ₀) f 0 θ₀ - populationDPDObjective μ (f θ₀) f 0 θ =
        densityPowerDivergence μ 0 (f θ₀) (f θ) := by
  have h1 : Integrable (f θ₀) μ := integrable_of_integral_eq_one hf₀_int
  have h2 : Integrable (f θ) μ := integrable_of_integral_eq_one hf_int
  have hae : (fun x ↦ f θ₀ x * Real.log (f θ₀ x) - f θ₀ x * Real.log (f θ x)) =ᵐ[μ]
      (fun x ↦ f θ₀ x * Real.log (f θ₀ x / f θ x)) := by
    filter_upwards [hf₀_pos, hf_pos] with x hx₀ hx
    rw [Real.log_div hx₀.ne' hx.ne']
    ring
  have hkl_int : Integrable (fun x ↦ f θ₀ x * Real.log (f θ₀ x / f θ x)) μ :=
    (hint₀.sub hint).congr hae
  have hker_int : Integrable (fun x ↦ dpdKernel 0 (f θ x) (f θ₀ x)) μ := by
    simp_rw [dpdKernel_zero]
    exact (hkl_int.sub h1).add h2
  refine ⟨hker_int, ?_⟩
  rw [populationDPDObjective_zero, populationDPDObjective_zero, ← integral_sub hint₀ hint,
    integral_congr_ae hae, densityPowerDivergence_zero_eq_kl hf₀_int hf_int]

/-- Population DPD optimality at `τ = 0` (maximum likelihood / KL optimality): for a.e. positive
densities integrating to `1`, the expected log-likelihood at `θ` is at most that at `θ₀`. -/
theorem populationDPDObjective_zero_le_self {α Θ : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : Θ → α → ℝ} {θ₀ θ : Θ}
    (hf₀_pos : ∀ᵐ x ∂μ, 0 < f θ₀ x) (hf_pos : ∀ᵐ x ∂μ, 0 < f θ x)
    (hf₀_int : ∫ x, f θ₀ x ∂μ = 1) (hf_int : ∫ x, f θ x ∂μ = 1)
    (hint₀ : Integrable (fun x ↦ f θ₀ x * Real.log (f θ₀ x)) μ)
    (hint : Integrable (fun x ↦ f θ₀ x * Real.log (f θ x)) μ) :
    populationDPDObjective μ (f θ₀) f 0 θ ≤ populationDPDObjective μ (f θ₀) f 0 θ₀ := by
  obtain ⟨hker_int, hsub⟩ :=
    populationDPDObjective_zero_self_sub_eq_dpd hf₀_pos hf_pos hf₀_int hf_int hint₀ hint
  have hnonneg := densityPowerDivergence_zero_nonneg hf₀_pos hf_pos hker_int
  linarith

/-- Strict population DPD optimality at `τ = 0`: when `f θ` and `f θ₀` are not `μ`-a.e. equal,
the expected log-likelihood at `θ` is strictly less than at `θ₀`. -/
theorem populationDPDObjective_zero_lt_self {α Θ : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : Θ → α → ℝ} {θ₀ θ : Θ}
    (hf₀_pos : ∀ᵐ x ∂μ, 0 < f θ₀ x) (hf_pos : ∀ᵐ x ∂μ, 0 < f θ x)
    (hf₀_int : ∫ x, f θ₀ x ∂μ = 1) (hf_int : ∫ x, f θ x ∂μ = 1)
    (hint₀ : Integrable (fun x ↦ f θ₀ x * Real.log (f θ₀ x)) μ)
    (hint : Integrable (fun x ↦ f θ₀ x * Real.log (f θ x)) μ)
    (hne : ¬ f θ =ᵐ[μ] f θ₀) :
    populationDPDObjective μ (f θ₀) f 0 θ < populationDPDObjective μ (f θ₀) f 0 θ₀ := by
  obtain ⟨hker_int, hsub⟩ :=
    populationDPDObjective_zero_self_sub_eq_dpd hf₀_pos hf_pos hf₀_int hf_int hint₀ hint
  have hnonneg := densityPowerDivergence_zero_nonneg hf₀_pos hf_pos hker_int
  have hne0 : densityPowerDivergence μ 0 (f θ₀) (f θ) ≠ 0 := by
    intro h0
    exact hne ((densityPowerDivergence_zero_eq_zero_iff hf₀_pos hf_pos hker_int).mp h0)
  have hpos : 0 < densityPowerDivergence μ 0 (f θ₀) (f θ) := lt_of_le_of_ne hnonneg hne0.symm
  linarith

end Objectives

end Papers.arxiv_2503_14447

end
