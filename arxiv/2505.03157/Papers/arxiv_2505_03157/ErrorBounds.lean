module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Papers.arxiv_2505_03157.LyapunovExcursion

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Regenerative Ratio Bounds, Pointwise Error Bound, and Theorem 2

Formalizes the unnumbered lower-bound inequalities (`lines 328–342`), stationary expectation
representation `(9)` (`\eqref{eq27}`), ratio brackets `(10)` (`\eqref{eq28}`) and `(11)`–`(12)`
(`\eqref{eq29}`, `\eqref{eq210}`), pointwise error bound `(22)` (`\eqref{eq220}`), and the
`r`-weighted total variation distance bound (`ProbabilityTheory.weightedTVDist`) Theorem 2
(`\label{thm2}`) together with Remark 3 from Section 2 (`lines 310–349` and `452–503`) of
`main.tex` (`arXiv:2505.03157`).

## Main declarations

* `Papers.«arxiv-2505.03157».kappaLower_nonneg`,
  `Papers.«arxiv-2505.03157».kappaLowerTime_pos`,
  `Papers.«arxiv-2505.03157».kappaDelta₁_nonneg`,
  `Papers.«arxiv-2505.03157».kappaDelta₂_nonneg`,
  `Papers.«arxiv-2505.03157».kappaLower_le_cycleCost`,
  `Papers.«arxiv-2505.03157».kappaLowerTime_le_meanReturnTime`: unnumbered lower-bound
  inequalities (`lines 328–342`) and sign/monotonicity API for `kappaLower`, `kappaDelta₁`,
  `kappaDelta₂`, `kappaUpper`, and `kappaUpperTime`.
* `Papers.«arxiv-2505.03157».eq27_stationary_expectation_ennreal`,
  `Papers.«arxiv-2505.03157».summable_stationary_mul_cost`,
  `Papers.«arxiv-2505.03157».eq27_stationary_expectation_real`: stationary expectation taboo
  representations `(9)` (`\eqref{eq27}`).
* `Papers.«arxiv-2505.03157».eq28_stationary_expectation_bounds`,
  `Papers.«arxiv-2505.03157».truncMeasure_expectation_eq_ratio`,
  `Papers.«arxiv-2505.03157».eq29_truncExpectation_bounds`,
  `Papers.«arxiv-2505.03157».eq210_abs_sub_le`: upper/lower brackets `(10)`, `(11)`, and `(12)`.
* `Papers.«arxiv-2505.03157».kappa_gap_eq_errorRatioBound`,
  `Papers.«arxiv-2505.03157».eq220_pointwise_error_bound`,
  `Papers.«arxiv-2505.03157».eq220_pointwise_error_bound_of_ext_zero`: equation `(22)`
  (`\eqref{eq220}`) and its unadjusted specialization when `h₁(z) = h₂(z) = 0`.
* `Papers.«arxiv-2505.03157».weightedTVDist_le_two_mul_sSup_nonneg`,
  `Papers.«arxiv-2505.03157».thm2_weightedTVDist_bound`,
  `Papers.«arxiv-2505.03157».thm2_weightedTVDist_bound_of_ext_zero`,
  `Papers.«arxiv-2505.03157».thm2_weightedTVDist_bound_same_lyapunov`: Theorem 2 (`\label{thm2}`)
  on `ProbabilityTheory.weightedTVDist` and Remark 3.

## Source correspondence

* Section 2 (`lines 310–349` and `452–503`), equations `(9)`–`(12)`
  (`\eqref{eq27}`–`\eqref{eq210}`), unnumbered lower bounds (`lines 328–342`), `(22)`
  (`\eqref{eq220}`), Theorem 2 (`\label{thm2}`), and Remark 3 (`lines 502–503`) of
  `main.tex` (`arXiv:2505.03157`).

## Formalization notes

* In `lines 454–461` (`\eqref{eq220}`) and `lines 496–500` (`\label{thm2}`), the direct
  exterior-exit contribution from `z` into `Aᶜ` (`h₁(z)` and `h₂(z)`) is omitted from `Δ₁` and
  `Δ₂` when `P(z, Aᶜ) > 0`. `eq220_pointwise_error_bound` and `thm2_weightedTVDist_bound`
  establish the universally valid bounds using `kappaDelta₁` and `kappaDelta₂`, while
  `eq220_pointwise_error_bound_of_ext_zero` and `thm2_weightedTVDist_bound_of_ext_zero`
  recover the paper's exact displayed formulas whenever `h₁(z) = h₂(z) = 0`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2505_03157

section LowerAndSignAPI

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
variable (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]

/-- Nonnegativity of `kappaLower κ z hA r` for a `Measure.count`-irreducible Markov kernel `κ`
on a `[MeasurableSingletonClass S]` space when `A` is finite, `z ∈ A`, and `0 ≤ r x` on `A`. -/
theorem kappaLower_nonneg (z : S) {A : Set S} (hA : A.Finite) (hzA : z ∈ A)
    {r : S → ℝ} (hr : ∀ x ∈ A, 0 ≤ r x) : 0 ≤ kappaLower κ z hA r := by
  rw [kappaLower_def]
  exact add_nonneg (hr z hzA)
    (truncNuInvMul_nonneg κ z hA (truncInv_nonneg κ z hA) fun x ↦ hr x.1 x.2.1)

/-- Monotonicity of `kappaLower κ z hA` for a `Measure.count`-irreducible Markov kernel `κ` on a
`[MeasurableSingletonClass S]` space, finite `A` with `z ∈ A`, and `u ≤ v` on `A`. -/
theorem kappaLower_mono (z : S) {A : Set S} (hA : A.Finite) (hzA : z ∈ A)
    {u v : S → ℝ} (huv : ∀ x ∈ A, u x ≤ v x) :
    kappaLower κ z hA u ≤ kappaLower κ z hA v := by
  rw [kappaLower_def, kappaLower_def]
  exact add_le_add (huv z hzA)
    (truncNuInvMul_mono κ z hA (truncInv_nonneg κ z hA) fun x ↦ huv x.1 x.2.1)

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A`, `1 ≤ kappaLowerTime κ z hA`. -/
theorem kappaLowerTime_ge_one (z : S) {A : Set S} (hA : A.Finite) :
    1 ≤ kappaLowerTime κ z hA := by
  rw [kappaLowerTime_eq_truncDenom]
  exact truncDenom_ge_one κ z hA

/-- Strict positivity of `kappaLowerTime κ z hA` for a `Measure.count`-irreducible Markov kernel
`κ` on a `[MeasurableSingletonClass S]` space and finite `A`. -/
theorem kappaLowerTime_pos (z : S) {A : Set S} (hA : A.Finite) :
    0 < kappaLowerTime κ z hA := by
  rw [kappaLowerTime_eq_truncDenom]
  exact truncDenom_pos κ z hA

/-- Nonnegativity of `kappaDelta₁ κ z hA K r h₁` for a `Measure.count`-irreducible Markov kernel
`κ` on a `[MeasurableSingletonClass S]` space when `A` is finite, `0 < truncDelta κ z hA K`,
`0 ≤ h₁ z`, and `∀ x ∈ A, 0 ≤ h₁ x`. -/
theorem kappaDelta₁_nonneg (z : S) {A K : Set S} (hA : A.Finite)
    (hδ : 0 < truncDelta κ z hA K) (r : S → ℝ) {h₁ : S → ℝ}
    (hh₁z : 0 ≤ h₁ z) (hh₁ : ∀ x ∈ A, 0 ≤ h₁ x) :
    0 ≤ kappaDelta₁ κ z hA K r h₁ := by
  rw [kappaDelta₁_def]
  have h1b : 0 ≤ 1 - truncBeta κ z hA := sub_nonneg.mpr (truncBeta_le_one κ z hA)
  have hnu : 0 ≤ truncNuInvMul κ z hA (truncRestrict z A h₁) :=
    truncNuInvMul_nonneg κ z hA (truncInv_nonneg κ z hA) fun x ↦ hh₁ x.1 x.2.1
  have hnorm : 0 ≤ kPrimeNorm z A K (truncInvMulVec κ z hA fun x ↦ r x.1 + h₁ x.1) :=
    kPrimeNorm_nonneg z A K _
  exact add_nonneg (add_nonneg hh₁z hnu) (mul_nonneg (div_nonneg h1b hδ.le) hnorm)

/-- Nonnegativity of `kappaDelta₂ κ z hA K h₂` for a `Measure.count`-irreducible Markov kernel
`κ` on a `[MeasurableSingletonClass S]` space when `A` is finite, `0 < truncDelta κ z hA K`,
`0 ≤ h₂ z`, and `∀ x ∈ A, 0 ≤ h₂ x`. -/
theorem kappaDelta₂_nonneg (z : S) {A K : Set S} (hA : A.Finite)
    (hδ : 0 < truncDelta κ z hA K) {h₂ : S → ℝ}
    (hh₂z : 0 ≤ h₂ z) (hh₂ : ∀ x ∈ A, 0 ≤ h₂ x) :
    0 ≤ kappaDelta₂ κ z hA K h₂ := by
  rw [kappaDelta₂_def]
  exact kappaDelta₁_nonneg κ z hA hδ (fun _ ↦ 1) hh₂z hh₂

/-- Monotonicity of `kappaDelta₁ κ z hA K · h₁` for a `Measure.count`-irreducible Markov kernel
`κ` on a `[MeasurableSingletonClass S]` space when `A` is finite, `0 < truncDelta κ z hA K`, and
`0 ≤ u ≤ v`, `0 ≤ h₁` hold on `A`. -/
theorem kappaDelta₁_mono_cost (z : S) {A K : Set S} (hA : A.Finite)
    (hδ : 0 < truncDelta κ z hA K) {u v h₁ : S → ℝ}
    (hu : ∀ x ∈ A, 0 ≤ u x) (huv : ∀ x ∈ A, u x ≤ v x) (hh₁ : ∀ x ∈ A, 0 ≤ h₁ x) :
    kappaDelta₁ κ z hA K u h₁ ≤ kappaDelta₁ κ z hA K v h₁ := by
  rw [kappaDelta₁_def, kappaDelta₁_def]
  have h1b : 0 ≤ 1 - truncBeta κ z hA := sub_nonneg.mpr (truncBeta_le_one κ z hA)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (div_nonneg h1b hδ.le))
  refine kPrimeNorm_mono z hA ?_ ?_
  · intro x
    exact truncInvMulVec_nonneg κ z hA (truncInv_nonneg κ z hA)
      (fun y ↦ add_nonneg (hu y.1 y.2.1) (hh₁ y.1 y.2.1)) x
  · intro x
    exact truncInvMulVec_mono κ z hA (truncInv_nonneg κ z hA)
      (fun y ↦ add_le_add (huv y.1 y.2.1) le_rfl) x

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space, finite `A`, `0 < truncDelta κ z hA K`, `0 ≤ h₁ z`, and `∀ x ∈ A, 0 ≤ h₁ x`, we have
`kappaLower κ z hA r ≤ kappaUpper κ z hA K r h₁`. -/
theorem kappaLower_le_kappaUpper (z : S) {A K : Set S} (hA : A.Finite)
    (hδ : 0 < truncDelta κ z hA K) {r h₁ : S → ℝ}
    (hh₁z : 0 ≤ h₁ z) (hh₁ : ∀ x ∈ A, 0 ≤ h₁ x) :
    kappaLower κ z hA r ≤ kappaUpper κ z hA K r h₁ := by
  rw [kappaUpper_def]
  exact le_add_of_nonneg_right (kappaDelta₁_nonneg κ z hA hδ r hh₁z hh₁)

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space, finite `A` with `z ∈ A`, `0 < truncDelta κ z hA K`, and `0 ≤ r`, `0 ≤ h₁` on `A`,
`0 ≤ kappaUpper κ z hA K r h₁`. -/
theorem kappaUpper_nonneg (z : S) {A K : Set S} (hA : A.Finite) (hzA : z ∈ A)
    (hδ : 0 < truncDelta κ z hA K) {r h₁ : S → ℝ}
    (hr : ∀ x ∈ A, 0 ≤ r x) (hh₁ : ∀ x ∈ A, 0 ≤ h₁ x) :
    0 ≤ kappaUpper κ z hA K r h₁ :=
  (kappaLower_nonneg κ z hA hzA hr).trans
    (kappaLower_le_kappaUpper κ z hA hδ (hh₁ z hzA) hh₁)

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space, finite `A`, `0 < truncDelta κ z hA K`, `0 ≤ h₂ z`, and `∀ x ∈ A, 0 ≤ h₂ x`, we have
`kappaLowerTime κ z hA ≤ kappaUpperTime κ z hA K h₂`. -/
theorem kappaLowerTime_le_kappaUpperTime (z : S) {A K : Set S} (hA : A.Finite)
    (hδ : 0 < truncDelta κ z hA K) {h₂ : S → ℝ}
    (hh₂z : 0 ≤ h₂ z) (hh₂ : ∀ x ∈ A, 0 ≤ h₂ x) :
    kappaLowerTime κ z hA ≤ kappaUpperTime κ z hA K h₂ := by
  rw [kappaUpperTime_def]
  exact le_add_of_nonneg_right (kappaDelta₂_nonneg κ z hA hδ hh₂z hh₂)

/-- Strict positivity of `kappaUpperTime κ z hA K h₂` for a `Measure.count`-irreducible Markov
kernel `κ` on a `[MeasurableSingletonClass S]` space when `A` is finite,
`0 < truncDelta κ z hA K`, `0 ≤ h₂ z`, and `∀ x ∈ A, 0 ≤ h₂ x`. -/
theorem kappaUpperTime_pos (z : S) {A K : Set S} (hA : A.Finite)
    (hδ : 0 < truncDelta κ z hA K) {h₂ : S → ℝ}
    (hh₂z : 0 ≤ h₂ z) (hh₂ : ∀ x ∈ A, 0 ≤ h₂ x) :
    0 < kappaUpperTime κ z hA K h₂ :=
  lt_of_lt_of_le (kappaLowerTime_pos κ z hA)
    (kappaLowerTime_le_kappaUpperTime κ z hA hδ hh₂z hh₂)

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space, finite `A` with `z ∈ A`, and `0 ≤ r` on `A`,
`ENNReal.ofReal (kappaLower κ z hA r) ≤ ∫⁻ ω, cycleCostSum z r ω ∂markovChainLaw (dirac z) κ`. -/
theorem kappaLower_le_cycleCost {z : S} {A : Set S} (hA : A.Finite) (hzA : z ∈ A)
    {r : S → ℝ} (hr : ∀ x ∈ A, 0 ≤ r x) :
    ENNReal.ofReal (kappaLower κ z hA r) ≤
      ∫⁻ ω, cycleCostSum z r ω ∂markovChainLaw (Measure.dirac z) κ := by
  rw [kappaLower_eq_lintegral κ hA hzA hr]
  refine lintegral_mono fun ω ↦ ?_
  rw [cycleCostSum_def]
  refine tsum_le_tsum fun j ↦ ?_
  by_cases hj : (j : WithTop ℕ) < min (returnTime z ω) (exitTime A ω)
  · rw [Set.indicator_of_mem hj, ite_eq_left (lt_of_lt_of_le hj (min_le_left _ _))]
  · rw [Set.indicator_of_notMem hj]; exact zero_le

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space and finite `A` with `z ∈ A`, `ENNReal.ofReal (kappaLowerTime κ z hA) ≤ κ.meanReturnTime z`. -/
theorem kappaLowerTime_le_meanReturnTime {z : S} {A : Set S} (hA : A.Finite) (hzA : z ∈ A) :
    ENNReal.ofReal (kappaLowerTime κ z hA) ≤ κ.meanReturnTime z := by
  rw [kappaLowerTime_eq_truncDenom, truncDenom_eq_lintegral κ hA hzA, Kernel.meanReturnTime_def,
    returnTime_def]
  exact lintegral_mono fun ω ↦ ENat.toENNReal_mono (min_le_left _ _)

end LowerAndSignAPI

section StationaryAndRatioBounds

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
variable (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space, invariant probability measure `π`, state `z : S`, and `r : S → ℝ`,
`∫⁻ x, ENNReal.ofReal (r x) ∂π` equals the ratio of expected cycle cost to mean return time. -/
theorem eq27_stationary_expectation_ennreal {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (z : S) (r : S → ℝ) :
    ∫⁻ x, ENNReal.ofReal (r x) ∂π =
      (∫⁻ ω, cycleCostSum z r ω ∂markovChainLaw (Measure.dirac z) κ) /
        κ.meanReturnTime z := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  rw [stationary_expectation_eq_tabooCycleSum κ hπ z (fun x ↦ ENNReal.ofReal (r x)),
    ← meanReturnTime_eq_tabooCycleSum κ z,
    ← lintegral_cycle_sum_eq_tabooCycleSumENNReal κ z (fun x ↦ ENNReal.ofReal (r x))]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  rw [cycleCostSum_def]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : (j : WithTop ℕ) < returnTime z ω
  · simp [hj]
  · simp [hj]

private lemma lintegral_ofReal_eq_tsum_of_nonneg [Countable S] {π : Measure S}
    [IsProbabilityMeasure π] {r : S → ℝ} :
    ∫⁻ x, ENNReal.ofReal (r x) ∂π = ∑' x : S, ENNReal.ofReal (π.real {x} * r x) := by
  rw [lintegral_countable']
  refine tsum_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top π {x}), mul_comm,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  rfl

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space satisfying `IsLyapunovAdmissible` and `0 < truncDelta κ z hadm.finite_trunc K`, the
stationary integral `∫⁻ x, ENNReal.ofReal (r x) ∂π` for any invariant probability measure `π` is
bounded by
`ENNReal.ofReal (kappaUpper κ z hadm.finite_trunc K r h₁ / kappaLowerTime κ z hadm.finite_trunc)`.
-/
theorem lintegral_stationary_cost_le {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    ∫⁻ x, ENNReal.ofReal (r x) ∂π ≤
      ENNReal.ofReal
        (kappaUpper κ z hadm.finite_trunc K r h₁ / kappaLowerTime κ z hadm.finite_trunc) := by
  rw [eq27_stationary_expectation_ennreal κ hπ z r]
  have hnum := thm1_cycle_cost_upper_bound κ hadm hδ
  have hden := kappaLowerTime_le_meanReturnTime κ hadm.finite_trunc hadm.mem_trunc
  have hdiv :
      (∫⁻ ω, cycleCostSum z r ω ∂markovChainLaw (Measure.dirac z) κ) / κ.meanReturnTime z ≤
        ENNReal.ofReal (kappaUpper κ z hadm.finite_trunc K r h₁) /
          ENNReal.ofReal (kappaLowerTime κ z hadm.finite_trunc) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' hnum (ENNReal.inv_le_inv.mpr hden)
  refine hdiv.trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (kappaLowerTime_pos κ z hadm.finite_trunc)]

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space satisfying `IsLyapunovAdmissible` and `0 < truncDelta κ z hadm.finite_trunc K`,
`x ↦ π.real {x} * r x` is summable for any invariant probability measure `π`. -/
theorem summable_stationary_mul_cost {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    Summable (fun x : S ↦ π.real {x} * r x) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hne : ∑' x : S, ENNReal.ofReal (π.real {x} * r x) ≠ ⊤ := by
    rw [← lintegral_ofReal_eq_tsum_of_nonneg]
    exact ((lintegral_stationary_cost_le κ hadm hδ hπ).trans_lt ENNReal.ofReal_lt_top).ne
  have hs := ENNReal.summable_toReal hne
  refine hs.congr fun x ↦ ?_
  exact ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hadm.nonneg_cost x))

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space satisfying `IsLyapunovAdmissible` and `0 < truncDelta κ z hadm.finite_trunc K`,
`ENNReal.ofReal (∑' x, π.real {x} * r x)` equals `∫⁻ x, ENNReal.ofReal (r x) ∂π` for any
invariant probability measure `π`. -/
theorem ofReal_tsum_stationary_mul_cost {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    ENNReal.ofReal (∑' x : S, π.real {x} * r x) = ∫⁻ x, ENNReal.ofReal (r x) ∂π := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  change ENNReal.ofReal (∑' x : S, (π {x}).toReal * r x) = _
  rw [ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hadm.nonneg_cost x))
      (summable_stationary_mul_cost κ hadm hδ hπ)]
  exact (lintegral_ofReal_eq_tsum_of_nonneg).symm

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space satisfying `IsLyapunovAdmissible` and `0 < truncDelta κ z hadm.finite_trunc K`, the real
stationary expectation `∑' x, π.real {x} * r x` for any invariant probability measure `π` equals
the ratio of real expected cycle cost to real mean return time. -/
theorem eq27_stationary_expectation_real {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    ∑' x : S, π.real {x} * r x =
      (∫⁻ ω, cycleCostSum z r ω ∂markovChainLaw (Measure.dirac z) κ).toReal /
        (κ.meanReturnTime z).toReal := by
  have hnonneg : 0 ≤ ∑' x : S, π.real {x} * r x :=
    tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hadm.nonneg_cost x)
  have h := congrArg ENNReal.toReal (ofReal_tsum_stationary_mul_cost κ hadm hδ hπ)
  rwa [ENNReal.toReal_ofReal hnonneg, eq27_stationary_expectation_ennreal κ hπ z r,
    ENNReal.toReal_div] at h

/-- Real taboo-series formula for `∑' x, π.real {x} * r x` for a `Measure.count`-irreducible
Markov kernel `κ` on a `[MeasurableSingletonClass S]` space satisfying `IsLyapunovAdmissible`,
`0 < truncDelta κ z hadm.finite_trunc K`, and an invariant probability measure `π`. -/
theorem eq27_stationary_taboo_real {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    ∑' x : S, π.real {x} * r x =
      (r z + (∑' y : ComplSingleton z, tabooVisitENNReal κ z y * ENNReal.ofReal (r y.1)).toReal) /
        (1 + (∑' y : ComplSingleton z, tabooVisitENNReal κ z y).toReal) := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hnonneg : 0 ≤ ∑' x : S, π.real {x} * r x :=
    tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hadm.nonneg_cost x)
  have hcyc_ne : tabooCycleSumENNReal κ z (fun x ↦ ENNReal.ofReal (r x)) ≠ ⊤ := by
    rw [← lintegral_cycle_sum_eq_tabooCycleSumENNReal κ z (fun x ↦ ENNReal.ofReal (r x))]
    have heq :
        ∫⁻ ω, ∑' j : ℕ, {ω | (j : WithTop ℕ) < returnTime z ω}.indicator
            (fun ω ↦ ENNReal.ofReal (r (ω j))) ω ∂markovChainLaw (Measure.dirac z) κ =
          ∫⁻ ω, cycleCostSum z r ω ∂markovChainLaw (Measure.dirac z) κ := by
      refine lintegral_congr fun ω ↦ ?_
      rw [cycleCostSum_def]
      refine tsum_congr fun j ↦ ?_
      by_cases hj : (j : WithTop ℕ) < returnTime z ω <;> simp [hj]
    rw [heq]
    exact ((thm1_cycle_cost_upper_bound κ hadm hδ).trans_lt ENNReal.ofReal_lt_top).ne
  have hret_ne : (1 : ℝ≥0∞) + ∑' y : ComplSingleton z, tabooVisitENNReal κ z y ≠ ⊤ := by
    rw [← meanReturnTime_eq_tabooCycleSum κ z]
    exact (hπ.isPositiveRecurrent_of_isIrreducible z).meanReturnTime_ne_top
  rw [tabooCycleSumENNReal_def] at hcyc_ne
  have htab_ne : ∑' y : ComplSingleton z, tabooVisitENNReal κ z y * ENNReal.ofReal (r y.1) ≠ ⊤ :=
    fun htop ↦ hcyc_ne (by simp [htop])
  have hvis_ne : ∑' y : ComplSingleton z, tabooVisitENNReal κ z y ≠ ⊤ :=
    fun htop ↦ hret_ne (by simp [htop])
  have h := congrArg ENNReal.toReal (ofReal_tsum_stationary_mul_cost κ hadm hδ hπ)
  rw [ENNReal.toReal_ofReal hnonneg,
    stationary_expectation_eq_tabooCycleSum κ hπ z (fun x ↦ ENNReal.ofReal (r x)),
    ENNReal.toReal_div, tabooCycleSumENNReal_def,
    ENNReal.toReal_add ENNReal.ofReal_ne_top htab_ne, ENNReal.toReal_ofReal (hadm.nonneg_cost z),
    ENNReal.toReal_add ENNReal.one_ne_top hvis_ne, ENNReal.toReal_one] at h
  exact h

private lemma eq28_ratio_bounds_abstract {u_r E_r U_r u_e E_e U_e : ℝ}
    (hur0 : 0 ≤ u_r) (hur : u_r ≤ E_r) (hUr : E_r ≤ U_r)
    (hue0 : 0 < u_e) (hue : u_e ≤ E_e) (hUe : E_e ≤ U_e) :
    u_r / U_e ≤ E_r / E_e ∧ E_r / E_e ≤ U_r / u_e := by
  have hEe0 : 0 < E_e := lt_of_lt_of_le hue0 hue
  have hUe0 : 0 < U_e := lt_of_lt_of_le hEe0 hUe
  have hEr0 : 0 ≤ E_r := hur0.trans hur
  exact ⟨div_le_div₀ hEr0 hur hEe0 hUe, div_le_div₀ (hEr0.trans hUr) hUr hue0 hue⟩

/-- Two-sided ratio bounds on the stationary expectation `∑' x, π.real {x} * r x` for a
`Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space
satisfying `IsLyapunovAdmissible`, `0 < truncDelta κ z hadm.finite_trunc K`, and an invariant
probability measure `π`. -/
theorem eq28_stationary_expectation_bounds {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    kappaLower κ z hadm.finite_trunc r / kappaUpperTime κ z hadm.finite_trunc K h₂ ≤
        ∑' x : S, π.real {x} * r x ∧
      ∑' x : S, π.real {x} * r x ≤
        kappaUpper κ z hadm.finite_trunc K r h₁ / kappaLowerTime κ z hadm.finite_trunc := by
  have hnonneg : 0 ≤ ∑' x : S, π.real {x} * r x :=
    tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hadm.nonneg_cost x)
  have hupp_pos : 0 < kappaUpperTime κ z hadm.finite_trunc K h₂ :=
    kappaUpperTime_pos κ z hadm.finite_trunc hδ (hadm.nonneg_ext₂ z)
      (fun x _ ↦ hadm.nonneg_ext₂ x)
  have hlow_nn : 0 ≤ kappaLower κ z hadm.finite_trunc r :=
    kappaLower_nonneg κ z hadm.finite_trunc hadm.mem_trunc fun x _ ↦ hadm.nonneg_cost x
  have hup_nn : 0 ≤ kappaUpper κ z hadm.finite_trunc K r h₁ :=
    kappaUpper_nonneg κ z hadm.finite_trunc hadm.mem_trunc hδ
      (fun x _ ↦ hadm.nonneg_cost x) (fun x _ ↦ hadm.nonneg_ext₁ x)
  constructor
  · have hdiv :
        ENNReal.ofReal
            (kappaLower κ z hadm.finite_trunc r / kappaUpperTime κ z hadm.finite_trunc K h₂) ≤
          ENNReal.ofReal (∑' x : S, π.real {x} * r x) := by
      rw [ofReal_tsum_stationary_mul_cost κ hadm hδ hπ,
        eq27_stationary_expectation_ennreal κ hπ z r,
        ENNReal.ofReal_div_of_pos hupp_pos, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (kappaLower_le_cycleCost κ hadm.finite_trunc hadm.mem_trunc
        fun x _ ↦ hadm.nonneg_cost x)
        (ENNReal.inv_le_inv.mpr (thm1_cycle_time_upper_bound κ hadm hδ))
    exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hdiv
  · have hdiv :
        ENNReal.ofReal (∑' x : S, π.real {x} * r x) ≤
          ENNReal.ofReal
            (kappaUpper κ z hadm.finite_trunc K r h₁ / kappaLowerTime κ z hadm.finite_trunc) := by
      rw [ofReal_tsum_stationary_mul_cost κ hadm hδ hπ]
      exact lintegral_stationary_cost_le κ hadm hδ hπ
    exact (ENNReal.ofReal_le_ofReal_iff
      (div_nonneg hup_nn (kappaLowerTime_pos κ z hadm.finite_trunc).le)).mp hdiv

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space, finite truncation set `A` containing `z`, and arbitrary `w : S → ℝ`,
`x ↦ (truncMeasure κ z hA).real {x} * w x` is summable. -/
theorem summable_truncMeasure_mul {z : S} {A : Set S} (hA : A.Finite) (hzA : z ∈ A) (w : S → ℝ) :
    Summable (fun x : S ↦ (truncMeasure κ z hA).real {x} * w x) := by
  classical
  refine summable_of_ne_finset_zero (s := hA.toFinset) fun x hx ↦ ?_
  have hxA : x ∉ A := fun h ↦ hx (hA.mem_toFinset.mpr h)
  rw [truncMeasure_real_apply_singleton κ z hA (truncProb_nonneg κ z hA x),
    truncProb_of_notMem_of_mem κ hA hzA hxA, zero_mul]

/-- Exact ratio representation `∑' x, (truncMeasure κ z hA).real {x} * w x =
kappaLower κ z hA w / kappaLowerTime κ z hA` for a `Measure.count`-irreducible Markov kernel `κ`
on a `[MeasurableSingletonClass S]` space, finite `A` with `z ∈ A`, and any `w : S → ℝ`. -/
theorem truncMeasure_expectation_eq_ratio {z : S} {A : Set S} (hA : A.Finite) (hzA : z ∈ A)
    (w : S → ℝ) :
    ∑' x : S, (truncMeasure κ z hA).real {x} * w x =
      kappaLower κ z hA w / kappaLowerTime κ z hA := by
  classical
  let _ := truncFintype z hA
  have hzero : ∀ x ∉ hA.toFinset, (truncMeasure κ z hA).real {x} * w x = 0 := fun x hx ↦ by
    have hxA : x ∉ A := fun h ↦ hx (hA.mem_toFinset.mpr h)
    rw [truncMeasure_real_apply_singleton κ z hA (truncProb_nonneg κ z hA x),
      truncProb_of_notMem_of_mem κ hA hzA hxA, zero_mul]
  rw [tsum_eq_sum hzero, ← Finset.add_sum_erase _ _ (hA.mem_toFinset.mpr hzA)]
  have hz_term : (truncMeasure κ z hA).real {z} * w z = w z / kappaLowerTime κ z hA := by
    rw [truncMeasure_real_apply_singleton κ z hA (truncProb_nonneg κ z hA z),
      truncProb_self, kappaLowerTime_eq_truncDenom, inv_mul_eq_div]
  have hdiff_term : ∑ x ∈ hA.toFinset.erase z, (truncMeasure κ z hA).real {x} * w x =
      truncNuInvMul κ z hA (truncRestrict z A w) / kappaLowerTime κ z hA := by
    rw [sum_erase_eq_sum_truncInterior hA fun x ↦ (truncMeasure κ z hA).real {x} * w x]
    calc ∑ x : TruncInterior z A, (truncMeasure κ z hA).real {x.1} * w x.1
        = ∑ x : TruncInterior z A,
            (truncMulInvVec κ z hA (truncNu κ z A) x * w x.1) / kappaLowerTime κ z hA := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [truncMeasure_real_apply_singleton κ z hA (truncProb_nonneg κ z hA x.1),
            truncProb_of_mem_diff κ z hA x.2, kappaLowerTime_eq_truncDenom]
          ring
      _ = (∑ x : TruncInterior z A, truncMulInvVec κ z hA (truncNu κ z A) x * w x.1) /
            kappaLowerTime κ z hA := (Finset.sum_div _ _ _).symm
      _ = truncNuInvMul κ z hA (truncRestrict z A w) / kappaLowerTime κ z hA := by
          rw [truncNuInvMul_eq_sum_mulInvVec]
          rfl
  rw [hz_term, hdiff_term, ← add_div, ← kappaLower_def]

/-- Two-sided ratio bounds on the truncated expectation
`∑' x, (truncMeasure κ z hadm.finite_trunc).real {x} * r x` for a `Measure.count`-irreducible
Markov kernel `κ` on a `[MeasurableSingletonClass S]` space satisfying `IsLyapunovAdmissible` and
`0 < truncDelta κ z hadm.finite_trunc K`. -/
theorem eq29_truncExpectation_bounds {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) :
    kappaLower κ z hadm.finite_trunc r / kappaUpperTime κ z hadm.finite_trunc K h₂ ≤
        ∑' x : S, (truncMeasure κ z hadm.finite_trunc).real {x} * r x ∧
      ∑' x : S, (truncMeasure κ z hadm.finite_trunc).real {x} * r x ≤
        kappaUpper κ z hadm.finite_trunc K r h₁ /
          kappaLowerTime κ z hadm.finite_trunc := by
  rw [truncMeasure_expectation_eq_ratio κ hadm.finite_trunc hadm.mem_trunc r]
  have hlow_nn : 0 ≤ kappaLower κ z hadm.finite_trunc r :=
    kappaLower_nonneg κ z hadm.finite_trunc hadm.mem_trunc fun x _ ↦ hadm.nonneg_cost x
  have hlowT_pos : 0 < kappaLowerTime κ z hadm.finite_trunc :=
    kappaLowerTime_pos κ z hadm.finite_trunc
  have huppT_le := kappaLowerTime_le_kappaUpperTime κ z hadm.finite_trunc hδ
    (hadm.nonneg_ext₂ z) (fun x _ ↦ hadm.nonneg_ext₂ x)
  have hupp_le := kappaLower_le_kappaUpper κ z hadm.finite_trunc hδ (r := r)
    (hadm.nonneg_ext₁ z) (fun x _ ↦ hadm.nonneg_ext₁ x)
  exact ⟨div_le_div_of_nonneg_left hlow_nn hlowT_pos huppT_le,
    div_le_div_of_nonneg_right hupp_le hlowT_pos.le⟩

/-- Pointwise expectation error bounded by the ratio interval width
`kappaUpper κ z hadm.finite_trunc K r h₁ / kappaLowerTime κ z hadm.finite_trunc -`
`kappaLower κ z hadm.finite_trunc r / kappaUpperTime κ z hadm.finite_trunc K h₂` for a
`Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space satisfying
`IsLyapunovAdmissible`, `0 < truncDelta κ z hadm.finite_trunc K`, and an invariant probability
measure `π`. -/
theorem eq210_abs_sub_le {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    |∑' x : S, π.real {x} * r x -
        ∑' x : S, (truncMeasure κ z hadm.finite_trunc).real {x} * r x| ≤
      kappaUpper κ z hadm.finite_trunc K r h₁ / kappaLowerTime κ z hadm.finite_trunc -
        kappaLower κ z hadm.finite_trunc r / kappaUpperTime κ z hadm.finite_trunc K h₂ := by
  obtain ⟨hpi_lo, hpi_hi⟩ := eq28_stationary_expectation_bounds κ hadm hδ hπ
  obtain ⟨htr_lo, htr_hi⟩ := eq29_truncExpectation_bounds κ hadm hδ
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Algebraic identity equating the upper-minus-lower ratio gap with `errorRatioBound` for a
`Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space and
finite `A` whenever `kappaUpperTime κ z hA K h₂ ≠ 0`. -/
theorem kappa_gap_eq_errorRatioBound {z : S} {A K : Set S} (hA : A.Finite)
    (r h₁ h₂ : S → ℝ) (hU : kappaUpperTime κ z hA K h₂ ≠ 0) :
    kappaUpper κ z hA K r h₁ / kappaLowerTime κ z hA -
      kappaLower κ z hA r / kappaUpperTime κ z hA K h₂ =
      errorRatioBound κ z hA K r h₁ h₂ := by
  have hL : kappaLowerTime κ z hA ≠ 0 := (kappaLowerTime_pos κ z hA).ne'
  rw [kappaUpperTime_def] at hU
  rw [errorRatioBound_def, kappaUpper_def, kappaUpperTime_def]
  field_simp
  ring

/-- Pointwise truncation error bound: for a `Measure.count`-irreducible Markov kernel `κ` on a
`[MeasurableSingletonClass S]` space satisfying `IsLyapunovAdmissible`,
`0 < truncDelta κ z hadm.finite_trunc K`, and an invariant probability measure `π`, the absolute
difference between the stationary and truncated expectations of `r` is bounded by
`errorRatioBound κ z hadm.finite_trunc K r h₁ h₂`. -/
theorem eq220_pointwise_error_bound {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    |∑' x : S, π.real {x} * r x -
        ∑' x : S, (truncMeasure κ z hadm.finite_trunc).real {x} * r x| ≤
      errorRatioBound κ z hadm.finite_trunc K r h₁ h₂ := by
  have hU : kappaUpperTime κ z hadm.finite_trunc K h₂ ≠ 0 :=
    (kappaUpperTime_pos κ z hadm.finite_trunc hδ (hadm.nonneg_ext₂ z)
      fun x _ ↦ hadm.nonneg_ext₂ x).ne'
  exact (eq210_abs_sub_le κ hadm hδ hπ).trans_eq
    (kappa_gap_eq_errorRatioBound κ hadm.finite_trunc r h₁ h₂ hU)

/-- Expanded pointwise truncation error bound from `eq220_pointwise_error_bound` for a
`Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space
satisfying `IsLyapunovAdmissible`, `0 < truncDelta κ z hadm.finite_trunc K`, and an invariant
probability measure `π` when `h₁ z = 0` and `h₂ z = 0`. -/
theorem eq220_pointwise_error_bound_of_ext_zero {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hh₁z : h₁ z = 0) (hh₂z : h₂ z = 0) :
    |∑' x : S, π.real {x} * r x -
        ∑' x : S, (truncMeasure κ z hadm.finite_trunc).real {x} * r x| ≤
      let d₁ := truncNuInvMul κ z hadm.finite_trunc (truncRestrict z A h₁) +
        ((1 - truncBeta κ z hadm.finite_trunc) / truncDelta κ z hadm.finite_trunc K) *
          kPrimeNorm z A K (truncInvMulVec κ z hadm.finite_trunc fun x ↦ r x.1 + h₁ x.1)
      let d₂ := truncNuInvMul κ z hadm.finite_trunc (truncRestrict z A h₂) +
        ((1 - truncBeta κ z hadm.finite_trunc) / truncDelta κ z hadm.finite_trunc K) *
          kPrimeNorm z A K (truncInvMulVec κ z hadm.finite_trunc fun x ↦ 1 + h₂ x.1)
      (kappaLower κ z hadm.finite_trunc r * d₂ +
          kappaLowerTime κ z hadm.finite_trunc * d₁ + d₁ * d₂) /
        (kappaLowerTime κ z hadm.finite_trunc *
          (kappaLowerTime κ z hadm.finite_trunc + d₂)) := by
  refine (eq220_pointwise_error_bound κ hadm hδ hπ).trans_eq ?_
  rw [errorRatioBound_def, kappaUpperTime_def, kappaDelta₁_def, kappaDelta₂_def, hh₁z, hh₂z]
  simp only [zero_add]

end StationaryAndRatioBounds

section WeightedTotalVariation

variable {S : Type*} [MeasurableSpace S]

private lemma integrable_of_summable_mul_abs [Countable S] [MeasurableSingletonClass S]
    {μ : Measure S} [IsFiniteMeasure μ] {f : S → ℝ}
    (hf : Summable (fun x : S ↦ μ.real {x} * |f x|)) :
    Integrable f μ := by
  rw [← Measure.sum_smul_dirac μ]
  exact integrable_sum_dirac (fun x ↦ measure_ne_top μ {x})
    (by simpa [Real.norm_eq_abs, Measure.real_def] using hf)

private lemma tsum_pos_neg_decomp {μ : Measure S} {r w : S → ℝ}
    (hsum : Summable (fun x : S ↦ μ.real {x} * r x)) (hw : ∀ x, |w x| ≤ r x) :
    Summable (fun x : S ↦ μ.real {x} * max (w x) 0) ∧
      Summable (fun x : S ↦ μ.real {x} * max (-w x) 0) ∧
      ∑' x : S, μ.real {x} * w x =
        ∑' x : S, μ.real {x} * max (w x) 0 - ∑' x : S, μ.real {x} * max (-w x) 0 := by
  have hpos_le : ∀ x, max (w x) 0 ≤ r x := fun x ↦ max_le ((le_abs_self _).trans (hw x))
    ((abs_nonneg (w x)).trans (hw x))
  have hneg_le : ∀ x, max (-w x) 0 ≤ r x := fun x ↦ max_le ((neg_le_abs _).trans (hw x))
    ((abs_nonneg (w x)).trans (hw x))
  have hs_pos : Summable (fun x : S ↦ μ.real {x} * max (w x) 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
      (fun x ↦ mul_le_mul_of_nonneg_left (hpos_le x) ENNReal.toReal_nonneg) hsum
  have hs_neg : Summable (fun x : S ↦ μ.real {x} * max (-w x) 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
      (fun x ↦ mul_le_mul_of_nonneg_left (hneg_le x) ENNReal.toReal_nonneg) hsum
  refine ⟨hs_pos, hs_neg, ?_⟩
  rw [← hs_pos.tsum_sub hs_neg]
  refine tsum_congr fun x ↦ ?_
  rcases le_total (w x) 0 with hwx | hwx
  · rw [max_eq_right hwx, max_eq_left (neg_nonneg.mpr hwx)]; ring
  · rw [max_eq_left hwx, max_eq_right (neg_nonpos.mpr hwx)]; ring

/-- For finite measures `μ₁, μ₂` on a countable `[MeasurableSingletonClass S]` space and a
nonnegative weight `r : S → ℝ` satisfying `Summable (fun x ↦ μ₁.real {x} * r x)` and
`Summable (fun x ↦ μ₂.real {x} * r x)`, `ProbabilityTheory.weightedTVDist r μ₁ μ₂` is at most
`2 * B` whenever `|∑' x, μ₁.real {x} * w x - ∑' x, μ₂.real {x} * w x| ≤ B` for every
`0 ≤ w ≤ r`. -/
theorem weightedTVDist_le_two_mul_nonneg [Countable S] [MeasurableSingletonClass S]
    {μ₁ μ₂ : Measure S} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {r : S → ℝ}
    (hr : ∀ x, 0 ≤ r x)
    (hs₁ : Summable (fun x : S ↦ μ₁.real {x} * r x))
    (hs₂ : Summable (fun x : S ↦ μ₂.real {x} * r x))
    {B : ℝ}
    (hB : ∀ w : S → ℝ, (∀ x, 0 ≤ w x) → (∀ x, w x ≤ r x) →
      |∑' x : S, μ₁.real {x} * w x - ∑' x : S, μ₂.real {x} * w x| ≤ B) :
    weightedTVDist r μ₁ μ₂ ≤ 2 * B := by
  have hrμ₁ : Integrable r μ₁ := integrable_of_summable_mul_abs
    (hs₁.congr fun x ↦ by rw [abs_of_nonneg (hr x)])
  have hrμ₂ : Integrable r μ₂ := integrable_of_summable_mul_abs
    (hs₂.congr fun x ↦ by rw [abs_of_nonneg (hr x)])
  have hB_nonneg : 0 ≤ B := by
    have h0 := hB 0 (fun _ ↦ le_rfl) hr
    simpa using h0
  refine (weightedTVDist_le_iff hrμ₁ hrμ₂ (mul_nonneg (by norm_num) hB_nonneg)).mpr
    fun w _ hw ↦ ?_
  have hw_abs₁ : Summable (fun x : S ↦ μ₁.real {x} * |w x|) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_left (hw x) ENNReal.toReal_nonneg) hs₁
  have hw_abs₂ : Summable (fun x : S ↦ μ₂.real {x} * |w x|) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_left (hw x) ENNReal.toReal_nonneg) hs₂
  have hwμ₁ : Integrable w μ₁ := integrable_of_summable_mul_abs hw_abs₁
  have hwμ₂ : Integrable w μ₂ := integrable_of_summable_mul_abs hw_abs₂
  rw [integral_countable hwμ₁, integral_countable hwμ₂]
  simp only [smul_eq_mul]
  obtain ⟨_, _, heq₁⟩ := tsum_pos_neg_decomp hs₁ hw
  obtain ⟨_, _, heq₂⟩ := tsum_pos_neg_decomp hs₂ hw
  have hwpos_nn : ∀ x, 0 ≤ max (w x) 0 := fun _ ↦ le_max_right _ _
  have hwpos_le : ∀ x, max (w x) 0 ≤ r x := fun x ↦
    max_le ((le_abs_self _).trans (hw x)) (hr x)
  have hwneg_nn : ∀ x, 0 ≤ max (-w x) 0 := fun _ ↦ le_max_right _ _
  have hwneg_le : ∀ x, max (-w x) 0 ≤ r x := fun x ↦
    max_le ((neg_le_abs _).trans (hw x)) (hr x)
  rw [heq₁, heq₂, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith [hB _ hwpos_nn hwpos_le, hB _ hwneg_nn hwneg_le])

/-- Reduction of `ProbabilityTheory.weightedTVDist r μ₁ μ₂` for finite measures `μ₁, μ₂` on a
countable `[MeasurableSingletonClass S]` space with nonnegative `r : S → ℝ` satisfying
`Summable (fun x ↦ μ₁.real {x} * r x)` and `Summable (fun x ↦ μ₂.real {x} * r x)` to twice the
supremum over nonnegative test functions `0 ≤ w ≤ r`. -/
theorem weightedTVDist_le_two_mul_sSup_nonneg [Countable S] [MeasurableSingletonClass S]
    {μ₁ μ₂ : Measure S} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {r : S → ℝ}
    (hr : ∀ x, 0 ≤ r x)
    (hs₁ : Summable (fun x : S ↦ μ₁.real {x} * r x))
    (hs₂ : Summable (fun x : S ↦ μ₂.real {x} * r x)) :
    weightedTVDist r μ₁ μ₂ ≤
      2 * sSup {d : ℝ | ∃ w : S → ℝ, (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ r x) ∧
        d = |∑' x : S, μ₁.real {x} * w x - ∑' x : S, μ₂.real {x} * w x|} := by
  have hbdd : BddAbove {d : ℝ | ∃ w : S → ℝ, (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ r x) ∧
      d = |∑' x : S, μ₁.real {x} * w x - ∑' x : S, μ₂.real {x} * w x|} := by
    refine ⟨∑' x : S, μ₁.real {x} * r x + ∑' x : S, μ₂.real {x} * r x, ?_⟩
    rintro _ ⟨w, hw0, hwr, rfl⟩
    have hle1 : ∑' x : S, μ₁.real {x} * w x ≤ ∑' x : S, μ₁.real {x} * r x :=
      (Summable.of_nonneg_of_le (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hw0 x))
        (fun x ↦ mul_le_mul_of_nonneg_left (hwr x) ENNReal.toReal_nonneg) hs₁).tsum_le_tsum
        (fun x ↦ mul_le_mul_of_nonneg_left (hwr x) ENNReal.toReal_nonneg) hs₁
    have hle2 : ∑' x : S, μ₂.real {x} * w x ≤ ∑' x : S, μ₂.real {x} * r x :=
      (Summable.of_nonneg_of_le (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hw0 x))
        (fun x ↦ mul_le_mul_of_nonneg_left (hwr x) ENNReal.toReal_nonneg) hs₂).tsum_le_tsum
        (fun x ↦ mul_le_mul_of_nonneg_left (hwr x) ENNReal.toReal_nonneg) hs₂
    have hn1 : 0 ≤ ∑' x : S, μ₁.real {x} * w x :=
      tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hw0 x)
    have hn2 : 0 ≤ ∑' x : S, μ₂.real {x} * w x :=
      tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hw0 x)
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hn1, abs_of_nonneg hn2]
      exact add_le_add hle1 hle2)
  exact weightedTVDist_le_two_mul_nonneg hr hs₁ hs₂ fun w hw0 hwr ↦
    le_csSup hbdd ⟨w, hw0, hwr, rfl⟩

variable [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
variable [κ.IsIrreducible Measure.count]

/-- Monotonicity of `errorRatioBound` for a `Measure.count`-irreducible Markov kernel `κ` on a
`[MeasurableSingletonClass S]` space, finite `A` with `z ∈ A`, `0 < truncDelta κ z hA K`, and
`0 ≤ w ≤ r`, `0 ≤ h₁`, `0 ≤ h₂` on `A`. -/
theorem errorRatioBound_mono_cost {z : S} {A K : Set S} (hA : A.Finite) (hzA : z ∈ A)
    (hδ : 0 < truncDelta κ z hA K) {w r h₁ h₂ : S → ℝ}
    (hw : ∀ x ∈ A, 0 ≤ w x) (hwr : ∀ x ∈ A, w x ≤ r x)
    (hh₁ : ∀ x ∈ A, 0 ≤ h₁ x) (hh₂ : ∀ x ∈ A, 0 ≤ h₂ x) :
    errorRatioBound κ z hA K w h₁ h₂ ≤ errorRatioBound κ z hA K r h₁ h₂ := by
  rw [errorRatioBound_def, errorRatioBound_def]
  have hden_pos : 0 < kappaLowerTime κ z hA * kappaUpperTime κ z hA K h₂ :=
    mul_pos (kappaLowerTime_pos κ z hA)
      (kappaUpperTime_pos κ z hA hδ (hh₂ z hzA) hh₂)
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have hk_le : kappaLower κ z hA w ≤ kappaLower κ z hA r := kappaLower_mono κ z hA hzA hwr
  have hd1_le : kappaDelta₁ κ z hA K w h₁ ≤ kappaDelta₁ κ z hA K r h₁ :=
    kappaDelta₁_mono_cost κ z hA hδ hw hwr hh₁
  have hd2_nn : 0 ≤ kappaDelta₂ κ z hA K h₂ :=
    kappaDelta₂_nonneg κ z hA hδ (hh₂ z hzA) hh₂
  have hLT_nn : 0 ≤ kappaLowerTime κ z hA := (kappaLowerTime_pos κ z hA).le
  have hd1_nn : 0 ≤ kappaDelta₁ κ z hA K w h₁ :=
    kappaDelta₁_nonneg κ z hA hδ w (hh₁ z hzA) hh₁
  nlinarith

/-- For a `Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]`
space satisfying `IsLyapunovAdmissible`, `0 < truncDelta κ z hadm.finite_trunc K`, and an
invariant probability measure `π`,
`ProbabilityTheory.weightedTVDist r π (truncMeasure κ z hadm.finite_trunc)` is bounded by
`2 * errorRatioBound κ z hadm.finite_trunc K r h₁ h₂`. -/
theorem thm2_weightedTVDist_bound {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    weightedTVDist r π (truncMeasure κ z hadm.finite_trunc) ≤
      2 * errorRatioBound κ z hadm.finite_trunc K r h₁ h₂ := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  have _ : IsProbabilityMeasure (truncMeasure κ z hadm.finite_trunc) :=
    isProbabilityMeasure_truncMeasure κ z hadm.finite_trunc
  have hs₁ := summable_stationary_mul_cost κ hadm hδ hπ
  have hs₂ := summable_truncMeasure_mul κ hadm.finite_trunc hadm.mem_trunc r
  refine weightedTVDist_le_two_mul_nonneg hadm.nonneg_cost hs₁ hs₂ fun w hw0 hwr ↦ ?_
  have hadm_w := hadm.of_le_cost hw0 hwr
  have hpt := eq220_pointwise_error_bound κ hadm_w hδ hπ
  have hmono := errorRatioBound_mono_cost κ hadm.finite_trunc hadm.mem_trunc hδ
    (fun x _ ↦ hw0 x) (fun x _ ↦ hwr x)
    (fun x _ ↦ hadm.nonneg_ext₁ x) (fun x _ ↦ hadm.nonneg_ext₂ x)
  exact hpt.trans hmono

/-- Expanded `ProbabilityTheory.weightedTVDist` bound from `thm2_weightedTVDist_bound` for a
`Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space
satisfying `IsLyapunovAdmissible`, `0 < truncDelta κ z hadm.finite_trunc K`, and an invariant
probability measure `π` when `h₁ z = 0` and `h₂ z = 0`. -/
theorem thm2_weightedTVDist_bound_of_ext_zero {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hδ : 0 < truncDelta κ z hadm.finite_trunc K) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hh₁z : h₁ z = 0) (hh₂z : h₂ z = 0) :
    weightedTVDist r π (truncMeasure κ z hadm.finite_trunc) ≤
      2 * (let d₁ := truncNuInvMul κ z hadm.finite_trunc (truncRestrict z A h₁) +
          ((1 - truncBeta κ z hadm.finite_trunc) / truncDelta κ z hadm.finite_trunc K) *
            kPrimeNorm z A K (truncInvMulVec κ z hadm.finite_trunc fun x ↦ r x.1 + h₁ x.1)
        let d₂ := truncNuInvMul κ z hadm.finite_trunc (truncRestrict z A h₂) +
          ((1 - truncBeta κ z hadm.finite_trunc) / truncDelta κ z hadm.finite_trunc K) *
            kPrimeNorm z A K (truncInvMulVec κ z hadm.finite_trunc fun x ↦ 1 + h₂ x.1)
        (kappaLower κ z hadm.finite_trunc r * d₂ +
            kappaLowerTime κ z hadm.finite_trunc * d₁ + d₁ * d₂) /
          (kappaLowerTime κ z hadm.finite_trunc *
            (kappaLowerTime κ z hadm.finite_trunc + d₂))) := by
  refine (thm2_weightedTVDist_bound κ hadm hδ hπ).trans_eq ?_
  congr 1
  rw [errorRatioBound_def, kappaUpperTime_def, kappaDelta₁_def, kappaDelta₂_def, hh₁z, hh₂z]
  simp only [zero_add]

/-- Single-Lyapunov-pair `ProbabilityTheory.weightedTVDist` bound: for a
`Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space, finite
`K ⊆ A` with `z ∈ K`, nonnegative `r` satisfying `1 ≤ r x` for `x ∉ K`, nonnegative `(g₁, h₁)`
satisfying summable cost-`r` drift outside `K` (`hsd`, `hd`) and summable exterior bound `h₁` on
`A` (`hse`, `he`), `0 < truncDelta κ z hA K`, and an invariant probability measure `π`,
`ProbabilityTheory.weightedTVDist r π (truncMeasure κ z hA)` is bounded by
`2 * errorRatioBound κ z hA K r h₁ h₁`. -/
theorem thm2_weightedTVDist_bound_same_lyapunov {z : S} {A K : Set S} {r g₁ h₁ : S → ℝ}
    (hA : A.Finite) (hK : K.Finite) (hzK : z ∈ K) (hKA : K ⊆ A)
    (hr : ∀ x, 0 ≤ r x) (hr1 : ∀ x ∉ K, 1 ≤ r x)
    (hg₁ : ∀ x, 0 ≤ g₁ x) (hh₁ : ∀ x, 0 ≤ h₁ x)
    (hsd : ∀ x ∉ K, Summable (Kᶜ.indicator fun y ↦ transProb κ x y * g₁ y))
    (hd : ∀ x ∉ K, ∑' y, Kᶜ.indicator (fun y ↦ transProb κ x y * g₁ y) y ≤ g₁ x - r x)
    (hse : ∀ x ∈ A, Summable (Aᶜ.indicator fun y ↦ transProb κ x y * g₁ y))
    (he : ∀ x ∈ A, ∑' y, Aᶜ.indicator (fun y ↦ transProb κ x y * g₁ y) y ≤ h₁ x)
    (hδ : 0 < truncDelta κ z hA K) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    weightedTVDist r π (truncMeasure κ z hA) ≤
      2 * errorRatioBound κ z hA K r h₁ h₁ :=
  thm2_weightedTVDist_bound κ
    (IsLyapunovAdmissible.same_lyapunov_of_one_le hA hK hzK hKA hr hr1 hg₁ hh₁ hsd hd hse he)
    hδ hπ

end WeightedTotalVariation

end Papers.arxiv_2505_03157
