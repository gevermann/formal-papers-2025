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

public import Papers.arxiv_2510_18367.CircleWasserstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Wasserstein Projection Estimators and Quantile Discretization on the Circle

Formalization of the `L^p` Wasserstein projection estimator definition and Algorithm 1 (`p ≥ 1`)
from Section 2.2 of Otani and Matsuda, *Wasserstein projection estimators for circular
distributions* (`arXiv:2510.18367v2`).

## Main definitions and statements

* `Papers.arxiv_2510_18367.circularEmpiricalMeasure`, `circularEmpiricalMeasureSeq`: empirical
  probability measures on `AddCircle (2 * π)` for `Fin n`-indexed samples and `ℕ`-indexed prefixes.
* `Papers.arxiv_2510_18367.wassersteinProjectionObj`, `IsWassersteinProjectionEstimator`: the
  `L^p` Wasserstein projection objective `θ ↦ W_p(qhat, model θ)` and its minimizer predicate.
* `Papers.arxiv_2510_18367.quantileDiscretization`,
  `Papers.arxiv_2510_18367.abs_wassersteinEDist_sub_le_quantileDiscretization`,
  `Papers.arxiv_2510_18367.wassersteinEDist_quantileDiscretization_le`,
  `Papers.arxiv_2510_18367.tendsto_wassersteinEDist_quantileDiscretization`, and
  `Papers.arxiv_2510_18367.tendsto_abs_wassersteinEDist_sub_quantileDiscretization`:
  Algorithm 1 (`p ≥ 1`) `n`-point quantile discretization and `2 * π * (2 / n)^{1/p}` convergence.

## Source correspondence

* Section 1 & Section 2.2 (`West_circle_arxiv_v2.tex`, lines 111–116, 160–177): empirical circular
  measures, `L^p` Wasserstein projection estimator, and Algorithm 1 `n`-point quantile
  discretization with triangle-inequality and `O(n^{-1/p})` approximation bounds.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosQuantileAlgo : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private theorem finset_sum_measure_apply {α : Type*} [MeasurableSpace α]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Empirical circular measures and Wasserstein projection estimator -/

/-- Empirical probability measure of a nonempty finite sample `x : Fin n → AddCircle (2 * π)`. -/
def circularEmpiricalMeasure {n : ℕ} [NeZero n] (x : Fin n → AddCircle (2 * π)) :
    Measure (AddCircle (2 * π)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (AddCircle (2 * π)))

/-- Defining formula for `circularEmpiricalMeasure`. -/
theorem circularEmpiricalMeasure_def {n : ℕ} [NeZero n] (x : Fin n → AddCircle (2 * π)) :
    circularEmpiricalMeasure x =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (AddCircle (2 * π))) := by
  rw [circularEmpiricalMeasure]

instance instIsProbabilityMeasureCircularEmpiricalMeasure {n : ℕ} [NeZero n]
    (x : Fin n → AddCircle (2 * π)) : IsProbabilityMeasure (circularEmpiricalMeasure x) := by
  rw [circularEmpiricalMeasure_def]; infer_instance

/-- Empirical probability measure of the prefix `x 0, ..., x n` on `AddCircle (2 * π)`. -/
def circularEmpiricalMeasureSeq (x : ℕ → AddCircle (2 * π)) (n : ℕ) :
    Measure (AddCircle (2 * π)) :=
  (TauCeti.Probability.empiricalMeasure x n : Measure (AddCircle (2 * π)))

/-- Defining formula for `circularEmpiricalMeasureSeq`. -/
theorem circularEmpiricalMeasureSeq_def (x : ℕ → AddCircle (2 * π)) (n : ℕ) :
    circularEmpiricalMeasureSeq x n =
      (TauCeti.Probability.empiricalMeasure x n : Measure (AddCircle (2 * π))) := by
  rw [circularEmpiricalMeasureSeq]

instance instIsProbabilityMeasureCircularEmpiricalMeasureSeq (x : ℕ → AddCircle (2 * π))
    (n : ℕ) : IsProbabilityMeasure (circularEmpiricalMeasureSeq x n) := by
  rw [circularEmpiricalMeasureSeq_def]; infer_instance

/-- Objective `θ ↦ W_p(qhat, model θ)` for the `L^p` Wasserstein projection estimator. -/
def wassersteinProjectionObj {Θ : Type*} (p : ℝ≥0∞) (qhat : Measure (AddCircle (2 * π)))
    (model : Θ → Measure (AddCircle (2 * π))) (θ : Θ) : ℝ :=
  (TauCeti.wassersteinEDist p qhat (model θ)).toReal

/-- Defining formula for `wassersteinProjectionObj`. -/
theorem wassersteinProjectionObj_def {Θ : Type*} (p : ℝ≥0∞) (qhat : Measure (AddCircle (2 * π)))
    (model : Θ → Measure (AddCircle (2 * π))) (θ : Θ) :
    wassersteinProjectionObj p qhat model θ = (TauCeti.wassersteinEDist p qhat (model θ)).toReal :=
  by rw [wassersteinProjectionObj]

/-- Predicate asserting that `θhat` minimizes `θ ↦ W_p(qhat, model θ)` over `Θ`. -/
def IsWassersteinProjectionEstimator {Θ : Type*} (p : ℝ≥0∞) (qhat : Measure (AddCircle (2 * π)))
    (model : Θ → Measure (AddCircle (2 * π))) (θhat : Θ) : Prop :=
  ∀ θ : Θ, wassersteinProjectionObj p qhat model θhat ≤ wassersteinProjectionObj p qhat model θ

/-- Defining formula for `IsWassersteinProjectionEstimator`. -/
theorem isWassersteinProjectionEstimator_def {Θ : Type*} (p : ℝ≥0∞)
    (qhat : Measure (AddCircle (2 * π))) (model : Θ → Measure (AddCircle (2 * π))) (θhat : Θ) :
    IsWassersteinProjectionEstimator p qhat model θhat ↔
      ∀ θ : Θ, wassersteinProjectionObj p qhat model θhat ≤
        wassersteinProjectionObj p qhat model θ := by rw [IsWassersteinProjectionEstimator]

/-- Characterization of `IsWassersteinProjectionEstimator` via `TauCeti.wassersteinEDist`. -/
@[simp]
theorem isWassersteinProjectionEstimator_iff {Θ : Type*} (p : ℝ≥0∞)
    (qhat : Measure (AddCircle (2 * π))) (model : Θ → Measure (AddCircle (2 * π))) (θhat : Θ) :
    IsWassersteinProjectionEstimator p qhat model θhat ↔
      ∀ θ : Θ, (TauCeti.wassersteinEDist p qhat (model θhat)).toReal ≤
        (TauCeti.wassersteinEDist p qhat (model θ)).toReal := by
  simp only [isWassersteinProjectionEstimator_def, wassersteinProjectionObj_def]

/-! ### Diameter and triangle inequality bounds for `W_p` on `AddCircle (2 * π)` -/

/-- `W_p(μ, ν) ≤ ENNReal.ofReal π` for probability measures `μ, ν` on `AddCircle (2 * π)`. -/
theorem wassersteinEDist_addCircle_le_ofReal_pi (p : ℝ≥0∞)
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist p μ ν ≤ ENNReal.ofReal π := by
  refine (TauCeti.wassersteinEDist_le
    { fst_eq := Measure.fst_prod, snd_eq := Measure.snd_prod } p).trans ?_
  refine (eLpNorm_mono_eNorm
    (g := fun _ : AddCircle (2 * π) × AddCircle (2 * π) ↦ ENNReal.ofReal π)
    measurable_edist.aestronglyMeasurable fun z ↦ ?_).trans ?_
  · simpa only [edist_dist, eNorm_eq_self] using
      ENNReal.ofReal_le_ofReal (dist_addCircle_le_pi z.1 z.2)
  · rcases eq_or_ne p 0 with rfl | hp0
    · rw [eLpNorm_exponent_zero aestronglyMeasurable_const]
      exact zero_le
    · rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _), measure_univ,
        ENNReal.one_rpow, mul_one, eNorm_eq_self]

/-- `W_p(μ, ν) ≠ ⊤` for probability measures `μ, ν` on `AddCircle (2 * π)`. -/
theorem wassersteinEDist_addCircle_ne_top (p : ℝ≥0∞)
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist p μ ν ≠ ⊤ :=
  ((wassersteinEDist_addCircle_le_ofReal_pi p μ ν).trans_lt ENNReal.ofReal_lt_top).ne

/-- Reverse triangle inequality for `.toReal` of `TauCeti.wassersteinEDist` on
`AddCircle (2 * π)` for `1 ≤ p`. -/
theorem abs_wassersteinEDist_sub_le (qhat phat pθ : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure qhat] [IsProbabilityMeasure phat] [IsProbabilityMeasure pθ]
    {p : ℝ} (hp : 1 ≤ p) :
    |(TauCeti.wassersteinEDist (ENNReal.ofReal p) qhat phat).toReal -
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) qhat pθ).toReal| ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) phat pθ).toReal := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hfin1 := wassersteinEDist_addCircle_ne_top (ENNReal.ofReal p) qhat phat
  have hfin2 := wassersteinEDist_addCircle_ne_top (ENNReal.ofReal p) qhat pθ
  have hfin3 := wassersteinEDist_addCircle_ne_top (ENNReal.ofReal p) phat pθ
  have h1 : (TauCeti.wassersteinEDist (ENNReal.ofReal p) qhat phat).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) qhat pθ).toReal +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) phat pθ).toReal := by
    rw [← ENNReal.toReal_add hfin2 hfin3]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin2, hfin3⟩) ?_
    rw [TauCeti.wassersteinEDist_comm measurable_edist (ENNReal.ofReal p) phat pθ]
    exact TauCeti.wassersteinEDist_triangle measurable_edist hp1 qhat pθ phat
  have h2 : (TauCeti.wassersteinEDist (ENNReal.ofReal p) qhat pθ).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) qhat phat).toReal +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) phat pθ).toReal := by
    rw [← ENNReal.toReal_add hfin1 hfin3]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin3⟩)
      (TauCeti.wassersteinEDist_triangle measurable_edist hp1 qhat phat pθ)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-! ### Algorithm 1 (`p ≥ 1`): `n`-point quantile discretization -/

/-- Equal-weight `n`-point quantile discretization of a circular distribution `ν` at levels
`k / n` (`k = 1, ..., n`). Returns `0` when `n = 0`. -/
def quantileDiscretization (ν : Measure (AddCircle (2 * π))) (n : ℕ) :
    Measure (AddCircle (2 * π)) :=
  if 0 < n then ((n : ℝ≥0∞))⁻¹ • ∑ k ∈ Finset.range n,
    Measure.dirac ((periodicQuantile ν (((k + 1 : ℝ)) / n) : ℝ) : AddCircle (2 * π)) else 0

/-- Defining formula for `quantileDiscretization`. -/
theorem quantileDiscretization_def (ν : Measure (AddCircle (2 * π))) (n : ℕ) :
    quantileDiscretization ν n = if 0 < n then ((n : ℝ≥0∞))⁻¹ • ∑ k ∈ Finset.range n,
      Measure.dirac ((periodicQuantile ν (((k + 1 : ℝ)) / n) : ℝ) : AddCircle (2 * π)) else 0 :=
  by rw [quantileDiscretization]

/-- Simplification of `quantileDiscretization` for `0 < n`. -/
theorem quantileDiscretization_of_pos (ν : Measure (AddCircle (2 * π))) {n : ℕ} (hn : 0 < n) :
    quantileDiscretization ν n = ((n : ℝ≥0∞))⁻¹ • ∑ k ∈ Finset.range n,
      Measure.dirac ((periodicQuantile ν (((k + 1 : ℝ)) / n) : ℝ) : AddCircle (2 * π)) := by
  rw [quantileDiscretization_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- At `n = 0`, `quantileDiscretization` vanishes. -/
@[simp]
theorem quantileDiscretization_zero (ν : Measure (AddCircle (2 * π))) :
    quantileDiscretization ν 0 = 0 := by
  rw [quantileDiscretization_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]

/-- For `0 < n`, `quantileDiscretization ν n` is a probability measure. -/
theorem isProbabilityMeasure_quantileDiscretization (ν : Measure (AddCircle (2 * π)))
    {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (quantileDiscretization ν n) := by
  refine ⟨?_⟩
  rw [quantileDiscretization_of_pos ν hn, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)

instance instIsProbabilityMeasureQuantileDiscretization (ν : Measure (AddCircle (2 * π)))
    (n : ℕ) [NeZero n] : IsProbabilityMeasure (quantileDiscretization ν n) :=
  isProbabilityMeasure_quantileDiscretization ν (NeZero.pos n)

/-- **Algorithm 1 discretization error bound (triangle inequality).** For `1 ≤ p` and any
probability measures `qhat, phat, pθ` on `AddCircle (2 * π)`,
`|W_p(qhat, phat) - W_p(qhat, pθ)| ≤ W_p(phat, pθ)`. -/
theorem abs_wassersteinEDist_sub_le_quantileDiscretization
    (qhat phat pθ : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure qhat] [IsProbabilityMeasure phat] [IsProbabilityMeasure pθ]
    {p : ℝ} (hp : 1 ≤ p) :
    |(TauCeti.wassersteinEDist (ENNReal.ofReal p) qhat phat).toReal -
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) qhat pθ).toReal| ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) phat pθ).toReal :=
  abs_wassersteinEDist_sub_le qhat phat pθ hp

/-- Projection `((↑) : ℝ → AddCircle (2 * π))` is `1`-Lipschitz. -/
private theorem lipschitzWith_one_coe_addCircle :
    LipschitzWith 1 ((↑) : ℝ → AddCircle (2 * π)) := fun x y ↦ by
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal
    (by simpa [Real.dist_eq] using dist_coe_addCircle_le_abs_sub_int x y 0)

/-- The equal-weight `n`-point discrete measure on `ℝ` is a probability measure for `0 < n`. -/
private theorem isProbabilityMeasure_uniformFinset {n : ℕ} (hn : 0 < n) (q : ℕ → ℝ) :
    IsProbabilityMeasure (((n : ℝ≥0∞))⁻¹ • ∑ j ∈ Finset.range n, Measure.dirac (q j)) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)

/-- Quantile of the equal-weight `n`-point discrete measure on `ℝ` supported at sorted points
`q 0 ≤ ... ≤ q (n - 1)` equals `q k` on the open subinterval `(k / n, (k + 1) / n)`. -/
private theorem quantile_uniformFinset_eq_of_mem_Ioo {n : ℕ} (hn : 0 < n) {q : ℕ → ℝ}
    (hq : Monotone q) {k : ℕ} (hk : k < n) {t : ℝ}
    (ht0 : (k : ℝ) / n < t) (ht1 : t < ((k + 1 : ℝ)) / n) :
    (((n : ℝ≥0∞))⁻¹ • ∑ j ∈ Finset.range n, Measure.dirac (q j)).quantile t = q k := by
  set μR : Measure ℝ := ((n : ℝ≥0∞))⁻¹ • ∑ j ∈ Finset.range n, Measure.dirac (q j)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have := isProbabilityMeasure_uniformFinset hn q
  have ht_pos : 0 < t := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg k) hn_pos.le) ht0
  have ht_lt1 : t < 1 :=
    ht1.trans_le ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))
  have hcdf_eq : ∀ x : ℝ, cdf μR x =
      (n : ℝ)⁻¹ * (((Finset.range n).filter (fun j ↦ q j ≤ x)).card : ℝ) := fun x ↦ by
    rw [cdf_eq_real, Measure.real_def]
    simp only [μR, smul_apply, smul_eq_mul, finset_sum_measure_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Pi.one_apply, Set.mem_Iic,
      Finset.sum_boole, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff μR ht_pos ht_lt1, hcdf_eq]
    have hsub : Finset.range (k + 1) ⊆ (Finset.range n).filter (fun j ↦ q j ≤ q k) := by
      intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_lt_of_le hj (Nat.succ_le_of_lt hk), hq (Nat.le_of_lt_succ hj)⟩
    have hcard : ((k + 1 : ℕ) : ℝ) ≤
        (((Finset.range n).filter (fun j ↦ q j ≤ q k)).card : ℝ) := by
      have hc := Finset.card_le_card hsub; rw [Finset.card_range] at hc; exact_mod_cast hc
    calc t ≤ ((k + 1 : ℝ)) / n := ht1.le
      _ = (n : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) := by rw [div_eq_inv_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ (n : ℝ)⁻¹ * (((Finset.range n).filter (fun j ↦ q j ≤ q k)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (inv_nonneg.mpr hn_pos.le)
  · refine le_of_not_gt fun hlt ↦ ?_; obtain ⟨x, hqx, hxk⟩ := exists_between hlt
    have hle := (Measure.quantile_le_iff μR ht_pos ht_lt1).mp hqx.le; rw [hcdf_eq] at hle
    have hsub : (Finset.range n).filter (fun j ↦ q j ≤ x) ⊆ Finset.range k := by
      intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_range]
      by_contra hge; push Not at hge; linarith [hj.2, hq hge]
    have hcard : (((Finset.range n).filter (fun j ↦ q j ≤ x)).card : ℝ) ≤ (k : ℝ) := by
      have hc := Finset.card_le_card hsub; rw [Finset.card_range] at hc; exact_mod_cast hc
    have hbound : (n : ℝ)⁻¹ * (((Finset.range n).filter (fun j ↦ q j ≤ x)).card : ℝ) ≤
        (k : ℝ) / n := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hcard (inv_nonneg.mpr hn_pos.le)
    linarith

/-- Quantitative `p`-th power bound for `quantileDiscretization ν n`:
`W_p(quantileDiscretization ν n, ν)^p ≤ (2 * (2 * π)^p) / n` for `1 ≤ p` and `0 < n`. -/
theorem wassersteinEDist_quantileDiscretization_rpow_le
    (ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 0 < n) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) (quantileDiscretization ν n) ν).toReal ^ p ≤
      2 * (2 * π) ^ p / n := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set q : ℕ → ℝ := fun k ↦ periodicQuantile ν (((k + 1 : ℝ)) / n)
  have hq_mono : Monotone q := fun a b hab ↦ monotone_periodicQuantile ν (by gcongr)
  set μR : Measure ℝ := ((n : ℝ≥0∞))⁻¹ • ∑ k ∈ Finset.range n, Measure.dirac (q k)
  have hprobR := isProbabilityMeasure_uniformFinset hn q
  have hmapR : μR.map ((↑) : ℝ → AddCircle (2 * π)) = quantileDiscretization ν n := by
    rw [quantileDiscretization_of_pos ν hn]; simp only [μR]
    rw [Measure.map_smul, Measure.map_finset_sum AddCircle.measurable_mk'.aemeasurable]
    · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp [Measure.map_dirac, q]
    · exact AddCircle.measurable_mk'.aemeasurable
  have hpush : TauCeti.wassersteinEDist (ENNReal.ofReal p) (quantileDiscretization ν n) ν ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μR (liftCircleMeasure ν) := by
    rw [← hmapR, ← map_coe_liftCircleMeasure ν]
    simpa using TauCeti.wassersteinEDist_map_le_mul (p := ENNReal.ofReal p)
      measurable_edist AddCircle.measurable_mk' lipschitzWith_one_coe_addCircle
      μR (liftCircleMeasure ν)
  have hlin_split :
      (∫⁻ t in Ioo (0 : ℝ) 1, ‖μR.quantile t - (liftCircleMeasure ν).quantile t‖ₑ ^ p) =
      ∑ k ∈ Finset.range n,
        ∫⁻ t in Ioo ((k : ℝ) / n) (((k + 1 : ℝ)) / n),
          ENNReal.ofReal (|q k - periodicQuantile ν t| ^ p) := by
    have hae_union : Ioo (0 : ℝ) 1 =ᵐ[volume]
        ⋃ k ∈ Finset.range n, Ioo ((k : ℝ) / n) (((k + 1 : ℝ)) / n) := by
      have hsub : (⋃ k ∈ Finset.range n, Ioo ((k : ℝ) / n) (((k + 1 : ℝ)) / n)) ⊆
          Ioo (0 : ℝ) 1 := by
        intro t ht; simp only [mem_iUnion, Finset.mem_range, mem_Ioo] at ht ⊢
        rcases ht with ⟨k, hk, ht0, ht1⟩
        exact ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg k) hn_pos.le) ht0,
          ht1.trans_le ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))⟩
      have hdiff_sub : Ioo (0 : ℝ) 1 \
          (⋃ k ∈ Finset.range n, Ioo ((k : ℝ) / n) (((k + 1 : ℝ)) / n)) ⊆
          ((Finset.range n).image fun k : ℕ ↦ (k : ℝ) / n : Set ℝ) := by
        intro t ⟨ht, hnot⟩
        simp only [mem_iUnion, Finset.mem_range, mem_Ioo, not_exists, not_and] at hnot
        simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
        have hnt_pos : 0 < t * n := mul_pos ht.1 hn_pos; set k : ℕ := ⌊t * n⌋₊
        have hk_lt : k < n := (Nat.floor_lt hnt_pos.le).mpr
          ((lt_div_iff₀ hn_pos).mp (by rw [div_self hn_pos.ne']; exact ht.2))
        have hk_le : (k : ℝ) / n ≤ t := (div_le_iff₀ hn_pos).mpr (Nat.floor_le hnt_pos.le)
        have ht_lt : t < ((k + 1 : ℝ)) / n := by
          rw [lt_div_iff₀ hn_pos]; linarith [Nat.lt_floor_add_one (t * n)]
        refine ⟨k, hk_lt, le_antisymm hk_le ?_⟩
        by_contra hlt_k; push Not at hlt_k; exact hnot k hk_lt hlt_k ht_lt
      exact ae_eq_set.mpr
        ⟨measure_mono_null hdiff_sub ((Finset.finite_toSet _).measure_zero volume),
          measure_mono_null (by rw [Set.sdiff_eq_empty.mpr hsub]) measure_empty⟩
    have hdisj : PairwiseDisjoint (Finset.range n : Set ℕ)
        (fun k ↦ Ioo ((k : ℝ) / n) (((k + 1 : ℝ)) / n)) := by
      intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; rintro t ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have : ((i + 1 : ℝ)) / n ≤ (j : ℝ) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hn_pos.le
        linarith
      · exact hij rfl
      · have : ((j + 1 : ℝ)) / n ≤ (i : ℝ) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hn_pos.le
        linarith
    rw [Measure.restrict_congr_set hae_union,
      lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ⟨ht0, ht1⟩ ↦ ?_
    have ht_pos : 0 < t := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg k) hn_pos.le) ht0
    have ht_lt1 : t < 1 :=
      ht1.trans_le ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))
    rw [quantile_uniformFinset_eq_of_mem_Ioo hn hq_mono hk ht0 ht1,
      ← periodicQuantile_eq_quantile_liftCircleMeasure ν ht_pos ht_lt1,
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  let step : ℕ → ℝ := fun k ↦ if k = 0 then 2 * π else q k - q (k - 1)
  have hstep_nn : ∀ k : ℕ, 0 ≤ step k := fun k ↦ by
    dsimp only [step]; split_ifs <;> linarith [hq_mono (Nat.sub_le k 1), Real.two_pi_pos]
  have hterm_bound : ∀ k ∈ Finset.range n,
      (∫⁻ t in Ioo ((k : ℝ) / n) (((k + 1 : ℝ)) / n),
        ENNReal.ofReal (|q k - periodicQuantile ν t| ^ p)) ≤
      ENNReal.ofReal ((2 * π) ^ (p - 1) * step k * (1 / n)) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have hq_le_2pi : ∀ j < n, q j ≤ 2 * π := fun j hj ↦ periodicQuantile_le_two_pi_of_le_one ν
      ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hj))
    have hconst : ∀ t ∈ Ioo ((k : ℝ) / n) (((k + 1 : ℝ)) / n),
        ENNReal.ofReal (|q k - periodicQuantile ν t| ^ p) ≤
        ENNReal.ofReal ((2 * π) ^ (p - 1) * step k) := fun t ⟨ht0, ht1⟩ ↦ by
      apply ENNReal.ofReal_le_ofReal
      have hdiff_nn : 0 ≤ q k - periodicQuantile ν t :=
        sub_nonneg.mpr (monotone_periodicQuantile ν ht1.le)
      rw [abs_of_nonneg hdiff_nn]
      have hdiff_le : q k - periodicQuantile ν t ≤ step k := by
        dsimp only [step]; split_ifs with hk0
        · linarith [hq_le_2pi k hk, zero_le_periodicQuantile_of_pos ν
            (lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg k) hn_pos.le) ht0)]
        · have harg : (((k - 1 : ℕ) + 1 : ℝ)) / n = (k : ℝ) / n := by
            rw [Nat.cast_sub (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)), Nat.cast_one,
              sub_add_cancel]
          have hqp : q (k - 1) ≤ periodicQuantile ν t := by
            dsimp only [q]; rw [harg]; exact monotone_periodicQuantile ν ht0.le
          linarith
      have hstep_le : step k ≤ 2 * π := by
        dsimp only [step]; split_ifs with hk0
        · exact le_rfl
        · have hk1_pos : (0 : ℝ) < (((k - 1 : ℕ) + 1 : ℝ)) / n := by
            have : (0 : ℝ) < ((k - 1 : ℕ) + 1 : ℝ) := by positivity
            exact div_pos this hn_pos
          linarith [hq_le_2pi k hk, zero_le_periodicQuantile_of_pos ν hk1_pos]
      exact (Real.rpow_le_rpow hdiff_nn hdiff_le hp_pos.le).trans_eq
        (by conv_lhs => rw [← sub_add_cancel p 1, Real.rpow_add_one' (hstep_nn k) (by linarith)])
        |>.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hstep_nn k) hstep_le (sub_nonneg.mpr hp)) (hstep_nn k))
    refine (setLIntegral_mono' measurableSet_Ioo hconst).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioo, show ((k + 1 : ℝ)) / n - (k : ℝ) / n = 1 / n by ring,
      ← ENNReal.ofReal_mul (p := (2 * π) ^ (p - 1) * step k)
        (mul_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _) (hstep_nn k))]
  have hsum_bound :
      (∑ k ∈ Finset.range n,
        ∫⁻ t in Ioo ((k : ℝ) / n) (((k + 1 : ℝ)) / n),
          ENNReal.ofReal (|q k - periodicQuantile ν t| ^ p)) ≤
      ENNReal.ofReal (2 * (2 * π) ^ p / n) := by
    refine (Finset.sum_le_sum hterm_bound).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _) (hstep_nn k)) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_rw : (∑ k ∈ Finset.range n, (2 * π) ^ (p - 1) * step k * (1 / n)) =
        (2 * π) ^ (p - 1) * (1 / n) *
          (2 * π + ∑ j ∈ Finset.range (n - 1), (q (j + 1) - q j)) := by
      rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
      rw [Finset.sum_range_succ', Nat.succ_sub_one]
      have htail : (∑ j ∈ Finset.range m, (2 * π) ^ (p - 1) * step (j + 1) * (1 / ↑(m + 1))) =
          (2 * π) ^ (p - 1) * (1 / ↑(m + 1)) * ∑ j ∈ Finset.range m, (q (j + 1) - q j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [step, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]; ring
      rw [show step 0 = 2 * π by simp [step], htail]; ring
    rw [hsum_rw, Finset.sum_range_sub q (n - 1)]
    have hq_last : q (n - 1) ≤ 2 * π := periodicQuantile_le_two_pi_of_le_one ν (by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one, sub_add_cancel, div_self hn_pos.ne'])
    have hq_first : 0 ≤ q 0 := zero_le_periodicQuantile_of_pos ν (by positivity)
    have hp_eq : (2 * π) ^ (p - 1) * (2 * π) = (2 * π) ^ p := by
      conv_rhs => rw [← sub_add_cancel p 1, Real.rpow_add_one' Real.two_pi_pos.le (by linarith)]
    calc (2 * π) ^ (p - 1) * (1 / n) * (2 * π + (q (n - 1) - q 0))
        ≤ (2 * π) ^ (p - 1) * (1 / n) * (2 * (2 * π)) := mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _) (by positivity))
      _ = 2 * (2 * π) ^ p / n := by rw [← hp_eq]; ring
  have hw_rpow :
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (quantileDiscretization ν n) ν ^ p ≤
      ENNReal.ofReal (2 * (2 * π) ^ p / n) := by
    calc TauCeti.wassersteinEDist (ENNReal.ofReal p) (quantileDiscretization ν n) ν ^ p
        ≤ TauCeti.wassersteinEDist (ENNReal.ofReal p) μR (liftCircleMeasure ν) ^ p :=
          ENNReal.rpow_le_rpow hpush hp_pos.le
      _ ≤ eLpNorm (fun t ↦ μR.quantile t - (liftCircleMeasure ν).quantile t) (ENNReal.ofReal p)
            (volume.restrict (Ioo (0 : ℝ) 1)) ^ (ENNReal.ofReal p).toReal := by
          rw [ENNReal.toReal_ofReal hp_pos.le]
          exact ENNReal.rpow_le_rpow (TauCeti.wassersteinEDist_le_eLpNorm_quantile_sub
            (ENNReal.ofReal p) μR (liftCircleMeasure ν)) hp_pos.le
      _ = ∑ k ∈ Finset.range n,
            ∫⁻ t in Ioo ((k : ℝ) / n) (((k + 1 : ℝ)) / n),
              ENNReal.ofReal (|q k - periodicQuantile ν t| ^ p) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
            (f := fun t ↦ μR.quantile t - (liftCircleMeasure ν).quantile t)
            (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
            (((Measure.measurable_quantile μR).sub (Measure.measurable_quantile _)).aemeasurable
              |>.aestronglyMeasurable),
            ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
            ENNReal.rpow_one]
          exact hlin_split
      _ ≤ ENNReal.ofReal (2 * (2 * π) ^ p / n) := hsum_bound
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_rpow
  rwa [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)] at hreal

/-- **Algorithm 1 explicit `O(n^{-1/p})` discretization error bound.** For `1 ≤ p` and `0 < n`,
`W_p(quantileDiscretization ν n, ν) ≤ 2 * π * (2 / n)^{1 / p}`. -/
theorem wassersteinEDist_quantileDiscretization_le
    (ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 0 < n) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) (quantileDiscretization ν n) ν).toReal ≤
      2 * π * ((2 : ℝ) / n) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hrpow := wassersteinEDist_quantileDiscretization_rpow_le ν hp hn
  rw [show 2 * (2 * π) ^ p / (n : ℝ) = (2 * π * ((2 : ℝ) / n) ^ (1 / p)) ^ p by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]; ring] at hrpow
  exact (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (by positivity) hp_pos).mp hrpow

/-- Uniform upper bound `W_p(quantileDiscretization ν n, ν) ≤ 2 * π` for `0 < n`. -/
theorem wassersteinEDist_quantileDiscretization_le_two_pi (p : ℝ≥0∞)
    (ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n) :
    (TauCeti.wassersteinEDist p (quantileDiscretization ν n) ν).toReal ≤ 2 * π := by
  have := isProbabilityMeasure_quantileDiscretization ν hn
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_addCircle_le_ofReal_pi p (quantileDiscretization ν n) ν)
  rw [ENNReal.toReal_ofReal Real.pi_pos.le] at h1; linarith [Real.pi_pos]

/-- **Algorithm 1 asymptotic convergence.** For every `1 ≤ p` and circular probability measure
`ν`, `W_p(quantileDiscretization ν n, ν) → 0` as `n → ∞`. -/
theorem tendsto_wassersteinEDist_quantileDiscretization
    (ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (quantileDiscretization ν n) ν).toReal) atTop (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hrpow : Tendsto (fun n : ℕ ↦ 2 * π * ((2 : ℝ) / n) ^ (1 / p)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 2 * π * (0 : ℝ) ^ (1 / p) by
      rw [Real.zero_rpow (one_div_ne_zero hp_pos.ne'), mul_zero]]
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.div_atTop
      tendsto_natCast_atTop_atTop).rpow_const (Or.inr (one_div_nonneg.mpr hp_pos.le)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (by filter_upwards [eventually_gt_atTop 0] with n hn
        exact wassersteinEDist_quantileDiscretization_le ν hp hn)

/-- **Algorithm 1 objective approximation convergence (`West_circle_arxiv_v2.tex`, line 176).**
For `1 ≤ p` and circular probability measures `qhat, pθ`,
`|W_p(qhat, quantileDiscretization pθ n) - W_p(qhat, pθ)| → 0` as `n → ∞`. -/
theorem tendsto_abs_wassersteinEDist_sub_quantileDiscretization
    (qhat pθ : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure qhat] [IsProbabilityMeasure pθ]
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n ↦
      |(TauCeti.wassersteinEDist (ENNReal.ofReal p) qhat (quantileDiscretization pθ n)).toReal -
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) qhat pθ).toReal|) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_wassersteinEDist_quantileDiscretization pθ hp)
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := isProbabilityMeasure_quantileDiscretization pθ hn
  exact abs_wassersteinEDist_sub_le_quantileDiscretization qhat (quantileDiscretization pθ n) pθ hp

end Papers.arxiv_2510_18367
