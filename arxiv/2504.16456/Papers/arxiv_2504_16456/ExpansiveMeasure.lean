module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Morales, "A measure-theoretic
   expansion exponent", arXiv:2504.16456, https://arxiv.org/abs/2504.16456. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.MeasureExpansive
public import Papers.arxiv_2504_16456.ExpansionExponent

/-!
# Positive Measure-Expansivity from Positive Expansion Exponent

This module establishes that any invariant measure with null singletons and a positive
measure-theoretic expansion exponent for a Borel measurable map on a metric space is positively
measure-expansive, and deduces an equicontinuity obstruction on Lindelöf metric spaces equipped with
an invariant Borel probability measure with null singletons.

## Main declarations

- `Papers.arxiv_2504_16456.theorem_B_with`: if `T : X → X` preserves a `NullSingletonClass`
  Borel measure `μ` on a metric space and satisfies the pointwise null failure-set condition at
  factor `k > 1` and radius `ε > 0`, then `T` is positively measure-expansive with respect to `μ`
  at constant `ε / 2`.
- `Papers.arxiv_2504_16456.theorem_B`: every `NullSingletonClass` invariant Borel measure `μ` with
  `0 < expansionExponentMeasure T μ` makes `T` positively measure-expansive.
- `Papers.arxiv_2504_16456.corollary_2`: a map on a Lindelöf metric space whose forward iterates
  are equicontinuous at every point admits no `NullSingletonClass` invariant Borel probability
  measure with positive expansion exponent.

## Source correspondence

- `main.tex` (`arXiv:2504.16456`):
  - Theorem B (`\label{walter}`, lines 244–247 and 433–495): `theorem_B_with`, `theorem_B`.
  - Corollary 2 (lines 256–258): `corollary_2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_16456

open Dynamics Filter MeasureTheory Set
open PaperLib.Dynamics
open scoped Topology

section TheoremB

private lemma forwardLocalStableSet_sdiff_singleton_subset {X : Type*} [MetricSpace X]
    {T : X → X} {k ε : ℝ} (hk : 1 < k) (hε : 0 < ε) (x : X) :
    forwardLocalStableSet T (ε / 2) x \ {x} ⊆
      ⋃ i : ℕ, T^[i] ⁻¹'
        (Metric.ball (T^[i] x) ε \
          {y ∈ Metric.ball (T^[i] x) ε | k * dist (T^[i] x) y ≤ dist (T (T^[i] x)) (T y)}) := by
  intro y hy
  rcases hy with ⟨hy_stab, hy_ne⟩
  have hy_ne' : y ≠ x := hy_ne
  by_contra hnot_mem
  rw [mem_iUnion] at hnot_mem
  push Not at hnot_mem
  have hgood : ∀ i : ℕ,
      T^[i] y ∈ {z ∈ Metric.ball (T^[i] x) ε |
        k * dist (T^[i] x) z ≤ dist (T (T^[i] x)) (T z)} := by
    intro i
    have hball : T^[i] y ∈ Metric.ball (T^[i] x) ε := by
      rw [Metric.mem_ball]
      exact (mem_forwardLocalStableSet_iff.mp hy_stab i).trans_lt (half_lt_self hε)
    have hnot_diff := hnot_mem i
    rw [mem_preimage, Set.mem_sdiff] at hnot_diff
    by_contra hnot_C
    exact hnot_diff ⟨hball, hnot_C⟩
  have hpow : ∀ n : ℕ, k ^ n * dist x y ≤ dist (T^[n] x) (T^[n] y) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hk_nonneg : 0 ≤ k := zero_le_one.trans hk.le
      have hstep : k * dist (T^[n] x) (T^[n] y) ≤ dist (T (T^[n] x)) (T (T^[n] y)) :=
        (hgood n).2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc
        k ^ (n + 1) * dist x y = k * (k ^ n * dist x y) := by rw [pow_succ', mul_assoc]
        _ ≤ k * dist (T^[n] x) (T^[n] y) := mul_le_mul_of_nonneg_left ih hk_nonneg
        _ ≤ dist (T (T^[n] x)) (T (T^[n] y)) := hstep
  have hle_bound : ∀ n : ℕ, dist x y ≤ (ε / 2) * (k⁻¹) ^ n := by
    intro n
    have hkn_pos : 0 < k ^ n := pow_pos (zero_lt_one.trans hk) n
    have hstab_n : dist (T^[n] x) (T^[n] y) ≤ ε / 2 := by
      rw [dist_comm]
      exact mem_forwardLocalStableSet_iff.mp hy_stab n
    have hmul : dist x y * k ^ n ≤ ε / 2 := by
      rw [mul_comm]
      exact (hpow n).trans hstab_n
    calc
      dist x y ≤ (ε / 2) / k ^ n := (le_div_iff₀ hkn_pos).mpr hmul
      _ = (ε / 2) * (k⁻¹) ^ n := by rw [div_eq_mul_inv, inv_pow]
  have htend : Tendsto (fun n : ℕ ↦ (ε / 2) * (k⁻¹) ^ n) atTop (nhds 0) := by
    have hinv_pow : Tendsto (fun n : ℕ ↦ (k⁻¹) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hk.le))
        (inv_lt_one_of_one_lt₀ hk)
    simpa only [mul_zero] using tendsto_const_nhds.mul hinv_pow
  have hdist_le : dist x y ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall hle_bound)
  have hdist_zero : dist x y = 0 := le_antisymm hdist_le dist_nonneg
  exact hy_ne' (eq_of_dist_eq_zero hdist_zero).symm

/-- If a Borel measurable map `T : X → X` on a metric space preserves a `NullSingletonClass`
measure `μ` and there exist `k > 1` and `ε > 0` such that the failure set
`{y ∈ B(x, ε) | dist (T x) (T y) < k * dist x y}` has `μ`-measure zero for every `x : X`, then
`T` is positively measure-expansive with respect to `μ` at constant `ε / 2`. -/
theorem theorem_B_with {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ : Measure X} [NullSingletonClass μ] (hinv : MeasurePreserving T μ μ)
    {k ε : ℝ} (hk : 1 < k) (hε : 0 < ε)
    (hnull : ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < k * dist x y} = 0) :
    IsPositivelyExpansiveMeasureWith (ε / 2) T μ := by
  refine isPositivelyExpansiveMeasureWith_iff.mpr ⟨half_pos hε, fun x ↦ ?_⟩
  let C : X → Set X := fun z ↦ {y ∈ Metric.ball z ε | k * dist z y ≤ dist (T z) (T y)}
  have hdiff_eq : ∀ z : X,
      Metric.ball z ε \ C z = {y ∈ Metric.ball z ε | dist (T z) (T y) < k * dist z y} := by
    intro z
    ext y
    simp only [C, Set.mem_sdiff, mem_sep_iff, not_and, not_le]
    exact ⟨fun ⟨hy, hlt⟩ ↦ ⟨hy, hlt hy⟩, fun ⟨hy, hlt⟩ ↦ ⟨hy, fun _ ↦ hlt⟩⟩
  have hmeas : ∀ z : X, MeasurableSet (Metric.ball z ε \ C z) := by
    intro z
    rw [hdiff_eq z]
    have hset : {y ∈ Metric.ball z ε | dist (T z) (T y) < k * dist z y} =
        Metric.ball z ε ∩ {y | dist (T z) (T y) < k * dist z y} := rfl
    rw [hset]
    exact measurableSet_ball.inter <| measurableSet_lt
      ((continuous_const.dist continuous_id).measurable.comp hinv.measurable)
      (continuous_const.mul (continuous_const.dist continuous_id)).measurable
  have hpre_null : ∀ i : ℕ, μ (T^[i] ⁻¹' (Metric.ball (T^[i] x) ε \ C (T^[i] x))) = 0 := by
    intro i
    rw [(hinv.iterate i).measure_preimage (hmeas (T^[i] x)).nullMeasurableSet,
      hdiff_eq (T^[i] x)]
    exact hnull (T^[i] x)
  have hdiff_null : μ (forwardLocalStableSet T (ε / 2) x \ {x}) = 0 :=
    measure_mono_null (forwardLocalStableSet_sdiff_singleton_subset hk hε x)
      (measure_iUnion_null hpre_null)
  exact measure_mono_null (Set.subset_sdiff_union (forwardLocalStableSet T (ε / 2) x) {x})
    (measure_union_null hdiff_null (measure_singleton x))

/-- Every invariant `NullSingletonClass` Borel measure `μ` with positive measure-theoretic
expansion exponent for a map `T : X → X` on a metric space makes `T` positively
measure-expansive. -/
theorem theorem_B {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ : Measure X} [NullSingletonClass μ]
    (hinv : MeasurePreserving T μ μ) (hexp : 0 < expansionExponentMeasure T μ) :
    IsPositivelyExpansiveMeasure T μ := by
  obtain ⟨k, hk, ε, hε, hnull⟩ := zero_lt_expansionExponentMeasure_iff.mp hexp
  exact (theorem_B_with hinv hk hε hnull).isPositivelyExpansiveMeasure

end TheoremB

section Corollary2

/-- On a Lindelöf metric space, a self-map `T : X → X` whose forward iterates are equicontinuous
at every point admits no invariant `NullSingletonClass` Borel probability measure with positive
expansion exponent. -/
theorem corollary_2 {X : Type*} [MetricSpace X] [LindelofSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : X → X} (heq : ∀ x : X, EquicontinuousAt (fun i : ℕ ↦ T^[i]) x)
    {μ : Measure X} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hinv : MeasurePreserving T μ μ) :
    ¬ 0 < expansionExponentMeasure T μ :=
  fun hexp ↦ not_isPositivelyExpansiveMeasure_of_equicontinuousAt_prob μ heq (theorem_B hinv hexp)

end Corollary2

end Papers.arxiv_2504_16456
