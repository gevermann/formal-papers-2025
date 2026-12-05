/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the
   probability of intersection", arXiv:2507.10329, https://arxiv.org/abs/2507.10329, DOI:
   https://doi.org/10.1017/s0963548326100492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ZeroFreePoly.Neighborhood
public import PaperLib.Probability.Independence.ProductCoords
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Intersection Polynomial, Analytic Bounds, and Polymer Factorization

This module formalizes the symmetric intersection sums `(1.2.4)`, the univariate intersection
polynomial `(2.1.1)`–`(2.1.2)` and its powerset expansion `(4.1.1)`, the analytic and coordinate
bounds on `f_i = 1 - z * [A_i]` from Section `(2.2)`, and the compatible polymer weight
factorization of Section `(4.1)` from Alexander Barvinok, *Computing the probability of
intersection* (`markov.tex`, `arXiv:2507.10329`).

## Main declarations

All declarations live in `Papers.arxiv_2507_10329`:

- `intersectionSymmSum`, `intersectionSymmSum_def`, `intersectionSymmSum_zero`,
  `intersectionSymmSum_eq_zero_of_lt`, `intersectionSymmSum_nonneg`: symmetric sums of `k`-wise
  event intersection probabilities.
- `intersectionPoly`, `intersectionPoly_def`, `coeff_intersectionPoly`,
  `intersectionPoly_natDegree_le`, `intersectionPoly_eval_zero`,
  `iteratedDeriv_intersectionPoly_zero`, `intersectionPoly_eval_complex_eq_sum_powerset`,
  `intersectionPoly_eval_complex_eq_integral`, `intersectionPoly_eval_eq_integral`,
  `intersectionPoly_eval_one`: the intersection polynomial and its derivative, powerset, and
  integral representations.
- `infDist_one_sub_unitInterval`, `norm_one_sub_mul_indicator_le`: Euclidean distance reflection
  invariance for `[0, 1] ⊂ ℂ` and modulus bound for `1 - z * [A]`.
- `essentialCoords_one_sub_mul_indicator_subset`, `dependsOn_one_sub_mul_indicator`,
  `essentialCoordFinset_one_sub_mul_indicator_subset`,
  `coordConflictGraph_one_sub_mul_indicator_le`:
  coordinate-dependence and conflict-graph bounds for `1 - z * [A]`.
- `measurable_one_sub_mul_indicator`, `measureReal_one_sub_mul_indicator_ne_one_le`: measurability
  and support-measure bound for `1 - z * [A]`.
- `polymerWeight`, `polymerWeight_def`, `polymerWeight_empty`,
  `intersectionPoly_eval_complex_eq_sum_polymerWeight`, `indepSet_biInter_of_compatible`,
  `polymerWeight_eq_prod_of_compatible`, `polymerWeight_biUnion_of_pairwise_compatible`: polymer
  expansion and multiplicative factorization across compatible event blocks under `Measure.pi μ`.

## Source correspondence

- `markov.tex`:
  - Section `(1.2)` (`(1.2.4)`): `intersectionSymmSum`.
  - Section `(2.1)` (`(2.1.1)` and `(2.1.2)`): `intersectionPoly`,
    `intersectionPoly_eval_complex_eq_integral`, `intersectionPoly_eval_eq_integral`,
    `intersectionPoly_eval_one`, `iteratedDeriv_intersectionPoly_zero`.
  - Section `(2.2)` (lines 176–185): `infDist_one_sub_unitInterval`,
    `norm_one_sub_mul_indicator_le`, `dependsOn_one_sub_mul_indicator`,
    `essentialCoordFinset_one_sub_mul_indicator_subset`,
    `coordConflictGraph_one_sub_mul_indicator_le`, `measurable_one_sub_mul_indicator`,
    `measureReal_one_sub_mul_indicator_ne_one_le`.
  - Section `(4.1)` (`(4.1.1)` and compatible subgraph factorization):
    `intersectionPoly_eval_complex_eq_sum_powerset`, `polymerWeight`,
    `indepSet_biInter_of_compatible`, `polymerWeight_eq_prod_of_compatible`,
    `polymerWeight_biUnion_of_pairwise_compatible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_10329

open Finset Function MeasureTheory ProbabilityTheory
open scoped Polynomial

section IntersectionSymmSum

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The `k`-th symmetric intersection sum `σ_k = ∑_{S : |S| = k} P(⋂ i ∈ S, A i)` of a finite
family of events `A : Fin n → Set Ω` under `P`. -/
noncomputable def intersectionSymmSum (P : Measure Ω) (A : Fin n → Set Ω) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, P.real (⋂ i ∈ S, A i)

/-- Definitional unfolding of `intersectionSymmSum`. -/
lemma intersectionSymmSum_def (P : Measure Ω) (A : Fin n → Set Ω) (k : ℕ) :
    intersectionSymmSum P A k =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, P.real (⋂ i ∈ S, A i) := by rfl

/-- The `0`-th symmetric intersection sum under a probability measure equals `1`. -/
@[simp, grind =]
theorem intersectionSymmSum_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Fin n → Set Ω) :
    intersectionSymmSum P A 0 = 1 := by
  simp [intersectionSymmSum_def]

/-- For `n < k`, there are no `k`-element subsets of `Fin n`, so
`intersectionSymmSum P A k = 0`. -/
@[simp]
theorem intersectionSymmSum_eq_zero_of_lt (P : Measure Ω) (A : Fin n → Set Ω)
    {k : ℕ} (hk : n < k) :
    intersectionSymmSum P A k = 0 := by
  have hcard : (Finset.univ : Finset (Fin n)).card < k := by simpa using hk
  simp [intersectionSymmSum_def, Finset.powersetCard_eq_empty.mpr hcard]

/-- Every symmetric intersection sum is nonnegative. -/
theorem intersectionSymmSum_nonneg (P : Measure Ω) (A : Fin n → Set Ω) (k : ℕ) :
    0 ≤ intersectionSymmSum P A k :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

end IntersectionSymmSum

section IntersectionPoly

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The univariate intersection polynomial `∑ k ≤ n, (-1)^k * σ_k * X^k` associated to events
`A : Fin n → Set Ω` under `P`. -/
noncomputable def intersectionPoly (P : Measure Ω) (A : Fin n → Set Ω) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : ℝ) ^ k * intersectionSymmSum P A k) * Polynomial.X ^ k

/-- Definitional unfolding of `intersectionPoly`. -/
lemma intersectionPoly_def (P : Measure Ω) (A : Fin n → Set Ω) :
    intersectionPoly P A =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℝ) ^ k * intersectionSymmSum P A k) * Polynomial.X ^ k := by rfl

/-- The `k`-th coefficient of `intersectionPoly P A` is `(-1)^k * intersectionSymmSum P A k` for
all `k : ℕ`. -/
@[simp, grind =]
theorem coeff_intersectionPoly (P : Measure Ω) (A : Fin n → Set Ω) (k : ℕ) :
    (intersectionPoly P A).coeff k = (-1 : ℝ) ^ k * intersectionSymmSum P A k := by
  rw [intersectionPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < n + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Ne.symm hbk]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hk))
  · have hnlt : n < k := by omega
    rw [intersectionSymmSum_eq_zero_of_lt P A hnlt, mul_zero, Finset.sum_eq_zero]
    intro b hb
    have hbk : k ≠ b := by
      have hbn : b < n + 1 := Finset.mem_range.mp hb
      omega
    simp [hbk]

/-- The degree of `intersectionPoly P A` is at most `n`. -/
theorem intersectionPoly_natDegree_le (P : Measure Ω) (A : Fin n → Set Ω) :
    (intersectionPoly P A).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_intersectionPoly, intersectionSymmSum_eq_zero_of_lt P A hk, mul_zero]

/-- On a probability space, `intersectionPoly P A` evaluates to `1` at `0`. -/
@[simp]
theorem intersectionPoly_eval_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Fin n → Set Ω) :
    (intersectionPoly P A).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_intersectionPoly, intersectionSymmSum_zero]
  simp

/-- The `k`-th iterated derivative of `t ↦ (intersectionPoly P A).eval t` at `0` equals
`(-1)^k * k! * intersectionSymmSum P A k`. -/
theorem iteratedDeriv_intersectionPoly_zero (P : Measure Ω) (A : Fin n → Set Ω) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ (intersectionPoly P A).eval t) 0 =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * intersectionSymmSum P A k := by
  rw [Polynomial.iteratedDeriv_eval_zero, coeff_intersectionPoly]
  ring

/-- Powerset expansion `(4.1.1)` of the complex evaluation of `intersectionPoly P A` at `z : ℂ`. -/
theorem intersectionPoly_eval_complex_eq_sum_powerset (P : Measure Ω) (A : Fin n → Set Ω)
    (z : ℂ) :
    ((intersectionPoly P A).map (algebraMap ℝ ℂ)).eval z =
      ∑ S : Finset (Fin n), (-1 : ℂ) ^ S.card * z ^ S.card * (P.real (⋂ i ∈ S, A i) : ℂ) := by
  have hrange :
      ((intersectionPoly P A).map (algebraMap ℝ ℂ)).eval z =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * z ^ k * (intersectionSymmSum P A k : ℂ) := by
    rw [intersectionPoly_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.coe_algebraMap]
    push_cast
    ring
  rw [hrange]
  have hpow :
      (∑ S : Finset (Fin n),
          (-1 : ℂ) ^ S.card * z ^ S.card * (P.real (⋂ i ∈ S, A i) : ℂ)) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (-1 : ℂ) ^ S.card * z ^ S.card * (P.real (⋂ i ∈ S, A i) : ℂ) := by
    have h1 :
        (∑ S : Finset (Fin n),
            (-1 : ℂ) ^ S.card * z ^ S.card * (P.real (⋂ i ∈ S, A i) : ℂ)) =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            (-1 : ℂ) ^ S.card * z ^ S.card * (P.real (⋂ i ∈ S, A i) : ℂ) := by
      simp [Finset.powerset_univ]
    rw [h1, Finset.powerset_card_biUnion, Finset.sum_biUnion]
    · simp only [Finset.card_univ, Fintype.card_fin]
    · exact fun i _ j _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _
  rw [hpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intersectionSymmSum_def]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [(Finset.mem_powersetCard.mp hS).2]

private lemma prod_indicator_eq_biInter {α : Type*} {R : Type*} [CommRing R]
    (A : Fin n → Set α) (S : Finset (Fin n)) (x : α) :
    ∏ i ∈ S, (A i).indicator (fun _ ↦ (1 : R)) x =
      (⋂ i ∈ S, A i).indicator (fun _ ↦ (1 : R)) x := by
  classical
  by_cases hx : x ∈ ⋂ i ∈ S, A i
  · rw [Set.indicator_of_mem hx]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    exact Set.indicator_of_mem (Set.mem_iInter₂.mp hx i hi) _
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_iInter, not_forall] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact Finset.prod_eq_zero hi (Set.indicator_of_notMem hxi _)

/-- Complex integral representation `(2.1.1)` of `intersectionPoly P A`:
`((intersectionPoly P A).map (algebraMap ℝ ℂ)).eval z =
∫ x, ∏ i : Fin n, (1 - z * (A i).indicator (fun _ ↦ (1 : ℂ)) x) ∂P`. -/
theorem intersectionPoly_eval_complex_eq_integral (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Fin n → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (z : ℂ) :
    ((intersectionPoly P A).map (algebraMap ℝ ℂ)).eval z =
      ∫ x, ∏ i : Fin n, (1 - z * (A i).indicator (fun _ ↦ (1 : ℂ)) x) ∂P := by
  have hprod : ∀ x : Ω,
      ∏ i : Fin n, (1 - z * (A i).indicator (fun _ ↦ (1 : ℂ)) x) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          ((-1 : ℂ) ^ S.card * z ^ S.card) *
            (⋂ i ∈ S, A i).indicator (fun _ ↦ (1 : ℂ)) x := by
    intro x
    rw [Finset.prod_sub]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
      prod_indicator_eq_biInter, mul_assoc]
  simp_rw [hprod]
  have hint : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      Integrable (fun x : Ω ↦
        ((-1 : ℂ) ^ S.card * z ^ S.card) *
          (⋂ i ∈ S, A i).indicator (fun _ ↦ (1 : ℂ)) x) P := by
    intro S _
    have hS : MeasurableSet (⋂ i ∈ S, A i) :=
      MeasurableSet.biInter S.countable_toSet fun i _ ↦ hA i
    exact ((integrable_const (1 : ℂ)).indicator hS).const_mul _
  rw [MeasureTheory.integral_finsetSum _ hint]
  have hterm : ∀ S : Finset (Fin n),
      ∫ x : Ω,
        ((-1 : ℂ) ^ S.card * z ^ S.card) *
          (⋂ i ∈ S, A i).indicator (fun _ ↦ (1 : ℂ)) x ∂P =
        (-1 : ℂ) ^ S.card * z ^ S.card * (P.real (⋂ i ∈ S, A i) : ℂ) := by
    intro S
    have hS : MeasurableSet (⋂ i ∈ S, A i) :=
      MeasurableSet.biInter S.countable_toSet fun i _ ↦ hA i
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator hS,
      MeasureTheory.setIntegral_const, Complex.real_smul, mul_one]
  simp_rw [hterm]
  rw [intersectionPoly_eval_complex_eq_sum_powerset]
  simp [Finset.powerset_univ]

/-- Real integral representation of `intersectionPoly P A`:
`(intersectionPoly P A).eval t =
∫ x, ∏ i : Fin n, (1 - t * (A i).indicator (fun _ ↦ (1 : ℝ)) x) ∂P`. -/
theorem intersectionPoly_eval_eq_integral (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Fin n → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (t : ℝ) :
    (intersectionPoly P A).eval t =
      ∫ x, ∏ i : Fin n, (1 - t * (A i).indicator (fun _ ↦ (1 : ℝ)) x) ∂P := by
  apply Complex.ofReal_injective
  have hlhs : (((intersectionPoly P A).eval t : ℝ) : ℂ) =
      ((intersectionPoly P A).map (algebraMap ℝ ℂ)).eval (t : ℂ) := by
    simpa [Complex.coe_algebraMap] using
      (Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := intersectionPoly P A) t).symm
  have hrhs :
      ((∫ x, ∏ i : Fin n, (1 - t * (A i).indicator (fun _ ↦ (1 : ℝ)) x) ∂P : ℝ) : ℂ) =
        ∫ x, ∏ i : Fin n, (1 - (t : ℂ) * (A i).indicator (fun _ ↦ (1 : ℂ)) x) ∂P := by
    have hof :
        ∫ x, ((∏ i : Fin n, (1 - t * (A i).indicator (fun _ ↦ (1 : ℝ)) x) : ℝ) : ℂ) ∂P =
          ((∫ x, ∏ i : Fin n, (1 - t * (A i).indicator (fun _ ↦ (1 : ℝ)) x) ∂P : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hof]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hx : x ∈ A i <;> simp [hx]
  rw [hlhs, hrhs]
  exact intersectionPoly_eval_complex_eq_integral P hA (t : ℂ)

/-- Evaluating `intersectionPoly P A` at `1` equals `P.real (⋂ i : Fin n, (A i)ᶜ)`. -/
theorem intersectionPoly_eval_one (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Fin n → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    (intersectionPoly P A).eval 1 = P.real (⋂ i : Fin n, (A i)ᶜ) := by
  rw [intersectionPoly_eval_eq_integral P hA 1]
  have hind : ∀ x : Ω,
      ∏ i : Fin n, (1 - (1 : ℝ) * (A i).indicator (fun _ ↦ (1 : ℝ)) x) =
        (⋂ i : Fin n, (A i)ᶜ).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    have hfac : ∀ i : Fin n,
        1 - (1 : ℝ) * (A i).indicator (fun _ ↦ (1 : ℝ)) x =
          (A i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x := by
      intro i
      by_cases hx : x ∈ A i <;> simp [hx]
    simp_rw [hfac]
    simpa using prod_indicator_eq_biInter (R := ℝ) (fun i ↦ (A i)ᶜ) Finset.univ x
  simp_rw [hind]
  have hcompl : MeasurableSet (⋂ i : Fin n, (A i)ᶜ) :=
    MeasurableSet.iInter fun i ↦ (hA i).compl
  rw [MeasureTheory.integral_indicator hcompl, MeasureTheory.setIntegral_const, smul_eq_mul,
    mul_one]

end IntersectionPoly

section UnitIntervalBounds

/-- Distance to `Complex.unitInterval` is invariant under `z ↦ 1 - z`. -/
theorem infDist_one_sub_unitInterval (z : ℂ) :
    Metric.infDist (1 - z) Complex.unitInterval = Metric.infDist z Complex.unitInterval := by
  rw [Complex.infDist_unitInterval_eq, Complex.infDist_unitInterval_eq]
  have hmin : min (max (1 - z).re 0) 1 = 1 - min (max z.re 0) 1 := by
    rw [Complex.sub_re, Complex.one_re]
    rcases le_total z.re 0 with hz0 | hz0
    · have h1 : 1 ≤ 1 - z.re := by linarith
      rw [max_eq_right hz0, min_eq_left zero_le_one,
        max_eq_left (zero_le_one.trans h1), min_eq_right h1, sub_zero]
    · rcases le_total z.re 1 with hz1 | hz1
      · have h0 : 0 ≤ 1 - z.re := sub_nonneg.mpr hz1
        have h1 : 1 - z.re ≤ 1 := sub_le_self _ hz0
        rw [max_eq_left hz0, min_eq_left hz1, max_eq_left h0, min_eq_left h1]
      · have h0 : 1 - z.re ≤ 0 := sub_nonpos.mpr hz1
        rw [max_eq_left hz0, min_eq_right hz1, max_eq_right h0, min_eq_left zero_le_one,
          sub_self]
  rw [hmin]
  have hcast : ((1 - min (max z.re 0) 1 : ℝ) : ℂ) = 1 - ((min (max z.re 0) 1 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.dist_eq, Complex.dist_eq]
  have hsub : (1 - z) - (1 - ((min (max z.re 0) 1 : ℝ) : ℂ)) =
      -(z - ((min (max z.re 0) 1 : ℝ) : ℂ)) := by ring
  rw [hsub, norm_neg]

/-- Modulus bound for `1 - z * [A]` when `z` lies within closed distance `r` of
`Complex.unitInterval`. -/
theorem norm_one_sub_mul_indicator_le {r : ℝ} (hr : 0 ≤ r) {z : ℂ}
    (hz : Metric.infDist z Complex.unitInterval ≤ r) {Ω : Type*} (A : Set Ω) (x : Ω) :
    ‖1 - z * (A.indicator (fun _ ↦ (1 : ℂ)) x)‖ ≤ 1 + r := by
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, mul_one]
    refine Complex.norm_le_one_add_of_infDist_unitInterval_le ?_
    rwa [infDist_one_sub_unitInterval]
  · rw [Set.indicator_of_notMem hx, mul_zero, sub_zero, norm_one]
    exact le_add_of_nonneg_right hr

end UnitIntervalBounds

section OneSubMulIndicator

/-- The essential coordinates of `1 - z * [A]` are contained in those of `x ↦ x ∈ A`. -/
theorem essentialCoords_one_sub_mul_indicator_subset {ι : Type*} {Ω : ι → Type*}
    (z : ℂ) (A : Set (Π i, Ω i)) :
    essentialCoords (fun x ↦ 1 - z * (A.indicator (fun _ ↦ (1 : ℂ)) x)) ⊆
      essentialCoords (fun x ↦ x ∈ A) := by
  rintro j ⟨x, y, hxy, hne⟩
  refine mem_essentialCoords_iff.mpr ⟨x, y, hxy, fun heq ↦ hne ?_⟩
  dsimp only
  by_cases hx : x ∈ A
  · have hy : y ∈ A := heq ▸ hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  · have hy : y ∉ A := fun h ↦ hx (heq.symm ▸ h)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]

/-- `1 - z * [A]` depends only on the essential coordinates of `x ↦ x ∈ A`. -/
theorem dependsOn_one_sub_mul_indicator {ι : Type*} [Finite ι] {Ω : ι → Type*}
    (z : ℂ) (A : Set (Π i, Ω i)) :
    DependsOn (fun x ↦ 1 - z * (A.indicator (fun _ ↦ (1 : ℂ)) x))
      (essentialCoords fun x ↦ x ∈ A) :=
  dependsOn_iff_essentialCoords_subset.mpr (essentialCoords_one_sub_mul_indicator_subset z A)

/-- Finite set inclusion of essential coordinates for `1 - z * [A]` into those of `x ↦ x ∈ A`. -/
theorem essentialCoordFinset_one_sub_mul_indicator_subset {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} (z : ℂ) (A : Set (Π i, Ω i)) :
    essentialCoordFinset (fun x ↦ 1 - z * (A.indicator (fun _ ↦ (1 : ℂ)) x)) ⊆
      essentialCoordFinset (fun x ↦ x ∈ A) := fun _ hj ↦
  mem_essentialCoordFinset.mpr
    (essentialCoords_one_sub_mul_indicator_subset z A (mem_essentialCoordFinset.mp hj))

/-- The coordinate conflict graph of `i ↦ (1 - z * [A i])` is a subgraph of the coordinate
conflict graph of `i ↦ (· ∈ A i)`. -/
theorem coordConflictGraph_one_sub_mul_indicator_le {ι κ : Type*} {Ω : ι → Type*}
    (z : ℂ) (A : κ → Set (Π i, Ω i)) :
    coordConflictGraph (fun k x ↦ 1 - z * ((A k).indicator (fun _ ↦ (1 : ℂ)) x)) ≤
      coordConflictGraph (fun k x ↦ x ∈ A k) := by
  intro i j ⟨hne, hshare⟩
  obtain ⟨c, hci, hcj⟩ := shareCoord_iff.mp hshare
  exact ⟨hne, shareCoord_iff.mpr
    ⟨c, essentialCoords_one_sub_mul_indicator_subset z (A i) hci,
      essentialCoords_one_sub_mul_indicator_subset z (A j) hcj⟩⟩

/-- Measurability of `x ↦ 1 - z * (A.indicator (fun _ ↦ (1 : ℂ)) x)` for measurable `A`. -/
theorem measurable_one_sub_mul_indicator {Ω : Type*} [MeasurableSpace Ω] (z : ℂ)
    {A : Set Ω} (hA : MeasurableSet A) :
    Measurable (fun x ↦ 1 - z * (A.indicator (fun _ ↦ (1 : ℂ)) x)) :=
  measurable_const.sub (measurable_const.mul (measurable_const.indicator hA))

/-- Support measure bound `P.real {x | 1 - z * (A.indicator 1 x) ≠ 1} ≤ P.real A`. -/
theorem measureReal_one_sub_mul_indicator_ne_one_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (z : ℂ) (A : Set Ω) :
    P.real {x | 1 - z * (A.indicator (fun _ ↦ (1 : ℂ)) x) ≠ 1} ≤ P.real A := by
  refine measureReal_mono fun x hx ↦ ?_
  by_contra hnx
  apply hx
  rw [Set.indicator_of_notMem hnx, mul_zero, sub_zero]

end OneSubMulIndicator

section PolymerModel

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Complex polymer weight `(-1)^|S| * z^|S| * P.real (⋂ i ∈ S, A i)` of `S : Finset (Fin n)`. -/
noncomputable def polymerWeight (P : Measure Ω) (A : Fin n → Set Ω) (z : ℂ)
    (S : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ S.card * z ^ S.card * (P.real (⋂ i ∈ S, A i) : ℂ)

/-- Definitional unfolding of `polymerWeight`. -/
lemma polymerWeight_def (P : Measure Ω) (A : Fin n → Set Ω) (z : ℂ) (S : Finset (Fin n)) :
    polymerWeight P A z S = (-1 : ℂ) ^ S.card * z ^ S.card * (P.real (⋂ i ∈ S, A i) : ℂ) := by
  rfl

/-- The empty polymer has weight `1` under any probability measure. -/
@[simp]
theorem polymerWeight_empty (P : Measure Ω) [IsProbabilityMeasure P] (A : Fin n → Set Ω)
    (z : ℂ) :
    polymerWeight P A z ∅ = 1 := by
  simp [polymerWeight_def]

/-- Polymer expansion of `intersectionPoly P A`: its complex evaluation at `z` equals the sum of
`polymerWeight P A z S` over all `S : Finset (Fin n)`. -/
theorem intersectionPoly_eval_complex_eq_sum_polymerWeight (P : Measure Ω) (A : Fin n → Set Ω)
    (z : ℂ) :
    ((intersectionPoly P A).map (algebraMap ℝ ℂ)).eval z =
      ∑ S : Finset (Fin n), polymerWeight P A z S := by
  rw [intersectionPoly_eval_complex_eq_sum_powerset]
  simp_rw [polymerWeight_def]

end PolymerModel

section PolymerFactorization

/-- If `s₁` and `s₂` are disjoint and have no edges between them in the coordinate conflict graph
`Function.coordConflictGraph (fun i x ↦ x ∈ A i)`, then `⋂ i ∈ s₁, A i` and `⋂ j ∈ s₂, A j` are
independent events under `Measure.pi μ`. -/
theorem indepSet_biInter_of_compatible {ι : Type*} [Fintype ι] {n : ℕ} {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {A : Fin n → Set (Π j, Ω j)} (hA : ∀ i, MeasurableSet (A i)) {s₁ s₂ : Finset (Fin n)}
    (hdisj : Disjoint s₁ s₂)
    (hnadj : ∀ u ∈ s₁, ∀ v ∈ s₂, ¬ (Function.coordConflictGraph fun i x ↦ x ∈ A i).Adj u v) :
    IndepSet (⋂ i ∈ s₁, A i) (⋂ j ∈ s₂, A j) (Measure.pi μ) := by
  have hne : ∀ j, Nonempty (Ω j) := fun j ↦ MeasureTheory.nonempty_of_isProbabilityMeasure (μ j)
  let Ξ : ∀ j : ι, (Π k, Ω k) → Ω j := fun j x ↦ x j
  let C₁ : Set ι := ⋃ u ∈ s₁, Function.essentialCoords (fun x ↦ x ∈ A u)
  let C₂ : Set ι := ⋃ v ∈ s₂, Function.essentialCoords (fun x ↦ x ∈ A v)
  have hC_disj : Disjoint C₁ C₂ := by
    refine Set.disjoint_iUnion₂_left.mpr fun u hu ↦
      Set.disjoint_iUnion₂_right.mpr fun v hv ↦ ?_
    have huv_ne : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj hu (h ▸ hv)
    have huv_nadj : ¬ (Function.coordConflictGraph fun i x ↦ x ∈ A i).Adj u v :=
      hnadj u hu v hv
    rw [Function.coordConflictGraph_adj] at huv_nadj
    have hnot_share : ¬ Function.shareCoord (fun x ↦ x ∈ A u) (fun x ↦ x ∈ A v) :=
      fun hs ↦ huv_nadj ⟨huv_ne, hs⟩
    rwa [Function.shareCoord_def, not_not] at hnot_share
  have hs₁_meas : MeasurableSet[TauCeti.Probability.blockSigma Ξ C₁] (⋂ u ∈ s₁, A u) := by
    refine MeasurableSet.biInter s₁.countable_toSet fun u hu ↦ ?_
    have hu_supp :
        MeasurableSet[TauCeti.Probability.blockSigma Ξ
          (Function.essentialCoords (fun x ↦ x ∈ A u))] (A u) :=
      @ProbabilityTheory.measurableSet_blockSigma_of_dependsOn ι Ω hne _ (A u) _
        (hA u) (Function.dependsOn_essentialCoords (fun x ↦ x ∈ A u))
    exact TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hu) (A u) hu_supp
  have hs₂_meas : MeasurableSet[TauCeti.Probability.blockSigma Ξ C₂] (⋂ v ∈ s₂, A v) := by
    refine MeasurableSet.biInter s₂.countable_toSet fun v hv ↦ ?_
    have hv_supp :
        MeasurableSet[TauCeti.Probability.blockSigma Ξ
          (Function.essentialCoords (fun x ↦ x ∈ A v))] (A v) :=
      @ProbabilityTheory.measurableSet_blockSigma_of_dependsOn ι Ω hne _ (A v) _
        (hA v) (Function.dependsOn_essentialCoords (fun x ↦ x ∈ A v))
    exact TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hv) (A v) hv_supp
  have hΞ_indep : iIndepFun Ξ (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hΞ_meas : ∀ j, Measurable (Ξ j) := fun j ↦ measurable_pi_apply j
  have hindep := TauCeti.Probability.indep_blockSigma_of_disjoint hΞ_indep hΞ_meas hC_disj
  exact hindep.indepSet_of_measurableSet hs₁_meas hs₂_meas

/-- **Compatible polymer weight factorization (Section 4.1)**: if `s₁, s₂ : Finset (Fin n)` are
disjoint with no edges between them in `Function.coordConflictGraph (fun i x ↦ x ∈ A i)`, then
`polymerWeight (Measure.pi μ) A z (s₁ ∪ s₂) =
polymerWeight (Measure.pi μ) A z s₁ * polymerWeight (Measure.pi μ) A z s₂`. -/
theorem polymerWeight_eq_prod_of_compatible {ι : Type*} [Fintype ι] {n : ℕ} {Ω : ι → Type*}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    {A : Fin n → Set (Π j, Ω j)} (hA : ∀ i, MeasurableSet (A i)) (z : ℂ)
    {s₁ s₂ : Finset (Fin n)} (hdisj : Disjoint s₁ s₂)
    (hnadj : ∀ u ∈ s₁, ∀ v ∈ s₂, ¬ (Function.coordConflictGraph fun i x ↦ x ∈ A i).Adj u v) :
    polymerWeight (Measure.pi μ) A z (s₁ ∪ s₂) =
      polymerWeight (Measure.pi μ) A z s₁ * polymerWeight (Measure.pi μ) A z s₂ := by
  have hind := indepSet_biInter_of_compatible μ hA hdisj hnadj
  have hset_eq : (⋂ i ∈ s₁ ∪ s₂, A i) = (⋂ i ∈ s₁, A i) ∩ (⋂ j ∈ s₂, A j) := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_union, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun j hj ↦ h j (Or.inr hj)⟩,
      fun ⟨h₁, h₂⟩ i hi ↦ hi.elim (h₁ i) (h₂ i)⟩
  have hprob :
      (Measure.pi μ).real (⋂ i ∈ s₁ ∪ s₂, A i) =
        (Measure.pi μ).real (⋂ i ∈ s₁, A i) * (Measure.pi μ).real (⋂ j ∈ s₂, A j) := by
    rw [hset_eq, measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
  rw [polymerWeight_def, polymerWeight_def, polymerWeight_def, Finset.card_union_of_disjoint hdisj,
    hprob, pow_add, pow_add]
  push_cast
  ring

/-- Iterated polymer weight factorization over any finite family `parts : κ → Finset (Fin n)` of
pairwise compatible vertex sets in `Function.coordConflictGraph (fun i x ↦ x ∈ A i)`. -/
theorem polymerWeight_biUnion_of_pairwise_compatible {ι κ : Type*} [Fintype ι] {n : ℕ}
    {Ω : ι → Type*} [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j))
    [∀ j, IsProbabilityMeasure (μ j)] {A : Fin n → Set (Π j, Ω j)}
    (hA : ∀ i, MeasurableSet (A i)) (z : ℂ) (J : Finset κ) (parts : κ → Finset (Fin n))
    (hcompat : (J : Set κ).Pairwise fun a b ↦
      Disjoint (parts a) (parts b) ∧
        ∀ u ∈ parts a, ∀ v ∈ parts b,
          ¬ (Function.coordConflictGraph fun i x ↦ x ∈ A i).Adj u v) :
    polymerWeight (Measure.pi μ) A z (J.biUnion parts) =
      ∏ a ∈ J, polymerWeight (Measure.pi μ) A z (parts a) := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | insert a J' ha ih =>
    have ha_compat : ∀ b ∈ J',
        Disjoint (parts a) (parts b) ∧
          ∀ u ∈ parts a, ∀ v ∈ parts b,
            ¬ (Function.coordConflictGraph fun i x ↦ x ∈ A i).Adj u v :=
      fun b hb ↦ hcompat (Finset.mem_coe.mpr (Finset.mem_insert_self a J'))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    have hdisj : Disjoint (parts a) (J'.biUnion parts) :=
      (Finset.disjoint_biUnion_right (parts a) J' parts).mpr fun b hb ↦ (ha_compat b hb).1
    have hnadj : ∀ u ∈ parts a, ∀ v ∈ J'.biUnion parts,
        ¬ (Function.coordConflictGraph fun i x ↦ x ∈ A i).Adj u v := by
      intro u hu v hv
      rcases Finset.mem_biUnion.mp hv with ⟨b, hb, hvb⟩
      exact (ha_compat b hb).2 u hu v hvb
    have hcompat_J' : (J' : Set κ).Pairwise fun b c ↦
        Disjoint (parts b) (parts c) ∧
          ∀ u ∈ parts b, ∀ v ∈ parts c,
            ¬ (Function.coordConflictGraph fun i x ↦ x ∈ A i).Adj u v :=
      hcompat.mono (by simp)
    rw [Finset.biUnion_insert, polymerWeight_eq_prod_of_compatible μ hA z hdisj hnadj,
      ih hcompat_J', Finset.prod_insert ha]

end PolymerFactorization

end Papers.arxiv_2507_10329
