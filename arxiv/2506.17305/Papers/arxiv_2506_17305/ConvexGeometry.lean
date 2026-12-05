module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Nadezda Sukhorukova, Julien
   Ugon, "KKT-based optimality conditions for neural network approximation", arXiv:2506.17305,
   https://arxiv.org/abs/2506.17305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Convex Hull and Minkowski Sum Characterizations

Finite-dimensional convex-analysis characterizations supporting Section 3 of Vinesha Peiris,
Nadezda Sukhorukova, and Julien Ugon,
*KKT-based optimality conditions for neural network approximation* (`arXiv:2506.17305v1`):

1. `mem_convexHull_finset_image_iff`: convex-combination characterization of
   `x ∈ convexHull ℝ (g '' I)` for a finite set `I`.
2. `zero_mem_convexHull_pos_neg_iff`: balanced-multiplier characterization of
   `0 ∈ convexHull ℝ ((g '' P) ∪ ((-g) '' N))` for uniform ($L_\infty$) optimality.
3. `mem_convexHull_pair_neg_iff` and `mem_finset_sum_convexHull_pair_neg_iff`: interval-coefficient
   characterization of the Minkowski-sum zonotope `∑ i ∈ C, convexHull ℝ {g i, -g i}` for
   Manhattan ($L_1$) optimality.

## Main declarations

- `Papers.arxiv_2506_17305.mem_convexHull_finset_image_iff`
- `Papers.arxiv_2506_17305.zero_mem_convexHull_pos_neg_iff`
- `Papers.arxiv_2506_17305.mem_convexHull_pair_neg_iff`
- `Papers.arxiv_2506_17305.mem_finset_sum_convexHull_pair_neg_iff`

## Source correspondence

- `\label{eq:KKTco1}` & `\label{eq:necessary_uniform_single_geom}`:
  `mem_convexHull_finset_image_iff`, `zero_mem_convexHull_pos_neg_iff`.
- `\label{eq:478}`: `mem_convexHull_pair_neg_iff`, `mem_finset_sum_convexHull_pair_neg_iff`.

## Formalization notes

See `Papers/arxiv_2506_17305/README.md` (`## Formalization Notes`) for Section 3 notes.
-/

@[expose] public section

open BigOperators
open scoped Pointwise

namespace Papers.arxiv_2506_17305

/-- Characterization of membership in the convex hull of a finite indexed family `{g i | i ∈ I}`. -/
theorem mem_convexHull_finset_image_iff {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (I : Finset ι) (g : ι → E) (x : E) :
    x ∈ convexHull ℝ (g '' (I : Set ι)) ↔
      ∃ w : ι → ℝ, (∀ i ∈ I, 0 ≤ w i) ∧ (∑ i ∈ I, w i = 1) ∧ ∑ i ∈ I, w i • g i = x := by
  classical
  constructor
  · intro hx
    let S : Set E := {y | ∃ w : ι → ℝ, (∀ i ∈ I, 0 ≤ w i) ∧ (∑ i ∈ I, w i = 1) ∧
      ∑ i ∈ I, w i • g i = y}
    have hsub : g '' (I : Set ι) ⊆ S := by
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨fun j ↦ if j = i then 1 else 0,
        fun j _ ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
      · simp [Finset.mem_coe.mp hi]
      · simp [Finset.mem_coe.mp hi]
    have hconv : Convex ℝ S := by
      rintro y₁ ⟨w₁, hw₁0, hw₁1, rfl⟩ y₂ ⟨w₂, hw₂0, hw₂1, rfl⟩ a b ha hb hab
      refine ⟨fun j ↦ a * w₁ j + b * w₂ j, ?_, ?_, ?_⟩
      · intro j hj
        exact add_nonneg (mul_nonneg ha (hw₁0 j hj)) (mul_nonneg hb (hw₂0 j hj))
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact convexHull_min hsub hconv hx
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact (convex_convexHull ℝ (g '' (I : Set ι))).sum_mem hw0 hw1 fun i hi ↦
      subset_convexHull ℝ _ (Set.mem_image_of_mem g (Finset.mem_coe.mpr hi))

/-- Characterization of `0 ∈ convexHull ℝ ((g '' P) ∪ ((fun i ↦ -g i) '' N))` for finite sets
`P, N` via nonnegative weights summing to `1` that balance the positive and negative sums. -/
theorem zero_mem_convexHull_pos_neg_iff {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (P N : Finset ι) (g : ι → E) :
    (0 : E) ∈ convexHull ℝ ((g '' (P : Set ι)) ∪ ((fun i ↦ -g i) '' (N : Set ι))) ↔
      ∃ lamP lamN : ι → ℝ,
        (∀ i ∈ P, 0 ≤ lamP i) ∧ (∀ i ∈ N, 0 ≤ lamN i) ∧
        (∑ i ∈ P, lamP i + ∑ i ∈ N, lamN i = 1) ∧
        ∑ i ∈ P, lamP i • g i = ∑ i ∈ N, lamN i • g i := by
  classical
  let U : Set E := (g '' (P : Set ι)) ∪ ((fun i ↦ -g i) '' (N : Set ι))
  constructor
  · intro h0
    let S : Set E := {y | ∃ lamP lamN : ι → ℝ,
      (∀ i ∈ P, 0 ≤ lamP i) ∧ (∀ i ∈ N, 0 ≤ lamN i) ∧
      (∑ i ∈ P, lamP i + ∑ i ∈ N, lamN i = 1) ∧
      ∑ i ∈ P, lamP i • g i - ∑ i ∈ N, lamN i • g i = y}
    have hsub : U ⊆ S := by
      rintro y (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · refine ⟨fun j ↦ if j = i then 1 else 0, fun _ ↦ 0,
          fun j _ ↦ by dsimp only; split_ifs <;> norm_num, fun _ _ ↦ le_rfl, ?_, ?_⟩
        · simp [Finset.mem_coe.mp hi]
        · simp [Finset.mem_coe.mp hi]
      · refine ⟨fun _ ↦ 0, fun j ↦ if j = i then 1 else 0,
          fun _ _ ↦ le_rfl, fun j _ ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
        · simp [Finset.mem_coe.mp hi]
        · simp [Finset.mem_coe.mp hi]
    have hconv : Convex ℝ S := by
      rintro y₁ ⟨p₁, n₁, hp₁, hn₁, hsum₁, rfl⟩ y₂ ⟨p₂, n₂, hp₂, hn₂, hsum₂, rfl⟩ a b ha hb hab
      refine ⟨fun j ↦ a * p₁ j + b * p₂ j, fun j ↦ a * n₁ j + b * n₂ j, ?_, ?_, ?_, ?_⟩
      · intro j hj; exact add_nonneg (mul_nonneg ha (hp₁ j hj)) (mul_nonneg hb (hp₂ j hj))
      · intro j hj; exact add_nonneg (mul_nonneg ha (hn₁ j hj)) (mul_nonneg hb (hn₂ j hj))
      · calc
          ∑ i ∈ P, (a * p₁ i + b * p₂ i) + ∑ i ∈ N, (a * n₁ i + b * n₂ i)
            = a * (∑ i ∈ P, p₁ i + ∑ i ∈ N, n₁ i) + b * (∑ i ∈ P, p₂ i + ∑ i ∈ N, n₂ i) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
          _ = a * 1 + b * 1 := by rw [hsum₁, hsum₂]
          _ = 1 := by linarith
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
          sub_eq_add_neg, smul_add, smul_neg]
        abel
    obtain ⟨lamP, lamN, hp, hn, hsum, heq⟩ := convexHull_min hsub hconv h0
    exact ⟨lamP, lamN, hp, hn, hsum, sub_eq_zero.mp heq⟩
  · rintro ⟨lamP, lamN, hp, hn, hsum, heq⟩
    let idx : Finset (ι ⊕ ι) := P.disjSum N
    let w : ι ⊕ ι → ℝ := Sum.elim lamP lamN
    let v : ι ⊕ ι → E := Sum.elim g (fun i ↦ -g i)
    have hw0 : ∀ k ∈ idx, 0 ≤ w k := by
      rintro (i | i) hk
      · exact hp i (Finset.inl_mem_disjSum.mp hk)
      · exact hn i (Finset.inr_mem_disjSum.mp hk)
    have hw1 : ∑ k ∈ idx, w k = 1 := by
      simp [idx, w, hsum]
    have hvmem : ∀ k ∈ idx, v k ∈ convexHull ℝ U := by
      rintro (i | i) hk
      · exact subset_convexHull ℝ U
          (Or.inl ⟨i, Finset.mem_coe.mpr (Finset.inl_mem_disjSum.mp hk), rfl⟩)
      · exact subset_convexHull ℝ U
          (Or.inr ⟨i, Finset.mem_coe.mpr (Finset.inr_mem_disjSum.mp hk), rfl⟩)
    have hmem := (convex_convexHull ℝ U).sum_mem hw0 hw1 hvmem
    have hzero : ∑ k ∈ idx, w k • v k = 0 := by
      simp only [idx, w, v, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, smul_neg,
        Finset.sum_neg_distrib, heq]
      abel
    rwa [hzero] at hmem

/-- Characterization of membership in a symmetric 2-point convex hull `convexHull ℝ {v, -v}`. -/
theorem mem_convexHull_pair_neg_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (v x : E) :
    x ∈ convexHull ℝ ({v, -v} : Set E) ↔ ∃ α ∈ Set.Icc (-1 : ℝ) 1, α • v = x := by
  rw [convexHull_pair]
  change (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • v + b • (-v) = x) ↔ _
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a - b, ⟨by linarith, by linarith⟩, ?_⟩
    rw [sub_smul, smul_neg, sub_eq_add_neg]
  · rintro ⟨α, ⟨h1, h2⟩, rfl⟩
    refine ⟨(1 + α) / 2, (1 - α) / 2, by linarith, by linarith, by linarith, ?_⟩
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
    congr 1
    ring

/-- Characterization of membership in the Minkowski sum `∑ i ∈ C, convexHull ℝ {g i, -g i}`. -/
theorem mem_finset_sum_convexHull_pair_neg_iff {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Finset ι) (g : ι → E) (x : E) :
    x ∈ ∑ i ∈ C, convexHull ℝ ({g i, -g i} : Set E) ↔
      ∃ α : ι → ℝ, (∀ i ∈ C, α i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∑ i ∈ C, α i • g i = x := by
  classical
  induction C using Finset.induction_on generalizing x with
  | empty =>
    simp [eq_comm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Set.mem_add]
    constructor
    · rintro ⟨u, hu, w, hw, rfl⟩
      rw [mem_convexHull_pair_neg_iff] at hu
      rw [ih] at hw
      obtain ⟨α₀, hα₀, rfl⟩ := hu
      obtain ⟨αs, hαs, rfl⟩ := hw
      refine ⟨fun i ↦ if i = a then α₀ else αs i, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | his
        · simpa using hα₀
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simpa [hne] using hαs i his
      · rw [Finset.sum_insert ha]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun i his ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ his)
        simp [hne]
    · rintro ⟨α, hα, rfl⟩
      refine ⟨α a • g a,
        (mem_convexHull_pair_neg_iff _ _).mpr ⟨α a, hα a (Finset.mem_insert_self a s), rfl⟩,
        ∑ i ∈ s, α i • g i,
        (ih _).mpr ⟨α, fun i his ↦ hα i (Finset.mem_insert_of_mem his), rfl⟩,
        (Finset.sum_insert (f := fun i ↦ α i • g i) ha).symm⟩

end Papers.arxiv_2506_17305
