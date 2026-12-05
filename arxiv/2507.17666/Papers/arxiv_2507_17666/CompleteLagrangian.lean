module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Phan, "A simple proof that the edge density of Fon-der-Flaass (3,4)-graph is >=
(7/16)(1-o(1))", arXiv:2507.17666v1 (2025-07-23), https://arxiv.org/abs/2507.17666v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2507_17666/README.md. -/

public import Papers.arxiv_2507_17666.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Complete-Graph Lagrangian Bound (`arXiv:2507.17666`, Section 4)

Establishes the exact closed form and `3 / 32` upper bound for `L_{BF}(⊤)` on probability vertex
weights (`arXiv:2507.17666`, Section 4):

1. **Symmetric power-sum formula** (`bfLagrangian_top_eq`): for any finite vertex type `V` and
   vertex weights `w : V → ℝ` with `∑ x, w x = 1`,
   `bfLagrangian (⊤ : SimpleGraph V) w =`
   `(1 / 6) * (1 - ∑ x, w x ^ 3) - (1 / 8) * (1 - ∑ x, w x ^ 2) ^ 2`.
2. **Three-variable polynomial inequality and sharpness** (`three_var_lagrangian_le`,
   `three_var_lagrangian_half_eq`): for `0 ≤ x₃ ≤ x₂ ≤ x₁` with `x₁ + x₂ + x₃ ≤ 1`,
   `(1 / 6) * (1 - x₁ ^ 3 - x₂ ^ 3 - x₃ ^ 3) -`
   `(1 / 8) * (1 - x₁ ^ 2 - x₂ ^ 2 - x₃ * (1 - x₁ - x₂)) ^ 2 ≤ 3 / 32`,
   proved via an explicit sum-of-squares and positive barycentric certificate, with equality at
   `(1 / 2, 1 / 2, 0)`.
3. **Complete-graph Lagrangian bound and sharpness** (`bfLagrangian_top_le`,
   `bfLagrangian_top_fin2_half_eq`): `bfLagrangian (⊤ : SimpleGraph V) w ≤ 3 / 32` for all
   nonnegative weights summing to `1`, with equality on `Fin 2` at `(1 / 2, 1 / 2)`.

## Main declarations

- `bfLagrangian_top_eq`
- `three_var_lagrangian_le`
- `three_var_lagrangian_half_eq`
- `bfLagrangian_top_fin_le`
- `bfLagrangian_top_le`
- `bfLagrangian_top_fin2_half_eq`

## Source correspondence

`main.tex`:
- Section 4 (complete-graph formula, reduction to top three weights, and `3 / 32` bound):
  `bfLagrangian_top_eq`, `three_var_lagrangian_le`, `bfLagrangian_top_fin_le`,
  `bfLagrangian_top_le`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2507_17666

section CompleteLagrangian

variable {V : Type*}

private lemma two_mul_sum_powersetCard_two_eq (S : Finset V) (w : V → ℝ) :
    2 * ∑ p ∈ S.powersetCard 2, ∏ v ∈ p, w v = (∑ x ∈ S, w x) ^ 2 - ∑ x ∈ S, (w x) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hempty : (∅ : Finset V).powersetCard 2 = ∅ := by
      ext p
      simp only [mem_powersetCard, subset_empty, notMem_empty, iff_false]
      rintro ⟨rfl, h⟩
      simp at h
    simp [hempty]
  | @insert a S ha ih =>
    have hpow : (insert a S).powersetCard 2 =
        S.powersetCard 2 ∪ S.image (fun y ↦ ({a, y} : Finset V)) := by
      ext p
      simp only [mem_powersetCard, mem_union, mem_image]
      constructor
      · rintro ⟨hpSub, hp2⟩
        by_cases ha_mem : a ∈ p
        · right
          have hecard : #(p.erase a) = 1 := by rw [card_erase_of_mem ha_mem, hp2]
          rcases card_eq_one.mp hecard with ⟨y, hy⟩
          have hyS : y ∈ S := by
            have hmem : y ∈ p := mem_of_mem_erase (by rw [hy]; exact mem_singleton_self y)
            rcases mem_insert.mp (hpSub hmem) with hya | hyS
            · exfalso
              have hmem_erase : a ∈ p.erase a := by
                rw [hy, hya]
                exact mem_singleton_self a
              exact notMem_erase a p hmem_erase
            · exact hyS
          refine ⟨y, hyS, ?_⟩
          rw [← insert_erase ha_mem, hy]
        · refine Or.inl ⟨fun x hx ↦ ?_, hp2⟩
          exact (mem_insert.mp (hpSub hx)).resolve_left fun hxa ↦ ha_mem (hxa ▸ hx)
      · rintro (⟨hpS, hp2⟩ | ⟨y, hyS, rfl⟩)
        · exact ⟨hpS.trans (subset_insert a S), hp2⟩
        · have hay : a ≠ y := fun h ↦ ha (h ▸ hyS)
          refine ⟨insert_subset_iff.mpr ⟨mem_insert_self _ _, fun z hz ↦ ?_⟩, card_pair hay⟩
          rw [mem_singleton.mp hz]
          exact mem_insert_of_mem hyS
    have hdisj : Disjoint (S.powersetCard 2) (S.image (fun y ↦ ({a, y} : Finset V))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases mem_image.mp hp2 with ⟨y, _, rfl⟩
      exact ha ((mem_powersetCard.mp hp1).1 (mem_insert_self a {y}))
    have hinj : Set.InjOn (fun y ↦ ({a, y} : Finset V)) S := by
      intro y₁ hy₁ y₂ hy₂ hEq
      have hy1_mem : y₁ ∈ ({a, y₂} : Finset V) := by
        change y₁ ∈ (fun y ↦ ({a, y} : Finset V)) y₂
        rw [← hEq]
        simp
      simp only [mem_insert, mem_singleton] at hy1_mem
      rcases hy1_mem with rfl | rfl
      · exact absurd hy₁ ha
      · rfl
    have hsum_img :
        ∑ p ∈ S.image (fun y ↦ ({a, y} : Finset V)), ∏ v ∈ p, w v = w a * ∑ y ∈ S, w y := by
      rw [sum_image hinj, mul_sum]
      refine sum_congr rfl fun y hy ↦ ?_
      exact prod_pair (fun h ↦ ha (h ▸ hy))
    rw [hpow, sum_union hdisj, hsum_img, sum_insert ha, sum_insert ha]
    linarith [ih]

private lemma six_mul_sum_powersetCard_three_eq (S : Finset V) (w : V → ℝ) :
    6 * ∑ e ∈ S.powersetCard 3, ∏ v ∈ e, w v =
      (∑ x ∈ S, w x) ^ 3 - 3 * (∑ x ∈ S, w x) * (∑ x ∈ S, (w x) ^ 2) +
        2 * ∑ x ∈ S, (w x) ^ 3 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hempty : (∅ : Finset V).powersetCard 3 = ∅ := by
      ext e
      simp only [mem_powersetCard, subset_empty, notMem_empty, iff_false]
      rintro ⟨rfl, h⟩
      simp at h
    simp [hempty]
  | @insert a S ha ih =>
    have hpow : (insert a S).powersetCard 3 =
        S.powersetCard 3 ∪ (S.powersetCard 2).image (insert a) := by
      ext e
      simp only [mem_powersetCard, mem_union, mem_image]
      constructor
      · rintro ⟨heSub, he3⟩
        by_cases ha_mem : a ∈ e
        · right
          refine ⟨e.erase a, ⟨fun x hx ↦ ?_, by rw [card_erase_of_mem ha_mem, he3]⟩,
            insert_erase ha_mem⟩
          exact (mem_insert.mp (heSub (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
        · refine Or.inl ⟨fun x hx ↦ ?_, he3⟩
          exact (mem_insert.mp (heSub hx)).resolve_left fun hxa ↦ ha_mem (hxa ▸ hx)
      · rintro (⟨heS, he3⟩ | ⟨p, hp, rfl⟩)
        · exact ⟨heS.trans (subset_insert a S), he3⟩
        · have ha_not : a ∉ p := fun h ↦ ha (hp.1 h)
          exact ⟨insert_subset_iff.mpr ⟨mem_insert_self _ _, hp.1.trans (subset_insert a S)⟩,
            by rw [card_insert_of_notMem ha_not, hp.2]⟩
    have hdisj : Disjoint (S.powersetCard 3) ((S.powersetCard 2).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases mem_image.mp he2 with ⟨p, _, rfl⟩
      exact ha ((mem_powersetCard.mp he1).1 (mem_insert_self a p))
    have hinj : Set.InjOn (insert a) (S.powersetCard 2 : Set (Finset V)) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      have ha1 : a ∉ p₁ := fun h ↦ ha ((mem_powersetCard.mp hp₁).1 h)
      have ha2 : a ∉ p₂ := fun h ↦ ha ((mem_powersetCard.mp hp₂).1 h)
      have h := congrArg (fun t ↦ t.erase a) hEq
      simpa [erase_insert ha1, erase_insert ha2] using h
    have hsum_img :
        ∑ e ∈ (S.powersetCard 2).image (insert a), ∏ v ∈ e, w v =
          w a * ∑ p ∈ S.powersetCard 2, ∏ v ∈ p, w v := by
      rw [sum_image hinj, mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      have ha_not : a ∉ p := fun h ↦ ha ((mem_powersetCard.mp hp).1 h)
      exact prod_insert ha_not
    have h2 := two_mul_sum_powersetCard_two_eq S w
    rw [hpow, sum_union hdisj, hsum_img, sum_insert ha, sum_insert ha, sum_insert ha]
    have hmul : 6 * (∑ e ∈ S.powersetCard 3, ∏ v ∈ e, w v +
        w a * ∑ p ∈ S.powersetCard 2, ∏ v ∈ p, w v) =
        6 * ∑ e ∈ S.powersetCard 3, ∏ v ∈ e, w v +
          3 * w a * (2 * ∑ p ∈ S.powersetCard 2, ∏ v ∈ p, w v) := by
      ring
    rw [hmul, ih, h2]
    ring

private lemma sum_top_adj_eq [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj] (g : V → V → ℝ) :
    (∑ x : V, ∑ y : V, if (⊤ : SimpleGraph V).Adj x y then g x y else 0) =
      (∑ x : V, ∑ y : V, g x y) - ∑ x : V, g x x := by
  classical
  have hrow : ∀ x : V,
      (∑ y : V, if (⊤ : SimpleGraph V).Adj x y then g x y else 0) + g x x = ∑ y : V, g x y := by
    intro x
    have hdiag : g x x = ∑ y : V, if x = y then g x y else 0 := by simp
    rw [hdiag, ← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [SimpleGraph.top_adj]
    by_cases h : x = y <;> simp [h]
  have hsum : (∑ x : V, ∑ y : V, if (⊤ : SimpleGraph V).Adj x y then g x y else 0) +
      ∑ x : V, g x x = ∑ x : V, ∑ y : V, g x y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ hrow x
  exact eq_sub_of_add_eq hsum

/-- Exact power-sum identity for `bfLagrangian (⊤ : SimpleGraph V) w` when `∑ x, w x = 1`. -/
theorem bfLagrangian_top_eq [Fintype V] {w : V → ℝ} (hw_sum : ∑ x : V, w x = 1) :
    bfLagrangian (⊤ : SimpleGraph V) w =
      ((1 : ℝ) / 6) * (1 - ∑ x : V, (w x) ^ 3) -
        ((1 : ℝ) / 8) * (1 - ∑ x : V, (w x) ^ 2) ^ 2 := by
  classical
  rw [bfLagrangian_eq_double_sum, bfHypergraph_top, TauCeti.UniformHypergraph.lagrangianPoly_def]
  have h3 := six_mul_sum_powersetCard_three_eq (univ : Finset V) w
  have hpow : (TauCeti.UniformHypergraph.complete 3 V).edges = univ.powersetCard 3 := by
    ext e
    simp only [TauCeti.UniformHypergraph.mem_edges_complete, mem_powersetCard, subset_univ,
      true_and]
  rw [← hpow] at h3
  have hsum2 : ∑ x : V, ∑ y : V, (if (⊤ : SimpleGraph V).Adj x y then (w x) ^ 2 * w y else 0) =
      ∑ x : V, (w x) ^ 2 - ∑ x : V, (w x) ^ 3 := by
    rw [sum_top_adj_eq (fun x y ↦ (w x) ^ 2 * w y)]
    have hfac : ∑ x : V, ∑ y : V, (w x) ^ 2 * w y =
        (∑ x : V, (w x) ^ 2) * ∑ y : V, w y := by
      rw [sum_mul]
      exact sum_congr rfl fun x _ ↦ (mul_sum univ w ((w x) ^ 2)).symm
    have hcube : ∑ x : V, (w x) ^ 2 * w x = ∑ x : V, (w x) ^ 3 :=
      sum_congr rfl fun x _ ↦ by ring
    rw [hfac, hw_sum, mul_one, hcube]
  have hsum1 : ∑ x : V, ∑ y : V, (if (⊤ : SimpleGraph V).Adj x y then w x * w y else 0) =
      1 - ∑ x : V, (w x) ^ 2 := by
    rw [sum_top_adj_eq (fun x y ↦ w x * w y)]
    have hfac : ∑ x : V, ∑ y : V, w x * w y = (∑ x : V, w x) * ∑ y : V, w y := by
      rw [sum_mul]
      exact sum_congr rfl fun x _ ↦ (mul_sum univ w (w x)).symm
    have hsq : ∑ x : V, w x * w x = ∑ x : V, (w x) ^ 2 :=
      sum_congr rfl fun x _ ↦ by ring
    rw [hfac, hw_sum, mul_one, hsq]
  rw [hw_sum] at h3
  rw [hsum2, hsum1]
  linarith

/-- The three-variable polynomial inequality of Section 4 (`arXiv:2507.17666`): for
`0 ≤ x₃ ≤ x₂ ≤ x₁` with `x₁ + x₂ + x₃ ≤ 1`,
`(1 / 6) * (1 - x₁ ^ 3 - x₂ ^ 3 - x₃ ^ 3) -`
`(1 / 8) * (1 - x₁ ^ 2 - x₂ ^ 2 - x₃ * (1 - x₁ - x₂)) ^ 2 ≤ 3 / 32`. -/
theorem three_var_lagrangian_le {x₁ x₂ x₃ : ℝ} (hx₃ : 0 ≤ x₃) (hx₂₃ : x₃ ≤ x₂)
    (hx₁₂ : x₂ ≤ x₁) (hsum : x₁ + x₂ + x₃ ≤ 1) :
    ((1 : ℝ) / 6) * (1 - x₁ ^ 3 - x₂ ^ 3 - x₃ ^ 3) -
      ((1 : ℝ) / 8) * (1 - x₁ ^ 2 - x₂ ^ 2 - x₃ * (1 - x₁ - x₂)) ^ 2 ≤ 3 / 32 := by
  let t₀ : ℝ := 1 - x₁ - x₂ - x₃
  let t₁ : ℝ := x₁ - x₂
  let t₂ : ℝ := 2 * (x₂ - x₃)
  let t₃ : ℝ := 3 * x₃
  have ht₀ : 0 ≤ t₀ := by dsimp only [t₀]; linarith
  have ht₁ : 0 ≤ t₁ := by dsimp only [t₁]; linarith
  have ht₂ : 0 ≤ t₂ := by dsimp only [t₂]; linarith
  have ht₃ : 0 ≤ t₃ := by dsimp only [t₃]; linarith
  have hcert :
      96 * ((3 : ℝ) / 32 - (((1 : ℝ) / 6) * (1 - x₁ ^ 3 - x₂ ^ 3 - x₃ ^ 3) -
        ((1 : ℝ) / 8) * (1 - x₁ ^ 2 - x₂ ^ 2 - x₃ * (1 - x₁ - x₂)) ^ 2)) =
      t₁ ^ 2 * ((5 * x₁ + 3 * x₂ - 2) ^ 2 + 2 * (1 - x₁ - 3 * x₂) ^ 2) +
        t₃ ^ 2 * ((1 / 9 : ℝ) * t₃ ^ 2 + (4 / 9) * t₂ * t₃ + (2 / 3) * t₂ ^ 2 +
          (4 / 9) * t₁ * t₃ + (4 / 3) * t₁ * t₂) +
        t₀ * t₃ * ((4 / 9 : ℝ) * t₃ ^ 2 + (20 / 3) * t₂ * t₃ + 8 * t₂ ^ 2 +
          (20 / 3) * t₁ * t₃ + 16 * t₁ * t₂) +
        t₀ ^ 2 * ((22 / 3 : ℝ) * t₃ ^ 2 + 28 * t₂ * t₃ + 18 * t₂ ^ 2 +
          28 * t₁ * t₃ + 36 * t₁ * t₂) +
        t₀ ^ 3 * (12 * t₃ + 20 * t₂ + 20 * t₁ + 5 * t₀) := by
    dsimp only [t₀, t₁, t₂, t₃]
    ring
  have hnonneg :
      0 ≤ t₁ ^ 2 * ((5 * x₁ + 3 * x₂ - 2) ^ 2 + 2 * (1 - x₁ - 3 * x₂) ^ 2) +
        t₃ ^ 2 * ((1 / 9 : ℝ) * t₃ ^ 2 + (4 / 9) * t₂ * t₃ + (2 / 3) * t₂ ^ 2 +
          (4 / 9) * t₁ * t₃ + (4 / 3) * t₁ * t₂) +
        t₀ * t₃ * ((4 / 9 : ℝ) * t₃ ^ 2 + (20 / 3) * t₂ * t₃ + 8 * t₂ ^ 2 +
          (20 / 3) * t₁ * t₃ + 16 * t₁ * t₂) +
        t₀ ^ 2 * ((22 / 3 : ℝ) * t₃ ^ 2 + 28 * t₂ * t₃ + 18 * t₂ ^ 2 +
          28 * t₁ * t₃ + 36 * t₁ * t₂) +
        t₀ ^ 3 * (12 * t₃ + 20 * t₂ + 20 * t₁ + 5 * t₀) := by
    positivity
  linarith

/-- Sharpness witness for `three_var_lagrangian_le`: at `(x₁, x₂, x₃) = (1 / 2, 1 / 2, 0)`, the
ordering and sum hypotheses hold and the three-variable expression attains `3 / 32`. -/
theorem three_var_lagrangian_half_eq :
    let x₁ : ℝ := 1 / 2
    let x₂ : ℝ := 1 / 2
    let x₃ : ℝ := 0
    0 ≤ x₃ ∧ x₃ ≤ x₂ ∧ x₂ ≤ x₁ ∧ x₁ + x₂ + x₃ ≤ 1 ∧
      ((1 : ℝ) / 6) * (1 - x₁ ^ 3 - x₂ ^ 3 - x₃ ^ 3) -
        ((1 : ℝ) / 8) * (1 - x₁ ^ 2 - x₂ ^ 2 - x₃ * (1 - x₁ - x₂)) ^ 2 = 3 / 32 := by
  norm_num

private lemma sum_pad_fin {n m : ℕ} (hn : n ≤ m) (f : Fin n → ℝ) :
    ∑ i : Fin m, (if h : i.val < n then f ⟨i.val, h⟩ else 0) = ∑ i : Fin n, f i := by
  have hite :
      ∑ i : Fin m, (if h : i.val < n then f ⟨i.val, h⟩ else 0) =
        ∑ i : Fin m, if i.val < n then (if h : i.val < n then f ⟨i.val, h⟩ else 0) else 0 := by
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  rw [hite, ← sum_filter]
  symm
  refine sum_bij (fun i _ ↦ Fin.castLE hn i)
    (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hn h)
    (fun j hj ↦ ⟨⟨j.val, (mem_filter.mp hj).2⟩, mem_univ _, Fin.ext rfl⟩)
    (fun i _ ↦ by simp [Fin.castLE])

/-- Complete-graph Lagrangian bound on `Fin n` for nonnegative vertex weights summing to `1`. -/
theorem bfLagrangian_top_fin_le {n : ℕ} {w : Fin n → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) :
    bfLagrangian (⊤ : SimpleGraph (Fin n)) w ≤ 3 / 32 := by
  rw [bfLagrangian_top_eq hw_sum]
  let m : ℕ := max n 3
  have hnm : n ≤ m := le_max_left n 3
  have hm3 : 3 ≤ m := le_max_right n 3
  let wPad : Fin m → ℝ := fun i ↦ if h : i.val < n then w ⟨i.val, h⟩ else 0
  have hwPad_nonneg : ∀ i : Fin m, 0 ≤ wPad i := fun i ↦ by
    dsimp only [wPad]
    split_ifs with h
    · exact hw_nonneg _
    · exact le_rfl
  have hpad1 : ∑ i : Fin m, wPad i = 1 := (sum_pad_fin hnm w).trans hw_sum
  have hpad2 : ∑ i : Fin m, (wPad i) ^ 2 = ∑ i : Fin n, (w i) ^ 2 := by
    have hpow : ∀ i : Fin m, (wPad i) ^ 2 = if h : i.val < n then (w ⟨i.val, h⟩) ^ 2 else 0 := by
      intro i; dsimp only [wPad]; split_ifs <;> simp
    simp_rw [hpow]
    exact sum_pad_fin hnm (fun i ↦ (w i) ^ 2)
  have hpad3 : ∑ i : Fin m, (wPad i) ^ 3 = ∑ i : Fin n, (w i) ^ 3 := by
    have hpow : ∀ i : Fin m, (wPad i) ^ 3 = if h : i.val < n then (w ⟨i.val, h⟩) ^ 3 else 0 := by
      intro i; dsimp only [wPad]; split_ifs <;> simp
    simp_rw [hpow]
    exact sum_pad_fin hnm (fun i ↦ (w i) ^ 3)
  let σ : Equiv.Perm (Fin m) := Tuple.sort wPad
  let x : Fin m → ℝ := fun i ↦ wPad (σ i.rev)
  have hx_nonneg : ∀ i : Fin m, 0 ≤ x i := fun i ↦ hwPad_nonneg (σ i.rev)
  have hx_anti : Antitone x := by
    intro i j hij
    exact Tuple.monotone_sort wPad (Fin.rev_le_rev.mpr hij)
  have hx1 : ∑ i : Fin m, x i = 1 := by
    calc ∑ i : Fin m, x i = ∑ i : Fin m, wPad (σ i) := Equiv.sum_comp Fin.revPerm (wPad ∘ σ)
      _ = ∑ i : Fin m, wPad i := Equiv.sum_comp σ wPad
      _ = 1 := hpad1
  have hx2 : ∑ i : Fin m, (x i) ^ 2 = ∑ i : Fin n, (w i) ^ 2 := by
    calc ∑ i : Fin m, (x i) ^ 2
        = ∑ i : Fin m, (wPad (σ i)) ^ 2 :=
            Equiv.sum_comp Fin.revPerm (fun i ↦ (wPad (σ i)) ^ 2)
      _ = ∑ i : Fin m, (wPad i) ^ 2 := Equiv.sum_comp σ (fun i ↦ (wPad i) ^ 2)
      _ = ∑ i : Fin n, (w i) ^ 2 := hpad2
  have hx3 : ∑ i : Fin m, (x i) ^ 3 = ∑ i : Fin n, (w i) ^ 3 := by
    calc ∑ i : Fin m, (x i) ^ 3
        = ∑ i : Fin m, (wPad (σ i)) ^ 3 :=
            Equiv.sum_comp Fin.revPerm (fun i ↦ (wPad (σ i)) ^ 3)
      _ = ∑ i : Fin m, (wPad i) ^ 3 := Equiv.sum_comp σ (fun i ↦ (wPad i) ^ 3)
      _ = ∑ i : Fin n, (w i) ^ 3 := hpad3
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hi₀₂ : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have hi₁₂ : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  let x₁ : ℝ := x i₀
  let x₂ : ℝ := x i₁
  let x₃ : ℝ := x i₂
  have hx₃_nonneg : 0 ≤ x₃ := hx_nonneg i₂
  have hx₂₃ : x₃ ≤ x₂ := hx_anti (by simp [i₁, i₂, Fin.le_def])
  have hx₁₂ : x₂ ≤ x₁ := hx_anti (by simp [i₀, i₁, Fin.le_def])
  have hsub3 : ({i₀, i₁, i₂} : Finset (Fin m)) ⊆ univ := subset_univ _
  have hsum3_le : x₁ + x₂ + x₃ ≤ 1 := by
    have hs := sum_le_sum_of_subset_of_nonneg hsub3 (fun i _ _ ↦ hx_nonneg i)
    rw [sum_insert (by simp [hi₀₁, hi₀₂]), sum_pair hi₁₂, hx1] at hs
    linarith
  have hcube_le : x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 ≤ ∑ i : Fin n, (w i) ^ 3 := by
    rw [← hx3]
    have hs := sum_le_sum_of_subset_of_nonneg hsub3 (fun i _ _ ↦ pow_nonneg (hx_nonneg i) 3)
    rw [sum_insert (by simp [hi₀₁, hi₀₂]), sum_pair hi₁₂] at hs
    linarith
  have hsq_le : ∑ i : Fin n, (w i) ^ 2 ≤ x₁ ^ 2 + x₂ ^ 2 + x₃ * (1 - x₁ - x₂) := by
    rw [← hx2]
    have hsplit1 : ∑ i : Fin m, x i = x₁ + x₂ + ∑ i ∈ (univ.erase i₀).erase i₁, x i := by
      have hi1_mem : i₁ ∈ univ.erase i₀ := mem_erase.mpr ⟨hi₀₁.symm, mem_univ _⟩
      rw [← add_sum_erase univ x (mem_univ i₀), ← add_sum_erase (univ.erase i₀) x hi1_mem]
      ring
    have hsplit2 :
        ∑ i : Fin m, (x i) ^ 2 = x₁ ^ 2 + x₂ ^ 2 + ∑ i ∈ (univ.erase i₀).erase i₁, (x i) ^ 2 := by
      have hi1_mem : i₁ ∈ univ.erase i₀ := mem_erase.mpr ⟨hi₀₁.symm, mem_univ _⟩
      rw [← add_sum_erase univ (fun i ↦ (x i) ^ 2) (mem_univ i₀),
        ← add_sum_erase (univ.erase i₀) (fun i ↦ (x i) ^ 2) hi1_mem]
      ring
    have htail : ∑ i ∈ (univ.erase i₀).erase i₁, (x i) ^ 2 ≤
        x₃ * ∑ i ∈ (univ.erase i₀).erase i₁, x i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi ↦ ?_
      have hi1 : i ≠ i₁ := (mem_erase.mp hi).1
      have hi0 : i ≠ i₀ := (mem_erase.mp (mem_erase.mp hi).2).1
      have hge2 : i₂ ≤ i := by
        change (2 : ℕ) ≤ i.val
        have h0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have h1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
        omega
      have hle_x3 : x i ≤ x₃ := hx_anti hge2
      calc (x i) ^ 2 = x i * x i := by ring
        _ ≤ x₃ * x i := mul_le_mul_of_nonneg_right hle_x3 (hx_nonneg i)
    have hrem : ∑ i ∈ (univ.erase i₀).erase i₁, x i = 1 - x₁ - x₂ := by linarith
    rw [hrem] at htail
    linarith
  have hupper_le_one : x₁ ^ 2 + x₂ ^ 2 + x₃ * (1 - x₁ - x₂) ≤ 1 := by
    let s : ℝ := 1 - x₁ - x₂
    have hs_ge : x₃ ≤ s := by dsimp only [s]; linarith
    have hx₁_nn : 0 ≤ x₁ := le_trans hx₃_nonneg (le_trans hx₂₃ hx₁₂)
    have hx₂_nn : 0 ≤ x₂ := le_trans hx₃_nonneg hx₂₃
    have hs_nn : 0 ≤ s := le_trans hx₃_nonneg hs_ge
    have h1 : x₃ * s ≤ s ^ 2 := by nlinarith
    have h2 : (x₁ + x₂ + s) ^ 2 = 1 := by dsimp only [s]; ring
    nlinarith
  have hsq_diff_nonneg : 0 ≤ 1 - (x₁ ^ 2 + x₂ ^ 2 + x₃ * (1 - x₁ - x₂)) :=
    sub_nonneg.mpr hupper_le_one
  have hsq_diff_le :
      1 - (x₁ ^ 2 + x₂ ^ 2 + x₃ * (1 - x₁ - x₂)) ≤ 1 - ∑ i : Fin n, (w i) ^ 2 := by linarith
  have hsq_pow_le :
      (1 - (x₁ ^ 2 + x₂ ^ 2 + x₃ * (1 - x₁ - x₂))) ^ 2 ≤ (1 - ∑ i : Fin n, (w i) ^ 2) ^ 2 := by
    nlinarith
  have hcomp :
      ((1 : ℝ) / 6) * (1 - ∑ i : Fin n, (w i) ^ 3) -
          ((1 : ℝ) / 8) * (1 - ∑ i : Fin n, (w i) ^ 2) ^ 2 ≤
        ((1 : ℝ) / 6) * (1 - x₁ ^ 3 - x₂ ^ 3 - x₃ ^ 3) -
          ((1 : ℝ) / 8) * (1 - x₁ ^ 2 - x₂ ^ 2 - x₃ * (1 - x₁ - x₂)) ^ 2 := by
    linarith
  exact hcomp.trans (three_var_lagrangian_le hx₃_nonneg hx₂₃ hx₁₂ hsum3_le)

/-- Complete-graph Lagrangian bound for any finite vertex type `V` and nonnegative vertex weights
summing to `1`: `bfLagrangian (⊤ : SimpleGraph V) w ≤ 3 / 32`. -/
theorem bfLagrangian_top_le [Fintype V] {w : V → ℝ} (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_sum : ∑ x, w x = 1) :
    bfLagrangian (⊤ : SimpleGraph V) w ≤ 3 / 32 := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let w' : Fin (Fintype.card V) → ℝ := w ∘ e.symm
  have hw'_nonneg : ∀ i, 0 ≤ w' i := fun i ↦ hw_nonneg (e.symm i)
  have hw'_sum : ∑ i, w' i = 1 := (Equiv.sum_comp e.symm w).trans hw_sum
  have hw'_2 : ∑ i, (w' i) ^ 2 = ∑ x, (w x) ^ 2 :=
    Equiv.sum_comp e.symm (fun x ↦ (w x) ^ 2)
  have hw'_3 : ∑ i, (w' i) ^ 3 = ∑ x, (w x) ^ 3 :=
    Equiv.sum_comp e.symm (fun x ↦ (w x) ^ 3)
  rw [bfLagrangian_top_eq hw_sum, ← hw'_2, ← hw'_3, ← bfLagrangian_top_eq hw'_sum]
  exact bfLagrangian_top_fin_le hw'_nonneg hw'_sum

/-- Sharpness witness: on `K₂` (`⊤ : SimpleGraph (Fin 2)`) with uniform weights `1 / 2`, the
Lagrangian `L_{BF}(K₂)` attains `3 / 32`. -/
theorem bfLagrangian_top_fin2_half_eq :
    bfLagrangian (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ (1 : ℝ) / 2) = 3 / 32 := by
  rw [bfLagrangian_top_eq (by simp only [Fin.sum_univ_two]; norm_num)]
  simp only [Fin.sum_univ_two]
  norm_num

end CompleteLagrangian

end Papers.arxiv_2507_17666
