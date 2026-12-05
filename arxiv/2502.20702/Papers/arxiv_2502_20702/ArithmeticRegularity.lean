module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I.D. Shkredov, "On common energies and
   sumsets II", arXiv:2502.20702, https://arxiv.org/abs/2502.20702, DOI:
   https://doi.org/10.1016/j.disc.2026.115296. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CommonEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Papers.arxiv_2502_20702.MainBound

/-!
# Arithmetic Regularity Lemma via Disjoint Common Energy

Formalization of Shkredov's arithmetic regularity lemma from
`main.tex` (Section 5), decomposing any
finite subset `A` of an additive commutative group with `E[A] = #A ^ 3 / K` into large,
structured, weakly communicating components and a low-energy noise term.

To establish the exact bound `disjointAddCommonEnergyRatio (parts j) ≤ 4 * K * (ω * ε)⁻¹ ^ 2`
without losing a factor of `#A / #(parts j)`, the proof maximizes the additive-energy partition
functional `∑ B ∈ P, (E[B] - #A ^ 3 * h (#B / #A))` over all partitions `P` of `A` into nonempty
subsets, where `h` is a convex piecewise `x ^ 3` / `x ^ (3 / 2)` penalty calibrated to `K`, `ε`,
and `ω`.

## Main declarations

* `Papers.arxiv_2502_20702.arithmetic_regularity`: quantitative arithmetic regularity
  decomposition with explicit doubling exponent constant `589824`.
* `Papers.arxiv_2502_20702.arithmetic_regularity_exists`: existential-constant form matching the
  asymptotic statement in the source paper.
* `Papers.arxiv_2502_20702.arithmetic_regularity_witness_int`: concrete non-vacuity witness on
  `A = {0, 1, 2, 3} : Finset ℤ` at `K = 16 / 11`, `ε = 1 / 4`, `ω = 1 / 4` producing at least one
  structured component.

## Source correspondence

* `main.tex` (Section `\label{sec:application}`):
  - `\label{t:str}`: `Papers.arxiv_2502_20702.arithmetic_regularity`,
    `Papers.arxiv_2502_20702.arithmetic_regularity_exists`,
    `Papers.arxiv_2502_20702.arithmetic_regularity_witness_int`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise Combinatorics.Additive

namespace Papers.arxiv_2502_20702

open Finset

/-! ### 1. Additive Energy Split, Merge, and Partition Inequalities -/

section EnergyHelpers

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def repAdd (U V : Finset G) (x : G) : ℕ :=
  #{p ∈ U ×ˢ V | p.1 + p.2 = x}

private lemma repAdd_eq_zero_of_not_mem {U V : Finset G} {x : G} (hx : x ∉ U + V) :
    repAdd U V x = 0 := by
  rw [repAdd, card_eq_zero, filter_eq_empty_iff]
  intro p hp hsum
  exact hx (mem_add.2 ⟨p.1, (mem_product.1 hp).1, p.2, (mem_product.1 hp).2, hsum⟩)

private lemma addEnergy_eq_sum_repAdd_sq {U V W : Finset G} (hW : U + V ⊆ W) :
    E[U, V] = ∑ x ∈ W, repAdd U V x ^ 2 := by
  rw [addEnergy_eq_sum_sq']
  refine sum_subset hW fun x _ hx ↦ ?_
  change repAdd U V x ^ 2 = 0
  rw [repAdd_eq_zero_of_not_mem hx, zero_pow two_ne_zero]

private lemma repAdd_comm (U V : Finset G) (x : G) : repAdd U V x = repAdd V U x := by
  unfold repAdd
  refine card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [add_comm, hp.2]⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
  · intro q hq
    rw [mem_filter, mem_product] at hq
    exact ⟨(q.2, q.1), mem_filter.2 ⟨mem_product.2 ⟨hq.1.2, hq.1.1⟩, by rw [add_comm, hq.2]⟩, rfl⟩

private lemma repAdd_union_self {S T : Finset G} (hST : Disjoint S T) (x : G) :
    repAdd (S ∪ T) (S ∪ T) x = repAdd S S x + repAdd T T x + 2 * repAdd S T x := by
  have hprod : (S ∪ T) ×ˢ (S ∪ T) = (S ×ˢ S) ∪ (T ×ˢ T) ∪ (S ×ˢ T) ∪ (T ×ˢ S) := by
    ext ⟨a, b⟩
    simp only [mem_product, mem_union]
    tauto
  have hdSS_TT : Disjoint (S ×ˢ S) (T ×ˢ T) := disjoint_product.2 (Or.inl hST)
  have hdSS_ST : Disjoint (S ×ˢ S) (S ×ˢ T) := disjoint_product.2 (Or.inr hST)
  have hdTT_ST : Disjoint (T ×ˢ T) (S ×ˢ T) := disjoint_product.2 (Or.inl hST.symm)
  have hdSS_TS : Disjoint (S ×ˢ S) (T ×ˢ S) := disjoint_product.2 (Or.inl hST)
  have hdTT_TS : Disjoint (T ×ˢ T) (T ×ˢ S) := disjoint_product.2 (Or.inr hST.symm)
  have hdST_TS : Disjoint (S ×ˢ T) (T ×ˢ S) := disjoint_product.2 (Or.inl hST)
  have hfilt : ∀ {U V : Finset (G × G)}, Disjoint U V →
      Disjoint (U.filter fun p ↦ p.1 + p.2 = x) (V.filter fun p ↦ p.1 + p.2 = x) :=
    fun h ↦ h.mono (filter_subset _ _) (filter_subset _ _)
  have hlhs : repAdd (S ∪ T) (S ∪ T) x =
      repAdd S S x + repAdd T T x + repAdd S T x + repAdd T S x := by
    dsimp only [repAdd]
    rw [hprod, filter_union, filter_union, filter_union]
    rw [card_union_of_disjoint
      (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hfilt hdSS_TS, hfilt hdTT_TS⟩, hfilt hdST_TS⟩)]
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hfilt hdSS_ST, hfilt hdTT_ST⟩)]
    rw [card_union_of_disjoint (hfilt hdSS_TT)]
  rw [hlhs, repAdd_comm T S x]
  ring

private lemma sum_repAdd_mul_le_addEnergy (S T : Finset G) :
    ∑ x ∈ (S ∪ T) + (S ∪ T), repAdd S S x * repAdd T T x ≤ E[S, T] := by
  let Q₁ := ((S ×ˢ S) ×ˢ (T ×ˢ T)).filter fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2
  have hsum_eq : ∑ x ∈ (S ∪ T) + (S ∪ T), repAdd S S x * repAdd T T x = #Q₁ := by
    have h1 : ∑ x ∈ (S ∪ T) + (S ∪ T), repAdd S S x * repAdd T T x =
        ∑ x ∈ (S ∪ T) + (S ∪ T), #{q ∈ Q₁ | q.1.1 + q.1.2 = x} := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [repAdd, repAdd, ← card_product]
      refine card_bij (fun p _ ↦ p) ?_ ?_ ?_
      · intro p hp
        rw [mem_product, mem_filter, mem_filter] at hp
        rw [mem_filter, mem_filter, mem_product]
        exact ⟨⟨⟨hp.1.1, hp.2.1⟩, hp.1.2.trans hp.2.2.symm⟩, hp.1.2⟩
      · intro _ _ _ _ h; exact h
      · intro q hq
        rw [mem_filter, mem_filter, mem_product] at hq
        exact ⟨q, mem_product.2 ⟨mem_filter.2 ⟨hq.1.1.1, hq.2⟩,
          mem_filter.2 ⟨hq.1.1.2, hq.1.2.symm.trans hq.2⟩⟩, rfl⟩
    rw [h1, ← card_biUnion]
    · congr 1
      ext q
      simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨_, _, hq, _⟩; exact hq
      · intro hq
        refine ⟨q.1.1 + q.1.2, ?_, hq, rfl⟩
        have hmem := (mem_filter.1 hq).1
        rw [mem_product, mem_product] at hmem
        exact add_mem_add (mem_union_left T hmem.1.1) (mem_union_left T hmem.1.2)
    · intro x _ y _ hxy
      rw [Function.onFun, disjoint_left]
      intro q hqx hqy
      exact hxy ((mem_filter.1 hqx).2.symm.trans (mem_filter.1 hqy).2)
  let D : Finset G := (S - T) ∪ (T - S)
  let d : G → ℕ := fun x ↦ #{p ∈ S ×ˢ T | p.1 - p.2 = x}
  have hQ₁_eq : #Q₁ = ∑ x ∈ D, d x * d (-x) := by
    have h1 : ∑ x ∈ D, d x * d (-x) = ∑ x ∈ D, #{q ∈ Q₁ | q.1.1 - q.2.1 = x} := by
      refine sum_congr rfl fun x _ ↦ ?_
      dsimp only [d]
      rw [← card_product]
      refine card_bij (fun p _ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ?_ ?_ ?_
      · intro p hp
        rw [mem_product, mem_filter, mem_filter, mem_product, mem_product] at hp
        rw [mem_filter, mem_filter, mem_product, mem_product, mem_product]
        refine ⟨⟨⟨⟨hp.1.1.1, hp.2.1.1⟩, ⟨hp.1.1.2, hp.2.1.2⟩⟩, ?_⟩, hp.1.2⟩
        have h1' : p.1.1 - p.1.2 = x := hp.1.2
        have h2' : p.2.1 - p.2.2 = -x := hp.2.2
        have h0 : (p.1.1 - p.1.2) + (p.2.1 - p.2.2) = 0 := by rw [h1', h2', add_neg_cancel]
        exact eq_of_sub_eq_zero (by rw [← h0]; abel)
      · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _ ⟨⟨c₁, d₁⟩, ⟨c₂, d₂⟩⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := h
        rfl
      · rintro ⟨⟨s₁, s₂⟩, ⟨t₁, t₂⟩⟩ hq
        rw [mem_filter, mem_filter, mem_product, mem_product, mem_product] at hq
        refine ⟨((s₁, t₁), (s₂, t₂)), ?_, rfl⟩
        rw [mem_product, mem_filter, mem_filter, mem_product, mem_product]
        refine ⟨⟨⟨hq.1.1.1.1, hq.1.1.2.1⟩, hq.2⟩, ⟨⟨hq.1.1.1.2, hq.1.1.2.2⟩, ?_⟩⟩
        have hsum : s₁ + s₂ = t₁ + t₂ := hq.1.2
        have hsub : s₁ - t₁ = x := hq.2
        rw [← hsub]
        have h0 : (s₁ + s₂) - (t₁ + t₂) = 0 := sub_eq_zero.2 hsum
        exact eq_neg_of_add_eq_zero_left (by rw [← h0]; abel)
    rw [h1, ← card_biUnion]
    · congr 1
      ext q
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro hq
        have hmem := (mem_filter.1 hq).1
        rw [mem_product, mem_product, mem_product] at hmem
        exact ⟨q.1.1 - q.2.1, mem_union_left _ (sub_mem_sub hmem.1.1 hmem.2.1), hq, rfl⟩
      · rintro ⟨_, _, hq, _⟩; exact hq
    · intro x _ y _ hxy
      rw [Function.onFun, disjoint_left]
      intro q hqx hqy
      exact hxy ((mem_filter.1 hqx).2.symm.trans (mem_filter.1 hqy).2)
  have hD_neg : ∑ x ∈ D, d (-x) ^ 2 = ∑ x ∈ D, d x ^ 2 := by
    refine sum_bij (fun x _ ↦ -x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [D, mem_union, mem_sub] at hx ⊢
      rcases hx with ⟨s, hs, t, ht, rfl⟩ | ⟨t, ht, s, hs, rfl⟩
      · exact Or.inr ⟨t, ht, s, hs, by abel⟩
      · exact Or.inl ⟨s, hs, t, ht, by abel⟩
    · intro _ _ _ _ h; exact neg_injective h
    · intro y hy
      refine ⟨-y, ?_, neg_neg y⟩
      simp only [D, mem_union, mem_sub] at hy ⊢
      rcases hy with ⟨s, hs, t, ht, rfl⟩ | ⟨t, ht, s, hs, rfl⟩
      · exact Or.inr ⟨t, ht, s, hs, by abel⟩
      · exact Or.inl ⟨s, hs, t, ht, by abel⟩
    · intro _ _; rfl
  have hsum_d_sq : ∑ x ∈ D, d x ^ 2 = E[S, T] := by
    rw [addEnergy_eq_card_filter]
    have h1 : ∑ x ∈ D, d x ^ 2 =
        ∑ x ∈ D,
          #{q ∈ (S ×ˢ T) ×ˢ (S ×ˢ T) | q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ q.1.1 - q.2.2 = x} := by
      refine sum_congr rfl fun x _ ↦ ?_
      dsimp only [d]
      rw [sq, ← card_product]
      refine card_bij (fun p _ ↦ ((p.1.1, p.2.2), (p.2.1, p.1.2))) ?_ ?_ ?_
      · intro p hp
        rw [mem_product, mem_filter, mem_filter, mem_product, mem_product] at hp
        rw [mem_filter, mem_product, mem_product, mem_product]
        refine ⟨⟨⟨hp.1.1.1, hp.2.1.2⟩, ⟨hp.2.1.1, hp.1.1.2⟩⟩, ?_, hp.1.2⟩
        have h0 : (p.1.1 - p.1.2) - (p.2.1 - p.2.2) = 0 :=
          sub_eq_zero.2 (hp.1.2.trans hp.2.2.symm)
        exact eq_of_sub_eq_zero (by rw [← h0]; abel)
      · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _ ⟨⟨c₁, d₁⟩, ⟨c₂, d₂⟩⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := h
        rfl
      · rintro ⟨⟨s₁, t₂⟩, ⟨s₂, t₁⟩⟩ hq
        rw [mem_filter, mem_product, mem_product, mem_product] at hq
        refine ⟨((s₁, t₁), (s₂, t₂)), ?_, rfl⟩
        rw [mem_product, mem_filter, mem_filter, mem_product, mem_product]
        refine ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, hq.2.2⟩, ⟨⟨hq.1.2.1, hq.1.1.2⟩, ?_⟩⟩
        have h0 : (s₁ + t₂) - (s₂ + t₁) = 0 := sub_eq_zero.2 hq.2.1
        rw [← hq.2.2]
        exact eq_of_sub_eq_zero (by rw [← neg_eq_zero.2 h0]; abel)
    rw [h1, ← card_biUnion]
    · congr 1
      ext q
      simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨_, _, hmem, heq, _⟩; exact ⟨hmem, heq⟩
      · rintro ⟨hmem, heq⟩
        rw [mem_product, mem_product, mem_product] at hmem
        exact ⟨q.1.1 - q.2.2, mem_union_left _ (sub_mem_sub hmem.1.1 hmem.2.2),
          mem_product.2 ⟨mem_product.2 hmem.1, mem_product.2 hmem.2⟩, heq, rfl⟩
    · intro x _ y _ hxy
      rw [Function.onFun, disjoint_left]
      intro q hqx hqy
      exact hxy ((mem_filter.1 hqx).2.2.symm.trans (mem_filter.1 hqy).2.2)
  have h2le : 2 * ∑ x ∈ D, d x * d (-x) ≤ 2 * ∑ x ∈ D, d x ^ 2 := by
    calc 2 * ∑ x ∈ D, d x * d (-x)
        = ∑ x ∈ D, 2 * (d x * d (-x)) := mul_sum ..
      _ ≤ ∑ x ∈ D, (d x ^ 2 + d (-x) ^ 2) := by
          refine sum_le_sum fun x _ ↦ ?_
          zify
          nlinarith [sq_nonneg ((d x : ℤ) - (d (-x) : ℤ))]
      _ = ∑ x ∈ D, d x ^ 2 + ∑ x ∈ D, d (-x) ^ 2 := sum_add_distrib
      _ = 2 * ∑ x ∈ D, d x ^ 2 := by rw [hD_neg, two_mul]
  rw [hsum_eq, hQ₁_eq, ← hsum_d_sq]
  omega

private lemma four_mul_addEnergy_le_addEnergy_union_sub {S T : Finset G} (hST : Disjoint S T) :
    E[S] + E[T] + 4 * E[S, T] ≤ E[S ∪ T] := by
  let W := (S ∪ T) + (S ∪ T)
  have hSS : S + S ⊆ W := add_subset_add subset_union_left subset_union_left
  have hTT : T + T ⊆ W := add_subset_add subset_union_right subset_union_right
  have hST_sub : S + T ⊆ W := add_subset_add subset_union_left subset_union_right
  rw [addEnergy_eq_sum_repAdd_sq (U := S) (V := S) (W := W) hSS,
    addEnergy_eq_sum_repAdd_sq (U := T) (V := T) (W := W) hTT,
    addEnergy_eq_sum_repAdd_sq (U := S) (V := T) (W := W) hST_sub,
    addEnergy_eq_sum_repAdd_sq (U := S ∪ T) (V := S ∪ T) (W := W) Subset.rfl,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [repAdd_union_self hST]
  zify
  have h1 : (0 : ℤ) ≤ repAdd S S x := Nat.cast_nonneg _
  have h2 : (0 : ℤ) ≤ repAdd T T x := Nat.cast_nonneg _
  have h3 : (0 : ℤ) ≤ repAdd S T x := Nat.cast_nonneg _
  nlinarith

private lemma addEnergy_union_sub_sq_le {S T : Finset G} (hST : Disjoint S T) :
    ((E[S ∪ T] : ℝ) - (E[S] : ℝ) - (E[T] : ℝ)) ^ 2 ≤ 16 * (E[S ∪ T] : ℝ) * (E[S, T] : ℝ) := by
  let W := (S ∪ T) + (S ∪ T)
  have hSS : S + S ⊆ W := add_subset_add subset_union_left subset_union_left
  have hTT : T + T ⊆ W := add_subset_add subset_union_right subset_union_right
  have hST_sub : S + T ⊆ W := add_subset_add subset_union_left subset_union_right
  let F : G → ℝ := fun x ↦ (repAdd S S x : ℝ)
  let Gf : G → ℝ := fun x ↦ (repAdd T T x : ℝ)
  let H : G → ℝ := fun x ↦ (repAdd S T x : ℝ)
  have hU_eq : (E[S ∪ T] : ℝ) = ∑ x ∈ W, (F x + Gf x + 2 * H x) ^ 2 := by
    rw [addEnergy_eq_sum_repAdd_sq (U := S ∪ T) (V := S ∪ T) (W := W) Subset.rfl, Nat.cast_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [repAdd_union_self hST]
    push_cast [F, Gf, H]
    ring
  have hS_eq : (E[S] : ℝ) = ∑ x ∈ W, F x ^ 2 := by
    rw [addEnergy_eq_sum_repAdd_sq hSS, Nat.cast_sum]
    refine sum_congr rfl fun x _ ↦ by push_cast [F]; rfl
  have hT_eq : (E[T] : ℝ) = ∑ x ∈ W, Gf x ^ 2 := by
    rw [addEnergy_eq_sum_repAdd_sq hTT, Nat.cast_sum]
    refine sum_congr rfl fun x _ ↦ by push_cast [Gf]; rfl
  have hST_eq : (E[S, T] : ℝ) = ∑ x ∈ W, H x ^ 2 := by
    rw [addEnergy_eq_sum_repAdd_sq hST_sub, Nat.cast_sum]
    refine sum_congr rfl fun x _ ↦ by push_cast [H]; rfl
  have hFG_le : ∑ x ∈ W, F x * Gf x ≤ ∑ x ∈ W, H x ^ 2 := by
    rw [← hST_eq]
    have hnat := sum_repAdd_mul_le_addEnergy S T
    have hcast : ((∑ x ∈ W, repAdd S S x * repAdd T T x : ℕ) : ℝ) ≤ (E[S, T] : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_sum, Nat.cast_mul, F, Gf] using hcast
  have hdiff_nn : 0 ≤ (E[S ∪ T] : ℝ) - (E[S] : ℝ) - (E[T] : ℝ) := by
    have h4 : (E[S] : ℝ) + (E[T] : ℝ) + 4 * (E[S, T] : ℝ) ≤ (E[S ∪ T] : ℝ) := by
      exact_mod_cast four_mul_addEnergy_le_addEnergy_union_sub hST
    have hE_nn : (0 : ℝ) ≤ (E[S, T] : ℝ) := Nat.cast_nonneg _
    linarith
  have hdiff_eq : (E[S ∪ T] : ℝ) - (E[S] : ℝ) - (E[T] : ℝ) =
      4 * (∑ x ∈ W, H x ^ 2) + 2 * (∑ x ∈ W, F x * Gf x) +
        4 * (∑ x ∈ W, (F x + Gf x) * H x) := by
    rw [hU_eq, hS_eq, hT_eq]
    have hexp : ∑ x ∈ W, (F x + Gf x + 2 * H x) ^ 2 =
        (∑ x ∈ W, F x ^ 2) + (∑ x ∈ W, Gf x ^ 2) + 4 * (∑ x ∈ W, H x ^ 2) +
          2 * (∑ x ∈ W, F x * Gf x) + 4 * (∑ x ∈ W, (F x + Gf x) * H x) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ by ring
    linarith
  have hdiff_le : (E[S ∪ T] : ℝ) - (E[S] : ℝ) - (E[T] : ℝ) ≤
      4 * ∑ x ∈ W, (F x + Gf x + 2 * H x) * H x := by
    have hstep : 6 * (∑ x ∈ W, H x ^ 2) + 4 * (∑ x ∈ W, (F x + Gf x) * H x) ≤
        4 * ∑ x ∈ W, (F x + Gf x + 2 * H x) * H x := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ ↦ ?_
      have hH_nn : 0 ≤ H x := Nat.cast_nonneg _
      nlinarith
    linarith
  have hCS : (∑ x ∈ W, (F x + Gf x + 2 * H x) * H x) ^ 2 ≤
      (∑ x ∈ W, (F x + Gf x + 2 * H x) ^ 2) * (∑ x ∈ W, H x ^ 2) :=
    sum_mul_sq_le_sq_mul_sq W (fun x ↦ F x + Gf x + 2 * H x) H
  calc ((E[S ∪ T] : ℝ) - (E[S] : ℝ) - (E[T] : ℝ)) ^ 2
      ≤ (4 * ∑ x ∈ W, (F x + Gf x + 2 * H x) * H x) ^ 2 :=
        pow_le_pow_left₀ hdiff_nn hdiff_le 2
    _ = 16 * (∑ x ∈ W, (F x + Gf x + 2 * H x) * H x) ^ 2 := by ring
    _ ≤ 16 * ((∑ x ∈ W, (F x + Gf x + 2 * H x) ^ 2) * (∑ x ∈ W, H x ^ 2)) := by gcongr
    _ = 16 * (E[S ∪ T] : ℝ) * (E[S, T] : ℝ) := by rw [← hU_eq, ← hST_eq]; ring

private lemma addEnergy_noise_add_sum_le {A : Finset G} {P I : Finset (Finset G)}
    (hIP : I ⊆ P) (hPdisj : (P : Set (Finset G)).PairwiseDisjoint id)
    (hPcov : P.biUnion id = A) :
    E[I.biUnion id, A] + ∑ B ∈ P \ I, E[B] ≤ E[A] := by
  let Ω : Finset G := I.biUnion id
  let Q : Finset G → Finset G → Finset ((G × G) × (G × G)) := fun U V ↦
    ((U ×ˢ V) ×ˢ (U ×ˢ V)).filter fun x ↦ x.1.1 + x.1.2 = x.2.1 + x.2.2
  have hQ_card : ∀ U V : Finset G, #(Q U V) = E[U, V] := fun U V ↦
    (addEnergy_eq_card_filter U V).symm
  have hΩA : Ω ⊆ A := hPcov ▸ biUnion_subset_biUnion_of_subset_left id hIP
  have hB_sub : ∀ B ∈ P, B ⊆ A := fun B hB ↦ hPcov ▸ subset_biUnion_of_mem id hB
  have hQ_sub_Ω : Q Ω A ⊆ Q A A :=
    filter_subset_filter _ (product_subset_product
      (product_subset_product hΩA Subset.rfl) (product_subset_product hΩA Subset.rfl))
  have hQ_sub_B : ∀ B ∈ P \ I, Q B B ⊆ Q A A := fun B hB ↦ by
    have hBA : B ⊆ A := hB_sub B (mem_sdiff.1 hB).1
    exact filter_subset_filter _ (product_subset_product
      (product_subset_product hBA hBA) (product_subset_product hBA hBA))
  have hQ_disj_parts : ((P \ I : Finset (Finset G)) : Set (Finset G)).PairwiseDisjoint
      (fun B ↦ Q B B) := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe, mem_sdiff] at hB₁ hB₂
    have hdisj : Disjoint B₁ B₂ := hPdisj hB₁.1 hB₂.1 hne
    rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    rw [mem_filter, mem_product, mem_product] at hx₁ hx₂
    exact disjoint_left.1 hdisj hx₁.1.1.1 hx₂.1.1.1
  have hQ_disj_Ω : Disjoint (Q Ω A) ((P \ I).biUnion fun B ↦ Q B B) := by
    rw [disjoint_left]
    intro x hxΩ hxU
    rw [mem_biUnion] at hxU
    obtain ⟨B, hB, hxB⟩ := hxU
    rw [mem_sdiff] at hB
    rw [mem_filter, mem_product, mem_product] at hxΩ hxB
    obtain ⟨C, hCI, hxC⟩ := mem_biUnion.1 hxΩ.1.1.1
    have hCB : C ≠ B := fun h ↦ hB.2 (h ▸ hCI)
    exact disjoint_left.1 (hPdisj (hIP hCI) hB.1 hCB) hxC hxB.1.1.1
  have hunion_sub : Q Ω A ∪ (P \ I).biUnion (fun B ↦ Q B B) ⊆ Q A A :=
    union_subset hQ_sub_Ω (biUnion_subset.2 hQ_sub_B)
  have hcard : #(Q Ω A) + ∑ B ∈ P \ I, #(Q B B) ≤ #(Q A A) := by
    rw [← card_biUnion hQ_disj_parts, ← card_union_of_disjoint hQ_disj_Ω]
    exact card_le_card hunion_sub
  simpa only [hQ_card] using hcard

end EnergyHelpers

/-! ### 2. Convex Penalty Potential and Algebraic Bounds -/

section PotentialHelpers

private noncomputable def phi (u : ℝ) : ℝ :=
  if u ≤ 1 then u ^ 3 else 2 * u ^ (3 / 2 : ℝ) - 1

private lemma phi_of_le_one {u : ℝ} (hu : u ≤ 1) : phi u = u ^ 3 := by
  simp only [phi, hu, ↓reduceIte]

private lemma phi_of_one_lt {u : ℝ} (hu : 1 < u) : phi u = 2 * u ^ (3 / 2 : ℝ) - 1 := by
  have hnot : ¬ u ≤ 1 := not_le.2 hu
  simp only [phi, hnot, ↓reduceIte]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  have h1 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [h1, Real.rpow_add' hx (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [rpow_three_halves_eq_mul_sqrt hx, mul_pow, Real.sq_sqrt hx]
  ring

private lemma phi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ phi u := by
  unfold phi
  split_ifs with h
  · positivity
  · push Not at h
    have h1 : (1 : ℝ) ≤ u ^ (3 / 2 : ℝ) := Real.one_le_rpow h.le (by norm_num)
    linarith

private lemma phi_le_two_rpow {u : ℝ} (hu : 0 ≤ u) : phi u ≤ 2 * u ^ (3 / 2 : ℝ) := by
  unfold phi
  split_ifs with h
  · have hsq : Real.sqrt u ≤ 1 := Real.sqrt_le_one.2 h
    have hr : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := rpow_three_halves_eq_mul_sqrt hu
    have hnn : 0 ≤ u * Real.sqrt u := by positivity
    have h1 : u ^ 3 ≤ u * Real.sqrt u := by
      have hu2 : u ^ 2 ≤ Real.sqrt u := by
        have hsqrt_nn : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
        nlinarith [Real.sq_sqrt hu]
      nlinarith
    linarith
  · linarith

private lemma rpow_three_halves_superadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) ≤ (a + b) ^ (3 / 2 : ℝ) := by
  have hab : 0 ≤ a + b := add_nonneg ha hb
  have hsq : (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) ^ 2 ≤ ((a + b) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [rpow_three_halves_sq hab]
    have hA : (a ^ (3 / 2 : ℝ)) ^ 2 = a ^ 3 := rpow_three_halves_sq ha
    have hB : (b ^ (3 / 2 : ℝ)) ^ 2 = b ^ 3 := rpow_three_halves_sq hb
    have hAM : 2 * Real.sqrt (a * b) ≤ a + b := by
      have h1 : (Real.sqrt a - Real.sqrt b) ^ 2 ≥ 0 := sq_nonneg _
      rw [Real.sqrt_mul ha]
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hprod : a ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) = a * b * Real.sqrt (a * b) := by
      rw [rpow_three_halves_eq_mul_sqrt ha, rpow_three_halves_eq_mul_sqrt hb, Real.sqrt_mul ha]
      ring
    have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
    have h2 : 2 * (a ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ)) ≤ a * b * (a + b) := by
      rw [hprod]
      nlinarith
    nlinarith
  exact le_of_sq_le_sq hsq (Real.rpow_nonneg hab _)

private lemma phi_sub_le_three_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    phi (a + b) - phi a - phi b ≤ 3 * a * b * (a + b) := by
  let ψ : ℝ → ℝ := fun u ↦ u ^ 3 - phi u
  have hψ_eq : ∀ u : ℝ, 0 ≤ u →
      ψ u = if u ≤ 1 then 0 else (u ^ (3 / 2 : ℝ) - 1) ^ 2 := by
    intro u hu
    dsimp only [ψ, phi]
    split_ifs with h
    · ring
    · have hsq := rpow_three_halves_sq hu
      linarith [show (u ^ (3 / 2 : ℝ) - 1) ^ 2 =
        (u ^ (3 / 2 : ℝ)) ^ 2 - 2 * u ^ (3 / 2 : ℝ) + 1 by ring]
  have hψ_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ ψ u := fun u hu ↦ by
    rw [hψ_eq u hu]
    split_ifs <;> positivity
  have hψ_mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → ψ u ≤ ψ v := by
    intro u v hu huv
    have hv : 0 ≤ v := hu.trans huv
    rw [hψ_eq u hu, hψ_eq v hv]
    split_ifs with hu1 hv1 hv1
    · exact le_rfl
    · positivity
    · linarith
    · push Not at hu1 hv1
      have hr : u ^ (3 / 2 : ℝ) ≤ v ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hu huv (by norm_num)
      have hu_ge : (1 : ℝ) ≤ u ^ (3 / 2 : ℝ) := Real.one_le_rpow hu1.le (by norm_num)
      nlinarith
  have hψ_super : ψ a + ψ b ≤ ψ (a + b) := by
    by_cases ha1 : a ≤ 1
    · rw [hψ_eq a ha]
      simp only [ha1, ↓reduceIte, zero_add]
      exact hψ_mono hb (by linarith)
    · by_cases hb1 : b ≤ 1
      · rw [hψ_eq b hb]
        simp only [hb1, ↓reduceIte, add_zero]
        exact hψ_mono ha (by linarith)
      · push Not at ha1 hb1
        have hab1 : 1 < a + b := by linarith
        have ha_not : ¬ a ≤ 1 := not_le.2 ha1
        have hb_not : ¬ b ≤ 1 := not_le.2 hb1
        have hab_not : ¬ a + b ≤ 1 := not_le.2 hab1
        rw [hψ_eq a ha, hψ_eq b hb, hψ_eq (a + b) (add_nonneg ha hb)]
        simp only [ha_not, hb_not, hab_not, ↓reduceIte]
        have hX : 0 ≤ a ^ (3 / 2 : ℝ) - 1 := by
          linarith [Real.one_le_rpow ha1.le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        have hY : 0 ≤ b ^ (3 / 2 : ℝ) - 1 := by
          linarith [Real.one_le_rpow hb1.le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        have hsup := rpow_three_halves_superadd ha hb
        nlinarith
  have hgoal : phi (a + b) - phi a - phi b =
      3 * a * b * (a + b) - (ψ (a + b) - ψ a - ψ b) := by
    dsimp only [ψ]
    ring
  linarith

private lemma rpow_three_halves_sub_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < a + b) :
    a * b / Real.sqrt (a + b) ≤ (a + b) ^ (3 / 2 : ℝ) - a ^ (3 / 2 : ℝ) - b ^ (3 / 2 : ℝ) := by
  let m := a + b
  have hm_pos : 0 < m := hm
  let u := Real.sqrt (a / m)
  let v := Real.sqrt (b / m)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = a / m := Real.sq_sqrt (div_nonneg ha hm_pos.le)
  have hv2 : v ^ 2 = b / m := Real.sq_sqrt (div_nonneg hb hm_pos.le)
  have huv : u ^ 2 + v ^ 2 = 1 := by
    rw [hu2, hv2, ← add_div, div_self hm_pos.ne']
  have hu1 : u ≤ 1 := by nlinarith
  have hv1 : v ≤ 1 := by nlinarith
  have h1u : v ^ 2 / 2 ≤ 1 - u := by nlinarith
  have h1v : u ^ 2 / 2 ≤ 1 - v := by nlinarith
  have hcore : u ^ 2 * v ^ 2 ≤ 1 - u ^ 3 - v ^ 3 := by
    have heq : 1 - u ^ 3 - v ^ 3 = u ^ 2 * (1 - u) + v ^ 2 * (1 - v) := by
      nlinarith [huv]
    rw [heq]
    nlinarith [sq_nonneg u, sq_nonneg v]
  have hm32 : m ^ (3 / 2 : ℝ) = m * Real.sqrt m := rpow_three_halves_eq_mul_sqrt hm_pos.le
  have ha32 : a ^ (3 / 2 : ℝ) = u ^ 3 * m ^ (3 / 2 : ℝ) := by
    have ha_eq : a = u ^ 2 * m := by rw [hu2]; field_simp
    rw [rpow_three_halves_eq_mul_sqrt ha, hm32]
    have hsqrt_a : Real.sqrt a = u * Real.sqrt m := by
      rw [ha_eq, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu_nn]
    rw [hsqrt_a, ha_eq]; ring
  have hb32 : b ^ (3 / 2 : ℝ) = v ^ 3 * m ^ (3 / 2 : ℝ) := by
    have hb_eq : b = v ^ 2 * m := by rw [hv2]; field_simp
    rw [rpow_three_halves_eq_mul_sqrt hb, hm32]
    have hsqrt_b : Real.sqrt b = v * Real.sqrt m := by
      rw [hb_eq, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv_nn]
    rw [hsqrt_b, hb_eq]; ring
  have hmul : u ^ 2 * v ^ 2 * m ^ (3 / 2 : ℝ) ≤ (1 - u ^ 3 - v ^ 3) * m ^ (3 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right hcore (Real.rpow_nonneg hm_pos.le _)
  have hlhs : u ^ 2 * v ^ 2 * m ^ (3 / 2 : ℝ) = a * b / Real.sqrt m := by
    rw [hu2, hv2, hm32]
    have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm_pos).ne'
    field_simp
    rw [Real.sq_sqrt hm_pos.le]
    ring
  have hrhs : (1 - u ^ 3 - v ^ 3) * m ^ (3 / 2 : ℝ) =
      m ^ (3 / 2 : ℝ) - a ^ (3 / 2 : ℝ) - b ^ (3 / 2 : ℝ) := by
    rw [ha32, hb32]; ring
  linarith

private lemma two_rpow_sub_cube_sum_ge_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb1 : b ≤ 1) (hab : 1 ≤ a + b) :
    1 ≤ (2 * a ^ (3 / 2 : ℝ) - a ^ 3) + (2 * b ^ (3 / 2 : ℝ) - b ^ 3) := by
  have hmono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 →
      2 * x ^ (3 / 2 : ℝ) - x ^ 3 ≤ 2 * y ^ (3 / 2 : ℝ) - y ^ 3 := by
    intro x y hx hxy hy1
    have hy : 0 ≤ y := hx.trans hxy
    let s := Real.sqrt x
    let t := Real.sqrt y
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg x
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg y
    have hst : s ≤ t := Real.sqrt_le_sqrt hxy
    have ht1 : t ≤ 1 := Real.sqrt_le_one.2 hy1
    have hx32 : x ^ (3 / 2 : ℝ) = s ^ 3 := by
      rw [rpow_three_halves_eq_mul_sqrt hx]
      change x * s = s ^ 3
      rw [← Real.sq_sqrt hx]; ring
    have hy32 : y ^ (3 / 2 : ℝ) = t ^ 3 := by
      rw [rpow_three_halves_eq_mul_sqrt hy]
      change y * t = t ^ 3
      rw [← Real.sq_sqrt hy]; ring
    have hx3 : x ^ 3 = s ^ 6 := by rw [← Real.sq_sqrt hx]; change (s ^ 2) ^ 3 = s ^ 6; ring
    have hy3 : y ^ 3 = t ^ 6 := by rw [← Real.sq_sqrt hy]; change (t ^ 2) ^ 3 = t ^ 6; ring
    rw [hx32, hy32, hx3, hy3]
    have hdiff : (2 * t ^ 3 - t ^ 6) - (2 * s ^ 3 - s ^ 6) =
        (t ^ 3 - s ^ 3) * (2 - t ^ 3 - s ^ 3) := by ring
    have hts3 : s ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hs_nn hst 3
    have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht_nn ht1
    have hs3 : s ^ 3 ≤ 1 := pow_le_one₀ hs_nn (hst.trans ht1)
    nlinarith
  have hb' : 1 - a ≤ b := by linarith
  have h1a0 : 0 ≤ 1 - a := by linarith
  have hstep := hmono h1a0 hb' hb1
  let u := Real.sqrt a
  let v := Real.sqrt (1 - a)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg a
  have hv_nn : 0 ≤ v := Real.sqrt_nonneg (1 - a)
  have hu2 : u ^ 2 = a := Real.sq_sqrt ha0
  have hv2 : v ^ 2 = 1 - a := Real.sq_sqrt h1a0
  have huv : u ^ 2 + v ^ 2 = 1 := by linarith
  have hu1 : u ≤ 1 := Real.sqrt_le_one.2 ha1
  have hv1 : v ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hsum_ge : 1 ≤ u + v := by nlinarith
  have hprod_pos : 0 < (1 + u) * (1 + v) := by positivity
  have halg : (1 + u) * (1 + v) * (2 * u ^ 3 - u ^ 6 + (2 * v ^ 3 - v ^ 6) - 1) =
      u ^ 2 * v ^ 2 * (u + v + 3 * u * v - 1) := by
    have h6 : u ^ 6 + v ^ 6 = 1 - 3 * u ^ 2 * v ^ 2 := by
      calc u ^ 6 + v ^ 6
          = (u ^ 2 + v ^ 2) ^ 3 - 3 * u ^ 2 * v ^ 2 * (u ^ 2 + v ^ 2) := by ring
        _ = 1 - 3 * u ^ 2 * v ^ 2 := by rw [huv]; ring
    have h1u : u ^ 2 * (1 - u) * (1 + u) = u ^ 2 * v ^ 2 := by
      have : 1 - u ^ 2 = v ^ 2 := by linarith [huv]
      calc u ^ 2 * (1 - u) * (1 + u) = u ^ 2 * (1 - u ^ 2) := by ring
        _ = u ^ 2 * v ^ 2 := by rw [this]
    have h1v : v ^ 2 * (1 - v) * (1 + v) = u ^ 2 * v ^ 2 := by
      have : 1 - v ^ 2 = u ^ 2 := by linarith [huv]
      calc v ^ 2 * (1 - v) * (1 + v) = v ^ 2 * (1 - v ^ 2) := by ring
        _ = u ^ 2 * v ^ 2 := by rw [this]; ring
    have h3 : 1 - u ^ 3 - v ^ 3 = u ^ 2 * (1 - u) + v ^ 2 * (1 - v) := by
      linear_combination -huv
    calc (1 + u) * (1 + v) * (2 * u ^ 3 - u ^ 6 + (2 * v ^ 3 - v ^ 6) - 1)
        = (1 + u) * (1 + v) * (3 * u ^ 2 * v ^ 2 - 2 * (1 - u ^ 3 - v ^ 3)) := by
            linear_combination -(1 + u) * (1 + v) * h6
      _ = 3 * u ^ 2 * v ^ 2 * (1 + u) * (1 + v) -
            2 * (1 + v) * (u ^ 2 * (1 - u) * (1 + u)) -
            2 * (1 + u) * (v ^ 2 * (1 - v) * (1 + v)) := by
            rw [h3]; ring
      _ = 3 * u ^ 2 * v ^ 2 * (1 + u) * (1 + v) -
            2 * (1 + v) * (u ^ 2 * v ^ 2) - 2 * (1 + u) * (u ^ 2 * v ^ 2) := by
            rw [h1u, h1v]
      _ = u ^ 2 * v ^ 2 * (u + v + 3 * u * v - 1) := by ring
  have hnonneg : 0 ≤ 2 * u ^ 3 - u ^ 6 + (2 * v ^ 3 - v ^ 6) - 1 := by
    by_contra! hlt
    have h1 : (1 + u) * (1 + v) * (2 * u ^ 3 - u ^ 6 + (2 * v ^ 3 - v ^ 6) - 1) < 0 :=
      mul_neg_of_pos_of_neg hprod_pos hlt
    have h2 : 0 ≤ u ^ 2 * v ^ 2 * (u + v + 3 * u * v - 1) := by
      have : 0 ≤ u + v + 3 * u * v - 1 := by nlinarith
      positivity
    linarith
  have ha32 : a ^ (3 / 2 : ℝ) = u ^ 3 := by
    rw [rpow_three_halves_eq_mul_sqrt ha0]
    change a * u = u ^ 3
    rw [← hu2]; ring
  have h1a32 : (1 - a) ^ (3 / 2 : ℝ) = v ^ 3 := by
    rw [rpow_three_halves_eq_mul_sqrt h1a0]
    change (1 - a) * v = v ^ 3
    rw [← hv2]; ring
  have ha3 : a ^ 3 = u ^ 6 := by rw [← hu2]; ring
  have h1a3 : (1 - a) ^ 3 = v ^ 6 := by rw [← hv2]; ring
  linarith

private lemma phi_sub_ge_two_mul_div_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 ≤ a + b) :
    2 * a * b / Real.sqrt (a + b) ≤ phi (a + b) - phi a - phi b := by
  have hstep : 2 * ((a + b) ^ (3 / 2 : ℝ) - a ^ (3 / 2 : ℝ) - b ^ (3 / 2 : ℝ)) ≤
      phi (a + b) - phi a - phi b := by
    have hphi_ab : phi (a + b) = 2 * (a + b) ^ (3 / 2 : ℝ) - 1 := by
      unfold phi
      split_ifs with h
      · have hab1 : a + b = 1 := le_antisymm h hm
        rw [hab1]; norm_num
      · rfl
    rw [hphi_ab]
    by_cases ha1 : a ≤ 1
    · by_cases hb1 : b ≤ 1
      · rw [phi_of_le_one ha1, phi_of_le_one hb1]
        linarith [two_rpow_sub_cube_sum_ge_one ha ha1 hb1 hm]
      · rw [phi_of_le_one ha1, phi_of_one_lt (lt_of_not_ge hb1)]
        have ha_le : a ^ 3 ≤ 2 * a ^ (3 / 2 : ℝ) := by
          simpa only [phi_of_le_one ha1] using phi_le_two_rpow ha
        linarith
    · by_cases hb1 : b ≤ 1
      · rw [phi_of_one_lt (lt_of_not_ge ha1), phi_of_le_one hb1]
        have hb_le : b ^ 3 ≤ 2 * b ^ (3 / 2 : ℝ) := by
          simpa only [phi_of_le_one hb1] using phi_le_two_rpow hb
        linarith
      · rw [phi_of_one_lt (lt_of_not_ge ha1), phi_of_one_lt (lt_of_not_ge hb1)]
        linarith
  have hbase := rpow_three_halves_sub_ge ha hb (by linarith)
  linarith [show 2 * (a * b / Real.sqrt (a + b)) = 2 * a * b / Real.sqrt (a + b) by ring]

end PotentialHelpers

/-! ### 3. Arithmetic Regularity Lemma -/

section ArithmeticRegularity

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private noncomputable def penVal (N ε δ x₀ : ℝ) (m : ℝ) : ℝ :=
  N ^ 3 * (6 * ε * δ ^ 3 * phi (m / (x₀ * N)))

private lemma penVal_nonneg {N ε δ x₀ m : ℝ} (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ)
    (hx₀ : 0 < x₀) (hm : 0 ≤ m) : 0 ≤ penVal N ε δ x₀ m := by
  unfold penVal
  have hphi := phi_nonneg (show 0 ≤ m / (x₀ * N) by positivity)
  positivity

private lemma doubling_exp_of_ratio_le (B : Finset G) {K ε ω : ℝ}
    (hK1 : 1 ≤ K) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hω0 : 0 < ω) (hω : ω ≤ 1 / 4)
    (hMle : disjointAddCommonEnergyRatio B ≤ 4 * K * (ω * ε)⁻¹ ^ 2) :
    (σ[B] : ℝ) ≤
      Real.exp (589824 * K ^ (1 / 3 : ℝ) * (ω * ε) ^ (-(2 / 3 : ℝ)) *
        (Real.log (K * ω⁻¹ * ε⁻¹)) ^ 2) := by
  let M : ℝ := disjointAddCommonEnergyRatio B
  let Mmax : ℝ := 4 * K * (ω * ε)⁻¹ ^ 2
  let Q : ℝ := K * ω⁻¹ * ε⁻¹
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hMnn : 0 ≤ M := disjointAddCommonEnergyRatio_nonneg B
  have hωinv : 4 ≤ ω⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hω0]; linarith
  have hεinv : 4 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]; linarith
  have hQ16 : 16 ≤ Q := by
    have h16 : 16 ≤ ω⁻¹ * ε⁻¹ := by nlinarith
    have hmul : 1 * (ω⁻¹ * ε⁻¹) ≤ K * (ω⁻¹ * ε⁻¹) :=
      mul_le_mul_of_nonneg_right hK1 (by linarith)
    calc (16 : ℝ) ≤ ω⁻¹ * ε⁻¹ := h16
      _ = 1 * (ω⁻¹ * ε⁻¹) := by ring
      _ ≤ K * (ω⁻¹ * ε⁻¹) := hmul
      _ = Q := by dsimp only [Q]; ring
  have hQ_pos : 0 < Q := by linarith
  have hlogQ_ge1 : 1 ≤ Real.log Q := by
    have hexp : Real.exp 1 ≤ Q := Real.exp_one_lt_three.le.trans (by linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hMmax_le_Q3 : Mmax ≤ Q ^ 3 := by
    have h1 : Mmax = 4 * (ω⁻¹ * ε⁻¹) * Q := by
      dsimp only [Mmax, Q]
      field_simp
    have h2 : ω⁻¹ * ε⁻¹ ≤ Q := by
      have hmul : 1 * (ω⁻¹ * ε⁻¹) ≤ K * (ω⁻¹ * ε⁻¹) :=
        mul_le_mul_of_nonneg_right hK1 (by positivity)
      calc ω⁻¹ * ε⁻¹ = 1 * (ω⁻¹ * ε⁻¹) := by ring
        _ ≤ K * (ω⁻¹ * ε⁻¹) := hmul
        _ = Q := by dsimp only [Q]; ring
    rw [h1]
    nlinarith [sq_nonneg Q]
  have hlogM_le : max 1 (Real.log M) ≤ 3 * Real.log Q := by
    refine max_le (by linarith) ?_
    by_cases hM0 : M = 0
    · rw [hM0, Real.log_zero]; linarith
    · have hMpos : 0 < M := lt_of_le_of_ne hMnn (Ne.symm hM0)
      calc Real.log M ≤ Real.log (Q ^ 3) := Real.log_le_log hMpos (hMle.trans hMmax_le_Q3)
        _ = 3 * Real.log Q := by rw [Real.log_pow]; norm_num
  have hM13_le : M ^ (1 / 3 : ℝ) ≤ 2 * K ^ (1 / 3 : ℝ) * (ω * ε) ^ (-(2 / 3 : ℝ)) := by
    have h4_le : (4 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (4 : ℝ) ^ (1 / 3 : ℝ) ≤ (8 : ℝ) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by norm_num
        _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hinv2 : ((ω * ε)⁻¹ ^ 2) ^ (1 / 3 : ℝ) = (ω * ε) ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast ((ω * ε)⁻¹) 2, Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    calc M ^ (1 / 3 : ℝ) ≤ Mmax ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hMnn hMle (by norm_num)
      _ = (4 * K) ^ (1 / 3 : ℝ) * ((ω * ε)⁻¹ ^ 2) ^ (1 / 3 : ℝ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (4 : ℝ) ^ (1 / 3 : ℝ) * K ^ (1 / 3 : ℝ) * (ω * ε) ^ (-(2 / 3 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hKpos.le, hinv2]
      _ ≤ 2 * K ^ (1 / 3 : ℝ) * (ω * ε) ^ (-(2 / 3 : ℝ)) := by gcongr
  have hexp_le : 2 ^ 15 * M ^ (1 / 3 : ℝ) * (max 1 (Real.log M)) ^ 2 ≤
      589824 * K ^ (1 / 3 : ℝ) * (ω * ε) ^ (-(2 / 3 : ℝ)) * (Real.log Q) ^ 2 := by
    have hlogsq : (max 1 (Real.log M)) ^ 2 ≤ 9 * (Real.log Q) ^ 2 := by
      calc (max 1 (Real.log M)) ^ 2 ≤ (3 * Real.log Q) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlogM_le 2
        _ = 9 * (Real.log Q) ^ 2 := by ring
    calc 2 ^ 15 * M ^ (1 / 3 : ℝ) * (max 1 (Real.log M)) ^ 2
        ≤ 2 ^ 15 * (2 * K ^ (1 / 3 : ℝ) * (ω * ε) ^ (-(2 / 3 : ℝ))) *
            (9 * (Real.log Q) ^ 2) := by gcongr
      _ = 589824 * K ^ (1 / 3 : ℝ) * (ω * ε) ^ (-(2 / 3 : ℝ)) * (Real.log Q) ^ 2 := by ring
  exact (addConst_le_exp_disjointAddCommonEnergyRatio B).trans (Real.exp_le_exp.2 hexp_le)

private lemma struct_of_split {A B : Finset G} {K ε ω δ x₀ : ℝ}
    (hApos : (0 : ℝ) < (#A : ℝ)) (hKpos : 0 < K) (hε0 : 0 < ε) (hω0 : 0 < ω) (hω : ω ≤ 1 / 4)
    (hE : (E[A] : ℝ) = (#A : ℝ) ^ 3 / K)
    (hδpos : 0 < δ) (hδsq : δ ^ 2 = ω / (2 * K))
    (hx₀_pos : 0 < x₀) (hx₀_32 : x₀ ^ (3 / 2 : ℝ) = 3 * δ) (hx₀_cube : x₀ ^ 3 = 9 * δ ^ 2)
    (hBA : B ⊆ A) (hBne : B.Nonempty)
    (hsplit : ∀ S T : Finset G, Disjoint S T → S ∪ T = B → S.Nonempty → T.Nonempty →
      penVal (#A : ℝ) ε δ x₀ (#B : ℝ) - penVal (#A : ℝ) ε δ x₀ (#S : ℝ) -
        penVal (#A : ℝ) ε δ x₀ (#T : ℝ) ≤ (E[B] : ℝ) - (E[S] : ℝ) - (E[T] : ℝ)) :
    disjointAddCommonEnergyRatio B ≤ 4 * K * (ω * ε)⁻¹ ^ 2 := by
  let N : ℝ := (#A : ℝ)
  rw [disjointAddCommonEnergyRatio_le_iff]
  intro S T hST hSTB
  by_cases hSne : S.Nonempty
  · by_cases hTne : T.Nonempty
    · have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.2 hBne.card_pos
      have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.2 hSne.card_pos
      have hTpos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.2 hTne.card_pos
      have hEST_pos : (0 : ℝ) < (E[S, T] : ℝ) := by exact_mod_cast addEnergy_pos hSne hTne
      have hcard_sum : (#S : ℝ) + (#T : ℝ) = (#B : ℝ) := by
        exact_mod_cast (card_union_of_disjoint hST).symm.trans (congr_arg card hSTB)
      have hsp := hsplit S T hST hSTB hSne hTne
      have hsq := addEnergy_union_sub_sq_le hST
      rw [hSTB] at hsq
      let a : ℝ := (#S : ℝ) / (x₀ * N)
      let b : ℝ := (#T : ℝ) / (x₀ * N)
      have ha_pos : 0 < a := by positivity
      have hb_pos : 0 < b := by positivity
      have hab_eq : a + b = (#B : ℝ) / (x₀ * N) := by
        dsimp only [a, b]; rw [← add_div, hcard_sum]
      have hpen_diff : penVal N ε δ x₀ (#B : ℝ) - penVal N ε δ x₀ (#S : ℝ) -
          penVal N ε δ x₀ (#T : ℝ) =
          N ^ 3 * (6 * ε * δ ^ 3 * (phi (a + b) - phi a - phi b)) := by
        unfold penVal
        rw [← hab_eq]
        ring
      rw [div_le_iff₀ (mul_pos hBpos hEST_pos)]
      by_cases hm1 : a + b ≤ 1
      · have ha1 : a ≤ 1 := by linarith
        have hb1 : b ≤ 1 := by linarith
        have hphi_eq : phi (a + b) - phi a - phi b = 3 * a * b * (a + b) := by
          rw [phi_of_le_one hm1, phi_of_le_one ha1, phi_of_le_one hb1]
          ring
        have hpen_val : penVal N ε δ x₀ (#B : ℝ) - penVal N ε δ x₀ (#S : ℝ) -
            penVal N ε δ x₀ (#T : ℝ) = 2 * ε * δ * (#S : ℝ) * (#T : ℝ) * (#B : ℝ) := by
          rw [hpen_diff, hphi_eq, hab_eq]
          dsimp only [a, b]
          have hNne : N ≠ 0 := hApos.ne'
          have hxn : (x₀ * N) ^ 3 = 9 * δ ^ 2 * N ^ 3 := by rw [mul_pow, hx₀_cube]
          calc N ^ 3 * (6 * ε * δ ^ 3 * (3 * ((#S : ℝ) / (x₀ * N)) *
                ((#T : ℝ) / (x₀ * N)) * ((#B : ℝ) / (x₀ * N))))
              = N ^ 3 * (18 * ε * δ ^ 3 * (#S : ℝ) * (#T : ℝ) * (#B : ℝ)) / (x₀ * N) ^ 3 := by
                  ring
            _ = N ^ 3 * (18 * ε * δ ^ 3 * (#S : ℝ) * (#T : ℝ) * (#B : ℝ)) /
                  (9 * δ ^ 2 * N ^ 3) := by rw [hxn]
            _ = 2 * ε * δ * (#S : ℝ) * (#T : ℝ) * (#B : ℝ) := by field_simp; ring
        have hpen_nn : 0 ≤ penVal N ε δ x₀ (#B : ℝ) - penVal N ε δ x₀ (#S : ℝ) -
            penVal N ε δ x₀ (#T : ℝ) := by rw [hpen_val]; positivity
        have hE_B_le : (E[B] : ℝ) ≤ (#B : ℝ) ^ 3 := by
          exact_mod_cast addEnergy_self_le_card_cube B
        have hsq1 : (2 * ε * δ * (#S : ℝ) * (#T : ℝ) * (#B : ℝ)) ^ 2 ≤
            16 * (#B : ℝ) ^ 3 * (E[S, T] : ℝ) := by
          calc (2 * ε * δ * (#S : ℝ) * (#T : ℝ) * (#B : ℝ)) ^ 2
              = (penVal N ε δ x₀ (#B : ℝ) - penVal N ε δ x₀ (#S : ℝ) -
                  penVal N ε δ x₀ (#T : ℝ)) ^ 2 := by rw [hpen_val]
            _ ≤ ((E[B] : ℝ) - (E[S] : ℝ) - (E[T] : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hpen_nn hsp 2
            _ ≤ 16 * (E[B] : ℝ) * (E[S, T] : ℝ) := hsq
            _ ≤ 16 * (#B : ℝ) ^ 3 * (E[S, T] : ℝ) := by gcongr
        have hB2pos : 0 < (#B : ℝ) ^ 2 := by positivity
        have h1 : 4 * ε ^ 2 * δ ^ 2 * (#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 ≤
            16 * (#B : ℝ) * (E[S, T] : ℝ) := by
          refine le_of_mul_le_mul_right ?_ hB2pos
          linarith
        have h2 : (ω * ε ^ 2 / (2 * K)) * ((#S : ℝ) ^ 2 * (#T : ℝ) ^ 2) ≤
            4 * (#B : ℝ) * (E[S, T] : ℝ) := by
          have h4 : 4 * ε ^ 2 * δ ^ 2 * (#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 =
              4 * ((ω * ε ^ 2 / (2 * K)) * ((#S : ℝ) ^ 2 * (#T : ℝ) ^ 2)) := by
            rw [hδsq]; ring
          linarith
        have hfactor : (2 * ω) * (4 * K * (ω * ε)⁻¹ ^ 2) = 8 * K / (ω * ε ^ 2) := by
          field_simp; ring
        have h8 : (#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 ≤
            (8 * K / (ω * ε ^ 2)) * ((#B : ℝ) * (E[S, T] : ℝ)) := by
          have hcoef : 0 < ω * ε ^ 2 / (2 * K) := by positivity
          refine le_of_mul_le_mul_left ?_ hcoef
          have hid : (ω * ε ^ 2 / (2 * K)) * ((8 * K / (ω * ε ^ 2)) *
              ((#B : ℝ) * (E[S, T] : ℝ))) = 4 * (#B : ℝ) * (E[S, T] : ℝ) := by
            field_simp; ring
          rw [hid]
          exact h2
        calc (#S : ℝ) ^ 2 * (#T : ℝ) ^ 2
            ≤ (8 * K / (ω * ε ^ 2)) * ((#B : ℝ) * (E[S, T] : ℝ)) := h8
          _ = (2 * ω) * (4 * K * (ω * ε)⁻¹ ^ 2) * ((#B : ℝ) * (E[S, T] : ℝ)) := by
              rw [hfactor]
          _ ≤ 1 * (4 * K * (ω * ε)⁻¹ ^ 2) * ((#B : ℝ) * (E[S, T] : ℝ)) := by
              gcongr; linarith
          _ = 4 * K * (ω * ε)⁻¹ ^ 2 * ((#B : ℝ) * (E[S, T] : ℝ)) := by ring
      · push Not at hm1
        have hphi_lb := phi_sub_ge_two_mul_div_sqrt ha_pos.le hb_pos.le hm1.le
        have hlb_eq : N ^ 3 * (6 * ε * δ ^ 3 * (2 * a * b / Real.sqrt (a + b))) =
            (2 * ω * ε / K) * N ^ (3 / 2 : ℝ) * (#S : ℝ) * (#T : ℝ) / Real.sqrt (#B : ℝ) := by
          rw [hab_eq]
          dsimp only [a, b]
          have hsqrt_div : Real.sqrt ((#B : ℝ) / (x₀ * N)) =
              Real.sqrt (#B : ℝ) / (Real.sqrt x₀ * Real.sqrt N) := by
            rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul hx₀_pos.le]
          have hratio : 6 * δ ^ 3 * Real.sqrt x₀ / x₀ ^ 2 = ω / K := by
            have hx32' : x₀ * Real.sqrt x₀ = 3 * δ := by
              rw [← rpow_three_halves_eq_mul_sqrt hx₀_pos.le, hx₀_32]
            calc 6 * δ ^ 3 * Real.sqrt x₀ / x₀ ^ 2
                = 2 * δ ^ 2 * (3 * δ) * Real.sqrt x₀ / x₀ ^ 2 := by ring
              _ = 2 * (ω / (2 * K)) * (x₀ * Real.sqrt x₀) * Real.sqrt x₀ / x₀ ^ 2 := by
                  rw [hδsq, ← hx32']
              _ = (ω / K) * (x₀ * (Real.sqrt x₀ * Real.sqrt x₀)) / x₀ ^ 2 := by ring
              _ = (ω / K) * x₀ ^ 2 / x₀ ^ 2 := by rw [Real.mul_self_sqrt hx₀_pos.le]; ring
              _ = ω / K := by field_simp
          have hNpos : 0 < N := hApos
          have hN32 : N ^ 3 * Real.sqrt N / N ^ 2 = N ^ (3 / 2 : ℝ) := by
            rw [rpow_three_halves_eq_mul_sqrt hNpos.le]
            have hNne : N ≠ 0 := hNpos.ne'
            field_simp
          rw [hsqrt_div, div_div_eq_mul_div]
          calc N ^ 3 * (6 * ε * δ ^ 3 * (2 * ((#S : ℝ) / (x₀ * N)) * ((#T : ℝ) / (x₀ * N)) *
                (Real.sqrt x₀ * Real.sqrt N) / Real.sqrt (#B : ℝ)))
              = 2 * ε * (6 * δ ^ 3 * Real.sqrt x₀ / x₀ ^ 2) * (N ^ 3 * Real.sqrt N / N ^ 2) *
                  (#S : ℝ) * (#T : ℝ) / Real.sqrt (#B : ℝ) := by ring
            _ = 2 * ε * (ω / K) * N ^ (3 / 2 : ℝ) * (#S : ℝ) * (#T : ℝ) /
                  Real.sqrt (#B : ℝ) := by
                rw [hratio, hN32]
            _ = (2 * ω * ε / K) * N ^ (3 / 2 : ℝ) * (#S : ℝ) * (#T : ℝ) /
                  Real.sqrt (#B : ℝ) := by
                ring
        have hpen_lb : (2 * ω * ε / K) * N ^ (3 / 2 : ℝ) * (#S : ℝ) * (#T : ℝ) /
            Real.sqrt (#B : ℝ) ≤
            penVal N ε δ x₀ (#B : ℝ) - penVal N ε δ x₀ (#S : ℝ) -
              penVal N ε δ x₀ (#T : ℝ) := by
          rw [← hlb_eq, hpen_diff]
          gcongr
        have hE_B_le : (E[B] : ℝ) ≤ (E[A] : ℝ) := by
          exact_mod_cast addEnergy_mono hBA hBA
        have hsq2 : ((2 * ω * ε / K) * N ^ (3 / 2 : ℝ) * (#S : ℝ) * (#T : ℝ) /
            Real.sqrt (#B : ℝ)) ^ 2 ≤ 16 * (N ^ 3 / K) * (E[S, T] : ℝ) := by
          calc ((2 * ω * ε / K) * N ^ (3 / 2 : ℝ) * (#S : ℝ) * (#T : ℝ) /
                  Real.sqrt (#B : ℝ)) ^ 2
              ≤ (penVal N ε δ x₀ (#B : ℝ) - penVal N ε δ x₀ (#S : ℝ) -
                  penVal N ε δ x₀ (#T : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hpen_lb 2
            _ ≤ ((E[B] : ℝ) - (E[S] : ℝ) - (E[T] : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (le_trans (by positivity) hpen_lb) hsp 2
            _ ≤ 16 * (E[B] : ℝ) * (E[S, T] : ℝ) := hsq
            _ ≤ 16 * (E[A] : ℝ) * (E[S, T] : ℝ) := by gcongr
            _ = 16 * (N ^ 3 / K) * (E[S, T] : ℝ) := by rw [hE]
        have hlhs_sq : ((2 * ω * ε / K) * N ^ (3 / 2 : ℝ) * (#S : ℝ) * (#T : ℝ) /
            Real.sqrt (#B : ℝ)) ^ 2 =
            (4 * ω ^ 2 * ε ^ 2 / K ^ 2) * N ^ 3 * ((#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 / (#B : ℝ)) := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, rpow_three_halves_sq hApos.le,
            Real.sq_sqrt hBpos.le]
          ring
        rw [hlhs_sq] at hsq2
        have hN3pos : 0 < N ^ 3 := pow_pos hApos 3
        have hstep1 : (4 * ω ^ 2 * ε ^ 2 / K ^ 2) * ((#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 / (#B : ℝ)) ≤
            (16 / K) * (E[S, T] : ℝ) := by
          refine le_of_mul_le_mul_right ?_ hN3pos
          linarith [show (16 * (N ^ 3 / K) * (E[S, T] : ℝ)) =
            (16 / K) * (E[S, T] : ℝ) * N ^ 3 by ring,
            show (4 * ω ^ 2 * ε ^ 2 / K ^ 2) * N ^ 3 * ((#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 / (#B : ℝ)) =
            (4 * ω ^ 2 * ε ^ 2 / K ^ 2) * ((#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 / (#B : ℝ)) * N ^ 3 by ring]
        have hcoef : 0 < 4 * ω ^ 2 * ε ^ 2 / K ^ 2 := by positivity
        have hstep2 : (#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 / (#B : ℝ) ≤
            4 * K * (ω * ε)⁻¹ ^ 2 * (E[S, T] : ℝ) := by
          refine le_of_mul_le_mul_left ?_ hcoef
          have hid : (4 * ω ^ 2 * ε ^ 2 / K ^ 2) * (4 * K * (ω * ε)⁻¹ ^ 2) = 16 / K := by
            field_simp; ring
          rw [← mul_assoc, hid]
          exact hstep1
        rw [div_le_iff₀ hBpos] at hstep2
        linarith
    · rw [not_nonempty_iff_eq_empty.1 hTne, card_empty, Nat.cast_zero, zero_pow two_ne_zero,
        mul_zero, zero_div]
      positivity
  · rw [not_nonempty_iff_eq_empty.1 hSne, card_empty, Nat.cast_zero, zero_pow two_ne_zero,
      zero_mul, zero_div]
    positivity

private lemma comm_of_merge {B₁ B₂ : Finset G} {N ε δ x₀ : ℝ}
    (hN : 0 < N) (hε0 : 0 < ε) (hδpos : 0 < δ) (hx₀_pos : 0 < x₀) (hx₀_cube : x₀ ^ 3 = 9 * δ ^ 2)
    (hdisj : Disjoint B₁ B₂)
    (hmerge : (E[B₁ ∪ B₂] : ℝ) - (E[B₁] : ℝ) - (E[B₂] : ℝ) ≤
      penVal N ε δ x₀ (#(B₁ ∪ B₂) : ℝ) - penVal N ε δ x₀ (#B₁ : ℝ) - penVal N ε δ x₀ (#B₂ : ℝ))
    (hs₁ : δ * N ≤ (#B₁ : ℝ)) (hs₂ : δ * N ≤ (#B₂ : ℝ)) :
    (E[B₁, B₂] : ℝ) ≤ ε * ((#B₁ : ℝ) ^ 2 * (#B₂ : ℝ) ^ 2 / N) := by
  have h4 : 4 * (E[B₁, B₂] : ℝ) ≤ (E[B₁ ∪ B₂] : ℝ) - (E[B₁] : ℝ) - (E[B₂] : ℝ) := by
    have hnat := four_mul_addEnergy_le_addEnergy_union_sub hdisj
    have hcast : (E[B₁] : ℝ) + (E[B₂] : ℝ) + 4 * (E[B₁, B₂] : ℝ) ≤ (E[B₁ ∪ B₂] : ℝ) := by
      exact_mod_cast hnat
    linarith
  let a : ℝ := (#B₁ : ℝ) / (x₀ * N)
  let b : ℝ := (#B₂ : ℝ) / (x₀ * N)
  have hcard_u : (#(B₁ ∪ B₂) : ℝ) = (#B₁ : ℝ) + (#B₂ : ℝ) := by
    exact_mod_cast card_union_of_disjoint hdisj
  have hpen_ub : penVal N ε δ x₀ (#(B₁ ∪ B₂) : ℝ) - penVal N ε δ x₀ (#B₁ : ℝ) -
      penVal N ε δ x₀ (#B₂ : ℝ) ≤
      2 * ε * δ * (#B₁ : ℝ) * (#B₂ : ℝ) * ((#B₁ : ℝ) + (#B₂ : ℝ)) := by
    have hab : (#(B₁ ∪ B₂) : ℝ) / (x₀ * N) = a + b := by
      dsimp only [a, b]; rw [hcard_u, add_div]
    have hdiff : penVal N ε δ x₀ (#(B₁ ∪ B₂) : ℝ) - penVal N ε δ x₀ (#B₁ : ℝ) -
        penVal N ε δ x₀ (#B₂ : ℝ) =
        N ^ 3 * (6 * ε * δ ^ 3 * (phi (a + b) - phi a - phi b)) := by
      unfold penVal; rw [hab]; ring
    rw [hdiff]
    have hphi_ub := phi_sub_le_three_mul (show 0 ≤ a by positivity) (show 0 ≤ b by positivity)
    have hxn : (x₀ * N) ^ 3 = 9 * δ ^ 2 * N ^ 3 := by rw [mul_pow, hx₀_cube]
    calc N ^ 3 * (6 * ε * δ ^ 3 * (phi (a + b) - phi a - phi b))
        ≤ N ^ 3 * (6 * ε * δ ^ 3 * (3 * a * b * (a + b))) := by gcongr
      _ = N ^ 3 * (18 * ε * δ ^ 3 * (#B₁ : ℝ) * (#B₂ : ℝ) * ((#B₁ : ℝ) + (#B₂ : ℝ))) /
            (x₀ * N) ^ 3 := by dsimp only [a, b]; ring
      _ = N ^ 3 * (18 * ε * δ ^ 3 * (#B₁ : ℝ) * (#B₂ : ℝ) * ((#B₁ : ℝ) + (#B₂ : ℝ))) /
            (9 * δ ^ 2 * N ^ 3) := by rw [hxn]
      _ = 2 * ε * δ * (#B₁ : ℝ) * (#B₂ : ℝ) * ((#B₁ : ℝ) + (#B₂ : ℝ)) := by field_simp; ring
  have hprod_le : δ * N * ((#B₁ : ℝ) + (#B₂ : ℝ)) ≤ 2 * (#B₁ : ℝ) * (#B₂ : ℝ) := by
    have h1 : (0 : ℝ) ≤ (#B₁ : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (#B₂ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hfinal : 2 * ε * δ * (#B₁ : ℝ) * (#B₂ : ℝ) * ((#B₁ : ℝ) + (#B₂ : ℝ)) ≤
      4 * ε * ((#B₁ : ℝ) ^ 2 * (#B₂ : ℝ) ^ 2 / N) := by
    have hmul : 2 * ε * (#B₁ : ℝ) * (#B₂ : ℝ) * (δ * N * ((#B₁ : ℝ) + (#B₂ : ℝ))) ≤
        2 * ε * (#B₁ : ℝ) * (#B₂ : ℝ) * (2 * (#B₁ : ℝ) * (#B₂ : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    rw [mul_div_assoc', le_div_iff₀ hN]
    linarith
  linarith

private lemma arithmetic_regularity_nonempty (A : Finset G) (hAne : A.Nonempty) {K ε ω : ℝ}
    (hE : (E[A] : ℝ) = (#A : ℝ) ^ 3 / K)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hω0 : 0 < ω) (hω : ω ≤ 1 / 4) :
    ∃ (k : ℕ) (parts : Fin k → Finset G) (Ω : Finset G),
      (Set.univ : Set (Fin k)).PairwiseDisjoint parts ∧
      (∀ j : Fin k, Disjoint (parts j) Ω) ∧
      Finset.univ.biUnion parts ∪ Ω = A ∧
      (∀ j : Fin k, Real.sqrt (ω / (2 * K)) * (#A : ℝ) ≤ (#(parts j) : ℝ)) ∧
      (∀ j : Fin k, disjointAddCommonEnergyRatio (parts j) ≤ 4 * K * (ω * ε)⁻¹ ^ 2) ∧
      (∀ j : Fin k, (σ[parts j] : ℝ) ≤
        Real.exp (589824 * K ^ (1 / 3 : ℝ) * (ω * ε) ^ (-(2 / 3 : ℝ)) *
          (Real.log (K * ω⁻¹ * ε⁻¹)) ^ 2)) ∧
      (∀ i j : Fin k, i ≠ j →
        (E[parts i, parts j] : ℝ) ≤
          ε * ((#(parts i) : ℝ) ^ 2 * (#(parts j) : ℝ) ^ 2 / (#A : ℝ))) ∧
      (E[Ω, A] : ℝ) ≤ ω * (E[A] : ℝ) := by
  classical
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.2 hAne.card_pos
  have hEpos : (0 : ℝ) < (E[A] : ℝ) := by exact_mod_cast addEnergy_self_pos hAne
  have hKpos : 0 < K := by
    by_contra! hKle
    have hle : (#A : ℝ) ^ 3 / K ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) hKle
    linarith
  have hK1 : 1 ≤ K := by
    have hE_le : (E[A] : ℝ) ≤ (#A : ℝ) ^ 3 := by exact_mod_cast addEnergy_self_le_card_cube A
    rw [hE, div_le_iff₀ hKpos] at hE_le
    nlinarith [pow_pos hApos 3]
  let N : ℝ := (#A : ℝ)
  let δ : ℝ := Real.sqrt (ω / (2 * K))
  have hδpos : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδsq : δ ^ 2 = ω / (2 * K) := Real.sq_sqrt (by positivity)
  let x₀ : ℝ := (3 * δ) ^ (2 / 3 : ℝ)
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos (by positivity) _
  have hx₀_32 : x₀ ^ (3 / 2 : ℝ) = 3 * δ := by
    dsimp only [x₀]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hx₀_cube : x₀ ^ 3 = 9 * δ ^ 2 := by
    rw [← rpow_three_halves_sq hx₀_pos.le, hx₀_32]
    ring
  let pen : Finset G → ℝ := fun B ↦ penVal N ε δ x₀ (#B : ℝ)
  have hpen_nonneg : ∀ B : Finset G, 0 ≤ pen B := fun B ↦
    penVal_nonneg hApos hε0 hδpos hx₀_pos (Nat.cast_nonneg _)
  have hpen_A_le : pen A ≤ (ω / 2) * (E[A] : ℝ) := by
    dsimp only [pen]; unfold penVal
    have hdiv : (#A : ℝ) / (x₀ * N) = x₀⁻¹ := by
      dsimp only [N]; field_simp
    rw [hdiv]
    have hphi := phi_le_two_rpow (inv_nonneg.2 hx₀_pos.le)
    have hinv : (x₀⁻¹) ^ (3 / 2 : ℝ) = (3 * δ)⁻¹ := by
      rw [Real.inv_rpow hx₀_pos.le, hx₀_32]
    rw [hinv] at hphi
    calc N ^ 3 * (6 * ε * δ ^ 3 * phi x₀⁻¹)
        ≤ N ^ 3 * (6 * ε * δ ^ 3 * (2 * (3 * δ)⁻¹)) := by gcongr
      _ = N ^ 3 * (4 * ε * δ ^ 2) := by field_simp; ring
      _ = N ^ 3 * (4 * ε * (ω / (2 * K))) := by rw [hδsq]
      _ = (2 * ε) * (ω * (N ^ 3 / K)) := by ring
      _ ≤ (1 / 2) * (ω * (N ^ 3 / K)) := by gcongr; linarith
      _ = (ω / 2) * (E[A] : ℝ) := by rw [hE]; ring
  let Partitions : Finset (Finset (Finset G)) :=
    A.powerset.powerset.filter fun P ↦
      (∀ B ∈ P, B.Nonempty) ∧ (P : Set (Finset G)).PairwiseDisjoint id ∧ P.biUnion id = A
  have htriv_mem : ({A} : Finset (Finset G)) ∈ Partitions := by
    simp only [Partitions, mem_filter, mem_powerset]
    refine ⟨fun B hB ↦ mem_powerset.2 (by rw [mem_singleton.1 hB]),
      fun B hB ↦ by rw [mem_singleton.1 hB]; exact hAne,
      by simp [Set.pairwiseDisjoint_singleton], by simp⟩
  let score : Finset (Finset G) → ℝ := fun P ↦ ∑ B ∈ P, ((E[B] : ℝ) - pen B)
  obtain ⟨P, hPmem, hPmax⟩ := exists_max_image Partitions score ⟨{A}, htriv_mem⟩
  simp only [Partitions, mem_filter, mem_powerset] at hPmem
  obtain ⟨hPpow, hPne, hPdisj, hPcov⟩ := hPmem
  have hP_sub : ∀ B ∈ P, B ⊆ A := fun B hB ↦ mem_powerset.1 (hPpow hB)
  have hsplit : ∀ B ∈ P, ∀ S T : Finset G, Disjoint S T → S ∪ T = B →
      S.Nonempty → T.Nonempty →
      pen B - pen S - pen T ≤ (E[B] : ℝ) - (E[S] : ℝ) - (E[T] : ℝ) := by
    intro B hBP S T hST hSTB hSne hTne
    let P' : Finset (Finset G) := insert S (insert T (P.erase B))
    have hST_ne : S ≠ T := fun h ↦ by
      obtain ⟨x, hx⟩ := hSne
      exact disjoint_left.1 hST hx (h ▸ hx)
    have hS_not : S ∉ P.erase B := fun hmem ↦ by
      obtain ⟨hSB, hSP⟩ := mem_erase.1 hmem
      obtain ⟨x, hxS⟩ := hSne
      exact disjoint_left.1 (hPdisj hSP hBP hSB) hxS (hSTB ▸ mem_union_left T hxS)
    have hT_not : T ∉ P.erase B := fun hmem ↦ by
      obtain ⟨hTB, hTP⟩ := mem_erase.1 hmem
      obtain ⟨x, hxT⟩ := hTne
      exact disjoint_left.1 (hPdisj hTP hBP hTB) hxT (hSTB ▸ mem_union_right S hxT)
    have hP'_mem : P' ∈ Partitions := by
      simp only [Partitions, mem_filter, mem_powerset]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro C hC
        simp only [P', mem_insert, mem_erase] at hC
        rcases hC with rfl | rfl | ⟨_, hCP⟩
        · exact mem_powerset.2 ((hSTB ▸ subset_union_left).trans (hP_sub B hBP))
        · exact mem_powerset.2 ((hSTB ▸ subset_union_right).trans (hP_sub B hBP))
        · exact hPpow hCP
      · intro C hC
        simp only [P', mem_insert, mem_erase] at hC
        rcases hC with rfl | rfl | ⟨_, hCP⟩
        · exact hSne
        · exact hTne
        · exact hPne C hCP
      · intro C₁ hC₁ C₂ hC₂ hne
        simp only [P', mem_coe, mem_insert, mem_erase] at hC₁ hC₂
        rcases hC₁ with rfl | rfl | ⟨hC₁B, hC₁P⟩ <;> rcases hC₂ with rfl | rfl | ⟨hC₂B, hC₂P⟩
        · exact (hne rfl).elim
        · exact hST
        · exact (hPdisj hBP hC₂P hC₂B.symm).mono_left (hSTB ▸ subset_union_left)
        · exact hST.symm
        · exact (hne rfl).elim
        · exact (hPdisj hBP hC₂P hC₂B.symm).mono_left (hSTB ▸ subset_union_right)
        · exact (hPdisj hC₁P hBP hC₁B).mono_right (hSTB ▸ subset_union_left)
        · exact (hPdisj hC₁P hBP hC₁B).mono_right (hSTB ▸ subset_union_right)
        · exact hPdisj hC₁P hC₂P hne
      · have hbi : P'.biUnion id = S ∪ (T ∪ (P.erase B).biUnion id) := by
          simp [P', biUnion_insert]
        rw [hbi, ← union_assoc, hSTB]
        have hins : B ∪ (P.erase B).biUnion id = (insert B (P.erase B)).biUnion id := by
          ext x
          simp only [mem_union, mem_biUnion, mem_insert, id_eq]
          constructor
          · rintro (hxB | ⟨C, hC, hxC⟩)
            · exact ⟨B, Or.inl rfl, hxB⟩
            · exact ⟨C, Or.inr hC, hxC⟩
          · rintro ⟨C, rfl | hC, hxC⟩
            · exact Or.inl hxC
            · exact Or.inr ⟨C, hC, hxC⟩
        rw [hins, insert_erase hBP, hPcov]
    have hsc := hPmax P' hP'_mem
    have hsc_P' : score P' =
        ((E[S] : ℝ) - pen S) + ((E[T] : ℝ) - pen T) +
          ∑ C ∈ P.erase B, ((E[C] : ℝ) - pen C) := by
      dsimp only [score, P']
      rw [sum_insert (by simp [hST_ne, hS_not]), sum_insert hT_not, add_assoc]
    have hsc_P : score P = ((E[B] : ℝ) - pen B) + ∑ C ∈ P.erase B, ((E[C] : ℝ) - pen C) := by
      dsimp only [score]
      rw [← add_sum_erase _ _ hBP]
    linarith
  have hmerge : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ →
      (E[B₁ ∪ B₂] : ℝ) - (E[B₁] : ℝ) - (E[B₂] : ℝ) ≤ pen (B₁ ∪ B₂) - pen B₁ - pen B₂ := by
    intro B₁ hB₁P B₂ hB₂P hne
    let R := (P.erase B₁).erase B₂
    let P' : Finset (Finset G) := insert (B₁ ∪ B₂) R
    have hB₂_er : B₂ ∈ P.erase B₁ := mem_erase.2 ⟨hne.symm, hB₂P⟩
    have hU_not : B₁ ∪ B₂ ∉ R := fun hmem ↦ by
      have hUP : B₁ ∪ B₂ ∈ P := mem_of_mem_erase (mem_of_mem_erase hmem)
      have hne1 : B₁ ∪ B₂ ≠ B₁ := fun h ↦ by
        obtain ⟨x, hx⟩ := hPne B₂ hB₂P
        exact disjoint_left.1 (hPdisj hB₁P hB₂P hne) (h ▸ mem_union_right B₁ hx) hx
      obtain ⟨x, hx⟩ := hPne B₁ hB₁P
      exact disjoint_left.1 (hPdisj hUP hB₁P hne1) (mem_union_left B₂ hx) hx
    have hP'_mem : P' ∈ Partitions := by
      simp only [Partitions, mem_filter, mem_powerset]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro C hC
        simp only [P', R, mem_insert, mem_erase] at hC
        rcases hC with rfl | ⟨_, _, hCP⟩
        · exact mem_powerset.2 (union_subset (hP_sub B₁ hB₁P) (hP_sub B₂ hB₂P))
        · exact hPpow hCP
      · intro C hC
        simp only [P', R, mem_insert, mem_erase] at hC
        rcases hC with rfl | ⟨_, _, hCP⟩
        · exact (hPne B₁ hB₁P).mono subset_union_left
        · exact hPne C hCP
      · intro C₁ hC₁ C₂ hC₂ hCne
        simp only [P', R, mem_coe, mem_insert, mem_erase] at hC₁ hC₂
        rcases hC₁ with rfl | ⟨h12, h11, h1P⟩ <;> rcases hC₂ with rfl | ⟨h22, h21, h2P⟩
        · exact (hCne rfl).elim
        · exact disjoint_union_left.2 ⟨hPdisj hB₁P h2P h21.symm, hPdisj hB₂P h2P h22.symm⟩
        · exact disjoint_union_right.2 ⟨hPdisj h1P hB₁P h11, hPdisj h1P hB₂P h12⟩
        · exact hPdisj h1P h2P hCne
      · have hP_eq : insert B₁ (insert B₂ R) = P := by
          dsimp only [R]
          rw [insert_erase hB₂_er, insert_erase hB₁P]
        rw [← hPcov, ← hP_eq]
        simp [P', biUnion_insert, union_assoc]
    have hsc := hPmax P' hP'_mem
    have hsc_P' : score P' = ((E[B₁ ∪ B₂] : ℝ) - pen (B₁ ∪ B₂)) +
        ∑ C ∈ R, ((E[C] : ℝ) - pen C) := by
      dsimp only [score, P']
      rw [sum_insert hU_not]
    have hsc_P : score P = ((E[B₁] : ℝ) - pen B₁) + ((E[B₂] : ℝ) - pen B₂) +
        ∑ C ∈ R, ((E[C] : ℝ) - pen C) := by
      dsimp only [score, R]
      rw [← add_sum_erase _ _ hB₁P, ← add_sum_erase _ _ hB₂_er, add_assoc]
    linarith
  have hstruct : ∀ B ∈ P, disjointAddCommonEnergyRatio B ≤ 4 * K * (ω * ε)⁻¹ ^ 2 := fun B hBP ↦
    struct_of_split hApos hKpos hε0 hω0 hω hE hδpos hδsq hx₀_pos hx₀_32 hx₀_cube
      (hP_sub B hBP) (hPne B hBP) (hsplit B hBP)
  let L : Finset (Finset G) := P.filter fun B ↦ δ * N ≤ (#B : ℝ)
  let I : Finset (Finset G) := P \ L
  let Ω : Finset G := I.biUnion id
  let k : ℕ := #L
  let e : L ≃ Fin k := L.equivFin
  let parts : Fin k → Finset G := fun j ↦ (e.symm j).1
  have hparts_mem_L : ∀ j : Fin k, parts j ∈ L := fun j ↦ (e.symm j).2
  have hparts_mem_P : ∀ j : Fin k, parts j ∈ P := fun j ↦ (mem_filter.1 (hparts_mem_L j)).1
  have hparts_inj : Function.Injective parts := fun i j h ↦
    e.symm.injective (Subtype.ext h)
  have hparts_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint parts := fun i _ j _ hij ↦
    hPdisj (hparts_mem_P i) (hparts_mem_P j) fun heq ↦ hij (hparts_inj heq)
  have hparts_disj_Ω : ∀ j : Fin k, Disjoint (parts j) Ω := by
    intro j
    rw [disjoint_biUnion_right]
    intro C hCI
    have hCP : C ∈ P := (mem_sdiff.1 hCI).1
    have hCnotL : C ∉ L := (mem_sdiff.1 hCI).2
    exact hPdisj (hparts_mem_P j) hCP fun h ↦ hCnotL (h ▸ hparts_mem_L j)
  have hparts_cov : Finset.univ.biUnion parts ∪ Ω = A := by
    have hL_bi : Finset.univ.biUnion parts = L.biUnion id := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and, id_eq]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨parts j, hparts_mem_L j, hj⟩
      · rintro ⟨B, hBL, hxB⟩
        refine ⟨e ⟨B, hBL⟩, ?_⟩
        simpa only [parts, Equiv.symm_apply_apply] using hxB
    dsimp only [Ω]
    have hunion_bi : L.biUnion id ∪ I.biUnion id = (L ∪ I).biUnion id := by
      ext x
      simp only [mem_union, mem_biUnion, id_eq]
      constructor
      · rintro (⟨a, ha, hxa⟩ | ⟨a, ha, hxa⟩)
        · exact ⟨a, Or.inl ha, hxa⟩
        · exact ⟨a, Or.inr ha, hxa⟩
      · rintro ⟨a, ha | ha, hxa⟩
        · exact Or.inl ⟨a, ha, hxa⟩
        · exact Or.inr ⟨a, ha, hxa⟩
    rw [hL_bi, hunion_bi, union_sdiff_of_subset (filter_subset _ P), hPcov]
  have hlarge : ∀ j : Fin k, δ * N ≤ (#(parts j) : ℝ) := fun j ↦
    (mem_filter.1 (hparts_mem_L j)).2
  have hdoub : ∀ j : Fin k, (σ[parts j] : ℝ) ≤
      Real.exp (589824 * K ^ (1 / 3 : ℝ) * (ω * ε) ^ (-(2 / 3 : ℝ)) *
        (Real.log (K * ω⁻¹ * ε⁻¹)) ^ 2) := fun j ↦
    doubling_exp_of_ratio_le (parts j) hK1 hε0 hε hω0 hω (hstruct (parts j) (hparts_mem_P j))
  have hcomm : ∀ i j : Fin k, i ≠ j →
      (E[parts i, parts j] : ℝ) ≤
        ε * ((#(parts i) : ℝ) ^ 2 * (#(parts j) : ℝ) ^ 2 / N) := fun i j hij ↦
    comm_of_merge hApos hε0 hδpos hx₀_pos hx₀_cube
      (hPdisj (hparts_mem_P i) (hparts_mem_P j) (fun h ↦ hij (hparts_inj h)))
      (hmerge (parts i) (hparts_mem_P i) (parts j) (hparts_mem_P j) (fun h ↦ hij (hparts_inj h)))
      (hlarge i) (hlarge j)
  have hnoise : (E[Ω, A] : ℝ) ≤ ω * (E[A] : ℝ) := by
    have hinc : (E[Ω, A] : ℝ) + ∑ B ∈ P \ I, (E[B] : ℝ) ≤ (E[A] : ℝ) := by
      have hnat := addEnergy_noise_add_sum_le (sdiff_subset : I ⊆ P) hPdisj hPcov
      have hcast : ((E[Ω, A] + ∑ B ∈ P \ I, E[B] : ℕ) : ℝ) ≤ (E[A] : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_add, Nat.cast_sum] using hcast
    have hsum_split : ∑ B ∈ P, (E[B] : ℝ) =
        (∑ B ∈ I, (E[B] : ℝ)) + ∑ B ∈ P \ I, (E[B] : ℝ) :=
      (sum_sdiff (sdiff_subset : I ⊆ P)).symm.trans (add_comm _ _)
    have hglobal : (E[A] : ℝ) - ∑ B ∈ P, (E[B] : ℝ) ≤ pen A := by
      have htriv := hPmax {A} htriv_mem
      have htriv_eq : score {A} = (E[A] : ℝ) - pen A := by simp [score]
      have hP_eq : score P = (∑ B ∈ P, (E[B] : ℝ)) - ∑ B ∈ P, pen B := by
        dsimp only [score]; rw [sum_sub_distrib]
      have hpen_sum_nn : 0 ≤ ∑ B ∈ P, pen B := sum_nonneg fun B _ ↦ hpen_nonneg B
      linarith
    have hI_sum : ∑ B ∈ I, (E[B] : ℝ) ≤ (ω / 2) * (E[A] : ℝ) := by
      have hcard_I : (∑ B ∈ I, (#B : ℝ)) ≤ N := by
        have hnat : ∑ B ∈ I, #B ≤ #A := by
          have hdisj_I : (I : Set (Finset G)).PairwiseDisjoint id :=
            hPdisj.subset (by exact_mod_cast (sdiff_subset : I ⊆ P))
          have hbi_eq : #(I.biUnion id) = ∑ B ∈ I, #B := card_biUnion hdisj_I
          rw [← hbi_eq]
          exact card_le_card (hPcov ▸ biUnion_subset_biUnion_of_subset_left id sdiff_subset)
        simpa only [Nat.cast_sum] using (show ((∑ B ∈ I, #B : ℕ) : ℝ) ≤ (#A : ℝ) by
          exact_mod_cast hnat)
      calc ∑ B ∈ I, (E[B] : ℝ)
          ≤ ∑ B ∈ I, (#B : ℝ) ^ 3 := sum_le_sum fun B _ ↦ by
              exact_mod_cast addEnergy_self_le_card_cube B
        _ ≤ ∑ B ∈ I, (δ ^ 2 * N ^ 2) * (#B : ℝ) := by
            refine sum_le_sum fun B hBI ↦ ?_
            have hBnotL : B ∉ L := (mem_sdiff.1 hBI).2
            have hBP : B ∈ P := (mem_sdiff.1 hBI).1
            have hBlt : (#B : ℝ) < δ * N := by
              by_contra! hge
              exact hBnotL (mem_filter.2 ⟨hBP, hge⟩)
            have hB2 : (#B : ℝ) ^ 2 ≤ δ ^ 2 * N ^ 2 := by
              calc (#B : ℝ) ^ 2 ≤ (δ * N) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hBlt.le 2
                _ = δ ^ 2 * N ^ 2 := by ring
            calc (#B : ℝ) ^ 3 = (#B : ℝ) ^ 2 * (#B : ℝ) := by ring
              _ ≤ (δ ^ 2 * N ^ 2) * (#B : ℝ) :=
                  mul_le_mul_of_nonneg_right hB2 (Nat.cast_nonneg _)
        _ = (δ ^ 2 * N ^ 2) * ∑ B ∈ I, (#B : ℝ) := (mul_sum ..).symm
        _ ≤ (δ ^ 2 * N ^ 2) * N := mul_le_mul_of_nonneg_left hcard_I (by positivity)
        _ = (ω / (2 * K)) * N ^ 3 := by rw [hδsq]; ring
        _ = (ω / 2) * (E[A] : ℝ) := by rw [hE]; ring
    linarith
  exact ⟨k, parts, Ω, hparts_disj, hparts_disj_Ω, hparts_cov, hlarge,
    fun j ↦ hstruct (parts j) (hparts_mem_P j), hdoub, hcomm, hnoise⟩

/-- Shkredov's arithmetic regularity lemma: given a finite subset `A` of an
additive commutative group with `E[A] = #A ^ 3 / K` and parameters `ε, ω ∈ (0, 1 / 4]`, there is
a disjoint decomposition `A = (⋃ j, parts j) ∪ Ω` into large components
`Real.sqrt (ω / (2 * K)) * #A ≤ #(parts j)` satisfying
`disjointAddCommonEnergyRatio (parts j) ≤ 4 * K * (ω * ε)⁻¹ ^ 2`, subexponential doubling
`(σ[parts j] : ℝ) ≤ Real.exp (589824 * K ^ (1 / 3) * (ω * ε) ^ (-(2 / 3)) *
  (Real.log (K * ω⁻¹ * ε⁻¹)) ^ 2)`, pairwise non-communication
`E[parts i, parts j] ≤ ε * (#(parts i) ^ 2 * #(parts j) ^ 2 / #A)` for `i ≠ j`, and noise bound
`E[Ω, A] ≤ ω * E[A]`. -/
theorem arithmetic_regularity (A : Finset G) {K ε ω : ℝ}
    (hE : (E[A] : ℝ) = (#A : ℝ) ^ 3 / K)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hω0 : 0 < ω) (hω : ω ≤ 1 / 4) :
    ∃ (k : ℕ) (parts : Fin k → Finset G) (Ω : Finset G),
      (Set.univ : Set (Fin k)).PairwiseDisjoint parts ∧
      (∀ j : Fin k, Disjoint (parts j) Ω) ∧
      Finset.univ.biUnion parts ∪ Ω = A ∧
      (∀ j : Fin k, Real.sqrt (ω / (2 * K)) * (#A : ℝ) ≤ (#(parts j) : ℝ)) ∧
      (∀ j : Fin k, disjointAddCommonEnergyRatio (parts j) ≤ 4 * K * (ω * ε)⁻¹ ^ 2) ∧
      (∀ j : Fin k, (σ[parts j] : ℝ) ≤
        Real.exp (589824 * K ^ (1 / 3 : ℝ) * (ω * ε) ^ (-(2 / 3 : ℝ)) *
          (Real.log (K * ω⁻¹ * ε⁻¹)) ^ 2)) ∧
      (∀ i j : Fin k, i ≠ j →
        (E[parts i, parts j] : ℝ) ≤
          ε * ((#(parts i) : ℝ) ^ 2 * (#(parts j) : ℝ) ^ 2 / (#A : ℝ))) ∧
      (E[Ω, A] : ℝ) ≤ ω * (E[A] : ℝ) := by
  by_cases hAne : A.Nonempty
  · exact arithmetic_regularity_nonempty A hAne hE hε0 hε hω0 hω
  · rw [not_nonempty_iff_eq_empty.1 hAne]
    refine ⟨0, Fin.elim0, ∅, fun i ↦ i.elim0, fun j ↦ j.elim0, by simp,
      fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0, ?_⟩
    simp

/-- Existential-constant form of `Papers.arxiv_2502_20702.arithmetic_regularity` matching the
asymptotic formulation of `\label{t:str}`. -/
theorem arithmetic_regularity_exists :
    ∃ C : ℝ, 0 < C ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) {K ε ω : ℝ},
        (E[A] : ℝ) = (#A : ℝ) ^ 3 / K →
        0 < ε → ε ≤ 1 / 4 → 0 < ω → ω ≤ 1 / 4 →
        ∃ (k : ℕ) (parts : Fin k → Finset G) (Ω : Finset G),
          (Set.univ : Set (Fin k)).PairwiseDisjoint parts ∧
          (∀ j : Fin k, Disjoint (parts j) Ω) ∧
          Finset.univ.biUnion parts ∪ Ω = A ∧
          (∀ j : Fin k, Real.sqrt (ω / (2 * K)) * (#A : ℝ) ≤ (#(parts j) : ℝ)) ∧
          (∀ j : Fin k, disjointAddCommonEnergyRatio (parts j) ≤ 4 * K * (ω * ε)⁻¹ ^ 2) ∧
          (∀ j : Fin k, (σ[parts j] : ℝ) ≤
            Real.exp (C * K ^ (1 / 3 : ℝ) * (ω * ε) ^ (-(2 / 3 : ℝ)) *
              (Real.log (K * ω⁻¹ * ε⁻¹)) ^ 2)) ∧
          (∀ i j : Fin k, i ≠ j →
            (E[parts i, parts j] : ℝ) ≤
              ε * ((#(parts i) : ℝ) ^ 2 * (#(parts j) : ℝ) ^ 2 / (#A : ℝ))) ∧
          (E[Ω, A] : ℝ) ≤ ω * (E[A] : ℝ) :=
  ⟨589824, by norm_num, fun {G} _ _ A {K ε ω} hE hε0 hε hω0 hω ↦
    arithmetic_regularity A hE hε0 hε hω0 hω⟩

/-- Concrete non-vacuity witness on `A = {0, 1, 2, 3} : Finset ℤ` at `K = 16 / 11`, `ε = 1 / 4`,
and `ω = 1 / 4`, producing a nontrivial decomposition with `0 < k`. -/
theorem arithmetic_regularity_witness_int :
    let A : Finset ℤ := {0, 1, 2, 3}
    let K : ℝ := 16 / 11
    let ε : ℝ := 1 / 4
    let ω : ℝ := 1 / 4
    (E[A] : ℝ) = (#A : ℝ) ^ 3 / K ∧
      ∃ (k : ℕ) (parts : Fin k → Finset ℤ) (Ω : Finset ℤ),
        0 < k ∧
        (Set.univ : Set (Fin k)).PairwiseDisjoint parts ∧
        (∀ j : Fin k, Disjoint (parts j) Ω) ∧
        Finset.univ.biUnion parts ∪ Ω = A ∧
        (∀ j : Fin k, Real.sqrt (ω / (2 * K)) * (#A : ℝ) ≤ (#(parts j) : ℝ)) ∧
        (∀ j : Fin k, disjointAddCommonEnergyRatio (parts j) ≤ 4 * K * (ω * ε)⁻¹ ^ 2) ∧
        (∀ j : Fin k, (σ[parts j] : ℝ) ≤
          Real.exp (589824 * K ^ (1 / 3 : ℝ) * (ω * ε) ^ (-(2 / 3 : ℝ)) *
            (Real.log (K * ω⁻¹ * ε⁻¹)) ^ 2)) ∧
        (∀ i j : Fin k, i ≠ j →
          (E[parts i, parts j] : ℝ) ≤
            ε * ((#(parts i) : ℝ) ^ 2 * (#(parts j) : ℝ) ^ 2 / (#A : ℝ))) ∧
        (E[Ω, A] : ℝ) ≤ ω * (E[A] : ℝ) := by
  let A : Finset ℤ := {0, 1, 2, 3}
  let K : ℝ := 16 / 11
  let ε : ℝ := 1 / 4
  let ω : ℝ := 1 / 4
  have hE : (E[A] : ℝ) = (#A : ℝ) ^ 3 / K := by
    rw [show E[A] = 44 by decide, show #A = 4 by decide]
    norm_num [K]
  obtain ⟨k, parts, Ω, hdisj, hdisjΩ, hcov, hlarge, hstruct, hdoub, hcomm, hnoise⟩ :=
    arithmetic_regularity A hE (by norm_num : (0 : ℝ) < ε) (by norm_num : ε ≤ 1 / 4)
      (by norm_num : (0 : ℝ) < ω) (by norm_num : ω ≤ 1 / 4)
  have hk_pos : 0 < k := by
    by_contra! hk0
    have hkz : k = 0 := Nat.eq_zero_of_le_zero hk0
    subst hkz
    have hΩA : Ω = A := by simpa using hcov
    rw [hΩA, show E[A] = 44 by decide] at hnoise
    norm_num [ω] at hnoise
  exact ⟨hE, k, parts, Ω, hk_pos, hdisj, hdisjΩ, hcov, hlarge, hstruct, hdoub, hcomm, hnoise⟩

end ArithmeticRegularity

end Papers.arxiv_2502_20702
