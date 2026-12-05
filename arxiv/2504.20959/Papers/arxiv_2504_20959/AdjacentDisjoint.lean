module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Christopher Jefferson,
   Struan McCartney, "Digraph-defined external difference families and new circular external
   difference families", arXiv:2504.20959, https://arxiv.org/abs/2504.20959v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20959.Defs

import Mathlib.Tactic.FinCases

/-!
# Adjacent-Disjoint Digraph-Defined External Difference Families

This module formalizes Section 7 (`Further work`, lines 747–769) of Huczynska, Jefferson, and
McCartney (`arXiv:2504.20959`), introducing adjacent-disjoint `(n, m, l, lam; H)`-external
difference families, proving that adjacent blocks are automatically disjoint while non-adjacent
blocks may coincide, establishing the star-to-oriented-cycle (`K_{k,1}` to `C_{2k}^*`) construction
for even cycle lengths, and verifying the `ZMod 19` `(19, 4, 3, 2; C_4^*)`-EDF example together
with counterexamples to the unhalved even-index typo, in Lean under standard Lean axioms.

## Main declarations

- Adjacent-disjoint digraph-defined EDFs and structural properties:
  `IsMulAdjacentDisjointDigraphEDF`, `IsAdjacentDisjointDigraphEDF`,
  `isMulAdjacentDisjointDigraphEDF_iff_count`, `isAdjacentDisjointDigraphEDF_iff_count`,
  `IsMulDigraphEDF.isMulAdjacentDisjointDigraphEDF`,
  `IsDigraphEDF.isAdjacentDisjointDigraphEDF`,
  `IsMulAdjacentDisjointDigraphEDF.disjoint_of_adj`,
  `IsAdjacentDisjointDigraphEDF.disjoint_of_adj`.
- Even-cycle construction from undirected star `K_{k,1}`-EDFs:
  `starToCycleBlocks`, `starToCycleBlocksEven`,
  `isMulAdjacentDisjointDigraphEDF_starToCycleBlocks`,
  `isAdjacentDisjointDigraphEDF_starToCycleBlocks`,
  `isMulAdjacentDisjointDigraphEDF_starToCycleBlocksEven`,
  `isAdjacentDisjointDigraphEDF_starToCycleBlocksEven`,
  `not_isMulDigraphEDF_starToCycleBlocks`, `not_isDigraphEDF_starToCycleBlocks`.
- Concrete `ZMod 19` adjacent-disjoint `C_4^*`-EDF and literal-formula erratum counterexamples:
  `zmod19StarBlocks`, `isDigraphEDF_zmod19StarBlocks`, `zmod19AdjDisjointBlocks`,
  `zmod19AdjDisjointBlocks_eq_starToCycleBlocks`,
  `isAdjacentDisjointDigraphEDF_zmod19AdjDisjointBlocks`,
  `not_isDigraphEDF_zmod19AdjDisjointBlocks`,
  `not_isMulAdjacentDisjointDigraphEDF_literalEvenFour`,
  `not_isAdjacentDisjointDigraphEDF_literalEvenFour`,
  `zmod19EvenLiteralBlocks`, `not_isAdjacentDisjointDigraphEDF_zmod19EvenLiteralBlocks`.

## Source correspondence

- `HucJefMcCPaper_revArxiv.tex` (Section 7, lines 747–769):
  - Adjacent-disjoint `(n, m, l, \lambda; H)`-EDF definition (lines 756–760):
    `IsMulAdjacentDisjointDigraphEDF`, `IsAdjacentDisjointDigraphEDF`,
    `IsMulAdjacentDisjointDigraphEDF.disjoint_of_adj`.
  - Star `(n, m/2 + 1, l, \lambda; K_{m/2, 1})`-EDF to oriented-cycle `(n, m, l, \lambda; C_m^*)`
    adjacent-disjoint CEDF construction for even `m` (line 762):
    `starToCycleBlocks`, `starToCycleBlocksEven`,
    `isMulAdjacentDisjointDigraphEDF_starToCycleBlocks`,
    `isMulAdjacentDisjointDigraphEDF_starToCycleBlocksEven`,
    `not_isMulDigraphEDF_starToCycleBlocks`.
  - Concrete `ZMod 19` example `({1, 5, 16}, {2, 8, 11}, {4, 10, 17}, {2, 8, 11})` (line 762):
    `zmod19StarBlocks`, `isDigraphEDF_zmod19StarBlocks`, `zmod19AdjDisjointBlocks`,
    `isAdjacentDisjointDigraphEDF_zmod19AdjDisjointBlocks`,
    `not_isDigraphEDF_zmod19AdjDisjointBlocks`.

## Formalization Notes

- In Section 7 (line 762 of `arXiv:2504.20959`), when mapping a star-defined
  `(n, m/2 + 1, l, \lambda; K_{m/2, 1})`-EDF `(A_0, ..., A_{m/2 - 1}; A_{m/2})` to an
  adjacent-disjoint `(n, m, l, \lambda; C_m^*)`-EDF `(B_0, ..., B_{m - 1})` for even `m`, the text
  writes `B_i = A_i` for even `i` and `B_i = A_{m/2}` for odd `i`. Because `A` has leaf indices
  `0, ..., m/2 - 1` and star-center index `m/2`, for `m = 4` the literal formula `B_i = A_i` at
  even `i ∈ {0, 2}` sets `(B_0, B_1, B_2, B_3) = (A_0, A_2, A_2, A_2)`, omitting `A_1` and placing
  the nonempty block `A_2` on adjacent vertices `(1, 2)` of `C_4^*`, so `0 ∈ \Delta(B_2, B_1)`
  refutes the adjacent-disjoint EDF condition
  (`not_isMulAdjacentDisjointDigraphEDF_literalEvenFour`,
  `not_isAdjacentDisjointDigraphEDF_zmod19EvenLiteralBlocks`); for `m ≥ 6`, the even index
  `i = m - 2` exceeds `m/2`. As illustrated by the paper's own `ZMod 19` example in the next
  sentence (`B_0 = {1, 5, 16} = A_0`, `B_2 = {4, 10, 17} = A_1`), the intended indexing is
  `B_i = A_{i/2}` for even `i` and `B_i = A_{m/2}` for odd `i` (`starToCycleBlocks`,
  `isMulAdjacentDisjointDigraphEDF_starToCycleBlocksEven`).
-/

@[expose] public section

namespace Papers.arxiv_2504_20959

open Finset

/-! ### 1. Adjacent-Disjoint Digraph-Defined EDFs and Adjacent Disjointness -/

section AdjacentDisjointDefs

/-- Multiplicative adjacent-disjoint `(n, m, l, lam; H)`-digraph-defined external difference family
in a finite group `G`, relaxing pairwise block disjointness while keeping `1 < m`, `|G| = n`,
uniform block size `l`, loopless `H`, and the difference-multiset identity. -/
@[to_additive IsAdjacentDisjointDigraphEDF
/-- Additive adjacent-disjoint `(n, m, l, lam; H)`-digraph-defined external difference family in a
finite additive group `G`, relaxing pairwise block disjointness while keeping `1 < m`, `|G| = n`,
uniform block size `l`, loopless `H`, and the difference-multiset identity. -/]
def IsMulAdjacentDisjointDigraphEDF {G : Type*} [Group G] [Fintype G] (n m l lam : ℕ)
    (H : Digraph (Fin m)) (A : Fin m → Finset G) : Prop :=
  1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧ H.IsLoopless ∧
    mulDigraphDiffMultiset H A = lam • nonIdentityMultiset G

@[to_additive isAdjacentDisjointDigraphEDF_def]
lemma isMulAdjacentDisjointDigraphEDF_def {G : Type*} [Group G] [Fintype G] (n m l lam : ℕ)
    (H : Digraph (Fin m)) (A : Fin m → Finset G) :
    IsMulAdjacentDisjointDigraphEDF n m l lam H A =
      (1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧ H.IsLoopless ∧
        mulDigraphDiffMultiset H A = lam • nonIdentityMultiset G) := rfl

@[to_additive (attr := simp, grind =) isAdjacentDisjointDigraphEDF_iff]
lemma isMulAdjacentDisjointDigraphEDF_iff {G : Type*} [Group G] [Fintype G] {n m l lam : ℕ}
    {H : Digraph (Fin m)} {A : Fin m → Finset G} :
    IsMulAdjacentDisjointDigraphEDF n m l lam H A ↔
      1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧ H.IsLoopless ∧
        mulDigraphDiffMultiset H A = lam • nonIdentityMultiset G := Iff.rfl

/-- Every standard `(n, m, l, lam; H)`-digraph-defined EDF with `1 < m` is an adjacent-disjoint
`(n, m, l, lam; H)`-EDF. -/
@[to_additive IsDigraphEDF.isAdjacentDisjointDigraphEDF]
theorem IsMulDigraphEDF.isMulAdjacentDisjointDigraphEDF {G : Type*} [Group G] [Fintype G]
    {n m l lam : ℕ} {H : Digraph (Fin m)} {A : Fin m → Finset G} (hm : 1 < m)
    (h : IsMulDigraphEDF n m l lam H A) :
    IsMulAdjacentDisjointDigraphEDF n m l lam H A :=
  ⟨hm, h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- In any adjacent-disjoint `(n, m, l, lam; H)`-EDF, blocks assigned to endpoints of a directed
arc `(i, j)` of `H` are disjoint (since any common element `x ∈ A i ∩ A j` would produce
`1 = x * x⁻¹ ∈ mulDiffMultiset (A j) (A i)`). -/
@[to_additive]
theorem IsMulAdjacentDisjointDigraphEDF.disjoint_of_adj {G : Type*} [Group G] [Fintype G]
    {n m l lam : ℕ} {H : Digraph (Fin m)} {A : Fin m → Finset G}
    (h : IsMulAdjacentDisjointDigraphEDF n m l lam H A) {i j : Fin m} (hadj : H.Adj i j) :
    Disjoint (A i) (A j) := by
  classical
  refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
  have hc1 : (mulDigraphDiffMultiset H A).count 1 = 0 :=
    (eq_nsmul_nonIdentityMultiset_iff.mp h.2.2.2.2).1
  rw [count_mulDigraphDiffMultiset, Finset.sum_eq_zero_iff] at hc1
  have hp : (i, j) ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ H.Adj p.1 p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj⟩
  have hzero := hc1 (i, j) hp
  dsimp only at hzero
  have hpos : 0 < Finset.mulDiffCount (A j) (A i) 1 :=
    Finset.mulDiffCount_pos_of_mem hxj hxi (mul_inv_cancel x)
  omega

/-- Count-based characterization of `IsMulAdjacentDisjointDigraphEDF` under decidable group
equality and digraph adjacency. -/
@[to_additive isAdjacentDisjointDigraphEDF_iff_count]
theorem isMulAdjacentDisjointDigraphEDF_iff_count {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {n m l lam : ℕ} {H : Digraph (Fin m)} [DecidableRel H.Adj] {A : Fin m → Finset G} :
    IsMulAdjacentDisjointDigraphEDF n m l lam H A ↔
      1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = l) ∧ H.IsLoopless ∧
        (∀ i j : Fin m, H.Adj i j → Disjoint (A i) (A j)) ∧
        ∀ g : G, g ≠ 1 →
          (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ H.Adj p.1 p.2),
            Finset.mulDiffCount (A p.2) (A p.1) g) = lam := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i j hadj ↦ h.disjoint_of_adj hadj, ?_⟩,
    fun ⟨hm, hn, hl, hloop, hadj_disj, hcnt⟩ ↦ ⟨hm, hn, hl, hloop, ?_⟩⟩
  · intro g hg
    simpa only [count_mulDigraphDiffMultiset] using
      (eq_nsmul_nonIdentityMultiset_iff.mp h.2.2.2.2).2 g hg
  · rw [eq_nsmul_nonIdentityMultiset_iff, count_mulDigraphDiffMultiset]
    refine ⟨Finset.sum_eq_zero fun p hp ↦
      Finset.mulDiffCount_one_eq_zero_of_disjoint
        (hadj_disj p.1 p.2 (Finset.mem_filter.mp hp).2).symm, ?_⟩
    intro g hg
    simpa only [count_mulDigraphDiffMultiset] using hcnt g hg

end AdjacentDisjointDefs

/-! ### 2. Star-to-Oriented-Cycle Construction for Even Cycle Lengths -/

section StarToCycle

private lemma multiset_map_sum_fin {ι α β : Type*} (s : Finset ι) (f : ι → Multiset α)
    (g : α → β) : (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[to_additive]
private lemma mulDigraphDiffMultiset_completeBipartite_star {G : Type*} [Group G] {k : ℕ}
    (hk : 1 ≤ k) (A : Fin (k + 1) → Finset G) :
    mulDigraphDiffMultiset (completeBipartiteDigraph k 1) A =
      (∑ r : Fin k, mulDiffMultiset (A ⟨k, by omega⟩) (A ⟨r.val, by omega⟩)) +
        (∑ r : Fin k, mulDiffMultiset (A ⟨r.val, by omega⟩) (A ⟨k, by omega⟩)) := by
  classical
  obtain ⟨hinf, hsup⟩ := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp
    (isOrientationOf_orientedCompleteBipartiteDigraph k 1)
  have hcomp : completeBipartiteDigraph k 1 =
      orientedCompleteBipartiteDigraph k 1 ⊔ (orientedCompleteBipartiteDigraph k 1).reverse :=
    hsup.symm
  have hdir : mulDigraphDiffMultiset (orientedCompleteBipartiteDigraph k 1) A =
      ∑ r : Fin k, mulDiffMultiset (A ⟨k, by omega⟩) (A ⟨r.val, by omega⟩) := by
    rw [mulDigraphDiffMultiset_def]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1.val % k, Nat.mod_lt _ hk⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
      rw [Finset.mem_filter, orientedCompleteBipartiteDigraph_adj] at hp₁ hp₂
      dsimp only at hp₁ hp₂ heq
      have hmod := congrArg Fin.val heq
      dsimp only at hmod
      rw [Nat.mod_eq_of_lt hp₁.2.1, Nat.mod_eq_of_lt hp₂.2.1] at hmod
      have hu : u₁ = u₂ := Fin.ext hmod
      have hv : v₁ = v₂ := Fin.ext (by have := v₁.isLt; have := v₂.isLt; omega)
      exact Prod.ext hu hv
    · intro r _
      refine ⟨(⟨r.val, by omega⟩, ⟨k, by omega⟩), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          (orientedCompleteBipartiteDigraph_adj _ _).mpr ⟨r.isLt, le_rfl⟩⟩, ?_⟩
      ext; dsimp; exact Nat.mod_eq_of_lt r.isLt
    · rintro ⟨u, v⟩ hp
      rw [Finset.mem_filter, orientedCompleteBipartiteDigraph_adj] at hp
      dsimp only at hp ⊢
      have hv : v = ⟨k, by omega⟩ := Fin.ext (by have := v.isLt; dsimp only; omega)
      have hu : (⟨u.val % k, by have := Nat.mod_lt u.val hk; omega⟩ : Fin (k + 1)) = u :=
        Fin.ext (Nat.mod_eq_of_lt hp.2.1)
      rw [hv, hu]
  have hrev : mulDigraphDiffMultiset (orientedCompleteBipartiteDigraph k 1).reverse A =
      ∑ r : Fin k, mulDiffMultiset (A ⟨r.val, by omega⟩) (A ⟨k, by omega⟩) := by
    rw [← mulDigraphDiffMultiset_map_inv, hdir, multiset_map_sum_fin]
    exact Finset.sum_congr rfl fun r _ ↦ mulDiffMultiset_map_inv _ _
  rw [hcomp, mulDigraphDiffMultiset_sup_of_inf_eq_bot hinf, hdir, hrev]

/-- Alternating block assignment on `Fin (2 * k)` mapping a `(k + 1)`-block star family
`(A_0, ..., A_{k-1}; A_k)` to `(B_0, ..., B_{2k - 1})` with `B_i = A_{i / 2}` for even `i` and
`B_i = A_k` for odd `i`. -/
def starToCycleBlocks {α : Type*} {k : ℕ} (A : Fin (k + 1) → α) : Fin (2 * k) → α :=
  fun i ↦ if i.val % 2 = 0 then A ⟨i.val / 2, by omega⟩ else A ⟨k, by omega⟩

/-- Definitional unfolding of `starToCycleBlocks`. -/
lemma starToCycleBlocks_def {α : Type*} {k : ℕ} (A : Fin (k + 1) → α) :
    starToCycleBlocks A =
      fun i ↦ if i.val % 2 = 0 then A ⟨i.val / 2, by omega⟩ else A ⟨k, by omega⟩ := rfl

/-- Even-`m` formulation of `starToCycleBlocks`, mapping `A : Fin (m / 2 + 1) → α` to `Fin m` via
`B_i = A_{i / 2}` for even `i` and `B_i = A_{m / 2}` for odd `i`. -/
def starToCycleBlocksEven {α : Type*} {m : ℕ} (A : Fin (m / 2 + 1) → α) : Fin m → α :=
  fun i ↦ if i.val % 2 = 0 then A ⟨i.val / 2, by omega⟩ else A ⟨m / 2, by omega⟩

/-- Definitional unfolding of `starToCycleBlocksEven`. -/
lemma starToCycleBlocksEven_def {α : Type*} {m : ℕ} (A : Fin (m / 2 + 1) → α) :
    starToCycleBlocksEven A =
      fun i ↦ if i.val % 2 = 0 then A ⟨i.val / 2, by omega⟩ else A ⟨m / 2, by omega⟩ := rfl

private def paritySplitEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun
    | Sum.inl r => ⟨2 * r.val, by omega⟩
    | Sum.inr r => ⟨2 * r.val + 1, by omega⟩
  invFun i :=
    if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩ else Sum.inr ⟨i.val / 2, by omega⟩
  left_inv x := by
    rcases x with r | r <;> dsimp only
    · have h0 : (2 * r.val) % 2 = 0 := by omega
      rw [ite_eq_left h0]; congr 1; ext; dsimp; omega
    · have h1 : ¬ (2 * r.val + 1) % 2 = 0 := by omega
      rw [ite_eq_right h1]; congr 1; ext; dsimp; omega
  right_inv i := by
    dsimp only
    split_ifs with h <;> ext <;> dsimp <;> omega

@[to_additive]
private lemma mulDigraphDiffMultiset_orientedCycle_starToCycleBlocks {G : Type*} [Group G]
    {k : ℕ} (hk : 1 ≤ k) (A : Fin (k + 1) → Finset G) :
    mulDigraphDiffMultiset (orientedCycleFin (2 * k)) (starToCycleBlocks A) =
      mulDigraphDiffMultiset (completeBipartiteDigraph k 1) A := by
  classical
  rw [mulDigraphDiffMultiset_completeBipartite_star hk, mulDigraphDiffMultiset_def]
  have hcyc : (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin (2 * k) × Fin (2 * k) ↦ (orientedCycleFin (2 * k)).Adj p.1 p.2),
        mulDiffMultiset (starToCycleBlocks A p.2) (starToCycleBlocks A p.1)) =
      ∑ i : Fin (2 * k),
        mulDiffMultiset (starToCycleBlocks A (finShift 1 i)) (starToCycleBlocks A i) := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ (rfl : i₁ = i₂)
      rw [Finset.mem_filter, orientedCycleFin_adj] at hp₁ hp₂
      exact Prod.ext rfl (Fin.ext (hp₁.2.symm.trans hp₂.2))
    · intro i _
      exact ⟨(i, finShift 1 i), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          (orientedCycleFin_adj i (finShift 1 i)).mpr rfl⟩, rfl⟩
    · rintro ⟨i, j⟩ hp
      rw [Finset.mem_filter, orientedCycleFin_adj] at hp
      rw [show j = finShift 1 i from Fin.ext hp.2.symm]
  rw [hcyc, ← (paritySplitEquiv k).sum_comp
    (fun i ↦ mulDiffMultiset (starToCycleBlocks A (finShift 1 i)) (starToCycleBlocks A i)),
    Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hev : starToCycleBlocks A (paritySplitEquiv k (Sum.inl r)) = A ⟨r.val, by omega⟩ := by
      dsimp [paritySplitEquiv, starToCycleBlocks]
      have h0 : (2 * r.val) % 2 = 0 := by omega
      rw [ite_eq_left h0]; congr 1; ext; dsimp; omega
    have hnx : starToCycleBlocks A (finShift 1 (paritySplitEquiv k (Sum.inl r))) =
        A ⟨k, by omega⟩ := by
      have h1 : ¬ (finShift 1 (paritySplitEquiv k (Sum.inl r))).val % 2 = 0 := by
        rw [val_finShift]; dsimp [paritySplitEquiv]
        rw [Nat.mod_eq_of_lt (by omega : 2 * r.val + 1 < 2 * k)]; omega
      dsimp only [starToCycleBlocks]; rw [ite_eq_right h1]
    rw [hev, hnx]
  · have hodd_term : ∀ r : Fin k,
        mulDiffMultiset (starToCycleBlocks A (finShift 1 (paritySplitEquiv k (Sum.inr r))))
          (starToCycleBlocks A (paritySplitEquiv k (Sum.inr r))) =
        mulDiffMultiset (A ⟨(finShift 1 r).val, by omega⟩) (A ⟨k, by omega⟩) := fun r ↦ by
      have hod : starToCycleBlocks A (paritySplitEquiv k (Sum.inr r)) = A ⟨k, by omega⟩ := by
        dsimp [paritySplitEquiv, starToCycleBlocks]
        have h1 : ¬ (2 * r.val + 1) % 2 = 0 := by omega
        rw [ite_eq_right h1]
      have hnx_val : (finShift 1 (paritySplitEquiv k (Sum.inr r))).val =
          2 * (finShift 1 r).val := by
        rw [val_finShift, val_finShift]
        dsimp [paritySplitEquiv]
        rw [show 2 * r.val + 1 + 1 = 2 * (r.val + 1) by ring, Nat.mul_mod_mul_left]
      have hnx : starToCycleBlocks A (finShift 1 (paritySplitEquiv k (Sum.inr r))) =
          A ⟨(finShift 1 r).val, by omega⟩ := by
        dsimp only [starToCycleBlocks]
        have h0 : (finShift 1 (paritySplitEquiv k (Sum.inr r))).val % 2 = 0 := by
          rw [hnx_val]; omega
        rw [ite_eq_left h0]; congr 1; ext; dsimp only; rw [hnx_val]; omega
      rw [hod, hnx]
    simp_rw [hodd_term]
    exact Equiv.sum_comp (finShiftEquiv 1)
      (fun u : Fin k ↦ mulDiffMultiset (A ⟨u.val, by omega⟩) (A ⟨k, by omega⟩))

/-- **Star-to-cycle adjacent-disjoint CEDF construction (`2 * k` form)**: for `1 ≤ k`, every
undirected star `(n, k + 1, l, lam; K_{k, 1})`-EDF `A` yields an adjacent-disjoint
`(n, 2 * k, l, lam; C_{2k}^*)`-EDF `starToCycleBlocks A`. -/
@[to_additive isAdjacentDisjointDigraphEDF_starToCycleBlocks]
theorem isMulAdjacentDisjointDigraphEDF_starToCycleBlocks {G : Type*} [Group G] [Fintype G]
    {n k l lam : ℕ} (hk : 1 ≤ k) {A : Fin (k + 1) → Finset G}
    (hA : IsMulDigraphEDF n (k + 1) l lam (completeBipartiteDigraph k 1) A) :
    IsMulAdjacentDisjointDigraphEDF n (2 * k) l lam (orientedCycleFin (2 * k))
      (starToCycleBlocks A) := by
  rcases hA with ⟨hn, hl, _, _, hsum⟩
  refine ⟨by omega, hn, fun i ↦ ?_, isLoopless_orientedCycleFin (by omega), ?_⟩
  · dsimp [starToCycleBlocks]
    split_ifs <;> exact hl _
  · rw [mulDigraphDiffMultiset_orientedCycle_starToCycleBlocks hk, hsum]

/-- **Star-to-cycle adjacent-disjoint CEDF construction (even `m` form)**: for `1 < m` with `m`
even, every undirected star `(n, m / 2 + 1, l, lam; K_{m / 2, 1})`-EDF `A` yields an
adjacent-disjoint `(n, m, l, lam; C_m^*)`-EDF `starToCycleBlocksEven A`. -/
@[to_additive isAdjacentDisjointDigraphEDF_starToCycleBlocksEven]
theorem isMulAdjacentDisjointDigraphEDF_starToCycleBlocksEven {G : Type*} [Group G] [Fintype G]
    {n m l lam : ℕ} (hm : 1 < m) (heven : Even m) {A : Fin (m / 2 + 1) → Finset G}
    (hA : IsMulDigraphEDF n (m / 2 + 1) l lam (completeBipartiteDigraph (m / 2) 1) A) :
    IsMulAdjacentDisjointDigraphEDF n m l lam (orientedCycleFin m) (starToCycleBlocksEven A) := by
  classical
  have hm_eq : 2 * (m / 2) = m := by obtain ⟨r, rfl⟩ := heven; omega
  have hk : 1 ≤ m / 2 := by omega
  have hbase := isMulAdjacentDisjointDigraphEDF_starToCycleBlocks hk hA
  rcases hbase with ⟨_, hn, _, _, hsum⟩
  let e : Fin (2 * (m / 2)) ≃ Fin m := finCongr hm_eq
  have hB : ∀ i : Fin (2 * (m / 2)), starToCycleBlocksEven A (e i) = starToCycleBlocks A i := by
    intro i; dsimp [e, starToCycleBlocksEven, starToCycleBlocks]; rfl
  have hmult : mulDigraphDiffMultiset (orientedCycleFin m) (starToCycleBlocksEven A) =
      mulDigraphDiffMultiset (orientedCycleFin (2 * (m / 2))) (starToCycleBlocks A) := by
    rw [mulDigraphDiffMultiset_def, mulDigraphDiffMultiset_def]
    symm
    refine Finset.sum_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      rw [Finset.mem_filter, orientedCycleFin_adj] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        (orientedCycleFin_adj _ _).mpr (by simpa [e, hm_eq] using hp.2)⟩
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      exact Prod.ext (e.injective (Prod.mk.inj heq).1) (e.injective (Prod.mk.inj heq).2)
    · rintro ⟨i, j⟩ hp
      rw [Finset.mem_filter, orientedCycleFin_adj] at hp
      exact ⟨(e.symm i, e.symm j), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          (orientedCycleFin_adj _ _).mpr (by simpa [e, hm_eq] using hp.2)⟩,
        by simp⟩
    · rintro ⟨i, j⟩ _; rw [hB i, hB j]
  refine ⟨hm, hn, fun j ↦ ?_, isLoopless_orientedCycleFin (by omega), ?_⟩
  · dsimp [starToCycleBlocksEven]; split_ifs <;> exact hA.2.1 _
  · rw [hmult, hsum]

/-- When `2 ≤ k` and the star center `A ⟨k, _⟩` is nonempty, `starToCycleBlocks A` repeats the
center block at distinct odd vertices `1` and `3`, so it is never a standard pairwise-disjoint
`(n, 2 * k, l, lam'; C_{2k}^*)`-EDF. -/
@[to_additive not_isDigraphEDF_starToCycleBlocks]
theorem not_isMulDigraphEDF_starToCycleBlocks {G : Type*} [Group G] [Fintype G]
    {k : ℕ} (hk : 2 ≤ k) {A : Fin (k + 1) → Finset G} (hcenter : 0 < #(A ⟨k, by omega⟩))
    (n l lam' : ℕ) :
    ¬ IsMulDigraphEDF n (2 * k) l lam' (orientedCycleFin (2 * k)) (starToCycleBlocks A) := by
  intro hEDF
  let i₁ : Fin (2 * k) := ⟨1, by omega⟩
  let i₃ : Fin (2 * k) := ⟨3, by omega⟩
  have hne : i₁ ≠ i₃ := by intro h; have := congrArg Fin.val h; dsimp [i₁, i₃] at this; omega
  have hd : Disjoint (starToCycleBlocks A i₁) (starToCycleBlocks A i₃) := hEDF.2.2.1 hne
  have hb₁ : starToCycleBlocks A i₁ = A ⟨k, by omega⟩ := by simp [starToCycleBlocks, i₁]
  have hb₃ : starToCycleBlocks A i₃ = A ⟨k, by omega⟩ := by simp [starToCycleBlocks, i₃]
  rw [hb₁, hb₃, disjoint_self] at hd
  have hemp : #(A ⟨k, by omega⟩) = 0 := by rw [Finset.bot_eq_empty] at hd; simp [hd]
  omega

/-- Corollary of `not_isMulDigraphEDF_starToCycleBlocks` assuming `0 < l`. -/
@[to_additive not_isDigraphEDF_starToCycleBlocks_of_pos]
theorem not_isMulDigraphEDF_starToCycleBlocks_of_pos {G : Type*} [Group G] [Fintype G]
    {k l : ℕ} (hk : 2 ≤ k) (hl_pos : 0 < l) (A : Fin (k + 1) → Finset G) (n lam' : ℕ) :
    ¬ IsMulDigraphEDF n (2 * k) l lam' (orientedCycleFin (2 * k)) (starToCycleBlocks A) := by
  intro hEDF
  have hl1 := hEDF.2.1 ⟨1, by omega⟩
  have hb₁ : starToCycleBlocks A ⟨1, by omega⟩ = A ⟨k, by omega⟩ := by simp [starToCycleBlocks]
  rw [hb₁] at hl1
  exact not_isMulDigraphEDF_starToCycleBlocks hk (hl1 ▸ hl_pos) n l lam' hEDF

end StarToCycle

/-! ### 3. Concrete `ZMod 19` Example and Literal-Formula Counterexamples -/

section ZMod19ExampleAndErratum

/-- The star `(19, 3, 3, 2; K_{2,1})`-EDF `({1, 5, 16}, {4, 10, 17}; {2, 8, 11})` in `ZMod 19`. -/
def zmod19StarBlocks : Fin 3 → Finset (ZMod 19) :=
  ![{1, 5, 16}, {4, 10, 17}, {2, 8, 11}]

/-- Definitional unfolding of `zmod19StarBlocks`. -/
lemma zmod19StarBlocks_def :
    zmod19StarBlocks = ![({1, 5, 16} : Finset (ZMod 19)), {4, 10, 17}, {2, 8, 11}] := rfl

/-- `zmod19StarBlocks` forms a `(19, 3, 3, 2; K_{2,1})`-EDF in `ZMod 19`. -/
theorem isDigraphEDF_zmod19StarBlocks :
    IsDigraphEDF 19 3 3 2 (completeBipartiteDigraph 2 1) zmod19StarBlocks := by
  rw [isDigraphEDF_iff_count, ZMod.card 19]
  exact ⟨rfl, by decide, fun i j hij ↦ by revert i j hij; decide,
    (completeBipartiteSimpleGraph 2 1).isLoopless_toDigraph,
    fun g hg ↦ by revert g hg; decide⟩

/-- The `4`-block sequence `({1, 5, 16}, {2, 8, 11}, {4, 10, 17}, {2, 8, 11})` in `ZMod 19`
repeating `{2, 8, 11}` at indices `1` and `3`. -/
def zmod19AdjDisjointBlocks : Fin 4 → Finset (ZMod 19) :=
  ![{1, 5, 16}, {2, 8, 11}, {4, 10, 17}, {2, 8, 11}]

/-- Definitional unfolding of `zmod19AdjDisjointBlocks`. -/
lemma zmod19AdjDisjointBlocks_def :
    zmod19AdjDisjointBlocks =
      ![({1, 5, 16} : Finset (ZMod 19)), {2, 8, 11}, {4, 10, 17}, {2, 8, 11}] := rfl

/-- `zmod19AdjDisjointBlocks` equals `starToCycleBlocks zmod19StarBlocks`. -/
theorem zmod19AdjDisjointBlocks_eq_starToCycleBlocks :
    zmod19AdjDisjointBlocks = starToCycleBlocks zmod19StarBlocks := by
  funext i; revert i; decide

/-- `zmod19AdjDisjointBlocks` forms an adjacent-disjoint `(19, 4, 3, 2; C_4^*)`-EDF in `ZMod 19`. -/
theorem isAdjacentDisjointDigraphEDF_zmod19AdjDisjointBlocks :
    IsAdjacentDisjointDigraphEDF 19 4 3 2 (orientedCycleFin 4) zmod19AdjDisjointBlocks := by
  rw [zmod19AdjDisjointBlocks_eq_starToCycleBlocks]
  exact isAdjacentDisjointDigraphEDF_starToCycleBlocks (by decide : 1 ≤ 2)
    isDigraphEDF_zmod19StarBlocks

/-- Because `zmod19AdjDisjointBlocks 1 = zmod19AdjDisjointBlocks 3 = {2, 8, 11}`, it is not a
standard pairwise-disjoint `(19, 4, 3, lam; C_4^*)`-EDF for any `lam : ℕ`. -/
theorem not_isDigraphEDF_zmod19AdjDisjointBlocks (lam : ℕ) :
    ¬ IsDigraphEDF 19 4 3 lam (orientedCycleFin 4) zmod19AdjDisjointBlocks := by
  rw [zmod19AdjDisjointBlocks_eq_starToCycleBlocks]
  exact not_isDigraphEDF_starToCycleBlocks (by decide : 2 ≤ 2) (by decide) 19 3 lam

/-- For any `3`-block family `A : Fin 3 → Finset G` with `(A 2).Nonempty` (in particular any
`(n, 3, l, lam; K_{2,1})`-EDF with `0 < l`), the unhalved sequence `(A 0, A 2, A 2, A 2)`
(`B_i = A_i` for even `i ∈ {0, 2}`, `B_i = A_2` for odd `i ∈ {1, 3}`) fails to be an
adjacent-disjoint `(n, 4, l', lam'; C_4^*)`-EDF for all `n, l', lam'`, since arc `(1, 2)` of
`C_4^*` assigns `A 2` to both endpoints. -/
@[to_additive not_isAdjacentDisjointDigraphEDF_literalEvenFour]
theorem not_isMulAdjacentDisjointDigraphEDF_literalEvenFour {G : Type*} [Group G] [Fintype G]
    {A : Fin 3 → Finset G} (hA2 : (A 2).Nonempty) (n l' lam' : ℕ) :
    ¬ IsMulAdjacentDisjointDigraphEDF n 4 l' lam' (orientedCycleFin 4) ![A 0, A 2, A 2, A 2] := by
  intro h
  have hadj : (orientedCycleFin 4).Adj 1 2 := by decide
  have hdisj : Disjoint (A 2) (A 2) := by simpa using h.disjoint_of_adj hadj
  obtain ⟨x, hx⟩ := hA2
  exact Finset.disjoint_left.mp hdisj hx hx

/-- Literal unhalved sequence `(A_0, A_2, A_2, A_2)` applied to `zmod19StarBlocks` in `ZMod 19`. -/
def zmod19EvenLiteralBlocks : Fin 4 → Finset (ZMod 19) :=
  ![zmod19StarBlocks 0, zmod19StarBlocks 2, zmod19StarBlocks 2, zmod19StarBlocks 2]

/-- Definitional unfolding of `zmod19EvenLiteralBlocks`. -/
lemma zmod19EvenLiteralBlocks_def :
    zmod19EvenLiteralBlocks =
      ![zmod19StarBlocks 0, zmod19StarBlocks 2, zmod19StarBlocks 2, zmod19StarBlocks 2] := rfl

/-- `zmod19EvenLiteralBlocks` is not an adjacent-disjoint `(n, 4, l', lam'; C_4^*)`-EDF in `ZMod 19`
for any `n, l', lam'` (in particular not for `(19, 4, 3, 2)`). -/
theorem not_isAdjacentDisjointDigraphEDF_zmod19EvenLiteralBlocks (n l' lam' : ℕ) :
    ¬ IsAdjacentDisjointDigraphEDF n 4 l' lam' (orientedCycleFin 4) zmod19EvenLiteralBlocks :=
  not_isAdjacentDisjointDigraphEDF_literalEvenFour (by decide : (zmod19StarBlocks 2).Nonempty)
    n l' lam'

end ZMod19ExampleAndErratum

end Papers.arxiv_2504_20959
