module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Gamboa Quintero, Ida Kantor,
   "Minimum blocking sets for families of partitions", arXiv:2505.15362,
   https://arxiv.org/abs/2505.15362. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2505_15362.Defs

import Mathlib.Tactic.Ring

/-!
# Minimum Blocking Sets for Families of Partitions: Bipartite Subgraphs

This module formalizes circular segments on `ZMod k`-indexed vertex sets, the bipartite `3`-uniform
hypergraph `H(A, B)` on two disjoint `k`-element sets `A` and `B`, and the structural connectivity
analysis of its link graph `G_{H(A, B)}(X)` from Guillermo Gamboa Quintero and Ida Kantor,
*Minimum blocking sets for families of partitions* (`arXiv:2505.15362`), proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2505_15362.circularSegment`: circular segments `{a_s, a_{s+1}, ..., a_{s+len-1}}`
  of length `len` in a `ZMod k`-indexed vertex embedding `a : ZMod k ↪ α`, with membership and
  cardinality lemmas (`mem_circularSegment`, `card_circularSegment_of_le`).
* `Papers.arxiv_2505_15362.bipHypergraph`: the bipartite `3`-uniform hypergraph `H(A, B)` whose
  edges are all `3`-element sets `{a_i, a_j, b_{i+j}}` and `{a_i, a_j, b_{i+j+1}}` for `i ≠ j` in
  `ZMod k`, together with `mem_bipHypergraph`, `bipHypergraph_subset_powersetCard`, and
  `card_bipHypergraph` (`|H(A, B)| = k * (k - 1)` for all `k ≥ 1`).
* `Papers.arxiv_2505_15362.bipHypergraph_induce_left_connected_of_disjoint`,
  `Papers.arxiv_2505_15362.bipHypergraph_not_adj_left_right_of_disjoint`,
  `Papers.arxiv_2505_15362.bipHypergraph_induce_left_connected_of_subset`,
  `Papers.arxiv_2505_15362.bipHypergraph_connected_of_right_subset`, and
  `Papers.arxiv_2505_15362.bipHypergraph_induce_left_connected`: connectedness of the subgraph
  of `G_{H(A, B)}(X)` induced on `A \ X` when `A ∩ X = ∅` (with `(B ∩ X).Nonempty`) or `B ⊆ X`.
* `Papers.arxiv_2505_15362.bipHypergraph_card_connectedComponent`,
  `Papers.arxiv_2505_15362.bipHypergraph_connected_of_disjoint_right`, and
  `Papers.arxiv_2505_15362.bipHypergraph_two_components_structure`: component-count dichotomy
  (`1` or `2` connected components), connectedness when `B ∩ X = ∅`, and the initial/terminal
  (`I`/`T`) segment-splitting and `B`-incidence structure when two components occur.
* `Papers.arxiv_2505_15362.bipHypergraph_counterexample_subset_left`: explicit `k = 3` witness
  showing that `(A \ X).Nonempty` is required for the `1`-or-`2`-component bound.

## Source correspondence

* Section 3 (`Spanning_Turan_250721.tex`, lines 144–149): `circularSegment` (line 146) and
  `bipHypergraph` (`H(A, B)`, line 148), with exact edge count `card_bipHypergraph`.
* Section 6 (`\label{sec:twoAi}`, lines 359–373): `\label{lemma:connectedA}` (Lemma 3) is
  formalized in `bipHypergraph_induce_left_connected_of_disjoint` and
  `bipHypergraph_not_adj_left_right_of_disjoint` (part `(i)`),
  `bipHypergraph_induce_left_preconnected_of_subset`,
  `bipHypergraph_induce_left_connected_of_subset`, and `bipHypergraph_connected_of_right_subset`
  (part `(ii)`), and `bipHypergraph_induce_left_connected` (summary).
* Section 6 (`\label{sec:twoAi}`, lines 376–419): `\label{lemma:connectedAB}` (Lemma 4) is
  formalized in `bipHypergraph_card_connectedComponent`,
  `bipHypergraph_connected_of_disjoint_right`,
  `bipHypergraph_exists_two_components_of_not_connected`, and
  `bipHypergraph_two_components_structure`.

## Formalization Notes

* In `\label{lemma:connectedAB}` (`Spanning_Turan_250721.tex`, lines 376–378, `arXiv:2505.15362`),
  the statement assumes `$A$ has some points that are in $X$, and $B$ has some points that are not
  in $X$`, omitting the condition `A \ X ≠ ∅` (`A ∩ X ≠ A`) that is explicitly invoked in the
  proof at line 415 (`We know that A \ X ≠ ∅ ... contradiction with the assumption that
  A ∩ X ≠ A`). When `X = A` on `k = 3` disjoint vertex sets `A` and `B`, `B ∩ X = ∅` and every
  stated hypothesis of lines 376–378 holds, yet `G_{H(A, B)}(A)` is the edgeless graph on `B` and
  has `3` connected components (`bipHypergraph_counterexample_subset_left`). Adding the intended
  hypothesis `(A \ X).Nonempty` restores all conclusions (`bipHypergraph_card_connectedComponent`,
  `bipHypergraph_connected_of_disjoint_right`, `bipHypergraph_two_components_structure`).
-/

public section

namespace Papers.arxiv_2505_15362

/-! ### Circular segments and the bipartite triple hypergraph `H(A, B)` -/

section Definitions

/-- The circular segment of length `len` starting at index `start` in the `ZMod k`-indexed vertex
embedding `a : ZMod k ↪ α`, consisting of `a (start + t)` for `0 ≤ t < len`. -/
def circularSegment {α : Type*} [DecidableEq α] {k : ℕ} (a : ZMod k ↪ α) (start : ZMod k)
    (len : ℕ) : Finset α :=
  (Finset.range len).image (fun t : ℕ ↦ a (start + (t : ZMod k)))

/-- Unfolding characterization of `circularSegment`. -/
theorem circularSegment_def {α : Type*} [DecidableEq α] {k : ℕ} (a : ZMod k ↪ α)
    (start : ZMod k) (len : ℕ) :
    circularSegment a start len =
      (Finset.range len).image (fun t : ℕ ↦ a (start + (t : ZMod k))) := by
  rfl

/-- Membership in `circularSegment a start len`. -/
@[simp, grind =]
theorem mem_circularSegment {α : Type*} [DecidableEq α] {k : ℕ} {a : ZMod k ↪ α}
    {start : ZMod k} {len : ℕ} {x : α} :
    x ∈ circularSegment a start len ↔ ∃ t < len, a (start + (t : ZMod k)) = x := by
  simp [circularSegment]

/-- A circular segment of length `0` is empty. -/
@[simp, grind =]
theorem circularSegment_zero {α : Type*} [DecidableEq α] {k : ℕ} (a : ZMod k ↪ α)
    (start : ZMod k) : circularSegment a start 0 = ∅ := by
  simp [circularSegment]

/-- A circular segment of length `1` is the singleton `{a start}`. -/
@[simp, grind =]
theorem circularSegment_one {α : Type*} [DecidableEq α] {k : ℕ} (a : ZMod k ↪ α)
    (start : ZMod k) : circularSegment a start 1 = {a start} := by
  simp [circularSegment]

/-- Every circular segment in `a` is contained in `Finset.univ.map a`. -/
theorem circularSegment_subset_map_univ {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    (a : ZMod k ↪ α) (start : ZMod k) (len : ℕ) :
    circularSegment a start len ⊆ Finset.univ.map a := by
  intro x hx
  obtain ⟨t, -, rfl⟩ := mem_circularSegment.1 hx
  exact Finset.mem_map_of_mem a (Finset.mem_univ _)

/-- When `len ≤ k`, `circularSegment a start len` has exact cardinality `len`. -/
theorem card_circularSegment_of_le {α : Type*} [DecidableEq α] {k : ℕ}
    (a : ZMod k ↪ α) (start : ZMod k) {len : ℕ} (hlen : len ≤ k) :
    (circularSegment a start len).card = len := by
  rw [circularSegment, Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ heq
  have ht₁_lt : t₁ < k := Nat.lt_of_lt_of_le (Finset.mem_range.1 ht₁) hlen
  have ht₂_lt : t₂ < k := Nat.lt_of_lt_of_le (Finset.mem_range.1 ht₂) hlen
  have hval := congrArg ZMod.val (add_left_cancel (a.injective heq))
  rwa [ZMod.val_natCast_of_lt ht₁_lt, ZMod.val_natCast_of_lt ht₂_lt] at hval

/-- The bipartite `3`-uniform hypergraph `H(A, B)` associated to two `ZMod k`-indexed vertex
embeddings `a, b : ZMod k ↪ α`, consisting of all triples `{a i, a j, b (i + j)}` and
`{a i, a j, b (i + j + 1)}` with `i ≠ j` in `ZMod k`. -/
def bipHypergraph {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k] (a b : ZMod k ↪ α) :
    Finset (Finset α) :=
  (Finset.univ : Finset (ZMod k)).offDiag.image
      (fun p ↦ ({a p.1, a p.2, b (p.1 + p.2)} : Finset α)) ∪
    (Finset.univ : Finset (ZMod k)).offDiag.image
      (fun p ↦ ({a p.1, a p.2, b (p.1 + p.2 + 1)} : Finset α))

/-- Unfolding characterization of `bipHypergraph`. -/
theorem bipHypergraph_def {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k] (a b : ZMod k ↪ α) :
    bipHypergraph a b =
      (Finset.univ : Finset (ZMod k)).offDiag.image
          (fun p ↦ ({a p.1, a p.2, b (p.1 + p.2)} : Finset α)) ∪
        (Finset.univ : Finset (ZMod k)).offDiag.image
          (fun p ↦ ({a p.1, a p.2, b (p.1 + p.2 + 1)} : Finset α)) := by
  rfl

/-- Membership characterization for `bipHypergraph a b`. -/
@[simp, grind =]
theorem mem_bipHypergraph {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k] {a b : ZMod k ↪ α}
    {e : Finset α} :
    e ∈ bipHypergraph a b ↔
      ∃ i j : ZMod k, i ≠ j ∧ (e = {a i, a j, b (i + j)} ∨ e = {a i, a j, b (i + j + 1)}) := by
  simp only [bipHypergraph, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ,
    true_and, Prod.exists]
  exact ⟨fun h ↦ h.elim (fun ⟨i, j, hij, he⟩ ↦ ⟨i, j, hij, Or.inl he.symm⟩)
      (fun ⟨i, j, hij, he⟩ ↦ ⟨i, j, hij, Or.inr he.symm⟩),
    fun ⟨i, j, hij, h⟩ ↦ h.elim (fun he ↦ Or.inl ⟨i, j, hij, he.symm⟩)
      (fun he ↦ Or.inr ⟨i, j, hij, he.symm⟩)⟩

private lemma exists_triple_of_mem_bipHypergraph {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} {e : Finset α} (he : e ∈ bipHypergraph a b) :
    ∃ i j s : ZMod k, i ≠ j ∧ e = {a i, a j, b s} := by
  obtain ⟨i, j, hij, rfl | rfl⟩ := mem_bipHypergraph.1 he
  · exact ⟨i, j, i + j, hij, rfl⟩
  · exact ⟨i, j, i + j + 1, hij, rfl⟩

private lemma left_ne_right_of_disjoint {α : Type*} {k : ℕ} [NeZero k] {a b : ZMod k ↪ α}
    (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b)) (i s : ZMod k) :
    a i ≠ b s :=
  fun h ↦ Finset.disjoint_left.1 hAB
    (Finset.mem_map_of_mem a (Finset.mem_univ i))
    (h ▸ Finset.mem_map_of_mem b (Finset.mem_univ s))

private lemma triple_mem_powersetCard {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {i j : ZMod k} (hij : i ≠ j) (s : ZMod k) :
    ({a i, a j, b s} : Finset α) ∈
      (Finset.univ.map a ∪ Finset.univ.map b).powersetCard 3 := by
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.insert_subset_iff.2 ⟨Finset.mem_union_left _
      (Finset.mem_map_of_mem a (Finset.mem_univ i)), Finset.insert_subset_iff.2 ⟨?_, ?_⟩⟩, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_map_of_mem a (Finset.mem_univ j))
  · exact Finset.singleton_subset_iff.2
      (Finset.mem_union_right _ (Finset.mem_map_of_mem b (Finset.mem_univ s)))
  · have hai_not : a i ∉ ({a j, b s} : Finset α) := by
      simp [a.injective.ne hij, left_ne_right_of_disjoint hAB i s]
    rw [Finset.card_insert_of_notMem hai_not, Finset.card_pair (left_ne_right_of_disjoint hAB j s)]

/-- When `A = Finset.univ.map a` and `B = Finset.univ.map b` are disjoint, every edge of
`bipHypergraph a b` is a `3`-element subset of `A ∪ B`. -/
theorem bipHypergraph_subset_powersetCard {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b)) :
    bipHypergraph a b ⊆ (Finset.univ.map a ∪ Finset.univ.map b).powersetCard 3 := by
  intro e he
  obtain ⟨i, j, s, hij, rfl⟩ := exists_triple_of_mem_bipHypergraph he
  exact triple_mem_powersetCard hAB hij s

private lemma triple_eq_iff {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k] {a b : ZMod k ↪ α}
    (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {i j i' j' s s' : ZMod k} (hij : i ≠ j) :
    ({a i, a j, b s} : Finset α) = {a i', a j', b s'} ↔
      s = s' ∧ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')) := by
  constructor
  · intro heq
    have hbs_mem : b s ∈ ({a i', a j', b s'} : Finset α) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hs : s = s' := by
      rcases Finset.mem_insert.1 hbs_mem with h | h
      · exact absurd h.symm (left_ne_right_of_disjoint hAB i' s)
      · rcases Finset.mem_insert.1 h with h | h
        · exact absurd h.symm (left_ne_right_of_disjoint hAB j' s)
        · exact b.injective (Finset.mem_singleton.1 h)
    subst hs
    have hai_mem : a i ∈ ({a i', a j', b s} : Finset α) := heq ▸ Finset.mem_insert_self _ _
    have haj_mem : a j ∈ ({a i', a j', b s} : Finset α) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hai_cases : i = i' ∨ i = j' := by
      rcases Finset.mem_insert.1 hai_mem with h | h
      · exact Or.inl (a.injective h)
      · rcases Finset.mem_insert.1 h with h | h
        · exact Or.inr (a.injective h)
        · exact absurd (Finset.mem_singleton.1 h) (left_ne_right_of_disjoint hAB i s)
    have haj_cases : j = i' ∨ j = j' := by
      rcases Finset.mem_insert.1 haj_mem with h | h
      · exact Or.inl (a.injective h)
      · rcases Finset.mem_insert.1 h with h | h
        · exact Or.inr (a.injective h)
        · exact absurd (Finset.mem_singleton.1 h) (left_ne_right_of_disjoint hAB j s)
    rcases hai_cases with rfl | rfl
    · exact ⟨rfl, Or.inl ⟨rfl, haj_cases.resolve_left hij.symm⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, haj_cases.resolve_right hij.symm⟩⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · ext x; simp [or_left_comm]

private lemma two_mul_card_offDiag_image_eq {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    (f : ZMod k → ZMod k → ZMod k) (hf : ∀ i j, f i j = f j i) :
    2 * ((Finset.univ : Finset (ZMod k)).offDiag.image
      (fun p ↦ ({a p.1, a p.2, b (f p.1 p.2)} : Finset α))).card = k * (k - 1) := by
  let S := (Finset.univ : Finset (ZMod k)).offDiag
  let g : ZMod k × ZMod k → Finset α := fun p ↦ {a p.1, a p.2, b (f p.1 p.2)}
  have hScard : S.card = k * (k - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, ZMod.card, Nat.mul_sub_left_distrib, mul_one]
  have hfib : ∀ e ∈ S.image g, (S.filter (fun p ↦ g p = e)).card = 2 := by
    intro e he
    obtain ⟨⟨i, j⟩, hij_mem, rfl⟩ := Finset.mem_image.1 he
    have hij : i ≠ j := (Finset.mem_offDiag.1 hij_mem).2.2
    have hset : S.filter (fun p ↦ g p = g (i, j)) = {(i, j), (j, i)} := by
      ext ⟨i', j'⟩
      simp only [S, g, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, heq⟩
        obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (triple_eq_iff hAB hij).1 heq.symm
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hij, rfl⟩
        · refine ⟨hij.symm, ?_⟩
          rw [hf]
          exact (triple_eq_iff hAB hij.symm).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair (fun h ↦ hij (Prod.mk.inj h).1)]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := S) (t := S.image g) (f := g) (fun p hp ↦ Finset.mem_image_of_mem g hp)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm, hScard] at hsum
  exact hsum.symm

/-- For disjoint `k`-element sets `A = Finset.univ.map a` and `B = Finset.univ.map b` (`k ≥ 1`),
`bipHypergraph a b` has exact cardinality `k * (k - 1)`. -/
theorem card_bipHypergraph {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b)) :
    (bipHypergraph a b).card = k * (k - 1) := by
  let E₀ := (Finset.univ : Finset (ZMod k)).offDiag.image
    (fun p ↦ ({a p.1, a p.2, b (p.1 + p.2)} : Finset α))
  let E₁ := (Finset.univ : Finset (ZMod k)).offDiag.image
    (fun p ↦ ({a p.1, a p.2, b (p.1 + p.2 + 1)} : Finset α))
  have hdisj : Disjoint E₀ E₁ := by
    rw [Finset.disjoint_left]
    intro e he₀ he₁
    obtain ⟨⟨i, j⟩, hij_mem, rfl⟩ := Finset.mem_image.1 he₀
    obtain ⟨⟨i', j'⟩, _, heq⟩ := Finset.mem_image.1 he₁
    have hij : i ≠ j := (Finset.mem_offDiag.1 hij_mem).2.2
    obtain ⟨hsum, hcases⟩ := (triple_eq_iff hAB hij).1 heq.symm
    have hij_sum : i + j = i' + j' := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact add_comm _ _
    have h01 : (0 : ZMod k) = 1 :=
      add_left_cancel (by simpa [hij_sum] using hsum : (i' + j') + 0 = (i' + j') + 1)
    have hi0 : i = 0 := by rw [← mul_one i, ← h01, mul_zero]
    have hj0 : j = 0 := by rw [← mul_one j, ← h01, mul_zero]
    exact hij (hi0.trans hj0.symm)
  have h₀ : 2 * E₀.card = k * (k - 1) :=
    two_mul_card_offDiag_image_eq hAB (fun i j ↦ i + j) add_comm
  have h₁ : 2 * E₁.card = k * (k - 1) :=
    two_mul_card_offDiag_image_eq hAB (fun i j ↦ i + j + 1) (fun i j ↦ by rw [add_comm i j])
  have hunion : (bipHypergraph a b).card = E₀.card + E₁.card :=
    Finset.card_union_of_disjoint hdisj
  omega

end Definitions

/-! ### Homomorphisms and adjacency rules for `linkGraph` on `bipHypergraph` -/

section LinkGraphHelpers

/-- Inclusion of ground sets `V₁ ⊆ V₂` and hyperedge families `E₁ ⊆ E₂` induces a graph
homomorphism `linkGraph V₁ E₁ X →g linkGraph V₂ E₂ X`. -/
def linkGraphHomOfSubset {α : Type*} [DecidableEq α] {V₁ V₂ : Finset α}
    {E₁ E₂ : Finset (Finset α)} (hV : V₁ ⊆ V₂) (hE : E₁ ⊆ E₂) (X : Finset α) :
    linkGraph V₁ E₁ X →g linkGraph V₂ E₂ X where
  toFun v := ⟨v.1, Finset.mem_sdiff.2 ⟨hV (Finset.mem_sdiff.1 v.2).1, (Finset.mem_sdiff.1 v.2).2⟩⟩
  map_rel' := by
    intro y z hadj
    rw [linkGraph_adj] at hadj ⊢
    exact ⟨hadj.1, let ⟨x, hx, he⟩ := hadj.2; ⟨x, hx, hE he⟩⟩

@[simp, grind =]
theorem coe_linkGraphHomOfSubset_apply {α : Type*} [DecidableEq α] {V₁ V₂ : Finset α}
    {E₁ E₂ : Finset (Finset α)} (hV : V₁ ⊆ V₂) (hE : E₁ ⊆ E₂) (X : Finset α)
    (v : ↥(V₁ \ X)) : ((linkGraphHomOfSubset hV hE X v : ↥(V₂ \ X)) : α) = v := by
  rfl

/-- Reachability in `linkGraph V₁ E₁ X` lifts along `V₁ ⊆ V₂` and `E₁ ⊆ E₂`. -/
theorem linkGraph_reachable_of_subset {α : Type*} [DecidableEq α] {V₁ V₂ : Finset α}
    {E₁ E₂ : Finset (Finset α)} (hV : V₁ ⊆ V₂) (hE : E₁ ⊆ E₂) {X : Finset α} {u v : α}
    (hu₁ : u ∈ V₁ \ X) (hv₁ : v ∈ V₁ \ X) (hu₂ : u ∈ V₂ \ X) (hv₂ : v ∈ V₂ \ X)
    (hr : (linkGraph V₁ E₁ X).Reachable ⟨u, hu₁⟩ ⟨v, hv₁⟩) :
    (linkGraph V₂ E₂ X).Reachable ⟨u, hu₂⟩ ⟨v, hv₂⟩ :=
  hr.map (linkGraphHomOfSubset hV hE X)

private lemma mem_union_sdiff_left {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    (a b : ZMod k ↪ α) {X : Finset α} {i : ZMod k} (hi : a i ∉ X) :
    a i ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X :=
  Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (Finset.mem_map_of_mem a (Finset.mem_univ i)), hi⟩

private lemma mem_union_sdiff_right {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    (a b : ZMod k ↪ α) {X : Finset α} {s : ZMod k} (hs : b s ∉ X) :
    b s ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X :=
  Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (Finset.mem_map_of_mem b (Finset.mem_univ s)), hs⟩

private lemma insert_right_triple_eq {α : Type*} [DecidableEq α] (x y z : α) :
    ({z, x, y} : Finset α) = {x, y, z} := by
  ext w; simp [or_left_comm, or_comm]

/-- In `linkGraph (A ∪ B) (bipHypergraph a b) X`, distinct indices `i ≠ j` with `b (i + j) ∈ X`
yield an edge between `a i` and `a j`. -/
theorem bipHypergraph_adj_left_left_of_sum {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} {X : Finset α} {i j : ZMod k} (hij : i ≠ j) (hb : b (i + j) ∈ X)
    (hai : a i ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X)
    (haj : a j ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Adj
      ⟨a i, hai⟩ ⟨a j, haj⟩ := by
  rw [linkGraph_adj]
  refine ⟨a.injective.ne hij, b (i + j), hb, ?_⟩
  rw [insert_right_triple_eq]
  exact mem_bipHypergraph.2 ⟨i, j, hij, Or.inl rfl⟩

/-- In `linkGraph (A ∪ B) (bipHypergraph a b) X`, distinct indices `i ≠ j` with
`b (i + j + 1) ∈ X` yield an edge between `a i` and `a j`. -/
theorem bipHypergraph_adj_left_left_of_sum_add_one {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} {X : Finset α} {i j : ZMod k} (hij : i ≠ j) (hb : b (i + j + 1) ∈ X)
    (hai : a i ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X)
    (haj : a j ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Adj
      ⟨a i, hai⟩ ⟨a j, haj⟩ := by
  rw [linkGraph_adj]
  refine ⟨a.injective.ne hij, b (i + j + 1), hb, ?_⟩
  rw [insert_right_triple_eq]
  exact mem_bipHypergraph.2 ⟨i, j, hij, Or.inr rfl⟩

/-- In `linkGraph (A ∪ B) (bipHypergraph a b) X`, when `A` and `B` are disjoint, `i ≠ j`, and
`a i ∈ X`, `a j` is adjacent to `b (i + j)`. -/
theorem bipHypergraph_adj_left_right_of_sum {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α} {i j : ZMod k} (hij : i ≠ j) (hai : a i ∈ X)
    (haj : a j ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X)
    (hb : b (i + j) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Adj
      ⟨a j, haj⟩ ⟨b (i + j), hb⟩ := by
  rw [linkGraph_adj]
  exact ⟨left_ne_right_of_disjoint hAB j (i + j),
    a i, hai, mem_bipHypergraph.2 ⟨i, j, hij, Or.inl rfl⟩⟩

/-- In `linkGraph (A ∪ B) (bipHypergraph a b) X`, when `A` and `B` are disjoint, `i ≠ j`, and
`a i ∈ X`, `a j` is adjacent to `b (i + j + 1)`. -/
theorem bipHypergraph_adj_left_right_of_sum_add_one {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α} {i j : ZMod k} (hij : i ≠ j) (hai : a i ∈ X)
    (haj : a j ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X)
    (hb : b (i + j + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Adj
      ⟨a j, haj⟩ ⟨b (i + j + 1), hb⟩ := by
  rw [linkGraph_adj]
  exact ⟨left_ne_right_of_disjoint hAB j (i + j + 1),
    a i, hai, mem_bipHypergraph.2 ⟨i, j, hij, Or.inr rfl⟩⟩

private lemma mem_right_eq_of_mem_triple {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {y : α} (hyB : y ∈ Finset.univ.map b) {i j s : ZMod k}
    (hmem : y ∈ ({a i, a j, b s} : Finset α)) : y = b s := by
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · exact absurd hyB (Finset.disjoint_left.1 hAB (Finset.mem_map_of_mem a (Finset.mem_univ i)))
  · rcases Finset.mem_insert.1 hmem with rfl | hmem
    · exact absurd hyB (Finset.disjoint_left.1 hAB (Finset.mem_map_of_mem a (Finset.mem_univ j)))
    · exact Finset.mem_singleton.1 hmem

/-- Because every edge of `bipHypergraph a b` contains only one vertex of `B`, no two vertices of
`B \ X` are adjacent in `linkGraph (A ∪ B) (bipHypergraph a b) X`. -/
theorem bipHypergraph_not_adj_right_right {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α} {y z : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)}
    (hy : (y : α) ∈ Finset.univ.map b) (hz : (z : α) ∈ Finset.univ.map b) :
    ¬ (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Adj y z := by
  rw [linkGraph_adj]
  rintro ⟨hne, x, -, he⟩
  obtain ⟨i, j, s, -, heq⟩ := exists_triple_of_mem_bipHypergraph he
  have hy_mem : (y : α) ∈ ({a i, a j, b s} : Finset α) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hz_mem : (z : α) ∈ ({a i, a j, b s} : Finset α) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact hne ((mem_right_eq_of_mem_triple hAB hy hy_mem).trans
    (mem_right_eq_of_mem_triple hAB hz hz_mem).symm)

end LinkGraphHelpers

/-! ### Connectedness of the subgraph induced on `A \ X` -/

section InducedOnLeft

/-- When `(B ∩ X).Nonempty` and `A ∩ X = ∅`, the subgraph of
`linkGraph (A ∪ B) (bipHypergraph a b) X` induced on `A` is connected. -/
theorem bipHypergraph_induce_left_connected_of_disjoint {α : Type*} [DecidableEq α] {k : ℕ}
    [NeZero k] {a b : ZMod k ↪ α} {X : Finset α}
    (hBX : (Finset.univ.map b ∩ X).Nonempty) (hAX : Finset.univ.map a ∩ X = ∅) :
    ((linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).induce
      {v : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X) |
        (v : α) ∈ Finset.univ.map a}).Connected := by
  let G := linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X
  let S : Set ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X) :=
    {v | (v : α) ∈ Finset.univ.map a}
  have ha_notMem : ∀ j : ZMod k, a j ∉ X := fun j hjX ↦ by
    have hmem : a j ∈ Finset.univ.map a ∩ X :=
      Finset.mem_inter.2 ⟨Finset.mem_map_of_mem a (Finset.mem_univ j), hjX⟩
    rw [hAX] at hmem
    exact Finset.notMem_empty _ hmem
  let u : ZMod k → ↥S := fun j ↦
    ⟨⟨a j, mem_union_sdiff_left a b (ha_notMem j)⟩, Finset.mem_map_of_mem a (Finset.mem_univ j)⟩
  obtain ⟨x, hxBX⟩ := hBX
  obtain ⟨hxB, hxX⟩ := Finset.mem_inter.1 hxBX
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_map.1 hxB
  have hsum_reach : ∀ p q : ZMod k, p + q = i₀ → (G.induce S).Reachable (u p) (u q) := by
    intro p q hpq
    by_cases heq : p = q
    · subst heq; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2
        (bipHypergraph_adj_left_left_of_sum heq (hpq.symm ▸ hxX) _ _))
  have hsum1_reach : ∀ p q : ZMod k, p + q + 1 = i₀ → (G.induce S).Reachable (u p) (u q) := by
    intro p q hpq
    by_cases heq : p = q
    · subst heq; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2
        (bipHypergraph_adj_left_left_of_sum_add_one heq (hpq.symm ▸ hxX) _ _))
  have hstep : ∀ m : ZMod k, (G.induce S).Reachable (u m) (u (m + 1)) := fun m ↦
    ((hsum_reach (m + 1) (i₀ - (m + 1)) (by ring)).trans
      (hsum1_reach (i₀ - (m + 1)) m (by ring))).symm
  have hnat : ∀ n : ℕ, (G.induce S).Reachable (u 0) (u (n : ZMod k)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; exact ih.trans (hstep (n : ZMod k))
  have hall_u : ∀ j : ZMod k, (G.induce S).Reachable (u 0) (u j) := fun j ↦ by
    simpa [ZMod.natCast_zmod_val j] using hnat j.val
  refine (SimpleGraph.connected_iff _).2 ⟨fun v w ↦ ?_, ⟨u 0⟩⟩
  obtain ⟨j₁, -, hj₁⟩ := Finset.mem_map.1 v.2
  obtain ⟨j₂, -, hj₂⟩ := Finset.mem_map.1 w.2
  rw [(Subtype.ext (Subtype.ext hj₁.symm) : v = u j₁),
    (Subtype.ext (Subtype.ext hj₂.symm) : w = u j₂)]
  exact (hall_u j₁).symm.trans (hall_u j₂)

/-- When `A` and `B` are disjoint and `A ∩ X = ∅`, `linkGraph (A ∪ B) (bipHypergraph a b) X` has
no edges between `A` and `B`. -/
theorem bipHypergraph_not_adj_left_right_of_disjoint {α : Type*} [DecidableEq α] {k : ℕ}
    [NeZero k] {a b : ZMod k ↪ α}
    (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b)) {X : Finset α}
    (hAX : Finset.univ.map a ∩ X = ∅)
    {y z : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)} :
    (y : α) ∈ Finset.univ.map a → (z : α) ∈ Finset.univ.map b →
      ¬ (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Adj y z := by
  rintro - hz
  rw [linkGraph_adj]
  rintro ⟨-, x, hxX, he⟩
  obtain ⟨i, j, s, -, heq⟩ := exists_triple_of_mem_bipHypergraph he
  have hz_notX : (z : α) ∉ X := (Finset.mem_sdiff.1 z.2).2
  have hx_mem : x ∈ ({a i, a j, b s} : Finset α) := heq ▸ Finset.mem_insert_self _ _
  have hz_mem : (z : α) ∈ ({a i, a j, b s} : Finset α) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hz_eq : (z : α) = b s := mem_right_eq_of_mem_triple hAB hz hz_mem
  have hxA : x ∈ Finset.univ.map a := by
    rcases Finset.mem_insert.1 hx_mem with rfl | hx_mem
    · exact Finset.mem_map_of_mem a (Finset.mem_univ i)
    · rcases Finset.mem_insert.1 hx_mem with rfl | hx_mem
      · exact Finset.mem_map_of_mem a (Finset.mem_univ j)
      · exact absurd (hz_eq.trans (Finset.mem_singleton.1 hx_mem).symm ▸ hxX) hz_notX
  have hxAX : x ∈ Finset.univ.map a ∩ X := Finset.mem_inter.2 ⟨hxA, hxX⟩
  rw [hAX] at hxAX
  exact Finset.notMem_empty x hxAX

/-- When `B ⊆ X`, every pair of distinct vertices in `A \ X` is adjacent in
`linkGraph (A ∪ B) (bipHypergraph a b) X`, so the subgraph induced on `A \ X` is preconnected. -/
theorem bipHypergraph_induce_left_preconnected_of_subset {α : Type*} [DecidableEq α] {k : ℕ}
    [NeZero k] {a b : ZMod k ↪ α} {X : Finset α} (hBX : Finset.univ.map b ⊆ X) :
    ((linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).induce
      {v : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X) |
        (v : α) ∈ Finset.univ.map a}).Preconnected := by
  intro v w
  by_cases hvw : v = w
  · subst hvw; exact SimpleGraph.Reachable.rfl
  · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 v.2
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 w.2
    have hij : i ≠ j := fun h ↦ hvw (Subtype.ext (Subtype.ext (hi.symm.trans (h ▸ hj))))
    have hbX : b (i + j) ∈ X := hBX (Finset.mem_map_of_mem b (Finset.mem_univ (i + j)))
    refine SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2 ?_)
    have hv_eq : v.1 = ⟨a i, hi ▸ v.1.2⟩ := Subtype.ext hi.symm
    have hw_eq : w.1 = ⟨a j, hj ▸ w.1.2⟩ := Subtype.ext hj.symm
    rw [hv_eq, hw_eq]
    exact bipHypergraph_adj_left_left_of_sum hij hbX _ _

/-- When `B ⊆ X` and `(A \ X).Nonempty`, the subgraph of `linkGraph (A ∪ B) (bipHypergraph a b) X`
induced on `A \ X` is connected. -/
theorem bipHypergraph_induce_left_connected_of_subset {α : Type*} [DecidableEq α] {k : ℕ}
    [NeZero k] {a b : ZMod k ↪ α} {X : Finset α} (hBX : Finset.univ.map b ⊆ X)
    (hAnX : (Finset.univ.map a \ X).Nonempty) :
    ((linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).induce
      {v : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X) |
        (v : α) ∈ Finset.univ.map a}).Connected := by
  obtain ⟨y, hy⟩ := hAnX
  obtain ⟨hyA, hyX⟩ := Finset.mem_sdiff.1 hy
  have hy_mem : y ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X :=
    Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hyA, hyX⟩
  exact (SimpleGraph.connected_iff _).2
    ⟨bipHypergraph_induce_left_preconnected_of_subset hBX, ⟨⟨⟨y, hy_mem⟩, hyA⟩⟩⟩

/-- When `B ⊆ X` and `(A \ X).Nonempty`, the entire link graph
`linkGraph (A ∪ B) (bipHypergraph a b) X` is connected. -/
theorem bipHypergraph_connected_of_right_subset {α : Type*} [DecidableEq α] {k : ℕ}
    [NeZero k] {a b : ZMod k ↪ α} {X : Finset α} (hBX : Finset.univ.map b ⊆ X)
    (hAnX : (Finset.univ.map a \ X).Nonempty) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Connected := by
  have hpre_ind := bipHypergraph_induce_left_preconnected_of_subset (a := a) hBX
  have hmemA : ∀ v : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X),
      (v : α) ∈ Finset.univ.map a := fun v ↦
    (Finset.mem_union.1 (Finset.mem_sdiff.1 v.2).1).resolve_right
      fun hvB ↦ (Finset.mem_sdiff.1 v.2).2 (hBX hvB)
  obtain ⟨y, hy⟩ := hAnX
  obtain ⟨hyA, hyX⟩ := Finset.mem_sdiff.1 hy
  refine (SimpleGraph.connected_iff _).2
    ⟨fun v w ↦ (hpre_ind ⟨v, hmemA v⟩ ⟨w, hmemA w⟩).map
      (SimpleGraph.Embedding.induce
        {z : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X) |
          (z : α) ∈ Finset.univ.map a}).toHom,
      ⟨⟨y, Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hyA, hyX⟩⟩⟩⟩

/-- Unified connectedness criterion for the subgraph of `linkGraph (A ∪ B) (bipHypergraph a b) X`
induced on `A \ X`: whenever `(B ∩ X).Nonempty`, `(A \ X).Nonempty`, and either `A ∩ X = ∅` or
`B ⊆ X`, the induced subgraph on `A \ X` is connected. -/
theorem bipHypergraph_induce_left_connected {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} {X : Finset α}
    (hBX : (Finset.univ.map b ∩ X).Nonempty) (hAnX : (Finset.univ.map a \ X).Nonempty)
    (hcase : Finset.univ.map a ∩ X = ∅ ∨ Finset.univ.map b ⊆ X) :
    ((linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).induce
      {v : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X) |
        (v : α) ∈ Finset.univ.map a}).Connected :=
  hcase.elim (bipHypergraph_induce_left_connected_of_disjoint hBX)
    (fun hBsub ↦ bipHypergraph_induce_left_connected_of_subset hBsub hAnX)

/-- Any two vertices in `A \ X` are reachable in `linkGraph (A ∪ B) (bipHypergraph a b) X` whenever
the subgraph induced on `A \ X` is preconnected. -/
theorem bipHypergraph_reachable_of_induce_left_preconnected {α : Type*} [DecidableEq α] {k : ℕ}
    [NeZero k] {a b : ZMod k ↪ α} {X : Finset α}
    (hpre : ((linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).induce
      {v : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X) |
        (v : α) ∈ Finset.univ.map a}).Preconnected)
    {y z : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)}
    (hy : (y : α) ∈ Finset.univ.map a) (hz : (z : α) ∈ Finset.univ.map a) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable y z :=
  (hpre ⟨y, hy⟩ ⟨z, hz⟩).map
    (SimpleGraph.Embedding.induce
      {v : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X) |
        (v : α) ∈ Finset.univ.map a}).toHom

end InducedOnLeft

/-! ### Component structure of `G_{H(A, B)}(X)` when `A` meets both `X` and `A \ X` -/

section ComponentStructure

private lemma exists_maximal_segment_of_notMem {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a : ZMod k ↪ α} {X : Finset α} (hAX : (Finset.univ.map a ∩ X).Nonempty)
    {i : ZMod k} (hi : a i ∉ X) :
    ∃ (j : ZMod k) (m t₀ : ℕ), 1 ≤ m ∧ m < k ∧ 1 ≤ t₀ ∧ t₀ ≤ m ∧
      j + (t₀ : ZMod k) = i ∧ a j ∈ X ∧ a (j + (m : ZMod k) + 1) ∈ X ∧
      ∀ t, 1 ≤ t → t ≤ m → a (j + (t : ZMod k)) ∉ X := by
  classical
  obtain ⟨x, hxAX⟩ := hAX
  obtain ⟨hxA, hxX⟩ := Finset.mem_inter.1 hxAX
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_map.1 hxA
  have hex_back : ∃ d : ℕ, a (i - (d : ZMod k)) ∈ X :=
    ⟨(i - i₀).val, by rw [ZMod.natCast_zmod_val, sub_sub_cancel]; exact hxX⟩
  let t₀ := Nat.find hex_back
  have ht₀_spec : a (i - (t₀ : ZMod k)) ∈ X := Nat.find_spec hex_back
  have ht₀_pos : 1 ≤ t₀ := Nat.one_le_iff_ne_zero.2 fun h0 ↦ hi (by simpa [t₀, h0] using ht₀_spec)
  let j : ZMod k := i - (t₀ : ZMod k)
  have hjX : a j ∈ X := ht₀_spec
  have hj_prefix : ∀ t, 1 ≤ t → t ≤ t₀ → a (j + (t : ZMod k)) ∉ X := by
    intro t _ htt₀
    have heq : j + (t : ZMod k) = i - ((t₀ - t : ℕ) : ZMod k) := by
      rw [Nat.cast_sub htt₀]; dsimp only [j]; ring
    rw [heq]
    exact Nat.find_min hex_back (by omega)
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hex_fwd : ∃ d : ℕ, 1 ≤ d ∧ a (j + (d : ZMod k)) ∈ X :=
    ⟨k, hk_pos, by simpa [ZMod.natCast_self] using hjX⟩
  let n₀ := Nat.find hex_fwd
  have hn₀_spec := Nat.find_spec hex_fwd
  have hn₀_le_k : n₀ ≤ k :=
    Nat.find_min' hex_fwd ⟨hk_pos, by simpa [ZMod.natCast_self] using hjX⟩
  have ht₀_lt_n₀ : t₀ < n₀ := by
    by_contra! hle
    exact hj_prefix n₀ hn₀_spec.1 hle hn₀_spec.2
  let m := n₀ - 1
  have hm_succ : m + 1 = n₀ := by omega
  refine ⟨j, m, t₀, by omega, by omega, ht₀_pos, by omega, sub_add_cancel i _, hjX, ?_, ?_⟩
  · have hcast : j + (m : ZMod k) + 1 = j + (n₀ : ZMod k) := by
      rw [← hm_succ, Nat.cast_add, Nat.cast_one, add_assoc]
    exact hcast ▸ hn₀_spec.2
  · exact fun t ht₁ htm htX ↦ Nat.find_min hex_fwd (by omega : t < n₀) ⟨ht₁, htX⟩

private lemma initial_reachable {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α} {j₁ j₂ : ZMod k} (hj₁ : a j₁ ∈ X) (hj₂ : a j₂ ∈ X)
    (ha₁ : a (j₁ + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X)
    (ha₂ : a (j₂ + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
      ⟨a (j₁ + 1), ha₁⟩ ⟨a (j₂ + 1), ha₂⟩ := by
  by_cases h12 : j₁ + 1 = j₂ + 1
  · rw [(Subtype.ext (congrArg a h12) :
      (⟨a (j₁ + 1), ha₁⟩ : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) = ⟨a (j₂ + 1), ha₂⟩)]
  · let s : ZMod k := j₁ + j₂ + 2
    by_cases hbs : b s ∈ X
    · have hs : (j₁ + 1) + (j₂ + 1) = s := by dsimp only [s]; ring
      exact (bipHypergraph_adj_left_left_of_sum h12 (hs.symm ▸ hbs) ha₁ ha₂).reachable
    · have hbs_mem := mem_union_sdiff_right a b hbs
      have hne₁ : j₁ ≠ j₂ + 1 := fun h ↦ (Finset.mem_sdiff.1 ha₂).2 (h ▸ hj₁)
      have hne₂ : j₂ ≠ j₁ + 1 := fun h ↦ (Finset.mem_sdiff.1 ha₁).2 (h ▸ hj₂)
      have hs₁ : j₁ + (j₂ + 1) + 1 = s := by dsimp only [s]; ring
      have hs₂ : j₂ + (j₁ + 1) + 1 = s := by dsimp only [s]; ring
      have hadj₁ := bipHypergraph_adj_left_right_of_sum_add_one hAB hne₂ hj₂ ha₁
        (by rwa [hs₂])
      have hadj₂ := bipHypergraph_adj_left_right_of_sum_add_one hAB hne₁ hj₁ ha₂
        (by rwa [hs₁])
      have hbs_eq : (⟨b (j₂ + (j₁ + 1) + 1), by rwa [hs₂]⟩ :
          ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) =
          ⟨b (j₁ + (j₂ + 1) + 1), by rwa [hs₁]⟩ :=
        Subtype.ext (congrArg b (hs₂.trans hs₁.symm))
      exact hadj₁.reachable.trans (by rw [hbs_eq]; exact hadj₂.symm.reachable)

private lemma terminal_reachable {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α} {ℓ₁ ℓ₂ : ZMod k} (hℓ₁ : a ℓ₁ ∈ X) (hℓ₂ : a ℓ₂ ∈ X)
    (ha₁ : a (ℓ₁ - 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X)
    (ha₂ : a (ℓ₂ - 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
      ⟨a (ℓ₁ - 1), ha₁⟩ ⟨a (ℓ₂ - 1), ha₂⟩ := by
  by_cases h12 : ℓ₁ - 1 = ℓ₂ - 1
  · rw [(Subtype.ext (congrArg a h12) :
      (⟨a (ℓ₁ - 1), ha₁⟩ : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) = ⟨a (ℓ₂ - 1), ha₂⟩)]
  · let s : ZMod k := ℓ₁ + ℓ₂ - 1
    by_cases hbs : b s ∈ X
    · have hs : (ℓ₁ - 1) + (ℓ₂ - 1) + 1 = s := by dsimp only [s]; ring
      exact (bipHypergraph_adj_left_left_of_sum_add_one h12 (hs.symm ▸ hbs) ha₁ ha₂).reachable
    · have hbs_mem := mem_union_sdiff_right a b hbs
      have hne₁ : ℓ₁ ≠ ℓ₂ - 1 := fun h ↦ (Finset.mem_sdiff.1 ha₂).2 (h ▸ hℓ₁)
      have hne₂ : ℓ₂ ≠ ℓ₁ - 1 := fun h ↦ (Finset.mem_sdiff.1 ha₁).2 (h ▸ hℓ₂)
      have hs₁ : ℓ₁ + (ℓ₂ - 1) = s := by dsimp only [s]; ring
      have hs₂ : ℓ₂ + (ℓ₁ - 1) = s := by dsimp only [s]; ring
      have hadj₁ := bipHypergraph_adj_left_right_of_sum hAB hne₂ hℓ₂ ha₁ (by rwa [hs₂])
      have hadj₂ := bipHypergraph_adj_left_right_of_sum hAB hne₁ hℓ₁ ha₂ (by rwa [hs₁])
      have hbs_eq : (⟨b (ℓ₂ + (ℓ₁ - 1)), by rwa [hs₂]⟩ :
          ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) =
          ⟨b (ℓ₁ + (ℓ₂ - 1)), by rwa [hs₁]⟩ :=
        Subtype.ext (congrArg b (hs₂.trans hs₁.symm))
      exact hadj₁.reachable.trans (by rw [hbs_eq]; exact hadj₂.symm.reachable)

private lemma segment_step_reachable {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α} {j : ZMod k} (hj : a j ∈ X) {t : ℕ}
    (ht : a (j + (t : ZMod k)) ∉ X) (ht1 : a (j + ((t + 1 : ℕ) : ZMod k)) ∉ X)
    (hb : b (2 * j + (t : ZMod k) + 1) ∉ X) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
      ⟨a (j + (t : ZMod k)), mem_union_sdiff_left a b ht⟩
      ⟨a (j + ((t + 1 : ℕ) : ZMod k)), mem_union_sdiff_left a b ht1⟩ := by
  have hne₁ : j ≠ j + (t : ZMod k) := fun h ↦ ht (h ▸ hj)
  have hne₂ : j ≠ j + ((t + 1 : ℕ) : ZMod k) := fun h ↦ ht1 (h ▸ hj)
  have hs₁ : j + (j + (t : ZMod k)) + 1 = 2 * j + (t : ZMod k) + 1 := by ring
  have hs₂ : j + (j + ((t + 1 : ℕ) : ZMod k)) = 2 * j + (t : ZMod k) + 1 := by push_cast; ring
  have hb_mem := mem_union_sdiff_right a b hb
  have hadj₁ := bipHypergraph_adj_left_right_of_sum_add_one hAB hne₁ hj
    (mem_union_sdiff_left a b ht) (by rwa [hs₁])
  have hadj₂ := bipHypergraph_adj_left_right_of_sum hAB hne₂ hj
    (mem_union_sdiff_left a b ht1) (by rwa [hs₂])
  have hb_eq : (⟨b (j + (j + (t : ZMod k)) + 1), by rwa [hs₁]⟩ :
      ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) =
      ⟨b (j + (j + ((t + 1 : ℕ) : ZMod k))), by rwa [hs₂]⟩ :=
    Subtype.ext (congrArg b (hs₁.trans hs₂.symm))
  exact hadj₁.reachable.trans (by rw [hb_eq]; exact hadj₂.symm.reachable)

private lemma segment_interval_reachable {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α} {j : ZMod k} (hj : a j ∈ X) {m t₁ t₂ : ℕ}
    (hseg : ∀ t, 1 ≤ t → t ≤ m → a (j + (t : ZMod k)) ∉ X)
    (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ m)
    (hnocut : ∀ u, t₁ ≤ u → u < t₂ → b (2 * j + (u : ZMod k) + 1) ∉ X) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
      ⟨a (j + (t₁ : ZMod k)), mem_union_sdiff_left a b (hseg t₁ ht₁ (ht₁₂.trans ht₂))⟩
      ⟨a (j + (t₂ : ZMod k)), mem_union_sdiff_left a b (hseg t₂ (ht₁.trans ht₁₂) ht₂)⟩ := by
  induction t₂ with
  | zero => omega
  | succ u ih =>
    by_cases heq : t₁ = u + 1
    · subst heq; exact SimpleGraph.Reachable.rfl
    · have hle : t₁ ≤ u := by omega
      have hu_le : u ≤ m := by omega
      exact (ih hle hu_le fun v hv₁ hv₂ ↦ hnocut v hv₁ (Nat.lt_succ_of_lt hv₂)).trans
        (segment_step_reachable hAB hj (hseg u (ht₁.trans hle) hu_le)
          (hseg (u + 1) (by omega) ht₂) (hnocut u hle (Nat.lt_succ_self u)))

private lemma segment_cut_reachable_first {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} {X : Finset α} {j : ZMod k} {r : ℕ}
    (hr₁ : 1 ≤ r) (hr_lt : r < k) (ha₁ : a (j + 1) ∉ X) (har : a (j + (r : ZMod k)) ∉ X)
    (hb : b (2 * j + (r : ZMod k) + 1) ∈ X) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
      ⟨a (j + 1), mem_union_sdiff_left a b ha₁⟩
      ⟨a (j + (r : ZMod k)), mem_union_sdiff_left a b har⟩ := by
  by_cases hr_eq : r = 1
  · subst hr_eq
    have hsub : (⟨a (j + 1), mem_union_sdiff_left a b ha₁⟩ :
        ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) =
        ⟨a (j + ((1 : ℕ) : ZMod k)), mem_union_sdiff_left a b har⟩ := by ext; simp
    rw [hsub]
  · have h1_lt : 1 < k := by omega
    have hne : j + 1 ≠ j + (r : ZMod k) := by
      intro heq
      have hval := congrArg ZMod.val (by simpa using add_left_cancel heq :
        ((1 : ℕ) : ZMod k) = (r : ZMod k))
      rw [ZMod.val_natCast_of_lt h1_lt, ZMod.val_natCast_of_lt hr_lt] at hval
      omega
    have hsum : (j + 1) + (j + (r : ZMod k)) = 2 * j + (r : ZMod k) + 1 := by ring
    exact (bipHypergraph_adj_left_left_of_sum hne (by rwa [hsum]) _ _).reachable

private lemma segment_elem_reachable_first_or_last {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α} {j : ZMod k} {m t : ℕ} (hm_lt : m < k) (hj : a j ∈ X)
    (hseg : ∀ u, 1 ≤ u → u ≤ m → a (j + (u : ZMod k)) ∉ X)
    (ht₁ : 1 ≤ t) (htm : t ≤ m) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
        ⟨a (j + 1), mem_union_sdiff_left a b (by simpa using hseg 1 le_rfl (ht₁.trans htm))⟩
        ⟨a (j + (t : ZMod k)), mem_union_sdiff_left a b (hseg t ht₁ htm)⟩ ∨
      (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
        ⟨a (j + (m : ZMod k)), mem_union_sdiff_left a b (hseg m (ht₁.trans htm) le_rfl)⟩
        ⟨a (j + (t : ZMod k)), mem_union_sdiff_left a b (hseg t ht₁ htm)⟩ := by
  let cuts := (Finset.Icc t (m - 1)).filter (fun r : ℕ ↦ b (2 * j + (r : ZMod k) + 1) ∈ X)
  by_cases hcuts : cuts.Nonempty
  · left
    let r₀ := cuts.min' hcuts
    obtain ⟨hr₀_Icc, hr₀_X⟩ := Finset.mem_filter.1 (Finset.min'_mem cuts hcuts)
    obtain ⟨ht_le_r₀, hr₀_le⟩ := Finset.mem_Icc.1 hr₀_Icc
    have hr₀_le_m : r₀ ≤ m := by omega
    have hnocut : ∀ u, t ≤ u → u < r₀ → b (2 * j + (u : ZMod k) + 1) ∉ X := fun u htu hur₀ huX ↦
      hur₀.not_ge (Finset.min'_le cuts u
        (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨htu, by omega⟩, huX⟩))
    exact (segment_cut_reachable_first (ht₁.trans ht_le_r₀) (by omega)
      (by simpa using hseg 1 le_rfl (ht₁.trans htm))
      (hseg r₀ (ht₁.trans ht_le_r₀) hr₀_le_m) hr₀_X).trans
      (segment_interval_reachable hAB hj hseg ht₁ ht_le_r₀ hr₀_le_m hnocut).symm
  · right
    rw [Finset.not_nonempty_iff_eq_empty] at hcuts
    have hnocut : ∀ u, t ≤ u → u < m → b (2 * j + (u : ZMod k) + 1) ∉ X := by
      intro u htu hum huX
      have hu_mem : u ∈ cuts := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨htu, by omega⟩, huX⟩
      rw [hcuts] at hu_mem
      exact Finset.notMem_empty u hu_mem
    exact (segment_interval_reachable hAB hj hseg ht₁ htm le_rfl hnocut).symm

/-- When `(A ∩ X).Nonempty` and `(A \ X).Nonempty`, every vertex in `B \ X` is adjacent in
`linkGraph (A ∪ B) (bipHypergraph a b) X` to at least one vertex in `A \ X`. -/
theorem bipHypergraph_exists_adj_left_of_right_notMem {α : Type*} [DecidableEq α] {k : ℕ}
    [NeZero k] {a b : ZMod k ↪ α}
    (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b)) {X : Finset α}
    (hAX : (Finset.univ.map a ∩ X).Nonempty) (hAnX : (Finset.univ.map a \ X).Nonempty)
    {s : ZMod k} (hbs : b s ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X) :
    ∃ (i : ZMod k) (hai : a i ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X),
      (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Adj
        ⟨a i, hai⟩ ⟨b s, hbs⟩ := by
  by_contra! hno
  have hsum_mem : ∀ p q : ZMod k, a p ∈ X → p + q = s → a q ∈ X := by
    intro p q hpX hpq
    by_contra hqX
    have hpq_ne : p ≠ q := fun h ↦ hqX (h ▸ hpX)
    have hq_mem := mem_union_sdiff_left a b hqX
    have hadj := bipHypergraph_adj_left_right_of_sum hAB hpq_ne hpX hq_mem (by rwa [hpq])
    have hb_eq : (⟨b (p + q), by rwa [hpq]⟩ :
        ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) = ⟨b s, hbs⟩ :=
      Subtype.ext (congrArg b hpq)
    rw [hb_eq] at hadj
    exact hno q hq_mem hadj
  have hsum1_mem : ∀ p q : ZMod k, a p ∈ X → p + q + 1 = s → a q ∈ X := by
    intro p q hpX hpq
    by_contra hqX
    have hpq_ne : p ≠ q := fun h ↦ hqX (h ▸ hpX)
    have hq_mem := mem_union_sdiff_left a b hqX
    have hadj := bipHypergraph_adj_left_right_of_sum_add_one hAB hpq_ne hpX hq_mem (by rwa [hpq])
    have hb_eq : (⟨b (p + q + 1), by rwa [hpq]⟩ :
        ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) = ⟨b s, hbs⟩ :=
      Subtype.ext (congrArg b hpq)
    rw [hb_eq] at hadj
    exact hno q hq_mem hadj
  have hstep : ∀ p : ZMod k, a p ∈ X → a (p - 1) ∈ X := fun p hpX ↦
    hsum1_mem (s - p) (p - 1) (hsum_mem p (s - p) hpX (by ring)) (by ring)
  obtain ⟨x, hxAX⟩ := hAX
  obtain ⟨hxA, hxX⟩ := Finset.mem_inter.1 hxAX
  obtain ⟨j₀, -, rfl⟩ := Finset.mem_map.1 hxA
  have hnat : ∀ n : ℕ, a (j₀ - (n : ZMod k)) ∈ X := by
    intro n
    induction n with
    | zero => simpa using hxX
    | succ n ih =>
      have heq : j₀ - ((n + 1 : ℕ) : ZMod k) = j₀ - (n : ZMod k) - 1 := by push_cast; ring
      rw [heq]; exact hstep (j₀ - (n : ZMod k)) ih
  obtain ⟨y, hyAnX⟩ := hAnX
  obtain ⟨hyA, hyX⟩ := Finset.mem_sdiff.1 hyAnX
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hyA
  have hiX : a i ∈ X := by
    have h := hnat (j₀ - i).val
    rwa [ZMod.natCast_zmod_val, sub_sub_cancel] at h
  exact hyX hiX

private lemma reachable_initial_or_terminal {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α} {j₀ ℓ₀ : ZMod k} (hj₀ : a j₀ ∈ X) (hℓ₀ : a ℓ₀ ∈ X)
    (ha_init : a (j₀ + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X)
    (ha_term : a (ℓ₀ - 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X)
    (w : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
        ⟨a (j₀ + 1), ha_init⟩ w ∨
      (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
        ⟨a (ℓ₀ - 1), ha_term⟩ w := by
  have hAX : (Finset.univ.map a ∩ X).Nonempty :=
    ⟨a j₀, Finset.mem_inter.2 ⟨Finset.mem_map_of_mem a (Finset.mem_univ j₀), hj₀⟩⟩
  have hAnX : (Finset.univ.map a \ X).Nonempty :=
    ⟨a (j₀ + 1), Finset.mem_sdiff.2
      ⟨Finset.mem_map_of_mem a (Finset.mem_univ (j₀ + 1)), (Finset.mem_sdiff.1 ha_init).2⟩⟩
  have hleft : ∀ (i : ZMod k) (hai : a i ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X),
      (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
          ⟨a (j₀ + 1), ha_init⟩ ⟨a i, hai⟩ ∨
        (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
          ⟨a (ℓ₀ - 1), ha_term⟩ ⟨a i, hai⟩ := by
    intro i hai
    obtain ⟨j, m, t₀, hm₁, hmk, ht₁, htm, hjt₀, hjX, hjmX, hseg⟩ :=
      exists_maximal_segment_of_notMem hAX (Finset.mem_sdiff.1 hai).2
    have hv_eq : (⟨a (j + (t₀ : ZMod k)), mem_union_sdiff_left a b (hseg t₀ ht₁ htm)⟩ :
        ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) = ⟨a i, hai⟩ :=
      Subtype.ext (congrArg a hjt₀)
    rcases segment_elem_reachable_first_or_last hAB hmk hjX hseg ht₁ htm with hr_first | hr_last
    · left
      have r₀ := initial_reachable hAB hj₀ hjX ha_init
        (mem_union_sdiff_left a b (by simpa using hseg 1 le_rfl hm₁))
      rw [hv_eq] at hr_first
      exact r₀.trans hr_first
    · right
      let ℓ := j + (m : ZMod k) + 1
      have hℓ_sub : ℓ - 1 = j + (m : ZMod k) := add_sub_cancel_right _ 1
      have hℓ_notX : a (ℓ - 1) ∉ X := by rw [hℓ_sub]; exact hseg m hm₁ le_rfl
      have r₀ := terminal_reachable hAB hℓ₀ hjmX ha_term (mem_union_sdiff_left a b hℓ_notX)
      have hterm_eq : (⟨a (ℓ - 1), mem_union_sdiff_left a b hℓ_notX⟩ :
          ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) =
          ⟨a (j + (m : ZMod k)), mem_union_sdiff_left a b (hseg m hm₁ le_rfl)⟩ :=
        Subtype.ext (congrArg a hℓ_sub)
      rw [hterm_eq] at r₀
      rw [hv_eq] at hr_last
      exact r₀.trans hr_last
  obtain ⟨hwAB, -⟩ := Finset.mem_sdiff.1 w.2
  rcases Finset.mem_union.1 hwAB with hwA | hwB
  · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hwA
    have hai : a i ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X := by rw [hi]; exact w.2
    rw [(Subtype.ext hi.symm : w = ⟨a i, hai⟩)]
    exact hleft i hai
  · obtain ⟨s, -, hs⟩ := Finset.mem_map.1 hwB
    have hbs : b s ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X := by rw [hs]; exact w.2
    obtain ⟨i, hai, hadj⟩ := bipHypergraph_exists_adj_left_of_right_notMem hAB hAX hAnX hbs
    rw [(Subtype.ext hs.symm : w = ⟨b s, hbs⟩)]
    exact (hleft i hai).imp (·.trans hadj.reachable) (·.trans hadj.reachable)

private lemma connected_iff_card_connectedComponent_eq_one {V : Type*}
    {G : SimpleGraph V} [Fintype G.ConnectedComponent] :
    G.Connected ↔ Fintype.card G.ConnectedComponent = 1 := by
  rw [← G.card_connectedComponent_eq_one_iff, Nat.card_eq_fintype_card]

/-- The link graph `linkGraph (A ∪ B) (bipHypergraph a b) X` is connected if and only if its
`ConnectedComponent` type has cardinality `1`. -/
theorem bipHypergraph_connected_iff_card_connectedComponent_eq_one {α : Type*} [DecidableEq α]
    {k : ℕ} [NeZero k] (a b : ZMod k ↪ α) (X : Finset α) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Connected ↔
      Fintype.card
        (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
          (bipHypergraph a b) X).ConnectedComponent = 1 :=
  connected_iff_card_connectedComponent_eq_one

private lemma exists_maximal_segment_of_nonempty {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a : ZMod k ↪ α} {X : Finset α} (hAX : (Finset.univ.map a ∩ X).Nonempty)
    (hAnX : (Finset.univ.map a \ X).Nonempty) :
    ∃ (j : ZMod k) (m : ℕ), 1 ≤ m ∧ m < k ∧ a j ∈ X ∧ a (j + (m : ZMod k) + 1) ∈ X ∧
      ∀ t, 1 ≤ t → t ≤ m → a (j + (t : ZMod k)) ∉ X := by
  obtain ⟨y, hyAnX⟩ := hAnX
  obtain ⟨hyA, hyX⟩ := Finset.mem_sdiff.1 hyAnX
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_map.1 hyA
  obtain ⟨j, m, -, hm₁, hmk, -, -, -, hjX, hjmX, hseg⟩ :=
    exists_maximal_segment_of_notMem hAX hyX
  exact ⟨j, m, hm₁, hmk, hjX, hjmX, hseg⟩

/-- When `(A ∩ X).Nonempty`, `(A \ X).Nonempty`, and `linkGraph (A ∪ B) (bipHypergraph a b) X` is
not connected, there exist two distinct connected components `I ≠ T` covering all connected
components such that `I` contains an initial vertex `a (j₀ + 1)` following `a j₀ ∈ X`. -/
theorem bipHypergraph_exists_two_components_of_not_connected {α : Type*} [DecidableEq α] {k : ℕ}
    [NeZero k] {a b : ZMod k ↪ α}
    (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b)) {X : Finset α}
    (hAX : (Finset.univ.map a ∩ X).Nonempty) (hAnX : (Finset.univ.map a \ X).Nonempty)
    (hnc : ¬ (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Connected) :
    let G := linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X
    ∃ I T : G.ConnectedComponent, I ≠ T ∧ (∀ C : G.ConnectedComponent, C = I ∨ C = T) ∧
      ∃ j₀ : ZMod k, a j₀ ∈ X ∧
        ∃ ha₀ : a (j₀ + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
          G.connectedComponentMk ⟨a (j₀ + 1), ha₀⟩ = I := by
  intro G
  obtain ⟨j, m, hm₁, -, hjX, hjmX, hseg⟩ := exists_maximal_segment_of_nonempty hAX hAnX
  let ℓ := j + (m : ZMod k) + 1
  have hℓ_notX : a (ℓ - 1) ∉ X := by
    rw [add_sub_cancel_right (j + (m : ZMod k)) 1]
    exact hseg m hm₁ le_rfl
  have ha_init := mem_union_sdiff_left a b (by simpa using hseg 1 le_rfl hm₁)
  have ha_term := mem_union_sdiff_left a b hℓ_notX
  let I := G.connectedComponentMk ⟨a (j + 1), ha_init⟩
  let T := G.connectedComponentMk ⟨a (ℓ - 1), ha_term⟩
  have hcov : ∀ C : G.ConnectedComponent, C = I ∨ C = T :=
    SimpleGraph.ConnectedComponent.ind fun w ↦
      (reachable_initial_or_terminal hAB hjX hjmX ha_init ha_term w).imp
        (fun hr ↦ (SimpleGraph.ConnectedComponent.sound hr).symm)
        (fun hr ↦ (SimpleGraph.ConnectedComponent.sound hr).symm)
  have hIT : I ≠ T := by
    intro heq
    refine hnc ((SimpleGraph.connected_iff _).2 ⟨fun w₁ w₂ ↦ ?_, ⟨⟨a (j + 1), ha_init⟩⟩⟩)
    have hc : ∀ w, G.connectedComponentMk w = I := fun w ↦
      (hcov (G.connectedComponentMk w)).elim id (·.trans heq.symm)
    exact SimpleGraph.ConnectedComponent.exact ((hc w₁).trans (hc w₂).symm)
  exact ⟨I, T, hIT, hcov, j, hjX, ha_init, rfl⟩

/-- When `A` and `B` are disjoint, `(A ∩ X).Nonempty`, and `(A \ X).Nonempty`, the link graph
`linkGraph (A ∪ B) (bipHypergraph a b) X` has either `1` or `2` connected components (holding for
every `X : Finset α`, whether or not `B \ X` is nonempty). -/
theorem bipHypergraph_card_connectedComponent {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α} (hAX : (Finset.univ.map a ∩ X).Nonempty)
    (hAnX : (Finset.univ.map a \ X).Nonempty) :
    Fintype.card
        (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).ConnectedComponent
        = 1 ∨
      Fintype.card
        (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).ConnectedComponent
        = 2 := by
  classical
  let G := linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X
  by_cases hc : G.Connected
  · exact Or.inl ((bipHypergraph_connected_iff_card_connectedComponent_eq_one a b X).1 hc)
  · obtain ⟨I, T, hIT, hcov, -⟩ :=
      bipHypergraph_exists_two_components_of_not_connected hAB hAX hAnX hc
    have huniv : (Finset.univ : Finset G.ConnectedComponent) = {I, T} := by
      ext C; simp [hcov C]
    rw [← Finset.card_univ, huniv]
    exact Or.inr (Finset.card_pair hIT)

/-- When `A` and `B` are disjoint, `(A ∩ X).Nonempty`, `(A \ X).Nonempty`, and `B ∩ X = ∅`, the
link graph `linkGraph (A ∪ B) (bipHypergraph a b) X` is connected. -/
theorem bipHypergraph_connected_of_disjoint_right {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α} (hAX : (Finset.univ.map a ∩ X).Nonempty)
    (hAnX : (Finset.univ.map a \ X).Nonempty) (hBX : Finset.univ.map b ∩ X = ∅) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Connected := by
  obtain ⟨j, m, hm₁, -, hjX, hjmX, hseg⟩ := exists_maximal_segment_of_nonempty hAX hAnX
  have hb_notX : ∀ s : ZMod k, b s ∉ X := fun s hsX ↦ by
    have hmem : b s ∈ Finset.univ.map b ∩ X :=
      Finset.mem_inter.2 ⟨Finset.mem_map_of_mem b (Finset.mem_univ s), hsX⟩
    rw [hBX] at hmem
    exact Finset.notMem_empty _ hmem
  have hr_seg := segment_interval_reachable hAB hjX hseg le_rfl hm₁ le_rfl
    (fun _ _ _ ↦ hb_notX _)
  let ℓ := j + (m : ZMod k) + 1
  have hℓ_sub : ℓ - 1 = j + (m : ZMod k) := add_sub_cancel_right _ 1
  have hℓ_notX : a (ℓ - 1) ∉ X := by rw [hℓ_sub]; exact hseg m hm₁ le_rfl
  let v_init : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X) :=
    ⟨a (j + 1), mem_union_sdiff_left a b (by simpa using hseg 1 le_rfl hm₁)⟩
  let v_term : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X) :=
    ⟨a (ℓ - 1), mem_union_sdiff_left a b hℓ_notX⟩
  have hv_init_eq : v_init =
      ⟨a (j + ((1 : ℕ) : ZMod k)), mem_union_sdiff_left a b (hseg 1 le_rfl hm₁)⟩ := by
    ext; simp [v_init]
  have hv_term_eq : v_term =
      ⟨a (j + (m : ZMod k)), mem_union_sdiff_left a b (hseg m hm₁ le_rfl)⟩ :=
    Subtype.ext (congrArg a hℓ_sub)
  have hr_init_term :
      (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
        v_init v_term := by
    rw [hv_init_eq, hv_term_eq]; exact hr_seg
  have hall : ∀ w : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X),
      (linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X).Reachable
        v_init w := fun w ↦
    (reachable_initial_or_terminal hAB hjX hjmX v_init.2 v_term.2 w).elim id hr_init_term.trans
  exact (SimpleGraph.connected_iff _).2 ⟨fun w₁ w₂ ↦ (hall w₁).symm.trans (hall w₂), ⟨v_init⟩⟩

/-- Every initial vertex `a (j + 1) ∉ X` immediately following `a j ∈ X` belongs to the same
connected component `I` of `linkGraph (A ∪ B) (bipHypergraph a b) X`. -/
theorem bipHypergraph_initial_component_eq {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α}
    {I : (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
      (bipHypergraph a b) X).ConnectedComponent}
    {j₀ : ZMod k} (hj₀ : a j₀ ∈ X)
    (ha₀ : a (j₀ + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X)
    (hI₀ : (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
      (bipHypergraph a b) X).connectedComponentMk ⟨a (j₀ + 1), ha₀⟩ = I)
    {j : ZMod k} (hj : a j ∈ X)
    (ha : a (j + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X) :
    (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
      (bipHypergraph a b) X).connectedComponentMk ⟨a (j + 1), ha⟩ = I :=
  (SimpleGraph.ConnectedComponent.sound (initial_reachable hAB hj₀ hj ha₀ ha)).symm.trans hI₀

/-- When `I ≠ T` are two distinct connected components of `linkGraph (A ∪ B) (bipHypergraph a b) X`
and `I` contains an initial vertex `a (j₀ + 1)` following `a j₀ ∈ X`, every terminal vertex
`a (ℓ - 1) ∉ X` immediately preceding `a ℓ ∈ X` belongs to `T`, and `I`, `T` exhaust all connected
components. -/
theorem bipHypergraph_terminal_component_eq {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α}
    {I T : (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
      (bipHypergraph a b) X).ConnectedComponent}
    (hIT : I ≠ T) {j₀ : ZMod k} (hj₀ : a j₀ ∈ X)
    (ha₀ : a (j₀ + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X)
    (hI₀ : (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
      (bipHypergraph a b) X).connectedComponentMk ⟨a (j₀ + 1), ha₀⟩ = I) :
    (∀ C : (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
        (bipHypergraph a b) X).ConnectedComponent, C = I ∨ C = T) ∧
      ∀ ℓ : ZMod k, a ℓ ∈ X →
        ∀ ha' : a (ℓ - 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
          (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
            (bipHypergraph a b) X).connectedComponentMk ⟨a (ℓ - 1), ha'⟩ = T := by
  let G := linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X
  have hAX : (Finset.univ.map a ∩ X).Nonempty :=
    ⟨a j₀, Finset.mem_inter.2 ⟨Finset.mem_map_of_mem a (Finset.mem_univ j₀), hj₀⟩⟩
  obtain ⟨j_s, m_s, -, hm₁, -, -, -, -, _, hjmX, hseg⟩ :=
    exists_maximal_segment_of_notMem hAX (Finset.mem_sdiff.1 ha₀).2
  let ℓ₀ := j_s + (m_s : ZMod k) + 1
  have hℓ₀_notX : a (ℓ₀ - 1) ∉ X := by
    rw [add_sub_cancel_right (j_s + (m_s : ZMod k)) 1]
    exact hseg m_s hm₁ le_rfl
  have ha_term₀ := mem_union_sdiff_left a b hℓ₀_notX
  let C_term := G.connectedComponentMk ⟨a (ℓ₀ - 1), ha_term₀⟩
  have hcov₀ : ∀ C : G.ConnectedComponent, C = I ∨ C = C_term :=
    SimpleGraph.ConnectedComponent.ind fun w ↦
      (reachable_initial_or_terminal hAB hj₀ hjmX ha₀ ha_term₀ w).imp
        (fun hr ↦ (SimpleGraph.ConnectedComponent.sound hr).symm.trans hI₀)
        (fun hr ↦ (SimpleGraph.ConnectedComponent.sound hr).symm)
  have hT_eq : T = C_term := (hcov₀ T).resolve_left hIT.symm
  refine ⟨fun C ↦ hT_eq ▸ hcov₀ C, fun ℓ hℓ ha' ↦ ?_⟩
  rw [hT_eq]
  exact (SimpleGraph.ConnectedComponent.sound (terminal_reachable hAB hjmX hℓ ha_term₀ ha')).symm

private lemma segment_split_with_cut {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α}
    {I T : (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
      (bipHypergraph a b) X).ConnectedComponent}
    (hIT : I ≠ T) {j₀ : ZMod k} (hj₀ : a j₀ ∈ X)
    (ha₀ : a (j₀ + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X)
    (hI₀ : (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
      (bipHypergraph a b) X).connectedComponentMk ⟨a (j₀ + 1), ha₀⟩ = I)
    {j : ZMod k} {m : ℕ} (hm₁ : 1 ≤ m) (hmk : m < k) (hjX : a j ∈ X)
    (hjmX : a (j + (m : ZMod k) + 1) ∈ X)
    (hseg_Icc : ∀ t ∈ Finset.Icc 1 m, a (j + (t : ZMod k)) ∉ X) :
    let G := linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ b (2 * j + (r : ZMod k) + 1) ∈ X ∧
      b (2 * j + (r : ZMod k) + 2) ∉ X ∧
      (∀ t ∈ Finset.Icc 1 r,
        ∃ ht : a (j + (t : ZMod k)) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
          G.connectedComponentMk ⟨a (j + (t : ZMod k)), ht⟩ = I) ∧
      (∀ t ∈ Finset.Icc (r + 1) m,
        ∃ ht : a (j + (t : ZMod k)) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
          G.connectedComponentMk ⟨a (j + (t : ZMod k)), ht⟩ = T) := by
  intro G
  have hseg : ∀ t, 1 ≤ t → t ≤ m → a (j + (t : ZMod k)) ∉ X :=
    fun t ht₁ htm ↦ hseg_Icc t (Finset.mem_Icc.2 ⟨ht₁, htm⟩)
  have ha_first := mem_union_sdiff_left a b (by simpa using hseg 1 le_rfl hm₁)
  have ha_last := mem_union_sdiff_left a b (hseg m hm₁ le_rfl)
  have hfirst_I : G.connectedComponentMk ⟨a (j + 1), ha_first⟩ = I :=
    bipHypergraph_initial_component_eq hAB hj₀ ha₀ hI₀ hjX ha_first
  have hlast_T : G.connectedComponentMk ⟨a (j + (m : ZMod k)), ha_last⟩ = T := by
    let ℓ := j + (m : ZMod k) + 1
    have hℓ_sub : ℓ - 1 = j + (m : ZMod k) := add_sub_cancel_right _ 1
    have ha_ℓ : a (ℓ - 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X := by
      rw [hℓ_sub]; exact ha_last
    have hT_ℓ := (bipHypergraph_terminal_component_eq hAB hIT hj₀ ha₀ hI₀).2 ℓ hjmX ha_ℓ
    have hsub_eq : (⟨a (ℓ - 1), ha_ℓ⟩ : ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) =
        ⟨a (j + (m : ZMod k)), ha_last⟩ := Subtype.ext (congrArg a hℓ_sub)
    rwa [hsub_eq] at hT_ℓ
  let cuts := (Finset.Icc 1 (m - 1)).filter (fun r : ℕ ↦ b (2 * j + (r : ZMod k) + 1) ∈ X)
  have hcuts_ne : cuts.Nonempty := by
    by_contra hcuts_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hcuts_empty
    have hnocut : ∀ u, 1 ≤ u → u < m → b (2 * j + (u : ZMod k) + 1) ∉ X := by
      intro u hu₁ hum huX
      have hu_mem : u ∈ cuts := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hu₁, by omega⟩, huX⟩
      rw [hcuts_empty] at hu_mem
      exact Finset.notMem_empty u hu_mem
    have hr_all := segment_interval_reachable hAB hjX hseg le_rfl hm₁ le_rfl hnocut
    have hsub₁ : (⟨a (j + ((1 : ℕ) : ZMod k)), mem_union_sdiff_left a b (hseg 1 le_rfl hm₁)⟩ :
        ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) = ⟨a (j + 1), ha_first⟩ := by ext; simp
    rw [hsub₁] at hr_all
    exact hIT (hfirst_I.symm.trans ((SimpleGraph.ConnectedComponent.sound hr_all).trans hlast_T))
  let r := cuts.max' hcuts_ne
  have hr_mem : r ∈ cuts := Finset.max'_mem cuts hcuts_ne
  obtain ⟨hr_Icc, hrX⟩ := Finset.mem_filter.1 hr_mem
  obtain ⟨hr₁, hr_le⟩ := Finset.mem_Icc.1 hr_Icc
  have hr_lt_m : r < m := by omega
  have hnext_notX : b (2 * j + (r : ZMod k) + 2) ∉ X := by
    intro hnextX
    have hrew : 2 * j + (r : ZMod k) + 2 = 2 * j + ((r + 1 : ℕ) : ZMod k) + 1 := by
      push_cast; ring
    rw [hrew] at hnextX
    by_cases hr1_lt : r + 1 < m
    · have hle1 := Finset.le_max' cuts (r + 1)
        (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hnextX⟩)
      omega
    · have hr1_eq : r + 1 = m := by omega
      rw [hr1_eq] at hnextX
      have hr_jump := segment_cut_reachable_first hm₁ hmk
        (by simpa using hseg 1 le_rfl hm₁) (hseg m hm₁ le_rfl) hnextX
      exact hIT (hfirst_I.symm.trans ((SimpleGraph.ConnectedComponent.sound hr_jump).trans hlast_T))
  refine ⟨r, hr₁, hr_lt_m, hrX, hnext_notX, ?_, ?_⟩
  · intro t htIcc
    obtain ⟨ht₁, htr⟩ := Finset.mem_Icc.1 htIcc
    have htm : t ≤ m := htr.trans (Nat.le_of_lt hr_lt_m)
    have ht_mem := mem_union_sdiff_left a b (hseg t ht₁ htm)
    let subcuts := cuts.filter (fun u ↦ t ≤ u)
    have hsub_ne : subcuts.Nonempty := ⟨r, Finset.mem_filter.2 ⟨hr_mem, htr⟩⟩
    let u₀ := subcuts.min' hsub_ne
    obtain ⟨hu₀_cuts, htu₀⟩ := Finset.mem_filter.1 (Finset.min'_mem subcuts hsub_ne)
    obtain ⟨hu₀_Icc, hu₀X⟩ := Finset.mem_filter.1 hu₀_cuts
    have hu₀_le_m : u₀ ≤ m := (Finset.mem_Icc.1 hu₀_Icc).2.trans (Nat.sub_le m 1)
    have hnocut : ∀ u, t ≤ u → u < u₀ → b (2 * j + (u : ZMod k) + 1) ∉ X := fun u htu huu₀ huX ↦
      huu₀.not_ge (Finset.min'_le subcuts u (Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ht₁.trans htu, by omega⟩, huX⟩, htu⟩))
    have r₁ := segment_cut_reachable_first (ht₁.trans htu₀) (Nat.lt_of_le_of_lt hu₀_le_m hmk)
      (by simpa using hseg 1 le_rfl hm₁) (hseg u₀ (ht₁.trans htu₀) hu₀_le_m) hu₀X
    have r₂ := segment_interval_reachable hAB hjX hseg ht₁ htu₀ hu₀_le_m hnocut
    exact ⟨ht_mem, (SimpleGraph.ConnectedComponent.sound (r₁.trans r₂.symm)).symm.trans hfirst_I⟩
  · intro t htIcc
    obtain ⟨hrt, htm⟩ := Finset.mem_Icc.1 htIcc
    have ht₁ : 1 ≤ t := by omega
    have ht_mem := mem_union_sdiff_left a b (hseg t ht₁ htm)
    have hnocut : ∀ u, t ≤ u → u < m → b (2 * j + (u : ZMod k) + 1) ∉ X := by
      intro u htu hum huX
      have hle_r := Finset.le_max' cuts u
        (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ht₁.trans htu, by omega⟩, huX⟩)
      omega
    have r_tail := segment_interval_reachable hAB hjX hseg ht₁ htm le_rfl hnocut
    exact ⟨ht_mem, (SimpleGraph.ConnectedComponent.sound r_tail).trans hlast_T⟩

/-- Structural theorem for the two-component case of `linkGraph (A ∪ B) (bipHypergraph a b) X`:
whenever `I ≠ T` are two distinct connected components of `G` and `I` contains an initial vertex
`a (j₀ + 1) ∉ X` following `a j₀ ∈ X`, all four structural properties hold:
(a) every initial vertex `a (j + 1) ∉ X` (`a j ∈ X`) lies in `I` and every terminal vertex
`a (ℓ - 1) ∉ X` (`a ℓ ∈ X`) lies in `T`;
(b) every maximal `X`-free circular segment `a (j + 1), ..., a (j + m)` splits at some `1 ≤ r < m`
into a nonempty `I`-prefix (`1 ≤ t ≤ r`) followed by a nonempty `T`-suffix (`r + 1 ≤ t ≤ m`);
(c) some vertex `b (s + 1) ∉ X` immediately following `b s ∈ X` lies in `T`; and
(d) both `I` and `T` contain vertices of `B \ X`. -/
theorem bipHypergraph_two_components_structure {α : Type*} [DecidableEq α] {k : ℕ} [NeZero k]
    {a b : ZMod k ↪ α} (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b))
    {X : Finset α}
    {I T : (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
      (bipHypergraph a b) X).ConnectedComponent}
    (hIT : I ≠ T) {j₀ : ZMod k} (hj₀ : a j₀ ∈ X)
    (ha₀ : a (j₀ + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X)
    (hI₀ : (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
      (bipHypergraph a b) X).connectedComponentMk ⟨a (j₀ + 1), ha₀⟩ = I) :
    let G := linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X
    ((∀ j : ZMod k, a j ∈ X →
        ∀ ha : a (j + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
          G.connectedComponentMk ⟨a (j + 1), ha⟩ = I) ∧
      (∀ ℓ : ZMod k, a ℓ ∈ X →
        ∀ ha' : a (ℓ - 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
          G.connectedComponentMk ⟨a (ℓ - 1), ha'⟩ = T)) ∧
    (∀ (j : ZMod k) (m : ℕ), 1 ≤ m → m < k → a j ∈ X → a (j + (m : ZMod k) + 1) ∈ X →
      (∀ t ∈ Finset.Icc 1 m, a (j + (t : ZMod k)) ∉ X) →
      ∃ r : ℕ, 1 ≤ r ∧ r < m ∧
        (∀ t ∈ Finset.Icc 1 r,
          ∃ ht : a (j + (t : ZMod k)) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
            G.connectedComponentMk ⟨a (j + (t : ZMod k)), ht⟩ = I) ∧
        (∀ t ∈ Finset.Icc (r + 1) m,
          ∃ ht : a (j + (t : ZMod k)) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
            G.connectedComponentMk ⟨a (j + (t : ZMod k)), ht⟩ = T)) ∧
    (∃ s : ZMod k, b s ∈ X ∧
      ∃ hb : b (s + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
        G.connectedComponentMk ⟨b (s + 1), hb⟩ = T) ∧
    ((∃ s : ZMod k, ∃ hb : b s ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
        G.connectedComponentMk ⟨b s, hb⟩ = I) ∧
      (∃ s : ZMod k, ∃ hb : b s ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
        G.connectedComponentMk ⟨b s, hb⟩ = T)) := by
  intro G
  have hinit : ∀ j : ZMod k, a j ∈ X →
      ∀ ha : a (j + 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
        G.connectedComponentMk ⟨a (j + 1), ha⟩ = I :=
    fun _ hj ha ↦ bipHypergraph_initial_component_eq hAB hj₀ ha₀ hI₀ hj ha
  have hterm : ∀ ℓ : ZMod k, a ℓ ∈ X →
      ∀ ha' : a (ℓ - 1) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
        G.connectedComponentMk ⟨a (ℓ - 1), ha'⟩ = T :=
    (bipHypergraph_terminal_component_eq hAB hIT hj₀ ha₀ hI₀).2
  have hpart_b : ∀ (j : ZMod k) (m : ℕ), 1 ≤ m → m < k → a j ∈ X →
      a (j + (m : ZMod k) + 1) ∈ X →
      (∀ t ∈ Finset.Icc 1 m, a (j + (t : ZMod k)) ∉ X) →
      ∃ r : ℕ, 1 ≤ r ∧ r < m ∧
        (∀ t ∈ Finset.Icc 1 r,
          ∃ ht : a (j + (t : ZMod k)) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
            G.connectedComponentMk ⟨a (j + (t : ZMod k)), ht⟩ = I) ∧
        (∀ t ∈ Finset.Icc (r + 1) m,
          ∃ ht : a (j + (t : ZMod k)) ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
            G.connectedComponentMk ⟨a (j + (t : ZMod k)), ht⟩ = T) := by
    intro j m hm₁ hmk hjX hjmX hseg_Icc
    obtain ⟨r, hr₁, hrm, -, -, hpref, hsuff⟩ :=
      segment_split_with_cut hAB hIT hj₀ ha₀ hI₀ hm₁ hmk hjX hjmX hseg_Icc
    exact ⟨r, hr₁, hrm, hpref, hsuff⟩
  have hAX : (Finset.univ.map a ∩ X).Nonempty :=
    ⟨a j₀, Finset.mem_inter.2 ⟨Finset.mem_map_of_mem a (Finset.mem_univ j₀), hj₀⟩⟩
  have ha₀_notX : a (j₀ + 1) ∉ X := (Finset.mem_sdiff.1 ha₀).2
  obtain ⟨j₁, m₁, -, hm₁_pos, hm₁_lt, -, -, -, hj₁X, hjm₁X, hseg₁⟩ :=
    exists_maximal_segment_of_notMem hAX ha₀_notX
  obtain ⟨r₁, -, hr₁_lt, hbr₁_X, hbr₁_next, -, hsuff₁⟩ :=
    segment_split_with_cut hAB hIT hj₀ ha₀ hI₀ hm₁_pos hm₁_lt hj₁X hjm₁X
      (fun t ht ↦ hseg₁ t (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2)
  let s_T : ZMod k := 2 * j₁ + (r₁ : ZMod k) + 1
  have hbs1_notX : b (s_T + 1) ∉ X := by
    have hs1_eq : s_T + 1 = 2 * j₁ + (r₁ : ZMod k) + 2 := by dsimp only [s_T]; ring
    rwa [hs1_eq]
  have hbs1_mem := mem_union_sdiff_right a b hbs1_notX
  have hs1_T : G.connectedComponentMk ⟨b (s_T + 1), hbs1_mem⟩ = T := by
    obtain ⟨har₁_mem, har₁_T⟩ := hsuff₁ (r₁ + 1) (Finset.mem_Icc.2 ⟨le_rfl, hr₁_lt⟩)
    have hne_jr : j₁ ≠ j₁ + ((r₁ + 1 : ℕ) : ZMod k) :=
      fun h ↦ (Finset.mem_sdiff.1 har₁_mem).2 (h ▸ hj₁X)
    have hsum_jr : j₁ + (j₁ + ((r₁ + 1 : ℕ) : ZMod k)) + 1 = s_T + 1 := by
      dsimp only [s_T]; push_cast; ring
    have hadj_bT := bipHypergraph_adj_left_right_of_sum_add_one hAB hne_jr hj₁X har₁_mem
      (by rwa [hsum_jr])
    have hb_sub_eq : (⟨b (j₁ + (j₁ + ((r₁ + 1 : ℕ) : ZMod k)) + 1), by rwa [hsum_jr]⟩ :
        ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) = ⟨b (s_T + 1), hbs1_mem⟩ :=
      Subtype.ext (congrArg b hsum_jr)
    rw [hb_sub_eq] at hadj_bT
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj_bT).symm.trans har₁_T
  have hpart_d_I : ∃ s : ZMod k, ∃ hb : b s ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X,
      G.connectedComponentMk ⟨b s, hb⟩ = I := by
    classical
    have hk_gt_one : 1 < k := by
      by_contra! hk_le
      have hk1 : k = 1 := Nat.le_antisymm hk_le (Nat.one_le_iff_ne_zero.2 (NeZero.ne k))
      subst hk1
      have heq0 : j₀ + 1 = j₀ := Subsingleton.elim _ _
      exact ha₀_notX (by rwa [heq0])
    have hex_notX : ∃ d : ℕ, 1 ≤ d ∧ a (j₀ - (d : ZMod k)) ∉ X := by
      refine ⟨k - 1, by omega, ?_⟩
      have hcast : ((k - 1 : ℕ) : ZMod k) = -1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), ZMod.natCast_self, Nat.cast_one, zero_sub]
      have heq : j₀ - ((k - 1 : ℕ) : ZMod k) = j₀ + 1 := by rw [hcast]; ring
      rwa [heq]
    let d₀ := Nat.find hex_notX
    obtain ⟨hd₀_pos, hd₀_notX⟩ := Nat.find_spec hex_notX
    let v := j₀ - ((d₀ - 1 : ℕ) : ZMod k)
    have hvX : a v ∈ X := by
      by_cases hd1 : d₀ = 1
      · simpa [v, hd1] using hj₀
      · have hmin := Nat.find_min hex_notX (by omega : d₀ - 1 < d₀)
        push Not at hmin
        exact hmin (by omega)
    have hv1_notX : a (v - 1) ∉ X := by
      have hv_sub : v - 1 = j₀ - (d₀ : ZMod k) := by
        dsimp only [v]; rw [Nat.cast_sub hd₀_pos]; ring
      rwa [hv_sub]
    have hv1_mem := mem_union_sdiff_left a b hv1_notX
    have hv1_T : G.connectedComponentMk ⟨a (v - 1), hv1_mem⟩ = T := hterm v hvX hv1_mem
    let s := v + (j₀ + 1)
    by_cases hbsX : b s ∈ X
    · have hne_vu : v - 1 ≠ j₀ + 1 := by
        intro heq
        have hsub_eq : (⟨a (v - 1), hv1_mem⟩ :
            ↥((Finset.univ.map a ∪ Finset.univ.map b) \ X)) = ⟨a (j₀ + 1), ha₀⟩ :=
          Subtype.ext (congrArg a heq)
        rw [hsub_eq] at hv1_T
        exact hIT (hI₀.symm.trans hv1_T)
      have hsum_vu : (v - 1) + (j₀ + 1) + 1 = s := by dsimp only [s]; ring
      have hadj_IT := bipHypergraph_adj_left_left_of_sum_add_one hne_vu (by rwa [hsum_vu])
        hv1_mem ha₀
      have heq_IT := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj_IT
      exact absurd (hI₀.symm.trans (heq_IT.symm.trans hv1_T)) hIT
    · have hbs_mem := mem_union_sdiff_right a b hbsX
      have hne_vu : v ≠ j₀ + 1 := fun h ↦ ha₀_notX (by rwa [← h])
      have hadj_bI := bipHypergraph_adj_left_right_of_sum hAB hne_vu hvX ha₀ hbs_mem
      exact ⟨s, hbs_mem,
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj_bI).symm.trans hI₀⟩
  exact ⟨⟨hinit, hterm⟩, hpart_b, ⟨s_T, hbr₁_X, hbs1_mem, hs1_T⟩, hpart_d_I,
    ⟨s_T + 1, hbs1_mem, hs1_T⟩⟩

end ComponentStructure

/-! ### Boundary case `A ⊆ X`, `B ∩ X = ∅` and explicit `k = 3` counterexample -/

section Counterexample

/-- When `A` and `B` are disjoint, `A ⊆ X`, and `B ∩ X = ∅`, the link graph
`linkGraph (A ∪ B) (bipHypergraph a b) X` is edgeless on `B` and has `k` connected components. -/
theorem bipHypergraph_card_connectedComponent_of_left_subset {α : Type*} [DecidableEq α] {k : ℕ}
    [NeZero k] {a b : ZMod k ↪ α}
    (hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b)) {X : Finset α}
    (hAX : Finset.univ.map a ⊆ X) (hBX : Finset.univ.map b ∩ X = ∅) :
    linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X = ⊥ ∧
      Fintype.card
        (linkGraph (Finset.univ.map a ∪ Finset.univ.map b)
          (bipHypergraph a b) X).ConnectedComponent = k := by
  let G := linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X
  have hsdiff : (Finset.univ.map a ∪ Finset.univ.map b) \ X = Finset.univ.map b := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨?_, fun hvB ↦ ⟨Or.inr hvB, fun hvX ↦ ?_⟩⟩
    · rintro ⟨hvA | hvB, hvX⟩
      · exact absurd (hAX hvA) hvX
      · exact hvB
    · have hmem : v ∈ Finset.univ.map b ∩ X := Finset.mem_inter.2 ⟨hvB, hvX⟩
      rw [hBX] at hmem
      exact Finset.notMem_empty v hmem
  have hbot : G = ⊥ := by
    ext y z
    simp only [SimpleGraph.bot_adj, iff_false]
    exact bipHypergraph_not_adj_right_right hAB
      ((Finset.ext_iff.1 hsdiff y.1).1 y.2) ((Finset.ext_iff.1 hsdiff z.1).1 z.2)
  have hbij : Function.Bijective G.connectedComponentMk := by
    refine ⟨fun y z heq ↦ ?_, SimpleGraph.ConnectedComponent.ind fun v ↦ ⟨v, rfl⟩⟩
    have hr : G.Reachable y z := SimpleGraph.ConnectedComponent.exact heq
    rw [hbot] at hr
    exact SimpleGraph.reachable_bot.1 hr
  have hcard : Fintype.card G.ConnectedComponent = k := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_coe, hsdiff, Finset.card_map,
      Finset.card_univ, ZMod.card]
  exact ⟨hbot, hcard⟩

/-- Explicit `k = 3` counterexample on `ZMod 3 ⊕ ZMod 3` with `X = A`: `A` and `B` are disjoint,
`X ⊆ A ∪ B`, `(A ∩ X).Nonempty`, `(B \ X).Nonempty`, and `B ∩ X = ∅`, yet
`linkGraph (A ∪ B) (bipHypergraph a b) X` has `3` connected components and is disconnected,
showing that `(A \ X).Nonempty` cannot be omitted from `bipHypergraph_card_connectedComponent` or
`bipHypergraph_connected_of_disjoint_right`. -/
theorem bipHypergraph_counterexample_subset_left :
    let a : ZMod 3 ↪ ZMod 3 ⊕ ZMod 3 := Function.Embedding.inl
    let b : ZMod 3 ↪ ZMod 3 ⊕ ZMod 3 := Function.Embedding.inr
    let A : Finset (ZMod 3 ⊕ ZMod 3) := Finset.univ.map a
    let B : Finset (ZMod 3 ⊕ ZMod 3) := Finset.univ.map b
    let X : Finset (ZMod 3 ⊕ ZMod 3) := A
    Disjoint A B ∧ X ⊆ A ∪ B ∧ (A ∩ X).Nonempty ∧ (B \ X).Nonempty ∧ B ∩ X = ∅ ∧
      Fintype.card (linkGraph (A ∪ B) (bipHypergraph a b) X).ConnectedComponent = 3 ∧
      ¬ (linkGraph (A ∪ B) (bipHypergraph a b) X).Connected := by
  intro a b A B X
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hvA
    obtain ⟨j, -, heq⟩ := Finset.mem_map.1 hvB
    exact Sum.inl_ne_inr heq.symm
  have hAX : (A ∩ X).Nonempty := by
    rw [Finset.inter_self]
    exact ⟨a 0, Finset.mem_map_of_mem a (Finset.mem_univ 0)⟩
  have hBnX : (B \ X).Nonempty := by
    rw [Finset.sdiff_eq_self_of_disjoint hAB.symm]
    exact ⟨b 0, Finset.mem_map_of_mem b (Finset.mem_univ 0)⟩
  have hBX : B ∩ X = ∅ := Finset.disjoint_iff_inter_eq_empty.1 hAB.symm
  have hcard : Fintype.card (linkGraph (A ∪ B) (bipHypergraph a b) X).ConnectedComponent = 3 :=
    (bipHypergraph_card_connectedComponent_of_left_subset hAB Finset.Subset.rfl hBX).2
  have hnot_conn : ¬ (linkGraph (A ∪ B) (bipHypergraph a b) X).Connected := by
    rw [connected_iff_card_connectedComponent_eq_one, hcard]; omega
  exact ⟨hAB, Finset.subset_union_left, hAX, hBnX, hBX, hcard, hnot_conn⟩

end Counterexample

end Papers.arxiv_2505_15362
