module

/- Source paper attribution (adapted work):
   Adapted from: Manisha Garg and Igor Mineyev,
   "On zero-divisors and units in group rings of torsion-free CAT(0) groups",
   arXiv:2501.07646 (v2, 2025-09-08), https://arxiv.org/abs/2501.07646v2.
   Copyright (c) 2025 Manisha Garg and Igor Mineyev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2501_07646.SubpartitionHelpers

/-!
# Concrete Subpartition Models and Builders for Cardinality at Most 3

Builders for two-cell and three-cell product substructures on `Fin`, horizontal-graph adjacency
characterizations, `ProductSubstructure.castLE`, and explicit definitions of the card-`1`,
card-`2`, card-`3` candidates (`P1`, `P11`..`P13`, `P111`..`P137`), and the unconstrained
disjoint `2`-cell and `3`-cell counterexamples (`disjointTwoCellPair`, `disjointThreeTwoCells`)
from Section 4.1 of Manisha Garg and Igor Mineyev, *"On zero-divisors and
units in group rings of torsion-free CAT(0) groups"*, `arXiv:2501.07646v2` under standard Lean
axioms.

## Main declarations

- **Builders and horizontal-graph characterizations**: `mkTwoCellFin`, `mkThreeCellFin4`,
  `mkThreeCellFin4Orientation`, `undirHorizGraphA_oneCell_adj`, `undirHorizGraphB_oneCell_adj`,
  `undirHorizGraphA_twoCells_adj`, `undirHorizGraphB_twoCells_adj`,
  `undirHorizGraphA_threeCells_adj`, `undirHorizGraphB_threeCells_adj`.
- **Canonical embedding and card-`1`/`2`/`3` models**: `ProductSubstructure.castLE`,
  `subpartitionP1`, `subpartitionP11`..`subpartitionP13`, `subpartitionP111`..`subpartitionP115`,
  `subpartitionP121`..`subpartitionP127`, `subpartitionP131`..`subpartitionP135`,
  `subpartitionP137`, `disjointTwoCellPair`, `disjointThreeTwoCells`, and their `cells_*`
  theorems.
-/

public section

namespace Papers.arxiv_2501_07646

section BuildersAndEmbedding

/-- Pairwise disjointness for a two-cell family. -/
lemma pairwiseDisjoint_pair {α : Type*} {C₁ C₂ : Finset α}
    (hdisj : Disjoint C₁ C₂) : ({C₁, C₂} : Set (Finset α)).PairwiseDisjoint id := by
  intro X hX Y hY hne
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
  exacts [(hne rfl).elim, hdisj, hdisj.symm, (hne rfl).elim]

/-- Pairwise disjointness for a three-cell family. -/
lemma pairwiseDisjoint_three {α : Type*} {C₁ C₂ C₃ : Finset α}
    (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃) (h23 : Disjoint C₂ C₃) :
    ({C₁, C₂, C₃} : Set (Finset α)).PairwiseDisjoint id := by
  intro X hX Y hY hne
  rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
  exacts [(hne rfl).elim, h12, h13, h12.symm, (hne rfl).elim, h23,
    h13.symm, h23.symm, (hne rfl).elim]

/-- Disjointness of two `2`-element finsets from pairwise distinctness of endpoints. -/
lemma disjoint_pairs {α : Type*} [DecidableEq α] {a b c d : α}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint ({a, b} : Finset α) {c, d} := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
  exacts [h1 rfl, h2 rfl, h3 rfl, h4 rfl]

/-- Construct a `3`-cell product substructure on `Fin 4 × Fin 4` from explicit disjointness and
distinct-coordinate proofs. -/
def mkThreeCellFin4 (p₁ q₁ p₂ q₂ p₃ q₃ : Fin 4 × Fin 4)
    (hp : p₁.1 ≠ q₁.1 ∧ p₁.2 ≠ q₁.2)
    (hq : p₂.1 ≠ q₂.1 ∧ p₂.2 ≠ q₂.2)
    (hr : p₃.1 ≠ q₃.1 ∧ p₃.2 ≠ q₃.2)
    (hd12 : p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂)
    (hd13 : p₁ ≠ p₃ ∧ p₁ ≠ q₃ ∧ q₁ ≠ p₃ ∧ q₁ ≠ q₃)
    (hd23 : p₂ ≠ p₃ ∧ p₂ ≠ q₃ ∧ q₂ ≠ p₃ ∧ q₂ ≠ q₃) :
    ProductSubstructure (Fin 4) (Fin 4) where
  cells := {{p₁, q₁}, {p₂, q₂}, {p₃, q₃}}
  pairwiseDisjoint := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using pairwiseDisjoint_three
      (disjoint_pairs hd12.1 hd12.2.1 hd12.2.2.1 hd12.2.2.2)
      (disjoint_pairs hd13.1 hd13.2.1 hd13.2.2.1 hd13.2.2.2)
      (disjoint_pairs hd23.1 hd23.2.1 hd23.2.2.1 hd23.2.2.2)
  nonempty_of_mem C hC := by
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact ⟨p₁, by simp⟩
    · rcases Finset.mem_insert.mp hC with rfl | hC
      · exact ⟨p₂, by simp⟩
      · rw [Finset.mem_singleton.mp hC]; exact ⟨p₃, by simp⟩
  disjointVertex C hC := by
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact isDisjointVertexCell_pair hp.1 hp.2
    · rcases Finset.mem_insert.mp hC with rfl | hC
      · exact isDisjointVertexCell_pair hq.1 hq.2
      · rw [Finset.mem_singleton.mp hC]; exact isDisjointVertexCell_pair hr.1 hr.2

/-- Cell set of `mkThreeCellFin4`. -/
@[simp, grind =] theorem cells_mkThreeCellFin4 (p₁ q₁ p₂ q₂ p₃ q₃ : Fin 4 × Fin 4)
    (hp : p₁.1 ≠ q₁.1 ∧ p₁.2 ≠ q₁.2)
    (hq : p₂.1 ≠ q₂.1 ∧ p₂.2 ≠ q₂.2)
    (hr : p₃.1 ≠ q₃.1 ∧ p₃.2 ≠ q₃.2)
    (hd12 : p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂)
    (hd13 : p₁ ≠ p₃ ∧ p₁ ≠ q₃ ∧ q₁ ≠ p₃ ∧ q₁ ≠ q₃)
    (hd23 : p₂ ≠ p₃ ∧ p₂ ≠ q₃ ∧ q₂ ≠ p₃ ∧ q₂ ≠ q₃) :
    (mkThreeCellFin4 p₁ q₁ p₂ q₂ p₃ q₃ hp hq hr hd12 hd13 hd23).cells =
      {{p₁, q₁}, {p₂, q₂}, {p₃, q₃}} := by
  rfl

/-- First-coordinate projection of endpoints of a `2`-cell `{p, q}`. -/
lemma pair_adj_A_mp {A B : Type*} {p q : A × B} {a a' : A} {b b' : B}
    (h1 : (a, b) = p ∨ (a, b) = q) (h2 : (a', b') = p ∨ (a', b') = q) (hne : (a, b) ≠ (a', b')) :
    (a = p.1 ∧ a' = q.1) ∨ (a = q.1 ∧ a' = p.1) := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (hne (h1.trans h2.symm)).elim
  · exact .inl ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
  · exact .inr ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
  · exact (hne (h1.trans h2.symm)).elim

/-- Second-coordinate projection of endpoints of a `2`-cell `{p, q}`. -/
lemma pair_adj_B_mp {A B : Type*} {p q : A × B} {a a' : A} {b b' : B}
    (h1 : (a, b) = p ∨ (a, b) = q) (h2 : (a', b') = p ∨ (a', b') = q) (hne : (a, b) ≠ (a', b')) :
    (b = p.2 ∧ b' = q.2) ∨ (b = q.2 ∧ b' = p.2) := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (hne (h1.trans h2.symm)).elim
  · exact .inl ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩
  · exact .inr ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩
  · exact (hne (h1.trans h2.symm)).elim

/-- Adjacency characterization for `undirHorizGraphA` on a `1`-cell product substructure. -/
lemma undirHorizGraphA_oneCell_adj {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {P : ProductSubstructure A B} {p₁ q₁ : A × B}
    (hcells : P.cells = {{p₁, q₁}}) (hp : p₁ ≠ q₁) (a a' : A) :
    P.undirHorizGraphA.Adj a a' ↔ (a = p₁.1 ∧ a' = q₁.1) ∨ (a = q₁.1 ∧ a' = p₁.1) := by
  simp only [ProductSubstructure.undirHorizGraphA_adj, hcells, Finset.mem_singleton]
  refine ⟨fun ⟨b, b', C, hC, _, h1, h2, hne⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hC; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    exact pair_adj_A_mp h1 h2 hne
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p₁.2, q₁.2, {p₁, q₁}, rfl, Finset.card_pair hp, by simp, by simp, hp⟩
    · exact ⟨q₁.2, p₁.2, {p₁, q₁}, rfl, Finset.card_pair hp, by simp, by simp, hp.symm⟩

/-- Adjacency characterization for `undirHorizGraphB` on a `1`-cell product substructure. -/
lemma undirHorizGraphB_oneCell_adj {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {P : ProductSubstructure A B} {p₁ q₁ : A × B}
    (hcells : P.cells = {{p₁, q₁}}) (hp : p₁ ≠ q₁) (b b' : B) :
    P.undirHorizGraphB.Adj b b' ↔ (b = p₁.2 ∧ b' = q₁.2) ∨ (b = q₁.2 ∧ b' = p₁.2) := by
  simp only [ProductSubstructure.undirHorizGraphB_adj, hcells, Finset.mem_singleton]
  refine ⟨fun ⟨a, a', C, hC, _, h1, h2, hne⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hC; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    exact pair_adj_B_mp h1 h2 hne
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p₁.1, q₁.1, {p₁, q₁}, rfl, Finset.card_pair hp, by simp, by simp, hp⟩
    · exact ⟨q₁.1, p₁.1, {p₁, q₁}, rfl, Finset.card_pair hp, by simp, by simp, hp.symm⟩

/-- Adjacency characterization for `undirHorizGraphA` on a `2`-cell product substructure. -/
lemma undirHorizGraphA_twoCells_adj {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {P : ProductSubstructure A B} {p₁ q₁ p₂ q₂ : A × B}
    (hcells : P.cells = {{p₁, q₁}, {p₂, q₂}}) (hp : p₁ ≠ q₁) (hq : p₂ ≠ q₂) (a a' : A) :
    P.undirHorizGraphA.Adj a a' ↔
      (a = p₁.1 ∧ a' = q₁.1) ∨ (a = q₁.1 ∧ a' = p₁.1) ∨
      (a = p₂.1 ∧ a' = q₂.1) ∨ (a = q₂.1 ∧ a' = p₂.1) := by
  simp only [ProductSubstructure.undirHorizGraphA_adj, hcells, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨b, b', C, hC, _, h1, h2, hne⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hC with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    · rcases pair_adj_A_mp h1 h2 hne with h | h <;> simp [h]
    · rcases pair_adj_A_mp h1 h2 hne with h | h <;> simp [h]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p₁.2, q₁.2, {p₁, q₁}, .inl rfl, Finset.card_pair hp, by simp, by simp, hp⟩
    · exact ⟨q₁.2, p₁.2, {p₁, q₁}, .inl rfl, Finset.card_pair hp, by simp, by simp, hp.symm⟩
    · exact ⟨p₂.2, q₂.2, {p₂, q₂}, .inr rfl, Finset.card_pair hq, by simp, by simp, hq⟩
    · exact ⟨q₂.2, p₂.2, {p₂, q₂}, .inr rfl, Finset.card_pair hq, by simp, by simp, hq.symm⟩

/-- Adjacency characterization for `undirHorizGraphB` on a `2`-cell product substructure. -/
lemma undirHorizGraphB_twoCells_adj {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {P : ProductSubstructure A B} {p₁ q₁ p₂ q₂ : A × B}
    (hcells : P.cells = {{p₁, q₁}, {p₂, q₂}}) (hp : p₁ ≠ q₁) (hq : p₂ ≠ q₂) (b b' : B) :
    P.undirHorizGraphB.Adj b b' ↔
      (b = p₁.2 ∧ b' = q₁.2) ∨ (b = q₁.2 ∧ b' = p₁.2) ∨
      (b = p₂.2 ∧ b' = q₂.2) ∨ (b = q₂.2 ∧ b' = p₂.2) := by
  simp only [ProductSubstructure.undirHorizGraphB_adj, hcells, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨a, a', C, hC, _, h1, h2, hne⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hC with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    · rcases pair_adj_B_mp h1 h2 hne with h | h <;> simp [h]
    · rcases pair_adj_B_mp h1 h2 hne with h | h <;> simp [h]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p₁.1, q₁.1, {p₁, q₁}, .inl rfl, Finset.card_pair hp, by simp, by simp, hp⟩
    · exact ⟨q₁.1, p₁.1, {p₁, q₁}, .inl rfl, Finset.card_pair hp, by simp, by simp, hp.symm⟩
    · exact ⟨p₂.1, q₂.1, {p₂, q₂}, .inr rfl, Finset.card_pair hq, by simp, by simp, hq⟩
    · exact ⟨q₂.1, p₂.1, {p₂, q₂}, .inr rfl, Finset.card_pair hq, by simp, by simp, hq.symm⟩

/-- Adjacency characterization for `undirHorizGraphA` on a `3`-cell product substructure. -/
lemma undirHorizGraphA_threeCells_adj {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {P : ProductSubstructure A B} {p₁ q₁ p₂ q₂ p₃ q₃ : A × B}
    (hcells : P.cells = {{p₁, q₁}, {p₂, q₂}, {p₃, q₃}})
    (hp : p₁ ≠ q₁) (hq : p₂ ≠ q₂) (hr : p₃ ≠ q₃) (a a' : A) :
    P.undirHorizGraphA.Adj a a' ↔
      (a = p₁.1 ∧ a' = q₁.1) ∨ (a = q₁.1 ∧ a' = p₁.1) ∨
      (a = p₂.1 ∧ a' = q₂.1) ∨ (a = q₂.1 ∧ a' = p₂.1) ∨
      (a = p₃.1 ∧ a' = q₃.1) ∨ (a = q₃.1 ∧ a' = p₃.1) := by
  simp only [ProductSubstructure.undirHorizGraphA_adj, hcells, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨b, b', C, hC, _, h1, h2, hne⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hC with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    · rcases pair_adj_A_mp h1 h2 hne with h | h <;> simp [h]
    · rcases pair_adj_A_mp h1 h2 hne with h | h <;> simp [h]
    · rcases pair_adj_A_mp h1 h2 hne with h | h <;> simp [h]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p₁.2, q₁.2, {p₁, q₁}, .inl rfl, Finset.card_pair hp, by simp, by simp, hp⟩
    · exact ⟨q₁.2, p₁.2, {p₁, q₁}, .inl rfl, Finset.card_pair hp, by simp, by simp, hp.symm⟩
    · exact ⟨p₂.2, q₂.2, {p₂, q₂}, .inr (.inl rfl), Finset.card_pair hq, by simp, by simp, hq⟩
    · exact ⟨q₂.2, p₂.2, {p₂, q₂}, .inr (.inl rfl), Finset.card_pair hq,
        by simp, by simp, hq.symm⟩
    · exact ⟨p₃.2, q₃.2, {p₃, q₃}, .inr (.inr rfl), Finset.card_pair hr, by simp, by simp, hr⟩
    · exact ⟨q₃.2, p₃.2, {p₃, q₃}, .inr (.inr rfl), Finset.card_pair hr,
        by simp, by simp, hr.symm⟩

/-- Adjacency characterization for `undirHorizGraphB` on a `3`-cell product substructure. -/
lemma undirHorizGraphB_threeCells_adj {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {P : ProductSubstructure A B} {p₁ q₁ p₂ q₂ p₃ q₃ : A × B}
    (hcells : P.cells = {{p₁, q₁}, {p₂, q₂}, {p₃, q₃}})
    (hp : p₁ ≠ q₁) (hq : p₂ ≠ q₂) (hr : p₃ ≠ q₃) (b b' : B) :
    P.undirHorizGraphB.Adj b b' ↔
      (b = p₁.2 ∧ b' = q₁.2) ∨ (b = q₁.2 ∧ b' = p₁.2) ∨
      (b = p₂.2 ∧ b' = q₂.2) ∨ (b = q₂.2 ∧ b' = p₂.2) ∨
      (b = p₃.2 ∧ b' = q₃.2) ∨ (b = q₃.2 ∧ b' = p₃.2) := by
  simp only [ProductSubstructure.undirHorizGraphB_adj, hcells, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨a, a', C, hC, _, h1, h2, hne⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hC with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    · rcases pair_adj_B_mp h1 h2 hne with h | h <;> simp [h]
    · rcases pair_adj_B_mp h1 h2 hne with h | h <;> simp [h]
    · rcases pair_adj_B_mp h1 h2 hne with h | h <;> simp [h]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p₁.1, q₁.1, {p₁, q₁}, .inl rfl, Finset.card_pair hp, by simp, by simp, hp⟩
    · exact ⟨q₁.1, p₁.1, {p₁, q₁}, .inl rfl, Finset.card_pair hp, by simp, by simp, hp.symm⟩
    · exact ⟨p₂.1, q₂.1, {p₂, q₂}, .inr (.inl rfl), Finset.card_pair hq, by simp, by simp, hq⟩
    · exact ⟨q₂.1, p₂.1, {p₂, q₂}, .inr (.inl rfl), Finset.card_pair hq,
        by simp, by simp, hq.symm⟩
    · exact ⟨p₃.1, q₃.1, {p₃, q₃}, .inr (.inr rfl), Finset.card_pair hr, by simp, by simp, hr⟩
    · exact ⟨q₃.1, p₃.1, {p₃, q₃}, .inr (.inr rfl), Finset.card_pair hr,
        by simp, by simp, hr.symm⟩

/-- Construct an orientation on a `3`-cell `Fin 4 × Fin 4` product substructure from explicit
boolean adjacency predicates and verification obligations. -/
def mkThreeCellFin4Orientation (p₁ q₁ p₂ q₂ p₃ q₃ : Fin 4 × Fin 4)
    (adjA adjB : Fin 4 → Fin 4 → Bool)
    (hp : p₁.1 ≠ q₁.1 ∧ p₁.2 ≠ q₁.2)
    (hq : p₂.1 ≠ q₂.1 ∧ p₂.2 ≠ q₂.2)
    (hr : p₃.1 ≠ q₃.1 ∧ p₃.2 ≠ q₃.2)
    (hd12 : p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂)
    (hd13 : p₁ ≠ p₃ ∧ p₁ ≠ q₃ ∧ q₁ ≠ p₃ ∧ q₁ ≠ q₃)
    (hd23 : p₂ ≠ p₃ ∧ p₂ ≠ q₃ ∧ q₂ ≠ p₃ ∧ q₂ ≠ q₃)
    (hantiA : ∀ x y : Fin 4, ¬ (adjA x y = true ∧ adjA y x = true))
    (hantiB : ∀ x y : Fin 4, ¬ (adjB x y = true ∧ adjB y x = true))
    (hsupA : ∀ x y : Fin 4, adjA x y = true ∨ adjA y x = true ↔
      (x = p₁.1 ∧ y = q₁.1) ∨ (x = q₁.1 ∧ y = p₁.1) ∨
      (x = p₂.1 ∧ y = q₂.1) ∨ (x = q₂.1 ∧ y = p₂.1) ∨
      (x = p₃.1 ∧ y = q₃.1) ∨ (x = q₃.1 ∧ y = p₃.1))
    (hsupB : ∀ x y : Fin 4, adjB x y = true ∨ adjB y x = true ↔
      (x = p₁.2 ∧ y = q₁.2) ∨ (x = q₁.2 ∧ y = p₁.2) ∨
      (x = p₂.2 ∧ y = q₂.2) ∨ (x = q₂.2 ∧ y = p₂.2) ∨
      (x = p₃.2 ∧ y = q₃.2) ∨ (x = q₃.2 ∧ y = p₃.2))
    (hc1 : (adjA p₁.1 q₁.1 = true ∧ adjB p₁.2 q₁.2 = true) ∨
      (adjA q₁.1 p₁.1 = true ∧ adjB q₁.2 p₁.2 = true))
    (hc2 : (adjA p₂.1 q₂.1 = true ∧ adjB p₂.2 q₂.2 = true) ∨
      (adjA q₂.1 p₂.1 = true ∧ adjB q₂.2 p₂.2 = true))
    (hc3 : (adjA p₃.1 q₃.1 = true ∧ adjB p₃.2 q₃.2 = true) ∨
      (adjA q₃.1 p₃.1 = true ∧ adjB q₃.2 p₃.2 = true)) :
    (mkThreeCellFin4 p₁ q₁ p₂ q₂ p₃ q₃ hp hq hr hd12 hd13 hd23).Orientation where
  horizA := ⟨fun x y ↦ adjA x y = true⟩
  horizB := ⟨fun x y ↦ adjB x y = true⟩
  isOrientationA := isOrientationOf_of_pairs hantiA fun x y ↦
    (hsupA x y).trans (undirHorizGraphA_threeCells_adj
      (cells_mkThreeCellFin4 p₁ q₁ p₂ q₂ p₃ q₃ hp hq hr hd12 hd13 hd23)
      (fun h ↦ hp.1 (congrArg Prod.fst h)) (fun h ↦ hq.1 (congrArg Prod.fst h))
      (fun h ↦ hr.1 (congrArg Prod.fst h)) x y).symm
  isOrientationB := isOrientationOf_of_pairs hantiB fun x y ↦
    (hsupB x y).trans (undirHorizGraphB_threeCells_adj
      (cells_mkThreeCellFin4 p₁ q₁ p₂ q₂ p₃ q₃ hp hq hr hd12 hd13 hd23)
      (fun h ↦ hp.2 (congrArg Prod.snd h)) (fun h ↦ hq.2 (congrArg Prod.snd h))
      (fun h ↦ hr.2 (congrArg Prod.snd h)) x y).symm
  compat C hC _ a a' b b' h1 h2 hne := by
    rw [cells_mkThreeCellFin4, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · have ha1 := congrArg Prod.fst h1; have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2; have hb2 := congrArg Prod.snd h2
        subst ha1 hb1 ha2 hb2; exact hc1
      · have ha1 := congrArg Prod.fst h1; have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2; have hb2 := congrArg Prod.snd h2
        subst ha1 hb1 ha2 hb2; exact hc1.symm
      · exact (hne (h1.trans h2.symm)).elim
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · have ha1 := congrArg Prod.fst h1; have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2; have hb2 := congrArg Prod.snd h2
        subst ha1 hb1 ha2 hb2; exact hc2
      · have ha1 := congrArg Prod.fst h1; have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2; have hb2 := congrArg Prod.snd h2
        subst ha1 hb1 ha2 hb2; exact hc2.symm
      · exact (hne (h1.trans h2.symm)).elim
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · have ha1 := congrArg Prod.fst h1; have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2; have hb2 := congrArg Prod.snd h2
        subst ha1 hb1 ha2 hb2; exact hc3
      · have ha1 := congrArg Prod.fst h1; have hb1 := congrArg Prod.snd h1
        have ha2 := congrArg Prod.fst h2; have hb2 := congrArg Prod.snd h2
        subst ha1 hb1 ha2 hb2; exact hc3.symm
      · exact (hne (h1.trans h2.symm)).elim

/-- Construct a `2`-cell product substructure on `Fin m × Fin n`. -/
def mkTwoCellFin {m n : ℕ} (p₁ q₁ p₂ q₂ : Fin m × Fin n)
    (hp : p₁.1 ≠ q₁.1 ∧ p₁.2 ≠ q₁.2) (hq : p₂.1 ≠ q₂.1 ∧ p₂.2 ≠ q₂.2)
    (h11 : p₁ ≠ p₂) (h12 : p₁ ≠ q₂) (h21 : q₁ ≠ p₂) (h22 : q₁ ≠ q₂) :
    ProductSubstructure (Fin m) (Fin n) where
  cells := {{p₁, q₁}, {p₂, q₂}}
  pairwiseDisjoint := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using
      pairwiseDisjoint_pair (disjoint_pairs h11 h12 h21 h22)
  nonempty_of_mem C hC := by
    rcases Finset.mem_insert.mp hC with rfl | hC
    · simp
    · rw [Finset.mem_singleton.mp hC]; simp
  disjointVertex C hC := by
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact isDisjointVertexCell_pair hp.1 hp.2
    · rw [Finset.mem_singleton.mp hC]; exact isDisjointVertexCell_pair hq.1 hq.2

end BuildersAndEmbedding

section ConcreteSubpartitions

/-- Embed a product substructure on `Fin m × Fin n` into `Fin m' × Fin n'` via `Fin.castLE`. -/
def ProductSubstructure.castLE {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) : ProductSubstructure (Fin m') (Fin n') :=
  let emb : (Fin m × Fin n) ↪ (Fin m' × Fin n') :=
    ⟨fun p ↦ (Fin.castLE hm p.1, Fin.castLE hn p.2), fun _ _ h ↦
      Prod.ext (Fin.castLE_injective hm (congrArg Prod.fst h))
        (Fin.castLE_injective hn (congrArg Prod.snd h))⟩
  let cellEmb : Finset (Fin m × Fin n) ↪ Finset (Fin m' × Fin n') :=
    (Finset.mapEmbedding emb).toEmbedding
  { cells := P.cells.map cellEmb
    pairwiseDisjoint := fun _ hX _ hY hne ↦ by
      rcases Finset.mem_map.mp hX with ⟨C₁, hC₁, rfl⟩
      rcases Finset.mem_map.mp hY with ⟨C₂, hC₂, rfl⟩
      have hneC : C₁ ≠ C₂ := fun h ↦ hne (congrArg cellEmb h)
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      change x ∈ C₁.map emb at hx₁; change x ∈ C₂.map emb at hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨p₂, hp₂, hp⟩
      have heq := emb.injective hp
      subst heq
      exact Finset.disjoint_left.mp (P.pairwiseDisjoint hC₁ hC₂ hneC) hp₁ hp₂
    nonempty_of_mem := fun _ hX ↦ by
      rcases Finset.mem_map.mp hX with ⟨C, hC, rfl⟩
      exact (P.nonempty_of_mem hC).map
    disjointVertex := fun _ hX ↦ by
      rcases Finset.mem_map.mp hX with ⟨C, hC, rfl⟩
      rw [isDisjointVertexCell_iff]
      intro x hx₁ y hx₂ hne
      change x ∈ C.map emb at hx₁; change y ∈ C.map emb at hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨p₂, hp₂, rfl⟩
      have hne_p : p₁ ≠ p₂ := fun h ↦ hne (congrArg emb h)
      obtain ⟨h1, h2⟩ := isDisjointVertexCell_iff.mp (P.disjointVertex hC) hp₁ hp₂ hne_p
      exact ⟨fun h ↦ h1 (Fin.castLE_injective hm h), fun h ↦ h2 (Fin.castLE_injective hn h)⟩ }

@[simp, grind =] theorem cells_castLE {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (P : ProductSubstructure (Fin m) (Fin n)) :
    (P.castLE hm hn).cells =
      P.cells.map (Finset.mapEmbedding ⟨fun p ↦ (Fin.castLE hm p.1, Fin.castLE hn p.2),
        fun _ _ h ↦ Prod.ext (Fin.castLE_injective hm (congrArg Prod.fst h))
          (Fin.castLE_injective hn (congrArg Prod.snd h))⟩).toEmbedding := by
  rfl

/-- Canonical `1`-cell-of-`2` subpartition `P_1 = {{(0, 0), (1, 1)}}` on `Fin m × Fin n`
(`{(a_1, b_1), (a_2, b_2)}` in 1-based indexing). -/
def subpartitionP1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : ProductSubstructure (Fin m) (Fin n) where
  cells := {{(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)}}
  pairwiseDisjoint := by simp
  nonempty_of_mem C hC := by rw [Finset.mem_singleton.mp hC]; simp
  disjointVertex C hC := by
    rw [Finset.mem_singleton.mp hC]
    exact isDisjointVertexCell_pair (fin_zero_ne_one hm) (fin_zero_ne_one hn)

@[simp, grind =] theorem cells_subpartitionP1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (subpartitionP1 hm hn).cells =
      {{(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)}} := by rfl

/-- First valid card-`2` child `P_{11} = {{(0, 0), (1, 1)}, {(0, 1), (1, 2)}}`. -/
def subpartitionP11 {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) : ProductSubstructure (Fin m) (Fin n) :=
  mkTwoCellFin (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩)
    (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨2, by omega⟩)
    ⟨fin_zero_ne_one hm, fin_zero_ne_one (by omega)⟩ ⟨fin_zero_ne_one hm, fin_one_ne_two hn⟩
    (fun h ↦ fin_zero_ne_one (by omega) (congrArg Prod.snd h))
    (fun h ↦ fin_zero_ne_one hm (congrArg Prod.fst h))
    (fun h ↦ fin_zero_ne_one hm (congrArg Prod.fst h).symm)
    (fun h ↦ fin_one_ne_two hn (congrArg Prod.snd h))

@[simp, grind =] theorem cells_subpartitionP11 {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (subpartitionP11 hm hn).cells =
      {{(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)},
        {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩)}} := by rfl

/-- Second valid card-`2` child `P_{12} = {{(0, 0), (1, 1)}, {(0, 1), (2, 2)}}`. -/
def subpartitionP12 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) : ProductSubstructure (Fin m) (Fin n) :=
  mkTwoCellFin (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩)
    (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨2, by omega⟩, ⟨2, by omega⟩)
    ⟨fin_zero_ne_one (by omega), fin_zero_ne_one (by omega)⟩
    ⟨fin_zero_ne_two hm, fin_one_ne_two hn⟩
    (fun h ↦ fin_zero_ne_one (by omega) (congrArg Prod.snd h))
    (fun h ↦ fin_zero_ne_two hm (congrArg Prod.fst h))
    (fun h ↦ fin_zero_ne_one (by omega) (congrArg Prod.fst h).symm)
    (fun h ↦ fin_one_ne_two hn (congrArg Prod.snd h))

@[simp, grind =] theorem cells_subpartitionP12 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (subpartitionP12 hm hn).cells =
      {{(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)},
        {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩)}} := by rfl

/-- Third valid card-`2` child `P_{13} = {{(0, 0), (1, 1)}, {(0, 1), (2, 0)}}` (per
`flushleft_S1_children.tex` and `main.tex` lines 1454--1456; `main.tex` line 1452 prints a
typographical error `{(a_3, b_1), (a_2, b_3)}` for `C_2`). -/
def subpartitionP13 {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) : ProductSubstructure (Fin m) (Fin n) :=
  mkTwoCellFin (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩)
    (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨2, by omega⟩, ⟨0, by omega⟩)
    ⟨fin_zero_ne_one (by omega), fin_zero_ne_one hn⟩
    ⟨fin_zero_ne_two hm, (fin_zero_ne_one hn).symm⟩
    (fun h ↦ fin_zero_ne_one hn (congrArg Prod.snd h))
    (fun h ↦ fin_zero_ne_two hm (congrArg Prod.fst h))
    (fun h ↦ fin_zero_ne_one (by omega) (congrArg Prod.fst h).symm)
    (fun h ↦ fin_zero_ne_one hn (congrArg Prod.snd h).symm)

@[simp, grind =] theorem cells_subpartitionP13 {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    (subpartitionP13 hm hn).cells =
      {{(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)},
        {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)}} := by rfl

/-- Candidate `P_{111} = P_{11} ∪ {{(1, 0), (0, 2)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP111 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (1, 2) (1, 0) (0, 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Candidate `P_{112} = P_{11} ∪ {{(1, 0), (2, 1)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP112 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (1, 2) (1, 0) (2, 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Candidate `P_{113} = P_{11} ∪ {{(1, 0), (2, 2)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP113 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (1, 2) (1, 0) (2, 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Candidate `P_{114} = P_{11} ∪ {{(1, 0), (0, 3)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP114 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (1, 2) (1, 0) (0, 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Valid card-`3` candidate `P_{115} = P_{11} ∪ {{(1, 0), (2, 3)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP115 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (1, 2) (1, 0) (2, 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Candidate `P_{121} = P_{12} ∪ {{(1, 0), (0, 2)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP121 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 2) (1, 0) (0, 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Candidate `P_{122} = P_{12} ∪ {{(1, 0), (2, 1)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP122 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 2) (1, 0) (2, 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Valid card-`3` candidate `P_{123} = P_{12} ∪ {{(1, 0), (0, 3)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP123 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 2) (1, 0) (0, 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Candidate `P_{124} = P_{12} ∪ {{(1, 0), (2, 3)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP124 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 2) (1, 0) (2, 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Valid card-`3` candidate `P_{125} = P_{12} ∪ {{(1, 0), (3, 1)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP125 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 2) (1, 0) (3, 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Candidate `P_{126} = P_{12} ∪ {{(1, 0), (3, 2)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP126 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 2) (1, 0) (3, 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Valid card-`3` candidate `P_{127} = P_{12} ∪ {{(1, 0), (3, 3)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP127 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 2) (1, 0) (3, 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Candidate `P_{131} = P_{13} ∪ {{(1, 0), (0, 2)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP131 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 0) (1, 0) (0, 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Candidate `P_{132} = P_{13} ∪ {{(1, 0), (2, 1)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP132 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 0) (1, 0) (2, 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Candidate `P_{133} = P_{13} ∪ {{(1, 0), (2, 2)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP133 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 0) (1, 0) (2, 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Candidate `P_{134} = P_{13} ∪ {{(1, 0), (3, 1)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP134 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 0) (1, 0) (3, 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Valid card-`3` candidate `P_{135} = P_{13} ∪ {{(1, 0), (3, 2)}}` on `Fin 4 × Fin 4`. -/
def subpartitionP135 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 0) (1, 0) (3, 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Valid non-left-aligned card-`3` candidate `P_{137} = P_{13} ∪ {{(1, 0), (3, 3)}}` from
`tree.tex` on `Fin 4 × Fin 4` (isomorphic to `P_{135}` and `P_{125}`). -/
def subpartitionP137 : ProductSubstructure (Fin 4) (Fin 4) :=
  mkThreeCellFin4 (0, 0) (1, 1) (0, 1) (2, 0) (1, 0) (3, 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

@[simp, grind =] theorem cells_subpartitionP111 :
    subpartitionP111.cells = {{(0, 0), (1, 1)}, {(0, 1), (1, 2)}, {(1, 0), (0, 2)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP112 :
    subpartitionP112.cells = {{(0, 0), (1, 1)}, {(0, 1), (1, 2)}, {(1, 0), (2, 1)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP113 :
    subpartitionP113.cells = {{(0, 0), (1, 1)}, {(0, 1), (1, 2)}, {(1, 0), (2, 2)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP114 :
    subpartitionP114.cells = {{(0, 0), (1, 1)}, {(0, 1), (1, 2)}, {(1, 0), (0, 3)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP115 :
    subpartitionP115.cells = {{(0, 0), (1, 1)}, {(0, 1), (1, 2)}, {(1, 0), (2, 3)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP121 :
    subpartitionP121.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 2)}, {(1, 0), (0, 2)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP122 :
    subpartitionP122.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 2)}, {(1, 0), (2, 1)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP123 :
    subpartitionP123.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 2)}, {(1, 0), (0, 3)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP124 :
    subpartitionP124.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 2)}, {(1, 0), (2, 3)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP125 :
    subpartitionP125.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 2)}, {(1, 0), (3, 1)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP126 :
    subpartitionP126.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 2)}, {(1, 0), (3, 2)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP127 :
    subpartitionP127.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 2)}, {(1, 0), (3, 3)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP131 :
    subpartitionP131.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 0)}, {(1, 0), (0, 2)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP132 :
    subpartitionP132.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 0)}, {(1, 0), (2, 1)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP133 :
    subpartitionP133.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 0)}, {(1, 0), (2, 2)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP134 :
    subpartitionP134.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 0)}, {(1, 0), (3, 1)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP135 :
    subpartitionP135.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 0)}, {(1, 0), (3, 2)}} := by rfl
@[simp, grind =] theorem cells_subpartitionP137 :
    subpartitionP137.cells = {{(0, 0), (1, 1)}, {(0, 1), (2, 0)}, {(1, 0), (3, 3)}} := by rfl

/-- Valid disjoint pair of `2`-cells `{{(0, 0), (1, 1)}, {(2, 2), (3, 3)}}` on `Fin 4 × Fin 4`,
refuting unconstrained card-`2` uniqueness in `lemma:card2subpartitions`. -/
def disjointTwoCellPair : ProductSubstructure (Fin 4) (Fin 4) where
  cells := {{(0, 0), (1, 1)}, {(2, 2), (3, 3)}}
  pairwiseDisjoint := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using pairwiseDisjoint_pair (by decide)
  nonempty_of_mem C hC := by
    rcases Finset.mem_insert.mp hC with rfl | hC
    · simp
    · rw [Finset.mem_singleton.mp hC]; simp
  disjointVertex C hC := by
    rcases Finset.mem_insert.mp hC with rfl | hC
    · decide
    · rw [Finset.mem_singleton.mp hC]; decide

@[simp, grind =] theorem cells_disjointTwoCellPair :
    disjointTwoCellPair.cells = {{(0, 0), (1, 1)}, {(2, 2), (3, 3)}} := by rfl

/-- Valid disjoint triple of `2`-cells `{{(0, 0), (1, 1)}, {(2, 2), (3, 3)}, {(4, 4), (5, 5)}}` on
`Fin 6 × Fin 6` with acyclic middle link (`halfGirth = ⊤`), refuting unconstrained card-`3`
classification and `halfGirth ≤ 4` for arbitrary `3`-cell subpartitions. -/
def disjointThreeTwoCells : ProductSubstructure (Fin 6) (Fin 6) where
  cells := {{(0, 0), (1, 1)}, {(2, 2), (3, 3)}, {(4, 4), (5, 5)}}
  pairwiseDisjoint := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using
      pairwiseDisjoint_three (by decide) (by decide) (by decide)
  nonempty_of_mem C hC := by
    rcases Finset.mem_insert.mp hC with rfl | hC
    · simp
    · rcases Finset.mem_insert.mp hC with rfl | hC
      · simp
      · rw [Finset.mem_singleton.mp hC]; simp
  disjointVertex C hC := by
    rcases Finset.mem_insert.mp hC with rfl | hC
    · decide
    · rcases Finset.mem_insert.mp hC with rfl | hC
      · decide
      · rw [Finset.mem_singleton.mp hC]; decide

@[simp, grind =] theorem cells_disjointThreeTwoCells :
    disjointThreeTwoCells.cells = {{(0, 0), (1, 1)}, {(2, 2), (3, 3)}, {(4, 4), (5, 5)}} := by
  rfl

end ConcreteSubpartitions

end Papers.arxiv_2501_07646
