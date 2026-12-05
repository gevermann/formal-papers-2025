/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Ibrahim, Allison H. Moore, "Methods
   for Analyzing RNA Pseudoknots via Chord Diagrams and Intersection Graphs", arXiv:2512.19939
   (v1), https://arxiv.org/abs/2512.19939v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ChordDiagram.PartialMatching
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Partition.Finpartition

/-!
# Linear Chord Diagrams, Segments, Intersection Graphs, and Genus

Combinatorial foundations for linear chord diagrams, pairwise chord relations (crossing, nesting,
independence), chord obstruction on pairs and sets of chords, segments and their partition of the
chord set, chord-subset deletion, intersection graphs, weighted vertex covers, adjacency ranks over
$\mathbb{R}$ and $\mathbb{F}_p$, and the $\mathbb{F}_2$-adjacency-rank genus of a chord diagram.

## Main declarations

- `Papers.arxiv_2512_19939.AreCrossing`, `Papers.arxiv_2512_19939.AreNesting`,
  `Papers.arxiv_2512_19939.AreIndependent`, `Papers.arxiv_2512_19939.IsKCrossing`,
  `Papers.arxiv_2512_19939.IsKNesting`, `Papers.arxiv_2512_19939.chord_relation_trichotomy`,
  `Papers.arxiv_2512_19939.isKCrossing_iff_exists_orderEmb`,
  `Papers.arxiv_2512_19939.isKNesting_iff_exists_orderEmb`:
  pairwise chord relations and $k$-crossing / $k$-nesting predicates and ordered-endpoint chains.
- `Papers.arxiv_2512_19939.chordBetweenSet`, `Papers.arxiv_2512_19939.IsChordObstructed`,
  `Papers.arxiv_2512_19939.AreConsecutiveChords`,
  `Papers.arxiv_2512_19939.IsChordSetObstructed`,
  `Papers.arxiv_2512_19939.isChordObstructed_iff_exists_nonfixed`,
  `Papers.arxiv_2512_19939.areIndependent_implies_isChordObstructed`:
  chord obstruction for pairs and sets of chords and characterization via non-fixed endpoints.
- `Papers.arxiv_2512_19939.IsUnobstructedNesting`, `Papers.arxiv_2512_19939.IsSegment`,
  `Papers.arxiv_2512_19939.segmentPartition`,
  `Papers.arxiv_2512_19939.mem_segmentPartition_iff`,
  `Papers.arxiv_2512_19939.deleteChords`:
  segments as maximal non-chord-obstructed $k$-nestings, their `Finpartition` of `D.arcs`, and
  chord-subset deletion.
- `Papers.arxiv_2512_19939.intersectionGraph`,
  `Papers.arxiv_2512_19939.minVertexCoverWeight`,
  `Papers.arxiv_2512_19939.minCardMinWeightVertexCoverNum`,
  `Papers.arxiv_2512_19939.isMinWeightVertexCover_iff_compl_isMaxWeightIndepSet`:
  intersection graph of a chord diagram, minimum-cardinality minimum-weight vertex covers, and
  duality with maximum-weight independent sets.
- `Papers.arxiv_2512_19939.adjRankReal`, `Papers.arxiv_2512_19939.adjRankModP`,
  `Papers.arxiv_2512_19939.modTwoRank`, `Papers.arxiv_2512_19939.genus`:
  adjacency ranks over $\mathbb{R}$ and $\mathbb{F}_p$, $\mathbb{F}_2$-adjacency rank, and genus
  $\gamma(D) = \mathrm{rank}_2(G)/2$.

## Source correspondence

- `Modeling_RNA_arxiv1.tex` (`arXiv:2512.19939v1`, Section 2.1):
  - `\label{def:nesting-crossing}`: `AreCrossing`, `AreNesting`, `AreIndependent`,
    `IsKCrossing`, `IsKNesting`, `chord_relation_trichotomy`,
    `isKCrossing_iff_exists_orderEmb`, `isKNesting_iff_exists_orderEmb`.
  - `\label{def:chordobstructed}`: `chordBetweenSet`, `IsChordObstructed`,
    `AreConsecutiveChords`, `IsChordSetObstructed`, `isChordObstructed_iff_exists_nonfixed`,
    `areIndependent_implies_isChordObstructed`.
  - `\label{def:segment}`: `IsUnobstructedNesting`, `isUnobstructedNesting_iff`, `IsSegment`,
    `segmentPartition`, `mem_segmentPartition_iff`.
  - `\label{obs:indset_cover}`: `compl_isVertexCover_iff_isIndepSet`,
    `compl_isIndepSet_iff_isVertexCover`, `isMinWeightVertexCover_iff_compl_isMaxWeightIndepSet`.
  - `\label{def:genus}`: `adjRankReal`, `adjRankModP`, `modTwoRank`, `genus`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_19939

open Finset SimpleGraph TauCeti

/-! ### Basic chord endpoint properties on `TauCeti.PartialMatching` -/

section ChordEndpoints

variable {n b : ℕ} {D : PartialMatching n b}

/-- Every chord `c ∈ D.arcs` has strictly ordered left and right endpoints `c.1 < c.2`. -/
theorem left_lt_right_of_mem_arcs {c : Fin n × Fin n} (hc : c ∈ D.arcs) : c.1 < c.2 :=
  ((PartialMatching.mem_arcs_iff D c).mp hc).1

/-- The matching involution `D.val` maps the left endpoint of `c ∈ D.arcs` to its right endpoint. -/
theorem val_fst_eq_snd_of_mem_arcs {c : Fin n × Fin n} (hc : c ∈ D.arcs) : D.val c.1 = c.2 :=
  ((PartialMatching.mem_arcs_iff D c).mp hc).2

/-- The matching involution `D.val` maps the right endpoint of `c ∈ D.arcs` to its left endpoint. -/
theorem val_snd_eq_fst_of_mem_arcs {c : Fin n × Fin n} (hc : c ∈ D.arcs) : D.val c.2 = c.1 :=
  D.apply_eq_of_apply_eq (val_fst_eq_snd_of_mem_arcs hc)

/-- A pair `(ℓ, r)` belongs to `D.arcs` iff `ℓ < r` and `D.val ℓ = r`. -/
theorem mem_arcs_iff_lt_val {c : Fin n × Fin n} : c ∈ D.arcs ↔ c.1 < c.2 ∧ D.val c.1 = c.2 :=
  PartialMatching.mem_arcs_iff D c

/-- Distinct chords in `D.arcs` have distinct left endpoints. -/
theorem fst_ne_fst_of_mem_arcs_ne {c₁ c₂ : Fin n × Fin n} (hc₁ : c₁ ∈ D.arcs) (hc₂ : c₂ ∈ D.arcs)
    (hne : c₁ ≠ c₂) : c₁.1 ≠ c₂.1 := by
  intro h
  apply hne
  exact Prod.ext h ((val_fst_eq_snd_of_mem_arcs hc₁).symm.trans
    ((congrArg D.val h).trans (val_fst_eq_snd_of_mem_arcs hc₂)))

/-- Distinct chords in `D.arcs` have distinct right endpoints. -/
theorem snd_ne_snd_of_mem_arcs_ne {c₁ c₂ : Fin n × Fin n} (hc₁ : c₁ ∈ D.arcs) (hc₂ : c₂ ∈ D.arcs)
    (hne : c₁ ≠ c₂) : c₁.2 ≠ c₂.2 := by
  intro h
  apply fst_ne_fst_of_mem_arcs_ne hc₁ hc₂ hne
  rw [← val_snd_eq_fst_of_mem_arcs hc₁, h, val_snd_eq_fst_of_mem_arcs hc₂]

/-- No chord's left endpoint equals another chord's right endpoint. -/
theorem fst_ne_snd_of_mem_arcs {c₁ c₂ : Fin n × Fin n} (hc₁ : c₁ ∈ D.arcs) (hc₂ : c₂ ∈ D.arcs) :
    c₁.1 ≠ c₂.2 := by
  intro h
  have h1 := left_lt_right_of_mem_arcs hc₁
  have h2 := left_lt_right_of_mem_arcs hc₂
  have hval : c₁.2 = c₂.1 := by
    rw [← val_fst_eq_snd_of_mem_arcs hc₁, h, val_snd_eq_fst_of_mem_arcs hc₂]
  exact lt_asymm h1 (h ▸ hval ▸ h2)

/-- Every non-fixed point of `D.val` is either the left or right endpoint of a chord in `D.arcs`. -/
theorem exists_mem_arcs_of_val_ne {x : Fin n} (hx : D.val x ≠ x) :
    ∃ c ∈ D.arcs, x = c.1 ∨ x = c.2 := by
  rcases lt_or_gt_of_ne hx.symm with hlt | hgt
  · exact ⟨(x, D.val x), (PartialMatching.mem_arcs_iff D _).mpr ⟨hlt, rfl⟩, Or.inl rfl⟩
  · exact ⟨(D.val x, x),
      (PartialMatching.mem_arcs_iff D _).mpr ⟨hgt, D.apply_apply x⟩, Or.inr rfl⟩

end ChordEndpoints

/-! ### Pairwise chord relations and $k$-crossings / $k$-nestings -/

section ChordRelations

variable {n : ℕ}

/-- Two chords `c₁ = (ℓ₁, r₁)` and `c₂ = (ℓ₂, r₂)` **cross** when `ℓ₁ < ℓ₂ < r₁ < r₂` or
`ℓ₂ < ℓ₁ < r₂ < r₁`. -/
def AreCrossing (c₁ c₂ : Fin n × Fin n) : Prop :=
  (c₁.1 < c₂.1 ∧ c₂.1 < c₁.2 ∧ c₁.2 < c₂.2) ∨ (c₂.1 < c₁.1 ∧ c₁.1 < c₂.2 ∧ c₂.2 < c₁.2)

/-- Unfolding lemma for `AreCrossing`. -/
theorem areCrossing_def (c₁ c₂ : Fin n × Fin n) :
    AreCrossing c₁ c₂ ↔
      (c₁.1 < c₂.1 ∧ c₂.1 < c₁.2 ∧ c₁.2 < c₂.2) ∨ (c₂.1 < c₁.1 ∧ c₁.1 < c₂.2 ∧ c₂.2 < c₁.2) :=
  Iff.rfl

/-- Decidable relation instance for `AreCrossing`. -/
instance decidableAreCrossing : DecidableRel (@AreCrossing n) := fun c₁ c₂ ↦
  inferInstanceAs (Decidable
    ((c₁.1 < c₂.1 ∧ c₂.1 < c₁.2 ∧ c₁.2 < c₂.2) ∨ (c₂.1 < c₁.1 ∧ c₁.1 < c₂.2 ∧ c₂.2 < c₁.2)))

/-- Symmetric relation property for `AreCrossing`. -/
theorem AreCrossing.symm {c₁ c₂ : Fin n × Fin n} (h : AreCrossing c₁ c₂) : AreCrossing c₂ c₁ :=
  Or.symm h

/-- `AreCrossing` is irreflexive. -/
theorem not_areCrossing_self (c : Fin n × Fin n) : ¬ AreCrossing c c := by
  rintro (⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact lt_irrefl _ h

/-- Two chords `c₁ = (ℓ₁, r₁)` and `c₂ = (ℓ₂, r₂)` **nest** when `ℓ₁ < ℓ₂ < r₂ < r₁` or
`ℓ₂ < ℓ₁ < r₁ < r₂`. -/
def AreNesting (c₁ c₂ : Fin n × Fin n) : Prop :=
  (c₁.1 < c₂.1 ∧ c₂.1 < c₂.2 ∧ c₂.2 < c₁.2) ∨ (c₂.1 < c₁.1 ∧ c₁.1 < c₁.2 ∧ c₁.2 < c₂.2)

/-- Unfolding lemma for `AreNesting`. -/
theorem areNesting_def (c₁ c₂ : Fin n × Fin n) :
    AreNesting c₁ c₂ ↔
      (c₁.1 < c₂.1 ∧ c₂.1 < c₂.2 ∧ c₂.2 < c₁.2) ∨ (c₂.1 < c₁.1 ∧ c₁.1 < c₁.2 ∧ c₁.2 < c₂.2) :=
  Iff.rfl

/-- Decidable relation instance for `AreNesting`. -/
instance decidableAreNesting : DecidableRel (@AreNesting n) := fun c₁ c₂ ↦
  inferInstanceAs (Decidable
    ((c₁.1 < c₂.1 ∧ c₂.1 < c₂.2 ∧ c₂.2 < c₁.2) ∨ (c₂.1 < c₁.1 ∧ c₁.1 < c₁.2 ∧ c₁.2 < c₂.2)))

/-- Symmetric relation property for `AreNesting`. -/
theorem AreNesting.symm {c₁ c₂ : Fin n × Fin n} (h : AreNesting c₁ c₂) : AreNesting c₂ c₁ :=
  Or.symm h

/-- `AreNesting` is irreflexive. -/
theorem not_areNesting_self (c : Fin n × Fin n) : ¬ AreNesting c c := by
  rintro (⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact lt_irrefl _ h

/-- Two chords `c₁ = (ℓ₁, r₁)` and `c₂ = (ℓ₂, r₂)` are **independent** when `ℓ₁ < r₁ < ℓ₂ < r₂` or
`ℓ₂ < r₂ < ℓ₁ < r₁`. -/
def AreIndependent (c₁ c₂ : Fin n × Fin n) : Prop :=
  (c₁.1 < c₁.2 ∧ c₁.2 < c₂.1 ∧ c₂.1 < c₂.2) ∨ (c₂.1 < c₂.2 ∧ c₂.2 < c₁.1 ∧ c₁.1 < c₁.2)

/-- Unfolding lemma for `AreIndependent`. -/
theorem areIndependent_def (c₁ c₂ : Fin n × Fin n) :
    AreIndependent c₁ c₂ ↔
      (c₁.1 < c₁.2 ∧ c₁.2 < c₂.1 ∧ c₂.1 < c₂.2) ∨ (c₂.1 < c₂.2 ∧ c₂.2 < c₁.1 ∧ c₁.1 < c₁.2) :=
  Iff.rfl

/-- Decidable relation instance for `AreIndependent`. -/
instance decidableAreIndependent : DecidableRel (@AreIndependent n) := fun c₁ c₂ ↦
  inferInstanceAs (Decidable
    ((c₁.1 < c₁.2 ∧ c₁.2 < c₂.1 ∧ c₂.1 < c₂.2) ∨ (c₂.1 < c₂.2 ∧ c₂.2 < c₁.1 ∧ c₁.1 < c₁.2)))

/-- Symmetric relation property for `AreIndependent`. -/
theorem AreIndependent.symm {c₁ c₂ : Fin n × Fin n} (h : AreIndependent c₁ c₂) :
    AreIndependent c₂ c₁ :=
  Or.symm h

/-- `AreIndependent` is irreflexive. -/
theorem not_areIndependent_self (c : Fin n × Fin n) : ¬ AreIndependent c c := by
  rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact lt_asymm h1 h2

/-- Crossing and nesting are mutually exclusive. -/
theorem not_areNesting_of_areCrossing {c₁ c₂ : Fin n × Fin n} (h : AreCrossing c₁ c₂) :
    ¬ AreNesting c₁ c₂ := by
  rcases h with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> rintro (⟨g1, _, g3⟩ | ⟨g1, _, g3⟩)
  · exact lt_asymm h3 g3
  · exact lt_asymm h1 g1
  · exact lt_asymm h1 g1
  · exact lt_asymm h3 g3

/-- Crossing and independence are mutually exclusive. -/
theorem not_areIndependent_of_areCrossing {c₁ c₂ : Fin n × Fin n} (h : AreCrossing c₁ c₂) :
    ¬ AreIndependent c₁ c₂ := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · rintro (g | g)
    · rcases g with ⟨_, g2, _⟩; exact lt_asymm h2 g2
    · rcases g with ⟨g1, g2, _⟩; exact lt_asymm h1 (g1.trans g2)
  · rintro (g | g)
    · rcases g with ⟨g1, g2, _⟩; exact lt_asymm h1 (g1.trans g2)
    · rcases g with ⟨_, g2, _⟩; exact lt_asymm h2 g2

/-- Nesting and independence are mutually exclusive. -/
theorem not_areIndependent_of_areNesting {c₁ c₂ : Fin n × Fin n} (h : AreNesting c₁ c₂) :
    ¬ AreIndependent c₁ c₂ := by
  rcases h with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
  · rintro (g | g)
    · rcases g with ⟨_, g2, g3⟩; exact lt_asymm h3 (g2.trans g3)
    · rcases g with ⟨g1, g2, _⟩; exact lt_asymm h1 (g1.trans g2)
  · rintro (g | g)
    · rcases g with ⟨g1, g2, _⟩; exact lt_asymm h1 (g1.trans g2)
    · rcases g with ⟨_, g2, g3⟩; exact lt_asymm h3 (g2.trans g3)

/-- **Trichotomy for distinct chords**: any two distinct chords `c₁ ≠ c₂` of a linear chord diagram
either cross, nest, or are independent. -/
theorem chord_relation_trichotomy {b : ℕ} {D : PartialMatching n b} {c₁ c₂ : Fin n × Fin n}
    (hc₁ : c₁ ∈ D.arcs) (hc₂ : c₂ ∈ D.arcs) (hne : c₁ ≠ c₂) :
    AreCrossing c₁ c₂ ∨ AreNesting c₁ c₂ ∨ AreIndependent c₁ c₂ := by
  have hl1r1 := left_lt_right_of_mem_arcs hc₁
  have hl2r2 := left_lt_right_of_mem_arcs hc₂
  have hl1l2 := fst_ne_fst_of_mem_arcs_ne hc₁ hc₂ hne
  have hr1r2 := snd_ne_snd_of_mem_arcs_ne hc₁ hc₂ hne
  have hr1l2 := (fst_ne_snd_of_mem_arcs hc₂ hc₁).symm
  have hl1r2 := fst_ne_snd_of_mem_arcs hc₁ hc₂
  rcases lt_or_gt_of_ne hl1l2 with hll | hll
  · rcases lt_or_gt_of_ne hr1l2 with hrl | hrl
    · exact Or.inr (Or.inr (Or.inl ⟨hl1r1, hrl, hl2r2⟩))
    · rcases lt_or_gt_of_ne hr1r2 with hrr | hrr
      · exact Or.inl (Or.inl ⟨hll, hrl, hrr⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨hll, hl2r2, hrr⟩))
  · rcases lt_or_gt_of_ne hl1r2 with hlr | hlr
    · rcases lt_or_gt_of_ne hr1r2 with hrr | hrr
      · exact Or.inr (Or.inl (Or.inr ⟨hll, hl1r1, hrr⟩))
      · exact Or.inl (Or.inr ⟨hll, hlr, hrr⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hl2r2, hlr, hl1r1⟩))

/-- A finite set `S` of chords forms a **$k$-crossing** when `S.card = k` and every pair of
distinct chords in `S` crosses. -/
def IsKCrossing (k : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  S.card = k ∧ ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → AreCrossing c₁ c₂

/-- Unfolding lemma for `IsKCrossing`. -/
theorem isKCrossing_def (k : ℕ) (S : Finset (Fin n × Fin n)) :
    IsKCrossing k S ↔ S.card = k ∧ ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → AreCrossing c₁ c₂ :=
  Iff.rfl

/-- Decidable predicate instance for `IsKCrossing`. -/
instance decidableIsKCrossing (k : ℕ) (S : Finset (Fin n × Fin n)) :
    Decidable (IsKCrossing k S) :=
  inferInstanceAs (Decidable (S.card = k ∧ ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → AreCrossing c₁ c₂))

/-- A finite set `S` of chords forms a **$k$-nesting** when `S.card = k` and every pair of
distinct chords in `S` nests. -/
def IsKNesting (k : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  S.card = k ∧ ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → AreNesting c₁ c₂

/-- Unfolding lemma for `IsKNesting`. -/
theorem isKNesting_def (k : ℕ) (S : Finset (Fin n × Fin n)) :
    IsKNesting k S ↔ S.card = k ∧ ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → AreNesting c₁ c₂ :=
  Iff.rfl

/-- Decidable predicate instance for `IsKNesting`. -/
instance decidableIsKNesting (k : ℕ) (S : Finset (Fin n × Fin n)) :
    Decidable (IsKNesting k S) :=
  inferInstanceAs (Decidable (S.card = k ∧ ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → AreNesting c₁ c₂))

/-- Any subset of a $k$-crossing is a $|T|$-crossing. -/
theorem IsKCrossing.subset {k : ℕ} {S T : Finset (Fin n × Fin n)} (hS : IsKCrossing k S)
    (hTS : T ⊆ S) : IsKCrossing T.card T :=
  ⟨rfl, fun _ hc₁ _ hc₂ hne ↦ hS.2 _ (hTS hc₁) _ (hTS hc₂) hne⟩

/-- Any subset of a $k$-nesting is a $|T|$-nesting. -/
theorem IsKNesting.subset {k : ℕ} {S T : Finset (Fin n × Fin n)} (hS : IsKNesting k S)
    (hTS : T ⊆ S) : IsKNesting T.card T :=
  ⟨rfl, fun _ hc₁ _ hc₂ hne ↦ hS.2 _ (hTS hc₁) _ (hTS hc₂) hne⟩

/-- Ordered-endpoint characterization of a $k$-crossing `S ⊆ D.arcs`: `IsKCrossing k S` holds iff
there is a bijection `f : Fin k ≃ S` ordered by left endpoints (`ℓ₀ < ℓ₁ < ⋯ < ℓ_{k-1}`) whose
right endpoints satisfy `r₀ < r₁ < ⋯ < r_{k-1}` and for which every left endpoint strictly
precedes every right endpoint (`ℓ_i < r_j`). -/
theorem isKCrossing_iff_exists_orderEmb {b : ℕ} {D : PartialMatching n b} {k : ℕ}
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ D.arcs) :
    IsKCrossing k S ↔
      ∃ f : Fin k ≃ S,
        StrictMono (fun i ↦ (f i).1.1) ∧
        StrictMono (fun i ↦ (f i).1.2) ∧
        ∀ i j : Fin k, (f i).1.1 < (f j).1.2 := by
  constructor
  · rintro ⟨hcard, hpair⟩
    have hcard_fst : (S.image Prod.fst).card = k := by
      rw [Finset.card_image_of_injOn
        (fun x hx y hy hxy ↦ by
          by_contra hne
          exact fst_ne_fst_of_mem_arcs_ne (hS hx) (hS hy) hne hxy), hcard]
    let e := (S.image Prod.fst).orderIsoOfFin hcard_fst
    have hmem_arcs : ∀ i : Fin k, ((e i).1, D.val (e i).1) ∈ S := by
      intro i
      obtain ⟨c, hcS, hcfst⟩ := Finset.mem_image.mp (e i).2
      have hcval := val_fst_eq_snd_of_mem_arcs (hS hcS)
      rwa [← hcfst, hcval, Prod.mk.eta]
    have hinj : Function.Injective
        (fun i : Fin k ↦ (⟨((e i).1, D.val (e i).1), hmem_arcs i⟩ : S)) := by
      intro i j hij
      apply e.injective
      apply Subtype.ext
      exact congrArg Prod.fst (congrArg Subtype.val hij)
    let f : Fin k ≃ S := Equiv.ofBijective _ ⟨hinj,
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hinj, by simp [Fintype.card_coe, hcard]⟩ |>.2⟩
    have hmono_l : StrictMono (fun i ↦ (f i).1.1) := fun i j hij ↦ e.strictMono hij
    have hcross_lt : ∀ {i j : Fin k}, i < j →
        (f i).1.1 < (f j).1.1 ∧ (f j).1.1 < (f i).1.2 ∧ (f i).1.2 < (f j).1.2 := by
      intro i j hij
      have hne : (f i).1 ≠ (f j).1 := fun h ↦ (hmono_l hij).ne (congrArg Prod.fst h)
      rcases hpair _ (f i).2 _ (f j).2 hne with h1 | ⟨h1, _, _⟩
      · exact h1
      · exact absurd (hmono_l hij) (lt_asymm h1)
    refine ⟨f, hmono_l, fun i j hij ↦ (hcross_lt hij).2.2, fun i j ↦ ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hcross_lt hij).1.trans ((hcross_lt hij).2.1.trans (hcross_lt hij).2.2)
    · exact left_lt_right_of_mem_arcs (hS (f i).2)
    · exact (hcross_lt hji).2.1
  · rintro ⟨f, hmono_l, hmono_r, hlr⟩
    have hcard : S.card = k := by
      have hc := Fintype.card_congr f
      simpa [Fintype.card_coe] using hc.symm
    refine ⟨hcard, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
    set i := f.symm ⟨c₁, hc₁⟩
    set j := f.symm ⟨c₂, hc₂⟩
    have hfi : (f i).1 = c₁ := congrArg Subtype.val (f.apply_symm_apply ⟨c₁, hc₁⟩)
    have hfj : (f j).1 = c₂ := congrArg Subtype.val (f.apply_symm_apply ⟨c₂, hc₂⟩)
    have hij_ne : i ≠ j := fun h ↦ hne (by rw [← hfi, ← hfj, h])
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · rw [← hfi, ← hfj]
      exact Or.inl ⟨hmono_l hij, hlr j i, hmono_r hij⟩
    · rw [← hfi, ← hfj]
      exact Or.inr ⟨hmono_l hji, hlr i j, hmono_r hji⟩

/-- Ordered-endpoint characterization of a $k$-nesting `S ⊆ D.arcs`: `IsKNesting k S` holds iff
there is a bijection `f : Fin k ≃ S` ordered by left endpoints (`ℓ₀ < ℓ₁ < ⋯ < ℓ_{k-1}`) whose
right endpoints are strictly antitone (`r_{k-1} < ⋯ < r₁ < r₀`) with `ℓ_i < r_j` for all `i, j`. -/
theorem isKNesting_iff_exists_orderEmb {b : ℕ} {D : PartialMatching n b} {k : ℕ}
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ D.arcs) :
    IsKNesting k S ↔
      ∃ f : Fin k ≃ S,
        StrictMono (fun i ↦ (f i).1.1) ∧
        StrictAnti (fun i ↦ (f i).1.2) ∧
        ∀ i j : Fin k, (f i).1.1 < (f j).1.2 := by
  constructor
  · rintro ⟨hcard, hpair⟩
    have hcard_fst : (S.image Prod.fst).card = k := by
      rw [Finset.card_image_of_injOn
        (fun x hx y hy hxy ↦ by
          by_contra hne
          exact fst_ne_fst_of_mem_arcs_ne (hS hx) (hS hy) hne hxy), hcard]
    let e := (S.image Prod.fst).orderIsoOfFin hcard_fst
    have hmem_arcs : ∀ i : Fin k, ((e i).1, D.val (e i).1) ∈ S := by
      intro i
      obtain ⟨c, hcS, hcfst⟩ := Finset.mem_image.mp (e i).2
      have hcval := val_fst_eq_snd_of_mem_arcs (hS hcS)
      rwa [← hcfst, hcval, Prod.mk.eta]
    have hinj : Function.Injective
        (fun i : Fin k ↦ (⟨((e i).1, D.val (e i).1), hmem_arcs i⟩ : S)) := by
      intro i j hij
      apply e.injective
      apply Subtype.ext
      exact congrArg Prod.fst (congrArg Subtype.val hij)
    let f : Fin k ≃ S := Equiv.ofBijective _ ⟨hinj,
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hinj, by simp [Fintype.card_coe, hcard]⟩ |>.2⟩
    have hmono_l : StrictMono (fun i ↦ (f i).1.1) := fun i j hij ↦ e.strictMono hij
    have hnest_lt : ∀ {i j : Fin k}, i < j →
        (f i).1.1 < (f j).1.1 ∧ (f j).1.1 < (f j).1.2 ∧ (f j).1.2 < (f i).1.2 := by
      intro i j hij
      have hne : (f i).1 ≠ (f j).1 := fun h ↦ (hmono_l hij).ne (congrArg Prod.fst h)
      rcases hpair _ (f i).2 _ (f j).2 hne with h1 | ⟨h1, _, _⟩
      · exact h1
      · exact absurd (hmono_l hij) (lt_asymm h1)
    refine ⟨f, hmono_l, fun i j hij ↦ (hnest_lt hij).2.2, fun i j ↦ ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hnest_lt hij).1.trans (hnest_lt hij).2.1
    · exact left_lt_right_of_mem_arcs (hS (f i).2)
    · exact (left_lt_right_of_mem_arcs (hS (f i).2)).trans (hnest_lt hji).2.2
  · rintro ⟨f, hmono_l, hanti_r, hlr⟩
    have hcard : S.card = k := by
      have hc := Fintype.card_congr f
      simpa [Fintype.card_coe] using hc.symm
    refine ⟨hcard, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
    set i := f.symm ⟨c₁, hc₁⟩
    set j := f.symm ⟨c₂, hc₂⟩
    have hfi : (f i).1 = c₁ := congrArg Subtype.val (f.apply_symm_apply ⟨c₁, hc₁⟩)
    have hfj : (f j).1 = c₂ := congrArg Subtype.val (f.apply_symm_apply ⟨c₂, hc₂⟩)
    have hij_ne : i ≠ j := fun h ↦ hne (by rw [← hfi, ← hfj, h])
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · rw [← hfi, ← hfj]
      exact Or.inl ⟨hmono_l hij, hlr j j, hanti_r hij⟩
    · rw [← hfi, ← hfj]
      exact Or.inr ⟨hmono_l hji, hlr i i, hanti_r hji⟩

end ChordRelations

/-! ### Chord obstruction -/

section ChordObstruction

variable {n b : ℕ}

/-- The open endpoint-gap set `U = (ℓ₁, ℓ₂) ∪ (r₁, r₂)` (using unordered open intervals `Set.uIoo`)
between two chords `c₁ = (ℓ₁, r₁)` and `c₂ = (ℓ₂, r₂)`. -/
def chordBetweenSet (c₁ c₂ : Fin n × Fin n) : Set (Fin n) :=
  Set.uIoo c₁.1 c₂.1 ∪ Set.uIoo c₁.2 c₂.2

/-- Unfolding lemma for `chordBetweenSet`. -/
theorem chordBetweenSet_def (c₁ c₂ : Fin n × Fin n) :
    chordBetweenSet c₁ c₂ = Set.uIoo c₁.1 c₂.1 ∪ Set.uIoo c₁.2 c₂.2 :=
  rfl

/-- Membership characterization for `chordBetweenSet`. -/
@[simp]
theorem mem_chordBetweenSet_iff (c₁ c₂ : Fin n × Fin n) (x : Fin n) :
    x ∈ chordBetweenSet c₁ c₂ ↔ x ∈ Set.uIoo c₁.1 c₂.1 ∨ x ∈ Set.uIoo c₁.2 c₂.2 :=
  Iff.rfl

/-- Symmetry of `chordBetweenSet`. -/
theorem chordBetweenSet_comm (c₁ c₂ : Fin n × Fin n) :
    chordBetweenSet c₁ c₂ = chordBetweenSet c₂ c₁ := by
  simp only [chordBetweenSet, Set.uIoo_comm]

/-- Two chords `c₁` and `c₂` in `D` are **chord obstructed** if some chord `c'' ∈ D.arcs` has at
least one endpoint in `chordBetweenSet c₁ c₂`. -/
def IsChordObstructed (D : PartialMatching n b) (c₁ c₂ : Fin n × Fin n) : Prop :=
  ∃ c'' ∈ D.arcs, c''.1 ∈ chordBetweenSet c₁ c₂ ∨ c''.2 ∈ chordBetweenSet c₁ c₂

/-- Unfolding lemma for `IsChordObstructed`. -/
theorem isChordObstructed_def (D : PartialMatching n b) (c₁ c₂ : Fin n × Fin n) :
    IsChordObstructed D c₁ c₂ ↔
      ∃ c'' ∈ D.arcs, c''.1 ∈ chordBetweenSet c₁ c₂ ∨ c''.2 ∈ chordBetweenSet c₁ c₂ :=
  Iff.rfl

/-- Decidable instance for `IsChordObstructed`. -/
instance decidableIsChordObstructed (D : PartialMatching n b) (c₁ c₂ : Fin n × Fin n) :
    Decidable (IsChordObstructed D c₁ c₂) :=
  decidable_of_iff
    (∃ c'' ∈ D.arcs,
      ((min c₁.1 c₂.1 < c''.1 ∧ c''.1 < max c₁.1 c₂.1) ∨
        (min c₁.2 c₂.2 < c''.1 ∧ c''.1 < max c₁.2 c₂.2)) ∨
      ((min c₁.1 c₂.1 < c''.2 ∧ c''.2 < max c₁.1 c₂.1) ∨
        (min c₁.2 c₂.2 < c''.2 ∧ c''.2 < max c₁.2 c₂.2)))
    (by simp [IsChordObstructed, chordBetweenSet, Set.uIoo])

/-- Symmetry of `IsChordObstructed`. -/
theorem IsChordObstructed.symm {D : PartialMatching n b} {c₁ c₂ : Fin n × Fin n}
    (h : IsChordObstructed D c₁ c₂) : IsChordObstructed D c₂ c₁ := by
  rcases h with ⟨c'', hc'', hmem⟩
  exact ⟨c'', hc'', chordBetweenSet_comm c₁ c₂ ▸ hmem⟩

/-- A chord is never chord-obstructed with itself. -/
theorem not_isChordObstructed_self (D : PartialMatching n b) (c : Fin n × Fin n) :
    ¬ IsChordObstructed D c c := by
  rintro ⟨_, _, h | h⟩ <;> simp [chordBetweenSet] at h

/-- `IsChordObstructed D c₁ c₂` holds iff `chordBetweenSet c₁ c₂` contains some paired vertex
`x` (`D.val x ≠ x`). -/
theorem isChordObstructed_iff_exists_nonfixed (D : PartialMatching n b) (c₁ c₂ : Fin n × Fin n) :
    IsChordObstructed D c₁ c₂ ↔ ∃ x ∈ chordBetweenSet c₁ c₂, D.val x ≠ x := by
  constructor
  · rintro ⟨c'', hc'', hx | hx⟩
    · refine ⟨c''.1, hx, ?_⟩
      rw [val_fst_eq_snd_of_mem_arcs hc'']
      exact (left_lt_right_of_mem_arcs hc'').ne'
    · refine ⟨c''.2, hx, ?_⟩
      rw [val_snd_eq_fst_of_mem_arcs hc'']
      exact (left_lt_right_of_mem_arcs hc'').ne
  · rintro ⟨x, hxU, hx⟩
    obtain ⟨c'', hc'', rfl | rfl⟩ := exists_mem_arcs_of_val_ne hx
    · exact ⟨c'', hc'', Or.inl hxU⟩
    · exact ⟨c'', hc'', Or.inr hxU⟩

/-- Two independent chords in `D.arcs` are always chord obstructed (by themselves). -/
theorem areIndependent_implies_isChordObstructed {D : PartialMatching n b} {c₁ c₂ : Fin n × Fin n}
    (hc₁ : c₁ ∈ D.arcs) (hc₂ : c₂ ∈ D.arcs) (hind : AreIndependent c₁ c₂) :
    IsChordObstructed D c₁ c₂ := by
  rcases hind with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · refine ⟨c₁, hc₁, Or.inr (Or.inl ?_)⟩
    rw [Set.uIoo_of_lt (h1.trans h2)]
    exact ⟨h1, h2⟩
  · refine ⟨c₂, hc₂, Or.inr (Or.inl ?_)⟩
    rw [Set.uIoo_of_gt (h1.trans h2)]
    exact ⟨h1, h2⟩

/-- Two chords `c₁, c₂` are **consecutive** in a chord set `S` (in left-endpoint order) when
`c₁, c₂ ∈ S`, `c₁.1 < c₂.1`, and no chord of `S` has left endpoint strictly between `c₁.1` and
`c₂.1`. -/
def AreConsecutiveChords (S : Finset (Fin n × Fin n)) (c₁ c₂ : Fin n × Fin n) : Prop :=
  c₁ ∈ S ∧ c₂ ∈ S ∧ c₁.1 < c₂.1 ∧ ∀ c ∈ S, c.1 ≤ c₁.1 ∨ c₂.1 ≤ c.1

/-- Decidable instance for `AreConsecutiveChords`. -/
instance decidableAreConsecutiveChords (S : Finset (Fin n × Fin n)) (c₁ c₂ : Fin n × Fin n) :
    Decidable (AreConsecutiveChords S c₁ c₂) :=
  inferInstanceAs
    (Decidable (c₁ ∈ S ∧ c₂ ∈ S ∧ c₁.1 < c₂.1 ∧ ∀ c ∈ S, c.1 ≤ c₁.1 ∨ c₂.1 ≤ c.1))

/-- A finite set of chords `S` is **chord obstructed** in `D` if some pair of consecutive chords
`c₁, c₂` in `S` (in left-endpoint order) is chord obstructed. -/
def IsChordSetObstructed (D : PartialMatching n b) (S : Finset (Fin n × Fin n)) : Prop :=
  ∃ c₁ ∈ S, ∃ c₂ ∈ S, AreConsecutiveChords S c₁ c₂ ∧ IsChordObstructed D c₁ c₂

/-- Decidable instance for `IsChordSetObstructed`. -/
instance decidableIsChordSetObstructed (D : PartialMatching n b) (S : Finset (Fin n × Fin n)) :
    Decidable (IsChordSetObstructed D S) :=
  inferInstanceAs
    (Decidable (∃ c₁ ∈ S, ∃ c₂ ∈ S, AreConsecutiveChords S c₁ c₂ ∧ IsChordObstructed D c₁ c₂))

end ChordObstruction

/-! ### Segments, segment partition, and chord-subset deletion -/

section Segments

variable {n b : ℕ}

/-- A nonempty subset `S ⊆ D.arcs` is an **unobstructed nesting** when all distinct pairs in `S`
nest and no two consecutive chords of `S` (in left-endpoint order) are chord obstructed. -/
def IsUnobstructedNesting (D : PartialMatching n b) (S : Finset (Fin n × Fin n)) : Prop :=
  S.Nonempty ∧ S ⊆ D.arcs ∧
    (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → AreNesting c₁ c₂) ∧
    ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁.1 < c₂.1 → (∀ c ∈ S, c.1 ≤ c₁.1 ∨ c₂.1 ≤ c.1) →
      ¬ IsChordObstructed D c₁ c₂

/-- Unfolding lemma for `IsUnobstructedNesting`. -/
theorem isUnobstructedNesting_def (D : PartialMatching n b) (S : Finset (Fin n × Fin n)) :
    IsUnobstructedNesting D S ↔
      S.Nonempty ∧ S ⊆ D.arcs ∧
        (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → AreNesting c₁ c₂) ∧
        ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁.1 < c₂.1 → (∀ c ∈ S, c.1 ≤ c₁.1 ∨ c₂.1 ≤ c.1) →
          ¬ IsChordObstructed D c₁ c₂ :=
  Iff.rfl

/-- Characterization of `IsUnobstructedNesting` in terms of `IsKNesting` and
`¬ IsChordSetObstructed`. -/
theorem isUnobstructedNesting_iff (D : PartialMatching n b) (S : Finset (Fin n × Fin n)) :
    IsUnobstructedNesting D S ↔
      S.Nonempty ∧ S ⊆ D.arcs ∧ IsKNesting S.card S ∧ ¬ IsChordSetObstructed D S := by
  refine ⟨fun ⟨hne, hsub, hnest, hunobs⟩ ↦ ⟨hne, hsub, ⟨rfl, hnest⟩, ?_⟩,
    fun ⟨hne, hsub, ⟨_, hnest⟩, hunobs⟩ ↦ ⟨hne, hsub, hnest, ?_⟩⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, ⟨_, _, hlt, hconsec⟩, hobs⟩
    exact hunobs c₁ hc₁ c₂ hc₂ hlt hconsec hobs
  · intro c₁ hc₁ c₂ hc₂ hlt hconsec hobs
    exact hunobs ⟨c₁, hc₁, c₂, hc₂, ⟨hc₁, hc₂, hlt, hconsec⟩, hobs⟩

/-- Decidable instance for `IsUnobstructedNesting`. -/
instance decidableIsUnobstructedNesting (D : PartialMatching n b) (S : Finset (Fin n × Fin n)) :
    Decidable (IsUnobstructedNesting D S) :=
  decidable_of_iff
    (S ≠ ∅ ∧ S ⊆ D.arcs ∧ IsKNesting S.card S ∧ ¬ IsChordSetObstructed D S)
    (by rw [isUnobstructedNesting_iff, Finset.nonempty_iff_ne_empty])

/-- A **segment** of `D` is a maximal unobstructed nesting in `D.arcs`. -/
def IsSegment (D : PartialMatching n b) (S : Finset (Fin n × Fin n)) : Prop :=
  Maximal (IsUnobstructedNesting D) S

/-- Unfolding lemma for `IsSegment`. -/
theorem isSegment_def (D : PartialMatching n b) (S : Finset (Fin n × Fin n)) :
    IsSegment D S ↔ Maximal (IsUnobstructedNesting D) S :=
  Iff.rfl

/-- One-step segment adjacency: `c₁` and `c₂` are nested chords in `D.arcs` with `c₁.1 < c₂.1`
that are not chord obstructed. -/
def SegStep (D : PartialMatching n b) (c₁ c₂ : Fin n × Fin n) : Prop :=
  c₁ ∈ D.arcs ∧ c₂ ∈ D.arcs ∧ c₁.1 < c₂.1 ∧ c₂.2 < c₁.2 ∧ ¬ IsChordObstructed D c₁ c₂

/-- Unfolding lemma for `SegStep`. -/
theorem segStep_def (D : PartialMatching n b) (c₁ c₂ : Fin n × Fin n) :
    SegStep D c₁ c₂ ↔
      c₁ ∈ D.arcs ∧ c₂ ∈ D.arcs ∧ c₁.1 < c₂.1 ∧ c₂.2 < c₁.2 ∧ ¬ IsChordObstructed D c₁ c₂ :=
  Iff.rfl

/-- If `SegStep D c₁ c₂` holds, then `c₁` and `c₂` nest. -/
theorem SegStep.areNesting {D : PartialMatching n b} {c₁ c₂ : Fin n × Fin n}
    (h : SegStep D c₁ c₂) : AreNesting c₁ c₂ :=
  Or.inl ⟨h.2.2.1, left_lt_right_of_mem_arcs h.2.1, h.2.2.2.1⟩

/-- Every chord `c₁` has at most one inner `SegStep` neighbor `c₂`. -/
theorem segStep_unique_right {D : PartialMatching n b} {c₁ c₂ c₃ : Fin n × Fin n}
    (h12 : SegStep D c₁ c₂) (h13 : SegStep D c₁ c₃) : c₂ = c₃ := by
  by_contra hne
  have hlt23 := fst_ne_fst_of_mem_arcs_ne h12.2.1 h13.2.1 hne
  rcases lt_or_gt_of_ne hlt23 with h23 | h32
  · apply h13.2.2.2.2
    refine ⟨c₂, h12.2.1, Or.inl (Or.inl ?_)⟩
    rw [Set.uIoo_of_lt h13.2.2.1]
    exact ⟨h12.2.2.1, h23⟩
  · apply h12.2.2.2.2
    refine ⟨c₃, h13.2.1, Or.inl (Or.inl ?_)⟩
    rw [Set.uIoo_of_lt h12.2.2.1]
    exact ⟨h13.2.2.1, h32⟩

/-- Every chord `c₃` has at most one outer `SegStep` neighbor `c₁`. -/
theorem segStep_unique_left {D : PartialMatching n b} {c₁ c₂ c₃ : Fin n × Fin n}
    (h13 : SegStep D c₁ c₃) (h23 : SegStep D c₂ c₃) : c₁ = c₂ := by
  by_contra hne
  have hlt12 := fst_ne_fst_of_mem_arcs_ne h13.1 h23.1 hne
  rcases lt_or_gt_of_ne hlt12 with h12 | h21
  · apply h13.2.2.2.2
    refine ⟨c₂, h23.1, Or.inl (Or.inl ?_)⟩
    rw [Set.uIoo_of_lt h13.2.2.1]
    exact ⟨h12, h23.2.2.1⟩
  · apply h23.2.2.2.2
    refine ⟨c₁, h13.1, Or.inl (Or.inl ?_)⟩
    rw [Set.uIoo_of_lt h23.2.2.1]
    exact ⟨h21, h13.2.2.1⟩

/-- If `c₁` and `c₂` are in `D.arcs` with `c₁.1 < c₂.1`, `AreNesting c₁ c₂`, and
`¬ IsChordObstructed D c₁ c₂`, then `SegStep D c₁ c₂` holds. -/
theorem segStep_of_areNesting_not_obstructed {D : PartialMatching n b} {c₁ c₂ : Fin n × Fin n}
    (hc₁ : c₁ ∈ D.arcs) (hc₂ : c₂ ∈ D.arcs) (hl : c₁.1 < c₂.1) (hnest : AreNesting c₁ c₂)
    (hunobs : ¬ IsChordObstructed D c₁ c₂) : SegStep D c₁ c₂ := by
  refine ⟨hc₁, hc₂, hl, ?_, hunobs⟩
  rcases hnest with ⟨_, _, hr⟩ | ⟨h', _, _⟩
  · exact hr
  · exact absurd hl (lt_asymm h')

/-- Transitivity of `SegStep`: if `SegStep D c₁ c₂` and `SegStep D c₂ c₃`, then `c₁` and `c₃`
strictly nest (`c₁.1 < c₃.1` and `c₃.2 < c₁.2`). -/
theorem SegStep.trans_nest {D : PartialMatching n b} {c₁ c₂ c₃ : Fin n × Fin n}
    (h12 : SegStep D c₁ c₂) (h23 : SegStep D c₂ c₃) : c₁.1 < c₃.1 ∧ c₃.2 < c₁.2 :=
  ⟨h12.2.2.1.trans h23.2.2.1, h23.2.2.2.1.trans h12.2.2.2.1⟩

/-- Equivalence relation on chords generated by `SegStep D`. -/
def segRel (D : PartialMatching n b) (c₁ c₂ : Fin n × Fin n) : Prop :=
  Relation.EqvGen (SegStep D) c₁ c₂

/-- Unfolding lemma for `segRel`. -/
theorem segRel_def (D : PartialMatching n b) (c₁ c₂ : Fin n × Fin n) :
    segRel D c₁ c₂ ↔ Relation.EqvGen (SegStep D) c₁ c₂ :=
  Iff.rfl

/-- `segRel D` is an equivalence relation on `Fin n × Fin n`. -/
theorem segRel_equivalence (D : PartialMatching n b) : Equivalence (segRel D) where
  refl _ := Relation.EqvGen.refl _
  symm h := Relation.EqvGen.symm _ _ h
  trans h1 h2 := Relation.EqvGen.trans _ _ _ h1 h2

/-- Setoid whose equivalence classes on `D.arcs` are the segments of `D`. -/
def segSetoid (D : PartialMatching n b) : Setoid (Fin n × Fin n) :=
  ⟨segRel D, segRel_equivalence D⟩

/-- Characterization of `(segSetoid D).r`. -/
@[simp]
theorem segSetoid_r_iff (D : PartialMatching n b) (c₁ c₂ : Fin n × Fin n) :
    (segSetoid D).r c₁ c₂ ↔ Relation.EqvGen (SegStep D) c₁ c₂ :=
  Iff.rfl

/-- The **segment partition** `S` of `D.arcs` as a `Finpartition D.arcs`. -/
noncomputable def segmentPartition (D : PartialMatching n b) : Finpartition D.arcs := by
  classical
  exact Finpartition.ofSetSetoid (segSetoid D) D.arcs

/-- Membership characterization for `(segmentPartition D).parts` in terms of `segSetoid D`
equivalence classes. -/
theorem mem_segmentPartition_parts_iff_exists (D : PartialMatching n b)
    (S : Finset (Fin n × Fin n)) :
    S ∈ (segmentPartition D).parts ↔
      ∃ a ∈ D.arcs,
        S = @Finset.filter _ (fun c ↦ (segSetoid D).r a c) (Classical.decPred _) D.arcs := by
  classical
  simp only [segmentPartition, Finpartition.ofSetSetoid_parts, Finset.mem_image]
  constructor
  · rintro ⟨a, haD, rfl⟩
    refine ⟨a, haD, ?_⟩
    ext c
    simp only [Finset.mem_filter]
  · rintro ⟨a, haD, rfl⟩
    refine ⟨a, haD, ?_⟩
    ext c
    simp only [Finset.mem_filter]

/-- Membership characterization inside any part `T ∈ (segmentPartition D).parts` containing `u₀`. -/
theorem mem_part_segmentPartition_iff {D : PartialMatching n b} {T : Finset (Fin n × Fin n)}
    {u₀ : Fin n × Fin n} (hT : T ∈ (segmentPartition D).parts) (hu₀ : u₀ ∈ T)
    (z : Fin n × Fin n) :
    z ∈ T ↔ z ∈ D.arcs ∧ Relation.EqvGen (SegStep D) u₀ z := by
  classical
  obtain ⟨a, _, rfl⟩ := (mem_segmentPartition_parts_iff_exists D T).mp hT
  rw [Finset.mem_filter, segSetoid_r_iff] at hu₀ ⊢
  exact ⟨fun ⟨hzD, haz⟩ ↦ ⟨hzD, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hu₀.2) haz⟩,
    fun ⟨hzD, hu₀z⟩ ↦ ⟨hzD, Relation.EqvGen.trans _ _ _ hu₀.2 hu₀z⟩⟩

/-- Backwards determinism confluence: two `SegStep` chains ending at the same chord `b` compare by
common prefix. -/
private theorem rtc_segStep_confluence_left {D : PartialMatching n b} {a b c : Fin n × Fin n}
    (h1 : Relation.ReflTransGen (SegStep D) a b) (h2 : Relation.ReflTransGen (SegStep D) c b) :
    Relation.ReflTransGen (SegStep D) a c ∨ Relation.ReflTransGen (SegStep D) c a := by
  induction h2 generalizing a with
  | refl => exact Or.inl h1
  | @tail d e hcd hde ih =>
    rcases Relation.ReflTransGen.cases_tail h1 with rfl | ⟨u, hau, hue⟩
    · exact Or.inr (hcd.tail hde)
    · have hu : u = d := segStep_unique_left hue hde
      subst hu
      exact ih hau

/-- Forwards determinism confluence: two `SegStep` chains starting at the same chord `b` compare by
common prefix. -/
private theorem rtc_segStep_confluence_right {D : PartialMatching n b} {a b c : Fin n × Fin n}
    (h1 : Relation.ReflTransGen (SegStep D) b a) (h2 : Relation.ReflTransGen (SegStep D) b c) :
    Relation.ReflTransGen (SegStep D) a c ∨ Relation.ReflTransGen (SegStep D) c a := by
  induction h1 generalizing c with
  | refl => exact Or.inl h2
  | @tail d e hbd hde ih =>
    rcases ih h2 with hdc | hcd
    · rcases Relation.ReflTransGen.cases_head hdc with rfl | ⟨w, hdw, hwc⟩
      · exact Or.inr (Relation.ReflTransGen.single hde)
      · have hw : e = w := segStep_unique_right hde hdw
        subst hw
        exact Or.inl hwc
    · exact Or.inr (hcd.tail hde)

/-- Any two chords in the same equivalence class of `segRel D` are connected by a directed
`Relation.ReflTransGen (SegStep D)` chain in one of the two directions. -/
private theorem eqvGen_segStep_iff_rtc {D : PartialMatching n b} {x y : Fin n × Fin n} :
    Relation.EqvGen (SegStep D) x y ↔
      Relation.ReflTransGen (SegStep D) x y ∨ Relation.ReflTransGen (SegStep D) y x := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Or.inl (Relation.ReflTransGen.single hab)
    | refl a => exact Or.inl Relation.ReflTransGen.refl
    | symm a b _ ih => exact Or.symm ih
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact rtc_segStep_confluence_left h1 h2
      · exact rtc_segStep_confluence_right h1 h2
      · exact Or.inr (h2.trans h1)
  · rintro (h | h)
    · induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hbc ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc)
    · induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hbc ih =>
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hbc)) ih

/-- Strict ordering along a non-empty `ReflTransGen (SegStep D)` chain. -/
private theorem rtc_segStep_strict {D : PartialMatching n b} {x y : Fin n × Fin n}
    (h : Relation.ReflTransGen (SegStep D) x y) (hne : x ≠ y) :
    x ∈ D.arcs ∧ y ∈ D.arcs ∧ x.1 < y.1 ∧ y.2 < x.2 := by
  induction h with
  | refl => exact (hne rfl).elim
  | @tail u v hxu huv ih =>
    rcases eq_or_ne x u with rfl | hxu_ne
    · exact ⟨huv.1, huv.2.1, huv.2.2.1, huv.2.2.2.1⟩
    · obtain ⟨hx, _, hxl, hxr⟩ := ih hxu_ne
      exact ⟨hx, huv.2.1, hxl.trans huv.2.2.1, huv.2.2.2.1.trans hxr⟩

/-- Internal helper: any unobstructed nesting `T` yields `ReflTransGen (SegStep D)` between any
two chords `x, y ∈ T` with `x.1 < y.1`. -/
private theorem rtc_segStep_of_isUnobstructedNesting {D : PartialMatching n b}
    {T : Finset (Fin n × Fin n)} (hT : IsUnobstructedNesting D T) {x y : Fin n × Fin n}
    (hxT : x ∈ T) (hyT : y ∈ T) (hxy : x.1 < y.1) :
    Relation.ReflTransGen (SegStep D) x y := by
  have hchain : ∀ (m : ℕ) (u v : Fin n × Fin n), u ∈ T → v ∈ T → u.1 < v.1 →
      (T.filter fun z ↦ u.1 < z.1 ∧ z.1 < v.1).card = m →
      Relation.ReflTransGen (SegStep D) u v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro u v huT hvT huv hcard
      by_cases hm0 : m = 0
      · subst hm0
        rw [Finset.card_eq_zero] at hcard
        have hunobs : ¬ IsChordObstructed D u v := by
          refine hT.2.2.2 u huT v hvT huv fun z hzT ↦ ?_
          by_contra! hbetween
          have hmem : z ∈ T.filter fun w ↦ u.1 < w.1 ∧ w.1 < v.1 :=
            Finset.mem_filter.mpr ⟨hzT, hbetween⟩
          rw [hcard] at hmem
          exact Finset.notMem_empty _ hmem
        have hnest : AreNesting u v :=
          hT.2.2.1 u huT v hvT (fun h ↦ lt_irrefl _ (h ▸ huv))
        exact Relation.ReflTransGen.single
          (segStep_of_areNesting_not_obstructed (hT.2.1 huT) (hT.2.1 hvT) huv hnest hunobs)
      · obtain ⟨z, hzF⟩ := Finset.card_ne_zero.mp (hcard ▸ hm0)
        rw [Finset.mem_filter] at hzF
        have hsub1 : (T.filter fun w ↦ u.1 < w.1 ∧ w.1 < z.1) ⊂
            (T.filter fun w ↦ u.1 < w.1 ∧ w.1 < v.1) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, hw.2.1, hw.2.2.trans hzF.2.2⟩
          · have hzmem : z ∈ T.filter fun w ↦ u.1 < w.1 ∧ w.1 < v.1 :=
              Finset.mem_filter.mpr hzF
            rw [← heq, Finset.mem_filter] at hzmem
            exact lt_irrefl _ hzmem.2.2
        have hsub2 : (T.filter fun w ↦ z.1 < w.1 ∧ w.1 < v.1) ⊂
            (T.filter fun w ↦ u.1 < w.1 ∧ w.1 < v.1) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, hzF.2.1.trans hw.2.1, hw.2.2⟩
          · have hzmem : z ∈ T.filter fun w ↦ u.1 < w.1 ∧ w.1 < v.1 :=
              Finset.mem_filter.mpr hzF
            rw [← heq, Finset.mem_filter] at hzmem
            exact lt_irrefl _ hzmem.2.1
        exact (ih _ (hcard ▸ Finset.card_lt_card hsub1) u z huT hzF.1 hzF.2.1 rfl).trans
          (ih _ (hcard ▸ Finset.card_lt_card hsub2) z v hzF.1 hvT hzF.2.2 rfl)
  exact hchain _ x y hxT hyT hxy rfl

/-- Each equivalence class `{c ∈ D.arcs | (segSetoid D).r a c}` for `a ∈ D.arcs` is a segment. -/
private theorem isSegment_segClass (D : PartialMatching n b) (a : Fin n × Fin n)
    (haD : a ∈ D.arcs) :
    IsSegment D (@Finset.filter _ (fun c ↦ (segSetoid D).r a c) (Classical.decPred _) D.arcs) := by
  set Sa := @Finset.filter _ (fun c ↦ (segSetoid D).r a c) (Classical.decPred _) D.arcs
  have hmem_iff (c : Fin n × Fin n) :
      c ∈ Sa ↔ c ∈ D.arcs ∧ Relation.EqvGen (SegStep D) a c := by
    simp only [Sa, Finset.mem_filter]
    rfl
  have hunob : IsUnobstructedNesting D Sa := by
    refine ⟨⟨a, (hmem_iff a).mpr ⟨haD, Relation.EqvGen.refl _⟩⟩,
      fun c hc ↦ ((hmem_iff c).mp hc).1, ?_, ?_⟩
    · intro c₁ hc₁ c₂ hc₂ hne
      obtain ⟨hc1D, hr1⟩ := (hmem_iff c₁).mp hc₁
      obtain ⟨hc2D, hr2⟩ := (hmem_iff c₂).mp hc₂
      have hr12 := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr1) hr2
      rcases eqvGen_segStep_iff_rtc.mp hr12 with h12 | h21
      · obtain ⟨_, _, hl, hr⟩ := rtc_segStep_strict h12 hne
        exact Or.inl ⟨hl, left_lt_right_of_mem_arcs hc2D, hr⟩
      · obtain ⟨_, _, hl, hr⟩ := rtc_segStep_strict h21 hne.symm
        exact Or.inr ⟨hl, left_lt_right_of_mem_arcs hc1D, hr⟩
    · intro c₁ hc₁ c₂ hc₂ hlt hconsec
      obtain ⟨_, hr1⟩ := (hmem_iff c₁).mp hc₁
      obtain ⟨_, hr2⟩ := (hmem_iff c₂).mp hc₂
      have hr12 := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr1) hr2
      rcases eqvGen_segStep_iff_rtc.mp hr12 with h12 | h21
      · rcases Relation.ReflTransGen.cases_tail h12 with rfl | ⟨u, h1u, huc2⟩
        · exact absurd hlt (lt_irrefl _)
        · rcases eq_or_ne c₁ u with rfl | hne1u
          · exact huc2.2.2.2.2
          · exfalso
            obtain ⟨_, huD, hl1u, _⟩ := rtc_segStep_strict h1u hne1u
            have huSa : u ∈ Sa := (hmem_iff u).mpr ⟨huD,
              Relation.EqvGen.trans _ _ _ hr1 (eqvGen_segStep_iff_rtc.mpr (Or.inl h1u))⟩
            rcases hconsec u huSa with hle | hge
            · exact hle.not_gt hl1u
            · exact hge.not_gt huc2.2.2.1
      · exfalso
        obtain ⟨_, _, hl21, _⟩ := rtc_segStep_strict h21 (fun h ↦ lt_irrefl _ (h ▸ hlt))
        exact lt_asymm hlt hl21
  refine ⟨hunob, fun T hT hST ↦ ?_⟩
  intro c hcT
  have hcD : c ∈ D.arcs := hT.2.1 hcT
  by_cases hca : c = a
  · rw [hca]; exact (hmem_iff a).mpr ⟨haD, Relation.EqvGen.refl _⟩
  · have haT : a ∈ T := hST ((hmem_iff a).mpr ⟨haD, Relation.EqvGen.refl _⟩)
    rw [hmem_iff]
    refine ⟨hcD, ?_⟩
    rcases lt_or_gt_of_ne (fst_ne_fst_of_mem_arcs_ne hcD haD hca) with hca_lt | hac_lt
    · exact eqvGen_segStep_iff_rtc.mpr
        (Or.inr (rtc_segStep_of_isUnobstructedNesting hT hcT haT hca_lt))
    · exact eqvGen_segStep_iff_rtc.mpr
        (Or.inl (rtc_segStep_of_isUnobstructedNesting hT haT hcT hac_lt))

/-- Characterization of the parts of `segmentPartition D`: a finset `S` belongs to
`(segmentPartition D).parts` iff `IsSegment D S`. -/
theorem mem_segmentPartition_iff {D : PartialMatching n b} {S : Finset (Fin n × Fin n)} :
    S ∈ (segmentPartition D).parts ↔ IsSegment D S := by
  classical
  simp only [segmentPartition, Finpartition.ofSetSetoid_parts, Finset.mem_image]
  constructor
  · rintro ⟨a, haD, rfl⟩
    convert isSegment_segClass D a haD
  · intro hSeg
    obtain ⟨c₀, hc₀⟩ := hSeg.1.1
    have hc₀D : c₀ ∈ D.arcs := hSeg.1.2.1 hc₀
    let P : Finset (Fin n × Fin n) := {c ∈ D.arcs | (segSetoid D).r c₀ c}
    refine ⟨c₀, hc₀D, ?_⟩
    have hP_isSeg : IsSegment D P := by
      convert isSegment_segClass D c₀ hc₀D
    have hsub : S ⊆ P := by
      intro c hcS
      have hcD : c ∈ D.arcs := hSeg.1.2.1 hcS
      simp only [P, Finset.mem_filter]
      refine ⟨hcD, ?_⟩
      by_cases hcc₀ : c = c₀
      · subst hcc₀; exact Relation.EqvGen.refl _
      · rcases lt_or_gt_of_ne (fst_ne_fst_of_mem_arcs_ne hcD hc₀D hcc₀) with hlt | hgt
        · exact eqvGen_segStep_iff_rtc.mpr
            (Or.inr (rtc_segStep_of_isUnobstructedNesting hSeg.1 hcS hc₀ hlt))
        · exact eqvGen_segStep_iff_rtc.mpr
            (Or.inl (rtc_segStep_of_isUnobstructedNesting hSeg.1 hc₀ hcS hgt))
    have hsup : P ⊆ S := hSeg.2 hP_isSeg.1 hsub
    exact show P = S from Finset.Subset.antisymm hsup hsub

/-- Underlying endpoint map for `deleteChords D R`: preserves `D.val x` when the arc incident to
`x` lies in `D.arcs \ R`, and fixes `x` otherwise. -/
def deleteChordsVal (D : PartialMatching n b) (R : Finset (Fin n × Fin n)) (x : Fin n) : Fin n :=
  if (x, D.val x) ∈ D.arcs \ R ∨ (D.val x, x) ∈ D.arcs \ R then D.val x else x

/-- `deleteChordsVal D R` is an involution on `Fin n`. -/
theorem deleteChordsVal_involutive (D : PartialMatching n b) (R : Finset (Fin n × Fin n)) :
    Function.Involutive (deleteChordsVal D R) := by
  intro x
  by_cases h : (x, D.val x) ∈ D.arcs \ R ∨ (D.val x, x) ∈ D.arcs \ R
  · simp only [deleteChordsVal, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, D.apply_apply,
      ite_eq_left_iff.mpr fun hc ↦ (hc h.symm).elim]
  · simp only [deleteChordsVal, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]

/-- The opener count of `deleteChordsVal D R` equals `(D.arcs \ R).card`. -/
theorem card_openers_deleteChordsVal (D : PartialMatching n b) (R : Finset (Fin n × Fin n)) :
    (Finset.univ.filter fun x ↦ x < deleteChordsVal D R x).card = (D.arcs \ R).card := by
  refine Finset.card_bij (fun x _ ↦ (x, D.val x)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨_, hxlt⟩ := hx
    unfold deleteChordsVal at hxlt
    split_ifs at hxlt with h
    · rcases h with hmem | hmem
      · exact hmem
      · exact absurd hxlt (lt_asymm (left_lt_right_of_mem_arcs (Finset.mem_sdiff.mp hmem).1))
    · exact absurd hxlt (lt_irrefl x)
  · intro x₁ _ x₂ _ h
    exact (Prod.ext_iff.mp h).1
  · intro c hc
    have hcD : c ∈ D.arcs := (Finset.mem_sdiff.mp hc).1
    refine ⟨c.1, ?_, Prod.ext rfl (val_fst_eq_snd_of_mem_arcs hcD)⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlt := left_lt_right_of_mem_arcs hcD
    have hval := val_fst_eq_snd_of_mem_arcs hcD
    have hor : (c.1, D.val c.1) ∈ D.arcs \ R ∨ (D.val c.1, c.1) ∈ D.arcs \ R :=
      Or.inl (by rwa [hval])
    unfold deleteChordsVal
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc hor).elim, hval]
    exact hlt

/-- Deletion of a chord subset `R` from `D`, keeping `D.arcs \ R` and fixing endpoints of `R`. -/
def deleteChords (D : PartialMatching n b) (R : Finset (Fin n × Fin n)) :
    PartialMatching n (D.arcs \ R).card where
  val := (deleteChordsVal_involutive D R).toPerm (deleteChordsVal D R)
  involutive := deleteChordsVal_involutive D R
  card_openers := card_openers_deleteChordsVal D R

/-- Characterization of the chords of `deleteChords D R`. -/
theorem mem_arcs_deleteChords_iff {D : PartialMatching n b} {R : Finset (Fin n × Fin n)}
    {c : Fin n × Fin n} :
    c ∈ (deleteChords D R).arcs ↔ c ∈ D.arcs \ R := by
  rw [PartialMatching.mem_arcs_iff]
  have hcoe : ((deleteChords D R).val : Fin n → Fin n) = deleteChordsVal D R :=
    Function.Involutive.coe_toPerm (deleteChordsVal_involutive D R)
  rw [hcoe]
  constructor
  · rintro ⟨hlt, hval⟩
    unfold deleteChordsVal at hval
    split_ifs at hval with h
    · rcases h with hmem | hmem
      · rwa [hval] at hmem
      · exact absurd (hval ▸ hlt)
          (lt_asymm (left_lt_right_of_mem_arcs (Finset.mem_sdiff.mp hmem).1))
    · exact absurd (hval ▸ hlt) (lt_irrefl c.1)
  · intro hc
    have hcD : c ∈ D.arcs := (Finset.mem_sdiff.mp hc).1
    have hlt := left_lt_right_of_mem_arcs hcD
    have hval := val_fst_eq_snd_of_mem_arcs hcD
    have hor : (c.1, D.val c.1) ∈ D.arcs \ R ∨ (D.val c.1, c.1) ∈ D.arcs \ R :=
      Or.inl (by rwa [hval])
    unfold deleteChordsVal
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc hor).elim]
    exact ⟨hlt, hval⟩

/-- The chord set of `deleteChords D R` equals `D.arcs \ R`. -/
@[simp]
theorem arcs_deleteChords (D : PartialMatching n b) (R : Finset (Fin n × Fin n)) :
    (deleteChords D R).arcs = D.arcs \ R := by
  ext c
  exact mem_arcs_deleteChords_iff

end Segments

/-! ### Intersection graph, weighted vertex covers, and $\mathbb{F}_2$-genus -/

section IntersectionGraphAndGenus

variable {n b : ℕ}

/-- The **intersection graph** `G` of a linear chord diagram `D`: vertices are the chords
`D.arcs`, and two chords are adjacent iff they cross. -/
def intersectionGraph (D : PartialMatching n b) : SimpleGraph D.arcs where
  Adj c₁ c₂ := AreCrossing c₁.1 c₂.1
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun c h ↦ not_areCrossing_self c.1 h⟩

/-- Adjacency characterization for `intersectionGraph D`. -/
@[simp]
theorem intersectionGraph_adj (D : PartialMatching n b) (c₁ c₂ : D.arcs) :
    (intersectionGraph D).Adj c₁ c₂ ↔ AreCrossing c₁.1 c₂.1 :=
  Iff.rfl

/-- Decidable adjacency instance for `intersectionGraph D`. -/
instance decidableRelIntersectionGraphAdj (D : PartialMatching n b) :
    DecidableRel (intersectionGraph D).Adj := fun c₁ c₂ ↦
  inferInstanceAs (Decidable (AreCrossing c₁.1 c₂.1))

/-- Total weight `∑ v ∈ C, w v` of a finite vertex subset `C`. -/
def vertexSetWeight {V : Type*} (w : V → ℕ) (C : Finset V) : ℕ :=
  ∑ v ∈ C, w v

/-- Unfolding lemma for `vertexSetWeight`. -/
theorem vertexSetWeight_def {V : Type*} (w : V → ℕ) (C : Finset V) :
    vertexSetWeight w C = ∑ v ∈ C, w v :=
  rfl

/-- The set of all finite vertex covers of a finite simple graph `G`. -/
noncomputable def finsetVertexCovers {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun C : Finset V ↦ G.IsVertexCover (C : Set V)

/-- Membership characterization for `finsetVertexCovers G`. -/
@[simp]
theorem mem_finsetVertexCovers_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    C ∈ finsetVertexCovers G ↔ G.IsVertexCover (C : Set V) := by
  classical
  simp [finsetVertexCovers]

/-- `Finset.univ` is always a finite vertex cover. -/
theorem univ_mem_finsetVertexCovers {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset.univ ∈ finsetVertexCovers G := by
  rw [mem_finsetVertexCovers_iff]
  simp

/-- `finsetVertexCovers G` is always nonempty. -/
theorem finsetVertexCovers_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (finsetVertexCovers G).Nonempty :=
  ⟨Finset.univ, univ_mem_finsetVertexCovers G⟩

/-- The minimum total weight over all vertex covers of a vertex-weighted finite simple graph. -/
noncomputable def minVertexCoverWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℕ) : ℕ :=
  ((finsetVertexCovers G).image (vertexSetWeight w)).min'
    ((finsetVertexCovers_nonempty G).image _)

/-- Unfolding lemma for `minVertexCoverWeight`. -/
theorem minVertexCoverWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ) :
    minVertexCoverWeight G w =
      ((finsetVertexCovers G).image (vertexSetWeight w)).min'
        ((finsetVertexCovers_nonempty G).image _) :=
  rfl

/-- Characterization of `minVertexCoverWeight G w` via a witness cover `C₀` and lower bound. -/
theorem minVertexCoverWeight_eq_of_witness {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℕ) (C₀ : Finset V) (W₀ : ℕ)
    (hC₀ : G.IsVertexCover (C₀ : Set V)) (hw₀ : vertexSetWeight w C₀ = W₀)
    (hlb : ∀ C : Finset V, G.IsVertexCover (C : Set V) → W₀ ≤ vertexSetWeight w C) :
    minVertexCoverWeight G w = W₀ := by
  apply le_antisymm
  · exact (Finset.min'_le _ _
      (Finset.mem_image_of_mem _ ((mem_finsetVertexCovers_iff G C₀).mpr hC₀))).trans_eq hw₀
  · rw [minVertexCoverWeight_def, Finset.le_min'_iff]
    intro y hy
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hy
    exact hlb C ((mem_finsetVertexCovers_iff G C).mp hC)

/-- The minimum cardinality over all vertex covers of minimum weight in `(G, w)`. -/
noncomputable def minCardMinWeightVertexCoverNum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℕ) : ℕ := by
  classical
  have hne : ((finsetVertexCovers G).filter
      fun C : Finset V ↦ vertexSetWeight w C = minVertexCoverWeight G w).Nonempty := by
    obtain ⟨C, hC, hmin⟩ :=
      Finset.exists_min_image (finsetVertexCovers G) (vertexSetWeight w)
        (finsetVertexCovers_nonempty G)
    refine ⟨C, Finset.mem_filter.mpr ⟨hC, le_antisymm ?_ ?_⟩⟩
    · rw [minVertexCoverWeight_def, Finset.le_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨C', hC', rfl⟩
      exact hmin C' hC'
    · exact Finset.min'_le ((finsetVertexCovers G).image (vertexSetWeight w))
        (vertexSetWeight w C) (Finset.mem_image_of_mem _ hC)
  exact (((finsetVertexCovers G).filter
    fun C : Finset V ↦ vertexSetWeight w C = minVertexCoverWeight G w).image Finset.card).min'
    (hne.image _)

/-- Characterization of `minCardMinWeightVertexCoverNum G w` via a minimum-weight witness `C₀`
and cardinality lower bound among minimum-weight covers. -/
theorem minCardMinWeightVertexCoverNum_eq_of_witness {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℕ) (C₀ : Finset V) (W₀ k : ℕ)
    (hC₀ : G.IsVertexCover (C₀ : Set V)) (hw₀ : vertexSetWeight w C₀ = W₀)
    (hk₀ : C₀.card = k)
    (hlb_w : ∀ C : Finset V, G.IsVertexCover (C : Set V) → W₀ ≤ vertexSetWeight w C)
    (hlb_c : ∀ C : Finset V, G.IsVertexCover (C : Set V) →
      vertexSetWeight w C = W₀ → k ≤ C.card) :
    minCardMinWeightVertexCoverNum G w = k := by
  classical
  have hminw := minVertexCoverWeight_eq_of_witness G w C₀ W₀ hC₀ hw₀ hlb_w
  apply le_antisymm
  · have hmem : C₀ ∈ (finsetVertexCovers G).filter
        fun C ↦ vertexSetWeight w C = minVertexCoverWeight G w :=
      Finset.mem_filter.mpr ⟨(mem_finsetVertexCovers_iff G C₀).mpr hC₀, hw₀.trans hminw.symm⟩
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)).trans_eq hk₀
  · unfold minCardMinWeightVertexCoverNum
    rw [Finset.le_min'_iff]
    intro y hy
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hCvc, hCw⟩ := Finset.mem_filter.mp hC
    exact hlb_c C ((mem_finsetVertexCovers_iff G C).mp hCvc) (hCw.trans hminw)

/-- The complement `V \ I` is a vertex cover of `G` iff `I` is an independent set. -/
theorem compl_isVertexCover_iff_isIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) :
    G.IsVertexCover ((Finset.univ \ I : Finset V) : Set V) ↔ G.IsIndepSet (I : Set V) := by
  rw [Finset.coe_sdiff, Finset.coe_univ, ← Set.compl_eq_univ_sdiff, G.isVertexCover_compl]

/-- The complement `V \ C` is an independent set of `G` iff `C` is a vertex cover. -/
theorem compl_isIndepSet_iff_isVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) :
    G.IsIndepSet ((Finset.univ \ C : Finset V) : Set V) ↔ G.IsVertexCover (C : Set V) := by
  rw [Finset.coe_sdiff, Finset.coe_univ, ← Set.compl_eq_univ_sdiff,
    G.isIndepSet_compl_iff_isVertexCover]

/-- Weight complementarity: `weight(C) + weight(V \ C) = weight(V)`. -/
theorem vertexSetWeight_add_compl {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℕ) (C : Finset V) :
    vertexSetWeight w C + vertexSetWeight w (Finset.univ \ C) = ∑ v : V, w v := by
  unfold vertexSetWeight
  rw [← Finset.sum_union (Finset.disjoint_sdiff),
    Finset.union_sdiff_of_subset (Finset.subset_univ C)]

/-- A vertex cover `C` has minimum weight among all vertex covers iff its complement `V \ C` has
maximum weight among all independent sets. -/
theorem isMinWeightVertexCover_iff_compl_isMaxWeightIndepSet {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (w : V → ℕ) (C : Finset V) :
    (G.IsVertexCover (C : Set V) ∧ ∀ C' : Finset V, G.IsVertexCover (C' : Set V) →
      vertexSetWeight w C ≤ vertexSetWeight w C') ↔
    (G.IsIndepSet ((Finset.univ \ C : Finset V) : Set V) ∧
      ∀ I : Finset V, G.IsIndepSet (I : Set V) →
        vertexSetWeight w I ≤ vertexSetWeight w (Finset.univ \ C)) := by
  rw [compl_isIndepSet_iff_isVertexCover]
  refine and_congr_right fun _ ↦ ⟨fun hmin I hI ↦ ?_, fun hmax C' hC' ↦ ?_⟩
  · have hC' : G.IsVertexCover ((Finset.univ \ I : Finset V) : Set V) :=
      (compl_isVertexCover_iff_isIndepSet G I).mpr hI
    have hle := hmin (Finset.univ \ I) hC'
    have hsum1 := vertexSetWeight_add_compl w C
    have hsum2 := vertexSetWeight_add_compl w (Finset.univ \ I)
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ I)] at hsum2
    omega
  · have hI : G.IsIndepSet ((Finset.univ \ C' : Finset V) : Set V) :=
      (compl_isIndepSet_iff_isVertexCover G C').mpr hC'
    have hle := hmax (Finset.univ \ C') hI
    have hsum1 := vertexSetWeight_add_compl w C
    have hsum2 := vertexSetWeight_add_compl w C'
    omega

/-- The rank $\mathrm{rank}(G)$ of the adjacency matrix of a finite simple graph `G` with
coefficients in $\mathbb{R}$. -/
noncomputable def adjRankReal {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (G.adjMatrix ℝ).rank

/-- Unfolding lemma for `adjRankReal`. -/
theorem adjRankReal_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjRankReal G = (G.adjMatrix ℝ).rank := by
  unfold adjRankReal
  congr 1
  ext i j
  simp [SimpleGraph.adjMatrix_apply]

/-- The rank $\mathrm{rank}_p(G)$ of the adjacency matrix of a finite simple graph `G` with
coefficients in $\mathbb{F}_p$ (`ZMod p`). -/
noncomputable def adjRankModP {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℕ) : ℕ := by
  classical
  exact (G.adjMatrix (ZMod p)).rank

/-- Unfolding lemma for `adjRankModP`. -/
theorem adjRankModP_def {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℕ) [DecidableRel G.Adj] :
    adjRankModP G p = (G.adjMatrix (ZMod p)).rank := by
  unfold adjRankModP
  congr 1
  ext i j
  simp [SimpleGraph.adjMatrix_apply]

/-- The rank of the adjacency matrix of a finite simple graph `G` over `ZMod 2`. -/
noncomputable def modTwoRank {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  adjRankModP G 2

/-- `modTwoRank G` equals `(G.adjMatrix (ZMod 2)).rank`. -/
theorem modTwoRank_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    modTwoRank G = (G.adjMatrix (ZMod 2)).rank :=
  adjRankModP_def G 2

/-- The **genus** `γ(D)` of a linear chord diagram `D`: half of the `ZMod 2`-rank of the adjacency
matrix of its intersection graph. -/
noncomputable def genus (D : PartialMatching n b) : ℕ :=
  modTwoRank (intersectionGraph D) / 2

/-- Unfolding lemma for `genus`. -/
theorem genus_def (D : PartialMatching n b) :
    genus D = modTwoRank (intersectionGraph D) / 2 :=
  rfl

end IntersectionGraphAndGenus

end Papers.arxiv_2512_19939
