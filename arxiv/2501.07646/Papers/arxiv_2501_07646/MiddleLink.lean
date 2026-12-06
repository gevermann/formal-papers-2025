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

public import Papers.arxiv_2501_07646.Defs

import PaperLib.Combinatorics.Configuration.LeviGraph

/-!
# Horizontal Color Classes, Middle Links, and Conditions $\mathsf{T}_1$--$\mathsf{T}_4$

Equivalence classes (colors) of horizontal edges in product substructures, combinatorial
construction and orientation-invariance of the middle-link simple graph $\mathsf{L}_1(\Pi)$,
combinatorial conditions $\mathsf{T}_1$--$\mathsf{T}_4$ (`IsOrientable`, `HasNoFold`,
`HasNoPattern`, `HasTripleGirth`, `IsValid`), multigraph middle-link half-girth accounting for
fold bigons, equivalences `(1) ↔ (1')`, `(2) ↔ (2')`, and `(1) → (2)`, and a concrete four-cell
counterexample showing that folds must be tracked when $\mathsf{L}_1(\Pi)$ is modeled as a simple
graph, following Section 2.4--2.6 of Manisha Garg and Igor Mineyev, *"On zero-divisors and units
in group rings of torsion-free CAT(0) groups"*, `arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Horizontal color equivalence classes and orientation Dichotomy**:
  `Papers.arxiv_2501_07646.ProductSubstructure.CellLinked`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Color`,
  `Papers.arxiv_2501_07646.ProductSubstructure.colorMap`,
  `Papers.arxiv_2501_07646.ProductSubstructure.numColors`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.agree_or_reverse_on_color`.
- **Middle-link simple graph and orientation invariance**:
  `Papers.arxiv_2501_07646.MiddleDir`,
  `Papers.arxiv_2501_07646.ProductSubstructure.MiddleVert`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.MiddleAdj`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.middleLink`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.middleLinkIso`.
- **Combinatorial conditions $\mathsf{T}_1$--$\mathsf{T}_4$ and validity**:
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.HasNoFold`,
  `Papers.arxiv_2501_07646.ProductSubstructure.SatisfiesT2`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.HasIncidentPair`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.HasNoPattern`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.HasGirthPair`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.HasTripleGirth`,
  `Papers.arxiv_2501_07646.ProductSubstructure.IsValid`,
  `Papers.arxiv_2501_07646.ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.multiMiddleLinkHalfGirth`,
  `Papers.arxiv_2501_07646.ProductSubstructure.exists_hasMultiGirthPair_six_three_iff`,
  `Papers.arxiv_2501_07646.ProductSubstructure.exists_hasMultiTripleGirth_iff`,
  `Papers.arxiv_2501_07646.foldSubstructureCounterexample`,
  `Papers.arxiv_2501_07646.hasGirthPair_six_three_and_not_satisfiesT2_foldSubstructure`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 2.4--2.5 (Convention 9, Definition 11,
    lines 329--450): `CellLinked`, `horizColorSetoid`, `Color`, `colorMap`, `numColors`,
    `MiddleDir`, `MiddleVert`, `MiddleAdj`, `middleLink`, `middleLinkIso`.
  - Section 2.6 (Figure 4, Theorem 16, lines 588--641) and Section 3.2
    (Definition 33, lines 1140--1142): `HasNoFold`, `SatisfiesT2`,
    `HasIncidentPair`, `HasNoPattern`, `HasNoFold.hasNoPattern_iff_six_le_egirth`, `HasGirthPair`,
    `HasTripleGirth`, `IsValid`, `isValid_iff_exists_hasNoFold_and_hasTripleGirth`,
    `multiMiddleLinkHalfGirth`, `HasMultiGirthPair`, `HasMultiTripleGirth`,
    `exists_hasMultiGirthPair_six_three_iff`, `exists_hasMultiTripleGirth_iff`,
    `exists_hasMultiTripleGirth_of_six_three`.

## Source discrepancies

- In Section 2.5 (Definition 11, lines 438--445) and Section 2.6 (Definition 12,
  lines 489--491), $\mathsf{L}_1(\Pi)$ is defined via its edge set as a simple graph, whereas
  Theorem 16 (lines 620--633) recalls Mineyev (2024), where $\mathsf{L}_1(\Pi)$ is the
  geometric 1-complex link (a multigraph in which a fold produces a 2-cycle of half-girth $1$).
  Under simple-graph edge collapse, `foldSubstructureCounterexample` on `Fin 5 × Fin 4` satisfies
  `HasGirthPair 6 3` (hence `HasTripleGirth`) while failing `SatisfiesT2`, refuting `(1) → (1')`
  and `(2) → (2')` unless folds are tracked via `multiMiddleLinkHalfGirth` (or `HasNoFold`).
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

/-- Endpoint direction tag (`inDir` or `outDir`) for middle-link vertices `P.Color × MiddleDir`. -/
inductive MiddleDir | inDir | outDir deriving DecidableEq, Repr

namespace MiddleDir
/-- Enumeration `{inDir, outDir}` on `MiddleDir`. -/
instance instFintype : Fintype MiddleDir := ⟨{.inDir, .outDir}, fun d ↦ by cases d <;> simp⟩

/-- Involutive swap exchanging `inDir` and `outDir`. -/
@[expose] def swap : MiddleDir → MiddleDir | .inDir => .outDir | .outDir => .inDir

lemma swap_def (d : MiddleDir) :
    d.swap = match d with | .inDir => .outDir | .outDir => .inDir := by rfl

@[simp, grind =] theorem swap_inDir : swap .inDir = .outDir := by rfl
@[simp, grind =] theorem swap_outDir : swap .outDir = .inDir := by rfl
@[simp, grind =] theorem swap_swap (d : MiddleDir) : d.swap.swap = d := by cases d <;> rfl
end MiddleDir

namespace ProductSubstructure
section MiddleLinkAndConditions
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Symmetric step relation linking horizontal edges paired in a `2`-cell of `P`. -/
@[expose] def CellLinked (P : ProductSubstructure A B) (e₁ e₂ : P.HorizEdge) : Prop :=
  (∃ (a a' : A) (b b' : B) (C : Finset (A × B)) (hC : C ∈ P.cells) (hc : C.card = 2)
      (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')),
    e₁ = Sum.inl ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩ ∧
      e₂ = Sum.inr ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩) ∨
  (∃ (a a' : A) (b b' : B) (C : Finset (A × B)) (hC : C ∈ P.cells) (hc : C.card = 2)
      (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')),
    e₂ = Sum.inl ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩ ∧
      e₁ = Sum.inr ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩)

lemma cellLinked_def (P : ProductSubstructure A B) (e₁ e₂ : P.HorizEdge) :
    P.CellLinked e₁ e₂ =
      ((∃ (a a' : A) (b b' : B) (C : Finset (A × B)) (hC : C ∈ P.cells) (hc : C.card = 2)
          (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')),
        e₁ = Sum.inl ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩ ∧
          e₂ = Sum.inr ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩) ∨
      (∃ (a a' : A) (b b' : B) (C : Finset (A × B)) (hC : C ∈ P.cells) (hc : C.card = 2)
          (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')),
        e₂ = Sum.inl ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩ ∧
          e₁ = Sum.inr ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩)) := by rfl

/-- Symmetry of `CellLinked`. -/
theorem CellLinked.symm {P : ProductSubstructure A B} {e₁ e₂ : P.HorizEdge}
    (h : P.CellLinked e₁ e₂) : P.CellLinked e₂ e₁ := Or.symm h

/-- Color equivalence relation (`Setoid`) on `P.HorizEdge` generated by `P.CellLinked`. -/
@[expose] def horizColorSetoid (P : ProductSubstructure A B) : Setoid P.HorizEdge :=
  Relation.EqvGen.setoid P.CellLinked

/-- Quotient type of horizontal edge colors (equivalence classes) of `P`. -/
@[expose] def Color (P : ProductSubstructure A B) : Type _ := Quotient P.horizColorSetoid

/-- Finite type instance on `P.Color`. -/
noncomputable instance instFintypeColor (P : ProductSubstructure A B) : Fintype P.Color := by
  classical exact @Quotient.fintype _ _ P.horizColorSetoid fun _ _ ↦ Classical.propDecidable _

/-- Color quotient map `κ : P.HorizEdge → P.Color`. -/
@[expose] def colorMap (P : ProductSubstructure A B) : P.HorizEdge → P.Color :=
  Quotient.mk P.horizColorSetoid

lemma colorMap_def (P : ProductSubstructure A B) :
    P.colorMap = Quotient.mk P.horizColorSetoid := by rfl

/-- Surjectivity of `P.colorMap`. -/
theorem colorMap_surjective (P : ProductSubstructure A B) : Function.Surjective P.colorMap :=
  @Quotient.mk_surjective _ P.horizColorSetoid

/-- Exact equality criterion for `P.colorMap` in terms of `Relation.EqvGen P.CellLinked`. -/
theorem colorMap_eq_iff {P : ProductSubstructure A B} {e₁ e₂ : P.HorizEdge} :
    P.colorMap e₁ = P.colorMap e₂ ↔ Relation.EqvGen P.CellLinked e₁ e₂ :=
  Quotient.eq

/-- Number of horizontal color classes `k = |P.Color|`. -/
noncomputable def numColors (P : ProductSubstructure A B) : ℕ := Fintype.card P.Color

lemma numColors_def (P : ProductSubstructure A B) : P.numColors = Fintype.card P.Color := by rfl

/-- Every `2`-cell of `P` assigns the same color to its `A`-edge and its `B`-edge. -/
theorem colorMap_inl_eq_inr_of_mem_cell {P : ProductSubstructure A B} {C : Finset (A × B)}
    (hC : C ∈ P.cells) (hc : C.card = 2) {a a' : A} {b b' : B}
    (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')) :
    P.colorMap (Sum.inl ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩) =
      P.colorMap (Sum.inr ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (.inl ⟨a, a', b, b', C, hC, hc, h1, h2, hne, rfl, rfl⟩))

/-- Agreement of two orientations `O₁, O₂` on a horizontal edge `e`. -/
@[expose] def Orientation.AgreesOn {P : ProductSubstructure A B} (O₁ O₂ : P.Orientation) :
    P.HorizEdge → Prop
  | Sum.inl e => ∀ a a' : A, e.1 = s(a, a') → (O₁.horizA.Adj a a' ↔ O₂.horizA.Adj a a')
  | Sum.inr e => ∀ b b' : B, e.1 = s(b, b') → (O₁.horizB.Adj b b' ↔ O₂.horizB.Adj b b')

/-- Opposite orientation of `O₁, O₂` on a horizontal edge `e`. -/
@[expose] def Orientation.ReversesOn {P : ProductSubstructure A B} (O₁ O₂ : P.Orientation) :
    P.HorizEdge → Prop
  | Sum.inl e => ∀ a a' : A, e.1 = s(a, a') → (O₁.horizA.Adj a a' ↔ O₂.horizA.Adj a' a)
  | Sum.inr e => ∀ b b' : B, e.1 = s(b, b') → (O₁.horizB.Adj b b' ↔ O₂.horizB.Adj b' b)

private lemma agrees_or_reverses_aux {V : Type*} {G : SimpleGraph V} {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsOrientationOf G) (h₂ : D₂.IsOrientationOf G) {x y : V} (he : G.Adj x y) :
    (∀ u v : V, s(x, y) = s(u, v) → (D₁.Adj u v ↔ D₂.Adj u v)) ∨
      (∀ u v : V, s(x, y) = s(u, v) → (D₁.Adj u v ↔ D₂.Adj v u)) := by
  rcases h₁.adj_or_adj_of_adj he with d1 | d1 <;> rcases h₂.adj_or_adj_of_adj he with d2 | d2
  · exact .inl fun u v h ↦ (Sym2.eq_iff.mp h).elim (fun ⟨rfl, rfl⟩ ↦ iff_of_true d1 d2)
      fun ⟨rfl, rfl⟩ ↦ iff_of_false (h₁.isOriented.not_adj_symm d1) (h₂.isOriented.not_adj_symm d2)
  · exact .inr fun u v h ↦ (Sym2.eq_iff.mp h).elim (fun ⟨rfl, rfl⟩ ↦ iff_of_true d1 d2)
      fun ⟨rfl, rfl⟩ ↦ iff_of_false (h₁.isOriented.not_adj_symm d1) (h₂.isOriented.not_adj_symm d2)
  · refine .inr fun u v h ↦ (Sym2.eq_iff.mp h).elim ?_ fun ⟨rfl, rfl⟩ ↦ iff_of_true d1 d2
    rintro ⟨rfl, rfl⟩
    exact iff_of_false (h₁.isOriented.not_adj_symm d1) (h₂.isOriented.not_adj_symm d2)
  · refine .inl fun u v h ↦ (Sym2.eq_iff.mp h).elim ?_ fun ⟨rfl, rfl⟩ ↦ iff_of_true d1 d2
    rintro ⟨rfl, rfl⟩
    exact iff_of_false (h₁.isOriented.not_adj_symm d1) (h₂.isOriented.not_adj_symm d2)

private lemma agreesOn_or_reversesOn {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) (e : P.HorizEdge) : O₁.AgreesOn O₂ e ∨ O₁.ReversesOn O₂ e := by
  rcases e with ⟨eA, heA⟩ | ⟨eB, heB⟩
  · induction eA using Sym2.ind with | h x y =>
    exact agrees_or_reverses_aux O₁.isOrientationA O₂.isOrientationA heA
  · induction eB using Sym2.ind with | h x y =>
    exact agrees_or_reverses_aux O₁.isOrientationB O₂.isOrientationB heB

private lemma not_agreesOn_and_reversesOn {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) (e : P.HorizEdge) : ¬ (O₁.AgreesOn O₂ e ∧ O₁.ReversesOn O₂ e) := by
  rintro ⟨hag, hrev⟩; rcases e with ⟨eA, heA⟩ | ⟨eB, heB⟩
  · induction eA using Sym2.ind with | h a a' =>
    have hiff := (hag a a' rfl).symm.trans (hrev a a' rfl)
    rcases O₂.isOrientationA.adj_or_adj_of_adj heA with h2 | h2
    exacts [O₂.isOrientationA.isOriented.not_adj_symm h2 (hiff.mp h2),
      O₂.isOrientationA.isOriented.not_adj_symm h2 (hiff.mpr h2)]
  · induction eB using Sym2.ind with | h b b' =>
    have hiff := (hag b b' rfl).symm.trans (hrev b b' rfl)
    rcases O₂.isOrientationB.adj_or_adj_of_adj heB with h2 | h2
    exacts [O₂.isOrientationB.isOriented.not_adj_symm h2 (hiff.mp h2),
      O₂.isOrientationB.isOriented.not_adj_symm h2 (hiff.mpr h2)]

private lemma agreesOn_iff_of_step {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) {a a' : A} {b b' : B} {C : Finset (A × B)}
    (hC : C ∈ P.cells) (hc : C.card = 2) (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C)
    (hne : (a, b) ≠ (a', b')) :
    O₁.AgreesOn O₂ (Sum.inl ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩) ↔
      O₁.AgreesOn O₂ (Sum.inr ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩) := by
  set eA : P.HorizEdge := Sum.inl ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩
  set eB : P.HorizEdge := Sum.inr ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩
  have hc₁ : O₁.horizA.Adj a a' ↔ O₁.horizB.Adj b b' :=
    (O₁.compat hC hc h1 h2 hne).elim (fun ⟨ha, hb⟩ ↦ iff_of_true ha hb) fun ⟨ha', hb'⟩ ↦
      iff_of_false (O₁.isOrientationA.isOriented.not_adj_symm ha')
        (O₁.isOrientationB.isOriented.not_adj_symm hb')
  have hc₂ : O₂.horizA.Adj a a' ↔ O₂.horizB.Adj b b' :=
    (O₂.compat hC hc h1 h2 hne).elim (fun ⟨ha, hb⟩ ↦ iff_of_true ha hb) fun ⟨ha', hb'⟩ ↦
      iff_of_false (O₂.isOrientationA.isOriented.not_adj_symm ha')
        (O₂.isOrientationB.isOriented.not_adj_symm hb')
  refine ⟨fun hagA ↦ (agreesOn_or_reversesOn O₁ O₂ eB).resolve_right fun hrevB ↦ ?_,
    fun hagB ↦ (agreesOn_or_reversesOn O₁ O₂ eA).resolve_right fun hrevA ↦ ?_⟩
  · have hiff := hc₂.symm.trans ((hagA a a' rfl).symm.trans (hc₁.trans (hrevB b b' rfl)))
    rcases O₂.isOrientationB.adj_or_adj_of_adj ⟨a, a', C, hC, hc, h1, h2, hne⟩ with h | h
    exacts [O₂.isOrientationB.isOriented.not_adj_symm h (hiff.mp h),
      O₂.isOrientationB.isOriented.not_adj_symm h (hiff.mpr h)]
  · have hiff := hc₂.trans ((hagB b b' rfl).symm.trans (hc₁.symm.trans (hrevA a a' rfl)))
    rcases O₂.isOrientationA.adj_or_adj_of_adj ⟨b, b', C, hC, hc, h1, h2, hne⟩ with h | h
    exacts [O₂.isOrientationA.isOriented.not_adj_symm h (hiff.mp h),
      O₂.isOrientationA.isOriented.not_adj_symm h (hiff.mpr h)]

/-- Orientation agreement `O₁.AgreesOn O₂` is invariant along `P.CellLinked` equivalence classes. -/
theorem Orientation.agreesOn_congr {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) {e₁ e₂ : P.HorizEdge} (heqv : Relation.EqvGen P.CellLinked e₁ e₂) :
    O₁.AgreesOn O₂ e₁ ↔ O₁.AgreesOn O₂ e₂ := by
  induction heqv with
  | rel _ _ hxy =>
    rcases hxy with ⟨_, _, _, _, _, hC, hc, h1, h2, hne, rfl, rfl⟩ |
        ⟨_, _, _, _, _, hC, hc, h1, h2, hne, rfl, rfl⟩
    exacts [agreesOn_iff_of_step O₁ O₂ hC hc h1 h2 hne,
      (agreesOn_iff_of_step O₁ O₂ hC hc h1 h2 hne).symm]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma reversesOn_iff_not_agreesOn {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) (e : P.HorizEdge) :
    O₁.ReversesOn O₂ e ↔ ¬ O₁.AgreesOn O₂ e :=
  ⟨fun hr ha ↦ not_agreesOn_and_reversesOn O₁ O₂ e ⟨ha, hr⟩,
    fun hna ↦ (agreesOn_or_reversesOn O₁ O₂ e).resolve_left hna⟩

/-- On each color class `c : P.Color`, any two orientations `O₁, O₂` either agree on all edges in
`c` or are exact reverses on all edges in `c`. -/
theorem Orientation.agree_or_reverse_on_color {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) (c : P.Color) :
    (∀ e : P.HorizEdge, P.colorMap e = c → O₁.AgreesOn O₂ e) ∨
      (∀ e : P.HorizEdge, P.colorMap e = c → O₁.ReversesOn O₂ e) := by
  induction c using Quotient.ind with | _ e₀ =>
  rcases agreesOn_or_reversesOn O₁ O₂ e₀ with hag₀ | hrev₀
  · exact .inl fun e he ↦ (O₁.agreesOn_congr O₂ (Quotient.exact he.symm)).mp hag₀
  · refine .inr fun e he ↦ (reversesOn_iff_not_agreesOn O₁ O₂ e).mpr ?_
    rw [← O₁.agreesOn_congr O₂ (Quotient.exact he.symm)]
    exact (reversesOn_iff_not_agreesOn O₁ O₂ e₀).mp hrev₀

/-- Boolean sign tracking whether `O₁` and `O₂` agree (`true`) or reverse (`false`) on color `c`. -/
noncomputable def Orientation.colorAgrees {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) : P.Color → Bool := by
  classical
  exact Quotient.lift (fun e ↦ decide (O₁.AgreesOn O₂ e)) fun _ _ h ↦
    decide_eq_decide.mpr (O₁.agreesOn_congr O₂ h)

/-- Evaluation of `O₁.colorAgrees O₂` on `P.colorMap e` equals `true` iff `O₁.AgreesOn O₂ e`. -/
theorem Orientation.colorAgrees_colorMap_eq_true_iff {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) (e : P.HorizEdge) :
    O₁.colorAgrees O₂ (P.colorMap e) = true ↔ O₁.AgreesOn O₂ e := by
  classical exact decide_eq_true_iff

/-- Evaluation of `O₁.colorAgrees O₂` on `P.colorMap e` equals `false` iff `O₁.ReversesOn O₂ e`. -/
theorem Orientation.colorAgrees_colorMap_eq_false_iff {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) (e : P.HorizEdge) :
    O₁.colorAgrees O₂ (P.colorMap e) = false ↔ O₁.ReversesOn O₂ e := by
  rw [Bool.eq_false_iff, ne_eq, colorAgrees_colorMap_eq_true_iff, reversesOn_iff_not_agreesOn]

/-- Middle vertex type `P.Color × MiddleDir` of the middle-link graph. -/
abbrev MiddleVert (P : ProductSubstructure A B) : Type _ := P.Color × MiddleDir

/-- Color-direction tag of a horizontal arc incident to `v : A ⊕ B` toward or from `w : A ⊕ B`. -/
@[expose] def Orientation.HasIncidentArcTag {P : ProductSubstructure A B} (O : P.Orientation) :
    (A ⊕ B) → (A ⊕ B) → P.MiddleVert → Prop
  | Sum.inl a, Sum.inl a', (c, .outDir) =>
    ∃ h : P.undirHorizGraphA.Adj a a', O.horizA.Adj a a' ∧ P.colorMap (Sum.inl ⟨s(a, a'), h⟩) = c
  | Sum.inl a, Sum.inl a', (c, .inDir) =>
    ∃ h : P.undirHorizGraphA.Adj a' a, O.horizA.Adj a' a ∧ P.colorMap (Sum.inl ⟨s(a', a), h⟩) = c
  | Sum.inr b, Sum.inr b', (c, .outDir) =>
    ∃ h : P.undirHorizGraphB.Adj b b', O.horizB.Adj b b' ∧ P.colorMap (Sum.inr ⟨s(b, b'), h⟩) = c
  | Sum.inr b, Sum.inr b', (c, .inDir) =>
    ∃ h : P.undirHorizGraphB.Adj b' b, O.horizB.Adj b' b ∧ P.colorMap (Sum.inr ⟨s(b', b), h⟩) = c
  | _, _, _ => False

@[simp, grind =] theorem Orientation.hasIncidentArcTag_inl_inl_outDir {P : ProductSubstructure A B}
    (O : P.Orientation) (a a' : A) (c : P.Color) :
    O.HasIncidentArcTag (Sum.inl a) (Sum.inl a') (c, .outDir) ↔
      ∃ h : P.undirHorizGraphA.Adj a a',
        O.horizA.Adj a a' ∧ P.colorMap (Sum.inl ⟨s(a, a'), h⟩) = c := by rfl

@[simp, grind =] theorem Orientation.hasIncidentArcTag_inl_inl_inDir {P : ProductSubstructure A B}
    (O : P.Orientation) (a a' : A) (c : P.Color) :
    O.HasIncidentArcTag (Sum.inl a) (Sum.inl a') (c, .inDir) ↔
      ∃ h : P.undirHorizGraphA.Adj a' a,
        O.horizA.Adj a' a ∧ P.colorMap (Sum.inl ⟨s(a', a), h⟩) = c := by rfl

@[simp, grind =] theorem Orientation.hasIncidentArcTag_inr_inr_outDir {P : ProductSubstructure A B}
    (O : P.Orientation) (b b' : B) (c : P.Color) :
    O.HasIncidentArcTag (Sum.inr b) (Sum.inr b') (c, .outDir) ↔
      ∃ h : P.undirHorizGraphB.Adj b b',
        O.horizB.Adj b b' ∧ P.colorMap (Sum.inr ⟨s(b, b'), h⟩) = c := by rfl

@[simp, grind =] theorem Orientation.hasIncidentArcTag_inr_inr_inDir {P : ProductSubstructure A B}
    (O : P.Orientation) (b b' : B) (c : P.Color) :
    O.HasIncidentArcTag (Sum.inr b) (Sum.inr b') (c, .inDir) ↔
      ∃ h : P.undirHorizGraphB.Adj b' b,
        O.horizB.Adj b' b ∧ P.colorMap (Sum.inr ⟨s(b', b), h⟩) = c := by rfl

@[simp] theorem Orientation.not_hasIncidentArcTag_inl_inr {P : ProductSubstructure A B}
    (O : P.Orientation) (a : A) (b : B) (m : P.MiddleVert) :
    ¬ O.HasIncidentArcTag (Sum.inl a) (Sum.inr b) m := id

@[simp] theorem Orientation.not_hasIncidentArcTag_inr_inl {P : ProductSubstructure A B}
    (O : P.Orientation) (b : B) (a : A) (m : P.MiddleVert) :
    ¬ O.HasIncidentArcTag (Sum.inr b) (Sum.inl a) m := id

/-- Incidence predicate between `v : A ⊕ B` and `m : P.MiddleVert` in the middle-link graph. -/
@[expose] def Orientation.MiddleAdj {P : ProductSubstructure A B} (O : P.Orientation) :
    (A ⊕ B) → P.MiddleVert → Prop
  | Sum.inl a, (c, .outDir) =>
    ∃ a' : A, ∃ h : P.undirHorizGraphA.Adj a a',
      O.horizA.Adj a a' ∧ P.colorMap (Sum.inl ⟨s(a, a'), h⟩) = c
  | Sum.inl a, (c, .inDir) =>
    ∃ a' : A, ∃ h : P.undirHorizGraphA.Adj a' a,
      O.horizA.Adj a' a ∧ P.colorMap (Sum.inl ⟨s(a', a), h⟩) = c
  | Sum.inr b, (c, .outDir) =>
    ∃ b' : B, ∃ h : P.undirHorizGraphB.Adj b b',
      O.horizB.Adj b b' ∧ P.colorMap (Sum.inr ⟨s(b, b'), h⟩) = c
  | Sum.inr b, (c, .inDir) =>
    ∃ b' : B, ∃ h : P.undirHorizGraphB.Adj b' b,
      O.horizB.Adj b' b ∧ P.colorMap (Sum.inr ⟨s(b', b), h⟩) = c

/-- Characterization of `O.MiddleAdj v m` via existence of a partner `w : A ⊕ B` with
`O.HasIncidentArcTag v w m`. -/
theorem Orientation.middleAdj_iff_exists_arcTag {P : ProductSubstructure A B} (O : P.Orientation)
    (v : A ⊕ B) (m : P.MiddleVert) :
    O.MiddleAdj v m ↔ ∃ w : A ⊕ B, O.HasIncidentArcTag v w m := by
  rcases v with a | b <;> rcases m with ⟨c, _ | _⟩
  · exact ⟨fun ⟨a', h⟩ ↦ ⟨Sum.inl a', h⟩, fun ⟨w, hw⟩ ↦ by
      rcases w with a' | _; exacts [⟨a', hw⟩, hw.elim]⟩
  · exact ⟨fun ⟨a', h⟩ ↦ ⟨Sum.inl a', h⟩, fun ⟨w, hw⟩ ↦ by
      rcases w with a' | _; exacts [⟨a', hw⟩, hw.elim]⟩
  · exact ⟨fun ⟨b', h⟩ ↦ ⟨Sum.inr b', h⟩, fun ⟨w, hw⟩ ↦ by
      rcases w with _ | b'; exacts [hw.elim, ⟨b', hw⟩]⟩
  · exact ⟨fun ⟨b', h⟩ ↦ ⟨Sum.inr b', h⟩, fun ⟨w, hw⟩ ↦ by
      rcases w with _ | b'; exacts [hw.elim, ⟨b', hw⟩]⟩

/-- Middle-link simple graph on `(A ⊕ B) ⊕ P.MiddleVert`. -/
@[expose] def Orientation.middleLink {P : ProductSubstructure A B} (O : P.Orientation) :
    SimpleGraph ((A ⊕ B) ⊕ P.MiddleVert) where
  Adj
    | Sum.inl v, Sum.inr m => O.MiddleAdj v m
    | Sum.inr m, Sum.inl v => O.MiddleAdj v m
    | _, _ => False
  symm := ⟨by rintro (v₁ | m₁) (v₂ | m₂) h <;> exact h⟩
  loopless := ⟨by rintro (v | m) h <;> exact h⟩

@[simp] theorem Orientation.middleLink_adj_inl_inl {P : ProductSubstructure A B}
    (O : P.Orientation) (v₁ v₂ : A ⊕ B) : ¬ O.middleLink.Adj (Sum.inl v₁) (Sum.inl v₂) := id
@[simp] theorem Orientation.middleLink_adj_inr_inr {P : ProductSubstructure A B}
    (O : P.Orientation) (m₁ m₂ : P.MiddleVert) : ¬ O.middleLink.Adj (Sum.inr m₁) (Sum.inr m₂) := id
@[simp, grind =] theorem Orientation.middleLink_adj_inl_inr {P : ProductSubstructure A B}
    (O : P.Orientation) (v : A ⊕ B) (m : P.MiddleVert) :
    O.middleLink.Adj (Sum.inl v) (Sum.inr m) ↔ O.MiddleAdj v m := by rfl
@[simp, grind =] theorem Orientation.middleLink_adj_inr_inl {P : ProductSubstructure A B}
    (O : P.Orientation) (m : P.MiddleVert) (v : A ⊕ B) :
    O.middleLink.Adj (Sum.inr m) (Sum.inl v) ↔ O.MiddleAdj v m := by rfl

@[simp, grind =] theorem Orientation.middleAdj_inl_outDir {P : ProductSubstructure A B}
    (O : P.Orientation) (a : A) (c : P.Color) :
    O.MiddleAdj (Sum.inl a) (c, .outDir) ↔ ∃ a' : A, ∃ h : P.undirHorizGraphA.Adj a a',
      O.horizA.Adj a a' ∧ P.colorMap (Sum.inl ⟨s(a, a'), h⟩) = c := by rfl
@[simp, grind =] theorem Orientation.middleAdj_inl_inDir {P : ProductSubstructure A B}
    (O : P.Orientation) (a : A) (c : P.Color) :
    O.MiddleAdj (Sum.inl a) (c, .inDir) ↔ ∃ a' : A, ∃ h : P.undirHorizGraphA.Adj a' a,
      O.horizA.Adj a' a ∧ P.colorMap (Sum.inl ⟨s(a', a), h⟩) = c := by rfl
@[simp, grind =] theorem Orientation.middleAdj_inr_outDir {P : ProductSubstructure A B}
    (O : P.Orientation) (b : B) (c : P.Color) :
    O.MiddleAdj (Sum.inr b) (c, .outDir) ↔ ∃ b' : B, ∃ h : P.undirHorizGraphB.Adj b b',
      O.horizB.Adj b b' ∧ P.colorMap (Sum.inr ⟨s(b, b'), h⟩) = c := by rfl
@[simp, grind =] theorem Orientation.middleAdj_inr_inDir {P : ProductSubstructure A B}
    (O : P.Orientation) (b : B) (c : P.Color) :
    O.MiddleAdj (Sum.inr b) (c, .inDir) ↔ ∃ b' : B, ∃ h : P.undirHorizGraphB.Adj b' b,
      O.horizB.Adj b' b ∧ P.colorMap (Sum.inr ⟨s(b', b), h⟩) = c := by rfl

/-- Permutation of `P.MiddleVert` swapping `(c, inDir)` and `(c, outDir)` on reversed colors. -/
noncomputable def Orientation.middleVertEquiv {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) : P.MiddleVert ≃ P.MiddleVert where
  toFun m := (m.1, if O₁.colorAgrees O₂ m.1 then m.2 else m.2.swap)
  invFun m := (m.1, if O₁.colorAgrees O₂ m.1 then m.2 else m.2.swap)
  left_inv := fun ⟨c, d⟩ ↦ by dsimp only; cases O₁.colorAgrees O₂ c <;> simp
  right_inv := fun ⟨c, d⟩ ↦ by dsimp only; cases O₁.colorAgrees O₂ c <;> simp

private lemma hasIncidentArcTag_imp_middleVertEquiv {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) {v w : A ⊕ B} {m : P.MiddleVert}
    (ht : O₁.HasIncidentArcTag v w m) : O₂.HasIncidentArcTag v w (O₁.middleVertEquiv O₂ m) := by
  have heqA {x y : A} (h : P.undirHorizGraphA.Adj x y) :
      (⟨s(y, x), h.symm⟩ : {e // e ∈ P.undirHorizGraphA.edgeSet}) = ⟨s(x, y), h⟩ :=
    Subtype.ext Sym2.eq_swap
  have heqB {x y : B} (h : P.undirHorizGraphB.Adj x y) :
      (⟨s(y, x), h.symm⟩ : {e // e ∈ P.undirHorizGraphB.edgeSet}) = ⟨s(x, y), h⟩ :=
    Subtype.ext Sym2.eq_swap
  rcases m with ⟨c, d⟩; dsimp only [Orientation.middleVertEquiv, Equiv.coe_fn_mk]
  cases hsign : O₁.colorAgrees O₂ c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases v with a | b <;> rcases w with a' | b' <;> cases d
    · rcases ht with ⟨h, ha1, rfl⟩
      exact ⟨h.symm, ((O₁.colorAgrees_colorMap_eq_false_iff O₂ _).mp hsign a' a rfl).mp ha1,
        congrArg (P.colorMap ∘ Sum.inl) (heqA h)⟩
    · rcases ht with ⟨h, ha1, rfl⟩
      exact ⟨h.symm, ((O₁.colorAgrees_colorMap_eq_false_iff O₂ _).mp hsign a a' rfl).mp ha1,
        congrArg (P.colorMap ∘ Sum.inl) (heqA h)⟩
    all_goals try exact ht.elim
    · rcases ht with ⟨h, hb1, rfl⟩
      exact ⟨h.symm, ((O₁.colorAgrees_colorMap_eq_false_iff O₂ _).mp hsign b' b rfl).mp hb1,
        congrArg (P.colorMap ∘ Sum.inr) (heqB h)⟩
    · rcases ht with ⟨h, hb1, rfl⟩
      exact ⟨h.symm, ((O₁.colorAgrees_colorMap_eq_false_iff O₂ _).mp hsign b b' rfl).mp hb1,
        congrArg (P.colorMap ∘ Sum.inr) (heqB h)⟩
  · simp only [↓reduceIte]
    rcases v with a | b <;> rcases w with a' | b' <;> cases d
    · rcases ht with ⟨h, ha1, rfl⟩
      exact ⟨h, ((O₁.colorAgrees_colorMap_eq_true_iff O₂ _).mp hsign a' a rfl).mp ha1, rfl⟩
    · rcases ht with ⟨h, ha1, rfl⟩
      exact ⟨h, ((O₁.colorAgrees_colorMap_eq_true_iff O₂ _).mp hsign a a' rfl).mp ha1, rfl⟩
    all_goals try exact ht.elim
    · rcases ht with ⟨h, hb1, rfl⟩
      exact ⟨h, ((O₁.colorAgrees_colorMap_eq_true_iff O₂ _).mp hsign b' b rfl).mp hb1, rfl⟩
    · rcases ht with ⟨h, hb1, rfl⟩
      exact ⟨h, ((O₁.colorAgrees_colorMap_eq_true_iff O₂ _).mp hsign b b' rfl).mp hb1, rfl⟩

private lemma middleVertEquiv_symm_eq {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) (m : P.MiddleVert) :
    O₂.middleVertEquiv O₁ (O₁.middleVertEquiv O₂ m) = m := by
  have hsym : ∀ c : P.Color, O₂.colorAgrees O₁ c = O₁.colorAgrees O₂ c := by
    intro c; induction c using Quotient.ind with | _ e =>
    change O₂.colorAgrees O₁ (P.colorMap e) = O₁.colorAgrees O₂ (P.colorMap e)
    have hcomm : O₂.AgreesOn O₁ e ↔ O₁.AgreesOn O₂ e := by
      rcases e with _ | _ <;> exact ⟨fun h x y he ↦ (h x y he).symm, fun h x y he ↦ (h x y he).symm⟩
    rcases hp : O₁.colorAgrees O₂ (P.colorMap e)
    · exact (O₂.colorAgrees_colorMap_eq_false_iff O₁ e).mpr
        ((reversesOn_iff_not_agreesOn O₂ O₁ e).mpr fun ha ↦
          (reversesOn_iff_not_agreesOn O₁ O₂ e).mp
            ((O₁.colorAgrees_colorMap_eq_false_iff O₂ e).mp hp) (hcomm.mp ha))
    · exact (O₂.colorAgrees_colorMap_eq_true_iff O₁ e).mpr
        (hcomm.mpr ((O₁.colorAgrees_colorMap_eq_true_iff O₂ e).mp hp))
  rcases m with ⟨c, d⟩; dsimp only [Orientation.middleVertEquiv, Equiv.coe_fn_mk]
  rw [hsym c]; cases O₁.colorAgrees O₂ c <;> simp

private lemma hasIncidentArcTag_iff_middleVertEquiv {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) (v w : A ⊕ B) (m : P.MiddleVert) :
    O₁.HasIncidentArcTag v w m ↔ O₂.HasIncidentArcTag v w (O₁.middleVertEquiv O₂ m) :=
  ⟨hasIncidentArcTag_imp_middleVertEquiv O₁ O₂, fun h ↦ by
    simpa [middleVertEquiv_symm_eq] using hasIncidentArcTag_imp_middleVertEquiv O₂ O₁ h⟩

private lemma middleAdj_iff_middleVertEquiv {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) (v : A ⊕ B) (m : P.MiddleVert) :
    O₁.MiddleAdj v m ↔ O₂.MiddleAdj v (O₁.middleVertEquiv O₂ m) := by
  rw [O₁.middleAdj_iff_exists_arcTag, O₂.middleAdj_iff_exists_arcTag]
  exact exists_congr fun w ↦ hasIncidentArcTag_iff_middleVertEquiv O₁ O₂ v w m

/-- Any two orientations `O₁, O₂` of `P` induce isomorphic middle-link graphs
`O₁.middleLink ≃g O₂.middleLink`. -/
noncomputable def Orientation.middleLinkIso {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) : O₁.middleLink ≃g O₂.middleLink where
  toEquiv := (Equiv.refl (A ⊕ B)).sumCongr (O₁.middleVertEquiv O₂)
  map_rel_iff' := by rintro (v₁ | m₁) (v₂ | m₂) <;> simp [← middleAdj_iff_middleVertEquiv]

/-- Extended girth of `O.middleLink` is independent of the orientation `O`. -/
theorem Orientation.egirth_middleLink_eq {P : ProductSubstructure A B} (O₁ O₂ : P.Orientation) :
    O₁.middleLink.egirth = O₂.middleLink.egirth := (O₁.middleLinkIso O₂).egirth_eq

/-- Extended half-girth of `O.middleLink` is independent of the orientation `O`. -/
theorem Orientation.halfGirth_middleLink_eq {P : ProductSubstructure A B} (O₁ O₂ : P.Orientation) :
    halfGirth O₁.middleLink = halfGirth O₂.middleLink := halfGirth_eq_of_iso (O₁.middleLinkIso O₂)

/-- No-fold condition on an orientation `O`: no vertex `v ∈ A ⊕ B` has two distinct incident
horizontal arcs of the same color and the same direction (`inDir` or `outDir`). -/
@[expose] def Orientation.HasNoFold {P : ProductSubstructure A B} (O : P.Orientation) : Prop :=
  (∀ (a a₁ a₂ : A) (h₁ : P.undirHorizGraphA.Adj a a₁) (h₂ : P.undirHorizGraphA.Adj a a₂),
    O.horizA.Adj a a₁ → O.horizA.Adj a a₂ →
      P.colorMap (Sum.inl ⟨s(a, a₁), h₁⟩) = P.colorMap (Sum.inl ⟨s(a, a₂), h₂⟩) → a₁ = a₂) ∧
  (∀ (a a₁ a₂ : A) (h₁ : P.undirHorizGraphA.Adj a₁ a) (h₂ : P.undirHorizGraphA.Adj a₂ a),
    O.horizA.Adj a₁ a → O.horizA.Adj a₂ a →
      P.colorMap (Sum.inl ⟨s(a₁, a), h₁⟩) = P.colorMap (Sum.inl ⟨s(a₂, a), h₂⟩) → a₁ = a₂) ∧
  (∀ (b b₁ b₂ : B) (h₁ : P.undirHorizGraphB.Adj b b₁) (h₂ : P.undirHorizGraphB.Adj b b₂),
    O.horizB.Adj b b₁ → O.horizB.Adj b b₂ →
      P.colorMap (Sum.inr ⟨s(b, b₁), h₁⟩) = P.colorMap (Sum.inr ⟨s(b, b₂), h₂⟩) → b₁ = b₂) ∧
  (∀ (b b₁ b₂ : B) (h₁ : P.undirHorizGraphB.Adj b₁ b) (h₂ : P.undirHorizGraphB.Adj b₂ b),
    O.horizB.Adj b₁ b → O.horizB.Adj b₂ b →
      P.colorMap (Sum.inr ⟨s(b₁, b), h₁⟩) = P.colorMap (Sum.inr ⟨s(b₂, b), h₂⟩) → b₁ = b₂)

/-- Arc-tag injectivity characterization of `O.HasNoFold`: at each vertex `v` and middle tag `m`,
at most one partner vertex `w` carries `O.HasIncidentArcTag v w m`. -/
theorem Orientation.hasNoFold_iff_arcTag_inj {P : ProductSubstructure A B} {O : P.Orientation} :
    O.HasNoFold ↔ ∀ ⦃v w₁ w₂ : A ⊕ B⦄ ⦃m : P.MiddleVert⦄,
      O.HasIncidentArcTag v w₁ m → O.HasIncidentArcTag v w₂ m → w₁ = w₂ := by
  refine ⟨fun hf v w₁ w₂ ⟨c, d⟩ ht₁ ht₂ ↦ ?_, fun hinj ↦
    ⟨fun a a₁ a₂ h₁ h₂ ha₁ ha₂ hc ↦ Sum.inl.inj
      (@hinj (.inl a) (.inl a₁) (.inl a₂) (_, .outDir) ⟨h₁, ha₁, rfl⟩ ⟨h₂, ha₂, hc.symm⟩),
     fun a a₁ a₂ h₁ h₂ ha₁ ha₂ hc ↦ Sum.inl.inj
      (@hinj (.inl a) (.inl a₁) (.inl a₂) (_, .inDir) ⟨h₁, ha₁, rfl⟩ ⟨h₂, ha₂, hc.symm⟩),
     fun b b₁ b₂ h₁ h₂ hb₁ hb₂ hc ↦ Sum.inr.inj
      (@hinj (.inr b) (.inr b₁) (.inr b₂) (_, .outDir) ⟨h₁, hb₁, rfl⟩ ⟨h₂, hb₂, hc.symm⟩),
     fun b b₁ b₂ h₁ h₂ hb₁ hb₂ hc ↦ Sum.inr.inj
      (@hinj (.inr b) (.inr b₁) (.inr b₂) (_, .inDir) ⟨h₁, hb₁, rfl⟩ ⟨h₂, hb₂, hc.symm⟩)⟩⟩
  rcases v with a | b <;> rcases w₁ with a₁ | b₁ <;> rcases w₂ with a₂ | b₂ <;> cases d
  · exact congrArg Sum.inl (hf.2.1 a a₁ a₂ ht₁.1 ht₂.1 ht₁.2.1 ht₂.2.1 (ht₁.2.2.trans ht₂.2.2.symm))
  · exact congrArg Sum.inl (hf.1 a a₁ a₂ ht₁.1 ht₂.1 ht₁.2.1 ht₂.2.1 (ht₁.2.2.trans ht₂.2.2.symm))
  all_goals try exact ht₁.elim
  all_goals try exact ht₂.elim
  · exact congrArg Sum.inr
      (hf.2.2.2 b b₁ b₂ ht₁.1 ht₂.1 ht₁.2.1 ht₂.2.1 (ht₁.2.2.trans ht₂.2.2.symm))
  · exact congrArg Sum.inr
      (hf.2.2.1 b b₁ b₂ ht₁.1 ht₂.1 ht₁.2.1 ht₂.2.1 (ht₁.2.2.trans ht₂.2.2.symm))

/-- Orientation invariance of `HasNoFold`. -/
theorem Orientation.hasNoFold_iff {P : ProductSubstructure A B} (O₁ O₂ : P.Orientation) :
    O₁.HasNoFold ↔ O₂.HasNoFold := by
  rw [O₁.hasNoFold_iff_arcTag_inj, O₂.hasNoFold_iff_arcTag_inj]
  have htr : ∀ {O O' : P.Orientation},
      (∀ ⦃v w₁ w₂ : A ⊕ B⦄ ⦃m : P.MiddleVert⦄,
        O.HasIncidentArcTag v w₁ m → O.HasIncidentArcTag v w₂ m → w₁ = w₂) →
      ∀ ⦃v w₁ w₂ : A ⊕ B⦄ ⦃m : P.MiddleVert⦄,
        O'.HasIncidentArcTag v w₁ m → O'.HasIncidentArcTag v w₂ m → w₁ = w₂ :=
    fun hinj v w₁ w₂ m h₁ h₂ ↦ hinj
      ((hasIncidentArcTag_iff_middleVertEquiv _ _ v w₁ m).mp h₁)
      ((hasIncidentArcTag_iff_middleVertEquiv _ _ v w₂ m).mp h₂)
  exact ⟨htr, htr⟩

/-- Product substructure predicate `SatisfiesT2`: existence of a fold-free orientation. -/
@[expose] def SatisfiesT2 (P : ProductSubstructure A B) : Prop := ∃ O : P.Orientation, O.HasNoFold

lemma satisfiesT2_def (P : ProductSubstructure A B) :
    P.SatisfiesT2 = ∃ O : P.Orientation, O.HasNoFold := by rfl

@[simp, grind =] theorem satisfiesT2_iff {P : ProductSubstructure A B} :
    P.SatisfiesT2 ↔ ∃ O : P.Orientation, O.HasNoFold := by rfl

/-- Unordered pattern `p = s(m₁, m₂)` witnessed at vertex `v : A ⊕ B` by two distinct incident
horizontal arcs. -/
@[expose] def Orientation.HasIncidentPair {P : ProductSubstructure A B} (O : P.Orientation)
    (v : A ⊕ B) (p : Sym2 P.MiddleVert) : Prop :=
  ∃ w₁ w₂ : A ⊕ B, w₁ ≠ w₂ ∧ ∃ m₁ m₂ : P.MiddleVert,
    p = s(m₁, m₂) ∧ O.HasIncidentArcTag v w₁ m₁ ∧ O.HasIncidentArcTag v w₂ m₂

lemma Orientation.hasIncidentPair_def {P : ProductSubstructure A B} (O : P.Orientation)
    (v : A ⊕ B) (p : Sym2 P.MiddleVert) :
    O.HasIncidentPair v p = (∃ w₁ w₂ : A ⊕ B, w₁ ≠ w₂ ∧ ∃ m₁ m₂ : P.MiddleVert,
      p = s(m₁, m₂) ∧ O.HasIncidentArcTag v w₁ m₁ ∧ O.HasIncidentArcTag v w₂ m₂) := by rfl

/-- No-pattern condition on `O`: each unordered color-direction pair occurs at most once across
`A ⊕ B`. -/
@[expose] def Orientation.HasNoPattern {P : ProductSubstructure A B} (O : P.Orientation) : Prop :=
  ∀ ⦃v₁ v₂ : A ⊕ B⦄ ⦃p : Sym2 P.MiddleVert⦄,
    O.HasIncidentPair v₁ p → O.HasIncidentPair v₂ p → v₁ = v₂

lemma Orientation.hasNoPattern_def {P : ProductSubstructure A B} (O : P.Orientation) :
    O.HasNoPattern = ∀ ⦃v₁ v₂ : A ⊕ B⦄ ⦃p : Sym2 P.MiddleVert⦄,
      O.HasIncidentPair v₁ p → O.HasIncidentPair v₂ p → v₁ = v₂ := by rfl

/-- Orientation invariance of `HasNoPattern`. -/
theorem Orientation.hasNoPattern_iff {P : ProductSubstructure A B} (O₁ O₂ : P.Orientation) :
    O₁.HasNoPattern ↔ O₂.HasNoPattern := by
  have htr : ∀ {O O' : P.Orientation}, O.HasNoPattern → O'.HasNoPattern := by
    intro O O' hnp v₁ v₂ p ⟨w₁, w₂, hw, m₁, m₂, hp₁, ht₁, ht₂⟩ ⟨u₁, u₂, hu, n₁, n₂, hp₂, hs₁, hs₂⟩
    let φ := O'.middleVertEquiv O
    exact hnp ⟨w₁, w₂, hw, φ m₁, φ m₂, rfl,
      (hasIncidentArcTag_iff_middleVertEquiv O' O v₁ w₁ m₁).mp ht₁,
      (hasIncidentArcTag_iff_middleVertEquiv O' O v₁ w₂ m₂).mp ht₂⟩
      ⟨u₁, u₂, hu, φ n₁, φ n₂, by simpa using congrArg (Sym2.map φ) (hp₁.symm.trans hp₂),
      (hasIncidentArcTag_iff_middleVertEquiv O' O v₂ u₁ n₁).mp hs₁,
      (hasIncidentArcTag_iff_middleVertEquiv O' O v₂ u₂ n₂).mp hs₂⟩
  exact ⟨htr, htr⟩

/-- Distinct middle tags `m₁ ≠ m₂` incident to the same vertex `v` come from distinct neighbor
vertices `w₁ ≠ w₂`. -/
theorem Orientation.ne_of_hasIncidentArcTag_ne {P : ProductSubstructure A B} {O : P.Orientation}
    {v w₁ w₂ : A ⊕ B} {m₁ m₂ : P.MiddleVert} (hm : m₁ ≠ m₂)
    (ht₁ : O.HasIncidentArcTag v w₁ m₁) (ht₂ : O.HasIncidentArcTag v w₂ m₂) : w₁ ≠ w₂ := by
  rintro rfl
  rcases v with a | b <;> rcases w₁ with a' | b' <;> rcases m₁ with ⟨c₁, _ | _⟩ <;>
    rcases m₂ with ⟨c₂, _ | _⟩
  · rcases ht₁ with ⟨_, _, rfl⟩; rcases ht₂ with ⟨_, _, rfl⟩; exact hm rfl
  · exact O.isOrientationA.isOriented.not_adj_symm ht₁.2.1 ht₂.2.1
  · exact O.isOrientationA.isOriented.not_adj_symm ht₁.2.1 ht₂.2.1
  · rcases ht₁ with ⟨_, _, rfl⟩; rcases ht₂ with ⟨_, _, rfl⟩; exact hm rfl
  all_goals try exact ht₁.elim
  · rcases ht₁ with ⟨_, _, rfl⟩; rcases ht₂ with ⟨_, _, rfl⟩; exact hm rfl
  · exact O.isOrientationB.isOriented.not_adj_symm ht₁.2.1 ht₂.2.1
  · exact O.isOrientationB.isOriented.not_adj_symm ht₁.2.1 ht₂.2.1
  · rcases ht₁ with ⟨_, _, rfl⟩; rcases ht₂ with ⟨_, _, rfl⟩; exact hm rfl

private def middleLinkLeviIso {P : ProductSubstructure A B} (O : P.Orientation) :
    O.middleLink ≃g
      @Configuration.leviGraph (A ⊕ B) P.MiddleVert ⟨fun m v ↦ O.MiddleAdj v m⟩ where
  toEquiv := Equiv.refl _
  map_rel_iff' := by rintro (v₁ | m₁) (v₂ | m₂) <;> rfl

/-- Under `O.HasNoFold`, `O.HasNoPattern` holds if and only if `(6 : ℕ∞) ≤ O.middleLink.egirth`. -/
theorem Orientation.HasNoFold.hasNoPattern_iff_six_le_egirth {P : ProductSubstructure A B}
    {O : P.Orientation} (hf : O.HasNoFold) :
    O.HasNoPattern ↔ (6 : ℕ∞) ≤ O.middleLink.egirth := by
  let instMem : Membership (A ⊕ B) P.MiddleVert := ⟨fun m v ↦ O.MiddleAdj v m⟩
  rw [(middleLinkLeviIso O).egirth_eq,
    @Configuration.six_le_egirth_leviGraph_iff_partialLinear (A ⊕ B) P.MiddleVert instMem,
    @Configuration.partialLinear_iff (A ⊕ B) P.MiddleVert instMem]
  refine ⟨fun hnp v₁ v₂ m₁ m₂ h₁₁ h₂₁ h₁₂ h₂₂ ↦ ?_,
    fun hpl v₁ v₂ p ⟨w₁, w₂, hw, m₁, m₂, hp₁, ht₁, ht₂⟩ ⟨u₁, u₂, _, n₁, n₂, hp₂, hs₁, hs₂⟩ ↦ ?_⟩
  · by_contra hnot; push Not at hnot; obtain ⟨hv, hm⟩ := hnot
    obtain ⟨w₁, ht₁₁⟩ := (O.middleAdj_iff_exists_arcTag v₁ m₁).mp h₁₁
    obtain ⟨w₂, ht₁₂⟩ := (O.middleAdj_iff_exists_arcTag v₁ m₂).mp h₁₂
    obtain ⟨u₁, ht₂₁⟩ := (O.middleAdj_iff_exists_arcTag v₂ m₁).mp h₂₁
    obtain ⟨u₂, ht₂₂⟩ := (O.middleAdj_iff_exists_arcTag v₂ m₂).mp h₂₂
    exact hv (hnp ⟨w₁, w₂, O.ne_of_hasIncidentArcTag_ne hm ht₁₁ ht₁₂, m₁, m₂, rfl, ht₁₁, ht₁₂⟩
      ⟨u₁, u₂, O.ne_of_hasIncidentArcTag_ne hm ht₂₁ ht₂₂, m₁, m₂, rfl, ht₂₁, ht₂₂⟩)
  · have hm : m₁ ≠ m₂ := fun heq ↦ hw (O.hasNoFold_iff_arcTag_inj.mp hf ht₁ (heq ▸ ht₂))
    have h11 : O.MiddleAdj v₁ m₁ := (O.middleAdj_iff_exists_arcTag v₁ m₁).mpr ⟨w₁, ht₁⟩
    have h12 : O.MiddleAdj v₁ m₂ := (O.middleAdj_iff_exists_arcTag v₁ m₂).mpr ⟨w₂, ht₂⟩
    rcases Sym2.eq_iff.mp (hp₁.symm.trans hp₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hpl h11 ((O.middleAdj_iff_exists_arcTag v₂ m₁).mpr ⟨u₁, hs₁⟩)
        h12 ((O.middleAdj_iff_exists_arcTag v₂ m₂).mpr ⟨u₂, hs₂⟩)).resolve_right hm
    · exact (hpl h11 ((O.middleAdj_iff_exists_arcTag v₂ m₁).mpr ⟨u₂, hs₂⟩)
        h12 ((O.middleAdj_iff_exists_arcTag v₂ m₂).mpr ⟨u₁, hs₁⟩)).resolve_right hm

/-- Under `O.HasNoFold`, `O.HasNoPattern` holds iff `(3 : ℝ≥0∞) ≤ halfGirth O.middleLink`. -/
theorem Orientation.HasNoFold.hasNoPattern_iff_three_le_halfGirth {P : ProductSubstructure A B}
    {O : P.Orientation} (hf : O.HasNoFold) :
    O.HasNoPattern ↔ (3 : ℝ≥0∞) ≤ halfGirth O.middleLink :=
  hf.hasNoPattern_iff_six_le_egirth.trans
    (natCast_le_halfGirth_iff (G := O.middleLink) (n := 3)).symm

/-- Simple-graph girth-pair condition `(p : ℕ∞) ≤ ugirth O.horizAB ∧ (q : ℝ≥0∞) ≤ halfGirth`. -/
@[expose] def Orientation.HasGirthPair {P : ProductSubstructure A B} (O : P.Orientation)
    (p q : ℕ) : Prop :=
  (p : ℕ∞) ≤ ugirth O.horizAB ∧ (q : ℝ≥0∞) ≤ halfGirth O.middleLink

lemma Orientation.hasGirthPair_def {P : ProductSubstructure A B} (O : P.Orientation) (p q : ℕ) :
    O.HasGirthPair p q = ((p : ℕ∞) ≤ ugirth O.horizAB ∧ (q : ℝ≥0∞) ≤ halfGirth O.middleLink) := by
  rfl

/-- Triple-girth condition: `HasGirthPair 6 3 ∨ HasGirthPair 4 4 ∨ HasGirthPair 3 6`. -/
@[expose] def Orientation.HasTripleGirth {P : ProductSubstructure A B} (O : P.Orientation) : Prop :=
  O.HasGirthPair 6 3 ∨ O.HasGirthPair 4 4 ∨ O.HasGirthPair 3 6

lemma Orientation.hasTripleGirth_def {P : ProductSubstructure A B} (O : P.Orientation) :
    O.HasTripleGirth = (O.HasGirthPair 6 3 ∨ O.HasGirthPair 4 4 ∨ O.HasGirthPair 3 6) := by rfl

/-- Orientation invariance of `HasGirthPair p q`. -/
theorem Orientation.hasGirthPair_iff {P : ProductSubstructure A B}
    (O₁ O₂ : P.Orientation) (p q : ℕ) :
    O₁.HasGirthPair p q ↔ O₂.HasGirthPair p q := by
  simp only [HasGirthPair, ugirth_horizAB, O₁.halfGirth_middleLink_eq O₂]

/-- Orientation invariance of `HasTripleGirth`. -/
theorem Orientation.hasTripleGirth_iff {P : ProductSubstructure A B} (O₁ O₂ : P.Orientation) :
    O₁.HasTripleGirth ↔ O₂.HasTripleGirth := by
  simp only [HasTripleGirth, O₁.hasGirthPair_iff O₂]

/-- Direct implication `HasGirthPair 6 3 → HasTripleGirth`. -/
theorem Orientation.HasGirthPair.hasTripleGirth {P : ProductSubstructure A B}
    {O : P.Orientation} (h : O.HasGirthPair 6 3) : O.HasTripleGirth := .inl h

/-- Validity of a product substructure: existence of an orientation satisfying `HasNoFold`,
`HasNoPattern`, and `HasTripleGirth`. -/
@[expose] def IsValid (P : ProductSubstructure A B) : Prop :=
  ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasTripleGirth

lemma isValid_def (P : ProductSubstructure A B) :
    P.IsValid = ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasTripleGirth := by rfl

@[grind =] theorem isValid_iff {P : ProductSubstructure A B} :
    P.IsValid ↔ ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasTripleGirth := by rfl

/-- The empty product substructure `⊥` is valid. -/
theorem isValid_bot : (⊥ : ProductSubstructure A B).IsValid := by
  have hml : (botOrientation : (⊥ : ProductSubstructure A B).Orientation).middleLink = ⊥ := by
    ext u v
    rcases u with (a | b) | ⟨c, _ | _⟩ <;> rcases v with (a' | b') | ⟨c', _ | _⟩ <;> simp
  have hnf : (botOrientation : (⊥ : ProductSubstructure A B).Orientation).HasNoFold :=
    ⟨fun _ _ _ h₁ ↦ by simp at h₁, fun _ _ _ h₁ ↦ by simp at h₁,
     fun _ _ _ h₁ ↦ by simp at h₁, fun _ _ _ h₁ ↦ by simp at h₁⟩
  refine ⟨botOrientation, hnf, ?_, .inl ?_⟩
  · rw [hnf.hasNoPattern_iff_three_le_halfGirth, hml]; simp
  · rw [Orientation.hasGirthPair_def, botOrientation.ugirth_horizAB, hml]; simp

/-- Redundancy of `HasNoPattern` under `HasNoFold` and `HasTripleGirth`. -/
theorem isValid_iff_exists_hasNoFold_and_hasTripleGirth {P : ProductSubstructure A B} :
    P.IsValid ↔ ∃ O : P.Orientation, O.HasNoFold ∧ O.HasTripleGirth := by
  refine ⟨fun ⟨O, hf, _, htg⟩ ↦ ⟨O, hf, htg⟩, fun ⟨O, hf, htg⟩ ↦ ⟨O, hf, ?_, htg⟩⟩
  rw [hf.hasNoPattern_iff_three_le_halfGirth]
  rcases htg with ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, h6⟩
  exacts [h3, le_trans (by norm_num) h4, le_trans (by norm_num) h6]

/-- Multigraph middle-link half-girth (`1` when `O` has a fold, and `halfGirth O.middleLink` when
`O.HasNoFold` holds). -/
noncomputable def Orientation.multiMiddleLinkHalfGirth {P : ProductSubstructure A B}
    (O : P.Orientation) : ℝ≥0∞ := by
  classical exact if O.HasNoFold then halfGirth O.middleLink else 1

lemma Orientation.multiMiddleLinkHalfGirth_def {P : ProductSubstructure A B}
    (O : P.Orientation) [Decidable O.HasNoFold] :
    O.multiMiddleLinkHalfGirth = if O.HasNoFold then halfGirth O.middleLink else 1 := by
  rw [multiMiddleLinkHalfGirth]; congr

/-- Multigraph girth-pair condition `(p : ℕ∞) ≤ ugirth O.horizAB ∧ (q : ℝ≥0∞) ≤ multiHalfGirth`. -/
@[expose] def Orientation.HasMultiGirthPair {P : ProductSubstructure A B} (O : P.Orientation)
    (p q : ℕ) : Prop :=
  (p : ℕ∞) ≤ ugirth O.horizAB ∧ (q : ℝ≥0∞) ≤ O.multiMiddleLinkHalfGirth

lemma Orientation.hasMultiGirthPair_def {P : ProductSubstructure A B} (O : P.Orientation)
    (p q : ℕ) :
    O.HasMultiGirthPair p q =
      ((p : ℕ∞) ≤ ugirth O.horizAB ∧ (q : ℝ≥0∞) ≤ O.multiMiddleLinkHalfGirth) := by rfl

/-- Multigraph triple-girth disjunction across `(6, 3)`, `(4, 4)`, and `(3, 6)`. -/
def Orientation.HasMultiTripleGirth {P : ProductSubstructure A B} (O : P.Orientation) : Prop :=
  O.HasMultiGirthPair 6 3 ∨ O.HasMultiGirthPair 4 4 ∨ O.HasMultiGirthPair 3 6

lemma Orientation.hasMultiTripleGirth_def {P : ProductSubstructure A B} (O : P.Orientation) :
    O.HasMultiTripleGirth =
      (O.HasMultiGirthPair 6 3 ∨ O.HasMultiGirthPair 4 4 ∨ O.HasMultiGirthPair 3 6) := by rfl

private lemma hasNoFold_and_hasGirthPair_iff_of_two_le {P : ProductSubstructure A B}
    {O : P.Orientation} {p q : ℕ} (hq : 2 ≤ q) :
    O.HasMultiGirthPair p q ↔ O.HasNoFold ∧ O.HasGirthPair p q := by
  classical
  rw [Orientation.HasMultiGirthPair, Orientation.multiMiddleLinkHalfGirth_def,
    Orientation.HasGirthPair]
  by_cases hf : O.HasNoFold
  · simp [hf]
  · simp only [hf, ↓reduceIte, false_and, iff_false, not_and]
    intro _ hle
    have hq1 : q ≤ 1 := Nat.cast_le.mp (by simpa using hle : (q : ℝ≥0∞) ≤ (1 : ℕ))
    omega

/-- Equivalence between multigraph `HasMultiGirthPair 6 3` and the conjunction of `HasNoFold`,
`HasNoPattern`, and `(6 : ℕ∞) ≤ ugirth O.horizAB`. -/
theorem exists_hasMultiGirthPair_six_three_iff {P : ProductSubstructure A B} :
    (∃ O : P.Orientation, O.HasMultiGirthPair 6 3) ↔
      ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ (6 : ℕ∞) ≤ ugirth O.horizAB := by
  refine exists_congr fun O ↦ ?_
  rw [hasNoFold_and_hasGirthPair_iff_of_two_le (by decide : 2 ≤ 3), Orientation.HasGirthPair]
  exact ⟨fun ⟨hf, h6, h3⟩ ↦ ⟨hf, hf.hasNoPattern_iff_three_le_halfGirth.mpr h3, h6⟩,
    fun ⟨hf, hnp, h6⟩ ↦ ⟨hf, h6, hf.hasNoPattern_iff_three_le_halfGirth.mp hnp⟩⟩

/-- Equivalence between multigraph `HasMultiTripleGirth` and fold-free `HasTripleGirth`. -/
theorem exists_hasMultiTripleGirth_iff {P : ProductSubstructure A B} :
    (∃ O : P.Orientation, O.HasMultiTripleGirth) ↔
      ∃ O : P.Orientation, O.HasNoFold ∧ O.HasTripleGirth := by
  refine exists_congr fun O ↦ ?_
  rw [Orientation.HasMultiTripleGirth, Orientation.HasTripleGirth,
    hasNoFold_and_hasGirthPair_iff_of_two_le (by decide : 2 ≤ 3),
    hasNoFold_and_hasGirthPair_iff_of_two_le (by decide : 2 ≤ 4),
    hasNoFold_and_hasGirthPair_iff_of_two_le (by decide : 2 ≤ 6)]
  tauto

/-- Multigraph triple-girth is equivalent to `P.IsValid`. -/
theorem exists_hasMultiTripleGirth_iff_isValid {P : ProductSubstructure A B} :
    (∃ O : P.Orientation, O.HasMultiTripleGirth) ↔ P.IsValid :=
  exists_hasMultiTripleGirth_iff.trans isValid_iff_exists_hasNoFold_and_hasTripleGirth.symm

/-- Direct implication from multigraph `HasMultiGirthPair 6 3` to `HasMultiTripleGirth`. -/
theorem exists_hasMultiTripleGirth_of_six_three {P : ProductSubstructure A B}
    (h : ∃ O : P.Orientation, O.HasMultiGirthPair 6 3) :
    ∃ O : P.Orientation, O.HasMultiTripleGirth :=
  h.imp fun _ hO ↦ .inl hO

end MiddleLinkAndConditions
end ProductSubstructure

section FoldCounterexample

/-- Concrete four-cell even product substructure on `Fin 5 × Fin 4` whose horizontal edges all
belong to a single color class with a fold at `0 : Fin 5` (`0 → 1` and `0 → 4`), while both
horizontal graphs and the simple-graph middle link are acyclic forests (`egirth = ⊤`). -/
def foldSubstructureCounterexample : ProductSubstructure (Fin 5) (Fin 4) where
  cells := {{(0, 0), (1, 1)}, {(2, 0), (3, 1)}, {(2, 2), (3, 3)}, {(0, 2), (4, 3)}}
  pairwiseDisjoint X hX Y hY hne := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  nonempty_of_mem C hC := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> simp
  disjointVertex C hC := by
    rw [isDisjointVertexCell_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> decide

private lemma card_foldCell_one :
    ({((0 : Fin 5), (0 : Fin 4)), (1, 1)} : Finset (Fin 5 × Fin 4)).card = 2 := by decide
private lemma card_foldCell_two :
    ({((2 : Fin 5), (0 : Fin 4)), (3, 1)} : Finset (Fin 5 × Fin 4)).card = 2 := by decide
private lemma card_foldCell_three :
    ({((2 : Fin 5), (2 : Fin 4)), (3, 3)} : Finset (Fin 5 × Fin 4)).card = 2 := by decide
private lemma card_foldCell_four :
    ({((0 : Fin 5), (2 : Fin 4)), (4, 3)} : Finset (Fin 5 × Fin 4)).card = 2 := by decide

private lemma undirHorizGraphA_foldSubstructure_iff (a a' : Fin 5) :
    foldSubstructureCounterexample.undirHorizGraphA.Adj a a' ↔
      s(a, a') = s(0, 1) ∨ s(a, a') = s(2, 3) ∨ s(a, a') = s(0, 4) := by
  constructor
  · rintro ⟨b, b', C, hC, _, h1, h2, hne⟩
    simp only [foldSubstructureCounterexample, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> revert a a' b b' h1 h2 hne <;> decide
  · have hmem1 : ({(0, 0), (1, 1)} : Finset (Fin 5 × Fin 4)) ∈
        foldSubstructureCounterexample.cells := by simp [foldSubstructureCounterexample]
    have hmem2 : ({(2, 0), (3, 1)} : Finset (Fin 5 × Fin 4)) ∈
        foldSubstructureCounterexample.cells := by simp [foldSubstructureCounterexample]
    have hmem4 : ({(0, 2), (4, 3)} : Finset (Fin 5 × Fin 4)) ∈
        foldSubstructureCounterexample.cells := by simp [foldSubstructureCounterexample]
    rintro (h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 1, _, hmem1, card_foldCell_one, by simp, by simp, by decide⟩
    · exact ⟨1, 0, _, hmem1, card_foldCell_one, by simp, by simp, by decide⟩
    · exact ⟨0, 1, _, hmem2, card_foldCell_two, by simp, by simp, by decide⟩
    · exact ⟨1, 0, _, hmem2, card_foldCell_two, by simp, by simp, by decide⟩
    · exact ⟨2, 3, _, hmem4, card_foldCell_four, by simp, by simp, by decide⟩
    · exact ⟨3, 2, _, hmem4, card_foldCell_four, by simp, by simp, by decide⟩

private lemma undirHorizGraphB_foldSubstructure_iff (b b' : Fin 4) :
    foldSubstructureCounterexample.undirHorizGraphB.Adj b b' ↔
      s(b, b') = s(0, 1) ∨ s(b, b') = s(2, 3) := by
  constructor
  · rintro ⟨a, a', C, hC, _, h1, h2, hne⟩
    simp only [foldSubstructureCounterexample, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> revert a a' b b' h1 h2 hne <;> decide
  · have hmem1 : ({(0, 0), (1, 1)} : Finset (Fin 5 × Fin 4)) ∈
        foldSubstructureCounterexample.cells := by simp [foldSubstructureCounterexample]
    have hmem3 : ({(2, 2), (3, 3)} : Finset (Fin 5 × Fin 4)) ∈
        foldSubstructureCounterexample.cells := by simp [foldSubstructureCounterexample]
    rintro (h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 1, _, hmem1, card_foldCell_one, by simp, by simp, by decide⟩
    · exact ⟨1, 0, _, hmem1, card_foldCell_one, by simp, by simp, by decide⟩
    · exact ⟨2, 3, _, hmem3, card_foldCell_three, by simp, by simp, by decide⟩
    · exact ⟨3, 2, _, hmem3, card_foldCell_three, by simp, by simp, by decide⟩

/-- Forward bipartite orientation of `foldSubstructureCounterexample` directing `{0, 2} → {1, 3, 4}`
on `Fin 5` and `{0, 2} → {1, 3}` on `Fin 4`. -/
def foldSubstructureOrientation : foldSubstructureCounterexample.Orientation where
  horizA := ⟨fun a a' ↦ (a = 0 ∧ a' = 1) ∨ (a = 2 ∧ a' = 3) ∨ (a = 0 ∧ a' = 4)⟩
  horizB := ⟨fun b b' ↦ (b = 0 ∧ b' = 1) ∨ (b = 2 ∧ b' = 3)⟩
  isOrientationA := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj]
      decide +revert
    · ext x y
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj,
        undirHorizGraphA_foldSubstructure_iff, Sym2.eq_iff]
      decide +revert
  isOrientationB := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj]
      decide +revert
    · ext x y
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj,
        undirHorizGraphB_foldSubstructure_iff, Sym2.eq_iff]
      decide +revert
  compat C hC _ a a' b b' h1 h2 hne := by
    simp only [foldSubstructureCounterexample, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> revert a a' b b' h1 h2 hne <;> decide

private lemma subsingleton_color_foldSubstructure :
    Subsingleton foldSubstructureCounterexample.Color := by
  let P := foldSubstructureCounterexample
  have h01A : P.undirHorizGraphA.Adj 0 1 :=
    (undirHorizGraphA_foldSubstructure_iff 0 1).mpr (by simp)
  have h23A : P.undirHorizGraphA.Adj 2 3 :=
    (undirHorizGraphA_foldSubstructure_iff 2 3).mpr (by simp)
  have h04A : P.undirHorizGraphA.Adj 0 4 :=
    (undirHorizGraphA_foldSubstructure_iff 0 4).mpr (by simp)
  have h01B : P.undirHorizGraphB.Adj 0 1 :=
    (undirHorizGraphB_foldSubstructure_iff 0 1).mpr (by simp)
  have h23B : P.undirHorizGraphB.Adj 2 3 :=
    (undirHorizGraphB_foldSubstructure_iff 2 3).mpr (by simp)
  have hc1 : P.colorMap (Sum.inl ⟨s(0, 1), h01A⟩) = P.colorMap (Sum.inr ⟨s(0, 1), h01B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(0, 0), (1, 1)})
      (by simp [P, foldSubstructureCounterexample])
      card_foldCell_one (by decide) (by decide) (by decide)
  have hc2 : P.colorMap (Sum.inl ⟨s(2, 3), h23A⟩) = P.colorMap (Sum.inr ⟨s(0, 1), h01B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(2, 0), (3, 1)})
      (by simp [P, foldSubstructureCounterexample])
      card_foldCell_two (by decide) (by decide) (by decide)
  have hc3 : P.colorMap (Sum.inl ⟨s(2, 3), h23A⟩) = P.colorMap (Sum.inr ⟨s(2, 3), h23B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(2, 2), (3, 3)})
      (by simp [P, foldSubstructureCounterexample])
      card_foldCell_three (by decide) (by decide) (by decide)
  have hc4 : P.colorMap (Sum.inl ⟨s(0, 4), h04A⟩) = P.colorMap (Sum.inr ⟨s(2, 3), h23B⟩) :=
    P.colorMap_inl_eq_inr_of_mem_cell (C := {(0, 2), (4, 3)})
      (by simp [P, foldSubstructureCounterexample])
      card_foldCell_four (by decide) (by decide) (by decide)
  have hall : ∀ e : P.HorizEdge, P.colorMap e = P.colorMap (Sum.inl ⟨s(0, 1), h01A⟩) := by
    rintro (⟨eA, heA⟩ | ⟨eB, heB⟩)
    · induction eA using Sym2.ind with | h x y =>
      rcases (undirHorizGraphA_foldSubstructure_iff x y).mp heA with h | h | h
      · exact congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext h)
      · exact (congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext h)).trans (hc2.trans hc1.symm)
      · exact (congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext h)).trans
          (hc4.trans (hc3.symm.trans (hc2.trans hc1.symm)))
    · induction eB using Sym2.ind with | h x y =>
      rcases (undirHorizGraphB_foldSubstructure_iff x y).mp heB with h | h
      · exact (congrArg (P.colorMap ∘ Sum.inr) (Subtype.ext h)).trans hc1.symm
      · exact (congrArg (P.colorMap ∘ Sum.inr) (Subtype.ext h)).trans
          (hc3.symm.trans (hc2.trans hc1.symm))
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  induction c₁ using Quotient.ind with | _ e₁ =>
  induction c₂ using Quotient.ind with | _ e₂ =>
  exact (hall e₁).trans (hall e₂).symm

/-- `foldSubstructureCounterexample` is even, orientable, and satisfies simple-graph
`HasGirthPair 6 3` (hence `HasTripleGirth`), yet fails `SatisfiesT2` (`HasNoFold`). -/
theorem hasGirthPair_six_three_and_not_satisfiesT2_foldSubstructure :
    foldSubstructureCounterexample.IsEven ∧
      (∃ O : foldSubstructureCounterexample.Orientation, O.HasGirthPair 6 3) ∧
      ¬ foldSubstructureCounterexample.SatisfiesT2 := by
  have hsub := subsingleton_color_foldSubstructure
  refine ⟨fun C hC ↦ ?_, ⟨foldSubstructureOrientation, ?_⟩, ?_⟩
  · simp only [foldSubstructureCounterexample, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl
    exacts [card_foldCell_one, card_foldCell_two, card_foldCell_three, card_foldCell_four]
  · rw [ProductSubstructure.Orientation.hasGirthPair_def,
      foldSubstructureOrientation.ugirth_horizAB]
    have hegA : foldSubstructureCounterexample.undirHorizGraphA.egirth = ⊤ :=
      egirth_eq_top_of_bipartite_unique _ (fun a ↦ decide (a = 0 ∨ a = 2))
        (by intro u v h; rw [undirHorizGraphA_foldSubstructure_iff, Sym2.eq_iff] at h
            revert u v h; decide)
        (by intro u w₁ w₂ hu h₁ h₂
            rw [undirHorizGraphA_foldSubstructure_iff, Sym2.eq_iff] at h₁ h₂
            revert u w₁ w₂ hu h₁ h₂; decide)
    have hegB : foldSubstructureCounterexample.undirHorizGraphB.egirth = ⊤ :=
      egirth_eq_top_of_bipartite_unique _ (fun b ↦ decide (b = 0 ∨ b = 2))
        (by intro u v h; rw [undirHorizGraphB_foldSubstructure_iff, Sym2.eq_iff] at h
            revert u v h; decide)
        (by intro u w₁ w₂ hu h₁ h₂
            rw [undirHorizGraphB_foldSubstructure_iff, Sym2.eq_iff] at h₁ h₂
            revert u w₁ w₂ hu h₁ h₂; decide)
    have hegML : foldSubstructureOrientation.middleLink.egirth = ⊤ := by
      refine egirth_eq_top_of_bipartite_unique _
        (fun x ↦ match x with | Sum.inl _ => false | Sum.inr _ => true)
        (by rintro (v₁ | m₁) (v₂ | m₂) h <;> simp at h ⊢) ?_
      rintro (v | _) (v₁ | ⟨c₁, d₁⟩) (v₂ | ⟨c₂, d₂⟩) hfalse h₁ h₂
      · exact False.elim h₁
      · exact False.elim h₁
      · exact False.elim h₂
      · refine congrArg Sum.inr (Prod.ext (hsub.elim c₁ c₂) ?_)
        rcases v with a | b <;> cases d₁ <;> cases d₂ <;>
          simp only [ProductSubstructure.Orientation.middleLink_adj_inl_inr,
            ProductSubstructure.Orientation.middleAdj_inl_outDir,
            ProductSubstructure.Orientation.middleAdj_inl_inDir,
            ProductSubstructure.Orientation.middleAdj_inr_outDir,
            ProductSubstructure.Orientation.middleAdj_inr_inDir,
            foldSubstructureOrientation] at h₁ h₂
        · rfl
        · obtain ⟨a₁, _, ha₁, _⟩ := h₁; obtain ⟨a₂, _, ha₂, _⟩ := h₂
          rcases ha₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            rcases ha₁ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
        · obtain ⟨a₁, _, ha₁, _⟩ := h₁; obtain ⟨a₂, _, ha₂, _⟩ := h₂
          rcases ha₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            rcases ha₂ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
        · rfl
        · rfl
        · obtain ⟨b₁, _, hb₁, _⟩ := h₁; obtain ⟨b₂, _, hb₂, _⟩ := h₂
          rcases hb₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            rcases hb₁ with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
        · obtain ⟨b₁, _, hb₁, _⟩ := h₁; obtain ⟨b₂, _, hb₂, _⟩ := h₂
          rcases hb₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            rcases hb₂ with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
        · rfl
      all_goals exact Bool.noConfusion hfalse
    rw [hegA, hegB, halfGirth_def, hegML, ENat.toENNReal_top,
      ENNReal.top_div_of_ne_top (by simp)]
    simp
  · rintro ⟨O, hO⟩
    have hf : foldSubstructureOrientation.HasNoFold :=
      (O.hasNoFold_iff foldSubstructureOrientation).mp hO
    have h01 : foldSubstructureCounterexample.undirHorizGraphA.Adj 0 1 :=
      (undirHorizGraphA_foldSubstructure_iff 0 1).mpr (by simp)
    have h04 : foldSubstructureCounterexample.undirHorizGraphA.Adj 0 4 :=
      (undirHorizGraphA_foldSubstructure_iff 0 4).mpr (by simp)
    have h14 : (1 : Fin 5) = 4 := hf.1 0 1 4 h01 h04 (by simp [foldSubstructureOrientation])
      (by simp [foldSubstructureOrientation]) (hsub.elim _ _)
    exact absurd h14 (by decide)

end FoldCounterexample

end Papers.arxiv_2501_07646
