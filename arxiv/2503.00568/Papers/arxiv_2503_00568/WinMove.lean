module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Skvortsov, Yilin Xia, Bertram
   Ludäscher, Shawn Bowers, "Logica-TGD: Transforming Graph Databases Logically",
   arXiv:2503.00568, https://arxiv.org/abs/2503.00568. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.FixedPoints
import CslibFrontier.Foundations.Order.FiniteFixedPoint
import Mathlib.Tactic.FinCases

/-!
# Solving Win-Move Games in Logica-TGD (§3.3)

This module formalizes the Win-Move game semantics and Logica's graph-transformation solution from
Subsection 3.3 of *Logica-TGD: Transforming Graph Databases Logically* (`arXiv:2503.00568`,
`main.tex:431-470`).

## Main definitions

* `Papers.arxiv_2503_00568.antitoneStep` and `doubleStep`: alternating fixpoint operators for the
  3-valued well-founded semantics (Van Gelder–Ross–Schlipf 1991) of `Win(x) :- Move(x, y), ~Win(y)`.
* `Papers.arxiv_2503_00568.wfWon`, `wfLost`, `wfDrawn`: the well-founded 3-valued classification
  of game positions.
* `Papers.arxiv_2503_00568.ForcedWin`: inductive winning-strategy tree characterization.
* `Papers.arxiv_2503_00568.IsStableModel`: 2-valued stable model (graph kernel) semantics.
* `Papers.arxiv_2503_00568.winMoveStep` and `winMoves`: Logica's monotone winning-move rule
  `W(x, y) :- Move(x, y), (Move(y, z1) => W(z1, z2))` (`main.tex:452`).
* `Papers.arxiv_2503_00568.logicaPosition`, `logicaWon`, `logicaLost`, `logicaDrawn`: position
  predicates derived from `winMoves` (`main.tex:461-468`).
* `Papers.arxiv_2503_00568.repairedLost` and `repairedDrawn`: sharp repair handling source lost
  positions (in-degree `0`).

## Main results

* `Papers.arxiv_2503_00568.mem_wfWon_iff_forcedWin`: well-founded won positions coincide with
  inductive forced-win positions.
* `Papers.arxiv_2503_00568.exists_digraph_zero_stableModels`,
  `exists_digraph_unique_stableModel_disagreeing_wf`, and
  `exists_digraph_multiple_stableModels_disagreeing_wf`: verification of the claim (`main.tex:436`)
  that 2-valued stable models can number `0`, `1`, or `≥ 2` without agreeing with the well-founded
  solution.
* `Papers.arxiv_2503_00568.mem_winMoves_iff`: `(x, y) ∈ winMoves G ↔ G.Adj x y ∧ y ∈ wfLost G`.
* `Papers.arxiv_2503_00568.logicaWon_eq_wfWon`: `logicaWon G = wfWon G` unconditionally.
* `Papers.arxiv_2503_00568.logicaLost_eq_cod_inter_wfLost`: `logicaLost` equals the lost
  positions that have an incoming move.
* `Papers.arxiv_2503_00568.counterexample_logicaLost_misses_source_lost`: on `0 → 1 → 2`, vertex
  `0` is objectively lost yet classified as `logicaDrawn` by `main.tex:461-462`.
* `Papers.arxiv_2503_00568.repairedLost_eq_wfLost_inter_position` and
  `repairedDrawn_eq_wfDrawn_inter_position`: exact 3-valued equivalence on all directed graphs.
-/

public section

namespace Papers.arxiv_2503_00568

section WellFoundedSemantics

variable {V : Type*}

/-- One-step antitone game operator for `Win(x) :- Move(x, y), ~Win(y)` (`main.tex:433`):
a position `x` has a move into the complement of `S`. -/
def antitoneStep (G : Digraph V) (S : Set V) : Set V :=
  {x | ∃ y, G.Adj x y ∧ y ∉ S}

/-- Membership characterization for `antitoneStep`. -/
theorem mem_antitoneStep_iff (G : Digraph V) (S : Set V) (x : V) :
    x ∈ antitoneStep G S ↔ ∃ y, G.Adj x y ∧ y ∉ S := by
  rfl

/-- `antitoneStep G` is antitone in the set of positions. -/
theorem antitone_antitoneStep (G : Digraph V) : Antitone (antitoneStep G) := by
  intro S₁ S₂ hS x hx
  rcases hx with ⟨y, hxy, hy⟩
  exact ⟨y, hxy, fun hy₂ => hy (hS hy₂)⟩

/-- Two-step alternating monotone operator `antitoneStep G ∘ antitoneStep G` used in Van Gelder's
alternating fixpoint construction of the well-founded model (`main.tex:435`). -/
def doubleStep (G : Digraph V) : Set V →o Set V where
  toFun W := antitoneStep G (antitoneStep G W)
  monotone' _ _ hW := antitone_antitoneStep G (antitone_antitoneStep G hW)

/-- Explicit quantifier characterization of `doubleStep`. -/
theorem mem_doubleStep_iff (G : Digraph V) (W : Set V) (x : V) :
    x ∈ doubleStep G W ↔ ∃ y, G.Adj x y ∧ ∀ z, G.Adj y z → z ∈ W := by
  change (∃ y, G.Adj x y ∧ ¬ ∃ z, G.Adj y z ∧ z ∉ W) ↔ _
  simp only [not_exists, not_and, not_not]

/-- Well-founded won positions (`Win(x)` true in the well-founded model, `main.tex:435`). -/
def wfWon (G : Digraph V) : Set V :=
  (doubleStep G).lfp

/-- Well-founded lost positions (`Win(x)` false in the well-founded model, `main.tex:435`). -/
def wfLost (G : Digraph V) : Set V :=
  (antitoneStep G (wfWon G))ᶜ

/-- Well-founded drawn positions (`Win(x)` undefined in the well-founded model, `main.tex:435`). -/
def wfDrawn (G : Digraph V) : Set V :=
  (wfWon G ∪ wfLost G)ᶜ

/-- Alternating-fixpoint duality: `antitoneStep G (wfWon G)` equals `(doubleStep G).gfp`. -/
theorem antitoneStep_wfWon_eq_gfp (G : Digraph V) :
    antitoneStep G (wfWon G) = (doubleStep G).gfp := by
  apply le_antisymm
  · refine OrderHom.le_gfp _ ?_
    change antitoneStep G (wfWon G) ⊆ antitoneStep G (doubleStep G (wfWon G))
    have hfix : doubleStep G (wfWon G) = wfWon G := (doubleStep G).map_lfp
    rw [hfix]
  · have hfix_gfp : doubleStep G (doubleStep G).gfp = (doubleStep G).gfp := (doubleStep G).map_gfp
    have hlfp_le : wfWon G ⊆ antitoneStep G (doubleStep G).gfp := by
      refine OrderHom.lfp_le _ ?_
      change antitoneStep G (antitoneStep G (antitoneStep G (doubleStep G).gfp)) ⊆
        antitoneStep G (doubleStep G).gfp
      have hsub : doubleStep G (doubleStep G).gfp = (doubleStep G).gfp := hfix_gfp
      exact antitone_antitoneStep G (le_of_eq hsub.symm)
    have hanti := antitone_antitoneStep G hlfp_le
    change (doubleStep G).gfp ⊆ antitoneStep G (wfWon G)
    rwa [← hfix_gfp]

/-- `y` is lost iff every outgoing move from `y` lands in a won position. -/
theorem mem_wfLost_iff (G : Digraph V) (y : V) :
    y ∈ wfLost G ↔ ∀ z, G.Adj y z → z ∈ wfWon G := by
  unfold wfLost antitoneStep
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_not]

/-- `x` is won iff there exists a move from `x` to a lost position (`main.tex:435`). -/
theorem mem_wfWon_iff (G : Digraph V) (x : V) :
    x ∈ wfWon G ↔ ∃ y, G.Adj x y ∧ y ∈ wfLost G := by
  have hfix : doubleStep G (wfWon G) = wfWon G := (doubleStep G).map_lfp
  conv_lhs => rw [← hfix]
  rw [mem_doubleStep_iff]
  simp only [mem_wfLost_iff]

/-- Every sink (`Relation.Normal G.Adj y`) is objectively lost (`main.tex:432`). -/
theorem mem_wfLost_of_normal {G : Digraph V} {y : V} (hnorm : Relation.Normal G.Adj y) :
    y ∈ wfLost G := by
  rw [mem_wfLost_iff]
  intro z hyz
  exact False.elim (hnorm ⟨z, hyz⟩)

/-- Won and lost positions are disjoint. -/
theorem wfWon_disjoint_wfLost (G : Digraph V) : Disjoint (wfWon G) (wfLost G) := by
  rw [Set.disjoint_left]
  intro x hxW hxL
  have hle : wfWon G ≤ (doubleStep G).gfp := (doubleStep G).lfp_le_gfp
  rw [← antitoneStep_wfWon_eq_gfp] at hle
  exact hxL (hle hxW)

/-- Every vertex is uniquely classified as won, lost, or drawn. -/
theorem wfPartition_union (G : Digraph V) : wfWon G ∪ wfLost G ∪ wfDrawn G = Set.univ := by
  exact Set.union_compl_self (wfWon G ∪ wfLost G)

/-- Characterization of drawn positions: no move leads to a lost position, and some move stays
drawn. -/
theorem mem_wfDrawn_iff (G : Digraph V) (x : V) :
    x ∈ wfDrawn G ↔
      (∀ y, G.Adj x y → y ∉ wfLost G) ∧ ∃ y, G.Adj x y ∧ y ∈ wfDrawn G := by
  constructor
  · intro hx
    have hnotW : x ∉ wfWon G := fun h => hx (Or.inl h)
    have hnotL : x ∉ wfLost G := fun h => hx (Or.inr h)
    rw [mem_wfWon_iff] at hnotW
    rw [mem_wfLost_iff] at hnotL
    push Not at hnotW hnotL
    rcases hnotL with ⟨y, hxy, hy_notW⟩
    refine ⟨hnotW, y, hxy, ?_⟩
    rintro (hyW | hyL)
    · exact hy_notW hyW
    · exact hnotW y hxy hyL
  · rintro ⟨hnoL, y, hxy, hyD⟩ (hxW | hxL)
    · rw [mem_wfWon_iff] at hxW
      rcases hxW with ⟨z, hxz, hzL⟩
      exact hnoL z hxz hzL
    · rw [mem_wfLost_iff] at hxL
      exact hyD (Or.inl (hxL y hxy))

/-- Inductive forced-win strategy trees: Player I wins from `x` iff there is a move `x → y` such
that every opponent reply `y → z` again yields a forced win. -/
inductive ForcedWin (G : Digraph V) : V → Prop
  | intro {x y : V} : G.Adj x y → (∀ z, G.Adj y z → ForcedWin G z) → ForcedWin G x

/-- Well-founded won positions coincide exactly with inductive forced-win positions. -/
theorem mem_wfWon_iff_forcedWin (G : Digraph V) (x : V) :
    x ∈ wfWon G ↔ ForcedWin G x := by
  constructor
  · intro hx
    have hsub : wfWon G ⊆ {v | ForcedWin G v} := by
      refine OrderHom.lfp_le _ ?_
      intro v hv
      rw [mem_doubleStep_iff] at hv
      rcases hv with ⟨y, hvy, hy⟩
      exact .intro hvy hy
    exact hsub hx
  · intro h
    induction h with
    | intro hxy _ ih =>
      rw [mem_wfWon_iff]
      exact ⟨_, hxy, (mem_wfLost_iff G _).2 ih⟩

end WellFoundedSemantics

section StableModels

variable {V : Type*}

/-- A 2-valued stable model (equivalently, complement of a graph kernel) of
`Win(x) :- Move(x, y), ~Win(y)` (`main.tex:436`). -/
def IsStableModel (G : Digraph V) (S : Set V) : Prop :=
  ∀ x, x ∈ S ↔ ∃ y, G.Adj x y ∧ y ∉ S

/-- Equivalently, `S` is a fixed point of `antitoneStep G`. -/
theorem isStableModel_iff_eq_antitoneStep (G : Digraph V) (S : Set V) :
    IsStableModel G S ↔ antitoneStep G S = S := by
  constructor
  · intro h
    ext x
    exact (h x).symm
  · intro h x
    exact (Set.ext_iff.mp h x).symm

/-- Every 2-valued stable model contains all well-founded won positions. -/
theorem wfWon_subset_of_isStableModel {G : Digraph V} {S : Set V} (hS : IsStableModel G S) :
    wfWon G ⊆ S := by
  have hfix : antitoneStep G S = S := (isStableModel_iff_eq_antitoneStep G S).mp hS
  refine OrderHom.lfp_le _ ?_
  change antitoneStep G (antitoneStep G S) ⊆ S
  rw [hfix, hfix]

/-- Every 2-valued stable model excludes all well-founded lost positions. -/
theorem wfLost_subset_compl_of_isStableModel {G : Digraph V} {S : Set V}
    (hS : IsStableModel G S) :
    wfLost G ⊆ Sᶜ := by
  have hfix : antitoneStep G S = S := (isStableModel_iff_eq_antitoneStep G S).mp hS
  have hsub : S ⊆ antitoneStep G (wfWon G) := by
    rw [← hfix]
    exact antitone_antitoneStep G (wfWon_subset_of_isStableModel hS)
  exact Set.compl_subset_compl.mpr hsub

/-- When there are no drawn positions, `wfWon G` is the unique 2-valued stable model. -/
theorem eq_wfWon_of_isStableModel_of_wfDrawn_empty {G : Digraph V} {S : Set V}
    (hD : wfDrawn G = ∅) (hS : IsStableModel G S) :
    S = wfWon G := by
  apply Set.Subset.antisymm _ (wfWon_subset_of_isStableModel hS)
  intro x hxS
  have hcov : x ∈ wfWon G ∪ wfLost G := by
    by_contra hnot
    have : x ∈ wfDrawn G := hnot
    rw [hD] at this
    exact this
  rcases hcov with hxW | hxL
  · exact hxW
  · exact False.elim (wfLost_subset_compl_of_isStableModel hS hxL hxS)

/-- Directed 3-cycle `0 → 1 → 2 → 0` witnessing `0` stable models (`main.tex:436`). -/
def threeCycleGraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

/-- Directed 2-cycle `0 ↔ 1` witnessing `2` distinct stable models (`main.tex:436`). -/
def twoCycleGraph : Digraph (Fin 2) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)

/-- 4-vertex graph (`0 ↔ 1`, `1 → 2 → 3 → 1`) witnessing a unique stable model `{1, 2}` that
disagrees with the well-founded model (all positions drawn, `main.tex:436`). -/
def uniqueKernelDrawnGraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)

private theorem wfWon_empty_of_serial {G : Digraph V} (hser : ∀ x : V, ∃ y, G.Adj x y) :
    wfWon G = ∅ ∧ wfLost G = ∅ := by
  have hsub : wfWon G ⊆ ∅ := by
    refine OrderHom.lfp_le _ ?_
    intro x hx
    rw [mem_doubleStep_iff] at hx
    rcases hx with ⟨y, _, hy⟩
    rcases hser y with ⟨z, hyz⟩
    exact hy z hyz
  have hW : wfWon G = ∅ := Set.Subset.antisymm hsub (Set.empty_subset _)
  refine ⟨hW, ?_⟩
  ext y
  rw [mem_wfLost_iff, hW]
  simp only [Set.mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨z, hyz⟩ := hser y
  exact ⟨z, hyz, id⟩

/-- Case 1 of `main.tex:436`: there exists a finite game graph with **zero** 2-valued stable models
while all positions are well-founded drawn. -/
theorem exists_digraph_zero_stableModels :
    (∀ S : Set (Fin 3), ¬ IsStableModel threeCycleGraph S) ∧
      wfDrawn threeCycleGraph = Set.univ := by
  constructor
  · intro S hS
    have h0 : (0 : Fin 3) ∈ S ↔ (1 : Fin 3) ∉ S := by
      rw [hS 0]
      constructor
      · rintro ⟨y, hy, hyS⟩
        rcases hy with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hyS
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · intro h1
        exact ⟨1, Or.inl ⟨rfl, rfl⟩, h1⟩
    have h1 : (1 : Fin 3) ∈ S ↔ (2 : Fin 3) ∉ S := by
      rw [hS 1]
      constructor
      · rintro ⟨y, hy, hyS⟩
        rcases hy with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · exact hyS
        · exact absurd h (by decide)
      · intro h2
        exact ⟨2, Or.inr (Or.inl ⟨rfl, rfl⟩), h2⟩
    have h2 : (2 : Fin 3) ∈ S ↔ (0 : Fin 3) ∉ S := by
      rw [hS 2]
      constructor
      · rintro ⟨y, hy, hyS⟩
        rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact hyS
      · intro h0'
        exact ⟨0, Or.inr (Or.inr ⟨rfl, rfl⟩), h0'⟩
    tauto
  · have hser : ∀ x : Fin 3, ∃ y, threeCycleGraph.Adj x y := by
      intro x
      fin_cases x
      · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨0, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    obtain ⟨hW, hL⟩ := wfWon_empty_of_serial hser
    simp [wfDrawn, hW, hL]

/-- Case 2 of `main.tex:436`: there exists a finite game graph with a **unique** 2-valued stable
model `{1, 2}`, yet it disagrees with the well-founded solution (every position is drawn). -/
theorem exists_digraph_unique_stableModel_disagreeing_wf :
    (∀ S : Set (Fin 4), IsStableModel uniqueKernelDrawnGraph S ↔ S = {1, 2}) ∧
      wfWon uniqueKernelDrawnGraph = ∅ ∧
      wfDrawn uniqueKernelDrawnGraph = Set.univ := by
  have hser : ∀ x : Fin 4, ∃ y, uniqueKernelDrawnGraph.Adj x y := by
    intro x
    fin_cases x
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · exact ⟨1, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  obtain ⟨hW, hL⟩ := wfWon_empty_of_serial hser
  refine ⟨?_, hW, by simp [wfDrawn, hW, hL]⟩
  intro S
  constructor
  · intro hS
    have h0 : (0 : Fin 4) ∈ S ↔ (1 : Fin 4) ∉ S := by
      rw [hS 0]
      constructor
      · rintro ⟨y, hy, hyS⟩
        rcases hy with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hyS
        all_goals exact absurd h (by decide)
      · intro h1; exact ⟨1, Or.inl ⟨rfl, rfl⟩, h1⟩
    have h2 : (2 : Fin 4) ∈ S ↔ (3 : Fin 4) ∉ S := by
      rw [hS 2]
      constructor
      · rintro ⟨y, hy, hyS⟩
        rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact hyS
        · exact absurd h (by decide)
      · intro h3; exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), h3⟩
    have h3 : (3 : Fin 4) ∈ S ↔ (1 : Fin 4) ∉ S := by
      rw [hS 3]
      constructor
      · rintro ⟨y, hy, hyS⟩
        rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact hyS
      · intro h1; exact ⟨1, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), h1⟩
    have h1 : (1 : Fin 4) ∈ S ↔ (0 : Fin 4) ∉ S ∨ (2 : Fin 4) ∉ S := by
      rw [hS 1]
      constructor
      · rintro ⟨y, hy, hyS⟩
        rcases hy with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · exact Or.inl hyS
        · exact Or.inr hyS
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rintro (h0' | h2')
        · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩), h0'⟩
        · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), h2'⟩
    have h1_in : (1 : Fin 4) ∈ S := by tauto
    have h0_out : (0 : Fin 4) ∉ S := by tauto
    have h3_out : (3 : Fin 4) ∉ S := by tauto
    have h2_in : (2 : Fin 4) ∈ S := by tauto
    ext x
    fin_cases x <;> simp [h0_out, h1_in, h2_in, h3_out]
  · rintro rfl
    intro x
    fin_cases x
    · simp only [Fin.zero_eta, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.reduceEq, or_self, false_iff, not_exists, not_and, not_not]
      intro y hy
      rcases hy with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl rfl
      all_goals exact absurd h (by decide)
    · simp only [Fin.mk_one, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
        true_iff]
      exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩), by simp⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, or_true,
        true_iff]
      exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), by simp⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.reduceEq, or_self, false_iff, not_exists, not_and, not_not]
      intro y hy
      rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact Or.inl rfl

/-- Case 3 of `main.tex:436`: there exists a finite game graph with **multiple** distinct 2-valued
stable models (`{0}` and `{1}`), neither agreeing with the well-founded solution (`wfWon = ∅`). -/
theorem exists_digraph_multiple_stableModels_disagreeing_wf :
    IsStableModel twoCycleGraph {0} ∧
      IsStableModel twoCycleGraph {1} ∧
      ({0} : Set (Fin 2)) ≠ {1} ∧
      wfWon twoCycleGraph = ∅ ∧
      wfDrawn twoCycleGraph = Set.univ := by
  have hser : ∀ x : Fin 2, ∃ y, twoCycleGraph.Adj x y := by
    intro x
    fin_cases x
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨hW, hL⟩ := wfWon_empty_of_serial hser
  refine ⟨?_, ?_, ?_, hW, by simp [wfDrawn, hW, hL]⟩
  · intro x
    fin_cases x
    · simp only [Fin.zero_eta, Fin.isValue, Set.mem_singleton_iff, true_iff]
      exact ⟨1, Or.inl ⟨rfl, rfl⟩, by simp⟩
    · simp only [Fin.mk_one, Fin.isValue, Set.mem_singleton_iff, Fin.reduceEq, false_iff,
        not_exists, not_and, not_not]
      intro y hy
      rcases hy with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h (by decide)
      · rfl
  · intro x
    fin_cases x
    · simp only [Fin.zero_eta, Fin.isValue, Set.mem_singleton_iff, Fin.reduceEq, false_iff,
        not_exists, not_and, not_not]
      intro y hy
      rcases hy with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (by decide)
    · simp only [Fin.mk_one, Fin.isValue, Set.mem_singleton_iff, true_iff]
      exact ⟨0, Or.inr ⟨rfl, rfl⟩, by simp⟩
  · intro h
    have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ rfl
    exact absurd h0 (by decide)

end StableModels

section LogicaWinMove

variable {V : Type*}

/-- Monotone winning-move operator from §3.3 (`main.tex:452`):
`W(x, y) :- Move(x, y), (Move(y, z1) => W(z1, z2))`. -/
def winMoveStep (G : Digraph V) : Set (V × V) →o Set (V × V) where
  toFun W := {p | G.Adj p.1 p.2 ∧ ∀ z₁, G.Adj p.2 z₁ → ∃ z₂, (z₁, z₂) ∈ W}
  monotone' _ _ hW _ hp := ⟨hp.1, fun z₁ hz₁ =>
    let ⟨z₂, hmem⟩ := hp.2 z₁ hz₁
    ⟨z₂, hW hmem⟩⟩

/-- Membership characterization for `winMoveStep`. -/
theorem mem_winMoveStep_iff (G : Digraph V) (W : Set (V × V)) (x y : V) :
    (x, y) ∈ winMoveStep G W ↔ G.Adj x y ∧ ∀ z₁, G.Adj y z₁ → ∃ z₂, (z₁, z₂) ∈ W := by
  rfl

/-- Least fixed point `W(x, y)` of Logica's winning-move program (`main.tex:452`). -/
def winMoves (G : Digraph V) : Set (V × V) :=
  (winMoveStep G).lfp

/-- Set of game positions `Position(x) :- x in [a, b], Move(a, b)` (`main.tex:468`), i.e., the union
of domain and codomain of `G.Adj`. -/
def logicaPosition (G : Digraph V) : Set V :=
  Relation.dom G.Adj ∪ Relation.cod G.Adj

/-- Won positions derived from `W(x, y)` (`Won(x) :- W(x, y)`, `main.tex:461`). -/
def logicaWon (G : Digraph V) : Set V :=
  {x | ∃ y, (x, y) ∈ winMoves G}

/-- Lost positions derived from `W(x, y)` (`Lost(y) :- W(x, y)`, `main.tex:461`). -/
def logicaLost (G : Digraph V) : Set V :=
  {y | ∃ x, (x, y) ∈ winMoves G}

/-- Drawn positions derived from `Won` and `Lost` (`Drawn(x) :- Position(x), ~Won(x), ~Lost(x)`,
`main.tex:462`). -/
def logicaDrawn (G : Digraph V) : Set V :=
  logicaPosition G \ (logicaWon G ∪ logicaLost G)

/-- Core soundness & completeness of Logica's winning-move rule (`main.tex:452-455`): a pair
`(x, y)` belongs to `winMoves G` iff `G.Adj x y` and `y` is well-founded lost. -/
theorem mem_winMoves_iff (G : Digraph V) (x y : V) :
    (x, y) ∈ winMoves G ↔ G.Adj x y ∧ y ∈ wfLost G := by
  have hsub : winMoves G ⊆ {p | G.Adj p.1 p.2 ∧ p.2 ∈ wfLost G} := by
    refine OrderHom.lfp_le _ ?_
    rintro ⟨a, b⟩ ⟨hab, hreply⟩
    refine ⟨hab, (mem_wfLost_iff G b).2 fun z₁ hbz₁ => ?_⟩
    rcases hreply z₁ hbz₁ with ⟨z₂, hz₁z₂, hz₂L⟩
    exact (mem_wfWon_iff G z₁).2 ⟨z₂, hz₁z₂, hz₂L⟩
  have hwon_sub : wfWon G ⊆ logicaWon G := by
    refine OrderHom.lfp_le _ ?_
    intro a ha
    rw [mem_doubleStep_iff] at ha
    rcases ha with ⟨b, hab, hb⟩
    refine ⟨b, ?_⟩
    have hfix : winMoveStep G (winMoves G) = winMoves G := (winMoveStep G).map_lfp
    rw [← hfix]
    exact ⟨hab, hb⟩
  constructor
  · exact fun h => hsub h
  · rintro ⟨hxy, hyL⟩
    have hfix : winMoveStep G (winMoves G) = winMoves G := (winMoveStep G).map_lfp
    rw [← hfix]
    refine ⟨hxy, fun z₁ hyz₁ => hwon_sub ((mem_wfLost_iff G y).1 hyL z₁ hyz₁)⟩

/-- Exact equivalence for `Won(x)` (`main.tex:461`): `logicaWon G = wfWon G` on every directed
graph. -/
theorem logicaWon_eq_wfWon (G : Digraph V) : logicaWon G = wfWon G := by
  ext x
  rw [mem_wfWon_iff]
  change (∃ y, (x, y) ∈ winMoves G) ↔ _
  simp only [mem_winMoves_iff]

/-- Exact characterization of `Lost(y) :- W(x, y)` (`main.tex:461`): it selects precisely those
well-founded lost positions that have at least one incoming move (`Relation.cod G.Adj`). -/
theorem logicaLost_eq_cod_inter_wfLost (G : Digraph V) :
    logicaLost G = Relation.cod G.Adj ∩ wfLost G := by
  ext y
  change (∃ x, (x, y) ∈ winMoves G) ↔ (∃ x, G.Adj x y) ∧ y ∈ wfLost G
  simp only [mem_winMoves_iff]
  constructor
  · rintro ⟨x, hxy, hyL⟩
    exact ⟨⟨x, hxy⟩, hyL⟩
  · rintro ⟨⟨x, hxy⟩, hyL⟩
    exact ⟨x, hxy, hyL⟩

/-- Finite convergence of Logica's winning-move iteration in at most `Fintype.card (V × V)` rounds
via `OrderHom.iterate_card_bot_eq_lfp`. -/
theorem iterate_card_winMoveStep_eq_winMoves [Fintype V] (G : Digraph V) :
    ((winMoveStep G)^[Fintype.card (V × V)]) ⊥ = winMoves G :=
  OrderHom.iterate_card_bot_eq_lfp (winMoveStep G)

/-- Projection lemma relating `k`-step iterates of `winMoveStep` to `doubleStep`. -/
theorem dom_iterate_winMoveStep_eq_iterate_doubleStep (G : Digraph V) (k : ℕ) :
    {x | ∃ y, (x, y) ∈ ((winMoveStep G)^[k]) ⊥} = ((doubleStep G)^[k]) ⊥ := by
  induction k with
  | zero =>
    ext x
    simp
  | succ k ih =>
    ext x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mem_doubleStep_iff]
    simp only [Set.mem_ofPred_eq, mem_winMoveStep_iff]
    constructor
    · rintro ⟨y, hxy, hreply⟩
      refine ⟨y, hxy, fun z₁ hyz₁ => ?_⟩
      rw [← ih]
      exact hreply z₁ hyz₁
    · rintro ⟨y, hxy, hreply⟩
      refine ⟨y, hxy, fun z₁ hyz₁ => ?_⟩
      have hz₁ := hreply z₁ hyz₁
      rwa [← ih] at hz₁

/-- Sharper finite convergence bound: `Fintype.card V + 1` iterations of `winMoveStep G` from `⊥`
already reach `winMoves G`. -/
theorem iterate_card_add_one_winMoveStep_eq_winMoves [Fintype V] (G : Digraph V) :
    ((winMoveStep G)^[Fintype.card V + 1]) ⊥ = winMoves G := by
  apply le_antisymm (OrderHom.iterate_bot_le_lfp (winMoveStep G) _)
  rintro ⟨x, y⟩ hxy
  change (x, y) ∈ winMoves G at hxy
  rw [mem_winMoves_iff] at hxy
  rw [Function.iterate_succ_apply', mem_winMoveStep_iff]
  refine ⟨hxy.1, fun z₁ hyz₁ => ?_⟩
  have hz₁W : z₁ ∈ wfWon G := (mem_wfLost_iff G y).mp hxy.2 z₁ hyz₁
  have hiter : ((doubleStep G)^[Fintype.card V]) ⊥ = wfWon G :=
    OrderHom.iterate_card_bot_eq_lfp (doubleStep G)
  rw [← hiter, ← dom_iterate_winMoveStep_eq_iterate_doubleStep G (Fintype.card V)] at hz₁W
  exact hz₁W

/-- When every position in `Position` has an incoming move
(`Relation.dom G.Adj ⊆ Relation.cod G.Adj`), Logica's `Lost` matches `wfLost ∩ logicaPosition`. -/
theorem logicaLost_eq_wfLost_inter_position_of_dom_subset_cod {G : Digraph V}
    (hdom : Relation.dom G.Adj ⊆ Relation.cod G.Adj) :
    logicaLost G = wfLost G ∩ logicaPosition G := by
  rw [logicaLost_eq_cod_inter_wfLost]
  ext y
  constructor
  · rintro ⟨hcod, hyL⟩
    exact ⟨hyL, Or.inr hcod⟩
  · rintro ⟨hyL, hdom_y | hcod_y⟩
    · exact ⟨hdom hdom_y, hyL⟩
    · exact ⟨hcod_y, hyL⟩

/-- When every position has an incoming move, Logica's `Drawn` matches `wfDrawn ∩ logicaPosition`
exactly. -/
theorem logicaDrawn_eq_wfDrawn_inter_position_of_dom_subset_cod {G : Digraph V}
    (hdom : Relation.dom G.Adj ⊆ Relation.cod G.Adj) :
    logicaDrawn G = wfDrawn G ∩ logicaPosition G := by
  ext x
  simp only [logicaDrawn, Set.mem_sdiff, Set.mem_union, logicaWon_eq_wfWon,
    logicaLost_eq_wfLost_inter_position_of_dom_subset_cod hdom, wfDrawn, Set.mem_inter_iff,
    Set.mem_compl_iff]
  tauto

/-- Sharp repair for `Lost(y)` (`main.tex:461`): `Lost(y) :- Position(y), (Move(y, z) => Won(z))`
captures all lost positions in `Position`, including source nodes of in-degree `0`. -/
def repairedLost (G : Digraph V) : Set V :=
  {y ∈ logicaPosition G | ∀ z, G.Adj y z → z ∈ logicaWon G}

/-- Repaired drawn positions `Drawn(x) :- Position(x), ~Won(x), ~RepairedLost(x)`. -/
def repairedDrawn (G : Digraph V) : Set V :=
  logicaPosition G \ (logicaWon G ∪ repairedLost G)

/-- Unconditional exactness of `repairedLost` on every directed graph. -/
theorem repairedLost_eq_wfLost_inter_position (G : Digraph V) :
    repairedLost G = wfLost G ∩ logicaPosition G := by
  ext y
  simp only [repairedLost, Set.mem_ofPred_eq, logicaWon_eq_wfWon, Set.mem_inter_iff,
    mem_wfLost_iff]
  tauto

/-- Unconditional exactness of `repairedDrawn` on every directed graph. -/
theorem repairedDrawn_eq_wfDrawn_inter_position (G : Digraph V) :
    repairedDrawn G = wfDrawn G ∩ logicaPosition G := by
  ext x
  simp only [repairedDrawn, Set.mem_sdiff, Set.mem_union, logicaWon_eq_wfWon,
    repairedLost_eq_wfLost_inter_position, wfDrawn, Set.mem_inter_iff, Set.mem_compl_iff]
  tauto

end LogicaWinMove

section CounterexampleAndWitness

/-- 3-vertex path `0 → 1 → 2`: every vertex belongs to `logicaPosition`, vertex `0` is objectively
lost (its only move goes to winning position `1`), yet `0` has no incoming move. -/
def pathThreeGraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Formalization Note counterexample (`main.tex:461-462`): on the finite 3-vertex path `0 → 1 → 2`,
vertex `0` is in `logicaPosition` and is well-founded lost (`0 ∈ wfLost`), yet `Lost(y) :- W(x, y)`
omits `0` (`0 ∉ logicaLost`), causing `Drawn(x) :- Position(x), ~Won(x), ~Lost(x)` to misclassify
`0` as drawn (`0 ∈ logicaDrawn`). -/
theorem counterexample_logicaLost_misses_source_lost :
    (0 : Fin 3) ∈ logicaPosition pathThreeGraph ∧
      (0 : Fin 3) ∈ wfLost pathThreeGraph ∧
      (0 : Fin 3) ∉ logicaLost pathThreeGraph ∧
      (0 : Fin 3) ∈ logicaDrawn pathThreeGraph ∧
      (0 : Fin 3) ∈ repairedLost pathThreeGraph := by
  have h2L : (2 : Fin 3) ∈ wfLost pathThreeGraph := by
    refine mem_wfLost_of_normal ?_
    rintro ⟨z, hz⟩
    rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have h1W : (1 : Fin 3) ∈ wfWon pathThreeGraph :=
    (mem_wfWon_iff pathThreeGraph 1).2 ⟨2, Or.inr ⟨rfl, rfl⟩, h2L⟩
  have h0L : (0 : Fin 3) ∈ wfLost pathThreeGraph := by
    rw [mem_wfLost_iff]
    intro z hz
    rcases hz with ⟨_, rfl⟩ | ⟨h, _⟩
    · exact h1W
    · exact absurd h (by decide)
  have h0_pos : (0 : Fin 3) ∈ logicaPosition pathThreeGraph :=
    Or.inl ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  have h0_not_cod : (0 : Fin 3) ∉ Relation.cod pathThreeGraph.Adj := by
    rintro ⟨x, hx⟩
    rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  have h0_not_ll : (0 : Fin 3) ∉ logicaLost pathThreeGraph := by
    rw [logicaLost_eq_cod_inter_wfLost]
    exact fun h => h0_not_cod h.1
  have h0_not_lw : (0 : Fin 3) ∉ logicaWon pathThreeGraph := by
    rw [logicaWon_eq_wfWon]
    exact Set.disjoint_right.mp (wfWon_disjoint_wfLost pathThreeGraph) h0L
  refine ⟨h0_pos, h0L, h0_not_ll, ⟨h0_pos, fun h => h.elim h0_not_lw h0_not_ll⟩, ?_⟩
  rw [repairedLost_eq_wfLost_inter_position]
  exact ⟨h0L, h0_pos⟩

/-- Non-degenerate 5-vertex game graph (`0 ↔ 1`, `0 ↔ 2`, `2 → 3 → 4`) satisfying `dom ⊆ cod` with
nonempty won (`{3}`), lost (`{4}`), and drawn (`{0, 1, 2}`) regions simultaneously. -/
def mixedWinMoveGraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨
      (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)

/-- Non-degenerate joint witness for §3.3 on `mixedWinMoveGraph`: `dom ⊆ cod` holds, and Logica's
original rules (`logicaWon`, `logicaLost`, `logicaDrawn`) exactly recover the nontrivial 3-valued
well-founded partition (`3` won, `4` lost, `0, 1, 2` drawn). -/
theorem witness_mixedWinMoveGraph :
    Relation.dom mixedWinMoveGraph.Adj ⊆ Relation.cod mixedWinMoveGraph.Adj ∧
      logicaWon mixedWinMoveGraph = {3} ∧
      logicaLost mixedWinMoveGraph = {4} ∧
      logicaDrawn mixedWinMoveGraph = {0, 1, 2} := by
  have hdom : Relation.dom mixedWinMoveGraph.Adj ⊆ Relation.cod mixedWinMoveGraph.Adj := by
    intro x _
    fin_cases x
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  have h4L : (4 : Fin 5) ∈ wfLost mixedWinMoveGraph := by
    refine mem_wfLost_of_normal ?_
    rintro ⟨z, hz⟩
    rcases hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      exact absurd h (by decide)
  have h3W : (3 : Fin 5) ∈ wfWon mixedWinMoveGraph :=
    (mem_wfWon_iff mixedWinMoveGraph 3).2
      ⟨4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), h4L⟩
  have hW_sub : wfWon mixedWinMoveGraph ⊆ {3} := by
    refine OrderHom.lfp_le _ ?_
    intro x hx
    rw [mem_doubleStep_iff] at hx
    rcases hx with ⟨y, hxy, hy⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hy 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)
    · exact absurd (hy 1 (Or.inl ⟨rfl, rfl⟩)) (by decide)
    · exact absurd (hy 0 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (by decide)
    · exact absurd (hy 1 (Or.inl ⟨rfl, rfl⟩)) (by decide)
    · exact absurd (hy 4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))) (by decide)
    · rfl
  have hW : wfWon mixedWinMoveGraph = {3} := by
    ext x
    constructor
    · exact fun h => hW_sub h
    · rintro rfl; exact h3W
  have hL : wfLost mixedWinMoveGraph = {4} := by
    ext y
    rw [mem_wfLost_iff, hW]
    fin_cases y
    · simp only [Fin.zero_eta, Fin.isValue, Set.mem_singleton_iff, Fin.reduceEq, iff_false,
        not_forall]
      exact ⟨1, Or.inl ⟨rfl, rfl⟩, by decide⟩
    · simp only [Fin.mk_one, Fin.isValue, Set.mem_singleton_iff, Fin.reduceEq, iff_false,
        not_forall]
      exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩), by decide⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_singleton_iff, Fin.reduceEq, iff_false,
        not_forall]
      exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), by decide⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_singleton_iff, Fin.reduceEq, iff_false,
        not_forall]
      exact ⟨4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), by decide⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_singleton_iff, iff_true]
      intro z hz
      rcases hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact absurd h (by decide)
  have hpos : logicaPosition mixedWinMoveGraph = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    fin_cases x
    · exact Or.inr ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact Or.inr ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inr ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · exact Or.inr ⟨3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  refine ⟨hdom, ?_, ?_, ?_⟩
  · rw [logicaWon_eq_wfWon, hW]
  · rw [logicaLost_eq_wfLost_inter_position_of_dom_subset_cod hdom, hL, hpos, Set.inter_univ]
  · rw [logicaDrawn_eq_wfDrawn_inter_position_of_dom_subset_cod hdom, hpos, Set.inter_univ]
    ext x
    simp only [wfDrawn, hW, hL, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    fin_cases x <;> decide

end CounterexampleAndWitness

end Papers.arxiv_2503_00568
