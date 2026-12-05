module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kempe.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Finset.Card

/-!
# Core Definitions for List Colouring Reconfiguration

Defines `+t`-list assignments, the list colouring reconfiguration graph `C(G, L)` and its unfrozen
induced subgraph `\hat{C}(G, L)`, list recolouring sequences and equivalence, list restriction onto
induced subgraphs with lifting of unfrozen recolourings, greedy extension of partial list
colourings, and good/very good pairs.

## Main declarations

- `IsPlusListAt`, `IsPlusList`: `+t`-list condition at a vertex and across a graph.
- `listRecoloringGraph`, `unfrozenListRecoloringGraph`, `IsVertexUnfrozen`, `IsColoringUnfrozen`,
  `IsColoringFrozen`, `ListRecoloringEquiv`, `IsListRecoloringSeqFrom`.
- `listRestrict`, `overrideColoring`, `isVertexUnfrozen_induce_of_isVertexUnfrozen`,
  `lift_listRecoloringSeq_of_induce` (Observation `lem:restrictedontosubgraph`).
- `exists_respectsList_extending` (greedy extension of partial `+1`-list colourings).
- `IsGoodPair`, `IsVeryGoodPair`, `exists_isGoodPair_of_isVertexUnfrozen`.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Introduction (lines 148-160, 292-293): `IsVertexUnfrozen`, `IsColoringUnfrozen`,
  `IsColoringFrozen`, `listRecoloringGraph`, `unfrozenListRecoloringGraph`.
- Observation `\label{lem:restrictedontosubgraph}` (lines 298-313): `listRestrict`,
  `overrideColoring`, `isVertexUnfrozen_induce_of_isVertexUnfrozen`,
  `lift_listRecoloringSeq_of_induce`.
- Plus-list definition (lines 316-317): `IsPlusListAt`, `IsPlusList`.
- Section 3 Definition (lines 542-545) and `\label{good-pair-defn}` (lines 567-583):
  `ListRecoloringEquiv`, `IsGoodPair`, `IsVeryGoodPair`, `exists_respectsList_extending`,
  `exists_isGoodPair_of_isVertexUnfrozen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section BasicDefs

variable {V α : Type*}

/-- A vertex `v` has a `+t`-list with respect to `L` if `|L(v)| ≥ deg(v) + t`. -/
@[expose] def IsPlusListAt (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (L : V → Finset α) (t : ℕ) (v : V) : Prop :=
  G.degree v + t ≤ (L v).card

/-- Definitional expansion of `IsPlusListAt`. -/
lemma isPlusListAt_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (L : V → Finset α) (t : ℕ) (v : V) :
    IsPlusListAt G L t v = (G.degree v + t ≤ (L v).card) := rfl

/-- Characterization of `IsPlusListAt`. -/
@[simp, grind =]
theorem isPlusListAt_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} {t : ℕ} {v : V} :
    IsPlusListAt G L t v ↔ G.degree v + t ≤ (L v).card := Iff.rfl

/-- `L` is a `+t`-list-assignment for `G` if every vertex has a `+t`-list. -/
@[expose] def IsPlusList (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (L : V → Finset α) (t : ℕ) : Prop :=
  ∀ v : V, IsPlusListAt G L t v

/-- Definitional expansion of `IsPlusList`. -/
lemma isPlusList_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (L : V → Finset α) (t : ℕ) :
    IsPlusList G L t = ∀ v : V, IsPlusListAt G L t v := rfl

/-- Characterization of `IsPlusList`. -/
@[simp, grind =]
theorem isPlusList_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} {t : ℕ} :
    IsPlusList G L t ↔ ∀ v : V, G.degree v + t ≤ (L v).card := Iff.rfl

/-- Vertex `v` is unfrozen under proper colouring `c` with respect to `L` if some colour in
`L(v) \ {c(v)}` is absent from all neighbours of `v`. -/
@[expose] def IsVertexUnfrozen (G : SimpleGraph V) (L : V → Finset α)
    (c : G.Coloring α) (v : V) : Prop :=
  ∃ a ∈ L v, a ≠ c v ∧ ∀ u : V, G.Adj v u → c u ≠ a

/-- Definitional expansion of `IsVertexUnfrozen`. -/
lemma isVertexUnfrozen_def (G : SimpleGraph V) (L : V → Finset α)
    (c : G.Coloring α) (v : V) :
    IsVertexUnfrozen G L c v = ∃ a ∈ L v, a ≠ c v ∧ ∀ u : V, G.Adj v u → c u ≠ a := rfl

/-- Characterization of `IsVertexUnfrozen`. -/
@[simp, grind =]
theorem isVertexUnfrozen_iff {G : SimpleGraph V} {L : V → Finset α}
    {c : G.Coloring α} {v : V} :
    IsVertexUnfrozen G L c v ↔ ∃ a ∈ L v, a ≠ c v ∧ ∀ u : V, G.Adj v u → c u ≠ a := Iff.rfl

/-- A colouring `c` is unfrozen with respect to `L` if at least one vertex is unfrozen under `c`.
-/
@[expose] def IsColoringUnfrozen (G : SimpleGraph V) (L : V → Finset α)
    (c : G.Coloring α) : Prop :=
  ∃ v : V, IsVertexUnfrozen G L c v

/-- Definitional expansion of `IsColoringUnfrozen`. -/
lemma isColoringUnfrozen_def (G : SimpleGraph V) (L : V → Finset α) (c : G.Coloring α) :
    IsColoringUnfrozen G L c = ∃ v : V, IsVertexUnfrozen G L c v := rfl

/-- Characterization of `IsColoringUnfrozen`. -/
@[simp, grind =]
theorem isColoringUnfrozen_iff {G : SimpleGraph V} {L : V → Finset α} {c : G.Coloring α} :
    IsColoringUnfrozen G L c ↔ ∃ v : V, IsVertexUnfrozen G L c v := Iff.rfl

/-- A colouring `c` is frozen with respect to `L` if no vertex is unfrozen under `c`. -/
@[expose] def IsColoringFrozen (G : SimpleGraph V) (L : V → Finset α)
    (c : G.Coloring α) : Prop :=
  ¬ IsColoringUnfrozen G L c

/-- Definitional expansion of `IsColoringFrozen`. -/
lemma isColoringFrozen_def (G : SimpleGraph V) (L : V → Finset α) (c : G.Coloring α) :
    IsColoringFrozen G L c = ¬ IsColoringUnfrozen G L c := rfl

/-- Characterization of `IsColoringFrozen`. -/
@[simp, grind =]
theorem isColoringFrozen_iff {G : SimpleGraph V} {L : V → Finset α} {c : G.Coloring α} :
    IsColoringFrozen G L c ↔ ∀ v : V, ∀ a ∈ L v, a ≠ c v → ∃ u : V, G.Adj v u ∧ c u = a := by
  simp [IsColoringFrozen]

/-- A vertex with `+2`-list is always unfrozen under any proper colouring. -/
theorem isVertexUnfrozen_of_plusTwo [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (c : G.Coloring α) {v : V}
    (hv : IsPlusListAt G L 2 v) : IsVertexUnfrozen G L c v := by
  classical
  let used : Finset α := insert (c v) ((G.neighborFinset v).image c)
  have hused : used.card ≤ G.degree v + 1 := by
    calc used.card ≤ ((G.neighborFinset v).image c).card + 1 := Finset.card_insert_le _ _
      _ ≤ (G.neighborFinset v).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = G.degree v + 1 := by rw [G.card_neighborFinset_eq_degree]
  have hlt : (L v ∩ used).card < (L v).card := by
    have h1 : (L v ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
    have h2 : G.degree v + 2 ≤ (L v).card := hv
    omega
  obtain ⟨a, haL, hau⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne fun h ↦ by
      rw [h] at hlt; exact lt_irrefl _ hlt))
  have ha_used : a ∉ used := fun h ↦ hau (Finset.mem_inter.mpr ⟨haL, h⟩)
  refine ⟨a, haL, fun heq ↦ ha_used (heq ▸ Finset.mem_insert_self _ _), fun u huv hcu ↦ ?_⟩
  exact ha_used (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨u, (G.mem_neighborFinset v u).mpr huv, hcu⟩))

/-- The list colouring reconfiguration graph `C(G, L)` on proper `L`-colourings of `G`. -/
@[expose] def listRecoloringGraph (G : SimpleGraph V) (L : V → Finset α) :
    SimpleGraph {c : G.Coloring α // c.RespectsList L} :=
  (G.recoloringGraph α).induce {c : G.Coloring α | c.RespectsList L}

/-- Definitional expansion of `listRecoloringGraph`. -/
lemma listRecoloringGraph_def (G : SimpleGraph V) (L : V → Finset α) :
    listRecoloringGraph G L =
      (G.recoloringGraph α).induce {c : G.Coloring α | c.RespectsList L} := rfl

/-- Adjacency characterization of `listRecoloringGraph`. -/
@[simp, grind =]
theorem listRecoloringGraph_adj {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : {c : G.Coloring α // c.RespectsList L}} :
    (listRecoloringGraph G L).Adj c₁ c₂ ↔
      c₁.1 ≠ c₂.1 ∧ ∃ v : V, ∀ w : V, w ≠ v → c₁.1 w = c₂.1 w := Iff.rfl

/-- The unfrozen subgraph `\hat{C}(G, L)` induced by all unfrozen proper `L`-colourings of `G`. -/
@[expose] def unfrozenListRecoloringGraph (G : SimpleGraph V) (L : V → Finset α) :
    SimpleGraph {c : G.Coloring α // c.RespectsList L ∧ IsColoringUnfrozen G L c} :=
  (G.recoloringGraph α).induce {c : G.Coloring α | c.RespectsList L ∧ IsColoringUnfrozen G L c}

/-- Definitional expansion of `unfrozenListRecoloringGraph`. -/
lemma unfrozenListRecoloringGraph_def (G : SimpleGraph V) (L : V → Finset α) :
    unfrozenListRecoloringGraph G L =
      (G.recoloringGraph α).induce
        {c : G.Coloring α | c.RespectsList L ∧ IsColoringUnfrozen G L c} := rfl

/-- Adjacency characterization of `unfrozenListRecoloringGraph`. -/
@[simp, grind =]
theorem unfrozenListRecoloringGraph_adj {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : {c : G.Coloring α // c.RespectsList L ∧ IsColoringUnfrozen G L c}} :
    (unfrozenListRecoloringGraph G L).Adj c₁ c₂ ↔
      c₁.1 ≠ c₂.1 ∧ ∃ v : V, ∀ w : V, w ≠ v → c₁.1 w = c₂.1 w := Iff.rfl

/-- If `c₁` and `c₂` are adjacent in `listRecoloringGraph`, both are unfrozen. -/
theorem isColoringUnfrozen_of_listRecoloringGraph_adj {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : {c : G.Coloring α // c.RespectsList L}}
    (hadj : (listRecoloringGraph G L).Adj c₁ c₂) :
    IsColoringUnfrozen G L c₁.1 ∧ IsColoringUnfrozen G L c₂.1 := by
  obtain ⟨v, hne, huniq⟩ := recoloringGraph_adj_iff_existsUnique.mp hadj
  have h1 : IsVertexUnfrozen G L c₁.1 v := by
    refine ⟨c₂.1 v, c₂.2 v, hne.symm, fun u huv hcu ↦ ?_⟩
    have hu_eq : c₂.1 u = c₁.1 u := by_contra fun h ↦ huv.ne' (huniq u (Ne.symm h))
    exact c₂.1.valid huv (hu_eq ▸ hcu).symm
  have h2 : IsVertexUnfrozen G L c₂.1 v := by
    refine ⟨c₁.1 v, c₁.2 v, hne, fun u huv hcu ↦ ?_⟩
    have hu_eq : c₁.1 u = c₂.1 u := by_contra fun h ↦ huv.ne' (huniq u h)
    exact c₁.1.valid huv (hu_eq ▸ hcu).symm
  exact ⟨⟨v, h1⟩, ⟨v, h2⟩⟩

/-- A colouring `c` is frozen with respect to `L` iff it is isolated in `listRecoloringGraph`. -/
theorem isColoringFrozen_iff_isIsolated {G : SimpleGraph V} {L : V → Finset α}
    (c : {c : G.Coloring α // c.RespectsList L}) :
    IsColoringFrozen G L c.1 ↔ (listRecoloringGraph G L).IsIsolated c := by
  refine ⟨fun hfr c' hadj ↦ hfr (isColoringUnfrozen_of_listRecoloringGraph_adj hadj).1,
    fun hiso ⟨v, a, haL, hane, hnbr⟩ ↦ ?_⟩
  let c' : {c : G.Coloring α // c.RespectsList L} :=
    ⟨c.1.recolorVertex v a hnbr, fun w ↦ by
      classical
      by_cases hw : w = v
      · subst hw; simpa using haL
      · rw [c.1.recolorVertex_of_ne v a hnbr hw]; exact c.2 w⟩
  exact hiso c' (c.1.recolorVertex_adj_of_ne v hnbr hane)

/-- Two proper `L`-colourings `c₁` and `c₂` are `L`-recolouring equivalent (`c₁ ~_L c₂`) if they
respect `L` and lie in the same connected component of `listRecoloringGraph G L`. -/
@[expose] def ListRecoloringEquiv (G : SimpleGraph V) (L : V → Finset α)
    (c₁ c₂ : G.Coloring α) : Prop :=
  ∃ (hc₁ : c₁.RespectsList L) (hc₂ : c₂.RespectsList L),
    (listRecoloringGraph G L).Reachable ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩

/-- Definitional expansion of `ListRecoloringEquiv`. -/
lemma listRecoloringEquiv_def (G : SimpleGraph V) (L : V → Finset α)
    (c₁ c₂ : G.Coloring α) :
    ListRecoloringEquiv G L c₁ c₂ =
      ∃ (hc₁ : c₁.RespectsList L) (hc₂ : c₂.RespectsList L),
        (listRecoloringGraph G L).Reachable ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ := rfl

/-- Characterization of `ListRecoloringEquiv`. -/
@[simp, grind =]
theorem listRecoloringEquiv_iff {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} :
    ListRecoloringEquiv G L c₁ c₂ ↔
      ∃ (hc₁ : c₁.RespectsList L) (hc₂ : c₂.RespectsList L),
        (listRecoloringGraph G L).Reachable ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ := Iff.rfl

theorem ListRecoloringEquiv.respectsList_left {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} (h : ListRecoloringEquiv G L c₁ c₂) : c₁.RespectsList L :=
  let ⟨hc₁, _⟩ := h; hc₁

theorem ListRecoloringEquiv.respectsList_right {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} (h : ListRecoloringEquiv G L c₁ c₂) : c₂.RespectsList L :=
  let ⟨_, hc₂, _⟩ := h; hc₂

theorem ListRecoloringEquiv.refl {G : SimpleGraph V} {L : V → Finset α}
    {c : G.Coloring α} (hc : c.RespectsList L) : ListRecoloringEquiv G L c c :=
  ⟨hc, hc, Reachable.refl _⟩

theorem ListRecoloringEquiv.symm {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} (h : ListRecoloringEquiv G L c₁ c₂) : ListRecoloringEquiv G L c₂ c₁ :=
  let ⟨hc₁, hc₂, hr⟩ := h; ⟨hc₂, hc₁, hr.symm⟩

theorem ListRecoloringEquiv.trans {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ c₃ : G.Coloring α} (h₁ : ListRecoloringEquiv G L c₁ c₂)
    (h₂ : ListRecoloringEquiv G L c₂ c₃) : ListRecoloringEquiv G L c₁ c₃ :=
  let ⟨hc₁, _, hr₁⟩ := h₁
  let ⟨_, hc₃, hr₂⟩ := h₂
  ⟨hc₁, hc₃, hr₁.trans hr₂⟩

theorem ListRecoloringEquiv.of_recolorVertex {G : SimpleGraph V} {L : V → Finset α}
    {c : G.Coloring α} (hc : c.RespectsList L) (v : V) (a : α)
    (ha : ∀ u : V, G.Adj v u → c u ≠ a) (haL : a ∈ L v) :
    ListRecoloringEquiv G L c (c.recolorVertex v a ha) := by
  classical
  have hc' : (c.recolorVertex v a ha).RespectsList L := fun w ↦ by
    by_cases hw : w = v
    · subst hw; simpa using haL
    · rw [c.recolorVertex_of_ne v a ha hw]; exact hc w
  by_cases hne : a = c v
  · rw [c.recolorVertex_eq_self v ha hne]; exact ListRecoloringEquiv.refl hc
  · exact ⟨hc, hc', Adj.reachable (c.recolorVertex_adj_of_ne v ha hne)⟩

/-- A list recolouring sequence from `c₁` to `c₂` with respect to `L` is a recolouring sequence
from `c₁` to `c₂` all of whose intermediate colourings respect `L`. -/
@[expose] def IsListRecoloringSeqFrom {G : SimpleGraph V} (L : V → Finset α)
    (c₁ c₂ : G.Coloring α) (seq : List (G.Coloring α)) : Prop :=
  IsRecoloringSeqFrom c₁ c₂ seq ∧ ∀ c ∈ seq, c.RespectsList L

/-- Definitional expansion of `IsListRecoloringSeqFrom`. -/
lemma isListRecoloringSeqFrom_def {G : SimpleGraph V} (L : V → Finset α)
    (c₁ c₂ : G.Coloring α) (seq : List (G.Coloring α)) :
    IsListRecoloringSeqFrom L c₁ c₂ seq =
      (IsRecoloringSeqFrom c₁ c₂ seq ∧ ∀ c ∈ seq, c.RespectsList L) := rfl

/-- Characterization of `IsListRecoloringSeqFrom`. -/
@[simp, grind =]
theorem isListRecoloringSeqFrom_iff {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} {seq : List (G.Coloring α)} :
    IsListRecoloringSeqFrom L c₁ c₂ seq ↔
      IsRecoloringSeqFrom c₁ c₂ seq ∧ ∀ c ∈ seq, c.RespectsList L := Iff.rfl

theorem IsListRecoloringSeqFrom.refl {G : SimpleGraph V} {L : V → Finset α}
    {c : G.Coloring α} (hc : c.RespectsList L) :
    IsListRecoloringSeqFrom L c c [c] :=
  ⟨IsRecoloringSeqFrom.refl c, fun _ h ↦ by simpa using (List.mem_singleton.mp h) ▸ hc⟩

theorem IsListRecoloringSeqFrom.of_recolorVertex {G : SimpleGraph V} {L : V → Finset α}
    {c : G.Coloring α} (hc : c.RespectsList L) (v : V) (a : α)
    (ha : ∀ u : V, G.Adj v u → c u ≠ a) (haL : a ∈ L v) :
    IsListRecoloringSeqFrom L c (c.recolorVertex v a ha) [c, c.recolorVertex v a ha] := by
  classical
  refine ⟨IsRecoloringSeqFrom.of_recolorVertex c v a ha, fun d hd ↦ ?_⟩
  rcases List.mem_cons.mp hd with rfl | hd'
  · exact hc
  · rw [List.mem_singleton.mp hd']
    intro w
    by_cases hw : w = v
    · subst hw; simpa using haL
    · rw [c.recolorVertex_of_ne v a ha hw]; exact hc w

theorem IsListRecoloringSeqFrom.append {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ c₃ : G.Coloring α} {s₁ s₂ : List (G.Coloring α)}
    (h₁ : IsListRecoloringSeqFrom L c₁ c₂ s₁)
    (h₂ : IsListRecoloringSeqFrom L c₂ c₃ s₂) :
    IsListRecoloringSeqFrom L c₁ c₃ (s₁ ++ s₂.tail) :=
  ⟨h₁.1.append h₂.1, fun d hd ↦ (List.mem_append.mp hd).elim
    (h₁.2 d) (fun h ↦ h₂.2 d (List.mem_of_mem_tail h))⟩

theorem IsListRecoloringSeqFrom.reverse {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} {seq : List (G.Coloring α)}
    (h : IsListRecoloringSeqFrom L c₁ c₂ seq) :
    IsListRecoloringSeqFrom L c₂ c₁ seq.reverse :=
  ⟨h.1.reverse, fun d hd ↦ h.2 d (List.mem_reverse.mp hd)⟩

theorem IsListRecoloringSeqFrom.mono_list {G : SimpleGraph V} {L₁ L₂ : V → Finset α}
    (hL : ∀ v : V, L₁ v ⊆ L₂ v) {c₁ c₂ : G.Coloring α} {seq : List (G.Coloring α)}
    (h : IsListRecoloringSeqFrom L₁ c₁ c₂ seq) :
    IsListRecoloringSeqFrom L₂ c₁ c₂ seq :=
  ⟨h.1, fun c hc ↦ (h.2 c hc).mono hL⟩

private lemma exists_walk_list_aux {G : SimpleGraph V} {L : V → Finset α} :
    ∀ (seq : List (G.Coloring α)) {c₁ c₂ : G.Coloring α}
      (hc₁ : c₁.RespectsList L) (hc₂ : c₂.RespectsList L),
      G.IsRecoloringSeq α seq → (∀ c ∈ seq, c.RespectsList L) →
      seq.head? = some c₁ → seq.getLast? = some c₂ →
      ∃ w : (listRecoloringGraph G L).Walk ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩,
        w.length ≤ seq.length - 1
  | [], _, _, _, _, _, _, hhead, _ => by simp at hhead
  | [c], c₁, c₂, hc₁, hc₂, _, _, hhead, hlast => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    subst hhead hlast
    exact ⟨Walk.nil, by simp⟩
  | a :: b :: seq, c₁, c₂, hc₁, hc₂, hseq, hL, hhead, hlast => by
    classical
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨hstep, htail⟩ := isRecoloringSeq_cons_cons.mp hseq
    have hbL : b.RespectsList L := hL b (by simp)
    have hL' : ∀ c ∈ b :: seq, c.RespectsList L := fun c hc ↦
      hL c (List.mem_cons_of_mem a hc)
    have hlast' : (b :: seq).getLast? = some c₂ := by simpa using hlast
    obtain ⟨w, hw⟩ := exists_walk_list_aux (b :: seq) hbL hc₂ htail hL' rfl hlast'
    by_cases hab : a = b
    · subst hab
      exact ⟨w, hw.trans (by simp)⟩
    · simp only [List.length_cons, Nat.add_sub_cancel] at hw ⊢
      have hadj : (listRecoloringGraph G L).Adj ⟨a, hc₁⟩ ⟨b, hbL⟩ := ⟨hab, hstep⟩
      exact ⟨Walk.cons hadj w, by rw [Walk.length_cons]; omega⟩

/-- Every `L`-recolouring sequence compresses to a walk in `listRecoloringGraph G L` of length at
most `seq.length - 1`. -/
theorem IsListRecoloringSeqFrom.exists_walk {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} {seq : List (G.Coloring α)}
    (h : IsListRecoloringSeqFrom L c₁ c₂ seq) :
    ∃ (hc₁ : c₁.RespectsList L) (hc₂ : c₂.RespectsList L)
      (w : (listRecoloringGraph G L).Walk ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩),
      w.length ≤ seq.length - 1 := by
  have hc₁ : c₁.RespectsList L := h.2 c₁ (List.mem_of_head? h.1.2.1)
  have hc₂ : c₂.RespectsList L := h.2 c₂ (List.mem_of_getLast? h.1.2.2)
  obtain ⟨w, hw⟩ := exists_walk_list_aux seq hc₁ hc₂ h.1.1 h.2 h.1.2.1 h.1.2.2
  exact ⟨hc₁, hc₂, w, hw⟩

/-- Any `L`-recolouring sequence from `c₁` to `c₂` yields `ListRecoloringEquiv G L c₁ c₂`. -/
theorem IsListRecoloringSeqFrom.equiv {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} {seq : List (G.Coloring α)}
    (h : IsListRecoloringSeqFrom L c₁ c₂ seq) : ListRecoloringEquiv G L c₁ c₂ :=
  let ⟨hc₁, hc₂, w, _⟩ := h.exists_walk
  ⟨hc₁, hc₂, ⟨w⟩⟩

/-- Every `L`-recolouring sequence bounds distance in `listRecoloringGraph G L`. -/
theorem IsListRecoloringSeqFrom.dist_le {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} {seq : List (G.Coloring α)}
    (h : IsListRecoloringSeqFrom L c₁ c₂ seq)
    (hc₁ : c₁.RespectsList L) (hc₂ : c₂.RespectsList L) :
    (listRecoloringGraph G L).dist ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ≤ seq.length - 1 := by
  obtain ⟨hc₁', hc₂', w, hw⟩ := h.exists_walk
  exact (SimpleGraph.dist_le w).trans hw

/-- A walk in `listRecoloringGraph G L` lifts to `unfrozenListRecoloringGraph G L` whenever its
endpoints are unfrozen. -/
theorem walk_unfrozen_of_walk_listRecoloringGraph {G : SimpleGraph V} {L : V → Finset α}
    {a b : {c : G.Coloring α // c.RespectsList L}}
    (w : (listRecoloringGraph G L).Walk a b)
    (ha : IsColoringUnfrozen G L a.1) (hb : IsColoringUnfrozen G L b.1) :
    ∃ w' : (unfrozenListRecoloringGraph G L).Walk ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, hb⟩,
      w'.length = w.length := by
  induction w with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons x y z hadj w' ih =>
    have hy_unf : IsColoringUnfrozen G L y.1 :=
      (isColoringUnfrozen_of_listRecoloringGraph_adj hadj).2
    obtain ⟨w'', hw''⟩ := ih hy_unf hb
    have hadj' : (unfrozenListRecoloringGraph G L).Adj ⟨x.1, x.2, ha⟩ ⟨y.1, y.2, hy_unf⟩ :=
      hadj
    exact ⟨Walk.cons hadj' w'', by simp [hw'']⟩

/-- Every `L`-recolouring sequence between unfrozen colourings yields reachability and a walk-length
bound in `\hat{C}(G, L)`. -/
theorem IsListRecoloringSeqFrom.exists_unfrozen_walk {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} {seq : List (G.Coloring α)}
    (h : IsListRecoloringSeqFrom L c₁ c₂ seq)
    (hu₁ : IsColoringUnfrozen G L c₁) (hu₂ : IsColoringUnfrozen G L c₂) :
    ∃ (hc₁ : c₁.RespectsList L ∧ IsColoringUnfrozen G L c₁)
      (hc₂ : c₂.RespectsList L ∧ IsColoringUnfrozen G L c₂)
      (w : (unfrozenListRecoloringGraph G L).Walk ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩),
      w.length ≤ seq.length - 1 := by
  obtain ⟨hr₁, hr₂, w, hw⟩ := h.exists_walk
  obtain ⟨w', hw'⟩ := walk_unfrozen_of_walk_listRecoloringGraph w hu₁ hu₂
  exact ⟨⟨hr₁, hu₁⟩, ⟨hr₂, hu₂⟩, w', hw' ▸ hw⟩

/-- `ListRecoloringEquiv` between unfrozen colourings gives reachability in `\hat{C}(G, L)`. -/
theorem ListRecoloringEquiv.unfrozen_reachable {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : G.Coloring α} (h : ListRecoloringEquiv G L c₁ c₂)
    (hu₁ : IsColoringUnfrozen G L c₁) (hu₂ : IsColoringUnfrozen G L c₂) :
    (unfrozenListRecoloringGraph G L).Reachable
      ⟨c₁, h.respectsList_left, hu₁⟩ ⟨c₂, h.respectsList_right, hu₂⟩ := by
  obtain ⟨hr₁, hr₂, ⟨w⟩⟩ := h
  obtain ⟨w', _⟩ := walk_unfrozen_of_walk_listRecoloringGraph w hu₁ hu₂
  exact ⟨w'⟩

end BasicDefs

section RestrictionAndLifting

variable {V α : Type*}

/-- The restricted list assignment `L_W` on `G[W]` obtained by deleting colours used by `a` on
neighbours outside `W` (Observation `lem:restrictedontosubgraph`). -/
@[expose] noncomputable def listRestrict (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (L : V → Finset α) (a : G.Coloring α) (W : Set V) (v : W) : Finset α := by
  classical
  exact L v.1 \ ((G.neighborFinset v.1).filter (· ∉ W)).image a

/-- Definitional expansion of `listRestrict`. -/
lemma listRestrict_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (L : V → Finset α) (a : G.Coloring α) (W : Set V) (v : W) :
    listRestrict G L a W v =
      (by classical exact L v.1 \ ((G.neighborFinset v.1).filter (· ∉ W)).image a) := rfl

/-- Membership characterization of `listRestrict`. -/
@[simp, grind =]
theorem mem_listRestrict_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} {a : G.Coloring α} {W : Set V} {v : W} {c : α} :
    c ∈ listRestrict G L a W v ↔ c ∈ L v.1 ∧ ∀ w : V, G.Adj v.1 w → w ∉ W → a w ≠ c := by
  classical
  simp only [listRestrict, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
    mem_neighborFinset, not_exists, not_and]
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun w hvw hwW haw ↦ h w ⟨hvw, hwW⟩ haw⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun w ⟨hvw, hwW⟩ haw ↦ h w hvw hwW haw⟩

/-- Restricting an `L`-colouring `a` to `G[W]` yields a `listRestrict`-colouring of `G[W]`. -/
theorem induce_respectsList_listRestrict {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L) (W : Set V) :
    (a.induce W).RespectsList (listRestrict G L a W) := fun v ↦
  mem_listRestrict_iff.mpr ⟨ha v.1, fun _ hvw _ haw ↦ a.valid hvw haw.symm⟩

/-- `listRestrict` preserves the `+t`-list condition at every vertex `v ∈ W`. -/
theorem isPlusListAt_listRestrict {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} (a : G.Coloring α) (W : Set V) [Fintype W]
    [DecidableRel (G.induce W).Adj] {v : W} {t : ℕ}
    (hv : IsPlusListAt G L t v.1) :
    IsPlusListAt (G.induce W) (listRestrict G L a W) t v := by
  classical
  let sIn := (G.neighborFinset v.1).filter (· ∈ W)
  let sOut := (G.neighborFinset v.1).filter (· ∉ W)
  have himg_card : (sOut.image a).card ≤ sOut.card := Finset.card_image_le
  have hpart : sIn.card + sOut.card = G.degree v.1 := by
    have hdisj : Disjoint sIn sOut :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : sIn ∪ sOut = G.neighborFinset v.1 := by
      ext x; simp only [sIn, sOut, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
        if hx : x ∈ W then Or.inl ⟨h, hx⟩ else Or.inr ⟨h, hx⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree]
  have hin_eq : ((G.induce W).neighborFinset v).card = sIn.card := by
    let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.card_map emb]
    congr 1
    ext u
    simp only [sIn, Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset,
      Finset.mem_filter, Subtype.exists]
    exact ⟨fun ⟨w, hwW, hvw, hwu⟩ ↦ hwu ▸ ⟨hvw, hwW⟩, fun ⟨hvu, huW⟩ ↦ ⟨u, huW, hvu, rfl⟩⟩
  rw [isPlusListAt_iff] at *
  have hsdiff : (L v.1).card ≤ (L v.1 \ sOut.image a).card + (sOut.image a).card := by
    have hle := Finset.card_sdiff_add_card_inter (L v.1) (sOut.image a)
    have hint : (L v.1 ∩ sOut.image a).card ≤ (sOut.image a).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  change G.degree v.1 + t ≤ (L v.1).card at hv
  rw [← (G.induce W).card_neighborFinset_eq_degree v, hin_eq]
  have hlist_eq : listRestrict G L a W v = L v.1 \ sOut.image a := by
    ext c; simp [sOut, mem_listRestrict_iff, Finset.mem_sdiff, Finset.mem_image,
      Finset.mem_filter, mem_neighborFinset]
  rw [hlist_eq]
  omega

/-- Replace the restriction of `a` on `W` by a `listRestrict`-colouring `c` of `G[W]`. -/
noncomputable def overrideColoring {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} (a : G.Coloring α) (W : Set V)
    (c : (G.induce W).Coloring α) (hc : c.RespectsList (listRestrict G L a W)) :
    G.Coloring α := by
  classical
  refine Coloring.mk (fun v ↦ if hv : v ∈ W then c ⟨v, hv⟩ else a v) fun {u w} huw ↦ ?_
  by_cases hu : u ∈ W <;> by_cases hw : w ∈ W
  · simp only [hu, hw, ↓reduceDIte]
    exact c.valid huw
  · simp only [hu, hw, ↓reduceDIte]
    have hmem := (mem_listRestrict_iff.mp (hc ⟨u, hu⟩)).2 w huw hw
    exact hmem.symm
  · simp only [hu, hw, ↓reduceDIte]
    have hmem := (mem_listRestrict_iff.mp (hc ⟨w, hw⟩)).2 u huw.symm hu
    exact hmem
  · simp only [hu, hw, ↓reduceDIte]
    exact a.valid huw

@[simp]
theorem overrideColoring_apply_mem {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} (a : G.Coloring α) {W : Set V}
    (c : (G.induce W).Coloring α) (hc : c.RespectsList (listRestrict G L a W))
    {v : V} (hv : v ∈ W) :
    overrideColoring a W c hc v = c ⟨v, hv⟩ := by
  classical
  change (if hv' : v ∈ W then c ⟨v, hv'⟩ else a v) = c ⟨v, hv⟩
  simp [hv]

@[simp]
theorem overrideColoring_apply_notMem {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} (a : G.Coloring α) {W : Set V}
    (c : (G.induce W).Coloring α) (hc : c.RespectsList (listRestrict G L a W))
    {v : V} (hv : v ∉ W) :
    overrideColoring a W c hc v = a v := by
  classical
  change (if hv' : v ∈ W then c ⟨v, hv'⟩ else a v) = a v
  simp [hv]

theorem overrideColoring_respectsList {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L)
    {W : Set V} (c : (G.induce W).Coloring α) (hc : c.RespectsList (listRestrict G L a W)) :
    (overrideColoring a W c hc).RespectsList L := fun v ↦ by
  classical
  by_cases hv : v ∈ W
  · rw [overrideColoring_apply_mem a c hc hv]
    exact (mem_listRestrict_iff.mp (hc ⟨v, hv⟩)).1
  · rw [overrideColoring_apply_notMem a c hc hv]
    exact ha v

theorem overrideColoring_induce_self {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L)
    (W : Set V) :
    overrideColoring a W (a.induce W) (induce_respectsList_listRestrict ha W) = a := by
  ext v
  classical
  by_cases hv : v ∈ W
  · simp [hv]
  · simp [hv]

/-- Observation `lem:restrictedontosubgraph` (part 1): if `y ∈ W` is unfrozen under `a`, then `y`
is unfrozen under `a_W` with respect to `L_W`. -/
theorem isVertexUnfrozen_induce_of_isVertexUnfrozen {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {L : V → Finset α} {a : G.Coloring α}
    {W : Set V} {y : V} (hy : y ∈ W) (hunf : IsVertexUnfrozen G L a y) :
    IsVertexUnfrozen (G.induce W) (listRestrict G L a W) (a.induce W) ⟨y, hy⟩ := by
  obtain ⟨c, hcL, hcne, hcnbr⟩ := hunf
  refine ⟨c, mem_listRestrict_iff.mpr ⟨hcL, fun w hyw _ ↦ hcnbr w hyw⟩, hcne, fun u hyu ↦ ?_⟩
  exact hcnbr u.1 hyu

/-- If `v ∈ W` is unfrozen under `c` with respect to `L_W`, then `v` is unfrozen under the
lifted colouring `overrideColoring a W c hc` with respect to `L`. -/
theorem isVertexUnfrozen_overrideColoring_of_isVertexUnfrozen {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {L : V → Finset α} (a : G.Coloring α)
    {W : Set V} {c : (G.induce W).Coloring α} (hc : c.RespectsList (listRestrict G L a W))
    {v : V} (hv : v ∈ W)
    (hunf : IsVertexUnfrozen (G.induce W) (listRestrict G L a W) c ⟨v, hv⟩) :
    IsVertexUnfrozen G L (overrideColoring a W c hc) v := by
  obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hunf
  obtain ⟨hcolL', hcolout⟩ := mem_listRestrict_iff.mp hcolL
  refine ⟨col, hcolL', ?_, fun u hvu ↦ ?_⟩
  · simpa [overrideColoring_apply_mem a c hc hv] using hcolne
  · classical
    by_cases hu : u ∈ W
    · rw [overrideColoring_apply_mem a c hc hu]
      exact hcolnbr ⟨u, hu⟩ hvu
    · rw [overrideColoring_apply_notMem a c hc hu]
      exact hcolout u hvu hu

private lemma lift_seq_aux {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L)
    (W : Set V) :
    ∀ (seq : List ((G.induce W).Coloring α)),
      (G.induce W).IsRecoloringSeq α seq →
      (∀ c ∈ seq, c.RespectsList (listRestrict G L a W)) →
      ∀ {c₁ c₂ : (G.induce W).Coloring α}
        (hc₁ : c₁.RespectsList (listRestrict G L a W))
        (hc₂ : c₂.RespectsList (listRestrict G L a W)),
        seq.head? = some c₁ → seq.getLast? = some c₂ →
        ∃ seq' : List (G.Coloring α),
          IsListRecoloringSeqFrom L (overrideColoring a W c₁ hc₁)
            (overrideColoring a W c₂ hc₂) seq' ∧
          seq'.length = seq.length ∧
          (∀ d ∈ seq', ∀ w ∉ W, d w = a w)
  | [], _, _, _, _, _, _, hhead, _ => by simp at hhead
  | [c], _, _, c₁, c₂, hc₁, hc₂, hhead, hlast => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    rcases hhead with rfl
    rcases hlast with rfl
    refine ⟨[overrideColoring a W c hc₁],
      IsListRecoloringSeqFrom.refl (overrideColoring_respectsList ha c hc₁),
      rfl, fun d hd w hw ↦ ?_⟩
    rw [List.mem_singleton.mp hd]
    exact overrideColoring_apply_notMem a c hc₁ hw
  | a₁ :: c₂ :: rest, hseq, hL, c₁', c₂', hc₁', hc₂', hhead, hlast => by
    classical
    simp only [List.head?_cons, Option.some.injEq] at hhead
    rcases hhead with rfl
    obtain ⟨⟨v, hv⟩, htail⟩ := isRecoloringSeq_cons_cons.mp hseq
    have hc₂L : c₂.RespectsList (listRestrict G L a W) := hL c₂ (by simp)
    have hL' : ∀ c ∈ c₂ :: rest, c.RespectsList (listRestrict G L a W) :=
      fun c hc ↦ hL c (List.mem_cons_of_mem a₁ hc)
    have hlast' : (c₂ :: rest).getLast? = some c₂' := by simpa using hlast
    obtain ⟨seq', hseq', hlen, hout⟩ :=
      lift_seq_aux ha W (c₂ :: rest) htail hL' hc₂L hc₂' rfl hlast'
    let d₁ := overrideColoring a W a₁ hc₁'
    let d₂ := overrideColoring a W c₂ hc₂L
    have hhead' : seq'.head? = some d₂ := hseq'.1.2.1
    have hstep : ∃ u : V, ∀ w : V, w ≠ u → d₁ w = d₂ w := ⟨v.1, fun w hw ↦ by
      by_cases hwW : w ∈ W
      · simp only [d₁, d₂, overrideColoring_apply_mem a _ _ hwW]
        exact hv ⟨w, hwW⟩ fun h ↦ hw (congrArg Subtype.val h)
      · simp only [d₁, d₂, overrideColoring_apply_notMem a _ _ hwW]⟩
    refine ⟨d₁ :: seq', ?_, by simp [hlen], fun d hd w hw ↦ ?_⟩
    · refine ⟨⟨?_, rfl, ?_⟩, fun d hd ↦ ?_⟩
      · rw [isRecoloringSeq_cons]
        refine ⟨fun b hb ↦ ?_, hseq'.1.1⟩
        rw [hhead', Option.mem_def, Option.some.injEq] at hb
        subst hb; exact hstep
      · cases seq' with
        | nil => simp at hhead'
        | cons x xs => exact hseq'.1.2.2
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact overrideColoring_respectsList ha a₁ hc₁'
        · exact hseq'.2 d hd'
    · rcases List.mem_cons.mp hd with rfl | hd'
      · exact overrideColoring_apply_notMem a a₁ hc₁' hw
      · exact hout d hd' w hw

/-- Observation `lem:restrictedontosubgraph` (part 2): any `L_W`-recolouring sequence from `a_W`
to `c` in `G[W]` lifts to an `L`-recolouring sequence of the same length from `a` to
`overrideColoring a W c hc` in `G`, touching only vertices of `W`. -/
theorem lift_listRecoloringSeq_of_induce {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L)
    {W : Set V} {c : (G.induce W).Coloring α} {seq : List ((G.induce W).Coloring α)}
    (hseq : IsListRecoloringSeqFrom (listRestrict G L a W) (a.induce W) c seq) :
    ∃ (hc : c.RespectsList (listRestrict G L a W)) (seq' : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a (overrideColoring a W c hc) seq' ∧
      seq'.length = seq.length ∧
      (∀ d ∈ seq', ∀ w ∉ W, d w = a w) := by
  have hc : c.RespectsList (listRestrict G L a W) := hseq.2 c (List.mem_of_getLast? hseq.1.2.2)
  have haW := induce_respectsList_listRestrict ha W
  obtain ⟨seq', hseq', hlen, hout⟩ :=
    lift_seq_aux ha W seq hseq.1.1 hseq.2 haW hc hseq.1.2.1 hseq.1.2.2
  rw [overrideColoring_induce_self ha W] at hseq'
  exact ⟨hc, seq', hseq', hlen, hout⟩

/-- Lifting `ListRecoloringEquiv` from `G[W]` with lists `L_W` back to `G` with lists `L`. -/
theorem lift_listRecoloringEquiv_of_induce {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L)
    {W : Set V} {c : (G.induce W).Coloring α}
    (heq : ListRecoloringEquiv (G.induce W) (listRestrict G L a W) (a.induce W) c) :
    ∃ hc : c.RespectsList (listRestrict G L a W),
      ListRecoloringEquiv G L a (overrideColoring a W c hc) := by
  obtain ⟨_, hc, ⟨w⟩⟩ := heq
  have hseq : IsListRecoloringSeqFrom (listRestrict G L a W) (a.induce W) c
      (w.support.map Subtype.val) := by
    refine ⟨⟨?_, ?_, ?_⟩, fun d hd ↦ ?_⟩
    · rw [isRecoloringSeq_iff, List.isChain_map]
      exact w.isChain_adj_support.imp fun x y hxy ↦ hxy.2
    · rw [List.head?_map, List.head?_eq_some_head w.support_ne_nil, w.head_support]; rfl
    · rw [List.getLast?_map, List.getLast?_eq_some_getLast w.support_ne_nil, w.getLast_support]; rfl
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
      exact x.2
  obtain ⟨hc', seq', hseq', _⟩ := lift_listRecoloringSeq_of_induce ha hseq
  exact ⟨hc', hseq'.equiv⟩

end RestrictionAndLifting

section PartialExtensionAndGoodPairs

variable {V α : Type*}

/-- Greedy extension of a partial proper `L`-colouring on `S` to a full proper `L`-colouring of
`G` when every vertex outside `S` has a `+1`-list (Section 3, lines 579-583). -/
theorem exists_respectsList_extending [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α}
    (S : Finset V) (c₀ : (G.induce (S : Set V)).Coloring α)
    (hc₀ : c₀.RespectsList (fun v ↦ L v.1))
    (hplus : ∀ v ∉ S, IsPlusListAt G L 1 v) :
    ∃ c : G.Coloring α, c.RespectsList L ∧ ∀ v : S, c v.1 = c₀ v := by
  classical
  suffices ∀ (n : ℕ) (T : Finset V), S ⊆ T →
      ∀ (d₀ : (G.induce (T : Set V)).Coloring α),
        d₀.RespectsList (fun v ↦ L v.1) → (Finset.univ \ T).card = n →
        ∃ c : G.Coloring α, c.RespectsList L ∧ ∀ v : T, c v.1 = d₀ v by
    obtain ⟨c, hcL, hcext⟩ := this (Finset.univ \ S).card S Subset.rfl c₀ hc₀ rfl
    exact ⟨c, hcL, fun v ↦ hcext ⟨v.1, v.2⟩⟩
  intro n
  induction n with
  | zero =>
    intro T _ d₀ hd₀ hcard
    have hT : T = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      exact Finset.Subset.antisymm (Finset.subset_univ _) hcard
    let c : G.Coloring α := Coloring.mk (fun v ↦ d₀ ⟨v, hT ▸ Finset.mem_univ v⟩)
      fun {u w} huw ↦ d₀.valid huw
    exact ⟨c, fun v ↦ hd₀ ⟨v, hT ▸ Finset.mem_univ v⟩, fun ⟨v, hv⟩ ↦ rfl⟩
  | succ m ih =>
    intro T hST d₀ hd₀ hcard
    have hne : (Finset.univ \ T).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
    have hxS : x ∉ S := fun h ↦ hxT (hST h)
    have hplusx : G.degree x + 1 ≤ (L x).card := hplus x hxS
    let nbrT : Finset T := T.attach.filter fun u ↦ G.Adj x u.1
    let used : Finset α := nbrT.image d₀
    have hused_le : used.card ≤ G.degree x := by
      calc used.card ≤ nbrT.card := Finset.card_image_le
        _ = (T.attach.filter fun u ↦ G.Adj x u.1).card := rfl
        _ ≤ (G.neighborFinset x).card := by
          let f : T → V := Subtype.val
          rw [← Finset.card_map ⟨f, Subtype.val_injective⟩]
          refine Finset.card_le_card fun y hy ↦ ?_
          obtain ⟨⟨u, huT⟩, hmem, rfl⟩ := Finset.mem_map.mp hy
          exact (G.mem_neighborFinset x u).mpr (Finset.mem_filter.mp hmem).2
        _ = G.degree x := G.card_neighborFinset_eq_degree x
    have hlt : (L x ∩ used).card < (L x).card := by
      have h1 : (L x ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨col, hcolL, hcolu⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne fun h ↦ by
        rw [h] at hlt; exact lt_irrefl _ hlt))
    have hcol_free : ∀ u : T, G.Adj x u.1 → d₀ u ≠ col := fun u hxu heq ↦
      hcolu (Finset.mem_inter.mpr ⟨hcolL, Finset.mem_image.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxu⟩, heq⟩⟩)
    let T' : Finset V := insert x T
    have memT : ∀ v : T', v.1 ≠ x → v.1 ∈ T := fun v hv ↦ by
      rcases Finset.mem_insert.mp v.2 with h | h
      · exact absurd h hv
      · exact h
    let f : T' → α := fun v ↦ if hv : v.1 = x then col else d₀ ⟨v.1, memT v hv⟩
    have hf_valid : ∀ {u w : T'}, (G.induce (T' : Set V)).Adj u w → f u ≠ f w := by
      intro u w huw
      have huwG : G.Adj u.1 w.1 := huw
      by_cases hu : u.1 = x <;> by_cases hw : w.1 = x
      · rw [hu, hw] at huwG
        exact (G.irrefl huwG).elim
      · simp only [f, hu, hw, ↓reduceDIte]
        rw [hu] at huwG
        exact (hcol_free ⟨w.1, memT w hw⟩ huwG).symm
      · simp only [f, hu, hw, ↓reduceDIte]
        rw [hw] at huwG
        exact hcol_free ⟨u.1, memT u hu⟩ huwG.symm
      · simp only [f, hu, hw, ↓reduceDIte]
        exact d₀.valid huwG
    let d₁ : (G.induce (T' : Set V)).Coloring α := Coloring.mk f hf_valid
    have hd₁ : d₁.RespectsList (fun v ↦ L v.1) := fun v ↦ by
      by_cases hv : v.1 = x
      · change f v ∈ L v.1
        simp only [f, hv, ↓reduceDIte]
        exact hv ▸ hcolL
      · change f v ∈ L v.1
        simp only [f, hv, ↓reduceDIte]
        exact hd₀ _
    have hcard' : (Finset.univ \ T').card = m := by
      have hsub : Finset.univ \ T' = (Finset.univ \ T).erase x := by
        ext y; simp [T', Finset.mem_sdiff, Finset.mem_erase]
      rw [hsub, Finset.card_erase_of_mem hx, hcard]; omega
    obtain ⟨c, hcL, hcext⟩ := ih T' (hST.trans (Finset.subset_insert x T)) d₁ hd₁ hcard'
    refine ⟨c, hcL, fun ⟨v, hvT⟩ ↦ ?_⟩
    have hvT' : v ∈ T' := Finset.mem_insert_of_mem hvT
    have hvx : v ≠ x := fun h ↦ hxT (h ▸ hvT)
    rw [hcext ⟨v, hvT'⟩]
    change f ⟨v, hvT'⟩ = d₀ ⟨v, hvT⟩
    simp only [f, hvx, ↓reduceDIte]

/-- Extension of a partial `+1`-list colouring when `S` consists of vertices already coloured. -/
theorem exists_respectsList_extending_all [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α}
    (hplus : IsPlusList G L 1) (S : Finset V) (c₀ : (G.induce (S : Set V)).Coloring α)
    (hc₀ : c₀.RespectsList (fun v ↦ L v.1)) :
    ∃ c : G.Coloring α, c.RespectsList L ∧ ∀ v : S, c v.1 = c₀ v :=
  exists_respectsList_extending S c₀ hc₀ fun v _ ↦ hplus v

/-- A connected graph with a `+0`-list assignment in which at least one vertex has a `+1`-list
admits a proper `L`-colouring (Introduction, lines 320-325). -/
theorem exists_respectsList_of_plusZero_of_exists_plusOne [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected)
    (h0 : IsPlusList G L 0) (h1 : ∃ w : V, IsPlusListAt G L 1 w) :
    ∃ c : G.Coloring α, c.RespectsList L := by
  obtain ⟨w, hw⟩ := h1
  exact hasListColoring_of_connected_of_exists_degree_lt hconn
    (fun v ↦ by simpa [isPlusListAt_iff] using h0 v)
    ⟨w, by simpa [isPlusListAt_iff] using hw⟩

/-- A *good pair* for `v` with respect to `a` is a pair of distinct neighbours `w₁, w₂ ∈ N(v)`
receiving the same colour `a w₁ = a w₂` (Definition `\label{good-pair-defn}`). -/
@[expose] def IsGoodPair (G : SimpleGraph V) (a : G.Coloring α) (v w₁ w₂ : V) : Prop :=
  w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ ∧ a w₁ = a w₂

/-- Definitional expansion of `IsGoodPair`. -/
lemma isGoodPair_def (G : SimpleGraph V) (a : G.Coloring α) (v w₁ w₂ : V) :
    IsGoodPair G a v w₁ w₂ = (w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ ∧ a w₁ = a w₂) := rfl

/-- Characterization of `IsGoodPair`. -/
@[simp, grind =]
theorem isGoodPair_iff {G : SimpleGraph V} {a : G.Coloring α} {v w₁ w₂ : V} :
    IsGoodPair G a v w₁ w₂ ↔ w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ ∧ a w₁ = a w₂ := Iff.rfl

theorem IsGoodPair.not_adj {G : SimpleGraph V} {a : G.Coloring α} {v w₁ w₂ : V}
    (h : IsGoodPair G a v w₁ w₂) : ¬ G.Adj w₁ w₂ := fun hadj ↦ a.valid hadj h.2.2.2

theorem IsGoodPair.symm {G : SimpleGraph V} {a : G.Coloring α} {v w₁ w₂ : V}
    (h : IsGoodPair G a v w₁ w₂) : IsGoodPair G a v w₂ w₁ :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩

/-- A *very good pair* for `v` with respect to `a` is a good pair whose removal leaves `G`
connected (Definition `\label{good-pair-defn}`). -/
@[expose] def IsVeryGoodPair (G : SimpleGraph V) (a : G.Coloring α) (v w₁ w₂ : V) : Prop :=
  IsGoodPair G a v w₁ w₂ ∧ (G.induce ({w₁, w₂}ᶜ : Set V)).Connected

/-- Definitional expansion of `IsVeryGoodPair`. -/
lemma isVeryGoodPair_def (G : SimpleGraph V) (a : G.Coloring α) (v w₁ w₂ : V) :
    IsVeryGoodPair G a v w₁ w₂ =
      (IsGoodPair G a v w₁ w₂ ∧ (G.induce ({w₁, w₂}ᶜ : Set V)).Connected) := rfl

/-- Characterization of `IsVeryGoodPair`. -/
@[simp, grind =]
theorem isVeryGoodPair_iff {G : SimpleGraph V} {a : G.Coloring α} {v w₁ w₂ : V} :
    IsVeryGoodPair G a v w₁ w₂ ↔
      IsGoodPair G a v w₁ w₂ ∧ (G.induce ({w₁, w₂}ᶜ : Set V)).Connected := Iff.rfl

/-- If `v` has degree `Δ`, `a` respects a `(Δ + 1)`-palette `S`, and `v` is unfrozen under `a`,
then `v` has a good pair (Section 3, lines 574-576). -/
theorem exists_isGoodPair_of_isVertexUnfrozen [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset α} {Δ : ℕ} (hS : S.card = Δ + 1)
    {a : G.Coloring α} (ha : a.RespectsList (fun _ ↦ S))
    {v : V} (hvdeg : G.degree v = Δ) (hunf : IsVertexUnfrozen G (fun _ ↦ S) a v) :
    ∃ w₁ w₂ : V, IsGoodPair G a v w₁ w₂ := by
  classical
  obtain ⟨c₀, hc₀S, hc₀ne, hc₀nbr⟩ := hunf
  let avail : Finset α := S.erase (a v) |>.erase c₀
  have havail_card : avail.card ≤ Δ - 1 := by
    have h1 : (S.erase (a v)).card = Δ := by rw [Finset.card_erase_of_mem (ha v), hS]; omega
    have h2 : c₀ ∈ S.erase (a v) := Finset.mem_erase.mpr ⟨hc₀ne, hc₀S⟩
    rw [Finset.card_erase_of_mem h2, h1]
  have hmaps : ∀ w ∈ G.neighborFinset v, a w ∈ avail := fun w hw ↦ by
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    refine Finset.mem_erase.mpr ⟨hc₀nbr w hvw, Finset.mem_erase.mpr ⟨(a.valid hvw).symm, ha w⟩⟩
  have hlt : avail.card < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree, hvdeg]
    by_cases hΔ : Δ = 0
    · subst hΔ
      have hav : c₀ ∈ S.erase (a v) := Finset.mem_erase.mpr ⟨hc₀ne, hc₀S⟩
      have hcard1 : (S.erase (a v)).card = 0 := by rw [Finset.card_erase_of_mem (ha v), hS]
      exact absurd (Finset.card_pos.mpr ⟨c₀, hav⟩) (by omega)
    · omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  exact ⟨w₁, w₂, hne, (G.mem_neighborFinset v w₁).mp hw₁,
    (G.mem_neighborFinset v w₂).mp hw₂, heq⟩

end PartialExtensionAndGoodPairs

end Papers.arxiv_2505_08020
