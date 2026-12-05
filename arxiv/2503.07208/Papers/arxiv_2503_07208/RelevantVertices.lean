module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Lawqueen Kanesh, Madhumita
   Kundu, Daniel Lokshtanov, Saket Saurabh, "A Quadratic Vertex Kernel and a Subexponential
   Algorithm for Subset-FAST", arXiv:2503.07208 (v1), https://arxiv.org/abs/2503.07208v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07208.EquivalenceClasses

import Mathlib.Tactic.Linarith

/-!
# Section 5.2 (Part II): Sure Arcs, `R` Categorization, and Relevant Vertices

This module formalizes the remainder of Section 5.2 (*Quadratic Bound on Relevant Vertices in Each
Equivalence Class*, `main.tex:1045-1255`) of Jana, Kanesh, Kundu, Lokshtanov, and Saurabh
(`arXiv:2503.07208v1`):

1. **Sure arcs and `$S$-triangle` reducedness** (`main.tex:1059-1102`):
   `IsSureArc` (Definition 29), Lemma 30, `arcsBetween`,
   `NoManySTrianglesOnArcs`, and Observation 31.
2. **Categorization of `R`, Lemma 32, and Reduction Rule 7** (`main.tex:1045-1230`):
   `remVertices`, categories `catRLt`, `catRGt`, `catRPlus`, `catRMinus`, subdivisions `hatRLt`,
   `tildeRLt`, `hatRGt`, `tildeRGt`, Lemma 32, Reduction Rule 7 &
   Lemma 33, Lemma 34, and the swap-invariant terminal-consistency interface
   `IsTerminalConsistent`.
3. **Relevant vertices and quadratic upper bound** (`main.tex:1232-1243`):
   `inNeighborsIn`, `outNeighborsIn`, `relevantVertices`, `relevantVertices_subset_coreZ`, the
   `6 * k ^ 2 + 2 * k` bound `ncard_relevantVertices_le_quadratic`, and a concrete `Fin 8`
   non-vacuity witness.

## Main declarations

- `Papers.arxiv_2503_07208.IsSureArc` (`def:sure`),
  `Papers.arxiv_2503_07208.isSureArc_of_arcDisjoint_sPaths` (`lem:sure`),
  `Papers.arxiv_2503_07208.isSureArc_of_arcDisjoint_sPaths_avoiding_self`,
  `Papers.arxiv_2503_07208.arcsBetween`, `Papers.arxiv_2503_07208.NoManySTrianglesOnArcs`,
  `Papers.arxiv_2503_07208.obs_sure_arc2` (`obs:sure_arc2`)
- `Papers.arxiv_2503_07208.remVertices`, `Papers.arxiv_2503_07208.catRLt`,
  `Papers.arxiv_2503_07208.catRGt`, `Papers.arxiv_2503_07208.catRPlus`,
  `Papers.arxiv_2503_07208.catRMinus`, `Papers.arxiv_2503_07208.hatRLt`,
  `Papers.arxiv_2503_07208.tildeRLt`, `Papers.arxiv_2503_07208.hatRGt`,
  `Papers.arxiv_2503_07208.tildeRGt`, `Papers.arxiv_2503_07208.catRPlus_eq_empty`,
  `Papers.arxiv_2503_07208.catRMinus_eq_empty` (`claim:Rempty`),
  `Papers.arxiv_2503_07208.wrong_arcs_sound` (`redrule:wrong_arcs`, `lem:wrong_arcs`),
  `Papers.arxiv_2503_07208.ncard_tildeRLt_and_tildeRGt_le_of_isReducedWrongArcs` (`lem:Rbound`),
  `Papers.arxiv_2503_07208.IsTerminalConsistent`
- `Papers.arxiv_2503_07208.inNeighborsIn`, `Papers.arxiv_2503_07208.outNeighborsIn`,
  `Papers.arxiv_2503_07208.relevantVertices`,
  `Papers.arxiv_2503_07208.relevantVertices_subset_coreZ`,
  `Papers.arxiv_2503_07208.ncard_relevantVertices_le_quadratic`

## Source correspondence

- `main.tex` (`arXiv:2503.07208v1`, lines 1045–1258):
  - `\label{def:sure}`, `\label{claim:Rempty}`
  - `\label{redrule:wrong_arcs}`,
    `Z_{\relevant}` quadratic bound (`main.tex:1232-1243`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_07208

open Finset Function Relation

/-! ### 1. Sure Arcs, Many-$S$-Triangles Reducedness, and Observation 31 (`obs:sure_arc2`) -/

section SureArcs
variable {V : Type*}

/-- **Sure Arc** (`\label{def:sure}`, `main.tex:1059-1061`): an arc `e ∈ T.arcSet` is a
*sure arc* for `(T, S, k)` if every reversal `$S$-feedback arc set` of size at most `k` avoids `e`.
-/
def IsSureArc (T : Digraph V) (S : Set V) (k : ℤ) (e : V × V) : Prop :=
  e ∈ T.arcSet ∧ ∀ F : Set (V × V), F.Finite → (F.ncard : ℤ) ≤ k → IsSFeedbackArcSetRev T S F →
    e ∉ F

lemma isSureArc_def (T : Digraph V) (S : Set V) (k : ℤ) (e : V × V) :
    IsSureArc T S k e = (e ∈ T.arcSet ∧
      ∀ F : Set (V × V), F.Finite → (F.ncard : ℤ) ≤ k → IsSFeedbackArcSetRev T S F → e ∉ F) := rfl

@[simp, grind =] theorem isSureArc_iff {T : Digraph V} {S : Set V} {k : ℤ} {e : V × V} :
    IsSureArc T S k e ↔ e ∈ T.arcSet ∧
      ∀ F : Set (V × V), F.Finite → (F.ncard : ℤ) ≤ k → IsSFeedbackArcSetRev T S F → e ∉ F := .rfl

/-- If `(u, v) ∈ F` in an oriented digraph `T` and `F` is a reversal `$S$-feedback arc set`, then
every `$S$-path` `P` from `u` to `v` in `T` intersects `F` in at least one arc (`main.tex:1079`). -/
theorem nonempty_pathArcSet_inter_of_isSPathFromTo {T : Digraph V} (hT : T.IsOriented)
    {S : Set V} {F : Set (V × V)} (hF : IsSFeedbackArcSetRev T S F) {u v : V}
    (huvF : (u, v) ∈ F) {P : List V} (hP : IsSPathFromTo T S P u v) :
    (pathArcSet P ∩ F).Nonempty := by
  rw [isSFeedbackArcSetRev_iff] at hF
  rw [isSPathFromTo_iff, Digraph.isDirectedPathFromTo_iff] at hP
  obtain ⟨⟨hPpath, hhead, hlast⟩, hs⟩ := hP
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hch : P.IsChain (reverseArcs T F).Adj := by
    rw [isChain_iff_pathArcSet_subset]
    intro a ha
    have haT : T.Adj a.1 a.2 := (isChain_iff_pathArcSet_subset.mp hPpath.isChain) ha
    have haF : a ∉ F := fun h ↦ Set.eq_empty_iff_forall_notMem.mp hempty a ⟨ha, h⟩
    exact ⟨.inl haT, haF⟩
  have hnvuF : (v, u) ∉ F := fun hvuF ↦ hT.not_adj_symm (hF.1 huvF) (hF.1 hvuF)
  have hclose : (reverseArcs T F).Adj (P.getLast hPpath.ne_nil) (P.head hPpath.ne_nil) := by
    have hu : P.head hPpath.ne_nil = u :=
      Option.some.inj ((List.head?_eq_some_head hPpath.ne_nil).symm.trans hhead)
    have hv : P.getLast hPpath.ne_nil = v :=
      Option.some.inj ((List.getLast?_eq_some_getLast hPpath.ne_nil).symm.trans hlast)
    rw [hv, hu, reverseArcs_adj]
    exact ⟨.inr huvF, hnvuF⟩
  exact hF.2 ⟨P, ⟨hPpath.ne_nil, hPpath.nodup, hch, hclose⟩, hs⟩

/-- **Sure Arc Lemma** (`\label{lem:sure}`, `main.tex:1074-1080`):
if `(u, v) ∈ T.arcSet` in an oriented digraph `T` and `Ps` is a finite collection of at least
`k + 1` pairwise arc-disjoint `$S$-paths` from `u` to `v`, then `(u, v)` is a sure arc. -/
theorem isSureArc_of_arcDisjoint_sPaths {T : Digraph V} (hT : T.IsOriented) {S : Set V} {k : ℤ}
    {u v : V} (huv : (u, v) ∈ T.arcSet) {Ps : Finset (List V)}
    (hPs : ∀ P ∈ Ps, IsSPathFromTo T S P u v)
    (hdisj : (Ps : Set (List V)).PairwiseDisjoint pathArcSet) (hcard : k + 1 ≤ (#Ps : ℤ)) :
    IsSureArc T S k (u, v) := by
  refine ⟨huv, fun F hFfin hFk hF huvF ↦ ?_⟩
  classical
  have hex : ∀ P ∈ (Ps : Set (List V)), (pathArcSet P ∩ F).Nonempty :=
    fun P hP ↦ nonempty_pathArcSet_inter_of_isSPathFromTo hT hF huvF (hPs P hP)
  let g : List V → V × V := fun P ↦
    if hP : P ∈ (Ps : Set (List V)) then Classical.choose (hex P hP) else (u, v)
  have hmaps : ∀ P ∈ (Ps : Set (List V)), g P ∈ F := by
    intro P hP; simp only [g, hP, ↓reduceDIte]; exact (Classical.choose_spec (hex P hP)).2
  have hinj : Set.InjOn g (Ps : Set (List V)) := by
    intro P₁ h₁ P₂ h₂ heq
    by_contra hne
    simp only [g, h₁, h₂, ↓reduceDIte] at heq
    have hm₁ := (Classical.choose_spec (hex P₁ h₁)).1
    have hm₂ := (Classical.choose_spec (hex P₂ h₂)).1
    exact Set.disjoint_left.mp (hdisj h₁ h₂ hne) hm₁ (heq ▸ hm₂)
  have hle : #Ps ≤ F.ncard := by
    rw [← Set.ncard_coe_finset Ps]
    exact Set.ncard_le_ncard_of_injOn g hmaps hinj hFfin
  omega

/-- No directed path `P` from `u` to `v` of length `3 ≤ P.length` contains the direct arc `(u, v)`.
-/
theorem notMem_pathArcSet_of_three_le_length {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) (hlen : 3 ≤ P.length) :
    (u, v) ∉ pathArcSet P := by
  rw [Digraph.isDirectedPathFromTo_iff] at hP
  obtain ⟨hpath, hhead, hlast⟩ := hP
  match P with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | x₀ :: x₁ :: x₂ :: rest =>
    have hx₀ : x₀ = u := by simpa using hhead
    subst hx₀
    have hnd := List.nodup_cons.mp hpath.nodup
    have hnd₁ := List.nodup_cons.mp hnd.2
    have hv_mem : v ∈ x₂ :: rest := by
      have hlast' : (x₂ :: rest).getLast (List.cons_ne_nil x₂ rest) = v := by
        simpa [List.getLast?_cons_cons, List.getLast?_eq_some_getLast] using hlast
      exact hlast' ▸ List.getLast_mem (List.cons_ne_nil x₂ rest)
    intro huv
    rcases Set.mem_insert_iff.mp huv with heq | htail
    · exact hnd₁.1 ((Prod.mk.inj heq).2 ▸ hv_mem)
    · exact hnd.1 (mem_of_mem_pathArcSet htail).1

/-- Sharp companion to `\label{lem:sure}`: if `k ≤ (#Ps : ℤ)` and no path in `Ps` contains `(u, v)`
itself, then `(u, v)` is a sure arc (`F` containing `(u, v)` would also contain at least `#Ps`
distinct arcs outside `{(u, v)}`). -/
theorem isSureArc_of_arcDisjoint_sPaths_avoiding_self {T : Digraph V} (hT : T.IsOriented)
    {S : Set V} {k : ℤ} {u v : V} (huv : (u, v) ∈ T.arcSet) {Ps : Finset (List V)}
    (hPs : ∀ P ∈ Ps, IsSPathFromTo T S P u v)
    (hdisj : (Ps : Set (List V)).PairwiseDisjoint pathArcSet)
    (havoid : ∀ P ∈ Ps, (u, v) ∉ pathArcSet P) (hcard : k ≤ (#Ps : ℤ)) :
    IsSureArc T S k (u, v) := by
  refine ⟨huv, fun F hFfin hFk hF huvF ↦ ?_⟩
  classical
  have hex : ∀ P ∈ (Ps : Set (List V)), (pathArcSet P ∩ F).Nonempty :=
    fun P hP ↦ nonempty_pathArcSet_inter_of_isSPathFromTo hT hF huvF (hPs P hP)
  let g : List V → V × V := fun P ↦
    if hP : P ∈ (Ps : Set (List V)) then Classical.choose (hex P hP) else (u, v)
  have hmaps : ∀ P ∈ (Ps : Set (List V)), g P ∈ F \ {(u, v)} := by
    intro P hP
    simp only [g, hP, ↓reduceDIte, Set.mem_sdiff, Set.mem_singleton_iff]
    obtain ⟨hmP, hmF⟩ := Classical.choose_spec (hex P hP)
    exact ⟨hmF, fun heq ↦ havoid P hP (heq ▸ hmP)⟩
  have hinj : Set.InjOn g (Ps : Set (List V)) := by
    intro P₁ h₁ P₂ h₂ heq
    by_contra hne
    simp only [g, h₁, h₂, ↓reduceDIte] at heq
    exact Set.disjoint_left.mp (hdisj h₁ h₂ hne)
      (Classical.choose_spec (hex P₁ h₁)).1 (heq ▸ (Classical.choose_spec (hex P₂ h₂)).1)
  have hle : #Ps ≤ (F \ {(u, v)}).ncard := by
    rw [← Set.ncard_coe_finset Ps]
    exact Set.ncard_le_ncard_of_injOn g hmaps hinj hFfin.sdiff
  have hadd : (F \ {(u, v)}).ncard + 1 = F.ncard := Set.ncard_sdiff_singleton_add_one huvF hFfin
  omega

/-- Two-step `$S$-path` sure-arc criterion: if `W` is a finite set of intermediate vertices forming
2-arc `$S$-paths` `[u, w, v]` with `k ≤ (W.ncard : ℤ)`, then `(u, v)` is a sure arc. -/
theorem isSureArc_of_two_step_witnesses {T : Digraph V} (hT : T.IsOriented) {S W : Set V} {k : ℤ}
    {u v : V} (huv : T.Adj u v) (hWfin : W.Finite) (hWcard : k ≤ (W.ncard : ℤ))
    (hW : ∀ w ∈ W, T.Adj u w ∧ T.Adj w v ∧ (u ∈ S ∨ v ∈ S ∨ w ∈ S)) :
    IsSureArc T S k (u, v) := by
  classical
  have huv_ne : u ≠ v := hT.isLoopless.ne_of_adj huv
  let f : V → List V := fun w ↦ [u, w, v]
  let Ps : Finset (List V) := hWfin.toFinset.image f
  have hfinj : Function.Injective f := fun w₁ w₂ h ↦ by simpa [f] using h
  have hPs_path : ∀ P ∈ Ps, IsSPathFromTo T S P u v := by
    intro P hP
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨huw, hwv, hs⟩ := hW w (hWfin.mem_toFinset.mp hw)
    have hwu : w ≠ u := (hT.isLoopless.ne_of_adj huw).symm
    have hwv_ne : w ≠ v := hT.isLoopless.ne_of_adj hwv
    refine ⟨⟨⟨by simp [f], ?_, ?_⟩, rfl, rfl⟩, ?_⟩
    · simp [f, huv_ne, hwu.symm, hwv_ne]
    · simp [f, huw, hwv]
    · rcases hs with huS | hvS | hwS
      exacts [⟨u, huS, by simp [f]⟩, ⟨v, hvS, by simp [f]⟩, ⟨w, hwS, by simp [f]⟩]
  have hPs_disj : (Ps : Set (List V)).PairwiseDisjoint pathArcSet := by
    intro P₁ h₁ P₂ h₂ hne
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp h₂
    obtain ⟨huw₁, _, -⟩ := hW w₁ (hWfin.mem_toFinset.mp hw₁)
    obtain ⟨huw₂, -, -⟩ := hW w₂ (hWfin.mem_toFinset.mp hw₂)
    refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
    simp only [f, pathArcSet_cons_cons, pathArcSet_singleton, Set.mem_insert_iff,
      Set.mem_empty_iff_false, or_false] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with heq | heq
    · exact congrArg f (Prod.mk.inj heq).2
    · exact (hT.isLoopless.ne_of_adj huw₂ (Prod.mk.inj heq).1).elim
    · exact (hT.isLoopless.ne_of_adj huw₁ (Prod.mk.inj heq).1.symm).elim
    · exact congrArg f (Prod.mk.inj heq).1
  have havoid : ∀ P ∈ Ps, (u, v) ∉ pathArcSet P := by
    intro P hP
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hP
    exact notMem_pathArcSet_of_three_le_length (hPs_path (f w) hP).1 (by simp [f])
  have hcard_eq : #Ps = W.ncard := by
    rw [Finset.card_image_of_injective _ hfinj, Set.ncard_eq_toFinset_card W hWfin]
  exact isSureArc_of_arcDisjoint_sPaths_avoiding_self hT huv hPs_path hPs_disj havoid
    (hcard_eq ▸ hWcard)

/-- Arcs of `T` with one endpoint in `X` and the other endpoint in `Y` (`main.tex:437`). -/
def arcsBetween (T : Digraph V) (X Y : Set V) : Set (V × V) :=
  {e ∈ T.arcSet | (e.1 ∈ X ∧ e.2 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2 ∈ X)}

lemma arcsBetween_def (T : Digraph V) (X Y : Set V) :
    arcsBetween T X Y = {e ∈ T.arcSet | (e.1 ∈ X ∧ e.2 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2 ∈ X)} := rfl

@[simp, grind =] theorem mem_arcsBetween_iff {T : Digraph V} {X Y : Set V} {e : V × V} :
    e ∈ arcsBetween T X Y ↔ T.Adj e.1 e.2 ∧ ((e.1 ∈ X ∧ e.2 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2 ∈ X)) := .rfl

/-- Reducedness with respect to the Many `$S$-triangles` Rule (`\label{redrule:many_triangle}`,
`main.tex:639-642`): every arc `(u, v)` of `T` participates in at most `k` `$S$-triangles`. -/
def NoManySTrianglesOnArcs (T : Digraph V) (S : Set V) (k : ℤ) : Prop :=
  ∀ ⦃u v : V⦄, T.Adj u v →
    ({w : V | w ≠ u ∧ w ≠ v ∧ T.Adj v w ∧ T.Adj w u ∧ (u ∈ S ∨ v ∈ S ∨ w ∈ S)}.ncard : ℤ) ≤ k

lemma noManySTrianglesOnArcs_def (T : Digraph V) (S : Set V) (k : ℤ) :
    NoManySTrianglesOnArcs T S k = ∀ ⦃u v : V⦄, T.Adj u v →
      ({w : V | w ≠ u ∧ w ≠ v ∧ T.Adj v w ∧ T.Adj w u ∧ (u ∈ S ∨ v ∈ S ∨ w ∈ S)}.ncard : ℤ) ≤ k :=
  rfl

/-- If `W` has size at least `k + 1` and every `w ∈ W` forms an `$S$-triangle` with `(u, v)`, then
`NoManySTrianglesOnArcs T S k` forbids the arc `T.Adj u v`. -/
theorem not_adj_of_noManySTrianglesOnArcs [Finite V] {T : Digraph V} {S W : Set V} {k : ℤ}
    (hno : NoManySTrianglesOnArcs T S k) {u v : V} (hWcard : k + 1 ≤ (W.ncard : ℤ))
    (hW : ∀ w ∈ W, w ≠ u ∧ w ≠ v ∧ T.Adj v w ∧ T.Adj w u ∧ (u ∈ S ∨ v ∈ S ∨ w ∈ S)) :
    ¬ T.Adj u v := by
  intro huv
  have hsub : W ⊆ {w : V | w ≠ u ∧ w ≠ v ∧ T.Adj v w ∧ T.Adj w u ∧ (u ∈ S ∨ v ∈ S ∨ w ∈ S)} := hW
  have hle : W.ncard ≤
      {w : V | w ≠ u ∧ w ≠ v ∧ T.Adj v w ∧ T.Adj w u ∧ (u ∈ S ∨ v ∈ S ∨ w ∈ S)}.ncard :=
    Set.ncard_le_ncard hsub
  have hk := hno huv
  omega

/-- Part (i) of `\label{obs:sure_arc2}` (`main.tex:1087`): every arc between `S₁` and `S \ S₁` goes
from `S₁` to `S \ S₁` and is a sure arc when `k + 1 ≤ ((eqvCls T S S₁).ncard : ℤ)`. -/
theorem obs_sure_arc_terminals [Finite V] {T : Digraph V} (hT : T.IsTournament) {S S₁ : Set V}
    {k : ℤ} (hno : NoManySTrianglesOnArcs T S k) (hS₁ : S₁ ⊆ S)
    (hZ : k + 1 ≤ ((eqvCls T S S₁).ncard : ℤ)) {e : V × V}
    (he : e ∈ arcsBetween T S₁ (S \ S₁)) :
    (e.1 ∈ S₁ ∧ e.2 ∈ S \ S₁) ∧ IsSureArc T S k e := by
  rcases he with ⟨hadj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · refine ⟨⟨h1, h2⟩, isSureArc_of_two_step_witnesses hT.isOriented hadj
      (Set.toFinite (eqvCls T S S₁)) (by omega) fun z hz ↦ ?_⟩
    exact ⟨adj_of_mem_eqvCls_of_mem hz h1, adj_of_mem_eqvCls_of_mem_sdiff hT hz h2,
      .inl (hS₁ h1)⟩
  · exfalso
    refine not_adj_of_noManySTrianglesOnArcs hno hZ (fun z hz ↦ ?_) hadj
    exact ⟨fun h ↦ hz.1 (h ▸ h1.1), fun h ↦ hz.1 (h ▸ hS₁ h2),
      adj_of_mem_eqvCls_of_mem hz h2, adj_of_mem_eqvCls_of_mem_sdiff hT hz h1, .inl h1.1⟩

/-- Part (ii) of `\label{obs:sure_arc2}` (`main.tex:1088`): every arc between `S₁` and
`coreZ T (eqvCls T S S₁) k` goes from `S₁` to `coreZ` and is a sure arc. -/
theorem obs_sure_arc_left_coreZ [Finite V] {T : Digraph V} (hT : T.IsTournament) {S S₁ : Set V}
    {k : ℤ} (hS₁ : S₁ ⊆ S) {e : V × V}
    (he : e ∈ arcsBetween T S₁ (coreZ T (eqvCls T S S₁) k)) :
    (e.1 ∈ S₁ ∧ e.2 ∈ coreZ T (eqvCls T S S₁) k) ∧ IsSureArc T S k e := by
  rcases he with ⟨hadj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · refine ⟨⟨h1, h2⟩, isSureArc_of_two_step_witnesses hT.isOriented hadj
      (Set.toFinite (eqvCls T S S₁ ∩ T.inNeighborSet e.2)) ?_ fun w hw ↦ ?_⟩
    · have hc := h2.2.1; rw [inDegIn_def] at hc; omega
    · exact ⟨adj_of_mem_eqvCls_of_mem hw.1 h1, hw.2, .inl (hS₁ h1)⟩
  · exact (hT.isOriented.not_adj_symm hadj (adj_of_mem_eqvCls_of_mem h1.1 h2)).elim

/-- Part (iii) of `\label{obs:sure_arc2}` (`main.tex:1090`): every arc between
`coreZ T (eqvCls T S S₁) k` and `S \ S₁` goes from `coreZ` to `S \ S₁` and is a sure arc. -/
theorem obs_sure_arc_coreZ_right [Finite V] {T : Digraph V} (hT : T.IsTournament) {S S₁ : Set V}
    {k : ℤ} {e : V × V} (he : e ∈ arcsBetween T (coreZ T (eqvCls T S S₁) k) (S \ S₁)) :
    (e.1 ∈ coreZ T (eqvCls T S S₁) k ∧ e.2 ∈ S \ S₁) ∧ IsSureArc T S k e := by
  rcases he with ⟨hadj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · refine ⟨⟨h1, h2⟩, isSureArc_of_two_step_witnesses hT.isOriented hadj
      (Set.toFinite (eqvCls T S S₁ ∩ T.outNeighborSet e.1)) ?_ fun w hw ↦ ?_⟩
    · have hc := h1.2.2; rw [outDegIn_def] at hc; omega
    · exact ⟨hw.2, adj_of_mem_eqvCls_of_mem_sdiff hT hw.1 h2, .inr (.inl h2.1)⟩
  · exact (hT.isOriented.not_adj_symm hadj (adj_of_mem_eqvCls_of_mem_sdiff hT h2.1 h1)).elim

/-- **Sure Arcs Around `coreZ`** (`\label{obs:sure_arc2}`, `main.tex:1084-1102`): combined
statement of parts (i), (ii), and (iii) when `6 * k + 6 ≤ ((eqvCls T S S₁).ncard : ℤ)`. -/
theorem obs_sure_arc2 [Finite V] {T : Digraph V} (hT : T.IsTournament) {S S₁ : Set V} {k : ℤ}
    (hk : 0 ≤ k) (hno : NoManySTrianglesOnArcs T S k) (hS₁ : S₁ ⊆ S)
    (hZ : 6 * k + 6 ≤ ((eqvCls T S S₁).ncard : ℤ)) :
    let Z := eqvCls T S S₁
    let S₂ := S \ S₁
    (∀ e ∈ arcsBetween T S₁ S₂, (e.1 ∈ S₁ ∧ e.2 ∈ S₂) ∧ IsSureArc T S k e) ∧
    (∀ e ∈ arcsBetween T S₁ (coreZ T Z k),
      (e.1 ∈ S₁ ∧ e.2 ∈ coreZ T Z k) ∧ IsSureArc T S k e) ∧
    (∀ e ∈ arcsBetween T (coreZ T Z k) S₂,
      (e.1 ∈ coreZ T Z k ∧ e.2 ∈ S₂) ∧ IsSureArc T S k e) :=
  ⟨fun _ he ↦ obs_sure_arc_terminals hT hno hS₁ (by omega) he,
   fun _ he ↦ obs_sure_arc_left_coreZ hT hS₁ he,
   fun _ he ↦ obs_sure_arc_coreZ_right hT he⟩

end SureArcs

/-! ### 2. Categorization of `R`, Lemma 32 (`claim:Rempty`), and Reduction Rule 7 -/

section RPartitionAndWrongArcs
variable {V : Type*}

/-- Remaining non-terminal vertices `R = V \ (S ∪ Z)` outside `S ∪ Z` (`main.tex:1042, 1197`). -/
def remVertices (S Z : Set V) : Set V :=
  (S ∪ Z)ᶜ

lemma remVertices_def (S Z : Set V) : remVertices S Z = (S ∪ Z)ᶜ := rfl

@[simp, grind =] theorem mem_remVertices_iff {S Z : Set V} {v : V} :
    v ∈ remVertices S Z ↔ v ∉ S ∧ v ∉ Z := by
  simp [remVertices_def]

/-- Category `R_<` (`\label{cat1}`, `main.tex:1047, 1216`): vertices in `R` with in-degree `≤ k`
and out-degree `≥ k + 1` in `coreZ T Z k`. -/
def catRLt (T : Digraph V) (S Z : Set V) (k : ℤ) : Set V :=
  {v ∈ remVertices S Z |
    (inDegIn T (coreZ T Z k) v : ℤ) ≤ k ∧ k + 1 ≤ (outDegIn T (coreZ T Z k) v : ℤ)}

@[simp, grind =] theorem mem_catRLt_iff {T : Digraph V} {S Z : Set V} {k : ℤ} {v : V} :
    v ∈ catRLt T S Z k ↔ v ∈ remVertices S Z ∧
      (inDegIn T (coreZ T Z k) v : ℤ) ≤ k ∧ k + 1 ≤ (outDegIn T (coreZ T Z k) v : ℤ) := .rfl

/-- Category `R_>` (`\label{cat2}`, `main.tex:1049, 1223`): vertices in `R` with in-degree
`≥ k + 1` and out-degree `≤ k` in `coreZ T Z k`. -/
def catRGt (T : Digraph V) (S Z : Set V) (k : ℤ) : Set V :=
  {v ∈ remVertices S Z |
    k + 1 ≤ (inDegIn T (coreZ T Z k) v : ℤ) ∧ (outDegIn T (coreZ T Z k) v : ℤ) ≤ k}

@[simp, grind =] theorem mem_catRGt_iff {T : Digraph V} {S Z : Set V} {k : ℤ} {v : V} :
    v ∈ catRGt T S Z k ↔ v ∈ remVertices S Z ∧
      k + 1 ≤ (inDegIn T (coreZ T Z k) v : ℤ) ∧ (outDegIn T (coreZ T Z k) v : ℤ) ≤ k := .rfl

/-- Category `R_+` (`\label{cat3}`, `main.tex:1051`): vertices in `R` with both in-degree and
out-degree `≥ k + 1` in `coreZ T Z k`. -/
def catRPlus (T : Digraph V) (S Z : Set V) (k : ℤ) : Set V :=
  {v ∈ remVertices S Z |
    k + 1 ≤ (inDegIn T (coreZ T Z k) v : ℤ) ∧ k + 1 ≤ (outDegIn T (coreZ T Z k) v : ℤ)}

@[simp, grind =] theorem mem_catRPlus_iff {T : Digraph V} {S Z : Set V} {k : ℤ} {v : V} :
    v ∈ catRPlus T S Z k ↔ v ∈ remVertices S Z ∧
      k + 1 ≤ (inDegIn T (coreZ T Z k) v : ℤ) ∧ k + 1 ≤ (outDegIn T (coreZ T Z k) v : ℤ) := .rfl

/-- Category `R_-` (`\label{cat4}`, `main.tex:1053`): vertices in `R` with both in-degree and
out-degree `≤ k` in `coreZ T Z k`. -/
def catRMinus (T : Digraph V) (S Z : Set V) (k : ℤ) : Set V :=
  {v ∈ remVertices S Z |
    (inDegIn T (coreZ T Z k) v : ℤ) ≤ k ∧ (outDegIn T (coreZ T Z k) v : ℤ) ≤ k}

@[simp, grind =] theorem mem_catRMinus_iff {T : Digraph V} {S Z : Set V} {k : ℤ} {v : V} :
    v ∈ catRMinus T S Z k ↔ v ∈ remVertices S Z ∧
      (inDegIn T (coreZ T Z k) v : ℤ) ≤ k ∧ (outDegIn T (coreZ T Z k) v : ℤ) ≤ k := .rfl

theorem disjoint_catRLt_catRGt (T : Digraph V) (S Z : Set V) (k : ℤ) :
    Disjoint (catRLt T S Z k) (catRGt T S Z k) :=
  Set.disjoint_left.mpr fun _ ⟨_, h1, _⟩ ⟨_, h2, _⟩ ↦ by omega

/-- Subdivision `\widehat{R}_<` (`main.tex:1154, 1219`): vertices in `R_<` with zero in-neighbors in
`coreZ T Z k`. -/
def hatRLt (T : Digraph V) (S Z : Set V) (k : ℤ) : Set V :=
  {v ∈ catRLt T S Z k | inDegIn T (coreZ T Z k) v = 0}

@[simp, grind =] theorem mem_hatRLt_iff {T : Digraph V} {S Z : Set V} {k : ℤ} {v : V} :
    v ∈ hatRLt T S Z k ↔ v ∈ catRLt T S Z k ∧ inDegIn T (coreZ T Z k) v = 0 := .rfl

/-- Subdivision `\widetilde{R}_< = R_< \ \widehat{R}_<` (`main.tex:1154, 1220`): vertices in `R_<`
with at least one in-neighbor in `coreZ T Z k`. -/
def tildeRLt (T : Digraph V) (S Z : Set V) (k : ℤ) : Set V :=
  catRLt T S Z k \ hatRLt T S Z k

lemma tildeRLt_def (T : Digraph V) (S Z : Set V) (k : ℤ) :
    tildeRLt T S Z k = catRLt T S Z k \ hatRLt T S Z k := rfl

@[simp, grind =] theorem mem_tildeRLt_iff {T : Digraph V} {S Z : Set V} {k : ℤ} {v : V} :
    v ∈ tildeRLt T S Z k ↔ v ∈ catRLt T S Z k ∧ 1 ≤ inDegIn T (coreZ T Z k) v := by
  simp only [tildeRLt, Set.mem_sdiff, mem_hatRLt_iff, not_and]
  exact ⟨fun ⟨hv, hn⟩ ↦ ⟨hv, by have := hn hv; omega⟩,
    fun ⟨hv, h1⟩ ↦ ⟨hv, fun _ h0 ↦ by omega⟩⟩

/-- Subdivision `\widehat{R}_>` (`main.tex:1227`): vertices in `R_>` with zero out-neighbors in
`coreZ T Z k`. -/
def hatRGt (T : Digraph V) (S Z : Set V) (k : ℤ) : Set V :=
  {v ∈ catRGt T S Z k | outDegIn T (coreZ T Z k) v = 0}

@[simp, grind =] theorem mem_hatRGt_iff {T : Digraph V} {S Z : Set V} {k : ℤ} {v : V} :
    v ∈ hatRGt T S Z k ↔ v ∈ catRGt T S Z k ∧ outDegIn T (coreZ T Z k) v = 0 := .rfl

/-- Subdivision `\widetilde{R}_> = R_> \ \widehat{R}_>` (`main.tex:1228`): vertices in `R_>` with at
least one out-neighbor in `coreZ T Z k`. -/
def tildeRGt (T : Digraph V) (S Z : Set V) (k : ℤ) : Set V :=
  catRGt T S Z k \ hatRGt T S Z k

lemma tildeRGt_def (T : Digraph V) (S Z : Set V) (k : ℤ) :
    tildeRGt T S Z k = catRGt T S Z k \ hatRGt T S Z k := rfl

@[simp, grind =] theorem mem_tildeRGt_iff {T : Digraph V} {S Z : Set V} {k : ℤ} {v : V} :
    v ∈ tildeRGt T S Z k ↔ v ∈ catRGt T S Z k ∧ 1 ≤ outDegIn T (coreZ T Z k) v := by
  simp only [tildeRGt, Set.mem_sdiff, mem_hatRGt_iff, not_and]
  exact ⟨fun ⟨hv, hn⟩ ↦ ⟨hv, by have := hn hv; omega⟩,
    fun ⟨hv, h1⟩ ↦ ⟨hv, fun _ h0 ↦ by omega⟩⟩

/-- Swap-invariant general form of `\label{claim:Rempty}`: if every `r ∈ R` has in-degree or
out-degree `≤ k` in `Z` and `2 * k + 1 ≤ ((coreZ T Z k).ncard : ℤ)`, then `R_+ = ∅`, `R_- = ∅`,
and `R = R_< ∪ R_>`. -/
theorem catRPlus_eq_empty_of_inOut_Z_bound [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S Z : Set V} {k : ℤ}
    (hZdeg : ∀ r ∈ remVertices S Z, (inDegIn T Z r : ℤ) ≤ k ∨ (outDegIn T Z r : ℤ) ≤ k)
    (hcore : 2 * k + 1 ≤ ((coreZ T Z k).ncard : ℤ)) :
    catRPlus T S Z k = ∅ ∧ catRMinus T S Z k = ∅ ∧
      remVertices S Z = catRLt T S Z k ∪ catRGt T S Z k := by
  have hplus : catRPlus T S Z k = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun r ⟨hr, h1, h2⟩ ↦ ?_
    have hm_in : inDegIn T (coreZ T Z k) r ≤ inDegIn T Z r := inDegIn_mono (coreZ_subset T Z k) r
    have hm_out : outDegIn T (coreZ T Z k) r ≤ outDegIn T Z r :=
      outDegIn_mono (coreZ_subset T Z k) r
    rcases hZdeg r hr with hin | hout <;> omega
  have hminus : catRMinus T S Z k = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun r ⟨hr, h1, h2⟩ ↦ ?_
    have hr_not_core : r ∉ coreZ T Z k := fun hc ↦ (mem_remVertices_iff.mp hr).2 hc.1
    have hsum := inDegIn_add_outDegIn_of_notMem hT hr_not_core
    omega
  refine ⟨hplus, hminus, ?_⟩
  ext r
  simp only [Set.mem_union, mem_catRLt_iff, mem_catRGt_iff]
  refine ⟨fun hr ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  by_cases hin : (inDegIn T (coreZ T Z k) r : ℤ) ≤ k
  · by_cases hout : (outDegIn T (coreZ T Z k) r : ℤ) ≤ k
    · exact (Set.eq_empty_iff_forall_notMem.mp hminus r ⟨hr, hin, hout⟩).elim
    · exact .inl ⟨hr, hin, by omega⟩
  · by_cases hout : (outDegIn T (coreZ T Z k) r : ℤ) ≤ k
    · exact .inr ⟨hr, by omega, hout⟩
    · exact (Set.eq_empty_iff_forall_notMem.mp hplus r ⟨hr, by omega, by omega⟩).elim

/-- Swap- and deletion-invariant terminal consistency condition for an equivalence class
`Z = eqvCls T S S₁`, proved directly from `NoManySTrianglesOnArcs T S k` and `k + 1 ≤ Z.ncard`:
1. every arc between `S₁` and `S \ S₁` is directed from `S₁` to `S \ S₁`;
2. any `r ∈ remVertices S Z` beating some `s₁ ∈ S₁` has `inDegIn T Z r ≤ k`;
3. any `r ∈ remVertices S Z` beaten by some `s₂ ∈ S \ S₁` has `outDegIn T Z r ≤ k`. -/
def IsTerminalConsistent (T : Digraph V) (S S₁ : Set V) (k : ℤ) : Prop :=
  (∀ s₁ ∈ S₁, ∀ s₂ ∈ S \ S₁, ¬ T.Adj s₂ s₁) ∧
  (∀ r ∈ remVertices S (eqvCls T S S₁), ∀ s₁ ∈ S₁, T.Adj r s₁ →
    (inDegIn T (eqvCls T S S₁) r : ℤ) ≤ k) ∧
  (∀ r ∈ remVertices S (eqvCls T S S₁), ∀ s₂ ∈ S \ S₁, T.Adj s₂ r →
    (outDegIn T (eqvCls T S S₁) r : ℤ) ≤ k)

lemma isTerminalConsistent_def (T : Digraph V) (S S₁ : Set V) (k : ℤ) :
    IsTerminalConsistent T S S₁ k =
      ((∀ s₁ ∈ S₁, ∀ s₂ ∈ S \ S₁, ¬ T.Adj s₂ s₁) ∧
      (∀ r ∈ remVertices S (eqvCls T S S₁), ∀ s₁ ∈ S₁, T.Adj r s₁ →
        (inDegIn T (eqvCls T S S₁) r : ℤ) ≤ k) ∧
      (∀ r ∈ remVertices S (eqvCls T S S₁), ∀ s₂ ∈ S \ S₁, T.Adj s₂ r →
        (outDegIn T (eqvCls T S S₁) r : ℤ) ≤ k)) := rfl

/-- `NoManySTrianglesOnArcs T S k` implies `IsTerminalConsistent T S S₁ k` whenever
`k + 1 ≤ ((eqvCls T S S₁).ncard : ℤ)`. -/
theorem isTerminalConsistent_of_noManySTrianglesOnArcs [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S S₁ : Set V} {k : ℤ} (hno : NoManySTrianglesOnArcs T S k)
    (hS₁ : S₁ ⊆ S) (hZ : k + 1 ≤ ((eqvCls T S S₁).ncard : ℤ)) :
    IsTerminalConsistent T S S₁ k := by
  refine ⟨fun s₁ hs₁ s₂ hs₂ hadj ↦ ?_, fun r _ s₁ hs₁ hrs₁ ↦ ?_, fun r _ s₂ hs₂ hs₂r ↦ ?_⟩
  · refine not_adj_of_noManySTrianglesOnArcs hno hZ (fun z hz ↦ ?_) hadj
    exact ⟨fun h ↦ hz.1 (h ▸ hs₂.1), fun h ↦ hz.1 (h ▸ hS₁ hs₁),
      adj_of_mem_eqvCls_of_mem hz hs₁, adj_of_mem_eqvCls_of_mem_sdiff hT hz hs₂, .inl hs₂.1⟩
  · by_contra hgt
    have hcard : k + 1 ≤ ((eqvCls T S S₁ ∩ T.inNeighborSet r).ncard : ℤ) := by
      rw [← inDegIn_def]; omega
    refine not_adj_of_noManySTrianglesOnArcs hno hcard (fun z hz ↦ ?_) hrs₁
    exact ⟨hT.isLoopless.ne_of_adj hz.2, fun h ↦ hz.1.1 (h ▸ hS₁ hs₁),
      adj_of_mem_eqvCls_of_mem hz.1 hs₁, hz.2, .inr (.inl (hS₁ hs₁))⟩
  · by_contra hgt
    have hcard : k + 1 ≤ ((eqvCls T S S₁ ∩ T.outNeighborSet r).ncard : ℤ) := by
      rw [← outDegIn_def]; omega
    refine not_adj_of_noManySTrianglesOnArcs hno hcard (fun z hz ↦ ?_) hs₂r
    exact ⟨fun h ↦ hz.1.1 (h ▸ hs₂.1), (hT.isLoopless.ne_of_adj hz.2).symm,
      hz.2, adj_of_mem_eqvCls_of_mem_sdiff hT hz.1 hs₂, .inl hs₂.1⟩

/-- Under `IsTerminalConsistent T S S₁ k`, every `r ∈ remVertices S (eqvCls T S S₁)` has in-degree
or out-degree at most `k` in `eqvCls T S S₁`. -/
theorem IsTerminalConsistent.inDegIn_le_or_outDegIn_le {T : Digraph V} (hT : T.IsTournament)
    {S S₁ : Set V} {k : ℤ} (hcons : IsTerminalConsistent T S S₁ k) (hS₁ : S₁ ⊆ S) {r : V}
    (hr : r ∈ remVertices S (eqvCls T S S₁)) :
    (inDegIn T (eqvCls T S S₁) r : ℤ) ≤ k ∨ (outDegIn T (eqvCls T S S₁) r : ℤ) ≤ k := by
  obtain ⟨hrS, hrZ⟩ := mem_remVertices_iff.mp hr
  rcases exists_wrong_terminal_arc_of_notMem_eqvCls hT hS₁ hrS hrZ with
    ⟨s₁, hs₁, hrs₁⟩ | ⟨s₂, hs₂, hs₂r⟩
  · exact .inl (hcons.2.1 r hr s₁ hs₁ hrs₁)
  · exact .inr (hcons.2.2 r hr s₂ hs₂ hs₂r)

/-- Under `NoManySTrianglesOnArcs T S k`, every `r ∈ remVertices S (eqvCls T S S₁)` has in-degree or
out-degree at most `k` in `eqvCls T S S₁` (`main.tex:1148`). -/
theorem inDegIn_le_or_outDegIn_le_of_mem_remVertices [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S S₁ : Set V} {k : ℤ} (hno : NoManySTrianglesOnArcs T S k)
    (hS₁ : S₁ ⊆ S) {r : V} (hr : r ∈ remVertices S (eqvCls T S S₁)) :
    (inDegIn T (eqvCls T S S₁) r : ℤ) ≤ k ∨ (outDegIn T (eqvCls T S S₁) r : ℤ) ≤ k := by
  obtain ⟨hrS, hrZ⟩ := mem_remVertices_iff.mp hr
  rcases exists_wrong_terminal_arc_of_notMem_eqvCls hT hS₁ hrS hrZ with
    ⟨s₁, hs₁, hrs₁⟩ | ⟨s₂, hs₂, hs₂r⟩
  · left
    by_contra hgt
    have hcard : k + 1 ≤ ((eqvCls T S S₁ ∩ T.inNeighborSet r).ncard : ℤ) := by
      rw [← inDegIn_def]; omega
    refine not_adj_of_noManySTrianglesOnArcs hno hcard (fun z hz ↦ ?_) hrs₁
    exact ⟨hT.isLoopless.ne_of_adj hz.2, fun h ↦ hz.1.1 (h ▸ hS₁ hs₁),
      adj_of_mem_eqvCls_of_mem hz.1 hs₁, hz.2, .inr (.inl (hS₁ hs₁))⟩
  · right
    by_contra hgt
    have hcard : k + 1 ≤ ((eqvCls T S S₁ ∩ T.outNeighborSet r).ncard : ℤ) := by
      rw [← outDegIn_def]; omega
    refine not_adj_of_noManySTrianglesOnArcs hno hcard (fun z hz ↦ ?_) hs₂r
    exact ⟨fun h ↦ hz.1.1 (h ▸ hs₂.1), (hT.isLoopless.ne_of_adj hz.2).symm,
      hz.2, adj_of_mem_eqvCls_of_mem_sdiff hT hz.1 hs₂, .inl hs₂.1⟩

/-- **Emptiness of `R_+`** (`\label{claim:Rempty}`, `main.tex:1141-1152`): `catRPlus = ∅`. -/
theorem catRPlus_eq_empty [Finite V] {T : Digraph V} (hT : T.IsTournament) {S S₁ : Set V} {k : ℤ}
    (hk : 0 ≤ k) (hno : NoManySTrianglesOnArcs T S k) (hS₁ : S₁ ⊆ S)
    (hZ : 6 * k + 6 ≤ ((eqvCls T S S₁).ncard : ℤ)) :
    catRPlus T S (eqvCls T S S₁) k = ∅ := by
  have hcore := ncard_coreZ_ge_of_ncard_ge hT (eqvCls T S S₁) hk
  exact (catRPlus_eq_empty_of_inOut_Z_bound hT
    (fun _ hr ↦ inDegIn_le_or_outDegIn_le_of_mem_remVertices hT hno hS₁ hr) (by omega)).1

/-- **Emptiness of `R_-`** (`\label{claim:Rempty}`, `main.tex:1141-1152`): `catRMinus = ∅`. -/
theorem catRMinus_eq_empty [Finite V] {T : Digraph V} (hT : T.IsTournament) {S S₁ : Set V} {k : ℤ}
    (hk : 0 ≤ k) (hno : NoManySTrianglesOnArcs T S k) (hS₁ : S₁ ⊆ S)
    (hZ : 6 * k + 6 ≤ ((eqvCls T S S₁).ncard : ℤ)) :
    catRMinus T S (eqvCls T S S₁) k = ∅ := by
  have hcore := ncard_coreZ_ge_of_ncard_ge hT (eqvCls T S S₁) hk
  exact (catRPlus_eq_empty_of_inOut_Z_bound hT
    (fun _ hr ↦ inDegIn_le_or_outDegIn_le_of_mem_remVertices hT hno hS₁ hr) (by omega)).2.1

/-- **Partition of `R`** (`\label{claim:Rempty}`, `main.tex:1057, 1141-1152`):
`remVertices S Z = catRLt T S Z k ∪ catRGt T S Z k`. -/
theorem remVertices_eq_catRLt_union_catRGt [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S S₁ : Set V} {k : ℤ} (hk : 0 ≤ k) (hno : NoManySTrianglesOnArcs T S k) (hS₁ : S₁ ⊆ S)
    (hZ : 6 * k + 6 ≤ ((eqvCls T S S₁).ncard : ℤ)) :
    remVertices S (eqvCls T S S₁) =
      catRLt T S (eqvCls T S S₁) k ∪ catRGt T S (eqvCls T S S₁) k := by
  have hcore := ncard_coreZ_ge_of_ncard_ge hT (eqvCls T S S₁) hk
  exact (catRPlus_eq_empty_of_inOut_Z_bound hT
    (fun _ hr ↦ inDegIn_le_or_outDegIn_le_of_mem_remVertices hT hno hS₁ hr) (by omega)).2.2

/-- **Soundness of Wrong-Arcs Rule** (`\label{redrule:wrong_arcs}`,
`main.tex:1157-1185`): on any yes-instance `(T, S, k)` reduced with respect to
`\label{redrule:many_triangle}`, both `tildeRLt` and `tildeRGt` have size at most `k`. -/
theorem wrong_arcs_sound [Finite V] {T : Digraph V} (hT : T.IsTournament) {S S₁ : Set V} {k : ℤ}
    (hno : NoManySTrianglesOnArcs T S k) (hS₁ : S₁ ⊆ S) (hyes : IsSubsetFASTRevYes T S k) :
    ((tildeRLt T S (eqvCls T S S₁) k).ncard : ℤ) ≤ k ∧
      ((tildeRGt T S (eqvCls T S S₁) k).ncard : ℤ) ≤ k := by
  classical
  let Z := eqvCls T S S₁
  let Z' := coreZ T Z k
  rw [isSubsetFASTRevYes_iff] at hyes
  obtain ⟨F, hFfin, hFk, hF⟩ := hyes
  have hdel : IsSAcyclic (deleteArcs T F) S := (hF.to_isSFeedbackArcSet).2
  have hhit_tri : ∀ a b c : V, T.Adj a b → T.Adj b c → T.Adj c a → a ∈ S →
      (a, b) ∈ F ∨ (b, c) ∈ F ∨ (c, a) ∈ F := by
    intro a b c hab hbc hca haS
    by_contra hnone; push Not at hnone
    have hab_ne : a ≠ b := hT.isLoopless.ne_of_adj hab
    have hbc_ne : b ≠ c := hT.isLoopless.ne_of_adj hbc
    have hca_ne : a ≠ c := (hT.isLoopless.ne_of_adj hca).symm
    have hcyc : (deleteArcs T F).IsDirectedCycle [a, b, c] :=
      ⟨by simp, by simp [hab_ne, hca_ne, hbc_ne], by simp [hab, hbc, hnone.1, hnone.2.1],
        by simp [hca, hnone.2.2]⟩
    exact hdel ⟨[a, b, c], hcyc, a, haS, by simp⟩
  have hbound : ∀ W : Set V,
      (∀ v ∈ W, v ∈ remVertices S Z ∧ ∃ e ∈ F, ∃ z' ∈ Z', ∃ s ∈ S,
        e = (z', v) ∨ e = (v, z') ∨ e = (v, s) ∨ e = (s, v)) →
      (W.ncard : ℤ) ≤ k := by
    intro W hW
    let g : V → V × V := fun v ↦
      if hv : v ∈ W then Classical.choose (hW v hv).2 else (v, v)
    have hmaps : ∀ v ∈ W, g v ∈ F := by
      intro v hv; simp only [g, hv, ↓reduceDIte]; exact (Classical.choose_spec (hW v hv).2).1
    have hinj : Set.InjOn g W := by
      intro v₁ hv₁ v₂ hv₂ heq
      simp only [g, hv₁, hv₂, ↓reduceDIte] at heq
      obtain ⟨hr₁, -⟩ := hW v₁ hv₁
      obtain ⟨hr₂, -⟩ := hW v₂ hv₂
      obtain ⟨-, z₁, hz₁, s₁, hs₁, h₁⟩ := Classical.choose_spec (hW v₁ hv₁).2
      obtain ⟨-, z₂, hz₂, s₂, hs₂, h₂⟩ := Classical.choose_spec (hW v₂ hv₂).2
      rw [mem_remVertices_iff] at hr₁ hr₂
      have hv₁_ne_z₂ : v₁ ≠ z₂ := fun h ↦ hr₁.2 (h ▸ hz₂.1)
      have hv₁_ne_s₂ : v₁ ≠ s₂ := fun h ↦ hr₁.1 (h ▸ hs₂)
      rw [heq] at h₁
      rcases h₁ with h₁ | h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ | h₂
      all_goals
        rcases Prod.mk.inj (h₁.symm.trans h₂) with ⟨ha, hb⟩
        first | exact ha | exact hb | exact (hv₁_ne_z₂ ha).elim | exact (hv₁_ne_s₂ ha).elim |
          exact (hv₁_ne_z₂ hb).elim | exact (hv₁_ne_s₂ hb).elim
    have hle : W.ncard ≤ F.ncard := Set.ncard_le_ncard_of_injOn g hmaps hinj hFfin
    omega
  refine ⟨hbound (tildeRLt T S Z k) fun v hv ↦ ?_, hbound (tildeRGt T S Z k) fun v hv ↦ ?_⟩
  · obtain ⟨⟨hr, _, hout⟩, hin_pos⟩ := mem_tildeRLt_iff.mp hv
    obtain ⟨hrS, hrZ⟩ := mem_remVertices_iff.mp hr
    obtain ⟨z', hz'⟩ : (Z' ∩ T.inNeighborSet v).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp hin_pos
    rcases exists_wrong_terminal_arc_of_notMem_eqvCls hT hS₁ hrS hrZ with
      ⟨s₁, hs₁, hvs₁⟩ | ⟨s₂, hs₂, hs₂v⟩
    · have hs₁z' : T.Adj s₁ z' := adj_of_mem_eqvCls_of_mem hz'.1.1 hs₁
      have hsure : IsSureArc T S k (s₁, z') :=
        (obs_sure_arc_left_coreZ hT hS₁ ⟨hs₁z', .inl ⟨hs₁, hz'.1⟩⟩).2
      have hnotF : (s₁, z') ∉ F := hsure.2 F hFfin hFk hF
      rcases hhit_tri s₁ z' v hs₁z' hz'.2 hvs₁ (hS₁ hs₁) with hF1 | hF2 | hF3
      · exact (hnotF hF1).elim
      · exact ⟨hr, (z', v), hF2, z', hz'.1, s₁, hS₁ hs₁, .inl rfl⟩
      · exact ⟨hr, (v, s₁), hF3, z', hz'.1, s₁, hS₁ hs₁, .inr (.inr (.inl rfl))⟩
    · exfalso
      refine not_adj_of_noManySTrianglesOnArcs hno (W := Z' ∩ T.outNeighborSet v)
        (by rw [← outDegIn_def]; exact hout) (fun z hz ↦ ?_) hs₂v
      exact ⟨fun h ↦ hz.1.1.1 (h ▸ hs₂.1), (hT.isLoopless.ne_of_adj hz.2).symm,
        hz.2, adj_of_mem_eqvCls_of_mem_sdiff hT hz.1.1 hs₂, .inl hs₂.1⟩
  · obtain ⟨⟨hr, hin, _⟩, hout_pos⟩ := mem_tildeRGt_iff.mp hv
    obtain ⟨hrS, hrZ⟩ := mem_remVertices_iff.mp hr
    obtain ⟨z', hz'⟩ : (Z' ∩ T.outNeighborSet v).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp hout_pos
    rcases exists_wrong_terminal_arc_of_notMem_eqvCls hT hS₁ hrS hrZ with
      ⟨s₁, hs₁, hvs₁⟩ | ⟨s₂, hs₂, hs₂v⟩
    · exfalso
      refine not_adj_of_noManySTrianglesOnArcs hno (W := Z' ∩ T.inNeighborSet v)
        (by rw [← inDegIn_def]; exact hin) (fun z hz ↦ ?_) hvs₁
      exact ⟨hT.isLoopless.ne_of_adj hz.2, fun h ↦ hz.1.1.1 (h ▸ hS₁ hs₁),
        adj_of_mem_eqvCls_of_mem hz.1.1 hs₁, hz.2, .inr (.inl (hS₁ hs₁))⟩
    · have hz's₂ : T.Adj z' s₂ := adj_of_mem_eqvCls_of_mem_sdiff hT hz'.1.1 hs₂
      have hsure : IsSureArc T S k (z', s₂) :=
        (obs_sure_arc_coreZ_right hT ⟨hz's₂, .inl ⟨hz'.1, hs₂⟩⟩).2
      have hnotF : (z', s₂) ∉ F := hsure.2 F hFfin hFk hF
      rcases hhit_tri s₂ v z' hs₂v hz'.2 hz's₂ hs₂.1 with hF1 | hF2 | hF3
      · exact ⟨hr, (s₂, v), hF1, z', hz'.1, s₂, hs₂.1, .inr (.inr (.inr rfl))⟩
      · exact ⟨hr, (v, z'), hF2, z', hz'.1, s₂, hs₂.1, .inr (.inl rfl)⟩
      · exact (hnotF hF3).elim

/-- Inapplicability predicate for `\label{redrule:wrong_arcs}` (`main.tex:1157-1160`): `tildeRLt`
and `tildeRGt` are finite and neither exceeds size `k`. -/
def IsReducedWrongArcs (T : Digraph V) (S Z : Set V) (k : ℤ) : Prop :=
  (tildeRLt T S Z k).Finite ∧ (tildeRGt T S Z k).Finite ∧
    ¬ (k < ((tildeRLt T S Z k).ncard : ℤ) ∨ k < ((tildeRGt T S Z k).ncard : ℤ))

lemma isReducedWrongArcs_def (T : Digraph V) (S Z : Set V) (k : ℤ) :
    IsReducedWrongArcs T S Z k =
      ((tildeRLt T S Z k).Finite ∧ (tildeRGt T S Z k).Finite ∧
        ¬ (k < ((tildeRLt T S Z k).ncard : ℤ) ∨ k < ((tildeRGt T S Z k).ncard : ℤ))) := rfl

/-- **Cardinality Bound on `\widetilde{R}_<` and `\widetilde{R}_>`** (`\label{lem:Rbound}`,
`main.tex:1188-1190`): when `\label{redrule:wrong_arcs}` is inapplicable, both `tildeRLt` and
`tildeRGt` are finite and have size at most `k`. -/
theorem ncard_tildeRLt_and_tildeRGt_le_of_isReducedWrongArcs {T : Digraph V}
    {S Z : Set V} {k : ℤ} (hred : IsReducedWrongArcs T S Z k) :
    (tildeRLt T S Z k).Finite ∧ ((tildeRLt T S Z k).ncard : ℤ) ≤ k ∧
      (tildeRGt T S Z k).Finite ∧ ((tildeRGt T S Z k).ncard : ℤ) ≤ k := by
  obtain ⟨hfinLt, hfinGt, hle⟩ := hred
  rw [not_or, not_lt, not_lt] at hle
  exact ⟨hfinLt, hle.1, hfinGt, hle.2⟩

end RPartitionAndWrongArcs

/-! ### 3. Relevant Vertices `Z_Relevant` and Quadratic Bound -/

section RelevantVertices
variable {V : Type*}

/-- In-neighbors of `A` lying inside `B`: `\INN_B(A) = {b ∈ B | ∃ a ∈ A, T.Adj b a}`
(`main.tex:1236`). -/
def inNeighborsIn (T : Digraph V) (B A : Set V) : Set V :=
  {b ∈ B | ∃ a ∈ A, T.Adj b a}

lemma inNeighborsIn_def (T : Digraph V) (B A : Set V) :
    inNeighborsIn T B A = {b ∈ B | ∃ a ∈ A, T.Adj b a} := rfl

@[simp, grind =] theorem mem_inNeighborsIn_iff {T : Digraph V} {B A : Set V} {b : V} :
    b ∈ inNeighborsIn T B A ↔ b ∈ B ∧ ∃ a ∈ A, T.Adj b a := .rfl

/-- Out-neighbors of `A` lying inside `B`: `\OUTT_B(A) = {b ∈ B | ∃ a ∈ A, T.Adj a b}`
(`main.tex:1236`). -/
def outNeighborsIn (T : Digraph V) (B A : Set V) : Set V :=
  {b ∈ B | ∃ a ∈ A, T.Adj a b}

lemma outNeighborsIn_def (T : Digraph V) (B A : Set V) :
    outNeighborsIn T B A = {b ∈ B | ∃ a ∈ A, T.Adj a b} := rfl

@[simp, grind =] theorem mem_outNeighborsIn_iff {T : Digraph V} {B A : Set V} {b : V} :
    b ∈ outNeighborsIn T B A ↔ b ∈ B ∧ ∃ a ∈ A, T.Adj a b := .rfl

@[simp] theorem inNeighborsIn_reverse (T : Digraph V) (B A : Set V) :
    inNeighborsIn T.reverse B A = outNeighborsIn T B A := rfl

theorem inNeighborsIn_subset (T : Digraph V) (B A : Set V) : inNeighborsIn T B A ⊆ B :=
  fun _ h ↦ h.1

theorem outNeighborsIn_subset (T : Digraph V) (B A : Set V) : outNeighborsIn T B A ⊆ B :=
  fun _ h ↦ h.1

/-- Degree-sum cardinality bound on `inNeighborsIn`: if every `a ∈ A` has `inDegIn T B a ≤ d`, then
`(inNeighborsIn T B A).ncard ≤ A.ncard * d`. -/
theorem ncard_inNeighborsIn_le_mul [Finite V] {T : Digraph V} {B A : Set V} {d : ℕ}
    (hdeg : ∀ a ∈ A, inDegIn T B a ≤ d) :
    (inNeighborsIn T B A).ncard ≤ A.ncard * d := by
  classical
  have hcov : (Set.toFinite (inNeighborsIn T B A)).toFinset =
      (Set.toFinite A).toFinset.biUnion
        (fun a ↦ (Set.toFinite (B ∩ T.inNeighborSet a)).toFinset) := by
    ext b
    simp only [Set.Finite.mem_toFinset, mem_inNeighborsIn_iff, Finset.mem_biUnion,
      Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff]
    exact ⟨fun ⟨hb, a, ha, hba⟩ ↦ ⟨a, ha, hb, hba⟩, fun ⟨a, ha, hb, hba⟩ ↦ ⟨hb, a, ha, hba⟩⟩
  rw [Set.ncard_eq_toFinset_card (inNeighborsIn T B A), hcov]
  calc ((Set.toFinite A).toFinset.biUnion
          fun a ↦ (Set.toFinite (B ∩ T.inNeighborSet a)).toFinset).card
      ≤ ∑ a ∈ (Set.toFinite A).toFinset,
          ((Set.toFinite (B ∩ T.inNeighborSet a)).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ (Set.toFinite A).toFinset, d := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [← Set.ncard_eq_toFinset_card (B ∩ T.inNeighborSet a)]
        exact hdeg a ((Set.Finite.mem_toFinset _).mp ha)
    _ = A.ncard * d := by simp [Set.ncard_eq_toFinset_card A]

/-- Degree-sum cardinality bound on `outNeighborsIn`: if every `a ∈ A` has `outDegIn T B a ≤ d`,
then `(outNeighborsIn T B A).ncard ≤ A.ncard * d`. -/
theorem ncard_outNeighborsIn_le_mul [Finite V] {T : Digraph V} {B A : Set V} {d : ℕ}
    (hdeg : ∀ a ∈ A, outDegIn T B a ≤ d) :
    (outNeighborsIn T B A).ncard ≤ A.ncard * d :=
  ncard_inNeighborsIn_le_mul (T := T.reverse) hdeg

/-- Since `\widehat{R}_<` has no in-neighbors in `Z'`, `\INN_{Z'}(R_<) = \INN_{Z'}(\widetilde{R}_<)`
(`main.tex:1236`). -/
theorem inNeighborsIn_coreZ_catRLt_eq_tildeRLt [Finite V] (T : Digraph V) (S Z : Set V) (k : ℤ) :
    inNeighborsIn T (coreZ T Z k) (catRLt T S Z k) =
      inNeighborsIn T (coreZ T Z k) (tildeRLt T S Z k) := by
  ext b
  simp only [mem_inNeighborsIn_iff, mem_tildeRLt_iff]
  refine ⟨fun ⟨hb, a, ha, hba⟩ ↦ ⟨hb, a, ⟨ha, ?_⟩, hba⟩,
    fun ⟨hb, a, ⟨ha, _⟩, hba⟩ ↦ ⟨hb, a, ha, hba⟩⟩
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨b, hb, hba⟩

/-- Since `\widehat{R}_>` has no out-neighbors in `Z'`,
`\OUTT_{Z'}(R_>) = \OUTT_{Z'}(\widetilde{R}_>)` (`main.tex:1236`). -/
theorem outNeighborsIn_coreZ_catRGt_eq_tildeRGt [Finite V] (T : Digraph V) (S Z : Set V) (k : ℤ) :
    outNeighborsIn T (coreZ T Z k) (catRGt T S Z k) =
      outNeighborsIn T (coreZ T Z k) (tildeRGt T S Z k) := by
  ext b
  simp only [mem_outNeighborsIn_iff, mem_tildeRGt_iff]
  refine ⟨fun ⟨hb, a, ha, hab⟩ ↦ ⟨hb, a, ⟨ha, ?_⟩, hab⟩,
    fun ⟨hb, a, ⟨ha, _⟩, hab⟩ ↦ ⟨hb, a, ha, hab⟩⟩
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨b, hb, hab⟩

/-- Relevant vertices `Z_{\relevant} = \INN_{Z'}(R_<) ∪ \OUTT_{Z'}(R_>) ∪ \INN_{Z'}(\widetilde{Z}_-)
∪ \OUTT_{Z'}(\widetilde{Z}_+)` (`main.tex:1232, 1240`). -/
def relevantVertices (T : Digraph V) (S Z : Set V) (k : ℤ) : Set V :=
  inNeighborsIn T (coreZ T Z k) (catRLt T S Z k) ∪
    outNeighborsIn T (coreZ T Z k) (catRGt T S Z k) ∪
    inNeighborsIn T (coreZ T Z k) (tildeZMinus T Z k) ∪
    outNeighborsIn T (coreZ T Z k) (tildeZPlus T Z k)

lemma relevantVertices_def (T : Digraph V) (S Z : Set V) (k : ℤ) :
    relevantVertices T S Z k =
      inNeighborsIn T (coreZ T Z k) (catRLt T S Z k) ∪
        outNeighborsIn T (coreZ T Z k) (catRGt T S Z k) ∪
        inNeighborsIn T (coreZ T Z k) (tildeZMinus T Z k) ∪
        outNeighborsIn T (coreZ T Z k) (tildeZPlus T Z k) := rfl

/-- `relevantVertices T S Z k` is always a subset of `coreZ T Z k` (`main.tex:1264`). -/
theorem relevantVertices_subset_coreZ (T : Digraph V) (S Z : Set V) (k : ℤ) :
    relevantVertices T S Z k ⊆ coreZ T Z k := by
  rintro b (((hb | hb) | hb) | hb) <;> exact hb.1

/-- **Quadratic upper bound on `Z_Relevant`** (`main.tex:1236-1242`): in a finite tournament `T`
with `0 ≤ k`, `((tildeRLt T S Z k).ncard : ℤ) ≤ k`, and `((tildeRGt T S Z k).ncard : ℤ) ≤ k`,
`((relevantVertices T S Z k).ncard : ℤ) ≤ 6 * k ^ 2 + 2 * k`. -/
theorem ncard_relevantVertices_le_quadratic [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S Z : Set V} {k : ℤ} (hk : 0 ≤ k) (hLt : ((tildeRLt T S Z k).ncard : ℤ) ≤ k)
    (hGt : ((tildeRGt T S Z k).ncard : ℤ) ≤ k) :
    ((relevantVertices T S Z k).ncard : ℤ) ≤ 6 * k ^ 2 + 2 * k := by
  let Z' := coreZ T Z k
  let d := k.toNat
  have hd : (d : ℤ) = k := Int.toNat_of_nonneg hk
  have h1 : (inNeighborsIn T Z' (catRLt T S Z k)).ncard ≤ d * d := by
    rw [inNeighborsIn_coreZ_catRLt_eq_tildeRLt]
    have hdeg : ∀ a ∈ tildeRLt T S Z k, inDegIn T Z' a ≤ d := fun a ha ↦ by
      have hle := (mem_tildeRLt_iff.mp ha).1.2.1
      exact Int.ofNat_le.mp (hd ▸ hle)
    exact (ncard_inNeighborsIn_le_mul hdeg).trans
      (Nat.mul_le_mul_right d (Int.ofNat_le.mp (hd ▸ hLt)))
  have h2 : (outNeighborsIn T Z' (catRGt T S Z k)).ncard ≤ d * d := by
    rw [outNeighborsIn_coreZ_catRGt_eq_tildeRGt]
    have hdeg : ∀ a ∈ tildeRGt T S Z k, outDegIn T Z' a ≤ d := fun a ha ↦ by
      have hle := (mem_tildeRGt_iff.mp ha).1.2.2
      exact Int.ofNat_le.mp (hd ▸ hle)
    exact (ncard_outNeighborsIn_le_mul hdeg).trans
      (Nat.mul_le_mul_right d (Int.ofNat_le.mp (hd ▸ hGt)))
  have h3 : (inNeighborsIn T Z' (tildeZMinus T Z k)).ncard ≤ (2 * d + 1) * d := by
    have hdeg : ∀ a ∈ tildeZMinus T Z k, inDegIn T Z' a ≤ d := fun a ha ↦ by
      have hm : inDegIn T Z' a ≤ inDegIn T Z a := inDegIn_mono (coreZ_subset T Z k) a
      exact hm.trans (Int.ofNat_le.mp (hd ▸ ha.2))
    exact (ncard_inNeighborsIn_le_mul hdeg).trans
      (Nat.mul_le_mul_right d (ncard_tildeZMinus_le hT Z hk))
  have h4 : (outNeighborsIn T Z' (tildeZPlus T Z k)).ncard ≤ (2 * d + 1) * d := by
    have hdeg : ∀ a ∈ tildeZPlus T Z k, outDegIn T Z' a ≤ d := fun a ha ↦ by
      have hm : outDegIn T Z' a ≤ outDegIn T Z a := outDegIn_mono (coreZ_subset T Z k) a
      exact hm.trans (Int.ofNat_le.mp (hd ▸ ha.2))
    exact (ncard_outNeighborsIn_le_mul hdeg).trans
      (Nat.mul_le_mul_right d (ncard_tildeZPlus_le hT Z hk))
  have hun : (relevantVertices T S Z k).ncard ≤
      (inNeighborsIn T Z' (catRLt T S Z k)).ncard +
      (outNeighborsIn T Z' (catRGt T S Z k)).ncard +
      (inNeighborsIn T Z' (tildeZMinus T Z k)).ncard +
      (outNeighborsIn T Z' (tildeZPlus T Z k)).ncard := by
    rw [relevantVertices_def]
    exact Nat.le_trans (Set.ncard_union_le _ _)
      (Nat.add_le_add_right (Nat.le_trans (Set.ncard_union_le _ _)
        (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _)
  have hsum_nat : (relevantVertices T S Z k).ncard ≤ d * d + d * d + (2 * d + 1) * d +
      (2 * d + 1) * d := by omega
  have hsum_int : ((relevantVertices T S Z k).ncard : ℤ) ≤
      (d : ℤ) * d + d * d + (2 * d + 1) * d + (2 * d + 1) * d := by exact_mod_cast hsum_nat
  rw [hd] at hsum_int
  linarith

/-- Concrete non-vacuity witness on `Fin 8`: the transitive tournament on `Fin 8` with terminals
`S = {0, 7}`, `S₁ = {0}`, and budget `k = 0` jointly satisfies all hypotheses of
`\label{obs:sure_arc2}`, and
`ncard_relevantVertices_le_quadratic` with nonempty `S₁`, `S \ S₁`, `Z`, and `coreZ`. -/
theorem exists_fin_eight_equivalenceClasses_witness :
    ∃ (T : Digraph (Fin 8)) (S S₁ : Set (Fin 8)),
      T.IsTournament ∧ S₁ ⊆ S ∧ S₁.Nonempty ∧ (S \ S₁).Nonempty ∧
      NoManySTrianglesOnArcs T S 0 ∧ IsSubsetFASTRevYes T S 0 ∧
      6 ≤ ((eqvCls T S S₁).ncard : ℤ) ∧ (coreZ T (eqvCls T S S₁) 0).Nonempty := by
  let T : Digraph (Fin 8) := Digraph.ofLinearOrder inferInstance
  let S : Set (Fin 8) := {0, 7}
  let S₁ : Set (Fin 8) := {0}
  have hT : T.IsTournament := Digraph.isTournament_ofLinearOrder inferInstance
  have hS₁ : S₁ ⊆ S := fun _ hx ↦ .inl hx
  have hacyc : IsSAcyclic T S := by
    rw [isSAcyclic_iff_not_exists_isSTriangle hT]
    rintro ⟨_, ⟨a, b, c, _, _, _, rfl, h1, h2, h3⟩, -⟩
    exact lt_asymm (lt_trans h1 h2) h3
  have hno : NoManySTrianglesOnArcs T S 0 := by
    intro u v huv
    have hemp : {w : Fin 8 | w ≠ u ∧ w ≠ v ∧ T.Adj v w ∧ T.Adj w u ∧
        (u ∈ S ∨ v ∈ S ∨ w ∈ S)} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ _ hvw hwu _; exact lt_asymm (lt_trans huv hvw) hwu
    simp [hemp]
  have hyes : IsSubsetFASTRevYes T S 0 :=
    ⟨∅, Set.finite_empty, by simp, Set.empty_subset _, by simpa using hacyc⟩
  have hZ_eq : eqvCls T S S₁ = ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
    ext v
    simp only [mem_eqvCls_iff, Set.ext_iff, mem_typeTS_iff, Finset.mem_coe, T, S, S₁,
      Digraph.ofLinearOrder_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases v <;> decide
  have hZ_card : 6 ≤ ((eqvCls T S S₁).ncard : ℤ) := by
    rw [hZ_eq, Set.ncard_coe_finset]; decide
  have hcore_mem : (2 : Fin 8) ∈ coreZ T (eqvCls T S S₁) 0 := by
    refine ⟨by rw [hZ_eq]; decide, ?_, ?_⟩
    · have hsub : ({1} : Set (Fin 8)) ⊆ eqvCls T S S₁ ∩ T.inNeighborSet 2 := by
        intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
        exact ⟨by rw [hZ_eq]; decide, by simp [T, Digraph.mem_inNeighborSet_iff,
          Digraph.ofLinearOrder_adj]⟩
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_singleton] at hle; rw [inDegIn_def]; omega
    · have hsub : ({3} : Set (Fin 8)) ⊆ eqvCls T S S₁ ∩ T.outNeighborSet 2 := by
        intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
        exact ⟨by rw [hZ_eq]; decide, by simp [T, Digraph.mem_outNeighborSet_iff,
          Digraph.ofLinearOrder_adj]⟩
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_singleton] at hle; rw [outDegIn_def]; omega
  exact ⟨T, S, S₁, hT, hS₁, ⟨0, rfl⟩, ⟨7, by simp [S, S₁]⟩, hno, hyes, hZ_card, ⟨2, hcore_mem⟩⟩

end RelevantVertices

end Papers.arxiv_2503_07208
