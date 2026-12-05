module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerry Toft, "A new minor-closed class of
   transversal matroids", arXiv:2511.13089 (v1), https://arxiv.org/abs/2511.13089. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13089.PathCircularContraction
public import Papers.arxiv_2511_13089.PresentingGraph

import Mathlib.Tactic.FinCases

/-!
# Path-Circular Contraction Lemmas, Presenting Paths, and Coloop Reductions

This module establishes the structural Section 4 lemmas needed for minor-closure of path-circular
matroids in Lean with standard Lean axioms, corresponding to Section 4 (lines 675–814) and the
Bonin–Kung coloop criterion (lines 404, 687) of Gerry Toft, *A new minor-closed class of
transversal matroids* (`arXiv:2511.13089v1`).

## Main declarations

- `Papers.arxiv_2511_13089.mem_contractedPath_verts_inl_iff`,
  `mem_contractedPath_verts_inr_iff`, `vertexPathSet_contractedPaths_inl`,
  `vertexPathSet_contractedPaths_inr`: vertex-membership and presentation-set identities for the
  contracted path family `contractedPaths`.
- `Papers.arxiv_2511_13089.isPathCircularCollection_contractedPath`,
  `isPathCircularCollection_contractedPaths`: Lemma 4.1 (`\label{lem: p' path circular}`), showing
  that the contracted path collection is path-circular in `contractedGraph G (P b₀)`.
- `Papers.arxiv_2511_13089.exists_literalContractedVerts_discrepancy`: explicit `C_5` witness
  showing that the literal Section 4 line 691 replacement rule omits `u_{3,4}` for `p = [0,1,2,3]`
  and `q = [0,4,3]`, whereas `contractedPath` satisfies the exact vertex-set identity.
- `Papers.arxiv_2511_13089.pathPresentingEquiv`,
  `pathGraph_isPresentingMap_pathCircular`, `pathGraph_isMinimalPresentingGraph_pathCircular`:
  Lemma 4.2 (`\label{lem: path minimal graph}`), proving that `SimpleGraph.pathGraph k` is a
  minimal `(p, A)`-presenting graph for `M(P)`.
- `Papers.arxiv_2511_13089.GraphPath.restrictInduce`, `pruneUnusedPaths`,
  `isPathCircularCollection_pruneUnused`, `exists_isColoop_of_rank_lt_card`,
  `IsPathCircularMatroid.of_delete_coloop`: unused-vertex pruning, the Bonin–Kung coloop criterion
  for rank-deficient presentations of nonempty sets, and closure under coloop addition.

## Source correspondence

In `transversal2.tex` (Section 4, `\label{minorclosed}`):

- Coloop reduction and coloop addition (lines 404, 687): `isPathCircularCollection_pruneUnused`,
  `exists_isColoop_of_rank_lt_card`, `IsPathCircularMatroid.of_delete_coloop`.
- Contracted path vertex-set identities (lines 691, 819–820): `mem_contractedPath_verts_inl_iff`,
  `mem_contractedPath_verts_inr_iff`, `vertexPathSet_contractedPaths_inl`,
  `vertexPathSet_contractedPaths_inr`, and `exists_literalContractedVerts_discrepancy`.
- Lemma 4.1 (`\label{lem: p' path circular}`, lines 777–791):
  `isPathCircularCollection_contractedPath`, `isPathCircularCollection_contractedPaths`.
- Lemma 4.2 (`\label{lem: path minimal graph}`, lines 793–813):
  `pathPresentingEquiv`, `pathGraph_isPresentingMap_pathCircular`,
  `pathGraph_isMinimalPresentingGraph_pathCircular`.
-/

public section

namespace Papers.arxiv_2511_13089

open Set Function
open scoped Matroid

/-! ### 1. Contracted-Path Membership and `vertexPathSet` Characterizations -/

private lemma contractedPath_verts_eq {V β : Type*} {G : SimpleGraph V} {P : β → GraphPath G}
    (hP : IsPathCircularCollection G P) (b₀ b : β) :
    (contractedPath (P b₀) (P b)).verts = contractedVertsList (P b₀) (P b) := by
  rw [contractedPath_def]
  by_cases hk : (P b₀).verts.length ≤ 1
  · rw [contractedVertsList_of_length_le_one hk]
    have h01 := case01_valid_and_mem hP b₀ b hk
    exact mkGraphPath_verts_of_valid h01.1 h01.2.1
  · have hv := contractedVertsList_valid hP b₀ b (by omega)
    exact mkGraphPath_verts_of_valid hv.1 hv.2.1

/-- Non-path vertex membership in `contractedPath (P b₀) (P b)`: `.inl u` lies on the contracted
path if and only if `u.1` lies on `P b`. -/
theorem mem_contractedPath_verts_inl_iff {V β : Type*} {G : SimpleGraph V} {P : β → GraphPath G}
    (hP : IsPathCircularCollection G P) (b₀ b : β) (u : {v : V // v ∉ (P b₀).verts}) :
    .inl u ∈ (contractedPath (P b₀) (P b)).verts ↔ u.1 ∈ (P b).verts := by
  rw [contractedPath_verts_eq hP b₀ b]
  by_cases hk : (P b₀).verts.length ≤ 1
  · rw [contractedVertsList_of_length_le_one hk]
    exact (case01_valid_and_mem hP b₀ b hk).2.2.1 u
  · exact (contractedVertsList_valid hP b₀ b (by omega)).2.2.1 u

/-- Subdivision vertex membership in `contractedPath (P b₀) (P b)`: `.inr i` lies on the contracted
path if and only if at least one endpoint of the `i`-th edge of `P b₀` lies on `P b`. -/
theorem mem_contractedPath_verts_inr_iff {V β : Type*} {G : SimpleGraph V} {P : β → GraphPath G}
    (hP : IsPathCircularCollection G P) (b₀ b : β) (i : Fin ((P b₀).verts.length - 1)) :
    .inr i ∈ (contractedPath (P b₀) (P b)).verts ↔
      (P b₀).verts[i.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt)) ∈ (P b).verts ∨
      (P b₀).verts[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈ (P b).verts := by
  have hk2 : 2 ≤ (P b₀).verts.length := by have := i.isLt; omega
  rw [contractedPath_verts_eq hP b₀ b]
  exact (contractedVertsList_valid hP b₀ b hk2).2.2.2.1 i

/-- For a non-path vertex `.inl u`, its incident path set in `contractedPaths P (P e₀) e₀.1` equals
its original incident path set `vertexPathSet E P u.1`. -/
theorem vertexPathSet_contractedPaths_inl {α V : Type*} {G : SimpleGraph V} {E : Set α}
    {P : E → GraphPath G} (hP : IsPathCircularCollection G P) (e₀ : E)
    (u : {v : V // v ∉ (P e₀).verts}) :
    vertexPathSet (E \ {e₀.1}) (contractedPaths P (P e₀) e₀.1) (.inl u) =
      vertexPathSet E P u.1 := by
  ext e
  simp only [mem_vertexPathSet_iff, contractedPaths_apply, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨he, _⟩, hmem⟩
    exact ⟨he, (mem_contractedPath_verts_inl_iff hP e₀ ⟨e, he⟩ u).mp hmem⟩
  · rintro ⟨he, hmem⟩
    have hne : e ≠ e₀.1 := by
      rintro rfl
      exact u.2 hmem
    exact ⟨⟨he, hne⟩, (mem_contractedPath_verts_inl_iff hP e₀ ⟨e, he⟩ u).mpr hmem⟩

/-- For a subdivision vertex `.inr i`, its incident path set in `contractedPaths P (P e₀) e₀.1` is
`(vertexPathSet E P u_i ∪ vertexPathSet E P u_{i+1}) \ {e₀.1}`. -/
theorem vertexPathSet_contractedPaths_inr {α V : Type*} {G : SimpleGraph V} {E : Set α}
    {P : E → GraphPath G} (hP : IsPathCircularCollection G P) (e₀ : E)
    (i : Fin ((P e₀).verts.length - 1)) :
    vertexPathSet (E \ {e₀.1}) (contractedPaths P (P e₀) e₀.1) (.inr i) =
      (vertexPathSet E P
          ((P e₀).verts[i.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt))) ∪
        vertexPathSet E P
          ((P e₀).verts[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt))) \ {e₀.1} := by
  ext e
  simp only [mem_vertexPathSet_iff, contractedPaths_apply, mem_sdiff, mem_union, mem_singleton_iff]
  constructor
  · rintro ⟨⟨he, hne⟩, hmem⟩
    rcases (mem_contractedPath_verts_inr_iff hP e₀ ⟨e, he⟩ i).mp hmem with h1 | h2
    · exact ⟨Or.inl ⟨he, h1⟩, hne⟩
    · exact ⟨Or.inr ⟨he, h2⟩, hne⟩
  · rintro ⟨⟨he, h1⟩ | ⟨he, h2⟩, hne⟩
    · exact ⟨⟨he, hne⟩, (mem_contractedPath_verts_inr_iff hP e₀ ⟨e, he⟩ i).mpr (Or.inl h1)⟩
    · exact ⟨⟨he, hne⟩, (mem_contractedPath_verts_inr_iff hP e₀ ⟨e, he⟩ i).mpr (Or.inr h2)⟩

/-! ### 2. Lemma 4.1: Path-Circularity of Contracted Paths -/

private lemma ncard_le_of_mapsTo_injOn {α β : Type*} {s : Set α} {t : Set β} {f : α → β}
    (ht : t.Finite) (hmap : MapsTo f s t) (hinj : InjOn f s) :
    s.Finite ∧ s.ncard ≤ t.ncard := by
  let g : s → t := fun x ↦ ⟨f x.1, hmap x.2⟩
  have hg : Injective g := fun x y hxy ↦
    Subtype.ext (hinj x.2 y.2 (congrArg (Subtype.val : t → β) hxy))
  have ht_inst : Finite t := ht.to_subtype
  have hs_inst : Finite s := Finite.of_injective g hg
  refine ⟨Set.toFinite s, ?_⟩
  have hle := Nat.card_le_card_of_injective g hg
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle

private lemma contractedGraph_neighborSet_inl_le_two {V : Type*} {G : SimpleGraph V}
    {p : GraphPath G} {w : {v : V // v ∉ p.verts}}
    (hdeg : (G.neighborSet w.1).ncard = 2) :
    ((contractedGraph G p).neighborSet (.inl w)).Finite ∧
      ((contractedGraph G p).neighborSet (.inl w)).ncard ≤ 2 := by
  classical
  let f : ContractedVert G p → V := fun x ↦
    match x with
    | .inl v => v.1
    | .inr j =>
        if j.1 = 0 ∧ G.Adj w.1 (p.verts[0]'(Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp j.isLt))) then
          p.verts[0]'(Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp j.isLt))
        else
          p.verts[p.verts.length - 1]'(Nat.sub_lt
            (Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp j.isLt)) Nat.zero_lt_one)
  have hfin : (G.neighborSet w.1).Finite := finite_of_ncard_pos (by omega)
  have hmap : MapsTo f ((contractedGraph G p).neighborSet (.inl w)) (G.neighborSet w.1) := by
    intro x hx
    rcases x with v | j
    · exact hx
    · rw [SimpleGraph.mem_neighborSet, contractedGraph_adj_inl_inr] at hx
      dsimp only [f]
      split_ifs with h0
      · exact h0.2
      · rcases hx with h0' | hl'
        · exact (h0 h0').elim
        · exact hl'.2
  have hinj : InjOn f ((contractedGraph G p).neighborSet (.inl w)) := by
    intro x hx y hy hxy
    rcases x with u | i <;> rcases y with v | j
    · exact congrArg Sum.inl (Subtype.ext hxy)
    · exfalso
      dsimp only [f] at hxy
      split_ifs at hxy
      · exact u.2 (hxy ▸ List.getElem_mem _)
      · exact u.2 (hxy ▸ List.getElem_mem _)
    · exfalso
      dsimp only [f] at hxy
      split_ifs at hxy
      · exact v.2 (hxy.symm ▸ List.getElem_mem _)
      · exact v.2 (hxy.symm ▸ List.getElem_mem _)
    · rw [SimpleGraph.mem_neighborSet, contractedGraph_adj_inl_inr] at hx hy
      dsimp only [f] at hxy
      split_ifs at hxy with hi0 hj0 hj0
      · exact congrArg Sum.inr (Fin.ext (hi0.1.trans hj0.1.symm))
      · exfalso
        have heq := (p.nodup.getElem_inj_iff).mp hxy
        have := i.isLt
        omega
      · exfalso
        have heq := (p.nodup.getElem_inj_iff).mp hxy
        have := i.isLt
        omega
      · rcases hx with hi' | hi'
        · exact (hi0 hi').elim
        · rcases hy with hj' | hj'
          · exact (hj0 hj').elim
          · exact congrArg Sum.inr (Fin.ext (by omega))
  obtain ⟨hsf, hle⟩ := ncard_le_of_mapsTo_injOn hfin hmap hinj
  exact ⟨hsf, hdeg ▸ hle⟩

private lemma contractedGraph_neighborSet_inr_le_two {V : Type*} {G : SimpleGraph V}
    {p : GraphPath G} {i : Fin (p.verts.length - 1)}
    (hdeg0 : i.1 = 0 →
      (G.neighborSet (p.verts[0]'(Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt)))).ncard = 2)
    (hdegl : i.1 + 2 = p.verts.length →
      (G.neighborSet (p.verts[p.verts.length - 1]'(Nat.sub_lt
        (Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt)) Nat.zero_lt_one))).ncard = 2) :
    ((contractedGraph G p).neighborSet (.inr i)).Finite ∧
      ((contractedGraph G p).neighborSet (.inr i)).ncard ≤ 2 := by
  classical
  have hik : i.1 + 1 < p.verts.length := Nat.add_lt_of_lt_sub i.isLt
  have hk2 : 2 ≤ p.verts.length := by omega
  by_cases hi0 : i.1 = 0
  · by_cases hil : i.1 + 2 = p.verts.length
    · -- `p.verts.length = 2`
      have hk_eq : p.verts.length = 2 := by omega
      have h0deg := hdeg0 hi0
      have h1deg := hdegl hil
      let p0 := p.verts[0]'(by omega)
      let p1 := p.verts[p.verts.length - 1]'(by omega)
      have h0deg' : (G.neighborSet p0).ncard = 2 := h0deg
      have h1deg' : (G.neighborSet p1).ncard = 2 := h1deg
      let T : Set V := (G.neighborSet p0 \ {p1}) ∪ (G.neighborSet p1 \ {p0})
      have hfin0 : (G.neighborSet p0).Finite := finite_of_ncard_pos (by omega)
      have hfin1 : (G.neighborSet p1).Finite := finite_of_ncard_pos (by omega)
      have hp01 : G.Adj p0 p1 := by
        simpa [p0, p1, hk_eq] using p.adj_getElem (i := 0) (by omega)
      have hnc0 : (G.neighborSet p0 \ {p1}).ncard = 1 := by
        have := ncard_sdiff_singleton_add_one (show p1 ∈ G.neighborSet p0 from hp01) hfin0
        omega
      have hnc1 : (G.neighborSet p1 \ {p0}).ncard = 1 := by
        have := ncard_sdiff_singleton_add_one (show p0 ∈ G.neighborSet p1 from hp01.symm) hfin1
        omega
      have hTfin : T.Finite := hfin0.sdiff.union hfin1.sdiff
      have hTnc : T.ncard ≤ 2 := by
        calc T.ncard ≤ (G.neighborSet p0 \ {p1}).ncard + (G.neighborSet p1 \ {p0}).ncard :=
              ncard_union_le _ _
          _ = 2 := by omega
      let f : ContractedVert G p → V := fun x ↦ match x with | .inl v => v.1 | .inr _ => p0
      have hmap : MapsTo f ((contractedGraph G p).neighborSet (.inr i)) T := by
        intro x hx
        rcases x with v | j
        · rw [SimpleGraph.mem_neighborSet, contractedGraph_adj_inr_inl] at hx
          have hne0 : v.1 ≠ p0 := fun h ↦ v.2 (h ▸ List.getElem_mem _)
          have hne1 : v.1 ≠ p1 := fun h ↦ v.2 (h ▸ List.getElem_mem _)
          rcases hx with ⟨_, ha0⟩ | ⟨_, ha1⟩
          · exact Or.inl ⟨ha0, hne1⟩
          · exact Or.inr ⟨ha1, hne0⟩
        · exfalso
          have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
          exact (contractedGraph G p).loopless.irrefl (.inr i) (hij ▸ hx)
      have hinj : InjOn f ((contractedGraph G p).neighborSet (.inr i)) := by
        intro x hx y hy hxy
        rcases x with u | j
        · rcases y with v | j'
          · exact congrArg Sum.inl (Subtype.ext hxy)
          · exfalso
            have hij : i = j' := Fin.ext (by have := i.isLt; have := j'.isLt; omega)
            exact (contractedGraph G p).loopless.irrefl (.inr i) (hij ▸ hy)
        · exfalso
          have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
          exact (contractedGraph G p).loopless.irrefl (.inr i) (hij ▸ hx)
      obtain ⟨hsf, hle⟩ := ncard_le_of_mapsTo_injOn hTfin hmap hinj
      exact ⟨hsf, hle.trans hTnc⟩
    · -- `i.1 = 0` and `3 ≤ p.verts.length`
      have hk3 : 3 ≤ p.verts.length := by omega
      have h0deg := hdeg0 hi0
      have hfin : (G.neighborSet (p.verts[0]'(by omega))).Finite := finite_of_ncard_pos (by omega)
      let f : ContractedVert G p → V := fun x ↦
        match x with
        | .inl v => v.1
        | .inr j =>
            if j.1 = 1 then p.verts[1]'(by omega) else p.verts[p.verts.length - 1]'(by omega)
      have hmap : MapsTo f ((contractedGraph G p).neighborSet (.inr i))
          (G.neighborSet (p.verts[0]'(by omega))) := by
        intro x hx
        rcases x with v | j
        · rw [SimpleGraph.mem_neighborSet, contractedGraph_adj_inr_inl] at hx
          exact hx.elim And.right fun ⟨hl, _⟩ ↦ (hil hl).elim
        · rw [SimpleGraph.mem_neighborSet, contractedGraph_adj_inr_inr] at hx
          dsimp only [f]; split_ifs with hj1
          · exact p.adj_getElem (i := 0) (by omega)
          · rcases hx with (h1 | h2) | ⟨_, _, hadj⟩
            · exact (hj1 (by omega)).elim
            · omega
            · exact hadj
      have hinj : InjOn f ((contractedGraph G p).neighborSet (.inr i)) := by
        intro x hx y hy hxy
        rcases x with u | j₁ <;> rcases y with v | j₂
        · exact congrArg Sum.inl (Subtype.ext hxy)
        · dsimp only [f] at hxy; split_ifs at hxy <;> exact (u.2 (hxy ▸ List.getElem_mem _)).elim
        · dsimp only [f] at hxy
          split_ifs at hxy <;> exact (v.2 (hxy.symm ▸ List.getElem_mem _)).elim
        · rw [SimpleGraph.mem_neighborSet, contractedGraph_adj_inr_inr] at hx hy
          dsimp only [f] at hxy
          split_ifs at hxy with hj1 hj2 hj2
          · exact congrArg Sum.inr (Fin.ext (hj1.trans hj2.symm))
          · have := (p.nodup.getElem_inj_iff).mp hxy; omega
          · have := (p.nodup.getElem_inj_iff).mp hxy; omega
          · have h1k : j₁.1 + 2 = p.verts.length := by
              rcases hx with (h | h) | ⟨_, ⟨_, h⟩ | ⟨_, h⟩, _⟩ <;> omega
            have h2k : j₂.1 + 2 = p.verts.length := by
              rcases hy with (h | h) | ⟨_, ⟨_, h⟩ | ⟨_, h⟩, _⟩ <;> omega
            exact congrArg Sum.inr (Fin.ext (by omega))
      obtain ⟨hsf, hle⟩ := ncard_le_of_mapsTo_injOn hfin hmap hinj
      exact ⟨hsf, h0deg ▸ hle⟩
  · by_cases hil : i.1 + 2 = p.verts.length
    · -- `0 < i.1` and `i.1 + 2 = p.verts.length` (so `3 ≤ p.verts.length`)
      have hk3 : 3 ≤ p.verts.length := by omega
      have hldeg := hdegl hil
      have hfin : (G.neighborSet (p.verts[p.verts.length - 1]'(by omega))).Finite :=
        finite_of_ncard_pos (by omega)
      let f : ContractedVert G p → V := fun x ↦
        match x with
        | .inl v => v.1
        | .inr j =>
            if j.1 + 3 = p.verts.length then p.verts[p.verts.length - 2]'(by omega)
            else p.verts[0]'(by omega)
      have hmap : MapsTo f ((contractedGraph G p).neighborSet (.inr i))
          (G.neighborSet (p.verts[p.verts.length - 1]'(by omega))) := by
        intro x hx
        rcases x with v | j
        · rw [SimpleGraph.mem_neighborSet, contractedGraph_adj_inr_inl] at hx
          exact hx.elim (fun ⟨h0, _⟩ ↦ (hi0 h0).elim) And.right
        · rw [SimpleGraph.mem_neighborSet, contractedGraph_adj_inr_inr] at hx
          dsimp only [f]; split_ifs with hjm
          · have hadj := (p.adj_getElem (i := p.verts.length - 2) (by omega)).symm
            have hidx : p.verts.length - 2 + 1 = p.verts.length - 1 := by omega
            simpa [SimpleGraph.mem_neighborSet, hidx] using hadj
          · rcases hx with (h1 | h2) | ⟨_, _, hadj⟩
            · have := j.isLt; omega
            · exact (hjm (by omega)).elim
            · exact hadj.symm
      have hinj : InjOn f ((contractedGraph G p).neighborSet (.inr i)) := by
        intro x hx y hy hxy
        rcases x with u | j₁ <;> rcases y with v | j₂
        · exact congrArg Sum.inl (Subtype.ext hxy)
        · dsimp only [f] at hxy; split_ifs at hxy <;> exact (u.2 (hxy ▸ List.getElem_mem _)).elim
        · dsimp only [f] at hxy
          split_ifs at hxy <;> exact (v.2 (hxy.symm ▸ List.getElem_mem _)).elim
        · rw [SimpleGraph.mem_neighborSet, contractedGraph_adj_inr_inr] at hx hy
          dsimp only [f] at hxy
          split_ifs at hxy with hj1 hj2 hj2
          · exact congrArg Sum.inr (Fin.ext (by omega))
          · have := (p.nodup.getElem_inj_iff).mp hxy; omega
          · have := (p.nodup.getElem_inj_iff).mp hxy; omega
          · have h10 : j₁.1 = 0 := by
              have := j₁.isLt; rcases hx with (h | h) | ⟨_, ⟨h, _⟩ | ⟨h, _⟩, _⟩ <;> omega
            have h20 : j₂.1 = 0 := by
              have := j₂.isLt; rcases hy with (h | h) | ⟨_, ⟨h, _⟩ | ⟨h, _⟩, _⟩ <;> omega
            exact congrArg Sum.inr (Fin.ext (h10.trans h20.symm))
      obtain ⟨hsf, hle⟩ := ncard_le_of_mapsTo_injOn hfin hmap hinj
      exact ⟨hsf, hldeg ▸ hle⟩
    · -- `0 < i.1` and `i.1 + 2 < p.verts.length`: only neighbors are `i - 1` and `i + 1`
      let P2 : Set (ContractedVert G p) := {.inr ⟨i.1 - 1, by omega⟩, .inr ⟨i.1 + 1, by omega⟩}
      have hsub : (contractedGraph G p).neighborSet (.inr i) ⊆ P2 := by
        intro x hx
        rcases x with v | j
        · rw [SimpleGraph.mem_neighborSet, contractedGraph_adj_inr_inl] at hx
          exact hx.elim (fun ⟨h0, _⟩ ↦ (hi0 h0).elim) fun ⟨hl, _⟩ ↦ (hil hl).elim
        · rw [SimpleGraph.mem_neighborSet, contractedGraph_adj_inr_inr] at hx
          rcases hx with (h1 | h2) | ⟨_, ⟨h0, _⟩ | ⟨_, hl⟩, _⟩
          · exact Or.inr (congrArg Sum.inr (Fin.ext (by dsimp; omega)))
          · exact Or.inl (congrArg Sum.inr (Fin.ext (by dsimp; omega)))
          · exact (hi0 h0).elim
          · exact (hil hl).elim
      have hfin : P2.Finite := (finite_singleton _).insert _
      exact ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans ((ncard_insert_le _ _).trans
        (by simp))⟩

private lemma mem_contractedPath_of_coversVert {V β : Type*} {G : SimpleGraph V}
    {P : β → GraphPath G} (hP : IsPathCircularCollection G P) {b₀ b' : β}
    {x : ContractedVert G (P b₀)} {v : V} (hcov : coversVert (P b₀) x v) (hv : v ∈ (P b').verts) :
    x ∈ (contractedPath (P b₀) (P b')).verts := by
  rcases x with w | j
  · rw [mem_contractedPath_verts_inl_iff hP b₀ b' w]
    exact (coversVert_inl (P b₀) w v).mp hcov ▸ hv
  · rw [mem_contractedPath_verts_inr_iff hP b₀ b' j]
    obtain ⟨_, h1 | h2⟩ := (coversVert_inr (P b₀) j v).mp hcov
    · exact Or.inl (h1 ▸ hv)
    · exact Or.inr (h2 ▸ hv)

private lemma head_or_getLast_mem_of_common_vert {V β : Type*} {G : SimpleGraph V}
    {P : β → GraphPath G} (hP : IsPathCircularCollection G P) {b b' : β} {v : V}
    (hvb : v ∈ (P b).verts) (hvb' : v ∈ (P b').verts)
    (hne : (P b).verts ≠ [] := List.ne_nil_of_mem hvb) :
    (P b).verts.head hne ∈ (P b').verts ∨ (P b).verts.getLast hne ∈ (P b').verts := by
  by_cases h0 : v = (P b).verts.head hne
  · exact Or.inl (h0 ▸ hvb')
  · by_cases hl : v = (P b).verts.getLast hne
    · exact Or.inr (hl ▸ hvb')
    · obtain ⟨s, hs0, hsl, hsv⟩ := mem_internal_of_ne hne hvb h0 hl
      exact hP.head_or_getLast_mem hs0 hsl (hsv.symm ▸ hvb')

/-- Lemma 4.1 (`lem: p' path circular`): contracting `P b₀` in a path-circular collection `P` of
`G` produces a path-circular collection in `contractedGraph G (P b₀)`. -/
theorem isPathCircularCollection_contractedPath {V β : Type*} {G : SimpleGraph V}
    {P : β → GraphPath G} (hP : IsPathCircularCollection G P) (b₀ : β) :
    IsPathCircularCollection (contractedGraph G (P b₀)) (fun b ↦ contractedPath (P b₀) (P b)) := by
  intro b t ht0 htl
  let p := P b₀
  let G' := contractedGraph G p
  let q' := contractedPath p (P b)
  change t + 1 < q'.verts.length at htl
  change (G'.neighborSet (q'.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2 ∧
    ∀ b' : β, q'.verts[t]'(Nat.lt_of_succ_lt htl) ∈ (contractedPath p (P b')).verts →
      q'.verts.head (List.ne_nil_of_length_pos (by omega)) ∈ (contractedPath p (P b')).verts ∨
      q'.verts.getLast (List.ne_nil_of_length_pos (by omega)) ∈ (contractedPath p (P b')).verts
  have hge2_of_fin (hfin : (G'.neighborSet (q'.verts[t]'(Nat.lt_of_succ_lt htl))).Finite) :
      2 ≤ (G'.neighborSet (q'.verts[t]'(Nat.lt_of_succ_lt htl))).ncard := by
    have hsub := q'.pair_subset_neighborSet_getElem ht0 htl
    have hne : q'.verts[t - 1]'(by omega) ≠ q'.verts[t + 1]'htl := by
      intro heq
      have := (q'.nodup.getElem_inj_iff (i := t - 1) (j := t + 1)).mp heq
      omega
    calc 2 = ({q'.verts[t - 1]'(by omega), q'.verts[t + 1]'htl} : Set _).ncard :=
          (ncard_pair hne).symm
      _ ≤ (G'.neighborSet (q'.verts[t]'(Nat.lt_of_succ_lt htl))).ncard :=
          ncard_le_ncard hsub hfin
  have hq'_eq : q'.verts = contractedVertsList p (P b) := contractedPath_verts_eq hP b₀ b
  by_cases hk : p.verts.length ≤ 1
  · have hq'_map : q'.verts = mapInlSub p (P b).verts :=
      hq'_eq.trans (contractedVertsList_of_length_le_one hk)
    have h01 := case01_valid_and_mem hP b₀ b hk
    have htl_m : t + 1 < (mapInlSub p (P b).verts).length := hq'_map ▸ htl
    obtain ⟨⟨s, hs0, hsl, w, htw, hsw⟩, hpc⟩ := h01.2.2.2.2 t ht0 htl_m
    have hu'_eq : q'.verts[t]'(Nat.lt_of_succ_lt htl) = .inl w :=
      (getElem_eq_of_list_eq hq'_map _ _).trans htw
    have hw_deg : (G.neighborSet w.1).ncard = 2 := by
      rw [hsw]
      exact hP.neighborSet_ncard_eq_two hs0 hsl
    obtain ⟨hfin, hle⟩ := contractedGraph_neighborSet_inl_le_two hw_deg
    refine ⟨le_antisymm (hu'_eq ▸ hle) (hge2_of_fin (hu'_eq ▸ hfin)), fun b' hmem ↦ ?_⟩
    have hq'b'_map : (contractedPath p (P b')).verts = mapInlSub p (P b').verts :=
      (contractedPath_verts_eq hP b₀ b').trans (contractedVertsList_of_length_le_one hk)
    rw [hq'b'_map] at hmem ⊢
    have hmem' : (mapInlSub p (P b).verts)[t]'(Nat.lt_of_succ_lt htl_m) ∈
        mapInlSub p (P b').verts := (getElem_eq_of_list_eq hq'_map _ _).symm ▸ hmem
    have hne_q' : q'.verts ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hne_m : mapInlSub p (P b).verts ≠ [] := hq'_map ▸ hne_q'
    have hhd_eq : q'.verts.head hne_q' = (mapInlSub p (P b).verts).head hne_m := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      exact getElem_eq_of_list_eq hq'_map _ _
    have hgl_eq : q'.verts.getLast hne_q' = (mapInlSub p (P b).verts).getLast hne_m := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
      have hlen : q'.verts.length - 1 = (mapInlSub p (P b).verts).length - 1 := by rw [hq'_map]
      simpa [hlen] using getElem_eq_of_list_eq hq'_map (i := q'.verts.length - 1) (by omega)
        (by rw [← hq'_map]; omega)
    rw [hhd_eq, hgl_eq]
    exact hpc b' hmem'
  · have hk2 : 2 ≤ p.verts.length := by omega
    have hv := contractedVertsList_valid hP b₀ b hk2
    have htl_c : t + 1 < (contractedVertsList p (P b)).length := hq'_eq ▸ htl
    have hint := hv.2.2.2.2.2 t ht0 htl_c
    have hget_c : q'.verts[t]'(Nat.lt_of_succ_lt htl) =
        (contractedVertsList p (P b))[t]'(Nat.lt_of_succ_lt htl_c) :=
      getElem_eq_of_list_eq hq'_eq _ _
    have hdeg_u' : (G'.neighborSet (q'.verts[t]'(Nat.lt_of_succ_lt htl))).ncard = 2 := by
      rw [hget_c]
      cases hu : (contractedVertsList p (P b))[t]'(Nat.lt_of_succ_lt htl_c) with
      | inl w =>
        rw [hu] at hint
        obtain ⟨s, hs0, hsl, hsw⟩ := hint
        have hw_deg : (G.neighborSet w.1).ncard = 2 := hsw ▸ hP.neighborSet_ncard_eq_two hs0 hsl
        obtain ⟨hfin, hle⟩ := contractedGraph_neighborSet_inl_le_two hw_deg
        have hge : 2 ≤ (G'.neighborSet (.inl w)).ncard := by
          rw [← hu, ← hget_c]
          exact hge2_of_fin (by rw [hget_c, hu]; exact hfin)
        exact le_antisymm hle hge
      | inr i =>
        rw [hu] at hint
        obtain ⟨_, _, hi0_int, hil_int⟩ := hint
        have hdeg0 : i.1 = 0 → (G.neighborSet
            (p.verts[0]'(Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt)))).ncard = 2 := fun h0 ↦ by
          obtain ⟨s, hs0, hsl, hsq⟩ := hi0_int h0
          exact hsq ▸ hP.neighborSet_ncard_eq_two hs0 hsl
        have hdegl : i.1 + 2 = p.verts.length → (G.neighborSet
            (p.verts[p.verts.length - 1]'(Nat.sub_lt
              (Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt)) Nat.zero_lt_one))).ncard = 2 :=
          fun hl ↦ by
            obtain ⟨s, hs0, hsl, hsq⟩ := hil_int hl
            exact hsq ▸ hP.neighborSet_ncard_eq_two hs0 hsl
        obtain ⟨hfin, hle⟩ := contractedGraph_neighborSet_inr_le_two hdeg0 hdegl
        have hge : 2 ≤ (G'.neighborSet (.inr i)).ncard := by
          rw [← hu, ← hget_c]
          exact hge2_of_fin (by rw [hget_c, hu]; exact hfin)
        exact le_antisymm hle hge
    refine ⟨hdeg_u', fun b' hmem ↦ ?_⟩
    have hcommon : ∃ v : V, v ∈ (P b).verts ∧ v ∈ (P b').verts := by
      rw [hget_c] at hmem
      cases hu : (contractedVertsList p (P b))[t]'(Nat.lt_of_succ_lt htl_c) with
      | inl w =>
        rw [hu] at hint hmem
        obtain ⟨s, _, hsl, hsw⟩ := hint
        exact ⟨w.1, hsw ▸ List.getElem_mem (Nat.lt_of_succ_lt hsl),
          (mem_contractedPath_verts_inl_iff hP b₀ b' w).mp hmem⟩
      | inr i =>
        rw [hu] at hint hmem
        obtain ⟨hm0, hm1, _, _⟩ := hint
        rcases (mem_contractedPath_verts_inr_iff hP b₀ b' i).mp hmem with h0 | h1
        · exact ⟨_, hm0, h0⟩
        · exact ⟨_, hm1, h1⟩
    obtain ⟨v, hvb, hvb'⟩ := hcommon
    have hq_ne : (P b).verts ≠ [] := List.ne_nil_of_mem hvb
    obtain ⟨hl_ne, hcov_hd, hcov_gl⟩ := hv.2.2.2.2.1 hq_ne
    have hne_q' : q'.verts ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hhd_eq : q'.verts.head hne_q' = (contractedVertsList p (P b)).head hl_ne := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      exact getElem_eq_of_list_eq hq'_eq _ _
    have hgl_eq : q'.verts.getLast hne_q' = (contractedVertsList p (P b)).getLast hl_ne := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
      have hlen : q'.verts.length - 1 = (contractedVertsList p (P b)).length - 1 := by rw [hq'_eq]
      simpa [hlen] using getElem_eq_of_list_eq hq'_eq (i := q'.verts.length - 1) (by omega)
        (by rw [← hq'_eq]; omega)
    rw [hhd_eq, hgl_eq]
    rcases head_or_getLast_mem_of_common_vert hP hvb hvb' hq_ne with hhd_b' | hgl_b'
    · rcases hcov_hd with hc | hc
      · exact Or.inl (mem_contractedPath_of_coversVert hP hc hhd_b')
      · exact Or.inr (mem_contractedPath_of_coversVert hP hc hhd_b')
    · rcases hcov_gl with hc | hc
      · exact Or.inl (mem_contractedPath_of_coversVert hP hc hgl_b')
      · exact Or.inr (mem_contractedPath_of_coversVert hP hc hgl_b')

/-- Corollary of Lemma 4.1: the restricted contracted family `contractedPaths P (P e₀) e₀.1` on
`E \ {e₀.1}` is a path-circular collection in `contractedGraph G (P e₀)`. -/
theorem isPathCircularCollection_contractedPaths {α V : Type*} {G : SimpleGraph V} {E : Set α}
    {P : E → GraphPath G} (hP : IsPathCircularCollection G P) (e₀ : E) :
    IsPathCircularCollection (contractedGraph G (P e₀)) (contractedPaths P (P e₀) e₀.1) :=
  (isPathCircularCollection_contractedPath hP e₀).comp fun e : ↥(E \ {e₀.1}) ↦ ⟨e.1, e.2.1⟩

/-! ### 3. Section 4 Line 691 Literal-Definition Discrepancy Witness (`C_5`) -/

private lemma mem_of_mem_literalContractedDropLast {α : Type*} {raw : List α} {x : α}
    (h : x ∈ literalContractedDropLast raw) : x ∈ raw := by
  have h' : x ∈ (by
      classical
      exact if 2 ≤ raw.length ∧ raw.head? = raw.getLast? then raw.dropLast else raw) := h
  split_ifs at h'
  · exact (List.dropLast_sublist raw).mem h'
  · exact h'

private lemma mem_literalContractedHeadRaw_inr_imp {V : Type*} {G : SimpleGraph V}
    {p q : GraphPath G} {i : Fin (p.verts.length - 1)}
    (h : (Sum.inr i : ContractedVert G p) ∈ literalContractedHeadRaw p q) :
    ∃ v ∈ q.verts, v ∈ p.verts ∧ vertIdx p v = i.1 := by
  have h' : (Sum.inr i : ContractedVert G p) ∈ ((by
      classical
      exact q.verts.filterMap fun v ↦
        if hv : v ∉ p.verts then some (.inl ⟨v, hv⟩)
        else let j := vertIdx p v
          if hj : j < p.verts.length - 1 then some (.inr ⟨j, hj⟩) else none) :
      List (ContractedVert G p)) := h
  obtain ⟨v, hvq, hv_eq⟩ := List.mem_filterMap.mp h'
  by_cases hvnot : v ∉ p.verts
  · simp [hvnot] at hv_eq
  · simp only [hvnot, ↓reduceDIte] at hv_eq
    by_cases hj : vertIdx p v < p.verts.length - 1
    · simp only [hj, ↓reduceDIte] at hv_eq
      exact ⟨v, hvq, not_not.mp hvnot, congrArg Fin.val (Sum.inr.inj (Option.some.inj hv_eq))⟩
    · simp [hj] at hv_eq

/-- Explicit `C_5` witness showing that the literal Section 4 line 691 replacement rule
(`literalContractedVerts`) omits the subdivision vertex `u_{3,4}` for `p = [0, 1, 2, 3]` and
`q = [0, 4, 3]` even though `3 ∈ q`, whereas `contractedPath` contains `u_{3,4}` and satisfies
the exact vertex-set identity. -/
theorem exists_literalContractedVerts_discrepancy :
    ∃ (P : Bool → GraphPath (SimpleGraph.cycleGraph 5)),
      IsPathCircularCollection (SimpleGraph.cycleGraph 5) P ∧
      ∃ (i : Fin ((P true).verts.length - 1)),
        ((P true).verts[i.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt)) ∈ (P false).verts ∨
         (P true).verts[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈ (P false).verts) ∧
        .inr i ∉ literalContractedVerts (P true) (P false) ∧
        .inr i ∈ (contractedPath (P true) (P false)).verts := by
  let p : GraphPath (SimpleGraph.cycleGraph 5) :=
    { verts := [0, 1, 2, 3]
      nodup := by decide
      isChain := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        decide }
  let q : GraphPath (SimpleGraph.cycleGraph 5) :=
    { verts := [0, 4, 3]
      nodup := by decide
      isChain := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        decide }
  let P : Bool → GraphPath (SimpleGraph.cycleGraph 5) := fun b ↦ if b then p else q
  have hP : IsPathCircularCollection (SimpleGraph.cycleGraph 5) P := by
    refine isPathCircularCollection_cycleGraph (n := 2) fun b₁ b₂ _ hss ↦ ?_
    cases b₁ <;> cases b₂
    · exact hss.ne rfl
    · have h1 : (1 : Fin 5) ∈ ({v | v ∈ (P false).verts} : Set (Fin 5)) :=
        hss.subset (by simp [P, p])
      simp [P, q] at h1
    · have h4 : (4 : Fin 5) ∈ ({v | v ∈ (P true).verts} : Set (Fin 5)) :=
        hss.subset (by simp [P, q])
      simp [P, p] at h4
    · exact hss.ne rfl
  let i : Fin ((P true).verts.length - 1) := ⟨2, by decide⟩
  have hmem3 : (P true).verts[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈ (P false).verts := by
    change (3 : Fin 5) ∈ q.verts
    simp [q]
  have hne_p : (P true).verts ≠ [] := by simp [P, p]
  have hhead_p : (P true).verts.head hne_p ∈ (P false).verts := by
    change (0 : Fin 5) ∈ q.verts
    simp [q]
  have hnot_lit : .inr i ∉ literalContractedVerts (P true) (P false) := by
    rw [literalContractedVerts_of_head_mem hne_p hhead_p]
    intro hmem
    obtain ⟨v, hvq, hv_in, hidx⟩ :=
      mem_literalContractedHeadRaw_inr_imp (mem_of_mem_literalContractedDropLast hmem)
    have hget : (P true).verts[vertIdx (P true) v]'(vertIdx_lt hv_in) = v := getElem_vertIdx hv_in
    have hv_val : v = (2 : Fin 5) := by rw [← hget]; simp only [hidx]; rfl
    rw [hv_val] at hvq; simp [P, q] at hvq
  have hmem_con : .inr i ∈ (contractedPath (P true) (P false)).verts :=
    (mem_contractedPath_verts_inr_iff hP true false i).mpr (Or.inr hmem3)
  exact ⟨P, hP, i, Or.inr hmem3, hnot_lit, hmem_con⟩

/-! ### 4. Lemma 4.2: Path Presenting Graphs for Path-Circular Matroids -/

/-- Canonical vertex bijection `Fin (P e₀).verts.length ≃ {v : V // e₀.1 ∈ vertexPathSet E P v}`
identifying the vertices of `SimpleGraph.pathGraph (P e₀).verts.length` with the vertices visited
by `P e₀`. -/
@[expose] noncomputable def pathPresentingEquiv {α V : Type*} {G : SimpleGraph V} {E : Set α}
    (P : E → GraphPath G) (e₀ : E) :
    Fin (P e₀).verts.length ≃ {v : V // e₀.1 ∈ vertexPathSet E P v} where
  toFun i := ⟨(P e₀).verts[i.1], ⟨e₀.2, List.getElem_mem i.isLt⟩⟩
  invFun v := ⟨vertIdx (P e₀) v.1, vertIdx_lt (by obtain ⟨_, hv⟩ := v.2; exact hv)⟩
  left_inv i := Fin.ext (vertIdx_getElem (P e₀) i.isLt)
  right_inv v := Subtype.ext (getElem_vertIdx (by obtain ⟨_, hv⟩ := v.2; exact hv))

/-- Forward evaluation of `pathPresentingEquiv`. -/
@[simp]
theorem coe_pathPresentingEquiv_apply {α V : Type*} {G : SimpleGraph V} {E : Set α}
    (P : E → GraphPath G) (e₀ : E) (i : Fin (P e₀).verts.length) :
    (pathPresentingEquiv P e₀ i : V) = (P e₀).verts[i.1] := rfl

private lemma pathGraph_induce_Icc_connected {k : ℕ} {i' j' : Fin k} (hij : i' ≤ j') :
    ((SimpleGraph.pathGraph k).induce (Set.Icc i' j')).Connected := by
  have hi' : i' ∈ Set.Icc i' j' := left_mem_Icc.mpr hij
  have hreach : ∀ u : Set.Icc i' j',
      ((SimpleGraph.pathGraph k).induce (Set.Icc i' j')).Reachable ⟨i', hi'⟩ u := by
    have haux : ∀ (d : ℕ) (u : Set.Icc i' j'), u.1.1 - i'.1 = d →
        ((SimpleGraph.pathGraph k).induce (Set.Icc i' j')).Reachable ⟨i', hi'⟩ u := by
      intro d
      induction d with
      | zero =>
        intro u hd
        have hu_le : i'.1 ≤ u.1.1 := Fin.le_def.mp u.2.1
        have hu : u = ⟨i', hi'⟩ := Subtype.ext (Fin.ext (show u.1.1 = i'.1 by omega))
        exact hu ▸ SimpleGraph.Reachable.rfl
      | succ d ih =>
        intro u hd
        have hu_le : i'.1 ≤ u.1.1 := Fin.le_def.mp u.2.1
        have hu_lt : u.1.1 < k := u.1.isLt
        have hlt : i'.1 < u.1.1 := by omega
        let prev : Fin k := ⟨u.1.1 - 1, by omega⟩
        have hprev_mem : prev ∈ Set.Icc i' j' :=
          ⟨Fin.le_def.mpr (by dsimp [prev]; omega),
           Fin.le_def.mpr (by have := Fin.le_def.mp u.2.2; dsimp [prev]; omega)⟩
        have hadj : ((SimpleGraph.pathGraph k).induce (Set.Icc i' j')).Adj
            ⟨prev, hprev_mem⟩ u := by
          rw [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]
          left
          dsimp [prev]
          omega
        exact (ih ⟨prev, hprev_mem⟩ (by dsimp [prev]; omega)).trans hadj.reachable
    exact fun u ↦ haux (u.1.1 - i'.1) u rfl
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨⟨i', hi'⟩⟩ }

/-- Lemma 4.2 (presenting map): for any path `P e₀` in a path-circular collection `P`, the path
graph `SimpleGraph.pathGraph (P e₀).verts.length` with `pathPresentingEquiv P e₀` is an
`(e₀.1, vertexPathSet E P)`-presenting map for `pathCircularMatroid E G P`. -/
theorem pathGraph_isPresentingMap_pathCircular {α V : Type*} [Fintype V] {G : SimpleGraph V}
    {E : Set α} {P : E → GraphPath G} (hP : IsPathCircularCollection G P) (e₀ : E) :
    IsPresentingMap (pathCircularMatroid E G P) e₀.1 (vertexPathSet E P)
      (SimpleGraph.pathGraph (P e₀).verts.length) (pathPresentingEquiv P e₀) := by
  classical
  intro v₁ v₂ _
  let M := pathCircularMatroid E G P
  let F := M✶.closure (vertexPathSet E P ((P e₀).verts[v₁.1]) ∪
    vertexPathSet E P ((P e₀).verts[v₂.1]))
  let S : Set (Fin (P e₀).verts.length) := {u | vertexPathSet E P ((P e₀).verts[u.1]) ⊆ F}
  change ((SimpleGraph.pathGraph (P e₀).verts.length).induce S).Connected
  have hv₁S : v₁ ∈ S :=
    subset_union_left.trans <| M✶.subset_closure _ <| union_subset
      (by simpa [M] using vertexPathSet_subset_ground E P _)
      (by simpa [M] using vertexPathSet_subset_ground E P _)
  have hSne : S.toFinset.Nonempty := ⟨v₁, Set.mem_toFinset.mpr hv₁S⟩
  let i' := S.toFinset.min' hSne
  let j' := S.toFinset.max' hSne
  have hi'S : i' ∈ S := Set.mem_toFinset.mp (Finset.min'_mem S.toFinset hSne)
  have hj'S : j' ∈ S := Set.mem_toFinset.mp (Finset.max'_mem S.toFinset hSne)
  have hij' : i' ≤ j' := Finset.min'_le S.toFinset j' (Finset.max'_mem S.toFinset hSne)
  have hS_eq : S = Set.Icc i' j' := by
    ext u
    constructor
    · intro hu
      exact ⟨Finset.min'_le S.toFinset u (Set.mem_toFinset.mpr hu),
        Finset.le_max' S.toFinset u (Set.mem_toFinset.mpr hu)⟩
    · rintro ⟨hiu, huj⟩
      rcases eq_or_lt_of_le hiu with rfl | hiu'
      · exact hi'S
      · rcases eq_or_lt_of_le huj with rfl | huj'
        · exact hj'S
        · intro e ⟨he, hmem⟩
          rcases hP.mem_left_or_right_of_between (b := e₀) (b' := ⟨e, he⟩) hiu' huj' hmem with
            hl | hr
          · exact hi'S ⟨he, hl⟩
          · exact hj'S ⟨he, hr⟩
  rw [hS_eq]
  exact pathGraph_induce_Icc_connected hij'

/-- Lemma 4.2 (`lem: path minimal graph`): for any nonempty path `P e₀` in a path-circular
collection `P`, `SimpleGraph.pathGraph (P e₀).verts.length` is a minimal
`(e₀.1, vertexPathSet E P)`-presenting graph for `pathCircularMatroid E G P`. -/
theorem pathGraph_isMinimalPresentingGraph_pathCircular {α V : Type*} [Fintype V]
    {G : SimpleGraph V} {E : Set α} {P : E → GraphPath G}
    (hP : IsPathCircularCollection G P) (e₀ : E) (hp : (P e₀).verts ≠ []) :
    IsMinimalPresentingGraph (pathCircularMatroid E G P) e₀.1 (vertexPathSet E P)
      (SimpleGraph.pathGraph (P e₀).verts.length) := by
  have hlen : (P e₀).verts.length = ((P e₀).verts.length - 1) + 1 :=
    (Nat.sub_add_cancel (List.length_pos_of_ne_nil hp)).symm
  have htree : (SimpleGraph.pathGraph (P e₀).verts.length).IsTree := by
    rw [hlen]
    exact SimpleGraph.isTree_pathGraph_add_one _
  exact IsTree.isMinimalPresentingGraph
    (fun v ↦ by simpa using vertexPathSet_subset_ground E P v) htree
    ⟨pathPresentingEquiv P e₀, pathGraph_isPresentingMap_pathCircular hP e₀⟩

/-! ### 5. Unused-Vertex Pruning, Bonin–Kung Coloop Lemma, and Coloop Addition -/

/-- Restricting a `GraphPath G` whose vertices all lie in `U : Set V` to `G.induce U`. -/
@[expose] def GraphPath.restrictInduce {V : Type*} {G : SimpleGraph V} {U : Set V}
    (p : GraphPath G) (hU : ∀ v ∈ p.verts, v ∈ U) : GraphPath (G.induce U) where
  verts := p.verts.attach.map fun v ↦ ⟨v.1, hU v.1 v.2⟩
  nodup := by
    refine List.Nodup.map (fun a b h ↦ Subtype.ext (congrArg (Subtype.val : U → V) h)) ?_
    exact List.nodup_attach.mpr p.nodup
  isChain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.length_attach] at hi
    simp only [List.getElem_map, List.getElem_attach, SimpleGraph.induce_adj]
    exact p.adj_getElem hi

/-- Vertex list of `p.restrictInduce hU`. -/
@[simp, grind =]
theorem GraphPath.verts_restrictInduce {V : Type*} {G : SimpleGraph V} {U : Set V}
    (p : GraphPath G) (hU : ∀ v ∈ p.verts, v ∈ U) :
    (p.restrictInduce hU).verts = p.verts.attach.map fun v ↦ ⟨v.1, hU v.1 v.2⟩ := rfl

/-- Membership in `(p.restrictInduce hU).verts` coincides with membership of the underlying vertex
in `p.verts`. -/
@[grind =]
theorem GraphPath.mem_verts_restrictInduce_iff {V : Type*} {G : SimpleGraph V} {U : Set V}
    (p : GraphPath G) (hU : ∀ v ∈ p.verts, v ∈ U) (u : U) :
    u ∈ (p.restrictInduce hU).verts ↔ u.1 ∈ p.verts := by
  simp only [verts_restrictInduce, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨v, hv, hvu⟩ ↦ by cases u; cases hvu; exact hv, fun hu ↦ ⟨u.1, hu, rfl⟩⟩

/-- Restricting each path of `P` to the induced subgraph on used vertices
`{v : V | (vertexPathSet E P v).Nonempty}`. -/
@[expose] def pruneUnusedPaths {α V : Type*} {G : SimpleGraph V} {E : Set α}
    (P : E → GraphPath G) :
    E → GraphPath (G.induce {v : V | (vertexPathSet E P v).Nonempty}) :=
  fun e ↦ (P e).restrictInduce (U := {v : V | (vertexPathSet E P v).Nonempty})
    fun _ hv ↦ mem_ofPred_eq.mpr ⟨e.1, mem_vertexPathSet_iff.mpr ⟨e.2, hv⟩⟩

/-- Evaluation of `pruneUnusedPaths`. -/
@[simp]
theorem pruneUnusedPaths_apply {α V : Type*} {G : SimpleGraph V} {E : Set α}
    (P : E → GraphPath G) (e : E) :
    pruneUnusedPaths P e = (P e).restrictInduce (U := {v : V | (vertexPathSet E P v).Nonempty})
      fun _ hv ↦ mem_ofPred_eq.mpr ⟨e.1, mem_vertexPathSet_iff.mpr ⟨e.2, hv⟩⟩ := rfl

/-- The vertex-incidence set of a used vertex is unchanged after `pruneUnusedPaths`. -/
@[simp]
theorem vertexPathSet_pruneUnusedPaths {α V : Type*} {G : SimpleGraph V} {E : Set α}
    (P : E → GraphPath G) (u : {v : V | (vertexPathSet E P v).Nonempty}) :
    vertexPathSet E (pruneUnusedPaths P) u = vertexPathSet E P u.1 := by
  ext e
  simp only [mem_vertexPathSet_iff, pruneUnusedPaths_apply, GraphPath.mem_verts_restrictInduce_iff]

/-- Pruning unused vertices preserves `IsPathCircularCollection`, makes every remaining vertex
presentation set nonempty, and preserves `pathCircularMatroid`. -/
theorem isPathCircularCollection_pruneUnused {α V : Type*} [Fintype V] {E : Set α}
    {G : SimpleGraph V} {P : E → GraphPath G} (hP : IsPathCircularCollection G P)
    [Fintype {v : V | (vertexPathSet E P v).Nonempty}] :
    IsPathCircularCollection (G.induce {v : V | (vertexPathSet E P v).Nonempty})
        (pruneUnusedPaths P) ∧
      (∀ u : {v : V | (vertexPathSet E P v).Nonempty},
        (vertexPathSet E (pruneUnusedPaths P) u).Nonempty) ∧
      pathCircularMatroid E (G.induce {v : V | (vertexPathSet E P v).Nonempty})
          (pruneUnusedPaths P) = pathCircularMatroid E G P := by
  let U : Set V := {v : V | (vertexPathSet E P v).Nonempty}
  refine ⟨?_, fun u ↦ by rw [vertexPathSet_pruneUnusedPaths]; exact u.2, ?_⟩
  · intro e i hi0 hil
    have hil' : i + 1 < (P e).verts.length := by
      simpa [pruneUnusedPaths_apply, GraphPath.verts_restrictInduce] using hil
    have hdeg_orig : (G.neighborSet ((P e).verts[i]'(Nat.lt_of_succ_lt hil'))).ncard = 2 :=
      hP.neighborSet_ncard_eq_two hi0 hil'
    have hget_val : ((pruneUnusedPaths P e).verts[i]'(Nat.lt_of_succ_lt hil)).1 =
        (P e).verts[i]'(Nat.lt_of_succ_lt hil') := by
      simp [pruneUnusedPaths_apply, GraphPath.verts_restrictInduce]
    have hnb_img : Subtype.val ''
        ((G.induce U).neighborSet ((pruneUnusedPaths P e).verts[i]'(Nat.lt_of_succ_lt hil))) =
        G.neighborSet ((P e).verts[i]'(Nat.lt_of_succ_lt hil')) := by
      ext w
      simp only [mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj, hget_val,
        Subtype.exists]
      refine ⟨fun ⟨v, _, hadj, hvw⟩ ↦ hvw ▸ hadj, fun hadj ↦ ?_⟩
      have hwU : w ∈ U := by
        have hmem_pair : w ∈ ({(P e).verts[i - 1]'(by omega), (P e).verts[i + 1]'hil'} : Set V) :=
          by rw [← hP.neighborSet_getElem_eq_pair hi0 hil']; exact hadj
        rcases hmem_pair with rfl | rfl
        · exact ⟨e.1, e.2, List.getElem_mem _⟩
        · exact ⟨e.1, e.2, List.getElem_mem _⟩
      exact ⟨w, hwU, hadj, rfl⟩
    refine ⟨?_, fun e' hmem ↦ ?_⟩
    · rw [← ncard_image_of_injective _ Subtype.val_injective]
      change (Subtype.val '' ((G.induce U).neighborSet
        ((pruneUnusedPaths P e).verts[i]'(Nat.lt_of_succ_lt hil)))).ncard = 2
      rw [hnb_img, hdeg_orig]
    · rw [pruneUnusedPaths_apply, GraphPath.mem_verts_restrictInduce_iff, hget_val] at hmem
      have hne_e : (P e).verts ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hne_p : (pruneUnusedPaths P e).verts ≠ [] := List.ne_nil_of_length_pos (by omega)
      rcases hP.head_or_getLast_mem (b' := e') hi0 hil' hmem with hh | hl
      · left
        rw [pruneUnusedPaths_apply, GraphPath.mem_verts_restrictInduce_iff]
        have hhd_val : ((pruneUnusedPaths P e).verts.head hne_p).1 = (P e).verts.head hne_e := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
          simp [pruneUnusedPaths_apply, GraphPath.verts_restrictInduce]
        simpa [hhd_val] using hh
      · right
        rw [pruneUnusedPaths_apply, GraphPath.mem_verts_restrictInduce_iff]
        have hgl_val : ((pruneUnusedPaths P e).verts.getLast hne_p).1 =
            (P e).verts.getLast hne_e := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          simp [pruneUnusedPaths_apply, GraphPath.verts_restrictInduce]
        simpa [hgl_val] using hl
  · refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
    simp only [pathCircularMatroid_def, Matroid.transversalMatroid_indep_iff,
      Matroid.isPartialTransversal_def, vertexPathSet_pruneUnusedPaths]
    refine and_congr_right fun _ ↦ ⟨fun ⟨g, hg, hmem⟩ ↦
        ⟨Subtype.val ∘ g, Subtype.val_injective.comp hg, hmem⟩,
      fun ⟨g, hg, hmem⟩ ↦ ?_⟩
    refine ⟨fun x ↦ ⟨g x, ⟨x.1, hmem x⟩⟩, fun x y hxy ↦ hg (congrArg Subtype.val hxy), hmem⟩

/-- Bonin–Kung coloop lemma: if a finite matroid `M` admits a presentation `A : ι → Set α` of
nonempty sets with `M.rank < Fintype.card ι`, then `M` contains a coloop. -/
theorem exists_isColoop_of_rank_lt_card {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite]
    {A : ι → Set α} (hA : IsPresentation M A) (hne : ∀ i, (A i).Nonempty)
    (hlt : M.rank < Fintype.card ι) :
    ∃ c ∈ M.E, M.IsColoop c := by
  classical
  have hfin (i : ι) : (A i).Finite := M.set_finite _ (hA.subset_ground i)
  let U : Finset ι → Set α := fun S ↦ ⋃ j ∈ S, A j
  have hUfin (S : Finset ι) : (U S).Finite :=
    M.ground_finite.subset (iUnion₂_subset fun i _ ↦ hA.subset_ground i)
  let defect : Finset ι → ℤ := fun S ↦ (S.card : ℤ) - ((U S).ncard : ℤ)
  obtain ⟨J, -, hJmax⟩ := Finset.exists_max_image Finset.univ defect Finset.univ_nonempty
  have hno_tr : ¬ HasTransversal A := by
    rw [hA.hasTransversal_iff_rank_eq_card]
    omega
  have hpos_def : 0 < defect J := by
    rw [hasTransversal_iff_forall_finset_ncard_ge hfin] at hno_tr
    push Not at hno_tr
    obtain ⟨S₀, hS₀⟩ := hno_tr
    have hle := hJmax S₀ (Finset.mem_univ S₀)
    dsimp only [defect, U] at hle ⊢
    omega
  have hJne : J.Nonempty := by
    refine Finset.card_pos.mp ?_
    dsimp only [defect] at hpos_def
    omega
  obtain ⟨j₀, hj₀⟩ := hJne
  obtain ⟨c, hcA⟩ := hne j₀
  have hcU : c ∈ U J := mem_iUnion₂.mpr ⟨j₀, hj₀, hcA⟩
  have hcE : c ∈ M.E := hA.subset_ground j₀ hcA
  -- Matching 1: `{i // i ∉ J}` into `M.E \ U J`
  let B : {i : ι // i ∉ J} → Set α := fun i ↦ A i.1 \ U J
  have hBtr : HasTransversal B := by
    rw [hasTransversal_iff_forall_finset_ncard_ge (A := B) (fun i ↦ (hfin i.1).sdiff)]
    intro K
    let K' : Finset ι := K.image Subtype.val
    have hdisj : Disjoint J K' := Finset.disjoint_left.mpr fun x hxJ hxK ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxK
      exact y.2 hxJ
    have hKcard : K'.card = K.card := Finset.card_image_of_injective K Subtype.val_injective
    have hUunion : U (J ∪ K') = U J ∪ ⋃ i ∈ K, B i := by
      ext x
      simp only [U, B, K', mem_iUnion, Finset.mem_union, Finset.mem_image, mem_union, mem_sdiff]
      constructor
      · rintro ⟨j, hjJ | ⟨y, hyK, rfl⟩, hx⟩
        · exact Or.inl ⟨j, hjJ, hx⟩
        · by_cases hxU : ∃ j, ∃ (_ : j ∈ J), x ∈ A j
          · exact Or.inl hxU
          · exact Or.inr ⟨y, hyK, hx, hxU⟩
      · rintro (⟨j, hjJ, hx⟩ | ⟨y, hyK, hx, _⟩)
        · exact ⟨j, Or.inl hjJ, hx⟩
        · exact ⟨y.1, Or.inr ⟨y, hyK, rfl⟩, hx⟩
    have hdisjU : Disjoint (U J) (⋃ i ∈ K, B i) := disjoint_left.mpr fun x hxU hxB ↦ by
      obtain ⟨_, _, _, hnot⟩ := mem_iUnion₂.mp hxB
      exact hnot hxU
    have hBfin : (⋃ i ∈ K, B i).Finite :=
      M.ground_finite.subset (iUnion₂_subset fun i _ ↦ sdiff_subset.trans (hA.subset_ground i.1))
    have hmax := hJmax (J ∪ K') (Finset.mem_univ _)
    dsimp only [defect] at hmax
    rw [Finset.card_union_of_disjoint hdisj, hKcard, hUunion,
      ncard_union_eq hdisjU (hUfin J) hBfin] at hmax
    omega
  obtain ⟨f₁, hf₁_inj, hf₁_mem⟩ := hBtr
  -- Matching 2: `U J` into `J`
  have hU_fin_inst : Finite (U J) := (hUfin J).to_subtype
  let C : U J → Set ι := fun x ↦ {j : ι | j ∈ J ∧ x.1 ∈ A j}
  have hCtr : HasTransversal C := by
    rw [hasTransversal_iff_forall_finset_ncard_ge (A := C) (fun _ ↦ toFinite _)]
    intro X
    let N : Finset ι := Finset.univ.filter fun j ↦ j ∈ J ∧ ∃ x ∈ X, x.1 ∈ A j
    have hN_eq : (⋃ x ∈ X, C x) = (N : Set ι) := by
      ext j
      simp [C, N]
    have hN_sub : N ⊆ J := fun j hj ↦ (Finset.mem_filter.mp hj).2.1
    have hX_sub : ((X.image Subtype.val : Finset α) : Set α) ⊆ U J := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact y.2
    have hUsub : U (J \ N) ⊆ U J \ (X.image Subtype.val : Set α) := by
      intro y hy
      obtain ⟨j, hj, hyA⟩ := mem_iUnion₂.mp hy
      rw [Finset.mem_sdiff] at hj
      refine ⟨mem_iUnion₂.mpr ⟨j, hj.1, hyA⟩, fun hyX ↦ hj.2 ?_⟩
      obtain ⟨x, hxX, hxy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyX)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.1, x, hxX, hxy ▸ hyA⟩
    have hUdiff_le : (U (J \ N)).ncard ≤ (U J).ncard - X.card := by
      have h1 := ncard_le_ncard hUsub (hUfin J).sdiff
      have h2 : (U J \ (X.image Subtype.val : Set α)).ncard +
          ((X.image Subtype.val : Finset α) : Set α).ncard = (U J).ncard := by
        rw [← ncard_union_eq disjoint_sdiff_left (hUfin J).sdiff (Finset.finite_toSet _),
          sdiff_union_of_subset hX_sub]
      rw [ncard_coe_finset, Finset.card_image_of_injective X Subtype.val_injective] at h2
      omega
    have hmax := hJmax (J \ N) (Finset.mem_univ _)
    dsimp only [defect] at hmax
    rw [Finset.card_sdiff_of_subset hN_sub] at hmax
    have hNle : N.card ≤ J.card := Finset.card_le_card hN_sub
    have hXle : X.card ≤ (U J).ncard := by
      have hle := ncard_le_ncard hX_sub (hUfin J)
      rwa [ncard_coe_finset, Finset.card_image_of_injective X Subtype.val_injective] at hle
    rw [hN_eq, ncard_coe_finset]
    omega
  obtain ⟨f₂, hf₂_inj, hf₂_mem⟩ := hCtr
  -- Combine into an independent set `I₀ = U J ∪ range f₁`
  let T : Set α := range f₁
  have hTdisj : Disjoint (U J) T := disjoint_left.mpr fun x hxU ⟨i, hi⟩ ↦ (hi ▸ hf₁_mem i).2 hxU
  have hTfin : T.Finite := finite_range f₁
  have hTnc : T.ncard = Fintype.card {i : ι // i ∉ J} := by
    rw [ncard_range_of_injective hf₁_inj, Nat.card_eq_fintype_card]
  let I₀ : Set α := U J ∪ T
  have hI₀_sub : I₀ ⊆ M.E := union_subset
    (iUnion₂_subset fun i _ ↦ hA.subset_ground i)
    (range_subset_iff.mpr fun i ↦ hA.subset_ground i.1 (hf₁_mem i).1)
  have hI₀_indep : M.Indep I₀ := by
    rw [hA.indep_iff]
    refine ⟨hI₀_sub, ?_⟩
    have hpre (x : I₀) (hx : x.1 ∉ U J) : ∃ i : {i : ι // i ∉ J}, f₁ i = x.1 :=
      x.2.elim (fun h ↦ (hx h).elim) id
    let g₀ : I₀ → ι := fun x ↦
      if hx : x.1 ∈ U J then f₂ ⟨x.1, hx⟩ else (Classical.choose (hpre x hx)).1
    refine ⟨g₀, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [g₀] at hxy
      split_ifs at hxy with hx hy hy
      · exact Subtype.ext (congrArg (Subtype.val : U J → α) (hf₂_inj hxy))
      · exact ((Classical.choose (hpre y hy)).2 (hxy ▸ (hf₂_mem ⟨x.1, hx⟩).1)).elim
      · exact ((Classical.choose (hpre x hx)).2 (hxy.symm ▸ (hf₂_mem ⟨y.1, hy⟩).1)).elim
      · have hi : Classical.choose (hpre x hx) = Classical.choose (hpre y hy) := Subtype.ext hxy
        exact Subtype.ext ((Classical.choose_spec (hpre x hx)).symm.trans
          (by rw [hi, Classical.choose_spec (hpre y hy)]))
    · dsimp only [g₀]
      split_ifs with hx
      · exact (hf₂_mem ⟨x.1, hx⟩).2
      · let idx := Classical.choose (hpre x hx)
        have hspec : f₁ idx = x.1 := Classical.choose_spec (hpre x hx)
        change x.1 ∈ A idx.1
        rw [← hspec]
        exact (hf₁_mem idx).1
  have hrank_ge : (U J).ncard + Fintype.card {i : ι // i ∉ J} ≤ M.rank := by
    have hI₀_nc : I₀.ncard = (U J).ncard + Fintype.card {i : ι // i ∉ J} := by
      rw [ncard_union_eq hTdisj (hUfin J) hTfin, hTnc]
    rw [← hI₀_nc, ← hI₀_indep.rk_eq_ncard]
    exact M.rk_le_rank I₀
  -- Every base `B'` must contain `c`
  refine ⟨c, hcE, Matroid.isColoop_iff_forall_mem_isBase.mpr fun B' hB' ↦ ?_⟩
  by_contra hcB'
  obtain ⟨hB'E, g, hg_inj, hg_mem⟩ := hA.indep_iff.mp hB'.indep
  have hB'fin : B'.Finite := M.set_finite B' hB'E
  have hsplit : B'.ncard = (B' ∩ U J).ncard + (B' \ U J).ncard := by
    have hdisj_is : Disjoint (B' ∩ U J) (B' \ U J) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [← ncard_union_eq hdisj_is (hB'fin.inter_of_left _) hB'fin.sdiff, inter_union_sdiff]
  have h1 : (B' ∩ U J).ncard ≤ (U J).ncard - 1 := by
    have hsub : B' ∩ U J ⊆ U J \ {c} := fun x ⟨hxB, hxU⟩ ↦
      ⟨hxU, fun hxc ↦ hcB' (hxc ▸ hxB)⟩
    have hle := ncard_le_ncard hsub (hUfin J).sdiff
    have hdiff := ncard_sdiff_singleton_add_one hcU (hUfin J)
    omega
  have h2 : (B' \ U J).ncard ≤ Fintype.card {i : ι // i ∉ J} := by
    let g' : ↥(B' \ U J) → {i : ι // i ∉ J} := fun x ↦
      ⟨g ⟨x.1, x.2.1⟩, fun hgJ ↦ x.2.2 (mem_iUnion₂.mpr ⟨_, hgJ, hg_mem ⟨x.1, x.2.1⟩⟩)⟩
    have hg'_inj : Injective g' := fun x y hxy ↦
      Subtype.ext (congrArg (Subtype.val : B' → α) (hg_inj (congrArg Subtype.val hxy)))
    have hfin_sub : Finite ↥(B' \ U J) := hB'fin.sdiff.to_subtype
    have hle := Nat.card_le_card_of_injective g' hg'_inj
    rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hle
  have hUpos : 1 ≤ (U J).ncard := by
    have := ncard_sdiff_singleton_add_one hcU (hUfin J)
    omega
  have hB'rk : B'.ncard = M.rank := hB'.ncard_eq_rank
  omega

/-- Adding a coloop back preserves `IsPathCircularMatroid`: if `c` is a coloop of a finite matroid
`M` and `M ＼ {c}` is path-circular, then `M` is path-circular. -/
theorem IsPathCircularMatroid.of_delete_coloop {α : Type*} {M : Matroid α} [M.Finite]
    {c : α} (hc : M.IsColoop c) (hdel : IsPathCircularMatroid (M ＼ {c})) :
    IsPathCircularMatroid M := by
  classical
  obtain ⟨_, r, G, P, hP, hMdel⟩ := hdel
  have hEdel : (M ＼ {c}).E = M.E \ {c} := Matroid.delete_ground M {c}
  let G' : SimpleGraph (Option (Fin r)) :=
    { Adj := fun a b ↦ match a, b with | some u, some v => G.Adj u v | _, _ => False
      symm := ⟨fun a b h ↦ by
        rcases a with _ | u <;> rcases b with _ | v
        · exact h
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨fun a h ↦ by rcases a with _ | u <;> [exact h; exact G.loopless.irrefl u h]⟩ }
  let liftPath : GraphPath G → GraphPath G' := fun p ↦
    { verts := p.verts.map some
      nodup := p.nodup.map (Option.some_injective _)
      isChain := (List.isChain_map some).mpr (p.isChain.imp fun _ _ h ↦ h) }
  let P' : M.E → GraphPath G' := fun x ↦
    if hx : x.1 = c then GraphPath.singleton none
    else liftPath (P ⟨x.1, hEdel.symm ▸ ⟨x.2, hx⟩⟩)
  have hP'_circ : IsPathCircularCollection G' P' := by
    intro x i hi0 hil
    by_cases hx : x.1 = c
    · simp [P', hx] at hil
    · have hPx : P' x = liftPath (P ⟨x.1, hEdel.symm ▸ ⟨x.2, hx⟩⟩) := by simp [P', hx]
      have hil' : i + 1 < (P ⟨x.1, hEdel.symm ▸ ⟨x.2, hx⟩⟩).verts.length := by
        simpa [hPx, liftPath] using hil
      have hget : (P' x).verts[i]'(Nat.lt_of_succ_lt hil) =
          some ((P ⟨x.1, hEdel.symm ▸ ⟨x.2, hx⟩⟩).verts[i]'(Nat.lt_of_succ_lt hil')) := by
        simp [hPx, liftPath]
      have hnb : G'.neighborSet (some ((P ⟨x.1, hEdel.symm ▸ ⟨x.2, hx⟩⟩).verts[i]'(
          Nat.lt_of_succ_lt hil'))) =
          some '' G.neighborSet ((P ⟨x.1, hEdel.symm ▸ ⟨x.2, hx⟩⟩).verts[i]'(
            Nat.lt_of_succ_lt hil')) := by
        ext z
        rcases z with _ | v
        · simp [G']
        · simp [G']
      refine ⟨?_, fun y hmem ↦ ?_⟩
      · rw [hget, hnb, ncard_image_of_injective _ (Option.some_injective _)]
        exact hP.neighborSet_ncard_eq_two hi0 hil'
      · by_cases hy : y.1 = c
        · rw [hget] at hmem
          simp [P', hy] at hmem
        · have hPy : P' y = liftPath (P ⟨y.1, hEdel.symm ▸ ⟨y.2, hy⟩⟩) := by simp [P', hy]
          rw [hget, hPy] at hmem
          have hmem' : (P ⟨x.1, hEdel.symm ▸ ⟨x.2, hx⟩⟩).verts[i]'(Nat.lt_of_succ_lt hil') ∈
              (P ⟨y.1, hEdel.symm ▸ ⟨y.2, hy⟩⟩).verts := by
            simpa [liftPath, List.mem_map_of_injective (Option.some_injective _)] using hmem
          have hne_x : (P ⟨x.1, hEdel.symm ▸ ⟨x.2, hx⟩⟩).verts ≠ [] :=
            List.ne_nil_of_length_pos (by omega)
          rcases hP.head_or_getLast_mem (b' := ⟨y.1, hEdel.symm ▸ ⟨y.2, hy⟩⟩) hi0 hil' hmem' with
            hh | hl
          · left
            have hhd_eq : (P' x).verts.head (List.ne_nil_of_length_pos (by omega)) =
                some ((P ⟨x.1, hEdel.symm ▸ ⟨x.2, hx⟩⟩).verts.head hne_x) := by
              rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
              simp [hPx, liftPath]
            rw [hhd_eq, hPy]
            exact List.mem_map_of_mem hh
          · right
            have hgl_eq : (P' x).verts.getLast (List.ne_nil_of_length_pos (by omega)) =
                some ((P ⟨x.1, hEdel.symm ▸ ⟨x.2, hx⟩⟩).verts.getLast hne_x) := by
              rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
              simp [hPx, liftPath]
            rw [hgl_eq, hPy]
            exact List.mem_map_of_mem hl
  have hvps_none : vertexPathSet M.E P' none = {c} := by
    ext e
    simp only [mem_vertexPathSet_iff, mem_singleton_iff]
    constructor
    · rintro ⟨he, hmem⟩
      by_contra hne
      simp [P', hne, liftPath] at hmem
    · rintro rfl
      refine ⟨hc.mem_ground, ?_⟩
      simp [P']
  have hvps_some (u : Fin r) :
      vertexPathSet M.E P' (some u) = vertexPathSet (M ＼ {c}).E P u := by
    ext e
    simp only [mem_vertexPathSet_iff]
    constructor
    · rintro ⟨he, hmem⟩
      by_cases hec : e = c
      · simp [P', hec] at hmem
      · refine ⟨hEdel.symm ▸ ⟨he, hec⟩, ?_⟩
        simpa [P', hec, liftPath, List.mem_map_of_injective (Option.some_injective _)] using hmem
    · rintro ⟨he, hmem⟩
      have he' : e ∈ M.E ∧ e ≠ c := by simpa [hEdel] using he
      refine ⟨he'.1, ?_⟩
      simpa [P', he'.2, liftPath, List.mem_map_of_injective (Option.some_injective _)] using hmem
  have hM_eq : M = pathCircularMatroid M.E G' P' := by
    refine Matroid.ext_indep (by simp) fun I hIE ↦ ?_
    have hM_iff : M.Indep I ↔ (M ＼ {c}).Indep (I \ {c}) := by
      constructor
      · intro hI
        exact Matroid.delete_indep_iff.mpr ⟨hI.subset sdiff_subset, disjoint_sdiff_left⟩
      · intro hIdel
        obtain ⟨B, hB, hIB⟩ := (Matroid.delete_indep_iff.mp hIdel).1.exists_isBase_superset
        have hcB : c ∈ B := Matroid.isColoop_iff_forall_mem_isBase.mp hc hB
        refine hB.indep.subset fun x hx ↦ ?_
        by_cases hxc : x = c
        · exact hxc ▸ hcB
        · exact hIB ⟨hx, hxc⟩
    rw [hM_iff, hMdel]
    simp only [pathCircularMatroid_def, Matroid.transversalMatroid_indep_iff,
      Matroid.isPartialTransversal_def]
    have hIdiffE : I \ {c} ⊆ (M ＼ {c}).E := by
      rw [hEdel]
      exact sdiff_subset_sdiff_left hIE
    simp only [hIdiffE, hIE, true_and]
    constructor
    · rintro ⟨g, hg, hmem⟩
      let g' : I → Option (Fin r) := fun x ↦
        if hx : x.1 = c then none else some (g ⟨x.1, x.2, hx⟩)
      refine ⟨g', fun x y hxy ↦ ?_, fun x ↦ ?_⟩
      · by_cases hx : x.1 = c <;> by_cases hy : y.1 = c
        · exact Subtype.ext (hx.trans hy.symm)
        · simp [g', hx, hy] at hxy
        · simp [g', hx, hy] at hxy
        · simp only [g', hx, hy, ↓reduceDIte, Option.some.injEq] at hxy
          exact Subtype.ext (congrArg (Subtype.val : ↥(I \ {c}) → α) (hg hxy))
      · dsimp only [g']
        split_ifs with hx
        · rw [hvps_none, mem_singleton_iff]
          exact hx
        · rw [hvps_some]
          exact hmem ⟨x.1, x.2, hx⟩
    · rintro ⟨g, hg, hmem⟩
      have hne_none (x : ↥(I \ {c})) : g ⟨x.1, x.2.1⟩ ≠ none := by
        intro hgn
        have hx := hmem ⟨x.1, x.2.1⟩
        rw [hgn, hvps_none, mem_singleton_iff] at hx
        exact x.2.2 hx
      let g' : ↥(I \ {c}) → Fin r :=
        fun x ↦ Option.get _ (Option.isSome_iff_ne_none.mpr (hne_none x))
      have hsome (x : ↥(I \ {c})) : some (g' x) = g ⟨x.1, x.2.1⟩ := Option.some_get _
      refine ⟨g', fun x y hxy ↦ ?_, fun x ↦ ?_⟩
      · have hgx : g ⟨x.1, x.2.1⟩ = g ⟨y.1, y.2.1⟩ := by rw [← hsome x, ← hsome y, hxy]
        exact Subtype.ext (congrArg (Subtype.val : I → α) (hg hgx))
      · have hx := hmem ⟨x.1, x.2.1⟩
        rw [← hsome x, hvps_some] at hx
        exact hx
  exact isPathCircularMatroid_of_collection M.ground_finite G' P' hP'_circ hM_eq

end Papers.arxiv_2511_13089
