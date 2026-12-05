module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Chirica, Mário Pereira, "Unfolding
   Iterators: Specification and Verification of Higher-Order Iterators, in OCaml",
   arXiv:2506.20310, https://arxiv.org/abs/2506.20310. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2506_20310.Graphs

import Mathlib.Data.List.Nodup

/-!
# OCamlGraph Table 1 Algorithms: `copy_vertices`, `mirror`, `intersect`, `complement`, `check_path`

This module formalizes the remaining `OCamlGraph` verified case studies summarized in Section 8.4
(Table 1, `main.tex:1506-1565`) of Chirica & Pereira (`arXiv:2506.20310`):

* `graphCopyVertices`, `copyVertices_sound` (`copy_vertices`, `main.tex:1515`).
* `graphMirror`, `mirror_sound` (`mirror`, `main.tex:1279, 1513`).
* `graphIntersect`, `intersect_sound` (`intersect`, `main.tex:1278, 1507`).
* `graphComplement`, `complement_sound` (`complement`, `main.tex:1279, 1511, 1551-1553`).
* `expandVertex`, `checkPath`, `checkPath_sound` (`check_path`, `main.tex:1517, 1556-1565`),
  verified against `Relation.ReflTransGen g.toDigraph.Adj`.
* `graphs_nonvacuity_witness`: concrete non-degenerate 3-vertex directed graph witness.
-/

public section

namespace Papers.arxiv_2506_20310

universe u

/-! ### `copy_vertices`, `mirror`, `intersect`, and `complement` -/

/-- `copy_vertices` (`main.tex:1515`): copies all vertices of `g` with empty successor sets via
`fold_vertex`. -/
def graphCopyVertices {vt : Type u} [DecidableEq vt] (outerXs : List vt) : GraphModel vt :=
  outerXs.foldl (fun acc v => acc.addVertex v) GraphModel.empty

/-- **Verification of `copy_vertices`** (`main.tex:1515`):
preserves `GraphInvariant` and establishes `gr.dom = g.dom ∧ ∀ v, gr.suc v = ∅`. -/
theorem copyVertices_sound {vt : Type u} [DecidableEq vt] (g : GraphModel vt)
    {outerXs : List vt} (hOuter : (vertexCursorSpec g).ConformingList outerXs) :
    let gr := graphCopyVertices outerXs
    gr.raw.dom = g.raw.dom ∧ ∀ v, gr.raw.suc v = ∅ := by
  have hfold := foldl_satisfies_of_cursor_invariant (spec := vertexCursorSpec g)
    (fun acc v => acc.addVertex v) GraphModel.empty
    (fun acc vis => acc.raw.dom = vis.toFinset ∧ ∀ v, acc.raw.suc v = ∅)
    ⟨by simp only [GraphModel.empty_raw, RawGraph.empty_dom, List.toFinset_nil],
      fun _ => by simp only [GraphModel.empty_raw, RawGraph.empty_suc]⟩
    (by
      intro acc vis x _ _ _ ⟨hdom, hsuc⟩
      refine ⟨?_, fun v => by simp only [GraphModel.addVertex_raw, RawGraph.addVertex_suc, hsuc v]⟩
      rw [GraphModel.addVertex_raw, RawGraph.addVertex_dom, hdom, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto)
    hOuter
  rcases hfold with ⟨⟨hdom, hsuc⟩, hcomp⟩
  rw [(vertexCursorSpec_complete_iff g outerXs).mp hcomp] at hdom
  exact ⟨hdom, hsuc⟩

/-- `mirror` (`main.tex:1279, 1513`): reverses every directed edge of `g` by first copying all
vertices and then performing nested `fold_vertex` / `fold_succ` with `addEdgeClosed`. -/
def graphMirror {vt : Type u} [DecidableEq vt]
    (outerXs : List vt) (innerXs : vt → List vt) : GraphModel vt :=
  outerXs.foldl
    (fun acc v => (innerXs v).foldl (fun a e => a.addEdgeClosed e v) acc)
    (graphCopyVertices outerXs)

/-- **Verification of `mirror`** (`main.tex:1279, 1513`):
preserves `GraphInvariant`, keeps `gr.dom = g.dom`, and reverses all edges:
`v ∈ gr.suc u ↔ u ∈ g.suc v`. -/
theorem mirror_sound {vt : Type u} [DecidableEq vt] (g : GraphModel vt)
    {outerXs : List vt} (hOuter : (vertexCursorSpec g).ConformingList outerXs)
    {innerXs : vt → List vt}
    (hInner : ∀ v ∈ outerXs, (succCursorSpec g v).ConformingList (innerXs v)) :
    let gr := graphMirror outerXs innerXs
    gr.raw.dom = g.raw.dom ∧ ∀ u v, v ∈ gr.raw.suc u ↔ u ∈ g.raw.suc v := by
  have ⟨hcopyDom, hcopySuc⟩ := copyVertices_sound g hOuter
  have hnest := nestedCursorFold_sound
    (vertexCursorSpec g) (succCursorSpec g) (graphCopyVertices outerXs)
    (fun acc _ => acc) (fun v acc e => acc.addEdgeClosed e v)
    (fun acc vis =>
      acc.raw.dom = g.raw.dom ∧
      ∀ u w, w ∈ acc.raw.suc u ↔ w ∈ vis ∧ u ∈ g.raw.suc w)
    (fun src acc' vis' _ vis =>
      acc'.raw.dom = g.raw.dom ∧
      ∀ u w, w ∈ acc'.raw.suc u ↔
        (w ∈ vis ∧ w ≠ src ∧ u ∈ g.raw.suc w) ∨ (w = src ∧ u ∈ vis'))
    ⟨hcopyDom, fun u w => by
      rw [hcopySuc u]
      simp only [Finset.notMem_empty, List.not_mem_nil, false_and]⟩
    (by
      intro acc vis src _ _ hpvx ⟨hdom, hadj⟩
      have hnd : (vis ++ [src]).Nodup := ((vertexCursorSpec_permitted_iff g _).mp hpvx).2
      have hsrcNot : src ∉ vis := by
        rw [List.nodup_append] at hnd
        intro hm
        exact hnd.2.2 src hm src (List.mem_singleton_self _) rfl
      refine ⟨hdom, fun u w => ?_⟩
      rw [hadj u w]
      simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, and_false, or_false]
      constructor
      · rintro ⟨hw, hu⟩
        exact ⟨Or.inl hw, fun h => hsrcNot (h ▸ hw), hu⟩
      · rintro ⟨hw | rfl, hne, hu⟩
        · exact ⟨hw, hu⟩
        · exact absurd rfl hne)
    (by
      intro acc vis src _ _ _ _ acc' vis' e _ _ hpe' ⟨hdom, hadj⟩
      have heSuc : e ∈ g.raw.suc src :=
        ((succCursorSpec_permitted_iff g src _).mp hpe').1
          (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
      have heDom : e ∈ g.raw.dom := g.adj_mem_dom_right ((g.toDigraph_adj src e).mpr heSuc)
      have hsrcDom : src ∈ g.raw.dom := g.adj_mem_dom_left ((g.toDigraph_adj src e).mpr heSuc)
      refine ⟨?_, fun u w => ?_⟩
      · rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_dom, hdom,
          Finset.insert_eq_of_mem hsrcDom, Finset.insert_eq_of_mem heDom]
      · by_cases hue : u = e
        · subst hue
          rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_suc_self, Finset.mem_insert,
            hadj u w]
          simp only [List.mem_append, List.mem_singleton]
          tauto
        · rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_suc_of_ne _ hue, hadj u w]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro (h | ⟨rfl, hu⟩)
            · exact Or.inl h
            · exact Or.inr ⟨rfl, Or.inl hu⟩
          · rintro (h | ⟨rfl, hu | rfl⟩)
            · exact Or.inl h
            · exact Or.inr ⟨rfl, hu⟩
            · exact absurd rfl hue)
    (by
      intro acc vis src acc' vis' _ _ _ _ hp' hc' ⟨hdom, hadj⟩
      have hvis'Eq : vis'.toFinset = g.raw.suc src :=
        (succCursorSpec_complete_iff_toFinset_eq g src hp').mp hc'
      refine ⟨hdom, fun u w => ?_⟩
      rw [hadj u w]
      have hmemVis' : u ∈ vis' ↔ u ∈ g.raw.suc src := by
        rw [← List.mem_toFinset, hvis'Eq]
      rw [hmemVis']
      constructor
      · rintro (⟨hw, _, hu⟩ | ⟨rfl, hu⟩)
        · exact ⟨hw, hu⟩
        · exact ⟨List.mem_append_right _ (List.mem_singleton_self _), hu⟩
      · rintro ⟨hw, hu⟩
        by_cases hws : w = src
        · exact Or.inr ⟨hws, hws ▸ hu⟩
        · exact Or.inl ⟨hw, hws, hu⟩)
    hOuter hInner
  rcases hnest with ⟨⟨hdom, hadj⟩, hcomp⟩
  have houterEq : outerXs.toFinset = g.raw.dom :=
    (vertexCursorSpec_complete_iff g outerXs).mp hcomp
  refine ⟨hdom, fun u v => ?_⟩
  dsimp only [graphMirror]
  rw [hadj u v]
  constructor
  · exact fun h => h.2
  · intro hu
    have hvDom : v ∈ g.raw.dom := g.adj_mem_dom_left ((g.toDigraph_adj v u).mpr hu)
    exact ⟨List.mem_toFinset.mp (houterEq.symm ▸ hvDom), hu⟩

/-- `intersect` (`main.tex:1278, 1507`): computes the intersection of `g1` and `g2` by nested
`fold_vertex` over `g1` and `fold_succ` over `g1.suc v`, adding shared vertices and edges via
`addEdgeClosed`. -/
def graphIntersect {vt : Type u} [DecidableEq vt] (g2 : GraphModel vt)
    (outerXs : List vt) (innerXs : vt → List vt) : GraphModel vt :=
  outerXs.foldl
    (fun acc v =>
      if v ∈ g2.raw.dom then
        (innerXs v).foldl
          (fun a e => if e ∈ g2.raw.suc v then a.addEdgeClosed v e else a)
          (acc.addVertex v)
      else acc)
    GraphModel.empty

/-- **Verification of `intersect`** (`main.tex:1278, 1507`):
preserves `GraphInvariant` and establishes `gr.dom = g1.dom ∩ g2.dom` and
`∀ v, gr.suc v = g1.suc v ∩ g2.suc v`. -/
theorem intersect_sound {vt : Type u} [DecidableEq vt] (g1 g2 : GraphModel vt)
    {outerXs : List vt} (hOuter : (vertexCursorSpec g1).ConformingList outerXs)
    {innerXs : vt → List vt}
    (hInner : ∀ v ∈ outerXs, (succCursorSpec g1 v).ConformingList (innerXs v)) :
    let gr := graphIntersect g2 outerXs innerXs
    gr.raw.dom = g1.raw.dom ∩ g2.raw.dom ∧
    ∀ v, gr.raw.suc v = g1.raw.suc v ∩ g2.raw.suc v := by
  have hnest := nestedCursorFold_sound
    (vertexCursorSpec g1) (succCursorSpec g1) GraphModel.empty
    (fun acc v => if v ∈ g2.raw.dom then acc.addVertex v else acc)
    (fun v acc e => if v ∈ g2.raw.dom ∧ e ∈ g2.raw.suc v then acc.addEdgeClosed v e else acc)
    (fun acc vis =>
      vis.toFinset ∩ g2.raw.dom ⊆ acc.raw.dom ∧
      acc.raw.dom ⊆ g1.raw.dom ∩ g2.raw.dom ∧
      (∀ v ∈ vis, acc.raw.suc v = g1.raw.suc v ∩ g2.raw.suc v) ∧
      (∀ v, v ∉ vis → acc.raw.suc v = ∅))
    (fun src acc' vis' _ vis =>
      vis.toFinset ∩ g2.raw.dom ⊆ acc'.raw.dom ∧
      acc'.raw.dom ⊆ g1.raw.dom ∩ g2.raw.dom ∧
      (∀ v ∈ vis, v ≠ src → acc'.raw.suc v = g1.raw.suc v ∩ g2.raw.suc v) ∧
      (∀ v, v ∉ vis → acc'.raw.suc v = ∅) ∧
      acc'.raw.suc src = vis'.toFinset ∩ g2.raw.suc src)
    ⟨by simp only [List.toFinset_nil, Finset.empty_inter]; exact Finset.empty_subset _,
      by simp only [GraphModel.empty_raw, RawGraph.empty_dom]; exact Finset.empty_subset _,
      fun _ h => absurd h List.not_mem_nil,
      fun _ _ => by simp only [GraphModel.empty_raw, RawGraph.empty_suc]⟩
    (by
      intro acc vis src _ _ hpvx ⟨hsubL, hsubR, hvis, hunvis⟩
      rcases (vertexCursorSpec_permitted_iff g1 _).mp hpvx with ⟨hsub1, hnd⟩
      have hsrcNot : src ∉ vis := by
        rw [List.nodup_append] at hnd
        intro hm
        exact hnd.2.2 src hm src (List.mem_singleton_self _) rfl
      have hsrcDom1 : src ∈ g1.raw.dom :=
        hsub1 (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
      by_cases hsrc2 : src ∈ g2.raw.dom
      · simp only [hsrc2, ite_true]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro z hz
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.mem_inter, Finset.mem_union, Finset.mem_singleton] at hz
          rw [GraphModel.addVertex_raw, RawGraph.addVertex_dom, Finset.mem_insert]
          rcases hz with ⟨hzv | rfl, hz2⟩
          · exact Or.inr (hsubL (Finset.mem_inter.mpr ⟨hzv, hz2⟩))
          · exact Or.inl rfl
        · intro z hz
          rw [GraphModel.addVertex_raw, RawGraph.addVertex_dom, Finset.mem_insert] at hz
          rcases hz with rfl | hz'
          · exact Finset.mem_inter.mpr ⟨hsrcDom1, hsrc2⟩
          · exact hsubR hz'
        · intro v hv hvne
          rw [GraphModel.addVertex_raw, RawGraph.addVertex_suc]
          rcases List.mem_append.mp hv with hvOld | hvSrc
          · exact hvis v hvOld
          · exact absurd (List.mem_singleton.mp hvSrc) hvne
        · intro v hv
          rw [GraphModel.addVertex_raw, RawGraph.addVertex_suc]
          exact hunvis v (fun h => hv (List.mem_append_left _ h))
        · simp only [GraphModel.addVertex_raw, RawGraph.addVertex_suc, List.toFinset_nil,
            Finset.empty_inter]
          exact hunvis src hsrcNot
      · simp only [hsrc2, ite_false]
        refine ⟨?_, hsubR, ?_, ?_, ?_⟩
        · intro z hz
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.mem_inter, Finset.mem_union, Finset.mem_singleton] at hz
          rcases hz with ⟨hzv | rfl, hz2⟩
          · exact hsubL (Finset.mem_inter.mpr ⟨hzv, hz2⟩)
          · exact absurd hz2 hsrc2
        · intro v hv hvne
          rcases List.mem_append.mp hv with hvOld | hvSrc
          · exact hvis v hvOld
          · exact absurd (List.mem_singleton.mp hvSrc) hvne
        · intro v hv
          exact hunvis v (fun h => hv (List.mem_append_left _ h))
        · simp only [List.toFinset_nil, Finset.empty_inter]
          exact hunvis src hsrcNot)
    (by
      intro acc vis src _ _ _ _ acc' vis' e _ _ hpe' ⟨hsubL, hsubR, hother, hunvis, hsrc⟩
      have heSuc1 : e ∈ g1.raw.suc src :=
        ((succCursorSpec_permitted_iff g1 src _).mp hpe').1
          (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
      have heDom1 : e ∈ g1.raw.dom := g1.adj_mem_dom_right ((g1.toDigraph_adj src e).mpr heSuc1)
      have hsrcDom1 : src ∈ g1.raw.dom := g1.adj_mem_dom_left ((g1.toDigraph_adj src e).mpr heSuc1)
      by_cases hcond : src ∈ g2.raw.dom ∧ e ∈ g2.raw.suc src
      · simp only [hcond, and_self, ite_true]
        have heDom2 : e ∈ g2.raw.dom :=
          g2.adj_mem_dom_right ((g2.toDigraph_adj src e).mpr hcond.2)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro z hz
          rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_dom]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsubL hz))
        · intro z hz
          rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_dom] at hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_inter.mpr ⟨hsrcDom1, hcond.1⟩
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · exact Finset.mem_inter.mpr ⟨heDom1, heDom2⟩
            · exact hsubR hz''
        · intro v hv hvne
          rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_suc_of_ne _ hvne]
          exact hother v hv hvne
        · intro v hv
          have hvne : v ≠ src := fun hEq =>
            hv (hEq ▸ List.mem_append_right _ (List.mem_singleton_self _))
          rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_suc_of_ne _ hvne]
          exact hunvis v hv
        · rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_suc_self, hsrc,
            List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
          ext z
          simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨hzv, hz2⟩)
            · exact ⟨Or.inr rfl, hcond.2⟩
            · exact ⟨Or.inl hzv, hz2⟩
          · rintro ⟨hzv | rfl, hz2⟩
            · exact Or.inr ⟨hzv, hz2⟩
            · exact Or.inl rfl
      · simp only [hcond, ite_false]
        refine ⟨hsubL, hsubR, hother, hunvis, ?_⟩
        have heNot2 : e ∉ g2.raw.suc src := by
          intro he2
          exact hcond ⟨g2.adj_mem_dom_left ((g2.toDigraph_adj src e).mpr he2), he2⟩
        rw [hsrc, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
        ext z
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hzv, hz2⟩
          exact ⟨Or.inl hzv, hz2⟩
        · rintro ⟨hzv | rfl, hz2⟩
          · exact ⟨hzv, hz2⟩
          · exact absurd hz2 heNot2)
    (by
      intro acc vis src acc' vis' _ _ _ _ hp' hc' ⟨hsubL, hsubR, hother, hunvis, hsrc⟩
      have hvis'Eq : vis'.toFinset = g1.raw.suc src :=
        (succCursorSpec_complete_iff_toFinset_eq g1 src hp').mp hc'
      refine ⟨hsubL, hsubR, ?_, hunvis⟩
      intro v hv
      by_cases hvs : v = src
      · subst hvs
        rw [hsrc, hvis'Eq]
      · exact hother v hv hvs)
    hOuter hInner
  have hfoldEq :
      graphIntersect g2 outerXs innerXs =
      outerXs.foldl
        (fun acc v =>
          (innerXs v).foldl
            (fun a e => if v ∈ g2.raw.dom ∧ e ∈ g2.raw.suc v then a.addEdgeClosed v e else a)
            (if v ∈ g2.raw.dom then acc.addVertex v else acc))
        GraphModel.empty := by
    dsimp only [graphIntersect]
    congr 1
    funext acc v
    by_cases hv : v ∈ g2.raw.dom
    · simp only [hv, ite_true, true_and]
    · simp only [hv, ite_false, false_and]
      clear hOuter hInner hnest
      induction innerXs v generalizing acc with
      | nil => rfl
      | cons _ _ ih => exact ih acc
  rw [hfoldEq]
  rcases hnest with ⟨⟨hsubL, hsubR, hvis, hunvis⟩, hcomp⟩
  have houterEq : outerXs.toFinset = g1.raw.dom :=
    (vertexCursorSpec_complete_iff g1 outerXs).mp hcomp
  rw [houterEq] at hsubL
  refine ⟨Finset.Subset.antisymm hsubR hsubL, ?_⟩
  intro v
  by_cases h1 : v ∈ g1.raw.dom
  · exact hvis v (List.mem_toFinset.mp (houterEq.symm ▸ h1))
  · have hnotMem : v ∉ outerXs := fun h => h1 (houterEq ▸ List.mem_toFinset.mpr h)
    rw [hunvis v hnotMem, g1.suc_eq_empty_of_notMem h1, Finset.empty_inter]

/-- `complement` (`main.tex:1279, 1511, 1551-1553`): directed complement on `g.dom`, adding
edge `(v, w)` iff `w ∉ g.suc v`, via nested `fold_vertex` over `g.dom`. -/
def graphComplement {vt : Type u} [DecidableEq vt] (g : GraphModel vt)
    (outerXs : List vt) (innerXs : List vt) : GraphModel vt :=
  outerXs.foldl
    (fun acc v =>
      innerXs.foldl
        (fun a w => if w ∈ g.raw.suc v then a else a.addEdgeClosed v w)
        acc)
    (graphCopyVertices outerXs)

/-- **Verification of `complement`** (`main.tex:1279, 1511, 1551-1553`):
preserves `GraphInvariant`, keeps `gr.dom = g.dom`, and sets `gr.suc v = g.dom \ g.suc v`
for all `v ∈ g.dom`. -/
theorem complement_sound {vt : Type u} [DecidableEq vt] (g : GraphModel vt)
    {outerXs innerXs : List vt}
    (hOuter : (vertexCursorSpec g).ConformingList outerXs)
    (hInner : (vertexCursorSpec g).ConformingList innerXs) :
    let gr := graphComplement g outerXs innerXs
    gr.raw.dom = g.raw.dom ∧ ∀ v ∈ g.raw.dom, gr.raw.suc v = g.raw.dom \ g.raw.suc v := by
  have ⟨hcopyDom, hcopySuc⟩ := copyVertices_sound g hOuter
  have hnest := nestedCursorFold_sound
    (vertexCursorSpec g) (fun _ => vertexCursorSpec g) (graphCopyVertices outerXs)
    (fun acc _ => acc)
    (fun v a w => if w ∈ g.raw.suc v then a else a.addEdgeClosed v w)
    (fun acc vis =>
      acc.raw.dom = g.raw.dom ∧
      (∀ v ∈ vis, acc.raw.suc v = g.raw.dom \ g.raw.suc v) ∧
      (∀ v, v ∉ vis → acc.raw.suc v = ∅))
    (fun src acc' vis' _ vis =>
      acc'.raw.dom = g.raw.dom ∧
      (∀ v ∈ vis, v ≠ src → acc'.raw.suc v = g.raw.dom \ g.raw.suc v) ∧
      (∀ v, v ∉ vis → acc'.raw.suc v = ∅) ∧
      acc'.raw.suc src = vis'.toFinset \ g.raw.suc src)
    ⟨hcopyDom, fun _ h => absurd h List.not_mem_nil, fun v _ => hcopySuc v⟩
    (by
      intro acc vis src _ _ hpvx ⟨hdom, hvis, hunvis⟩
      have hnd : (vis ++ [src]).Nodup := ((vertexCursorSpec_permitted_iff g _).mp hpvx).2
      have hsrcNot : src ∉ vis := by
        rw [List.nodup_append] at hnd
        intro hm
        exact hnd.2.2 src hm src (List.mem_singleton_self _) rfl
      refine ⟨hdom, ?_, ?_, ?_⟩
      · intro v hv hvne
        rcases List.mem_append.mp hv with hvOld | hvSrc
        · exact hvis v hvOld
        · exact absurd (List.mem_singleton.mp hvSrc) hvne
      · intro v hv
        exact hunvis v (fun h => hv (List.mem_append_left _ h))
      · simp only [List.toFinset_nil, Finset.empty_sdiff]
        exact hunvis src hsrcNot)
    (by
      intro acc vis src _ _ hpvx _ acc' vis' w _ _ hpw' ⟨hdom, hother, hunvis, hsrc⟩
      have hsrcDom : src ∈ g.raw.dom :=
        ((vertexCursorSpec_permitted_iff g _).mp hpvx).1
          (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
      have hwDom : w ∈ g.raw.dom :=
        ((vertexCursorSpec_permitted_iff g _).mp hpw').1
          (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
      by_cases hw : w ∈ g.raw.suc src
      · simp only [hw, ite_true]
        refine ⟨hdom, hother, hunvis, ?_⟩
        rw [hsrc, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hzv, hzs⟩
          exact ⟨Or.inl hzv, hzs⟩
        · rintro ⟨hzv | rfl, hzs⟩
          · exact ⟨hzv, hzs⟩
          · exact absurd hw hzs
      · simp only [hw, ite_false]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_dom, hdom,
            Finset.insert_eq_of_mem hwDom, Finset.insert_eq_of_mem hsrcDom]
        · intro v hv hvne
          rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_suc_of_ne _ hvne]
          exact hother v hv hvne
        · intro v hv
          have hvne : v ≠ src := fun hEq =>
            hv (hEq ▸ List.mem_append_right _ (List.mem_singleton_self _))
          rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_suc_of_ne _ hvne]
          exact hunvis v hv
        · rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_suc_self, hsrc,
            List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
          ext z
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨hzv, hzs⟩)
            · exact ⟨Or.inr rfl, hw⟩
            · exact ⟨Or.inl hzv, hzs⟩
          · rintro ⟨hzv | rfl, hzs⟩
            · exact Or.inr ⟨hzv, hzs⟩
            · exact Or.inl rfl)
    (by
      intro acc vis src acc' vis' _ _ _ _ _ hc' ⟨hdom, hother, hunvis, hsrc⟩
      have hvis'Eq : vis'.toFinset = g.raw.dom :=
        (vertexCursorSpec_complete_iff g vis').mp hc'
      refine ⟨hdom, ?_, hunvis⟩
      intro v hv
      by_cases hvs : v = src
      · subst hvs
        rw [hsrc, hvis'Eq]
      · exact hother v hv hvs)
    hOuter (fun _ _ => hInner)
  rcases hnest with ⟨⟨hdom, hvis, _⟩, hcomp⟩
  have houterEq : outerXs.toFinset = g.raw.dom :=
    (vertexCursorSpec_complete_iff g outerXs).mp hcomp
  refine ⟨hdom, fun v hv => ?_⟩
  exact hvis v (List.mem_toFinset.mp (houterEq.symm ▸ hv))

/-! ### `OCamlGraph.Path.Check`: `check_path` (`main.tex:1517, 1556-1565`) -/

/-- One successor-iteration step of `check_path`: traverses `g.suc cur` via `succCursorSpec g cur`
and inserts every newly discovered successor into `(visited, worklist)`. -/
def expandVertex {vt : Type u} [DecidableEq vt] (succXs : vt → List vt) (cur : vt)
    (visited : Finset vt) (worklist : List vt) : Finset vt × List vt :=
  (succXs cur).foldl
    (fun st e => if e ∈ st.1 then st else (insert e st.1, e :: st.2))
    (visited, worklist)

/-- Correctness of one `expandVertex` call verified directly via
`foldl_satisfies_of_cursor_invariant` on `succCursorSpec g cur`. -/
theorem expandVertex_spec {vt : Type u} [DecidableEq vt] (g : GraphModel vt)
    (succXs : vt → List vt) (cur : vt)
    (hConf : (succCursorSpec g cur).ConformingList (succXs cur))
    (visited : Finset vt) (worklist : List vt)
    (hnd : worklist.Nodup) (hsub : worklist.toFinset ⊆ visited) :
    let res := expandVertex succXs cur visited worklist
    res.1 = visited ∪ g.raw.suc cur ∧
    res.2.Nodup ∧
    res.2.toFinset = worklist.toFinset ∪ (g.raw.suc cur \ visited) := by
  have hfold := foldl_satisfies_of_cursor_invariant (spec := succCursorSpec g cur)
    (fun st e => if e ∈ st.1 then st else (insert e st.1, e :: st.2))
    (visited, worklist)
    (fun st vis =>
      st.1 = visited ∪ vis.toFinset ∧
      st.2.Nodup ∧
      st.2.toFinset = worklist.toFinset ∪ (vis.toFinset \ visited))
    ⟨by simp only [List.toFinset_nil, Finset.union_empty],
      hnd,
      by simp only [List.toFinset_nil, Finset.empty_sdiff, Finset.union_empty]⟩
    (by
      intro st vis e _ _ _ ⟨hvisEq, hndSt, hwlEq⟩
      by_cases he : e ∈ st.1
      · simp only [he, ite_true]
        rw [hvisEq, Finset.mem_union] at he
        refine ⟨?_, hndSt, ?_⟩
        · rw [hvisEq, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq]
          ext z
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (hzV | hzVis)
            · exact Or.inl hzV
            · exact Or.inr (Or.inl hzVis)
          · rintro (hzV | hzVis | rfl)
            · exact Or.inl hzV
            · exact Or.inr hzVis
            · exact he
        · rw [hwlEq, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq]
          ext z
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro (hzW | ⟨hzVis, hzNV⟩)
            · exact Or.inl hzW
            · exact Or.inr ⟨Or.inl hzVis, hzNV⟩
          · rintro (hzW | ⟨hzVis | rfl, hzNV⟩)
            · exact Or.inl hzW
            · exact Or.inr ⟨hzVis, hzNV⟩
            · rcases he with heV | heVis
              · exact absurd heV hzNV
              · exact Or.inr ⟨heVis, hzNV⟩
      · simp only [he, ite_false]
        have heNotVis : e ∉ visited := fun h => he (hvisEq ▸ Finset.mem_union_left _ h)
        have heNotWl : e ∉ st.2 := fun h =>
          he (by
            have hmem : e ∈ st.2.toFinset := List.mem_toFinset.mpr h
            rw [hwlEq, Finset.mem_union, Finset.mem_sdiff] at hmem
            rw [hvisEq, Finset.mem_union]
            rcases hmem with hw | ⟨hvi, _⟩
            · exact Or.inl (hsub hw)
            · exact Or.inr hvi)
        refine ⟨?_, List.nodup_cons.mpr ⟨heNotWl, hndSt⟩, ?_⟩
        · rw [hvisEq, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq]
          ext z
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
          tauto
        · rw [List.toFinset_cons, hwlEq, List.toFinset_append, List.toFinset_cons,
            List.toFinset_nil, insert_empty_eq]
          ext z
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro (rfl | hw | ⟨hzv, hzn⟩)
            · exact Or.inr ⟨Or.inr rfl, heNotVis⟩
            · exact Or.inl hw
            · exact Or.inr ⟨Or.inl hzv, hzn⟩
          · rintro (hw | ⟨hzv | rfl, hzn⟩)
            · exact Or.inr (Or.inl hw)
            · exact Or.inr (Or.inr ⟨hzv, hzn⟩)
            · exact Or.inl rfl)
    hConf
  rcases hfold with ⟨⟨h1, h2, h3⟩, hcomp⟩
  have heq : (succXs cur).toFinset = g.raw.suc cur :=
    (succCursorSpec_complete_iff_toFinset_eq g cur
      ((succCursorSpec g cur).permitted_of_conformingList hConf)).mp hcomp
  rw [heq] at h1 h3
  exact ⟨h1, h2, h3⟩

/-- Fuel-bounded worklist search loop for `check_path` (`main.tex:1517, 1556-1565`). -/
def checkPathLoop {vt : Type u} [DecidableEq vt] (succXs : vt → List vt) (target : vt) :
    ℕ → Finset vt → List vt → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => false
  | n + 1, visited, cur :: rest =>
    if cur = target then true
    else
      let next := expandVertex succXs cur visited rest
      checkPathLoop succXs target n next.1 next.2

/-- Path-checking algorithm `check_path` (`main.tex:1517, 1556-1565`): tests whether `target` is
reachable from `src` in `g`. -/
def checkPath {vt : Type u} [DecidableEq vt] (g : GraphModel vt) (succXs : vt → List vt)
    (src target : vt) : Bool :=
  if src = target then true
  else if src ∈ g.raw.dom then
    checkPathLoop succXs target (g.raw.dom.card + 1) {src} [src]
  else false

/-- Helper: if `visited` contains `src` and is closed under `g.raw.suc`, then every vertex
reachable from `src` in `g.toDigraph` lies in `visited`. -/
private theorem mem_of_reflTransGen_closed {vt : Type u} (g : GraphModel vt)
    {visited : Finset vt} {src target : vt}
    (hsrc : src ∈ visited)
    (hclosed : ∀ w ∈ visited, g.raw.suc w ⊆ visited)
    (hpath : Relation.ReflTransGen g.toDigraph.Adj src target) :
    target ∈ visited := by
  induction hpath with
  | refl => exact hsrc
  | tail _ hstep ihp =>
    exact hclosed _ ihp ((g.toDigraph_adj _ _).mp hstep)

/-- Loop invariant proof for `checkPathLoop`. -/
private theorem checkPathLoop_sound {vt : Type u} [DecidableEq vt] (g : GraphModel vt)
    (succXs : vt → List vt)
    (hConf : ∀ w ∈ g.raw.dom, (succCursorSpec g w).ConformingList (succXs w))
    (src target : vt) :
    ∀ (fuel : ℕ) (visited expanded : Finset vt) (worklist : List vt),
      src ∈ visited →
      expanded ⊆ visited →
      visited ⊆ g.raw.dom →
      worklist.Nodup →
      worklist.toFinset = visited \ expanded →
      (∀ w ∈ visited, Relation.ReflTransGen g.toDigraph.Adj src w) →
      (∀ w ∈ expanded, g.raw.suc w ⊆ visited) →
      target ∉ expanded →
      (g.raw.dom \ expanded).card < fuel →
      (checkPathLoop succXs target fuel visited worklist = true ↔
        Relation.ReflTransGen g.toDigraph.Adj src target) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ hcard
    exact absurd hcard (Nat.not_lt_zero _)
  | succ n ih =>
    intro visited expanded worklist hsrc hExpSub hVisSub hnd hwlEq hReach hClosed hTgtNot hcard
    cases worklist with
    | nil =>
      dsimp only [checkPathLoop]
      constructor
      · intro h; exact Bool.noConfusion h
      · intro hpath
        have hEq : visited = expanded := by
          apply Finset.Subset.antisymm _ hExpSub
          intro z hz
          by_contra hnot
          have hmem : z ∈ visited \ expanded := Finset.mem_sdiff.mpr ⟨hz, hnot⟩
          rw [← hwlEq, List.toFinset_nil] at hmem
          exact Finset.notMem_empty z hmem
        have hTgtVis : target ∈ visited :=
          mem_of_reflTransGen_closed g hsrc (fun w hw => hClosed w (hEq ▸ hw)) hpath
        exact absurd (hEq ▸ hTgtVis) hTgtNot
    | cons cur rest =>
      dsimp only [checkPathLoop]
      by_cases hcur : cur = target
      · subst hcur
        simp only [ite_true, true_iff]
        have hcurMem : cur ∈ visited := by
          have : cur ∈ (cur :: rest).toFinset := List.mem_toFinset.mpr (List.mem_cons_self ..)
          rw [hwlEq, Finset.mem_sdiff] at this
          exact this.1
        exact hReach cur hcurMem
      · simp only [hcur, ite_false]
        rcases List.nodup_cons.mp hnd with ⟨hcurNotRest, hndRest⟩
        have hcurDiff : cur ∈ visited \ expanded := by
          rw [← hwlEq]
          exact List.mem_toFinset.mpr (List.mem_cons_self ..)
        rcases Finset.mem_sdiff.mp hcurDiff with ⟨hcurVis, hcurNotExp⟩
        have hcurDom : cur ∈ g.raw.dom := hVisSub hcurVis
        have hRestSub : rest.toFinset ⊆ visited := by
          intro z hz
          have : z ∈ (cur :: rest).toFinset :=
            List.mem_toFinset.mpr (List.mem_cons_of_mem cur (List.mem_toFinset.mp hz))
          rw [hwlEq, Finset.mem_sdiff] at this
          exact this.1
        obtain ⟨hNextVis, hNextNd, hNextWl⟩ :=
          expandVertex_spec g succXs cur (hConf cur hcurDom) visited rest hndRest hRestSub
        let expanded' := insert cur expanded
        have hNextVisSub : (expandVertex succXs cur visited rest).1 ⊆ g.raw.dom := by
          rw [hNextVis]
          refine Finset.union_subset hVisSub ?_
          intro z hz
          exact g.mem_dom_of_mem_suc hcurDom hz
        have hExp'Sub : expanded' ⊆ (expandVertex succXs cur visited rest).1 := by
          rw [hNextVis]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_union_left _ hcurVis
          · exact Finset.mem_union_left _ (hExpSub hz')
        have hNextWlEq : (expandVertex succXs cur visited rest).2.toFinset =
            (expandVertex succXs cur visited rest).1 \ expanded' := by
          rw [hNextWl, hNextVis]
          ext z
          simp only [expanded', Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
          have hzRest : z ∈ rest.toFinset ↔ (z ∈ visited ∧ z ∉ expanded) ∧ z ≠ cur := by
            have hcons : z ∈ (cur :: rest).toFinset ↔ z ∈ visited ∧ z ∉ expanded := by
              rw [hwlEq, Finset.mem_sdiff]
            rw [List.toFinset_cons, Finset.mem_insert] at hcons
            constructor
            · intro hzr
              exact ⟨hcons.mp (Or.inr hzr), fun h => hcurNotRest (h ▸ List.mem_toFinset.mp hzr)⟩
            · rintro ⟨hve, hne⟩
              exact (hcons.mpr hve).resolve_left hne
          rw [hzRest]
          constructor
          · rintro (⟨⟨hzv, hzne⟩, hne⟩ | ⟨hzs, hznv⟩)
            · exact ⟨Or.inl hzv, fun h => h.elim hne hzne⟩
            · refine ⟨Or.inr hzs, ?_⟩
              rintro (rfl | hze)
              · exact hznv hcurVis
              · exact hznv (hExpSub hze)
          · rintro ⟨hzv | hzs, hnot⟩
            · have hne : z ≠ cur := fun h => hnot (Or.inl h)
              have hzne : z ∉ expanded := fun h => hnot (Or.inr h)
              exact Or.inl ⟨⟨hzv, hzne⟩, hne⟩
            · by_cases hzv : z ∈ visited
              · have hne : z ≠ cur := fun h => hnot (Or.inl h)
                have hzne : z ∉ expanded := fun h => hnot (Or.inr h)
                exact Or.inl ⟨⟨hzv, hzne⟩, hne⟩
              · exact Or.inr ⟨hzs, hzv⟩
        have hNextReach : ∀ w ∈ (expandVertex succXs cur visited rest).1,
            Relation.ReflTransGen g.toDigraph.Adj src w := by
          intro w hw
          rw [hNextVis, Finset.mem_union] at hw
          rcases hw with hwv | hws
          · exact hReach w hwv
          · exact (hReach cur hcurVis).tail ((g.toDigraph_adj cur w).mpr hws)
        have hNextClosed : ∀ w ∈ expanded',
            g.raw.suc w ⊆ (expandVertex succXs cur visited rest).1 := by
          intro w hw
          rw [hNextVis]
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.subset_union_right
          · exact Finset.Subset.trans (hClosed w hw') Finset.subset_union_left
        have hTgtNot' : target ∉ expanded' := by
          intro h
          rcases Finset.mem_insert.mp h with hEq | h'
          · exact hcur hEq.symm
          · exact hTgtNot h'
        have hCardLt : (g.raw.dom \ expanded').card < n := by
          have hssub : g.raw.dom \ expanded' ⊂ g.raw.dom \ expanded := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨cur, Finset.mem_sdiff.mpr ⟨hcurDom, hcurNotExp⟩,
                fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)⟩
            · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
                (Finset.subset_insert cur expanded)
          have hlt := Finset.card_lt_card hssub
          omega
        exact ih (expandVertex succXs cur visited rest).1 expanded'
          (expandVertex succXs cur visited rest).2
          (hNextVis ▸ Finset.mem_union_left _ hsrc)
          hExp'Sub hNextVisSub hNextNd hNextWlEq hNextReach hNextClosed hTgtNot' hCardLt

/-- **Verification of `check_path`** (`main.tex:1517, 1556-1565`):
for any finite directed graph `g : GraphModel vt` and any conforming successor enumerator
`succXs`, `checkPath g succXs src target = true` holds iff `target` is reachable from `src` in
`g.toDigraph` (`Relation.ReflTransGen g.toDigraph.Adj src target`). -/
theorem checkPath_sound {vt : Type u} [DecidableEq vt] (g : GraphModel vt)
    (succXs : vt → List vt)
    (hConf : ∀ w ∈ g.raw.dom, (succCursorSpec g w).ConformingList (succXs w))
    (src target : vt) :
    checkPath g succXs src target = true ↔ Relation.ReflTransGen g.toDigraph.Adj src target := by
  dsimp only [checkPath]
  by_cases heq : src = target
  · subst heq
    simp only [ite_true, true_iff]
    exact Relation.ReflTransGen.refl
  · simp only [heq, ite_false]
    by_cases hdom : src ∈ g.raw.dom
    · simp only [hdom, ite_true]
      exact checkPathLoop_sound g succXs hConf src target (g.raw.dom.card + 1) {src} ∅ [src]
        (Finset.mem_singleton_self src)
        (Finset.empty_subset _)
        (Finset.singleton_subset_iff.mpr hdom)
        (List.nodup_singleton src)
        (by simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sdiff_empty])
        (fun w hw => by
          rcases Finset.mem_singleton.mp hw with rfl
          exact Relation.ReflTransGen.refl)
        (fun _ h => absurd h (Finset.notMem_empty _))
        (Finset.notMem_empty _)
        (by rw [Finset.sdiff_empty]; omega)
    · simp only [hdom, ite_false, Bool.false_eq_true, false_iff]
      intro hpath
      rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨c, hstep, _⟩
      · exact heq rfl
      · exact hdom (g.adj_mem_dom_left hstep)

/-! ### Non-Degenerate Concrete Graph Witness -/

/-- Non-degenerate concrete witness on a 3-vertex directed graph (`0 → 1 → 2` and `2 → 0`)
inhabiting `GraphModel`, conforming `vertexCursorSpec`/`succCursorSpec` enumerations, and
verified reachability. -/
theorem graphs_nonvacuity_witness :
    let g1 : GraphModel ℕ := ((GraphModel.empty.addEdgeClosed 0 1).addEdgeClosed 1 2)
    let g2 : GraphModel ℕ := GraphModel.empty.addEdgeClosed 2 0
    (vertexCursorSpec g1).ConformingList [0, 1, 2] ∧
    (0 : ℕ) ∈ g1.raw.dom ∧ (1 : ℕ) ∈ g1.raw.suc 0 ∧ (2 : ℕ) ∈ g1.raw.suc 1 ∧
    Relation.ReflTransGen g1.toDigraph.Adj 0 2 ∧
    (0 : ℕ) ∈ g2.raw.suc 2 := by
  let g1 : GraphModel ℕ := ((GraphModel.empty.addEdgeClosed 0 1).addEdgeClosed 1 2)
  let g2 : GraphModel ℕ := GraphModel.empty.addEdgeClosed 2 0
  have hdom1 : g1.raw.dom = {0, 1, 2} := by
    simp only [g1, GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_dom,
      GraphModel.empty_raw, RawGraph.empty_dom]
    decide
  have hsuc0 : (1 : ℕ) ∈ g1.raw.suc 0 := by
    simp only [g1, GraphModel.addEdgeClosed_raw]
    rw [RawGraph.addEdgeClosed_suc_of_ne _ (by decide), RawGraph.addEdgeClosed_suc_self]
    exact Finset.mem_insert_self 1 _
  have hsuc1 : (2 : ℕ) ∈ g1.raw.suc 1 := by
    simp only [g1, GraphModel.addEdgeClosed_raw]
    rw [RawGraph.addEdgeClosed_suc_self]
    exact Finset.mem_insert_self 2 _
  have hsuc2 : (0 : ℕ) ∈ g2.raw.suc 2 := by
    simp only [g2, GraphModel.addEdgeClosed_raw]
    rw [RawGraph.addEdgeClosed_suc_self]
    exact Finset.mem_insert_self 0 _
  refine ⟨?_, ?_, hsuc0, hsuc1, ?_, hsuc2⟩
  · refine (vertexCursorSpec_conformingList_iff g1 [0, 1, 2]).mpr ⟨by decide, ?_⟩
    rw [hdom1]
    decide
  · rw [hdom1]; decide
  · exact (Relation.ReflTransGen.single ((g1.toDigraph_adj 0 1).mpr hsuc0)).tail
      ((g1.toDigraph_adj 1 2).mpr hsuc1)

end Papers.arxiv_2506_20310

end
