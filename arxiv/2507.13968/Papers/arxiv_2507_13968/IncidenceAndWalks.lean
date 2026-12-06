module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodolfo E. Maza, "Continuity of Functions
   on Bare Representation of Graphs under Star Topology", arXiv:2507.13968 (v1),
   https://arxiv.org/abs/2507.13968. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13968.Coloring
public import Papers.arxiv_2507_13968.Factorization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases

/-!
# Incidence Maps, Vertex-Identification Boundaries, and Closed Walks

This module formalizes concrete counterexamples, sharp characterizations, and concrete
non-degenerate witnesses complementing Sections 4 and 5 of Rodolfo E. Maza, *Continuity of
Functions on Bare Representation of Graphs under Star Topology* (`arXiv:2507.13968v1`) under
standard Lean axioms:

1. **Open-star preimage boundary (`Main.tex`, Example 4.1, line 427)**: `p3ToK2Hom` and
   `exists_hom_preimage_openStar_ne` show that for a non-injective graph homomorphism `f : G →g H`,
   the preimage `(homBareMap f) ⁻¹' openStar H (f x)` can strictly contain `openStar G x`.
2. **Non-edge vertex-identification vs. edge contraction (`Main.tex`, line 584)**:
   `vertexIdHomOfNotAdj`, `vertexIdBareMap_eq_homBareMap_of_not_adj`,
   `isFaithfulIncidenceMap_vertexIdBareMap_of_not_adj`, `not_isEdgeMap_vertexIdBareMap_of_adj`,
   and `not_exists_hom_vertexIdBareMap_of_adj` separate identifying non-adjacent vertices (which
   induces a graph homomorphism and a faithful incidence map) from contracting an edge (which
   collapses an edge to a vertex).
3. **Chinese Postman cycle-surjection boundary and sharp repair (`Main.tex`, Section 5.1, lines
   863, 866)**: `c6ToK4DanglingMap` gives a surjective incidence map `BareRep (cycleGraph 6) →
   BareRep (completeGraph (Fin 4))`, whereas `eight_le_length_closedWalk_completeGraph_fin4` and
   `exists_closedWalk_completeGraph_fin4_length_eight` prove that every edge-covering closed walk in
   `K_4` has length at least `8` (attained by an explicit closed walk of length `8`). Requiring
   `IsVertexMap` and `CollapsesMonoEdges` yields the sharp theorem
   `exists_closedWalk_le_of_continuous_surjective_collapsesMonoEdges`.
4. **Concrete witnesses and Theorem 4.18 Part 2 faithfulness boundary**:
   `isVertexIdSeq_fig2Graph_pathGraph4`, `exists_isContractionMap_fig3SevenGraph`,
   `isSubdivision_subdivideEdge_k2`, and
   `not_exists_faithfulIncidence_contraction_factor_danglingVertexMapK3`.
-/

public section

namespace Papers.arxiv_2507_13968

/-! ### Part 1: Example 4.1 Open-Star Preimage Counterexample -/

section OpenStarPreimage

/-- Graph homomorphism `p3ExampleGraph →g SimpleGraph.completeGraph (Fin 2)` sending `0 ↦ 0`
and both leaves `1, 2 ↦ 1`. -/
@[nolint defsWithUnderscore]
def p3ToK2Hom : p3ExampleGraph →g SimpleGraph.completeGraph (Fin 2) where
  toFun := ![0, 1, 1]
  map_rel' {u v} huv := by
    fin_cases u <;> fin_cases v <;> revert huv <;> decide

/-- Definitional unfolding of `p3ToK2Hom`. -/
lemma p3ToK2Hom_def : ⇑p3ToK2Hom = (![0, 1, 1] : Fin 3 → Fin 2) := by rfl

/-- Evaluation of `p3ToK2Hom` at a vertex `x : Fin 3`. -/
@[simp, grind =]
lemma p3ToK2Hom_apply (x : Fin 3) : p3ToK2Hom x = (![0, 1, 1] : Fin 3 → Fin 2) x := by rfl

/-- Example 4.1 (`Main.tex`, line 427): for a non-injective graph homomorphism `f : G →g H`,
the preimage `(homBareMap f) ⁻¹' openStar H (f x)` can strictly contain `openStar G x`.
On `p3ExampleGraph` with `p3ToK2Hom` and `x = 1`, `.vert 2` lies in the preimage of
`openStar (completeGraph (Fin 2)) (p3ToK2Hom 1)` because `p3ToK2Hom 2 = 1 = p3ToK2Hom 1`,
whereas `.vert 2 ∉ openStar p3ExampleGraph 1`. -/
theorem exists_hom_preimage_openStar_ne :
    ∃ (f : p3ExampleGraph →g SimpleGraph.completeGraph (Fin 2)) (x : Fin 3),
      homBareMap f ⁻¹' openStar (SimpleGraph.completeGraph (Fin 2)) (f x) ≠
        openStar p3ExampleGraph x := by
  refine ⟨p3ToK2Hom, 1, fun h ↦ ?_⟩
  have hmem : (.vert 2 : BareRep p3ExampleGraph) ∈
      homBareMap p3ToK2Hom ⁻¹' openStar (SimpleGraph.completeGraph (Fin 2)) (p3ToK2Hom 1) := by
    simp only [Set.mem_preimage, homBareMap_vert, vert_mem_openStar_iff, p3ToK2Hom_apply]
    decide
  rw [h, vert_mem_openStar_iff] at hmem
  exact absurd hmem (by decide)

end OpenStarPreimage

/-! ### Part 2: Non-Edge Vertex-Identification vs. Edge Contraction -/

section NonEdgeIdentification

/-- Graph homomorphism `G →g G.contractEdge s(u, v)` induced by identifying two non-adjacent
vertices `u` and `v` (`¬ G.Adj u v`). -/
@[nolint defsWithUnderscore]
noncomputable def vertexIdHomOfNotAdj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hnot : ¬ G.Adj u v) : G →g G.contractEdge s(u, v) where
  toFun := SimpleGraph.contractProj s(u, v)
  map_rel' {x y} hxy := by
    refine SimpleGraph.contractEdge_adj_iff.mpr ⟨fun heq ↦ ?_, x, y, hxy, rfl, rfl⟩
    rcases SimpleGraph.contractProj_eq_iff.mp heq with rfl | hpair
    · exact hxy.ne rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot hxy
      · exact hnot hxy.symm

/-- Definitional unfolding of `vertexIdHomOfNotAdj`. -/
lemma vertexIdHomOfNotAdj_def {V : Type*} {G : SimpleGraph V} {u v : V}
    (hnot : ¬ G.Adj u v) :
    ⇑(vertexIdHomOfNotAdj hnot) = SimpleGraph.contractProj s(u, v) := by rfl

/-- Evaluation of `vertexIdHomOfNotAdj hnot` at a vertex `x`. -/
@[simp, grind =]
lemma vertexIdHomOfNotAdj_apply {V : Type*} {G : SimpleGraph V} {u v : V}
    (hnot : ¬ G.Adj u v) (x : V) :
    vertexIdHomOfNotAdj hnot x = SimpleGraph.contractProj s(u, v) x := by rfl

/-- When `u` and `v` are non-adjacent in `G`, `vertexIdBareMap G u v` coincides with the
homomorphism bare map `homBareMap (vertexIdHomOfNotAdj hnot)`. -/
theorem vertexIdBareMap_eq_homBareMap_of_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hnot : ¬ G.Adj u v) :
    vertexIdBareMap G u v = homBareMap (vertexIdHomOfNotAdj hnot) := by
  ext x
  cases x with
  | vert x => rw [vertexIdBareMap_vert, homBareMap_vert]; rfl
  | edge e =>
    rcases e with ⟨e1, he1⟩
    induction e1 using Sym2.ind with | _ x y =>
    have hxy : G.Adj x y := G.mem_edgeSet.mp he1
    have hne : s(x, y) ≠ s(u, v) := fun hp ↦ hnot (G.mem_edgeSet.mp (hp ▸ he1))
    rw [vertexIdBareMap_edge_of_ne hxy hne, homBareMap_edge]
    rfl

/-- When `u` and `v` are non-adjacent in `G`, `vertexIdBareMap G u v` is a faithful incidence
map. -/
theorem isFaithfulIncidenceMap_vertexIdBareMap_of_not_adj {V : Type*} {G : SimpleGraph V}
    {u v : V} (hnot : ¬ G.Adj u v) :
    IsFaithfulIncidenceMap (vertexIdBareMap G u v) := by
  rw [vertexIdBareMap_eq_homBareMap_of_not_adj hnot]
  exact isFaithfulIncidenceMap_homBareMap (vertexIdHomOfNotAdj hnot)

/-- When `u` and `v` are adjacent in `G` (edge contraction), `vertexIdBareMap G u v` collapses
the edge `s(u, v)` to a vertex and therefore is not an edge map. -/
theorem not_isEdgeMap_vertexIdBareMap_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    ¬ IsEdgeMap (vertexIdBareMap G u v) := by
  intro hedge
  rcases isEdgeMap_iff.mp hedge ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ with ⟨e', he'⟩
  rw [vertexIdBareMap_edge_self hadj rfl] at he'
  cases he'

/-- When `u` and `v` are adjacent in `G` (edge contraction), `vertexIdBareMap G u v` is not
induced by any graph homomorphism `G →g G.contractEdge s(u, v)`. -/
theorem not_exists_hom_vertexIdBareMap_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    ¬ ∃ g : G →g G.contractEdge s(u, v), vertexIdBareMap G u v = homBareMap g := by
  rintro ⟨g, hg⟩
  exact not_isEdgeMap_vertexIdBareMap_of_adj hadj (hg ▸ isEdgeMap_homBareMap g)

end NonEdgeIdentification

/-! ### Part 3: Section 5.1 Chinese Postman Counterexample and Sharp Repair -/

section ChinesePostmanBoundary

private def c6EdgeTarget (e : Sym2 (Fin 6)) : (SimpleGraph.completeGraph (Fin 4)).edgeSet :=
  if e = s(0, 1) then ⟨s(0, 1), by decide⟩
  else if e = s(1, 2) then ⟨s(0, 2), by decide⟩
  else if e = s(2, 3) then ⟨s(2, 3), by decide⟩
  else if e = s(3, 4) then ⟨s(2, 1), by decide⟩
  else if e = s(4, 5) then ⟨s(1, 3), by decide⟩
  else ⟨s(3, 0), by decide⟩

/-- Surjective incidence map `BareRep (SimpleGraph.cycleGraph 6) →
BareRep (SimpleGraph.completeGraph (Fin 4))` sending vertices `0, 1 ↦ 0`, `2, 3 ↦ 2`, `4 ↦ 1`,
`5 ↦ 3` and mapping the six edges of `C_6` bijectively onto the six edges of `K_4`. -/
@[nolint defsWithUnderscore]
def c6ToK4DanglingMap :
    BareRep (SimpleGraph.cycleGraph 6) → BareRep (SimpleGraph.completeGraph (Fin 4))
  | .vert v => .vert ((![0, 0, 2, 2, 1, 3] : Fin 6 → Fin 4) v)
  | .edge e =>
    if e.1 = s(0, 1) then .edge ⟨s(0, 1), by decide⟩
    else if e.1 = s(1, 2) then .edge ⟨s(0, 2), by decide⟩
    else if e.1 = s(2, 3) then .edge ⟨s(2, 3), by decide⟩
    else if e.1 = s(3, 4) then .edge ⟨s(2, 1), by decide⟩
    else if e.1 = s(4, 5) then .edge ⟨s(1, 3), by decide⟩
    else .edge ⟨s(3, 0), by decide⟩

/-- Definitional unfolding of `c6ToK4DanglingMap`. -/
lemma c6ToK4DanglingMap_def (x : BareRep (SimpleGraph.cycleGraph 6)) :
    c6ToK4DanglingMap x =
      match x with
      | .vert v => .vert ((![0, 0, 2, 2, 1, 3] : Fin 6 → Fin 4) v)
      | .edge e =>
        if e.1 = s(0, 1) then .edge ⟨s(0, 1), by decide⟩
        else if e.1 = s(1, 2) then .edge ⟨s(0, 2), by decide⟩
        else if e.1 = s(2, 3) then .edge ⟨s(2, 3), by decide⟩
        else if e.1 = s(3, 4) then .edge ⟨s(2, 1), by decide⟩
        else if e.1 = s(4, 5) then .edge ⟨s(1, 3), by decide⟩
        else .edge ⟨s(3, 0), by decide⟩ := by rfl

/-- Evaluation of `c6ToK4DanglingMap` on a vertex point. -/
@[simp, grind =]
lemma c6ToK4DanglingMap_vert (v : Fin 6) :
    c6ToK4DanglingMap (.vert v) = .vert ((![0, 0, 2, 2, 1, 3] : Fin 6 → Fin 4) v) := by rfl

/-- Evaluation of `c6ToK4DanglingMap` on an edge point. -/
@[simp, grind =]
lemma c6ToK4DanglingMap_edge (e : (SimpleGraph.cycleGraph 6).edgeSet) :
    c6ToK4DanglingMap (.edge e) =
      if e.1 = s(0, 1) then .edge ⟨s(0, 1), by decide⟩
      else if e.1 = s(1, 2) then .edge ⟨s(0, 2), by decide⟩
      else if e.1 = s(2, 3) then .edge ⟨s(2, 3), by decide⟩
      else if e.1 = s(3, 4) then .edge ⟨s(2, 1), by decide⟩
      else if e.1 = s(4, 5) then .edge ⟨s(1, 3), by decide⟩
      else .edge ⟨s(3, 0), by decide⟩ := by rfl

private lemma c6ToK4DanglingMap_preserves_inc (v a b : Fin 6)
    (hab : (SimpleGraph.cycleGraph 6).Adj a b) (hv : v ∈ s(a, b)) :
    (![0, 0, 2, 2, 1, 3] : Fin 6 → Fin 4) v ∈ (c6EdgeTarget s(a, b)).1 := by
  rw [SimpleGraph.cycleGraph_adj] at hab
  revert v a b hab hv
  decide

private lemma c6ToK4DanglingMap_edge_eq_target (e : (SimpleGraph.cycleGraph 6).edgeSet) :
    c6ToK4DanglingMap (.edge e) = .edge (c6EdgeTarget e.1) := by
  dsimp [c6ToK4DanglingMap, c6EdgeTarget]
  split_ifs <;> rfl

/-- `c6ToK4DanglingMap` is an incidence map. -/
theorem isIncidenceMap_c6ToK4DanglingMap : IsIncidenceMap c6ToK4DanglingMap := by
  refine isIncidenceMap_iff.mpr ⟨?_,
    isVertexMap_iff.mpr fun v ↦ ⟨(![0, 0, 2, 2, 1, 3] : Fin 6 → Fin 4) v, rfl⟩,
    isEdgeMap_iff.mpr fun e ↦ ⟨c6EdgeTarget e.1, c6ToK4DanglingMap_edge_eq_target e⟩⟩
  rw [continuous_bareRep_iff_preserves_incidence]
  intro v e hve
  rcases e with ⟨e1, he1⟩
  induction e1 using Sym2.ind with | _ a b =>
  have hab : (SimpleGraph.cycleGraph 6).Adj a b := (SimpleGraph.cycleGraph 6).mem_edgeSet.mp he1
  exact Or.inr ⟨(![0, 0, 2, 2, 1, 3] : Fin 6 → Fin 4) v, c6EdgeTarget s(a, b),
    rfl, c6ToK4DanglingMap_edge_eq_target ⟨s(a, b), he1⟩,
    c6ToK4DanglingMap_preserves_inc v a b hab hve⟩

private def k4ToC6Pair : Fin 4 → Fin 4 → Fin 6 × Fin 6
  | 0, 1 => (0, 1)
  | 1, 0 => (0, 1)
  | 0, 2 => (1, 2)
  | 2, 0 => (1, 2)
  | 2, 3 => (2, 3)
  | 3, 2 => (2, 3)
  | 2, 1 => (3, 4)
  | 1, 2 => (3, 4)
  | 1, 3 => (4, 5)
  | 3, 1 => (4, 5)
  | 3, 0 => (5, 0)
  | 0, 3 => (5, 0)
  | _, _ => (0, 1)

private lemma k4ToC6Pair_adj (a b : Fin 4) :
    (SimpleGraph.cycleGraph 6).Adj (k4ToC6Pair a b).1 (k4ToC6Pair a b).2 := by
  rw [SimpleGraph.cycleGraph_adj]
  revert a b
  decide

private lemma k4ToC6Pair_target {a b : Fin 4} (hab : a ≠ b) :
    (c6EdgeTarget s((k4ToC6Pair a b).1, (k4ToC6Pair a b).2)).1 = s(a, b) := by
  revert a b hab
  decide

/-- `c6ToK4DanglingMap` is surjective onto `BareRep (SimpleGraph.completeGraph (Fin 4))`. -/
theorem surjective_c6ToK4DanglingMap : Function.Surjective c6ToK4DanglingMap := by
  rintro (w | ⟨e1, he1⟩)
  · fin_cases w
    · exact ⟨.vert 0, rfl⟩
    · exact ⟨.vert 4, rfl⟩
    · exact ⟨.vert 2, rfl⟩
    · exact ⟨.vert 5, rfl⟩
  · induction e1 using Sym2.ind with | _ a b =>
    have hab : a ≠ b := (SimpleGraph.completeGraph (Fin 4)).mem_edgeSet.mp he1
    let p := k4ToC6Pair a b
    refine ⟨.edge ⟨s(p.1, p.2), (SimpleGraph.cycleGraph 6).mem_edgeSet.mpr (k4ToC6Pair_adj a b)⟩,
      ?_⟩
    rw [c6ToK4DanglingMap_edge_eq_target]
    exact congrArg BareRep.edge (Subtype.ext (k4ToC6Pair_target hab))

private def walkEdgeIncCount {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (W : G.Walk a b) (v : V) : ℕ :=
  W.edges.countP (fun e ↦ decide (v ∈ e))

private lemma two_dvd_walkEdgeIncCount_add {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (W : G.Walk a b) (v : V) :
    ∃ k : ℕ, walkEdgeIncCount W v + (if v = a then 1 else 0) + (if v = b then 1 else 0) =
      2 * k := by
  induction W with
  | nil =>
    simp only [walkEdgeIncCount, SimpleGraph.Walk.edges_nil, List.countP_nil, zero_add]
    split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  | @cons x y z hxy W' ih =>
    rcases ih with ⟨k, hk⟩
    simp only [walkEdgeIncCount, SimpleGraph.Walk.edges_cons, List.countP_cons,
      decide_eq_true_eq] at hk ⊢
    by_cases hvx : v = x <;> by_cases hvy : v = y
    · exact False.elim (hxy.ne (hvx.symm.trans hvy))
    · have hmem : v ∈ s(x, y) := hvx ▸ Sym2.mem_mk_left x y
      refine ⟨k + 1, ?_⟩
      split_ifs at hk ⊢ <;> omega
    · have hmem : v ∈ s(x, y) := hvy ▸ Sym2.mem_mk_right x y
      refine ⟨k, ?_⟩
      split_ifs at hk ⊢ <;> omega
    · have hmem : v ∉ s(x, y) := fun h ↦ (Sym2.mem_iff.mp h).elim hvx hvy
      refine ⟨k, ?_⟩
      split_ifs at hk ⊢ <;> omega

private lemma two_dvd_walkEdgeIncCount_closed {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (W : G.Walk u u) (v : V) :
    ∃ k : ℕ, walkEdgeIncCount W v = 2 * k := by
  obtain ⟨k, hk⟩ := two_dvd_walkEdgeIncCount_add W v
  split_ifs at hk
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact ⟨m, by omega⟩
  · exact ⟨k, by omega⟩

private lemma sum_fin4_mem_sym2 {x y : Fin 4} (hxy : x ≠ y) :
    (∑ v : Fin 4, if v ∈ s(x, y) then 1 else 0) = 2 := by
  revert x y hxy
  decide

private lemma sum_fin4_walkEdgeIncCount {u : Fin 4}
    (W : (SimpleGraph.completeGraph (Fin 4)).Walk u u) :
    (∑ v : Fin 4, walkEdgeIncCount W v) = 2 * W.length := by
  have hgen : ∀ {a b : Fin 4} (P : (SimpleGraph.completeGraph (Fin 4)).Walk a b),
      (∑ v : Fin 4, walkEdgeIncCount P v) = 2 * P.length := by
    intro a b P
    induction P with
    | nil => simp [walkEdgeIncCount]
    | @cons x y z hxy P' ih =>
      simp only [walkEdgeIncCount, SimpleGraph.Walk.edges_cons, List.countP_cons,
        decide_eq_true_eq, SimpleGraph.Walk.length_cons]
      rw [Finset.sum_add_distrib]
      change (∑ v : Fin 4, walkEdgeIncCount P' v) +
          (∑ v : Fin 4, if v ∈ s(x, y) then 1 else 0) = 2 * (P'.length + 1)
      rw [ih, sum_fin4_mem_sym2 hxy.ne]
      omega
  exact hgen W

private lemma card_le_countP_of_subset {α : Type*} (s : Finset α) (l : List α)
    (p : α → Bool) (hmem : ∀ x ∈ s, x ∈ l) (hp : ∀ x ∈ s, p x = true) :
    s.card ≤ l.countP p := by
  classical
  induction l generalizing s with
  | nil =>
    have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by simpa using hmem x hx
    simp [hs]
  | cons a xs ih =>
    rw [List.countP_cons]
    by_cases ha : a ∈ s
    · have hpa : p a = true := hp a ha
      have hsub : (s.erase a).card ≤ xs.countP p :=
        ih (s.erase a)
          (fun x hx ↦ (List.mem_cons.mp (hmem x (Finset.mem_of_mem_erase hx))).resolve_left
            (Finset.ne_of_mem_erase hx))
          (fun x hx ↦ hp x (Finset.mem_of_mem_erase hx))
      have hcard : s.card = (s.erase a).card + 1 := (Finset.card_erase_add_one ha).symm
      split_ifs
      omega
    · have hsub : s.card ≤ xs.countP p :=
        ih s (fun x hx ↦ (List.mem_cons.mp (hmem x hx)).resolve_left (fun h ↦ ha (h ▸ hx))) hp
      omega

private lemma three_le_walkEdgeIncCount_fin4 {u : Fin 4}
    (W : (SimpleGraph.completeGraph (Fin 4)).Walk u u)
    (hE : ∀ e ∈ (SimpleGraph.completeGraph (Fin 4)).edgeSet, e ∈ W.edges) (v : Fin 4) :
    3 ≤ walkEdgeIncCount W v := by
  let s : Finset (Sym2 (Fin 4)) := (Finset.univ.erase v).image (fun w ↦ s(v, w))
  have hcard : s.card = 3 := by
    change ((Finset.univ.erase v).image (fun w ↦ s(v, w))).card = 3
    revert v
    decide
  have hsub : s.card ≤ walkEdgeIncCount W v := by
    refine card_le_countP_of_subset s W.edges (fun e ↦ decide (v ∈ e)) (fun e he ↦ ?_)
      (fun e he ↦ ?_)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      exact hE s(v, w) ((SimpleGraph.completeGraph (Fin 4)).mem_edgeSet.mpr
        (Finset.ne_of_mem_erase hw).symm)
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
      exact decide_eq_true (Sym2.mem_mk_left v w)
  omega

/-- Every closed walk in `SimpleGraph.completeGraph (Fin 4)` covering all six edges of `K_4` has
length at least `8`. -/
theorem eight_le_length_closedWalk_completeGraph_fin4 {u : Fin 4}
    (W : (SimpleGraph.completeGraph (Fin 4)).Walk u u)
    (hE : ∀ e ∈ (SimpleGraph.completeGraph (Fin 4)).edgeSet, e ∈ W.edges) :
    8 ≤ W.length := by
  have hfour : ∀ v : Fin 4, 4 ≤ walkEdgeIncCount W v := by
    intro v
    obtain ⟨k, hk⟩ := two_dvd_walkEdgeIncCount_closed W v
    have hthree := three_le_walkEdgeIncCount_fin4 W hE v
    omega
  have hsum_le : (∑ _v : Fin 4, 4) ≤ ∑ v : Fin 4, walkEdgeIncCount W v :=
    Finset.sum_le_sum fun v _ ↦ hfour v
  rw [sum_fin4_walkEdgeIncCount W, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_le
  omega

private def k4EulerWalk : (SimpleGraph.completeGraph (Fin 4)).Walk 0 0 :=
  SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 4)).Adj 0 1)
    (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 4)).Adj 1 2)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 4)).Adj 2 0)
        (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 4)).Adj 0 3)
          (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 4)).Adj 3 1)
            (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 4)).Adj 1 3)
              (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 4)).Adj 3 2)
                (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 4)).Adj 2 0)
                  SimpleGraph.Walk.nil)))))))

/-- There exists a closed walk of length `8` in `SimpleGraph.completeGraph (Fin 4)` covering every
edge of `K_4`. -/
theorem exists_closedWalk_completeGraph_fin4_length_eight :
    ∃ W : (SimpleGraph.completeGraph (Fin 4)).Walk 0 0,
      W.length = 8 ∧ ∀ e ∈ (SimpleGraph.completeGraph (Fin 4)).edgeSet, e ∈ W.edges := by
  refine ⟨k4EulerWalk, rfl, fun e he ↦ ?_⟩
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := (SimpleGraph.completeGraph (Fin 4)).mem_edgeSet.mp he
  fin_cases a <;> fin_cases b <;> revert hab <;> decide

/-- Section 5.1 Chinese Postman boundary (`Main.tex`, lines 863, 866): `BareRep (cycleGraph 6)`
admits a surjective incidence map onto `BareRep (completeGraph (Fin 4))`, whereas every
edge-covering closed walk in `completeGraph (Fin 4)` has length at least `8`, and length `8` is
attained. -/
theorem exists_surjective_isIncidenceMap_c6_to_k4_and_closedWalk_length_ge_eight :
    (∃ f : BareRep (SimpleGraph.cycleGraph 6) → BareRep (SimpleGraph.completeGraph (Fin 4)),
      IsIncidenceMap f ∧ Function.Surjective f) ∧
    (∀ (u : Fin 4) (W : (SimpleGraph.completeGraph (Fin 4)).Walk u u),
      (∀ e ∈ (SimpleGraph.completeGraph (Fin 4)).edgeSet, e ∈ W.edges) → 8 ≤ W.length) ∧
    (∃ W : (SimpleGraph.completeGraph (Fin 4)).Walk 0 0,
      W.length = 8 ∧ ∀ e ∈ (SimpleGraph.completeGraph (Fin 4)).edgeSet, e ∈ W.edges) :=
  ⟨⟨c6ToK4DanglingMap, isIncidenceMap_c6ToK4DanglingMap, surjective_c6ToK4DanglingMap⟩,
    fun _ W hE ↦ eight_le_length_closedWalk_completeGraph_fin4 W hE,
    exists_closedWalk_completeGraph_fin4_length_eight⟩

private lemma cycleGraph_adj_mod {m : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    (SimpleGraph.cycleGraph m).Adj ⟨j % m, Nat.mod_lt j (by omega)⟩
      ⟨(j + 1) % m, Nat.mod_lt (j + 1) (by omega)⟩ := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  let a : Fin m := ⟨j % m, Nat.mod_lt j (by omega)⟩
  let b : Fin m := ⟨(j + 1) % m, Nat.mod_lt (j + 1) (by omega)⟩
  change ((b - a : Fin m) : ℕ) = 1
  by_cases hr : j % m + 1 < m
  · have hb : b = ⟨j % m + 1, hr⟩ := Fin.ext (by
      change (j + 1) % m = j % m + 1
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hr])
    rw [hb, Fin.sub_val_of_le (Fin.le_def.mpr (by simp [a]))]
    simp [a]
  · have hrm : j % m + 1 = m := by have := Nat.mod_lt j (by omega : 0 < m); omega
    have hb : b = ⟨0, by omega⟩ := Fin.ext (by
      change (j + 1) % m = 0
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), hrm, Nat.mod_self])
    have hlt : b < a := Fin.lt_def.mpr (by simp [a, hb]; omega)
    rw [Fin.coe_sub_iff_lt.mpr hlt]
    simp [a, hb]
    omega

private noncomputable def cyclePrefixWalk {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (φ : Fin m → V) (hφ : IsWeakHom (SimpleGraph.cycleGraph m) G φ) :
    (k : ℕ) → G.Walk (φ ⟨0, by omega⟩) (φ ⟨k % m, Nat.mod_lt k (by omega)⟩)
  | 0 => SimpleGraph.Walk.nil
  | k + 1 =>
    let a : Fin m := ⟨k % m, Nat.mod_lt k (by omega)⟩
    let b : Fin m := ⟨(k + 1) % m, Nat.mod_lt (k + 1) (by omega)⟩
    let _ := Classical.propDecidable (φ a = φ b)
    if h : φ a = φ b then
      (cyclePrefixWalk hm φ hφ k).copy rfl h
    else
      (cyclePrefixWalk hm φ hφ k).concat
        ((isWeakHom_iff.mp hφ (cycleGraph_adj_mod hm k)).resolve_left h)

private lemma cyclePrefixWalk_length {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (φ : Fin m → V) (hφ : IsWeakHom (SimpleGraph.cycleGraph m) G φ) (k : ℕ) :
    (cyclePrefixWalk hm φ hφ k).length ≤ k := by
  induction k with
  | zero => simp [cyclePrefixWalk]
  | succ k ih =>
    dsimp only [cyclePrefixWalk]
    split_ifs
    · rw [SimpleGraph.Walk.length_copy]
      omega
    · rw [SimpleGraph.Walk.length_concat]
      omega

private lemma mem_support_cyclePrefixWalk {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (φ : Fin m → V) (hφ : IsWeakHom (SimpleGraph.cycleGraph m) G φ) (k : ℕ) :
    ∀ {j : ℕ}, j ≤ k →
      φ ⟨j % m, Nat.mod_lt j (by omega)⟩ ∈ (cyclePrefixWalk hm φ hφ k).support := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [cyclePrefixWalk]
  | succ k ih =>
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hjk
    · exact SimpleGraph.Walk.end_mem_support (cyclePrefixWalk hm φ hφ (k + 1))
    · have hj' : j ≤ k := by omega
      have hmem := ih hj'
      dsimp only [cyclePrefixWalk]
      split_ifs
      · rwa [SimpleGraph.Walk.support_copy]
      · rw [SimpleGraph.Walk.support_concat, List.mem_append]
        exact Or.inl hmem

private lemma mem_edges_cyclePrefixWalk {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (φ : Fin m → V) (hφ : IsWeakHom (SimpleGraph.cycleGraph m) G φ) (k : ℕ) :
    ∀ {j : ℕ}, j < k →
      φ ⟨j % m, Nat.mod_lt j (by omega)⟩ ≠ φ ⟨(j + 1) % m, Nat.mod_lt (j + 1) (by omega)⟩ →
      s(φ ⟨j % m, Nat.mod_lt j (by omega)⟩, φ ⟨(j + 1) % m, Nat.mod_lt (j + 1) (by omega)⟩) ∈
        (cyclePrefixWalk hm φ hφ k).edges := by
  induction k with
  | zero =>
    intro j hj _
    omega
  | succ k ih =>
    intro j hj hne
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
    · have hmem := ih hjk hne
      dsimp only [cyclePrefixWalk]
      split_ifs
      · rwa [SimpleGraph.Walk.edges_copy]
      · rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append]
        exact Or.inl hmem
    · dsimp only [cyclePrefixWalk]
      split_ifs with h
      · exact False.elim (hne h)
      · rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append]
        exact Or.inr (List.mem_singleton.mpr rfl)

private lemma cycleGraph_adj_exists_mod {m : ℕ} (hm : 3 ≤ m) {a b : Fin m}
    (hab : (SimpleGraph.cycleGraph m).Adj a b) :
    ∃ j : ℕ, j < m ∧
      s(⟨j % m, Nat.mod_lt j (by omega)⟩, ⟨(j + 1) % m, Nat.mod_lt (j + 1) (by omega)⟩) =
        s(a, b) := by
  have hm0 : 0 < m := by omega
  rcases SimpleGraph.cycleGraph_adj'.mp hab with h1 | h1
  · refine ⟨b.val, b.isLt, ?_⟩
    have hb : (⟨b.val % m, Nat.mod_lt b.val hm0⟩ : Fin m) = b :=
      Fin.ext (Nat.mod_eq_of_lt b.isLt)
    have ha : (⟨(b.val + 1) % m, Nat.mod_lt (b.val + 1) hm0⟩ : Fin m) = a := by
      apply Fin.ext
      change (b.val + 1) % m = a.val
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab.ne.symm) with hlt | hgt
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr (le_of_lt hlt))] at h1
        have hab' : a.val = b.val + 1 := by omega
        rw [← hab', Nat.mod_eq_of_lt a.isLt]
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hgt)] at h1
        have hb1 : b.val + 1 = m := by omega
        have ha0 : a.val = 0 := by omega
        rw [hb1, Nat.mod_self, ha0]
    rw [hb, ha, Sym2.eq_swap]
  · refine ⟨a.val, a.isLt, ?_⟩
    have ha : (⟨a.val % m, Nat.mod_lt a.val hm0⟩ : Fin m) = a :=
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have hb : (⟨(a.val + 1) % m, Nat.mod_lt (a.val + 1) hm0⟩ : Fin m) = b := by
      apply Fin.ext
      change (a.val + 1) % m = b.val
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab.ne) with hlt | hgt
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr (le_of_lt hlt))] at h1
        have hba' : b.val = a.val + 1 := by omega
        rw [← hba', Nat.mod_eq_of_lt b.isLt]
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hgt)] at h1
        have ha1 : a.val + 1 = m := by omega
        have hb0 : b.val = 0 := by omega
        rw [ha1, Nat.mod_self, hb0]
    rw [ha, hb]

/-- **Sharp Chinese Postman Upper Bound via Cycle Surjections**: if `m ≥ 3` and
`f : BareRep (cycleGraph m) → BareRep G` is a continuous surjective vertex map that collapses
monochromatic edges, then `G` admits a closed walk of length at most `m` visiting every vertex and
covering every edge of `G`. -/
theorem exists_closedWalk_le_of_continuous_surjective_collapsesMonoEdges {V : Type*}
    {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m) {f : BareRep (SimpleGraph.cycleGraph m) → BareRep G}
    (hf_cont : Continuous f) (hf_vert : IsVertexMap f) (hf_col : CollapsesMonoEdges f)
    (hf_surj : Function.Surjective f) :
    ∃ (u : V) (W : G.Walk u u),
      W.length ≤ m ∧ (∀ v : V, v ∈ W.support) ∧ (∀ e ∈ G.edgeSet, e ∈ W.edges) := by
  classical
  have hm0 : 0 < m := by omega
  let φ : Fin m → V := vertRestrict hf_vert
  have hφ : IsWeakHom (SimpleGraph.cycleGraph m) G φ := isWeakHom_vertRestrict hf_cont hf_vert
  have hwrap : (⟨m % m, Nat.mod_lt m hm0⟩ : Fin m) = ⟨0, hm0⟩ := Fin.ext (Nat.mod_self m)
  let W : G.Walk (φ ⟨0, hm0⟩) (φ ⟨0, hm0⟩) :=
    (cyclePrefixWalk hm φ hφ m).copy rfl (congrArg φ hwrap)
  refine ⟨φ ⟨0, hm0⟩, W, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_copy]
    exact cyclePrefixWalk_length hm φ hφ m
  · intro v
    obtain ⟨i, hi⟩ := exists_vert_preimage_of_continuous_surjective hf_cont hf_surj v
    have hφi : φ i = v := BareRep.vert.inj ((vert_vertRestrict hf_vert i).trans hi)
    have himod : (⟨i.val % m, Nat.mod_lt i.val hm0⟩ : Fin m) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [SimpleGraph.Walk.support_copy, ← hφi, ← himod]
    exact mem_support_cyclePrefixWalk hm φ hφ m (Nat.le_of_lt i.isLt)
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    obtain ⟨p, hp⟩ := hf_surj (.edge ⟨s(x, y), he⟩)
    cases p with
    | vert i =>
      rcases isVertexMap_iff.mp hf_vert i with ⟨w, hw⟩
      rw [hw] at hp
      cases hp
    | edge e' =>
      rcases e' with ⟨e1', he1'⟩
      induction e1' using Sym2.ind with | _ a b =>
      have hab : (SimpleGraph.cycleGraph m).Adj a b :=
        (SimpleGraph.cycleGraph m).mem_edgeSet.mp he1'
      obtain ⟨j, hj, hpair⟩ := cycleGraph_adj_exists_mod hm hab
      let u₁ : Fin m := ⟨j % m, Nat.mod_lt j hm0⟩
      let u₂ : Fin m := ⟨(j + 1) % m, Nat.mod_lt (j + 1) hm0⟩
      have hu12 : (SimpleGraph.cycleGraph m).Adj u₁ u₂ := cycleGraph_adj_mod hm j
      have he'_eq : (⟨s(u₁, u₂), (SimpleGraph.cycleGraph m).mem_edgeSet.mpr hu12⟩ :
          (SimpleGraph.cycleGraph m).edgeSet) = ⟨s(a, b), he1'⟩ := Subtype.ext hpair
      have hne : φ u₁ ≠ φ u₂ := by
        intro heq
        have hfv : f (.vert u₁) = f (.vert u₂) := by
          rw [← vert_vertRestrict hf_vert u₁, ← vert_vertRestrict hf_vert u₂]
          exact congrArg BareRep.vert heq
        have hcol := collapsesMonoEdges_iff.mp hf_col hu12 hfv
        rw [congrArg BareRep.edge he'_eq, hp, ← vert_vertRestrict hf_vert u₁] at hcol
        cases hcol
      have hweak_edge := weakHomBareMap_edge_of_ne hφ hu12 hne
      rw [← eq_weakHomBareMap_of_collapsesMonoEdges hf_cont hf_vert hf_col,
        congrArg BareRep.edge he'_eq, hp] at hweak_edge
      have hsym_eq : s(φ u₁, φ u₂) = s(x, y) :=
        (Subtype.ext_iff.mp (BareRep.edge.inj hweak_edge)).symm
      rw [SimpleGraph.Walk.edges_copy, ← hsym_eq]
      exact mem_edges_cyclePrefixWalk hm φ hφ m hj hne

end ChinesePostmanBoundary

/-! ### Part 4: Concrete Witnesses and Theorem 4.18 Part 2 Faithfulness Boundary -/

section ConcreteWitnessesAndFactorBoundary

/-- `SimpleGraph.pathGraph 4` is obtained from `fig2Graph` by a single distinct-vertex
identification (`4` and `2`), witnessing `IsVertexIdSeq fig2Graph (SimpleGraph.pathGraph 4)`. -/
theorem isVertexIdSeq_fig2Graph_pathGraph4 :
    IsVertexIdSeq fig2Graph (SimpleGraph.pathGraph 4) :=
  IsVertexIdSeq.step (by decide : (4 : Fin 5) ≠ 2) (IsVertexIdSeq.iso fig2GraphContractIso)

/-- Contracting the adjacent pair `{4, 5}` in `fig3SevenGraph` yields a contraction map
`BareRep fig3SevenGraph → BareRep fig3SixGraph`. -/
theorem exists_isContractionMap_fig3SevenGraph :
    ∃ f : BareRep fig3SevenGraph → BareRep fig3SixGraph,
      IsContractionMap fig3SevenGraph fig3SixGraph f :=
  ⟨isoBareHomeomorph fig3SevenGraphContractIso ∘ vertexIdBareMap fig3SevenGraph 4 5,
    IsContractionMap.step (by decide : fig3SevenGraph.Adj 4 5)
      (IsContractionMap.iso fig3SevenGraphContractIso)⟩

/-- Subdividing the single edge `{0, 1}` of `K_2` yields a subdivision of `K_2`. -/
theorem isSubdivision_subdivideEdge_k2 :
    IsSubdivision ((SimpleGraph.completeGraph (Fin 2)).subdivideEdge s(0, 1))
      (SimpleGraph.completeGraph (Fin 2)) :=
  IsSubdivision.step (by decide : (SimpleGraph.completeGraph (Fin 2)).Adj 0 1)
    (IsSubdivision.iso SimpleGraph.Iso.refl)

/-- Theorem 4.18 Part 2 faithfulness boundary: while every continuous vertex map on a finite graph
factors as an incidence map followed by a contraction map (`exists_incidence_contraction_factor`),
the continuous vertex map `danglingVertexMapK3` (which fails `CollapsesMonoEdges`) cannot factor
as a *faithful* incidence map followed by a contraction map. -/
theorem not_exists_faithfulIncidence_contraction_factor_danglingVertexMapK3 :
    ¬ ∃ (U : Type) (L' : SimpleGraph U)
        (g' : BareRep (SimpleGraph.completeGraph (Fin 3)) → BareRep L')
        (h' : BareRep L' → BareRep (SimpleGraph.completeGraph (Fin 2))),
      IsFaithfulIncidenceMap g' ∧
      IsContractionMap L' (SimpleGraph.completeGraph (Fin 2)) h' ∧
      h' ∘ g' = danglingVertexMapK3 := by
  rintro ⟨U, L', g', h', hg', hh', hf⟩
  obtain ⟨φ, rfl⟩ := isFaithfulIncidenceMap_iff_exists_hom.mp hg'
  have h12 : (SimpleGraph.completeGraph (Fin 3)).Adj 1 2 := by decide
  have hφ12 : L'.Adj (φ 1) (φ 2) := φ.map_adj h12
  have hv1 : h' (.vert (φ 1)) = .vert 0 := by
    have h := congrFun hf (.vert 1)
    simpa [Function.comp_apply, homBareMap_vert, danglingVertexMapK3_vert] using h
  have hv2 : h' (.vert (φ 2)) = .vert 0 := by
    have h := congrFun hf (.vert 2)
    simpa [Function.comp_apply, homBareMap_vert, danglingVertexMapK3_vert] using h
  have hcol : h' (.edge ⟨s(φ 1, φ 2), L'.mem_edgeSet.mpr hφ12⟩) = .vert 0 :=
    (collapsesMonoEdges_iff.mp hh'.collapsesMonoEdges hφ12 (hv1.trans hv2.symm)).trans hv1
  have hedge : homBareMap φ (.edge ⟨s(1, 2), h12⟩) =
      .edge ⟨s(φ 1, φ 2), L'.mem_edgeSet.mpr hφ12⟩ := by
    rw [homBareMap_edge]
    exact congrArg BareRep.edge (Subtype.ext (Sym2.map_mk φ 1 2))
  have hval : h' (.edge ⟨s(φ 1, φ 2), L'.mem_edgeSet.mpr hφ12⟩) =
      .edge ⟨s(0, 1), by decide⟩ := by
    rw [← hedge, ← Function.comp_apply (f := h'), hf,
      danglingVertexMapK3_edge_eq (show s((1 : Fin 3), 2) = s(1, 2) by decide)]
  rw [hcol] at hval
  cases hval

end ConcreteWitnessesAndFactorBoundary

end Papers.arxiv_2507_13968
