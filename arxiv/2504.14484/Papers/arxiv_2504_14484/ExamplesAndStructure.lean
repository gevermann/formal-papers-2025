module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Buslov, "Digraphs of potential
   barriers: properties of their tree structure and algorithm for constructing minimum spanning
   forests", arXiv:2504.14484, https://arxiv.org/abs/2504.14484. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2504_14484.PotentialGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Vertex Barrier Example, Nested Minimal Forest Edges, and Road Networks

Formalizes Sections 7.2–7.3 (`lines 863–945`, Fig. 3), Section 8 (`lines 1114–1119`), and
Section 9 (`lines 1120–1132`) of V. A. Buslov, *Digraphs of potential barriers: properties of
their tree structure and algorithm for constructing minimum spanning forests* (`arXiv:2504.14484`,
snapshot dated 2025-04-20), under standard Lean axioms:

1. **Three-vertex potential-barrier example (Sections 7.2–7.3, Fig. 3)**:
   connected path graph `example3Graph` and symmetric potential matrix `example3Potential` where
   the unique minimal 2-tree entering forest `example3DirForest2` (`0 → 1`) and the unique minimum
   2-tree undirected forest `example3UndirForest2` (`{1, 2}`) have completely disjoint nontrivial
   vertex partitions (`example3_no_common_component_vertexSet`), and componentwise min-loop
   reorientation `example3MinLoopOrientation` (`2 → 1`) fails minimality (`2 > 1`).
2. **Nested edge sets for minimal barrier forests (Section 8)**:
   componentwise orientation removal `toSimpleGraphInclusive_restrictVerts_mem_minUndirTreesOn`,
   strict forward and backward edge-set nesting (`barrier_minEnteringForest_edge_ssubset_forward`,
   `barrier_minEnteringForest_edge_ssubset_backward`), and the 4-vertex non-barrier
   counterexample (`nonNestedDigraph4`, `non_barrier_minEnteringForest_not_nested`).
3. **Road-network effective-cost interpretation (Section 9)**:
   decomposition of total barrier arc weight (`roadNetwork_effectiveCost_decomposition`) and
   simultaneous minimization of direct road construction cost at full connection
   (`roadNetwork_fullConnection_minimizes_direct`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2504.14484»`:

- `singleArcDigraph`, `isEnteringForest_singleArcDigraph`, `enteringRootFinset_singleArcDigraph`,
  `arcWeight_singleArcDigraph`, `mem_enteringForestsK_card_sub_one_iff`,
  `toSimpleGraphInclusive_mem_undirForestsK`,
  `toSimpleGraphInclusive_restrictVerts_mem_minUndirTreesOn`
- `example3Graph`, `example3Graph_connected`, `simpleGraphEdgeFinset_example3Graph`,
  `example3Potential`, `example3Potential_symm`, `example3_barrierWeight_values`,
  `example3DirForest2`, `example3DirForest2_properties`, `minEnteringForestsK_example3_two`,
  `example3UndirForest2`, `example3MinLoopOrientation`,
  `simpleGraphEdgeFinset_example3UndirForest2`, `example3UndirForest2_mem_undirForestsK`,
  `undirWeight_example3UndirForest2`, `minUndirForestsK_example3_two`,
  `example3_no_common_component_vertexSet`, `example3MinLoopOrientation_eq_component_orient`,
  `example3MinLoopOrientation_not_min`
- `barrier_exists_pred_minEnteringForest_edge_ssubset`,
  `barrier_exists_succ_minEnteringForest_edge_ssubset`,
  `barrier_minEnteringForest_edge_ssubset_forward`,
  `barrier_minEnteringForest_edge_ssubset_forward_of_connected`,
  `barrier_minEnteringForest_edge_ssubset_backward`
- `nonNestedDigraph4`, `nonNestedWeight4`, `non_barrier_minEnteringForest_not_nested`
- `roadNetwork_effectiveCost_decomposition`, `roadNetwork_fullConnection_minimizes_direct`

## Source correspondence

- `main.tex` (snapshot dated 2025-04-20):
  - Sections 7.2–7.3 (`lines 863–945`, Fig. 3): `example3Graph`, `example3Potential`,
    `minEnteringForestsK_example3_two`, `minUndirForestsK_example3_two`,
    `example3_no_common_component_vertexSet`, `example3MinLoopOrientation_eq_component_orient`,
    `example3MinLoopOrientation_not_min`.
  - Section 8 (`lines 1114–1119`): `toSimpleGraphInclusive_restrictVerts_mem_minUndirTreesOn`,
    `barrier_minEnteringForest_edge_ssubset_forward`,
    `barrier_minEnteringForest_edge_ssubset_backward`, `nonNestedDigraph4`,
    `non_barrier_minEnteringForest_not_nested`.
  - Section 9 (`lines 1120–1132`): `roadNetwork_effectiveCost_decomposition`,
    `roadNetwork_fullConnection_minimizes_direct`.

-/

public section

open Finset Function Relation Digraph SimpleGraph

namespace Papers.arxiv_2504_14484

section GeneralHelpers
variable {V : Type*}

/-- Digraph on `V` containing only the single directed arc `a → b`. -/
def singleArcDigraph (a b : V) : Digraph V where Adj i j := i = a ∧ j = b
lemma singleArcDigraph_def (a b : V) : singleArcDigraph a b = ⟨fun i j ↦ i = a ∧ j = b⟩ := by rfl
@[simp, grind =] theorem singleArcDigraph_adj (a b i j : V) :
    (singleArcDigraph a b).Adj i j ↔ i = a ∧ j = b := by rfl
/-- A single off-diagonal arc `a → b` (`a ≠ b`) forms an entering forest. -/
theorem isEnteringForest_singleArcDigraph {a b : V} (hne : a ≠ b) :
    (singleArcDigraph a b).IsEnteringForest := by
  rw [Digraph.isEnteringForest_iff]; refine ⟨fun x hx ↦ ?_, fun _ _ _ h₁ h₂ ↦ h₁.2.trans h₂.2.symm⟩
  obtain ⟨w, hxw, hwx⟩ := TransGen.head'_iff.mp hx
  rcases Relation.ReflTransGen.cases_head hwx with rfl | ⟨_, hwz, _⟩
  exacts [hne (hxw.1.symm.trans hxw.2), hne (hwz.1.symm.trans hxw.2)]

variable [Fintype V]
/-- Every vertex except `a` is an entering root of `singleArcDigraph a b`. -/
theorem enteringRootFinset_singleArcDigraph [DecidableEq V] (a b : V) :
    (singleArcDigraph a b).enteringRootFinset = Finset.univ.erase a := by
  ext r; simp only [Digraph.mem_enteringRootFinset_iff, Digraph.isSink_iff, singleArcDigraph_adj,
    Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun h ha ↦ h b ⟨ha, rfl⟩, fun h _ ⟨ha, _⟩ ↦ h ha⟩
/-- Total arc weight of `singleArcDigraph a b` equals `v a b`. -/
theorem arcWeight_singleArcDigraph (v : V → V → ℝ) (a b : V) :
    arcWeight v (singleArcDigraph a b) = v a b := arcWeight_of_single_arc v fun _ _ ↦ by simp
/-- Every `(N - 1)`-tree entering subforest of a loopless digraph is a single arc `a → b`. -/
theorem mem_enteringForestsK_card_sub_one_iff {D F : Digraph V} (hD : D.IsLoopless)
    (hN : 2 ≤ Fintype.card V) : F ∈ enteringForestsK D (Fintype.card V - 1) ↔
      ∃ a b : V, D.Adj a b ∧ F = singleArcDigraph a b := by
  classical
  refine ⟨fun hF ↦ ?_, fun ⟨a, b, hadj, hF⟩ ↦ ?_⟩
  · obtain ⟨hF_le, hF_ef, hF_card⟩ := mem_enteringForestsK_iff.mp hF
    have harc := hF_ef.arcCount_add_card_enteringRootFinset
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_eq_one.mp
      (Digraph.arcCount_eq_card_filter F ▸ (by omega : F.arcCount = 1))
    have hm : ∀ i j, F.Adj i j ↔ (i, j) = (a, b) := fun i j ↦ by
      simpa using Finset.ext_iff.mp hab (i, j)
    exact ⟨a, b, hF_le ((hm a b).mpr rfl), by ext i j; simp [hm i j, Prod.ext_iff]⟩
  · subst hF; refine mem_enteringForestsK_iff.mpr
      ⟨fun i j hij ↦ by obtain ⟨rfl, rfl⟩ := (singleArcDigraph_adj a b i j).mp hij; exact hadj,
        isEnteringForest_singleArcDigraph (hD.ne_of_adj hadj), ?_⟩
    rw [enteringRootFinset_singleArcDigraph a b, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ]
private lemma minEnteringForestsK_card_sub_one_eq_singleton {D : Digraph V} {v : V → V → ℝ}
    (hD : D.IsLoopless) (hN : 2 ≤ Fintype.card V) {a b : V} (hadj : D.Adj a b)
    (hmin : ∀ i j : V, D.Adj i j → (i, j) ≠ (a, b) → v a b < v i j) :
    minEnteringForestsK D v (Fintype.card V - 1) = {singleArcDigraph a b} := by
  have h0 := (mem_enteringForestsK_card_sub_one_iff hD hN).mpr ⟨a, b, hadj, rfl⟩
  ext F; simp only [isMinEnteringForestK_iff_forall, Finset.mem_singleton]
  refine ⟨fun ⟨hF, hle⟩ ↦ ?_, fun h ↦ h ▸ ⟨h0, fun G hG ↦ ?_⟩⟩
  · obtain ⟨i, j, hij, rfl⟩ := (mem_enteringForestsK_card_sub_one_iff hD hN).mp hF
    by_cases heq : (i, j) = (a, b)
    · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; rfl
    · have hle0 := hle _ h0; rw [arcWeight_singleArcDigraph, arcWeight_singleArcDigraph] at hle0
      linarith [hmin i j hij heq]
  · obtain ⟨i, j, hij, rfl⟩ := (mem_enteringForestsK_card_sub_one_iff hD hN).mp hG
    rw [arcWeight_singleArcDigraph, arcWeight_singleArcDigraph]; by_cases heq : (i, j) = (a, b)
    · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; exact le_rfl
    · exact le_of_lt (hmin i j hij heq)
private lemma image_arcFinset_of_isOriented [DecidableEq V] {F : Digraph V} (hF : F.IsOriented) :
    simpleGraphEdgeFinset F.toSimpleGraphInclusive = (arcFinset F).image (fun e ↦ s(e.1, e.2)) ∧
      Set.InjOn (fun e : V × V ↦ s(e.1, e.2)) (arcFinset F) := by
  refine ⟨?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · ext e; induction e using Sym2.ind with | _ u w =>
    simp only [mem_simpleGraphEdgeFinset_iff, SimpleGraph.mem_edgeSet, Finset.mem_image,
      Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Prod.exists, mem_arcFinset_iff]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ ⟨u, w, h1, rfl⟩) fun h2 ↦ ⟨w, u, h2, Sym2.eq_swap⟩,
      fun ⟨a, b, hab, heq⟩ ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hF.isLoopless.ne_of_adj hab, .inl hab⟩, ⟨(hF.isLoopless.ne_of_adj hab).symm, .inr hab⟩]
  · rw [Finset.mem_coe, mem_arcFinset_iff] at he₁ he₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Prod.ext h1 h2, (hF he₁ (h1 ▸ h2 ▸ he₂)).elim]
private lemma card_simpleGraphEdgeFinset_of_isOriented {F : Digraph V} (hF : F.IsOriented) :
    (simpleGraphEdgeFinset F.toSimpleGraphInclusive).card = F.arcCount := by
  classical
  obtain ⟨heq, hinj⟩ := image_arcFinset_of_isOriented hF
  rw [heq, Finset.card_image_of_injOn hinj, Digraph.arcCount_eq_card_filter]; congr 1
/-- Removing arc orientations from a $k$-tree entering forest yields an undirected $k$-forest. -/
theorem toSimpleGraphInclusive_mem_undirForestsK {G : SimpleGraph V} {F : Digraph V} {k : ℕ}
    (hF : F ∈ enteringForestsK G.toDigraph k) : F.toSimpleGraphInclusive ∈ undirForestsK G k := by
  obtain ⟨hFG, hF_ef, hF_card⟩ := mem_enteringForestsK_iff.mp hF
  have hacyc := hF_ef.isAcyclic_toSimpleGraphInclusive
  have heuler := hacyc.ncard_edgeSet_add_card_connectedComponent
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  rw [← card_simpleGraphEdgeFinset_eq_ncard,
    card_simpleGraphEdgeFinset_of_isOriented hF_ef.isOriented, hcardV] at heuler
  have harc := hF_ef.arcCount_add_card_enteringRootFinset
  exact mem_undirForestsK_iff.mpr ⟨fun _ _ h ↦ h.2.elim (fun h1 ↦ hFG h1) fun h2 ↦ (hFG h2).symm,
    hacyc, by omega⟩
/-- Removing orientation on each tree component of a minimal barrier forest gives a minimal tree. -/
theorem toSimpleGraphInclusive_restrictVerts_mem_minUndirTreesOn {G : SimpleGraph V}
    {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i) {k : ℕ} {F : Digraph V}
    (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k) {r : V}
    (hr : r ∈ F.enteringRootFinset) :
    (F.restrictVerts (F.enteringTreeFinset r : Set V)).toSimpleGraphInclusive ∈
        minUndirTreesOn G p (F.enteringTreeFinset r) ∧
      ∀ t ∈ F.enteringTreeFinset r, p r r ≤ p t t := by
  obtain ⟨hFG, hF_ef, _⟩ := mem_enteringForestsK_iff.mp (mem_minEnteringForestsK_iff.mp hF).1
  let Sr := F.enteringTreeFinset r; have hr_sink := Digraph.mem_enteringRootFinset_iff.mp hr
  have hrS : r ∈ Sr := Digraph.mem_enteringTreeFinset_iff.mpr .refl
  have hbase := hF_ef.isEnteringTreeOn_enteringTreeVerts hr_sink
  rw [← Digraph.coe_enteringTreeFinset F r] at hbase
  have hTr := Digraph.isEnteringTreeOn_iff_induce.mpr ⟨le_trans (F.restrictVerts_le _) hFG,
    hbase.supportedOn, hrS, hbase.induce_isEnteringTreeAt⟩
  have hout : F.outCutSet (Sr : Set V) = ∅ := by
    simpa [Sr, Digraph.coe_enteringTreeFinset] using
      hF_ef.outCutSet_enteringTreeVerts_eq_empty hr_sink
  have hp3 := property3 hF hr; have hU_min := (theorem3 hp hrS hTr).mp
    (mem_minEnteringTreesOnAt_iff.mpr ⟨mem_enteringTreesOn_iff.mpr hTr, by
      rw [← arcWeightOn_eq_arcWeight_restrictVerts (barrierWeight p) F Sr hout, hp3.2.2.2]⟩)
  refine ⟨hU_min, fun t ht ↦ ?_⟩; have hle : lambdaBulletAt G.toDigraph (barrierWeight p) Sr r ≤
      lambdaBulletAt G.toDigraph (barrierWeight p) Sr t := by
    rw [hp3.2.2.2, ← hp3.2.2.1, lambdaBullet_def]; exact Finset.inf_le ht
  rw [lambdaBulletAt_eq_nu G hp hrS, lambdaBulletAt_eq_nu G hp ht,
    (mem_minUndirTreesOn_iff.mp hU_min).2.symm, ← WithTop.coe_add, ← WithTop.coe_add,
    WithTop.coe_le_coe] at hle; linarith
end GeneralHelpers

/-- Connected 3-vertex path graph on `Fin 3` (`0`–`1`–`2`). -/
def example3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega⟩
@[simp, grind =] theorem example3Graph_adj (i j : Fin 3) : example3Graph.Adj i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by rfl
/-- `example3Graph` is a connected simple graph on `Fin 3`. -/
theorem example3Graph_connected : example3Graph.Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    have hr : ∀ w : Fin 3, example3Graph.Reachable 1 w := fun w ↦ by
      fin_cases w
      exacts [SimpleGraph.Adj.reachable (by simp), .refl 1, SimpleGraph.Adj.reachable (by simp)]
    (hr u).symm.trans (hr v)
/-- Edge set of `example3Graph` consists of `{0, 1}` and `{1, 2}`. -/
theorem simpleGraphEdgeFinset_example3Graph :
    simpleGraphEdgeFinset example3Graph = {s(0, 1), s(1, 2)} := by
  ext e; induction e using Sym2.ind with | _ i j => fin_cases i <;> fin_cases j <;> simp
/-- Symmetric potential matrix on `Fin 3` with loop weights `4, 1, 2` and edge weights `5, 4`. -/
def example3Potential (i j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 0 then 4 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then 2
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 5
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 4 else 0
lemma example3Potential_def (i j : Fin 3) : example3Potential i j =
    if i = 0 ∧ j = 0 then 4 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 5
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 4 else 0 := by rfl
/-- The potential matrix `example3Potential` is symmetric. -/
theorem example3Potential_symm (i j : Fin 3) : example3Potential i j = example3Potential j i := by
  fin_cases i <;> fin_cases j <;> norm_num [example3Potential_def]
/-- Exact potential-barrier arc weights on the four arcs of `example3Graph.toDigraph`. -/
theorem example3_barrierWeight_values :
    barrierWeight example3Potential 0 1 = 1 ∧ barrierWeight example3Potential 1 0 = 4 ∧
      barrierWeight example3Potential 1 2 = 3 ∧ barrierWeight example3Potential 2 1 = 2 := by
  norm_num [barrierWeight_apply, example3Potential_def]
/-- Spanning 2-tree entering forest on `Fin 3` consisting of the single arc `0 → 1`. -/
def example3DirForest2 : Digraph (Fin 3) := singleArcDigraph 0 1
lemma example3DirForest2_def : example3DirForest2 = singleArcDigraph 0 1 := by rfl
@[simp] theorem example3DirForest2_adj (i j : Fin 3) :
    example3DirForest2.Adj i j ↔ i = 0 ∧ j = 1 := by rfl
/-- Root set `{1, 2}`, component vertex sets `{0, 1}` and `{2}`, and weight `1` of
`example3DirForest2`. -/
theorem example3DirForest2_properties :
    example3DirForest2.enteringRootFinset = {1, 2} ∧
      example3DirForest2.enteringTreeFinset 1 = {0, 1} ∧
      example3DirForest2.enteringTreeFinset 2 = {2} ∧
      arcWeight (barrierWeight example3Potential) example3DirForest2 = 1 := by
  have hrt : ∀ x r : Fin 3, ReflTransGen example3DirForest2.Adj x r ↔ x = r ∨ (x = 0 ∧ r = 1) := by
    refine fun x r ↦ ⟨fun h ↦ ?_, fun h ↦ by
      rcases h with rfl | ⟨rfl, rfl⟩; exacts [.refl, .single (by simp)]⟩
    induction h with | refl => exact .inl rfl | tail _ hbc ih => simp at hbc; rcases ih <;> simp_all
  refine ⟨by rw [example3DirForest2_def, enteringRootFinset_singleArcDigraph 0 1]; ext x
             fin_cases x <;> simp,
    by ext x; fin_cases x <;> simp [Digraph.mem_enteringTreeFinset_iff, hrt],
    by ext x; fin_cases x <;> simp [Digraph.mem_enteringTreeFinset_iff, hrt],
    by rw [example3DirForest2_def, arcWeight_singleArcDigraph, example3_barrierWeight_values.1]⟩
/-- Unique minimal 2-tree entering forest of `example3Graph.toDigraph`. -/
theorem minEnteringForestsK_example3_two :
    minEnteringForestsK example3Graph.toDigraph (barrierWeight example3Potential) 2 =
      {example3DirForest2} := by
  rw [example3DirForest2_def]; exact minEnteringForestsK_card_sub_one_eq_singleton (V := Fin 3)
    (fun v hv ↦ example3Graph.loopless.irrefl v hv) (by decide) (a := 0) (b := 1) (by simp)
    fun i j hij hne ↦ by
      fin_cases i <;> fin_cases j <;> simp [example3Potential_def] at hij hne ⊢ <;> norm_num
/-- Spanning 2-tree undirected forest on `Fin 3` consisting of the single edge `{1, 2}`. -/
def example3UndirForest2 : SimpleGraph (Fin 3) where
  Adj i j := (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega⟩
@[simp, grind =] theorem example3UndirForest2_adj (i j : Fin 3) :
    example3UndirForest2.Adj i j ↔ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by rfl
/-- Entering 2-forest orienting each component of `example3UndirForest2` to its min-loop vertex. -/
def example3MinLoopOrientation : Digraph (Fin 3) := singleArcDigraph 2 1
lemma example3MinLoopOrientation_def : example3MinLoopOrientation = singleArcDigraph 2 1 := by rfl
private lemma example3MinLoopOrientation_mem :
    example3MinLoopOrientation ∈ enteringForestsK example3Graph.toDigraph 2 ∧
      example3MinLoopOrientation.toSimpleGraphInclusive = example3UndirForest2 := by
  refine ⟨?_, by ext i j; fin_cases i <;> fin_cases j <;>
    simp [example3MinLoopOrientation_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]⟩
  rw [example3MinLoopOrientation_def]; exact (mem_enteringForestsK_card_sub_one_iff (V := Fin 3)
    (fun v hv ↦ example3Graph.loopless.irrefl v hv) (by decide)).mpr ⟨2, 1, by simp, rfl⟩
/-- Edge set of `example3UndirForest2` is `{s(1, 2)}`. -/
theorem simpleGraphEdgeFinset_example3UndirForest2 :
    simpleGraphEdgeFinset example3UndirForest2 = {s(1, 2)} := by
  ext e; induction e using Sym2.ind with | _ i j => fin_cases i <;> fin_cases j <;> simp
/-- `example3UndirForest2` is a spanning 2-tree undirected forest of `example3Graph`. -/
theorem example3UndirForest2_mem_undirForestsK :
    example3UndirForest2 ∈ undirForestsK example3Graph 2 :=
  example3MinLoopOrientation_mem.2 ▸
    toSimpleGraphInclusive_mem_undirForestsK example3MinLoopOrientation_mem.1
/-- Undirected weight of `example3UndirForest2` under `example3Potential` equals `4`. -/
theorem undirWeight_example3UndirForest2 :
    undirWeight example3Potential example3UndirForest2 = 4 := by
  rw [undirWeight_eq_sum, simpleGraphEdgeFinset_example3UndirForest2, Finset.sum_singleton,
    undirEdgeWeight_mk_of_symm example3Potential_symm]; norm_num [example3Potential_def]
/-- `example3UndirForest2` is the unique minimum 2-tree spanning undirected forest. -/
theorem minUndirForestsK_example3_two :
    minUndirForestsK example3Graph example3Potential 2 = {example3UndirForest2} := by
  have hU2_mem := example3UndirForest2_mem_undirForestsK
  have hU2_w := undirWeight_example3UndirForest2
  have h_char : ∀ W ∈ undirForestsK example3Graph 2,
      W = example3UndirForest2 ∨ undirWeight example3Potential W = 5 := fun W hW ↦ by
    have hc := undirForestK_card_edgeFinset hW; rw [Fintype.card_fin] at hc
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (by omega : (simpleGraphEdgeFinset W).card = 1)
    have he_mem := mem_simpleGraphEdgeFinset_iff.mpr (SimpleGraph.edgeSet_mono
      (mem_undirForestsK_iff.mp hW).1 (mem_simpleGraphEdgeFinset_iff.mp
        (he ▸ Finset.mem_singleton_self e)))
    rw [simpleGraphEdgeFinset_example3Graph, Finset.mem_insert, Finset.mem_singleton] at he_mem
    rcases he_mem with rfl | rfl
    · right; rw [undirWeight_eq_sum, he, Finset.sum_singleton,
        undirEdgeWeight_mk_of_symm example3Potential_symm]; norm_num [example3Potential_def]
    · left; rw [← SimpleGraph.edgeSet_inj, ← coe_simpleGraphEdgeFinset,
        ← coe_simpleGraphEdgeFinset, he, simpleGraphEdgeFinset_example3UndirForest2]
  ext U; simp only [isMinUndirForestK_iff_forall, Finset.mem_singleton]
  refine ⟨fun ⟨hU, hmin⟩ ↦ (h_char U hU).elim id fun hw5 ↦ by linarith [hmin _ hU2_mem],
    fun h ↦ h ▸ ⟨hU2_mem, fun W hW ↦ by rcases h_char W hW with rfl | hw5 <;> linarith⟩⟩
/-- Complete component mismatch between minimal directed and undirected 2-forests on `Fin 3`. -/
theorem example3_no_common_component_vertexSet {F : Digraph (Fin 3)}
    (hF : F ∈ minEnteringForestsK example3Graph.toDigraph (barrierWeight example3Potential) 2)
    {U : SimpleGraph (Fin 3)} (hU : U ∈ minUndirForestsK example3Graph example3Potential 2)
    {r : Fin 3} (hr : r ∈ F.enteringRootFinset) (C : U.ConnectedComponent) :
    (F.enteringTreeFinset r : Set (Fin 3)) ≠ C.supp := by
  obtain rfl := Finset.mem_singleton.mp (minEnteringForestsK_example3_two ▸ hF)
  obtain rfl := Finset.mem_singleton.mp (minUndirForestsK_example3_two ▸ hU)
  have hp := example3DirForest2_properties; rw [hp.1] at hr
  rcases Finset.mem_insert.mp hr with rfl | hr2
  · rw [hp.2.1]; intro heq
    have h0C : (0 : Fin 3) ∈ C.supp := heq ▸ (by simp)
    have h1C : (1 : Fin 3) ∈ C.supp := heq ▸ (by simp)
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h0C h1C
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (h0C.trans h1C.symm)
    have hiso : ∀ {x y : Fin 3}, example3UndirForest2.Walk x y → x = 0 → y = 0 := by
      intro x y p hx; induction p with | nil => exact hx | cons hab _ => subst hx; simp at hab
    exact absurd (hiso w rfl) (by decide)
  · rw [Finset.mem_singleton.mp hr2, hp.2.2.1]; intro heq
    have h2C : (2 : Fin 3) ∈ C.supp := heq ▸ (by simp)
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h2C
    have h1C : (1 : Fin 3) ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← h2C, SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.Adj.reachable (by simp)
    have h12 : (1 : Fin 3) ∈ (({2} : Finset (Fin 3)) : Set (Fin 3)) := heq.symm ▸ h1C; simp at h12
/-- Orienting components `{0}` and `{1, 2}` of `example3UndirForest2` toward min-loop vertices. -/
theorem example3MinLoopOrientation_eq_component_orient :
    (∀ t ∈ ({0} : Finset (Fin 3)), example3Potential 0 0 ≤ example3Potential t t) ∧
      (∀ t ∈ ({1, 2} : Finset (Fin 3)), example3Potential 1 1 ≤ example3Potential t t) ∧
      example3MinLoopOrientation =
        SimpleGraph.orientToRootOn (example3UndirForest2.restrictVerts ({0} : Set (Fin 3)))
            ({0} : Set (Fin 3)) (Set.mem_singleton 0) ⊔
          SimpleGraph.orientToRootOn (example3UndirForest2.restrictVerts ({1, 2} : Set (Fin 3)))
            ({1, 2} : Set (Fin 3)) (by simp : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3))) := by
  have h1_mem : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by simp
  refine ⟨fun t ht ↦ by rw [Finset.mem_singleton.mp ht], fun t ht ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.mp ht with rfl | ht2
    exacts [le_rfl, by rw [Finset.mem_singleton.mp ht2]; norm_num [example3Potential_def]]
  · ext u w; simp only [example3MinLoopOrientation_def, singleArcDigraph_adj, Digraph.sup_adj,
      SimpleGraph.orientToRootOn_def, SimpleGraph.liftDigraph_adj, SimpleGraph.orientToRoot_adj,
      SimpleGraph.induce_adj, SimpleGraph.restrictVerts_adj]
    refine ⟨fun ⟨hu, hw⟩ ↦ ?_, fun h ↦ ?_⟩
    · subst hu; subst hw; refine Or.inr ⟨by simp, h1_mem, ⟨by simp, by simp, h1_mem⟩, ?_⟩
      rw [SimpleGraph.dist_self, zero_add, eq_comm, SimpleGraph.dist_eq_one_iff_adj]; simp
    · rcases h with ⟨rfl, rfl, h⟩ | ⟨_, _, ⟨hadj, _, _⟩, hdist⟩
      · exact (example3UndirForest2.loopless.irrefl 0 h.1.1).elim
      · rcases (example3UndirForest2_adj u w).mp hadj with ⟨rfl, rfl⟩ | h
        exacts [by rw [SimpleGraph.dist_self] at hdist; omega, h]
/-- Componentwise min-loop orientation of `example3UndirForest2` has weight `2 > 1`. -/
theorem example3MinLoopOrientation_not_min :
    example3MinLoopOrientation.toSimpleGraphInclusive = example3UndirForest2 ∧
      example3MinLoopOrientation ∈ enteringForestsK example3Graph.toDigraph 2 ∧
      arcWeight (barrierWeight example3Potential) example3MinLoopOrientation = 2 ∧
      example3MinLoopOrientation ∉
        minEnteringForestsK example3Graph.toDigraph (barrierWeight example3Potential) 2 := by
  refine ⟨example3MinLoopOrientation_mem.2, example3MinLoopOrientation_mem.1,
    by rw [example3MinLoopOrientation_def, arcWeight_singleArcDigraph,
      example3_barrierWeight_values.2.2.2], ?_⟩
  rw [minEnteringForestsK_example3_two, Finset.mem_singleton]; intro heq
  have h21 : example3MinLoopOrientation.Adj 2 1 := by simp [example3MinLoopOrientation_def]
  rw [heq] at h21; simp at h21

section NestedAndRoadNetworks
variable {V : Type*} [Fintype V]
private def addExitArc (T : Digraph V) (a b : V) : Digraph V :=
  ⟨fun u w ↦ T.Adj u w ∨ (u = a ∧ w = b)⟩
private lemma addExitArc_props {D T : Digraph V} {S : Finset V} {a b : V} (v : V → V → ℝ)
    (hT : D.IsEnteringTreeOn (S : Set V) a T) (hbS : b ∉ S) (hab : D.Adj a b) :
    (addExitArc T a b).restrictVerts (S : Set V) = T ∧
      IsExitingTreeOn D S a (addExitArc T a b) ∧
      D.IsEnteringTreeOn (insert b (S : Set V)) b (addExitArc T a b) ∧
      arcWeight v (addExitArc T a b) = arcWeight v T + v a b ∧
      arcWeightOn v (addExitArc T a b) S = arcWeight v (addExitArc T a b) := by
  classical
  have hres : (addExitArc T a b).restrictVerts (S : Set V) = T := by
    ext u w; simp only [Digraph.restrictVerts_adj, Finset.mem_coe, addExitArc]
    exact ⟨fun ⟨h, _, hw⟩ ↦ h.elim id fun h' ↦ (hbS (h'.2 ▸ hw)).elim,
      fun h ↦ ⟨Or.inl h, (hT.supportedOn h).1, (hT.supportedOn h).2⟩⟩
  have hex := isExitingTreeOn_iff_exists_restrictVerts.mpr
    ⟨Finset.mem_coe.mp hT.root_mem, b, hbS, hab, hres.symm ▸ hT, fun _ _ ↦ by rw [hres]; rfl⟩
  have hex' := hex; obtain ⟨b', _, hTon, _⟩ := hex'; have hab_ex : (addExitArc T a b).Adj a b :=
    Or.inr ⟨rfl, rfl⟩
  have hbb' : b = b' := (Set.mem_insert_iff.mp (hTon.supportedOn hab_ex).2).elim id fun hin ↦
    (hbS (Finset.mem_coe.mp hin)).elim
  subst hbb'; have hw := arcWeight_of_isExitingTreeOn v hex hab_ex hbS; rw [hres] at hw
  have hcompl : arcWeightOn v (addExitArc T a b) (Finset.univ \ S) = 0 := by
    simp only [arcWeightOn_def]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr ?_
    exact fun hij ↦ (Set.mem_insert_iff.mp (hTon.supportedOn hij).1).elim
      (fun h ↦ (hTon.isSink j (h ▸ hij)).elim)
      fun hi_in ↦ ((Finset.mem_sdiff.mp hi).2 (Finset.mem_coe.mp hi_in)).elim
  have htot := arcWeightOn_add_compl v (addExitArc T a b) S
  exact ⟨hres, hex, hTon, hw, by linarith⟩
private lemma edgeFinset_ssubset_of_cut {F₀ T₁ T₂ F₂ : Digraph V} {S : Finset V} {a b : V}
    (hin : F₀.inCutSet (S : Set V) = ∅) (hsupp₁ : T₁.SupportedOn (S : Set V))
    (hundir : T₁.toSimpleGraphInclusive = T₂.toSimpleGraphInclusive)
    (haS : a ∈ S) (hbS : b ∉ S) (hne : a ≠ b)
    (hF₂_out : ∀ u ∉ S, ∀ w : V, F₂.Adj u w ↔ F₀.Adj u w)
    (hF₂_in : ∀ u ∈ S, ∀ w : V, F₂.Adj u w ↔ T₂.Adj u w ∨ (u = a ∧ w = b)) :
    simpleGraphEdgeFinset (F₀.replaceOutArcs T₁ (S : Set V)).toSimpleGraphInclusive ⊂
      simpleGraphEdgeFinset F₂.toSimpleGraphInclusive := by
  let F₁ := F₀.replaceOutArcs T₁ (S : Set V)
  have hdir : ∀ {x y : V}, x ≠ y → F₁.Adj x y → F₂.toSimpleGraphInclusive.Adj x y := by
    intro x y hxy h1; rw [Digraph.replaceOutArcs_adj] at h1
    rcases h1 with ⟨hx, ht₁⟩ | ⟨hx, hf₀⟩
    · have hy : y ∈ S := Finset.mem_coe.mp (hsupp₁ ht₁).2
      have hu : T₂.toSimpleGraphInclusive.Adj x y := hundir ▸ ⟨hxy, .inl ht₁⟩
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hu ⊢
      exact ⟨hxy, hu.2.imp (fun h ↦ (hF₂_in x hx y).mpr (.inl h))
        fun h ↦ (hF₂_in y hy x).mpr (.inl h)⟩
    · exact ⟨hxy, .inl ((hF₂_out x hx y).mpr hf₀)⟩
  have hle : F₁.toSimpleGraphInclusive ≤ F₂.toSimpleGraphInclusive := fun u w ⟨huw, h⟩ ↦
    h.elim (hdir huw) fun hwu ↦ (hdir huw.symm hwu).symm
  refine (Finset.ssubset_iff_of_subset fun e he ↦ mem_simpleGraphEdgeFinset_iff.mpr
    (SimpleGraph.edgeSet_mono hle (mem_simpleGraphEdgeFinset_iff.mp he))).mpr ⟨s(a, b), ?_, ?_⟩
  · rw [mem_simpleGraphEdgeFinset_iff, SimpleGraph.mem_edgeSet]
    exact ⟨hne, .inl ((hF₂_in a haS b).mpr (.inr ⟨rfl, rfl⟩))⟩
  · rw [mem_simpleGraphEdgeFinset_iff, SimpleGraph.mem_edgeSet, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj]; rintro ⟨_, h | h⟩ <;> rw [Digraph.replaceOutArcs_adj] at h
    · exact h.elim (fun h1 ↦ hbS (Finset.mem_coe.mp (hsupp₁ h1.2).2)) fun h2 ↦ h2.1 haS
    · refine h.elim (fun h1 ↦ hbS h1.1) fun h2 ↦ ?_
      have hm : b ∈ F₀.inCutSet (S : Set V) := ⟨hbS, a, haS, h2.2⟩; rw [hin] at hm; exact hm
private lemma exists_enteringForestsK_ge_of_nonempty {D : Digraph V} {m n : ℕ}
    (hmn : m ≤ n) (hnN : n ≤ Fintype.card V) (hne : (enteringForestsK D m).Nonempty) :
    (enteringForestsK D n).Nonempty := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn; revert hnN; induction d with
  | zero => intro _; simpa using hne
  | succ d ih =>
    intro hnN; obtain ⟨G, hG⟩ := ih (by omega)
    obtain ⟨hGD, hG_ef, hG_card⟩ := mem_enteringForestsK_iff.mp hG
    have harc := hG_ef.arcCount_add_card_enteringRootFinset
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp
      (Digraph.arcCount_eq_card_filter G ▸ (by omega : 0 < G.arcCount))
    have hab_adj : G.Adj a b := (Finset.mem_filter.mp hab).2
    have ha_not : a ∉ G.enteringRootFinset :=
      fun hm ↦ (Digraph.mem_enteringRootFinset_iff.mp hm) b hab_adj
    have hF_roots : (G.deleteArc a b).enteringRootFinset = insert a G.enteringRootFinset := by
      ext r; simp only [Digraph.mem_enteringRootFinset_iff, Digraph.isSink_iff,
        Digraph.deleteArc_adj, Finset.mem_insert]
      exact ⟨fun hr ↦ if hra : r = a then .inl hra else .inr fun w h ↦ hr w ⟨h, fun h' ↦ hra h'.1⟩,
        fun h w ⟨h1, h2⟩ ↦ h.elim (fun h' ↦ h2 ⟨h', hG_ef.eq_of_adj_left (h' ▸ h1) hab_adj⟩)
          fun hr ↦ hr w h1⟩
    refine ⟨G.deleteArc a b, mem_enteringForestsK_iff.mpr ⟨le_trans (G.deleteArc_le a b) hGD,
      hG_ef.anti (G.deleteArc_le a b), ?_⟩⟩
    rw [hF_roots, Finset.card_insert_of_notMem ha_not, hG_card]; omega
private lemma enteringForestsK_nonempty_of_connected {G : SimpleGraph V} (hG : G.Connected)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card V) :
    (enteringForestsK G.toDigraph k).Nonempty := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le; have : Nonempty V := hG.nonempty
  let r := Classical.arbitrary V; have hF₁_at := SimpleGraph.isEnteringTreeAt_orientToRoot hT r
  exact exists_enteringForestsK_ge_of_nonempty hk1 hkN ⟨T.orientToRoot r,
    mem_enteringForestsK_iff.mpr ⟨fun u w huw ↦
      hTG ((SimpleGraph.orientToRoot_adj T r u w).mp huw).1,
      hF₁_at.isEnteringTree.isEnteringForest,
      (Digraph.isEnteringTree_iff_isEnteringForest_and_card_enteringRootFinset.mp
        hF₁_at.isEnteringTree).2⟩⟩

/-- Single-step forward edge-extension lemma for minimal entering forests on barrier digraphs. -/
theorem barrier_exists_pred_minEnteringForest_edge_ssubset {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {k : ℕ} (hk : 1 ≤ k)
    (hne : (enteringForestsK G.toDigraph (k - 1)).Nonempty)
    {F : Digraph V} (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k) :
    ∃ F' ∈ minEnteringForestsK G.toDigraph (barrierWeight p) (k - 1),
      simpleGraphEdgeFinset F.toSimpleGraphInclusive ⊂
        simpleGraphEdgeFinset F'.toSimpleGraphInclusive := by
  classical
  obtain ⟨G₀, hG₀_min, y, hy_roots, hG₀_desc⟩ := property4_forward hk hne hF
  let Sy := F.enteringTreeFinset y; have hy := Digraph.mem_enteringRootFinset_iff.mpr hy_roots
  obtain ⟨hFG, hF_ef, hF_card⟩ := mem_enteringForestsK_iff.mp (mem_minEnteringForestsK_iff.mp hF).1
  have hin_F : F.inCutSet (Sy : Set V) = ∅ := by
    simpa [Sy, Digraph.coe_enteringTreeFinset] using F.inCutSet_enteringTreeVerts_eq_empty y
  have hout_F : F.outCutSet (Sy : Set V) = ∅ := by
    simpa [Sy, Digraph.coe_enteringTreeFinset] using
      hF_ef.outCutSet_enteringTreeVerts_eq_empty hy_roots
  have hU_min := (toSimpleGraphInclusive_restrictVerts_mem_minUndirTreesOn hp hF hy).1
  have hUF_tree := mem_undirTreesOn_iff.mp (mem_minUndirTreesOn_iff.mp hU_min).1
  have hth2 := (theorem2 hF hy hG₀_desc).mp hG₀_min
  have hbnd_ne : (boundaryEdgeFinset G Sy).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; have hlam := claim6 G hp Sy
    rw [show boundaryEdgeMinWeight G p Sy = ⊤ by simp [boundaryEdgeMinWeight_def, hemp],
      WithTop.add_top, ← hth2.1] at hlam; exact WithTop.coe_ne_top hlam
  obtain ⟨⟨a, b⟩, hab_mem, hab_eq⟩ := Finset.exists_mem_eq_inf (boundaryEdgeFinset G Sy) hbnd_ne
    (fun e ↦ (p e.1 e.2 : WithTop ℝ))
  obtain ⟨haS, hbS, habG⟩ := mem_boundaryEdgeFinset_iff.mp hab_mem
  have ha_coe : a ∈ (Sy : Set V) := haS
  let Ta := SimpleGraph.orientToRootOn (F.restrictVerts (Sy : Set V)).toSimpleGraphInclusive
    (Sy : Set V) ha_coe
  have hTa_tree := SimpleGraph.isEnteringTreeOn_orientToRootOn hUF_tree ha_coe
  have hTa_min := (theorem3_orient hp hUF_tree ha_coe).mpr hU_min
  obtain ⟨_, _, hTexit_on, hTexit_w_add, hTexit_w_Sy⟩ :=
    addExitArc_props (barrierWeight p) hTa_tree hbS habG
  let Texit := addExitArc Ta a b; let F' := F.replaceOutArcs Texit (Sy : Set V)
  have hF'_pair := replaceOutArcs_mem_of_inCutSet hFG hF_ef hTexit_on.le
    hTexit_on.isEnteringForest hin_F
  have hF'_roots : F'.enteringRootFinset = F.enteringRootFinset.erase y := by
    ext x; simp only [Digraph.mem_enteringRootFinset_iff, Digraph.isSink_replaceOutArcs_iff,
      Finset.mem_coe, Finset.mem_erase, F']
    refine ⟨?_, fun ⟨hxy, hxF⟩ ↦ Or.inr ⟨fun hm ↦ hxy (hF_ef.eq_root_of_mem_enteringTreeVerts hxF
      hy_roots (Digraph.self_mem_enteringTreeVerts F x)
      (Digraph.mem_enteringTreeFinset_iff.mp hm)), hxF⟩⟩
    rintro (⟨hxS, hxT⟩ | ⟨hxS, hxF⟩)
    exacts [(hbS ((hxT.eq_of_reflTransGen (hTexit_on.reaches (Or.inr hxS))) ▸ hxS)).elim,
      ⟨fun h ↦ hxS (h ▸ Digraph.mem_enteringTreeFinset_iff.mpr .refl), hxF⟩]
  have hT_eq_G₀ : arcWeightOn (barrierWeight p) Texit Sy =
      arcWeightOn (barrierWeight p) G₀ Sy := WithTop.coe_inj.mp <| by
    rw [hTexit_w_Sy, hTexit_w_add, WithTop.coe_add, (mem_minEnteringTreesOnAt_iff.mp hTa_min).2,
      ← claim7 hp haS hab_eq.symm, hth2.1]
  have hF'_min : F' ∈ minEnteringForestsK G.toDigraph (barrierWeight p) (k - 1) :=
    mem_minEnteringForestsK_iff.mpr ⟨mem_enteringForestsK_iff.mpr
      ⟨hF'_pair.1, hF'_pair.2, by rw [hF'_roots, Finset.card_erase_of_mem hy, hF_card]⟩, by
      rw [arcWeight_replaceOutArcs (barrierWeight p) F Texit Sy, hT_eq_G₀,
        ← hG₀_desc.1.arcWeight_eq_add_sub, (mem_minEnteringForestsK_iff.mp hG₀_min).2]⟩
  have hF_rep : F.replaceOutArcs (F.restrictVerts (Sy : Set V)) (Sy : Set V) = F := by
    ext u w; by_cases hu : u ∈ (Sy : Set V) <;>
      simp only [Digraph.replaceOutArcs_adj, Digraph.restrictVerts_adj, hu, true_and,
        not_true_eq_false, not_false_eq_true, false_and, or_false, false_or, and_iff_left_iff_imp]
    intro huw; by_contra hw
    have hm : w ∈ F.outCutSet (Sy : Set V) := ⟨hw, u, hu, huw⟩; rw [hout_F] at hm; exact hm
  exact ⟨F', hF'_min, hF_rep ▸ edgeFinset_ssubset_of_cut (F₀ := F) (T₁ := F.restrictVerts _)
    (T₂ := Ta) (F₂ := F') hin_F (Digraph.supportedOn_restrictVerts _ _)
    (SimpleGraph.toSimpleGraphInclusive_orientToRootOn hUF_tree ha_coe).symm haS hbS
    (G.ne_of_adj habG)
    (fun u hu w ↦ by rw [Digraph.replaceOutArcs_adj]; simp [show u ∉ (Sy : Set V) from hu])
    (fun u hu w ↦ by
      rw [Digraph.replaceOutArcs_adj]; simp [Finset.mem_coe.mpr hu, Texit, addExitArc])⟩
/-- Single-step backward edge-deletion lemma for minimal entering forests on barrier digraphs. -/
theorem barrier_exists_succ_minEnteringForest_edge_ssubset {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ Fintype.card V)
    {F' : Digraph V} (hF' : F' ∈ minEnteringForestsK G.toDigraph (barrierWeight p) (k - 1)) :
    ∃ F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) k,
      simpleGraphEdgeFinset F.toSimpleGraphInclusive ⊂
        simpleGraphEdgeFinset F'.toSimpleGraphInclusive := by
  classical
  obtain ⟨F₀, hF₀_min, y, hy₀_roots, hDesc₀⟩ := property4_backward (by omega : 1 ≤ k) hkN hF'
  let Sy := F₀.enteringTreeFinset y; have hy₀ := Digraph.mem_enteringRootFinset_iff.mpr hy₀_roots
  obtain ⟨hF₀G, hF₀_ef, hF₀_card⟩ :=
    mem_enteringForestsK_iff.mp (mem_minEnteringForestsK_iff.mp hF₀_min).1
  obtain ⟨hF'G, hF'_ef, _⟩ := mem_enteringForestsK_iff.mp (mem_minEnteringForestsK_iff.mp hF').1
  have hyS_coe : y ∈ (Sy : Set V) := Digraph.mem_enteringTreeFinset_iff.mpr .refl
  have hin_F₀ : F₀.inCutSet (Sy : Set V) = ∅ := by
    simpa [Sy, Digraph.coe_enteringTreeFinset] using F₀.inCutSet_enteringTreeVerts_eq_empty y
  have hind := hDesc₀.2; rw [← Digraph.coe_enteringTreeFinset F₀ y] at hind
  obtain ⟨⟨a, ha_coe⟩, ha_at⟩ := Digraph.isEnteringTree_iff_exists_isEnteringTreeAt.mp hind
  have haS : a ∈ Sy := ha_coe; let Ta := F'.restrictVerts (Sy : Set V)
  have hTa_ind : Ta.induce (Sy : Set V) = F'.induce (Sy : Set V) := by
    ext ⟨u, hu⟩ ⟨w, hw⟩; simp [Ta, Digraph.induce_adj, Digraph.restrictVerts_adj, hu, hw]
  have hTa_tree : G.toDigraph.IsEnteringTreeOn (Sy : Set V) a Ta :=
    Digraph.isEnteringTreeOn_iff_induce.mpr ⟨le_trans (F'.restrictVerts_le _) hF'G,
      Digraph.supportedOn_restrictVerts _ _, ha_coe, hTa_ind.symm ▸ ha_at⟩
  have ha_ns : ¬ F'.IsSink a := fun hs ↦ Finset.disjoint_left.mp
    hDesc₀.1.disjoint_enteringRootFinset (Digraph.mem_enteringRootFinset_iff.mpr hs) haS
  rw [Digraph.isSink_iff] at ha_ns; push Not at ha_ns; obtain ⟨b, habF'⟩ := ha_ns
  have hbS : b ∉ Sy := fun hb ↦ hTa_tree.isSink b ⟨habF', haS, hb⟩; have habG := hF'G habF'
  have hF'_on_Sy : ∀ u ∈ Sy, ∀ w : V, F'.Adj u w ↔ Ta.Adj u w ∨ (u = a ∧ w = b) := fun u hu w ↦ by
    refine ⟨fun huw ↦ ?_, fun h ↦ h.elim (·.1) fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ habF'⟩
    by_cases hw : w ∈ Sy
    · exact .inl ⟨huw, hu, hw⟩
    · right; have hua : u = a := by
        by_contra hne
        rcases Relation.ReflTransGen.cases_head (hTa_tree.reaches (Finset.mem_coe.mpr hu)) with
          rfl | ⟨z, huz, _⟩
        exacts [hne rfl, hw (Finset.mem_coe.mp ((hF'_ef.eq_of_adj_left huw huz.1) ▸ huz.2.2))]
      subst hua; exact ⟨rfl, hF'_ef.eq_of_adj_left huw habF'⟩
  have hth2 := (theorem2 hF₀_min hy₀ hDesc₀).mp hF'
  obtain ⟨_, _, _, hTa_ex_w, hTa_ex_Sy⟩ := addExitArc_props (barrierWeight p) hTa_tree hbS habG
  have hF'_Sy_eq : arcWeightOn (barrierWeight p) F' Sy =
      arcWeight (barrierWeight p) Ta + barrierWeight p a b := by
    rw [arcWeightOn_congr (G₂ := addExitArc Ta a b) fun u hu w ↦ hF'_on_Sy u hu w,
      hTa_ex_Sy, hTa_ex_w]
  have hTa_min : Ta ∈ minEnteringTreesOnAt G.toDigraph (barrierWeight p) Sy a := by
    rw [mem_minEnteringTreesOnAt_iff]; refine ⟨mem_enteringTreesOn_iff.mpr hTa_tree, le_antisymm
      (Finset.le_inf fun T' hT' ↦ ?_) (Finset.inf_le (mem_enteringTreesOn_iff.mpr hTa_tree))⟩
    obtain ⟨_, hT'_ex, _, hT'_w, _⟩ :=
      addExitArc_props (barrierWeight p) (mem_enteringTreesOn_iff.mp hT') hbS habG
    have hlam_le : lambdaCirc G.toDigraph (barrierWeight p) Sy ≤
        (arcWeight (barrierWeight p) (addExitArc T' a b) : WithTop ℝ) :=
      Finset.inf_le (mem_exitingTreesOnUnion_iff.mpr ⟨a, haS, hT'_ex⟩)
    rw [← hth2.1, hF'_Sy_eq, hT'_w, WithTop.coe_le_coe] at hlam_le
    exact WithTop.coe_le_coe.mpr (by linarith)
  have hU'_min := (theorem3 hp haS hTa_tree).mp hTa_min
  have hU'_tree := mem_undirTreesOn_iff.mp (mem_minUndirTreesOn_iff.mp hU'_min).1
  let Ty := SimpleGraph.orientToRootOn Ta.toSimpleGraphInclusive (Sy : Set V) hyS_coe
  have hTy_tree := SimpleGraph.isEnteringTreeOn_orientToRootOn hU'_tree hyS_coe
  have hTy_min := (theorem3_orient hp hU'_tree hyS_coe).mpr hU'_min
  let F := F₀.replaceOutArcs Ty (Sy : Set V); have hF_pair := replaceOutArcs_mem_of_inCutSet hF₀G
    hF₀_ef hTy_tree.le hTy_tree.isEnteringForest hin_F₀
  have hF_roots : F.enteringRootFinset = F₀.enteringRootFinset := by
    ext x; simp only [Digraph.mem_enteringRootFinset_iff, Digraph.isSink_replaceOutArcs_iff,
      Finset.mem_coe, F]
    refine ⟨fun h ↦ h.elim (fun ⟨hxS, hxT⟩ ↦
      (hxT.eq_of_reflTransGen (hTy_tree.reaches hxS)).symm ▸ hy₀_roots) (·.2), fun hxF₀ ↦ ?_⟩
    by_cases hxS : x ∈ Sy
    · exact Or.inl ⟨hxS, (hF₀_ef.eq_root_of_mem_enteringTreeVerts hxF₀ hy₀_roots
        (Digraph.self_mem_enteringTreeVerts F₀ x) (Digraph.mem_enteringTreeFinset_iff.mp hxS)) ▸
        hTy_tree.isSink⟩
    · exact Or.inr ⟨hxS, hxF₀⟩
  have hTy_eq_F₀ : arcWeight (barrierWeight p) Ty = arcWeightOn (barrierWeight p) F₀ Sy :=
    WithTop.coe_inj.mp ((mem_minEnteringTreesOnAt_iff.mp hTy_min).2.trans
      (property3 hF₀_min hy₀).2.2.2)
  have hF_w : arcWeight (barrierWeight p) F = arcWeight (barrierWeight p) F₀ := by
    rw [arcWeight_replaceOutArcs (barrierWeight p) F₀ Ty Sy,
      arcWeightOn_eq_arcWeight_of_supportedOn (barrierWeight p) hTy_tree.supportedOn, hTy_eq_F₀]
    ring
  exact ⟨F, mem_minEnteringForestsK_iff.mpr
      ⟨mem_enteringForestsK_iff.mpr ⟨hF_pair.1, hF_pair.2, hF_roots ▸ hF₀_card⟩,
        by rw [hF_w, (mem_minEnteringForestsK_iff.mp hF₀_min).2]⟩,
    edgeFinset_ssubset_of_cut (F₀ := F₀) (T₁ := Ty) (T₂ := Ta) (F₂ := F') hin_F₀
      hTy_tree.supportedOn (SimpleGraph.toSimpleGraphInclusive_orientToRootOn hU'_tree hyS_coe) haS
      hbS (G.ne_of_adj habG)
      (fun u hu w ↦ hDesc₀.1.adj_iff_of_notMem_enteringTreeVerts (by simpa [Sy] using hu))
      hF'_on_Sy⟩
/-- Forward undirected edge-set nesting on barrier digraphs (`m < n`). -/
theorem barrier_minEnteringForest_edge_ssubset_forward {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {m n : ℕ} (hmn : m < n)
    (hne : (enteringForestsK G.toDigraph m).Nonempty)
    {F : Digraph V} (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) n) :
    ∃ F' ∈ minEnteringForestsK G.toDigraph (barrierWeight p) m,
      simpleGraphEdgeFinset F.toSimpleGraphInclusive ⊂
        simpleGraphEdgeFinset F'.toSimpleGraphInclusive := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn; clear hmn; induction d generalizing F with
  | zero =>
    obtain ⟨F', hF', hss⟩ := barrier_exists_pred_minEnteringForest_edge_ssubset hp (by omega)
      (by simpa using hne) hF; exact ⟨F', by simpa using hF', hss⟩
  | succ d ih =>
    have hnN := (mem_enteringForestsK_iff.mp (mem_minEnteringForestsK_iff.mp hF).1).2.2 ▸
      Finset.card_le_univ F.enteringRootFinset
    have hstep := exists_enteringForestsK_ge_of_nonempty (n := m + d + 1) (by omega) (by omega) hne
    obtain ⟨F₁, hF₁, h₁⟩ := barrier_exists_pred_minEnteringForest_edge_ssubset hp (by omega)
      (by simpa [Nat.add_assoc] using hstep) hF
    obtain ⟨F', hF', h₂⟩ := ih (by simpa [Nat.add_assoc] using hF₁); exact ⟨F', hF', h₁.trans h₂⟩
/-- Connected-graph specialization of forward undirected edge-set nesting on barrier digraphs. -/
theorem barrier_minEnteringForest_edge_ssubset_forward_of_connected {G : SimpleGraph V}
    (hG : G.Connected) {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i) {m n : ℕ} (hm1 : 1 ≤ m)
    (hmn : m < n) {F : Digraph V} (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) n) :
    ∃ F' ∈ minEnteringForestsK G.toDigraph (barrierWeight p) m,
      simpleGraphEdgeFinset F.toSimpleGraphInclusive ⊂
        simpleGraphEdgeFinset F'.toSimpleGraphInclusive :=
  have hnN := (mem_enteringForestsK_iff.mp (mem_minEnteringForestsK_iff.mp hF).1).2.2 ▸
    Finset.card_le_univ F.enteringRootFinset
  barrier_minEnteringForest_edge_ssubset_forward hp hmn
    (enteringForestsK_nonempty_of_connected hG hm1 (by omega)) hF
/-- Backward undirected edge-set nesting on barrier digraphs (`1 ≤ m < n ≤ Fintype.card V`). -/
theorem barrier_minEnteringForest_edge_ssubset_backward {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (hnN : n ≤ Fintype.card V)
    {F' : Digraph V} (hF' : F' ∈ minEnteringForestsK G.toDigraph (barrierWeight p) m) :
    ∃ F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) n,
      simpleGraphEdgeFinset F.toSimpleGraphInclusive ⊂
        simpleGraphEdgeFinset F'.toSimpleGraphInclusive := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn; clear hmn; revert hnN; induction d with
  | zero =>
    intro hnN; exact barrier_exists_succ_minEnteringForest_edge_ssubset (k := m + 1) hp
      (by omega) (by simpa using hnN) (by simpa using hF')
  | succ d ih =>
    intro hnN; obtain ⟨F₁, hF₁, hss₁⟩ := ih (by omega)
    obtain ⟨F, hF, hss₂⟩ := barrier_exists_succ_minEnteringForest_edge_ssubset (k := m + d + 2)
      hp (by omega) (by simpa [Nat.add_assoc] using hnN) (by simpa [Nat.add_assoc] using hF₁)
    exact ⟨F, by simpa [Nat.add_assoc] using hF, hss₂.trans hss₁⟩

/-- Effective-cost decomposition for a road network on `N` cities with symmetric direct costs. -/
theorem roadNetwork_effectiveCost_decomposition [DecidableEq V] {G : SimpleGraph V}
    {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i) {k : ℕ} {F : Digraph V}
    (hF : F ∈ enteringForestsK G.toDigraph k) :
    F.toSimpleGraphInclusive ∈ undirForestsK G k ∧
      (Finset.univ \ F.enteringRootFinset).card =
        (simpleGraphEdgeFinset F.toSimpleGraphInclusive).card ∧
      arcWeight (barrierWeight p) F =
        undirWeight p F.toSimpleGraphInclusive - ∑ i ∈ Finset.univ \ F.enteringRootFinset, p i i ∧
      arcWeight (barrierWeight p) F =
        undirWeight p F.toSimpleGraphInclusive - ∑ i : V, p i i +
          ∑ r ∈ F.enteringRootFinset, p r r := by
  obtain ⟨_, hF_ef, _⟩ := mem_enteringForestsK_iff.mp hF
  have harc_sum : ∀ w : V → V → ℝ, arcWeight w F = ∑ e ∈ arcFinset F, w e.1 e.2 := fun w ↦ by
    simp only [arcWeight_def, arcWeightOn_def, arcFinset]
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
  obtain ⟨heq_img, hinj_img⟩ := image_arcFinset_of_isOriented hF_ef.isOriented
  have hdirect : arcWeight p F = undirWeight p F.toSimpleGraphInclusive := by
    rw [harc_sum, undirWeight_eq_sum, heq_img, Finset.sum_image hinj_img]
    exact Finset.sum_congr rfl fun e _ ↦ (undirEdgeWeight_mk_of_symm hp e.1 e.2).symm
  have hdiag : ∑ e ∈ arcFinset F, p e.1 e.1 = ∑ i ∈ Finset.univ \ F.enteringRootFinset, p i i := by
    refine Finset.sum_bij (fun e _ ↦ e.1)
      (fun e he ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hr ↦ (Digraph.mem_enteringRootFinset_iff.mp hr) e.2 (mem_arcFinset_iff.mp he)⟩)
      (fun e₁ he₁ e₂ he₂ hfst ↦ Prod.ext hfst
        (hF_ef.eq_of_adj_left (hfst ▸ mem_arcFinset_iff.mp he₁) (mem_arcFinset_iff.mp he₂)))
      (fun i hi ↦ ?_) fun _ _ ↦ rfl
    have hns : ¬ F.IsSink i := fun hs ↦
      (Finset.mem_sdiff.mp hi).2 (Digraph.mem_enteringRootFinset_iff.mpr hs)
    rw [Digraph.isSink_iff] at hns; push Not at hns; obtain ⟨j, hij⟩ := hns
    exact ⟨(i, j), mem_arcFinset_iff.mpr hij, rfl⟩
  have hbar : arcWeight (barrierWeight p) F =
      undirWeight p F.toSimpleGraphInclusive - ∑ i ∈ Finset.univ \ F.enteringRootFinset, p i i := by
    rw [harc_sum, ← hdirect, harc_sum, ← hdiag, ← Finset.sum_sub_distrib]; rfl
  have hsdiff_sum := Finset.sum_sdiff (f := fun i ↦ p i i) (Finset.subset_univ F.enteringRootFinset)
  have hcard_eq : (Finset.univ \ F.enteringRootFinset).card =
      (simpleGraphEdgeFinset F.toSimpleGraphInclusive).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      card_simpleGraphEdgeFinset_of_isOriented hF_ef.isOriented]
    have harc := hF_ef.arcCount_add_card_enteringRootFinset; omega
  exact ⟨toSimpleGraphInclusive_mem_undirForestsK hF, hcard_eq, hbar, by linarith⟩
/-- Full connection (`k = 1`) simultaneously minimizes total direct road construction costs. -/
theorem roadNetwork_fullConnection_minimizes_direct {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {F : Digraph V}
    (hF : F ∈ minEnteringForestsK G.toDigraph (barrierWeight p) 1) :
    F.toSimpleGraphInclusive ∈ minUndirTreesOn G p Finset.univ ∧
      F.toSimpleGraphInclusive ∈ minUndirForestsK G p 1 ∧
      ∃ r ∈ F.enteringRootFinset, ∀ i : V, p r r ≤ p i i := by
  have hFk := (mem_minEnteringForestsK_iff.mp hF).1
  obtain ⟨_, hF_ef, hF_card⟩ := mem_enteringForestsK_iff.mp hFk
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hF_card
  have hr : r ∈ F.enteringRootFinset := hr_eq ▸ Finset.mem_singleton_self r
  have hSr : F.enteringTreeFinset r = Finset.univ := by
    ext v; simp only [Digraph.mem_enteringTreeFinset_iff, Finset.mem_univ, iff_true]
    obtain ⟨r', ⟨hr'_sink, hvr'⟩, _⟩ := hF_ef.existsUnique_root_reflTransGen v
    exact (Finset.mem_singleton.mp (hr_eq ▸ Digraph.mem_enteringRootFinset_iff.mpr hr'_sink)) ▸ hvr'
  obtain ⟨hU_min_Sr, hr_min⟩ := toSimpleGraphInclusive_restrictVerts_mem_minUndirTreesOn hp hF hr
  rw [hSr, Finset.coe_univ, Digraph.restrictVerts_univ] at hU_min_Sr
  refine ⟨hU_min_Sr, isMinUndirForestK_iff_forall.mpr
    ⟨toSimpleGraphInclusive_mem_undirForestsK hFk, fun W hW ↦ ?_⟩,
    r, hr, fun i ↦ hr_min i (hSr ▸ Finset.mem_univ i)⟩
  obtain ⟨hWG, hW_acyc, hW_cc⟩ := mem_undirForestsK_iff.mp hW; have : Nonempty V := ⟨r⟩
  have hsub_cc : Subsingleton W.ConnectedComponent := (Nat.card_eq_one_iff_unique.mp hW_cc).1
  let Uset : Set V := ((Finset.univ : Finset V) : Set V)
  have : Nonempty Uset := ⟨⟨r, Finset.mem_coe.mpr (Finset.mem_univ r)⟩⟩
  let f : W →g W.induce Uset := ⟨fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩, fun h ↦ h⟩
  exact (isMinUndirTreesOn_iff_forall.mp hU_min_Sr).2 W (mem_undirTreesOn_iff.mpr
    ⟨hWG, fun _ _ _ ↦ ⟨Finset.mem_coe.mpr (Finset.mem_univ _),
      Finset.mem_coe.mpr (Finset.mem_univ _)⟩, ⟨r, Finset.mem_coe.mpr (Finset.mem_univ r)⟩,
      ⟨SimpleGraph.Connected.mk fun ⟨u, _⟩ ⟨v, _⟩ ↦
        (SimpleGraph.ConnectedComponent.exact (G := W) (hsub_cc.elim _ _) (v := u) (w := v)).elim
          fun w ↦ ⟨w.map f⟩, hW_acyc.induce _⟩⟩)
end NestedAndRoadNetworks

/-- Four-vertex digraph with arcs `0 → 1`, `1 → 2`, `2 → 3`, and `2 → 0`. -/
def nonNestedDigraph4 : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 0)
@[simp] theorem nonNestedDigraph4_adj (i j : Fin 4) : nonNestedDigraph4.Adj i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 0) := by rfl
/-- Nonnegative arc weight on `Fin 4` assigning weight `0` to `2 → 0` and `1` elsewhere. -/
def nonNestedWeight4 (i j : Fin 4) : ℝ := if i = 2 ∧ j = 0 then 0 else 1
lemma nonNestedWeight4_def (i j : Fin 4) :
    nonNestedWeight4 i j = if i = 2 ∧ j = 0 then 0 else 1 := by rfl
private def nonNestedTree4 : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3)
/-- Non-barrier counterexample: minimal 3-forest edge set is disjoint from minimal 1-forests. -/
theorem non_barrier_minEnteringForest_not_nested :
    (minEnteringForestsK nonNestedDigraph4 nonNestedWeight4 3).Nonempty ∧
      (minEnteringForestsK nonNestedDigraph4 nonNestedWeight4 1).Nonempty ∧
      ∀ F ∈ minEnteringForestsK nonNestedDigraph4 nonNestedWeight4 3,
        ∀ F' ∈ minEnteringForestsK nonNestedDigraph4 nonNestedWeight4 1,
          ¬ (simpleGraphEdgeFinset F.toSimpleGraphInclusive ⊆
              simpleGraphEdgeFinset F'.toSimpleGraphInclusive) := by
  have hmin3 : minEnteringForestsK nonNestedDigraph4 nonNestedWeight4 3 = {singleArcDigraph 2 0} :=
    minEnteringForestsK_card_sub_one_eq_singleton (V := Fin 4)
      (fun v hv ↦ by fin_cases v <;> simp at hv) (by decide) (a := 2) (b := 0) (by simp)
      fun i j hij hne ↦ by fin_cases i <;> fin_cases j <;> simp [nonNestedWeight4_def] at hij hne ⊢
  have hT_mem : nonNestedTree4 ∈ enteringForestsK nonNestedDigraph4 1 := by
    have hacyc : nonNestedTree4.IsAcyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun u v h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩
    have hef : nonNestedTree4.IsEnteringForest := Digraph.isEnteringForest_iff.mpr
      ⟨hacyc, fun u _ _ h1 h2 ↦ by fin_cases u <;> simp [nonNestedTree4] at h1 h2 <;> omega⟩
    have hroots : nonNestedTree4.enteringRootFinset = {3} := by
      ext v; fin_cases v <;> simp [Digraph.mem_enteringRootFinset_iff, Digraph.isSink_iff,
        nonNestedTree4]
    exact mem_enteringForestsK_iff.mpr
      ⟨fun i j h ↦ by rcases h with h | h | h <;> simp [h], hef, by simp [hroots]⟩
  obtain ⟨F₁, hF₁⟩ := exists_mem_minEnteringForestsK nonNestedWeight4 ⟨nonNestedTree4, hT_mem⟩
  refine ⟨⟨singleArcDigraph 2 0, hmin3 ▸ Finset.mem_singleton_self _⟩, ⟨F₁, hF₁⟩,
    fun F hF F' hF' hsub ↦ ?_⟩; obtain rfl := Finset.mem_singleton.mp (hmin3 ▸ hF)
  obtain ⟨hF'D, hF'_ef, hF'_card⟩ :=
    mem_enteringForestsK_iff.mp (mem_minEnteringForestsK_iff.mp hF').1
  have h3_root : (3 : Fin 4) ∈ F'.enteringRootFinset := Digraph.mem_enteringRootFinset_iff.mpr
    fun w h3w ↦ by have := hF'D h3w; simp at this
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hF'_card
  obtain rfl := Finset.mem_singleton.mp (hr ▸ h3_root)
  have hns : ∀ u : Fin 4, u ≠ 3 → ∃ w, F'.Adj u w := fun u hu ↦ by
    by_contra! h; exact hu (Finset.mem_singleton.mp (hr ▸ Digraph.mem_enteringRootFinset_iff.mpr h))
  obtain ⟨w₀, hw₀⟩ := hns 0 (by decide); obtain ⟨w₁, hw₁⟩ := hns 1 (by decide)
  have h01 : F'.Adj 0 1 := by have h := hF'D hw₀; fin_cases w₀ <;> simp at h; exact hw₀
  have h12 : F'.Adj 1 2 := by have h := hF'D hw₁; fin_cases w₁ <;> simp at h; exact hw₁
  have h20_F' := mem_simpleGraphEdgeFinset_iff.mp (hsub (by
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] :
      s(2, 0) ∈ simpleGraphEdgeFinset (singleArcDigraph (2 : Fin 4) 0).toSimpleGraphInclusive))
  rw [SimpleGraph.mem_edgeSet, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at h20_F'
  rcases h20_F'.2 with h20 | h02
  exacts [hF'_ef.isAcyclic 0 (.head' h01 (.tail (.single h12) h20)), by have := hF'D h02; simp_all]

end Papers.arxiv_2504_14484
