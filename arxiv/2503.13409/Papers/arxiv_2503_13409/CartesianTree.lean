module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Guillaume Lagarde, "A
   $(1+ε)$-Approximation for Ultrametric Embedding in Subquadratic Time", arXiv:2503.13409,
   https://arxiv.org/abs/2503.13409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13409.Defs

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max

/-!
# Cartesian Trees and Minimax Path Ultrametrics (§3)

This module constructs the inductive Cartesian tree of a weighted spanning tree (`main.tex`
Section 3, lines 481–485) and proves that its induced dendrogram ultrametric
(`Dendrogram.lcaWeight`) coincides identically with the tree minimax path distance `pathMaxDist`.

## Main definitions

* `Papers.arxiv_2503_13409.treePath`: unique simple path between two vertices in a tree.
* `Papers.arxiv_2503_13409.pathMaxDist`: maximum edge weight along `treePath`.
* `Papers.arxiv_2503_13409.pathMaxUltrametric`: minimax path ultrametric on a weighted tree.
* `Papers.arxiv_2503_13409.cartesianTree`: inductive Cartesian tree splitting at maximum-weight
  edges.

## Main results

* `Papers.arxiv_2503_13409.cartesianTree_isValid`
* `Papers.arxiv_2503_13409.cartesianTree_leaves`
* `Papers.arxiv_2503_13409.cartesianTree_lcaWeight_eq_pathMax`
* `Papers.arxiv_2503_13409.cartesianTree_toUltrametric_eq_pathMax`
-/

public section

namespace Papers.arxiv_2503_13409

open SimpleGraph

variable {V : Type*}

/-- The unique simple path between `u` and `v` in a tree `T`. -/
noncomputable def treePath {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : T.Walk u v :=
  Classical.choose (hT.existsUnique_path u v).exists

/-- `treePath hT u v` is a path. -/
theorem treePath_isPath {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).IsPath :=
  Classical.choose_spec (hT.existsUnique_path u v).exists

/-- Every path in a tree equals `treePath`. -/
theorem eq_treePath {T : SimpleGraph V} (hT : T.IsTree) {u v : V} {p : T.Walk u v}
    (hp : p.IsPath) : p = treePath hT u v :=
  (hT.existsUnique_path u v).unique hp (treePath_isPath hT u v)

/-- Maximum edge weight along the unique `u`–`v` path in a tree `T`. -/
noncomputable def pathMaxDist {T : SimpleGraph V} (hT : T.IsTree) (w : Sym2 V → ℝ)
    (u v : V) : ℝ :=
  walkMaxWeight w (treePath hT u v)

/-- Unfolding lemma for `pathMaxDist`. -/
theorem pathMaxDist_eq_walkMaxWeight {T : SimpleGraph V} (hT : T.IsTree) (w : Sym2 V → ℝ)
    (u v : V) : pathMaxDist hT w u v = walkMaxWeight w (treePath hT u v) := by
  rfl

theorem pathMaxDist_self {T : SimpleGraph V} (hT : T.IsTree) (w : Sym2 V → ℝ) (u : V) :
    pathMaxDist hT w u u = 0 := by
  have hnil : treePath hT u u = Walk.nil := (eq_treePath hT Walk.IsPath.nil).symm
  rw [pathMaxDist, hnil]
  rfl

theorem pathMaxDist_comm {T : SimpleGraph V} (hT : T.IsTree) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ T.edgeSet, 0 ≤ w e) (u v : V) :
    pathMaxDist hT w u v = pathMaxDist hT w v u := by
  have hrev : (treePath hT u v).reverse = treePath hT v u :=
    eq_treePath hT (treePath_isPath hT u v).reverse
  rw [pathMaxDist, pathMaxDist, ← hrev]
  exact (walkMaxWeight_reverse w (treePath hT u v) fun e he ↦
    hw e ((treePath hT u v).edges_subset_edgeSet he)).symm

theorem pathMaxDist_triangle_max {T : SimpleGraph V} (hT : T.IsTree) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ T.edgeSet, 0 ≤ w e) (u v z : V) :
    pathMaxDist hT w u z ≤ max (pathMaxDist hT w u v) (pathMaxDist hT w v z) := by
  classical
  let q : T.Walk u z := (treePath hT u v).append (treePath hT v z)
  have huniq : q.toPath.1 = treePath hT u z := eq_treePath hT q.toPath.2
  have hmax_nonneg : 0 ≤ max (pathMaxDist hT w u v) (pathMaxDist hT w v z) := by
    have : 0 ≤ walkMaxWeight w (treePath hT u v) := by
      cases hp : treePath hT u v with
      | nil => exact le_rfl
      | cons h _ => exact (hw _ (T.mem_edgeSet.mpr h)).trans (le_max_left _ _)
    exact this.trans (le_max_left _ _)
  rw [pathMaxDist, ← huniq]
  refine walkMaxWeight_le_of_forall hmax_nonneg fun e he ↦ ?_
  have hq : e ∈ q.edges := Walk.edges_bypass_subset_edges _ he
  rw [Walk.edges_append, List.mem_append] at hq
  rcases hq with h1 | h2
  · exact (le_walkMaxWeight_of_mem_edges h1).trans (le_max_left _ _)
  · exact (le_walkMaxWeight_of_mem_edges h2).trans (le_max_right _ _)

theorem eq_of_pathMaxDist_eq_zero {T : SimpleGraph V} (hT : T.IsTree) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ T.edgeSet, 0 < w e) {u v : V} (h0 : pathMaxDist hT w u v = 0) : u = v := by
  by_contra hne
  have hnil : ¬ (treePath hT u v).Nil := fun hn ↦ hne (Walk.Nil.eq hn)
  obtain ⟨e, he, hmax⟩ := exists_mem_edges_walkMaxWeight_eq (treePath hT u v) hnil fun e he ↦
    (hw e ((treePath hT u v).edges_subset_edgeSet he)).le
  have hpos : 0 < w e := hw e ((treePath hT u v).edges_subset_edgeSet he)
  rw [pathMaxDist, hmax] at h0
  linarith

/-- The minimax path ultrametric on a tree `T` with strictly positive edge weights `w`. -/
noncomputable def pathMaxUltrametric {T : SimpleGraph V} (hT : T.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ T.edgeSet, 0 < w e) : UltrametricOn V where
  dist := pathMaxDist hT w
  dist_self := pathMaxDist_self hT w
  dist_comm := pathMaxDist_comm hT fun e he ↦ (hw e he).le
  dist_triangle_max := pathMaxDist_triangle_max hT fun e he ↦ (hw e he).le
  eq_of_dist_eq_zero := eq_of_pathMaxDist_eq_zero hT hw

/-- The distance function of `pathMaxUltrametric` is `pathMaxDist`. -/
theorem pathMaxUltrametric_dist {T : SimpleGraph V} (hT : T.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ T.edgeSet, 0 < w e) (u v : V) :
    (pathMaxUltrametric hT w hw).dist u v = pathMaxDist hT w u v := by
  rfl

/-! ### Inductive Cartesian Tree Construction -/

/-- Reachable component of vertex `c ∈ S` inside `(T.induce S).deleteEdges {s(a, b)}`. -/
private noncomputable def splitComp (T : SimpleGraph V) (S : Finset V)
    {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : Finset V := by
  classical
  let H : SimpleGraph (S : Set V) :=
    (T.induce (S : Set V)).deleteEdges {s(⟨a, ha⟩, ⟨b, hb⟩)}
  exact S.filter fun x ↦ ∃ hx : x ∈ S, H.Reachable ⟨c, hc⟩ ⟨x, hx⟩

private theorem mem_splitComp {T : SimpleGraph V} {S : Finset V}
    {a b c : V} {ha : a ∈ S} {hb : b ∈ S} {hc : c ∈ S} {x : V} :
    x ∈ splitComp T S ha hb hc ↔
      ∃ hx : x ∈ S,
        ((T.induce (S : Set V)).deleteEdges {s(⟨a, ha⟩, ⟨b, hb⟩)}).Reachable ⟨c, hc⟩ ⟨x, hx⟩ := by
  classical
  simp only [splitComp, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

private theorem splitComp_subset {T : SimpleGraph V} {S : Finset V}
    {a b c : V} {ha : a ∈ S} {hb : b ∈ S} {hc : c ∈ S} :
    splitComp T S ha hb hc ⊆ S := fun _ hx ↦ (mem_splitComp.mp hx).1

/-- Deleting an edge `s(a, b)` of an acyclic graph disconnects `a` from `b`. -/
private theorem not_reachable_deleteEdges_of_isAcyclic {T : SimpleGraph V}
    (hacyc : T.IsAcyclic) {a b : V} (hab : T.Adj a b) :
    ¬ (T.deleteEdges {s(a, b)}).Reachable a b := by
  intro hr
  obtain ⟨p, hp⟩ := hr.exists_isPath
  let q : T.Walk a b := p.mapLe (deleteEdges_le _)
  have hq_path : q.IsPath := hp.mapLe _
  have hnot_mem : s(b, a) ∉ q.edges := by
    intro hmem
    rw [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at hmem
    have he' := p.edges_subset_edgeSet hmem
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at he'
    exact he'.2 Sym2.eq_swap
  exact hacyc _ (Path.cons_isCycle ⟨q, hq_path⟩ hab.symm hnot_mem)

/-- Splitting a connected subtree `S` along a tree edge `s(a, b)` produces two disjoint nonempty
connected subtrees `S₁` and `S₂` partitioning `S` with strictly smaller cardinalities. -/
private lemma tree_split_edge [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS_conn : (T.induce (S : Set V)).Connected)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : T.Adj a b) :
    let S₁ := splitComp T S ha hb ha
    let S₂ := splitComp T S ha hb hb
    Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧ a ∈ S₁ ∧ b ∈ S₂ ∧
      S₁.card < S.card ∧ S₂.card < S.card ∧
      (T.induce (S₁ : Set V)).Connected ∧ (T.induce (S₂ : Set V)).Connected := by
  classical
  intro S₁ S₂
  set H : SimpleGraph (S : Set V) :=
    (T.induce (S : Set V)).deleteEdges {s(⟨a, ha⟩, ⟨b, hb⟩)}
  have hS_acyc : (T.induce (S : Set V)).IsAcyclic := by
    intro v c hc
    let emb := SimpleGraph.Embedding.induce (G := T) (S : Set V)
    exact hT.isAcyclic (c.map emb.toHom) (hc.map emb.injective)
  have hS_tree : (T.induce (S : Set V)).IsTree := ⟨hS_conn, hS_acyc⟩
  have hadjS : (T.induce (S : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
  have hnot_reach : ¬ H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
    not_reachable_deleteEdges_of_isAcyclic hS_acyc hadjS
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, hr1⟩ := mem_splitComp.mp hx1
    obtain ⟨_, hr2⟩ := mem_splitComp.mp hx2
    exact hnot_reach (hr1.trans hr2.symm)
  have ha1 : a ∈ S₁ := mem_splitComp.mpr ⟨ha, .rfl⟩
  have hb2 : b ∈ S₂ := mem_splitComp.mpr ⟨hb, .rfl⟩
  have hunion : S₁ ∪ S₂ = S := by
    ext x
    simp only [Finset.mem_union, mem_splitComp, S₁, S₂]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      obtain ⟨p, hp⟩ := hS_conn.exists_isPath ⟨a, ha⟩ ⟨x, hx⟩
      by_cases hmem : s(⟨a, ha⟩, ⟨b, hb⟩) ∈ p.edges
      · right
        refine ⟨hx, ?_⟩
        obtain ⟨r, hr⟩ := hS_conn.exists_isPath ⟨b, hb⟩ ⟨x, hx⟩
        have hrmem : s(⟨a, ha⟩, ⟨b, hb⟩) ∉ r.edges := by
          intro hrm
          have ha_in_r : ⟨a, ha⟩ ∈ r.support :=
            Walk.mem_support_of_mem_edges hrm (Sym2.mem_mk_left _ _)
          set r1 := r.takeUntil ⟨a, ha⟩ ha_in_r
          set r2 := r.dropUntil ⟨a, ha⟩ ha_in_r
          have hr1_path : r1.IsPath := hr.takeUntil ha_in_r
          have hrb : r1 = Walk.cons hadjS.symm Walk.nil :=
            (hS_tree.existsUnique_path _ _).unique hr1_path
              (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadjS.ne.symm]))
          have hrec : r1.append r2 = r := Walk.take_spec r ha_in_r
          have hr2_path : r2.IsPath := hr.dropUntil ha_in_r
          have hpeq : p = r2 := (hS_tree.existsUnique_path _ _).unique hp hr2_path
          have hnodup := hr.edges_nodup
          rw [← hrec, Walk.edges_append, hrb, Walk.edges_cons, Walk.edges_nil,
            List.singleton_append, List.nodup_cons, Sym2.eq_swap] at hnodup
          exact hnodup.1 (hpeq ▸ hmem)
        exact ⟨r.transfer H fun e he ↦ by
          rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨r.edges_subset_edgeSet he, fun heq ↦ hrmem (heq ▸ he)⟩⟩
      · left
        refine ⟨hx, ⟨p.transfer H fun e he ↦ by
          rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨p.edges_subset_edgeSet he, fun heq ↦ hmem (heq ▸ he)⟩⟩⟩
  have hsub1 : S₁ ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨splitComp_subset, fun heq ↦ Finset.disjoint_left.mp hdisj (heq ▸ hb) hb2⟩
  have hsub2 : S₂ ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨splitComp_subset, fun heq ↦ Finset.disjoint_right.mp hdisj (heq ▸ ha) ha1⟩
  have hconn_comp : ∀ (c : V) (hc : c ∈ S),
      (T.induce (splitComp T S ha hb hc : Set V)).Connected := by
    intro c hc
    have : Nonempty (splitComp T S ha hb hc : Set V) := ⟨⟨c, mem_splitComp.mpr ⟨hc, .rfl⟩⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨_, hrx⟩ := mem_splitComp.mp x.2
    obtain ⟨_, hry⟩ := mem_splitComp.mp y.2
    obtain ⟨w⟩ := hrx.symm.trans hry
    have hw_mem : ∀ v ∈ w.support, v.1 ∈ splitComp T S ha hb hc := fun v hv ↦
      mem_splitComp.mpr ⟨v.2, hrx.trans ⟨w.takeUntil v hv⟩⟩
    let w' : (T.induce (splitComp T S ha hb hc : Set V)).Walk x y :=
      Walk.induce (G := T) (s := (splitComp T S ha hb hc : Set V))
        ((w.map (SimpleGraph.Hom.ofLE (deleteEdges_le _))).map
          (SimpleGraph.Embedding.induce (S : Set V)).toHom)
        (by
          intro z hz
          simp only [Walk.support_map, List.mem_map] at hz
          obtain ⟨v, ⟨u, hu, rfl⟩, rfl⟩ := hz
          exact hw_mem u hu)
    exact ⟨w'⟩
  exact ⟨hdisj, hunion, ha1, hb2, Finset.card_lt_card hsub1, Finset.card_lt_card hsub2,
    hconn_comp a ha, hconn_comp b hb⟩

/-- Edges of `T` whose endpoints both lie in `S`. -/
private noncomputable def edgesIn [Fintype V] (T : SimpleGraph V) (S : Finset V) :
    Finset (Sym2 V) := by
  classical
  exact T.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S

private theorem mem_edgesIn [Fintype V] {T : SimpleGraph V} {S : Finset V} {e : Sym2 V} :
    e ∈ edgesIn T S ↔ e ∈ T.edgeSet ∧ ∀ x ∈ e, x ∈ S := by
  classical
  simp [edgesIn]

private theorem edgesIn_nonempty [Fintype V] {T : SimpleGraph V} {S : Finset V}
    (hS_conn : (T.induce (S : Set V)).Connected) (hcard : ¬ S.card ≤ 1) :
    (edgesIn T S).Nonempty := by
  classical
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨p⟩ := hS_conn ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩
  cases p with
  | nil => exact absurd rfl huv₀
  | @cons _ y _ hadj _ =>
    refine ⟨s(u₀, y.1), mem_edgesIn.mpr ⟨T.mem_edgeSet.mpr hadj, ?_⟩⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hu₀
    · exact y.2

/-- A chosen maximum-weight edge of `T` inside `S`. -/
private noncomputable def maxEdgeIn [Fintype V] (T : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Finset V) (hS_conn : (T.induce (S : Set V)).Connected) (hcard : ¬ S.card ≤ 1) :
    Sym2 V :=
  Classical.choose (Finset.exists_max_image (edgesIn T S) w (edgesIn_nonempty hS_conn hcard))

private theorem maxEdgeIn_mem [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}
    {S : Finset V} (hS_conn : (T.induce (S : Set V)).Connected) (hcard : ¬ S.card ≤ 1) :
    maxEdgeIn T w S hS_conn hcard ∈ edgesIn T S :=
  (Classical.choose_spec
    (Finset.exists_max_image (edgesIn T S) w (edgesIn_nonempty hS_conn hcard))).1

private theorem le_maxEdgeIn [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}
    {S : Finset V} (hS_conn : (T.induce (S : Set V)).Connected) (hcard : ¬ S.card ≤ 1)
    {e : Sym2 V} (he : e ∈ edgesIn T S) :
    w e ≤ w (maxEdgeIn T w S hS_conn hcard) :=
  (Classical.choose_spec
    (Finset.exists_max_image (edgesIn T S) w (edgesIn_nonempty hS_conn hcard))).2 e he

/-- Inductive construction of the Cartesian tree of a finite tree `T` restricted to a connected
vertex subset `S` (`main.tex` lines 481–485), splitting at a maximum-weight edge of `T[S]`. -/
noncomputable def cartesianTreeOn [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (w : Sym2 V → ℝ) (S : Finset V) (hS_ne : S.Nonempty)
    (hS_conn : (T.induce (S : Set V)).Connected) : Dendrogram V :=
  if hcard : S.card ≤ 1 then
    Dendrogram.leaf (Classical.choose hS_ne)
  else
    let eMax : Sym2 V := maxEdgeIn T w S hS_conn hcard
    have heMax_spec : eMax ∈ T.edgeSet ∧ ∀ x ∈ eMax, x ∈ S :=
      mem_edgesIn.mp (maxEdgeIn_mem (w := w) hS_conn hcard)
    let a : V := (Quot.out eMax).1
    let b : V := (Quot.out eMax).2
    have hq : s(a, b) = eMax := Quot.out_eq eMax
    have ha : a ∈ S := heMax_spec.2 a (hq ▸ Sym2.mem_mk_left a b)
    have hb : b ∈ S := heMax_spec.2 b (hq ▸ Sym2.mem_mk_right a b)
    have hab : T.Adj a b := T.mem_edgeSet.mp (hq.symm ▸ heMax_spec.1)
    have hsplit := tree_split_edge hT hS_conn ha hb hab
    Dendrogram.node (w eMax)
      (cartesianTreeOn hT w (splitComp T S ha hb ha) ⟨a, hsplit.2.2.1⟩ hsplit.2.2.2.2.2.2.1)
      (cartesianTreeOn hT w (splitComp T S ha hb hb) ⟨b, hsplit.2.2.2.1⟩ hsplit.2.2.2.2.2.2.2)
termination_by S.card
decreasing_by
  · exact hsplit.2.2.2.2.1
  · exact hsplit.2.2.2.2.2.1

/-- Combined structural and LCA characterization of `cartesianTreeOn`: its leaves equal `S`,
it is a valid dendrogram, its root weight is bounded by any upper bound on edges in `S`, and its
LCA weights equal the tree minimax path distance `pathMaxDist`. -/
theorem cartesianTreeOn_spec [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 < w e)
    (S : Finset V) (hS_ne : S.Nonempty) (hS_conn : (T.induce (S : Set V)).Connected) :
    let D := cartesianTreeOn hT w S hS_ne hS_conn
    D.leaves = S ∧ D.IsValid ∧
      (∀ B : ℝ, 0 ≤ B → (∀ e ∈ T.edgeSet, (∀ x ∈ e, x ∈ S) → w e ≤ B) → D.rootWeight ≤ B) ∧
      (∀ u ∈ S, ∀ v ∈ S, D.lcaWeight u v = pathMaxDist hT w u v) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hcard : S.card ≤ 1
    · have hD : cartesianTreeOn hT w S hS_ne hS_conn =
          Dendrogram.leaf (Classical.choose hS_ne) := by
        rw [cartesianTreeOn]; simp only [hcard, ↓reduceDIte]
      dsimp only
      rw [hD]
      have hsing : S = {Classical.choose hS_ne} := by
        have hmem : Classical.choose hS_ne ∈ S := Classical.choose_spec hS_ne
        have hle1 := Finset.card_le_one.mp hcard
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ hle1 x hx _ hmem, fun hx ↦ hx ▸ hmem⟩
      refine ⟨by simpa [Dendrogram.leaves_leaf] using hsing.symm, Dendrogram.isValid_leaf _,
        fun B hB _ ↦ hB, fun u hu v hv ↦ ?_⟩
      rw [hsing, Finset.mem_singleton] at hu hv
      subst hu; subst hv
      simp [Dendrogram.lcaWeight_leaf, pathMaxDist_self]
    · set eMax : Sym2 V := maxEdgeIn T w S hS_conn hcard
      have heMax_spec : eMax ∈ T.edgeSet ∧ ∀ x ∈ eMax, x ∈ S :=
        mem_edgesIn.mp (maxEdgeIn_mem hS_conn hcard)
      set a : V := (Quot.out eMax).1
      set b : V := (Quot.out eMax).2
      have hq : s(a, b) = eMax := Quot.out_eq eMax
      have ha : a ∈ S := heMax_spec.2 a (hq ▸ Sym2.mem_mk_left a b)
      have hb : b ∈ S := heMax_spec.2 b (hq ▸ Sym2.mem_mk_right a b)
      have hab : T.Adj a b := T.mem_edgeSet.mp (hq.symm ▸ heMax_spec.1)
      set H : SimpleGraph (S : Set V) :=
        (T.induce (S : Set V)).deleteEdges {s(⟨a, ha⟩, ⟨b, hb⟩)}
      set S₁ : Finset V := splitComp T S ha hb ha
      set S₂ : Finset V := splitComp T S ha hb hb
      have hsplit := tree_split_edge hT hS_conn ha hb hab
      obtain ⟨hdisj, hunion, ha1, hb2, hcard1, hcard2, hconn1, hconn2⟩ := hsplit
      have hD : cartesianTreeOn hT w S hS_ne hS_conn =
          Dendrogram.node (w eMax)
            (cartesianTreeOn hT w S₁ ⟨a, ha1⟩ hconn1)
            (cartesianTreeOn hT w S₂ ⟨b, hb2⟩ hconn2) := by
        rw [cartesianTreeOn]
        simp only [hcard, ↓reduceDIte]
        rfl
      dsimp only
      rw [hD]
      have ih1 := ih S₁.card (hn ▸ hcard1) S₁ ⟨a, ha1⟩ hconn1 rfl
      have ih2 := ih S₂.card (hn ▸ hcard2) S₂ ⟨b, hb2⟩ hconn2 rfl
      obtain ⟨hleaves1, hval1, hroot1, hlca1⟩ := ih1
      obtain ⟨hleaves2, hval2, hroot2, hlca2⟩ := ih2
      have hwMax_pos : 0 < w eMax := hw eMax heMax_spec.1
      have hroot1_le : (cartesianTreeOn hT w S₁ ⟨a, ha1⟩ hconn1).rootWeight ≤ w eMax :=
        hroot1 (w eMax) hwMax_pos.le fun e he hsub ↦
          le_maxEdgeIn hS_conn hcard (mem_edgesIn.mpr ⟨he,
            fun x hx ↦ splitComp_subset (hsub x hx)⟩)
      have hroot2_le : (cartesianTreeOn hT w S₂ ⟨b, hb2⟩ hconn2).rootWeight ≤ w eMax :=
        hroot2 (w eMax) hwMax_pos.le fun e he hsub ↦
          le_maxEdgeIn hS_conn hcard (mem_edgesIn.mpr ⟨he,
            fun x hx ↦ splitComp_subset (hsub x hx)⟩)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Dendrogram.leaves_node, hleaves1, hleaves2]
        exact hunion
      · refine Dendrogram.isValid_node hwMax_pos hroot1_le hroot2_le ?_ hval1 hval2
        rw [hleaves1, hleaves2]
        exact hdisj
      · intro B _ hB
        exact hB eMax heMax_spec.1 heMax_spec.2
      · intro u hu v hv
        have hu' : u ∈ S₁ ∨ u ∈ S₂ := Finset.mem_union.mp (hunion.symm ▸ hu)
        have hv' : v ∈ S₁ ∨ v ∈ S₂ := Finset.mem_union.mp (hunion.symm ▸ hv)
        have hnot1 : ∀ z ∈ S₁, z ∉ S₂ := fun z hz ↦ Finset.disjoint_left.mp hdisj hz
        have hnot2 : ∀ z ∈ S₂, z ∉ S₁ := fun z hz ↦ Finset.disjoint_right.mp hdisj hz
        have hcross : ∀ x ∈ S₁, ∀ y ∈ S₂, pathMaxDist hT w x y = w eMax := by
          intro x hx y hy
          obtain ⟨pS, hpS⟩ := hS_conn.exists_isPath ⟨x, splitComp_subset hx⟩
            ⟨y, splitComp_subset hy⟩
          let pT : T.Walk x y := pS.map (SimpleGraph.Embedding.induce (G := T) (S : Set V)).toHom
          have hpT : pT.IsPath :=
            hpS.map (SimpleGraph.Embedding.induce (G := T) (S : Set V)).injective
          have huniq : pT = treePath hT x y := eq_treePath hT hpT
          have hle_max : pathMaxDist hT w x y ≤ w eMax := by
            rw [pathMaxDist, ← huniq]
            refine walkMaxWeight_le_of_forall hwMax_pos.le fun e he ↦ ?_
            have heT : e ∈ T.edgeSet := pT.edges_subset_edgeSet he
            refine le_maxEdgeIn hS_conn hcard (mem_edgesIn.mpr ⟨heT, fun z hz ↦ ?_⟩)
            have hzsup : z ∈ (pS.map
                (SimpleGraph.Embedding.induce (G := T) (S : Set V)).toHom).support :=
              Walk.mem_support_of_mem_edges he hz
            rw [Walk.support_map, List.mem_map] at hzsup
            obtain ⟨⟨w', hw'⟩, _, rfl⟩ := hzsup
            exact hw'
          have hge_max : w eMax ≤ pathMaxDist hT w x y := by
            have hmemS : s(⟨a, ha⟩, ⟨b, hb⟩) ∈ pS.edges := by
              by_contra hnot
              have hrH : H.Reachable ⟨x, splitComp_subset hx⟩ ⟨y, splitComp_subset hy⟩ :=
                ⟨pS.transfer H fun e he ↦ by
                  rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
                  exact ⟨pS.edges_subset_edgeSet he, fun heq ↦ hnot (heq ▸ he)⟩⟩
              obtain ⟨_, hrx⟩ := mem_splitComp.mp hx
              obtain ⟨_, hry⟩ := mem_splitComp.mp hy
              have hax_b : H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := hrx.trans (hrH.trans hry.symm)
              have hS_acyc : (T.induce (S : Set V)).IsAcyclic := fun v c hc ↦
                hT.isAcyclic
                  (c.map (SimpleGraph.Embedding.induce (G := T) (S : Set V)).toHom)
                  (hc.map (SimpleGraph.Embedding.induce (G := T) (S : Set V)).injective)
              exact not_reachable_deleteEdges_of_isAcyclic hS_acyc
                (show (T.induce (S : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) hax_b
            have hmemT : eMax ∈ pT.edges := by
              change eMax ∈
                (pS.map (SimpleGraph.Embedding.induce (G := T) (S : Set V)).toHom).edges
              rw [← hq, Walk.edges_map]
              exact List.mem_map.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hmemS, rfl⟩
            rw [pathMaxDist, ← huniq]
            exact le_walkMaxWeight_of_mem_edges hmemT
          exact le_antisymm hle_max hge_max
        simp only [Dendrogram.lcaWeight_node, hleaves1, hleaves2]
        rcases hu' with hu1 | hu2 <;> rcases hv' with hv1 | hv2
        · simp only [hu1, hv1, and_self, ↓reduceIte]
          exact hlca1 u hu1 v hv1
        · simp only [hu1, hv2, hnot1 u hu1, hnot2 v hv2, and_true, and_false, or_false,
            ↓reduceIte]
          exact (hcross u hu1 v hv2).symm
        · simp only [hu2, hv1, hnot2 u hu2, hnot1 v hv1, and_true, and_false, false_or,
            ↓reduceIte]
          rw [pathMaxDist_comm hT fun e he ↦ (hw e he).le]
          exact (hcross v hv1 u hu2).symm
        · simp only [hu2, hv2, hnot2 u hu2, hnot2 v hv2, and_true, and_false,
            ↓reduceIte]
          exact hlca2 u hu2 v hv2

/-- **Cartesian tree of a weighted spanning tree (`main.tex` lines 481–485)**: inductively splits
`T` at a maximum-weight edge and recurses on the two components. -/
noncomputable def cartesianTree [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (w : Sym2 V → ℝ) : Dendrogram V :=
  cartesianTreeOn hT w Finset.univ
    (by obtain ⟨v⟩ := hT.connected.nonempty; exact ⟨v, Finset.mem_univ v⟩)
    (by
      have : Nonempty ((Finset.univ : Finset V) : Set V) :=
        ⟨⟨hT.connected.nonempty.some, by simp⟩⟩
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨p⟩ := hT.connected x.1 y.1
      exact ⟨Walk.induce (G := T) (s := ((Finset.univ : Finset V) : Set V)) p
        (by simp)⟩)

/-- The leaves of `cartesianTree hT w` are all vertices of `V`. -/
theorem cartesianTree_leaves [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 < w e) :
    (cartesianTree hT w).leaves = Finset.univ :=
  (cartesianTreeOn_spec hT hw _ _ _).1

/-- `cartesianTree hT w` is a valid dendrogram whenever `w` is strictly positive on `T.edgeSet`. -/
theorem cartesianTree_isValid [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 < w e) :
    (cartesianTree hT w).IsValid :=
  (cartesianTreeOn_spec hT hw _ _ _).2.1

/-- **Cartesian tree LCA characterization**: the ultrametric distance `lcaWeight u v` induced by
`cartesianTree hT w` equals the maximum edge weight along the unique `u`–`v` path in `T`. -/
theorem cartesianTree_lcaWeight_eq_pathMax [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 < w e) (u v : V) :
    (cartesianTree hT w).lcaWeight u v = pathMaxDist hT w u v :=
  (cartesianTreeOn_spec hT hw _ _ _).2.2.2 u (Finset.mem_univ u) v (Finset.mem_univ v)

/-- The ultrametric induced by `cartesianTree hT w` coincides with `pathMaxUltrametric hT w hw`. -/
theorem cartesianTree_toUltrametric_eq_pathMax [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 < w e) :
    (cartesianTree hT w).toUltrametric (cartesianTree_isValid hT hw)
        (cartesianTree_leaves hT hw) =
      pathMaxUltrametric hT w hw := by
  ext u v
  rw [Dendrogram.toUltrametric_dist, pathMaxUltrametric_dist]
  exact cartesianTree_lcaWeight_eq_pathMax hT hw u v

end Papers.arxiv_2503_13409
