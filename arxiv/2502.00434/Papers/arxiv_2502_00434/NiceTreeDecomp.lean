module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Sum
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.GraphMinor.TreeAttachment
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Nice Tree Decompositions, Below-Bag Separators, and Kloks's Theorem

Self-contained development of nice tree decompositions (Kloks's canonical orientation), below-bag
separator sets (`belowBagSet`), and the unconditional Kloks Nice Tree Decomposition Theorem on
`Fin n` (including `IsEmpty V` and `k = 0`) on top of `PaperLib.Combinatorics.GraphMinor.Treewidth`,
`TreeAttachment`, and `RootedTree`.

## Main declarations

- `Papers.«arxiv-2502.00434».IsBaseNode`, `IsIntroduceNode`, `IsForgetNode`, `IsJoinNode`,
  `IsNiceTreeDecomposition`, `IsNiceTreeDecomposition.comap_treeIso`, `isChild_comap_iso`: nice
  tree decomposition node types and isomorphism transport.
- `Papers.«arxiv-2502.00434».belowBagSet`: below-bag separator sets and node-type recurrences
  (`IsBaseNode.belowBagSet_eq_empty`, `IsIntroduceNode.belowBagSet_eq`,
  `IsForgetNode.belowBagSet_eq_insert`, `IsJoinNode.belowBagSet_eq_union`,
  `IsJoinNode.disjoint_belowBagSet`, `IsJoinNode.not_adj_belowBagSet`).
- `Papers.«arxiv-2502.00434».exists_isNice_of_isTreeDecompositionOfWidthLe`,
  `Papers.«arxiv-2502.00434».exists_isNice_of_hasTreewidthLe`,
  `Papers.«arxiv-2502.00434».exists_isNice_treewidth`: Kloks's Nice Tree Decomposition Theorem.
-/

public section

namespace Papers.arxiv_2502_00434

open SimpleGraph

/-! ### 1. Rooted-Tree Bridge and Nice Tree Decompositions -/

section NiceTreeDecomp

variable {V I J : Type*}

private theorem mem_support_of_isTreeCut_walk {T : SimpleGraph I} {S : Set I} {u v a b : I}
    (h : T.IsTreeCut S u v) (p : T.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    u ∈ p.support ∧ v ∈ p.support := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons _ y _ hadj q ih =>
    by_cases hy : y ∈ S
    · obtain ⟨hu, hv⟩ := ih hy hb
      exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
    · obtain ⟨rfl, rfl⟩ := h.unique_crossing hadj ha hy
      exact ⟨Walk.start_mem_support _, List.mem_cons_of_mem _ q.start_mem_support⟩

/-- In a rooted tree `(T, r)`, the sector of a child `c` of `p` equals `T.bridgeReachSet c p`. -/
theorem sector_eq_bridgeReachSet_of_isChild {T : SimpleGraph I} (hT : T.IsTree) {r p c : I}
    (hc : hT.IsChild r p c) : hT.sector r c = T.bridgeReachSet c p := by
  classical
  have hrp : r ∈ T.bridgeReachSet p c := by
    rw [mem_bridgeReachSet]
    exact (reachable_deleteEdges_iff_exists_walk.mpr ⟨hT.uniquePath r p, fun he ↦ hc.ne
      (hT.isAncestor_antisymm hc.isAncestor (Walk.snd_mem_support_of_mem_edges _ he))⟩).symm
  ext x; simp only [IsTree.mem_sector_iff]
  refine ⟨fun hcx ↦ by_contra fun hnot ↦ ?_, fun hx ↦ ?_⟩
  · have hx_p : x ∈ T.bridgeReachSet p c :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        (hT.isBridge_of_adj hc.adj.symm) x).mpr hnot
    obtain ⟨w, hw⟩ := reachable_deleteEdges_iff_exists_walk.mp
      ((mem_bridgeReachSet.mp hrp).symm.trans (mem_bridgeReachSet.mp hx_p))
    have hconcat : hT.uniquePath r x =
        ((hT.uniquePath r p).concat hc.adj).append (hT.uniquePath c x) := by
      rw [← hT.isAcyclic.path_concat (hT.uniquePath_isPath r p) (hT.uniquePath_isPath r c)
        hc.adj hc.isAncestor, hT.uniquePath_append_of_mem_support hcx]
    exact hw (Walk.edges_toPath_subset_edges w <| by
      rw [hT.uniquePath_eq_of_isPath w.toPath.2, hconcat, Walk.edges_append, List.mem_append]
      left; simp)
  · have hr_not : r ∉ T.bridgeReachSet c p :=
      Set.disjoint_left.mp (hT.isBridge_of_adj hc.adj).disjoint_bridgeReachSet hrp
    rw [hT.isAncestor_def, ← hT.uniquePath_reverse x r, Walk.support_reverse, List.mem_reverse]
    exact (mem_support_of_isTreeCut_walk (hT.isTreeCut_bridgeReachSet hc.adj.symm)
      (hT.uniquePath x r) hx hr_not).1

/-- In a rooted tree `(T, r)`, the unique path between `s₁ ∈ sector r t` and `s₂ ∉ sector r t`
passes through `t`. -/
theorem mem_uniquePath_of_mem_sector_notMem_sector {T : SimpleGraph I} (hT : T.IsTree)
    {r t s₁ s₂ : I} (h₁ : s₁ ∈ hT.sector r t) (h₂ : s₂ ∉ hT.sector r t) :
    t ∈ (hT.uniquePath s₁ s₂).support := by
  have hch := hT.isChild_treeParent (o := r) (fun (h : t = r) ↦ by subst h; exact h₂ (by simp))
  rw [sector_eq_bridgeReachSet_of_isChild hT hch] at h₁ h₂
  exact (mem_support_of_isTreeCut_walk (hT.isTreeCut_bridgeReachSet hch.adj.symm)
    (hT.uniquePath s₁ s₂) h₁ h₂).1

/-- In a rooted tree `(T, r)`, the unique path between vertices in the sectors of two distinct
children `c₁ ≠ c₂` of `t` passes through `t`. -/
theorem mem_uniquePath_of_isChild_ne {T : SimpleGraph I} (hT : T.IsTree)
    {r t c₁ c₂ s₁ s₂ : I} (hc₁ : hT.IsChild r t c₁) (hc₂ : hT.IsChild r t c₂) (hne : c₁ ≠ c₂)
    (h₁ : s₁ ∈ hT.sector r c₁) (h₂ : s₂ ∈ hT.sector r c₂) :
    t ∈ (hT.uniquePath s₁ s₂).support := by
  have hnot : s₂ ∉ hT.sector r c₁ :=
    Set.disjoint_right.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) h₂
  rw [sector_eq_bridgeReachSet_of_isChild hT hc₁] at h₁ hnot
  exact (mem_support_of_isTreeCut_walk (hT.isTreeCut_bridgeReachSet hc₁.adj.symm)
    (hT.uniquePath s₁ s₂) h₁ hnot).2

/-- Graph isomorphisms preserve the rooted-tree ancestor relation. -/
theorem isAncestor_comap_iso {T : SimpleGraph I} {T' : SimpleGraph J}
    (hT : T.IsTree) (e : T' ≃g T) {r u v : J} :
    (e.isTree_iff.mpr hT).IsAncestor r u v ↔ hT.IsAncestor (e r) (e u) (e v) := by
  have hmap : ((e.isTree_iff.mpr hT).uniquePath r v).map e.toHom = hT.uniquePath (e r) (e v) :=
    hT.uniquePath_eq_of_isPath (((e.isTree_iff.mpr hT).uniquePath_isPath r v).map e.injective)
  rw [IsTree.isAncestor_def, IsTree.isAncestor_def, ← hmap, Walk.support_map]
  simp [e.injective.eq_iff]

/-- Graph isomorphisms preserve the rooted-tree child relation. -/
theorem isChild_comap_iso {T : SimpleGraph I} {T' : SimpleGraph J}
    (hT : T.IsTree) (e : T' ≃g T) {r u v : J} :
    (e.isTree_iff.mpr hT).IsChild r u v ↔ hT.IsChild (e r) (e u) (e v) := by
  rw [IsTree.isChild_def, IsTree.isChild_def, e.map_rel_iff, isAncestor_comap_iso hT e]

section NodeTypes

variable {T : SimpleGraph I} (hT : T.IsTree) (r : I) (X : I → Set V) (t : I)

/-- A *base node* (leaf): distinct from `r`, having no children, and empty bag `X t = ∅`. -/
@[expose] def IsBaseNode : Prop :=
  t ≠ r ∧ (∀ c, ¬ hT.IsChild r t c) ∧ X t = ∅

/-- An *introduce node*: unique child `c` and `X t = insert u (X c)` for some `u ∉ X c`. -/
@[expose] def IsIntroduceNode : Prop :=
  ∃ c, (∀ c', hT.IsChild r t c' ↔ c' = c) ∧ ∃ u : V, u ∉ X c ∧ X t = insert u (X c)

/-- A *forget node*: unique child `c` and `X c = insert u (X t)` for some `u ∉ X t`. -/
@[expose] def IsForgetNode : Prop :=
  ∃ c, (∀ c', hT.IsChild r t c' ↔ c' = c) ∧ ∃ u : V, u ∉ X t ∧ X c = insert u (X t)

/-- A *join node*: two distinct children `c₁ ≠ c₂` with `X t = X c₁ = X c₂`. -/
@[expose] def IsJoinNode : Prop :=
  ∃ c₁ c₂, c₁ ≠ c₂ ∧ (∀ c, hT.IsChild r t c ↔ c = c₁ ∨ c = c₂) ∧ X t = X c₁ ∧ X t = X c₂

lemma isBaseNode_iff :
    IsBaseNode hT r X t ↔ t ≠ r ∧ (∀ c, ¬ hT.IsChild r t c) ∧ X t = ∅ := by rfl

lemma isIntroduceNode_iff :
    IsIntroduceNode hT r X t ↔
      ∃ c, (∀ c', hT.IsChild r t c' ↔ c' = c) ∧ ∃ u : V, u ∉ X c ∧ X t = insert u (X c) := by rfl

lemma isForgetNode_iff :
    IsForgetNode hT r X t ↔
      ∃ c, (∀ c', hT.IsChild r t c' ↔ c' = c) ∧ ∃ u : V, u ∉ X t ∧ X c = insert u (X t) := by rfl

lemma isJoinNode_iff :
    IsJoinNode hT r X t ↔
      ∃ c₁ c₂, c₁ ≠ c₂ ∧ (∀ c, hT.IsChild r t c ↔ c = c₁ ∨ c = c₂) ∧
        X t = X c₁ ∧ X t = X c₂ := by rfl

end NodeTypes

/-- A *nice tree decomposition* of `G` rooted at `r` is a tree decomposition `(T, X)` with empty
root bag `X r = ∅` whose every vertex is a base, introduce, forget, or join node. -/
@[expose] def IsNiceTreeDecomposition (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (r : I) : Prop :=
  ∃ hTD : G.IsTreeDecomposition T X, X r = ∅ ∧
    ∀ t : I, IsBaseNode hTD.isTree r X t ∨ IsIntroduceNode hTD.isTree r X t ∨
      IsForgetNode hTD.isTree r X t ∨ IsJoinNode hTD.isTree r X t

section NiceAPI

variable {G : SimpleGraph V} {T : SimpleGraph I} {T' : SimpleGraph J} {X : I → Set V} {r : I}

lemma isNiceTreeDecomposition_iff :
    IsNiceTreeDecomposition G T X r ↔ ∃ hTD : G.IsTreeDecomposition T X, X r = ∅ ∧
      ∀ t : I, IsBaseNode hTD.isTree r X t ∨ IsIntroduceNode hTD.isTree r X t ∨
        IsForgetNode hTD.isTree r X t ∨ IsJoinNode hTD.isTree r X t := by rfl

theorem IsNiceTreeDecomposition.isTreeDecomposition (h : IsNiceTreeDecomposition G T X r) :
    G.IsTreeDecomposition T X := h.1

theorem IsNiceTreeDecomposition.isTree (h : IsNiceTreeDecomposition G T X r) : T.IsTree :=
  h.1.isTree

theorem IsNiceTreeDecomposition.bag_root_eq_empty (h : IsNiceTreeDecomposition G T X r) :
    X r = ∅ := h.2.1

theorem IsNiceTreeDecomposition.node_cases (h : IsNiceTreeDecomposition G T X r) (t : I) :
    IsBaseNode h.isTree r X t ∨ IsIntroduceNode h.isTree r X t ∨
      IsForgetNode h.isTree r X t ∨ IsJoinNode h.isTree r X t := h.2.2 t

/-- Reindexing a nice tree decomposition along a graph isomorphism `e : T' ≃g T`. -/
theorem IsNiceTreeDecomposition.comap_treeIso (h : IsNiceTreeDecomposition G T X r)
    (e : T' ≃g T) : IsNiceTreeDecomposition G T' (X ∘ e) (e.symm r) := by
  refine ⟨h.isTreeDecomposition.comap_treeIso e, by simp [h.bag_root_eq_empty], fun t ↦ ?_⟩
  have hch : ∀ u v : J, (h.isTreeDecomposition.comap_treeIso e).isTree.IsChild (e.symm r) u v ↔
      h.isTree.IsChild r (e u) (e v) := fun u v ↦ by
    simpa [e.apply_symm_apply] using isChild_comap_iso h.isTree e (r := e.symm r) (u := u) (v := v)
  rcases h.node_cases (e t) with hb | ⟨c, hc, u, hu, hX⟩ | ⟨c, hc, u, hu, hX⟩ |
      ⟨c₁, c₂, hne, hc, hX₁, hX₂⟩
  · exact .inl ⟨fun ht ↦ hb.1 (by rw [ht, e.apply_symm_apply]),
      fun c hc ↦ hb.2.1 (e c) ((hch t c).mp hc), hb.2.2⟩
  · exact .inr (.inl ⟨e.symm c, fun c' ↦ by rw [hch, hc, e.eq_symm_apply], u,
      by simpa using hu, by simpa using hX⟩)
  · exact .inr (.inr (.inl ⟨e.symm c, fun c' ↦ by rw [hch, hc, e.eq_symm_apply], u, hu,
      by simpa using hX⟩))
  · exact .inr (.inr (.inr ⟨e.symm c₁, e.symm c₂, fun heq ↦ hne (e.symm.injective heq),
      fun c ↦ by rw [hch, hc, e.eq_symm_apply, e.eq_symm_apply],
      by simpa using hX₁, by simpa using hX₂⟩))

end NiceAPI

end NiceTreeDecomp

/-! ### 2. Below-Bag Sets (`belowBagSet`) and Separator Properties -/

section BelowBagSet

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}

/-- The set of vertices appearing in bags strictly below `t` in the rooted tree `(T, r)`,
excluding `X t`: `(⋃ s ∈ hT.sector r t \ {t}, X s) \ X t`. -/
@[expose] def belowBagSet (hT : T.IsTree) (r : I) (X : I → Set V) (t : I) : Set V :=
  (⋃ s ∈ hT.sector r t \ {t}, X s) \ X t

@[simp, grind =]
lemma mem_belowBagSet_iff (hT : T.IsTree) {r t : I} {v : V} :
    v ∈ belowBagSet hT r X t ↔ (∃ s ∈ hT.sector r t, s ≠ t ∧ v ∈ X s) ∧ v ∉ X t := by
  simp only [belowBagSet, Set.mem_sdiff, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]; tauto

private lemma mem_belowBagSet_exists_child {hT : T.IsTree} {r t : I} {v : V}
    (hv : v ∈ belowBagSet hT r X t) :
    ∃ c, hT.IsChild r t c ∧ ∃ s ∈ hT.sector r c, v ∈ X s := by
  obtain ⟨⟨s, hs, hne, hvs⟩, _⟩ := (mem_belowBagSet_iff hT).mp hv
  obtain ⟨c, ⟨hc, hsc⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := r)).mp ⟨hs, hne⟩
  exact ⟨c, hc, s, hsc, hvs⟩

/-- Any bag `X s` containing `v ∈ belowBagSet hTD.isTree r X t` lies strictly below `t`. -/
theorem mem_sector_ne_of_mem_belowBagSet (hTD : G.IsTreeDecomposition T X)
    {r t s : I} {v : V} (hv : v ∈ belowBagSet hTD.isTree r X t) (hvs : v ∈ X s) :
    s ∈ hTD.isTree.sector r t ∧ s ≠ t := by
  obtain ⟨⟨s₁, hs₁, -, hvs₁⟩, hvt⟩ := (mem_belowBagSet_iff hTD.isTree).mp hv
  refine ⟨?_, fun hst ↦ hvt (hst ▸ hvs)⟩
  by_contra hnot
  exact hvt ((hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
    (hTD.preconnected_fiber v)) hvs₁ hvs (hTD.isTree.uniquePath_isPath s₁ s)
    (mem_uniquePath_of_mem_sector_notMem_sector hTD.isTree hs₁ hnot))

/-- If the root bag `X r` is empty, then `belowBagSet hTD.isTree r X r = Set.univ`. -/
theorem belowBagSet_root_of_bag_eq_empty (hTD : G.IsTreeDecomposition T X)
    {r : I} (hr : X r = ∅) : belowBagSet hTD.isTree r X r = Set.univ := by
  ext v; simp only [mem_belowBagSet_iff, IsTree.sector_root, Set.mem_univ, true_and, hr,
    Set.mem_empty_iff_false, not_false_eq_true, and_true, iff_true]
  obtain ⟨s, hs⟩ := hTD.exists_mem_of_vertex v
  exact ⟨s, fun hsr ↦ by subst hsr; simp [hr] at hs, hs⟩

/-- Monotonicity of `belowBagSet` along the ancestor order: `s` below `t` implies `H_s ⊆ H_t`. -/
theorem belowBagSet_mono_of_isAncestor (hTD : G.IsTreeDecomposition T X)
    {r t s : I} (hanc : hTD.isTree.IsAncestor r t s) :
    belowBagSet hTD.isTree r X s ⊆ belowBagSet hTD.isTree r X t := fun v hv ↦ by
  obtain ⟨⟨w, hws, hwne, hvw⟩, _⟩ := (mem_belowBagSet_iff hTD.isTree).mp hv
  refine (mem_belowBagSet_iff hTD.isTree).mpr ⟨⟨w, hTD.isTree.isAncestor_trans hanc hws,
    fun hwt ↦ hwne (hTD.isTree.isAncestor_antisymm hws (hwt ▸ hanc)).symm, hvw⟩, fun hvt ↦ ?_⟩
  obtain ⟨hts, hne⟩ := mem_sector_ne_of_mem_belowBagSet hTD hv hvt
  exact hne (hTD.isTree.isAncestor_antisymm hanc hts)

/-- Monotonicity of `belowBagSet` from child to parent. -/
theorem belowBagSet_mono_of_isChild (hTD : G.IsTreeDecomposition T X)
    {r t c : I} (hc : hTD.isTree.IsChild r t c) :
    belowBagSet hTD.isTree r X c ⊆ belowBagSet hTD.isTree r X t :=
  belowBagSet_mono_of_isAncestor hTD hc.isAncestor

/-- At a base node `t`, `belowBagSet hT r X t = ∅`. -/
theorem IsBaseNode.belowBagSet_eq_empty {hT : T.IsTree} {r t : I} (h : IsBaseNode hT r X t) :
    belowBagSet hT r X t = ∅ := Set.eq_empty_of_forall_notMem fun _ hv ↦
  let ⟨c, hc, _⟩ := mem_belowBagSet_exists_child hv; h.2.1 c hc

/-- At an introduce node `t` with unique child `c`, `belowBagSet` is unchanged (`H_t = H_c`). -/
theorem IsIntroduceNode.belowBagSet_eq (hTD : G.IsTreeDecomposition T X) {r t c : I} {u : V}
    (hc : ∀ c', hTD.isTree.IsChild r t c' ↔ c' = c) (hX : X t = insert u (X c)) :
    belowBagSet hTD.isTree r X t = belowBagSet hTD.isTree r X c := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (belowBagSet_mono_of_isChild hTD ((hc c).mpr rfl))
  have hvc : v ∉ X c := fun h ↦ ((mem_belowBagSet_iff _).mp hv).2 (hX ▸ Set.mem_insert_of_mem u h)
  obtain ⟨c', hc', s, hsc', hvs⟩ := mem_belowBagSet_exists_child hv
  exact (mem_belowBagSet_iff hTD.isTree).mpr
    ⟨⟨s, ((hc c').mp hc') ▸ hsc', fun hsc ↦ hvc (hsc ▸ hvs), hvs⟩, hvc⟩

/-- At a forget node `t` with unique child `c` forgetting `u` (`X c = insert u (X t)`),
`belowBagSet t = insert u (belowBagSet c)`. -/
theorem IsForgetNode.belowBagSet_eq_insert (hTD : G.IsTreeDecomposition T X) {r t c : I} {u : V}
    (hc : ∀ c', hTD.isTree.IsChild r t c' ↔ c' = c) (hu : u ∉ X t) (hX : X c = insert u (X t)) :
    belowBagSet hTD.isTree r X t = insert u (belowBagSet hTD.isTree r X c) := by
  have hct : hTD.isTree.IsChild r t c := (hc c).mpr rfl
  refine Set.ext fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ hv.elim (fun hvu ↦ hvu ▸
    (mem_belowBagSet_iff _).mpr ⟨⟨c, hct.isAncestor, hct.ne.symm, hX ▸ Set.mem_insert u _⟩, hu⟩)
    (belowBagSet_mono_of_isChild hTD hct ·)⟩
  by_cases hvu : v = u
  · exact .inl hvu
  · have hvc : v ∉ X c := fun h ↦ (hX ▸ h).elim hvu ((mem_belowBagSet_iff _).mp hv).2
    obtain ⟨c', hc', s, hsc', hvs⟩ := mem_belowBagSet_exists_child hv
    exact .inr ((mem_belowBagSet_iff _).mpr
      ⟨⟨s, ((hc c').mp hc') ▸ hsc', fun hsc ↦ hvc (hsc ▸ hvs), hvs⟩, hvc⟩)

/-- At a join node `t` with distinct children `c₁, c₂` (`X t = X c₁ = X c₂`),
`belowBagSet t = belowBagSet c₁ ∪ belowBagSet c₂`. -/
theorem IsJoinNode.belowBagSet_eq_union (hTD : G.IsTreeDecomposition T X) {r t c₁ c₂ : I}
    (hc : ∀ c, hTD.isTree.IsChild r t c ↔ c = c₁ ∨ c = c₂)
    (hX₁ : X t = X c₁) (hX₂ : X t = X c₂) :
    belowBagSet hTD.isTree r X t =
      belowBagSet hTD.isTree r X c₁ ∪ belowBagSet hTD.isTree r X c₂ := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (Set.union_subset
    (belowBagSet_mono_of_isChild hTD ((hc c₁).mpr (.inl rfl)))
    (belowBagSet_mono_of_isChild hTD ((hc c₂).mpr (.inr rfl))))
  have hvt := ((mem_belowBagSet_iff _).mp hv).2
  obtain ⟨c', hc', s, hsc', hvs⟩ := mem_belowBagSet_exists_child hv
  rcases (hc c').mp hc' with rfl | rfl
  · exact .inl ((mem_belowBagSet_iff _).mpr
      ⟨⟨s, hsc', fun h ↦ hvt (hX₁ ▸ h ▸ hvs), hvs⟩, hX₁ ▸ hvt⟩)
  · exact .inr ((mem_belowBagSet_iff _).mpr
      ⟨⟨s, hsc', fun h ↦ hvt (hX₂ ▸ h ▸ hvs), hvs⟩, hX₂ ▸ hvt⟩)

/-- The below-bag sets of any two distinct children `c₁ ≠ c₂` of `t` are disjoint. -/
theorem IsJoinNode.disjoint_belowBagSet (hTD : G.IsTreeDecomposition T X) {r t c₁ c₂ : I}
    (hc₁ : hTD.isTree.IsChild r t c₁) (hc₂ : hTD.isTree.IsChild r t c₂) (hne : c₁ ≠ c₂) :
    Disjoint (belowBagSet hTD.isTree r X c₁) (belowBagSet hTD.isTree r X c₂) :=
  Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    let ⟨⟨_, hs₂, _, hvs₂⟩, _⟩ := (mem_belowBagSet_iff hTD.isTree).mp hv₂
    Set.disjoint_left.mp (hTD.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hne)
      (mem_sector_ne_of_mem_belowBagSet hTD hv₁ hvs₂).1 hs₂

/-- No edge of `G` joins the below-bag sets of two distinct children `c₁ ≠ c₂` of `t`. -/
theorem IsJoinNode.not_adj_belowBagSet (hTD : G.IsTreeDecomposition T X) {r t c₁ c₂ : I}
    (hc₁ : hTD.isTree.IsChild r t c₁) (hc₂ : hTD.isTree.IsChild r t c₂) (hne : c₁ ≠ c₂)
    {u v : V} (hu : u ∈ belowBagSet hTD.isTree r X c₁) (hv : v ∈ belowBagSet hTD.isTree r X c₂) :
    ¬ G.Adj u v := fun hadj ↦
  let ⟨_, hus, hvs⟩ := hTD.exists_bag_of_adj hadj
  Set.disjoint_left.mp (hTD.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hne)
    (mem_sector_ne_of_mem_belowBagSet hTD hu hus).1
    (mem_sector_ne_of_mem_belowBagSet hTD hv hvs).1

/-- No edge of `G` joins `belowBagSet t` to `(belowBagSet t ∪ X t)ᶜ`. -/
theorem not_adj_belowBagSet_compl (hTD : G.IsTreeDecomposition T X)
    (r t : I) {u v : V} (hu : u ∈ belowBagSet hTD.isTree r X t)
    (hv : v ∉ belowBagSet hTD.isTree r X t) (hvt : v ∉ X t) : ¬ G.Adj u v := fun hadj ↦ by
  obtain ⟨s, hus, hvs⟩ := hTD.exists_bag_of_adj hadj
  obtain ⟨hs, hsne⟩ := mem_sector_ne_of_mem_belowBagSet hTD hu hus
  exact hv ((mem_belowBagSet_iff hTD.isTree).mpr ⟨⟨s, hs, hsne, hvs⟩, hvt⟩)

end BelowBagSet

/-! ### 3. Unconditional Kloks Nice Tree Decomposition Theorem -/

section KloksTheorem

variable {V : Type*}

section AttachTreeRooted

variable {I₁ I₂ : Type*} {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}

private lemma attachTree_support_inr_inr (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (a : I₁) (b r₂ w : I₂) :
    ((isTree_attachTree h₁ h₂ a b).uniquePath (.inr r₂) (.inr w)).support =
      (h₂.uniquePath r₂ w).support.map Sum.inr := by
  let q : (attachTree T₁ T₂ a b).Walk (.inr r₂) (.inr w) :=
    (h₂.uniquePath r₂ w).map (attachTreeInrHom T₁ T₂ a b)
  have hq : q.IsPath :=
    (h₂.uniquePath_isPath r₂ w).map (f := attachTreeInrHom T₁ T₂ a b) Sum.inr_injective
  rw [← (isTree_attachTree h₁ h₂ a b).uniquePath_eq_of_isPath hq]
  exact Walk.support_map (attachTreeInrHom T₁ T₂ a b) (h₂.uniquePath r₂ w)

private lemma attachTree_support_inr_inl (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (a : I₁) (b r₂ : I₂)
    (y : I₁) : ((isTree_attachTree h₁ h₂ a b).uniquePath (.inr r₂) (.inl y)).support =
      (h₂.uniquePath r₂ b).support.map Sum.inr ++ (h₁.uniquePath a y).support.map Sum.inl := by
  let p₂ : (attachTree T₁ T₂ a b).Walk (.inr r₂) (.inr b) :=
    (h₂.uniquePath r₂ b).map (attachTreeInrHom T₁ T₂ a b)
  let p₁ : (attachTree T₁ T₂ a b).Walk (.inl a) (.inl y) :=
    (h₁.uniquePath a y).map (attachTreeInlHom T₁ T₂ a b)
  let hadj : (attachTree T₁ T₂ a b).Adj (.inr b) (.inl a) := ⟨rfl, rfl⟩
  let w : (attachTree T₁ T₂ a b).Walk (.inr r₂) (.inl y) := p₂.append (.cons hadj p₁)
  have hp₂ : p₂.support = (h₂.uniquePath r₂ b).support.map Sum.inr :=
    Walk.support_map (attachTreeInrHom T₁ T₂ a b) (h₂.uniquePath r₂ b)
  have hp₁ : p₁.support = (h₁.uniquePath a y).support.map Sum.inl :=
    Walk.support_map (attachTreeInlHom T₁ T₂ a b) (h₁.uniquePath a y)
  have hsupp : w.support = (h₂.uniquePath r₂ b).support.map Sum.inr ++
      (h₁.uniquePath a y).support.map Sum.inl := by simp [w, Walk.support_append, hp₂, hp₁]
  have hw : w.IsPath := Walk.IsPath.mk' <| by
    rw [hsupp, List.nodup_append]
    refine ⟨(h₂.uniquePath_isPath r₂ b).support_nodup.map Sum.inr_injective,
      (h₁.uniquePath_isPath a y).support_nodup.map Sum.inl_injective, fun _ hx₂ _ hx₁ hxy ↦ ?_⟩
    rcases List.mem_map.mp hx₂ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩; cases hxy
  rw [← (isTree_attachTree h₁ h₂ a b).uniquePath_eq_of_isPath hw, hsupp]

private lemma attachTree_isChild_inr_inl (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (a : I₁) (b r₂ : I₂)
    (x : I₁) (c : I₁ ⊕ I₂) :
    (isTree_attachTree h₁ h₂ a b).IsChild (.inr r₂) (.inl x) c ↔
      ∃ y : I₁, c = .inl y ∧ h₁.IsChild a x y := by
  cases c with
  | inl y => simp [IsTree.isChild_def, IsTree.isAncestor_def,
      attachTree_support_inr_inl h₁ h₂ a b r₂ y]
  | inr w => simp [IsTree.isChild_def, IsTree.isAncestor_def,
      attachTree_support_inr_inr h₁ h₂ a b r₂ w]

private lemma attachTree_isChild_inr_inr (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (a : I₁) (b r₂ z : I₂)
    (c : I₁ ⊕ I₂) : (isTree_attachTree h₁ h₂ a b).IsChild (.inr r₂) (.inr z) c ↔
      (∃ w : I₂, c = .inr w ∧ h₂.IsChild r₂ z w) ∨ (z = b ∧ c = .inl a) := by
  cases c with
  | inl y =>
    simp only [IsTree.isChild_def, attachTree_adj, IsTree.isAncestor_def,
      attachTree_support_inr_inl h₁ h₂ a b r₂ y, List.mem_append, List.mem_map,
      Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_and, and_false, exists_false,
      false_or, or_false, exists_eq_right]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨rfl, rfl⟩ ↦ ⟨⟨rfl, rfl⟩, Walk.end_mem_support _⟩⟩
  | inr w => simp [IsTree.isChild_def, IsTree.isAncestor_def,
      attachTree_support_inr_inr h₁ h₂ a b r₂ w]

private lemma attachTree_isChild_unit (h₁ : T₁.IsTree) (a : I₁) (c : I₁ ⊕ Unit) :
    (isTree_attachTree h₁ (IsTree.of_subsingleton (G := (⊥ : SimpleGraph Unit))) a ()).IsChild
      (.inr ()) (.inr ()) c ↔ c = .inl a := by
  rw [attachTree_isChild_inr_inr h₁ IsTree.of_subsingleton a () () () c]
  simp only [true_and, or_iff_right_iff_imp]; rintro ⟨⟨⟩, _, hb⟩; exact hb.1.elim

end AttachTreeRooted

private def IsLeafOrNice {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) (X : I → Set V)
    (t : I) : Prop :=
  ((∀ c, ¬ hT.IsChild r t c) ∧ X t = ∅) ∨
    IsIntroduceNode hT r X t ∨ IsForgetNode hT r X t ∨ IsJoinNode hT r X t

private lemma lift_isLeafOrNice {A C : Type*} {Ta : SimpleGraph A} {Tc : SimpleGraph C}
    {hTa : Ta.IsTree} {hTc : Tc.IsTree} {ra : A} {rc : C} {Xa : A → Set V} {Xc : C → Set V}
    (f : A → C) (hf : Function.Injective f) (hbag : ∀ x, Xc (f x) = Xa x)
    (hch : ∀ x c, hTc.IsChild rc (f x) c ↔ ∃ y, c = f y ∧ hTa.IsChild ra x y)
    {x : A} (hx : IsLeafOrNice hTa ra Xa x) : IsLeafOrNice hTc rc Xc (f x) := by
  have huniq : ∀ c, (∀ c', hTa.IsChild ra x c' ↔ c' = c) →
      ∀ c', hTc.IsChild rc (f x) c' ↔ c' = f c := fun c hc c' ↦ by
    rw [hch]; exact ⟨fun ⟨y, hy, hcy⟩ ↦ hy ▸ congrArg f ((hc y).mp hcy),
      fun heq ↦ ⟨c, heq, (hc c).mpr rfl⟩⟩
  rcases hx with ⟨h0, hE⟩ | ⟨c, hc, u, hu, hX⟩ | ⟨c, hc, u, hu, hX⟩ | ⟨c₁, c₂, hne, hc, hX₁, hX₂⟩
  · exact .inl ⟨fun c hc' ↦ let ⟨y, _, hy⟩ := (hch x c).mp hc'; h0 y hy, (hbag x).trans hE⟩
  · exact .inr (.inl ⟨f c, huniq c hc, u, by rwa [hbag], by rw [hbag, hbag, hX]⟩)
  · exact .inr (.inr (.inl ⟨f c, huniq c hc, u, by rwa [hbag], by rw [hbag, hbag, hX]⟩))
  · refine .inr (.inr (.inr ⟨f c₁, f c₂, fun h ↦ hne (hf h), fun c' ↦ ?_,
      by rw [hbag, hbag, hX₁], by rw [hbag, hbag, hX₂]⟩))
    rw [hch]
    exact ⟨fun ⟨y, hy, hcy⟩ ↦ by subst hy; exact ((hc y).mp hcy).imp (congrArg f) (congrArg f),
      fun h ↦ h.elim (fun heq ↦ ⟨c₁, heq, (hc c₁).mpr (.inl rfl)⟩)
        (fun heq ↦ ⟨c₂, heq, (hc c₂).mpr (.inr rfl)⟩)⟩

private def IsNiceBagTree {I : Type*} (T : SimpleGraph I) (X : I → Set V) (r : I) (k : ℕ) :
    Prop :=
  ∃ hT : T.IsTree, (∀ t : I, (X t).Finite ∧ (X t).ncard ≤ k + 1) ∧
    (∀ v : V, (T.induce {t : I | v ∈ X t}).Preconnected) ∧ ∀ t : I, IsLeafOrNice hT r X t

private def HasNiceBagTree (k : ℕ) (B U : Set V) (bags : Set (Set V)) : Prop :=
  ∃ (I : Type) (_ : Finite I) (T : SimpleGraph I) (X : I → Set V) (r : I),
    IsNiceBagTree T X r k ∧ X r = B ∧ (⋃ t, X t) = U ∧ bags ⊆ Set.range X

private lemma niceBagTree_empty (k : ℕ) :
    IsNiceBagTree (⊥ : SimpleGraph Unit) (fun _ : Unit ↦ (∅ : Set V)) () k :=
  ⟨IsTree.of_subsingleton, fun _ ↦ ⟨Set.finite_empty, by simp⟩,
    fun _ ↦ Preconnected.of_subsingleton, fun _ ↦ .inl ⟨fun _ hc ↦ hc.1.elim, rfl⟩⟩

private lemma niceBagTree_addRoot {I : Type} {T : SimpleGraph I} {X : I → Set V} {r : I} {k : ℕ}
    (h : IsNiceBagTree T X r k) {B : Set V} (hBfin : B.Finite) (hBcard : B.ncard ≤ k + 1)
    (hconn : ∀ v : V, (∃ t : I, v ∈ X t) → v ∈ B → v ∈ X r)
    (hroot : (∃ u : V, u ∉ X r ∧ B = insert u (X r)) ∨ (∃ u : V, u ∉ B ∧ X r = insert u B)) :
    IsNiceBagTree (attachTree T (⊥ : SimpleGraph Unit) r ()) (Sum.elim X (fun _ ↦ B))
      (.inr ()) k := by
  obtain ⟨hT, hbags, hfib, hnodes⟩ := h
  refine ⟨isTree_attachTree hT IsTree.of_subsingleton r (),
    fun s ↦ s.rec hbags fun _ ↦ ⟨hBfin, hBcard⟩,
    fun v ↦ (preconnected_induce_attachTree_iff ..).mpr ⟨hfib v, Preconnected.of_subsingleton,
      fun ⟨t, ht⟩ ⟨⟨⟩, hvB⟩ ↦ ⟨hconn v ⟨t, ht⟩ hvB, hvB⟩⟩, ?_⟩
  rintro (t | ⟨⟩)
  · exact lift_isLeafOrNice Sum.inl Sum.inl_injective (fun _ ↦ rfl)
      (fun x c ↦ attachTree_isChild_inr_inl hT IsTree.of_subsingleton r () () x c) (hnodes t)
  · have hch := attachTree_isChild_unit hT r
    exact hroot.elim (fun ⟨u, hu, hB⟩ ↦ .inr (.inl ⟨.inl r, hch, u, hu, hB⟩))
      (fun ⟨u, hu, hB⟩ ↦ .inr (.inr (.inl ⟨.inl r, hch, u, hu, hB⟩)))

private lemma hasNiceBagTree_forget {k : ℕ} {B₀ B U : Set V} {bags : Set (Set V)}
    (h : HasNiceBagTree k B₀ U bags) (hsub : B ⊆ B₀) : HasNiceBagTree k B U bags := by
  have hgen : ∀ n : ℕ, ∀ B₀ : Set V, HasNiceBagTree k B₀ U bags → B ⊆ B₀ →
      (B₀ \ B).ncard = n → HasNiceBagTree k B U bags := by
    intro n; induction n with
    | zero =>
      rintro B₀ ⟨I, hF, T, X, r, hN, hXr, hU, hcov⟩ hsub hcard
      exact ⟨I, hF, T, X, r, hN, hXr.trans (Set.Subset.antisymm (Set.sdiff_eq_empty.mp
        ((Set.ncard_eq_zero (hXr ▸ (hN.choose_spec.1 r).1).sdiff).mp hcard)) hsub), hU, hcov⟩
    | succ m ih =>
      rintro B₀ ⟨I, _, T, X, r, hN, rfl, hU, hcov⟩ hsub hcard
      obtain ⟨u, huX, huB⟩ := Set.nonempty_of_ncard_ne_zero (s := X r \ B) (by omega)
      let B₁ : Set V := X r \ {u}
      have hstep := niceBagTree_addRoot hN (B := B₁) (hN.choose_spec.1 r).1.sdiff
        ((Set.ncard_le_ncard Set.sdiff_subset (hN.choose_spec.1 r).1).trans (hN.choose_spec.1 r).2)
        (fun _ _ hvB ↦ hvB.1)
        (.inr ⟨u, by simp [B₁], by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem huX]⟩)
      have hUeq : (⋃ t' : I ⊕ Unit, Sum.elim X (fun _ ↦ B₁) t') = U := by
        rw [← hU]; ext v; simp only [Set.mem_iUnion]
        exact ⟨fun ⟨s, hs⟩ ↦ s.rec (fun t ht ↦ ⟨t, ht⟩) (fun _ ht ↦ ⟨r, ht.1⟩) hs,
          fun ⟨t, ht⟩ ↦ ⟨.inl t, ht⟩⟩
      exact ih B₁ ⟨I ⊕ Unit, inferInstance, attachTree T ⊥ r (), Sum.elim X fun _ ↦ B₁, .inr (),
        hstep, rfl, hUeq, fun A hA ↦ let ⟨t, ht⟩ := hcov hA; ⟨.inl t, ht⟩⟩
        (fun x hx ↦ ⟨hsub hx, fun hxu ↦ huB (hxu ▸ hx)⟩) (by
          have hdiff : B₁ \ B = (X r \ B) \ {u} := by ext x; simp [B₁]; tauto
          rw [hdiff, Set.ncard_sdiff_singleton_of_mem (⟨huX, huB⟩ : u ∈ X r \ B), hcard]; omega)
  exact hgen (B₀ \ B).ncard B₀ h hsub rfl

private lemma hasNiceBagTree_introduce {k : ℕ} {B₀ B U : Set V} {bags : Set (Set V)}
    (h : HasNiceBagTree k B₀ U bags) (hsub : B₀ ⊆ B) (hBfin : B.Finite) (hBcard : B.ncard ≤ k + 1)
    (hdisj : Disjoint (B \ B₀) U) : HasNiceBagTree k B (B ∪ U) bags := by
  have hgen : ∀ n : ℕ, ∀ B₀ U : Set V, HasNiceBagTree k B₀ U bags → B₀ ⊆ B →
      Disjoint (B \ B₀) U → (B \ B₀).ncard = n → HasNiceBagTree k B (B ∪ U) bags := by
    intro n; induction n with
    | zero =>
      rintro B₀ U ⟨I, hF, T, X, r, hN, hXr, hU, hcov⟩ hsub _ hcard
      have heq : B₀ = B := Set.Subset.antisymm hsub
        (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero hBfin.sdiff).mp hcard))
      exact ⟨I, hF, T, X, r, hN, hXr.trans heq, by
        rw [hU, Set.union_eq_right.mpr (by rw [← heq, ← hXr, ← hU]; exact Set.subset_iUnion X r)],
        hcov⟩
    | succ m ih =>
      rintro B₀ U ⟨I, _, T, X, r, hN, rfl, rfl, hcov⟩ hsub hdisj hcard
      obtain ⟨u, huB, huXr⟩ := Set.nonempty_of_ncard_ne_zero (s := B \ X r) (by omega)
      have huU : u ∉ ⋃ t, X t := Set.disjoint_left.mp hdisj ⟨huB, huXr⟩
      let B₁ : Set V := insert u (X r)
      have hB₁sub : B₁ ⊆ B := Set.insert_subset huB hsub
      have hstep := niceBagTree_addRoot hN (hBfin.subset hB₁sub)
        ((Set.ncard_le_ncard hB₁sub hBfin).trans hBcard)
        (fun v ⟨t, hvt⟩ hvB₁ ↦ hvB₁.elim (fun heq ↦ (huU (heq ▸ Set.mem_iUnion.mpr ⟨t, hvt⟩)).elim)
          id) (.inl ⟨u, huXr, rfl⟩)
      have hUeq : (⋃ t' : I ⊕ Unit, Sum.elim X (fun _ ↦ B₁) t') = insert u (⋃ t, X t) := by
        ext v; simp only [Set.mem_iUnion, Set.mem_insert_iff]
        exact ⟨fun ⟨s, hs⟩ ↦ s.rec (fun t ht ↦ .inr ⟨t, ht⟩)
          (fun _ ht ↦ ht.elim .inl fun h ↦ .inr ⟨r, h⟩) hs,
          fun h ↦ h.elim (fun heq ↦ ⟨.inr (), .inl heq⟩) fun ⟨t, ht⟩ ↦ ⟨.inl t, ht⟩⟩
      have hBU : B ∪ insert u (⋃ t, X t) = B ∪ (⋃ t, X t) := by
        ext x; simp only [Set.mem_union, Set.mem_insert_iff]
        exact ⟨fun h ↦ h.elim .inl fun hx ↦ hx.elim (fun heq ↦ .inl (heq ▸ huB)) .inr,
          fun h ↦ h.elim .inl fun hx ↦ .inr (.inr hx)⟩
      exact hBU ▸ ih B₁ (insert u (⋃ t, X t)) ⟨I ⊕ Unit, inferInstance, attachTree T ⊥ r (),
        Sum.elim X fun _ ↦ B₁, .inr (), hstep, rfl, hUeq,
        fun A hA ↦ let ⟨t, ht⟩ := hcov hA; ⟨.inl t, ht⟩⟩ hB₁sub
        (Set.disjoint_left.mpr fun x ⟨hB, h1⟩ hxU ↦ hxU.elim (fun hxu ↦ h1 (.inl hxu))
          (Set.disjoint_left.mp hdisj ⟨hB, fun h ↦ h1 (.inr h)⟩)) (by
          have hdiff : B \ B₁ = (B \ X r) \ {u} := by ext x; simp [B₁]; tauto
          rw [hdiff, Set.ncard_sdiff_singleton_of_mem (⟨huB, huXr⟩ : u ∈ B \ X r), hcard]; omega)
  exact hgen (B \ B₀).ncard B₀ U h hsub hdisj rfl

private lemma niceBagTree_join_raw {I₁ I₂ : Type} [Finite I₁] [Finite I₂]
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {X₁ : I₁ → Set V} {X₂ : I₂ → Set V}
    {r₁ : I₁} {r₂ : I₂} {k : ℕ} {B : Set V}
    (h₁ : IsNiceBagTree T₁ X₁ r₁ k) (h₂ : IsNiceBagTree T₂ X₂ r₂ k)
    (hr₁ : X₁ r₁ = B) (hr₂ : X₂ r₂ = B) (hcross : (⋃ t₁, X₁ t₁) ∩ (⋃ t₂, X₂ t₂) ⊆ B) :
    ∃ (I' : Type) (_ : Finite I') (T' : SimpleGraph I') (X' : I' → Set V) (r' : I')
      (hT' : T'.IsTree), IsNiceBagTree T' X' r' k ∧ IsJoinNode hT' r' X' r' ∧ X' r' = B ∧
      (⋃ t', X' t') = (⋃ t₁, X₁ t₁) ∪ (⋃ t₂, X₂ t₂) ∧
      Set.range X₁ ⊆ Set.range X' ∧ Set.range X₂ ⊆ Set.range X' := by
  obtain ⟨hT₁, hbags₁, hfib₁, hnodes₁⟩ := h₁; obtain ⟨hT₂, hbags₂, hfib₂, hnodes₂⟩ := h₂
  have hU : (⊥ : SimpleGraph Unit).IsTree := IsTree.of_subsingleton
  let Tm := attachTree T₁ (⊥ : SimpleGraph Unit) r₁ ()
  let Xm : I₁ ⊕ Unit → Set V := Sum.elim X₁ (fun _ ↦ B)
  have hTm : Tm.IsTree := isTree_attachTree hT₁ hU r₁ ()
  let T' := attachTree T₂ Tm r₂ (.inr ())
  let X' : I₂ ⊕ (I₁ ⊕ Unit) → Set V := Sum.elim X₂ Xm
  have hT' : T'.IsTree := isTree_attachTree hT₂ hTm r₂ (.inr ())
  have hB : B.Finite ∧ B.ncard ≤ k + 1 := hr₁ ▸ hbags₁ r₁
  have hjoin : IsJoinNode hT' (.inr (.inr ())) X' (.inr (.inr ())) :=
    ⟨.inl r₂, .inr (.inl r₁), by simp, fun c ↦ by
      rw [attachTree_isChild_inr_inr hT₂ hTm r₂ (.inr ()) (.inr ()) (.inr ()) c]
      simp only [true_and, attachTree_isChild_unit hT₁ r₁, exists_eq_right, or_comm],
      hr₂.symm, hr₁.symm⟩
  have hnice : IsNiceBagTree T' X' (.inr (.inr ())) k := by
    refine ⟨hT', ?_, fun v ↦ (preconnected_induce_attachTree_iff ..).mpr ⟨hfib₂ v,
      (preconnected_induce_attachTree_iff ..).mpr ⟨hfib₁ v, Preconnected.of_subsingleton,
        fun _ ⟨⟨⟩, hvB⟩ ↦ ⟨show v ∈ X₁ r₁ by rw [hr₁]; exact hvB, hvB⟩⟩,
      fun ⟨t₂, ht₂⟩ ⟨xm, hxm⟩ ↦ ?_⟩, ?_⟩
    · rintro (t₂ | (t₁ | ⟨⟩)); exacts [hbags₂ t₂, hbags₁ t₁, hB]
    · have hvB : v ∈ B := by
        rcases xm with t₁ | ⟨⟩
        · exact hcross ⟨Set.mem_iUnion.mpr ⟨t₁, hxm⟩, Set.mem_iUnion.mpr ⟨t₂, ht₂⟩⟩
        · exact hxm
      exact ⟨show v ∈ X₂ r₂ by rw [hr₂]; exact hvB, hvB⟩
    · rintro (t₂ | (t₁ | ⟨⟩))
      · exact lift_isLeafOrNice Sum.inl Sum.inl_injective (fun _ ↦ rfl)
          (fun x c ↦ attachTree_isChild_inr_inl hT₂ hTm r₂ (.inr ()) (.inr ()) x c) (hnodes₂ t₂)
      · exact lift_isLeafOrNice (fun y : I₁ ↦ (Sum.inr (Sum.inl y) : I₂ ⊕ I₁ ⊕ Unit))
          (Sum.inr_injective.comp Sum.inl_injective) (fun _ ↦ rfl) (fun x c ↦ by
            rw [attachTree_isChild_inr_inr hT₂ hTm r₂ (.inr ()) (.inr ()) (.inl x) c]
            simp only [reduceCtorEq, false_and, or_false]
            exact ⟨fun ⟨w, hcw, hw⟩ ↦ let ⟨y, hwy, hy⟩ :=
                (attachTree_isChild_inr_inl hT₁ hU r₁ () () x w).mp hw
                ⟨y, hcw.trans (congrArg Sum.inr hwy), hy⟩,
              fun ⟨y, hcy, hy⟩ ↦ ⟨.inl y, hcy,
                (attachTree_isChild_inr_inl hT₁ hU r₁ () () x (.inl y)).mpr ⟨y, rfl, hy⟩⟩⟩)
          (hnodes₁ t₁)
      · exact .inr (.inr (.inr hjoin))
  refine ⟨I₂ ⊕ (I₁ ⊕ Unit), inferInstance, T', X', .inr (.inr ()), hT', hnice, hjoin, rfl, ?_,
    fun _ ⟨t₁, ht⟩ ↦ ⟨.inr (.inl t₁), ht⟩, fun _ ⟨t₂, ht⟩ ↦ ⟨.inl t₂, ht⟩⟩
  ext v; simp only [Set.mem_iUnion, Set.mem_union]; constructor
  · rintro ⟨t₂ | (t₁ | ⟨⟩), ht⟩; exacts [.inr ⟨t₂, ht⟩, .inl ⟨t₁, ht⟩, .inl ⟨r₁, hr₁.symm ▸ ht⟩]
  · rintro (⟨t₁, ht⟩ | ⟨t₂, ht⟩); exacts [⟨.inr (.inl t₁), ht⟩, ⟨.inl t₂, ht⟩]

private lemma hasNiceBagTree_join {k : ℕ} {B U₁ U₂ : Set V} {bags₁ bags₂ : Set (Set V)}
    (h₁ : HasNiceBagTree k B U₁ bags₁) (h₂ : HasNiceBagTree k B U₂ bags₂)
    (hcross : U₁ ∩ U₂ ⊆ B) : HasNiceBagTree k B (U₁ ∪ U₂) (bags₁ ∪ bags₂) := by
  obtain ⟨_, _, _, _, _, hN₁, hr₁, hU₁, hc₁⟩ := h₁
  obtain ⟨_, _, _, _, _, hN₂, hr₂, hU₂, hc₂⟩ := h₂
  obtain ⟨I', hF', T', X', r', _, hN', _, hr', hU', hs₁, hs₂⟩ :=
    niceBagTree_join_raw hN₁ hN₂ hr₁ hr₂ (hU₁.symm ▸ hU₂.symm ▸ hcross)
  exact ⟨I', hF', T', X', r', hN', hr', by rw [hU', hU₁, hU₂],
    Set.union_subset (hc₁.trans hs₁) (hc₂.trans hs₂)⟩

private lemma hasNiceBagTree_of_bag {B : Set V} {k : ℕ} (hBfin : B.Finite)
    (hBcard : B.ncard ≤ k + 1) : HasNiceBagTree k B B {B} := by
  have h0 : HasNiceBagTree k (∅ : Set V) ∅ ∅ :=
    ⟨Unit, inferInstance, ⊥, fun _ ↦ ∅, (), niceBagTree_empty k, rfl, by simp, Set.empty_subset _⟩
  obtain ⟨I, hF, T, X, r, hN, hXr, hU, _⟩ :=
    hasNiceBagTree_introduce h0 (Set.empty_subset B) hBfin hBcard (by simp)
  exact ⟨I, hF, T, X, r, hN, hXr, by simpa using hU, fun A hA ↦ ⟨r, hXr.trans hA.symm⟩⟩

private lemma exists_hasNiceBagTree_sector {I₀ : Type*} [Finite I₀] {G : SimpleGraph V}
    {T₀ : SimpleGraph I₀} {X₀ : I₀ → Set V} {k : ℕ}
    (hTD₀ : G.IsTreeDecompositionOfWidthLe T₀ X₀ k) (r₀ : I₀) (t : I₀) :
    HasNiceBagTree k (X₀ t) (⋃ s ∈ hTD₀.1.isTree.sector r₀ t, X₀ s)
      (X₀ '' hTD₀.1.isTree.sector r₀ t) := by
  classical
  let _ : Fintype I₀ := Fintype.ofFinite I₀
  let hT₀ := hTD₀.1.isTree
  suffices hstrong : ∀ n : ℕ, ∀ t : I₀, (hT₀.sector r₀ t).ncard = n →
      HasNiceBagTree k (X₀ t) (⋃ s ∈ hT₀.sector r₀ t, X₀ s) (X₀ '' hT₀.sector r₀ t) from
    hstrong (hT₀.sector r₀ t).ncard t rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hcard
    have child_step : ∀ c ∈ hT₀.children r₀ t, HasNiceBagTree k (X₀ t)
        (X₀ t ∪ ⋃ s ∈ hT₀.sector r₀ c, X₀ s) (X₀ '' hT₀.sector r₀ c) := fun c hc ↦ by
      have hss : hT₀.sector r₀ c ⊂ hT₀.sector r₀ t :=
        Set.ssubset_iff_subset_ne.mpr ⟨fun _ hx ↦ hT₀.isAncestor_trans hc.isAncestor hx,
          fun heq ↦ hT₀.notMem_sector_of_isChild hc (heq.symm ▸ hT₀.self_mem_sector r₀ t)⟩
      refine hasNiceBagTree_introduce (hasNiceBagTree_forget
        (ih _ (hcard ▸ Set.ncard_lt_ncard hss (Set.toFinite _)) c rfl)
        (B := X₀ c ∩ X₀ t) Set.inter_subset_left)
        Set.inter_subset_right (hTD₀.2 t).1 (hTD₀.2 t).2 ?_
      rw [Set.disjoint_left]; intro v ⟨hvt, hvnot⟩ hvU
      obtain ⟨s, hs, hvs⟩ := Set.mem_iUnion₂.mp hvU
      exact hvnot ⟨(hT₀.preconnected_induce_iff_forall_isPath_subset.mp
        (hTD₀.1.preconnected_fiber v)) hvs hvt (hT₀.uniquePath_isPath s t)
        (mem_uniquePath_of_mem_sector_notMem_sector hT₀ hs (hT₀.notMem_sector_of_isChild hc)), hvt⟩
    let seg (L : List I₀) : Set I₀ := insert t (⋃ c ∈ L, hT₀.sector r₀ c)
    have hfold : ∀ (L : List I₀), L.Nodup → (∀ c ∈ L, hT₀.IsChild r₀ t c) →
        HasNiceBagTree k (X₀ t) (⋃ s ∈ seg L, X₀ s) (X₀ '' seg L) := by
      intro L; induction L with
      | nil =>
        intro _ _; have hseg : seg [] = {t} := by simp [seg]
        rw [hseg, Set.biUnion_singleton, Set.image_singleton]
        exact hasNiceBagTree_of_bag (hTD₀.2 t).1 (hTD₀.2 t).2
      | cons c rest ihL =>
        intro hnd hall; obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        have hchc : hT₀.IsChild r₀ t c := hall c (List.mem_cons_self ..)
        have hseg : seg (c :: rest) = seg rest ∪ hT₀.sector r₀ c := by
          ext s; simp only [seg, Set.mem_union, Set.mem_insert_iff, Set.mem_iUnion, List.mem_cons,
            exists_prop]
          exact ⟨fun h ↦ h.elim (fun h ↦ .inl (.inl h)) fun ⟨c', hc', hs⟩ ↦
              hc'.elim (fun hc' ↦ .inr (hc' ▸ hs)) fun hc' ↦ .inl (.inr ⟨c', hc', hs⟩),
            fun h ↦ h.elim (fun h ↦ h.elim .inl fun ⟨c', hc', hs⟩ ↦ .inr ⟨c', .inr hc', hs⟩)
              fun hs ↦ .inr ⟨c, .inl rfl, hs⟩⟩
        have hj := hasNiceBagTree_join (ihL hnd' fun c' hc' ↦ hall c' (List.mem_cons_of_mem c hc'))
          (child_step c hchc) (by
            rintro v ⟨hva, hvb⟩; by_cases hvt : v ∈ X₀ t
            · exact hvt
            · obtain ⟨s₁, hs₁, hvs₁⟩ := Set.mem_iUnion₂.mp hva
              obtain ⟨c', hc'L, hs₁c⟩ : ∃ c' ∈ rest, s₁ ∈ hT₀.sector r₀ c' :=
                hs₁.elim (fun h ↦ (hvt (h ▸ hvs₁)).elim) (by simp [Set.mem_iUnion, exists_prop])
              obtain ⟨s₂, hs₂, hvs₂⟩ := Set.mem_iUnion₂.mp (hvb.resolve_left hvt)
              exact (hT₀.preconnected_induce_iff_forall_isPath_subset.mp
                (hTD₀.1.preconnected_fiber v)) hvs₁ hvs₂ (hT₀.uniquePath_isPath s₁ s₂)
                (mem_uniquePath_of_isChild_ne hT₀ (hall c' (List.mem_cons_of_mem c hc'L)) hchc
                  (fun h ↦ hnot (h ▸ hc'L)) hs₁c hs₂))
        have hU : (⋃ s ∈ seg rest, X₀ s) ∪ (X₀ t ∪ ⋃ s ∈ hT₀.sector r₀ c, X₀ s) =
            ⋃ s ∈ seg (c :: rest), X₀ s := by
          rw [hseg, Set.biUnion_union]; ext v; simp only [Set.mem_union]
          exact ⟨fun h ↦ h.elim .inl fun h2 ↦ h2.elim
            (fun ht ↦ .inl (Set.mem_biUnion (Set.mem_insert _ _) ht)) .inr,
            fun h ↦ h.elim .inl fun h2 ↦ .inr (.inr h2)⟩
        rwa [hU, ← Set.image_union, ← hseg] at hj
    have hL := hfold (hT₀.childrenFinset r₀ t).toList (Finset.nodup_toList _) fun c hc ↦
      hT₀.mem_childrenFinset_iff.mp (Finset.mem_toList.mp hc)
    rwa [show seg (hT₀.childrenFinset r₀ t).toList = hT₀.sector r₀ t by
      rw [hT₀.sector_eq_insert_biUnion_children r₀ t]; ext s
      simp [seg, hT₀.mem_childrenFinset_iff]] at hL

/-- **Kloks's Nice Tree Decomposition Theorem (unconditional, 1994)**: every width-`≤ k` tree
decomposition of `G` on a finite tree admits a nice tree decomposition of width `≤ k` on `Fin n`
(works unconditionally, including when `V` is empty or `k = 0`). -/
theorem exists_isNice_of_isTreeDecompositionOfWidthLe {I₀ : Type*} [Finite I₀] {G : SimpleGraph V}
    {T₀ : SimpleGraph I₀} {X₀ : I₀ → Set V} {k : ℕ}
    (hTD₀ : G.IsTreeDecompositionOfWidthLe T₀ X₀ k) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (r : Fin n),
      IsNiceTreeDecomposition G T X r ∧ G.IsTreeDecompositionOfWidthLe T X k := by
  obtain ⟨r₀⟩ := hTD₀.1.isTree.connected.nonempty
  obtain ⟨I₂, _, T₂, X₂, r₂, hN₂, hXr₂, hU₂, hcov₂⟩ :=
    hasNiceBagTree_forget (exists_hasNiceBagTree_sector hTD₀ r₀ r₀) (Set.empty_subset _)
  obtain ⟨I₃, _, T₃, X₃, r₃, _, hN₃, hjoin, hXr₃, hU₃, hsub₃, _⟩ :=
    niceBagTree_join_raw hN₂ (niceBagTree_empty (V := V) k) hXr₂ rfl (by simp)
  obtain ⟨hT₃, hbags₃, hfib₃, hnodes₃⟩ := hN₃
  have hTD₃ : G.IsTreeDecomposition T₃ X₃ :=
    ⟨hT₃, by rw [hU₃]; ext v; simpa [hU₂] using hTD₀.1.exists_mem_of_vertex v,
      fun u v hadj ↦ let ⟨s, hus, hvs⟩ := hTD₀.1.exists_bag_of_adj hadj
        let ⟨i₃, hi₃⟩ := hsub₃ (hcov₂ ⟨s, by simp, rfl⟩); ⟨i₃, hi₃.symm ▸ hus, hi₃.symm ▸ hvs⟩,
      hfib₃⟩
  have hnice₃ : IsNiceTreeDecomposition G T₃ X₃ r₃ := ⟨hTD₃, hXr₃, fun t ↦ by
    by_cases htr : t = r₃
    · subst htr; exact .inr (.inr (.inr hjoin))
    · rcases hnodes₃ t with ⟨h0, hE⟩ | hi | hf | hj
      exacts [.inl ⟨htr, h0, hE⟩, .inr (.inl hi), .inr (.inr (.inl hf)), .inr (.inr (.inr hj))]⟩
  let _ : Fintype I₃ := Fintype.ofFinite I₃
  let e : T₃.comap (Fintype.equivFin I₃).symm ≃g T₃ :=
    { toEquiv := (Fintype.equivFin I₃).symm, map_rel_iff' := Iff.rfl }
  exact ⟨Fintype.card I₃, _, X₃ ∘ (Fintype.equivFin I₃).symm, e.symm r₃,
    hnice₃.comap_treeIso e, ⟨hTD₃.comap_treeIso e, fun t ↦ hbags₃ _⟩⟩

/-- Every graph satisfying `G.HasTreewidthLe k` admits a nice tree decomposition of width `≤ k`
on `Fin n`. -/
theorem exists_isNice_of_hasTreewidthLe {G : SimpleGraph V} {k : ℕ} (h : G.HasTreewidthLe k) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (r : Fin n),
      IsNiceTreeDecomposition G T X r ∧ G.IsTreeDecompositionOfWidthLe T X k :=
  let ⟨_, _, _, hTD⟩ := h; exists_isNice_of_isTreeDecompositionOfWidthLe hTD

/-- Every finite simple graph `G` (including empty graphs) admits an optimal nice tree
decomposition of width `≤ G.treewidth` on `Fin n`. -/
theorem exists_isNice_treewidth [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (r : Fin n),
      IsNiceTreeDecomposition G T X r ∧ G.IsTreeDecompositionOfWidthLe T X G.treewidth :=
  exists_isNice_of_hasTreewidthLe G.hasTreewidthLe_treewidth

end KloksTheorem

end Papers.arxiv_2502_00434

end
