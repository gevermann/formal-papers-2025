module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.Defs
public import Papers.arxiv_2504_17887.BasicProperties
public import Papers.arxiv_2504_17887.PartialDT
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# Contracted Auxiliary Tree Graph Theory (Section 3.3 of arXiv:2504.17887)

Constructs the contracted tree `auxTreeGraph T hT A = (A, {uv | openPath u v ∩ A = ∅})` for any
nonempty median-closed subset `A` of vertices of a tree `T`, proves it is a tree, and proves that
every decision tree on `auxTreeGraph T hT A` lifts via `SearchTree.map Subtype.val` to a valid
partial decision tree for `(T, S)`.

## Main definitions
- `SearchTree.map`: relabels queried vertices in a `SearchTree V` along `f : V → W`.
- `IsMedianClosed`: median closure (Steiner closure) of a finite vertex subset `A`.
- `auxTreeGraph`: contracted auxiliary tree on vertex set `A`.

## Main results
- `exists_tree_median`, `isMedianClosed_of_branchVerts`: tree medians and degree-`≥ 3` closure.
- `isTree_auxTreeGraph`: `(auxTreeGraph T hT A).IsTree` for nonempty median-closed `A`.
- `isPartialDecisionTree_of_auxTree`: lifting decision trees of `auxTreeGraph` to partial DTs.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

section SearchTreeMap

variable {V W : Type*}

mutual
/-- Relabel every queried vertex in a `SearchTree V` via `f : V → W`. -/
@[expose] def SearchTree.map (f : V → W) : SearchTree V → SearchTree W
  | .node q cs => .node (f q) (SearchTree.mapList f cs)

/-- Map `SearchTree.map f` across a list of child search trees. -/
@[expose] def SearchTree.mapList (f : V → W) : List (SearchTree V) → List (SearchTree W)
  | [] => []
  | c :: cs => SearchTree.map f c :: SearchTree.mapList f cs
end

/-- `SearchTree.mapList f cs` equals `cs.map (SearchTree.map f)`. -/
theorem SearchTree.mapList_eq_map (f : V → W) (cs : List (SearchTree V)) :
    SearchTree.mapList f cs = cs.map (SearchTree.map f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [SearchTree.mapList, ih]

/-- Root of a mapped search tree. -/
theorem SearchTree.map_root (f : V → W) (D : SearchTree V) :
    (D.map f).root = f D.root := by
  cases D; rfl

/-- Vertex set of a mapped search tree. -/
theorem SearchTree.map_verts [DecidableEq V] [DecidableEq W] (f : V → W) (D : SearchTree V) :
    (D.map f).verts = D.verts.image f := by
  induction D using SearchTree.ind with
  | h q cs ih =>
    ext y
    rw [SearchTree.map, SearchTree.mem_verts_node_iff, SearchTree.mapList_eq_map,
      Finset.mem_image]
    constructor
    · rintro (rfl | ⟨c', hc', hy⟩)
      · exact ⟨q, SearchTree.root_mem_verts _, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        rw [ih c hc, Finset.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c, hc, hx⟩), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases SearchTree.mem_verts_node_iff.mp hx with rfl | ⟨c, hc, hxc⟩
      · exact Or.inl rfl
      · right
        refine ⟨c.map f, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
        rw [ih c hc]
        exact Finset.mem_image_of_mem f hxc

/-- An injective map preserves `SearchTree.NodupVerts`. -/
theorem SearchTree.map_nodupVerts [DecidableEq V] [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) {D : SearchTree V} (hnd : D.NodupVerts) :
    (D.map f).NodupVerts := by
  induction D using SearchTree.ind with
  | h q cs ih =>
    obtain ⟨hqnot, hcsnd, hpw⟩ := SearchTree.nodupVerts_node_iff.mp hnd
    rw [SearchTree.map, SearchTree.mapList_eq_map, SearchTree.nodupVerts_node_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      obtain ⟨c', hc', hqc'⟩ := SearchTree.mem_vertsList_iff.mp hmem
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      rw [SearchTree.map_verts, Finset.mem_image] at hqc'
      obtain ⟨x, hxc, hfx⟩ := hqc'
      have hxq : x = q := hf hfx
      exact hqnot (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, hxq ▸ hxc⟩)
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact ih c hc (hcsnd c hc)
    · rw [List.pairwise_map]
      refine hpw.imp fun hdisj ↦ ?_
      rw [SearchTree.map_verts, SearchTree.map_verts, Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨x₂, hx₂, hfx⟩ := Finset.mem_image.mp hy2
      have := hf hfx
      exact Finset.disjoint_left.mp hdisj hx₁ (this ▸ hx₂)

/-- Cost of a mapped search tree under `c` equals the cost of the original tree under `c ∘ f`. -/
theorem SearchTree.map_cost [DecidableEq V] [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (c : W → ℝ) {D : SearchTree V} (hnd : D.NodupVerts) :
    (D.map f).cost c = D.cost (fun x ↦ c (f x)) := by
  induction D using SearchTree.ind with
  | h q cs ih =>
    have hnd' := SearchTree.map_nodupVerts hf hnd
    obtain ⟨_, hcsnd, _⟩ := SearchTree.nodupVerts_node_iff.mp hnd
    rw [SearchTree.cost_node hnd, SearchTree.map, SearchTree.mapList_eq_map]
    rw [SearchTree.cost_node (by simpa [SearchTree.map, SearchTree.mapList_eq_map] using hnd')]
    congr 1
    have hfold : ∀ l : List (SearchTree V), (∀ x ∈ l, x ∈ cs) →
        (l.map (SearchTree.map f)).foldr (fun d acc ↦ max (d.cost c) acc) 0 =
          l.foldr (fun d acc ↦ max (d.cost fun x ↦ c (f x)) acc) 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ihL =>
        have ha := hl a List.mem_cons_self
        simp only [List.map_cons, List.foldr_cons, ih a ha (hcsnd a ha),
          ihL (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))]
    exact hfold cs (fun _ h ↦ h)

end SearchTreeMap

section MedianClosedAndAuxGraph

variable {V : Type*}

/-- Every triple of vertices in a tree has a unique median lying on all three pairwise paths. -/
theorem exists_tree_median [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (u v w : V) :
    ∃ m : V,
      m ∈ treePathVerts T hT u v ∧
      m ∈ treePathVerts T hT u w ∧
      m ∈ treePathVerts T hT v w := by
  have hinter_ne : (treePathVerts T hT u v ∩ treePathVerts T hT u w).Nonempty :=
    ⟨u, Finset.mem_inter.mpr ⟨left_mem_treePathVerts hT u v, left_mem_treePathVerts hT u w⟩⟩
  obtain ⟨m, hmI, hm_max⟩ :=
    Finset.exists_max_image (treePathVerts T hT u v ∩ treePathVerts T hT u w)
      (T.dist u) hinter_ne
  have hm_uv := (Finset.mem_inter.mp hmI).1
  have hm_uw := (Finset.mem_inter.mp hmI).2
  refine ⟨m, hm_uv, hm_uw, ?_⟩
  -- Show `P(m, v)` and `P(m, w)` meet only at `m`, so their concatenation is `P(v, w)`.
  have hdisj : treePathVerts T hT m v ∩ treePathVerts T hT m w = {m} := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq_mv, hq_mw⟩
      have hq_uv : q ∈ treePathVerts T hT u v := by
        rw [treePathVerts_eq_union_of_mem hT hm_uv]; exact Finset.mem_union_right _ hq_mv
      have hq_uw : q ∈ treePathVerts T hT u w := by
        rw [treePathVerts_eq_union_of_mem hT hm_uw]; exact Finset.mem_union_right _ hq_mw
      have hqI : q ∈ treePathVerts T hT u v ∩ treePathVerts T hT u w :=
        Finset.mem_inter.mpr ⟨hq_uv, hq_uw⟩
      have hle := hm_max q hqI
      -- Since `m ∈ P(u, v)` and `q ∈ P(m, v)`, `m ∈ P(u, q)` so `dist u m + dist m q = dist u q`.
      have hm_uq : m ∈ treePathVerts T hT u q := by
        have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          ((mem_treePathVerts_iff hT).mp hm_uv)
        have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          ((mem_treePathVerts_iff hT).mp hq_mv)
        have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          ((mem_treePathVerts_iff hT).mp hq_uv)
        -- `P(u, v) = P(u, m) ∪ P(m, v)` and `P(u, q) ⊆ P(u, m) ∪ P(m, q)`.
        rcases Finset.mem_union.mp (treePathVerts_subset_union hT m u v
          (left_mem_treePathVerts hT m v)) with _ | _
        · have hsub := treePathVerts_subset_union hT u q v hm_uv
          rcases Finset.mem_union.mp hsub with h | h
          · exact h
          · -- `m ∈ P(q, v)` and `q ∈ P(m, v)` implies `q = m`.
            have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp h)
            have hzero : T.dist m q = 0 := by omega
            have hmq : m = q :=
              (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected m q))
            exact hmq ▸ right_mem_treePathVerts hT u q
        · have hsub := treePathVerts_subset_union hT u q v hm_uv
          rcases Finset.mem_union.mp hsub with h | h
          · exact h
          · have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp h)
            have hzero : T.dist m q = 0 := by omega
            have hmq : m = q :=
              (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected m q))
            exact hmq ▸ right_mem_treePathVerts hT u q
      have hdist := hT.dist_add_dist_eq_of_mem_uniquePath_support
        ((mem_treePathVerts_iff hT).mp hm_uq)
      have hzero : T.dist m q = 0 := by omega
      exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
        (not_not.mpr (hT.connected.preconnected m q))).symm
    · rintro rfl
      exact ⟨left_mem_treePathVerts hT _ v, left_mem_treePathVerts hT _ w⟩
  let p1 := hT.uniquePath v m
  let p2 := hT.uniquePath m w
  have hp12 : (p1.append p2).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath v m).support_nodup,
      (hT.uniquePath_isPath m w).support_nodup.tail, ?_⟩
    intro q₁ hq₁ q₂ hq₂ heq
    subst heq
    have hq₁_mv : q₁ ∈ treePathVerts T hT m v := by
      rw [treePathVerts_symm hT]; exact (mem_treePathVerts_iff hT).mpr hq₁
    have hq₁_mw : q₁ ∈ treePathVerts T hT m w :=
      (mem_treePathVerts_iff hT).mpr (List.mem_of_mem_tail hq₂)
    have hq₁_eq : q₁ = m := Finset.mem_singleton.mp
      (hdisj ▸ Finset.mem_inter.mpr ⟨hq₁_mv, hq₁_mw⟩)
    rw [hq₁_eq] at hq₂
    have hnd := (hT.uniquePath_isPath m w).support_nodup
    cases hp2 : p2 with
    | nil => rw [hp2] at hq₂; simp at hq₂
    | cons hadj rest =>
      have hnd' : (Walk.cons hadj rest).support.Nodup := hp2 ▸ hnd
      rw [Walk.support_cons, List.nodup_cons] at hnd'
      rw [hp2, Walk.support_cons, List.tail_cons] at hq₂
      exact hnd'.1 hq₂
  have hup := hT.uniquePath_eq_of_isPath hp12
  rw [mem_treePathVerts_iff hT, ← hup, Walk.support_append]
  exact List.mem_append_left _ p1.end_mem_support

/-- A finite subset `A` of vertices of `T` is *median-closed* (Steiner-closed) if it contains
every triple median of vertices in `A`. -/
def IsMedianClosed [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree) (A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, ∀ m : V,
    m ∈ treePathVerts T hT u v →
    m ∈ treePathVerts T hT u w →
    m ∈ treePathVerts T hT v w → m ∈ A

/-- Characterization of `IsMedianClosed`. -/
theorem isMedianClosed_iff [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree} {A : Finset V} :
    IsMedianClosed T hT A ↔
      ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, ∀ m : V,
        m ∈ treePathVerts T hT u v →
        m ∈ treePathVerts T hT u w →
        m ∈ treePathVerts T hT v w → m ∈ A := by
  rfl

/-- If `A` contains every vertex of degree `≥ 3` in `subtreeSpan T A`, then `A` is median-closed. -/
theorem isMedianClosed_of_branchVerts [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {A : Finset V}
    (hbr : ∀ v ∈ subtreeSpan T A, 3 ≤ (neighborsIn T (subtreeSpan T A) {v}).card → v ∈ A) :
    IsMedianClosed T hT A := by
  intro u hu v hv w hw m hm_uv hm_uw hm_vw
  by_cases hmu : m = u
  · exact hmu ▸ hu
  by_cases hmv : m = v
  · exact hmv ▸ hv
  by_cases hmw : m = w
  · exact hmw ▸ hw
  have hA_ne : A.Nonempty := ⟨u, hu⟩
  have hSA_tree := isSubtreeSet_subtreeSpan hT hA_ne
  have hmSA : m ∈ subtreeSpan T A :=
    treePathVerts_subset_of_isSubtreeSet hT hSA_tree
      (subset_subtreeSpan T A hu) (subset_subtreeSpan T A hv) hm_uv
  -- First steps from `m` toward `u`, `v`, `w` give 3 distinct neighbors of `m` in `S_A`.
  have hstep : ∀ x ∈ A, m ≠ x →
      ∃ n ∈ neighborsIn T (subtreeSpan T A) {m}, n ∈ treePathVerts T hT m x := by
    intro x hx hmx
    cases hp : hT.uniquePath m x with
    | nil => exact absurd rfl hmx
    | @cons _ n _ hadj rest =>
      have hnP : n ∈ treePathVerts T hT m x := by
        rw [mem_treePathVerts_iff hT, hp, Walk.support_cons]
        exact List.mem_cons_of_mem _ rest.start_mem_support
      have hnSA : n ∈ subtreeSpan T A :=
        treePathVerts_subset_of_isSubtreeSet hT hSA_tree hmSA (subset_subtreeSpan T A hx) hnP
      exact ⟨n, mem_neighborsIn_iff.mpr ⟨hnSA, by simp [hadj.ne.symm],
        ⟨m, Finset.mem_singleton_self m, hadj⟩⟩, hnP⟩
  obtain ⟨nu, hnuN, hnuP⟩ := hstep u hu hmu
  obtain ⟨nv, hnvN, hnvP⟩ := hstep v hv hmv
  obtain ⟨nw, hnwN, hnwP⟩ := hstep w hw hmw
  have hdisj_pair : ∀ {x y : V}, m ∈ treePathVerts T hT x y →
      ∀ {nx ny : V}, nx ∈ treePathVerts T hT m x → ny ∈ treePathVerts T hT m y →
      nx ≠ m → nx ≠ ny := by
    intro x y hm_xy nx ny hnx hny hnxm heq
    subst heq
    -- Since `m ∈ P(x, y)`, `P(x, m)` and `P(m, y)` meet only at `m`!
    have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
      ((mem_treePathVerts_iff hT).mp hm_xy)
    have hnx_xm : nx ∈ treePathVerts T hT x m := by rwa [treePathVerts_symm hT]
    have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
      ((mem_treePathVerts_iff hT).mp hnx_xm)
    have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support
      ((mem_treePathVerts_iff hT).mp hny)
    have hnx_xy : nx ∈ treePathVerts T hT x y := by
      rw [treePathVerts_eq_union_of_mem hT hm_xy]; exact Finset.mem_union_left _ hnx_xm
    have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
      ((mem_treePathVerts_iff hT).mp hnx_xy)
    have hsym := SimpleGraph.dist_comm (G := T) (u := m) (v := nx)
    have hzero : T.dist m nx = 0 := by omega
    exact hnxm ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
      (not_not.mpr (hT.connected.preconnected m nx))).symm
  have hnu_ne_m : nu ≠ m := by simpa using (mem_neighborsIn_iff.mp hnuN).2.1
  have hnv_ne_m : nv ≠ m := by simpa using (mem_neighborsIn_iff.mp hnvN).2.1
  have hnuv : nu ≠ nv := hdisj_pair hm_uv hnuP hnvP hnu_ne_m
  have hnuw : nu ≠ nw := hdisj_pair hm_uw hnuP hnwP hnu_ne_m
  have hnvw : nv ≠ nw := hdisj_pair hm_vw hnvP hnwP hnv_ne_m
  have hsub3 : ({nu, nv, nw} : Finset V) ⊆ neighborsIn T (subtreeSpan T A) {m} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({nu, nv, nw} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hnuv, hnuw]),
      Finset.card_insert_of_notMem (by simp [hnvw]), Finset.card_singleton]
  exact hbr m hmSA (hcard3 ▸ Finset.card_le_card hsub3)

/-- The auxiliary contracted graph `𝒯_A = (A, {uv | openPath u v ∩ A = ∅})` on vertex type `A`. -/
def auxTreeGraph [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree) (A : Finset V) :
    SimpleGraph A where
  Adj u v := u ≠ v ∧ Disjoint (openPath T hT u.1 v.1) A
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [openPath_symm hT]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `auxTreeGraph`. -/
theorem auxTreeGraph_adj_iff [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {A : Finset V} {u v : A} :
    (auxTreeGraph T hT A).Adj u v ↔ u ≠ v ∧ Disjoint (openPath T hT u.1 v.1) A := by
  rfl

/-- Two adjacent edges `u ~ v ~ w` (`u ≠ w`) in `auxTreeGraph T hT A` (for median-closed `A`)
satisfy `v ∈ openPath T hT u w`. -/
private theorem auxTreeGraph_mid_mem_openPath [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {A : Finset V} (hM : IsMedianClosed T hT A) {u v w : A}
    (huv : (auxTreeGraph T hT A).Adj u v) (hvw : (auxTreeGraph T hT A).Adj v w)
    (huw : u ≠ w) : v.1 ∈ openPath T hT u.1 w.1 := by
  obtain ⟨m, hm_uv, hm_uw, hm_vw⟩ := exists_tree_median hT u.1 v.1 w.1
  have hmA : m ∈ A := hM u.1 u.2 v.1 v.2 w.1 w.2 m hm_uv hm_uw hm_vw
  have hm_eq_uv : m = u.1 ∨ m = v.1 := by
    by_contra h
    push Not at h
    have hmO : m ∈ openPath T hT u.1 v.1 :=
      (mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hm_uv, h.1, h.2⟩
    exact Finset.disjoint_left.mp huv.2 hmO hmA
  have hm_eq_vw : m = v.1 ∨ m = w.1 := by
    by_contra h
    push Not at h
    have hmO : m ∈ openPath T hT v.1 w.1 :=
      (mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hm_vw, h.1, h.2⟩
    exact Finset.disjoint_left.mp hvw.2 hmO hmA
  have hmv : m = v.1 := by
    rcases hm_eq_uv with h1 | h1
    · rcases hm_eq_vw with h2 | h2
      · exact h2
      · exact absurd (Subtype.ext (h1.symm.trans h2)) huw
    · exact h1
  subst hmv
  exact (mem_openPath_iff hT).mpr
    ⟨(mem_treePathVerts_iff hT).mp hm_uw, fun h ↦ huv.1 (Subtype.ext h.symm),
      fun h ↦ hvw.1 (Subtype.ext h)⟩

/-- Helper: every nonempty path `p` in `auxTreeGraph T hT A` (for median-closed `A`) maps
monotonically along `treePathVerts T hT u v`: every internal vertex of `p` lies in
`openPath T hT u v`, and `u ≠ v` whenever `p.length ≥ 1`. -/
private theorem auxTreeGraph_path_spec [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {A : Finset V} (hM : IsMedianClosed T hT A) :
    ∀ {u v : A} (p : (auxTreeGraph T hT A).Walk u v), p.IsPath →
      (∀ x ∈ p.support, x.1 ∈ treePathVerts T hT u.1 v.1) ∧
      (∀ w : A, (auxTreeGraph T hT A).Adj v w →
        (∀ x ∈ p.support, x ≠ w) → v.1 ∈ treePathVerts T hT u.1 w.1) := by
  intro u v p
  induction p with
  | @nil u =>
    intro _
    refine ⟨fun x hx ↦ ?_, fun w _ _ ↦ left_mem_treePathVerts hT u.1 w.1⟩
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact left_mem_treePathVerts hT _ _
  | @cons a b c hab rest ih =>
    intro hpath
    have hpath_rest : rest.IsPath := hpath.of_cons
    have hanot : a ∉ rest.support := by
      have hnd := hpath.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    obtain ⟨ih_mem, ih_ext⟩ := ih hpath_rest
    -- First show `b.1 ∈ treePathVerts T hT a.1 c.1` (by cases on `rest`).
    have hb_in_ac : b.1 ∈ treePathVerts T hT a.1 c.1 := by
      cases rest with
      | nil => exact right_mem_treePathVerts hT a.1 b.1
      | @cons _ d _ hbd rest' =>
        have hda : d ≠ a := fun h ↦ hanot (by
          rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (h ▸ rest'.start_mem_support))
        have hb_ad : b.1 ∈ openPath T hT a.1 d.1 :=
          auxTreeGraph_mid_mem_openPath hM hab hbd hda.symm
        have hd_bc : d.1 ∈ treePathVerts T hT b.1 c.1 :=
          ih_mem d (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ rest'.start_mem_support)
        -- `b ∈ P(a, d)` and `d ∈ P(b, c)` with `d ≠ b` ⇒ `b ∈ P(a, c)`!
        have hb_ad' : b.1 ∈ treePathVerts T hT a.1 d.1 :=
          (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hb_ad).1
        obtain ⟨m, hm_ab, hm_ac, hm_bc⟩ := exists_tree_median hT a.1 b.1 c.1
        have hmA : m ∈ A := hM a.1 a.2 b.1 b.2 c.1 c.2 m hm_ab hm_ac hm_bc
        have hm_eq : m = a.1 ∨ m = b.1 := by
          by_contra h
          push Not at h
          have hmO : m ∈ openPath T hT a.1 b.1 :=
            (mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hm_ab, h.1, h.2⟩
          exact Finset.disjoint_left.mp hab.2 hmO hmA
        rcases hm_eq with hma | hmb
        · exfalso
          -- `a ∈ P(b, c)` contradicts `b ∈ openPath(a, d)` and `d ∈ P(b, c)`!
          have ha_bc : a.1 ∈ treePathVerts T hT b.1 c.1 := hma ▸ hm_bc
          have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
            ((mem_treePathVerts_iff hT).mp hb_ad')
          have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
            ((mem_treePathVerts_iff hT).mp hd_bc)
          have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support
            ((mem_treePathVerts_iff hT).mp ha_bc)
          have ha_bd_or : a.1 ∈ treePathVerts T hT b.1 d.1 ∨
              d.1 ∈ treePathVerts T hT b.1 a.1 := by
            have := treePathVerts_eq_union_of_mem hT hd_bc
            rw [this] at ha_bc
            rcases Finset.mem_union.mp ha_bc with h | h
            · exact Or.inl h
            · right
              have hsub := treePathVerts_subset_union hT b.1 a.1 c.1 hd_bc
              rcases Finset.mem_union.mp hsub with h' | h'
              · exact h'
              · -- `d ∈ P(a, c)` and `a ∈ P(d, c)` ⇒ `d = a`, contradicting `hda`!
                have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                  ((mem_treePathVerts_iff hT).mp h)
                have h5 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                  ((mem_treePathVerts_iff hT).mp h')
                have hzero : T.dist a.1 d.1 = 0 := by omega
                exact absurd (Subtype.ext
                  ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                    (not_not.mpr (hT.connected.preconnected a.1 d.1))).symm) hda
          rcases ha_bd_or with ha_bd | hd_ba
          · have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp ha_bd)
            have hsym := SimpleGraph.dist_comm (G := T) (u := a.1) (v := b.1)
            have hzero : T.dist a.1 b.1 = 0 := by omega
            exact hab.1 (Subtype.ext
              ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected a.1 b.1))))
          · have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp hd_ba)
            have hsym1 := SimpleGraph.dist_comm (G := T) (u := a.1) (v := b.1)
            have hsym2 := SimpleGraph.dist_comm (G := T) (u := a.1) (v := d.1)
            have hzero : T.dist b.1 d.1 = 0 := by omega
            exact hbd.1 (Subtype.ext
              ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected b.1 d.1))))
        · exact hmb ▸ hm_ac
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact left_mem_treePathVerts hT x.1 c.1
      · rw [treePathVerts_eq_union_of_mem hT hb_in_ac]
        exact Finset.mem_union_right _ (ih_mem x hx')
    · intro w hcw hnot
      have hc_bw : c.1 ∈ treePathVerts T hT b.1 w.1 :=
        ih_ext w hcw fun x hx ↦
          hnot x (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hx)
      have haw : a ≠ w := hnot a (by rw [Walk.support_cons]; exact List.mem_cons_self)
      -- Now `b ∈ P(a, c)` and `c ∈ P(b, w)` (and if `b = c`, `rest = nil` so `c = b`!).
      cases rest with
      | nil =>
        have hb_aw : b.1 ∈ openPath T hT a.1 w.1 :=
          auxTreeGraph_mid_mem_openPath hM hab hcw haw
        exact (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hb_aw).1
      | @cons _ d _ hbd rest' =>
        -- Here `b ≠ c` (since `b ∉ rest'.support`? Actually `rest = cons hbd rest'` is a path!).
        have hbc_ne : b ≠ c := by
          intro heq
          have hnd := hpath_rest.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (heq ▸ rest'.end_mem_support)
        -- `b ∈ P(a, c)` and `c ∈ P(b, w)` with `b ≠ c` ⇒ `c ∈ P(a, w)`!
        have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          ((mem_treePathVerts_iff hT).mp hb_in_ac)
        have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          ((mem_treePathVerts_iff hT).mp hc_bw)
        -- Show `P(a, c)` and `P(c, w)` meet only at `c`!
        obtain ⟨m, hm_ac, hm_aw, hm_cw⟩ := exists_tree_median hT a.1 c.1 w.1
        have hmc : m = c.1 := by
          by_contra hne
          -- If `m ∈ P(a, c)` and `m ∈ P(c, w)`, check where `m` sits relative to `b ∈ P(a, c)`.
          have hm_bw : m ∈ treePathVerts T hT b.1 w.1 := by
            rw [treePathVerts_eq_union_of_mem hT hc_bw]; exact Finset.mem_union_right _ hm_cw
          rw [treePathVerts_eq_union_of_mem hT hb_in_ac] at hm_ac
          rcases Finset.mem_union.mp hm_ac with hm_ab | hm_bc
          · -- `m ∈ P(a, b)` and `m ∈ P(c, w)` ⇒ `b ∈ P(m, c)` and `c ∈ P(b, w)` ⇒ `b = c`!
            have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp hm_ab)
            have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp hm_cw)
            have hm_ac' : m ∈ treePathVerts T hT a.1 c.1 := by
              rw [treePathVerts_eq_union_of_mem hT hb_in_ac]; exact Finset.mem_union_left _ hm_ab
            have h5 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp hm_ac')
            have h6 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp hm_bw)
            have hsym := SimpleGraph.dist_comm (G := T) (u := m) (v := c.1)
            have hsym2 := SimpleGraph.dist_comm (G := T) (u := b.1) (v := m)
            have hzero : T.dist b.1 c.1 = 0 := by omega
            exact hbc_ne (Subtype.ext
              ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected b.1 c.1))))
          · -- `m ∈ P(b, c)` and `m ∈ P(c, w)` while `c ∈ P(b, w)` ⇒ `m = c`!
            have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp hm_bc)
            have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp hm_cw)
            have h5 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp hm_bw)
            have hsym := SimpleGraph.dist_comm (G := T) (u := m) (v := c.1)
            have hzero : T.dist m c.1 = 0 := by omega
            exact hne ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
              (not_not.mpr (hT.connected.preconnected m c.1)))
        exact hmc ▸ hm_aw

/-- For any nonempty median-closed vertex set `A`, `auxTreeGraph T hT A` is a tree! -/
theorem isTree_auxTreeGraph [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {A : Finset V} (hAne : A.Nonempty) (hM : IsMedianClosed T hT A) :
    (auxTreeGraph T hT A).IsTree := by
  have : Nonempty A := ⟨⟨hAne.choose, hAne.choose_spec⟩⟩
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · -- Connectedness by strong induction on `(openPath T hT u.1 v.1 ∩ A).card`.
    suffices ∀ n : ℕ, ∀ u v : A, (openPath T hT u.1 v.1 ∩ A).card = n →
        (auxTreeGraph T hT A).Reachable u v from this _ u v rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u v hn
      by_cases huv : u = v
      · subst huv; exact Reachable.refl _
      by_cases h0 : n = 0
      · have hdisj : Disjoint (openPath T hT u.1 v.1) A := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
          omega
        exact Adj.reachable ⟨huv, hdisj⟩
      · have hne : (openPath T hT u.1 v.1 ∩ A).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨w, hwI⟩ := hne
        have hwO := (Finset.mem_inter.mp hwI).1
        have hwA := (Finset.mem_inter.mp hwI).2
        have hwP : w ∈ treePathVerts T hT u.1 v.1 :=
          (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hwO).1
        have hwu : w ≠ u.1 := ((mem_openPath_iff hT).mp hwO).2.1
        have hwv : w ≠ v.1 := ((mem_openPath_iff hT).mp hwO).2.2
        have hlt1 : (openPath T hT u.1 w ∩ A).card < n := by
          rw [← hn]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨w, hwI, fun h ↦ ((mem_openPath_iff hT).mp (Finset.mem_inter.mp h).1).2.2 rfl⟩
          · intro x hx
            have hxO := (Finset.mem_inter.mp hx).1
            have hxA := (Finset.mem_inter.mp hx).2
            have hxP : x ∈ treePathVerts T hT u.1 w :=
              (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hxO).1
            have hxu : x ≠ u.1 := ((mem_openPath_iff hT).mp hxO).2.1
            have hxw : x ≠ w := ((mem_openPath_iff hT).mp hxO).2.2
            have hx_uv : x ∈ treePathVerts T hT u.1 v.1 := by
              rw [treePathVerts_eq_union_of_mem hT hwP]; exact Finset.mem_union_left _ hxP
            have hxv : x ≠ v.1 := by
              rintro rfl
              have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                ((mem_treePathVerts_iff hT).mp hwP)
              have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                ((mem_treePathVerts_iff hT).mp hxP)
              have hsym := SimpleGraph.dist_comm (G := T) (u := v.1) (v := w)
              have hzero : T.dist w v.1 = 0 := by omega
              exact hwv ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected w v.1)))
            exact Finset.mem_inter.mpr
              ⟨(mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hx_uv, hxu, hxv⟩, hxA⟩
        have hlt2 : (openPath T hT w v.1 ∩ A).card < n := by
          rw [← hn]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨w, hwI, fun h ↦ ((mem_openPath_iff hT).mp (Finset.mem_inter.mp h).1).2.1 rfl⟩
          · intro x hx
            have hxO := (Finset.mem_inter.mp hx).1
            have hxA := (Finset.mem_inter.mp hx).2
            have hxP : x ∈ treePathVerts T hT w v.1 :=
              (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hxO).1
            have hxw : x ≠ w := ((mem_openPath_iff hT).mp hxO).2.1
            have hxv : x ≠ v.1 := ((mem_openPath_iff hT).mp hxO).2.2
            have hx_uv : x ∈ treePathVerts T hT u.1 v.1 := by
              rw [treePathVerts_eq_union_of_mem hT hwP]; exact Finset.mem_union_right _ hxP
            have hxu : x ≠ u.1 := by
              rintro rfl
              have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                ((mem_treePathVerts_iff hT).mp hwP)
              have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                ((mem_treePathVerts_iff hT).mp hxP)
              have hsym := SimpleGraph.dist_comm (G := T) (u := w) (v := u.1)
              have hzero : T.dist u.1 w = 0 := by omega
              exact hwu ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected u.1 w))).symm
            exact Finset.mem_inter.mpr
              ⟨(mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hx_uv, hxu, hxv⟩, hxA⟩
        exact (ih _ hlt1 u ⟨w, hwA⟩ rfl).trans (ih _ hlt2 ⟨w, hwA⟩ v rfl)
  · -- Acyclicity: any cycle `u ~ b ~ ... ~ u` has `b ∈ openPath(u, u) = ∅`, contradiction!
    intro u c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ b _ hub rest =>
      have hpath : rest.IsPath := by
        have hnd := hc.support_nodup
        rw [Walk.support_cons, List.tail_cons] at hnd
        exact Walk.IsPath.mk' hnd
      cases rest with
      | nil => exact hub.ne rfl
      | @cons _ d _ hbd rest' =>
        have hdu : d ≠ u := by
          intro h
          subst h
          have hnd := hc.edges_nodup
          rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1 (List.mem_cons.mpr (Or.inl (Sym2.eq_swap)))
        have hbnot : b ∉ rest'.support := by
          have hnd := hpath.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hpath' : rest'.IsPath := hpath.of_cons
        -- Apply `auxTreeGraph_path_spec` to `rest'.reverse` (from `u` to `d`)?
        -- In `rest'.reverse`, every vertex `x ∈ rest'.reverse.support` lies in `P(u, d)`,
        -- and `hbd.symm : Adj d b`, and `b ∉ rest'.reverse.support`!
        -- So `d ∈ P_T(u, b)`!
        have hd_ub : d.1 ∈ treePathVerts T hT u.1 b.1 := by
          have hrev := auxTreeGraph_path_spec hM rest'.reverse hpath'.reverse
          refine hrev.2 b hbd.symm fun x hx hxb ↦ hbnot ?_
          rw [Walk.support_reverse, List.mem_reverse] at hx
          exact hxb ▸ hx
        have hd_open : d.1 ∈ openPath T hT u.1 b.1 :=
          (mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hd_ub,
            fun h ↦ hdu (Subtype.ext h), fun h ↦ hbd.1 (Subtype.ext h.symm)⟩
        exact Finset.disjoint_left.mp hub.2 hd_open d.2

/-- Deleting `q ∈ A` from `auxTreeGraph T hT A` splits `A \ {q}` into the exact same equivalence
classes as deleting `q` from `T[S]`. -/
theorem auxTreeGraph_reachable_erase_iff [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S A : Finset V} (hS : IsSubtreeSet T S) (hAS : A ⊆ S)
    {q : A} {x y : A} (hx : x ≠ q) (hy : y ≠ q) :
    ((auxTreeGraph T hT A).induce ((Finset.univ.erase q : Finset A) : Set A)).Reachable
      ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩
      ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩⟩ ↔
    y.1 ∈ compOf T (S.erase q.1) x.1 := by
  have hxE : x.1 ∈ S.erase q.1 := Finset.mem_erase.mpr ⟨fun h ↦ hx (Subtype.ext h), hAS x.2⟩
  have hyE : y.1 ∈ S.erase q.1 := Finset.mem_erase.mpr ⟨fun h ↦ hy (Subtype.ext h), hAS y.2⟩
  rw [mem_compOf_erase_iff_not_mem_path hT hS hxE hyE]
  constructor
  · rintro ⟨w⟩
    let emb : (auxTreeGraph T hT A).induce ((Finset.univ.erase q : Finset A) : Set A) ↪g
        auxTreeGraph T hT A := SimpleGraph.Embedding.induce _
    let w' := w.map emb.toHom
    let p := w'.toPath
    have hqnot : q ∉ p.1.support := by
      intro hq
      have hq' := Walk.support_toPath_subset_support w' hq
      rw [Walk.support_map, List.mem_map] at hq'
      obtain ⟨z, _, hzq⟩ := hq'
      exact (Finset.mem_erase.mp z.2).1 hzq
    -- For every edge `a ~ b` of `p`, `q ∉ treePathVerts T hT a.1 b.1`.
    have hwalk_no_q : ∀ {a b : A} (ww : (auxTreeGraph T hT A).Walk a b),
        (∀ z ∈ ww.support, z ≠ q) → q.1 ∉ treePathVerts T hT a.1 b.1 := by
      intro a b ww
      induction ww with
      | @nil a =>
        intro h hq
        rw [treePathVerts_self hT, Finset.mem_singleton] at hq
        exact h a (by simp) (Subtype.ext hq.symm)
      | @cons u v z huv rest ih =>
        intro h hq
        have huq : u ≠ q := h u (by simp)
        have hvq : v ≠ q := h v (by
          rw [Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support)
        rcases Finset.mem_union.mp (treePathVerts_subset_union hT u.1 v.1 z.1 hq) with h1 | h2
        · have hqO : q.1 ∈ openPath T hT u.1 v.1 :=
            (mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp h1,
              fun heq ↦ huq (Subtype.ext heq.symm), fun heq ↦ hvq (Subtype.ext heq.symm)⟩
          exact Finset.disjoint_left.mp huv.2 hqO q.2
        · exact ih (fun z' hz' ↦ h z' (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz'))
            h2
    exact hwalk_no_q p.1 (fun z hz hzq ↦ hqnot (hzq ▸ hz))
  · intro hqnot
    -- Induct on `(openPath T hT x.1 y.1 ∩ A).card`: every intermediate `w ∈ openPath x y ∩ A`
    -- has `w ≠ q` (since `q ∉ treePathVerts x y`)!
    suffices ∀ n : ℕ, ∀ a b : A, (ha : a ≠ q) → (hb : b ≠ q) →
        q.1 ∉ treePathVerts T hT a.1 b.1 →
        (openPath T hT a.1 b.1 ∩ A).card = n →
        ((auxTreeGraph T hT A).induce ((Finset.univ.erase q : Finset A) : Set A)).Reachable
          ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩
          ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩ from
      this _ x y hx hy hqnot rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b ha hb hqab hn
      by_cases hab : a = b
      · subst hab; exact Reachable.refl _
      by_cases h0 : n = 0
      · have hdisj : Disjoint (openPath T hT a.1 b.1) A := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]; omega
        exact Adj.reachable ⟨hab, hdisj⟩
      · obtain ⟨w, hwI⟩ := Finset.card_pos.mp (by omega : 0 < (openPath T hT a.1 b.1 ∩ A).card)
        have hwO := (Finset.mem_inter.mp hwI).1
        have hwA := (Finset.mem_inter.mp hwI).2
        have hwP : w ∈ treePathVerts T hT a.1 b.1 :=
          (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hwO).1
        have hwa : w ≠ a.1 := ((mem_openPath_iff hT).mp hwO).2.1
        have hwb : w ≠ b.1 := ((mem_openPath_iff hT).mp hwO).2.2
        have hwq : (⟨w, hwA⟩ : A) ≠ q := fun h ↦ hqab (by rw [← congrArg Subtype.val h]; exact hwP)
        have hq_aw : q.1 ∉ treePathVerts T hT a.1 w := fun h ↦
          hqab (by rw [treePathVerts_eq_union_of_mem hT hwP]; exact Finset.mem_union_left _ h)
        have hq_wb : q.1 ∉ treePathVerts T hT w b.1 := fun h ↦
          hqab (by rw [treePathVerts_eq_union_of_mem hT hwP]; exact Finset.mem_union_right _ h)
        have hlt1 : (openPath T hT a.1 w ∩ A).card < n := by
          rw [← hn]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨w, hwI, fun h ↦ ((mem_openPath_iff hT).mp (Finset.mem_inter.mp h).1).2.2 rfl⟩
          · intro z hz
            have hzO := (Finset.mem_inter.mp hz).1
            have hzP : z ∈ treePathVerts T hT a.1 w :=
              (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hzO).1
            have hza := ((mem_openPath_iff hT).mp hzO).2.1
            have hzw := ((mem_openPath_iff hT).mp hzO).2.2
            have hz_ab : z ∈ treePathVerts T hT a.1 b.1 := by
              rw [treePathVerts_eq_union_of_mem hT hwP]; exact Finset.mem_union_left _ hzP
            have hzb : z ≠ b.1 := by
              rintro rfl
              have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                ((mem_treePathVerts_iff hT).mp hwP)
              have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                ((mem_treePathVerts_iff hT).mp hzP)
              have hsym := SimpleGraph.dist_comm (G := T) (u := b.1) (v := w)
              have hzero : T.dist w b.1 = 0 := by omega
              exact hwb ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected w b.1)))
            exact Finset.mem_inter.mpr
              ⟨(mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hz_ab, hza, hzb⟩,
                (Finset.mem_inter.mp hz).2⟩
        have hlt2 : (openPath T hT w b.1 ∩ A).card < n := by
          rw [← hn]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨w, hwI, fun h ↦ ((mem_openPath_iff hT).mp (Finset.mem_inter.mp h).1).2.1 rfl⟩
          · intro z hz
            have hzO := (Finset.mem_inter.mp hz).1
            have hzP : z ∈ treePathVerts T hT w b.1 :=
              (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hzO).1
            have hzw := ((mem_openPath_iff hT).mp hzO).2.1
            have hzb := ((mem_openPath_iff hT).mp hzO).2.2
            have hz_ab : z ∈ treePathVerts T hT a.1 b.1 := by
              rw [treePathVerts_eq_union_of_mem hT hwP]; exact Finset.mem_union_right _ hzP
            have hza : z ≠ a.1 := by
              rintro rfl
              have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                ((mem_treePathVerts_iff hT).mp hwP)
              have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                ((mem_treePathVerts_iff hT).mp hzP)
              have hsym := SimpleGraph.dist_comm (G := T) (u := w) (v := a.1)
              have hzero : T.dist a.1 w = 0 := by omega
              exact hwa ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected a.1 w))).symm
            exact Finset.mem_inter.mpr
              ⟨(mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hz_ab, hza, hzb⟩,
                (Finset.mem_inter.mp hz).2⟩
        exact (ih _ hlt1 a ⟨w, hwA⟩ ha hwq hq_aw rfl).trans
          (ih _ hlt2 ⟨w, hwA⟩ b hwq hb hq_wb rfl)

/-- Any decision tree `D_A` for `auxTreeGraph T hT A` lifts via `SearchTree.map Subtype.val` to
a valid partial decision tree for `(T, S)`! -/
theorem isPartialDecisionTree_of_auxTree [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S A : Finset V} (hS : IsSubtreeSet T S) (hAne : A.Nonempty) (hAS : A ⊆ S)
    (hM : IsMedianClosed T hT A) {D_A : SearchTree A}
    (hDA : IsDecisionTree (auxTreeGraph T hT A) Finset.univ D_A) :
    IsPartialDecisionTree T S (D_A.map Subtype.val) := by
  have hGtree : (auxTreeGraph T hT A).IsTree := isTree_auxTreeGraph hT hAne hM
  suffices ∀ (D : SearchTree A) (U : Finset A) (M : Finset V),
      IsSubtreeSet (auxTreeGraph T hT A) U → IsSubtreeSet T M → M ⊆ S →
      IsDecisionTree (auxTreeGraph T hT A) U D →
      (∀ x ∈ U, x.1 ∈ M) →
      (∀ x y : A, x ∈ U → y ∈ U → ∀ q : A, q ∈ U → x ≠ q → y ≠ q →
        (y ∈ compOf (auxTreeGraph T hT A) (U.erase q) x ↔ y.1 ∈ compOf T (M.erase q.1) x.1)) →
      IsPartialDecisionTree T M (D.map Subtype.val) by
    refine this D_A Finset.univ S (isSubtreeSet_univ hGtree) hS Finset.Subset.rfl hDA
      (fun x _ ↦ hAS x.2) ?_
    intro x y _ _ q _ hxq hyq
    rw [mem_compOf_iff]
    constructor
    · rintro ⟨_, _, hr⟩
      exact (auxTreeGraph_reachable_erase_iff hT hS hAS hxq hyq).mp hr
    · intro hyM
      exact ⟨Finset.mem_erase.mpr ⟨hxq, Finset.mem_univ _⟩,
        Finset.mem_erase.mpr ⟨hyq, Finset.mem_univ _⟩,
        (auxTreeGraph_reachable_erase_iff hT hS hAS hxq hyq).mpr hyM⟩
  intro D
  induction D using SearchTree.ind with
  | h q cs ih =>
    intro U M hUtree hMtree hMS hDU hUM hcomp_eq
    obtain ⟨hqU, hcs, hnd_v, _⟩ := isDecisionTree_node_iff.mp hDU
    have hqM : q.1 ∈ M := hUM q hqU
    rw [SearchTree.map, SearchTree.mapList_eq_map, isPartialDecisionTree_node_iff]
    refine ⟨hqM, ?_, ?_⟩
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      have hc_comp := (hcs c hc).1
      have hc_dt := (hcs c hc).2
      have hcr_c : c.root ∈ c.verts := SearchTree.root_mem_verts c
      have hcr_U : c.root ∈ U.erase q := subset_of_mem_compSets hc_comp hcr_c
      have hcr_ne : c.root ≠ q := (Finset.mem_erase.mp hcr_U).1
      have hcr_M : c.root.1 ∈ M.erase q.1 :=
        Finset.mem_erase.mpr
          ⟨fun h ↦ hcr_ne (Subtype.ext h), hUM c.root (Finset.mem_of_mem_erase hcr_U)⟩
      set K := compOf T (M.erase q.1) c.root.1
      have hKtree : IsSubtreeSet T K := isSubtreeSet_compOf hcr_M
      have hKsub : K ⊆ S := (compOf_subset c.root.1).trans ((Finset.erase_subset q.1 M).trans hMS)
      have hc_sub_K : ∀ x ∈ c.verts, x.1 ∈ K := by
        intro x hx
        have hxU := subset_of_mem_compSets hc_comp hx
        have hx_in : x ∈ compOf (auxTreeGraph T hT A) (U.erase q) c.root := by
          rwa [compOf_eq_of_mem_compSets hc_comp hcr_c]
        exact (hcomp_eq c.root x (Finset.mem_of_mem_erase hcr_U) (Finset.mem_of_mem_erase hxU) q
          hqU hcr_ne (Finset.mem_erase.mp hxU).1).mp hx_in
      have hc_tree : IsSubtreeSet (auxTreeGraph T hT A) c.verts :=
        isSubtreeSet_of_mem_compSets hc_comp
      rw [SearchTree.map_root]
      refine ⟨hcr_M, ih c hc c.verts K hc_tree hKtree hKsub hc_dt hc_sub_K ?_⟩
      intro x y hx hy r hr hxr hyr
      have hxU := Finset.mem_of_mem_erase (subset_of_mem_compSets hc_comp hx)
      have hyU := Finset.mem_of_mem_erase (subset_of_mem_compSets hc_comp hy)
      have hrU := Finset.mem_of_mem_erase (subset_of_mem_compSets hc_comp hr)
      have hxK : x.1 ∈ K.erase r.1 :=
        Finset.mem_erase.mpr ⟨fun h ↦ hxr (Subtype.ext h), hc_sub_K x hx⟩
      have hyK : y.1 ∈ K.erase r.1 :=
        Finset.mem_erase.mpr ⟨fun h ↦ hyr (Subtype.ext h), hc_sub_K y hy⟩
      have hxM : x.1 ∈ M.erase r.1 :=
        Finset.mem_erase.mpr ⟨fun h ↦ hxr (Subtype.ext h), hUM x hxU⟩
      have hyM : y.1 ∈ M.erase r.1 :=
        Finset.mem_erase.mpr ⟨fun h ↦ hyr (Subtype.ext h), hUM y hyU⟩
      have hxC : x ∈ c.verts.erase r := Finset.mem_erase.mpr ⟨hxr, hx⟩
      have hyC : y ∈ c.verts.erase r := Finset.mem_erase.mpr ⟨hyr, hy⟩
      have hxUe : x ∈ U.erase r := Finset.mem_erase.mpr ⟨hxr, hxU⟩
      have hyUe : y ∈ U.erase r := Finset.mem_erase.mpr ⟨hyr, hyU⟩
      rw [mem_compOf_erase_iff_not_mem_path hT hKtree hxK hyK,
        ← mem_compOf_erase_iff_not_mem_path hT hMtree hxM hyM,
        ← hcomp_eq x y hxU hyU r hrU hxr hyr,
        mem_compOf_erase_iff_not_mem_path hGtree hc_tree hxC hyC,
        mem_compOf_erase_iff_not_mem_path hGtree hUtree hxUe hyUe]
    · rw [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
      have hpw_verts : cs.Pairwise (fun c₁ c₂ ↦ c₁.verts ≠ c₂.verts) := by
        rw [← List.pairwise_map]; exact List.nodup_iff_pairwise_ne.mp hnd_v
      refine hpw_verts.imp_of_mem fun hc₁ hc₂ hne heq ↦ ?_
      dsimp only [Function.comp_def] at heq
      rw [SearchTree.map_root, SearchTree.map_root] at heq
      have h1_comp := (hcs _ hc₁).1
      have h2_comp := (hcs _ hc₂).1
      have hr1_U : _ ∈ U.erase q := subset_of_mem_compSets h1_comp (SearchTree.root_mem_verts _)
      have hr2_U : _ ∈ U.erase q := subset_of_mem_compSets h2_comp (SearchTree.root_mem_verts _)
      have hr2_M : _ ∈ M.erase q.1 := Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hr2_U).1 (Subtype.ext h),
          hUM _ (Finset.mem_of_mem_erase hr2_U)⟩
      have hr2_in_K1 : _ ∈ compOf T (M.erase q.1) _ := heq ▸ mem_compOf_self hr2_M
      have hr2_in_c1 : _ ∈ compOf (auxTreeGraph T hT A) (U.erase q) _ :=
        (hcomp_eq _ _ (Finset.mem_of_mem_erase hr1_U) (Finset.mem_of_mem_erase hr2_U) q hqU
          (Finset.mem_erase.mp hr1_U).1 (Finset.mem_erase.mp hr2_U).1).mpr hr2_in_K1
      rw [compOf_eq_of_mem_compSets h1_comp (SearchTree.root_mem_verts _)] at hr2_in_c1
      exact Finset.disjoint_left.mp (disjoint_of_mem_compSets h1_comp h2_comp hne)
        hr2_in_c1 (SearchTree.root_mem_verts _)

end MedianClosedAndAuxGraph

end Papers.arxiv_2504_17887
