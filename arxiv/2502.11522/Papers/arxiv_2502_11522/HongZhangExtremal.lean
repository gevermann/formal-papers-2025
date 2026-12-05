module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ma, Junqing Cai, "Fan's condition for
   completely independent spanning trees", arXiv:2502.11522v1, https://arxiv.org/abs/2502.11522v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11522.HongZhangCut

/-!
# Symmetric Extremal Bipartitions, Cut-Vertex Concentration, and Leaf Reduction

This module develops the symmetric extremal-partition framework over vertex bipartitions
`(V₁, V₁ᶜ)` with `2 ≤ |V₁| ≤ |V| - 2`, connected induced subgraphs `G[V₁]` and `G[V₁ᶜ]`, and a
cycle in `bipartiteCutGraph G V₁ V₁ᶜ`, minimizing `(|V| + 1) * |treeComps| + |treeVerts|` under
standard Lean axioms. For `4`-vertex-connected graphs of order at least `8` in which distinct
nonadjacent vertices share at least `3` common neighbors, it proves nonemptiness, symmetry, the
cut-vertex cycle-component concentration lemma, and the weight-reduction lemma for moving a
non-cut-vertex leaf of a tree component.

## Main declarations

* `Papers.arxiv_2502_11522.bipVertex`,
  `Papers.arxiv_2502_11522.bipartiteCutGraphComplEquiv`,
  `Papers.arxiv_2502_11522.exists_two_left_two_right_of_cycle`:
  canonical vertex coercions, complement symmetry equivalence, and four-endpoint extraction from
  any cycle in `bipartiteCutGraph G V₁ V₁ᶜ`.
* `Papers.arxiv_2502_11522.InExtremalBipFamily`,
  `Papers.arxiv_2502_11522.exists_inExtremalBipFamily`,
  `Papers.arxiv_2502_11522.bipTreeComps`,
  `Papers.arxiv_2502_11522.bipTreeVerts`,
  `Papers.arxiv_2502_11522.bipExtremalWeight`,
  `Papers.arxiv_2502_11522.IsMinExtremalBipSet`,
  `Papers.arxiv_2502_11522.exists_isMinExtremalBipSet`:
  extremal bipartition family, lexicographic tree-component weight, complement invariance, and
  existence of a weight-minimizing bipartition.
* `Papers.arxiv_2502_11522.hasCISTPartition_two_of_bipTreeComps_eq_empty`:
  any member with zero tree components gives a `2`-CIST-partition.
* `Papers.arxiv_2502_11522.mem_same_nonTreeComponent_of_cut_left`:
  any cut-vertex `z` of `G[V₁]` places all of `V₁ \ {z}` in one non-tree component of
  `bipartiteCutGraph G V₁ V₁ᶜ`.
* `Papers.arxiv_2502_11522.weight_lt_of_leaf_not_cut_left`:
  moving a non-cut-vertex leaf `x ∈ V₁` of a tree component strictly reduces `bipExtremalWeight`.

## Source correspondence

* Theorem 1.5 (`\label{th3}`, Hong–Zhang–Qin $n \ge 8$) of Jie Ma and Junqing Cai,
  *Fan's condition for completely independent spanning trees*, `arXiv:2502.11522v1`
  (`CIST.tex`, lines 122–124): symmetric extremal bipartition framework and leaf-reduction step.

## Formalization Notes

None.
-/

public section

open Finset Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Cycle component helpers and bipartite vertex coercions -/

/-- Canonical coercion from `V` into `↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)`. -/
@[expose]
def bipVertex {V : Type*} (V₁ : Finset V) (v : V) : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) :=
  ⟨v, (Set.union_compl_self (V₁ : Set V)).symm ▸ Set.mem_univ v⟩

@[simp]
theorem bipVertex_coe {V : Type*} (V₁ : Finset V) (v : V) : (bipVertex V₁ v).1 = v :=
  rfl

theorem bipVertex_injective {V : Type*} (V₁ : Finset V) : Function.Injective (bipVertex V₁) :=
  fun _ _ h => congrArg Subtype.val h

theorem bipVertex_surjective {V : Type*} (V₁ : Finset V) : Function.Surjective (bipVertex V₁) :=
  fun z => ⟨z.1, Subtype.ext rfl⟩

/-- Any walk starting in a connected component `C` has all support vertices in `C.supp`. -/
theorem walk_support_mem_supp {W : Type*} {H : SimpleGraph W} {u v : W}
    {C : H.ConnectedComponent} (hu : u ∈ C.supp) (p : H.Walk u v) :
    ∀ w ∈ p.support, w ∈ C.supp := by
  induction p with
  | nil =>
    intro w hw
    rw [Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hu
  | cons hadj _ ih =>
    intro w hw
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hu
    · exact ih (C.mem_supp_of_adj_mem_supp hu hadj) w hw

/-- A connected component containing a cycle is not a tree. -/
theorem not_isTree_connectedComponent_of_isCycle {W : Type*} {H : SimpleGraph W} {u : W}
    {c : H.Walk u u} (hc : c.IsCycle) :
    ¬ (H.connectedComponentMk u).toSimpleGraph.IsTree := by
  let K := H.connectedComponentMk u
  rw [not_isTree_toSimpleGraph_iff_exists_isCycle]
  have hu : u ∈ K.supp := rfl
  have hsupp : ∀ w ∈ c.support, w ∈ K.supp := walk_support_mem_supp hu c
  let c_ind : (H.induce K.supp).Walk
      ⟨u, hsupp u c.start_mem_support⟩ ⟨u, hsupp u c.end_mem_support⟩ :=
    c.induce K.supp hsupp
  have hinj : Function.Injective (Embedding.induce (G := H) K.supp).toHom :=
    Subtype.val_injective
  have hc_ind : c_ind.IsCycle := by
    rw [← Walk.isCycle_map_iff_of_injective hinj, Walk.map_induce]
    exact hc
  exact ⟨⟨u, hu⟩, c_ind, hc_ind⟩

/-- Canonical graph isomorphism between `bipartiteCutGraph G V₁ V₁ᶜ` and
`bipartiteCutGraph G (Finset.univ \ V₁) (Finset.univ \ V₁)ᶜ`. -/
noncomputable def bipartiteCutGraphComplEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (V₁ : Finset V) :
    bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ ≃g
      bipartiteCutGraph G ((Finset.univ \ V₁ : Finset V) : Set V)
        ((Finset.univ \ V₁ : Finset V) : Set V)ᶜ where
  toEquiv :=
    { toFun := fun x => bipVertex (Finset.univ \ V₁) x.1
      invFun := fun x => bipVertex V₁ x.1
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := by
    intro x y
    have hs1 : ((Finset.univ \ V₁ : Finset V) : Set V) = (V₁ : Set V)ᶜ := by
      ext z
      simp
    simp only [bipartiteCutGraph_adj, Equiv.coe_fn_mk, bipVertex_coe, hs1, compl_compl]
    rw [or_comm]

@[simp]
theorem bipartiteCutGraphComplEquiv_coe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (V₁ : Finset V)
    (x : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)) :
    (bipartiteCutGraphComplEquiv G V₁ x).1 = x.1 := by
  dsimp [bipartiteCutGraphComplEquiv]

@[simp]
theorem bipartiteCutGraphComplEquiv_symm_coe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (V₁ : Finset V)
    (x : ↥(((Finset.univ \ V₁ : Finset V) : Set V) ∪ ((Finset.univ \ V₁ : Finset V) : Set V)ᶜ)) :
    ((bipartiteCutGraphComplEquiv G V₁).symm x).1 = x.1 := by
  dsimp [bipartiteCutGraphComplEquiv]

/-- A cycle in `bipartiteCutGraph G V₁ V₁ᶜ` visits at least two distinct vertices of `V₁` and at
least two distinct vertices of `V₁ᶜ`. -/
theorem exists_two_left_two_right_of_cycle {V : Type*} {G : SimpleGraph V}
    {V₁ : Finset V} {u : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)}
    {c : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Walk u u} (hc : c.IsCycle) :
    (∃ a₁ a₂ : V, a₁ ≠ a₂ ∧ a₁ ∈ V₁ ∧ a₂ ∈ V₁ ∧
        bipVertex V₁ a₁ ∈ c.support ∧ bipVertex V₁ a₂ ∈ c.support) ∧
      (∃ b₁ b₂ : V, b₁ ≠ b₂ ∧ b₁ ∉ V₁ ∧ b₂ ∉ V₁ ∧
        bipVertex V₁ b₁ ∈ c.support ∧ bipVertex V₁ b₂ ∈ c.support) := by
  classical
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  have hwalk : ∀ {s : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)} (q : B.Walk s s),
      q.IsCycle → s.1 ∈ V₁ →
        (∃ a₁ a₂ : V, a₁ ≠ a₂ ∧ a₁ ∈ V₁ ∧ a₂ ∈ V₁ ∧
          bipVertex V₁ a₁ ∈ q.support ∧ bipVertex V₁ a₂ ∈ q.support) ∧
        (∃ b₁ b₂ : V, b₁ ≠ b₂ ∧ b₁ ∉ V₁ ∧ b₂ ∉ V₁ ∧
          bipVertex V₁ b₁ ∈ q.support ∧ bipVertex V₁ b₂ ∈ q.support) := by
    intro s q hq hs₁
    rcases q with _ | ⟨e₁, q₁⟩
    · exact absurd hq (by simp)
    rename_i v₁
    rcases q₁ with _ | ⟨e₂, q₂⟩
    · exact absurd e₁ (B.loopless.irrefl _)
    rename_i v₂
    have hnodup := hq.support_nodup
    have htrail := (Walk.isCycle_def _).mp hq |>.1
    have hed := htrail.edges_nodup
    rcases q₂ with _ | ⟨e₃, q₃⟩
    · simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false] at hed
      exact (hed.1 Sym2.eq_swap).elim
    rename_i v₃
    have hv₁_right : v₁.1 ∉ V₁ := by
      rcases e₁.2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd hs₁ h
    have hv₂_left : v₂.1 ∈ V₁ := by
      rcases e₂.2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hv₁_right
      · exact h
    have hv₃_right : v₃.1 ∉ V₁ := by
      rcases e₃.2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd hv₂_left h
    have hq₃_not_nil : ¬ q₃.Nil := by
      intro hnil
      have hvs : v₃ = s := hnil.eq
      exact hv₃_right (hvs ▸ hs₁)
    simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons,
      not_or] at hnodup
    have hv₁_ne_v₃ : v₁ ≠ v₃ := fun h => hnodup.1.2 (h ▸ Walk.start_mem_support q₃)
    have hv₂_ne_s : v₂ ≠ s := by
      intro h
      rcases q₃ with _ | ⟨_, q₄⟩
      · exact (hq₃_not_nil .nil).elim
      · have hs_q₄ : s ∈ q₄.support := q₄.end_mem_support
        have hne_s := hnodup.2.1
        simp only [Walk.support_cons, List.mem_cons, not_or] at hne_s
        exact hne_s.2 (by simp [h, hs_q₄])
    have hs_eq : bipVertex V₁ s.1 = s := Subtype.ext rfl
    have hv₁_eq : bipVertex V₁ v₁.1 = v₁ := Subtype.ext rfl
    have hv₂_eq : bipVertex V₁ v₂.1 = v₂ := Subtype.ext rfl
    have hv₃_eq : bipVertex V₁ v₃.1 = v₃ := Subtype.ext rfl
    refine ⟨⟨s.1, v₂.1, fun h => hv₂_ne_s (Subtype.ext h.symm), hs₁, hv₂_left, ?_, ?_⟩,
        ⟨v₁.1, v₃.1, fun h => hv₁_ne_v₃ (Subtype.ext h), hv₁_right, hv₃_right, ?_, ?_⟩⟩
    · rw [hs_eq]
      exact Walk.start_mem_support _
    · rw [hv₂_eq]
      simp
    · rw [hv₁_eq]
      simp
    · rw [hv₃_eq]
      simp
  by_cases hu : u.1 ∈ V₁
  · exact hwalk c hc hu
  · cases c with
    | nil => exact absurd hc (by simp)
    | @cons _ w _ hadj q =>
      have hw : w.1 ∈ V₁ := by
        rcases hadj.2 with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h hu
        · exact h
      let c' := (Walk.cons hadj q).rotate w (by simp)
      have hc' : c'.IsCycle := hc.rotate (by simp)
      obtain ⟨⟨a₁, a₂, ha₁₂, ha₁, ha₂, ma₁, ma₂⟩, ⟨b₁, b₂, hb₁₂, hb₁, hb₂, mb₁, mb₂⟩⟩ :=
        hwalk c' hc' hw
      have hmem : ∀ z ∈ c'.support, z ∈ (Walk.cons hadj q).support := fun z hz =>
        (Walk.mem_support_rotate_iff (Walk.cons hadj q) w (by simp)).mp hz
      exact ⟨⟨a₁, a₂, ha₁₂, ha₁, ha₂, hmem _ ma₁, hmem _ ma₂⟩,
        ⟨b₁, b₂, hb₁₂, hb₁, hb₂, hmem _ mb₁, hmem _ mb₂⟩⟩

/-! ### Symmetric extremal family and lexicographic weight -/

/-- The symmetric extremal family of vertex subsets `V₁ : Finset V` such that `2 ≤ |V₁| ≤ |V| - 2`,
both `G[V₁]` and `G[V₁ᶜ]` are connected, and `bipartiteCutGraph G V₁ V₁ᶜ` contains a cycle. -/
def InExtremalBipFamily {V : Type*} [Fintype V] (G : SimpleGraph V)
    (V₁ : Finset V) : Prop :=
  2 ≤ V₁.card ∧
    V₁.card ≤ Fintype.card V - 2 ∧
    (G.induce (V₁ : Set V)).Connected ∧
    (G.induce (V₁ : Set V)ᶜ).Connected ∧
    ∃ (u : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ))
      (c : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Walk u u), c.IsCycle

theorem inExtremalBipFamily_def {V : Type*} [Fintype V] {G : SimpleGraph V}
    {V₁ : Finset V} :
    InExtremalBipFamily G V₁ ↔
      2 ≤ V₁.card ∧
        V₁.card ≤ Fintype.card V - 2 ∧
        (G.induce (V₁ : Set V)).Connected ∧
        (G.induce (V₁ : Set V)ᶜ).Connected ∧
        ∃ (u : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ))
          (c : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Walk u u), c.IsCycle :=
  Iff.rfl

theorem InExtremalBipFamily.two_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ : Finset V} (h : InExtremalBipFamily G V₁) : 2 ≤ V₁.card :=
  h.1

theorem InExtremalBipFamily.card_le_sub_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ : Finset V} (h : InExtremalBipFamily G V₁) :
    V₁.card ≤ Fintype.card V - 2 :=
  h.2.1

theorem InExtremalBipFamily.two_le_card_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {V₁ : Finset V} (h : InExtremalBipFamily G V₁) :
    2 ≤ (Finset.univ \ V₁).card := by
  have h1 := h.1
  have h2 := h.2.1
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ V₁), Finset.card_univ]
  omega

theorem InExtremalBipFamily.connected_left {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ : Finset V} (h : InExtremalBipFamily G V₁) :
    (G.induce (V₁ : Set V)).Connected :=
  h.2.2.1

theorem InExtremalBipFamily.connected_right {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ : Finset V} (h : InExtremalBipFamily G V₁) :
    (G.induce (V₁ : Set V)ᶜ).Connected :=
  h.2.2.2.1

theorem InExtremalBipFamily.exists_cycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ : Finset V} (h : InExtremalBipFamily G V₁) :
    ∃ (u : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ))
      (c : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Walk u u), c.IsCycle :=
  h.2.2.2.2

/-- Symmetry of `InExtremalBipFamily` under passing to `Finset.univ \ V₁`. -/
theorem InExtremalBipFamily.compl {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {V₁ : Finset V} (h : InExtremalBipFamily G V₁) :
    InExtremalBipFamily G (Finset.univ \ V₁) := by
  have hs1 : ((Finset.univ \ V₁ : Finset V) : Set V) = (V₁ : Set V)ᶜ := by
    ext z
    simp
  have hs2 : ((Finset.univ \ V₁ : Finset V) : Set V)ᶜ = (V₁ : Set V) := by
    rw [hs1, compl_compl]
  have hconn₁ : (G.induce ((Finset.univ \ V₁ : Finset V) : Set V)).Connected := by
    rw [hs1]
    exact h.connected_right
  have hconn₂ : (G.induce ((Finset.univ \ V₁ : Finset V) : Set V)ᶜ).Connected := by
    rw [hs2]
    exact h.connected_left
  obtain ⟨u, c, hc⟩ := h.exists_cycle
  let φ := bipartiteCutGraphComplEquiv G V₁
  refine ⟨h.two_le_card_sdiff, ?_, hconn₁, hconn₂, φ u, c.map φ.toHom, hc.map φ.injective⟩
  have := h.two_le_card
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ V₁), Finset.card_univ]
  omega

/-- Nonemptiness of `InExtremalBipFamily G` for any non-complete `4`-vertex-connected graph of
order at least `8` in which nonadjacent pairs share at least `3` common neighbors. -/
theorem exists_inExtremalBipFamily {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V) (hne : G ≠ ⊤)
    (h4 : G.IsVertexConnected 4)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    ∃ V₁ : Finset V, InExtremalBipFamily G V₁ := by
  have hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    apply hne
    ext u v
    exact ⟨fun h => G.ne_of_adj h, fun h => hall u v h⟩
  obtain ⟨x, y, hxy, hnadj⟩ := hex
  have hM3 : 3 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := hinter hxy hnadj
  obtain ⟨M₃, hM₃sub, hM₃card⟩ := Finset.exists_subset_card_eq hM3
  have h3 : ∃ z₁ z₂ z₃ : V, z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
      z₁ ∈ G.neighborFinset x ∩ G.neighborFinset y ∧
      z₂ ∈ G.neighborFinset x ∩ G.neighborFinset y ∧
      z₃ ∈ G.neighborFinset x ∩ G.neighborFinset y := by
    obtain ⟨z₁, S, hz₁S, rfl, hScard⟩ := Finset.card_eq_succ.mp hM₃card
    obtain ⟨z₂, z₃, hz₂₃, rfl⟩ := Finset.card_eq_two.mp hScard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₁S
    refine ⟨z₁, z₂, z₃, hz₁S.1, hz₁S.2, hz₂₃, ?_, ?_, ?_⟩
    · exact hM₃sub (Finset.mem_insert_self _ _)
    · exact hM₃sub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact hM₃sub
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  obtain ⟨z₁, z₂, z₃, hz₁₂, hz₁₃, hz₂₃, hz₁M, hz₂M, hz₃M⟩ := h3
  have adj_x : ∀ {z : V}, z ∈ G.neighborFinset x ∩ G.neighborFinset y → G.Adj x z ∧ G.Adj z y := by
    intro z hz
    obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hz
    exact ⟨(G.mem_neighborFinset x z).mp hx, ((G.mem_neighborFinset y z).mp hy).symm⟩
  obtain ⟨hxz₁, hz₁y⟩ := adj_x hz₁M
  obtain ⟨hxz₂, hz₂y⟩ := adj_x hz₂M
  obtain ⟨hxz₃, hz₃y⟩ := adj_x hz₃M
  have hxz₁_ne : x ≠ z₁ := G.ne_of_adj hxz₁
  have hyz₁_ne : y ≠ z₁ := (G.ne_of_adj hz₁y).symm
  let V₁ : Finset V := {x, y, z₁}
  have hxV₁ : x ∈ (V₁ : Set V) := by simp [V₁]
  have hyV₁ : y ∈ (V₁ : Set V) := by simp [V₁]
  have hz₁V₁ : z₁ ∈ (V₁ : Set V) := by simp [V₁]
  have hV₁_card : V₁.card = 3 := by
    have h1 : x ∉ ({y, z₁} : Finset V) := by simp [hxy, hxz₁_ne]
    have h2 : y ∉ ({z₁} : Finset V) := by simp [hyz₁_ne]
    simp [V₁, h1, h2]
  have hconn₁ : (G.induce (V₁ : Set V)).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨z₁, hz₁V₁⟩, fun ⟨w, hw⟩ => ?_⟩
    simp only [V₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Adj.reachable (G := G.induce (V₁ : Set V)) hxz₁.symm
    · exact Adj.reachable (G := G.induce (V₁ : Set V)) hz₁y
    · exact Reachable.rfl
  have hpre₂ : (G.induce (V₁ : Set V)ᶜ).Preconnected := by
    refine (isVertexConnected_iff.mp h4).2 (s := (V₁ : Set V)) (by
      rw [Set.encard_coe_eq_coe_finsetCard, hV₁_card]
      exact_mod_cast (by decide : 3 < 4))
  have hz₂V₁c : z₂ ∈ (V₁ : Set V)ᶜ := by
    simp [V₁, (G.ne_of_adj hxz₂).symm, G.ne_of_adj hz₂y, hz₁₂.symm]
  have hz₃V₁c : z₃ ∈ (V₁ : Set V)ᶜ := by
    simp [V₁, (G.ne_of_adj hxz₃).symm, G.ne_of_adj hz₃y, hz₁₃.symm]
  have hconn₂ : (G.induce (V₁ : Set V)ᶜ).Connected :=
    @Connected.mk _ _ hpre₂ ⟨⟨z₂, hz₂V₁c⟩⟩
  obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph disjoint_compl_right
    hxV₁ hyV₁ hxy hz₂V₁c hz₃V₁c hz₂₃ hxz₂ hz₂y hz₃y.symm hxz₃.symm
  exact ⟨V₁, by omega, by omega, hconn₁, hconn₂, ⟨⟨x, Set.mem_union_left _ hxV₁⟩, c, hc⟩⟩

/-- Finite set of tree connected components of `bipartiteCutGraph G V₁ V₁ᶜ`. -/
noncomputable def bipTreeComps {V : Type*} [Fintype V] (G : SimpleGraph V)
    (V₁ : Finset V) :
    Finset (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent :=
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  let _ := Classical.decEq B.ConnectedComponent
  let _ := Classical.decPred fun C : B.ConnectedComponent => C.toSimpleGraph.IsTree
  ((Finset.univ : Finset V).image fun v => B.connectedComponentMk (bipVertex V₁ v)).filter
    fun C => C.toSimpleGraph.IsTree

/-- Finite set of vertices of `V` belonging to tree components of `bipartiteCutGraph G V₁ V₁ᶜ`. -/
noncomputable def bipTreeVerts {V : Type*} [Fintype V] (G : SimpleGraph V)
    (V₁ : Finset V) : Finset V :=
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  let _ := Classical.decPred fun v : V =>
    (B.connectedComponentMk (bipVertex V₁ v)).toSimpleGraph.IsTree
  Finset.univ.filter fun v : V => (B.connectedComponentMk (bipVertex V₁ v)).toSimpleGraph.IsTree

/-- Lexicographic extremal weight `(|V| + 1) * |bipTreeComps| + |bipTreeVerts|`. -/
noncomputable def bipExtremalWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) (V₁ : Finset V) : ℕ :=
  (Fintype.card V + 1) * (bipTreeComps G V₁).card + (bipTreeVerts G V₁).card

theorem mem_bipTreeComps {V : Type*} [Fintype V] {G : SimpleGraph V}
    {V₁ : Finset V} {C : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent} :
    C ∈ bipTreeComps G V₁ ↔ C.toSimpleGraph.IsTree := by
  classical
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  change C ∈ ((Finset.univ : Finset V).image
      fun v => B.connectedComponentMk (bipVertex V₁ v)).filter
    (fun C => C.toSimpleGraph.IsTree) ↔ C.toSimpleGraph.IsTree
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨z, hz⟩ := C.exists_rep
  exact ⟨z.1, Finset.mem_univ _, by rw [← hz]; rfl⟩

theorem mem_bipTreeVerts {V : Type*} [Fintype V] {G : SimpleGraph V}
    {V₁ : Finset V} {v : V} :
    v ∈ bipTreeVerts G V₁ ↔
      ((bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).connectedComponentMk
        (bipVertex V₁ v)).toSimpleGraph.IsTree := by
  classical
  simp [bipTreeVerts]

theorem card_bipTreeVerts_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (V₁ : Finset V) : (bipTreeVerts G V₁).card ≤ Fintype.card V :=
  (Finset.card_le_univ _).trans_eq Finset.card_univ

theorem bipExtremalWeight_lt_of_card_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ V₁' : Finset V}
    (h : (bipTreeComps G V₁').card < (bipTreeComps G V₁).card) :
    bipExtremalWeight G V₁' < bipExtremalWeight G V₁ := by
  have h1 := card_bipTreeVerts_le G V₁'
  have h2 : (bipTreeComps G V₁').card + 1 ≤ (bipTreeComps G V₁).card := h
  unfold bipExtremalWeight
  calc (Fintype.card V + 1) * (bipTreeComps G V₁').card + (bipTreeVerts G V₁').card
      < (Fintype.card V + 1) * (bipTreeComps G V₁').card + (Fintype.card V + 1) := by omega
    _ = (Fintype.card V + 1) * ((bipTreeComps G V₁').card + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
    _ ≤ (Fintype.card V + 1) * (bipTreeComps G V₁).card := Nat.mul_le_mul_left _ h2
    _ ≤ (Fintype.card V + 1) * (bipTreeComps G V₁).card + (bipTreeVerts G V₁).card :=
        Nat.le_add_right _ _

theorem bipExtremalWeight_lt_of_card_le_of_verts_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ V₁' : Finset V}
    (hc : (bipTreeComps G V₁').card ≤ (bipTreeComps G V₁).card)
    (hv : (bipTreeVerts G V₁').card < (bipTreeVerts G V₁).card) :
    bipExtremalWeight G V₁' < bipExtremalWeight G V₁ := by
  have hm := Nat.mul_le_mul_left (Fintype.card V + 1) hc
  unfold bipExtremalWeight
  omega

theorem bipExtremalWeight_pos_of_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ : Finset V}
    {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T ∈ bipTreeComps G V₁) :
    0 < bipExtremalWeight G V₁ := by
  have hpos : 0 < (bipTreeComps G V₁).card := Finset.card_pos.mpr ⟨T, hT⟩
  unfold bipExtremalWeight
  have h1 : 0 < Fintype.card V + 1 := Nat.succ_pos _
  have h2 : 0 < (Fintype.card V + 1) * (bipTreeComps G V₁).card := Nat.mul_pos h1 hpos
  omega

theorem bipExtremalWeight_eq_zero_of_bipTreeComps_eq_empty {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ : Finset V} (hem : bipTreeComps G V₁ = ∅) :
    bipExtremalWeight G V₁ = 0 := by
  have hv0 : bipTreeVerts G V₁ = ∅ := by
    ext v
    simp only [mem_bipTreeVerts, Finset.notMem_empty, iff_false]
    intro hvt
    have : _ ∈ bipTreeComps G V₁ := mem_bipTreeComps.mpr hvt
    rw [hem] at this
    exact Finset.notMem_empty _ this
  simp [bipExtremalWeight, hem, hv0]

theorem bipExtremalWeight_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (V₁ : Finset V) :
    bipExtremalWeight G (Finset.univ \ V₁) = bipExtremalWeight G V₁ := by
  classical
  let φ := bipartiteCutGraphComplEquiv G V₁
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  let B' := bipartiteCutGraph G ((Finset.univ \ V₁ : Finset V) : Set V)
    ((Finset.univ \ V₁ : Finset V) : Set V)ᶜ
  let eComp : B.ConnectedComponent ≃ B'.ConnectedComponent :=
    { toFun := ConnectedComponent.map φ.toHom
      invFun := ConnectedComponent.map φ.symm.toHom
      left_inv := fun C => by
        obtain ⟨x, rfl⟩ := C.exists_rep
        exact congrArg B.connectedComponentMk (φ.symm_apply_apply x)
      right_inv := fun C => by
        obtain ⟨x, rfl⟩ := C.exists_rep
        exact congrArg B'.connectedComponentMk (φ.apply_symm_apply x) }
  have htree_comp : ∀ C : B.ConnectedComponent,
      (eComp C).toSimpleGraph.IsTree ↔ C.toSimpleGraph.IsTree := by
    intro C
    obtain ⟨x, rfl⟩ := C.exists_rep
    let C₁ := B.connectedComponentMk x
    let C₂ := B'.connectedComponentMk (φ x)
    change C₂.toSimpleGraph.IsTree ↔ C₁.toSimpleGraph.IsTree
    let eSub : C₁.supp ≃ C₂.supp :=
      { toFun := fun y => ⟨φ y.1, by
          have hy : B.Reachable x y.1 := ConnectedComponent.exact y.2.symm
          exact ConnectedComponent.sound (hy.map φ.toHom).symm⟩
        invFun := fun y => ⟨φ.symm y.1, by
          have hy : B'.Reachable (φ x) y.1 := ConnectedComponent.exact y.2.symm
          have hy' : B.Reachable x (φ.symm y.1) := by simpa using (hy.map φ.symm.toHom)
          exact ConnectedComponent.sound hy'.symm⟩
        left_inv := fun y => Subtype.ext (φ.symm_apply_apply y.1)
        right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
    let isoC : C₁.toSimpleGraph ≃g C₂.toSimpleGraph :=
      { toEquiv := eSub
        map_rel_iff' := by intro a b; exact φ.map_rel_iff }
    exact isoC.isTree_iff.symm
  have hc_card : (bipTreeComps G (Finset.univ \ V₁)).card = (bipTreeComps G V₁).card := by
    refine Finset.card_bij (fun C _ => eComp.symm C) ?_ ?_ ?_
    · intro C hC
      rw [mem_bipTreeComps] at hC ⊢
      have hiff := htree_comp (eComp.symm C)
      rw [eComp.apply_symm_apply] at hiff
      exact hiff.mp hC
    · intro C₁ _ C₂ _ h
      exact eComp.symm.injective h
    · intro C hC
      rw [mem_bipTreeComps] at hC
      refine ⟨eComp C, mem_bipTreeComps.mpr ((htree_comp C).mpr hC), eComp.symm_apply_apply C⟩
  have hv_eq : bipTreeVerts G (Finset.univ \ V₁) = bipTreeVerts G V₁ := by
    ext v
    rw [mem_bipTreeVerts, mem_bipTreeVerts]
    have hcomp : B'.connectedComponentMk (bipVertex (Finset.univ \ V₁) v) =
        eComp (B.connectedComponentMk (bipVertex V₁ v)) := rfl
    change (B'.connectedComponentMk (bipVertex (Finset.univ \ V₁) v)).toSimpleGraph.IsTree ↔
      (B.connectedComponentMk (bipVertex V₁ v)).toSimpleGraph.IsTree
    rw [hcomp, htree_comp]
  simp [bipExtremalWeight, hc_card, hv_eq]

/-- A weight-minimizing member of `InExtremalBipFamily G`. -/
def IsMinExtremalBipSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    (V₁ : Finset V) : Prop :=
  InExtremalBipFamily G V₁ ∧
    ∀ V₁' : Finset V, InExtremalBipFamily G V₁' → bipExtremalWeight G V₁ ≤ bipExtremalWeight G V₁'

theorem IsMinExtremalBipSet.compl {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {V₁ : Finset V} (h : IsMinExtremalBipSet G V₁) :
    IsMinExtremalBipSet G (Finset.univ \ V₁) :=
  ⟨h.1.compl, fun V₁' hV₁' => (bipExtremalWeight_compl G V₁).symm ▸ h.2 V₁' hV₁'⟩

theorem IsMinExtremalBipSet.inFamily {V : Type*} [Fintype V] {G : SimpleGraph V}
    {V₁ : Finset V} (h : IsMinExtremalBipSet G V₁) : InExtremalBipFamily G V₁ :=
  h.1

theorem IsMinExtremalBipSet.le_weight {V : Type*} [Fintype V] {G : SimpleGraph V}
    {V₁ : Finset V} (h : IsMinExtremalBipSet G V₁) {V₁' : Finset V}
    (hV₁' : InExtremalBipFamily G V₁') :
    bipExtremalWeight G V₁ ≤ bipExtremalWeight G V₁' :=
  h.2 V₁' hV₁'

theorem exists_isMinExtremalBipSet {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 8 ≤ Fintype.card V) (hne : G ≠ ⊤)
    (h4 : G.IsVertexConnected 4)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    ∃ V₁ : Finset V, IsMinExtremalBipSet G V₁ := by
  classical
  obtain ⟨V₀, hV₀⟩ := exists_inExtremalBipFamily hn hne h4 hinter
  let S : Finset (Finset V) := Finset.univ.filter (InExtremalBipFamily G)
  have hS : S.Nonempty := ⟨V₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV₀⟩⟩
  obtain ⟨V₁, hV₁S, hmin⟩ := Finset.exists_min_image S (bipExtremalWeight G) hS
  rw [Finset.mem_filter] at hV₁S
  exact ⟨V₁, hV₁S.2, fun V₁' hV₁' => hmin V₁' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV₁'⟩)⟩

/-- If `V₁ ∈ InExtremalBipFamily G` has no tree components in `bipartiteCutGraph G V₁ V₁ᶜ`, then
`twoPart (V₁ : Set V) (V₁ : Set V)ᶜ` is a `2`-CIST-partition of `G`. -/
theorem hasCISTPartition_two_of_bipTreeComps_eq_empty {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ : Finset V} (hV₁ : InExtremalBipFamily G V₁)
    (hempty : bipTreeComps G V₁ = ∅) :
    HasCISTPartition G 2 := by
  let P : Fin 2 → Set V := twoPart (V₁ : Set V) (V₁ : Set V)ᶜ
  refine ⟨P, isVertexPartition_twoPart disjoint_compl_right (Set.union_compl_self _), ?_, ?_⟩
  · intro i
    fin_cases i
    · dsimp [P]
      rw [twoPart_zero]
      exact hV₁.connected_left
    · dsimp [P]
      rw [twoPart_one]
      exact hV₁.connected_right
  · intro i j hij C htree
    have hnot_tree : ∀ K : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent,
        ¬ K.toSimpleGraph.IsTree := by
      intro K hKt
      have : K ∈ bipTreeComps G V₁ := mem_bipTreeComps.mpr hKt
      rw [hempty] at this
      exact Finset.notMem_empty K this
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hnot_tree C htree
    · let φ := bipartiteCutGraphComm G (V₁ : Set V) (V₁ : Set V)ᶜ
      let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
      have hex_all : ∀ z, ∃ (u : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)) (c : B.Walk u u),
          B.Reachable z u ∧ c.IsCycle :=
        forall_connectedComponent_not_isTree_iff_forall_reachable_cycle.mp hnot_tree
      have hnt := forall_connectedComponent_not_isTree_iff_forall_reachable_cycle.mpr fun z => by
        obtain ⟨u', c', hzu', hc'⟩ := hex_all (φ.symm z)
        exact ⟨φ u', c'.map φ.toHom, by simpa using hzu'.map φ.toHom, hc'.map φ.injective⟩
      exact hnt _ htree
    · exact (hij rfl).elim

/-! ### Fact 1: Cut-vertices force non-tree component concentration -/

/-- If `G[V₁ \ {z}]` is not preconnected, then all vertices of `V₁ \ {z}` lie in a single
non-tree connected component of `bipartiteCutGraph G V₁ V₁ᶜ`. -/
theorem mem_same_nonTreeComponent_of_cut_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ : Finset V}
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {z : V} (hcut : ¬ (G.induce ((V₁.erase z : Finset V) : Set V)).Preconnected) :
    ∃ H : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent,
      ¬ H.toSimpleGraph.IsTree ∧
      ∀ a ∈ V₁.erase z,
        (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).connectedComponentMk
          (bipVertex V₁ a) = H := by
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  let S : Set V := ((V₁.erase z : Finset V) : Set V)
  have hS_ne : (V₁.erase z).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    apply hcut
    intro a _
    have ha : a.1 ∈ (∅ : Finset V) := hem ▸ Finset.mem_coe.mp a.2
    exact (Finset.notMem_empty a.1 ha).elim
  have hS_pair : ∀ ⦃u v : ↥S⦄,
      (G.induce S).connectedComponentMk u ≠ (G.induce S).connectedComponentMk v →
      ∃ (H_uv : B.ConnectedComponent), ¬ H_uv.toSimpleGraph.IsTree ∧
        B.connectedComponentMk (bipVertex V₁ u.1) = H_uv ∧
        B.connectedComponentMk (bipVertex V₁ v.1) = H_uv := by
    intro u v hcomp_ne
    have huv_ne : u.1 ≠ v.1 := fun h => hcomp_ne (by congr 1; exact Subtype.ext h)
    have huv_nadj : ¬ G.Adj u.1 v.1 := fun hadj =>
      hcomp_ne (ConnectedComponent.sound (Adj.reachable (G := G.induce S) hadj))
    let Muv := G.neighborFinset u.1 ∩ G.neighborFinset v.1
    have h3 : 3 ≤ Muv.card := hinter huv_ne huv_nadj
    have hsub_left : Muv ∩ V₁ ⊆ {z} := by
      intro w hw
      obtain ⟨hwM, hwV₁⟩ := Finset.mem_inter.mp hw
      obtain ⟨hwu, hwv⟩ := Finset.mem_inter.mp hwM
      rw [Finset.mem_singleton]
      by_contra hwz
      have hwS : w ∈ S := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwz, hwV₁⟩)
      have hwu' : (G.induce S).Adj u ⟨w, hwS⟩ := (G.mem_neighborFinset u.1 w).mp hwu
      have hwv' : (G.induce S).Adj ⟨w, hwS⟩ v := ((G.mem_neighborFinset v.1 w).mp hwv).symm
      exact hcomp_ne (ConnectedComponent.sound (hwu'.reachable.trans hwv'.reachable))
    have hcard_left : (Muv ∩ V₁).card ≤ 1 :=
      (Finset.card_le_card hsub_left).trans_eq (Finset.card_singleton z)
    have hcard_sum : (Muv \ V₁).card + (Muv ∩ V₁).card = Muv.card :=
      Finset.card_sdiff_add_card_inter Muv V₁
    have hcard_right : 2 ≤ (Muv \ V₁).card := by omega
    obtain ⟨R₂, hR₂sub, hR₂card⟩ := Finset.exists_subset_card_eq hcard_right
    obtain ⟨b₁, b₂, hb₁₂, rfl⟩ := Finset.card_eq_two.mp hR₂card
    have hb₁_mem : b₁ ∈ Muv \ V₁ := hR₂sub (Finset.mem_insert_self _ _)
    have hb₂_mem : b₂ ∈ Muv \ V₁ :=
      hR₂sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨hb₁M, hb₁V₁⟩ := Finset.mem_sdiff.mp hb₁_mem
    obtain ⟨hb₂M, hb₂V₁⟩ := Finset.mem_sdiff.mp hb₂_mem
    have huV₁ : u.1 ∈ (V₁ : Set V) := (Finset.mem_erase.mp (Finset.mem_coe.mp u.2)).2
    have hvV₁ : v.1 ∈ (V₁ : Set V) := (Finset.mem_erase.mp (Finset.mem_coe.mp v.2)).2
    have hb₁V₁c : b₁ ∈ (V₁ : Set V)ᶜ := hb₁V₁
    have hb₂V₁c : b₂ ∈ (V₁ : Set V)ᶜ := hb₂V₁
    obtain ⟨hu1, hv1⟩ := Finset.mem_inter.mp hb₁M
    obtain ⟨hu2, hv2⟩ := Finset.mem_inter.mp hb₂M
    obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph disjoint_compl_right
      huV₁ hvV₁ huv_ne hb₁V₁c hb₂V₁c hb₁₂
      ((G.mem_neighborFinset u.1 b₁).mp hu1) ((G.mem_neighborFinset v.1 b₁).mp hv1).symm
      ((G.mem_neighborFinset v.1 b₂).mp hv2) ((G.mem_neighborFinset u.1 b₂).mp hu2).symm
    have hnt : ¬ (B.connectedComponentMk (bipVertex V₁ u.1)).toSimpleGraph.IsTree :=
      not_isTree_connectedComponent_of_isCycle hc
    have hreach_uv : B.Reachable (bipVertex V₁ u.1) (bipVertex V₁ v.1) := by
      have e1 : B.Adj (bipVertex V₁ u.1) (bipVertex V₁ b₁) :=
        ⟨(G.mem_neighborFinset u.1 b₁).mp hu1, .inl ⟨huV₁, hb₁V₁c⟩⟩
      have e2 : B.Adj (bipVertex V₁ b₁) (bipVertex V₁ v.1) :=
        ⟨((G.mem_neighborFinset v.1 b₁).mp hv1).symm, .inr ⟨hb₁V₁c, hvV₁⟩⟩
      exact e1.reachable.trans e2.reachable
    exact ⟨B.connectedComponentMk (bipVertex V₁ u.1), hnt, rfl,
      ConnectedComponent.sound hreach_uv.symm⟩
  obtain ⟨u₀, hu₀⟩ := hS_ne
  let u₀' : ↥S := ⟨u₀, Finset.mem_coe.mpr hu₀⟩
  have hex_diff : ∃ v₀' : ↥S,
      (G.induce S).connectedComponentMk u₀' ≠ (G.induce S).connectedComponentMk v₀' := by
    by_contra! hall
    apply hcut
    intro a b
    exact ConnectedComponent.exact ((hall a).symm.trans (hall b))
  obtain ⟨v₀', hv₀'⟩ := hex_diff
  obtain ⟨H, hH_nt, hHu₀, hHv₀⟩ := hS_pair hv₀'
  refine ⟨H, hH_nt, fun a ha => ?_⟩
  let a' : ↥S := ⟨a, Finset.mem_coe.mpr ha⟩
  by_cases ha_eq : (G.induce S).connectedComponentMk u₀' = (G.induce S).connectedComponentMk a'
  · have hne : (G.induce S).connectedComponentMk a' ≠ (G.induce S).connectedComponentMk v₀' :=
      ha_eq ▸ hv₀'
    obtain ⟨H', _, hHa, hHv'⟩ := hS_pair hne
    exact hHa.trans (hHv'.symm.trans hHv₀)
  · obtain ⟨H', _, hHu', hHa⟩ := hS_pair ha_eq
    exact hHa.trans (hHu'.symm.trans hHu₀)

/-! ### Leaf reduction for tree components of order ≥ 2 -/

/-- Every finite tree of order at least `2` has a vertex of degree `1`. -/
theorem exists_degree_eq_one_of_isTree_two_le {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] (hcard : 2 ≤ Fintype.card W) (hT : T.IsTree) :
    ∃ x : W, T.degree x = 1 := by
  have hnontriv : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : ∀ v : W, 1 ≤ T.degree v := fun v =>
    hT.connected.preconnected.degree_pos_of_nontrivial v
  have hex : ∃ x : W, T.degree x < 2 := by
    by_contra! hge
    have hsum_ge : 2 * Fintype.card W ≤ ∑ v : W, T.degree v := by
      calc 2 * Fintype.card W = ∑ _v : W, 2 := by simp [mul_comm]
        _ ≤ ∑ v : W, T.degree v := Finset.sum_le_sum fun v _ => hge v
    have hsum_eq := T.sum_degrees_eq_twice_card_edges
    have hedge := hT.card_edgeFinset
    omega
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, by have := hpos x; omega⟩

/-- Removing a degree-`1` vertex `x` from `B` keeps every other pair of vertices reachable in `B`
reachable without visiting `x`. -/
theorem bipWalk_avoid_of_unique_adj {V : Type*} {G : SimpleGraph V} {V₁ : Finset V} {x : V}
    (huniq : ∃! y, (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Adj (bipVertex V₁ x) y)
    {z₁ z₂ : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)} (hz₁ : z₁.1 ≠ x) (hz₂ : z₂.1 ≠ x)
    (hreach : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Reachable z₁ z₂) :
    ∃ p : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Walk z₁ z₂,
      ∀ w ∈ p.support, w.1 ≠ x := by
  classical
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  let xB := bipVertex V₁ x
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  refine ⟨p, fun w hw hwx => ?_⟩
  have hwxB : w = xB := Subtype.ext hwx
  have hne₁ : w ≠ z₁ := fun h => hz₁ (h ▸ hwx)
  have hne₂ : w ≠ z₂ := fun h => hz₂ (h ▸ hwx)
  let p₁ := p.takeUntil w hw
  let p₂ := p.dropUntil w hw
  have hnot₁ : ¬ p₁.Nil := fun h => hne₁ h.eq.symm
  have hnot₂ : ¬ p₂.Nil := fun h => hne₂ h.eq
  let a := p₁.reverse.snd
  let b := p₂.snd
  have ha_adj : B.Adj w a := p₁.reverse.adj_snd (by simpa using hnot₁)
  have hb_adj : B.Adj w b := p₂.adj_snd hnot₂
  have ha_mem : a ∈ p₁.support := by
    have : a = p₁.reverse.getVert 1 := rfl
    rw [this]
    have hmem := Walk.getVert_mem_support p₁.reverse 1
    rwa [Walk.support_reverse, List.mem_reverse] at hmem
  have ha_ne_w : a ≠ w := (B.ne_of_adj ha_adj).symm
  have ha_ne_b : a ≠ b := by
    intro hab
    have hspec := p.take_spec hw
    have hsupp : p₁.support ++ p₂.support.tail = p.support := by
      rw [← hspec]
      exact (Walk.support_append p₁ p₂).symm
    have hsnd_tail : ∀ {u v : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)}
        (q : B.Walk u v), ¬ q.Nil → q.snd ∈ q.support.tail := by
      intro u v q hnq
      cases q with
      | nil => exact (hnq .nil).elim
      | cons _ q' => simp
    have hb_tail : b ∈ p₂.support.tail := hsnd_tail p₂ hnot₂
    have hnodup := hp.support_nodup
    rw [← hsupp, List.nodup_append] at hnodup
    exact hnodup.2.2 a ha_mem b hb_tail hab
  obtain ⟨y₀, _, hy₀⟩ := huniq
  rw [hwxB] at ha_adj hb_adj
  exact ha_ne_b ((hy₀ a ha_adj).trans (hy₀ b hb_adj).symm)

/-- Moving a non-cut-vertex leaf `x ∈ V₁` of a tree component `T` to `V₁ᶜ` yields a member of
`InExtremalBipFamily G` with strictly smaller `bipExtremalWeight`. -/
theorem weight_lt_of_leaf_not_cut_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {V₁ : Finset V}
    (hV₁ : InExtremalBipFamily G V₁) (h4 : G.IsVertexConnected 4)
    {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T.toSimpleGraph.IsTree)
    {x : V} (hxV₁ : x ∈ V₁)
    (hxT : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).connectedComponentMk
      (bipVertex V₁ x) = T)
    (huniq : ∃! y, (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Adj (bipVertex V₁ x) y)
    (hnot_cut : (G.induce ((V₁.erase x : Finset V) : Set V)).Connected) :
    InExtremalBipFamily G (V₁.erase x) ∧
      bipExtremalWeight G (V₁.erase x) < bipExtremalWeight G V₁ := by
  classical
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  let V₁' := V₁.erase x
  let B' := bipartiteCutGraph G (V₁' : Set V) (V₁' : Set V)ᶜ
  let xB := bipVertex V₁ x
  let xB' := bipVertex V₁' x
  have hT_isTree : (B.connectedComponentMk xB).toSimpleGraph.IsTree := hxT ▸ hT
  obtain ⟨u₀, c₀, hc₀⟩ := hV₁.exists_cycle
  obtain ⟨⟨a₁, a₂, ha₁₂, ha₁V₁, ha₂V₁, ma₁, ma₂⟩, _⟩ := exists_two_left_two_right_of_cycle hc₀
  have hc₀_not_tree : ¬ (B.connectedComponentMk u₀).toSimpleGraph.IsTree :=
    not_isTree_connectedComponent_of_isCycle hc₀
  have hx_not_supp : xB ∉ c₀.support := by
    intro hmem
    have hreach : B.Reachable u₀ xB := (c₀.takeUntil xB hmem).reachable
    have hcomp : B.connectedComponentMk u₀ = B.connectedComponentMk xB :=
      ConnectedComponent.sound hreach
    exact hc₀_not_tree (hcomp ▸ hT_isTree)
  have hx_ne_a₁ : x ≠ a₁ := fun h => hx_not_supp (by
    rw [show bipVertex V₁ a₁ = xB from congrArg (bipVertex V₁) h.symm] at ma₁
    exact ma₁)
  have hx_ne_a₂ : x ≠ a₂ := fun h => hx_not_supp (by
    rw [show bipVertex V₁ a₂ = xB from congrArg (bipVertex V₁) h.symm] at ma₂
    exact ma₂)
  have h3_V₁ : 3 ≤ V₁.card := by
    have hsub : ({x, a₁, a₂} : Finset V) ⊆ V₁ := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hxV₁
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ha₁V₁
        · exact (Finset.mem_singleton.mp hw) ▸ ha₂V₁
    have hc3 : ({x, a₁, a₂} : Finset V).card = 3 := by
      have h1 : x ∉ ({a₁, a₂} : Finset V) := by simp [hx_ne_a₁, hx_ne_a₂]
      have h2 : a₁ ∉ ({a₂} : Finset V) := by simp [ha₁₂]
      simp [h1, h2]
    exact hc3 ▸ Finset.card_le_card hsub
  have hcard_V₁' : 2 ≤ V₁'.card ∧ V₁'.card ≤ Fintype.card V - 2 := by
    have hc : V₁'.card + 1 = V₁.card := Finset.card_erase_add_one hxV₁
    have h2 := hV₁.card_le_sub_two
    omega
  have ⟨yB, hyB_adj, hyB_uniq⟩ := huniq
  have hy_right : yB.1 ∉ V₁ := by
    rcases hyB_adj.2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd hxV₁ h
  have hGxy : G.Adj x yB.1 := hyB_adj.1
  have hconn₂' : (G.induce (V₁' : Set V)ᶜ).Connected := by
    have hs : (V₁' : Set V)ᶜ = insert x (V₁ : Set V)ᶜ := by
      ext z
      simp [V₁', Set.mem_compl_iff]
      tauto
    rw [hs]
    refine (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨yB.1, Set.mem_insert_of_mem _ hy_right⟩, fun ⟨z, hz⟩ => ?_⟩
    rcases Set.mem_insert_iff.mp hz with hzx | hz
    · exact Adj.reachable (G := G.induce (insert x (V₁ : Set V)ᶜ))
        (show G.Adj yB.1 z from hzx ▸ hGxy.symm)
    · have hr := hV₁.connected_right ⟨yB.1, hy_right⟩ ⟨z, hz⟩
      let emb : G.induce (V₁ : Set V)ᶜ →g G.induce (insert x (V₁ : Set V)ᶜ) :=
        { toFun := fun w => ⟨w.1, Set.mem_insert_of_mem _ w.2⟩
          map_rel' := fun h => h }
      exact hr.map emb
  let toB' : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) → ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ) :=
    fun z => bipVertex V₁' z.1
  have hmap_adj : ∀ {u v : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)},
      u.1 ≠ x → v.1 ≠ x → B.Adj u v → B'.Adj (toB' u) (toB' v) := by
    intro u v hu hv hadj
    refine ⟨hadj.1, ?_⟩
    rcases hadj.2 with ⟨hu₁, hv₂⟩ | ⟨hu₂, hv₁⟩
    · refine .inl ⟨Finset.mem_erase.mpr ⟨hu, hu₁⟩, ?_⟩
      exact fun h => hv₂ (Finset.mem_erase.mp h).2
    · refine .inr ⟨?_, Finset.mem_erase.mpr ⟨hv, hv₁⟩⟩
      exact fun h => hu₂ (Finset.mem_erase.mp h).2
  have hcyc' : ∃ (u : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ)) (c : B'.Walk u u), c.IsCycle := by
    have havoid : ∀ w ∈ c₀.support, w.1 ≠ x := fun w hw h =>
      hx_not_supp ((Subtype.ext h : w = xB) ▸ hw)
    let ι : B.induce {w : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) | w.1 ≠ x} →g B' :=
      { toFun := fun w => toB' w.1
        map_rel' := fun {a b} hadj => hmap_adj a.2 b.2 hadj }
    let c_sub := c₀.induce {w | w.1 ≠ x} havoid
    have hinj : Function.Injective ι := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun q : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ) => q.1) h))
    have hc_sub : c_sub.IsCycle := by
      let emb := Embedding.induce (G := B) {w : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) | w.1 ≠ x}
      have hemb : Function.Injective emb.toHom := Subtype.val_injective
      rw [← Walk.isCycle_map_iff_of_injective hemb, Walk.map_induce]
      exact hc₀
    exact ⟨ι ⟨u₀, havoid u₀ c₀.start_mem_support⟩, c_sub.map ι, hc_sub.map hinj⟩
  have hIn' : InExtremalBipFamily G V₁' :=
    ⟨hcard_V₁'.1, hcard_V₁'.2, hnot_cut, hconn₂', hcyc'⟩
  refine ⟨hIn', ?_⟩
  have hreach_B' : ∀ {z₁ z₂ : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)},
      z₁.1 ≠ x → z₂.1 ≠ x → B.Reachable z₁ z₂ → B'.Reachable (toB' z₁) (toB' z₂) := by
    intro z₁ z₂ hz₁ hz₂ hr
    obtain ⟨p, hp⟩ := bipWalk_avoid_of_unique_adj huniq hz₁ hz₂ hr
    let ι : B.induce {w | w.1 ≠ x} →g B' :=
      { toFun := fun w => toB' w.1
        map_rel' := fun {a b} hadj => hmap_adj a.2 b.2 hadj }
    exact ((p.induce {w | w.1 ≠ x} hp).map ι).reachable
  have htree_back : ∀ {z : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)}, z.1 ≠ x →
      (B'.connectedComponentMk (toB' z)).toSimpleGraph.IsTree →
      (B.connectedComponentMk z).toSimpleGraph.IsTree := by
    intro z hz htz
    by_contra hnt
    rw [not_isTree_toSimpleGraph_iff_exists_isCycle] at hnt
    obtain ⟨⟨u, hu⟩, c, hc⟩ := hnt
    let φ := (B.connectedComponentMk z).toSimpleGraph_hom
    have hc_B : (c.map φ).IsCycle := hc.map (fun _ _ h => Subtype.ext h)
    have hcomp_ne : B.connectedComponentMk z ≠ B.connectedComponentMk xB := by
      intro heq
      have hnt' := not_isTree_connectedComponent_of_isCycle hc_B
      exact hnt' (by
        have hcomp_u : B.connectedComponentMk (φ ⟨u, hu⟩) = B.connectedComponentMk xB := by
          change B.connectedComponentMk u = B.connectedComponentMk xB
          exact (((B.connectedComponentMk z).mem_supp_iff u).mp hu).trans heq
        exact hcomp_u ▸ hT_isTree)
    have havoid : ∀ w ∈ (c.map φ).support, w.1 ≠ x := by
      intro w hw hwx
      have hw' : w ∈ (B.connectedComponentMk z).supp := by
        rw [Walk.support_map, List.mem_map] at hw
        obtain ⟨w', _, rfl⟩ := hw
        exact w'.2
      have hzx : B.connectedComponentMk z = B.connectedComponentMk xB := by
        have h1 : B.connectedComponentMk w = B.connectedComponentMk z :=
          ConnectedComponent.sound (ConnectedComponent.exact hw'.symm).symm
        rw [← h1]
        congr 1
        exact Subtype.ext hwx
      exact hcomp_ne hzx
    let ι : B.induce {w | w.1 ≠ x} →g B' :=
      { toFun := fun w => toB' w.1
        map_rel' := fun {a b} hadj => hmap_adj a.2 b.2 hadj }
    have hu_avoid : u.1 ≠ x := havoid (φ ⟨u, hu⟩) (Walk.start_mem_support _)
    let c_sub := (c.map φ).induce {w | w.1 ≠ x} havoid
    have hc_sub : c_sub.IsCycle := by
      let emb := Embedding.induce (G := B) {w : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) | w.1 ≠ x}
      have hemb : Function.Injective emb.toHom := Subtype.val_injective
      rw [← Walk.isCycle_map_iff_of_injective hemb, Walk.map_induce]
      exact hc_B
    have hinj_ι : Function.Injective ι := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun q : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ) => q.1) h))
    have hc' : (c_sub.map ι).IsCycle := hc_sub.map hinj_ι
    have hreach_zu : B'.Reachable (toB' z) (toB' u) :=
      hreach_B' hz hu_avoid (ConnectedComponent.exact hu.symm)
    have hnt' := not_isTree_connectedComponent_of_isCycle hc'
    have heq' : B'.connectedComponentMk (toB' z) = B'.connectedComponentMk (toB' u) :=
      ConnectedComponent.sound hreach_zu
    exact hnt' (heq' ▸ htz)
  have hx_deg4 : 4 ≤ G.degree x := le_degree_of_isVertexConnected h4 x
  have hSx_card : 3 ≤ (G.neighborFinset x ∩ V₁').card := by
    have hsub_all : G.neighborFinset x ⊆ insert yB.1 (G.neighborFinset x ∩ V₁') := by
      intro w hw
      by_cases hwy : w = yB.1
      · exact hwy ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hw, Finset.mem_erase.mpr ?_⟩)
        refine ⟨fun h => G.loopless.irrefl x (h ▸ (G.mem_neighborFinset x w).mp hw), ?_⟩
        by_contra hwV₁
        have hadj_B : B.Adj xB (bipVertex V₁ w) :=
          ⟨(G.mem_neighborFinset x w).mp hw, .inl ⟨hxV₁, hwV₁⟩⟩
        exact hwy (congrArg Subtype.val (hyB_uniq (bipVertex V₁ w) hadj_B))
    have := (Finset.card_le_card hsub_all).trans (Finset.card_insert_le _ _)
    rw [G.card_neighborFinset_eq_degree x] at this
    omega
  have hne_rep : ∀ C' ∈ bipTreeComps G V₁',
      ∃ z : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ), z.1 ≠ x ∧
        C' = B'.connectedComponentMk (toB' z) := by
    intro C' _
    obtain ⟨w', hw'⟩ := C'.exists_rep
    by_cases hwx : w'.1 = x
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ V₁').card)
      obtain ⟨haN, haV₁'⟩ := Finset.mem_inter.mp ha
      have hax : a ≠ x := (Finset.mem_erase.mp haV₁').1
      have hadj_x' : B'.Adj xB' (toB' (bipVertex V₁ a)) :=
        ⟨(G.mem_neighborFinset x a).mp haN, .inr ⟨by change x ∉ V₁'; simp [V₁'], haV₁'⟩⟩
      have hw'_eq : w' = xB' := Subtype.ext hwx
      refine ⟨bipVertex V₁ a, hax, ?_⟩
      rw [← hw', hw'_eq]
      exact ConnectedComponent.sound hadj_x'.reachable
    · exact ⟨bipVertex V₁ w'.1, hwx, by rw [← hw']; rfl⟩
  let rep : B'.ConnectedComponent → ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) := fun C' =>
    if hC' : C' ∈ bipTreeComps G V₁' then (hne_rep C' hC').choose else xB
  have hrep_spec : ∀ {C'}, (hC' : C' ∈ bipTreeComps G V₁') →
      (rep C').1 ≠ x ∧ C' = B'.connectedComponentMk (toB' (rep C')) := by
    intro C' hC'
    simpa [rep, hC'] using (hne_rep C' hC').choose_spec
  let mapC : B'.ConnectedComponent → B.ConnectedComponent := fun C' =>
    B.connectedComponentMk (rep C')
  have hmap_mem : ∀ C' ∈ bipTreeComps G V₁', mapC C' ∈ bipTreeComps G V₁ := by
    intro C' hC'
    obtain ⟨hneq, hC'eq⟩ := hrep_spec hC'
    rw [mem_bipTreeComps] at hC' ⊢
    exact htree_back hneq (hC'eq ▸ hC')
  have hmap_inj : Set.InjOn mapC (bipTreeComps G V₁') := by
    intro C₁ hC₁ C₂ hC₂ heq
    obtain ⟨h1, hC₁eq⟩ := hrep_spec hC₁
    obtain ⟨h2, hC₂eq⟩ := hrep_spec hC₂
    have hr : B.Reachable (rep C₁) (rep C₂) := ConnectedComponent.exact heq
    rw [hC₁eq, hC₂eq]
    exact ConnectedComponent.sound (hreach_B' h1 h2 hr)
  have hcard_le : (bipTreeComps G V₁').card ≤ (bipTreeComps G V₁).card :=
    Finset.card_le_card_of_injOn mapC hmap_mem hmap_inj
  by_cases hx_tree' : (B'.connectedComponentMk xB').toSimpleGraph.IsTree
  · have h2_Sx : 2 ≤ (G.neighborFinset x ∩ V₁').card := by omega
    obtain ⟨S₂, hS₂sub, hS₂card⟩ := Finset.exists_subset_card_eq h2_Sx
    obtain ⟨a₁, a₂, ha₁₂, rfl⟩ := Finset.card_eq_two.mp hS₂card
    have ha₁_mem := hS₂sub (Finset.mem_insert_self a₁ {a₂})
    have ha₂_mem := hS₂sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
    obtain ⟨ha₁N, ha₁V₁'⟩ := Finset.mem_inter.mp ha₁_mem
    obtain ⟨ha₂N, ha₂V₁'⟩ := Finset.mem_inter.mp ha₂_mem
    have ha₁x : a₁ ≠ x := (Finset.mem_erase.mp ha₁V₁').1
    have ha₂x : a₂ ≠ x := (Finset.mem_erase.mp ha₂V₁').1
    let a₁B := bipVertex V₁ a₁
    let a₂B := bipVertex V₁ a₂
    have e₁' : B'.Adj xB' (toB' a₁B) :=
      ⟨(G.mem_neighborFinset x a₁).mp ha₁N, .inr ⟨by change x ∉ V₁'; simp [V₁'], ha₁V₁'⟩⟩
    have e₂' : B'.Adj xB' (toB' a₂B) :=
      ⟨(G.mem_neighborFinset x a₂).mp ha₂N, .inr ⟨by change x ∉ V₁'; simp [V₁'], ha₂V₁'⟩⟩
    have hcomp₁' : B'.connectedComponentMk (toB' a₁B) = B'.connectedComponentMk xB' :=
      ConnectedComponent.sound e₁'.reachable.symm
    have hcomp₂' : B'.connectedComponentMk (toB' a₂B) = B'.connectedComponentMk xB' :=
      ConnectedComponent.sound e₂'.reachable.symm
    have hC₁_mem : B.connectedComponentMk a₁B ∈ bipTreeComps G V₁ :=
      mem_bipTreeComps.mpr (htree_back ha₁x (hcomp₁' ▸ hx_tree'))
    have hC₂_mem : B.connectedComponentMk a₂B ∈ bipTreeComps G V₁ :=
      mem_bipTreeComps.mpr (htree_back ha₂x (hcomp₂' ▸ hx_tree'))
    have hC_ne : B.connectedComponentMk a₁B ≠ B.connectedComponentMk a₂B := by
      intro heq
      obtain ⟨p, hp⟩ := bipWalk_avoid_of_unique_adj huniq ha₁x ha₂x
        (ConnectedComponent.exact heq)
      let q := p.toPath.1
      have hq_path : q.IsPath := p.toPath.2
      have hq_sub : q.support ⊆ p.support := p.support_toPath_subset_support
      have hq_avoid : ∀ w ∈ q.support, w.1 ≠ x := fun w hw => hp w (hq_sub hw)
      let ι : B.induce {w | w.1 ≠ x} →g B' :=
        { toFun := fun w => toB' w.1
          map_rel' := fun {u v} hadj => hmap_adj u.2 v.2 hadj }
      let q_sub := q.induce {w | w.1 ≠ x} hq_avoid
      let q' := q_sub.map ι
      have hq'_path : q'.IsPath := by
        have h1 : q_sub.IsPath := by
          let emb := Embedding.induce (G := B) {w : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ) | w.1 ≠ x}
          have hemb : Function.Injective emb.toHom := Subtype.val_injective
          rw [← Walk.isPath_map_iff_of_injective hemb, Walk.map_induce]
          exact hq_path
        have hinj_ι : Function.Injective ι := fun u v h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ) => z.1) h))
        exact h1.map hinj_ι
      have hx_not_q' : xB' ∉ q'.support := by
        intro hmem
        rw [Walk.support_map, List.mem_map] at hmem
        obtain ⟨⟨w, hw⟩, _, hweq⟩ := hmem
        exact hw (congrArg Subtype.val hweq)
      let c_big := Walk.cons e₁' (q'.concat e₂'.symm)
      have hc_big_path : (q'.concat e₂'.symm).IsPath :=
        (Walk.isPath_concat (p := q') e₂'.symm).mpr ⟨hq'_path, hx_not_q'⟩
      have hx_not_edges : s(xB', toB' a₁B) ∉ (q'.concat e₂'.symm).edges := by
        intro hmem
        rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hq_edge | heq_edge
        · exact hx_not_q' (Walk.fst_mem_support_of_mem_edges _ hq_edge)
        · rw [Sym2.eq_iff] at heq_edge
          rcases heq_edge with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ha₂x (congrArg Subtype.val h1).symm
          · exact ha₁₂ (congrArg Subtype.val h2)
      have hc_big : c_big.IsCycle := (Walk.cons_isCycle_iff _ e₁').mpr ⟨hc_big_path, hx_not_edges⟩
      exact not_isTree_connectedComponent_of_isCycle hc_big hx_tree'
    have hmiss : ∃ C₀ ∈ bipTreeComps G V₁, ∀ C' ∈ bipTreeComps G V₁', mapC C' ≠ C₀ := by
      by_cases hhit1 : ∃ C' ∈ bipTreeComps G V₁', mapC C' = B.connectedComponentMk a₁B
      · obtain ⟨C₁', hC₁'_mem, hC₁'eq⟩ := hhit1
        refine ⟨B.connectedComponentMk a₂B, hC₂_mem, fun C₂' hC₂'_mem hC₂'eq => ?_⟩
        obtain ⟨h1, hC₁'_rep⟩ := hrep_spec hC₁'_mem
        obtain ⟨h2, hC₂'_rep⟩ := hrep_spec hC₂'_mem
        have hC₁'_eq_x : C₁' = B'.connectedComponentMk xB' := by
          rw [hC₁'_rep]
          exact (ConnectedComponent.sound (hreach_B' h1 ha₁x
            (ConnectedComponent.exact hC₁'eq))).trans hcomp₁'
        have hC₂'_eq_x : C₂' = B'.connectedComponentMk xB' := by
          rw [hC₂'_rep]
          exact (ConnectedComponent.sound (hreach_B' h2 ha₂x
            (ConnectedComponent.exact hC₂'eq))).trans hcomp₂'
        exact hC_ne (hC₁'eq.symm.trans
          ((congrArg mapC (hC₁'_eq_x.trans hC₂'_eq_x.symm)).trans hC₂'eq))
      · exact ⟨B.connectedComponentMk a₁B, hC₁_mem, fun C' hC' h => hhit1 ⟨C', hC', h⟩⟩
    obtain ⟨C₀, hC₀_mem, hC₀_miss⟩ := hmiss
    have hsub : (bipTreeComps G V₁').image mapC ⊆ (bipTreeComps G V₁).erase C₀ := by
      intro K hK
      rw [Finset.mem_image] at hK
      obtain ⟨C', hC', rfl⟩ := hK
      exact Finset.mem_erase.mpr ⟨hC₀_miss C' hC', hmap_mem C' hC'⟩
    have hcard_lt : (bipTreeComps G V₁').card < (bipTreeComps G V₁).card := by
      calc (bipTreeComps G V₁').card
          = ((bipTreeComps G V₁').image mapC).card := (Finset.card_image_of_injOn hmap_inj).symm
        _ ≤ ((bipTreeComps G V₁).erase C₀).card := Finset.card_le_card hsub
        _ < (bipTreeComps G V₁).card := Finset.card_erase_lt_of_mem hC₀_mem
    exact bipExtremalWeight_lt_of_card_lt hcard_lt
  · have hverts_sub : bipTreeVerts G V₁' ⊆ (bipTreeVerts G V₁).erase x := by
      intro v hv
      rw [mem_bipTreeVerts] at hv
      have hvx : v ≠ x := fun h => hx_tree' (by
        have hcomp_eq :
            B'.connectedComponentMk (bipVertex V₁' v) = B'.connectedComponentMk xB' := by
          congr 1; exact Subtype.ext h
        exact hcomp_eq ▸ hv)
      refine Finset.mem_erase.mpr ⟨hvx, mem_bipTreeVerts.mpr ?_⟩
      exact htree_back hvx hv
    have hx_mem_verts : x ∈ bipTreeVerts G V₁ := mem_bipTreeVerts.mpr hT_isTree
    have hverts_lt : (bipTreeVerts G V₁').card < (bipTreeVerts G V₁).card :=
      (Finset.card_le_card hverts_sub).trans_lt (Finset.card_erase_lt_of_mem hx_mem_verts)
    exact bipExtremalWeight_lt_of_card_le_of_verts_lt hcard_le hverts_lt

end Papers.arxiv_2502_11522
