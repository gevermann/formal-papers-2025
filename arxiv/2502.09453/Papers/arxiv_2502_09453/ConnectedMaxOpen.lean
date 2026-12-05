module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans U. Simon, "RTD-Conjecture and Concept
   Classes Induced by Graphs", arXiv:2502.09453, https://arxiv.org/abs/2502.09453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09453.ConnectedOpponents
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Structural Lemmas for Maximum-Open-Neighborhood Connected Sets

Auxiliary structural theorems supporting the sharp repair of Theorem `th:con-rtd-vcd` for all
finite connected graphs in `ConnectedRTD.lean`:
- Every non-acyclic connected graph has $\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) \ge 3$,
- In a connected graph with $\ell(G) \ge 3$, minimum degree $\delta(G) \ge 2$, and
  $\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) = \ell(G)$, no two connected sets achieving
  $|N_G^o(X)| = \ell(G)$ are disjoint from each other's closed neighborhoods,
- Consequently, the family $\mathcal{F} = \{X \in \mathcal{C}_{\mathrm{con}}(G) \setminus
  \{\emptyset\} : |N_G^o(X)| = \ell(G)\}$ admits a hitting set $D_0$ of size at most $\ell(G)$.
-/

public section

namespace Papers.arxiv_2502_09453

section ConnectedMaxOpen

/-- Helper: every non-path walk in a simple graph admits a strictly shorter walk with the same
endpoints. -/
private theorem exists_shorter_walk_of_not_isPath {V : Type*} {G : SimpleGraph V} {a b : V}
    (r : G.Walk a b) (hnp : ¬ r.IsPath) : ∃ r' : G.Walk a b, r'.length < r.length := by
  classical
  induction r with
  | nil => exact (hnp SimpleGraph.Walk.IsPath.nil).elim
  | @cons a b c hab q ih =>
    by_cases hq : q.IsPath
    · have ha : a ∈ q.support := by
        by_contra hnot
        exact hnp ((SimpleGraph.Walk.cons_isPath_iff hab q).2 ⟨hq, hnot⟩)
      refine ⟨q.dropUntil a ha, ?_⟩
      have hcat := SimpleGraph.Walk.take_spec q ha
      have hsum : (q.takeUntil a ha).length + (q.dropUntil a ha).length = q.length := by
        rw [← SimpleGraph.Walk.length_append, hcat]
      simp only [SimpleGraph.Walk.length_cons]
      omega
    · obtain ⟨q', hq'⟩ := ih hq
      exact ⟨SimpleGraph.Walk.cons hab q', by simp; omega⟩

/-- Case 1 structural lemma: any connected graph `G` with a cycle (`¬ G.IsAcyclic`) satisfies
`3 ≤ (conConcepts G).vcDim`. -/
theorem three_le_vcDim_of_not_isAcyclic_of_connected {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) (hnot : ¬ G.IsAcyclic) :
    3 ≤ (conConcepts G).vcDim := by
  classical
  obtain ⟨T, hTG, hT, _⟩ := exists_spanningTree_numTreeLeaves_eq hG
  have hne_adj : ∃ a b : V, G.Adj a b ∧ ¬ T.Adj a b := by
    by_contra hall
    push Not at hall
    have hGT : G ≤ T := fun a b hab ↦ hall a b hab
    have hEq : G = T := le_antisymm hGT hTG
    exact hnot (hEq ▸ hT.isAcyclic)
  obtain ⟨a, b, habG, habT⟩ := hne_adj
  obtain ⟨p, hp⟩ := (SimpleGraph.isTree_iff_existsUnique_path.1 hT).2 a b
  let q : G.Walk a b := p.map (SimpleGraph.Hom.ofLE hTG)
  have hq_path : q.IsPath := hp.1.map (fun _ _ h ↦ h)
  have hq_len : 2 ≤ q.length := by
    have hlen_p : 2 ≤ p.length := by
      cases p with
      | nil => exact (habG.ne rfl).elim
      | @cons _ c _ hac r =>
        cases r with
        | nil => exact (habT hac).elim
        | cons _ _ => simp
    simpa [q] using hlen_p
  let T0 : G.Subgraph :=
    { verts := {a}
      Adj := fun _ _ ↦ False
      adj_sub := False.elim
      edge_vert := False.elim
      symm := ⟨fun _ _ ↦ False.elim⟩ }
  have hT0_tree : T0.coe.IsTree := by
    let _ : Nonempty T0.verts := ⟨⟨a, Set.mem_singleton a⟩⟩
    refine ⟨⟨fun x y ↦ ?_⟩, fun x r hr ↦ ?_⟩
    · have hEq : x = y := Subtype.ext ((Set.mem_singleton_iff.1 x.2).trans
        (Set.mem_singleton_iff.1 y.2).symm)
      rw [hEq]
    · cases r with
      | nil => exact (hr.ne_nil rfl).elim
      | cons h _ => exact h.elim
  have hq_disj : ∀ y ∈ q.support.tail, y ∉ T0.verts := by
    intro y hy hyT
    have hya : y = a := Set.mem_singleton_iff.1 hyT
    subst hya
    have hnodup := hq_path.support_nodup
    have hsup : q.support = y :: q.support.tail := by
      generalize hr : q = q'
      cases q' <;> rfl
    rw [hsup, List.nodup_cons] at hnodup
    exact hnodup.1 hy
  obtain ⟨T1, hT1_tree, hT1_verts, _, hT1_a, hT1_int, hT1_b⟩ :=
    exists_attachPathSubgraph hT0_tree (Set.mem_singleton a) q hq_path (by omega) hq_disj
  let _ : Fintype T0.verts := Fintype.ofFinite _
  let _ : Fintype T1.verts := Fintype.ofFinite _
  have ha1 : a ∈ T1.verts := hT1_verts ▸ Set.mem_union_left _ (Set.mem_singleton a)
  have hb1 : b ∈ T1.verts := hT1_verts ▸ Set.mem_union_right _ (SimpleGraph.Walk.end_mem_support q)
  have hdeg0_a : (openNeighborhood T0.coe ⟨a, Set.mem_singleton a⟩).card = 0 := by
    have hEq : openNeighborhood T0.coe ⟨a, Set.mem_singleton a⟩ = ∅ := by
      ext z; rw [mem_openNeighborhood]; simp [T0]
    rw [hEq]; simp
  have hdeg1_a : (openNeighborhood T1.coe ⟨a, ha1⟩).card = 1 := by
    have h := hT1_a ha1
    dsimp only at h
    omega
  have hdeg1_b : (openNeighborhood T1.coe ⟨b, hb1⟩).card = 1 := hT1_b hb1
  have hleaves_eq : treeLeaves T1.coe = {⟨a, ha1⟩, ⟨b, hb1⟩} := by
    ext x
    rw [mem_treeLeaves_iff_card, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hle
      by_cases hxa : x.1 = a
      · exact Or.inl (Subtype.ext hxa)
      · by_cases hxb : x.1 = b
        · exact Or.inr (Subtype.ext hxb)
        · exfalso
          have hx_in_q : x.1 ∈ q.support := by
            have hx' : x.1 ∈ T0.verts ∪ {y : V | y ∈ q.support} := hT1_verts ▸ x.2
            exact hx'.resolve_left (fun h ↦ hxa (Set.mem_singleton_iff.1 h))
          have hx_tail : x.1 ∈ q.support.tail := by
            have hsup : q.support = a :: q.support.tail := by
              generalize hr : q = q'; cases q' <;> rfl
            rw [hsup, List.mem_cons] at hx_in_q
            exact hx_in_q.resolve_left hxa
          have h2 : (openNeighborhood T1.coe x).card = 2 := hT1_int x.1 hx_tail hxb x.2
          omega
    · rintro (rfl | rfl)
      · omega
      · omega
  have hsub_leaves : subgraphLeaves T1 = 2 := by
    rw [subgraphLeaves_eq T1, numTreeLeaves_eq_card, hleaves_eq, Finset.card_pair]
    exact fun h ↦ habG.ne (congrArg Subtype.val h)
  obtain ⟨u, hu_tail, hub⟩ : ∃ u ∈ q.support.tail, u ≠ b := by
    generalize hr : q = q' at hq_len hq_path
    cases q' with
    | nil => simp at hq_len
    | @cons _ u _ _ r =>
      cases r with
      | nil => simp at hq_len
      | @cons _ d _ hud r' =>
        refine ⟨u, SimpleGraph.Walk.start_mem_support _, fun hub ↦ ?_⟩
        subst hub
        have hnodup := hq_path.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.2.1 (SimpleGraph.Walk.end_mem_support r')
  have hu1 : u ∈ T1.verts := hT1_verts ▸ Set.mem_union_right _ (List.mem_of_mem_tail hu_tail)
  have hu_int : (let _ : Fintype T1.verts := Fintype.ofFinite _;
      (⟨u, hu1⟩ : T1.verts) ∉ treeLeaves T1.coe) := by
    dsimp only
    intro hl
    have h2 : (openNeighborhood T1.coe ⟨u, hu1⟩).card = 2 := hT1_int u hu_tail hub hu1
    have hle : (openNeighborhood T1.coe ⟨u, hu1⟩).card ≤ 1 := mem_treeLeaves_iff_card.1 hl
    omega
  have hua : u ≠ a := fun h ↦ hq_disj u hu_tail (h ▸ Set.mem_singleton a)
  have hpaths : ∀ v w : T1.verts,
      let _ : Fintype T1.verts := Fintype.ofFinite _
      v ∈ treeLeaves T1.coe → w ∈ treeLeaves T1.coe → v ≠ w →
      ∃ r : G.Walk v.1 w.1, u ∉ r.support ∧
        ∀ z : T1.verts, z ∈ treeLeaves T1.coe → z ≠ v → z ≠ w → z.1 ∉ r.support := by
    intro v w
    dsimp only
    intro hv hw hvw
    have hv' : v = ⟨a, ha1⟩ ∨ v = ⟨b, hb1⟩ := by simpa [hleaves_eq] using hv
    have hw' : w = ⟨a, ha1⟩ ∨ w = ⟨b, hb1⟩ := by simpa [hleaves_eq] using hw
    have hno_other : ∀ z : T1.verts,
        (let _ : Fintype T1.verts := Fintype.ofFinite _; z ∈ treeLeaves T1.coe) →
        z ≠ v → z ≠ w → False := by
      intro z hz hzv hzw
      have hz' : z = ⟨a, ha1⟩ ∨ z = ⟨b, hb1⟩ := by simpa [hleaves_eq] using hz
      rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl <;>
        rcases hz' with rfl | rfl <;> first | exact hvw rfl | exact hzv rfl | exact hzw rfl
    rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact (hvw rfl).elim
    · refine ⟨SimpleGraph.Walk.cons habG SimpleGraph.Walk.nil, ?_,
        fun z hz hzv hzw _ ↦ hno_other z hz hzv hzw⟩
      simp [hua, hub]
    · refine ⟨SimpleGraph.Walk.cons habG.symm SimpleGraph.Walk.nil, ?_,
        fun z hz hzv hzw _ ↦ hno_other z hz hzv hzw⟩
      simp [hua, hub]
    · exact (hvw rfl).elim
  have hge := vcDim_conConcepts_ge_of_tree_leaf_paths T1 hT1_tree ⟨u, hu1⟩ hu_int hpaths
  omega

/-- Helper: attaching `2` new distinct vertices `y₁, y₂ ∉ T.verts` to the same leaf `z` of a
tree subgraph `T` achieving `subgraphLeaves T = maxLeafConnected G` is impossible. -/
private theorem not_two_outside_neighbors_of_leaf {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {T : G.Subgraph} (hT : T.coe.IsTree)
    (hmax : subgraphLeaves T = maxLeafConnected G)
    {z y₁ y₂ : V} (hz : z ∈ T.verts)
    (hzdeg : let _ : Fintype T.verts := Fintype.ofFinite _;
      (openNeighborhood T.coe ⟨z, hz⟩).card = 1)
    (hy₁ : y₁ ∉ T.verts) (hy₂ : y₂ ∉ T.verts) (hne : y₁ ≠ y₂)
    (hadj₁ : G.Adj z y₁) (hadj₂ : G.Adj z y₂) : False := by
  classical
  let T1 := addLeafSubgraph T hz hadj₁
  have hT1_tree : T1.coe.IsTree := isTree_addLeafSubgraph hT hz hy₁ hadj₁
  have hverts1 : T1.verts = insert y₁ T.verts := addLeafSubgraph_verts T hz hadj₁
  have hz1 : z ∈ T1.verts := hverts1 ▸ Set.mem_insert_of_mem y₁ hz
  have hy₂1 : y₂ ∉ T1.verts := fun h ↦ by
    rw [hverts1] at h
    rcases Set.mem_insert_iff.1 h with hEq | hT'
    · exact hne hEq.symm
    · exact hy₂ hT'
  let T2 := addLeafSubgraph T1 hz1 hadj₂
  have hT2_tree : T2.coe.IsTree := isTree_addLeafSubgraph hT1_tree hz1 hy₂1 hadj₂
  have hverts2 : T2.verts = insert y₂ (insert y₁ T.verts) := by
    rw [addLeafSubgraph_verts T1 hz1 hadj₂, hverts1]
  let _ : Fintype T.verts := Fintype.ofFinite _
  let _ : Fintype T2.verts := Fintype.ofFinite _
  have hT2_le : subgraphLeaves T2 ≤ maxLeafConnected G := by
    obtain ⟨Tstar, hle, hstar, _, hge, _⟩ :=
      exists_spanningTree_extending_tree_leaves_ge hG T2 hT2_tree
    exact hge.trans (numTreeLeaves_le_maxLeafConnected hle hstar)
  have hy₁2 : y₁ ∈ T2.verts := hverts2 ▸ Set.mem_insert_of_mem y₂ (Set.mem_insert y₁ T.verts)
  have hy₂2 : y₂ ∈ T2.verts := hverts2 ▸ Set.mem_insert y₂ _
  have hz2 : z ∈ T2.verts :=
    hverts2 ▸ Set.mem_insert_of_mem y₂ (Set.mem_insert_of_mem y₁ hz)
  have hdeg_y₁ : (openNeighborhood T2.coe ⟨y₁, hy₁2⟩).card ≤ 1 := by
    have hsub : openNeighborhood T2.coe ⟨y₁, hy₁2⟩ ⊆ {⟨z, hz2⟩} := by
      intro x hx
      rw [Finset.mem_singleton]
      have h1 := (addLeafSubgraph_adj T1 hz1 hadj₂).1 (mem_openNeighborhood.1 hx)
      rcases h1 with hT1adj | ⟨hEq, _⟩ | ⟨hEq, _⟩
      · have h2 := (addLeafSubgraph_adj T hz hadj₁).1 hT1adj
        rcases h2 with hTadj | ⟨hEq, _⟩ | ⟨_, hEq⟩
        · exact (hy₁ (T.edge_vert hTadj)).elim
        · change y₁ = z at hEq; exact (hy₁ (hEq ▸ hz)).elim
        · exact Subtype.ext hEq
      · change y₁ = z at hEq; exact (hy₁ (hEq ▸ hz)).elim
      · change y₁ = y₂ at hEq; exact (hne hEq).elim
    exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton _))
  have hdeg_y₂ : (openNeighborhood T2.coe ⟨y₂, hy₂2⟩).card ≤ 1 := by
    have hsub : openNeighborhood T2.coe ⟨y₂, hy₂2⟩ ⊆ {⟨z, hz2⟩} := by
      intro x hx
      rw [Finset.mem_singleton]
      have h1 := (addLeafSubgraph_adj T1 hz1 hadj₂).1 (mem_openNeighborhood.1 hx)
      rcases h1 with hT1adj | ⟨hEq, _⟩ | ⟨_, hEq⟩
      · exact (hy₂1 (T1.edge_vert hT1adj)).elim
      · change y₂ = z at hEq; exact (hy₂ (hEq ▸ hz)).elim
      · exact Subtype.ext hEq
    exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton _))
  let emb : T.verts ↪ T2.verts :=
    ⟨fun x ↦ ⟨x.1, hverts2 ▸ Set.mem_insert_of_mem y₂ (Set.mem_insert_of_mem y₁ x.2)⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hother_leaf : ∀ x : T.verts, x ∈ treeLeaves T.coe → x.1 ≠ z →
      emb x ∈ treeLeaves T2.coe := by
    intro x hxl hxz
    rw [mem_treeLeaves_iff_card] at hxl ⊢
    have hN : openNeighborhood T2.coe (emb x) ⊆ (openNeighborhood T.coe x).map emb := by
      intro w hw
      rw [Finset.mem_map]
      have h1 := (addLeafSubgraph_adj T1 hz1 hadj₂).1 (mem_openNeighborhood.1 hw)
      rcases h1 with hT1adj | ⟨hEq, _⟩ | ⟨hEq, _⟩
      · have h2 := (addLeafSubgraph_adj T hz hadj₁).1 hT1adj
        rcases h2 with hTadj | ⟨hEq, _⟩ | ⟨hEq, _⟩
        · exact ⟨⟨w.1, T.edge_vert (T.adj_symm hTadj)⟩, mem_openNeighborhood.2 hTadj,
            Subtype.ext rfl⟩
        · exact (hxz hEq).elim
        · exact (hy₁ (hEq ▸ x.2)).elim
      · exact (hxz hEq).elim
      · exact (hy₂ (hEq ▸ x.2)).elim
    exact ((Finset.card_le_card hN).trans (by rw [Finset.card_map])).trans hxl
  let rest : Finset T2.verts := ((treeLeaves T.coe).erase ⟨z, hz⟩).map emb
  have hsub_all : insert ⟨y₁, hy₁2⟩ (insert ⟨y₂, hy₂2⟩ rest) ⊆ treeLeaves T2.coe := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw1
    · exact mem_treeLeaves_iff_card.2 hdeg_y₁
    · rcases Finset.mem_insert.1 hw1 with rfl | hw2
      · exact mem_treeLeaves_iff_card.2 hdeg_y₂
      · rcases Finset.mem_map.1 hw2 with ⟨x, hx, rfl⟩
        exact hother_leaf x (Finset.mem_of_mem_erase hx)
          (fun h ↦ (Finset.mem_erase.1 hx).1 (Subtype.ext h))
  have hy₁_not : (⟨y₁, hy₁2⟩ : T2.verts) ∉ insert ⟨y₂, hy₂2⟩ rest := by
    intro h
    rcases Finset.mem_insert.1 h with h1 | h2
    · exact hne (congrArg Subtype.val h1)
    · rcases Finset.mem_map.1 h2 with ⟨x, _, hx⟩
      exact hy₁ ((Subtype.mk.inj hx) ▸ x.2)
  have hy₂_not : (⟨y₂, hy₂2⟩ : T2.verts) ∉ rest := by
    intro h
    rcases Finset.mem_map.1 h with ⟨x, _, hx⟩
    exact hy₂ ((Subtype.mk.inj hx) ▸ x.2)
  have hcard_all : (insert ⟨y₁, hy₁2⟩ (insert ⟨y₂, hy₂2⟩ rest)).card =
      ((treeLeaves T.coe).erase ⟨z, hz⟩).card + 2 := by
    rw [Finset.card_insert_of_notMem hy₁_not, Finset.card_insert_of_notMem hy₂_not]
    simp only [rest, Finset.card_map]
  have hz_leaf : (⟨z, hz⟩ : T.verts) ∈ treeLeaves T.coe := by
    rw [mem_treeLeaves_iff_card]
    dsimp only at hzdeg
    omega
  have her : ((treeLeaves T.coe).erase ⟨z, hz⟩).card + 1 = (treeLeaves T.coe).card := by
    rw [Finset.card_erase_of_mem hz_leaf]
    have := Finset.Nonempty.card_pos (⟨⟨z, hz⟩, hz_leaf⟩ : (treeLeaves T.coe).Nonempty)
    omega
  have hge := Finset.card_le_card hsub_all
  rw [subgraphLeaves_eq T, numTreeLeaves_eq_card] at hmax
  rw [subgraphLeaves_eq T2, numTreeLeaves_eq_card] at hT2_le
  omega

/-- Key Lemma 3.1: in a connected graph `G` with `3 ≤ maxLeafConnected G`,
`∀ v, 2 ≤ (openNeighborhood G v).card`, and `(conConcepts G).vcDim = maxLeafConnected G`,
no two members `X₁, X₂` of `ℱ = {X ∈ conConcepts G | X.Nonempty ∧ |N_G^o(X)| = ell}` satisfy
`Disjoint X₂ (setClosedNeighborhood G X₁)`. -/
theorem not_disjoint_closedNeighborhood_of_maxOpen {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hell3 : 3 ≤ maxLeafConnected G)
    (hmin_deg : ∀ v : V, 2 ≤ (openNeighborhood G v).card)
    (hvcd : (conConcepts G).vcDim = maxLeafConnected G)
    {X₁ X₂ : Finset V} (hX₁ : X₁ ∈ conConcepts G) (hX₁ne : X₁.Nonempty)
    (hX₁card : (setOpenNeighborhood G X₁).card = maxLeafConnected G)
    (hX₂ : X₂ ∈ conConcepts G) (hX₂ne : X₂.Nonempty)
    (hX₂card : (setOpenNeighborhood G X₂).card = maxLeafConnected G)
    (hdisj : Disjoint X₂ (setClosedNeighborhood G X₁)) : False := by
  classical
  let ell := maxLeafConnected G
  let L := setOpenNeighborhood G X₁
  have hLcard : L.card = ell := hX₁card
  obtain ⟨Y, hYmax, hX₂Y⟩ := exists_isMaximalOpponent_of_disjoint hX₁ hX₁ne hX₂ hX₂ne hdisj
  obtain ⟨hYcon, hYne, hYdisj⟩ := isMaximalOpponent_mem_conConcepts hYmax
  have hNY_ssub : setOpenNeighborhood G Y ⊂ L :=
    setOpenNeighborhood_maximalOpponent_ssubset_of_connected hG (le_of_eq hvcd) hYmax hX₁card
  have hNY_lt : (setOpenNeighborhood G Y).card < ell := by
    have := Finset.card_lt_card hNY_ssub
    omega
  obtain ⟨T, hTle, hTtree, hTleaves⟩ := exists_spanningTree_induce_closedNeighborhood hX₁ hX₁ne
  let _ : Fintype (setClosedNeighborhood G X₁ : Set V) := Fintype.ofFinite _
  let T₁ : G.Subgraph :=
    { verts := (setClosedNeighborhood G X₁ : Set V)
      Adj := fun u v ↦
        ∃ (hu : u ∈ setClosedNeighborhood G X₁) (hv : v ∈ setClosedNeighborhood G X₁),
          T.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := fun ⟨_, _, h⟩ ↦ hTle h
      edge_vert := fun ⟨hu, _, _⟩ ↦ hu
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩ }
  let eT : T₁.coe ≃g T :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ ⟨a.2, b.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩ }
  have hT₁_tree : T₁.coe.IsTree := (eT.isTree_iff).2 hTtree
  let _ : Fintype T₁.verts := Fintype.ofFinite _
  have hT₁_sub : L ⊆ (treeLeaves T₁.coe).image Subtype.val := by
    intro z hz
    obtain ⟨_, x, hxX, hxz⟩ := mem_setOpenNeighborhood.1 hz
    have hzN : z ∈ T₁.verts :=
      Finset.mem_coe.2 (mem_setClosedNeighborhood.2 (Or.inr ⟨x, hxX, hxz⟩))
    have hzlT : (⟨z, hzN⟩ : (setClosedNeighborhood G X₁ : Set V)) ∈ treeLeaves T :=
      hTleaves ⟨z, hzN⟩ hz
    refine Finset.mem_image.2 ⟨⟨z, hzN⟩, ?_, rfl⟩
    rw [mem_treeLeaves_iff_card] at hzlT ⊢
    have hN : openNeighborhood T₁.coe ⟨z, hzN⟩ = openNeighborhood T ⟨z, hzN⟩ := by
      ext w; rw [mem_openNeighborhood, mem_openNeighborhood]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hzN, w.2, h⟩⟩
    simpa [hN] using hzlT
  have hT₁_max : subgraphLeaves T₁ = ell := by
    apply le_antisymm
    · obtain ⟨Tstar, hle, hstar, _, hge, _⟩ :=
        exists_spanningTree_extending_tree_leaves_ge hG T₁ hT₁_tree
      exact hge.trans (numTreeLeaves_le_maxLeafConnected hle hstar)
    · rw [← hLcard, subgraphLeaves_eq T₁, numTreeLeaves_eq_card]
      exact (Finset.card_le_card hT₁_sub).trans Finset.card_image_le
  have hL_deg1 : ∀ z ∈ L, ∃ hz : z ∈ T₁.verts,
      (let _ : Fintype T₁.verts := Fintype.ofFinite _;
        (openNeighborhood T₁.coe ⟨z, hz⟩).card = 1) := by
    intro z hz
    obtain ⟨_, x, hxX, hxz⟩ := mem_setOpenNeighborhood.1 hz
    have hzN : z ∈ T₁.verts :=
      Finset.mem_coe.2 (mem_setClosedNeighborhood.2 (Or.inr ⟨x, hxX, hxz⟩))
    refine ⟨hzN, ?_⟩
    dsimp only
    have hzlT : (⟨z, hzN⟩ : (setClosedNeighborhood G X₁ : Set V)) ∈ treeLeaves T :=
      hTleaves ⟨z, hzN⟩ hz
    have hle1 : (openNeighborhood T₁.coe ⟨z, hzN⟩).card ≤ 1 := by
      rw [mem_treeLeaves_iff_card] at hzlT
      have hN : openNeighborhood T₁.coe ⟨z, hzN⟩ = openNeighborhood T ⟨z, hzN⟩ := by
        ext w; rw [mem_openNeighborhood, mem_openNeighborhood]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hzN, w.2, h⟩⟩
      simpa [hN] using hzlT
    have hge1 : 1 ≤ (openNeighborhood T₁.coe ⟨z, hzN⟩).card := by
      have hxN : x ∈ T₁.verts := Finset.mem_coe.2 (mem_setClosedNeighborhood.2 (Or.inl hxX))
      have hne : (⟨z, hzN⟩ : T₁.verts) ≠ ⟨x, hxN⟩ := fun h ↦ by
        have hzx : z = x := congrArg Subtype.val h
        exact (mem_setOpenNeighborhood.1 hz).1 (hzx ▸ hxX)
      obtain ⟨p⟩ := hT₁_tree.connected ⟨z, hzN⟩ ⟨x, hxN⟩
      cases p with
      | nil => exact (hne rfl).elim
      | @cons _ w _ hzw _ =>
        exact Finset.card_pos.2 ⟨w, mem_openNeighborhood.2 hzw⟩
    omega
  have hattach_Y : ∀ {z y : V}, z ∈ L → ∀ (q : G.Walk z y), q.IsPath → 1 ≤ q.length →
      (∀ t ∈ q.support.tail, t ∈ Y) →
      ∃ T' : G.Subgraph, T'.coe.IsTree ∧
        T'.verts = T₁.verts ∪ {t : V | t ∈ q.support} ∧
        subgraphLeaves T' = ell ∧
        ∀ hy : y ∈ T'.verts,
          (let _ : Fintype T'.verts := Fintype.ofFinite _;
            (openNeighborhood T'.coe ⟨y, hy⟩).card = 1) := by
    intro z y hzL q hq hqlen hqY
    obtain ⟨hz1, hzdeg⟩ := hL_deg1 z hzL
    have hqdisj : ∀ t ∈ q.support.tail, t ∉ T₁.verts := fun t ht ht1 ↦
      Finset.disjoint_left.1 hYdisj (hqY t ht) (Finset.mem_coe.1 ht1)
    obtain ⟨T', hT'_tree, hT'_verts, hT'_other, _, _, hT'_end⟩ :=
      exists_attachPathSubgraph hT₁_tree hz1 q hq hqlen hqdisj
    have hyT' : y ∈ T'.verts :=
      hT'_verts ▸ Set.mem_union_right _ (SimpleGraph.Walk.end_mem_support q)
    let _ : Fintype T'.verts := Fintype.ofFinite _
    let emb : T₁.verts ↪ T'.verts :=
      ⟨fun u ↦ ⟨u.1, hT'_verts ▸ Set.mem_union_left _ u.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hT'_ge : ell ≤ subgraphLeaves T' := by
      have hsub : insert ⟨y, hyT'⟩ (((treeLeaves T₁.coe).erase ⟨z, hz1⟩).map emb) ⊆
          treeLeaves T'.coe := by
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw'
        · rw [mem_treeLeaves_iff_card]
          have h1 : (openNeighborhood T'.coe ⟨y, hyT'⟩).card = 1 := hT'_end hyT'
          omega
        · rcases Finset.mem_map.1 hw' with ⟨u, hu, rfl⟩
          rw [mem_treeLeaves_iff_card]
          have huz : u.1 ≠ z := fun h ↦ (Finset.mem_erase.1 hu).1 (Subtype.ext h)
          have hEq : (openNeighborhood T'.coe (emb u)).card = (openNeighborhood T₁.coe u).card :=
            hT'_other u (emb u).2 huz
          have hule : (openNeighborhood T₁.coe u).card ≤ 1 :=
            mem_treeLeaves_iff_card.1 (Finset.mem_of_mem_erase hu)
          omega
      have hy_not : (⟨y, hyT'⟩ : T'.verts) ∉ ((treeLeaves T₁.coe).erase ⟨z, hz1⟩).map emb := by
        intro hmem
        rcases Finset.mem_map.1 hmem with ⟨u, _, huEq⟩
        have hy_tail : y ∈ q.support.tail := by
          generalize hr : q = q' at hqlen
          cases q' with
          | nil => simp at hqlen
          | cons _ r => exact SimpleGraph.Walk.end_mem_support r
        exact hqdisj y hy_tail ((Subtype.mk.inj huEq) ▸ u.2)
      have hcard_ins : (insert ⟨y, hyT'⟩ (((treeLeaves T₁.coe).erase ⟨z, hz1⟩).map emb)).card =
          (treeLeaves T₁.coe).card := by
        rw [Finset.card_insert_of_notMem hy_not, Finset.card_map]
        have hzleaf : (⟨z, hz1⟩ : T₁.verts) ∈ treeLeaves T₁.coe := by
          rw [mem_treeLeaves_iff_card]
          dsimp only at hzdeg
          omega
        rw [Finset.card_erase_of_mem hzleaf]
        have := Finset.Nonempty.card_pos (⟨⟨z, hz1⟩, hzleaf⟩ : (treeLeaves T₁.coe).Nonempty)
        omega
      rw [subgraphLeaves_eq T', numTreeLeaves_eq_card]
      rw [subgraphLeaves_eq T₁, numTreeLeaves_eq_card] at hT₁_max
      rw [← hT₁_max, ← hcard_ins]
      exact Finset.card_le_card hsub
    have hT'_le : subgraphLeaves T' ≤ ell := by
      obtain ⟨Tstar, hle, hstar, _, hge, _⟩ :=
        exists_spanningTree_extending_tree_leaves_ge hG T' hT'_tree
      exact hge.trans (numTreeLeaves_le_maxLeafConnected hle hstar)
    exact ⟨T', hT'_tree, hT'_verts, le_antisymm hT'_le hT'_ge, hT'_end⟩
  -- Property (i): every `z ∈ L` has at most `1` neighbor in `Y`.
  have hprop1 : ∀ z ∈ L, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, G.Adj z y₁ → G.Adj z y₂ → y₁ = y₂ := by
    intro z hzL y₁ hy₁ y₂ hy₂ hadj₁ hadj₂
    by_contra hne
    obtain ⟨hz1, hzdeg⟩ := hL_deg1 z hzL
    exact not_two_outside_neighbors_of_leaf hG hT₁_tree hT₁_max hz1 hzdeg
      (fun h ↦ Finset.disjoint_left.1 hYdisj hy₁ (Finset.mem_coe.1 h))
      (fun h ↦ Finset.disjoint_left.1 hYdisj hy₂ (Finset.mem_coe.1 h)) hne hadj₁ hadj₂
  -- Property (ii): every `y ∈ Y` adjacent to `z ∈ L` has at most `1` neighbor in `Y`.
  have hprop2 : ∀ y ∈ Y, (∃ z ∈ L, G.Adj z y) →
      (openNeighborhood G y ∩ Y).card ≤ 1 := by
    intro y hy ⟨z, hzL, hzy⟩
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    by_contra hne
    rcases Finset.mem_inter.1 hy₁ with ⟨hy₁N, hy₁Y⟩
    rcases Finset.mem_inter.1 hy₂ with ⟨hy₂N, hy₂Y⟩
    have hyy₁ : G.Adj y y₁ := mem_openNeighborhood.1 hy₁N
    have hyy₂ : G.Adj y y₂ := mem_openNeighborhood.1 hy₂N
    let q : G.Walk z y := SimpleGraph.Walk.cons hzy SimpleGraph.Walk.nil
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨SimpleGraph.Walk.IsPath.nil, by simp [hzy.ne]⟩
    have hq_Y : ∀ t ∈ q.support.tail, t ∈ Y := by
      intro t ht
      simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_singleton] at ht
      exact ht ▸ hy
    obtain ⟨T', hT'_tree, hT'_verts, hT'_max, hT'_end⟩ := hattach_Y hzL q hq_path (by simp [q]) hq_Y
    have hyT' : y ∈ T'.verts := hT'_verts ▸ Set.mem_union_right _ (by simp [q])
    have hy₁_not : y₁ ∉ T'.verts := by
      rw [hT'_verts]
      rintro (h1 | h2)
      · exact Finset.disjoint_left.1 hYdisj hy₁Y (Finset.mem_coe.1 h1)
      · simp only [Set.mem_ofPred_eq, q, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact Finset.disjoint_left.1 hYdisj hy₁Y (Finset.mem_coe.2 (hL_deg1 y₁ hzL).1)
        · exact hyy₁.ne rfl
    have hy₂_not : y₂ ∉ T'.verts := by
      rw [hT'_verts]
      rintro (h1 | h2)
      · exact Finset.disjoint_left.1 hYdisj hy₂Y (Finset.mem_coe.1 h1)
      · simp only [Set.mem_ofPred_eq, q, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact Finset.disjoint_left.1 hYdisj hy₂Y (Finset.mem_coe.2 (hL_deg1 y₂ hzL).1)
        · exact hyy₂.ne rfl
    exact not_two_outside_neighbors_of_leaf hG hT'_tree hT'_max hyT' (hT'_end hyT')
      hy₁_not hy₂_not hne hyy₁ hyy₂
  have hNY_ne : (setOpenNeighborhood G Y).Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hYne
    obtain ⟨x₀, hx₀⟩ := hX₁ne
    obtain ⟨p⟩ := hG y₀ x₀
    have hex : ∀ {a b : V} (r : G.Walk a b), a ∈ Y → b ∉ Y →
        ∃ u ∈ Y, ∃ w ∉ Y, G.Adj u w := by
      intro a b r
      induction r with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons a b d hab _ ih =>
        intro ha hd
        by_cases hb : b ∈ Y
        · exact ih hb hd
        · exact ⟨a, ha, b, hb, hab⟩
    have hx₀_not : x₀ ∉ Y := fun h ↦
      Finset.disjoint_left.1 hYdisj h (mem_setClosedNeighborhood.2 (Or.inl hx₀))
    obtain ⟨u, huY, w, hwY, huw⟩ := hex p hy₀ hx₀_not
    exact ⟨w, mem_setOpenNeighborhood.2 ⟨hwY, u, huY, huw⟩⟩
  -- Property (iii): every `y ∈ Y` has at most `2` neighbors in `Y`.
  have hprop3 : ∀ y ∈ Y, (openNeighborhood G y ∩ Y).card ≤ 2 := by
    intro y hy
    by_contra hgt
    have hge3 : 3 ≤ (openNeighborhood G y ∩ Y).card := by omega
    obtain ⟨z, hzNY⟩ := hNY_ne
    have hzL : z ∈ L := hNY_ssub.1 hzNY
    obtain ⟨_, y₀, hy₀Y, hy₀z⟩ := mem_setOpenNeighborhood.1 hzNY
    have hex_d : ∃ d : ℕ, ∃ r : (G.induce (Y : Set V)).Walk ⟨y₀, hy₀Y⟩ ⟨y, hy⟩, r.length = d := by
      obtain ⟨r⟩ := (mem_conConcepts.1 hYcon) ⟨y₀, hy₀Y⟩ ⟨y, hy⟩
      exact ⟨r.length, r, rfl⟩
    let d := Nat.find hex_d
    obtain ⟨r₀, hr₀_len⟩ := Nat.find_spec hex_d
    have hr₀_min : ∀ r : (G.induce (Y : Set V)).Walk ⟨y₀, hy₀Y⟩ ⟨y, hy⟩, d ≤ r.length :=
      fun r ↦ Nat.find_min' hex_d ⟨r, rfl⟩
    have hr₀_path : r₀.IsPath := by
      by_contra hnp
      obtain ⟨r', hr'⟩ := exists_shorter_walk_of_not_isPath r₀ hnp
      have := hr₀_min r'
      omega
    have hcard_inter_le1 :
        ((openNeighborhood G y ∩ Y).filter fun w ↦
          ∃ hw : w ∈ Y, (⟨w, hw⟩ : (Y : Set V)) ∈ r₀.support).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      obtain ⟨hw₁N, hw₁Y⟩ := Finset.mem_inter.1 (Finset.mem_filter.1 hw₁).1
      obtain ⟨hw₂N, hw₂Y⟩ := Finset.mem_inter.1 (Finset.mem_filter.1 hw₂).1
      obtain ⟨_, hw₁s⟩ := (Finset.mem_filter.1 hw₁).2
      obtain ⟨_, hw₂s⟩ := (Finset.mem_filter.1 hw₂).2
      have hpen : ∀ (w : (Y : Set V)) (hw : w ∈ r₀.support), G.Adj y w.1 →
          (r₀.dropUntil w hw).length = 1 := by
        intro w hw hadj
        have hcat := SimpleGraph.Walk.take_spec r₀ hw
        have hlen_sum : (r₀.takeUntil w hw).length + (r₀.dropUntil w hw).length = r₀.length := by
          rw [← SimpleGraph.Walk.length_append, hcat]
        let short : (G.induce (Y : Set V)).Walk ⟨y₀, hy₀Y⟩ ⟨y, hy⟩ :=
          (r₀.takeUntil w hw).concat (show (G.induce (Y : Set V)).Adj w ⟨y, hy⟩ from hadj.symm)
        have hshort_len : short.length = (r₀.takeUntil w hw).length + 1 := by simp [short]
        have hmin := hr₀_min short
        have hne_wy : w ≠ ⟨y, hy⟩ := fun h ↦ hadj.ne (congrArg Subtype.val h).symm
        have hpos : 1 ≤ (r₀.dropUntil w hw).length := by
          cases hdrop : r₀.dropUntil w hw with
          | nil => exact (hne_wy rfl).elim
          | cons _ _ => simp
        omega
      have h1 := hpen ⟨w₁, hw₁Y⟩ hw₁s (mem_openNeighborhood.1 hw₁N)
      have h2 := hpen ⟨w₂, hw₂Y⟩ hw₂s (mem_openNeighborhood.1 hw₂N)
      have hsnd : ∀ (w : (Y : Set V)) (hw : w ∈ r₀.support),
          (r₀.dropUntil w hw).length = 1 → w = r₀.reverse.snd := by
        intro w hw hlen1
        have hcat := SimpleGraph.Walk.take_spec r₀ hw
        cases hdrop : r₀.dropUntil w hw with
        | nil => rw [hdrop] at hlen1; simp at hlen1
        | @cons _ b _ hwb r' =>
          cases r' with
          | cons _ _ => rw [hdrop] at hlen1; simp at hlen1
          | nil =>
            have hrev : r₀.reverse =
                ((r₀.takeUntil w hw).append (r₀.dropUntil w hw)).reverse :=
              congrArg SimpleGraph.Walk.reverse hcat.symm
            rw [hdrop, SimpleGraph.Walk.reverse_append] at hrev
            simp only [SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.reverse_nil,
              SimpleGraph.Walk.nil_append, SimpleGraph.Walk.cons_append] at hrev
            rw [hrev, SimpleGraph.Walk.snd_cons]
      exact congrArg Subtype.val ((hsnd _ hw₁s h1).trans (hsnd _ hw₂s h2).symm)
    let rem : Finset V := (openNeighborhood G y ∩ Y).filter fun w ↦
      ¬ ∃ hw : w ∈ Y, (⟨w, hw⟩ : (Y : Set V)) ∈ r₀.support
    have hrem2 : 2 ≤ rem.card := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := openNeighborhood G y ∩ Y)
        (p := fun w ↦ ∃ hw : w ∈ Y, (⟨w, hw⟩ : (Y : Set V)) ∈ r₀.support)
      dsimp only [rem]
      omega
    obtain ⟨u₁, hu₁rem, u₂, hu₂rem, hu₁₂⟩ := Finset.one_lt_card.1 (by omega : 1 < rem.card)
    have hu₁Y : u₁ ∈ Y := (Finset.mem_inter.1 (Finset.mem_filter.1 hu₁rem).1).2
    have hu₂Y : u₂ ∈ Y := (Finset.mem_inter.1 (Finset.mem_filter.1 hu₂rem).1).2
    have hu₁adj : G.Adj y u₁ := mem_openNeighborhood.1
      (Finset.mem_inter.1 (Finset.mem_filter.1 hu₁rem).1).1
    have hu₂adj : G.Adj y u₂ := mem_openNeighborhood.1
      (Finset.mem_inter.1 (Finset.mem_filter.1 hu₂rem).1).1
    have hu₁_not_r : (⟨u₁, hu₁Y⟩ : (Y : Set V)) ∉ r₀.support := fun h ↦
      (Finset.mem_filter.1 hu₁rem).2 ⟨hu₁Y, h⟩
    have hu₂_not_r : (⟨u₂, hu₂Y⟩ : (Y : Set V)) ∉ r₀.support := fun h ↦
      (Finset.mem_filter.1 hu₂rem).2 ⟨hu₂Y, h⟩
    let q0 : G.Walk y₀ y := r₀.map (SimpleGraph.Embedding.induce (G := G) (Y : Set V)).toHom
    have hq0_path : q0.IsPath :=
      hr₀_path.map (SimpleGraph.Embedding.induce (G := G) (Y : Set V)).injective
    have hq0_mem : ∀ t : V,
        t ∈ q0.support ↔ ∃ ht : t ∈ Y, (⟨t, ht⟩ : (Y : Set V)) ∈ r₀.support := by
      intro t
      have hmap : ∀ {a b : (Y : Set V)} (r : (G.induce (Y : Set V)).Walk a b),
          t ∈ (r.map (SimpleGraph.Embedding.induce (G := G) (Y : Set V)).toHom).support ↔
            ∃ ht : t ∈ Y, (⟨t, ht⟩ : (Y : Set V)) ∈ r.support := by
        intro a b r
        induction r with
        | @nil a =>
          simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton]
          constructor
          · rintro rfl; exact ⟨Finset.mem_coe.1 a.2, rfl⟩
          · rintro ⟨_, hEq⟩; exact congrArg Subtype.val hEq
        | @cons a b d hab r' ih =>
          simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons]
          constructor
          · rintro (rfl | h)
            · exact ⟨Finset.mem_coe.1 a.2, Or.inl rfl⟩
            · obtain ⟨ht, h'⟩ := ih.1 h; exact ⟨ht, Or.inr h'⟩
          · rintro ⟨ht, hEq | h'⟩
            · exact Or.inl (congrArg Subtype.val hEq)
            · exact Or.inr (ih.2 ⟨ht, h'⟩)
      exact hmap r₀
    have hz_not_q0 : z ∉ q0.support := fun h ↦ by
      obtain ⟨hzY, _⟩ := (hq0_mem z).1 h
      exact (mem_setOpenNeighborhood.1 hzNY).1 hzY
    let q : G.Walk z y := SimpleGraph.Walk.cons hy₀z.symm q0
    have hq_path : q.IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hy₀z.symm q0).2 ⟨hq0_path, hz_not_q0⟩
    have hq_Y : ∀ t ∈ q.support.tail, t ∈ Y := fun t ht ↦ ((hq0_mem t).1 ht).1
    obtain ⟨T', hT'_tree, hT'_verts, hT'_max, hT'_end⟩ := hattach_Y hzL q hq_path (by simp [q]) hq_Y
    have hyT' : y ∈ T'.verts :=
      hT'_verts ▸ Set.mem_union_right _ (SimpleGraph.Walk.end_mem_support q)
    have hu_not_T' : ∀ {u : V} (huY : u ∈ Y), (⟨u, huY⟩ : (Y : Set V)) ∉ r₀.support →
        u ∉ T'.verts := by
      intro u huY hunot hmem
      rw [hT'_verts] at hmem
      rcases hmem with h1 | h2
      · exact Finset.disjoint_left.1 hYdisj huY (Finset.mem_coe.1 h1)
      · simp only [Set.mem_ofPred_eq, q, SimpleGraph.Walk.support_cons, List.mem_cons] at h2
        rcases h2 with rfl | hq'
        · exact (mem_setOpenNeighborhood.1 hzNY).1 huY
        · exact hunot ((hq0_mem u).1 hq').2
    exact not_two_outside_neighbors_of_leaf hG hT'_tree hT'_max hyT' (hT'_end hyT')
      (hu_not_T' hu₁Y hu₁_not_r) (hu_not_T' hu₂Y hu₂_not_r) hu₁₂ hu₁adj hu₂adj
  -- Finish using `H := G.induce (Y : Set V)`.
  by_cases hY1 : Y.card = 1
  · have hEq : X₂ = Y := Finset.eq_of_subset_of_card_le hX₂Y (by
      have := Finset.card_pos.2 hX₂ne; omega)
    rw [hEq] at hX₂card
    omega
  · have hYge2 : 2 ≤ Y.card := by have := Finset.card_pos.2 hYne; omega
    let H : SimpleGraph (Y : Set V) := G.induce (Y : Set V)
    let _ : Fintype (Y : Set V) := Fintype.ofFinite _
    have hcard_Y_coe : Fintype.card (Y : Set V) = Y.card := by convert Fintype.card_coe Y
    have hH_conn : H.Connected := by
      let _ : Nonempty (Y : Set V) := let ⟨y, hy⟩ := hYne; ⟨⟨y, hy⟩⟩
      exact ⟨fun a b ↦ (mem_conConcepts.1 hYcon) a b⟩
    have hdeg_eq : ∀ y : (Y : Set V), H.degree y = (openNeighborhood G y.1 ∩ Y).card := by
      intro y
      rw [← card_openNeighborhood]
      have hEq : (openNeighborhood H y).map ⟨Subtype.val, Subtype.val_injective⟩ =
          openNeighborhood G y.1 ∩ Y := by
        ext w
        rw [Finset.mem_map, Finset.mem_inter, mem_openNeighborhood]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have hadj : H.Adj y a := mem_openNeighborhood.1 ha
          exact ⟨hadj, Finset.mem_coe.1 a.2⟩
        · rintro ⟨hadj, hwY⟩
          exact ⟨⟨w, hwY⟩, mem_openNeighborhood.2 hadj, rfl⟩
      rw [← hEq, Finset.card_map]
    have hdeg_ge1 : ∀ y : (Y : Set V), 1 ≤ H.degree y := by
      intro y
      have hcard_sub : 2 ≤ Fintype.card (Y : Set V) := hcard_Y_coe.symm ▸ hYge2
      obtain ⟨z, hzy⟩ : ∃ z : (Y : Set V), z ≠ y := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset (Y : Set V)) ⊆ {y} := fun z _ ↦
          Finset.mem_singleton.2 (hall z)
        have hle := (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton y))
        rw [Finset.card_univ] at hle
        omega
      obtain ⟨p⟩ := hH_conn y z
      cases p with
      | nil => exact (hzy rfl).elim
      | @cons _ w _ hyw _ =>
        rw [← card_openNeighborhood]
        exact Finset.card_pos.2 ⟨w, mem_openNeighborhood.2 hyw⟩
    have hdeg_le2 : ∀ y : (Y : Set V), H.degree y ≤ 2 := fun y ↦ by
      rw [hdeg_eq]; exact hprop3 y.1 (Finset.mem_coe.1 y.2)
    let Y₁ : Finset (Y : Set V) := Finset.univ.filter fun y ↦ H.degree y = 1
    let Y₂ : Finset (Y : Set V) := Finset.univ.filter fun y ↦ H.degree y = 2
    have hY12_disj : Disjoint Y₁ Y₂ := by
      rw [Finset.disjoint_left]; intro y h1 h2
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    have hY12_union : Y₁ ∪ Y₂ = Finset.univ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, Y₁, Y₂, Finset.mem_filter, true_and]
      have := hdeg_ge1 y; have := hdeg_le2 y; omega
    have hcard_sum : Y₁.card + Y₂.card = Y.card := by
      rw [← Finset.card_union_of_disjoint hY12_disj, hY12_union, Finset.card_univ, hcard_Y_coe]
    have hsum_deg : ∑ y : (Y : Set V), H.degree y = Y₁.card + 2 * Y₂.card := by
      rw [← hY12_union, Finset.sum_union hY12_disj]
      have h1 : ∑ y ∈ Y₁, H.degree y = Y₁.card := by
        calc ∑ y ∈ Y₁, H.degree y = ∑ _ ∈ Y₁, (1 : ℕ) :=
              Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.1 hy).2
          _ = Y₁.card := by simp
      have h2 : ∑ y ∈ Y₂, H.degree y = 2 * Y₂.card := by
        calc ∑ y ∈ Y₂, H.degree y = ∑ _ ∈ Y₂, (2 : ℕ) :=
              Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.1 hy).2
          _ = 2 * Y₂.card := by simp [mul_comm]
      rw [h1, h2]
    obtain ⟨TH, hTHle, hTHtree⟩ := hH_conn.exists_isTree_le
    have hE_ge : Y.card - 1 ≤ H.edgeFinset.card := by
      have h1 : TH.edgeFinset.card ≤ H.edgeFinset.card :=
        Finset.card_le_card (SimpleGraph.edgeFinset_mono hTHle)
      have h2 := hTHtree.card_edgeFinset
      omega
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hY₁_ne : Y₁.Nonempty := by
      obtain ⟨z, hzNY⟩ := hNY_ne
      obtain ⟨_, y₀, hy₀Y, hy₀z⟩ := mem_setOpenNeighborhood.1 hzNY
      refine ⟨⟨y₀, hy₀Y⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      have hle := hprop2 y₀ hy₀Y ⟨z, hNY_ssub.1 hzNY, hy₀z.symm⟩
      have hge := hdeg_ge1 ⟨y₀, hy₀Y⟩
      rw [hdeg_eq] at hge ⊢
      dsimp only at hge ⊢
      omega
    have hY₁_card : Y₁.card = 2 := by
      have hpos := Finset.card_pos.2 hY₁_ne
      omega
    have hE_eq : H.edgeFinset.card = Y.card - 1 := by omega
    have hH_eq_TH : H = TH := by
      have hEqFin : TH.edgeFinset = H.edgeFinset :=
        Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hTHle) (by
          have h2 := hTHtree.card_edgeFinset
          omega)
      ext a b
      have hmem : s(a, b) ∈ TH.edgeFinset ↔ s(a, b) ∈ H.edgeFinset := by rw [hEqFin]
      simpa [SimpleGraph.mem_edgeFinset] using hmem.symm
    have hH_tree : H.IsTree := hH_eq_TH ▸ hTHtree
    have htreeLeaves_H : treeLeaves H = Y₁ := by
      ext y
      rw [mem_treeLeaves_iff_card, card_openNeighborhood]
      simp only [Y₁, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hdeg_ge1 y
      omega
    obtain ⟨y₀, y₁, hy₀₁, hY₁_pair⟩ := Finset.card_eq_two.1 hY₁_card
    have hy₀_mem : y₀ ∈ Y₁ := hY₁_pair.symm ▸ Finset.mem_insert_self y₀ {y₁}
    have hy₁_mem : y₁ ∈ Y₁ :=
      hY₁_pair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    have hy₀_deg : H.degree y₀ = 1 := (Finset.mem_filter.1 hy₀_mem).2
    have hy₁_deg : H.degree y₁ = 1 := (Finset.mem_filter.1 hy₁_mem).2
    have hno_out : ∀ y : (Y : Set V), y ≠ y₀ → y ≠ y₁ →
        ∀ z : V, G.Adj y.1 z → z ∈ Y := by
      intro y hy0 hy1 z hyz
      by_contra hzY
      have hzNY : z ∈ setOpenNeighborhood G Y :=
        mem_setOpenNeighborhood.2 ⟨hzY, y.1, Finset.mem_coe.1 y.2, hyz⟩
      have hle := hprop2 y.1 (Finset.mem_coe.1 y.2) ⟨z, hNY_ssub.1 hzNY, hyz.symm⟩
      have hy_in_Y₁ : y ∈ Y₁ := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have hge := hdeg_ge1 y
        rw [hdeg_eq] at hge ⊢
        omega
      rw [hY₁_pair] at hy_in_Y₁
      rcases Finset.mem_insert.1 hy_in_Y₁ with rfl | h2
      · exact hy0 rfl
      · exact hy1 (Finset.mem_singleton.1 h2)
    let A₀ : Finset V := openNeighborhood G y₀.1 ∩ L
    let A₁ : Finset V := openNeighborhood G y₁.1 ∩ L
    have hA_ge1 : ∀ (y : (Y : Set V)), H.degree y = 1 →
        1 ≤ (openNeighborhood G y.1 ∩ L).card := by
      intro y hydeg
      have hsub : openNeighborhood G y.1 ⊆ (openNeighborhood G y.1 ∩ Y) ∪
          (openNeighborhood G y.1 ∩ L) := by
        intro z hz
        rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
        by_cases hzY : z ∈ Y
        · exact Or.inl ⟨hz, hzY⟩
        · exact Or.inr ⟨hz, hNY_ssub.1 (mem_setOpenNeighborhood.2
            ⟨hzY, y.1, Finset.mem_coe.1 y.2, mem_openNeighborhood.1 hz⟩)⟩
      have h2 := hmin_deg y.1
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [← hdeg_eq y, hydeg] at hle
      omega
    have hA₀_ge1 : 1 ≤ A₀.card := hA_ge1 y₀ hy₀_deg
    have hA₁_ge1 : 1 ≤ A₁.card := hA_ge1 y₁ hy₁_deg
    have hA_disj : Disjoint A₀ A₁ := by
      rw [Finset.disjoint_left]
      intro z hz₀ hz₁
      have hEq := hprop1 z (Finset.mem_inter.1 hz₀).2 y₀.1 (Finset.mem_coe.1 y₀.2)
        y₁.1 (Finset.mem_coe.1 y₁.2)
        (mem_openNeighborhood.1 (Finset.mem_inter.1 hz₀).1).symm
        (mem_openNeighborhood.1 (Finset.mem_inter.1 hz₁).1).symm
      exact hy₀₁ (Subtype.ext hEq)
    have hA_sub_NY : A₀ ∪ A₁ ⊆ setOpenNeighborhood G Y := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz0 | hz1
      · rcases Finset.mem_inter.1 hz0 with ⟨hN, hL⟩
        exact mem_setOpenNeighborhood.2 ⟨fun h ↦ Finset.disjoint_left.1 hYdisj h
          (mem_setClosedNeighborhood.2 (Or.inr (mem_setOpenNeighborhood.1 hL).2)),
          y₀.1, Finset.mem_coe.1 y₀.2, mem_openNeighborhood.1 hN⟩
      · rcases Finset.mem_inter.1 hz1 with ⟨hN, hL⟩
        exact mem_setOpenNeighborhood.2 ⟨fun h ↦ Finset.disjoint_left.1 hYdisj h
          (mem_setClosedNeighborhood.2 (Or.inr (mem_setOpenNeighborhood.1 hL).2)),
          y₁.1, Finset.mem_coe.1 y₁.2, mem_openNeighborhood.1 hN⟩
    have hA_sum : A₀.card + A₁.card ≤ ell - 1 := by
      rw [← Finset.card_union_of_disjoint hA_disj]
      have := Finset.card_le_card hA_sub_NY
      omega
    have hA₀_le : A₀.card ≤ ell - 2 := by omega
    have hA₁_le : A₁.card ≤ ell - 2 := by omega
    let X₂' : Finset (Y : Set V) := Finset.univ.filter fun u ↦ u.1 ∈ X₂
    have hX₂'con : X₂' ∈ conConcepts H := by
      rw [mem_conConcepts]
      intro a b
      have ha : a.1.1 ∈ X₂ := (Finset.mem_filter.1 (Finset.mem_coe.1 a.2)).2
      have hb : b.1.1 ∈ X₂ := (Finset.mem_filter.1 (Finset.mem_coe.1 b.2)).2
      obtain ⟨p⟩ := (mem_conConcepts.1 hX₂) ⟨a.1.1, ha⟩ ⟨b.1.1, hb⟩
      have hlift : ∀ {u w : (X₂ : Set V)}, (G.induce (X₂ : Set V)).Walk u w →
          (H.induce (X₂' : Set (Y : Set V))).Walk
            ⟨⟨u.1, hX₂Y u.2⟩,
              Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, u.2⟩)⟩
            ⟨⟨w.1, hX₂Y w.2⟩,
              Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, w.2⟩)⟩ := by
        intro u w q
        induction q with
        | nil => exact SimpleGraph.Walk.nil
        | @cons u v w huv _ ih =>
          exact SimpleGraph.Walk.cons
            (show (H.induce (X₂' : Set (Y : Set V))).Adj
              ⟨⟨u.1, hX₂Y u.2⟩,
                Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, u.2⟩)⟩
              ⟨⟨v.1, hX₂Y v.2⟩,
                Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, v.2⟩)⟩
              from huv) ih
      exact ⟨hlift p⟩
    have hNY_cap_le1 : ∀ ystar ∈ X₂', H.degree ystar = 1 →
        (setOpenNeighborhood G X₂ ∩ Y).card ≤ 1 := by
      intro ystar hystar hydeg
      let HX : SimpleGraph (X₂' : Set (Y : Set V)) := H.induce (X₂' : Set (Y : Set V))
      let _ : Fintype (X₂' : Set (Y : Set V)) := Fintype.ofFinite _
      let Tsub : H.Subgraph :=
        { verts := (X₂' : Set (Y : Set V))
          Adj := fun a b ↦ a ∈ X₂' ∧ b ∈ X₂' ∧ H.Adj a b
          adj_sub := fun h ↦ h.2.2
          edge_vert := fun h ↦ h.1
          symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩ }
      have hTsub_conn : Tsub.coe.Connected := by
        let _ : Nonempty Tsub.verts := ⟨⟨ystar, hystar⟩⟩
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨p⟩ := (mem_conConcepts.1 hX₂'con) a b
        have hlift : ∀ {u w : (X₂' : Set (Y : Set V))}, HX.Walk u w → Tsub.coe.Walk u w := by
          intro u w q
          induction q with
          | nil => exact SimpleGraph.Walk.nil
          | @cons u v w huv _ ih =>
            exact SimpleGraph.Walk.cons
              (show Tsub.coe.Adj u v from ⟨Finset.mem_coe.1 u.2, Finset.mem_coe.1 v.2, huv⟩) ih
        exact ⟨hlift p⟩
      have hTsub_tree : Tsub.coe.IsTree :=
        isTree_of_connected_subgraph_of_isTree hH_tree Tsub hTsub_conn
      let _ : Fintype Tsub.verts := Fintype.ofFinite _
      have hsum_in : ∑ x : Tsub.verts, Tsub.coe.degree x = 2 * (X₂'.card - 1) := by
        rw [Tsub.coe.sum_degrees_eq_twice_card_edges]
        have hE := hTsub_tree.card_edgeFinset
        have hC : Fintype.card Tsub.verts = X₂'.card := by convert Fintype.card_coe X₂'
        omega
      have hsum_H : ∑ x ∈ X₂', H.degree x ≤ 2 * X₂'.card - 1 := by
        have hsplit : ∑ x ∈ X₂', H.degree x = H.degree ystar + ∑ x ∈ X₂'.erase ystar, H.degree x :=
          (Finset.add_sum_erase X₂' (fun x ↦ H.degree x) hystar).symm
        have hrest : ∑ x ∈ X₂'.erase ystar, H.degree x ≤ 2 * (X₂'.erase ystar).card := by
          calc ∑ x ∈ X₂'.erase ystar, H.degree x ≤ ∑ _ ∈ X₂'.erase ystar, (2 : ℕ) :=
                Finset.sum_le_sum fun x _ ↦ hdeg_le2 x
            _ = 2 * (X₂'.erase ystar).card := by simp [mul_comm]
        have her : (X₂'.erase ystar).card = X₂'.card - 1 := Finset.card_erase_of_mem hystar
        have hpos : 1 ≤ X₂'.card := Finset.card_pos.2 ⟨ystar, hystar⟩
        omega
      have hdeg_split : ∀ x : Tsub.verts,
          H.degree x.1 = Tsub.coe.degree x +
            ((openNeighborhood H x.1).filter fun w ↦ w ∉ X₂').card := by
        intro x
        have hin : Tsub.coe.degree x = ((openNeighborhood H x.1).filter fun w ↦ w ∈ X₂').card := by
          rw [← card_openNeighborhood]
          have hEq : (openNeighborhood Tsub.coe x).map ⟨Subtype.val, Subtype.val_injective⟩ =
              (openNeighborhood H x.1).filter fun w ↦ w ∈ X₂' := by
            ext w
            rw [Finset.mem_map, Finset.mem_filter, mem_openNeighborhood]
            constructor
            · rintro ⟨a, ha, rfl⟩
              have hadj : Tsub.coe.Adj x a := mem_openNeighborhood.1 ha
              exact ⟨hadj.2.2, Finset.mem_coe.1 a.2⟩
            · rintro ⟨hadj, hwX⟩
              exact ⟨⟨w, hwX⟩, mem_openNeighborhood.2 ⟨Finset.mem_coe.1 x.2, hwX, hadj⟩, rfl⟩
          rw [← hEq, Finset.card_map]
        rw [← card_openNeighborhood, hin]
        exact (Finset.card_filter_add_card_filter_not (s := openNeighborhood H x.1)
          (p := fun w ↦ w ∈ X₂')).symm
      have hsum_out : ∑ x : Tsub.verts,
          ((openNeighborhood H x.1).filter fun w ↦ w ∉ X₂').card ≤ 1 := by
        have h1 : ∑ x : Tsub.verts, H.degree x.1 =
            (∑ x : Tsub.verts, Tsub.coe.degree x) +
            ∑ x : Tsub.verts, ((openNeighborhood H x.1).filter fun w ↦ w ∉ X₂').card := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ hdeg_split x
        have h2 : ∑ x : Tsub.verts, H.degree x.1 = ∑ x ∈ X₂', H.degree x :=
          Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_coe.1 x.2)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        have hpos : 1 ≤ X₂'.card := Finset.card_pos.2 ⟨ystar, hystar⟩
        omega
      have hsub_biUnion : setOpenNeighborhood G X₂ ∩ Y ⊆
          (Finset.univ : Finset Tsub.verts).biUnion fun x ↦
            ((openNeighborhood H x.1).filter fun w ↦ w ∉ X₂').image Subtype.val := by
        intro z hz
        rcases Finset.mem_inter.1 hz with ⟨hzN, hzY⟩
        obtain ⟨hzX₂, x, hxX₂, hxz⟩ := mem_setOpenNeighborhood.1 hzN
        have hxY : x ∈ Y := hX₂Y hxX₂
        have hxX₂' : (⟨x, hxY⟩ : (Y : Set V)) ∈ X₂' :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hxX₂⟩
        refine Finset.mem_biUnion.2 ⟨⟨⟨x, hxY⟩, hxX₂'⟩, Finset.mem_univ _, ?_⟩
        refine Finset.mem_image.2 ⟨⟨z, hzY⟩, Finset.mem_filter.2
          ⟨mem_openNeighborhood.2 hxz, fun h ↦ hzX₂ (Finset.mem_filter.1 h).2⟩, rfl⟩
      calc (setOpenNeighborhood G X₂ ∩ Y).card
          ≤ ((Finset.univ : Finset Tsub.verts).biUnion fun x ↦
              ((openNeighborhood H x.1).filter fun w ↦ w ∉ X₂').image Subtype.val).card :=
            Finset.card_le_card hsub_biUnion
        _ ≤ ∑ x : Tsub.verts,
              (((openNeighborhood H x.1).filter fun w ↦ w ∉ X₂').image Subtype.val).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ x : Tsub.verts, ((openNeighborhood H x.1).filter fun w ↦ w ∉ X₂').card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ ≤ 1 := hsum_out
    by_cases h0 : y₀ ∈ X₂'
    · by_cases h1 : y₁ ∈ X₂'
      · have hEqY : X₂ = Y := by
          apply Finset.Subset.antisymm hX₂Y
          intro y hyY
          have hmem : (⟨y, hyY⟩ : (Y : Set V)) ∈ X₂' := by
            have hTtop : (⊤ : H.Subgraph).coe.Connected := by
              let eTop : (⊤ : H.Subgraph).coe ≃g H :=
                { toFun := Subtype.val
                  invFun := fun a ↦ ⟨a, Set.mem_univ a⟩
                  left_inv := fun ⟨_, _⟩ ↦ rfl
                  right_inv := fun _ ↦ rfl
                  map_rel_iff' := Iff.rfl }
              exact (eTop.connected_iff).2 hH_conn
            have hleaves_sub : ∀ u : (⊤ : H.Subgraph).verts,
                let _ : Fintype (⊤ : H.Subgraph).verts := Fintype.ofFinite _
                u ∈ treeLeaves (⊤ : H.Subgraph).coe → u.1 ∈ X₂' := by
              intro u
              dsimp only
              intro hul
              have huH : u.1 ∈ treeLeaves H := by
                let _ : Fintype (⊤ : H.Subgraph).verts := Fintype.ofFinite _
                rw [mem_treeLeaves_iff_card] at hul ⊢
                let eTop : (⊤ : H.Subgraph).coe ≃g H :=
                  { toFun := Subtype.val
                    invFun := fun a ↦ ⟨a, Set.mem_univ a⟩
                    left_inv := fun ⟨_, _⟩ ↦ rfl
                    right_inv := fun _ ↦ rfl
                    map_rel_iff' := Iff.rfl }
                have hN : (openNeighborhood (⊤ : H.Subgraph).coe u).map eTop.toEquiv.toEmbedding =
                    openNeighborhood H u.1 := by
                  ext w
                  rw [Finset.mem_map, mem_openNeighborhood]
                  refine ⟨fun ⟨a, ha, hEq⟩ ↦ ?_,
                    fun h ↦ ⟨⟨w, Set.mem_univ w⟩, mem_openNeighborhood.2 h, rfl⟩⟩
                  have hadj : (⊤ : H.Subgraph).coe.Adj u a := mem_openNeighborhood.1 ha
                  exact hEq ▸ hadj
                rw [← hN, Finset.card_map]
                exact hul
              rw [htreeLeaves_H, hY₁_pair] at huH
              rcases Finset.mem_insert.1 huH with hEq | hEq
              · exact hEq ▸ h0
              · exact (Finset.mem_singleton.1 hEq) ▸ h1
            exact verts_subset_of_leaves_subset_of_isTree hH_tree (⊤ : H.Subgraph) hTtop
              hX₂'con hleaves_sub ⟨⟨y, hyY⟩, Set.mem_univ _⟩
          exact (Finset.mem_filter.1 hmem).2
        rw [hEqY] at hX₂card
        omega
      · have hsub : setOpenNeighborhood G X₂ ⊆ (setOpenNeighborhood G X₂ ∩ Y) ∪ A₀ := by
          intro z hz
          rw [Finset.mem_union, Finset.mem_inter]
          by_cases hzY : z ∈ Y
          · exact Or.inl ⟨hz, hzY⟩
          · right
            obtain ⟨_, x, hxX₂, hxz⟩ := mem_setOpenNeighborhood.1 hz
            have hxY : x ∈ Y := hX₂Y hxX₂
            have hxX₂' : (⟨x, hxY⟩ : (Y : Set V)) ∈ X₂' :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hxX₂⟩
            have hxy0 : (⟨x, hxY⟩ : (Y : Set V)) = y₀ := by
              by_contra hne0
              have hne1 : (⟨x, hxY⟩ : (Y : Set V)) ≠ y₁ := fun h ↦ h1 (h ▸ hxX₂')
              exact hzY (hno_out ⟨x, hxY⟩ hne0 hne1 z hxz)
            refine Finset.mem_inter.2 ⟨mem_openNeighborhood.2 (hxy0 ▸ hxz),
              hNY_ssub.1 (mem_setOpenNeighborhood.2 ⟨hzY, x, hxY, hxz⟩)⟩
        have hle1 := hNY_cap_le1 y₀ h0 hy₀_deg
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
    · by_cases h1 : y₁ ∈ X₂'
      · have hsub : setOpenNeighborhood G X₂ ⊆ (setOpenNeighborhood G X₂ ∩ Y) ∪ A₁ := by
          intro z hz
          rw [Finset.mem_union, Finset.mem_inter]
          by_cases hzY : z ∈ Y
          · exact Or.inl ⟨hz, hzY⟩
          · right
            obtain ⟨_, x, hxX₂, hxz⟩ := mem_setOpenNeighborhood.1 hz
            have hxY : x ∈ Y := hX₂Y hxX₂
            have hxX₂' : (⟨x, hxY⟩ : (Y : Set V)) ∈ X₂' :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hxX₂⟩
            have hxy1 : (⟨x, hxY⟩ : (Y : Set V)) = y₁ := by
              by_contra hne1
              have hne0 : (⟨x, hxY⟩ : (Y : Set V)) ≠ y₀ := fun h ↦ h0 (h ▸ hxX₂')
              exact hzY (hno_out ⟨x, hxY⟩ hne0 hne1 z hxz)
            refine Finset.mem_inter.2 ⟨mem_openNeighborhood.2 (hxy1 ▸ hxz),
              hNY_ssub.1 (mem_setOpenNeighborhood.2 ⟨hzY, x, hxY, hxz⟩)⟩
        have hle1 := hNY_cap_le1 y₁ h1 hy₁_deg
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      · have hsub : setOpenNeighborhood G X₂ ⊆ (setOpenNeighborhood H X₂').image Subtype.val := by
          intro z hz
          obtain ⟨hzX₂, x, hxX₂, hxz⟩ := mem_setOpenNeighborhood.1 hz
          have hxY : x ∈ Y := hX₂Y hxX₂
          have hxX₂' : (⟨x, hxY⟩ : (Y : Set V)) ∈ X₂' :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hxX₂⟩
          have hzY : z ∈ Y := hno_out ⟨x, hxY⟩ (fun h ↦ h0 (h ▸ hxX₂'))
            (fun h ↦ h1 (h ▸ hxX₂')) z hxz
          refine Finset.mem_image.2 ⟨⟨z, hzY⟩, mem_setOpenNeighborhood.2 ?_, rfl⟩
          exact ⟨fun h ↦ hzX₂ (Finset.mem_filter.1 h).2, ⟨x, hxY⟩, hxX₂', hxz⟩
        have hle2 : (setOpenNeighborhood H X₂').card ≤ 2 := by
          have h1 := card_setOpenNeighborhood_le_maxLeafConnected hH_conn hX₂'con
          rw [maxLeafConnected_of_isTree hH_tree, numTreeLeaves_eq_card, htreeLeaves_H, hY₁_card]
            at h1
          exact h1
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        omega

/-- Key Lemma 3.2: in Case 3 (`3 ≤ ell`, `δ(G) ≥ 2`, `vcDim = ell`), the family
`ℱ = {X ∈ conConcepts G | X.Nonempty ∧ |N_G^o(X)| = ell}` has a hitting set `D₀` of size `≤ ell`. -/
theorem exists_hittingSet_maxOpen {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hell3 : 3 ≤ maxLeafConnected G)
    (hmin_deg : ∀ v : V, 2 ≤ (openNeighborhood G v).card)
    (hvcd : (conConcepts G).vcDim = maxLeafConnected G) :
    ∃ D₀ : Finset V, D₀.card ≤ maxLeafConnected G ∧
      ∀ X ∈ conConcepts G, X.Nonempty → (setOpenNeighborhood G X).card = maxLeafConnected G →
        (X ∩ D₀).Nonempty := by
  classical
  let ell := maxLeafConnected G
  let F : Finset (Finset V) := (conConcepts G).filter fun X ↦
    X.Nonempty ∧ (setOpenNeighborhood G X).card = ell
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · refine ⟨∅, by simp, fun X hX hXne hXcard ↦ ?_⟩
    have hmem : X ∈ F := Finset.mem_filter.2 ⟨hX, hXne, hXcard⟩
    rw [hFe] at hmem
    exact (Finset.notMem_empty X hmem).elim
  · obtain ⟨X₀, hX₀F, hX₀min⟩ := Finset.exists_min_image F Finset.card hFne
    rcases Finset.mem_filter.1 hX₀F with ⟨hX₀con, hX₀ne, hX₀card⟩
    obtain ⟨u, huX₀⟩ := hX₀ne
    have hX₀ne' : X₀.Nonempty := ⟨u, huX₀⟩
    let L := setOpenNeighborhood G X₀
    have hLcard : L.card = ell := hX₀card
    by_cases hex : ∃ z ∈ L, ∀ X ∈ F, (X ∩ insert u (L.erase z)).Nonempty
    · obtain ⟨z, hzL, hhit⟩ := hex
      refine ⟨insert u (L.erase z), ?_, fun X hX hXne hXcard ↦
        hhit X (Finset.mem_filter.2 ⟨hX, hXne, hXcard⟩)⟩
      have hcard_er : (L.erase z).card = ell - 1 := by
        rw [Finset.card_erase_of_mem hzL]; omega
      exact (Finset.card_insert_le _ _).trans (by omega)
    · exfalso
      push Not at hex
      have hchoice : ∀ z : V, z ∈ L →
          ∃ X ∈ F, Disjoint X (insert u (L.erase z)) := fun z hz ↦ by
        obtain ⟨X, hXF, hne⟩ := hex z hz
        exact ⟨X, hXF, Finset.disjoint_iff_inter_eq_empty.2 hne⟩
      let Xf : V → Finset V := fun z ↦
        if h : z ∈ L then (hchoice z h).choose else ∅
      have hXf_F : ∀ z ∈ L, Xf z ∈ F := fun z hz ↦ by
        simp only [Xf, hz, ↓reduceDIte]; exact (hchoice z hz).choose_spec.1
      have hXf_disj : ∀ z ∈ L, Disjoint (Xf z) (insert u (L.erase z)) := fun z hz ↦ by
        simp only [Xf, hz, ↓reduceDIte]; exact (hchoice z hz).choose_spec.2
      have hz_in_Xf : ∀ z ∈ L, z ∈ Xf z := by
        intro z hzL
        by_contra hznot
        have hdisjL : Disjoint (Xf z) L := by
          rw [Finset.disjoint_left]
          intro y hyX hyL
          by_cases hyz : y = z
          · exact hznot (hyz ▸ hyX)
          · exact Finset.disjoint_left.1 (hXf_disj z hzL) hyX
              (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hyz, hyL⟩))
        rcases Finset.mem_filter.1 (hXf_F z hzL) with ⟨hXz_con, hXz_ne, hXz_card⟩
        have hnot_disj : ¬ Disjoint (Xf z) (setClosedNeighborhood G X₀) :=
          not_disjoint_closedNeighborhood_of_maxOpen hG hell3 hmin_deg hvcd
            hX₀con hX₀ne' hX₀card hXz_con hXz_ne hXz_card
        rw [Finset.not_disjoint_iff] at hnot_disj
        obtain ⟨x, hxXz, hxN⟩ := hnot_disj
        have hxX₀ : x ∈ X₀ := by
          rcases mem_setClosedNeighborhood.1 hxN with hx | ⟨a, haX₀, hax⟩
          · exact hx
          · by_contra hxnot
            exact Finset.disjoint_left.1 hdisjL hxXz
              (mem_setOpenNeighborhood.2 ⟨hxnot, a, haX₀, hax⟩)
        have hsub : Xf z ⊆ X₀ :=
          subset_of_isConnectedSet_of_disjoint_setOpenNeighborhood (mem_conConcepts.1 hXz_con)
            hxX₀ hxXz hdisjL
        have hu_not : u ∉ Xf z := fun h ↦
          Finset.disjoint_left.1 (hXf_disj z hzL) h (Finset.mem_insert_self u _)
        have hssub : Xf z ⊂ X₀ :=
          Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun hEq ↦ hu_not (hEq ▸ huX₀)⟩
        have hlt := Finset.card_lt_card hssub
        have hmin := hX₀min (Xf z) (hXf_F z hzL)
        omega
      have hu_not_L : u ∉ L := fun h ↦ (mem_setOpenNeighborhood.1 h).1 huX₀
      have hshat : (conConcepts G).Shatters (insert u L) := by
        intro A hA
        by_cases huA : u ∈ A
        · let C : Finset V := X₀ ∪ (A.erase u)
          have hCcon : C ∈ conConcepts G := by
            rw [mem_conConcepts]
            have hto_u : ∀ x : (C : Set V), (G.induce (C : Set V)).Reachable x
                ⟨u, Finset.mem_coe.2 (Finset.mem_union_left _ huX₀)⟩ := by
              intro x
              rcases Finset.mem_union.1 (Finset.mem_coe.1 x.2) with hx0 | hxA
              · obtain ⟨p⟩ := (mem_conConcepts.1 hX₀con) ⟨x.1, hx0⟩ ⟨u, huX₀⟩
                have hlift : ∀ {a b : (X₀ : Set V)}, (G.induce (X₀ : Set V)).Walk a b →
                    (G.induce (C : Set V)).Walk
                      ⟨a.1, Finset.mem_coe.2 (Finset.mem_union_left _ a.2)⟩
                      ⟨b.1, Finset.mem_coe.2 (Finset.mem_union_left _ b.2)⟩ := by
                  intro a b q
                  induction q with
                  | nil => exact SimpleGraph.Walk.nil
                  | @cons a b d hab _ ih =>
                    exact SimpleGraph.Walk.cons
                      (show (G.induce (C : Set V)).Adj
                        ⟨a.1, Finset.mem_coe.2 (Finset.mem_union_left _ a.2)⟩
                        ⟨b.1, Finset.mem_coe.2 (Finset.mem_union_left _ b.2)⟩ from hab) ih
                exact ⟨hlift p⟩
              · have hxL : x.1 ∈ L :=
                  (Finset.mem_insert.1 (hA (Finset.mem_of_mem_erase hxA))).resolve_left
                    (Finset.ne_of_mem_erase hxA)
                obtain ⟨_, y, hyX₀, hyx⟩ := mem_setOpenNeighborhood.1 hxL
                have hxy : (G.induce (C : Set V)).Reachable x
                    ⟨y, Finset.mem_coe.2 (Finset.mem_union_left _ hyX₀)⟩ :=
                  SimpleGraph.Adj.reachable hyx.symm
                obtain ⟨p⟩ := (mem_conConcepts.1 hX₀con) ⟨y, hyX₀⟩ ⟨u, huX₀⟩
                have hlift : ∀ {a b : (X₀ : Set V)}, (G.induce (X₀ : Set V)).Walk a b →
                    (G.induce (C : Set V)).Walk
                      ⟨a.1, Finset.mem_coe.2 (Finset.mem_union_left _ a.2)⟩
                      ⟨b.1, Finset.mem_coe.2 (Finset.mem_union_left _ b.2)⟩ := by
                  intro a b q
                  induction q with
                  | nil => exact SimpleGraph.Walk.nil
                  | @cons a b d hab _ ih =>
                    exact SimpleGraph.Walk.cons
                      (show (G.induce (C : Set V)).Adj
                        ⟨a.1, Finset.mem_coe.2 (Finset.mem_union_left _ a.2)⟩
                        ⟨b.1, Finset.mem_coe.2 (Finset.mem_union_left _ b.2)⟩ from hab) ih
                exact hxy.trans ⟨hlift p⟩
            exact fun a b ↦ (hto_u a).trans (hto_u b).symm
          refine ⟨C, hCcon, ?_⟩
          ext x
          simp only [C, Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | hxL, hx0 | ⟨_, hxA⟩⟩
            · exact huA
            · exact hxA
            · exact ((mem_setOpenNeighborhood.1 hxL).1 hx0).elim
            · exact hxA
          · intro hxA
            by_cases hxu : x = u
            · subst hxu; exact ⟨Or.inl rfl, Or.inl huX₀⟩
            · exact ⟨Finset.mem_insert.1 (hA hxA), Or.inr ⟨hxu, hxA⟩⟩
        · rcases A.eq_empty_or_nonempty with rfl | hAne
          · exact ⟨∅, empty_mem_conConcepts G, by simp⟩
          · have hAL : A ⊆ L := fun z hz ↦
              (Finset.mem_insert.1 (hA hz)).resolve_left (fun h ↦ huA (h ▸ hz))
            let C : Finset V := A.biUnion Xf
            have hCcon : C ∈ conConcepts G := by
              rw [mem_conConcepts]
              intro a b
              obtain ⟨za, hzaA, haX⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 a.2)
              obtain ⟨zb, hzbA, hbX⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 b.2)
              rcases Finset.mem_filter.1 (hXf_F za (hAL hzaA)) with ⟨hXa_con, hXa_ne, hXa_card⟩
              rcases Finset.mem_filter.1 (hXf_F zb (hAL hzbA)) with ⟨hXb_con, hXb_ne, hXb_card⟩
              have hnot_disj : ¬ Disjoint (Xf zb) (setClosedNeighborhood G (Xf za)) :=
                not_disjoint_closedNeighborhood_of_maxOpen hG hell3 hmin_deg hvcd
                  hXa_con hXa_ne hXa_card hXb_con hXb_ne hXb_card
              rw [Finset.not_disjoint_iff] at hnot_disj
              obtain ⟨w, hwXb, hwNa⟩ := hnot_disj
              have hlift_sub : ∀ {S : Finset V}, S ∈ conConcepts G → ∀ (hSC : S ⊆ C)
                  {x y : V} (hx : x ∈ S) (hy : y ∈ S),
                  (G.induce (C : Set V)).Reachable ⟨x, Finset.mem_coe.2 (hSC hx)⟩
                    ⟨y, Finset.mem_coe.2 (hSC hy)⟩ := by
                intro S hS hSC x y hx hy
                obtain ⟨p⟩ := (mem_conConcepts.1 hS) ⟨x, hx⟩ ⟨y, hy⟩
                have hl : ∀ {u' v' : (S : Set V)}, (G.induce (S : Set V)).Walk u' v' →
                    (G.induce (C : Set V)).Walk
                      ⟨u'.1, Finset.mem_coe.2 (hSC u'.2)⟩
                      ⟨v'.1, Finset.mem_coe.2 (hSC v'.2)⟩ := by
                  intro u' v' q
                  induction q with
                  | nil => exact SimpleGraph.Walk.nil
                  | @cons u' v' w' huv _ ih =>
                    exact SimpleGraph.Walk.cons
                      (show (G.induce (C : Set V)).Adj
                        ⟨u'.1, Finset.mem_coe.2 (hSC u'.2)⟩
                        ⟨v'.1, Finset.mem_coe.2 (hSC v'.2)⟩ from huv) ih
                exact ⟨hl p⟩
              have hXaC : Xf za ⊆ C := Finset.subset_biUnion_of_mem Xf hzaA
              have hXbC : Xf zb ⊆ C := Finset.subset_biUnion_of_mem Xf hzbA
              rcases mem_setClosedNeighborhood.1 hwNa with hwXa | ⟨t, htXa, htw⟩
              · exact (hlift_sub hXa_con hXaC haX hwXa).trans (hlift_sub hXb_con hXbC hwXb hbX)
              · exact ((hlift_sub hXa_con hXaC haX htXa).trans
                  (SimpleGraph.Adj.reachable (show (G.induce (C : Set V)).Adj
                    ⟨t, Finset.mem_coe.2 (hXaC htXa)⟩ ⟨w, Finset.mem_coe.2 (hXbC hwXb)⟩ from
                      htw))).trans (hlift_sub hXb_con hXbC hwXb hbX)
            refine ⟨C, hCcon, ?_⟩
            ext x
            simp only [C, Finset.mem_inter, Finset.mem_insert, Finset.mem_biUnion]
            constructor
            · rintro ⟨hx1 | hxL, z, hzA, hxXz⟩
              · exact (Finset.disjoint_left.1 (hXf_disj z (hAL hzA)) hxXz
                  (hx1.symm ▸ Finset.mem_insert_self u _)).elim
              · by_cases hxz : x = z
                · exact hxz ▸ hzA
                · exact (Finset.disjoint_left.1 (hXf_disj z (hAL hzA)) hxXz
                    (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxz, hxL⟩))).elim
            · intro hxA
              exact ⟨Or.inr (hAL hxA), x, hxA, hz_in_Xf x (hAL hxA)⟩
      have hge := hshat.card_le_vcDim
      rw [Finset.card_insert_of_notMem hu_not_L, hLcard] at hge
      omega

end ConnectedMaxOpen

end Papers.arxiv_2502_09453
