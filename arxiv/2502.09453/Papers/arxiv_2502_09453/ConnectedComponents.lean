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

public import Papers.arxiv_2502_09453.TeachingModels
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Embedding Invariance, Tree Leaf Bounds, and Connected Components

Provides the embedding invariance of `vcDim`, `rtd`, `numTreeLeaves`, and `maxLeafConnected`,
fundamental tree leaf-count bounds, and Remark `rem:components` (Eqs. `eq:components`,
`eq:components-vcd`, and the repaired `eq:components-rtd` with `+ 1`) of `arXiv:2502.09453`.
-/

public section

namespace Papers.arxiv_2502_09453

section EmbeddingInvariance

variable {X Y : Type*}

/-- Pushing a concept class along an injection `f : X ↪ Y` preserves `Finset.vcDim`. -/
theorem vcDim_image_map [DecidableEq X] [DecidableEq Y] (f : X ↪ Y) (C : Finset (Finset X)) :
    (C.image (Finset.map f)).vcDim = C.vcDim := by
  apply le_antisymm
  · rw [vcDim_le_iff]
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | _
    · simp
    · obtain ⟨D, hD, hSD⟩ := hS.exists_superset
      rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
      let S₀ : Finset X := c.filter fun x ↦ f x ∈ S
      have hS_eq : S₀.map f = S := by
        ext y
        rw [Finset.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.1 hx).2
        · intro hyS
          rcases Finset.mem_map.1 (hSD hyS) with ⟨x, hxc, rfl⟩
          exact ⟨x, Finset.mem_filter.2 ⟨hxc, hyS⟩, rfl⟩
      have hshat : C.Shatters S₀ := by
        intro t ht
        have htm : t.map f ⊆ S := by
          rw [← hS_eq]
          exact Finset.map_subset_map.2 ht
        obtain ⟨D', hD', hSD'⟩ := hS htm
        rcases Finset.mem_image.1 hD' with ⟨c', hc', rfl⟩
        refine ⟨c', hc', ?_⟩
        ext x
        have hiff : f x ∈ S ∩ c'.map f ↔ f x ∈ t.map f := by rw [hSD']
        rw [← hS_eq] at hiff
        simpa [Finset.mem_inter, Finset.mem_map] using hiff
      rw [← hS_eq, Finset.card_map]
      exact hshat.card_le_vcDim
  · rw [vcDim_le_iff]
    intro S₀ hS₀
    have hshat : (C.image (Finset.map f)).Shatters (S₀.map f) := by
      intro t ht
      let t₀ : Finset X := S₀.filter fun x ↦ f x ∈ t
      have ht_eq : t₀.map f = t := by
        ext y
        rw [Finset.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.1 hx).2
        · intro hyt
          rcases Finset.mem_map.1 (ht hyt) with ⟨x, hxS, rfl⟩
          exact ⟨x, Finset.mem_filter.2 ⟨hxS, hyt⟩, rfl⟩
      obtain ⟨c, hc, hS₀c⟩ := hS₀ (Finset.filter_subset (fun x ↦ f x ∈ t) S₀)
      refine ⟨c.map f, Finset.mem_image_of_mem _ hc, ?_⟩
      rw [← ht_eq]
      ext y
      simp only [Finset.mem_inter, Finset.mem_map]
      constructor
      · rintro ⟨⟨x, hxS, rfl⟩, ⟨x', hx'c, hfx⟩⟩
        have hxx : x' = x := f.injective hfx
        rw [hxx] at hx'c
        have hxt : x ∈ t₀ := by
          have hmem : x ∈ S₀ ∩ c := Finset.mem_inter.2 ⟨hxS, hx'c⟩
          rw [hS₀c] at hmem
          exact hmem
        exact ⟨x, hxt, rfl⟩
      · rintro ⟨x, hxt, rfl⟩
        have hmem : x ∈ S₀ ∩ c := hS₀c.symm ▸ hxt
        exact ⟨⟨x, (Finset.mem_inter.1 hmem).1, rfl⟩, ⟨x, (Finset.mem_inter.1 hmem).2, rfl⟩⟩
    simpa [Finset.card_map] using hshat.card_le_vcDim

/-- Pushing a concept class along an injection `f : X ↪ Y` preserves `tdConcept`. -/
theorem tdConcept_image_map [DecidableEq Y] (f : X ↪ Y)
    (C : Finset (Finset X)) (c : Finset X) :
    tdConcept (C.image (Finset.map f)) (c.map f) = tdConcept C c := by
  classical
  apply le_antisymm
  · obtain ⟨D, hD, hcard⟩ := exists_isTeachingSet_card_eq_tdConcept C c
    have hD' : IsTeachingSet (C.image (Finset.map f)) (c.map f) (D.map f) := by
      intro c' hc' hne
      rcases Finset.mem_image.1 hc' with ⟨c₀, hc₀, rfl⟩
      have hne₀ : c₀ ≠ c := fun h ↦ hne (h ▸ rfl)
      obtain ⟨x, hxD, hdiff⟩ := hD c₀ hc₀ hne₀
      refine ⟨f x, Finset.mem_map_of_mem f hxD, ?_⟩
      simpa [Finset.mem_map] using hdiff
    exact (tdConcept_le_card hD').trans (by simpa [Finset.card_map] using hcard.le)
  · obtain ⟨D', hD', hcard'⟩ :=
      exists_isTeachingSet_card_eq_tdConcept (C.image (Finset.map f)) (c.map f)
    let D : Finset X := (c ∪ C.biUnion id).filter fun x ↦ f x ∈ D'
    have hD : IsTeachingSet C c D := by
      intro c₀ hc₀ hne₀
      have hne' : c₀.map f ≠ c.map f := fun h ↦ hne₀ (Finset.map_injective f h)
      obtain ⟨y, hyD', hdiff⟩ := hD' (c₀.map f) (Finset.mem_image_of_mem _ hc₀) hne'
      have hmem_union : ∃ x ∈ c ∪ C.biUnion id, f x = y := by
        by_cases hyc : y ∈ c.map f
        · rcases Finset.mem_map.1 hyc with ⟨x, hxc, rfl⟩
          exact ⟨x, Finset.mem_union_left _ hxc, rfl⟩
        · have hyc₀ : y ∈ c₀.map f := by
            by_contra hyc₀
            exact hdiff (propext ⟨fun h ↦ (hyc h).elim, fun h ↦ (hyc₀ h).elim⟩)
          rcases Finset.mem_map.1 hyc₀ with ⟨x, hxc₀, rfl⟩
          exact ⟨x, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c₀, hc₀, hxc₀⟩), rfl⟩
      rcases hmem_union with ⟨x, hxU, rfl⟩
      refine ⟨x, Finset.mem_filter.2 ⟨hxU, hyD'⟩, ?_⟩
      simpa [Finset.mem_map] using hdiff
    have hDcard : D.card ≤ D'.card := by
      have hsub : D.map f ⊆ D' := by
        intro y hy
        rcases Finset.mem_map.1 hy with ⟨x, hxD, rfl⟩
        exact (Finset.mem_filter.1 hxD).2
      simpa [Finset.card_map] using Finset.card_le_card hsub
    exact (tdConcept_le_card hD).trans (hDcard.trans hcard'.le)

/-- Pushing a concept class along an injection `f : X ↪ Y` preserves `tdMin`. -/
theorem tdMin_image_map [DecidableEq Y] (f : X ↪ Y) (C : Finset (Finset X)) :
    tdMin (C.image (Finset.map f)) = tdMin C := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [tdMin_empty]
  · have hCi : (C.image (Finset.map f)).Nonempty := hC.image _
    apply le_antisymm
    · rw [tdMin_le_iff hCi]
      obtain ⟨c, hc, hce⟩ := exists_mem_tdConcept_eq_tdMin hC
      exact ⟨c.map f, Finset.mem_image_of_mem _ hc, ((tdConcept_image_map f C c).trans hce).le⟩
    · rw [le_tdMin_iff hCi]
      intro d hd
      rcases Finset.mem_image.1 hd with ⟨c, hc, rfl⟩
      rw [tdConcept_image_map]
      exact tdMin_le_tdConcept hc

/-- Pushing a concept class along an injection `f : X ↪ Y` preserves `rtd`. -/
theorem rtd_image_map [DecidableEq Y] (f : X ↪ Y) (C : Finset (Finset X)) :
    rtd (C.image (Finset.map f)) = rtd C := by
  classical
  apply le_antisymm
  · refine rtd_le_of_forall_subset_tdMin_le fun D₀ hD₀ _ ↦ ?_
    let C₀ : Finset (Finset X) := C.filter fun c ↦ c.map f ∈ D₀
    have hD₀_eq : C₀.image (Finset.map f) = D₀ := by
      ext d
      rw [Finset.mem_image]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact (Finset.mem_filter.1 hc).2
      · intro hd
        rcases Finset.mem_image.1 (hD₀ hd) with ⟨c, hc, rfl⟩
        exact ⟨c, Finset.mem_filter.2 ⟨hc, hd⟩, rfl⟩
    rw [← hD₀_eq, tdMin_image_map]
    exact tdMin_le_rtd_of_subset (Finset.filter_subset _ C)
  · refine rtd_le_of_forall_subset_tdMin_le fun C₀ hC₀ _ ↦ ?_
    rw [← tdMin_image_map f C₀]
    exact tdMin_le_rtd_of_subset (Finset.image_subset_image hC₀)

end EmbeddingInvariance

section GraphConnectivityHelpers

variable {V : Type*} [Fintype V]

/-- Separating lemma: if `C` is a connected vertex set in `G` meeting `X` and disjoint from
$N_G^o(X)$, then $C \subseteq X$. -/
theorem subset_of_isConnectedSet_of_disjoint_setOpenNeighborhood {G : SimpleGraph V}
    {X C : Finset V} (hC : IsConnectedSet G C) {u : V} (huX : u ∈ X) (huC : u ∈ C)
    (hdisj : Disjoint C (setOpenNeighborhood G X)) : C ⊆ X := by
  intro y hyC
  have hreach : (G.induce (C : Set V)).Reachable ⟨u, huC⟩ ⟨y, hyC⟩ := hC ⟨u, huC⟩ ⟨y, hyC⟩
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : (C : Set V)} (q : (G.induce (C : Set V)).Walk a b),
      a.1 ∈ X → b.1 ∈ X := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro haX
      apply ih
      by_contra hbX
      have hb_open : b.1 ∈ setOpenNeighborhood G X :=
        mem_setOpenNeighborhood.2 ⟨hbX, a.1, haX, hab⟩
      exact Finset.disjoint_left.1 hdisj b.2 hb_open
  exact hwalk p huX

/-- No vertex of degree at most `1` belongs to the support of any cycle in a simple graph. -/
theorem notMem_support_cycle_of_card_openNeighborhood_le_one {W : Type*} [Fintype W]
    {H : SimpleGraph W} {u v : W} {p : H.Walk u u} (hp : p.IsCycle)
    (hv : (openNeighborhood H v).card ≤ 1) : v ∉ p.support := by
  classical
  intro hvmem
  let q := p.rotate v hvmem
  have hq : q.IsCycle := hp.rotate hvmem
  have hlen : 3 ≤ q.length := hq.three_le_length
  cases hqeq : q with
  | nil => rw [hqeq] at hlen; simp at hlen
  | @cons _ w _ hvw r =>
    rw [hqeq] at hlen hq
    have hrlen : 2 ≤ r.length := by simpa using hlen
    have hr_rev : r.reverse.length = r.length := SimpleGraph.Walk.length_reverse r
    cases hrev : r.reverse with
    | nil =>
      rw [hrev] at hr_rev
      simp at hr_rev
      omega
    | @cons _ w' _ hvw' r' =>
      have hw_mem : w ∈ openNeighborhood H v := mem_openNeighborhood.2 hvw
      have hw'_mem : w' ∈ openNeighborhood H v := mem_openNeighborhood.2 hvw'
      have hww' : w = w' := Finset.card_le_one.1 hv w hw_mem w' hw'_mem
      have hlast_edge : s(v, w') ∈ r.edges := by
        have hmem : s(v, w') ∈ r.reverse.edges := by
          rw [hrev]
          exact List.mem_cons_self
        rw [SimpleGraph.Walk.edges_reverse] at hmem
        exact List.mem_reverse.1 hmem
      have hnodup : (SimpleGraph.Walk.cons hvw r).edges.Nodup := hq.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      exact hnodup.1 (hww' ▸ hlast_edge)

/-- Graph isomorphisms preserve `treeLeaves` cardinality (`numTreeLeaves`). -/
theorem numTreeLeaves_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    numTreeLeaves G₁ = numTreeLeaves G₂ := by
  classical
  rw [numTreeLeaves_eq_card, numTreeLeaves_eq_card]
  have hmap : (treeLeaves G₁).map e.toEquiv.toEmbedding = treeLeaves G₂ := by
    ext y
    rw [Finset.mem_map, mem_treeLeaves_iff_card]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hN : (openNeighborhood G₁ x).map e.toEquiv.toEmbedding = openNeighborhood G₂ (e x) := by
        ext z
        rw [Finset.mem_map, mem_openNeighborhood]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact e.map_rel_iff.2 (mem_openNeighborhood.1 hw)
        · intro hadj
          refine ⟨e.symm z, mem_openNeighborhood.2 ?_, e.apply_symm_apply z⟩
          have : G₂.Adj (e x) (e (e.symm z)) := by simpa using hadj
          exact e.map_rel_iff.1 this
      change (openNeighborhood G₂ (e x)).card ≤ 1
      rw [← hN, Finset.card_map]
      exact mem_treeLeaves_iff_card.1 hx
    · intro hy
      refine ⟨e.symm y, mem_treeLeaves_iff_card.2 ?_, e.apply_symm_apply y⟩
      have hN : (openNeighborhood G₁ (e.symm y)).map e.toEquiv.toEmbedding =
          openNeighborhood G₂ y := by
        ext z
        rw [Finset.mem_map, mem_openNeighborhood]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have := e.map_rel_iff.2 (mem_openNeighborhood.1 hw)
          simpa using this
        · intro hadj
          refine ⟨e.symm z, mem_openNeighborhood.2 ?_, e.apply_symm_apply z⟩
          have : G₂.Adj (e (e.symm y)) (e (e.symm z)) := by simpa using hadj
          exact e.map_rel_iff.1 this
      rw [← Finset.card_map e.toEquiv.toEmbedding, hN]
      exact hy
  rw [← hmap, Finset.card_map]

private theorem maxLeafConnected_le_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : H₁ ≃g H₂) :
    maxLeafConnected H₁ ≤ maxLeafConnected H₂ := by
  rw [maxLeafConnected_le_iff]
  intro T hTH hT
  let T₂ : SimpleGraph W₂ := T.map f.toEquiv.toEmbedding
  let eT : T ≃g T₂ :=
    { toEquiv := f.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [T₂, SimpleGraph.map_adj]
        constructor
        · rintro ⟨a', b', hab', ha', hb'⟩
          have ha : a' = a := f.injective ha'
          have hb : b' = b := f.injective hb'
          subst ha; subst hb
          exact hab'
        · intro hab
          exact ⟨a, b, hab, rfl, rfl⟩ }
  have hT₂_le : T₂ ≤ H₂ := by
    intro x y hxy
    rcases (SimpleGraph.map_adj _ _ x y).1 hxy with ⟨a, b, hab, rfl, rfl⟩
    exact f.map_rel_iff.2 (hTH hab)
  have hT₂_tree : T₂.IsTree := (eT.isTree_iff).1 hT
  rw [numTreeLeaves_congr eT]
  exact numTreeLeaves_le_maxLeafConnected hT₂_le hT₂_tree

/-- Graph isomorphisms preserve `maxLeafConnected`. -/
theorem maxLeafConnected_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    maxLeafConnected G₁ = maxLeafConnected G₂ :=
  le_antisymm (maxLeafConnected_le_of_iso e) (maxLeafConnected_le_of_iso e.symm)

/-- For a connected graph `G`, $\ell(G) = \max_c \ell(G_c)$ (`maxLeafParam G`) coincides with
`maxLeafConnected G`. -/
theorem maxLeafParam_eq_maxLeafConnected_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    maxLeafParam G = maxLeafConnected G := by
  classical
  let _ : Nonempty V := hG.nonempty
  obtain ⟨v₀⟩ := hG.nonempty
  let c₀ : G.ConnectedComponent := G.connectedComponentMk v₀
  have hsupp_univ : ∀ v : V, v ∈ c₀.supp := fun v ↦ by
    change G.connectedComponentMk v = G.connectedComponentMk v₀
    exact SimpleGraph.ConnectedComponent.eq.2 (hG v v₀)
  let e : c₀.toSimpleGraph ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, hsupp_univ v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ SimpleGraph.ConnectedComponent.toSimpleGraph_adj c₀ a.2 b.2 }
  apply le_antisymm
  · rw [maxLeafParam_le_iff]
    intro c
    have hceq : c = c₀ := by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      have h1 : G.connectedComponentMk v = c := hv
      rw [← h1]
      exact SimpleGraph.ConnectedComponent.eq.2 (hG v v₀)
    subst hceq
    rw [maxLeafConnected_congr_fintype (inst₂ := Fintype.ofFinite c₀.supp)]
    let _ : Fintype c₀.supp := Fintype.ofFinite c₀.supp
    exact (maxLeafConnected_congr e).le
  · let _ : Fintype c₀.supp := Fintype.ofFinite c₀.supp
    rw [← maxLeafConnected_congr e]
    exact maxLeafConnected_component_le_maxLeafParam c₀

/-- Every finite tree has at least one leaf. -/
theorem one_le_numTreeLeaves_of_isTree {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) : 1 ≤ numTreeLeaves T := by
  classical
  rw [numTreeLeaves_eq_card]
  have hne : Nonempty W := hT.connected.nonempty
  by_cases h1 : Fintype.card W ≤ 1
  · obtain ⟨v⟩ := hne
    have hle1 : (openNeighborhood T v).card ≤ 1 := by
      have : (openNeighborhood T v).card ≤ Fintype.card W := Finset.card_le_univ _
      omega
    exact Finset.card_pos.2 ⟨v, mem_treeLeaves_iff_card.2 hle1⟩
  · have hsum : ∑ v : W, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
    have hedge : T.edgeFinset.card + 1 = Fintype.card W := hT.card_edgeFinset
    by_contra hlt
    have hall : ∀ v : W, 2 ≤ T.degree v := by
      intro v
      by_contra hv
      have hvle : (openNeighborhood T v).card ≤ 1 := by
        rw [card_openNeighborhood]; omega
      have hpos : 1 ≤ (treeLeaves T).card :=
        Finset.card_pos.2 ⟨v, mem_treeLeaves_iff_card.2 hvle⟩
      omega
    have hsum_ge : 2 * Fintype.card W ≤ ∑ v : W, T.degree v := by
      calc 2 * Fintype.card W = ∑ _ : W, (2 : ℕ) := by simp [mul_comm]
        _ ≤ ∑ v : W, T.degree v := Finset.sum_le_sum fun v _ ↦ hall v
    omega

/-- Every finite tree with at least `2` vertices has at least `2` leaves. -/
theorem two_le_numTreeLeaves_of_isTree {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W) : 2 ≤ numTreeLeaves T := by
  classical
  have hsum : ∑ v : W, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hedge : T.edgeFinset.card + 1 = Fintype.card W := hT.card_edgeFinset
  have hdeg_pos : ∀ v : W, 1 ≤ T.degree v := by
    intro v
    obtain ⟨w, hvw⟩ : ∃ w : W, w ≠ v := by
      by_contra h
      push Not at h
      have : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.2 fun a b ↦ (h a).trans (h b).symm
      omega
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact (hvw rfl).elim
    | @cons _ u _ hvu _ =>
      rw [← card_openNeighborhood]
      exact Finset.card_pos.2 ⟨u, mem_openNeighborhood.2 hvu⟩
  have hsplit : ∑ v : W, T.degree v =
      (∑ v ∈ treeLeaves T, T.degree v) + (∑ v ∈ Finset.univ \ treeLeaves T, T.degree v) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1
    ext v
    simp
  have h1 : (treeLeaves T).card ≤ ∑ v ∈ treeLeaves T, T.degree v := by
    calc (treeLeaves T).card = ∑ _ ∈ treeLeaves T, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ treeLeaves T, T.degree v := Finset.sum_le_sum fun v _ ↦ hdeg_pos v
  have h2 : 2 * (Finset.univ \ treeLeaves T).card ≤
      ∑ v ∈ Finset.univ \ treeLeaves T, T.degree v := by
    calc 2 * (Finset.univ \ treeLeaves T).card =
          ∑ _ ∈ Finset.univ \ treeLeaves T, (2 : ℕ) := by simp [mul_comm]
      _ ≤ ∑ v ∈ Finset.univ \ treeLeaves T, T.degree v := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hnl : v ∉ treeLeaves T := (Finset.mem_sdiff.1 hv).2
        rw [mem_treeLeaves_iff_card, card_openNeighborhood] at hnl
        omega
  have hpart : (treeLeaves T).card + (Finset.univ \ treeLeaves T).card = Fintype.card W := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have := Finset.card_le_univ (treeLeaves T)
    omega
  rw [numTreeLeaves_eq_card]
  omega

/-- Every finite tree with at least `3` vertices has at least one interior vertex (non-leaf). -/
theorem exists_interior_of_isTree {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card W) : ∃ u : W, u ∉ treeLeaves T := by
  classical
  have hsum : ∑ v : W, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hedge : T.edgeFinset.card + 1 = Fintype.card W := hT.card_edgeFinset
  by_contra hno
  push Not at hno
  have hle : ∑ v : W, T.degree v ≤ Fintype.card W := by
    calc ∑ v : W, T.degree v ≤ ∑ _ : W, (1 : ℕ) :=
          Finset.sum_le_sum fun v _ ↦ by
            rw [← card_openNeighborhood]
            exact mem_treeLeaves_iff_card.1 (hno v)
      _ = Fintype.card W := by simp
  omega

end GraphConnectivityHelpers

section RemarkComponents

variable {V : Type*} [Fintype V]

/-- Embedding of the connected-set class of a single connected component `c` into `Finset V`. -/
noncomputable def componentConConcepts (G : SimpleGraph V) (c : G.ConnectedComponent) :
    Finset (Finset V) := by
  classical
  let _ : Fintype c.supp := Fintype.ofFinite _
  exact (conConcepts c.toSimpleGraph).image (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)

/-- A vertex set `X : Finset V` belongs to `componentConConcepts G c` iff `X` is connected in `G`
and contained in `c.supp`. -/
theorem mem_componentConConcepts {G : SimpleGraph V} {c : G.ConnectedComponent} {X : Finset V} :
    X ∈ componentConConcepts G c ↔ X ∈ conConcepts G ∧ (X : Set V) ⊆ c.supp := by
  classical
  let _ : Fintype c.supp := Fintype.ofFinite _
  unfold componentConConcepts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    have hsub : ((Y.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) ⊆ c.supp := by
      intro x hx
      rcases Finset.mem_map.1 (Finset.mem_coe.1 hx) with ⟨y, _, rfl⟩
      exact y.2
    refine ⟨mem_conConcepts.2 ?_, hsub⟩
    intro u w
    rcases Finset.mem_map.1 (Finset.mem_coe.1 u.2) with ⟨u', hu', huEq⟩
    rcases Finset.mem_map.1 (Finset.mem_coe.1 w.2) with ⟨w', hw', hwEq⟩
    have hreach := (mem_conConcepts.1 hY) ⟨u', hu'⟩ ⟨w', hw'⟩
    obtain ⟨p⟩ := hreach
    have hmap : ∀ {a b : (Y : Set c.supp)},
        (c.toSimpleGraph.induce (Y : Set c.supp)).Walk a b →
        (G.induce ((Y.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).Walk
          ⟨a.1.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ a.2)⟩
          ⟨b.1.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ b.2)⟩ := by
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Walk.nil
      | @cons a b d hab _ ih =>
        have hadj : (G.induce
            ((Y.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).Adj
            ⟨a.1.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ a.2)⟩
            ⟨b.1.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ b.2)⟩ :=
          (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c a.1.2 b.1.2).1 hab
        exact SimpleGraph.Walk.cons hadj ih
    have hu_sub : u = ⟨u'.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ hu')⟩ :=
      Subtype.ext huEq.symm
    have hw_sub : w = ⟨w'.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ hw')⟩ :=
      Subtype.ext hwEq.symm
    rw [hu_sub, hw_sub]
    exact ⟨hmap p⟩
  · rintro ⟨hX, hsub⟩
    let Y : Finset c.supp := Finset.univ.filter fun y ↦ y.1 ∈ X
    have hYmap : Y.map ⟨Subtype.val, Subtype.val_injective⟩ = X := by
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (Finset.mem_filter.1 hy).2
      · intro hx
        exact ⟨⟨x, hsub hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
    refine ⟨Y, mem_conConcepts.2 ?_, hYmap⟩
    intro u w
    have huX : u.1.1 ∈ X := (Finset.mem_filter.1 u.2).2
    have hwX : w.1.1 ∈ X := (Finset.mem_filter.1 w.2).2
    obtain ⟨p⟩ := (mem_conConcepts.1 hX) ⟨u.1.1, huX⟩ ⟨w.1.1, hwX⟩
    have hlift : ∀ {a b : (X : Set V)},
        (G.induce (X : Set V)).Walk a b →
        (c.toSimpleGraph.induce (Y : Set c.supp)).Walk
          ⟨⟨a.1, hsub a.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩⟩
          ⟨⟨b.1, hsub b.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩⟩ := by
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Walk.nil
      | @cons a b d hab _ ih =>
        have hadj : (c.toSimpleGraph.induce (Y : Set c.supp)).Adj
            ⟨⟨a.1, hsub a.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩⟩
            ⟨⟨b.1, hsub b.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩⟩ :=
          (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c (hsub a.2) (hsub b.2)).2 hab
        exact SimpleGraph.Walk.cons hadj ih
    exact ⟨hlift p⟩

/-- Remark `rem:components` Eq. (`eq:components`, `main.tex:795-797`): for any finite graph `G`
with at least one vertex, $\mathcal{C}_{\mathrm{con}}(G) = \bigcup_c
\mathcal{C}_{\mathrm{con}}(G_c)$ where `c` ranges over the connected components of `G`. -/
theorem conConcepts_eq_biUnion_components [DecidableEq V] (G : SimpleGraph V) [Nonempty V] :
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    conConcepts G =
      (Finset.univ : Finset G.ConnectedComponent).biUnion (componentConConcepts G) := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  ext X
  rw [Finset.mem_biUnion]
  constructor
  · intro hX
    rcases X.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · obtain ⟨v⟩ := ‹Nonempty V›
      refine ⟨G.connectedComponentMk v, Finset.mem_univ _,
        mem_componentConConcepts.2 ⟨empty_mem_conConcepts G, by simp⟩⟩
    · refine ⟨G.connectedComponentMk v₀, Finset.mem_univ _, mem_componentConConcepts.2 ⟨hX, ?_⟩⟩
      intro x hx
      change G.connectedComponentMk x = G.connectedComponentMk v₀
      obtain ⟨p⟩ := (mem_conConcepts.1 hX) ⟨x, hx⟩ ⟨v₀, hv₀⟩
      exact SimpleGraph.ConnectedComponent.eq.2
        ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
  · rintro ⟨c, _, hXc⟩
    exact (mem_componentConConcepts.1 hXc).1

/-- Remark `rem:components` Eq. (`eq:components-vcd`, `main.tex:801`):
$\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) =
\max_c \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G_c))$. -/
theorem vcDim_conConcepts_eq_sup_components [DecidableEq V] (G : SimpleGraph V) :
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    (conConcepts G).vcDim =
      (Finset.univ : Finset G.ConnectedComponent).sup fun c ↦
        let _ : Fintype c.supp := Fintype.ofFinite _
        (conConcepts c.toSimpleGraph).vcDim := by
  classical
  dsimp only
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  by_cases hV : Nonempty V
  · rw [conConcepts_eq_biUnion_components G]
    let dom : G.ConnectedComponent → Finset V := fun c ↦
      Finset.univ.filter fun v ↦ v ∈ c.supp
    have hdisj :
        ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint
          dom := by
      intro c₁ _ c₂ _ hne
      change Disjoint (dom c₁) (dom c₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 : G.connectedComponentMk v = c₁ := (Finset.mem_filter.1 hv₁).2
      have h2 : G.connectedComponentMk v = c₂ := (Finset.mem_filter.1 hv₂).2
      exact hne (h1.symm.trans h2)
    have hdom : ∀ c ∈ (Finset.univ : Finset G.ConnectedComponent),
        ∀ X ∈ componentConConcepts G c, X ⊆ dom c := by
      intro c _ X hX v hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_componentConConcepts.1 hX).2 hv⟩
    have hempty : ∀ c ∈ (Finset.univ : Finset G.ConnectedComponent),
        (∅ : Finset V) ∈ componentConConcepts G c := fun c _ ↦
      mem_componentConConcepts.2 ⟨empty_mem_conConcepts G, by simp⟩
    rw [vcDim_biUnion_disjoint_of_empty_mem Finset.univ dom (componentConConcepts G)
      hdisj hdom hempty]
    refine Finset.sup_congr rfl fun c _ ↦ ?_
    let _ : Fintype c.supp := Fintype.ofFinite _
    unfold componentConConcepts
    convert vcDim_image_map ⟨Subtype.val, Subtype.val_injective⟩ (conConcepts c.toSimpleGraph)
  · let _ : IsEmpty V := not_nonempty_iff.1 hV
    let _ : IsEmpty G.ConnectedComponent :=
      ⟨fun c ↦ let ⟨v, _⟩ := c.nonempty_supp; IsEmpty.false v⟩
    have huniv : (Finset.univ : Finset G.ConnectedComponent) = ∅ := Finset.univ_eq_empty
    rw [huniv, Finset.sup_empty]
    refine Nat.eq_zero_of_le_zero (vcDim_le_iff.2 fun s _ ↦ ?_)
    have : s = ∅ := Finset.eq_empty_of_isEmpty s
    simp [this]

/-- Lower bound of Remark `rem:components` Eq. (`eq:components-rtd`, `main.tex:803`):
$\max_c \mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G_c)) \le
\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G))$. -/
theorem sup_rtd_components_le_rtd_conConcepts (G : SimpleGraph V) :
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    (Finset.univ : Finset G.ConnectedComponent).sup (fun c ↦
      let _ : Fintype c.supp := Fintype.ofFinite _
      rtd (conConcepts c.toSimpleGraph)) ≤ rtd (conConcepts G) := by
  classical
  dsimp only
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  refine Finset.sup_le fun c _ ↦ ?_
  let _ : Fintype c.supp := Fintype.ofFinite _
  have hsub : componentConConcepts G c ⊆ conConcepts G := fun X hX ↦
    (mem_componentConConcepts.1 hX).1
  have hrtd_eq : rtd (componentConConcepts G c) = rtd (conConcepts c.toSimpleGraph) := by
    unfold componentConConcepts
    exact rtd_image_map ⟨Subtype.val, Subtype.val_injective⟩ (conConcepts c.toSimpleGraph)
  rw [← hrtd_eq]
  exact rtd_mono hsub

/-- Repaired upper bound of Remark `rem:components` Eq. (`eq:components-rtd`, `main.tex:803-804`):
$\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G)) \le 1 + \max_c
\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G_c))$. (The literal statement without `+ 1` is refuted
in `ConnectedRTD.lean` on $K_{3,3} \sqcup K_{3,3}$.) -/
theorem rtd_conConcepts_le_sup_components_add_one (G : SimpleGraph V) :
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    rtd (conConcepts G) ≤
      (Finset.univ : Finset G.ConnectedComponent).sup (fun c ↦
        let _ : Fintype c.supp := Fintype.ofFinite _
        rtd (conConcepts c.toSimpleGraph)) + 1 := by
  classical
  dsimp only
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  by_cases hV : Nonempty V
  · rw [conConcepts_eq_biUnion_components G]
    let dom : G.ConnectedComponent → Finset V := fun c ↦
      Finset.univ.filter fun v ↦ v ∈ c.supp
    have hdisj :
        ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint
          dom := by
      intro c₁ _ c₂ _ hne
      change Disjoint (dom c₁) (dom c₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 : G.connectedComponentMk v = c₁ := (Finset.mem_filter.1 hv₁).2
      have h2 : G.connectedComponentMk v = c₂ := (Finset.mem_filter.1 hv₂).2
      exact hne (h1.symm.trans h2)
    have hdom : ∀ c ∈ (Finset.univ : Finset G.ConnectedComponent),
        ∀ X ∈ componentConConcepts G c, X ⊆ dom c := by
      intro c _ X hX v hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_componentConConcepts.1 hX).2 hv⟩
    have hle := rtd_biUnion_le_sup_add_one Finset.univ dom (componentConConcepts G) hdisj hdom
    have hsup : Finset.univ.sup (fun c ↦ rtd (componentConConcepts G c)) =
        Finset.univ.sup (fun c : G.ConnectedComponent ↦
          @rtd c.supp (@conConcepts c.supp (Fintype.ofFinite _) c.toSimpleGraph)) := by
      refine Finset.sup_congr rfl fun c _ ↦ ?_
      let _ : Fintype c.supp := Fintype.ofFinite _
      unfold componentConConcepts
      exact rtd_image_map ⟨Subtype.val, Subtype.val_injective⟩ (conConcepts c.toSimpleGraph)
    rw [hsup] at hle
    exact hle
  · let _ : IsEmpty V := not_nonempty_iff.1 hV
    have hcon_eq : conConcepts G = {∅} := by
      ext X
      rw [mem_conConcepts, Finset.mem_singleton]
      constructor
      · intro _; exact Finset.eq_empty_of_isEmpty X
      · rintro rfl; exact mem_conConcepts.1 (empty_mem_conConcepts G)
    have hrtd0 : rtd (conConcepts G) ≤ 0 := by
      rw [hcon_eq]
      refine rtd_le_of_isPBTeacher (T := fun _ ↦ ∅) (r := fun _ _ ↦ False) ?_ (by simp)
      refine ⟨isPreferenceRel_empty_rel _, fun c hc c' hc' hne _ ↦ ?_⟩
      rw [Finset.mem_singleton] at hc hc'
      exact (hne (hc'.trans hc.symm)).elim
    omega

end RemarkComponents

end Papers.arxiv_2502_09453
