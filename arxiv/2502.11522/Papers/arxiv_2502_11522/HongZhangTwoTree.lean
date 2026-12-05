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

public import Papers.arxiv_2502_11522.HongZhangExtremal

/-!
# Eliminating Multi-Vertex Tree Components in Minimal Extremal Bipartitions

This module eliminates all tree components of order `≥ 2` in a weight-minimizing bipartition
`V₁` (`IsMinExtremalBipSet G V₁`) under `G.IsVertexConnected 4` and the common-neighborhood lower
bound `3 ≤ |N(u) ∩ N(v)|` for distinct nonadjacent vertices, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_11522.card_eq_one_of_mem_bipTreeComps_of_isMinExtremalBipSet`:
  every tree connected component `T ∈ bipTreeComps G V₁` of a weight-minimizing bipartition
  satisfies `T.supp.ncard = 1` (is an isolated vertex in `bipartiteCutGraph G V₁ V₁ᶜ`).

## Source correspondence

* Theorem 1.5 (`\label{th3}`, Hong–Zhang–Qin $n \ge 8$) of Jie Ma and Junqing Cai,
  *Fan's condition for completely independent spanning trees*, `arXiv:2502.11522v1`
  (`CIST.tex`, lines 122–124): elimination of tree components of order at least `2`.

## Formalization Notes

None.
-/

public section

open Finset Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Weight and two-block helpers -/

private lemma ncard_supp_eq_fintypeCard {W : Type*} [Finite W] {H : SimpleGraph W}
    (C : H.ConnectedComponent) :
    let _ := Fintype.ofFinite C.supp
    C.supp.ncard = Fintype.card ↥C.supp := by
  intro _
  rw [← Nat.card_coe_set_eq C.supp, Nat.card_eq_fintype_card]

private lemma bipTreeComps_eq_empty_of_connected_cycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ : Finset V}
    (hconnB : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Connected)
    (hcyc : ∃ (u : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ))
      (c : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Walk u u), c.IsCycle) :
    bipTreeComps G V₁ = ∅ := by
  classical
  ext C
  simp only [Finset.notMem_empty, iff_false]
  intro hC
  rw [mem_bipTreeComps] at hC
  obtain ⟨u, c, hc⟩ := hcyc
  obtain ⟨z, hz⟩ := C.exists_rep
  have hnt := not_isTree_connectedComponent_of_isCycle hc
  have hreach : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Reachable u z := hconnB u z
  have hcomp : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).connectedComponentMk u = C :=
    (ConnectedComponent.sound hreach).trans hz
  exact hnt (hcomp ▸ hC)

private lemma not_isMin_of_connected_cycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ V₁' : Finset V}
    (hmin : IsMinExtremalBipSet G V₁)
    {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T ∈ bipTreeComps G V₁)
    (h2 : 2 ≤ V₁'.card) (hle : V₁'.card ≤ Fintype.card V - 2)
    (hconn₁ : (G.induce (V₁' : Set V)).Connected)
    (hconn₂ : (G.induce (V₁' : Set V)ᶜ).Connected)
    (hconnB : (bipartiteCutGraph G (V₁' : Set V) (V₁' : Set V)ᶜ).Connected)
    (hcyc : ∃ (u : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ))
      (c : (bipartiteCutGraph G (V₁' : Set V) (V₁' : Set V)ᶜ).Walk u u), c.IsCycle) :
    False := by
  have hIn' : InExtremalBipFamily G V₁' :=
    inExtremalBipFamily_def.mpr ⟨h2, hle, hconn₁, hconn₂, hcyc⟩
  have hem : bipTreeComps G V₁' = ∅ := bipTreeComps_eq_empty_of_connected_cycle hconnB hcyc
  have hw0 : bipExtremalWeight G V₁' = 0 := bipExtremalWeight_eq_zero_of_bipTreeComps_eq_empty hem
  have hwpos := bipExtremalWeight_pos_of_mem hT
  have hle_w := hmin.le_weight hIn'
  omega

private lemma not_isMin_of_two_blocks {V : Type*} [Fintype V]
    {G : SimpleGraph V} {V₁ V₁' : Finset V}
    (hmin : IsMinExtremalBipSet G V₁)
    {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T ∈ bipTreeComps G V₁)
    (h2 : 2 ≤ V₁'.card) (hle : V₁'.card ≤ Fintype.card V - 2)
    (hconn₁ : (G.induce (V₁' : Set V)).Connected)
    (hconn₂ : (G.induce (V₁' : Set V)ᶜ).Connected)
    {A₁ B₁ A₂ B₂ : Set V}
    (hA₁ : A₁ ⊆ (V₁' : Set V)) (hB₁ : B₁ ⊆ (V₁' : Set V)ᶜ)
    (hA₂ : A₂ ⊆ (V₁' : Set V)) (hB₂ : B₂ ⊆ (V₁' : Set V)ᶜ)
    (hcover : (V₁' : Set V) ∪ (V₁' : Set V)ᶜ ⊆ (A₁ ∪ B₁) ∪ (A₂ ∪ B₂))
    (hconnB₁ : (bipartiteCutGraph G A₁ B₁).Connected)
    (hcyc₁ : ∃ (u : ↥(A₁ ∪ B₁)) (c : (bipartiteCutGraph G A₁ B₁).Walk u u), c.IsCycle)
    (hconnB₂ : (bipartiteCutGraph G A₂ B₂).Connected)
    (hcyc₂ : ∃ (u : ↥(A₂ ∪ B₂)) (c : (bipartiteCutGraph G A₂ B₂).Walk u u), c.IsCycle) :
    False := by
  let B' := bipartiteCutGraph G (V₁' : Set V) (V₁' : Set V)ᶜ
  obtain ⟨u₁, c₁, hc₁⟩ := hcyc₁
  let ι₁ := bipartiteCutGraphInclusion G hA₁ hB₁
  have hinj₁ := bipartiteCutGraphInclusion_injective G hA₁ hB₁
  have hcyc' : ∃ (u : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ)) (c : B'.Walk u u), c.IsCycle :=
    ⟨ι₁ u₁, c₁.map ι₁, hc₁.map hinj₁⟩
  have hIn' : InExtremalBipFamily G V₁' :=
    inExtremalBipFamily_def.mpr ⟨h2, hle, hconn₁, hconn₂, hcyc'⟩
  have hem : bipTreeComps G V₁' = ∅ := by
    classical
    ext C
    simp only [Finset.notMem_empty, iff_false]
    intro hC
    rw [mem_bipTreeComps] at hC
    obtain ⟨z, hz⟩ := C.exists_rep
    rcases hcover z.2 with hz₁ | hz₂
    · have hreach : B'.Reachable (ι₁ u₁) z := (hconnB₁ u₁ ⟨z.1, hz₁⟩).map ι₁
      have hnt := not_isTree_connectedComponent_of_isCycle (hc₁.map hinj₁)
      have hcomp : B'.connectedComponentMk (ι₁ u₁) = C :=
        (ConnectedComponent.sound hreach).trans hz
      exact hnt (hcomp ▸ hC)
    · obtain ⟨u₂, c₂, hc₂⟩ := hcyc₂
      let ι₂ := bipartiteCutGraphInclusion G hA₂ hB₂
      have hinj₂ := bipartiteCutGraphInclusion_injective G hA₂ hB₂
      have hreach : B'.Reachable (ι₂ u₂) z := (hconnB₂ u₂ ⟨z.1, hz₂⟩).map ι₂
      have hnt := not_isTree_connectedComponent_of_isCycle (hc₂.map hinj₂)
      have hcomp : B'.connectedComponentMk (ι₂ u₂) = C :=
        (ConnectedComponent.sound hreach).trans hz
      exact hnt (hcomp ▸ hC)
  have hw0 : bipExtremalWeight G V₁' = 0 := bipExtremalWeight_eq_zero_of_bipTreeComps_eq_empty hem
  have hwpos := bipExtremalWeight_pos_of_mem hT
  have hle_w := hmin.le_weight hIn'
  omega

/-! ### Component, leaf, and complement transport helpers -/

private lemma uniq_adj_of_toSimpleGraph_degree_eq_one {W : Type*} [Finite W] {H : SimpleGraph W}
    {C : H.ConnectedComponent} {x : ↥C.supp}
    (hdeg : let _ := Fintype.ofFinite C.supp
      let _ := Classical.decRel C.toSimpleGraph.Adj
      C.toSimpleGraph.degree x = 1) :
    ∃! y : W, H.Adj x.1 y := by
  classical
  let _ := Fintype.ofFinite C.supp
  let _ := Classical.decRel C.toSimpleGraph.Adj
  have h1 : (C.toSimpleGraph.neighborFinset x).card = 1 := by
    rwa [C.toSimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp h1
  have hy₀_mem : y₀ ∈ C.toSimpleGraph.neighborFinset x := by
    rw [hy₀]
    exact Finset.mem_singleton_self _
  have hadj₀ : H.Adj x.1 y₀.1 := (C.toSimpleGraph.mem_neighborFinset x y₀).mp hy₀_mem
  refine ⟨y₀.1, hadj₀, fun y hy => ?_⟩
  have hy_supp : y ∈ C.supp := C.mem_supp_of_adj_mem_supp x.2 hy
  have hy_nb : ⟨y, hy_supp⟩ ∈ C.toSimpleGraph.neighborFinset x :=
    (C.toSimpleGraph.mem_neighborFinset x ⟨y, hy_supp⟩).mpr hy
  rw [hy₀, Finset.mem_singleton] at hy_nb
  exact congrArg Subtype.val hy_nb

private lemma compl_tree_transfer {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {V₁ : Finset V} {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T.toSimpleGraph.IsTree) (z : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)) (hz : z ∈ T.supp) :
    let V₂ := Finset.univ \ V₁
    let B₂ := bipartiteCutGraph G (V₂ : Set V) (V₂ : Set V)ᶜ
    let φ := bipartiteCutGraphComplEquiv G V₁
    (B₂.connectedComponentMk (φ z)).toSimpleGraph.IsTree ∧
      (B₂.connectedComponentMk (φ z)).supp.ncard = T.supp.ncard ∧
      ((∃! w, (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Adj z w) →
        ∃! w, B₂.Adj (φ z) w) := by
  classical
  let B₁ := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  let V₂ := Finset.univ \ V₁
  let B₂ := bipartiteCutGraph G (V₂ : Set V) (V₂ : Set V)ᶜ
  let φ := bipartiteCutGraphComplEquiv G V₁
  let T₂ := B₂.connectedComponentMk (φ z)
  have hT_eq : T = B₁.connectedComponentMk z := ((T.mem_supp_iff z).mp hz).symm
  let eSub : T.supp ≃ T₂.supp :=
    { toFun := fun y => ⟨φ y.1, by
        have hy : B₁.Reachable z y.1 :=
          (ConnectedComponent.exact (hT_eq ▸ (T.mem_supp_iff y.1).mp y.2)).symm
        exact (T₂.mem_supp_iff (φ y.1)).mpr (ConnectedComponent.sound (hy.map φ.toHom).symm)⟩
      invFun := fun y => ⟨φ.symm y.1, by
        have hy : B₂.Reachable (φ z) y.1 :=
          ConnectedComponent.exact ((T₂.mem_supp_iff y.1).mp y.2).symm
        have hy' : B₁.Reachable z (φ.symm y.1) := by simpa using (hy.map φ.symm.toHom)
        exact (T.mem_supp_iff (φ.symm y.1)).mpr (hT_eq ▸ ConnectedComponent.sound hy'.symm)⟩
      left_inv := fun y => Subtype.ext (φ.symm_apply_apply y.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
  let iso : T.toSimpleGraph ≃g T₂.toSimpleGraph :=
    { toEquiv := eSub
      map_rel_iff' := by intro a b; exact φ.map_rel_iff }
  have hT₂_tree : T₂.toSimpleGraph.IsTree := iso.isTree_iff.mp hT
  have hcard : T₂.supp.ncard = T.supp.ncard := by
    let _ := Fintype.ofFinite T.supp
    let _ := Fintype.ofFinite T₂.supp
    rw [ncard_supp_eq_fintypeCard, ncard_supp_eq_fintypeCard]
    exact Fintype.card_congr eSub.symm
  refine ⟨hT₂_tree, hcard, fun ⟨w, hw, huniq⟩ => ⟨φ w, φ.map_rel_iff.mpr hw, fun u hu => ?_⟩⟩
  have hu' : B₁.Adj z (φ.symm u) :=
    φ.symm_apply_apply z ▸ φ.symm.map_rel_iff.mpr hu
  have heq := huniq (φ.symm u) hu'
  rw [← heq]
  exact (φ.apply_symm_apply u).symm

/-! ### Elimination of tree components of order `≥ 3` -/

private lemma false_of_three_le_ncard_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ : Finset V}
    (h4 : G.IsVertexConnected 4)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    (hmin : IsMinExtremalBipSet G V₁)
    {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T.toSimpleGraph.IsTree) (h3 : 3 ≤ T.supp.ncard)
    {xB : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)} (hxT : xB ∈ T.supp) (hxV₁ : xB.1 ∈ V₁)
    (huniq : ∃! y, (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Adj xB y) :
    False := by
  classical
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  have hx_comp : B.connectedComponentMk xB = T := (T.mem_supp_iff xB).mp hxT
  by_cases hnot_cut : (G.induce ((V₁.erase xB.1 : Finset V) : Set V)).Connected
  · have hres := weight_lt_of_leaf_not_cut_left hmin.inFamily h4 hT hxV₁ hx_comp huniq hnot_cut
    have hle := hmin.le_weight hres.1
    omega
  · have hnot_pre : ¬ (G.induce ((V₁.erase xB.1 : Finset V) : Set V)).Preconnected := by
      intro hpre
      apply hnot_cut
      obtain ⟨u₀, c₀, hc₀⟩ := hmin.inFamily.exists_cycle
      obtain ⟨⟨a₁, a₂, ha₁₂, ha₁, ha₂, _, _⟩, _⟩ := exists_two_left_two_right_of_cycle hc₀
      have hne_V₁ : ((V₁.erase xB.1 : Finset V) : Set V).Nonempty := by
        by_cases ha₁x : a₁ = xB.1
        · exact ⟨a₂, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ha₁x ▸ ha₁₂.symm, ha₂⟩)⟩
        · exact ⟨a₁, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ha₁x, ha₁⟩)⟩
      exact @Connected.mk _ _ hpre ⟨⟨hne_V₁.some, hne_V₁.some_mem⟩⟩
    obtain ⟨H, hH_nt, hH_all⟩ := mem_same_nonTreeComponent_of_cut_left hinter hnot_pre
    have hT_left_only : ∀ wB ∈ T.supp, wB.1 ∈ V₁ → wB = xB := by
      intro wB hwT hwV₁
      by_contra hne
      have hw_er : wB.1 ∈ V₁.erase xB.1 :=
        Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), hwV₁⟩
      have heqH := hH_all wB.1 hw_er
      have heqT : B.connectedComponentMk (bipVertex V₁ wB.1) = T := (T.mem_supp_iff wB).mp hwT
      rw [heqT] at heqH
      exact hH_nt (heqH ▸ hT)
    let _ := Fintype.ofFinite T.supp
    have hcard_T : 3 ≤ Fintype.card ↥T.supp := by rwa [← ncard_supp_eq_fintypeCard]
    have hcard_er : 2 ≤ ((Finset.univ : Finset ↥T.supp).erase ⟨xB, hxT⟩).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    obtain ⟨S₂, hS₂sub, hS₂card⟩ := Finset.exists_subset_card_eq hcard_er
    obtain ⟨y₁, y₂, hy₁₂, rfl⟩ := Finset.card_eq_two.mp hS₂card
    have hy₁_er := hS₂sub (Finset.mem_insert_self _ _)
    have hy₂_er := hS₂sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hy₁_ne : y₁.1 ≠ xB := fun h => (Finset.mem_erase.mp hy₁_er).1 (Subtype.ext h)
    have hy₂_ne : y₂.1 ≠ xB := fun h => (Finset.mem_erase.mp hy₂_er).1 (Subtype.ext h)
    have hy₁_right : y₁.1.1 ∉ V₁ := fun h => hy₁_ne (hT_left_only y₁.1 y₁.2 h)
    have hy₂_right : y₂.1.1 ∉ V₁ := fun h => hy₂_ne (hT_left_only y₂.1 y₂.2 h)
    have hy₁₂_val : y₁.1.1 ≠ y₂.1.1 := fun h => hy₁₂ (Subtype.ext (Subtype.ext h))
    have hy₁_uniq : ∃! z, B.Adj y₁.1 z := by
      obtain ⟨p⟩ := hT.connected ⟨y₁.1, y₁.2⟩ ⟨xB, hxT⟩
      have hy₁_adj : B.Adj y₁.1 xB := by
        have hstep : ∃ z ∈ T.supp, B.Adj y₁.1 z := by
          cases p with
          | nil => exact (hy₁_ne rfl).elim
          | @cons _ w _ hadj _ => exact ⟨w, w.2, hadj⟩
        obtain ⟨w, hwT, hadj⟩ := hstep
        have hwV₁ : w.1 ∈ V₁ := by
          rcases hadj.2 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 hy₁_right
          · exact h2
        exact (hT_left_only w hwT hwV₁) ▸ hadj
      refine ⟨xB, hy₁_adj, fun z hz => ?_⟩
      have hzT : z ∈ T.supp := T.mem_supp_of_adj_mem_supp y₁.2 hz
      have hzV₁ : z.1 ∈ V₁ := by
        rcases hz.2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hy₁_right
        · exact h2
      exact hT_left_only z hzT hzV₁
    let V₂ := Finset.univ \ V₁
    let B₂ := bipartiteCutGraph G (V₂ : Set V) (V₂ : Set V)ᶜ
    let φ := bipartiteCutGraphComplEquiv G V₁
    obtain ⟨hT₂, _, hy₁_uniq₂⟩ := compl_tree_transfer hT y₁.1 y₁.2
    have hy₁_uniq₂' := hy₁_uniq₂ hy₁_uniq
    have hy₁V₂ : (φ y₁.1).1 ∈ V₂ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        dsimp only [φ]
        rw [bipartiteCutGraphComplEquiv_coe]
        exact hy₁_right⟩
    have hy₂V₂ : y₂.1.1 ∈ V₂.erase (φ y₁.1).1 :=
      Finset.mem_erase.mpr ⟨by
        dsimp only [φ]
        rw [bipartiteCutGraphComplEquiv_coe]
        exact hy₁₂_val.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy₂_right⟩⟩
    by_cases hnot_cut₂ : (G.induce ((V₂.erase (φ y₁.1).1 : Finset V) : Set V)).Connected
    · have hmin₂ := hmin.compl
      have hres := weight_lt_of_leaf_not_cut_left hmin₂.inFamily h4 hT₂ hy₁V₂ rfl hy₁_uniq₂'
        hnot_cut₂
      have hle := hmin₂.le_weight hres.1
      omega
    · have hnot_pre₂ :
          ¬ (G.induce ((V₂.erase (φ y₁.1).1 : Finset V) : Set V)).Preconnected := by
        intro hpre
        exact hnot_cut₂ (@Connected.mk _ _ hpre ⟨⟨y₂.1.1, hy₂V₂⟩⟩)
      obtain ⟨H₂, hH₂_nt, hH₂_all⟩ :=
        mem_same_nonTreeComponent_of_cut_left hinter hnot_pre₂
      have heqH₂ := hH₂_all y₂.1.1 hy₂V₂
      have hy₂_reach : B.Reachable y₁.1 y₂.1 :=
        ConnectedComponent.exact (((T.mem_supp_iff y₁.1).mp y₁.2).trans
          ((T.mem_supp_iff y₂.1).mp y₂.2).symm)
      have heqT₂ : B₂.connectedComponentMk (bipVertex V₂ y₂.1.1) =
          B₂.connectedComponentMk (φ y₁.1) := by
        have h1 : bipVertex V₂ y₂.1.1 = φ y₂.1 := Subtype.ext
          (by dsimp only [φ]; rw [bipVertex_coe, bipartiteCutGraphComplEquiv_coe])
        rw [h1]
        exact ConnectedComponent.sound (hy₂_reach.map φ.toHom).symm
      rw [heqT₂] at heqH₂
      exact hH₂_nt (heqH₂ ▸ hT₂)

private lemma false_of_three_le_ncard {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {V₁ : Finset V} (hmin : IsMinExtremalBipSet G V₁)
    {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T.toSimpleGraph.IsTree) (h3 : 3 ≤ T.supp.ncard) :
    False := by
  classical
  let _ := Fintype.ofFinite T.supp
  let _ := Classical.decRel T.toSimpleGraph.Adj
  have h2 : 2 ≤ Fintype.card ↥T.supp := by
    rw [← ncard_supp_eq_fintypeCard]
    omega
  obtain ⟨⟨xB, hxT⟩, hdeg⟩ := exists_degree_eq_one_of_isTree_two_le h2 hT
  have huniq := uniq_adj_of_toSimpleGraph_degree_eq_one hdeg
  by_cases hxV₁ : xB.1 ∈ V₁
  · exact false_of_three_le_ncard_left h4 hinter hmin hT h3 hxT hxV₁ huniq
  · let V₂ := Finset.univ \ V₁
    let B₂ := bipartiteCutGraph G (V₂ : Set V) (V₂ : Set V)ᶜ
    let φ := bipartiteCutGraphComplEquiv G V₁
    obtain ⟨hT₂, hcard₂, huniq₂⟩ := compl_tree_transfer hT xB hxT
    have hxV₂ : (φ xB).1 ∈ V₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      dsimp only [φ]
      rw [bipartiteCutGraphComplEquiv_coe]
      exact hxV₁⟩
    exact false_of_three_le_ncard_left h4 hinter hmin.compl hT₂ (hcard₂.symm ▸ h3)
      (rfl : φ xB ∈ (B₂.connectedComponentMk (φ xB)).supp) hxV₂ (huniq₂ huniq)

/-! ### Elimination of `2`-vertex tree components (`K₂`) -/

private lemma exists_adj_of_cut_component {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {V₁ : Finset V} {y : V} (hy : y ∈ V₁) (hconn : (G.induce (V₁ : Set V)).Connected)
    (A : (G.induce ((V₁.erase y : Finset V) : Set V)).ConnectedComponent) :
    ∃ u ∈ A.supp, G.Adj y u.1 := by
  obtain ⟨u₀, hu₀⟩ := A.exists_rep
  have hu₀V₁ : u₀.1 ∈ (V₁ : Set V) := (Finset.mem_erase.mp (Finset.mem_coe.mp u₀.2)).2
  obtain ⟨p⟩ := hconn ⟨y, hy⟩ ⟨u₀.1, hu₀V₁⟩
  let S₁ := ((V₁.erase y : Finset V) : Set V)
  let P : ↥(V₁ : Set V) → Prop := fun z => ∃ hz : z.1 ∈ S₁, ⟨z.1, hz⟩ ∈ A.supp
  have hPu₀ : P ⟨u₀.1, hu₀V₁⟩ := ⟨u₀.2, (A.mem_supp_iff u₀).mpr hu₀⟩
  have hnPy : ¬ P ⟨y, hy⟩ := fun ⟨hy', _⟩ => (Finset.mem_erase.mp (Finset.mem_coe.mp hy')).1 rfl
  have aux : ∀ {a b : ↥(V₁ : Set V)} (q : (G.induce (V₁ : Set V)).Walk a b),
      ¬ P a → P b → ∃ z₁ z₂ : ↥(V₁ : Set V), ¬ P z₁ ∧ P z₂ ∧ G.Adj z₁.1 z₂.1 := by
    intro a b q hna hPb
    induction q with
    | nil => exact (hna hPb).elim
    | @cons a w b hadj q' ih =>
      by_cases hPw : P w
      · exact ⟨a, w, hna, hPw, hadj⟩
      · exact ih hPw hPb
  obtain ⟨z₁, z₂, hnz₁, hz₂, hadj⟩ := aux p hnPy hPu₀
  obtain ⟨hz₂_mem, hz₂_supp⟩ := hz₂
  have hz₁_eq : z₁.1 = y := by
    by_contra hne
    have hz₁_mem : z₁.1 ∈ S₁ := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, z₁.2⟩)
    have hadj_sub : (G.induce S₁).Adj ⟨z₂.1, hz₂_mem⟩ ⟨z₁.1, hz₁_mem⟩ := hadj.symm
    have hz₁_supp : ⟨z₁.1, hz₁_mem⟩ ∈ A.supp := A.mem_supp_of_adj_mem_supp hz₂_supp hadj_sub
    exact hnz₁ ⟨hz₁_mem, hz₁_supp⟩
  exact ⟨⟨z₂.1, hz₂_mem⟩, hz₂_supp, hz₁_eq ▸ hadj⟩

private lemma common_V₂_of_diff_cut_comp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {V₁ : Finset V} {y w : V}
    (hw_only : ∀ a ∈ V₁, a ≠ y → ¬ G.Adj w a)
    {A₁ : (G.induce ((V₁.erase y : Finset V) : Set V)).ConnectedComponent}
    {a b : ↥((V₁.erase y : Finset V) : Set V)} (ha : a ∈ A₁.supp) (hb : b ∉ A₁.supp) :
    2 ≤ (G.neighborFinset a.1 ∩ G.neighborFinset b.1 ∩ ((Finset.univ \ V₁).erase w)).card := by
  let S₁ := ((V₁.erase y : Finset V) : Set V)
  let V₂ := Finset.univ \ V₁
  have hab_ne : a.1 ≠ b.1 := fun h => hb ((Subtype.ext h : a = b) ▸ ha)
  have hab_nadj : ¬ G.Adj a.1 b.1 := fun hadj =>
    hb (A₁.mem_supp_of_adj_mem_supp ha (hadj : (G.induce S₁).Adj a b))
  have h3 := hinter hab_ne hab_nadj
  have ha_er := Finset.mem_erase.mp (Finset.mem_coe.mp a.2)
  have hb_er := Finset.mem_erase.mp (Finset.mem_coe.mp b.2)
  have hsub : G.neighborFinset a.1 ∩ G.neighborFinset b.1 ⊆
      insert y (G.neighborFinset a.1 ∩ G.neighborFinset b.1 ∩ V₂.erase w) := by
    intro q hq
    by_cases hqy : q = y
    · rw [hqy]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hq, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩)
      · intro hqw
        have hqb := (G.mem_neighborFinset b.1 q).mp (Finset.mem_inter.mp hq).2
        exact hw_only b.1 hb_er.2 hb_er.1 (hqw ▸ hqb.symm)
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hqV₁ => ?_⟩
        have hqS₁ : q ∈ S₁ := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hqy, hqV₁⟩)
        obtain ⟨hqa, hqb⟩ := Finset.mem_inter.mp hq
        have haq : (G.induce S₁).Adj a ⟨q, hqS₁⟩ := (G.mem_neighborFinset a.1 q).mp hqa
        have hqb' : (G.induce S₁).Adj ⟨q, hqS₁⟩ b := ((G.mem_neighborFinset b.1 q).mp hqb).symm
        have hq_supp := A₁.mem_supp_of_adj_mem_supp ha haq
        exact hb (A₁.mem_supp_of_adj_mem_supp hq_supp hqb')
  have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  dsimp only [V₂] at hle
  omega

private lemma false_of_two_tree_exists_comp_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {V₁ : Finset V} (hmin : IsMinExtremalBipSet G V₁)
    {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T ∈ bipTreeComps G V₁)
    {y w : V} (hyV₁ : y ∈ V₁) (hwV₁ : w ∉ V₁) (hGyw : G.Adj y w)
    (hy_only : ∀ b ∉ V₁, b ≠ w → ¬ G.Adj y b)
    (hw_only : ∀ a ∈ V₁, a ≠ y → ¬ G.Adj w a)
    (hy_cut : ¬ (G.induce ((V₁.erase y : Finset V) : Set V)).Preconnected)
    (hw_cut : ¬ (G.induce (((Finset.univ \ V₁).erase w : Finset V) : Set V)).Preconnected)
    {A₁ : (G.induce ((V₁.erase y : Finset V) : Set V)).ConnectedComponent}
    (hA₁_card : 2 ≤ A₁.supp.ncard) :
    False := by
  classical
  let V₂ := Finset.univ \ V₁
  let S₁ := ((V₁.erase y : Finset V) : Set V)
  have hex_a₂ : ∃ a₂ : ↥S₁, a₂ ∉ A₁.supp := by
    by_contra! hall
    apply hy_cut
    intro a b
    exact A₁.reachable_of_mem_supp (hall a) (hall b)
  obtain ⟨a₂, ha₂_not⟩ := hex_a₂
  have ha₂_ne_y : a₂.1 ≠ y := (Finset.mem_erase.mp (Finset.mem_coe.mp a₂.2)).1
  have ha₂V₁ : a₂.1 ∈ V₁ := (Finset.mem_erase.mp (Finset.mem_coe.mp a₂.2)).2
  obtain ⟨uS, huS, hGyu⟩ := exists_adj_of_cut_component hyV₁ hmin.inFamily.connected_left A₁
  let u := uS.1
  have hu_ne_y : u ≠ y := (Finset.mem_erase.mp (Finset.mem_coe.mp uS.2)).1
  have huV₁ : u ∈ V₁ := (Finset.mem_erase.mp (Finset.mem_coe.mp uS.2)).2
  have hu_ne_a₂ : u ≠ a₂.1 := fun h => ha₂_not ((Subtype.ext h : uS = a₂) ▸ huS)
  let _ := Fintype.ofFinite A₁.supp
  let _ := Classical.decRel A₁.toSimpleGraph.Adj
  have hA₁_fcard : 2 ≤ Fintype.card ↥A₁.supp := by rwa [← ncard_supp_eq_fintypeCard]
  have hnontriv_A₁ : Nontrivial ↥A₁.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_pos : 0 < A₁.toSimpleGraph.degree ⟨uS, huS⟩ :=
    A₁.connected_toSimpleGraph.preconnected.degree_pos_of_nontrivial ⟨uS, huS⟩
  rw [← A₁.toSimpleGraph.card_neighborFinset_eq_degree] at hdeg_pos
  obtain ⟨⟨v₁S, hv₁S⟩, hv₁_mem⟩ := Finset.card_pos.mp hdeg_pos
  have hadj_uv₁ : G.Adj u v₁S.1 :=
    (A₁.toSimpleGraph.mem_neighborFinset ⟨uS, huS⟩ ⟨v₁S, hv₁S⟩).mp hv₁_mem
  have hv₁_ne_u : v₁S.1 ≠ u := (G.ne_of_adj hadj_uv₁).symm
  have hv₁_ne_y : v₁S.1 ≠ y := (Finset.mem_erase.mp (Finset.mem_coe.mp v₁S.2)).1
  have hv₁V₁ : v₁S.1 ∈ V₁ := (Finset.mem_erase.mp (Finset.mem_coe.mp v₁S.2)).2
  have hv₁_ne_a₂ : v₁S.1 ≠ a₂.1 := fun h => ha₂_not ((Subtype.ext h : v₁S = a₂) ▸ hv₁S)
  let V₁' := V₁.erase u
  have hyV₁' : y ∈ V₁' := Finset.mem_erase.mpr ⟨hu_ne_y.symm, hyV₁⟩
  have hv₁V₁' : v₁S.1 ∈ V₁' := Finset.mem_erase.mpr ⟨hv₁_ne_u, hv₁V₁⟩
  have ha₂V₁' : a₂.1 ∈ V₁' := Finset.mem_erase.mpr ⟨hu_ne_a₂.symm, ha₂V₁⟩
  have hV₁'_card : 2 ≤ V₁'.card := by
    have hsub : ({y, v₁S.1} : Finset V) ⊆ V₁' := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact hyV₁'
      · exact Finset.mem_singleton.mp h ▸ hv₁V₁'
    rw [← Finset.card_pair hv₁_ne_y.symm]
    exact Finset.card_le_card hsub
  have hex_b₀ : (V₂.erase w).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    apply hw_cut
    intro a _
    have ha : a.1 ∈ (∅ : Finset V) := hem ▸ Finset.mem_coe.mp a.2
    exact (Finset.notMem_empty a.1 ha).elim
  obtain ⟨b₀, hb₀⟩ := hex_b₀
  have hV₁'_le : V₁'.card ≤ Fintype.card V - 2 := by
    have hwV₂ : w ∈ V₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwV₁⟩
    have hb₀w : b₀ ≠ w := (Finset.mem_erase.mp hb₀).1
    have hb₀V₂ : b₀ ∈ V₂ := (Finset.mem_erase.mp hb₀).2
    have h2V₂ : 2 ≤ V₂.card := by
      have hsub : ({w, b₀} : Finset V) ⊆ V₂ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | h
        · exact hwV₂
        · exact Finset.mem_singleton.mp h ▸ hb₀V₂
      rw [← Finset.card_pair hb₀w.symm]
      exact Finset.card_le_card hsub
    have hV₂_card : V₂.card = Fintype.card V - V₁.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hV₁_er : V₁'.card + 1 = V₁.card := Finset.card_erase_add_one huV₁
    omega
  have hconn₁' : (G.induce (V₁' : Set V)).Connected := by
    let y' : ↥(V₁' : Set V) := ⟨y, hyV₁'⟩
    refine (connected_iff_exists_forall_reachable _).mpr ⟨y', fun z₁ => ?_⟩
    by_contra hnr
    let K := (G.induce (V₁' : Set V)).connectedComponentMk z₁
    have hy_not_K : y' ∉ K.supp := fun hyK =>
      hnr (ConnectedComponent.exact ((K.mem_supp_iff y').mp hyK))
    have hz₁_ne_y : z₁.1 ≠ y := fun h =>
      hy_not_K ((Subtype.ext h.symm : y' = z₁) ▸ (rfl : z₁ ∈ K.supp))
    have hz₁_nadj_y : ¬ G.Adj y z₁.1 := fun hadj =>
      hy_not_K (K.mem_supp_of_adj_mem_supp (rfl : z₁ ∈ K.supp) (hadj.symm :
        (G.induce (V₁' : Set V)).Adj z₁ y'))
    have h3 := hinter hz₁_ne_y.symm hz₁_nadj_y
    have hsub : G.neighborFinset y ∩ G.neighborFinset z₁.1 ⊆ {u, w} := by
      intro q hq
      obtain ⟨hqy, hqz⟩ := Finset.mem_inter.mp hq
      have hGyq : G.Adj y q := (G.mem_neighborFinset y q).mp hqy
      have hGzq : G.Adj z₁.1 q := (G.mem_neighborFinset z₁.1 q).mp hqz
      by_cases hqV₁ : q ∈ V₁
      · by_cases hqu : q = u
        · exact hqu ▸ Finset.mem_insert_self _ _
        · have hqV₁' : q ∈ V₁' := Finset.mem_erase.mpr ⟨hqu, hqV₁⟩
          have hqK : ⟨q, Finset.mem_coe.mpr hqV₁'⟩ ∈ K.supp :=
            K.mem_supp_of_adj_mem_supp (rfl : z₁ ∈ K.supp)
              (hGzq : (G.induce (V₁' : Set V)).Adj z₁ ⟨q, Finset.mem_coe.mpr hqV₁'⟩)
          exact (hy_not_K (K.mem_supp_of_adj_mem_supp hqK
            (hGyq.symm : (G.induce (V₁' : Set V)).Adj ⟨q, Finset.mem_coe.mpr hqV₁'⟩ y'))).elim
      · by_cases hqw : q = w
        · exact hqw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact (hy_only q hqV₁ hqw hGyq).elim
    have hle := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  have h2_ua₂ := common_V₂_of_diff_cut_comp hinter hw_only huS ha₂_not
  have hconn₂' : (G.induce (V₁' : Set V)ᶜ).Connected := by
    have hs : (V₁' : Set V)ᶜ = insert u (V₁ : Set V)ᶜ := by
      ext z; simp [V₁', Set.mem_compl_iff]; tauto
    rw [hs]
    obtain ⟨bu, hbu_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) h2_ua₂)
    obtain ⟨hbuN, hbuV₂⟩ := Finset.mem_inter.mp hbu_mem
    have hbu_not_V₁ : bu ∉ V₁ := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp hbuV₂).2).2 h
    have hGubu : G.Adj u bu := (G.mem_neighborFinset u bu).mp (Finset.mem_inter.mp hbuN).1
    refine (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨bu, Set.mem_insert_of_mem _ hbu_not_V₁⟩, fun ⟨z, hz⟩ => ?_⟩
    rcases Set.mem_insert_iff.mp hz with hzu | hz
    · exact Adj.reachable (G := G.induce (insert u (V₁ : Set V)ᶜ))
        (show G.Adj bu z from hzu ▸ hGubu.symm)
    · have hr := hmin.inFamily.connected_right ⟨bu, hbu_not_V₁⟩ ⟨z, hz⟩
      let emb : G.induce (V₁ : Set V)ᶜ →g G.induce (insert u (V₁ : Set V)ᶜ) :=
        { toFun := fun q => ⟨q.1, Set.mem_insert_of_mem _ q.2⟩
          map_rel' := fun h => h }
      exact hr.map emb
  let B' := bipartiteCutGraph G (V₁' : Set V) (V₁' : Set V)ᶜ
  have h2_v₁a₂ := common_V₂_of_diff_cut_comp hinter hw_only hv₁S ha₂_not
  obtain ⟨R₂, hR₂sub, hR₂card⟩ := Finset.exists_subset_card_eq h2_v₁a₂
  obtain ⟨b₁, b₂, hb₁₂, rfl⟩ := Finset.card_eq_two.mp hR₂card
  have hb₁_mem := hR₂sub (Finset.mem_insert_self _ _)
  have hb₂_mem := hR₂sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨hb₁N, hb₁V₂⟩ := Finset.mem_inter.mp hb₁_mem
  obtain ⟨hb₂N, hb₂V₂⟩ := Finset.mem_inter.mp hb₂_mem
  have hb₁V₁'c : b₁ ∈ (V₁' : Set V)ᶜ := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb₁V₂).2).2 (Finset.mem_erase.mp h).2
  have hb₂V₁'c : b₂ ∈ (V₁' : Set V)ᶜ := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb₂V₂).2).2 (Finset.mem_erase.mp h).2
  have hv₁b₁ : G.Adj v₁S.1 b₁ := (G.mem_neighborFinset v₁S.1 b₁).mp (Finset.mem_inter.mp hb₁N).1
  have ha₂b₁ : G.Adj a₂.1 b₁ := (G.mem_neighborFinset a₂.1 b₁).mp (Finset.mem_inter.mp hb₁N).2
  have hv₁b₂ : G.Adj v₁S.1 b₂ := (G.mem_neighborFinset v₁S.1 b₂).mp (Finset.mem_inter.mp hb₂N).1
  have ha₂b₂ : G.Adj a₂.1 b₂ := (G.mem_neighborFinset a₂.1 b₂).mp (Finset.mem_inter.mp hb₂N).2
  obtain ⟨c', hc'⟩ := exists_fourCycle_bipartiteCutGraph disjoint_compl_right
    (hv₁V₁' : v₁S.1 ∈ (V₁' : Set V)) (ha₂V₁' : a₂.1 ∈ (V₁' : Set V)) hv₁_ne_a₂
    hb₁V₁'c hb₂V₁'c hb₁₂ hv₁b₁ ha₂b₁.symm ha₂b₂ hv₁b₂.symm
  let v₁B' : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ) := bipVertex V₁' v₁S.1
  let a₂B' : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ) := bipVertex V₁' a₂.1
  let uB' : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ) := bipVertex V₁' u
  let yB' : ↥((V₁' : Set V) ∪ (V₁' : Set V)ᶜ) := bipVertex V₁' y
  have huV₁'c : u ∈ (V₁' : Set V)ᶜ := Finset.notMem_erase u V₁
  have hwV₁'c : w ∈ (V₁' : Set V)ᶜ := fun h => hwV₁ (Finset.mem_erase.mp h).2
  have hr_a₂ : B'.Reachable v₁B' a₂B' := by
    have e1 : B'.Adj v₁B' (bipVertex V₁' b₁) := ⟨hv₁b₁, .inl ⟨hv₁V₁', hb₁V₁'c⟩⟩
    have e2 : B'.Adj (bipVertex V₁' b₁) a₂B' := ⟨ha₂b₁.symm, .inr ⟨hb₁V₁'c, ha₂V₁'⟩⟩
    exact e1.reachable.trans e2.reachable
  have hr_u : B'.Reachable v₁B' uB' :=
    Adj.reachable (G := B') ⟨hadj_uv₁.symm, .inl ⟨hv₁V₁', huV₁'c⟩⟩
  have hr_y : B'.Reachable v₁B' yB' :=
    hr_u.trans (Adj.reachable (G := B') ⟨hGyu.symm, .inr ⟨huV₁'c, hyV₁'⟩⟩)
  have hr_left : ∀ a ∈ V₁', B'.Reachable v₁B' (bipVertex V₁' a) := by
    intro a ha
    by_cases hay : a = y
    · exact hay ▸ hr_y
    · have haS₁ : a ∈ S₁ :=
        Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hay, (Finset.mem_erase.mp ha).2⟩)
      by_cases haA₁ : ⟨a, haS₁⟩ ∈ A₁.supp
      · have h2_aa₂ := common_V₂_of_diff_cut_comp hinter hw_only haA₁ ha₂_not
        obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) h2_aa₂)
        obtain ⟨hbN, hbV₂⟩ := Finset.mem_inter.mp hb_mem
        have hbV₁'c : b ∈ (V₁' : Set V)ᶜ := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp hbV₂).2).2 (Finset.mem_erase.mp h).2
        have hab : G.Adj a b := (G.mem_neighborFinset a b).mp (Finset.mem_inter.mp hbN).1
        have ha₂b : G.Adj a₂.1 b := (G.mem_neighborFinset a₂.1 b).mp (Finset.mem_inter.mp hbN).2
        have e1 : B'.Adj a₂B' (bipVertex V₁' b) := ⟨ha₂b, .inl ⟨ha₂V₁', hbV₁'c⟩⟩
        have e2 : B'.Adj (bipVertex V₁' b) (bipVertex V₁' a) := ⟨hab.symm, .inr ⟨hbV₁'c, ha⟩⟩
        exact hr_a₂.trans (e1.reachable.trans e2.reachable)
      · have h2_v₁a := common_V₂_of_diff_cut_comp hinter hw_only hv₁S haA₁
        obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) h2_v₁a)
        obtain ⟨hbN, hbV₂⟩ := Finset.mem_inter.mp hb_mem
        have hbV₁'c : b ∈ (V₁' : Set V)ᶜ := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp hbV₂).2).2 (Finset.mem_erase.mp h).2
        have hv₁b : G.Adj v₁S.1 b :=
          (G.mem_neighborFinset v₁S.1 b).mp (Finset.mem_inter.mp hbN).1
        have hab : G.Adj a b := (G.mem_neighborFinset a b).mp (Finset.mem_inter.mp hbN).2
        have e1 : B'.Adj v₁B' (bipVertex V₁' b) := ⟨hv₁b, .inl ⟨hv₁V₁', hbV₁'c⟩⟩
        have e2 : B'.Adj (bipVertex V₁' b) (bipVertex V₁' a) := ⟨hab.symm, .inr ⟨hbV₁'c, ha⟩⟩
        exact e1.reachable.trans e2.reachable
  have hconnB' : B'.Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨v₁B', fun z => ?_⟩
    have hz_eq : z = bipVertex V₁' z.1 := Subtype.ext rfl
    rw [hz_eq]
    by_cases hzV₁' : z.1 ∈ V₁'
    · exact hr_left z.1 hzV₁'
    · by_cases hzu : z.1 = u
      · exact hzu ▸ hr_u
      · by_cases hzw : z.1 = w
        · exact hzw ▸ hr_y.trans (Adj.reachable (G := B') ⟨hGyw, .inl ⟨hyV₁', hwV₁'c⟩⟩)
        · have hzV₁ : z.1 ∉ V₁ := fun h => hzV₁' (Finset.mem_erase.mpr ⟨hzu, h⟩)
          have hzny : z.1 ≠ y := fun h => hzV₁ (h ▸ hyV₁)
          have hznadj_y : ¬ G.Adj y z.1 := hy_only z.1 hzV₁ hzw
          have h3 := hinter hzny.symm hznadj_y
          have hsub : G.neighborFinset y ∩ G.neighborFinset z.1 ⊆
              insert w ((G.neighborFinset z.1 ∩ V₁).erase u) ∪ {u} := by
            intro q hq
            obtain ⟨hqy, hqz⟩ := Finset.mem_inter.mp hq
            have hGyq : G.Adj y q := (G.mem_neighborFinset y q).mp hqy
            have hGzq : G.Adj z.1 q := (G.mem_neighborFinset z.1 q).mp hqz
            by_cases hqu : q = u
            · exact Finset.mem_union_right _ (hqu ▸ Finset.mem_singleton_self _)
            · refine Finset.mem_union_left _ ?_
              by_cases hqw : q = w
              · exact hqw ▸ Finset.mem_insert_self _ _
              · have hqV₁ : q ∈ V₁ := by
                  by_contra hq_not
                  exact hy_only q hq_not hqw hGyq
                exact Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hqu, Finset.mem_inter.mpr ⟨hqz, hqV₁⟩⟩)
          have hle1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hle2 := Finset.card_insert_le w ((G.neighborFinset z.1 ∩ V₁).erase u)
          rw [Finset.card_singleton] at hle1
          obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp (by omega :
            0 < ((G.neighborFinset z.1 ∩ V₁).erase u).card)
          have ha_ne_u := (Finset.mem_erase.mp ha_mem).1
          obtain ⟨haN, haV₁⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp ha_mem).2
          have haV₁' : a ∈ V₁' := Finset.mem_erase.mpr ⟨ha_ne_u, haV₁⟩
          have haz : G.Adj a z.1 := ((G.mem_neighborFinset z.1 a).mp haN).symm
          exact (hr_left a haV₁').trans (Adj.reachable (G := B') ⟨haz, .inl ⟨haV₁', hzV₁'⟩⟩)
  exact not_isMin_of_connected_cycle hmin hT hV₁'_card hV₁'_le hconn₁' hconn₂' hconnB'
    ⟨⟨v₁S.1, Set.mem_union_left _ hv₁V₁'⟩, c', hc'⟩

private lemma false_of_two_tree_both_indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {V₁ : Finset V} (hmin : IsMinExtremalBipSet G V₁)
    {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T ∈ bipTreeComps G V₁)
    {y w : V} (hyV₁ : y ∈ V₁) (hwV₁ : w ∉ V₁) (hGyw : G.Adj y w)
    (hy_only : ∀ b ∉ V₁, b ≠ w → ¬ G.Adj y b)
    (hw_only : ∀ a ∈ V₁, a ≠ y → ¬ G.Adj w a)
    (hind₁ : ∀ a₁ ∈ V₁.erase y, ∀ a₂ ∈ V₁.erase y, ¬ G.Adj a₁ a₂)
    (hind₂ : ∀ b₁ ∈ (Finset.univ \ V₁).erase w, ∀ b₂ ∈ (Finset.univ \ V₁).erase w, ¬ G.Adj b₁ b₂) :
    False := by
  classical
  let V₂ := Finset.univ \ V₁
  have hwV₂ : w ∈ V₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwV₁⟩
  have hnb_left : ∀ a ∈ V₁.erase y, 3 ≤ (G.neighborFinset a ∩ V₂.erase w).card ∧ G.Adj y a := by
    intro a ha
    have ha_ne_y := (Finset.mem_erase.mp ha).1
    have haV₁ := (Finset.mem_erase.mp ha).2
    have hdeg : 4 ≤ G.degree a := le_degree_of_isVertexConnected h4 a
    have hsub : G.neighborFinset a ⊆ insert y (G.neighborFinset a ∩ V₂.erase w) := by
      intro q hq
      have hGaq : G.Adj a q := (G.mem_neighborFinset a q).mp hq
      by_cases hqy : q = y
      · exact hqy ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hq, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩)
        · exact fun hqw => hw_only a haV₁ ha_ne_y (hqw ▸ hGaq.symm)
        · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hqV₁ => ?_⟩
          exact hind₁ a ha q (Finset.mem_erase.mpr ⟨hqy, hqV₁⟩) hGaq
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [G.card_neighborFinset_eq_degree a] at hle
    have h3 : 3 ≤ (G.neighborFinset a ∩ V₂.erase w).card := by omega
    have hGya : G.Adj y a := by
      obtain ⟨p⟩ := hmin.inFamily.connected_left ⟨a, haV₁⟩ ⟨y, hyV₁⟩
      cases p with
      | nil => exact (ha_ne_y rfl).elim
      | @cons _ z _ hadj _ =>
        have hzy : z.1 = y := by
          by_contra hne
          exact hind₁ a ha z.1 (Finset.mem_erase.mpr ⟨hne, z.2⟩) hadj
        have hadj' : G.Adj a z.1 := hadj
        exact (hzy ▸ hadj').symm
    exact ⟨h3, hGya⟩
  have hnb_right : ∀ b ∈ V₂.erase w, 3 ≤ (G.neighborFinset b ∩ V₁.erase y).card ∧ G.Adj w b := by
    intro b hb
    have hb_ne_w := (Finset.mem_erase.mp hb).1
    have hbV₂ := (Finset.mem_erase.mp hb).2
    have hb_not_V₁ : b ∉ V₁ := (Finset.mem_sdiff.mp hbV₂).2
    have hdeg : 4 ≤ G.degree b := le_degree_of_isVertexConnected h4 b
    have hsub : G.neighborFinset b ⊆ insert w (G.neighborFinset b ∩ V₁.erase y) := by
      intro q hq
      have hGbq : G.Adj b q := (G.mem_neighborFinset b q).mp hq
      by_cases hqw : q = w
      · exact hqw ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hq, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩)
        · exact fun hqy => hy_only b hb_not_V₁ hb_ne_w (hqy ▸ hGbq.symm)
        · by_contra hq_not
          exact hind₂ b hb q (Finset.mem_erase.mpr
            ⟨hqw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq_not⟩⟩) hGbq
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [G.card_neighborFinset_eq_degree b] at hle
    have h3 : 3 ≤ (G.neighborFinset b ∩ V₁.erase y).card := by omega
    have hGwb : G.Adj w b := by
      have hbV₁c : b ∈ (V₁ : Set V)ᶜ := hb_not_V₁
      have hwV₁c : w ∈ (V₁ : Set V)ᶜ := hwV₁
      obtain ⟨p⟩ := hmin.inFamily.connected_right ⟨b, hbV₁c⟩ ⟨w, hwV₁c⟩
      cases p with
      | nil => exact (hb_ne_w rfl).elim
      | @cons _ z _ hadj _ =>
        have hzw : z.1 = w := by
          by_contra hne
          exact hind₂ b hb z.1 (Finset.mem_erase.mpr
            ⟨hne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, z.2⟩⟩) hadj
        have hadj' : G.Adj b z.1 := hadj
        exact (hzw ▸ hadj').symm
    exact ⟨h3, hGwb⟩
  have hex_a₁ : (V₁.erase y).Nonempty := by
    rw [← Finset.card_pos]
    have h2 := hmin.inFamily.two_le_card
    have hc := Finset.card_erase_add_one hyV₁
    omega
  obtain ⟨a₁, ha₁_er⟩ := hex_a₁
  have ha₁_ne_y := (Finset.mem_erase.mp ha₁_er).1
  have ha₁V₁ := (Finset.mem_erase.mp ha₁_er).2
  obtain ⟨h3_a₁, hGya₁⟩ := hnb_left a₁ ha₁_er
  obtain ⟨b₁, hb₁_mem⟩ :=
    Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) h3_a₁)
  obtain ⟨hb₁N, hb₁_er⟩ := Finset.mem_inter.mp hb₁_mem
  have ha₁b₁ : G.Adj a₁ b₁ := (G.mem_neighborFinset a₁ b₁).mp hb₁N
  have hb₁_ne_w := (Finset.mem_erase.mp hb₁_er).1
  have hb₁V₂ := (Finset.mem_erase.mp hb₁_er).2
  have hb₁V₁ : b₁ ∉ V₁ := (Finset.mem_sdiff.mp hb₁V₂).2
  obtain ⟨h3_b₁, hGwb₁⟩ := hnb_right b₁ hb₁_er
  have h2_left_rem : 2 ≤ ((G.neighborFinset b₁ ∩ V₁.erase y).erase a₁).card := by
    by_cases ha₁_in : a₁ ∈ G.neighborFinset b₁ ∩ V₁.erase y
    · have hc := Finset.card_erase_add_one ha₁_in
      omega
    · rw [Finset.erase_eq_of_notMem ha₁_in]
      omega
  have h2_right_rem : 2 ≤ ((G.neighborFinset a₁ ∩ V₂.erase w).erase b₁).card := by
    by_cases hb₁_in : b₁ ∈ G.neighborFinset a₁ ∩ V₂.erase w
    · have hc := Finset.card_erase_add_one hb₁_in
      omega
    · rw [Finset.erase_eq_of_notMem hb₁_in]
      omega
  obtain ⟨S₂L, hS₂L_sub, hS₂L_card⟩ := Finset.exists_subset_card_eq h2_left_rem
  obtain ⟨a₂, a₃, ha₂₃, rfl⟩ := Finset.card_eq_two.mp hS₂L_card
  have ha₂_er' := hS₂L_sub (Finset.mem_insert_self _ _)
  have ha₃_er' := hS₂L_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ha₂_not_a₁ : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂_er').1
  have ha₃_not_a₁ : a₃ ≠ a₁ := (Finset.mem_erase.mp ha₃_er').1
  obtain ⟨ha₂N, ha₂_er⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp ha₂_er').2
  obtain ⟨ha₃N, ha₃_er⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp ha₃_er').2
  have ha₂_ne_y := (Finset.mem_erase.mp ha₂_er).1
  have ha₃_ne_y := (Finset.mem_erase.mp ha₃_er).1
  have ha₂V₁ := (Finset.mem_erase.mp ha₂_er).2
  have ha₃V₁ := (Finset.mem_erase.mp ha₃_er).2
  have hb₁a₂ : G.Adj b₁ a₂ := (G.mem_neighborFinset b₁ a₂).mp ha₂N
  have hb₁a₃ : G.Adj b₁ a₃ := (G.mem_neighborFinset b₁ a₃).mp ha₃N
  have hGya₂ : G.Adj y a₂ := (hnb_left a₂ ha₂_er).2
  have hGya₃ : G.Adj y a₃ := (hnb_left a₃ ha₃_er).2
  obtain ⟨S₂R, hS₂R_sub, hS₂R_card⟩ := Finset.exists_subset_card_eq h2_right_rem
  obtain ⟨b₂, b₃, hb₂₃, rfl⟩ := Finset.card_eq_two.mp hS₂R_card
  have hb₂_er' := hS₂R_sub (Finset.mem_insert_self _ _)
  have hb₃_er' := hS₂R_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hb₂_not_b₁ : b₂ ≠ b₁ := (Finset.mem_erase.mp hb₂_er').1
  have hb₃_not_b₁ : b₃ ≠ b₁ := (Finset.mem_erase.mp hb₃_er').1
  obtain ⟨hb₂N, hb₂_er⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hb₂_er').2
  obtain ⟨hb₃N, hb₃_er⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hb₃_er').2
  have hb₂_ne_w := (Finset.mem_erase.mp hb₂_er).1
  have hb₃_ne_w := (Finset.mem_erase.mp hb₃_er).1
  have hb₂V₂ := (Finset.mem_erase.mp hb₂_er).2
  have hb₃V₂ := (Finset.mem_erase.mp hb₃_er).2
  have hb₂_not_V₁ : b₂ ∉ V₁ := (Finset.mem_sdiff.mp hb₂V₂).2
  have hb₃_not_V₁ : b₃ ∉ V₁ := (Finset.mem_sdiff.mp hb₃V₂).2
  have ha₁b₂ : G.Adj a₁ b₂ := (G.mem_neighborFinset a₁ b₂).mp hb₂N
  have ha₁b₃ : G.Adj a₁ b₃ := (G.mem_neighborFinset a₁ b₃).mp hb₃N
  have hGwb₂ : G.Adj w b₂ := (hnb_right b₂ hb₂_er).2
  have hGwb₃ : G.Adj w b₃ := (hnb_right b₃ hb₃_er).2
  let V₁' : Finset V := {y, a₁, w, b₁}
  have hy_ne_w : y ≠ w := fun h => hwV₁ (h ▸ hyV₁)
  have hy_ne_b₁ : y ≠ b₁ := fun h => hb₁V₁ (h ▸ hyV₁)
  have ha₁_ne_w : a₁ ≠ w := fun h => hwV₁ (h ▸ ha₁V₁)
  have ha₁_ne_b₁ : a₁ ≠ b₁ := fun h => hb₁V₁ (h ▸ ha₁V₁)
  have hV₁'_card : V₁'.card = 4 := by
    have h1 : y ∉ ({a₁, w, b₁} : Finset V) := by simp [ha₁_ne_y.symm, hy_ne_w, hy_ne_b₁]
    have h2 : a₁ ∉ ({w, b₁} : Finset V) := by simp [ha₁_ne_w, ha₁_ne_b₁]
    have h3 : w ∉ ({b₁} : Finset V) := by simp [hb₁_ne_w.symm]
    simp [V₁', h1, h2, h3]
  have hV₁'_2 : 2 ≤ V₁'.card := by omega
  have hV₁'_le : V₁'.card ≤ Fintype.card V - 2 := by
    have hsub_c : ({a₂, a₃, b₂, b₃} : Finset V) ⊆ Finset.univ \ V₁' := by
      intro z hz
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzV₁' => ?_⟩
      simp only [V₁', Finset.mem_insert, Finset.mem_singleton] at hzV₁'
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rcases hzV₁' with rfl | rfl | rfl | rfl
        · exact ha₂_ne_y rfl
        · exact ha₂_not_a₁ rfl
        · exact hwV₁ ha₂V₁
        · exact hb₁V₁ ha₂V₁
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · rcases hzV₁' with rfl | rfl | rfl | rfl
          · exact ha₃_ne_y rfl
          · exact ha₃_not_a₁ rfl
          · exact hwV₁ ha₃V₁
          · exact hb₁V₁ ha₃V₁
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · rcases hzV₁' with rfl | rfl | rfl | rfl
            · exact hb₂_not_V₁ hyV₁
            · exact hb₂_not_V₁ ha₁V₁
            · exact hb₂_ne_w rfl
            · exact hb₂_not_b₁ rfl
          · obtain rfl := Finset.mem_singleton.mp hz
            rcases hzV₁' with rfl | rfl | rfl | rfl
            · exact hb₃_not_V₁ hyV₁
            · exact hb₃_not_V₁ ha₁V₁
            · exact hb₃_ne_w rfl
            · exact hb₃_not_b₁ rfl
    have ha₂b₂ : a₂ ≠ b₂ := fun h => hb₂_not_V₁ (h ▸ ha₂V₁)
    have ha₂b₃ : a₂ ≠ b₃ := fun h => hb₃_not_V₁ (h ▸ ha₂V₁)
    have ha₃b₂ : a₃ ≠ b₂ := fun h => hb₂_not_V₁ (h ▸ ha₃V₁)
    have ha₃b₃ : a₃ ≠ b₃ := fun h => hb₃_not_V₁ (h ▸ ha₃V₁)
    have hc4 : ({a₂, a₃, b₂, b₃} : Finset V).card = 4 := by
      have h1 : a₂ ∉ ({a₃, b₂, b₃} : Finset V) := by simp [ha₂₃, ha₂b₂, ha₂b₃]
      have h2 : a₃ ∉ ({b₂, b₃} : Finset V) := by simp [ha₃b₂, ha₃b₃]
      have h3 : b₂ ∉ ({b₃} : Finset V) := by simp [hb₂₃]
      simp [h1, h2, h3]
    have h4c := hc4 ▸ Finset.card_le_card hsub_c
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h4c
    omega
  have hyV₁' : y ∈ (V₁' : Set V) := by simp [V₁']
  have ha₁V₁' : a₁ ∈ (V₁' : Set V) := by simp [V₁']
  have hwV₁' : w ∈ (V₁' : Set V) := by simp [V₁']
  have hb₁V₁' : b₁ ∈ (V₁' : Set V) := by simp [V₁']
  have hconn₁' : (G.induce (V₁' : Set V)).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨y, hyV₁'⟩, fun ⟨z, hz⟩ => ?_⟩
    simp only [V₁', Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Reachable.rfl
    · exact Adj.reachable (G := G.induce (V₁' : Set V))
        (show (G.induce (V₁' : Set V)).Adj ⟨y, hyV₁'⟩ ⟨z, _⟩ from hGya₁)
    · exact Adj.reachable (G := G.induce (V₁' : Set V))
        (show (G.induce (V₁' : Set V)).Adj ⟨y, hyV₁'⟩ ⟨z, _⟩ from hGyw)
    · exact (Adj.reachable (G := G.induce (V₁' : Set V))
          (show (G.induce (V₁' : Set V)).Adj ⟨y, hyV₁'⟩ ⟨a₁, ha₁V₁'⟩ from hGya₁)).trans
        (Adj.reachable (G := G.induce (V₁' : Set V))
          (show (G.induce (V₁' : Set V)).Adj ⟨a₁, ha₁V₁'⟩ ⟨z, _⟩ from ha₁b₁))
  let L_rem := (V₁.erase y).erase a₁
  let R_rem := (V₂.erase w).erase b₁
  have hL_disj : ∀ z ∈ L_rem, z ∈ (V₁' : Set V)ᶜ := by
    intro z hz hzV₁'
    have hza₁ := (Finset.mem_erase.mp hz).1
    have hzy := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzV₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    simp only [V₁', Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hzV₁'
    rcases hzV₁' with rfl | rfl | rfl | rfl
    · exact hzy rfl
    · exact hza₁ rfl
    · exact hwV₁ hzV₁
    · exact hb₁V₁ hzV₁
  have hR_disj : ∀ z ∈ R_rem, z ∈ (V₁' : Set V)ᶜ := by
    intro z hz hzV₁'
    have hzb₁ := (Finset.mem_erase.mp hz).1
    have hzw := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzV₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    have hzV₁ : z ∉ V₁ := (Finset.mem_sdiff.mp hzV₂).2
    simp only [V₁', Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hzV₁'
    rcases hzV₁' with rfl | rfl | rfl | rfl
    · exact hzV₁ hyV₁
    · exact hzV₁ ha₁V₁
    · exact hzw rfl
    · exact hzb₁ rfl
  have ha₂L : a₂ ∈ L_rem := Finset.mem_erase.mpr ⟨ha₂_not_a₁, ha₂_er⟩
  have ha₃L : a₃ ∈ L_rem := Finset.mem_erase.mpr ⟨ha₃_not_a₁, ha₃_er⟩
  have hb₂R : b₂ ∈ R_rem := Finset.mem_erase.mpr ⟨hb₂_not_b₁, hb₂_er⟩
  have hb₃R : b₃ ∈ R_rem := Finset.mem_erase.mpr ⟨hb₃_not_b₁, hb₃_er⟩
  have ha₂V₁'c : a₂ ∈ (V₁' : Set V)ᶜ := hL_disj a₂ ha₂L
  have hconn₂' : (G.induce (V₁' : Set V)ᶜ).Connected := by
    have hreach_L : ∀ z (hz : z ∈ L_rem),
        (G.induce (V₁' : Set V)ᶜ).Reachable ⟨a₂, ha₂V₁'c⟩ ⟨z, hL_disj z hz⟩ := by
      intro z hz
      by_cases hza₂ : z = a₂
      · subst hza₂; exact Reachable.rfl
      · have hz_er := (Finset.mem_erase.mp hz).2
        have hnadj : ¬ G.Adj a₂ z := hind₁ a₂ ha₂_er z hz_er
        have h3 := hinter (Ne.symm hza₂) hnadj
        have hsub : G.neighborFinset a₂ ∩ G.neighborFinset z ⊆
            {y, b₁} ∪ (G.neighborFinset a₂ ∩ G.neighborFinset z ∩ R_rem) := by
          intro q hq
          by_cases hqy : q = y
          · exact Finset.mem_union_left _ (hqy ▸ Finset.mem_insert_self _ _)
          · by_cases hqb₁ : q = b₁
            · exact Finset.mem_union_left _
                (hqb₁ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq,
                Finset.mem_erase.mpr ⟨hqb₁, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩⟩)
              · intro hqw
                have hqa₂ := (G.mem_neighborFinset a₂ q).mp (Finset.mem_inter.mp hq).1
                exact hw_only a₂ ha₂V₁ ha₂_ne_y (hqw ▸ hqa₂.symm)
              · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hqV₁ => ?_⟩
                have hqa₂ := (G.mem_neighborFinset a₂ q).mp (Finset.mem_inter.mp hq).1
                exact hind₁ a₂ ha₂_er q (Finset.mem_erase.mpr ⟨hqy, hqV₁⟩) hqa₂
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hle2 : ({y, b₁} : Finset V).card ≤ 2 := Finset.card_le_two
        obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by omega :
          0 < (G.neighborFinset a₂ ∩ G.neighborFinset z ∩ R_rem).card)
        obtain ⟨hbN, hbR⟩ := Finset.mem_inter.mp hb_mem
        have ha₂b : G.Adj a₂ b := (G.mem_neighborFinset a₂ b).mp (Finset.mem_inter.mp hbN).1
        have hbz : G.Adj b z := ((G.mem_neighborFinset z b).mp (Finset.mem_inter.mp hbN).2).symm
        have e1 : (G.induce (V₁' : Set V)ᶜ).Adj ⟨a₂, ha₂V₁'c⟩ ⟨b, hR_disj b hbR⟩ := ha₂b
        have e2 : (G.induce (V₁' : Set V)ᶜ).Adj ⟨b, hR_disj b hbR⟩ ⟨z, hL_disj z hz⟩ := hbz
        exact e1.reachable.trans e2.reachable
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨a₂, ha₂V₁'c⟩, fun ⟨z, hz⟩ => ?_⟩
    by_cases hzV₁ : z ∈ V₁
    · have hzy : z ≠ y := fun h => hz (h ▸ hyV₁')
      have hza₁ : z ≠ a₁ := fun h => hz (h ▸ ha₁V₁')
      have hzL : z ∈ L_rem :=
        Finset.mem_erase.mpr ⟨hza₁, Finset.mem_erase.mpr ⟨hzy, hzV₁⟩⟩
      exact hreach_L z hzL
    · have hzw : z ≠ w := fun h => hz (h ▸ hwV₁')
      have hzb₁ : z ≠ b₁ := fun h => hz (h ▸ hb₁V₁')
      have hzR : z ∈ R_rem :=
        Finset.mem_erase.mpr ⟨hzb₁, Finset.mem_erase.mpr ⟨hzw,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzV₁⟩⟩⟩
      obtain ⟨h3_z, _⟩ := hnb_right z (Finset.mem_erase.mp hzR).2
      have h2_z : 2 ≤ ((G.neighborFinset z ∩ V₁.erase y).erase a₁).card := by
        by_cases ha₁_in : a₁ ∈ G.neighborFinset z ∩ V₁.erase y
        · have hc := Finset.card_erase_add_one ha₁_in; omega
        · rw [Finset.erase_eq_of_notMem ha₁_in]; omega
      obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp (by omega :
        0 < ((G.neighborFinset z ∩ V₁.erase y).erase a₁).card)
      have ha_ne_a₁ := (Finset.mem_erase.mp ha_mem).1
      obtain ⟨haN, ha_er⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp ha_mem).2
      have haL : a ∈ L_rem := Finset.mem_erase.mpr ⟨ha_ne_a₁, ha_er⟩
      have haz : G.Adj a z := ((G.mem_neighborFinset z a).mp haN).symm
      exact (hreach_L a haL).trans
        (Adj.reachable (G := G.induce (V₁' : Set V)ᶜ) (haz :
          (G.induce (V₁' : Set V)ᶜ).Adj ⟨a, hL_disj a haL⟩ ⟨z, hz⟩))
  let A₁' : Set V := {y, b₁}
  let B₁' : Set V := (L_rem : Set V)
  let A₂' : Set V := {w, a₁}
  let B₂' : Set V := (R_rem : Set V)
  have hA₁' : A₁' ⊆ (V₁' : Set V) := by
    rintro z (rfl | h)
    · exact hyV₁'
    · exact (Set.mem_singleton_iff.mp h) ▸ hb₁V₁'
  have hA₂' : A₂' ⊆ (V₁' : Set V) := by
    rintro z (rfl | h)
    · exact hwV₁'
    · exact (Set.mem_singleton_iff.mp h) ▸ ha₁V₁'
  have hB₁' : B₁' ⊆ (V₁' : Set V)ᶜ := fun z hz => hL_disj z hz
  have hB₂' : B₂' ⊆ (V₁' : Set V)ᶜ := fun z hz => hR_disj z hz
  have hdisj₁' : Disjoint A₁' B₁' := Disjoint.mono hA₁' hB₁' disjoint_compl_right
  have hdisj₂' : Disjoint A₂' B₂' := Disjoint.mono hA₂' hB₂' disjoint_compl_right
  have hcover' : (V₁' : Set V) ∪ (V₁' : Set V)ᶜ ⊆ (A₁' ∪ B₁') ∪ (A₂' ∪ B₂') := by
    intro z _
    by_cases hzy : z = y
    · exact .inl (.inl (hzy ▸ Set.mem_insert _ _))
    · by_cases hzb₁ : z = b₁
      · exact .inl (.inl (hzb₁ ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · by_cases hzw : z = w
        · exact .inr (.inl (hzw ▸ Set.mem_insert _ _))
        · by_cases hza₁ : z = a₁
          · exact .inr (.inl (hza₁ ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          · by_cases hzV₁ : z ∈ V₁
            · exact .inl (.inr (Finset.mem_erase.mpr ⟨hza₁, Finset.mem_erase.mpr ⟨hzy, hzV₁⟩⟩))
            · exact .inr (.inr (Finset.mem_erase.mpr ⟨hzb₁, Finset.mem_erase.mpr
                ⟨hzw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzV₁⟩⟩⟩))
  have hconnB₁' : (bipartiteCutGraph G A₁' B₁').Connected := by
    let yB : ↥(A₁' ∪ B₁') := ⟨y, Set.mem_union_left B₁' (Set.mem_insert _ _)⟩
    let b₁B : ↥(A₁' ∪ B₁') :=
      ⟨b₁, Set.mem_union_left B₁' (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let a₂B : ↥(A₁' ∪ B₁') := ⟨a₂, Set.mem_union_right A₁' ha₂L⟩
    have hyb₁ : (bipartiteCutGraph G A₁' B₁').Reachable yB b₁B := by
      have e1 : (bipartiteCutGraph G A₁' B₁').Adj yB a₂B :=
        ⟨hGya₂, .inl ⟨Set.mem_insert _ _, ha₂L⟩⟩
      have e2 : (bipartiteCutGraph G A₁' B₁').Adj a₂B b₁B :=
        ⟨hb₁a₂.symm, .inr ⟨ha₂L, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩⟩
      exact e1.reachable.trans e2.reachable
    refine (connected_iff_exists_forall_reachable _).mpr ⟨yB, fun ⟨z, hz⟩ => ?_⟩
    rcases hz with hzA | hzB
    · rcases hzA with rfl | h
      · exact Reachable.rfl
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact hyb₁
    · have hGz : G.Adj y z := (hnb_left z (Finset.mem_erase.mp hzB).2).2
      exact Adj.reachable (G := bipartiteCutGraph G A₁' B₁') ⟨hGz, .inl ⟨Set.mem_insert _ _, hzB⟩⟩
  obtain ⟨c₁, hc₁⟩ := exists_fourCycle_bipartiteCutGraph hdisj₁'
    (Set.mem_insert y {b₁}) (Set.mem_insert_of_mem y (Set.mem_singleton b₁)) hy_ne_b₁
    (ha₂L : a₂ ∈ B₁') (ha₃L : a₃ ∈ B₁') ha₂₃ hGya₂ hb₁a₂.symm hb₁a₃ hGya₃.symm
  have hconnB₂' : (bipartiteCutGraph G A₂' B₂').Connected := by
    let wB : ↥(A₂' ∪ B₂') := ⟨w, Set.mem_union_left B₂' (Set.mem_insert _ _)⟩
    let a₁B : ↥(A₂' ∪ B₂') :=
      ⟨a₁, Set.mem_union_left B₂' (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let b₂B : ↥(A₂' ∪ B₂') := ⟨b₂, Set.mem_union_right A₂' hb₂R⟩
    have hwa₁ : (bipartiteCutGraph G A₂' B₂').Reachable wB a₁B := by
      have e1 : (bipartiteCutGraph G A₂' B₂').Adj wB b₂B :=
        ⟨hGwb₂, .inl ⟨Set.mem_insert _ _, hb₂R⟩⟩
      have e2 : (bipartiteCutGraph G A₂' B₂').Adj b₂B a₁B :=
        ⟨ha₁b₂.symm, .inr ⟨hb₂R, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩⟩
      exact e1.reachable.trans e2.reachable
    refine (connected_iff_exists_forall_reachable _).mpr ⟨wB, fun ⟨z, hz⟩ => ?_⟩
    rcases hz with hzA | hzB
    · rcases hzA with rfl | h
      · exact Reachable.rfl
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact hwa₁
    · have hGz : G.Adj w z := (hnb_right z (Finset.mem_erase.mp hzB).2).2
      exact Adj.reachable (G := bipartiteCutGraph G A₂' B₂') ⟨hGz, .inl ⟨Set.mem_insert _ _, hzB⟩⟩
  obtain ⟨c₂, hc₂⟩ := exists_fourCycle_bipartiteCutGraph hdisj₂'
    (Set.mem_insert w {a₁}) (Set.mem_insert_of_mem w (Set.mem_singleton a₁)) ha₁_ne_w.symm
    (hb₂R : b₂ ∈ B₂') (hb₃R : b₃ ∈ B₂') hb₂₃ hGwb₂ ha₁b₂.symm ha₁b₃ hGwb₃.symm
  exact not_isMin_of_two_blocks hmin hT hV₁'_2 hV₁'_le hconn₁' hconn₂'
    hA₁' hB₁' hA₂' hB₂' hcover'
    hconnB₁' ⟨⟨y, Set.mem_union_left B₁' (Set.mem_insert _ _)⟩, c₁, hc₁⟩
    hconnB₂' ⟨⟨w, Set.mem_union_left B₂' (Set.mem_insert _ _)⟩, c₂, hc₂⟩

private lemma false_of_ncard_eq_two_ordered {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {V₁ : Finset V} (hmin : IsMinExtremalBipSet G V₁)
    {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T ∈ bipTreeComps G V₁)
    {yB wB : ↥((V₁ : Set V) ∪ (V₁ : Set V)ᶜ)}
    (hyT : yB ∈ T.supp) (hwT : wB ∈ T.supp)
    (hyV₁ : yB.1 ∈ V₁) (hwV₁ : wB.1 ∉ V₁)
    (hByw : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).Adj yB wB)
    (hT_two : ∀ z ∈ T.supp, z = yB ∨ z = wB) :
    False := by
  classical
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  let V₂ := Finset.univ \ V₁
  let y := yB.1
  let w := wB.1
  have hT_tree : T.toSimpleGraph.IsTree := mem_bipTreeComps.mp hT
  have hy_only : ∀ b ∉ V₁, b ≠ w → ¬ G.Adj y b := by
    intro b hb hb_ne hadj
    have hB : B.Adj yB (bipVertex V₁ b) := ⟨hadj, .inl ⟨hyV₁, hb⟩⟩
    have hbT : bipVertex V₁ b ∈ T.supp := T.mem_supp_of_adj_mem_supp hyT hB
    rcases hT_two (bipVertex V₁ b) hbT with heq | heq
    · have hby : b = yB.1 := (bipVertex_coe V₁ b).symm.trans (congrArg Subtype.val heq)
      exact hb (hby ▸ hyV₁)
    · exact hb_ne (congrArg Subtype.val heq)
  have hw_only : ∀ a ∈ V₁, a ≠ y → ¬ G.Adj w a := by
    intro a ha ha_ne hadj
    have hB : B.Adj wB (bipVertex V₁ a) := ⟨hadj, .inr ⟨hwV₁, ha⟩⟩
    have haT : bipVertex V₁ a ∈ T.supp := T.mem_supp_of_adj_mem_supp hwT hB
    rcases hT_two (bipVertex V₁ a) haT with heq | heq
    · exact ha_ne (congrArg Subtype.val heq)
    · have haw : a = wB.1 := (bipVertex_coe V₁ a).symm.trans (congrArg Subtype.val heq)
      exact hwV₁ (haw ▸ ha)
  have hy_uniq : ∃! z, B.Adj yB z := by
    refine ⟨wB, hByw, fun z hz => ?_⟩
    have hzT : z ∈ T.supp := T.mem_supp_of_adj_mem_supp hyT hz
    rcases hT_two z hzT with rfl | rfl
    · exact (B.loopless.irrefl _ hz).elim
    · rfl
  have hw_uniq : ∃! z, B.Adj wB z := by
    refine ⟨yB, hByw.symm, fun z hz => ?_⟩
    have hzT : z ∈ T.supp := T.mem_supp_of_adj_mem_supp hwT hz
    rcases hT_two z hzT with rfl | rfl
    · rfl
    · exact (B.loopless.irrefl _ hz).elim
  have hy_cut : ¬ (G.induce ((V₁.erase y : Finset V) : Set V)).Preconnected := by
    intro hpre
    have hne : Nonempty ↥((V₁.erase y : Finset V) : Set V) := by
      have h2 := hmin.inFamily.two_le_card
      have hc := Finset.card_erase_add_one hyV₁
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by dsimp only [y]; omega : 0 < (V₁.erase y).card)
      exact ⟨⟨a, ha⟩⟩
    have hconn := @Connected.mk _ _ hpre hne
    have hres := weight_lt_of_leaf_not_cut_left hmin.inFamily h4 hT_tree hyV₁
      ((T.mem_supp_iff yB).mp hyT) hy_uniq hconn
    have hle := hmin.le_weight hres.1
    omega
  have hw_cut : ¬ (G.induce ((V₂.erase w : Finset V) : Set V)).Preconnected := by
    intro hpre
    have hwV₂ : w ∈ V₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwV₁⟩
    have hne : Nonempty ↥((V₂.erase w : Finset V) : Set V) := by
      have h2 := hmin.inFamily.two_le_card_sdiff
      have hc := Finset.card_erase_add_one hwV₂
      obtain ⟨b, hb⟩ := Finset.card_pos.mp
        (by dsimp only [V₂] at hc h2 ⊢; omega : 0 < (V₂.erase w).card)
      exact ⟨⟨b, hb⟩⟩
    have hconn := @Connected.mk _ _ hpre hne
    let φ := bipartiteCutGraphComplEquiv G V₁
    obtain ⟨hT₂, _, hw_uniq₂⟩ := compl_tree_transfer hT_tree wB hwT
    have hwB_eq : bipVertex V₂ w = φ wB :=
      Subtype.ext (by dsimp only [φ, w]; rw [bipVertex_coe, bipartiteCutGraphComplEquiv_coe])
    have hres := weight_lt_of_leaf_not_cut_left hmin.compl.inFamily h4 hT₂ hwV₂
      (congrArg _ hwB_eq) (by rw [hwB_eq]; exact hw_uniq₂ hw_uniq) hconn
    have hle := hmin.compl.le_weight hres.1
    omega
  by_cases hex₁ :
      ∃ A₁ : (G.induce ((V₁.erase y : Finset V) : Set V)).ConnectedComponent, 2 ≤ A₁.supp.ncard
  · obtain ⟨A₁, hA₁⟩ := hex₁
    exact false_of_two_tree_exists_comp_two_le hinter hmin hT hyV₁ hwV₁ hByw.1
      hy_only hw_only hy_cut hw_cut hA₁
  · by_cases hex₂ :
        ∃ B₁ : (G.induce ((V₂.erase w : Finset V) : Set V)).ConnectedComponent, 2 ≤ B₁.supp.ncard
    · obtain ⟨B₁, hB₁⟩ := hex₂
      let φ := bipartiteCutGraphComplEquiv G V₁
      let B₂ := bipartiteCutGraph G (V₂ : Set V) (V₂ : Set V)ᶜ
      obtain ⟨hT₂, _, _⟩ := compl_tree_transfer hT_tree wB hwT
      have hT₂_mem : B₂.connectedComponentMk (φ wB) ∈ bipTreeComps G V₂ :=
        mem_bipTreeComps.mpr hT₂
      have hwV₂ : w ∈ V₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwV₁⟩
      have hy_not_V₂ : y ∉ V₂ := fun h => (Finset.mem_sdiff.mp h).2 hyV₁
      have hV₂_sdiff : Finset.univ \ V₂ = V₁ := by
        ext z; simp [V₂]
      exact false_of_two_tree_exists_comp_two_le hinter hmin.compl hT₂_mem hwV₂ hy_not_V₂
        hByw.1.symm
        (fun a ha ha_ne => hw_only a
          (by by_contra hn; exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)) ha_ne)
        (fun b hb hb_ne => hy_only b (Finset.mem_sdiff.mp hb).2 hb_ne)
        hw_cut (hV₂_sdiff.symm ▸ hy_cut) hB₁
    · push Not at hex₁ hex₂
      have hind₁ : ∀ a₁ ∈ V₁.erase y, ∀ a₂ ∈ V₁.erase y, ¬ G.Adj a₁ a₂ := by
        intro a₁ ha₁ a₂ ha₂ hadj
        let C := (G.induce ((V₁.erase y : Finset V) : Set V)).connectedComponentMk ⟨a₁, ha₁⟩
        let _ := Fintype.ofFinite C.supp
        have hlt := hex₁ C
        have ha₁₂ : (⟨a₁, ha₁⟩ : ↥((V₁.erase y : Finset V) : Set V)) ≠ ⟨a₂, ha₂⟩ :=
          fun h => G.ne_of_adj hadj (congrArg Subtype.val h)
        have hm₁ : (⟨a₁, ha₁⟩ : ↥((V₁.erase y : Finset V) : Set V)) ∈ C.supp := rfl
        have hm₂ : (⟨a₂, ha₂⟩ : ↥((V₁.erase y : Finset V) : Set V)) ∈ C.supp :=
          C.mem_supp_of_adj_mem_supp hm₁ (hadj : (G.induce ((V₁.erase y : Finset V) : Set V)).Adj
            ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)
        have h2c : 2 ≤ Fintype.card ↥C.supp := by
          let x₁ : ↥C.supp := ⟨⟨a₁, ha₁⟩, hm₁⟩
          let x₂ : ↥C.supp := ⟨⟨a₂, ha₂⟩, hm₂⟩
          have hx₁₂ : x₁ ≠ x₂ := fun h => ha₁₂ (congrArg Subtype.val h)
          have hle : ({x₁, x₂} : Finset ↥C.supp).card ≤ Fintype.card ↥C.supp := by
            rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
          rw [Finset.card_pair hx₁₂] at hle
          exact hle
        rw [ncard_supp_eq_fintypeCard] at hlt
        omega
      have hind₂ : ∀ b₁ ∈ V₂.erase w, ∀ b₂ ∈ V₂.erase w, ¬ G.Adj b₁ b₂ := by
        intro b₁ hb₁ b₂ hb₂ hadj
        let C := (G.induce ((V₂.erase w : Finset V) : Set V)).connectedComponentMk ⟨b₁, hb₁⟩
        let _ := Fintype.ofFinite C.supp
        have hlt := hex₂ C
        have hb₁₂ : (⟨b₁, hb₁⟩ : ↥((V₂.erase w : Finset V) : Set V)) ≠ ⟨b₂, hb₂⟩ :=
          fun h => G.ne_of_adj hadj (congrArg Subtype.val h)
        have hm₁ : (⟨b₁, hb₁⟩ : ↥((V₂.erase w : Finset V) : Set V)) ∈ C.supp := rfl
        have hm₂ : (⟨b₂, hb₂⟩ : ↥((V₂.erase w : Finset V) : Set V)) ∈ C.supp :=
          C.mem_supp_of_adj_mem_supp hm₁ (hadj : (G.induce ((V₂.erase w : Finset V) : Set V)).Adj
            ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩)
        have h2c : 2 ≤ Fintype.card ↥C.supp := by
          let x₁ : ↥C.supp := ⟨⟨b₁, hb₁⟩, hm₁⟩
          let x₂ : ↥C.supp := ⟨⟨b₂, hb₂⟩, hm₂⟩
          have hx₁₂ : x₁ ≠ x₂ := fun h => hb₁₂ (congrArg Subtype.val h)
          have hle : ({x₁, x₂} : Finset ↥C.supp).card ≤ Fintype.card ↥C.supp := by
            rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
          rw [Finset.card_pair hx₁₂] at hle
          exact hle
        rw [ncard_supp_eq_fintypeCard] at hlt
        omega
      exact false_of_two_tree_both_indep h4 hinter hmin hT hyV₁ hwV₁ hByw.1
        hy_only hw_only hind₁ hind₂

private lemma false_of_ncard_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {V₁ : Finset V} (hmin : IsMinExtremalBipSet G V₁)
    {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T ∈ bipTreeComps G V₁) (h2 : T.supp.ncard = 2) :
    False := by
  classical
  let B := bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ
  let _ := Fintype.ofFinite T.supp
  have hfc : (Finset.univ : Finset ↥T.supp).card = 2 := by
    rw [Finset.card_univ, ← ncard_supp_eq_fintypeCard]
    exact h2
  obtain ⟨uB, vB, huv, hT_univ⟩ := Finset.card_eq_two.mp hfc
  have hT_all : ∀ z ∈ T.supp, z = uB.1 ∨ z = vB.1 := by
    intro z hz
    have hmem : (⟨z, hz⟩ : ↥T.supp) ∈ (Finset.univ : Finset ↥T.supp) := Finset.mem_univ _
    rw [hT_univ, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact .inl (congrArg Subtype.val h)
    · exact .inr (congrArg Subtype.val h)
  have hadj : B.Adj uB.1 vB.1 := by
    obtain ⟨p⟩ := (mem_bipTreeComps.mp hT).connected uB vB
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ z _ hadj _ =>
      have hne : z ≠ uB := fun h => (B.loopless.irrefl uB.1) (h ▸ hadj)
      have hz : z = vB := by
        have hmem : z ∈ (Finset.univ : Finset ↥T.supp) := Finset.mem_univ _
        rw [hT_univ, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hne
      exact hz ▸ hadj
  rcases hadj.2 with ⟨hu₁, hv₂⟩ | ⟨hu₂, hv₁⟩
  · exact false_of_ncard_eq_two_ordered h4 hinter hmin hT uB.2 vB.2 hu₁ hv₂ hadj hT_all
  · exact false_of_ncard_eq_two_ordered h4 hinter hmin hT vB.2 uB.2 hv₁ hu₂ hadj.symm
      (fun z hz => (hT_all z hz).symm)

/-! ### Public theorem: tree components of minimal bipartitions are singletons -/

/-- Every tree component of `bipartiteCutGraph G V₁ V₁ᶜ` in a weight-minimizing bipartition
`V₁` (`IsMinExtremalBipSet G V₁`) has order `1`. -/
theorem card_eq_one_of_mem_bipTreeComps_of_isMinExtremalBipSet
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4)
    (hinter : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card)
    {V₁ : Finset V} (hmin : IsMinExtremalBipSet G V₁)
    {T : (bipartiteCutGraph G (V₁ : Set V) (V₁ : Set V)ᶜ).ConnectedComponent}
    (hT : T ∈ bipTreeComps G V₁) :
    T.supp.ncard = 1 := by
  let _ := Fintype.ofFinite T.supp
  have hpos : 1 ≤ T.supp.ncard := by
    obtain ⟨x, hx⟩ := T.nonempty_supp
    have := Set.ncard_pos T.supp.toFinite |>.mpr ⟨x, hx⟩
    exact this
  rcases lt_or_eq_of_le hpos with h2le | h1
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2le) with h2 | h3
    · exact (false_of_ncard_eq_two h4 hinter hmin hT h2.symm).elim
    · exact (false_of_three_le_ncard h4 hinter hmin (mem_bipTreeComps.mp hT) h3).elim
  · exact h1.symm

end Papers.arxiv_2502_11522

