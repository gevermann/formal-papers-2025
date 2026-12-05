module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Li, Tran Nam Trung, Guangjun Zhu,
   "Associated primes of powers of edge ideals of edge-weighted trees", arXiv:2509.04774v1,
   https://arxiv.org/abs/2509.04774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04774.IncreasingTrees

/-!
# Components of $G_S$ and Strong Vertex Cover Decomposition

Connected-component decomposition of `graphS G ω S`, characterization of strong vertex covers,
and additive decomposition of `sCover G ω C`, split from
`Papers.arxiv_2509_04774.IncreasingTrees`.

## Main declarations

- `Papers.arxiv_2509_04774.isIndepSet_setNeighbor_graphS`,
  `Papers.arxiv_2509_04774.ncard_supp_inter_setNeighbor_le_one`,
  `Papers.arxiv_2509_04774.isRootedIncreasingWeightedTree_connectedComponent_graphS`,
  `Papers.arxiv_2509_04774.isIncreasingWeightedTree_connectedComponent_graphS`
- `Papers.arxiv_2509_04774.compOfSetNeighbor`,
  `Papers.arxiv_2509_04774.injective_compOfSetNeighbor`,
  `Papers.arxiv_2509_04774.isStrongVertexCover_iff_surjective_compOfSetNeighbor`,
  `Papers.arxiv_2509_04774.isStrongVertexCover_iff_card_connectedComponent_eq`,
  `Papers.arxiv_2509_04774.sCover_eq_sum_sRoot`

## Source correspondence

- `\label{components}` (`main.tex`, lines 253–285):
  `isIndepSet_setNeighbor_graphS`, `ncard_supp_inter_setNeighbor_le_one`,
  `isRootedIncreasingWeightedTree_connectedComponent_graphS`,
  `isIncreasingWeightedTree_connectedComponent_graphS`.
- `\label{strong-vc}` (`main.tex`, lines 297–318):
  `compOfSetNeighbor`, `injective_compOfSetNeighbor`,
  `isStrongVertexCover_iff_surjective_compOfSetNeighbor`,
  `isStrongVertexCover_iff_card_connectedComponent_eq`, `sCover_eq_sum_sRoot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_04774

section Section1Components
variable {V : Type*}

/-- For any subset `S` of vertices of an increasing weighted tree `(G, ω)`, its external
neighborhood `N_G(S)` is an independent set in `G_S = graphS G ω S`. -/
theorem isIndepSet_setNeighbor_graphS [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hG : IsIncreasingWeightedTree G ω) {S : Set V} :
    (graphS G ω S).IsIndepSet {x : ↑Sᶜ | x.1 ∈ setNeighbor G S} := by
  classical
  obtain ⟨v, hGv⟩ := isIncreasingWeightedTree_iff.mp hG
  rintro ⟨x, hxS⟩ hx ⟨y, hyS⟩ hy _ hadj
  have hx' : x ∈ setNeighbor G S := hx
  have hy' : y ∈ setNeighbor G S := hy
  have hadj' := graphS_adj.mp hadj
  have hxy_adj : G.Adj x y := hadj'.1
  have hx_lt : ω s(x, y) < nuS G ω S x := hadj'.2.1 hx'
  have hy_lt : ω s(x, y) < nuS G ω S y := hadj'.2.2 hy'
  obtain ⟨z₁, ⟨hz₁S, hxz₁⟩, hz₁_eq⟩ := exists_mem_nuS_eq (ω := ω) hx'
  obtain ⟨z₂, ⟨hz₂S, hyz₂⟩, hz₂_eq⟩ := exists_mem_nuS_eq (ω := ω) hy'
  have hz₁_ne_x : z₁ ≠ x := hxz₁.ne.symm
  have hz₁_ne_y : z₁ ≠ y := fun heq ↦ by subst heq; exact hyS hz₁S
  have hz₂_ne_x : z₂ ≠ x := fun heq ↦ by subst heq; exact hxS hz₂S
  have hz₂_ne_y : z₂ ≠ y := hyz₂.ne.symm
  have hz₁_ne_z₂ : z₁ ≠ z₂ := by
    rintro rfl
    let sub : G.Walk x z₁ := SimpleGraph.Walk.cons hxy_adj (SimpleGraph.Walk.cons hyz₂ .nil)
    have hsub_path : sub.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      change ([x, y, z₁] : List V).Nodup
      simp [hxy_adj.ne, hz₁_ne_x.symm, hz₁_ne_y.symm]
    let tri : G.Walk z₁ z₁ := SimpleGraph.Walk.cons hxz₁.symm sub
    have htri : tri.IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨hsub_path, ?_⟩
      change s(z₁, x) ∉ ([s(x, y), s(y, z₁)] : List (Sym2 V))
      simp [hxy_adj.ne, hz₁_ne_x, hz₁_ne_y]
    exact hGv.isTree.isAcyclic tri htri
  let p : G.Walk z₁ z₂ := SimpleGraph.Walk.cons hxz₁.symm
    (SimpleGraph.Walk.cons hxy_adj (SimpleGraph.Walk.cons hyz₂ .nil))
  have hp : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    change ([z₁, x, y, z₂] : List V).Nodup
    simp [hz₁_ne_x, hz₁_ne_y, hz₁_ne_z₂, hxy_adj.ne, hz₂_ne_x.symm, hz₂_ne_y.symm]
  have hp_len : p.length = 3 := rfl
  have hp0 : p.getVert 0 = z₁ := rfl
  have hp1 : p.getVert 1 = x := rfl
  have hp2 : p.getVert 2 = y := rfl
  have hp3 : p.getVert 3 = z₂ := rfl
  have hstart : ω s(p.getVert 1, p.getVert 2) < ω s(p.getVert 0, p.getVert 1) := by
    rw [hp0, hp1, hp2, Sym2.eq_swap (a := z₁)]
    omega
  have hend : ω s(p.getVert (p.length - 2), p.getVert (p.length - 1)) <
      ω s(p.getVert (p.length - 1), p.getVert p.length) := by
    rw [hp_len, show (3 : ℕ) - 2 = 1 by omega, show (3 : ℕ) - 1 = 2 by omega,
      hp1, hp2, hp3]
    omega
  exact not_exists_valley_path hGv p hp (by omega) hstart hend

/-- Every connected component `K` of `graphS G ω S` in an increasing weighted tree `(G, ω)` contains
at most one vertex belonging to `N_G(S)`. -/
theorem ncard_supp_inter_setNeighbor_le_one [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hG : IsIncreasingWeightedTree G ω) (S : Set V)
    (K : (graphS G ω S).ConnectedComponent) :
    ({x : ↑Sᶜ | x ∈ K.supp ∧ x.1 ∈ setNeighbor G S}).ncard ≤ 1 := by
  classical
  have := Fintype.ofFinite V
  rw [Set.ncard_le_one (Set.toFinite _)]
  rintro ⟨u₁, hu₁S⟩ ⟨hu₁K, hu₁N⟩ ⟨u₂, hu₂S⟩ ⟨hu₂K, hu₂N⟩
  by_contra hne
  have hreach : (graphS G ω S).Reachable ⟨u₁, hu₁S⟩ ⟨u₂, hu₂S⟩ :=
    SimpleGraph.ConnectedComponent.exact (hu₁K.trans hu₂K.symm)
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  have hq_ne : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hq_len1 : 1 ≤ q.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hq_ne
  have hq_len2 : 2 ≤ q.length := by
    by_contra! hlt
    have hq1 : q.length = 1 := by omega
    have hadj : (graphS G ω S).Adj ⟨u₁, hu₁S⟩ ⟨u₂, hu₂S⟩ := by
      have h01 := q.adj_getVert_succ (i := 0) (by omega)
      have hq1_end : q.getVert 1 = ⟨u₂, hu₂S⟩ := by rw [← hq1]; exact q.getVert_length
      simpa [hq1_end] using h01
    exact isIndepSet_setNeighbor_graphS hG hu₁N hu₂N hne hadj
  obtain ⟨v, hGv⟩ := isIncreasingWeightedTree_iff.mp hG
  let p₀ : G.Walk u₁ u₂ := q.map (graphSHom G ω S)
  have hp₀ : p₀.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    change (q.map (graphSHom G ω S)).support.Nodup
    rw [SimpleGraph.Walk.support_map]
    exact hq.support_nodup.map Subtype.val_injective
  have hp₀_len : p₀.length = q.length := SimpleGraph.Walk.length_map _ _
  have hp₀_supp_not_S : ∀ z ∈ p₀.support, z ∉ S := by
    intro z hz
    change z ∈ (q.map (graphSHom G ω S)).support at hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz
    exact hz'
  obtain ⟨z₁, ⟨hz₁S, hxz₁⟩, hz₁_eq⟩ := exists_mem_nuS_eq (ω := ω) hu₁N
  obtain ⟨z₂, ⟨hz₂S, hxz₂⟩, hz₂_eq⟩ := exists_mem_nuS_eq (ω := ω) hu₂N
  have hu₁z₁ : G.Adj u₁ z₁ := hxz₁
  have hu₂z₂ : G.Adj u₂ z₂ := hxz₂
  have hz₁_not_p₀ : z₁ ∉ p₀.support := fun hm ↦ hp₀_supp_not_S z₁ hm hz₁S
  have hz₂_not_p₀ : z₂ ∉ p₀.support := fun hm ↦ hp₀_supp_not_S z₂ hm hz₂S
  have hu₁_ne_z₁ : u₁ ≠ z₁ := hu₁z₁.ne
  have hu₁_ne_u₂ : u₁ ≠ u₂ := fun h ↦ hne (Subtype.ext h)
  have hz₁_ne_z₂ : z₁ ≠ z₂ := by
    rintro rfl
    let p_tail : G.Walk u₁ z₁ := p₀.concat hu₂z₂
    have hp_cat : p_tail.IsPath := hp₀.concat hz₁_not_p₀ hu₂z₂
    let p_loop : G.Walk z₁ z₁ := SimpleGraph.Walk.cons hu₁z₁.symm p_tail
    have hcyc : p_loop.IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨hp_cat, ?_⟩
      intro hmem
      change s(z₁, u₁) ∈ (p₀.concat hu₂z₂).edges at hmem
      rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.edges_append,
        List.mem_append] at hmem
      rcases hmem with h1 | h2
      · exact hz₁_not_p₀ (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h1)
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.mem_singleton] at h2
        rcases Sym2.eq_iff.mp h2 with ⟨hz_u, hu⟩ | ⟨_, hu⟩
        · exact hu₁_ne_z₁ hu
        · exact hu₁_ne_u₂ hu
    exact hGv.isTree.isAcyclic p_loop hcyc
  let p_tail : G.Walk u₁ z₂ := p₀.concat hu₂z₂
  have hp_cat : p_tail.IsPath := hp₀.concat hz₂_not_p₀ hu₂z₂
  let p : G.Walk z₁ z₂ := SimpleGraph.Walk.cons hu₁z₁.symm p_tail
  have hp : p.IsPath := by
    refine SimpleGraph.Walk.IsPath.cons hp_cat ?_
    change z₁ ∉ (p₀.concat hu₂z₂).support
    rw [SimpleGraph.Walk.support_concat]
    simp [hz₁_not_p₀, hz₁_ne_z₂]
  have hp_len : p.length = q.length + 2 := by
    change (p₀.concat hu₂z₂).length + 1 = q.length + 2
    rw [SimpleGraph.Walk.length_concat, hp₀_len]
  have hadj_q01 : (graphS G ω S).Adj ⟨u₁, hu₁S⟩ (q.getVert 1) := by
    simpa using q.adj_getVert_succ (i := 0) (by omega)
  have hadj_qlast : (graphS G ω S).Adj (q.getVert (q.length - 1)) ⟨u₂, hu₂S⟩ := by
    have h := q.adj_getVert_succ (i := q.length - 1) (by omega)
    rw [show q.length - 1 + 1 = q.length by omega, q.getVert_length] at h
    exact h
  have hp_tail_get : ∀ j ≤ p₀.length, p_tail.getVert j = p₀.getVert j := by
    intro j hj
    change (p₀.concat hu₂z₂).getVert j = p₀.getVert j
    rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
    simp [hj]
  have hstart : ω s(p.getVert 1, p.getVert 2) < ω s(p.getVert 0, p.getVert 1) := by
    have hp0 : p.getVert 0 = z₁ := rfl
    have hp1 : p.getVert 1 = p_tail.getVert 0 := rfl
    have hp1' : p_tail.getVert 0 = u₁ := SimpleGraph.Walk.getVert_zero _
    have hp2 : p.getVert 2 = p_tail.getVert 1 := rfl
    have hp2' : p_tail.getVert 1 = (q.getVert 1).1 := by
      rw [hp_tail_get 1 (by omega)]
      exact SimpleGraph.Walk.getVert_map (f := graphSHom G ω S) (p := q) 1
    rw [hp0, hp1, hp1', hp2, hp2', Sym2.eq_swap (a := z₁), ← hz₁_eq]
    exact (graphS_adj.mp hadj_q01).2.1 hu₁N
  have hend : ω s(p.getVert (p.length - 2), p.getVert (p.length - 1)) <
      ω s(p.getVert (p.length - 1), p.getVert p.length) := by
    have hpen : p.getVert (p.length - 1) = u₂ := by
      have : p.length - 1 = p₀.length + 1 := by omega
      rw [this]
      change p_tail.getVert p₀.length = u₂
      rw [hp_tail_get p₀.length le_rfl, p₀.getVert_length]
    have hpen2 : p.getVert (p.length - 2) = (q.getVert (q.length - 1)).1 := by
      have : p.length - 2 = (q.length - 1) + 1 := by omega
      rw [this]
      change p_tail.getVert (q.length - 1) = (q.getVert (q.length - 1)).1
      rw [hp_tail_get (q.length - 1) (by omega)]
      exact SimpleGraph.Walk.getVert_map (f := graphSHom G ω S) (p := q) (q.length - 1)
    have hlast : p.getVert p.length = z₂ := p.getVert_length
    rw [hpen2, hpen, hlast]
    have hz₂_eq' : nuS G ω S u₂ = ω s(u₂, z₂) := hz₂_eq
    have hw_lt : ω s((q.getVert (q.length - 1)).1, u₂) < nuS G ω S u₂ :=
      (graphS_adj.mp hadj_qlast).2.2 hu₂N
    rw [hz₂_eq'] at hw_lt
    exact hw_lt
  exact not_exists_valley_path hGv p hp (by omega) hstart hend

/-- Every connected component `K` of `G_S = graphS G ω S` maps via `graphSHom G ω S` to a
connected subgraph of `G`, and `K.toSimpleGraph` is a tree with positive restricted edge weights. -/
private lemma isTree_and_isPosEdgeWeight_connectedComponent_graphS {G : SimpleGraph V}
    {ω : Sym2 V → ℕ} (hacyc : G.IsAcyclic) (hpos : IsPosEdgeWeight G ω) (S : Set V)
    (K : (graphS G ω S).ConnectedComponent) :
    K.toSimpleGraph.IsTree ∧
      IsPosEdgeWeight K.toSimpleGraph (restrictWeight (fun x : K.supp ↦ x.1.1) ω) := by
  refine ⟨⟨K.connected_toSimpleGraph, ?_⟩, isPosEdgeWeight_iff.mpr fun x y hxy ↦ ?_⟩
  · let φ : K.toSimpleGraph →g G :=
      ⟨fun x ↦ x.1.1, fun h ↦ (graphS_adj.mp h).1⟩
    have hinj : Function.Injective φ := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    exact hacyc.comap φ hinj
  · rw [restrictWeight_mk]
    exact hpos.pos (graphS_adj.mp hxy).1

/-- Any simple path in a connected component `K` of `graphS G ω S` ending at a vertex
`r ∈ setNeighbor G S` is increasing with respect to the restricted edge weights. -/
private lemma isIncreasingWalk_in_connectedComponent_to_setNeighbor [Finite V]
    {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v : V} (hGv : IsRootedIncreasingWeightedTree G ω v)
    {S : Set V} {K : (graphS G ω S).ConnectedComponent} {r : ↑Sᶜ} (hrK : r ∈ K.supp)
    (hrN : r.1 ∈ setNeighbor G S) {u : K.supp} (p : K.toSimpleGraph.Walk u ⟨r, hrK⟩)
    (hp : p.IsPath) :
    IsIncreasingWalk (restrictWeight (fun x : K.supp ↦ x.1.1) ω) p := by
  classical
  rw [isIncreasingWalk_iff_getVert]
  intro i hi
  by_contra! hdrop
  let φ : K.toSimpleGraph →g G := ⟨fun x ↦ x.1.1, fun h ↦ (graphS_adj.mp h).1⟩
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  let q : K.toSimpleGraph.Walk (p.getVert i) ⟨r, hrK⟩ :=
    p.dropUntil (p.getVert i) (p.getVert_mem_support i)
  have hq : q.IsPath := hp.dropUntil _
  have hidx_i : p.support.idxOf (p.getVert i) = i := by
    have hlt : i < p.support.length := by rw [p.length_support]; omega
    have hget : p.support[i] = p.getVert i := (p.getVert_eq_support_getElem (by omega)).symm
    exact hget ▸ hp.support_nodup.idxOf_getElem i hlt
  have hq_len : q.length = p.length - i := by
    change (p.dropUntil (p.getVert i) (p.getVert_mem_support i)).length = p.length - i
    rw [SimpleGraph.Walk.length_dropUntil]
    convert congr_arg (p.length - ·) hidx_i
  have hq_get : ∀ j ≤ q.length, q.getVert j = p.getVert (i + j) := by
    intro j _
    have heq := SimpleGraph.Walk.dropUntil_eq_drop p (p.getVert_mem_support i)
    have hcon := congr_arg (fun walk ↦ walk.getVert j) heq
    rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert] at hcon
    change (p.dropUntil (p.getVert i) (p.getVert_mem_support i)).getVert j = p.getVert (i + j)
    have hidx_i' : @List.idxOf (↥K.supp) instBEqOfDecidableEq (p.getVert i) p.support = i := by
      convert hidx_i
    rw [hcon, hidx_i', add_comm]
  let qG : G.Walk (p.getVert i).1.1 r.1 := q.map φ
  have hqG : qG.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    change (q.map φ).support.Nodup
    rw [SimpleGraph.Walk.support_map]
    exact hq.support_nodup.map hφ_inj
  have hqG_supp_not_S : ∀ z ∈ qG.support, z ∉ S := by
    intro z hz
    change z ∈ (q.map φ).support at hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨⟨z', _⟩, _, rfl⟩ := hz
    exact z'.2
  obtain ⟨z, ⟨hzS, hrz_mem⟩, hz_eq⟩ := exists_mem_nuS_eq (ω := ω) hrN
  have hrz : G.Adj r.1 z := hrz_mem
  have hz_not_qG : z ∉ qG.support := fun hm ↦ hqG_supp_not_S z hm hzS
  let full : G.Walk (p.getVert i).1.1 z := qG.concat hrz
  have hfull : full.IsPath := hqG.concat hz_not_qG hrz
  have hfull_len : full.length = q.length + 1 := by
    change (qG.concat hrz).length = q.length + 1
    rw [SimpleGraph.Walk.length_concat]
    simp [qG]
  have hfull_get : ∀ j ≤ q.length, full.getVert j = (p.getVert (i + j)).1.1 := by
    intro j hj
    change (qG.concat hrz).getVert j = (p.getVert (i + j)).1.1
    have hj' : j ≤ qG.length := by simpa [qG] using hj
    rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
    simp only [hj', ↓reduceIte]
    exact (SimpleGraph.Walk.getVert_map (f := φ) (p := q) j).trans
      (congr_arg (fun x ↦ x.1.1) (hq_get j hj))
  have hfull_end : full.getVert full.length = z := full.getVert_length
  have hstart : ω s(full.getVert 1, full.getVert 2) < ω s(full.getVert 0, full.getVert 1) := by
    rw [hfull_get 0 (by omega), hfull_get 1 (by omega), hfull_get 2 (by omega), add_zero]
    rw [restrictWeight_mk, restrictWeight_mk] at hdrop
    exact hdrop
  have hadj_last : (graphS G ω S).Adj (p.getVert (p.length - 1)).1 r := by
    have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at h
    exact h
  have hend : ω s(full.getVert (full.length - 2), full.getVert (full.length - 1)) <
      ω s(full.getVert (full.length - 1), full.getVert full.length) := by
    rw [hfull_get (full.length - 2) (by omega), hfull_get (full.length - 1) (by omega),
      hfull_end, show i + (full.length - 2) = p.length - 1 by omega,
      show i + (full.length - 1) = p.length by omega, p.getVert_length]
    change ω s((p.getVert (p.length - 1)).1.1, r.1) < ω s(r.1, z)
    rw [← hz_eq]
    exact (graphS_adj.mp hadj_last).2.2 hrN
  exact not_exists_valley_path hGv full hfull (by omega) hstart hend

/-- Every connected component `K` of `G_S = graphS G ω S` is a rooted increasing weighted tree: if
it meets `N_G(S)` at a vertex `r`, it is rooted at `r`, and in all cases it is an increasing
weighted tree. -/
theorem isRootedIncreasingWeightedTree_connectedComponent_graphS [Finite V] {G : SimpleGraph V}
    {ω : Sym2 V → ℕ} (hG : IsIncreasingWeightedTree G ω) (S : Set V)
    (K : (graphS G ω S).ConnectedComponent) :
    (∀ (r : ↑Sᶜ) (hrK : r ∈ K.supp), r.1 ∈ setNeighbor G S →
      IsRootedIncreasingWeightedTree K.toSimpleGraph
        (restrictWeight (fun x : K.supp ↦ x.1.1) ω) ⟨r, hrK⟩) ∧
      IsIncreasingWeightedTree K.toSimpleGraph
        (restrictWeight (fun x : K.supp ↦ x.1.1) ω) := by
  classical
  obtain ⟨v, hGv⟩ := isIncreasingWeightedTree_iff.mp hG
  obtain ⟨hK_tree, hK_pos⟩ :=
    isTree_and_isPosEdgeWeight_connectedComponent_graphS
      hGv.isTree.isAcyclic hGv.isPosEdgeWeight S K
  have hpart1 : ∀ (r : ↑Sᶜ) (hrK : r ∈ K.supp), r.1 ∈ setNeighbor G S →
      IsRootedIncreasingWeightedTree K.toSimpleGraph
        (restrictWeight (fun x : K.supp ↦ x.1.1) ω) ⟨r, hrK⟩ := by
    intro r hrK hrN
    refine isRootedIncreasingWeightedTree_iff.mpr ⟨hK_tree, hK_pos, fun u _ p hp ↦
      isIncreasingWalk_in_connectedComponent_to_setNeighbor hGv hrK hrN p hp⟩
  refine ⟨fun r hrK hrN ↦ hpart1 r hrK hrN, ?_⟩
  by_cases hhas : ∃ r : ↑Sᶜ, r ∈ K.supp ∧ r.1 ∈ setNeighbor G S
  · obtain ⟨r, hrK, hrN⟩ := hhas
    exact isIncreasingWeightedTree_iff.mpr ⟨⟨r, hrK⟩, hpart1 r hrK hrN⟩
  · push Not at hhas
    let H : G.Subgraph :=
      { verts := {u : V | ∃ hx : u ∉ S, (⟨u, hx⟩ : ↑Sᶜ) ∈ K.supp}
        Adj := fun u v ↦ ∃ (hu : u ∉ S) (hv : v ∉ S),
          (⟨u, hu⟩ : ↑Sᶜ) ∈ K.supp ∧ (⟨v, hv⟩ : ↑Sᶜ) ∈ K.supp ∧ G.Adj u v
        adj_sub := fun ⟨_, _, _, _, hadj⟩ ↦ hadj
        edge_vert := fun ⟨hu, _, huK, _, _⟩ ↦ ⟨hu, huK⟩
        symm := ⟨fun _ _ ⟨hu, hv, huK, hvK, hadj⟩ ↦ ⟨hv, hu, hvK, huK, hadj.symm⟩⟩ }
    let hH_iso : K.toSimpleGraph ≃g H.coe :=
      { toFun := fun ⟨⟨u, hu⟩, huK⟩ ↦ ⟨u, hu, huK⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨⟨u, hu.choose⟩, hu.choose_spec⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := by
          rintro ⟨⟨u, hu⟩, huK⟩ ⟨⟨w, hw⟩, hwK⟩
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rcases h with ⟨_, _, _, _, hadj⟩
            exact graphS_adj.mpr ⟨hadj, fun hN ↦ (hhas ⟨u, hu⟩ huK hN).elim,
              fun hN ↦ (hhas ⟨w, hw⟩ hwK hN).elim⟩
          · exact ⟨hu, hw, huK, hwK, (graphS_adj.mp h).1⟩ }
    have hH_conn : H.Connected := by
      have hK_conn := K.connected_toSimpleGraph
      have hne : Nonempty H.verts := (Equiv.nonempty_congr hH_iso.toEquiv).mp hK_conn.nonempty
      have hpre : H.coe.Preconnected := fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ by
        obtain ⟨q⟩ := hK_conn (hH_iso.symm ⟨u, hu⟩) (hH_iso.symm ⟨w, hw⟩)
        exact ⟨(q.map hH_iso.toHom).copy (by simp) (by simp)⟩
      exact ⟨{ preconnected := hpre, nonempty := hne }⟩
    obtain ⟨⟨r, hrH⟩, hr_tree⟩ :=
      isIncreasingWeightedTree_iff.mp (isIncreasingWeightedTree_subgraph hGv H hH_conn)
    refine isIncreasingWeightedTree_iff.mpr ⟨hH_iso.symm ⟨r, hrH⟩,
        isRootedIncreasingWeightedTree_iff.mpr ⟨hK_tree, hK_pos, fun u _ p hp ↦ ?_⟩⟩
    have hp_iso : (p.map hH_iso.toHom).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact hp.support_nodup.map hH_iso.injective
    have h_end_eq : hH_iso (hH_iso.symm ⟨r, hrH⟩) = ⟨r, hrH⟩ := hH_iso.apply_symm_apply _
    let pH := (p.map hH_iso.toHom).copy rfl h_end_eq
    have hpH : pH.IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).mpr hp_iso
    have hinc := isIncreasingWalk_of_isPath_to_root hr_tree pH hpH
    rw [isIncreasingWalk_copy] at hinc
    rw [isIncreasingWalk_iff_getVert]
    rw [isIncreasingWalk_iff_getVert] at hinc
    intro i hi
    have hi_len : i + 2 ≤ (p.map hH_iso.toHom).length := by
      simpa [SimpleGraph.Walk.length_map] using hi
    have hstep := hinc i hi_len
    have h_iso_val : ∀ x : K.supp, (hH_iso.toHom x).1 = x.1.1 := fun _ ↦ rfl
    rw [restrictWeight_mk, restrictWeight_mk, SimpleGraph.Walk.getVert_map,
      SimpleGraph.Walk.getVert_map, SimpleGraph.Walk.getVert_map] at hstep
    rw [restrictWeight_mk, restrictWeight_mk]
    simpa only [h_iso_val] using hstep

/-- Corollary: every connected component of `G_S` is an increasing weighted tree. -/
theorem isIncreasingWeightedTree_connectedComponent_graphS [Finite V] {G : SimpleGraph V}
    {ω : Sym2 V → ℕ} (hG : IsIncreasingWeightedTree G ω) (S : Set V)
    (K : (graphS G ω S).ConnectedComponent) :
    IsIncreasingWeightedTree K.toSimpleGraph (restrictWeight (fun x : K.supp ↦ x.1.1) ω) :=
  (isRootedIncreasingWeightedTree_connectedComponent_graphS hG S K).2

/-- Given a vertex cover `C` of `G` and `x ∈ N_G(V \ C)`, `compOfSetNeighbor G ω C x` is the
connected component of `G_{V \ C}` containing `⟨x, hx⟩`. -/
def compOfSetNeighbor (G : SimpleGraph V) (ω : Sym2 V → ℕ) (C : Set V)
    (x : {u : V // u ∈ setNeighbor G Cᶜ}) : (graphS G ω Cᶜ).ConnectedComponent :=
  (graphS G ω Cᶜ).connectedComponentMk ⟨x.1, (mem_setNeighbor_iff.mp x.2).1⟩

/-- Definitional unfolding of `compOfSetNeighbor`. -/
lemma compOfSetNeighbor_def (G : SimpleGraph V) (ω : Sym2 V → ℕ) (C : Set V)
    (x : {u : V // u ∈ setNeighbor G Cᶜ}) :
    compOfSetNeighbor G ω C x =
      (graphS G ω Cᶜ).connectedComponentMk ⟨x.1, (mem_setNeighbor_iff.mp x.2).1⟩ := by
  rfl

/-- The vertex `x` belongs to the support of its own component `compOfSetNeighbor G ω C x`. -/
lemma mem_supp_compOfSetNeighbor (G : SimpleGraph V) (ω : Sym2 V → ℕ) (C : Set V)
    (x : {u : V // u ∈ setNeighbor G Cᶜ}) :
    (⟨x.1, (mem_setNeighbor_iff.mp x.2).1⟩ : ↑(Cᶜ)ᶜ) ∈ (compOfSetNeighbor G ω C x).supp := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, compOfSetNeighbor_def]

/-- The map `compOfSetNeighbor G ω C` from `N_G(V \ C)` to connected components of `G_{V \ C}` is
injective on an increasing weighted tree. -/
theorem injective_compOfSetNeighbor [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hG : IsIncreasingWeightedTree G ω) (C : Set V) :
    Function.Injective (compOfSetNeighbor G ω C) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hle := ncard_supp_inter_setNeighbor_le_one hG Cᶜ (compOfSetNeighbor G ω C ⟨x, hx⟩)
  rw [Set.ncard_le_one (Set.toFinite _)] at hle
  have hxCc : x ∈ (Cᶜ)ᶜ := (mem_setNeighbor_iff.mp hx).1
  have hyCc : y ∈ (Cᶜ)ᶜ := (mem_setNeighbor_iff.mp hy).1
  have hx_mem : (⟨x, hxCc⟩ : ↑(Cᶜ)ᶜ) ∈
      {z : ↑(Cᶜ)ᶜ | z ∈ (compOfSetNeighbor G ω C ⟨x, hx⟩).supp ∧ z.1 ∈ setNeighbor G Cᶜ} :=
    ⟨by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; rfl, hx⟩
  have hy_mem : (⟨y, hyCc⟩ : ↑(Cᶜ)ᶜ) ∈
      {z : ↑(Cᶜ)ᶜ | z ∈ (compOfSetNeighbor G ω C ⟨x, hx⟩).supp ∧ z.1 ∈ setNeighbor G Cᶜ} :=
    ⟨by rw [hxy, SimpleGraph.ConnectedComponent.mem_supp_iff]; rfl, hy⟩
  have heq := hle _ hx_mem _ hy_mem
  have hval : x = y := congr_arg (fun z : ↑(Cᶜ)ᶜ ↦ z.1) heq
  exact Subtype.ext hval

/-- Helper: lifting a cover bridge path `p : G.Walk w x` into `graphS G ω Cᶜ`. -/
private lemma reachable_graphS_of_isCoverBridgePath {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    {C : Set V} {w x : V} (hwC : w ∈ C) (hxN : x ∈ setNeighbor G Cᶜ)
    {p : G.Walk w x} (hp : IsCoverBridgePath G ω C p) :
    (graphS G ω Cᶜ).Reachable ⟨w, not_not.mpr hwC⟩ ⟨x, (mem_setNeighbor_iff.mp hxN).1⟩ := by
  rcases isCoverBridgePath_iff.mp hp with ⟨hp_path, hp_len, hp_notN, hp_lt⟩
  have hverts_in_C : ∀ i ≤ p.length, p.getVert i ∈ C := by
    intro i hi
    induction i with
    | zero => simpa using hwC
    | succ k ih =>
      have hkC : p.getVert k ∈ C := ih (by omega)
      have hk_notN : p.getVert k ∉ setNeighbor G Cᶜ := hp_notN k (by omega)
      have hadj := p.adj_getVert_succ (i := k) (by omega)
      by_contra hk1
      exact hk_notN (mem_setNeighbor_iff.mpr ⟨not_not.mpr hkC, p.getVert (k + 1), hk1, hadj⟩)
  have hadj_lift : ∀ i (hi : i < p.length),
      (graphS G ω Cᶜ).Adj
        ⟨p.getVert i, not_not.mpr (hverts_in_C i hi.le)⟩
        ⟨p.getVert (i + 1), not_not.mpr (hverts_in_C (i + 1) hi)⟩ := by
    intro i hi
    refine graphS_adj.mpr ⟨p.adj_getVert_succ hi, fun hN ↦ (hp_notN i hi hN).elim, fun hN ↦ ?_⟩
    by_cases hi1 : i + 1 = p.length
    · have hx_eq : p.getVert (i + 1) = x := by rw [hi1]; exact p.getVert_length
      have hpen_eq : i = p.length - 1 := by omega
      change ω s(p.getVert i, p.getVert (i + 1)) < nuS G ω Cᶜ (p.getVert (i + 1))
      have hpen_eq' : ω s(p.getVert i, x) < nuS G ω Cᶜ x := hpen_eq ▸ hp_lt
      simpa [hx_eq] using hpen_eq'
    · exact (hp_notN (i + 1) (by omega) hN).elim
  suffices h : ∀ n (hn : n ≤ p.length),
      (graphS G ω Cᶜ).Reachable ⟨w, not_not.mpr hwC⟩
        ⟨p.getVert n, not_not.mpr (hverts_in_C n hn)⟩ by
    have hfin := h p.length le_rfl
    have h_end : (⟨p.getVert p.length, not_not.mpr (hverts_in_C p.length le_rfl)⟩ : ↑(Cᶜ)ᶜ) =
        ⟨x, (mem_setNeighbor_iff.mp hxN).1⟩ := Subtype.ext p.getVert_length
    rwa [h_end] at hfin
  intro n hn
  induction n with
  | zero =>
    have h0 : (⟨p.getVert 0, not_not.mpr (hverts_in_C 0 hn)⟩ : ↑(Cᶜ)ᶜ) =
        ⟨w, not_not.mpr hwC⟩ := Subtype.ext p.getVert_zero
    rw [h0]
  | succ k ih =>
    exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (hadj_lift k hn))

/-- Characterization of strong vertex covers via surjectivity of `compOfSetNeighbor`: a vertex
cover `C ≠ V` is a strong vertex cover of `G_ω` iff `compOfSetNeighbor G ω C` is surjective (i.e.
a bijection from `N_G(V \ C)` onto the connected components of `G_{V \ C}`). -/
theorem isStrongVertexCover_iff_surjective_compOfSetNeighbor [Finite V] {G : SimpleGraph V}
    {ω : Sym2 V → ℕ} (hG : IsIncreasingWeightedTree G ω) {C : Set V} :
    IsStrongVertexCover G ω C ↔
      G.IsVertexCover C ∧ C ≠ Set.univ ∧ Function.Surjective (compOfSetNeighbor G ω C) := by
  classical
  rw [isStrongVertexCover_iff_forall_bridge]
  refine and_congr_right fun hC ↦ and_congr_right fun hC_ne ↦ ⟨fun hbr K ↦ ?_, fun hsurj w hw ↦ ?_⟩
  · obtain ⟨⟨w, hwCc⟩, hwK⟩ := K.nonempty_supp
    have hwC : w ∈ C := not_not.mp hwCc
    by_cases hwN : w ∈ setNeighbor G Cᶜ
    · refine ⟨⟨w, hwN⟩, ?_⟩
      change (graphS G ω Cᶜ).connectedComponentMk ⟨w, _⟩ = K
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hwK
    · obtain ⟨x, hxN, p, hp⟩ := hbr w ⟨hwC, hwN⟩
      refine ⟨⟨x, hxN⟩, ?_⟩
      have hreach := reachable_graphS_of_isCoverBridgePath hwC hxN hp
      exact (SimpleGraph.ConnectedComponent.sound hreach.symm).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hwK)
  · let K := (graphS G ω Cᶜ).connectedComponentMk ⟨w, not_not.mpr hw.1⟩
    obtain ⟨⟨x, hxN⟩, hxK⟩ := hsurj K
    have hreach : (graphS G ω Cᶜ).Reachable ⟨w, not_not.mpr hw.1⟩
        ⟨x, (mem_setNeighbor_iff.mp hxN).1⟩ :=
      SimpleGraph.ConnectedComponent.exact hxK.symm
    obtain ⟨q, hq⟩ := hreach.exists_isPath
    have hq_ne : ¬ q.Nil := by
      intro hnil
      have hwx : w = x := congr_arg Subtype.val hnil.eq
      exact hw.2 (hwx ▸ hxN)
    have hq_len1 : 1 ≤ q.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hq_ne
    let p : G.Walk w x := q.map (graphSHom G ω Cᶜ)
    refine ⟨x, hxN, p, isCoverBridgePath_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [SimpleGraph.Walk.isPath_def]
      change (q.map (graphSHom G ω Cᶜ)).support.Nodup
      rw [SimpleGraph.Walk.support_map]
      exact hq.support_nodup.map Subtype.val_injective
    · change 1 ≤ (q.map (graphSHom G ω Cᶜ)).length
      rw [SimpleGraph.Walk.length_map]
      exact hq_len1
    · intro i hi
      have hiq : i < q.length := by
        change i < (q.map (graphSHom G ω Cᶜ)).length at hi
        rwa [SimpleGraph.Walk.length_map] at hi
      have hqi_K : q.getVert i ∈ K.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact SimpleGraph.ConnectedComponent.sound
          (q.takeUntil (q.getVert i) (q.getVert_mem_support i)).reachable.symm
      have hx_K : (⟨x, (mem_setNeighbor_iff.mp hxN).1⟩ : ↑(Cᶜ)ᶜ) ∈ K.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact hxK
      intro hqiN
      have hle := ncard_supp_inter_setNeighbor_le_one hG Cᶜ K
      rw [Set.ncard_le_one (Set.toFinite _)] at hle
      have hqiN' : (q.getVert i).1 ∈ setNeighbor G Cᶜ := by
        change (p.getVert i) ∈ setNeighbor G Cᶜ at hqiN
        have hmap : p.getVert i = (q.getVert i).1 :=
          SimpleGraph.Walk.getVert_map (f := graphSHom G ω Cᶜ) (p := q) i
        rwa [hmap] at hqiN
      have h_eq := hle (q.getVert i) ⟨hqi_K, hqiN'⟩ ⟨x, (mem_setNeighbor_iff.mp hxN).1⟩ ⟨hx_K, hxN⟩
      have hq_end : q.getVert q.length = ⟨x, (mem_setNeighbor_iff.mp hxN).1⟩ := q.getVert_length
      have h_vert_eq : q.getVert i = q.getVert q.length := by rw [hq_end]; exact h_eq
      have hinj := hq.getVert_injOn (by simp; omega) (by simp) h_vert_eq
      omega
    · have hadj := q.adj_getVert_succ (i := q.length - 1) (by omega)
      rw [show q.length - 1 + 1 = q.length by omega, q.getVert_length] at hadj
      have hpen : p.getVert (p.length - 1) = (q.getVert (q.length - 1)).1 := by
        change (q.map (graphSHom G ω Cᶜ)).getVert ((q.map (graphSHom G ω Cᶜ)).length - 1) = _
        rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.getVert_map]
        rfl
      rw [hpen]
      exact (graphS_adj.mp hadj).2.2 hxN

/-- Equivalent cardinality characterization of strong vertex covers (`\label{strong-vc}` part (1)):
for a vertex cover `C ≠ V` of an increasing weighted tree `G_ω`, `C` is a strong vertex cover iff
`|π_0(G_{V \ C})| = |N_G(V \ C)|`. -/
theorem isStrongVertexCover_iff_card_connectedComponent_eq [Finite V] {G : SimpleGraph V}
    {ω : Sym2 V → ℕ} (hG : IsIncreasingWeightedTree G ω) {C : Set V} :
    IsStrongVertexCover G ω C ↔
      G.IsVertexCover C ∧ C ≠ Set.univ ∧
        Nat.card (graphS G ω Cᶜ).ConnectedComponent = (setNeighbor G Cᶜ).ncard := by
  have := Fintype.ofFinite V
  rw [isStrongVertexCover_iff_surjective_compOfSetNeighbor hG]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hinj := injective_compOfSetNeighbor hG C
  have hcard_eq : Nat.card {u : V // u ∈ setNeighbor G Cᶜ} = (setNeighbor G Cᶜ).ncard :=
    Nat.card_coe_set_eq (setNeighbor G Cᶜ)
  rw [← hcard_eq]
  refine ⟨fun hsurj ↦ (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)).symm, fun hcard ↦ ?_⟩
  exact ((Nat.bijective_iff_injective_and_card (compOfSetNeighbor G ω C)).mpr
    ⟨hinj, hcard.symm⟩).2

/-- Lifting a cover bridge path `p : G.Walk w x` directly into a path in the component
`K = compOfSetNeighbor G ω C x`. -/
private lemma exists_walk_in_comp_of_isCoverBridgePath {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hacyc : G.IsAcyclic) {C : Set V} {w x : V} (hwC : w ∈ C) (hxN : x ∈ setNeighbor G Cᶜ)
    {p : G.Walk w x} (hp : IsCoverBridgePath G ω C p) :
    let K := compOfSetNeighbor G ω C ⟨x, hxN⟩
    have hwK : (⟨w, not_not.mpr hwC⟩ : ↑(Cᶜ)ᶜ) ∈ K.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact SimpleGraph.ConnectedComponent.sound
        (reachable_graphS_of_isCoverBridgePath hwC hxN hp)
    ∃ q : K.toSimpleGraph.Walk ⟨⟨w, not_not.mpr hwC⟩, hwK⟩
        ⟨⟨x, (mem_setNeighbor_iff.mp hxN).1⟩, rfl⟩,
      q.IsPath ∧ q.length = p.length ∧
        ∀ i ≤ p.length, (q.getVert i).1.1 = p.getVert i := by
  intro K hwK
  obtain ⟨q, hq⟩ := K.connected_toSimpleGraph.exists_isPath ⟨⟨w, not_not.mpr hwC⟩, hwK⟩
    ⟨⟨x, (mem_setNeighbor_iff.mp hxN).1⟩, rfl⟩
  let φ : K.toSimpleGraph →g G := ⟨fun z ↦ z.1.1, fun h ↦ (graphS_adj.mp h).1⟩
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hqG : (q.map φ).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hq.support_nodup.map hφ_inj
  have heq : q.map φ = p := Subtype.mk.inj <|
    hacyc.subsingleton_path w x |>.elim ⟨q.map φ, hqG⟩ ⟨p, (isCoverBridgePath_iff.mp hp).1⟩
  refine ⟨q, hq, ?_, ?_⟩
  · simpa [SimpleGraph.Walk.length_map] using congr_arg SimpleGraph.Walk.length heq
  · intro i _
    have hmap : (q.map φ).getVert i = (q.getVert i).1.1 :=
      SimpleGraph.Walk.getVert_map (f := φ) (p := q) i
    exact hmap.symm.trans (congr_arg (fun walk ↦ walk.getVert i) heq)

/-- For every vertex subset `C` (in particular, every strong vertex cover `C`) of an increasing
weighted tree `G_ω`, the special-vertex count satisfies `s(C) = ∑_{x ∈ N_G(V \ C)} s(x, H_x)`
where `H_x` is the connected component of `G_{V \ C}` containing `x` (`\label{strong-vc}` part (2)).
-/
theorem sCover_eq_sum_sRoot [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hG : IsIncreasingWeightedTree G ω) (C : Set V) :
    sCover G ω C =
      ∑ᶠ x : {u : V // u ∈ setNeighbor G Cᶜ},
        sRoot (compOfSetNeighbor G ω C x).toSimpleGraph
          (restrictWeight (fun z : (compOfSetNeighbor G ω C x).supp ↦ z.1.1) ω)
          ⟨⟨x.1, (mem_setNeighbor_iff.mp x.2).1⟩, mem_supp_compOfSetNeighbor G ω C x⟩ := by
  have := Fintype.ofFinite V
  classical
  have hinj := injective_compOfSetNeighbor hG C
  obtain ⟨v₀, hGv₀⟩ := isIncreasingWeightedTree_iff.mp hG
  let S_x (x : {u : V // u ∈ setNeighbor G Cᶜ}) : Set V :=
    {u : V | ∃ z : (compOfSetNeighbor G ω C x).supp,
      IsSpecialVertexOfRoot (compOfSetNeighbor G ω C x).toSimpleGraph
        (restrictWeight (fun z : (compOfSetNeighbor G ω C x).supp ↦ z.1.1) ω)
        ⟨⟨x.1, (mem_setNeighbor_iff.mp x.2).1⟩, mem_supp_compOfSetNeighbor G ω C x⟩ z ∧
          z.1.1 = u}
  have hunion : {u : V | IsSpecialVertexOfCover G ω C u} = ⋃ x, S_x x := by
    ext u
    simp only [Set.mem_ofPred_eq, isSpecialVertexOfCover_iff, Set.mem_iUnion, S_x,
      isSpecialVertexOfRoot_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨hwC, _⟩, x, hxN, p, hp, hp_len, hp1, hp_eq⟩
      obtain ⟨q, hq_path, hq_len, hq_get⟩ :=
        exists_walk_in_comp_of_isCoverBridgePath hGv₀.isTree.isAcyclic hwC hxN hp
      refine ⟨⟨x, hxN⟩, q.getVert 1, ⟨⟨⟨w, not_not.mpr hwC⟩, ?_⟩, q, hq_path, by omega, rfl, ?_⟩,
        (hq_get 1 (by omega)).trans hp1⟩
      · change (graphS G ω Cᶜ).connectedComponentMk ⟨w, not_not.mpr hwC⟩ =
          compOfSetNeighbor G ω C ⟨x, hxN⟩
        exact SimpleGraph.ConnectedComponent.sound
          (reachable_graphS_of_isCoverBridgePath hwC hxN hp)
      · have h0 := hq_get 0 (by omega)
        have h1 := hq_get 1 (by omega)
        have h2 := hq_get 2 (by omega)
        simpa only [restrictWeight_mk, h0, h1, h2] using hp_eq
    · rintro ⟨⟨x, hxN⟩, ⟨⟨u', hu'Cc⟩, hu'K⟩, ⟨⟨⟨w', hw'Cc⟩, hw'K⟩, q, hq_path, hq_len, hq1,
        hq_eq⟩, rfl⟩
      let K := compOfSetNeighbor G ω C ⟨x, hxN⟩
      have hw'_notN : w' ∉ setNeighbor G Cᶜ := by
        intro hw'N
        have := ncard_supp_inter_setNeighbor_le_one
          (isIncreasingWeightedTree_iff.mpr ⟨v₀, hGv₀⟩) Cᶜ K
        rw [Set.ncard_le_one (Set.toFinite _)] at this
        have hxK : (⟨x, (mem_setNeighbor_iff.mp hxN).1⟩ : ↑(Cᶜ)ᶜ) ∈ K.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; rfl
        have h_eq := this ⟨w', hw'Cc⟩ ⟨hw'K, hw'N⟩ ⟨x, (mem_setNeighbor_iff.mp hxN).1⟩ ⟨hxK, hxN⟩
        have hq_start : q.getVert 0 = ⟨⟨w', hw'Cc⟩, hw'K⟩ := q.getVert_zero
        have hq_end : q.getVert q.length =
            ⟨⟨x, (mem_setNeighbor_iff.mp hxN).1⟩, hxK⟩ := q.getVert_length
        have h0_eq : q.getVert 0 = q.getVert q.length := by
          rw [hq_start, hq_end]; exact Subtype.ext h_eq
        have hinj_q := hq_path.getVert_injOn (by simp) (by simp) h0_eq
        omega
      let φ : K.toSimpleGraph →g G := ⟨fun z ↦ z.1.1, fun h ↦ (graphS_adj.mp h).1⟩
      have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
      let p : G.Walk w' x := q.map φ
      have hp_path : p.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        change (q.map φ).support.Nodup
        rw [SimpleGraph.Walk.support_map]
        exact hq_path.support_nodup.map hφ_inj
      have hp_notN : ∀ i < p.length, p.getVert i ∉ setNeighbor G Cᶜ := by
        intro i hi hiN
        have hiq : i < q.length := by simpa [p] using hi
        have hqi_K : (q.getVert i).1 ∈ K.supp := (q.getVert i).2
        have hxK : (⟨x, (mem_setNeighbor_iff.mp hxN).1⟩ : ↑(Cᶜ)ᶜ) ∈ K.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; rfl
        have hle := ncard_supp_inter_setNeighbor_le_one
          (isIncreasingWeightedTree_iff.mpr ⟨v₀, hGv₀⟩) Cᶜ K
        rw [Set.ncard_le_one (Set.toFinite _)] at hle
        have hiN' : (q.getVert i).1.1 ∈ setNeighbor G Cᶜ := by
          change (q.map φ).getVert i ∈ setNeighbor G Cᶜ at hiN
          rwa [SimpleGraph.Walk.getVert_map] at hiN
        have h_eq := hle (q.getVert i).1 ⟨hqi_K, hiN'⟩
          ⟨x, (mem_setNeighbor_iff.mp hxN).1⟩ ⟨hxK, hxN⟩
        have hq_end : q.getVert q.length =
            ⟨⟨x, (mem_setNeighbor_iff.mp hxN).1⟩, hxK⟩ := q.getVert_length
        have h_vert_eq : q.getVert i = q.getVert q.length := by
          rw [hq_end]; exact Subtype.ext h_eq
        have hinj_q := hq_path.getVert_injOn (by simp; omega) (by simp) h_vert_eq
        omega
      have hp_lt : ω s(p.getVert (p.length - 1), x) < nuS G ω Cᶜ x := by
        have hadj := q.adj_getVert_succ (i := q.length - 1) (by omega)
        rw [show q.length - 1 + 1 = q.length by omega, q.getVert_length] at hadj
        have hpen : p.getVert (p.length - 1) = (q.getVert (q.length - 1)).1.1 := by
          change (q.map φ).getVert ((q.map φ).length - 1) = _
          rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.getVert_map]
          rfl
        rw [hpen]
        exact (graphS_adj.mp hadj).2.2 hxN
      refine ⟨w', ⟨not_not.mp hw'Cc, hw'_notN⟩, x, hxN, p,
        isCoverBridgePath_iff.mpr ⟨hp_path, by simpa [p] using (by omega : 1 ≤ q.length), hp_notN,
          hp_lt⟩,
        by simpa [p] using hq_len, ?_, ?_⟩
      · change (q.map φ).getVert 1 = u'
        rw [SimpleGraph.Walk.getVert_map]
        exact congr_arg (fun z ↦ z.1.1) hq1
      · rw [restrictWeight_mk, restrictWeight_mk] at hq_eq
        change ω s((q.map φ).getVert 0, (q.map φ).getVert 1) =
            ω s((q.map φ).getVert 1, (q.map φ).getVert 2)
        rw [SimpleGraph.Walk.getVert_map, SimpleGraph.Walk.getVert_map,
          SimpleGraph.Walk.getVert_map]
        exact hq_eq
  have hdisj : Pairwise fun x y ↦ Disjoint (S_x x) (S_x y) := by
    intro x y hxy
    rw [Set.disjoint_left]
    rintro u ⟨zx, _, rfl⟩ ⟨zy, _, hzu⟩
    have hcomp : compOfSetNeighbor G ω C x = compOfSetNeighbor G ω C y := by
      have hzx : zx.1 ∈ (compOfSetNeighbor G ω C x).supp := zx.2
      have hzy : zy.1 ∈ (compOfSetNeighbor G ω C y).supp := zy.2
      have hz_eq : zx.1 = zy.1 := Subtype.ext hzu.symm
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hzx hzy
      rw [← hzx, hz_eq, hzy]
    exact hxy (hinj hcomp)
  have h_ncard_iUnion : (⋃ x, S_x x).ncard = ∑ᶠ x, (S_x x).ncard := by
    have hfin : ∀ x, (S_x x).Finite := fun _ ↦ Set.toFinite _
    have htoFinset : (⋃ x, S_x x).toFinset = Finset.univ.biUnion (fun x ↦ (S_x x).toFinset) := by
      ext u; simp
    rw [Set.ncard_eq_toFinset_card' (⋃ x, S_x x), htoFinset, Finset.card_biUnion]
    · simp only [← Set.ncard_eq_toFinset_card', finsum_eq_sum_of_fintype]
    · intro x _ y _ hxy
      simpa [Finset.disjoint_left, Set.disjoint_left] using hdisj hxy
  rw [sCover_def, hunion, h_ncard_iUnion]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sRoot_def]
  refine (Set.ncard_congr (fun z _ ↦ z.1.1) ?_ ?_ ?_).symm
  · exact fun z hz ↦ ⟨z, hz, rfl⟩
  · exact fun a _ b _ h ↦ Subtype.ext (Subtype.ext h)
  · exact fun u ⟨z, hz, hzu⟩ ↦ ⟨z, hz, hzu⟩

end Section1Components

end Papers.arxiv_2509_04774

end

