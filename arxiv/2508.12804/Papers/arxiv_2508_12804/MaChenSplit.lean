module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth, Sandi
   Klavžar, Gang Zhang, "Revisiting d-distance (independent) domination in trees and in
   bipartite graphs", arXiv:2508.12804, https://arxiv.org/abs/2508.12804, DOI:
   https://doi.org/10.1016/j.disc.2025.114972. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12804.PathCorona

/-!
# Bridge-Splitting Helpers and Diameter-$\ge 4$ Decomposition for Ma–Chen Trees

Shared tree bridge-branch / shortest-path walk helpers and the diameter-$\ge 4$ Ma–Chen inductive
decomposition `split_maChenStep_of_two_mul_indepDistDomNum_eq` used in Theorem
`thm:extremal-trees-gamma_1^1` (`MaChenTrees.lean`) and Section 3–4 structural arguments.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Shared Tree Bridge-Reach and Shortest-Path Helpers -/

section TreeSplittingHelpers

private lemma mem_nbrFinset {V : Type*} {G : SimpleGraph V} {v w : V}
    [Fintype (G.neighborSet v)] : w ∈ G.neighborFinset v ↔ G.Adj v w := by
  simp

lemma not_triangle_of_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b c : V} (hab : T.Adj a b) (hbc : T.Adj b c) (hac : T.Adj a c) : False := by
  have hbr := hT.isBridge_of_adj hab
  rw [isBridge_iff] at hbr
  have hac_del : (T.deleteEdges {s(a, b)}).Adj a c := deleteEdges_adj.mpr ⟨hac, fun h ↦ by
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
    · exact hbc.ne rfl
    · exact hab.ne h1⟩
  have hcb_del : (T.deleteEdges {s(a, b)}).Adj c b := deleteEdges_adj.mpr ⟨hbc.symm, fun h ↦ by
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hac.ne h1.symm
    · exact hab.ne h2.symm⟩
  exact hbr ⟨Walk.cons hac_del (Walk.cons hcb_del Walk.nil)⟩

lemma disjoint_bridgeReachSet_of_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {w c₁ c₂ : V} (hc₁ : T.Adj w c₁) (hc₂ : T.Adj w c₂) (hne : c₁ ≠ c₂) :
    Disjoint (T.bridgeReachSet c₁ w) (T.bridgeReachSet c₂ w) := by
  have hpair := hT.pairwise_disjoint_bridgeReachSet_neighborSet w
  exact @hpair ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ (fun h ↦ hne (congrArg Subtype.val h))

lemma mem_bridgeReachSet_compl_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) (z : V) :
    z ∈ T.bridgeReachSet v u ↔ z ∉ T.bridgeReachSet u v := by
  have hcut := (hT.isBridge_of_adj huv).isBridgeCut_bridgeReachSet huv
  exact Set.ext_iff.mp (hcut.compl.bridgeReachSet_eq hT.connected) z

lemma not_mem_bridgeReachSet_right {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) : v ∉ T.bridgeReachSet u v :=
  ((hT.isBridge_of_adj huv).isBridgeCut_bridgeReachSet huv).2.2.1

lemma walk_getVert_dist_le {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {k : ℕ} (hk : k ≤ p.length) :
    G.dist a (p.getVert k) ≤ k ∧ G.dist (p.getVert k) b ≤ p.length - k := by
  induction p generalizing k with
  | nil =>
      simp only [Walk.length_nil, Nat.le_zero] at hk
      subst hk
      simp
  | @cons u w b' huw q ih =>
      cases k with
      | zero => exact ⟨by simp, G.dist_le (Walk.cons huw q)⟩
      | succ k' =>
          simp only [Walk.length_cons, Nat.add_le_add_iff_right] at hk
          obtain ⟨h1, h2⟩ := ih hk
          refine ⟨?_, ?_⟩
          · have htri := huw.reachable.dist_triangle_left (q.getVert k')
            rw [dist_eq_one_iff_adj.mpr huw] at htri
            simpa [Walk.getVert_cons] using
              htri.trans (by omega : 1 + G.dist w (q.getVert k') ≤ k' + 1)
          · simpa [Walk.getVert_cons, Nat.succ_sub_succ_eq_sub] using h2

lemma walk_getVert_dist_split {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b) {k : ℕ} (hk : k ≤ p.length) :
    G.dist a (p.getVert k) = k ∧ G.dist (p.getVert k) b = p.length - k := by
  obtain ⟨h1, h2⟩ := walk_getVert_dist_le p hk
  have htri : p.length ≤ G.dist a (p.getVert k) + G.dist (p.getVert k) b := by
    rw [hp]
    exact hconn.dist_triangle
  omega

end TreeSplittingHelpers

/-! ### 2. Splitting a Tree of Diameter $\ge 4$ into a Ma–Chen Step -/

section MaChenSplitting

theorem split_maChenStep_of_two_mul_indepDistDomNum_eq {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 2 * T.indepDistDomNum 1 = Nat.card V)
    (hdiam : 4 ≤ T.diam) :
    ∃ (m : ℕ) (_ : m < Nat.card V) (T' : SimpleGraph (Fin m)),
      T'.IsTree ∧ ∃ (v' : Fin m), T'.IsSupportVertex v' ∧
        ∃ (t : ℕ), 1 ≤ t ∧ Nonempty (T ≃g maChenStep T' v' t) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hT.connected.nonempty
  have hne_top : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have hcard_fin : 2 * T.indepDistDomNum 1 = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hcard
  obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
  have hplen : p.length = T.diam := hp.trans hxy
  let w₀ := p.getVert 0
  let w₁ := p.getVert 1
  let w₂ := p.getVert 2
  let w₃ := p.getVert 3
  let w₄ := p.getVert 4
  have h01 : T.Adj w₀ w₁ := p.adj_getVert_succ (by omega)
  have h12 : T.Adj w₁ w₂ := p.adj_getVert_succ (by omega)
  have h23 : T.Adj w₂ w₃ := p.adj_getVert_succ (by omega)
  have h34 : T.Adj w₃ w₄ := p.adj_getVert_succ (by omega)
  obtain ⟨hd_w₀, _⟩ := walk_getVert_dist_split hT.connected p hp (k := 0) (by omega)
  obtain ⟨hd_w₁, _⟩ := walk_getVert_dist_split hT.connected p hp (k := 1) (by omega)
  obtain ⟨hd_w₂, hdw₂_y⟩ := walk_getVert_dist_split hT.connected p hp (k := 2) (by omega)
  obtain ⟨hd_w₃, hdw₃_y⟩ := walk_getVert_dist_split hT.connected p hp (k := 3) (by omega)
  obtain ⟨hd_w₄, _⟩ := walk_getVert_dist_split hT.connected p hp (k := 4) (by omega)
  have hw₁₂ : w₁ ≠ w₂ := h12.ne
  have hw₁₃ : w₁ ≠ w₃ := fun h ↦ by
    have h1 : T.dist x w₁ = 1 := hd_w₁
    have h3 : T.dist x w₃ = 3 := hd_w₃
    rw [h] at h1
    omega
  have hw₀₂ : w₀ ≠ w₂ := fun h ↦ by
    have h0 : T.dist x w₀ = 0 := hd_w₀
    have h2 : T.dist x w₂ = 2 := hd_w₂
    rw [h] at h0
    omega
  have hw₃_mem : w₃ ∈ T.bridgeReachSet w₃ w₂ := T.self_mem_bridgeReachSet w₃ w₂
  have hw₄_mem : w₄ ∈ T.bridgeReachSet w₃ w₂ := by
    by_contra hno
    have hmem := (mem_bridgeReachSet_compl_iff hT h23.symm w₄).mpr hno
    have hdist := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj h23) hmem hw₃_mem
    have htri : T.dist x w₄ ≤ T.dist x w₂ + T.dist w₂ w₄ := hT.connected.dist_triangle
    change T.dist x w₄ = 4 at hd_w₄
    change T.dist x w₂ = 2 at hd_w₂
    rw [SimpleGraph.dist_comm (u := w₄) (v := w₃), dist_eq_one_iff_adj.mpr h34,
      SimpleGraph.dist_self, add_zero] at hdist
    rw [SimpleGraph.dist_comm (u := w₂) (v := w₄)] at htri
    omega
  have hy_mem : y ∈ T.bridgeReachSet w₃ w₂ := by
    by_contra hno
    have hmem := (mem_bridgeReachSet_compl_iff hT h23.symm y).mpr hno
    have hdist := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj h23) hmem hw₃_mem
    change T.dist w₂ y = p.length - 2 at hdw₂_y
    change T.dist w₃ y = p.length - 3 at hdw₃_y
    rw [SimpleGraph.dist_comm (u := y) (v := w₃), SimpleGraph.dist_comm (u := y) (v := w₂),
      hdw₂_y, hdw₃_y, hplen] at hdist
    omega
  have hB2_dist : ∀ z ∈ T.bridgeReachSet w₂ w₃, T.dist z w₂ ≤ 2 := fun z hz ↦ by
    have hdist := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj h23) hz hy_mem
    have hle : T.dist z y ≤ T.diam := T.dist_le_diam hne_top
    change T.dist w₃ y = p.length - 3 at hdw₃_y
    rw [hdw₃_y, hplen] at hdist
    omega
  have hchild_branch : ∀ c ∈ T.neighborFinset w₂ \ {w₃},
      (∀ z ∈ T.bridgeReachSet c w₂, z = c ∨ T.Adj c z) ∧
        (∀ z ∈ T.bridgeReachSet c w₂, z ≠ c → T.IsLeaf z) ∧
        (T.IsLeaf c → T.bridgeReachSet c w₂ = {c}) ∧
        (T.IsNonLeaf c → (T.neighborFinset c \ {w₂}).Nonempty ∧
          T.bridgeReachSet c w₂ = insert c (T.neighborFinset c \ {w₂} : Set V)) := by
    intro c hc
    obtain ⟨hc_adj, hcw₃⟩ := Finset.mem_sdiff.mp hc
    rw [mem_nbrFinset] at hc_adj
    have hcw₃_ne : c ≠ w₃ := by simpa using hcw₃
    have hsub : T.bridgeReachSet c w₂ ⊆ T.bridgeReachSet w₂ w₃ := by
      have hbr := Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff h23)
      intro z hz
      rw [hbr]
      exact Set.mem_insert_of_mem _ (Set.mem_biUnion ⟨hc_adj, hcw₃_ne⟩ hz)
    have hz_dist : ∀ z ∈ T.bridgeReachSet c w₂, z = c ∨ T.Adj c z := fun z hz ↦ by
      have hd2 := hB2_dist z (hsub hz)
      have hdist := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hc_adj.symm)
        hz (T.self_mem_bridgeReachSet w₂ c)
      rw [SimpleGraph.dist_self, add_zero] at hdist
      have hdzc : T.dist z c ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdzc with h0 | h1
      · exact Or.inl (hT.connected.dist_eq_zero_iff.mp h0)
      · exact Or.inr (dist_eq_one_iff_adj.mp (by
          rw [SimpleGraph.dist_comm (u := c) (v := z)]; exact h1))
    have hz_leaf : ∀ z ∈ T.bridgeReachSet c w₂, z ≠ c → T.IsLeaf z := fun z hz hzc ↦ by
      have hcz : T.Adj c z := (hz_dist z hz).resolve_left hzc
      refine ⟨c, hcz.symm, fun u hu ↦ ?_⟩
      by_contra huc
      have hcut := (hT.isBridge_of_adj hc_adj.symm).isBridgeCut_bridgeReachSet hc_adj.symm
      have hu_mem : u ∈ T.bridgeReachSet c w₂ := by
        by_contra huno
        obtain ⟨hzc', _⟩ := hcut.2.2.2 hu hz huno
        exact hzc hzc'
      have hcu : T.Adj c u := (hz_dist u hu_mem).resolve_left huc
      exact not_triangle_of_isTree hT hcz hu hcu
    refine ⟨hz_dist, hz_leaf, fun hleaf ↦ ?_, fun hnl ↦ ?_⟩
    · ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz]; exact T.self_mem_bridgeReachSet c w₂⟩
      rcases hz_dist z hz with rfl | hcz
      · rfl
      · exact absurd (hleaf.eq_of_adj hcz hc_adj.symm) fun h ↦
          not_mem_bridgeReachSet_right hT hc_adj.symm (h ▸ hz)
    · obtain ⟨u, hu, v, hv, huv⟩ := isNonLeaf_iff.mp hnl
      have hne_ne : (T.neighborFinset c \ {w₂}).Nonempty := by
        by_cases hu2 : u = w₂
        · refine ⟨v, Finset.mem_sdiff.mpr ⟨mem_nbrFinset.mpr hv, by simp [hu2 ▸ huv.symm]⟩⟩
        · exact ⟨u, Finset.mem_sdiff.mpr ⟨mem_nbrFinset.mpr hu, by simp [hu2]⟩⟩
      refine ⟨hne_ne, Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
      · rcases hz_dist z hz with rfl | hcz
        · exact Set.mem_insert _ _
        · have hzw2 : z ≠ w₂ := fun h ↦ not_mem_bridgeReachSet_right hT hc_adj.symm (h ▸ hz)
          exact Set.mem_insert_of_mem _ ⟨mem_nbrFinset.mpr hcz, by simpa using hzw2⟩
      · rcases hz with rfl | hmem
        · exact T.self_mem_bridgeReachSet _ _
        · obtain ⟨hcz, hzw2⟩ := (by simpa [mem_nbrFinset] using hmem : T.Adj c z ∧ z ≠ w₂)
          have hcut := (hT.isBridge_of_adj hc_adj.symm).isBridgeCut_bridgeReachSet hc_adj.symm
          by_contra hno
          obtain ⟨_, hzw⟩ := hcut.2.2.2 hcz (T.self_mem_bridgeReachSet c w₂) hno
          exact hzw2 hzw
  have hw₁_child : w₁ ∈ T.neighborFinset w₂ \ {w₃} :=
    Finset.mem_sdiff.mpr ⟨mem_nbrFinset.mpr h12.symm, by simpa using hw₁₃⟩
  have hw₁_nl : T.IsNonLeaf w₁ := isNonLeaf_iff.mpr ⟨w₀, h01.symm, w₂, h12, hw₀₂⟩
  let B₃ := T.bridgeReachSet w₃ w₂
  let T'' := T.induce B₃
  have hT'' : T''.IsTree := hT.isTree_induce_bridgeReachSet w₃ w₂
  have hB3_card : 2 ≤ Fintype.card B₃ := Fintype.one_lt_card_iff.mpr
    ⟨⟨w₃, hw₃_mem⟩, ⟨w₄, hw₄_mem⟩, fun h ↦ h34.ne (congrArg Subtype.val h)⟩
  have hBH'' : 2 * T''.indepDistDomNum 1 ≤ Fintype.card B₃ :=
    beineke_henning_conjecture le_rfl hT'' hB3_card
  obtain ⟨D'', hD'', hD''_card⟩ :=
    T''.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos le_rfl
  let C_nl : Finset V := (T.neighborFinset w₂ \ {w₃}).filter fun c ↦ T.IsNonLeaf c
  let L_w2 : Finset V := (T.neighborFinset w₂ \ {w₃}).filter fun c ↦ T.IsLeaf c
  have hw₁_C : w₁ ∈ C_nl := Finset.mem_filter.mpr ⟨hw₁_child, hw₁_nl⟩
  have hCL_disj : Disjoint C_nl L_w2 :=
    Finset.disjoint_filter.mpr fun _ _ hnl hl ↦ hnl.not_isLeaf hl
  have hB3_disj_nw2 : ∀ c ∈ T.neighborFinset w₂ \ {w₃}, c ∉ B₃ := fun c hc hmem ↦ by
    obtain ⟨hc_adj, hcw3⟩ := Finset.mem_sdiff.mp hc
    rw [mem_nbrFinset] at hc_adj
    have hcB2 : c ∈ T.bridgeReachSet w₂ w₃ := by
      have hbr := Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff h23)
      exact (hbr c).mpr (Set.mem_insert_of_mem _ (Set.mem_biUnion ⟨hc_adj, by simpa using hcw3⟩
        (T.self_mem_bridgeReachSet c w₂)))
    exact (mem_bridgeReachSet_compl_iff hT h23 c).mp hmem hcB2
  let D₁ : Finset V := D''.image Subtype.val ∪ (C_nl ∪ L_w2)
  have hD₁_ind : T.IsIndepSet (D₁ : Set V) := by
    intro a ha b hb hne hab
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe,
      Subtype.exists, D₁] at ha hb
    rcases ha with ⟨a', ha'B, ha'D, rfl⟩ | ha <;> rcases hb with ⟨b', hb'B, hb'D, rfl⟩ | hb
    · exact hD''.isIndepSet ha'D hb'D (fun h ↦ hne (congrArg Subtype.val h)) hab
    · have hb_mem : b ∈ T.neighborFinset w₂ \ {w₃} := by
        rcases hb with h | h <;> exact (Finset.mem_filter.mp h).1
      have hcut := (hT.isBridge_of_adj h23).isBridgeCut_bridgeReachSet h23
      have hb_B2 : b ∈ T.bridgeReachSet w₂ w₃ := by
        by_contra hno
        exact hB3_disj_nw2 b hb_mem ((mem_bridgeReachSet_compl_iff hT h23 b).mpr hno)
      obtain ⟨hbw2, _⟩ :=
        hcut.2.2.2 hab.symm hb_B2 ((mem_bridgeReachSet_compl_iff hT h23 a').mp ha'B)
      rw [hbw2] at hb_mem
      exact (mem_nbrFinset.mp (Finset.mem_sdiff.mp hb_mem).1).ne rfl
    · have ha_mem : a ∈ T.neighborFinset w₂ \ {w₃} := by
        rcases ha with h | h <;> exact (Finset.mem_filter.mp h).1
      have hcut := (hT.isBridge_of_adj h23).isBridgeCut_bridgeReachSet h23
      have ha_B2 : a ∈ T.bridgeReachSet w₂ w₃ := by
        by_contra hno
        exact hB3_disj_nw2 a ha_mem ((mem_bridgeReachSet_compl_iff hT h23 a).mpr hno)
      obtain ⟨haw2, _⟩ :=
        hcut.2.2.2 hab ha_B2 ((mem_bridgeReachSet_compl_iff hT h23 b').mp hb'B)
      rw [haw2] at ha_mem
      exact (mem_nbrFinset.mp (Finset.mem_sdiff.mp ha_mem).1).ne rfl
    · have ha_adj : T.Adj w₂ a := by
        rcases ha with h | h <;>
          exact mem_nbrFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
      have hb_adj : T.Adj w₂ b := by
        rcases hb with h | h <;>
          exact mem_nbrFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
      exact not_triangle_of_isTree hT ha_adj hab hb_adj
  have hD₁_dom : T.IsDistDominatingSet 1 (D₁ : Set V) := by
    intro z
    by_cases hz3 : z ∈ B₃
    · obtain ⟨u, huD, hdu⟩ := hD''.isDistDominatingSet ⟨z, hz3⟩
      refine ⟨u.1, Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ huD)), ?_⟩
      by_cases heq : (⟨z, hz3⟩ : B₃) = u
      · have hzu : z = u.1 := congrArg Subtype.val heq
        rw [hzu]; simp
      · have hdist1 : T''.dist ⟨z, hz3⟩ u ≤ 1 := by
          rw [← (hT''.connected ⟨z, hz3⟩ u).coe_dist_eq_edist] at hdu
          exact_mod_cast hdu
        have hpos : 0 < T''.dist ⟨z, hz3⟩ u := Nat.pos_of_ne_zero fun h0 ↦
          heq (hT''.connected.dist_eq_zero_iff.mp h0)
        have hadj : T''.Adj ⟨z, hz3⟩ u := dist_eq_one_iff_adj.mp (by omega)
        exact (edist_eq_one_iff_adj.mpr (show T.Adj z u.1 from hadj)).le
    · have hz2 := (mem_bridgeReachSet_compl_iff hT h23.symm z).mpr hz3
      rw [Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff h23) z] at hz2
      rcases hz2 with rfl | hmem
      · refine ⟨w₁, Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_union_left _ hw₁_C)), (edist_eq_one_iff_adj.mpr h12.symm).le⟩
      · simp only [Set.mem_iUnion, Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff] at hmem
        obtain ⟨c, ⟨hcmem, hcw3⟩, hzc⟩ := hmem
        have hc_sdiff : c ∈ T.neighborFinset w₂ \ {w₃} :=
          Finset.mem_sdiff.mpr ⟨mem_nbrFinset.mpr hcmem, by simpa using hcw3⟩
        rcases (hchild_branch c hc_sdiff).1 z hzc with rfl | hcz
        · have hc_mem : z ∈ C_nl ∪ L_w2 := by
            by_cases hnl : T.IsNonLeaf z
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc_sdiff, hnl⟩)
            · have : Nontrivial V := ⟨⟨w₂, z, hcmem.ne⟩⟩
              have hleaf := not_not.mp ((isNonLeaf_iff_not_isLeaf hT.connected).not.mp hnl)
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc_sdiff, hleaf⟩)
          exact ⟨z, Finset.mem_coe.mpr (Finset.mem_union_right _ hc_mem), by simp⟩
        · have hnl : T.IsNonLeaf c := isNonLeaf_iff.mpr ⟨w₂, hcmem.symm, z, hcz, fun h ↦
            not_mem_bridgeReachSet_right hT hcmem.symm (h ▸ hzc)⟩
          exact ⟨c, Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc_sdiff, hnl⟩))),
            (edist_eq_one_iff_adj.mpr hcz.symm).le⟩
  have hD₁_disj : Disjoint (D''.image Subtype.val) (C_nl ∪ L_w2) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_image, Subtype.exists] at ha1
    obtain ⟨a', ha'B, _, rfl⟩ := ha1
    rcases Finset.mem_union.mp ha2 with h | h <;>
      exact hB3_disj_nw2 a' (Finset.mem_filter.mp h).1 ha'B
  have hD₁_card : D₁.card = D''.card + C_nl.card + L_w2.card := by
    rw [Finset.card_union_of_disjoint hD₁_disj,
      Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_union_of_disjoint hCL_disj]
    omega
  have hle_D1 : T.indepDistDomNum 1 ≤ D''.card + C_nl.card + L_w2.card :=
    (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hD₁_ind, hD₁_dom⟩).trans_eq hD₁_card
  have hV_card : Fintype.card V =
      Fintype.card B₃ + 1 + L_w2.card +
        ∑ c ∈ C_nl, (1 + (T.neighborFinset c \ {w₂}).card) := by
    let B2_fin : Finset V := Finset.univ.filter fun z ↦ z ∈ T.bridgeReachSet w₂ w₃
    let B3_fin : Finset V := Finset.univ.filter fun z ↦ z ∈ B₃
    have hdisj23 : Disjoint B2_fin B3_fin := by
      rw [Finset.disjoint_left]
      intro z hz2 hz3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B2_fin, B3_fin, B₃] at hz2 hz3
      exact (mem_bridgeReachSet_compl_iff hT h23 z).mp hz3 hz2
    have hunion23 : B2_fin ∪ B3_fin = Finset.univ := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        B2_fin, B3_fin, B₃]
      by_cases hz : z ∈ T.bridgeReachSet w₂ w₃
      · exact Or.inl hz
      · exact Or.inr ((mem_bridgeReachSet_compl_iff hT h23 z).mpr hz)
    have hV_split : Fintype.card V = B2_fin.card + Fintype.card B₃ := by
      have hB3_eq : B3_fin.card = Fintype.card B₃ := by simp [B3_fin]
      rw [← hB3_eq, ← Finset.card_union_of_disjoint hdisj23, hunion23, Finset.card_univ]
    let br : V → Finset V := fun c ↦ Finset.univ.filter fun z ↦ z ∈ T.bridgeReachSet c w₂
    have hbr_disj : Set.PairwiseDisjoint (↑(T.neighborFinset w₂ \ {w₃}) : Set V) br := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Finset.mem_coe] at hc₁ hc₂
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, br] at hz1 hz2
      exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne hT
        (mem_nbrFinset.mp (Finset.mem_sdiff.mp hc₁).1)
        (mem_nbrFinset.mp (Finset.mem_sdiff.mp hc₂).1) hne) hz1 hz2
    have hnw2_not_in : w₂ ∉ (T.neighborFinset w₂ \ {w₃}).biUnion br := by
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_and, br]
      intro c hc hmem
      exact not_mem_bridgeReachSet_right hT (mem_nbrFinset.mp (Finset.mem_sdiff.mp hc).1).symm
        hmem
    have hB2_eq : B2_fin = insert w₂ ((T.neighborFinset w₂ \ {w₃}).biUnion br) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_biUnion, B2_fin, br]
      rw [Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff h23) z]
      simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_sdiff, mem_neighborSet,
        Set.mem_singleton_iff, Finset.mem_sdiff, mem_nbrFinset, Finset.mem_singleton]
      exact or_congr_right ⟨fun ⟨c, h1, h2⟩ ↦ ⟨c, h1, h2⟩, fun ⟨c, h1, h2⟩ ↦ ⟨c, h1, h2⟩⟩
    have hnw2_part : T.neighborFinset w₂ \ {w₃} = C_nl ∪ L_w2 := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, C_nl, L_w2]
      refine ⟨fun hc ↦ ?_, fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
      have : Nontrivial V := ⟨⟨w₂, w₃, h23.ne⟩⟩
      by_cases hnl : T.IsNonLeaf c
      · exact Or.inl ⟨hc, hnl⟩
      · exact Or.inr ⟨hc, not_not.mp ((isNonLeaf_iff_not_isLeaf hT.connected).not.mp hnl)⟩
    have hbr_L : ∀ c ∈ L_w2, (br c).card = 1 := fun c hc ↦ by
      have hsc := (hchild_branch c (Finset.mem_filter.mp hc).1).2.2.1 (Finset.mem_filter.mp hc).2
      have hbr_eq : br c = {c} := by
        ext z
        simp only [br, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [hsc]
        rfl
      rw [hbr_eq, Finset.card_singleton]
    have hbr_C : ∀ c ∈ C_nl, (br c).card = 1 + (T.neighborFinset c \ {w₂}).card := fun c hc ↦ by
      have hc_sdiff := (Finset.mem_filter.mp hc).1
      have hsc := (hchild_branch c hc_sdiff).2.2.2 (Finset.mem_filter.mp hc).2
      have hbr_eq : br c = insert c (T.neighborFinset c \ {w₂}) := by
        ext z
        simp only [br, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [Set.ext_iff.mp hsc.2 z]
        simp
      rw [hbr_eq, Finset.card_insert_of_notMem (by simp), add_comm]
    have hB2_card : B2_fin.card =
        1 + L_w2.card + ∑ c ∈ C_nl, (1 + (T.neighborFinset c \ {w₂}).card) := by
      rw [hB2_eq, Finset.card_insert_of_notMem hnw2_not_in,
        Finset.card_biUnion (fun x hx y hy hxy ↦ hbr_disj hx hy hxy), hnw2_part,
        Finset.sum_union hCL_disj, Finset.sum_congr rfl hbr_L, Finset.sum_congr rfl hbr_C,
        Finset.sum_const, smul_eq_mul, mul_one]
      omega
    omega
  let N_w1 : Finset V := T.neighborFinset w₁ \ {w₂}
  let t : ℕ := N_w1.card
  have ht_pos : 1 ≤ t := Finset.card_pos.mpr
    ⟨w₀, Finset.mem_sdiff.mpr ⟨mem_nbrFinset.mpr h01.symm, by simp [hw₀₂]⟩⟩
  have hsum_ge : t + C_nl.card - 1 ≤ ∑ c ∈ C_nl, (T.neighborFinset c \ {w₂}).card := by
    have h_pos : ∀ c ∈ C_nl, 1 ≤ (T.neighborFinset c \ {w₂}).card := fun c hc ↦
      Finset.card_pos.mpr ((hchild_branch c (Finset.mem_filter.mp hc).1).2.2.2
        (Finset.mem_filter.mp hc).2).1
    have hsplit : ∑ c ∈ C_nl, (T.neighborFinset c \ {w₂}).card =
        t + ∑ c ∈ C_nl.erase w₁, (T.neighborFinset c \ {w₂}).card :=
      (Finset.add_sum_erase C_nl (fun c ↦ (T.neighborFinset c \ {w₂}).card) hw₁_C).symm
    have hrest : C_nl.card - 1 ≤ ∑ c ∈ C_nl.erase w₁, (T.neighborFinset c \ {w₂}).card := calc
      C_nl.card - 1 = (C_nl.erase w₁).card := (Finset.card_erase_of_mem hw₁_C).symm
      _ = ∑ _c ∈ C_nl.erase w₁, 1 := by simp
      _ ≤ ∑ c ∈ C_nl.erase w₁, (T.neighborFinset c \ {w₂}).card :=
          Finset.sum_le_sum fun c hc ↦ h_pos c (Finset.mem_of_mem_erase hc)
    omega
  have ht_le_L : t ≤ L_w2.card := by
    have hC_sum : ∑ c ∈ C_nl, (1 + (T.neighborFinset c \ {w₂}).card) =
        C_nl.card + ∑ c ∈ C_nl, (T.neighborFinset c \ {w₂}).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hC_sum] at hV_card
    have h1C : 1 ≤ C_nl.card := Finset.card_pos.mpr ⟨w₁, hw₁_C⟩
    omega
  obtain ⟨S_L, hSL_sub, hSL_card⟩ := Finset.exists_subset_card_eq (by omega : t - 1 ≤ L_w2.card)
  let S_rm : Finset V := insert w₁ (N_w1 ∪ S_L)
  have hw₁_not_NL : w₁ ∉ N_w1 ∪ S_L := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact (mem_nbrFinset.mp (Finset.mem_sdiff.mp h1).1).ne rfl
    · exact hw₁_nl.not_isLeaf (Finset.mem_filter.mp (hSL_sub h2)).2
  have hNL_disj : Disjoint N_w1 S_L := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hzw1 : z ∈ T.bridgeReachSet w₁ w₂ := ((hchild_branch w₁ hw₁_child).2.2.2 hw₁_nl).2.symm ▸
      Set.mem_insert_of_mem _ (by simpa [N_w1] using hz1)
    have hzm := hSL_sub hz2
    have hzw1_ne : z ≠ w₁ := fun h ↦ hw₁_nl.not_isLeaf (h ▸ (Finset.mem_filter.mp hzm).2)
    exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne hT
      (mem_nbrFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzm).1).1) h12.symm
      hzw1_ne) (T.self_mem_bridgeReachSet z w₂) hzw1
  have hSrm_card : S_rm.card = 2 * t := by
    rw [Finset.card_insert_of_notMem hw₁_not_NL, Finset.card_union_of_disjoint hNL_disj, hSL_card]
    omega
  let U : Set V := (T.neighborSet w₂ \ {w₁}) \ (S_L : Set V)
  have hU_sub : U ⊆ T.neighborSet w₂ := fun _ hz ↦ hz.1.1
  have hSrm_compl : (S_rm : Set V)ᶜ = insert w₂ (⋃ z ∈ U, T.bridgeReachSet z w₂) := by
    have hbr_w1 : T.bridgeReachSet w₁ w₂ = insert w₁ (N_w1 : Set V) := by
      simpa [N_w1] using ((hchild_branch w₁ hw₁_child).2.2.2 hw₁_nl).2
    have hbr_SL : ∀ z ∈ S_L, T.bridgeReachSet z w₂ = {z} := fun z hz ↦
      (hchild_branch z (Finset.mem_filter.mp (hSL_sub hz)).1).2.2.1
        (Finset.mem_filter.mp (hSL_sub hz)).2
    have hcompl_w2 : ({w₂}ᶜ : Set V) = ⋃ z ∈ T.neighborSet w₂, T.bridgeReachSet z w₂ :=
      (hT.biUnion_bridgeReachSet_neighborSet w₂).symm
    ext v
    by_cases hvw2 : v = w₂
    · subst hvw2
      refine ⟨fun _ ↦ Set.mem_insert _ _, fun _ hmem ↦ ?_⟩
      simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
        Finset.mem_coe, S_rm] at hmem
      rcases hmem with h | h1 | h2
      · exact h12.ne.symm h
      · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_singleton_self w₂)
      · exact (mem_nbrFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp
          (hSL_sub h2)).1).1).ne rfl
    · have hv_mem := (Set.ext_iff.mp hcompl_w2 v).mp hvw2
      simp only [Set.mem_iUnion, mem_neighborSet] at hv_mem
      obtain ⟨z₀, hz₀_adj, hvz₀⟩ := hv_mem
      have hv_Srm : v ∈ (S_rm : Set V) ↔ z₀ = w₁ ∨ z₀ ∈ S_L := by
        constructor
        · intro hv
          simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
            Finset.mem_coe, S_rm] at hv
          rcases hv with rfl | h1 | h2
          · by_contra hno
            have hne1 : w₁ ≠ z₀ := fun h ↦ hno (Or.inl h.symm)
            exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne hT h12.symm hz₀_adj hne1)
              (T.self_mem_bridgeReachSet w₁ w₂) hvz₀
          · have hv_w1 : v ∈ T.bridgeReachSet w₁ w₂ := hbr_w1.symm ▸ Set.mem_insert_of_mem _ h1
            by_contra hno
            have hne1 : w₁ ≠ z₀ := fun h ↦ hno (Or.inl h.symm)
            exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne hT h12.symm hz₀_adj hne1)
              hv_w1 hvz₀
          · have hv_adj := mem_nbrFinset.mp (Finset.mem_sdiff.mp
              (Finset.mem_filter.mp (hSL_sub h2)).1).1
            have hz2_eq : v = z₀ := by
              by_contra hno
              exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne hT hv_adj hz₀_adj hno)
                (T.self_mem_bridgeReachSet v w₂) hvz₀
            exact Or.inr (hz2_eq ▸ h2)
        · rintro (rfl | hz0)
          · rw [hbr_w1] at hvz₀
            rcases hvz₀ with rfl | hv1
            · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
            · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv1))
          · rw [hbr_SL z₀ hz0] at hvz₀
            rcases hvz₀ with rfl
            exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz0))
      constructor
      · intro hno
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨z₀, ⟨⟨hz₀_adj, fun h ↦
          hno (hv_Srm.mpr (Or.inl h))⟩, fun h ↦ hno (hv_Srm.mpr (Or.inr h))⟩, hvz₀⟩)
      · rintro (rfl | hmem)
        · exact absurd rfl hvw2
        · simp only [Set.mem_iUnion] at hmem
          obtain ⟨z₁, hz₁U, hvz₁⟩ := hmem
          intro hv
          rcases hv_Srm.mp hv with rfl | hz0
          · exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne hT hz₁U.1.1 hz₀_adj
              hz₁U.1.2) hvz₁ hvz₀
          · exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne hT hz₁U.1.1 hz₀_adj
              (fun h ↦ hz₁U.2 (h ▸ hz0))) hvz₁ hvz₀
  have hT'_tree : (T.induce (S_rm : Set V)ᶜ).IsTree := by
    rw [hSrm_compl]
    exact hT.isTree_induce_union_bridgeReachSet w₂ U hU_sub
  let m := Fintype.card {u : V // u ∉ S_rm}
  have hm_lt : m < Nat.card V := by
    have hf : Finset.univ.filter (fun u : V ↦ u ∉ S_rm) = Finset.univ \ S_rm := by ext u; simp
    have hcard_sum : Fintype.card {u : V // u ∉ S_rm} + S_rm.card = Fintype.card V := by
      rw [Fintype.card_subtype, hf, Finset.card_sdiff_of_subset (Finset.subset_univ S_rm),
        Finset.card_univ]
      have := Finset.card_le_univ S_rm
      omega
    rw [Nat.card_eq_fintype_card]
    omega
  let φ := Fintype.equivFin {u : V // u ∉ S_rm}
  let T' : SimpleGraph (Fin m) := (T.induce (S_rm : Set V)ᶜ).comap φ.symm
  let hiso_T' : T.induce (S_rm : Set V)ᶜ ≃g T' :=
    { toEquiv := φ, map_rel_iff' := fun {a b} ↦ by simp [T'] }
  have hT'_fin : T'.IsTree := hiso_T'.isTree_iff.mp hT'_tree
  have hw₂_not_Srm : w₂ ∉ S_rm := (hSrm_compl ▸ Set.mem_insert w₂ _ : w₂ ∈ (S_rm : Set V)ᶜ)
  let w₂_sub : {u : V // u ∉ S_rm} := ⟨w₂, hw₂_not_Srm⟩
  let v' : Fin m := φ w₂_sub
  have hL_rem : (L_w2 \ S_L).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hSL_sub]; omega)
  obtain ⟨y₀, hy₀⟩ := hL_rem
  obtain ⟨hy₀_L, hy₀_not⟩ := Finset.mem_sdiff.mp hy₀
  have hy₀_leaf : T.IsLeaf y₀ := (Finset.mem_filter.mp hy₀_L).2
  have hy₀_adj : T.Adj w₂ y₀ :=
    mem_nbrFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy₀_L).1).1
  have hy₀_not_Srm : y₀ ∉ S_rm := fun h ↦ by
    simp only [Finset.mem_insert, Finset.mem_union, S_rm] at h
    rcases h with rfl | h1 | h2
    · exact hw₁_nl.not_isLeaf hy₀_leaf
    · have hbr1 : y₀ ∈ T.bridgeReachSet w₁ w₂ :=
        (((hchild_branch w₁ hw₁_child).2.2.2 hw₁_nl).2).symm ▸ Set.mem_insert_of_mem _
          (by simpa [N_w1] using h1)
      have hy₀_ne : y₀ ≠ w₁ := fun h ↦ hw₁_nl.not_isLeaf (h ▸ hy₀_leaf)
      exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne hT hy₀_adj h12.symm hy₀_ne)
        (T.self_mem_bridgeReachSet y₀ w₂) hbr1
    · exact hy₀_not h2
  have hv'_supp : T'.IsSupportVertex v' := by
    change T'.IsSupportVertex (hiso_T' w₂_sub)
    refine (hiso_T'.isSupportVertex_iff w₂_sub).mp ?_
    rw [isSupportVertex_iff]
    refine ⟨⟨y₀, hy₀_not_Srm⟩, hy₀_adj, ⟨w₂_sub, hy₀_adj.symm, fun z hz ↦ Subtype.ext ?_⟩⟩
    exact hy₀_leaf.eq_of_adj hz hy₀_adj.symm
  let e₁ : {u : V // u ∈ N_w1} ≃ Fin t :=
    (Fintype.equivFin _).trans (finCongr (by simp [t]))
  let e₂ : {u : V // u ∈ S_L} ≃ Fin (t - 1) :=
    (Fintype.equivFin _).trans (finCongr (by simp [hSL_card]))
  have hdisj_all : ∀ u : V, (u ∉ S_rm) ∨ u ∈ S_L ∨ u = w₁ ∨ u ∈ N_w1 := fun u ↦ by
    by_cases hu : u ∈ S_rm
    · simp only [Finset.mem_insert, Finset.mem_union, S_rm] at hu
      rcases hu with rfl | h1 | h2
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr h1))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl hu
  let toFun : V → Fin m ⊕ (Fin (t - 1) ⊕ Option (Fin t)) := fun u ↦
    if hu : u ∉ S_rm then .inl (φ ⟨u, hu⟩)
    else if hL : u ∈ S_L then .inr (.inl (e₂ ⟨u, hL⟩))
    else if hw : u = w₁ then .inr (.inr none)
    else .inr (.inr (some (e₁ ⟨u, ((hdisj_all u).resolve_left hu).resolve_left hL |>.resolve_left
      hw⟩)))
  let invFun : Fin m ⊕ (Fin (t - 1) ⊕ Option (Fin t)) → V := fun
    | .inl a => (φ.symm a).1
    | .inr (.inl j) => (e₂.symm j).1
    | .inr (.inr none) => w₁
    | .inr (.inr (some k)) => (e₁.symm k).1
  have hleft : Function.LeftInverse invFun toFun := fun u ↦ by
    dsimp only [toFun]
    split_ifs <;> simp_all [invFun]
  have hright : Function.RightInverse invFun toFun := fun y ↦ by
    rcases y with a | (j | (_ | k))
    · have h1 : (φ.symm a).1 ∉ S_rm := (φ.symm a).2
      simp [invFun, toFun, h1]
    · have hj := (e₂.symm j).2
      have h1 : ¬ (e₂.symm j).1 ∉ S_rm :=
        not_not.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _ hj))
      simp [invFun, toFun, h1, hj]
    · have h1 : ¬ w₁ ∉ S_rm := not_not.mpr (Finset.mem_insert_self _ _)
      have h2 : w₁ ∉ S_L := fun h ↦ hw₁_not_NL (Finset.mem_union_right _ h)
      simp [invFun, toFun, h1, h2]
    · have hk := (e₁.symm k).2
      have h1 : ¬ (e₁.symm k).1 ∉ S_rm :=
        not_not.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _ hk))
      have h2 : (e₁.symm k).1 ∉ S_L := Finset.disjoint_left.mp hNL_disj hk
      have h3 : (e₁.symm k).1 ≠ w₁ := fun h ↦ hw₁_not_NL (Finset.mem_union_left _ (h ▸ hk))
      simp [invFun, toFun, h1, h2, h3]
  let eEquiv : V ≃ (Fin m ⊕ (Fin (t - 1) ⊕ Option (Fin t))) :=
    { toFun, invFun, left_inv := hleft, right_inv := hright }
  have hadj_iff : ∀ a b : Fin m ⊕ (Fin (t - 1) ⊕ Option (Fin t)),
      (maChenStep T' v' t).Adj a b ↔ T.Adj (invFun a) (invFun b) := fun a b ↦ by
    have hL_only_w2 : ∀ (j : Fin (t - 1)) {u : V}, T.Adj (e₂.symm j).1 u → u = w₂ := fun j u hu ↦ by
      have hf := Finset.mem_filter.mp (hSL_sub (e₂.symm j).2)
      exact hf.2.eq_of_adj hu (mem_nbrFinset.mp (Finset.mem_sdiff.mp hf.1).1).symm
    have hN_only_w1 : ∀ (k : Fin t) {u : V}, T.Adj (e₁.symm k).1 u → u = w₁ := fun k u hu ↦ by
      have hm := (e₁.symm k).2
      have hadj := mem_nbrFinset.mp (Finset.mem_sdiff.mp hm).1
      have hm_set : (e₁.symm k).1 ∈ (T.neighborFinset w₁ : Set V) \ {w₂} :=
        ⟨Finset.mem_coe.mpr (Finset.mem_sdiff.mp hm).1, by
          simpa using (Finset.mem_sdiff.mp hm).2⟩
      have hleaf := (hchild_branch w₁ hw₁_child).2.1 (e₁.symm k).1
        ((((hchild_branch w₁ hw₁_child).2.2.2 hw₁_nl).2).symm ▸ Set.mem_insert_of_mem _
          hm_set) hadj.ne.symm
      exact hleaf.eq_of_adj hu hadj.symm
    have hw1_only : ∀ {u : V}, T.Adj w₁ u → u = w₂ ∨ ∃ k : Fin t, u = (e₁.symm k).1 :=
      fun {u} hu ↦ by
        by_cases hu2 : u = w₂
        · exact Or.inl hu2
        · have hm : u ∈ N_w1 := Finset.mem_sdiff.mpr ⟨mem_nbrFinset.mpr hu, by simpa using hu2⟩
          exact Or.inr ⟨e₁ ⟨u, hm⟩, by simp⟩
    rcases a with a₁ | (j₁ | (_ | k₁)) <;> rcases b with b₂ | (j₂ | (_ | k₂))
    · simp [T', invFun]
    · simp only [maChenStep_adj_inl_inr_inl, invFun]
      refine ⟨?_, fun hadj ↦ ?_⟩
      · rintro rfl
        have hm := Finset.mem_filter.mp (hSL_sub (e₂.symm j₂).2)
        simpa [v', w₂_sub] using mem_nbrFinset.mp (Finset.mem_sdiff.mp hm.1).1
      · change a₁ = φ w₂_sub
        exact φ.symm.injective (Subtype.ext (by simpa [w₂_sub] using hL_only_w2 j₂ hadj.symm))
    · simp only [maChenStep_adj_inl_center, invFun]
      refine ⟨?_, fun hadj ↦ ?_⟩
      · rintro rfl; simpa [v', w₂_sub] using h12.symm
      · rcases hw1_only hadj.symm with h | ⟨k, h⟩
        · change a₁ = φ w₂_sub
          exact φ.symm.injective (Subtype.ext (by simpa [w₂_sub] using h))
        · exact absurd (h ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (e₁.symm k).2))
            (φ.symm a₁).2
    · simp only [maChenStep_adj_inl_some, false_iff, invFun]
      intro hadj
      exact (φ.symm a₁).2 ((hN_only_w1 k₂ hadj.symm) ▸ Finset.mem_insert_self _ _)
    · simp only [maChenStep_adj_inr_inl_inl, invFun]
      refine ⟨?_, fun hadj ↦ ?_⟩
      · rintro rfl
        have hm := Finset.mem_filter.mp (hSL_sub (e₂.symm j₁).2)
        simpa [v', w₂_sub] using (mem_nbrFinset.mp (Finset.mem_sdiff.mp hm.1).1).symm
      · change b₂ = φ w₂_sub
        exact φ.symm.injective (Subtype.ext (by simpa [w₂_sub] using hL_only_w2 j₁ hadj))
    · simp only [maChenStep_adj_inr_inr_false, false_iff, invFun]
      intro hadj
      have h := hL_only_w2 j₁ hadj
      exact (mem_nbrFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp
        (hSL_sub (e₂.symm j₂).2)).1).1).ne h.symm
    · simp only [maChenStep_adj_inr_inl_center, false_iff, invFun]
      intro hadj; exact hw₁₂ (hL_only_w2 j₁ hadj)
    · simp only [maChenStep_adj_inr_inl_some, false_iff, invFun]
      intro hadj
      exact ((hN_only_w1 k₂ hadj.symm) ▸ hw₁_nl).not_isLeaf
        (Finset.mem_filter.mp (hSL_sub (e₂.symm j₁).2)).2
    · simp only [maChenStep_adj_center_inl, invFun]
      refine ⟨?_, fun hadj ↦ ?_⟩
      · rintro rfl; simpa [v', w₂_sub] using h12
      · rcases hw1_only hadj with h | ⟨k, h⟩
        · change b₂ = φ w₂_sub
          exact φ.symm.injective (Subtype.ext (by simpa [w₂_sub] using h))
        · exact absurd (h ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (e₁.symm k).2))
            (φ.symm b₂).2
    · simp only [maChenStep_adj_center_inr_inl, false_iff, invFun]
      intro hadj; exact hw₁₂ (hL_only_w2 j₂ hadj.symm)
    · simp [invFun]
    · simp only [maChenStep_adj_center_some, true_iff, invFun]
      exact mem_nbrFinset.mp (Finset.mem_sdiff.mp (e₁.symm k₂).2).1
    · simp only [maChenStep_adj_some_inl, false_iff, invFun]
      intro hadj
      exact (φ.symm b₂).2 ((hN_only_w1 k₁ hadj) ▸ Finset.mem_insert_self _ _)
    · simp only [maChenStep_adj_some_inr_inl, false_iff, invFun]
      intro hadj
      exact ((hN_only_w1 k₁ hadj) ▸ hw₁_nl).not_isLeaf
        (Finset.mem_filter.mp (hSL_sub (e₂.symm j₂).2)).2
    · simp only [maChenStep_adj_some_center, true_iff, invFun]
      exact (mem_nbrFinset.mp (Finset.mem_sdiff.mp (e₁.symm k₁).2).1).symm
    · simp only [maChenStep_adj_some_some, false_iff, invFun]
      intro hadj
      exact (mem_nbrFinset.mp (Finset.mem_sdiff.mp (e₁.symm k₂).2).1).ne
        (hN_only_w1 k₁ hadj).symm
  let iso : T ≃g maChenStep T' v' t :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {x₁ x₂} ↦ by
        rw [hadj_iff (eEquiv x₁) (eEquiv x₂)]
        simp [eEquiv, hleft x₁, hleft x₂] }
  exact ⟨m, hm_lt, T', hT'_fin, v', hv'_supp, t, ht_pos, ⟨iso⟩⟩

end MaChenSplitting

end Papers.arxiv_2508_12804
