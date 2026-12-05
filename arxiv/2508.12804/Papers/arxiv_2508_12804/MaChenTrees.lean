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

public import Papers.arxiv_2508_12804.MaChenSplit

/-!
# Ma–Chen Extremal Trees for $d = 1$ (`thm:extremal-trees-gamma_1^1`)

Complete constructive formalization of Theorem `thm:extremal-trees-gamma_1^1` (Ma–Chen 2004,
Corollary 1) from Section 3 of Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, and Gang
Zhang, *"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `extremal_trees_indepDom_one`: a finite tree $T$ of order $n$ satisfies $2 \gamma_1^1(T) = n$ if
  and only if $T \in \zeta_1$ (`IsMaChenTree T`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Base Diameter Cases for $d = 1$ -/

section MaChenBaseCases

private lemma indepDistDomNum_one_eq_one_of_diam_le_two {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hdiam : T.diam ≤ 2) :
    T.indepDistDomNum 1 = 1 := by
  have : Nonempty V := hT.connected.nonempty
  have : Fintype V := Fintype.ofFinite V
  have hne_top : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc⟩ : ∃ c : V, ∀ z : V, T.edist z c ≤ 1 := by
      by_cases h1 : T.diam ≤ 1
      · obtain ⟨c⟩ := ‹Nonempty V›
        refine ⟨c, fun z ↦ ?_⟩
        rw [← (hT.connected z c).coe_dist_eq_edist]
        exact Nat.cast_le.mpr ((T.dist_le_diam hne_top).trans h1)
      · have h2 : T.diam = 2 := by omega
        obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
        rw [h2] at hxy
        obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
        let c := p.getVert 1
        have h0 : p.getVert 0 = x := p.getVert_zero
        have hxc : T.Adj x c := by
          rw [← h0]
          exact p.adj_getVert_succ (by omega)
        have hcy : T.Adj c y := by
          have hp2 : p.getVert 2 = y := by rw [← hxy, ← hp]; exact p.getVert_length
          simpa [c, hp2] using p.adj_getVert_succ (by omega : 1 < p.length)
        have hxy_ne : x ≠ y := fun h ↦ by simp [h] at hxy
        refine ⟨c, fun z ↦ ?_⟩
        by_cases hzc : z = c
        · subst hzc; simp
        · have hz_mem := (Set.ext_iff.mp (hT.biUnion_bridgeReachSet_neighborSet c) z).mpr hzc
          simp only [Set.mem_iUnion, mem_neighborSet] at hz_mem
          obtain ⟨u, hcu, hzu⟩ := hz_mem
          have hchoose : ∃ w : V, T.Adj c w ∧ w ≠ u ∧ w ∈ T.bridgeReachSet w c := by
            by_cases hux : u = x
            · exact ⟨y, hcy, fun h ↦ hxy_ne (hux.symm.trans h.symm), T.self_mem_bridgeReachSet y c⟩
            · exact ⟨x, hxc.symm, fun h ↦ hux h.symm, T.self_mem_bridgeReachSet x c⟩
          obtain ⟨w, hcw, hwu, hww⟩ := hchoose
          have hdist_eq := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hcu hcw hwu.symm
            hzu hww
          have hle2 : T.dist z w ≤ 2 := (T.dist_le_diam hne_top).trans hdiam
          have hzu0 : T.dist z u = 0 := by omega
          have hzu_eq : z = u := hT.connected.dist_eq_zero_iff.mp hzu0
          subst hzu_eq
          exact (edist_eq_one_iff_adj.mpr hcu.symm).le
    let S : Finset V := {c}
    have hind : T.IsIndepSet (S : Set V) := fun a ha b hb hne _ ↦ hne (by simp_all [S])
    have hdom : T.IsDistDominatingSet 1 (S : Set V) := fun z ↦ ⟨c, by simp [S], hc z⟩
    exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq
      (Finset.card_singleton c)
  · exact T.one_le_distDomNum_of_nonempty 1 |>.trans (T.distDomNum_le_indepDistDomNum_of_pos le_rfl)

private lemma isMaChenFin_of_card_eq_two {T : SimpleGraph (Fin 2)} (hT : T.IsTree) :
    IsMaChenFin T := by
  have hadj : T.Adj 0 1 := by
    obtain ⟨w⟩ := hT.connected 0 1
    match w with
    | .cons hab _ =>
        rename_i b _
        fin_cases b
        · exact absurd rfl hab.ne
        · exact hab
  refine IsMaChenFin.base ⟨{
    toEquiv := Equiv.refl (Fin 2)
    map_rel_iff' := fun {a b} ↦ by
      fin_cases a <;> fin_cases b
      · simp
      · simp [hadj, pathGraph_adj]
      · simp [hadj.symm, pathGraph_adj]
      · simp }⟩

private lemma ncard_isNonLeaf_eq_two_of_diam_eq_three {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hdiam : T.diam = 3) :
    {u : V | T.IsNonLeaf u}.ncard = 2 := by
  have : Nonempty V := hT.connected.nonempty
  have hne_top : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
  rw [hdiam] at hxy
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
  have hplen : p.length = 3 := hp.trans hxy
  let w₀ := p.getVert 0
  let w₁ := p.getVert 1
  let w₂ := p.getVert 2
  let w₃ := p.getVert 3
  have hw₀ : w₀ = x := p.getVert_zero
  have hw₃ : w₃ = y := by simpa [w₃, hplen] using p.getVert_length
  have h01 : T.Adj w₀ w₁ := p.adj_getVert_succ (by omega)
  have h12 : T.Adj w₁ w₂ := p.adj_getVert_succ (by omega)
  have h23 : T.Adj w₂ w₃ := p.adj_getVert_succ (by omega)
  have h03 : T.dist w₀ w₃ = 3 := hw₀ ▸ hw₃ ▸ hxy
  have h02 : w₀ ≠ w₂ := fun h ↦ by
    have htri : T.dist w₀ w₃ ≤ T.dist w₀ w₂ + T.dist w₂ w₃ := hT.connected.dist_triangle
    rw [h03, h, SimpleGraph.dist_self, zero_add, dist_eq_one_iff_adj.mpr h23] at htri
    omega
  have h13 : w₁ ≠ w₃ := fun h ↦ by
    have htri : T.dist w₀ w₃ ≤ T.dist w₀ w₁ + T.dist w₁ w₃ := hT.connected.dist_triangle
    rw [h03, ← h, dist_eq_one_iff_adj.mpr h01, SimpleGraph.dist_self, add_zero] at htri
    omega
  have hnl₁ : T.IsNonLeaf w₁ := isNonLeaf_iff.mpr ⟨w₀, h01.symm, w₂, h12, h02⟩
  have hnl₂ : T.IsNonLeaf w₂ := isNonLeaf_iff.mpr ⟨w₁, h12.symm, w₃, h23, h13⟩
  have hw₁₂ : w₁ ≠ w₂ := h12.ne
  have hw₃_mem : w₃ ∈ T.bridgeReachSet w₂ w₁ := by
    by_contra hno
    have hmem := (mem_bridgeReachSet_compl_iff hT h12.symm w₃).mpr hno
    have hdist := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj h12) hmem
      (T.self_mem_bridgeReachSet w₂ w₁)
    rw [SimpleGraph.dist_comm (u := w₃) (v := w₂), dist_eq_one_iff_adj.mpr h23,
      SimpleGraph.dist_self, add_zero] at hdist
    have hz0 : T.dist w₃ w₁ = 0 := by omega
    exact h13.symm (hT.connected.dist_eq_zero_iff.mp hz0)
  have hw₀_mem : w₀ ∈ T.bridgeReachSet w₁ w₂ := by
    by_contra hno
    have hmem := (mem_bridgeReachSet_compl_iff hT h12 w₀).mpr hno
    have hdist := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj h12.symm) hmem
      (T.self_mem_bridgeReachSet w₁ w₂)
    rw [dist_eq_one_iff_adj.mpr h01, SimpleGraph.dist_self, add_zero] at hdist
    have hz0 : T.dist w₀ w₂ = 0 := by omega
    exact h02 (hT.connected.dist_eq_zero_iff.mp hz0)
  have hset : {u : V | T.IsNonLeaf u} = {w₁, w₂} := by
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
    by_contra hnot
    have hz1 : z ≠ w₁ := fun h ↦ hnot (Or.inl h)
    have hz2 : z ≠ w₂ := fun h ↦ hnot (Or.inr h)
    obtain ⟨a, ha, b, hb, hab⟩ := isNonLeaf_iff.mp hz
    by_cases hz_side : z ∈ T.bridgeReachSet w₁ w₂
    · have hchild : hT.IsChild w₁ z a ∨ hT.IsChild w₁ z b := by
        rcases hT.adj_iff_isChild_or_isChild (o := w₁).mp ha with ha' | ha' <;>
          rcases hT.adj_iff_isChild_or_isChild (o := w₁).mp hb with hb' | hb'
        · exact Or.inl ha'
        · exact Or.inl ha'
        · exact Or.inr hb'
        · exact absurd (ha'.unique_parent hb') hab
      obtain ⟨z', hz'⟩ : ∃ z' : V, hT.IsChild w₁ z z' := by
        rcases hchild with h | h <;> exact ⟨_, h⟩
      have hz'_mem : z' ∈ T.bridgeReachSet w₁ w₂ := by
        by_contra hno
        have hcut := (hT.isBridge_of_adj h12).isBridgeCut_bridgeReachSet h12
        obtain ⟨hzw₁, _⟩ := hcut.2.2.2 hz'.adj hz_side hno
        exact hz1 hzw₁
      have hdw₁ : 2 ≤ T.dist z' w₁ := by
        have hpos : 0 < T.dist w₁ z := hT.vertexLength_pos_of_ne (o := w₁) hz1
        have hch := (hT.isChild_iff_adj_and_dist_eq.mp hz').2
        rw [SimpleGraph.dist_comm (u := z') (v := w₁), hch]
        omega
      have hdist_big := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj h12)
        hz'_mem hw₃_mem
      have hle3 : T.dist z' w₃ ≤ 3 := (T.dist_le_diam hne_top).trans_eq hdiam
      rw [dist_eq_one_iff_adj.mpr h23] at hdist_big
      omega
    · have hz_mem := (mem_bridgeReachSet_compl_iff hT h12 z).mpr hz_side
      have hchild : hT.IsChild w₂ z a ∨ hT.IsChild w₂ z b := by
        rcases hT.adj_iff_isChild_or_isChild (o := w₂).mp ha with ha' | ha' <;>
          rcases hT.adj_iff_isChild_or_isChild (o := w₂).mp hb with hb' | hb'
        · exact Or.inl ha'
        · exact Or.inl ha'
        · exact Or.inr hb'
        · exact absurd (ha'.unique_parent hb') hab
      obtain ⟨z', hz'⟩ : ∃ z' : V, hT.IsChild w₂ z z' := by
        rcases hchild with h | h <;> exact ⟨_, h⟩
      have hz'_mem : z' ∈ T.bridgeReachSet w₂ w₁ := by
        by_contra hno
        have hcut := (hT.isBridge_of_adj h12.symm).isBridgeCut_bridgeReachSet h12.symm
        obtain ⟨hzw₂, _⟩ := hcut.2.2.2 hz'.adj hz_mem hno
        exact hz2 hzw₂
      have hdw₂ : 2 ≤ T.dist z' w₂ := by
        have hpos : 0 < T.dist w₂ z := hT.vertexLength_pos_of_ne (o := w₂) hz2
        have hch := (hT.isChild_iff_adj_and_dist_eq.mp hz').2
        rw [SimpleGraph.dist_comm (u := z') (v := w₂), hch]
        omega
      have hdist_big := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj h12.symm)
        hz'_mem hw₀_mem
      have hle3 : T.dist z' w₀ ≤ 3 := (T.dist_le_diam hne_top).trans_eq hdiam
      rw [SimpleGraph.dist_comm (u := w₁) (v := w₀), dist_eq_one_iff_adj.mpr h01] at hdist_big
      omega
  rw [hset, Set.ncard_pair hw₁₂]

end MaChenBaseCases

/-! ### 2. Main Theorem (`thm:extremal-trees-gamma_1^1`) -/

section MainMaChenTheorem

private lemma isMaChenTree_of_iso_doubleStar_same {V : Type*} {T : SimpleGraph V}
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm_eq : m₁ = m₂) (e : T ≃g doubleStar m₁ m₂) :
    IsMaChenTree T := by
  subst hm_eq
  exact (iso_isMaChenTree_iff e).mpr (isMaChenTree_doubleStar_same hm₁)

private lemma isMaChenFin_of_two_mul_indepDistDomNum_eq :
    ∀ (n : ℕ) (T : SimpleGraph (Fin n)),
      T.IsTree → 2 * T.indepDistDomNum 1 = n → IsMaChenFin T := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih T hT hcard
  have h1_le : 1 ≤ n := by
    have hpos : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr hT.connected.nonempty
    rw [Fintype.card_fin] at hpos
    exact hpos
  have h2_le : 2 ≤ n := by omega
  rcases Nat.eq_or_lt_of_le h2_le with rfl | hn3
  · exact isMaChenFin_of_card_eq_two hT
  · have h4_le : 4 ≤ n := by omega
    by_cases hdiam2 : T.diam ≤ 2
    · have h1 := indepDistDomNum_one_eq_one_of_diam_le_two hT hdiam2
      omega
    · by_cases hdiam3 : T.diam = 3
      · have hnl := ncard_isNonLeaf_eq_two_of_diam_eq_three hT hdiam3
        obtain ⟨u₁, u₂, hne, hnl₁, hnl₂, _, ⟨e⟩⟩ :=
          hT.exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two hnl
        have heq_set : ({u : Fin n | T.IsNonLeaf u} : Set (Fin n)) = {u₁, u₂} := by
          refine (Set.eq_of_subset_of_ncard_le (fun z hz ↦ ?_) ?_).symm
          · rcases hz with rfl | rfl <;> assumption
          · rw [hnl, Set.ncard_pair hne]
        have h_pos_u1 : 1 ≤ (T.leafNeighbors u₁).ncard := by
          have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2_le
          obtain ⟨a, ha, b, hb, hab⟩ := isNonLeaf_iff.mp hnl₁
          have hex : ∃ w, T.Adj u₁ w ∧ w ≠ u₂ := by
            by_cases hau : a = u₂
            · exact ⟨b, hb, fun h ↦ hab (hau.trans h.symm)⟩
            · exact ⟨a, ha, hau⟩
          obtain ⟨w, hxw, hwu₂⟩ := hex
          have hw_leaf : T.IsLeaf w := by
            refine not_not.mp ((isNonLeaf_iff_not_isLeaf hT.connected).not.mp fun hnlw ↦ ?_)
            have hwin : w ∈ ({u₁, u₂} : Set (Fin n)) := heq_set ▸ hnlw
            rcases hwin with rfl | rfl
            · exact hxw.ne rfl
            · exact hwu₂ rfl
          by_contra hlt
          have h0 : (T.leafNeighbors u₁).ncard = 0 := by omega
          rw [Set.ncard_eq_zero] at h0
          exact absurd (Set.ext_iff.mp h0 w |>.mp (mem_leafNeighbors_iff.mpr ⟨hxw, hw_leaf⟩)) id
        have h_pos_u2 : 1 ≤ (T.leafNeighbors u₂).ncard := by
          have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2_le
          obtain ⟨a, ha, b, hb, hab⟩ := isNonLeaf_iff.mp hnl₂
          have hex : ∃ w, T.Adj u₂ w ∧ w ≠ u₁ := by
            by_cases hau : a = u₁
            · exact ⟨b, hb, fun h ↦ hab (hau.trans h.symm)⟩
            · exact ⟨a, ha, hau⟩
          obtain ⟨w, hxw, hwu₁⟩ := hex
          have hw_leaf : T.IsLeaf w := by
            refine not_not.mp ((isNonLeaf_iff_not_isLeaf hT.connected).not.mp fun hnlw ↦ ?_)
            have hwin : w ∈ ({u₁, u₂} : Set (Fin n)) := heq_set ▸ hnlw
            rcases hwin with rfl | rfl
            · exact hwu₁ rfl
            · exact hxw.ne rfl
          by_contra hlt
          have h0 : (T.leafNeighbors u₂).ncard = 0 := by omega
          rw [Set.ncard_eq_zero] at h0
          exact absurd (Set.ext_iff.mp h0 w |>.mp (mem_leafNeighbors_iff.mpr ⟨hxw, hw_leaf⟩)) id
        have hcard_ds : n = (T.leafNeighbors u₁).ncard + (T.leafNeighbors u₂).ncard + 2 := by
          have hc := Fintype.card_congr e.toEquiv
          simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_option] at hc
          omega
        have hind_ds : T.indepDistDomNum 1 =
            1 + min (T.leafNeighbors u₁).ncard (T.leafNeighbors u₂).ncard := by
          rw [e.indepDistDomNum_eq 1, indepDistDomNum_doubleStar h_pos_u1 h_pos_u2]
        have hm_eq : (T.leafNeighbors u₁).ncard = (T.leafNeighbors u₂).ncard := by omega
        have hmt := isMaChenTree_of_iso_doubleStar_same h_pos_u1 hm_eq e
        rw [isMaChenTree_iff] at hmt
        obtain ⟨n₀, T₀, hT₀, ⟨f⟩⟩ := hmt
        exact hT₀.congr f.symm
      · obtain ⟨m, hm, T', hT', v', hv', t, ht, ⟨e⟩⟩ :=
          split_maChenStep_of_two_mul_indepDistDomNum_eq hT (by simpa using hcard) (by omega)
        have hm_lt : m < n := by simpa using hm
        have hm_eq : 2 * T'.indepDistDomNum 1 = m := by
          have hc : n = m + 2 * t := by
            have := Fintype.card_congr e.toEquiv
            simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_option] at this
            omega
          rw [e.indepDistDomNum_eq 1, indepDistDomNum_maChenStep_eq hv' ht] at hcard
          omega
        exact IsMaChenFin.step (ih m hm_lt T' hT' hm_eq) v' hv' t ht ⟨e⟩

/-- **Theorem 3.2 (`thm:extremal-trees-gamma_1^1`, Ma–Chen 2004, Corollary 1)**:
A finite tree $T$ of order $n$ satisfies $2 \gamma_1^1(T) = n$ if and only if $T \in \zeta_1$. -/
theorem extremal_trees_indepDom_one {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    2 * T.indepDistDomNum 1 = Fintype.card V ↔ IsMaChenTree T := by
  constructor
  · intro hcard
    let φ := Fintype.equivFin V
    let T₀ : SimpleGraph (Fin (Fintype.card V)) := T.comap φ.symm
    have e : T ≃g T₀ := { toEquiv := φ, map_rel_iff' := fun {a b} ↦ by simp [T₀] }
    have hT₀ : T₀.IsTree := e.isTree_iff.mp hT
    have hcard₀ : 2 * T₀.indepDistDomNum 1 = Fintype.card V := by
      rwa [← e.indepDistDomNum_eq 1]
    rw [isMaChenTree_iff]
    exact ⟨Fintype.card V, T₀, isMaChenFin_of_two_mul_indepDistDomNum_eq _ T₀ hT₀ hcard₀, ⟨e⟩⟩
  · intro hmt
    rw [isMaChenTree_iff] at hmt
    obtain ⟨n, T₀, hT₀, ⟨e⟩⟩ := hmt
    rw [e.indepDistDomNum_eq 1, Fintype.card_congr e.toEquiv, Fintype.card_fin]
    clear e T hT
    induction hT₀ with
    | base h =>
        rw [h.some.indepDistDomNum_eq 1, indepDistDomNum_pathGraph_two]
    | @step n' m' T' T'' _ v' hv' t ht hiso ih =>
        have hc : m' = n' + 2 * t := by
          have := Fintype.card_congr hiso.some.toEquiv
          simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_option] at this
          omega
        rw [hiso.some.indepDistDomNum_eq 1, indepDistDomNum_maChenStep_eq hv' ht, hc]
        omega

end MainMaChenTheorem

end Papers.arxiv_2508_12804
