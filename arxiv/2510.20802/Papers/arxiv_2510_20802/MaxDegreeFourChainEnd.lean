module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.MaxDegreeFourGrow

/-!
# Section 5 Terminal Chain Analysis (`MaxDegreeFourChainEnd`)

This module proves the reusable terminal analysis lemmas that classify the end of
`lem_one_class_getting_bigger` (**Lemma 5.4**) and `lem_two_classes_getting_bigger` (**Lemma 5.5**)
across all three degree-`3` chain regimes in Section 5 (`Lemmas 5.8, 5.14, 5.15`):

* `not_three_degrees_of_isLongRefinement`: no long-refinement graph has `3` distinct vertex degrees.
* `StandardEndData.not_extra_sing_of_deg3_split_M1`: unified refutation of the `deg(M_1) = 3`
  extra-singleton subcase when all pairs lie in `G_base`.
* `StandardEndData.terminal_of_one_chain`: complete terminal classification for Lemma 5.4 when
  `deg(A_j) = 3` (`t = 0` degree-`2` stop, or `t = 1` Layout 1B / Layout 1A degree-`{2, 4}` stop).
* `StandardEndData.terminal_of_two_chain_deg3`: complete terminal classification for Lemma 5.5 when
  `deg(A_j) = 3` and `|M| ≤ 2` (forcing `t = 0`, `E.lp % 3 = 1`, `deg(D_end) = 2`, and
  `D_end ∪ E_end = univ`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

/-- Every long-refinement graph has at most `2` distinct vertex degrees (`|π^1| ≤ 2`). -/
theorem not_three_degrees_of_isLongRefinement {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsLongRefinement G)
    {u₁ u₂ u₃ : V} (h12 : G.degree u₁ ≠ G.degree u₂) (h13 : G.degree u₁ ≠ G.degree u₃)
    (h23 : G.degree u₂ ≠ G.degree u₃) : False := by
  classical
  have hne12 : u₁ ≠ u₂ := fun e ↦ h12 (e ▸ rfl)
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card_iff.2 ⟨u₁, u₂, hne12⟩
  let C₁ := colorClass G 1 u₁
  let C₂ := colorClass G 1 u₂
  let C₃ := colorClass G 1 u₃
  have hneC12 : C₁ ≠ C₂ := fun e ↦ by
    have hm : u₁ ∈ C₂ := e ▸ self_mem_colorClass 1 u₁
    dsimp only [C₂] at hm
    rw [colorClass_one_eq_filter_degree, mem_filter] at hm
    exact h12 hm.2
  have hneC13 : C₁ ≠ C₃ := fun e ↦ by
    have hm : u₁ ∈ C₃ := e ▸ self_mem_colorClass 1 u₁
    dsimp only [C₃] at hm
    rw [colorClass_one_eq_filter_degree, mem_filter] at hm
    exact h13 hm.2
  have hneC23 : C₂ ≠ C₃ := fun e ↦ by
    have hm : u₂ ∈ C₃ := e ▸ self_mem_colorClass 1 u₂
    dsimp only [C₃] at hm
    rw [colorClass_one_eq_filter_degree, mem_filter] at hm
    exact h23 hm.2
  have hsub : ({C₁, C₂, C₃} : Finset (Finset V)) ⊆ colorPartition G 1 := by
    intro X hX; simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> exact colorClass_mem_colorPartition 1 _
  have hle := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hneC12, hneC13]), card_pair hneC23,
    card_colorPartition_eq hG hcard] at hle
  omega

/-- If every neighbor of `v` in `G` belongs to `S`, then `degInto G S v = G.degree v`. -/
theorem degInto_eq_degree_of_adj_mem {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {S : Finset V} {v : V}
    (h : ∀ w, G.Adj v w → w ∈ S) : degInto G S v = G.degree v := by
  have hinter : G.neighborFinset v ∩ S = G.neighborFinset v :=
    inter_eq_left.2 fun w hw ↦ h w ((G.mem_neighborFinset v w).1 hw)
  rw [degInto_eq_card_inter, hinter, G.card_neighborFinset_eq_degree]

/-- Conversely, if `degInto G S v = G.degree v`, then every neighbor of `v` belongs to `S`, and
`degInto G C v = 0` for every set `C` disjoint from `S`. -/
theorem adj_mem_and_degInto_zero_of_degInto_eq_degree {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {S : Finset V} {v : V}
    (h : degInto G S v = G.degree v) :
    (∀ w, G.Adj v w → w ∈ S) ∧ ∀ C : Finset V, Disjoint S C → degInto G C v = 0 := by
  have heq : G.neighborFinset v ∩ S = G.neighborFinset v :=
    eq_of_subset_of_card_le inter_subset_left
      (by rw [G.card_neighborFinset_eq_degree]; exact h.ge)
  have hadj : ∀ w, G.Adj v w → w ∈ S := fun w hw ↦ by
    have hm : w ∈ G.neighborFinset v ∩ S := heq.symm ▸ (G.mem_neighborFinset v w).2 hw
    exact (mem_inter.1 hm).2
  refine ⟨hadj, fun C hdisj ↦ ?_⟩
  rw [degInto_eq_card_inter, card_eq_zero, eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hvw, hwC⟩ := mem_inter.1 hw
  exact Finset.disjoint_left.1 hdisj (hadj w ((G.mem_neighborFinset v w).1 hvw)) hwC

/-- If `x ∈ C₀` and `classDeg G C₀ C = some 0` for every `C ∈ colorPartition G j` not contained in
`S`, then `degInto G S x = G.degree x`. -/
theorem degInto_eq_degree_of_partition_zero_outside {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {j : ℕ} {C₀ S : Finset V} {x : V} (hx : x ∈ C₀)
    (hz : ∀ C ∈ colorPartition G j, ¬ (C ⊆ S) → classDeg G C₀ C = some 0) :
    degInto G S x = G.degree x := by
  refine degInto_eq_degree_of_adj_mem fun w hxw ↦ ?_
  let D := colorClass G j w
  have hDm : D ∈ colorPartition G j := colorClass_mem_colorPartition j w
  have hwD : w ∈ D := self_mem_colorClass j w
  by_contra hnot
  have hnsub : ¬ (D ⊆ S) := fun hsub ↦ hnot (hsub hwD)
  have g0 := (classDeg_eq_some_iff.1 (hz D hDm hnsub)).2 x hx
  have hw_in : w ∈ G.neighborFinset x ∩ D :=
    mem_inter.2 ⟨(G.mem_neighborFinset x w).2 hxw, hwD⟩
  have hpos := card_pos.2 ⟨w, hw_in⟩
  rw [degInto_eq_card_inter] at g0; omega

section StandardChainEnd

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
/-- For `1 ≤ k ≤ E.lp`, every neighbor of `x ∈ E.chainClass k` belongs to
`E.chainClass (k - 1) ∪ E.chainClass k ∪ (if k < E.lp + E.t then E.chainClass (k + 1) else ∅)`. -/
theorem StandardEndData.adj_mem_chainClass_neighbors {k : ℕ} (hk1 : 1 ≤ k) (hk_lp : k ≤ E.lp)
    {x w : LRVertex T} (hx : x ∈ E.chainClass k) (hadj : T.toGraph.Adj x w) :
    w ∈ E.chainClass (k - 1) ∪ E.chainClass k ∪
      (if k < E.lp + E.t then E.chainClass (k + 1) else ∅) := by
  let h := E.lp - k
  have hh : h < E.lp := by omega
  have hck_eq : E.chainClass k = T.c6 E.d E.c h := by
    simp [StandardEndData.chainClass_eq_ite, hk_lp, h]
  have hx' : x ∈ T.c6 E.d E.c h := hck_eq ▸ hx
  let r0 := E.q - h - 2
  let D := colorClass T.toGraph r0 w
  have hDm : D ∈ colorPartition T.toGraph r0 := colorClass_mem_colorPartition r0 w
  have hwD : w ∈ D := self_mem_colorClass r0 w
  have htriv := (E.c6_consec_max4 hmax hh).2.2.2
  have hpos : 0 < degInto T.toGraph D x :=
    card_pos.2 ⟨w, mem_inter.2 ⟨(T.toGraph.mem_neighborFinset x w).2 hadj, hwD⟩⟩
  by_cases d1 : D = T.c6 E.d E.c (h + 1)
  · have eq1 : E.chainClass (k - 1) = T.c6 E.d E.c (h + 1) := by
      simp [StandardEndData.chainClass_eq_ite, show k - 1 ≤ E.lp by omega, h]
      congr 1; omega
    exact mem_union_left _ (mem_union_left _ (eq1 ▸ d1 ▸ hwD))
  · by_cases d2 : D = T.c6 E.d E.c h
    · exact mem_union_left _ (mem_union_right _ (hck_eq ▸ d2 ▸ hwD))
    · by_cases hh0 : h = 0
      · by_cases ht1 : E.t = 1
        · obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
          by_cases dM : D = T.pSet (E.c - 1) ∪ T.singSet sq
          · have hk_eq : k = E.lp := by omega
            have eqM : E.chainClass (k + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
              simp [StandardEndData.chainClass_eq_ite, hk_eq, show ¬ (E.lp + 1 ≤
                E.lp) by omega, hsq]
            simp only [show k < E.lp + E.t by omega, ↓reduceIte]
            exact mem_union_right _ (eqM ▸ dM ▸ hwD)
          · exfalso
            have g0 := (classDeg_eq_some_iff.1
              (htriv D hDm d1 d2 (fun _ _ sq' hsq' ↦ by
                cases hsq.symm.trans hsq'; exact dM) (fun hp ↦ by omega)).1).2 x hx'
            omega
        · exfalso
          have g0 := (classDeg_eq_some_iff.1
            (htriv D hDm d1 d2 (fun _ ht1' ↦ absurd ht1' ht1) (fun hp ↦ by omega)).1).2 x hx'
          omega
      · by_cases dp : D = T.c6 E.d E.c (h - 1)
        · have eq3 : E.chainClass (k + 1) = T.c6 E.d E.c (h - 1) := by
            simp [StandardEndData.chainClass_eq_ite, show k + 1 ≤ E.lp by omega, h, Nat.sub_add_eq]
          simp only [show k < E.lp + E.t by omega, ↓reduceIte]
          exact mem_union_right _ (eq3 ▸ dp ▸ hwD)
        · exfalso
          have g0 := (classDeg_eq_some_iff.1
            (htriv D hDm d1 d2 (fun e0 ↦ absurd e0 hh0) (fun _ ↦ dp)).1).2 x hx'
          omega

include hmax in
/-- Unified refutation of the `deg(M_1) = 3` non-universal split subcase at round `r ≥ 1`:
whenever `C_r = Prev ∪ M_1` splits into `Prev` and `M_1 = P_{c - 1} ∪ {sq}` at round `r → r + 1`,
all pairs `P_i` (`i < nP`) lie in `G_base = C_r ∪ Other` (where either `Other = ∅` or
`Other ∈ colorPartition r \ {C_r}`), `deg = 3` on `C_r`, `degInto G_base = 3` on `Prev`, and
`deg ∈ {2, 3}` with `degInto G_base = deg` on `Other`, we obtain a contradiction (`False`). -/
theorem StandardEndData.not_extra_sing_of_deg3_split_M1 {r : ℕ} (hr1 : 1 ≤ r)
    (hr_lt : r + 1 < Fintype.card (LRVertex T)) {sq : Fin T.nS} (hsq : E.singQ = some sq)
    {Prev Other : Finset (LRVertex T)}
    (hsp : IsSplitPair T.toGraph (r + 1) Prev (T.pSet (E.c - 1) ∪ T.singSet sq))
    (hOther_spec : Other = ∅ ∨
      (Other ∈ colorPartition T.toGraph r ∧ Other ≠ Prev ∪ (T.pSet (E.c - 1) ∪ T.singSet sq) ∧
        ((∃ d₀, (∀ z ∈ Other, T.toGraph.degree z = 3) ∧
            classDeg T.toGraph Prev Other = some d₀ ∧
            classDeg T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) Other = some d₀) ∨
         (classDeg T.toGraph Prev Other = some 1 ∧
            classDeg T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) Other = some 0))))
    (hpairs : ∀ i < T.nP, T.pSet i ⊆ (Prev ∪ (T.pSet (E.c - 1) ∪ T.singSet sq)) ∪ Other)
    (hsq_only_Cr : ∀ s : Fin T.nS,
      (.inr s : LRVertex T) ∈ Prev ∪ (T.pSet (E.c - 1) ∪ T.singSet sq) → s = sq)
    (hsq_no_Other : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∈ Other → T.singEdge sq s = false)
    (hdeg_Cr : ∀ x ∈ Prev ∪ (T.pSet (E.c - 1) ∪ T.singSet sq), T.toGraph.degree x = 3)
    (hPrev_cl : ∀ u ∈ Prev,
      degInto T.toGraph ((Prev ∪ (T.pSet (E.c - 1) ∪ T.singSet sq)) ∪ Other) u = 3)
    (hOther_cl : ∀ z ∈ Other, (T.toGraph.degree z = 2 ∨ T.toGraph.degree z = 3) ∧
      degInto T.toGraph ((Prev ∪ (T.pSet (E.c - 1) ∪ T.singSet sq)) ∪ Other) z =
        T.toGraph.degree z) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab
  have hc_lt : E.c - 1 < T.nP := by
    have := E.hc_eq; have := hT.ha_lt; have := E.hd_eq; have := E.hd_pos; omega
  let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
  let Cr := Prev ∪ M1
  let G_base := Cr ∪ Other
  obtain ⟨hPrev_m, hM1_m, _, hCr_split, _⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hr_lt hsp
  have hCr_eq : splitClass hT.isLR r hr_lt = Cr := by simpa [Cr] using hCr_split
  have hCr_mem : Cr ∈ colorPartition T.toGraph r := hCr_eq ▸ (splitClass_spec hT.isLR hr_lt).1
  have hdisj_CO : Disjoint Cr Other := by
    rcases hOther_spec with rfl | ⟨hOm, hOne, _⟩
    · exact disjoint_empty_right _
    · exact disjoint_of_mem_colorPartition hCr_mem hOm hOne.symm
  have hPrev_ne : Prev.Nonempty := nonempty_of_mem_colorPartition hPrev_m
  have hM1_ne : M1.Nonempty := nonempty_of_mem_colorPartition hM1_m
  have hsq_M1 : (.inr sq : LRVertex T) ∈ M1 := mem_union_right _ (mem_singleton_self _)
  have hdeg_sq : T.toGraph.degree (.inr sq) = 3 := hdeg_Cr _ (mem_union_right _ hsq_M1)
  have hsq_counts : T.singPairCount sq = 1 ∧ T.singSingCount sq = 1 := by
    have hspc_ge1 : 1 ≤ T.singPairCount sq := by
      have h := (E.ht1_spec sq hsq).2.2.2.2.2.1
      cases b : T.sp sq E.c
      · rw [b] at h
        exact card_pos.2 ⟨T.nP - 1, mem_filter.2 ⟨mem_range.2 (by have := hT.hb_lt; omega), h⟩⟩
      · exact card_pos.2 ⟨E.c, mem_filter.2 ⟨mem_range.2 (by
          have := E.hc_eq; have := hT.ha_lt; omega), b⟩⟩
    have := T.degree_sing_eq ha2 hab sq
    omega
  obtain ⟨s₁, hs₁_mem⟩ : ∃ s₁ : Fin T.nS,
      s₁ ∈ univ.filter (fun s' : Fin T.nS ↦ T.singEdge sq s') :=
    card_pos.1 (by simp only [LRTemplate.singSingCount_eq_card] at hsq_counts; omega)
  have hse_sq_s1 : T.singEdge sq s₁ = true := (mem_filter.1 hs₁_mem).2
  have hs1_uniq : ∀ s' : Fin T.nS, T.singEdge sq s' = true → s' = s₁ := fun s' hs' ↦ by
    by_contra hne
    have hsub : ({s₁, s'} : Finset (Fin T.nS)) ⊆ univ.filter (fun t ↦ T.singEdge sq t) := by
      intro t ht; rcases mem_insert.1 ht with rfl | ht'
      · exact hs₁_mem
      · rw [mem_singleton.1 ht']; exact mem_filter.2 ⟨mem_univ _, hs'⟩
    have hle := card_le_card hsub
    rw [card_pair (Ne.symm hne)] at hle
    simp only [LRTemplate.singSingCount_eq_card] at hsq_counts
    omega
  have hadj_sq_s1 : T.toGraph.Adj (.inr sq) (.inr s₁) := by
    rw [T.toGraph_adj_iff ha2 hab]; exact hse_sq_s1
  have hs1_not_Gbase : (.inr s₁ : LRVertex T) ∉ G_base := fun hm ↦ by
    rcases mem_union.1 hm with hCr | hOth
    · have he := hsq_only_Cr s₁ hCr
      rw [he, T.singEdge_irrefl] at hse_sq_s1; cases hse_sq_s1
    · rw [hsq_no_Other s₁ hOth] at hse_sq_s1; cases hse_sq_s1
  let B' := colorClass T.toGraph r (.inr s₁)
  have hB'_mem : B' ∈ colorPartition T.toGraph r := colorClass_mem_colorPartition r (Sum.inr s₁)
  have hs1_B' : (.inr s₁ : LRVertex T) ∈ B' := self_mem_colorClass r (Sum.inr s₁)
  have hB'_ne_Cr : B' ≠ Cr := fun e ↦ hs1_not_Gbase (mem_union_left _ (e ▸ hs1_B'))
  have hdisj_GB : Disjoint G_base B' := by
    refine disjoint_union_left.2 ⟨disjoint_of_mem_colorPartition hCr_mem hB'_mem hB'_ne_Cr.symm, ?_⟩
    rcases hOther_spec with rfl | ⟨hOm, _, _⟩
    · exact Finset.disjoint_empty_left _
    · have hB'_ne_O : B' ≠ Other := fun e ↦ hs1_not_Gbase (mem_union_right _ (e ▸ hs1_B'))
      exact disjoint_of_mem_colorPartition hOm hB'_mem hB'_ne_O.symm
  have hdegInto_Gbase_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ G_base →
      degInto T.toGraph G_base (.inr s) =
        2 * T.singPairCount s + (T.singEdge sq s).toNat := fun s hs_out ↦ by
    let Gs := G_base.filter (fun v : LRVertex T ↦ v.isRight = true)
    have hPairs_eq : G_base = (range T.nP).biUnion T.pSet ∪ Gs := by
      ext v; simp only [Gs, mem_union, mem_biUnion, mem_range, mem_filter]
      rcases v with ⟨i, β⟩ | s'
      · have hv_in : (.inl (i, β) : LRVertex T) ∈ G_base :=
          hpairs i.1 i.2 (by cases β <;> simp [LRTemplate.pSet_eq_dite, i.2,
            LRTemplate.pairSet_eq_pair])
        exact ⟨fun _ ↦ Or.inl ⟨i.1, i.2,
            by cases β <;> simp [LRTemplate.pSet_eq_dite, i.2, LRTemplate.pairSet_eq_pair]⟩,
          fun _ ↦ hv_in⟩
      · refine ⟨fun h ↦ Or.inr ⟨h, rfl⟩, fun h ↦ ?_⟩
        rcases h with ⟨i, hi, hmem⟩ | ⟨h, _⟩
        · simp [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair, hi] at hmem
        · exact h
    have hdisj_PGs : Disjoint ((range T.nP).biUnion T.pSet) Gs := by
      refine Finset.disjoint_left.2 fun v hv1 hv2 ↦ ?_
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv1
      obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (mem_range.1 hi)).1 hvi
      simp [Gs] at hv2
    rw [hPairs_eq, degInto_union hdisj_PGs]
    have hpw : ((range T.nP) : Set ℕ).PairwiseDisjoint T.pSet :=
      fun _ _ _ _ hne ↦ T.pSet_disjoint hne
    have hsum_P : degInto T.toGraph ((range T.nP).biUnion T.pSet) (.inr s) =
        2 * T.singPairCount s := by
      rw [degInto_biUnion _ _ hpw]
      have hterm : ∀ i ∈ range T.nP,
          degInto T.toGraph (T.pSet i) (.inr s) = 2 * (T.sp s i).toNat := fun i hi ↦
        (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (mem_range.1 hi) s).2).2
          (.inr s) (mem_singleton_self _)
      rw [sum_congr rfl hterm]
      have hmul2 : ∀ (s : Finset ℕ) (f : ℕ → ℕ), ∑ x ∈ s, 2 * f x = 2 * ∑ x ∈ s, f x := by
        intro s f; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [sum_insert ha, ih, Nat.mul_add]
      rw [hmul2]
      congr 1
      simp only [LRTemplate.singPairCount_eq_card]
      have hite : ∑ x ∈ range T.nP, (T.sp s x).toNat =
          ∑ x ∈ range T.nP, if T.sp s x = true then 1 else 0 :=
        sum_congr rfl fun x _ ↦ by cases T.sp s x <;> rfl
      rw [hite, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
    have hsum_Gs : degInto T.toGraph Gs (.inr s) = (T.singEdge sq s).toNat := by
      have hinter_eq : T.toGraph.neighborFinset (.inr s) ∩ Gs =
          if T.singEdge sq s = true then {.inr sq} else ∅ := by
        ext w; simp only [mem_inter, SimpleGraph.mem_neighborFinset, Gs, mem_filter]
        rcases w with ⟨i, β⟩ | s'
        · split_ifs <;> simp
        · simp only [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match]
          constructor
          · rintro ⟨hss', hs'G, _⟩
            rcases mem_union.1 hs'G with hs'Cr | hs'O
            · have heq_sq := hsq_only_Cr s' hs'Cr
              rw [heq_sq, T.singEdge_symm s sq] at hss'
              simp [hss', heq_sq]
            · exfalso
              have hcl := (adj_mem_and_degInto_zero_of_degInto_eq_degree (hOther_cl _ hs'O).2).1
              exact hs_out (hcl (.inr s) ((T.toGraph_adj_iff ha2 hab _ _).2
                ((T.singEdge_symm s' s).trans hss')))
          · intro hrhs
            split_ifs at hrhs with hsq_t
            · have hs'q : s' = sq := Sum.inr.inj (mem_singleton.1 hrhs)
              rw [hs'q]
              exact ⟨(T.singEdge_symm s sq).trans hsq_t,
                mem_union_left _ (mem_union_right _ hsq_M1), rfl⟩
            · exact absurd hrhs (notMem_empty _)
      rw [degInto_eq_card_inter, hinter_eq]
      cases T.singEdge sq s <;> simp
    rw [hsum_P, hsum_Gs]
  have hB'_in_succ : B' ∈ colorPartition T.toGraph (r + 1) := by
    by_contra hnot
    exact hB'_ne_Cr ((splitClass_eq_of_sdiff hT.isLR hr_lt hB'_mem hnot).trans hCr_eq)
  have hbal_B'_Gbase : IsBalancedWrt T.toGraph B' G_base := by
    obtain ⟨_, d1, f1⟩ := isBalancedWrt_iff.1
      (isBalancedWrt_of_mem_colorPartition_succ hB'_in_succ hCr_mem)
    rcases hOther_spec with rfl | ⟨hOm, _, _⟩
    · refine isBalancedWrt_iff.2 ⟨⟨.inr s₁, hs1_B'⟩, d1, fun x hx ↦ ?_⟩
      simpa [G_base] using f1 x hx
    · obtain ⟨_, d2, f2⟩ := isBalancedWrt_iff.1
        (isBalancedWrt_of_mem_colorPartition_succ hB'_in_succ hOm)
      refine isBalancedWrt_iff.2 ⟨⟨.inr s₁, hs1_B'⟩, d1 + d2, fun x hx ↦ ?_⟩
      rw [degInto_union hdisj_CO, f1 x hx, f2 x hx]
  have hB'_eq_sing : B' = {.inr s₁} := by
    refine eq_singleton_iff_unique_mem.2 ⟨hs1_B', fun w hw ↦ ?_⟩
    have hw_out : w ∉ G_base := Finset.disjoint_right.1 hdisj_GB hw
    rcases w with ⟨i, β⟩ | s
    · exfalso
      exact hw_out (hpairs i.1 i.2 (by cases β <;> simp [LRTemplate.pSet_eq_dite, i.2,
        LRTemplate.pairSet_eq_pair]))
    · obtain ⟨_, dB, fdB⟩ := isBalancedWrt_iff.1 hbal_B'_Gbase
      have e_s1 := (hdegInto_Gbase_sing s₁ hs1_not_Gbase).symm.trans (fdB (.inr s₁) hs1_B')
      have e_s := (hdegInto_Gbase_sing s hw_out).symm.trans (fdB (.inr s) hw)
      rw [hse_sq_s1, Bool.toNat_true] at e_s1
      have hodd : (T.singEdge sq s).toNat = 1 := by
        cases b : T.singEdge sq s <;> simp [b] at e_s ⊢; omega
      have hse_t : T.singEdge sq s = true := by
        cases b : T.singEdge sq s <;> simp [b] at hodd ⊢
      exact congrArg Sum.inr (hs1_uniq s hse_t)
  have gPrev_B' : classDeg T.toGraph Prev B' = some 0 :=
    classDeg_eq_some_iff.2 ⟨hPrev_ne, fun u hu ↦
      (adj_mem_and_degInto_zero_of_degInto_eq_degree
        ((hPrev_cl u hu).trans (hdeg_Cr u (mem_union_left _ hu)).symm)).2 B' hdisj_GB⟩
  obtain ⟨_, dM_B, fM_B⟩ := isBalancedWrt_iff.1
    (isBalancedWrt_of_mem_colorPartition_succ hM1_m hB'_mem)
  have hdM_B_eq1 : dM_B = 1 := by
    have h1 := fM_B (.inr sq) hsq_M1
    rw [hB'_eq_sing, degInto_singleton] at h1
    simp only [hadj_sq_s1, ↓reduceIte] at h1
    exact h1.symm
  have gM1_B' : classDeg T.toGraph M1 B' = some 1 :=
    classDeg_eq_some_iff.2 ⟨hM1_ne, fun y hy ↦ (fM_B y hy).trans hdM_B_eq1⟩
  have hsp_s1_cm1 : T.sp s₁ (E.c - 1) = true := by
    obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty hc_lt
    have hx₀_M1 : x₀ ∈ M1 := mem_union_left _ hx₀
    have h1 := (classDeg_eq_some_iff.1 gM1_B').2 x₀ hx₀_M1
    have g := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab hc_lt s₁).1).2 x₀ hx₀
    rw [hB'_eq_sing] at h1
    simp only [LRTemplate.singSet_eq_singleton] at g
    have : (T.sp s₁ (E.c - 1)).toNat = 1 := g.symm.trans h1
    cases b : T.sp s₁ (E.c - 1) <;> simp [b] at this ⊢
  have hdegInto_G_s1 : degInto T.toGraph G_base (.inr s₁) = 3 := by
    have hspc_ge1 : 1 ≤ T.singPairCount s₁ :=
      card_pos.2 ⟨E.c - 1, mem_filter.2 ⟨mem_range.2 hc_lt, hsp_s1_cm1⟩⟩
    have hle_deg : degInto T.toGraph G_base (.inr s₁) ≤ 4 :=
      (degInto_le_degree G_base (.inr s₁)).trans (hmax (.inr s₁))
    have he := hdegInto_Gbase_sing s₁ hs1_not_Gbase
    rw [hse_sq_s1, Bool.toNat_true] at he
    omega
  have hu_Cr_B' : IsUnbalancedWrt T.toGraph Cr B' := by
    obtain ⟨u₀, hu₀⟩ := hPrev_ne
    exact isUnbalancedWrt_iff.2 ⟨u₀, mem_union_left _ hu₀, .inr sq, mem_union_right _ hsq_M1, by
      rw [(classDeg_eq_some_iff.1 gPrev_B').2 u₀ hu₀,
        (classDeg_eq_some_iff.1 gM1_B').2 (.inr sq) hsq_M1]
      decide⟩
  have hM1_zero_ext : ∀ X ∈ colorPartition T.toGraph r,
      X ≠ Cr → X ≠ Other → X ≠ B' → ∀ y ∈ M1, degInto T.toGraph X y = 0 := by
    intro X hX hnCr hnO hnB
    obtain ⟨_, dX, fdX⟩ := isBalancedWrt_iff.1
      (isBalancedWrt_of_mem_colorPartition_succ hM1_m hX)
    have hPrev_X0 : ∀ u ∈ Prev, degInto T.toGraph X u = 0 := fun u hu ↦ by
      have hdisj_GX : Disjoint G_base X := by
        refine disjoint_union_left.2 ⟨disjoint_of_mem_colorPartition hCr_mem hX hnCr.symm, ?_⟩
        rcases hOther_spec with rfl | ⟨hOm, _, _⟩
        · exact Finset.disjoint_empty_left _
        · exact disjoint_of_mem_colorPartition hOm hX hnO.symm
      exact (adj_mem_and_degInto_zero_of_degInto_eq_degree
        ((hPrev_cl u hu).trans (hdeg_Cr u (mem_union_left _ hu)).symm)).2 X hdisj_GX
    by_cases hdX0 : dX = 0
    · exact fun y hy ↦ (fdX y hy).trans hdX0
    · exfalso
      obtain ⟨u₀, hu₀⟩ := hPrev_ne
      have hu_X : IsUnbalancedWrt T.toGraph Cr X :=
        isUnbalancedWrt_iff.2 ⟨u₀, mem_union_left _ hu₀, .inr sq, mem_union_right _ hsq_M1, by
          rw [hPrev_X0 u₀ hu₀, fdX (.inr sq) hsq_M1]; omega⟩
      rcases hOther_spec with rfl | ⟨hOm, hOne, ⟨d₀, _, gPO, gMO⟩ | ⟨gPO, gMO⟩⟩
      · have hu_Cr_self : IsUnbalancedWrt T.toGraph Cr Cr := by
          refine isUnbalancedWrt_iff.2 ⟨u₀, mem_union_left _ hu₀,
            .inr sq, mem_union_right _ hsq_M1, ?_⟩
          have hp3 : degInto T.toGraph Cr u₀ = 3 := by simpa [G_base] using hPrev_cl u₀ hu₀
          have hd_CB : Disjoint Cr B' :=
            disjoint_of_mem_colorPartition hCr_mem hB'_mem hB'_ne_Cr.symm
          have hsum_sq : degInto T.toGraph Cr (.inr sq) + degInto T.toGraph B' (.inr sq) ≤ 3 := by
            rw [← degInto_union hd_CB, ← hdeg_sq]; exact degInto_le_degree _ _
          have hb1 := (classDeg_eq_some_iff.1 gM1_B').2 (.inr sq) hsq_M1
          omega
        exact not_three_unbalanced hT.isLR hr1 hr_lt hCr_mem hB'_mem hX
          hB'_ne_Cr.symm hnCr.symm hnB.symm
          (hCr_eq ▸ hu_Cr_self) (hCr_eq ▸ hu_Cr_B') (hCr_eq ▸ hu_X)
      · have hu_Cr_self : IsUnbalancedWrt T.toGraph Cr Cr := by
          refine isUnbalancedWrt_iff.2 ⟨u₀, mem_union_left _ hu₀,
            .inr sq, mem_union_right _ hsq_M1, ?_⟩
          have hp_sum : degInto T.toGraph Cr u₀ + d₀ = 3 := by
            have := hPrev_cl u₀ hu₀
            rw [degInto_union hdisj_CO, (classDeg_eq_some_iff.1 gPO).2 u₀ hu₀] at this
            exact this
          have hsq_sum : degInto T.toGraph Cr (.inr sq) + d₀ + 1 ≤ 3 := by
            have hle := (degInto_le_degree (G_base ∪ B') (.inr sq)).trans hdeg_sq.le
            rw [degInto_union hdisj_GB, degInto_union hdisj_CO,
              (classDeg_eq_some_iff.1 gMO).2 (.inr sq) hsq_M1,
              (classDeg_eq_some_iff.1 gM1_B').2 (.inr sq) hsq_M1] at hle
            exact hle
          omega
        exact not_three_unbalanced hT.isLR hr1 hr_lt hCr_mem hB'_mem hX
          hB'_ne_Cr.symm hnCr.symm hnB.symm
          (hCr_eq ▸ hu_Cr_self) (hCr_eq ▸ hu_Cr_B') (hCr_eq ▸ hu_X)
      · have hu_O : IsUnbalancedWrt T.toGraph Cr Other :=
          isUnbalancedWrt_iff.2 ⟨u₀, mem_union_left _ hu₀, .inr sq, mem_union_right _ hsq_M1, by
            rw [(classDeg_eq_some_iff.1 gPO).2 u₀ hu₀,
              (classDeg_eq_some_iff.1 gMO).2 (.inr sq) hsq_M1]; decide⟩
        have hOB : Other ≠ B' := fun e ↦ hs1_not_Gbase (mem_union_right _ (e.symm ▸ hs1_B'))
        exact not_three_unbalanced hT.isLR hr1 hr_lt hOm hB'_mem hX
          hOB hnO.symm hnB.symm
          (hCr_eq ▸ hu_O) (hCr_eq ▸ hu_Cr_B') (hCr_eq ▸ hu_X)
  let S := G_base ∪ B'
  have hGbase_in_S : ∀ v ∈ G_base, degInto T.toGraph S v = T.toGraph.degree v := by
    intro v hv
    rcases mem_union.1 hv with hvCr | hvO
    · rcases mem_union.1 hvCr with hvP | hvM
      · rw [degInto_union hdisj_GB, hPrev_cl v hvP,
          (classDeg_eq_some_iff.1 gPrev_B').2 v hvP, add_zero, hdeg_Cr v hvCr]
      · rcases hOther_spec with rfl | ⟨hOm, hOne, _⟩
        · have hS2 : ({Cr, B'} : Finset _) ⊆ colorPartition T.toGraph r := by
            intro X hX; rcases mem_insert.1 hX with rfl | hX'
            · exact hCr_mem
            · rw [mem_singleton.1 hX']; exact hB'_mem
          have hdeg_v := degree_eq_sum_of_colorPartition_subset hS2 (x := v) fun X hX hn ↦ by
            simp only [mem_insert, mem_singleton, not_or] at hn
            exact hM1_zero_ext X hX hn.1 (fun e ↦ by
              subst e; exact absurd (nonempty_of_mem_colorPartition hX) not_nonempty_empty)
              hn.2 v hvM
          rw [sum_pair hB'_ne_Cr.symm] at hdeg_v
          rw [degInto_union hdisj_GB]; dsimp [G_base]; rw [union_empty]; exact hdeg_v.symm
        · have hOB : Other ≠ B' := fun e ↦ hs1_not_Gbase (mem_union_right _ (e.symm ▸ hs1_B'))
          have hCr_ne_O : Cr ≠ Other := hOne.symm
          have hS3 : ({Cr, Other, B'} : Finset _) ⊆ colorPartition T.toGraph r := by
            intro X hX; simp only [mem_insert, mem_singleton] at hX
            rcases hX with rfl | rfl | rfl; exacts [hCr_mem, hOm, hB'_mem]
          have hdeg_v := degree_eq_sum_of_colorPartition_subset hS3 (x := v) fun X hX hn ↦ by
            simp only [mem_insert, mem_singleton, not_or] at hn
            exact hM1_zero_ext X hX hn.1 hn.2.1 hn.2.2 v hvM
          rw [sum_insert (by simp [hCr_ne_O, hB'_ne_Cr.symm]), sum_pair hOB] at hdeg_v
          rw [degInto_union hdisj_GB, degInto_union hdisj_CO, add_assoc]
          omega
    · have hz_cl := (hOther_cl v hvO).2
      have hb0 := (adj_mem_and_degInto_zero_of_degInto_eq_degree hz_cl).2 B' hdisj_GB
      rw [degInto_union hdisj_GB, hz_cl, hb0, add_zero]
  have hdeg_s1_34 : T.toGraph.degree (.inr s₁) = 3 ∨ T.toGraph.degree (.inr s₁) = 4 := by
    have hge := hdegInto_G_s1 ▸ degInto_le_degree G_base (.inr s₁)
    have hle := hmax (.inr s₁)
    omega
  rcases hdeg_s1_34 with hd_s1_3 | hd_s1_4
  · have hS_closed : ∀ v ∈ S, degInto T.toGraph S v = T.toGraph.degree v := fun v hv ↦ by
      rcases mem_union.1 hv with hvG | hvB
      · exact hGbase_in_S v hvG
      · rw [hB'_eq_sing, mem_singleton] at hvB; subst hvB
        have hself0 : degInto T.toGraph B' (.inr s₁) = 0 := by
          rw [hB'_eq_sing, degInto_singleton]; simp
        rw [degInto_union hdisj_GB, hdegInto_G_s1, hself0, add_zero, hd_s1_3]
    have hS_univ : S = univ := by
      by_contra hne
      exact not_degInto_eq_degree_of_isLongRefinement hT.isLR ⟨.inr s₁, mem_union_right _ hs1_B'⟩
        hne hS_closed
    by_cases hO2 : ∃ z ∈ Other, T.toGraph.degree z = 2
    · obtain ⟨z₀, hz₀, hdz2⟩ := hO2
      rcases hOther_spec with rfl | ⟨hOm, hOne, hOdeg⟩
      · exact notMem_empty _ hz₀
      · rcases hOdeg with ⟨_, hall3_O, _, _⟩ | ⟨gPO, gMO⟩
        · have := hall3_O z₀ hz₀; omega
        · have hall_O2 : ∀ z ∈ Other, T.toGraph.degree z = 2 := fun z hz ↦
            (degree_eq_of_mem_colorPartition hr1 hOm hz hz₀).trans hdz2
          have hOther_eq_c1 : Other = colorClass T.toGraph 1 z₀ := by
            ext v; rw [colorClass_one_eq_filter_degree, mem_filter]
            refine ⟨fun hv ↦ ⟨mem_univ v, (hall_O2 v hv).trans hdz2.symm⟩, fun ⟨_, hdv⟩ ↦ ?_⟩
            rcases mem_union.1 (hS_univ ▸ mem_univ v) with hvG | hvB
            · rcases mem_union.1 hvG with hvCr | hvO
              · have := hdeg_Cr v hvCr; omega
              · exact hvO
            · rw [hB'_eq_sing, mem_singleton] at hvB; subst hvB; omega
          have hr2 : 2 ≤ r := by
            have hOB : Other ≠ B' := fun e ↦ hs1_not_Gbase (mem_union_right _ (e.symm ▸ hs1_B'))
            have hCr_ne_O : Cr ≠ Other := hOne.symm
            have hS3 : ({Cr, Other, B'} : Finset _) ⊆ colorPartition T.toGraph r := by
              intro X hX; simp only [mem_insert, mem_singleton] at hX
              rcases hX with rfl | rfl | rfl; exacts [hCr_mem, hOm, hB'_mem]
            have hle := card_le_card hS3
            rw [card_insert_of_notMem (by simp [hCr_ne_O, hB'_ne_Cr.symm]), card_pair hOB,
              card_colorPartition_eq hT.isLR (by omega)] at hle
            omega
          have hbal_Cr_O : IsBalancedWrt T.toGraph Cr Other := by
            rw [hOther_eq_c1]
            exact isBalancedWrt_of_lt (by omega : 1 < r) hCr_mem
              (colorClass_mem_colorPartition 1 z₀)
          obtain ⟨u₀, hu₀⟩ := hPrev_ne
          obtain ⟨_, d_bal, f_bal⟩ := isBalancedWrt_iff.1 hbal_Cr_O
          have e1 := (f_bal u₀ (mem_union_left _ hu₀)).symm.trans
            ((classDeg_eq_some_iff.1 gPO).2 u₀ hu₀)
          have e2 := (f_bal (.inr sq) (mem_union_right _ hsq_M1)).symm.trans
            ((classDeg_eq_some_iff.1 gMO).2 (.inr sq) hsq_M1)
          omega
    · push Not at hO2
      have hall3 : ∀ v ∈ S, degInto T.toGraph S v = 3 ∧ T.toGraph.degree v = 3 := fun v hv ↦ by
        have hd3 : T.toGraph.degree v = 3 := by
          rcases mem_union.1 hv with hvG | hvB
          · rcases mem_union.1 hvG with hvCr | hvO
            · exact hdeg_Cr v hvCr
            · rcases (hOther_cl v hvO).1 with h2 | h3
              · exact absurd h2 (hO2 v hvO)
              · exact h3
          · rw [hB'_eq_sing, mem_singleton] at hvB; exact hvB ▸ hd_s1_3
        exact ⟨(hS_closed v hv).trans hd3, hd3⟩
      exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
        ⟨.inr s₁, mem_union_right _ hs1_B'⟩ hall3
  · by_cases hO2 : ∃ z ∈ Other, T.toGraph.degree z = 2
    · obtain ⟨z₀, _, hdz2⟩ := hO2
      exact not_three_degrees_of_isLongRefinement hT.isLR
        (u₁ := z₀) (u₂ := .inr sq) (u₃ := .inr s₁)
        (by omega) (by omega) (by omega)
    · push Not at hO2
      have hall_G3 : ∀ v ∈ G_base, T.toGraph.degree v = 3 := fun v hv ↦ by
        rcases mem_union.1 hv with hvCr | hvO
        · exact hdeg_Cr v hvCr
        · rcases (hOther_cl v hvO).1 with h2 | h3
          · exact absurd h2 (hO2 v hvO)
          · exact h3
      let U4 := colorClass T.toGraph 1 (.inr s₁)
      have hdegInto_U4 : ∀ v ∈ G_base, degInto T.toGraph U4 v = degInto T.toGraph B' v := by
        intro v hv
        have hadj_S := (adj_mem_and_degInto_zero_of_degInto_eq_degree (hGbase_in_S v hv)).1
        rw [degInto_eq_card_inter, degInto_eq_card_inter, hB'_eq_sing]
        congr 1; ext w
        dsimp only [U4]
        simp only [mem_inter, SimpleGraph.mem_neighborFinset, colorClass_one_eq_filter_degree,
          mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun ⟨hvw, hdw⟩ ↦ ⟨hvw, ?_⟩, fun ⟨hvw, rfl⟩ ↦ ⟨hvw, rfl⟩⟩
        rcases mem_union.1 (hadj_S w hvw) with hwG | hwB
        · have := hall_G3 w hwG; omega
        · rwa [hB'_eq_sing, mem_singleton] at hwB
      obtain ⟨u₀, hu₀⟩ := hPrev_ne
      have hnot_bal_U4 : ¬ IsBalancedWrt T.toGraph Cr U4 := by
        intro hbal
        obtain ⟨_, dU, fdU⟩ := isBalancedWrt_iff.1 hbal
        have e1 := (fdU u₀ (mem_union_left _ hu₀)).symm.trans
          ((hdegInto_U4 u₀ (mem_union_left _ (mem_union_left _ hu₀))).trans
            ((classDeg_eq_some_iff.1 gPrev_B').2 u₀ hu₀))
        have e2 := (fdU (.inr sq) (mem_union_right _ hsq_M1)).symm.trans
          ((hdegInto_U4 (.inr sq) (mem_union_left _ (mem_union_right _ hsq_M1))).trans
            ((classDeg_eq_some_iff.1 gM1_B').2 (.inr sq) hsq_M1))
        omega
      have hr_eq1 : r = 1 := by
        by_contra hr_ne1
        exact hnot_bal_U4 (isBalancedWrt_of_lt (by omega : 1 < r) hCr_mem
          (colorClass_mem_colorPartition 1 (Sum.inr s₁)))
      subst hr_eq1
      rcases hOther_spec with rfl | ⟨hOm, hOne, _⟩
      · have hπ1_eq : colorPartition T.toGraph 1 = {Cr, B'} := by
          symm
          refine eq_of_subset_of_card_le ?_ ?_
          · intro X hX; rcases mem_insert.1 hX with rfl | hX'
            · exact hCr_mem
            · rw [mem_singleton.1 hX']; exact hB'_mem
          · rw [card_pair hB'_ne_Cr.symm, card_colorPartition_eq hT.isLR hT.hcard_gt1]
        have hS_univ : S = univ := by
          ext v; simp only [mem_univ, iff_true]
          have hm : colorClass T.toGraph 1 v ∈ ({Cr, B'} : Finset _) :=
            hπ1_eq ▸ colorClass_mem_colorPartition 1 v
          rcases mem_insert.1 hm with heq | heq
          · exact mem_union_left _ (mem_union_left _ (heq ▸ self_mem_colorClass 1 v))
          · exact mem_union_right _ (mem_singleton.1 heq ▸ self_mem_colorClass 1 v)
        have hdeg_calc : T.toGraph.degree (.inr s₁) = 3 := by
          rw [← degInto_univ, ← hS_univ, degInto_union hdisj_GB, hdegInto_G_s1,
            hB'_eq_sing, degInto_singleton]
          simp
        omega
      · have hOB : Other ≠ B' := fun e ↦ hs1_not_Gbase (mem_union_right _ (e.symm ▸ hs1_B'))
        have hCr_ne_O : Cr ≠ Other := hOne.symm
        have hS3 : ({Cr, Other, B'} : Finset _) ⊆ colorPartition T.toGraph 1 := by
          intro X hX; simp only [mem_insert, mem_singleton] at hX
          rcases hX with rfl | rfl | rfl; exacts [hCr_mem, hOm, hB'_mem]
        have hle := card_le_card hS3
        rw [card_insert_of_notMem (by simp [hCr_ne_O, hB'_ne_Cr.symm]), card_pair hOB,
          card_colorPartition_eq hT.isLR hT.hcard_gt1] at hle
        omega

include hmax in
/-- Complete terminal classification after `E.lem_one_class_getting_bigger` (**Lemma 5.4**) when
`deg(A_j) = 3`, `A_j` contains no singletons, `m₀ ≤ 1`, `m₀ ≤ E.lp`, `0 < E.lp + E.t`, and all pairs
lie in `E.oneChainSet A_j m₀ (E.lp + E.t)`:
* for every `1 ≤ h < E.lp`, `c6 h` has `intr = true` and `k22Count = spCount = 0` on all 3 pairs;
* if `E.t = 0`: `0 < E.lp`, `T.nS = 0`, `oneChainSet A_j m₀ E.lp = univ`, and
  `obs_degree_bottom6_t0` holds;
* if `E.t = 1`: `T.nS = 1`, `oneChainSet A_j m₀ (E.lp + 1) = univ`, `M_1` has uniform degree `2` or
  `4`, and when `0 < E.lp`, `c6 0` has degree `3` (`intr c = intr (d-1) = intr (nP-1) =
    !sp sq c`). -/
theorem StandardEndData.terminal_of_one_chain {j m₀ : ℕ}
    (hj_lt : j < Fintype.card (LRVertex T)) (hj_le : j ≤ E.q - E.lp - 1)
    (hm₀_le1 : m₀ ≤ 1) (hm₀_lp : m₀ ≤ E.lp) (hK : 0 < E.lp + E.t)
    {A_j : Finset (LRVertex T)} (hAj_mem : A_j ∈ colorPartition T.toGraph j)
    (hchain_mem : ∀ k, m₀ ≤ k → k ≤ E.lp + E.t → E.chainClass k ∈ colorPartition T.toGraph j)
    (hAj_ne : ∀ k, m₀ ≤ k → k ≤ E.lp + E.t → A_j ≠ E.chainClass k)
    (hsp0 : IsSplitPair T.toGraph j A_j (E.chainClass m₀))
    (hAj_zero : ∀ C ∈ colorPartition T.toGraph j,
      C ≠ A_j → C ≠ E.chainClass m₀ → classDeg T.toGraph A_j C = some 0)
    (hBm₀_zero : m₀ < E.lp + E.t → ∀ C ∈ colorPartition T.toGraph j,
      C ≠ A_j → C ≠ E.chainClass m₀ → C ≠ E.chainClass (m₀ + 1) →
      classDeg T.toGraph (E.chainClass m₀) C = some 0)
    (hAj_deg3 : ∀ x ∈ A_j, T.toGraph.degree x = 3)
    (hAj_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ A_j)
    (hpairs : ∀ i < T.nP, T.pSet i ⊆ E.oneChainSet A_j m₀ (E.lp + E.t)) :
    (∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0) ∧
    ((E.t = 0 ∧ 0 < E.lp ∧ T.nS = 0 ∧ E.oneChainSet A_j m₀ E.lp = univ ∧
        T.intr (E.c - 1) = false ∧ T.intr E.c = false ∧ T.intr (T.nP - 1) = true ∧
        T.k22Count (E.c - 1) = 0 ∧ T.k22Count E.c = 0 ∧ T.k22Count (T.nP - 1) = 0) ∨
     (E.t = 1 ∧ ∃ sq : Fin T.nS, E.singQ = some sq ∧ T.nS = 1 ∧
        E.oneChainSet A_j m₀ (E.lp + 1) = univ ∧
        ((∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 2) ∨
         (∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 4)) ∧
        (0 < E.lp →
          T.intr E.c = !T.sp sq E.c ∧ T.intr (E.d - 1) = !T.sp sq E.c ∧
          T.intr (T.nP - 1) = !T.sp sq E.c ∧
          T.k22Count (E.d - 1) = 0 ∧ T.k22Count E.c = 0 ∧
          T.k22Count (T.nP - 1) = (T.sp sq E.c).toNat ∧
          T.spCount (E.d - 1) = (T.sp sq E.c).toNat ∧
          T.spCount E.c = (T.sp sq E.c).toNat ∧
          T.spCount (T.nP - 1) = (!T.sp sq E.c).toNat))) := by
  have ha2 := hT.ha2; have hab := hT.hab
  obtain ⟨_, hchain⟩ := E.lem_one_class_getting_bigger hmax hj_lt hj_le (by omega)
    hAj_mem hchain_mem hAj_ne hsp0 hAj_zero hBm₀_zero
  obtain ⟨hr_end1, _, hsp_end, _⟩ := hchain (E.lp + E.t) (by omega) le_rfl
  let r_end := j - (E.lp + E.t - m₀)
  let Prev := if E.lp + E.t = m₀ then A_j else E.oneChainSet A_j m₀ (E.lp + E.t - 1)
  have hPrev_sub : A_j ⊆ Prev := by
    dsimp [Prev]; split_ifs
    · exact Subset.rfl
    · exact subset_union_left
  obtain ⟨hPrev_m, hEnd_m, _, _, _⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR (by omega) hsp_end
  obtain ⟨u₀, hu₀⟩ := nonempty_of_mem_colorPartition hAj_mem
  have hdeg_Prev : ∀ x ∈ Prev, T.toGraph.degree x = 3 := fun x hx ↦
    (degree_eq_of_mem_colorPartition hr_end1 hPrev_m hx (hPrev_sub hu₀)).trans (hAj_deg3 u₀ hu₀)
  have hunion_eq : Prev ∪ E.chainClass (E.lp + E.t) = E.oneChainSet A_j m₀ (E.lp + E.t) := by
    simp only [Prev, StandardEndData.oneChainSet_eq_union]
    split_ifs with heq
    · rw [heq, Icc_self, singleton_biUnion]
    · have hIcc : Icc m₀ (E.lp + E.t) = insert (E.lp + E.t) (Icc m₀ (E.lp + E.t - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, biUnion_insert]; ac_rfl
  have hno_sing_c6 : ∀ k ≤ E.lp, ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ E.chainClass k := by
    intro k hk s hm
    simp only [StandardEndData.chainClass_eq_ite, hk, ↓reduceIte, LRTemplate.c6_eq_union, mem_union,
      LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hm
    rcases hm with h | h | h <;> (split_ifs at h <;> simp at h)
  have hmid_spec : ∀ h, 1 ≤ h → h < E.lp →
      T.intr (E.d - 1 - h) = true ∧ T.intr (E.c + h) = true ∧ T.intr (T.nP - 1 - h) = true ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0 := by
    intro h hh1 hh_lt
    have hk_in : T.c6 E.d E.c h ⊆ Prev := by
      have hk_eq : E.chainClass (E.lp - h) = T.c6 E.d E.c h := by
        simp [StandardEndData.chainClass_eq_ite, show E.lp - h ≤ E.lp by omega,
          show E.lp - (E.lp - h) = h by omega]
      rw [← hk_eq]; dsimp [Prev]
      simp only [show E.lp + E.t ≠ m₀ by omega, ↓reduceIte]
      exact (subset_biUnion_of_mem E.chainClass
        (mem_Icc.2 ⟨by omega, by omega⟩)).trans subset_union_right
    obtain ⟨_, hdeg_c6, hi1, hi2, k1, k2, k3, s1, s2, s3⟩ := E.obs_degree_middle6 hmax hh1 hh_lt
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := E.c + h) (by
      have := E.hc_eq; have := hT.first_symmetry_end.1; have := hT.ha_lt
      have : E.lp ≤ T.ell := min_le_left _ _; omega)
    have hx6 : x ∈ T.c6 E.d E.c h := mem_union_right _ (mem_union_left _ hx)
    have he3 := (hdeg_Prev x (hk_in hx6)).symm.trans (hdeg_c6 x hx6)
    have hit : T.intr (E.c + h) = true := by
      cases b : T.intr (E.c + h) <;> simp [b] at he3 ⊢
    exact ⟨hi1.trans hit, hit, hi2.trans hit, k1, k2, k3, s1, s2, s3⟩
  refine ⟨hmid_spec, ?_⟩
  rcases E.ht with ht0 | ht1
  · -- Case `E.t = 0`:
    left
    have hlp_pos : 0 < E.lp := by omega
    have hend_eq : E.chainClass (E.lp + E.t) = T.c6 E.d E.c 0 := by
      simp [StandardEndData.chainClass_eq_ite, ht0]
    obtain ⟨_, hdeg_b0, hi1, hi2, hi3, k1, k2, k3, _, _, _⟩ :=
      E.obs_degree_bottom6_t0 hmax hlp_pos ht0
    obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := E.lp + E.t) le_rfl
    have hy0_deg2 : T.toGraph.degree y₀ = 2 := hdeg_b0 y₀ (hend_eq ▸ hy₀)
    rcases isSplitPair_dichotomy hT.isLR hr_end1 (by omega) hsp_end with
      ⟨_, huniv, _⟩ | ⟨_, _, hsame⟩
    · rw [hunion_eq, ht0, Nat.add_zero] at huniv
      have hnS0 : T.nS = 0 := by
        by_contra hne
        let s : Fin T.nS := ⟨0, Nat.pos_of_ne_zero hne⟩
        have hm : (.inr s : LRVertex T) ∈ E.oneChainSet A_j m₀ E.lp := huniv ▸ mem_univ _
        rcases mem_union.1 hm with hmA | hmC
        · exact hAj_no_sing s hmA
        · obtain ⟨k, hk, hmk⟩ := mem_biUnion.1 hmC
          exact hno_sing_c6 k (mem_Icc.1 hk).2 s hmk
      exact ⟨ht0, hlp_pos, hnS0, huniv, hi1, hi2, hi3, k1, k2, k3⟩
    · exfalso
      have := hsame u₀ (mem_union_left _ (hPrev_sub hu₀)) y₀ (mem_union_right _ hy₀)
      have := hAj_deg3 u₀ hu₀
      omega
  · -- Case `E.t = 1`:
    right
    obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
    let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
    have hend_eq : E.chainClass (E.lp + E.t) = M1 := by
      simp [StandardEndData.chainClass_eq_ite, ht1, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq, M1]
    have hsp_M1 : IsSplitPair T.toGraph r_end Prev M1 := hend_eq ▸ hsp_end
    have hPrev_ne_m0 : E.lp + E.t ≠ m₀ := by omega
    have hPrev_eq : Prev = E.oneChainSet A_j m₀ E.lp := by
      dsimp [Prev]; simp only [hPrev_ne_m0, ↓reduceIte]; rw [ht1, Nat.add_sub_cancel]
    have hsq_only : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∈ Prev ∪ M1 → s = sq := by
      intro s hm
      rcases mem_union.1 hm with hmP | hmM
      · exfalso; rw [hPrev_eq] at hmP
        rcases mem_union.1 hmP with hmA | hmC
        · exact hAj_no_sing s hmA
        · obtain ⟨k, hk, hmk⟩ := mem_biUnion.1 hmC
          exact hno_sing_c6 k (mem_Icc.1 hk).2 s hmk
      · rcases mem_union.1 hmM with hm_p | hm_s
        · simp [LRTemplate.pSet_eq_dite,
          LRTemplate.pairSet_eq_pair] at hm_p; split_ifs at hm_p <;> simp at hm_p
        · exact Sum.inr.inj (mem_singleton.1 hm_s)
    -- Every `u ∈ Prev` has all neighbors in `Prev ∪ M1`:
    have hPrev_closed : ∀ u ∈ Prev, degInto T.toGraph (Prev ∪ M1) u = 3 := by
      intro u hu
      have hdeg3 := hdeg_Prev u hu
      rw [← hdeg3]
      rw [hPrev_eq] at hu
      rcases mem_union.1 hu with huA | huC
      · exact degInto_eq_degree_of_partition_zero_outside huA fun C hC hnsub ↦
          hAj_zero C hC (fun e ↦ hnsub (e ▸ hPrev_sub.trans subset_union_left))
            (fun e ↦ hnsub (e ▸ hPrev_eq ▸ (subset_biUnion_of_mem E.chainClass
              (mem_Icc.2 ⟨le_rfl, hm₀_lp⟩)).trans
              (subset_union_right.trans subset_union_left)))
      · obtain ⟨k, hk, huk⟩ := mem_biUnion.1 huC
        obtain ⟨hk_lo, hk_hi⟩ := mem_Icc.1 hk
        by_cases hkm : k = m₀
        · subst hkm
          exact degInto_eq_degree_of_partition_zero_outside huk fun C hC hnsub ↦
            hBm₀_zero (by omega) C hC
              (fun e ↦ hnsub (e ▸ hPrev_sub.trans subset_union_left))
              (fun e ↦ hnsub (e ▸ hPrev_eq ▸ (subset_biUnion_of_mem E.chainClass
                (mem_Icc.2 ⟨le_rfl, hm₀_lp⟩)).trans
                (subset_union_right.trans subset_union_left)))
              (fun e ↦ hnsub (by
                rw [e, ← hend_eq, hunion_eq]
                exact (subset_biUnion_of_mem E.chainClass
                  (mem_Icc.2 ⟨by omega, by omega⟩)).trans subset_union_right))
        · refine degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_
          have hmem := E.adj_mem_chainClass_neighbors hmax (by omega) hk_hi huk hadj
          rw [← hend_eq, hunion_eq]
          rcases mem_union.1 hmem with h12 | hnext
          · rcases mem_union.1 h12 with hprev | hcur
            · exact mem_union_right _
                (mem_biUnion.2 ⟨k - 1, mem_Icc.2 ⟨by omega, by omega⟩, hprev⟩)
            · exact mem_union_right _ (mem_biUnion.2 ⟨k, mem_Icc.2 ⟨hk_lo, by omega⟩, hcur⟩)
          · simp only [show k < E.lp + E.t by omega, ↓reduceIte] at hnext
            exact mem_union_right _ (mem_biUnion.2 ⟨k + 1, mem_Icc.2 ⟨by omega, by omega⟩, hnext⟩)
    rcases isSplitPair_dichotomy hT.isLR hr_end1 (by omega) hsp_M1 with
      ⟨_, huniv, hdiff_deg⟩ | ⟨hr2, _, hsame⟩
    · have huniv_one : E.oneChainSet A_j m₀ (E.lp + 1) = univ := by
        have heq : Prev ∪ M1 = E.oneChainSet A_j m₀ (E.lp + 1) := by
          rw [← hend_eq, hunion_eq, ht1]
        exact heq.symm.trans huniv
      have hnS1 : T.nS = 1 := by
        by_contra hne1
        have hpos := Fin.pos sq
        have hgt1 : 1 < T.nS := by omega
        obtain ⟨s', hs'_ne⟩ : ∃ s' : Fin T.nS, s' ≠ sq := by
          by_cases h0 : sq.1 = 0
          · exact ⟨⟨1, hgt1⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
          · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
        exact hs'_ne (hsq_only s' (huniv ▸ mem_univ _))
      have hsq_M1 : (.inr sq : LRVertex T) ∈ M1 := mem_union_right _ (mem_singleton_self _)
      have hdeg_sq_even : T.toGraph.degree (.inr sq) = 2 * T.singPairCount sq := by
        rw [T.degree_sing_eq ha2 hab sq]
        have hss0 : T.singSingCount sq = 0 := (T.singSingCount_eq_zero_iff sq).2 fun s' ↦ by
          have hs' : s' = sq := Fin.ext (by have := s'.2; have := sq.2; omega)
          rw [hs']; exact T.singEdge_irrefl sq
        omega
      have hdeg_sq_pos : 0 < T.toGraph.degree (.inr sq) := by
        by_contra hz
        exact not_closed_subset_of_isLongRefinement hT.isLR (S := {.inr sq})
          (singleton_nonempty _) (fun e ↦ by
            have := congrArg Finset.card e
            rw [card_singleton, card_univ] at this
            have := hT.hcard_gt1; omega)
          (fun x hx w hxw ↦ by
            rw [mem_singleton.1 hx] at hxw
            have := card_pos.2 ⟨w, (T.toGraph.mem_neighborFinset _ _).2 hxw⟩
            rw [T.toGraph.card_neighborFinset_eq_degree] at this; omega)
      have hdeg_sq_24 : T.toGraph.degree (.inr sq) = 2 ∨ T.toGraph.degree (.inr sq) = 4 := by
        have := hmax (.inr sq); omega
      have hM1_unif : ∀ y ∈ M1, T.toGraph.degree y = T.toGraph.degree (.inr sq) := fun y hy ↦
        degree_eq_of_mem_colorPartition hr_end1 (hend_eq ▸ hEnd_m) hy hsq_M1
      refine ⟨ht1, sq, hsq, hnS1, huniv_one,
        hdeg_sq_24.imp (fun h2 y hy ↦ (hM1_unif y hy).trans h2)
          (fun h4 y hy ↦ (hM1_unif y hy).trans h4),
        fun hlp0 ↦ ?_⟩
      obtain ⟨_, _, hdeg_b0, hi_dm1, hi_n, k1, k2, k3, s1, s2, s3, _⟩ :=
        E.obs_degree_bottom6_t1 hmax hlp0 hsq
      have hc60_sub : T.c6 E.d E.c 0 ⊆ Prev := by
        have eq0 : E.chainClass E.lp = T.c6 E.d E.c 0 := by simp [StandardEndData.chainClass_eq_ite]
        rw [← eq0, hPrev_eq]
        exact (subset_biUnion_of_mem E.chainClass (mem_Icc.2 ⟨hm₀_lp, le_rfl⟩)).trans
          subset_union_right
      obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := E.c) (by
        have := E.hc_eq; have := hT.first_symmetry_end.1; have := hT.ha_lt; omega)
      have hx₀_6 : x₀ ∈ T.c6 E.d E.c 0 := mem_union_right _ (mem_union_left _ hx₀)
      have he3 := (hdeg_Prev x₀ (hc60_sub hx₀_6)).symm.trans (hdeg_b0 x₀ hx₀_6)
      have hic : T.intr E.c = !T.sp sq E.c := by
        cases b1 : T.intr E.c <;> cases b2 : T.sp sq E.c <;> simp [b1, b2] at he3 ⊢
      exact ⟨hic, hi_dm1.trans hic, hi_n.trans hic, k1, k2, k3, s1, s2, s3⟩
    · exfalso
      have hr_sub : (r_end - 1) + 1 = r_end := by omega
      exact E.not_extra_sing_of_deg3_split_M1 hmax (r := r_end - 1) (by omega)
        (by dsimp [r_end]; omega) hsq (Other := ∅) (hr_sub ▸ hsp_M1) (Or.inl rfl)
        (fun i hi ↦ by
          rw [union_empty]
          change T.pSet i ⊆ Prev ∪ M1
          rw [← hend_eq, hunion_eq]; exact hpairs i hi)
        hsq_only (fun _ hm ↦ absurd hm (notMem_empty _))
        (fun x hx ↦ (hsame x hx u₀ (mem_union_left _ (hPrev_sub hu₀))).trans (hAj_deg3 u₀ hu₀))
        (fun u hu ↦ by simpa using hPrev_closed u hu)
        (fun _ hm ↦ absurd hm (notMem_empty _))

include hmax in
/-- Complete terminal classification after `E.lem_two_classes_getting_bigger` (**Lemma 5.5**) when
`deg(A_j) = 3`, `A_j` contains no singletons, `|M| ≤ 2`, and all pairs lie in
`D_{K-1} ∪ E_{K-1}` (`K = E.lp + E.t > 0`): forces `E.t = 0`, `1 ≤ E.lp`, `E.lp % 3 = 1`,
`D_{E.lp - 1} ∪ E_{E.lp - 1} = univ`, `deg = 2` on `D_{E.lp - 1}`, `deg = 3` on `E_{E.lp - 1}`,
and exact `intr`/`k22Count`/`spCount` across the entire `c6` chain. -/
theorem StandardEndData.terminal_of_two_chain_deg3 {j : ℕ}
    (hj_lt : j < Fintype.card (LRVertex T)) (hj_le : j ≤ E.q - E.lp - 1)
    (hK : 0 < E.lp + E.t)
    {A_j M : Finset (LRVertex T)}
    (hAj_mem : A_j ∈ colorPartition T.toGraph j)
    (hM_mem : M ∈ colorPartition T.toGraph j) (hAM_ne : A_j ≠ M)
    (hchain_mem : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j)
    (hAj_ne : ∀ k ≤ E.lp + E.t, A_j ≠ E.chainClass k)
    (hM_ne : ∀ k ≤ E.lp + E.t, M ≠ E.chainClass k)
    (hsp0 : IsSplitPair T.toGraph j A_j (E.chainClass 0))
    (gAj_M : classDeg T.toGraph A_j M = some 1)
    (gM_Aj : classDeg T.toGraph M A_j = some 2)
    (hAj_zero : ∀ C ∈ colorPartition T.toGraph j,
      C ≠ A_j → C ≠ M → C ≠ E.chainClass 0 → classDeg T.toGraph A_j C = some 0)
    (hM_zero : ∀ C ∈ colorPartition T.toGraph j,
      C ≠ A_j → C ≠ M → classDeg T.toGraph M C = some 0)
    (hB0_zero : ∀ C ∈ colorPartition T.toGraph j,
      C ≠ A_j → C ≠ E.chainClass 0 → C ≠ E.chainClass 1 →
      classDeg T.toGraph (E.chainClass 0) C = some 0)
    (hM_card : M.card ≤ 2)
    (hM_sing_card1 : (∃ s : Fin T.nS, (.inr s : LRVertex T) ∈ M) → M.card = 1)
    (hAj_deg3 : ∀ x ∈ A_j, T.toGraph.degree x = 3)
    (hAj_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ A_j)
    (hpairs : ∀ i < T.nP,
      T.pSet i ⊆ E.twoD M (E.lp + E.t - 1) ∪ E.twoE A_j (E.lp + E.t - 1)) :
    E.t = 0 ∧ 1 ≤ E.lp ∧ E.lp % 3 = 1 ∧
    E.twoD M (E.lp - 1) ∪ E.twoE A_j (E.lp - 1) = univ ∧
    (∀ x ∈ E.twoD M (E.lp - 1), T.toGraph.degree x = 2) ∧
    (∀ x ∈ E.twoE A_j (E.lp - 1), T.toGraph.degree x = 3) ∧
    T.intr (E.c - 1) = false ∧ T.intr E.c = false ∧ T.intr (T.nP - 1) = true ∧
    T.k22Count (E.c - 1) = 0 ∧ T.k22Count E.c = 0 ∧ T.k22Count (T.nP - 1) = 0 ∧
    ∀ h, 1 ≤ h → h < E.lp →
      let b := decide ((E.lp - h) % 3 ≠ 1)
      T.intr (E.d - 1 - h) = b ∧ T.intr (E.c + h) = b ∧ T.intr (T.nP - 1 - h) = b ∧
      T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
      T.k22Count (T.nP - 1 - h) = 0 ∧
      T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
      T.spCount (T.nP - 1 - h) = 0 := by
  have ha2 := hT.ha2; have hab := hT.hab
  obtain ⟨hj_bound, htwo⟩ := E.lem_two_classes_getting_bigger hmax hj_lt hj_le hK
    hAj_mem hM_mem hAM_ne hchain_mem hAj_ne hM_ne hsp0 gAj_M gM_Aj hAj_zero hM_zero hB0_zero
  let j_last := E.lp + E.t - 1
  obtain ⟨hr_end1, hDE_ne, hCr_end, hsp_end, hπ_end, hsp_false_end, hm0_end, hm1_end, hm2_end⟩ :=
    htwo j_last (by dsimp [j_last]; omega)
  let r_end := j - 2 - j_last
  let D_end := E.twoD M j_last
  let E_end := E.twoE A_j j_last
  have hD_mem : D_end ∈ colorPartition T.toGraph r_end := by
    rw [hπ_end]; exact mem_insert_self _ _
  have hE_mem : E_end ∈ colorPartition T.toGraph r_end := by
    rw [hπ_end]; exact mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨u₀, hu₀⟩ := nonempty_of_mem_colorPartition hAj_mem
  have hAj_sub_E : A_j ⊆ E_end := subset_union_left.trans subset_union_left
  have hdeg_E : ∀ x ∈ E_end, T.toGraph.degree x = 3 := fun x hx ↦
    (degree_eq_of_mem_colorPartition hr_end1 hE_mem hx (hAj_sub_E hu₀)).trans (hAj_deg3 u₀ hu₀)
  obtain ⟨z₀, hz₀⟩ := nonempty_of_mem_colorPartition hM_mem
  have hM_sub_D : M ⊆ D_end := subset_union_left
  have hM_deg_eq : ∀ x ∈ M, T.toGraph.degree x = 2 + degInto T.toGraph M x := fun x hx ↦ by
    have hS2 : ({A_j, M} : Finset _) ⊆ colorPartition T.toGraph j := by
      intro X hX; rcases mem_insert.1 hX with rfl | hX'
      · exact hAj_mem
      · rw [mem_singleton.1 hX']; exact hM_mem
    have hdeg_x := degree_eq_sum_of_colorPartition_subset hS2 (x := x) fun C hC hn ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hn
      exact (classDeg_eq_some_iff.1 (hM_zero C hC hn.1 hn.2)).2 x hx
    rw [sum_pair hAM_ne, (classDeg_eq_some_iff.1 gM_Aj).2 x hx] at hdeg_x
    exact hdeg_x
  have hM_deg23 : ∀ x ∈ M, T.toGraph.degree x = 2 ∨ T.toGraph.degree x = 3 := fun x hx ↦ by
    have h1 := hM_deg_eq x hx
    have hle1 : degInto T.toGraph M x ≤ 1 := by
      have := degInto_le_pred_card_of_mem (G := T.toGraph) hx; omega
    omega
  have hD_deg23 : ∀ z ∈ D_end, T.toGraph.degree z = 2 ∨ T.toGraph.degree z = 3 := fun z hz ↦ by
    have heq := degree_eq_of_mem_colorPartition hr_end1 hD_mem hz (hM_sub_D hz₀)
    rcases hM_deg23 z₀ hz₀ with h2 | h3
    · exact Or.inl (heq.trans h2)
    · exact Or.inr (heq.trans h3)
  have hchain_sub_DE : ∀ k ≤ E.lp + E.t, E.chainClass k ⊆ D_end ∪ E_end := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      exact (subset_union_right.trans subset_union_left).trans subset_union_right
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have hi_le : i ≤ j_last := by dsimp [j_last]; omega
      by_cases hm3 : i % 3 = 0
      · exact ((subset_biUnion_of_mem (fun m ↦ E.chainClass (m + 1))
          (mem_filter.2 ⟨mem_Iic.2 hi_le, hm3⟩)).trans subset_union_right).trans subset_union_left
      · exact ((subset_biUnion_of_mem (fun m ↦ E.chainClass (m + 1))
          (mem_filter.2 ⟨mem_Iic.2 hi_le, hm3⟩)).trans subset_union_right).trans subset_union_right
  have hbase_closed : ∀ v,
      (v ∈ A_j ∨ v ∈ M ∨ ∃ k ≤ E.lp, v ∈ E.chainClass k) →
      degInto T.toGraph (D_end ∪ E_end) v = T.toGraph.degree v := by
    rintro v (hvA | hvM | ⟨k, hk_lp, hvk⟩)
    · exact degInto_eq_degree_of_partition_zero_outside hvA fun C hC hnsub ↦
        hAj_zero C hC (fun e ↦ hnsub (e ▸ hAj_sub_E.trans subset_union_right))
          (fun e ↦ hnsub (e ▸ hM_sub_D.trans subset_union_left))
          (fun e ↦ hnsub (e ▸ hchain_sub_DE 0 (by omega)))
    · exact degInto_eq_degree_of_partition_zero_outside hvM fun C hC hnsub ↦
        hM_zero C hC (fun e ↦ hnsub (e ▸ hAj_sub_E.trans subset_union_right))
          (fun e ↦ hnsub (e ▸ hM_sub_D.trans subset_union_left))
    · by_cases hk0 : k = 0
      · subst hk0
        exact degInto_eq_degree_of_partition_zero_outside hvk fun C hC hnsub ↦
          hB0_zero C hC (fun e ↦ hnsub (e ▸ hAj_sub_E.trans subset_union_right))
            (fun e ↦ hnsub (e ▸ hchain_sub_DE 0 (by omega)))
            (fun e ↦ hnsub (e ▸ hchain_sub_DE 1 (by omega)))
      · refine degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_
        have hmem := E.adj_mem_chainClass_neighbors hmax (by omega) hk_lp hvk hadj
        rcases mem_union.1 hmem with h12 | hnext
        · rcases mem_union.1 h12 with hprev | hcur
          · exact hchain_sub_DE (k - 1) (by omega) hprev
          · exact hchain_sub_DE k (by omega) hcur
        · split_ifs at hnext with hlt_K
          · exact hchain_sub_DE (k + 1) (by omega) hnext
          · exact absurd hnext (notMem_empty _)
  have hno_sing_c6 : ∀ k ≤ E.lp, ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ E.chainClass k := by
    intro k hk s hm
    simp only [StandardEndData.chainClass_eq_ite, hk, ↓reduceIte, LRTemplate.c6_eq_union, mem_union,
      LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hm
    rcases hm with h | h | h <;> (split_ifs at h <;> simp at h)
  have ht0 : E.t = 0 := by
    rcases E.ht with ht0 | ht1
    · exact ht0
    · exfalso
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      have hj_last_eq : j_last = E.lp := by dsimp [j_last]; omega
      let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
      have hend_eq : E.chainClass (j_last + 1) = M1 := by
        simp [StandardEndData.chainClass_eq_ite, hj_last_eq, show ¬ (E.lp + 1 ≤
          E.lp) by omega, hsq, M1]
      have hsp_sq_false : T.sp sq E.c = false := by
        by_cases hm2 : E.lp % 3 ≠ 2
        · exact hsp_false_end (by dsimp [j_last]; omega) ht1 hm2 sq hsq
        · push Not at hm2
          have hlp_pos : 0 < E.lp := by omega
          have hM1_sub_E : M1 ⊆ E_end := by
            rw [← hend_eq]
            exact (subset_biUnion_of_mem (fun m ↦ E.chainClass (m + 1))
              (mem_filter.2 ⟨mem_Iic.2 le_rfl, by rw [hj_last_eq]; omega⟩)).trans subset_union_right
          have hdeg_sq3 : T.toGraph.degree (.inr sq) = 3 :=
            hdeg_E _ (hM1_sub_E (mem_union_right _ (mem_singleton_self _)))
          cases b : T.sp sq E.c
          · rfl
          · have h4 := ((E.obs_degree_bottom6_t1 hmax hlp_pos hsq).2.2.2.2.2.2.2.2.2.2.2 b).2.2.2.1
            omega
      have hstep1 : E.chainStepDeg j_last = 1 := by
        simp [StandardEndData.chainStepDeg_eq_ite, hj_last_eq, hsq, hsp_sq_false]
      have hsq_no_M : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∈ M → T.singEdge sq s = false := by
        intro s hsM
        have g0 := (classDeg_eq_some_iff.1
          (hM_zero _ (hchain_mem (E.lp + 1) (by omega)) (hAj_ne (E.lp + 1) (by omega)).symm
            (hM_ne (E.lp + 1) (by omega)).symm)).2 (.inr s) hsM
        have hm1_eq : E.chainClass (E.lp + 1) = M1 := by
          simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq, M1]
        rw [hm1_eq] at g0
        cases b : T.singEdge sq s
        · rfl
        · exfalso
          have hadj : T.toGraph.Adj (.inr s) (.inr sq) := by
            rw [T.toGraph_adj_iff ha2 hab]; exact (T.singEdge_symm s sq).trans b
          have hm : (.inr sq : LRVertex T) ∈ T.toGraph.neighborFinset (.inr s) ∩ M1 :=
            mem_inter.2 ⟨(T.toGraph.mem_neighborFinset _ _).2 hadj,
              mem_union_right _ (mem_singleton_self _)⟩
          have := card_pos.2 ⟨_, hm⟩
          rw [degInto_eq_card_inter] at g0; omega
      have hmod_cases : j_last % 3 = 0 ∨ j_last % 3 = 1 ∨ j_last % 3 = 2 := by omega
      rcases hmod_cases with hm0 | hm1 | hm2
      · obtain ⟨gP_E, gM1_E_raw, _⟩ := hm0_end hm0
        rw [hj_last_eq] at gP_E gM1_E_raw
        simp only [lt_irrefl, ↓reduceIte] at gP_E gM1_E_raw
        rw [← hj_last_eq] at gP_E gM1_E_raw
        rw [hstep1, mul_one, hend_eq] at gM1_E_raw
        let PrevD := if j_last = 0 then M else E.twoD M (j_last - 1)
        have hsp_M1 : IsSplitPair T.toGraph (r_end + 1) PrevD M1 := by
          simpa [hm0, hend_eq, PrevD] using hsp_end
        have hr_lt : r_end + 1 < Fintype.card (LRVertex T) := by dsimp [r_end, j_last]; omega
        have hD_split : D_end = PrevD ∪ M1 := by
          obtain ⟨_, _, _, hCr_s, _⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hr_lt hsp_M1
          have hCr_D : splitClass hT.isLR r_end hr_lt = D_end := by
            simpa [hm0] using hCr_end hr_lt
          exact hCr_D.symm.trans hCr_s
        rcases hM_deg23 z₀ hz₀ with hdz2 | hdz3
        · have hall_D2 : ∀ z ∈ D_end, T.toGraph.degree z = 2 := fun z hz ↦
            (degree_eq_of_mem_colorPartition hr_end1 hD_mem hz (hM_sub_D hz₀)).trans hdz2
          have gD_E2 : classDeg T.toGraph D_end E_end = some 2 := by
            rw [hD_split]; exact classDeg_union_left gP_E gM1_E_raw
          have hbal_all : ∀ C' ∈ colorPartition T.toGraph r_end,
              IsBalancedWrt T.toGraph D_end C' := by
            intro C' hC'
            by_cases hCE : C' = E_end
            · subst hCE; exact isBalancedWrt_iff.2 ⟨⟨z₀, hM_sub_D hz₀⟩, 2,
                (classDeg_eq_some_iff.1 gD_E2).2⟩
            · refine isBalancedWrt_iff.2 ⟨⟨z₀, hM_sub_D hz₀⟩, 0, fun z hz ↦ ?_⟩
              have hd2 := ((classDeg_eq_some_iff.1 gD_E2).2 z hz).trans (hall_D2 z hz).symm
              exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hd2).2 C'
                (disjoint_of_mem_colorPartition hE_mem hC' (Ne.symm hCE))
          have hD_in_succ : D_end ∈ colorPartition T.toGraph (r_end + 1) :=
            (mem_colorPartition_succ_iff hD_mem).2 hbal_all
          have hCr_eq_D : splitClass hT.isLR r_end hr_lt = D_end := by
            simpa [hm0] using hCr_end hr_lt
          have hnot_succ := (mem_sdiff.1 (by
            rw [(splitClass_spec hT.isLR hr_lt).2.1]; exact mem_singleton_self _)).2
          exact hnot_succ (hCr_eq_D ▸ hD_in_succ)
        · have hall_D3 : ∀ z ∈ D_end, T.toGraph.degree z = 3 := fun z hz ↦
            (degree_eq_of_mem_colorPartition hr_end1 hD_mem hz (hM_sub_D hz₀)).trans hdz3
          have hM_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ M := fun s hsM ↦ by
            have hc1 := hM_sing_card1 ⟨s, hsM⟩
            have hd_le0 : degInto T.toGraph M z₀ ≤ 0 := by
              have := degInto_le_pred_card_of_mem (G := T.toGraph) hz₀; omega
            have := hM_deg_eq z₀ hz₀; omega
          have hPrevD_mem : ∀ u ∈ PrevD, u ∈ M ∨ ∃ k ≤ E.lp, u ∈ E.chainClass k := by
            intro u hu; dsimp [PrevD] at hu; split_ifs at hu with h0
            · exact Or.inl hu
            · rcases mem_union.1 hu with huM | huC
              · exact Or.inl huM
              · obtain ⟨i, hi, hui⟩ := mem_biUnion.1 huC
                exact Or.inr ⟨i + 1, by rw [mem_filter, mem_Iic] at hi; omega, hui⟩
          have hE_mem_el : ∀ z ∈ E_end, z ∈ A_j ∨ ∃ k ≤ E.lp, z ∈ E.chainClass k := by
            intro z hz
            rcases mem_union.1 hz with hzA0 | hzC
            · rcases mem_union.1 hzA0 with hzA | hz0
              · exact Or.inl hzA
              · exact Or.inr ⟨0, Nat.zero_le _, hz0⟩
            · obtain ⟨i, hi, hzi⟩ := mem_biUnion.1 hzC
              obtain ⟨hi_le, hi_m⟩ := mem_filter.1 hi; rw [mem_Iic] at hi_le
              exact Or.inr ⟨i + 1, by omega, hzi⟩
          exact E.not_extra_sing_of_deg3_split_M1 hmax hr_end1 hr_lt hsq hsp_M1
            (Or.inr ⟨hE_mem, hD_split ▸ hDE_ne.symm, Or.inl ⟨2, hdeg_E, gP_E, gM1_E_raw⟩⟩)
            (fun i hi ↦ by
              change T.pSet i ⊆ PrevD ∪ M1 ∪ E_end
              rw [← hD_split]
              exact hpairs i hi)
            (fun s hs ↦ by
              rcases mem_union.1 hs with hsP | hsM1
              · exfalso
                rcases hPrevD_mem _ hsP with hsM | ⟨k, hk, hsk⟩
                · exact hM_no_sing s hsM
                · exact hno_sing_c6 k hk s hsk
              · rcases mem_union.1 hsM1 with hsp' | hss'
                · simp [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hsp'
                  split_ifs at hsp' <;> simp at hsp'
                · exact Sum.inr.inj (mem_singleton.1 hss'))
            (fun s hsE ↦ by
              exfalso
              rcases hE_mem_el _ hsE with hsA | ⟨k, hk, hsk⟩
              · exact hAj_no_sing s hsA
              · exact hno_sing_c6 k hk s hsk)
            (fun x hx ↦ hall_D3 x (hD_split ▸ hx))
            (fun u hu ↦ by
              rw [← hD_split, ← hall_D3 u (hD_split ▸ mem_union_left _ hu)]
              rcases hPrevD_mem u hu with huM | hk
              · exact hbase_closed u (Or.inr (Or.inl huM))
              · exact hbase_closed u (Or.inr (Or.inr hk)))
            (fun z hz ↦ ⟨Or.inr (hdeg_E z hz), by
              rw [← hD_split]
              rcases hE_mem_el z hz with hzA | hk
              · exact hbase_closed z (Or.inl hzA)
              · exact hbase_closed z (Or.inr (Or.inr hk))⟩)
      · -- `j_last % 3 = 1`: `E_end = PrevE ∪ M1` is unbalanced wrt 3 classes (`D_end, E_end, B'`)!
        obtain ⟨_, gPrevE_D, gM1_D_raw⟩ := hm1_end hm1
        rw [hj_last_eq] at gPrevE_D gM1_D_raw
        simp only [lt_irrefl, ↓reduceIte] at gPrevE_D gM1_D_raw
        rw [← hj_last_eq] at gPrevE_D gM1_D_raw
        rw [hstep1, mul_one, hend_eq] at gM1_D_raw
        let PrevE := E.twoE A_j (j_last - 1)
        have hj_ne0 : j_last ≠ 0 := by omega
        have hsp_M1 : IsSplitPair T.toGraph (r_end + 1) PrevE M1 := by
          simpa [hj_ne0, hm1, hend_eq, PrevE] using hsp_end
        have hr_lt : r_end + 1 < Fintype.card (LRVertex T) := by dsimp [r_end, j_last]; omega
        have hE_split : E_end = PrevE ∪ M1 := by
          obtain ⟨_, _, _, hCr_s, _⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hr_lt hsp_M1
          have hCr_E : splitClass hT.isLR r_end hr_lt = E_end := by
            simpa [hm1] using hCr_end hr_lt
          exact hCr_E.symm.trans hCr_s
        have hsq_M1 : (.inr sq : LRVertex T) ∈ M1 := mem_union_right _ (mem_singleton_self _)
        have hdeg_sq : T.toGraph.degree (.inr sq) = 3 :=
          hdeg_E _ (hE_split ▸ mem_union_right _ hsq_M1)
        have hsq_pc : 1 ≤ T.singPairCount sq := by
          have hsp_n : T.sp sq (T.nP - 1) = true := by
            have := (E.ht1_spec sq hsq).2.2.2.2.2.1; rw [hsp_sq_false] at this; exact this
          have hm : T.nP - 1 ∈ (range T.nP).filter (fun i ↦ T.sp sq i) :=
            mem_filter.2 ⟨mem_range.2 (by have := hT.hb_lt; omega), hsp_n⟩
          exact card_pos.2 ⟨_, hm⟩
        have hsq_ss1 : T.singSingCount sq = 1 := by
          have := T.degree_sing_eq ha2 hab sq; omega
        obtain ⟨s₁, hs₁_mem⟩ : ∃ s₁ : Fin T.nS,
            s₁ ∈ univ.filter (fun s' : Fin T.nS ↦ T.singEdge sq s') :=
          card_pos.1 (by simp only [LRTemplate.singSingCount_eq_card] at hsq_ss1; omega)
        have hse_s1 : T.singEdge sq s₁ = true := (mem_filter.1 hs₁_mem).2
        have hadj_sq_s1 : T.toGraph.Adj (.inr sq) (.inr s₁) := by
          rw [T.toGraph_adj_iff ha2 hab]; exact hse_s1
        have hs1_not_DE : (.inr s₁ : LRVertex T) ∉ D_end ∪ E_end := fun hm ↦ by
          rcases mem_union.1 hm with hmD | hmE
          · rcases mem_union.1 hmD with hmM | hmC
            · rw [hsq_no_M s₁ hmM] at hse_s1; cases hse_s1
            · obtain ⟨i, hi, hsi⟩ := mem_biUnion.1 hmC
              exact hno_sing_c6 (i + 1) (by rw [mem_filter, mem_Iic] at hi; omega) s₁ hsi
          · rw [hE_split] at hmE
            rcases mem_union.1 hmE with hmP | hmM1
            · rcases mem_union.1 hmP with hmA0 | hmC
              · rcases mem_union.1 hmA0 with hmA | hm0
                · exact hAj_no_sing s₁ hmA
                · exact hno_sing_c6 0 (Nat.zero_le _) s₁ hm0
              · obtain ⟨i, hi, hsi⟩ := mem_biUnion.1 hmC
                exact hno_sing_c6 (i + 1) (by rw [mem_filter, mem_Iic] at hi; omega) s₁ hsi
            · rcases mem_union.1 hmM1 with hmp | hms
              · simp [LRTemplate.pSet_eq_dite,
                LRTemplate.pairSet_eq_pair] at hmp; split_ifs at hmp <;> simp at hmp
              · have he := Sum.inr.inj (mem_singleton.1 hms)
                rw [he, T.singEdge_irrefl] at hse_s1; cases hse_s1
        let B' := colorClass T.toGraph r_end (.inr s₁)
        have hB'_mem : B' ∈ colorPartition T.toGraph r_end :=
          colorClass_mem_colorPartition r_end (Sum.inr s₁)
        have hs1_B' : (.inr s₁ : LRVertex T) ∈ B' := self_mem_colorClass r_end (Sum.inr s₁)
        have hB'_ne_D : B' ≠ D_end := fun e ↦ hs1_not_DE (mem_union_left _ (e ▸ hs1_B'))
        have hB'_ne_E : B' ≠ E_end := fun e ↦ hs1_not_DE (mem_union_right _ (e ▸ hs1_B'))
        have hu0_PrevE : u₀ ∈ PrevE := subset_union_left (subset_union_left hu₀)
        have hu0_cl := hbase_closed u₀ (Or.inl hu₀)
        have hdisj_DE : Disjoint D_end E_end :=
          disjoint_of_mem_colorPartition hD_mem hE_mem hDE_ne
        have hu0_degE : degInto T.toGraph E_end u₀ = 2 := by
          have := hu0_cl
          rw [degInto_union hdisj_DE, (classDeg_eq_some_iff.1 gPrevE_D).2 u₀ hu0_PrevE,
            hAj_deg3 u₀ hu₀] at this
          omega
        have hu0_degB : degInto T.toGraph B' u₀ = 0 :=
          (adj_mem_and_degInto_zero_of_degInto_eq_degree hu0_cl).2 B'
            (disjoint_union_left.2 ⟨disjoint_of_mem_colorPartition hD_mem hB'_mem hB'_ne_D.symm,
              disjoint_of_mem_colorPartition hE_mem hB'_mem hB'_ne_E.symm⟩)
        have hsq_degB_pos : 1 ≤ degInto T.toGraph B' (.inr sq) :=
          card_pos.2 ⟨.inr s₁, mem_inter.2
            ⟨(T.toGraph.mem_neighborFinset _ _).2 hadj_sq_s1, hs1_B'⟩⟩
        have hsq_degE : degInto T.toGraph E_end (.inr sq) = 0 := by
          have hdisj_DEB : Disjoint (D_end ∪ E_end) B' :=
            disjoint_union_left.2 ⟨disjoint_of_mem_colorPartition hD_mem hB'_mem hB'_ne_D.symm,
              disjoint_of_mem_colorPartition hE_mem hB'_mem hB'_ne_E.symm⟩
          have hle := (degInto_le_degree ((D_end ∪ E_end) ∪ B') (.inr sq)).trans hdeg_sq.le
          rw [degInto_union hdisj_DEB, degInto_union hdisj_DE,
            (classDeg_eq_some_iff.1 gM1_D_raw).2 (.inr sq) hsq_M1] at hle
          omega
        have hCr_E : splitClass hT.isLR r_end hr_lt = E_end := by simpa [hm1] using hCr_end hr_lt
        have hu_D : IsUnbalancedWrt T.toGraph E_end D_end :=
          isUnbalancedWrt_iff.2 ⟨u₀, hE_split ▸ mem_union_left _ hu0_PrevE,
            .inr sq, hE_split ▸ mem_union_right _ hsq_M1, by
              rw [(classDeg_eq_some_iff.1 gPrevE_D).2 u₀ hu0_PrevE,
                (classDeg_eq_some_iff.1 gM1_D_raw).2 (.inr sq) hsq_M1]; decide⟩
        have hu_E : IsUnbalancedWrt T.toGraph E_end E_end :=
          isUnbalancedWrt_iff.2 ⟨u₀, hE_split ▸ mem_union_left _ hu0_PrevE,
            .inr sq, hE_split ▸ mem_union_right _ hsq_M1, by omega⟩
        have hu_B : IsUnbalancedWrt T.toGraph E_end B' :=
          isUnbalancedWrt_iff.2 ⟨u₀, hE_split ▸ mem_union_left _ hu0_PrevE,
            .inr sq, hE_split ▸ mem_union_right _ hsq_M1, by omega⟩
        exact not_three_unbalanced hT.isLR hr_end1 hr_lt hD_mem hE_mem hB'_mem
          hDE_ne hB'_ne_D.symm hB'_ne_E.symm
          (hCr_E ▸ hu_D) (hCr_E ▸ hu_E) (hCr_E ▸ hu_B)
      · -- `j_last % 3 = 2`: `E_end = PrevE ∪ M1`, `classDeg` into `D_end` is `1` vs `0`
        obtain ⟨_, gPrevE_D, gM1_D0⟩ := hm2_end hm2
        rw [hend_eq] at gM1_D0
        let PrevE := E.twoE A_j (j_last - 1)
        have hj_ne0 : j_last ≠ 0 := by omega
        have hsp_M1 : IsSplitPair T.toGraph (r_end + 1) PrevE M1 := by
          simpa [hj_ne0, hm2, hend_eq, PrevE] using hsp_end
        have hr_lt : r_end + 1 < Fintype.card (LRVertex T) := by dsimp [r_end, j_last]; omega
        have hE_split : E_end = PrevE ∪ M1 := by
          obtain ⟨_, _, _, hCr_s, _⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hr_lt hsp_M1
          have hCr_E : splitClass hT.isLR r_end hr_lt = E_end := by
            simpa [hm2] using hCr_end hr_lt
          exact hCr_E.symm.trans hCr_s
        have hPrevE_mem : ∀ u ∈ PrevE, u ∈ A_j ∨ ∃ k ≤ E.lp, u ∈ E.chainClass k := by
          intro u hu
          rcases mem_union.1 hu with huA0 | huC
          · rcases mem_union.1 huA0 with huA | hu0
            · exact Or.inl huA
            · exact Or.inr ⟨0, Nat.zero_le _, hu0⟩
          · obtain ⟨i, hi, hui⟩ := mem_biUnion.1 huC
            exact Or.inr ⟨i + 1, by rw [mem_filter, mem_Iic] at hi; omega, hui⟩
        have hD_mem_el : ∀ z ∈ D_end, z ∈ M ∨ ∃ k ≤ E.lp, z ∈ E.chainClass k := by
          intro z hz
          rcases mem_union.1 hz with hzM | hzC
          · exact Or.inl hzM
          · obtain ⟨i, hi, hzi⟩ := mem_biUnion.1 hzC
            obtain ⟨hi_le, hi_m⟩ := mem_filter.1 hi; rw [mem_Iic] at hi_le
            exact Or.inr ⟨i + 1, by omega, hzi⟩
        exact E.not_extra_sing_of_deg3_split_M1 hmax hr_end1 hr_lt hsq hsp_M1
          (Or.inr ⟨hD_mem, hE_split ▸ hDE_ne, Or.inr ⟨gPrevE_D, gM1_D0⟩⟩)
          (fun i hi ↦ by
            rw [union_comm (PrevE ∪ M1) D_end, ← hE_split]
            exact hpairs i hi)
          (fun s hs ↦ by
            rcases mem_union.1 hs with hsP | hsM1
            · exfalso
              rcases hPrevE_mem _ hsP with hsA | ⟨k, hk, hsk⟩
              · exact hAj_no_sing s hsA
              · exact hno_sing_c6 k hk s hsk
            · rcases mem_union.1 hsM1 with hsp' | hss'
              · simp [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hsp'
                split_ifs at hsp' <;> simp at hsp'
              · exact Sum.inr.inj (mem_singleton.1 hss'))
          (fun s hsD ↦ by
            rcases hD_mem_el _ hsD with hsM | ⟨k, hk, hsk⟩
            · exact hsq_no_M s hsM
            · exfalso; exact hno_sing_c6 k hk s hsk)
          (fun x hx ↦ hdeg_E x (hE_split ▸ hx))
          (fun u hu ↦ by
            rw [union_comm (PrevE ∪ M1) D_end, ← hE_split,
              ← hdeg_E u (hE_split ▸ mem_union_left _ hu)]
            rcases hPrevE_mem u hu with huA | hk
            · exact hbase_closed u (Or.inl huA)
            · exact hbase_closed u (Or.inr (Or.inr hk)))
          (fun z hz ↦ ⟨hD_deg23 z hz, by
            rw [union_comm (PrevE ∪ M1) D_end, ← hE_split]
            rcases hD_mem_el z hz with hzM | hk
            · exact hbase_closed z (Or.inr (Or.inl hzM))
            · exact hbase_closed z (Or.inr (Or.inr hk))⟩)
  -- Now `E.t = 0`!
  have hlp_pos : 1 ≤ E.lp := by omega
  have hj_last_eq : j_last = E.lp - 1 := by dsimp [j_last]; omega
  obtain ⟨_, hdeg_b0, hi1, hi2, hi3, k1, k2, k3, _, _, _⟩ :=
    E.obs_degree_bottom6_t0 hmax hlp_pos ht0
  have hend_c6 : E.chainClass E.lp = T.c6 E.d E.c 0 := by simp [StandardEndData.chainClass_eq_ite]
  -- `c6 0` has degree `2 ≠ 3`, so `c6 0` cannot lie in `E_end` (degree `3`), forcing `E.lp % 3 =
  -- 1`!
  have hlp_mod1 : E.lp % 3 = 1 := by
    by_contra hnm1
    have hc60_in_E : E.chainClass E.lp ⊆ E_end := by
      have eq_j : E.lp = j_last + 1 := by omega
      rw [eq_j]
      exact (subset_biUnion_of_mem (fun m ↦ E.chainClass (m + 1))
        (mem_filter.2 ⟨mem_Iic.2 le_rfl, by omega⟩)).trans subset_union_right
    obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := E.lp) (by omega)
    have hd2 := hdeg_b0 y₀ (hend_c6 ▸ hy₀)
    have hd3 := hdeg_E y₀ (hc60_in_E hy₀)
    omega
  have hc60_in_D : E.chainClass E.lp ⊆ D_end := by
    have eq_j : E.lp = j_last + 1 := by omega
    rw [eq_j]
    exact (subset_biUnion_of_mem (fun m ↦ E.chainClass (m + 1))
      (mem_filter.2 ⟨mem_Iic.2 le_rfl, by omega⟩)).trans subset_union_right
  obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := E.lp) (by omega)
  have hy0_deg2 : T.toGraph.degree y₀ = 2 := hdeg_b0 y₀ (hend_c6 ▸ hy₀)
  have hdeg_D2 : ∀ x ∈ D_end, T.toGraph.degree x = 2 := fun x hx ↦
    (degree_eq_of_mem_colorPartition hr_end1 hD_mem hx (hc60_in_D hy₀)).trans hy0_deg2
  -- `D_end ∪ E_end` is closed (`E.t = 0`), so `D_end ∪ E_end = univ`!
  have hDE_closed : ∀ v ∈ D_end ∪ E_end,
      degInto T.toGraph (D_end ∪ E_end) v = T.toGraph.degree v := by
    intro v hv
    rcases mem_union.1 hv with hvD | hvE
    · rcases mem_union.1 hvD with hvM | hvC
      · exact hbase_closed v (Or.inr (Or.inl hvM))
      · obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hvC
        exact hbase_closed v (Or.inr (Or.inr ⟨i +
          1, by rw [mem_filter, mem_Iic] at hi; omega, hvi⟩))
    · rcases mem_union.1 hvE with hvA0 | hvC
      · rcases mem_union.1 hvA0 with hvA | hv0
        · exact hbase_closed v (Or.inl hvA)
        · exact hbase_closed v (Or.inr (Or.inr ⟨0, Nat.zero_le _, hv0⟩))
      · obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hvC
        exact hbase_closed v (Or.inr (Or.inr ⟨i +
          1, by rw [mem_filter, mem_Iic] at hi; omega, hvi⟩))
  have hDE_univ : D_end ∪ E_end = univ := by
    by_contra hne
    exact not_degInto_eq_degree_of_isLongRefinement hT.isLR
      ⟨u₀, mem_union_right _ (hAj_sub_E hu₀)⟩ hne hDE_closed
  refine ⟨ht0, hlp_pos, hlp_mod1, by simpa [D_end, E_end, hj_last_eq] using hDE_univ,
    by simpa [D_end, hj_last_eq] using hdeg_D2,
    by simpa [E_end, hj_last_eq] using hdeg_E,
    hi1, hi2, hi3, k1, k2, k3, fun h hh1 hh_lt ↦ ?_⟩
  dsimp only []
  obtain ⟨_, hdeg_c6, hi_d, hi_n, km1, km2, km3, sm1, sm2, sm3⟩ :=
    E.obs_degree_middle6 hmax hh1 hh_lt
  obtain ⟨x, hx⟩ := T.pSet_nonempty (m := E.c + h) (by
    have := E.hc_eq; have := hT.first_symmetry_end.1; have := hT.ha_lt
    have : E.lp ≤ T.ell := min_le_left _ _; omega)
  have hx6 : x ∈ T.c6 E.d E.c h := mem_union_right _ (mem_union_left _ hx)
  let m := E.lp - h
  have hm_eq : E.chainClass m = T.c6 E.d E.c h := by
    simp [StandardEndData.chainClass_eq_ite, show m ≤ E.lp by omega, show E.lp - m = h by omega]
  by_cases hm3 : m % 3 = 1
  · have h_in_D : T.c6 E.d E.c h ⊆ D_end := by
      rw [← hm_eq, show m = (m - 1) + 1 by omega]
      exact (subset_biUnion_of_mem (fun k ↦ E.chainClass (k + 1))
        (mem_filter.2 ⟨mem_Iic.2 (by dsimp [m]; omega), by omega⟩)).trans subset_union_right
    have he2 := (hdeg_D2 x (h_in_D hx6)).symm.trans (hdeg_c6 x hx6)
    have hif : T.intr (E.c + h) = false := by
      cases b : T.intr (E.c + h) <;> simp [b] at he2 ⊢
    have hb_f : decide (m % 3 ≠ 1) = false := decide_eq_false (by omega)
    rw [hb_f]
    exact ⟨hi_d.trans hif, hif, hi_n.trans hif, km1, km2, km3, sm1, sm2, sm3⟩
  · have h_in_E : T.c6 E.d E.c h ⊆ E_end := by
      rw [← hm_eq, show m = (m - 1) + 1 by omega]
      exact (subset_biUnion_of_mem (fun k ↦ E.chainClass (k + 1))
        (mem_filter.2 ⟨mem_Iic.2 (by dsimp [m]; omega), by omega⟩)).trans subset_union_right
    have he3 := (hdeg_E x (h_in_E hx6)).symm.trans (hdeg_c6 x hx6)
    have hit : T.intr (E.c + h) = true := by
      cases b : T.intr (E.c + h) <;> simp [b] at he3 ⊢
    have hb_t : decide (m % 3 ≠ 1) = true := decide_eq_true hm3
    rw [hb_t]
    exact ⟨hi_d.trans hit, hit, hi_n.trans hit, km1, km2, km3, sm1, sm2, sm3⟩

end StandardChainEnd

end Papers.arxiv_2510_20802

