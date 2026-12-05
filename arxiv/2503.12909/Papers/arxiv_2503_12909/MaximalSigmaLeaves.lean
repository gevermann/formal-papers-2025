module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12909.SupportVertexDegree
public import Papers.arxiv_2503_12909.Basic

/-!
# Maximal $\sigma$-Irregularity with Prescribed Leaf Count Forces a Universal Vertex

This module formalizes under standard Lean axioms the theorem of Yang and Deng (cited as Lemma 2.3
in Hamoud and Abdullah, `arXiv:2503.12909`) stating that every connected simple graph on $n$
vertices with $p$ pendant vertices ($1 \le p \le n - 3$) maximizing $\sigma$-irregularity among all
such graphs satisfies $\Delta(G) = n - 1$, together with its `sigmaMax` classwise formulation and a
joint satisfiability witness over the full range $1 \le p \le n - 3$.

## Main declarations

- `maxDegree_eq_card_sub_one_of_maximal_sigmaIrregularity`: any connected graph `G` on `V` with
  `1 ≤ G.leafFinset.card ≤ Fintype.card V - 3` maximizing `SimpleGraph.sigmaIrregularity` among all
  connected graphs on `V` with the same leaf count has `G.maxDegree = Fintype.card V - 1`.
- `maxDegree_eq_sub_one_of_sigmaIrregularity_eq_sigmaMax`: explicit `(n, p)` and `sigmaMax`
  formulation proving `G.maxDegree = n - 1` whenever `G` attains
  `sigmaMax {H : SimpleGraph V | H.Connected ∧ H.leafFinset.card = p}` for `1 ≤ p ≤ n - 3`.
- `exists_maximal_sigmaIrregularity_with_leaves`: joint satisfiability / non-vacuity witness
  establishing that for every `1 ≤ p ≤ n - 3`, there exists a connected graph on `Fin n` with `p`
  leaves attaining `sigmaMax` and `G.maxDegree = n - 1`.

## Source correspondence

Corresponds to Lemma 2.3 (`\label{le2.1}`, `main.tex` L145–147, Yang & Deng) of
`main.tex`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

private lemma false_of_two_nonLeaf_neighbors
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hp_pos : 1 ≤ G.leafFinset.card)
    (hp_le : G.leafFinset.card ≤ Fintype.card V - 3)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → H.leafFinset.card = G.leafFinset.card →
      H.sigmaIrregularity ≤ G.sigmaIrregularity)
    {uStar vΔ w₀ : V} (hvu_eq : vΔ ≠ uStar)
    (huStar_deg3 : 3 ≤ G.degree uStar)
    (hall_leaves_uStar : ∀ ℓ ∈ G.leafFinset, G.Adj uStar ℓ)
    (hvΔ_deg : G.degree vΔ = G.maxDegree)
    (hvΔ_univ : ∀ w : V, 2 ≤ G.degree w → w ≠ vΔ → G.Adj vΔ w)
    (hw₀_ne : w₀ ≠ vΔ) (hw₀_deg : 2 ≤ G.degree w₀) (hw₀_adj : G.Adj uStar w₀) :
    False := by
  classical
  have hcard : 4 ≤ Fintype.card V := by omega
  let L : Finset V := G.leafFinset
  let M : Finset V := Finset.univ \ L
  have hmem_L : ∀ v : V, v ∈ L ↔ G.degree v = 1 := fun v ↦ by
    rw [SimpleGraph.mem_leafFinset, G.isLeaf_iff_degree_eq_one]
  have hmem_M : ∀ v : V, v ∈ M ↔ 2 ≤ G.degree v := fun v ↦ by
    simp only [M, Finset.mem_sdiff, Finset.mem_univ, true_and, hmem_L]
    have := one_le_degree_of_connected hconn (by omega) v; omega
  have hLM_disj : Disjoint L M := Finset.disjoint_sdiff
  have hLM_union : L ∪ M = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ L)
  have hM_card : M.card = Fintype.card V - L.card := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    rw [Finset.card_univ] at hc; dsimp [M]; omega
  have hL_le : L.card ≤ Fintype.card V := Finset.card_le_univ L
  have hp_le_L : L.card ≤ Fintype.card V - 3 := hp_le
  have hM_ge3 : 3 ≤ M.card := by omega
  obtain ⟨ℓ₀, hℓ₀_in_L⟩ := Finset.card_pos.mp hp_pos
  have huStar_in_M : uStar ∈ M := (hmem_M uStar).mpr (by omega)
  have hmax_ge3 : 3 ≤ G.maxDegree := huStar_deg3.trans (G.degree_le_maxDegree uStar)
  have hvΔ_in_M : vΔ ∈ M := (hmem_M vΔ).mpr (by omega)
  have hvΔ_univ_M : ∀ w ∈ M, w ≠ vΔ → G.Adj vΔ w := fun w hwM hwv ↦
    hvΔ_univ w ((hmem_M w).mp hwM) hwv
  have hno_leaf_other : ∀ v : V, v ≠ uStar → ∀ w ∈ G.neighborFinset v, w ∈ M :=
    fun v hvu w hw ↦ by
      by_contra hwM
      have hwL : w ∈ L := by
        have := Finset.mem_univ w; rw [← hLM_union, Finset.mem_union] at this
        exact this.resolve_right hwM
      have hw_leaf : G.IsLeaf w := SimpleGraph.mem_leafFinset.mp hwL
      exact hvu (hw_leaf.eq_of_adj ((G.mem_neighborFinset v w).mp hw).symm
        (hall_leaves_uStar w hwL).symm)
  let NM : Finset V := G.neighborFinset uStar ∩ M
  have hnb_uStar : G.neighborFinset uStar = L ∪ NM := by
    ext w
    simp only [NM, Finset.mem_union, Finset.mem_inter, G.mem_neighborFinset]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hwu : w ∈ L ∪ M := hLM_union.symm ▸ Finset.mem_univ w
      rcases Finset.mem_union.mp hwu with hwL | hwM
      · exact Or.inl hwL
      · exact Or.inr ⟨h, hwM⟩
    · rcases h with hwL | ⟨h1, _⟩
      · exact hall_leaves_uStar w hwL
      · exact h1
  have hL_NM_disj : Disjoint L NM := hLM_disj.mono_right Finset.inter_subset_right
  have hduStar_eq : G.degree uStar = L.card + NM.card := by
    rw [← G.card_neighborFinset_eq_degree, hnb_uStar, Finset.card_union_of_disjoint hL_NM_disj]
  have hvΔ_adj_uStar : G.Adj vΔ uStar := hvΔ_univ_M uStar huStar_in_M (Ne.symm hvu_eq)
  have hvΔ_in_NM : vΔ ∈ NM :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset uStar vΔ).mpr hvΔ_adj_uStar.symm, hvΔ_in_M⟩
  have hw₀_in_NM : w₀ ∈ NM :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset uStar w₀).mpr hw₀_adj, (hmem_M w₀).mpr hw₀_deg⟩
  have hNM2 : 1 < NM.card :=
    Finset.one_lt_card.mpr ⟨vΔ, hvΔ_in_NM, w₀, hw₀_in_NM, hw₀_ne.symm⟩
  let Δ : ℤ := G.maxDegree
  have hvΔ_not_L : vΔ ∉ L := fun h ↦ Finset.disjoint_left.mp hLM_disj h hvΔ_in_M
  have huStar_not_L : uStar ∉ L := fun h ↦ Finset.disjoint_left.mp hLM_disj h huStar_in_M
  have h_univ : ∀ w : V, w ∉ L → w ≠ vΔ → G.Adj vΔ w := fun w hw_not_L hwv ↦ by
    have hwM : w ∈ M := by
      have hwu : w ∈ L ∪ M := hLM_union.symm ▸ Finset.mem_univ w
      exact (Finset.mem_union.mp hwu).resolve_left hw_not_L
    exact hvΔ_univ_M w hwM hwv
  let G' := bulkShiftGraph G L vΔ hvΔ_not_L
  have hnb_vΔ_G : G.neighborFinset vΔ = M.erase vΔ := by
    ext w; rw [G.mem_neighborFinset, Finset.mem_erase]
    exact ⟨fun h ↦ ⟨(G.ne_of_adj h).symm, hno_leaf_other vΔ hvu_eq w
        ((G.mem_neighborFinset vΔ w).mpr h)⟩,
      fun ⟨hwv, hwM⟩ ↦ hvΔ_univ_M w hwM hwv⟩
  have hmax_eq_M : G.maxDegree = M.card - 1 := by
    rw [← hvΔ_deg, ← G.card_neighborFinset_eq_degree, hnb_vΔ_G,
      Finset.card_erase_of_mem hvΔ_in_M]
  have hnb'_vΔ : G'.neighborFinset vΔ = Finset.univ.erase vΔ :=
    neighborFinset_bulkShiftGraph_center G L vΔ hvΔ_not_L h_univ
  have hdeg'_vΔ : G'.degree vΔ = G.maxDegree + L.card := by
    have hc := degree_bulkShiftGraph_center G L vΔ hvΔ_not_L h_univ
    rw [hc, hmax_eq_M, hM_card]
    omega
  have hnb'_uStar : G'.neighborFinset uStar = NM := by
    rw [neighborFinset_bulkShiftGraph_sdiff G L vΔ hvΔ_not_L huStar_not_L (Ne.symm hvu_eq),
      hnb_uStar]
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2,
      fun h ↦ ⟨Or.inr h, fun hL ↦ Finset.disjoint_left.mp hL_NM_disj hL h⟩⟩
  have hdeg'_uStar : G'.degree uStar = NM.card := by
    rw [← G'.card_neighborFinset_eq_degree, hnb'_uStar]
  have hnb'_leaf : ∀ ℓ ∈ L, G'.neighborFinset ℓ = {vΔ} := fun ℓ hℓL ↦
    neighborFinset_bulkShiftGraph_leaf G L vΔ hvΔ_not_L hℓL
  have hdeg'_leaf : ∀ ℓ ∈ L, G'.degree ℓ = 1 := fun ℓ hℓL ↦
    degree_bulkShiftGraph_leaf G L vΔ hvΔ_not_L hℓL
  let W : Finset V := (M.erase vΔ).erase uStar
  have hnb'_W : ∀ w ∈ W, G'.neighborFinset w = G.neighborFinset w := fun w hwW ↦ by
    have hwu : w ≠ uStar := (Finset.mem_erase.mp hwW).1
    have hwv : w ≠ vΔ := (Finset.mem_erase.mp (Finset.mem_erase.mp hwW).2).1
    have hwM : w ∈ M := (Finset.mem_erase.mp (Finset.mem_erase.mp hwW).2).2
    have hw_not_L : w ∉ L := fun h ↦ Finset.disjoint_left.mp hLM_disj h hwM
    exact neighborFinset_bulkShiftGraph_other G L vΔ hvΔ_not_L hw_not_L hwv
      fun z hz hzL ↦ Finset.disjoint_left.mp hLM_disj hzL (hno_leaf_other w hwu z hz)
  have hdeg'_W : ∀ w ∈ W, G'.degree w = G.degree w := fun w hwW ↦ by
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hnb'_W w hwW]
  have hconn' : G'.Connected := connected_bulkShiftGraph G L vΔ hvΔ_not_L h_univ
  have hpart : ∀ x : V, x = vΔ ∨ x = uStar ∨ x ∈ L ∨ x ∈ W := fun x ↦ by
    by_cases hxv : x = vΔ
    · exact Or.inl hxv
    · by_cases hxu : x = uStar
      · exact Or.inr (Or.inl hxu)
      · have hxu' : x ∈ L ∪ M := hLM_union.symm ▸ Finset.mem_univ x
        rcases Finset.mem_union.mp hxu' with hxL | hxM
        · exact Or.inr (Or.inr (Or.inl hxL))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_erase.mpr
            ⟨hxu, Finset.mem_erase.mpr ⟨hxv, hxM⟩⟩)))
  have hleaf' : G'.leafFinset = G.leafFinset := by
    ext x
    rw [SimpleGraph.mem_leafFinset, SimpleGraph.mem_leafFinset,
      G'.isLeaf_iff_degree_eq_one, G.isLeaf_iff_degree_eq_one]
    rcases hpart x with rfl | rfl | hxL | hxW
    · rw [hdeg'_vΔ, hvΔ_deg]; omega
    · rw [hdeg'_uStar]; omega
    · rw [hdeg'_leaf x hxL, (hmem_L x).mp hxL]
    · rw [hdeg'_W x hxW]
  have hle_sig : dartSigma G' ≤ dartSigma G := by
    have h := (sigmaIrregularity_le_iff_sigmaZ_le G' G).mp
      (hmax G' hconn' (congrArg Finset.card hleaf'))
    linarith [dartSigma_eq_two_mul_sigmaZ G', dartSigma_eq_two_mul_sigmaZ G]
  let pZ : ℤ := L.card
  let duZ : ℤ := G.degree uStar
  have hpZ_pos : 1 ≤ pZ := Nat.cast_le.mpr hp_pos
  have hdu_le_Δ : duZ ≤ Δ := Nat.cast_le.mpr (G.degree_le_maxDegree uStar)
  have hdu_ge3 : 3 ≤ duZ := Nat.cast_le.mpr huStar_deg3
  have hd'_vΔ_Z : (G'.degree vΔ : ℤ) = Δ + pZ := by
    rw [hdeg'_vΔ]; push_cast; rfl
  have hd'_uStar_Z : (G'.degree uStar : ℤ) = duZ - pZ := by
    rw [hdeg'_uStar]; dsimp [duZ, pZ]; omega
  let rowDiff : V → ℤ := fun x ↦
    (∑ y ∈ G'.neighborFinset x, ((G'.degree x : ℤ) - (G'.degree y : ℤ)) ^ 2) -
      (∑ y ∈ G.neighborFinset x, ((G.degree x : ℤ) - (G.degree y : ℤ)) ^ 2)
  have htot_row : dartSigma G' - dartSigma G = ∑ x : V, rowDiff x := by
    rw [dartSigma_def, dartSigma_def, ← Finset.sum_sub_distrib]
  have hrow_L : ∀ ℓ ∈ L, 1 ≤ rowDiff ℓ := fun ℓ hℓL ↦ by
    have hnbG_ℓ : G.neighborFinset ℓ = {uStar} := by
      ext w; rw [G.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun h ↦ (SimpleGraph.mem_leafFinset.mp hℓL).eq_of_adj h
        (hall_leaves_uStar ℓ hℓL).symm, fun hw ↦ hw ▸ (hall_leaves_uStar ℓ hℓL).symm⟩
    dsimp [rowDiff]
    rw [hnb'_leaf ℓ hℓL, hnbG_ℓ, Finset.sum_singleton, Finset.sum_singleton,
      hdeg'_leaf ℓ hℓL, (hmem_L ℓ).mp hℓL, hd'_vΔ_Z]
    change 1 ≤ ((1 : ℤ) - (Δ + pZ)) ^ 2 - ((1 : ℤ) - duZ) ^ 2
    nlinarith
  have hrow_W : ∀ w ∈ W, 0 ≤ rowDiff w := fun w hwW ↦ by
    have hwu : w ≠ uStar := (Finset.mem_erase.mp hwW).1
    have hwv : w ≠ vΔ := (Finset.mem_erase.mp (Finset.mem_erase.mp hwW).2).1
    have hwM : w ∈ M := (Finset.mem_erase.mp (Finset.mem_erase.mp hwW).2).2
    have hv_in : vΔ ∈ G.neighborFinset w :=
      (G.mem_neighborFinset w vΔ).mpr (hvΔ_univ_M w hwM hwv).symm
    dsimp [rowDiff]
    rw [hnb'_W w hwW, hdeg'_W w hwW, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ hv_in]
    have hdw_le_Δ : (G.degree w : ℤ) ≤ Δ := Nat.cast_le.mpr (G.degree_le_maxDegree w)
    by_cases hu_in : uStar ∈ (G.neighborFinset w).erase vΔ
    · rw [← Finset.add_sum_erase ((G.neighborFinset w).erase vΔ) _ hu_in]
      have h0 : ∑ y ∈ ((G.neighborFinset w).erase vΔ).erase uStar,
          (((G.degree w : ℤ) - (G'.degree y : ℤ)) ^ 2 -
            ((G.degree w : ℤ) - (G.degree y : ℤ)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          have hyu : y ≠ uStar := (Finset.mem_erase.mp hy).1
          have hyv : y ≠ vΔ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hy_nb : y ∈ G.neighborFinset w :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
          have hyW : y ∈ W := Finset.mem_erase.mpr ⟨hyu, Finset.mem_erase.mpr
            ⟨hyv, hno_leaf_other w hwu y hy_nb⟩⟩
          rw [hdeg'_W y hyW, sub_self]
      rw [h0, add_zero, hd'_vΔ_Z, hvΔ_deg, hd'_uStar_Z]
      change 0 ≤ (((G.degree w : ℤ) - (Δ + pZ)) ^ 2 - ((G.degree w : ℤ) - Δ) ^ 2) +
        ((((G.degree w : ℤ) - (duZ - pZ)) ^ 2 - ((G.degree w : ℤ) - duZ) ^ 2))
      nlinarith
    · have h0 : ∑ y ∈ (G.neighborFinset w).erase vΔ,
          (((G.degree w : ℤ) - (G'.degree y : ℤ)) ^ 2 -
            ((G.degree w : ℤ) - (G.degree y : ℤ)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          have hyv : y ≠ vΔ := (Finset.mem_erase.mp hy).1
          have hyu : y ≠ uStar := fun h ↦ hu_in (h ▸ hy)
          have hyW : y ∈ W := Finset.mem_erase.mpr ⟨hyu, Finset.mem_erase.mpr
            ⟨hyv, hno_leaf_other w hwu y (Finset.mem_of_mem_erase hy)⟩⟩
          rw [hdeg'_W y hyW, sub_self]
      rw [h0, add_zero, hd'_vΔ_Z, hvΔ_deg]
      change 0 ≤ ((G.degree w : ℤ) - (Δ + pZ)) ^ 2 - ((G.degree w : ℤ) - Δ) ^ 2
      nlinarith
  have hrow_vu : 0 ≤ rowDiff vΔ + rowDiff uStar := by
    have hdisj_WL : Disjoint W L :=
      (hLM_disj.symm).mono_left ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hnb'_vΔ_decomp : G'.neighborFinset vΔ = insert uStar (W ∪ L) := by
      ext z; rw [hnb'_vΔ, Finset.mem_erase, Finset.mem_insert, Finset.mem_union]
      simp only [Finset.mem_univ, and_true]
      refine ⟨fun hzv ↦ ?_, fun h ↦ ?_⟩
      · rcases hpart z with rfl | rfl | hzL | hzW
        · exact absurd rfl hzv
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hzL)
        · exact Or.inr (Or.inl hzW)
      · rcases h with rfl | hzW | hzL
        · exact Ne.symm hvu_eq
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hzW).2).1
        · exact fun h ↦ hvΔ_not_L (h ▸ hzL)
    have hnb_vΔ_decomp : G.neighborFinset vΔ = insert uStar W := by
      rw [hnb_vΔ_G]
      exact (Finset.insert_erase
        (Finset.mem_erase.mpr ⟨Ne.symm hvu_eq, huStar_in_M⟩)).symm
    have hu_notin_WL : uStar ∉ W ∪ L := by
      rw [Finset.mem_union]; rintro (h | h)
      · exact (Finset.mem_erase.mp h).1 rfl
      · exact huStar_not_L h
    have hu_notin_W : uStar ∉ W := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    let NMW : Finset V := NM.erase vΔ
    have hNMW_sub_W : NMW ⊆ W := fun z hz ↦ by
      have hzv : z ≠ vΔ := (Finset.mem_erase.mp hz).1
      have hzNM : z ∈ NM := (Finset.mem_erase.mp hz).2
      have hzu : z ≠ uStar :=
        G.ne_of_adj ((G.mem_neighborFinset uStar z).mp (Finset.mem_inter.mp hzNM).1) |>.symm
      exact Finset.mem_erase.mpr ⟨hzu, Finset.mem_erase.mpr ⟨hzv, (Finset.mem_inter.mp hzNM).2⟩⟩
    have hv_notin_NMW : vΔ ∉ NMW := Finset.notMem_erase vΔ NM
    have hv_notin_NMW_L : vΔ ∉ L ∪ NMW := by
      rw [Finset.mem_union]; rintro (h | h); exacts [hvΔ_not_L h, hv_notin_NMW h]
    have hnb'_u_decomp : G'.neighborFinset uStar = insert vΔ NMW := by
      rw [hnb'_uStar]; exact (Finset.insert_erase hvΔ_in_NM).symm
    have hnb_u_decomp : G.neighborFinset uStar = insert vΔ (L ∪ NMW) := by
      rw [hnb_uStar]
      ext z; simp only [NMW, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with hzL | hzNM
        · exact Or.inr (Or.inl hzL)
        · by_cases hzv : z = vΔ
          · exact Or.inl hzv
          · exact Or.inr (Or.inr ⟨hzv, hzNM⟩)
      · rcases h with rfl | hzL | ⟨_, hzNM⟩
        · exact Or.inr hvΔ_in_NM
        · exact Or.inl hzL
        · exact Or.inr hzNM
    have hdisj_L_NMW : Disjoint L NMW := hL_NM_disj.mono_right (Finset.erase_subset _ _)
    have hΔ_def : (G.maxDegree : ℤ) = Δ := rfl
    have hdu_def : (G.degree uStar : ℤ) = duZ := rfl
    have hsum_L1 : ∑ y ∈ L, (Δ + pZ - (G'.degree y : ℤ)) ^ 2 = pZ * (Δ + pZ - 1) ^ 2 := by
      have hc : ∑ y ∈ L, (Δ + pZ - (G'.degree y : ℤ)) ^ 2 =
          ∑ _y ∈ L, (Δ + pZ - 1) ^ 2 :=
        Finset.sum_congr rfl fun y hy ↦ by rw [hdeg'_leaf y hy]; push_cast; rfl
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    have hsum_L2 : ∑ y ∈ L, (duZ - (G.degree y : ℤ)) ^ 2 = pZ * (duZ - 1) ^ 2 := by
      have hc : ∑ y ∈ L, (duZ - (G.degree y : ℤ)) ^ 2 =
          ∑ _y ∈ L, (duZ - 1) ^ 2 :=
        Finset.sum_congr rfl fun y hy ↦ by rw [(hmem_L y).mp hy]; push_cast; rfl
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    have hsum_W1 : ∑ y ∈ W, (Δ + pZ - (G'.degree y : ℤ)) ^ 2 =
        ∑ y ∈ W, (Δ + pZ - (G.degree y : ℤ)) ^ 2 :=
      Finset.sum_congr rfl fun y hy ↦ by rw [hdeg'_W y hy]
    have hsum_NMW1 : ∑ y ∈ NMW, (duZ - pZ - (G'.degree y : ℤ)) ^ 2 =
        ∑ y ∈ NMW, (duZ - pZ - (G.degree y : ℤ)) ^ 2 :=
      Finset.sum_congr rfl fun y hy ↦ by rw [hdeg'_W y (hNMW_sub_W hy)]
    have hrow_vΔ : rowDiff vΔ =
        ((Δ + pZ - (duZ - pZ)) ^ 2 - (Δ - duZ) ^ 2) +
        ((∑ y ∈ W \ NMW, (Δ + pZ - (G.degree y : ℤ)) ^ 2) -
          (∑ y ∈ W \ NMW, (Δ - (G.degree y : ℤ)) ^ 2)) +
        ((∑ y ∈ NMW, (Δ + pZ - (G.degree y : ℤ)) ^ 2) -
          (∑ y ∈ NMW, (Δ - (G.degree y : ℤ)) ^ 2)) +
        pZ * (Δ + pZ - 1) ^ 2 := by
      dsimp only [rowDiff]
      rw [hnb'_vΔ_decomp, hnb_vΔ_decomp, Finset.sum_insert hu_notin_WL,
        Finset.sum_union hdisj_WL, Finset.sum_insert hu_notin_W,
        hd'_vΔ_Z, hvΔ_deg, hΔ_def, hd'_uStar_Z, hdu_def, hsum_L1, hsum_W1,
        ← Finset.sum_sdiff hNMW_sub_W (f := fun y ↦ (Δ + pZ - (G.degree y : ℤ)) ^ 2),
        ← Finset.sum_sdiff hNMW_sub_W (f := fun y ↦ (Δ - (G.degree y : ℤ)) ^ 2)]
      ring
    have hrow_u : rowDiff uStar =
        ((duZ - pZ - (Δ + pZ)) ^ 2 - (duZ - Δ) ^ 2) +
        ((∑ y ∈ NMW, (duZ - pZ - (G.degree y : ℤ)) ^ 2) -
          (∑ y ∈ NMW, (duZ - (G.degree y : ℤ)) ^ 2)) -
        pZ * (duZ - 1) ^ 2 := by
      dsimp only [rowDiff]
      rw [hnb'_u_decomp, hnb_u_decomp, Finset.sum_insert hv_notin_NMW,
        Finset.sum_insert hv_notin_NMW_L, Finset.sum_union hdisj_L_NMW,
        hd'_uStar_Z, hd'_vΔ_Z, hvΔ_deg, hΔ_def, hdu_def, hsum_L2, hsum_NMW1]
      ring
    have hW_sdiff_nn : 0 ≤ (∑ y ∈ W \ NMW, (Δ + pZ - (G.degree y : ℤ)) ^ 2) -
        (∑ y ∈ W \ NMW, (Δ - (G.degree y : ℤ)) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun y _ ↦ ?_
      have hdy : (G.degree y : ℤ) ≤ Δ := Nat.cast_le.mpr (G.degree_le_maxDegree y)
      have hid : (Δ + pZ - (G.degree y : ℤ)) ^ 2 - (Δ - (G.degree y : ℤ)) ^ 2 =
          pZ * (2 * (Δ - (G.degree y : ℤ)) + pZ) := by ring
      rw [hid]
      exact mul_nonneg (by linarith only [hpZ_pos]) (by linarith only [hdy, hpZ_pos])
    have hNMW_nn : 0 ≤ (∑ y ∈ NMW, (Δ + pZ - (G.degree y : ℤ)) ^ 2) -
        (∑ y ∈ NMW, (Δ - (G.degree y : ℤ)) ^ 2) +
        ((∑ y ∈ NMW, (duZ - pZ - (G.degree y : ℤ)) ^ 2) -
          (∑ y ∈ NMW, (duZ - (G.degree y : ℤ)) ^ 2)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun y _ ↦ ?_
      have hid : ((Δ + pZ - (G.degree y : ℤ)) ^ 2 - (Δ - (G.degree y : ℤ)) ^ 2) +
          ((duZ - pZ - (G.degree y : ℤ)) ^ 2 - (duZ - (G.degree y : ℤ)) ^ 2) =
          2 * pZ * (Δ - duZ + pZ) := by ring
      rw [hid]
      exact mul_nonneg (by linarith only [hpZ_pos]) (by linarith only [hdu_le_Δ, hpZ_pos])
    have hL_nn : 0 ≤ pZ * (Δ + pZ - 1) ^ 2 - pZ * (duZ - 1) ^ 2 := by
      have hid : pZ * (Δ + pZ - 1) ^ 2 - pZ * (duZ - 1) ^ 2 =
          pZ * (Δ + pZ - duZ) * (Δ + pZ + duZ - 2) := by ring
      rw [hid]
      exact mul_nonneg
        (mul_nonneg (by linarith only [hpZ_pos]) (by linarith only [hdu_le_Δ, hpZ_pos]))
        (by linarith only [hdu_le_Δ, hpZ_pos, hdu_ge3])
    have hedge_nn : 0 ≤ (Δ + pZ - (duZ - pZ)) ^ 2 - (Δ - duZ) ^ 2 +
        ((duZ - pZ - (Δ + pZ)) ^ 2 - (duZ - Δ) ^ 2) := by
      have hid : (Δ + pZ - (duZ - pZ)) ^ 2 - (Δ - duZ) ^ 2 +
          ((duZ - pZ - (Δ + pZ)) ^ 2 - (duZ - Δ) ^ 2) =
          8 * pZ * (Δ - duZ + pZ) := by ring
      rw [hid]
      exact mul_nonneg (by linarith only [hpZ_pos]) (by linarith only [hdu_le_Δ, hpZ_pos])
    rw [hrow_vΔ, hrow_u]
    linarith only [hW_sdiff_nn, hNMW_nn, hL_nn, hedge_nn]
  have huniv_decomp : (Finset.univ : Finset V) = insert vΔ (insert uStar (L ∪ W)) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
    exact hpart x
  have hdisj_LW : Disjoint L W :=
    hLM_disj.mono_right ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hu_not_LW : uStar ∉ L ∪ W := by
    rw [Finset.mem_union]; rintro (h | h)
    · exact huStar_not_L h
    · exact (Finset.mem_erase.mp h).1 rfl
  have hv_not_uLW : vΔ ∉ insert uStar (L ∪ W) := by
    rw [Finset.mem_insert, Finset.mem_union]; rintro (h | h | h)
    · exact hvu_eq h
    · exact hvΔ_not_L h
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hsum_L_pos : 1 ≤ ∑ x ∈ L, rowDiff x := by
    rw [← Finset.add_sum_erase _ _ hℓ₀_in_L]
    have hrest : 0 ≤ ∑ x ∈ L.erase ℓ₀, rowDiff x :=
      Finset.sum_nonneg fun x hx ↦ by linarith only [hrow_L x (Finset.mem_of_mem_erase hx)]
    linarith only [hrest, hrow_L ℓ₀ hℓ₀_in_L]
  have hsum_W_nn : 0 ≤ ∑ x ∈ W, rowDiff x := Finset.sum_nonneg hrow_W
  have htot_pos : 1 ≤ ∑ x : V, rowDiff x :=
    calc (1 : ℤ) = 0 + (1 + 0) := by norm_num
      _ ≤ (rowDiff vΔ + rowDiff uStar) + ((∑ x ∈ L, rowDiff x) + (∑ x ∈ W, rowDiff x)) :=
          add_le_add hrow_vu (add_le_add hsum_L_pos hsum_W_nn)
      _ = rowDiff vΔ + (rowDiff uStar + ((∑ x ∈ L, rowDiff x) + (∑ x ∈ W, rowDiff x))) :=
          add_assoc _ _ _
      _ = ∑ x : V, rowDiff x := by
          rw [huniv_decomp, Finset.sum_insert hv_not_uLW, Finset.sum_insert hu_not_LW,
            Finset.sum_union hdisj_LW]
  have h_contra : 1 ≤ dartSigma G' - dartSigma G := htot_row.symm ▸ htot_pos
  linarith only [hle_sig, h_contra]

/-- Any connected finite simple graph `G` with `p` pendant vertices (`1 ≤ p ≤ |V| - 3`) maximizing
`SimpleGraph.sigmaIrregularity` among all connected graphs on `V` with `p` pendant vertices has
maximum degree `|V| - 1`. -/
theorem maxDegree_eq_card_sub_one_of_maximal_sigmaIrregularity
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hp_pos : 1 ≤ G.leafFinset.card)
    (hp_le : G.leafFinset.card ≤ Fintype.card V - 3)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → H.leafFinset.card = G.leafFinset.card →
      H.sigmaIrregularity ≤ G.sigmaIrregularity) :
    G.maxDegree = Fintype.card V - 1 := by
  classical
  have hcard : 4 ≤ Fintype.card V := by omega
  let L : Finset V := G.leafFinset
  let M : Finset V := Finset.univ \ L
  have hmem_L : ∀ v : V, v ∈ L ↔ G.degree v = 1 := fun v ↦ by
    rw [SimpleGraph.mem_leafFinset, G.isLeaf_iff_degree_eq_one]
  have hmem_M : ∀ v : V, v ∈ M ↔ 2 ≤ G.degree v := fun v ↦ by
    simp only [M, Finset.mem_sdiff, Finset.mem_univ, true_and, hmem_L]
    have := one_le_degree_of_connected hconn (by omega) v; omega
  have hLM_union : L ∪ M = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ L)
  have hM_card : M.card = Fintype.card V - L.card := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    rw [Finset.card_univ] at hc; dsimp [M]; omega
  have hL_le : L.card ≤ Fintype.card V := Finset.card_le_univ L
  have hp_le_L : L.card ≤ Fintype.card V - 3 := hp_le
  have hM_ge3 : 3 ≤ M.card := by omega
  obtain ⟨ℓ₀, hℓ₀_in_L⟩ := Finset.card_pos.mp hp_pos
  have hℓ₀_leaf : G.IsLeaf ℓ₀ := SimpleGraph.mem_leafFinset.mp hℓ₀_in_L
  obtain ⟨uStar, huStar_adj0, _⟩ := hℓ₀_leaf
  have huStar_adj : G.Adj uStar ℓ₀ := huStar_adj0.symm
  have huStar_deg3 : 3 ≤ G.degree uStar :=
    three_le_degree_of_adj_leaf hconn hp_pos hp_le hmax huStar_adj ((hmem_L ℓ₀).mp hℓ₀_in_L)
  have huStar_in_M : uStar ∈ M := (hmem_M uStar).mpr (by omega)
  have hmax_ge3 : 3 ≤ G.maxDegree := huStar_deg3.trans (G.degree_le_maxDegree uStar)
  have hall_leaves_uStar : ∀ ℓ ∈ L, G.Adj uStar ℓ := fun ℓ hℓL ↦ by
    obtain ⟨z, hℓz, _⟩ := SimpleGraph.mem_leafFinset.mp hℓL
    have hzℓ : G.Adj z ℓ := hℓz.symm
    have hz3 : 3 ≤ G.degree z :=
      three_le_degree_of_adj_leaf hconn hp_pos hp_le hmax hzℓ ((hmem_L ℓ).mp hℓL)
    by_cases hzu : z = uStar
    · exact hzu ▸ hzℓ
    · exfalso
      have hm1 := moveB_le_zero hconn hmax hzℓ ((hmem_L ℓ).mp hℓL) hz3 (by omega) (Ne.symm hzu)
      have hm2 := moveB_le_zero hconn hmax huStar_adj ((hmem_L ℓ₀).mp hℓ₀_in_L)
        huStar_deg3 (by omega) hzu
      have hadj_sym : (if G.Adj z uStar then (2 : ℤ) else 0) =
          if G.Adj uStar z then 2 else 0 := by simp [G.adj_comm]
      have hpos_if : (0 : ℤ) ≤ if G.Adj uStar z then 2 else 0 := by split_ifs <;> omega
      linarith
  have hno_leaf_other : ∀ v : V, v ≠ uStar → ∀ w ∈ G.neighborFinset v, w ∈ M :=
    fun v hvu w hw ↦ by
      by_contra hwM
      have hwL : w ∈ L := by
        have := Finset.mem_univ w; rw [← hLM_union, Finset.mem_union] at this
        exact this.resolve_right hwM
      have hw_leaf : G.IsLeaf w := SimpleGraph.mem_leafFinset.mp hwL
      exact hvu (hw_leaf.eq_of_adj ((G.mem_neighborFinset v w).mp hw).symm
        (hall_leaves_uStar w hwL).symm)
  let Smax : Finset V := Finset.univ.filter fun v ↦ G.degree v = G.maxDegree
  have hSmax_ne : Smax.Nonempty := by
    have : Nonempty V := ⟨uStar⟩
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm⟩⟩
  obtain ⟨vΔ, hvΔ_mem, hvΔ_fZ_raw⟩ := Finset.exists_max_image Smax (fZ G) hSmax_ne
  have hvΔ_deg : G.degree vΔ = G.maxDegree := (Finset.mem_filter.mp hvΔ_mem).2
  have hvΔ_fZ : ∀ v : V, G.degree v = G.maxDegree → fZ G v ≤ fZ G vΔ := fun v hv ↦
    hvΔ_fZ_raw v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  have hvΔ_in_M : vΔ ∈ M := (hmem_M vΔ).mpr (by omega)
  have hvΔ_univ : ∀ w : V, 2 ≤ G.degree w → w ≠ vΔ → G.Adj vΔ w := fun w hw2 hwv ↦
    adj_vDelta_of_nonLeaf hconn hcard hmax hvΔ_deg (by omega) hvΔ_fZ hw2 hwv
  have hvΔ_univ_M : ∀ w ∈ M, w ≠ vΔ → G.Adj vΔ w := fun w hwM hwv ↦
    hvΔ_univ w ((hmem_M w).mp hwM) hwv
  by_cases hvu_eq : vΔ = uStar
  · subst hvu_eq
    have huniv_nb : Finset.univ.erase vΔ ⊆ G.neighborFinset vΔ := fun w hw ↦ by
      have hwv : w ≠ vΔ := (Finset.mem_erase.mp hw).1
      have hwu : w ∈ L ∪ M := hLM_union.symm ▸ Finset.mem_univ w
      rw [G.mem_neighborFinset]
      rcases Finset.mem_union.mp hwu with hwL | hwM
      · exact hall_leaves_uStar w hwL
      · exact hvΔ_univ_M w hwM hwv
    have hge : Fintype.card V - 1 ≤ G.maxDegree := by
      have hc := Finset.card_le_card huniv_nb
      rw [Finset.card_erase_of_mem (Finset.mem_univ vΔ), Finset.card_univ,
        G.card_neighborFinset_eq_degree, hvΔ_deg] at hc
      exact hc
    have : Nonempty V := ⟨vΔ⟩
    have hlt := G.maxDegree_lt_card_verts
    omega
  · exfalso
    let NM : Finset V := G.neighborFinset uStar ∩ M
    have hvΔ_adj_uStar : G.Adj vΔ uStar := hvΔ_univ_M uStar huStar_in_M (Ne.symm hvu_eq)
    have hvΔ_in_NM : vΔ ∈ NM :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset uStar vΔ).mpr hvΔ_adj_uStar.symm, hvΔ_in_M⟩
    have hNM_pos : 1 ≤ NM.card := Finset.one_le_card.mpr ⟨vΔ, hvΔ_in_NM⟩
    let Δ : ℤ := G.maxDegree
    rcases eq_or_lt_of_le hNM_pos with hNM1 | hNM2
    · have honly_NM : ∀ w ∈ NM, w = vΔ := fun w hw ↦
        Finset.card_le_one.mp hNM1.symm.le w hw vΔ hvΔ_in_NM
      have hW_ne : ((M.erase vΔ).erase uStar).Nonempty := by
        have hc1 : 2 ≤ (M.erase vΔ).card := by rw [Finset.card_erase_of_mem hvΔ_in_M]; omega
        have hc2 : 1 ≤ ((M.erase vΔ).erase uStar).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hvu_eq, huStar_in_M⟩)]
          omega
        exact Finset.card_pos.mp hc2
      obtain ⟨y, hy_mem, hy_max⟩ :=
        Finset.exists_max_image ((M.erase vΔ).erase uStar) (fun v ↦ G.degree v) hW_ne
      have hy_ne_u : y ≠ uStar := (Finset.mem_erase.mp hy_mem).1
      have hy_ne_v : y ≠ vΔ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).1
      have hy_in_M : y ∈ M := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).2
      have hy_deg2 : 2 ≤ G.degree y := (hmem_M y).mp hy_in_M
      have hnadj_uy : ¬ G.Adj uStar y := fun h ↦
        hy_ne_v (honly_NM y (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset uStar y).mpr h, hy_in_M⟩))
      have hv_in_nby : vΔ ∈ G.neighborFinset y :=
        (G.mem_neighborFinset y vΔ).mpr (hvΔ_univ_M y hy_in_M hy_ne_v).symm
      have hfy_lb : 6 - 2 * Δ ≤ fZ G y := by
        rw [fZ_def, ← Finset.add_sum_erase _ _ hv_in_nby, hvΔ_deg]
        have hc : (((G.neighborFinset y).erase vΔ).card : ℤ) = (G.degree y : ℤ) - 1 := by
          have := Finset.card_erase_of_mem hv_in_nby
          rw [G.card_neighborFinset_eq_degree] at this; omega
        have hrest : (G.degree y : ℤ) - 1 ≤
            ∑ z ∈ (G.neighborFinset y).erase vΔ,
              (2 * ((G.degree y : ℤ) - (G.degree z : ℤ)) + 1) := by
          rw [← hc]
          calc (((G.neighborFinset y).erase vΔ).card : ℤ)
              = ∑ _z ∈ (G.neighborFinset y).erase vΔ, (1 : ℤ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ _ := Finset.sum_le_sum fun z hz ↦ by
                have hzv : z ≠ vΔ := (Finset.mem_erase.mp hz).1
                have hzy_mem : z ∈ G.neighborFinset y := (Finset.mem_erase.mp hz).2
                have hzM : z ∈ M := hno_leaf_other y hy_ne_u z hzy_mem
                have hzu : z ≠ uStar := fun h ↦
                  hnadj_uy (h ▸ ((G.mem_neighborFinset y z).mp hzy_mem).symm)
                have := hy_max z (Finset.mem_erase.mpr ⟨hzu, Finset.mem_erase.mpr ⟨hzv, hzM⟩⟩)
                omega
        have hdy2 : (2 : ℤ) ≤ G.degree y := Nat.cast_le.mpr hy_deg2
        linarith
      have hqz_uy := qz_le_zero_of_nonLeaf hconn hmax (by omega : 2 ≤ G.degree uStar) hy_deg2
        hy_ne_u.symm hnadj_uy
      rw [QZ_def] at hqz_uy
      have hfu_ub : fZ G uStar ≤ 2 * Δ - 6 := by
        nlinarith [sq_nonneg ((G.degree uStar : ℤ) - (G.degree y : ℤ))]
      have hfv_lb : Δ ≤ fZ G vΔ := by
        have h := fZ_ge_degree_of_max G hvΔ_deg; simpa [Δ, hvΔ_deg] using h
      have hmb := moveB_le_zero hconn hmax huStar_adj ((hmem_L ℓ₀).mp hℓ₀_in_L)
        huStar_deg3 (by omega : 2 ≤ G.degree vΔ) hvu_eq
      simp only [hvΔ_adj_uStar, ↓reduceIte, hvΔ_deg] at hmb
      have hdu_le_Δ : (G.degree uStar : ℤ) ≤ Δ := Nat.cast_le.mpr (G.degree_le_maxDegree uStar)
      have hdu3 : (3 : ℤ) ≤ G.degree uStar := Nat.cast_le.mpr huStar_deg3
      have hprod : 0 ≤ (Δ - (G.degree uStar : ℤ)) * (Δ + (G.degree uStar : ℤ) - 1) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · have h_er_pos : 0 < (NM.erase vΔ).card := by
        rw [Finset.card_erase_of_mem hvΔ_in_NM]; omega
      obtain ⟨w₀, hw₀_er⟩ := Finset.card_pos.mp h_er_pos
      have hw₀_ne : w₀ ≠ vΔ := (Finset.mem_erase.mp hw₀_er).1
      have hw₀_NM : w₀ ∈ NM := (Finset.mem_erase.mp hw₀_er).2
      exact false_of_two_nonLeaf_neighbors hconn hp_pos hp_le hmax hvu_eq huStar_deg3
        hall_leaves_uStar hvΔ_deg hvΔ_univ hw₀_ne
        ((hmem_M w₀).mp (Finset.mem_inter.mp hw₀_NM).2)
        ((G.mem_neighborFinset uStar w₀).mp (Finset.mem_inter.mp hw₀_NM).1)

/-- Explicit `(n, p)` and `sigmaMax` formulation: if `G` is a connected graph on `n` vertices with
`p` pendant vertices (`1 ≤ p ≤ n - 3`) attaining
`sigmaMax {H : SimpleGraph V | H.Connected ∧ H.leafFinset.card = p}`, then `G.maxDegree = n - 1`. -/
theorem maxDegree_eq_sub_one_of_sigmaIrregularity_eq_sigmaMax
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n p : ℕ}
    (hn : Fintype.card V = n) (hconn : G.Connected) (hp : G.leafFinset.card = p)
    (hp_pos : 1 ≤ p) (hp_le : p ≤ n - 3)
    (hmax : G.sigmaIrregularity =
      sigmaMax {H : SimpleGraph V | H.Connected ∧ H.leafFinset.card = p}) :
    G.maxDegree = n - 1 := by
  rw [← hn]
  refine maxDegree_eq_card_sub_one_of_maximal_sigmaIrregularity G hconn
    (hp ▸ hp_pos) (by omega) fun H _ hHc hHl ↦ ?_
  rw [hmax]
  exact le_sigmaMax ⟨hHc, hHl.trans hp⟩

/-- **Joint satisfiability / non-vacuity (`1 ≤ p ≤ n - 3`)**: for all integers `n, p` with
`1 ≤ p` and `p ≤ n - 3`, there exists a connected simple graph `G : SimpleGraph (Fin n)` with
exactly `p` pendant vertices attaining `sigmaMax` among all connected graphs on `Fin n` with `p`
pendant vertices, and any such graph satisfies `G.maxDegree = n - 1`. -/
theorem exists_maximal_sigmaIrregularity_with_leaves {n p : ℕ}
    (hp_pos : 1 ≤ p) (hp_le : p ≤ n - 3) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.leafFinset.card = p ∧
      G.sigmaIrregularity =
        sigmaMax {H : SimpleGraph (Fin n) | H.Connected ∧ H.leafFinset.card = p} ∧
      (∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.Connected → H.leafFinset.card = p →
        H.sigmaIrregularity ≤ G.sigmaIrregularity) ∧
      G.maxDegree = n - 1 := by
  let S : Set (SimpleGraph (Fin n)) := {H | H.Connected ∧ H.leafFinset.card = p}
  have hS : S.Nonempty := ⟨pineappleGraph n p,
    connected_pineappleGraph hp_pos hp_le, card_leafFinset_pineappleGraph hp_pos hp_le⟩
  obtain ⟨G, ⟨hG_conn, hG_leaf⟩, hG_smax⟩ := exists_mem_eq_sigmaMax hS
  refine ⟨G, Classical.decRel G.Adj, hG_conn, hG_leaf, hG_smax,
    fun H _ hHc hHl ↦ hG_smax.symm ▸ le_sigmaMax ⟨hHc, hHl⟩, ?_⟩
  exact @maxDegree_eq_sub_one_of_sigmaIrregularity_eq_sigmaMax (Fin n) _ G
    (Classical.decRel G.Adj) n p (Fintype.card_fin n) hG_conn hG_leaf hp_pos hp_le hG_smax

end Papers.arxiv_2503_12909
