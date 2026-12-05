module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.SignatureDP
public import Papers.arxiv_2511_20771.StretchDisplay
public import Papers.arxiv_2511_20771.StretchScanwidth
public import Papers.arxiv_2511_20771.TreeExtOps

import Mathlib.Tactic.Linarith

/-!
# Excess-Leaf Pruning and Reduction to `BinNetSetup` (Assumption 1)

This module completes the reduction in the proof of **Theorem 1 (`thm:stc`,
`main.tex:1082-1101`)**:
* `two_le_card_leaves_of_isTree`: every phylogenetic tree has at least two leaves.
* `exists_pruneExcessLeaves`: given a binary network `N`, tree `T` with `L(T) ⊆ L(N)`, and tree
  extension `Γ`, prunes excess leaves via reachability filtering and Rules B/C to a binary network
  `N'` with `L(N') = L(T)` and tree extension `Γ'` with `sw_{N'}(Γ') ≤ sw_N(Γ)`, preserving
  `SoftlyDisplays · T`.
* `exists_binNetSetup_of_network`: combines stretching (Lemmas 7 and 9), binary in-resolution
  (Lemmas 8 and 10), excess-leaf pruning, `addRoot`, and canonicalization to obtain a
  `BinNetSetup V` with `SoftlyDisplays N T ↔ solveSTC setup = true` and
  `scanwidthOf setup.N setup.Gamma ≤ scanwidthOf N Γ + 2 * N.maxOutDeg`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-! ### Complete Excess-Leaf Pruning on Binary Networks -/

/-- Every phylogenetic tree has at least `2` leaves. -/
theorem two_le_card_leaves_of_isTree {T : FinDigraph V} (hT : T.IsTree) :
    2 ≤ T.leaves.card := by
  set r := T.root hT.isOutTree.isRooted
  have hr2 : 2 ≤ (T.outNeighbors r).card := hT.isNetwork.root_outDeg
  obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < (T.outNeighbors r).card)
  obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hc₁]; omega : 0 < ((T.outNeighbors r).erase c₁).card)
  obtain ⟨hc₂₁, hc₂m⟩ := Finset.mem_erase.mp hc₂
  obtain ⟨ℓ₁, hℓ₁L, hℓ₁r⟩ :=
    hT.isOutTree.isDAG.exists_leaf_reaches (T.snd_mem_verts (mem_outNeighbors.mp hc₁))
  obtain ⟨ℓ₂, hℓ₂L, hℓ₂r⟩ :=
    hT.isOutTree.isDAG.exists_leaf_reaches (T.snd_mem_verts (mem_outNeighbors.mp hc₂m))
  have hℓ₁₂ : ℓ₁ ≠ ℓ₂ := by
    intro hEq; subst hEq
    rcases hT.isOutTree.ancestors_linear hℓ₁r hℓ₂r with h12 | h21
    · have hc₂_nr : c₂ ≠ r := (T.loopless (mem_outNeighbors.mp hc₂m)).symm
      rcases Relation.ReflTransGen.cases_tail h12.path with h | ⟨p, hc₁p, hpc₂⟩
      · exact hc₂₁ h
      · have hpr : p = r := (hT.isOutTree.eq_parent (T.snd_mem_verts (mem_outNeighbors.mp hc₂m))
          hc₂_nr hpc₂).trans
          (hT.isOutTree.eq_parent (T.snd_mem_verts (mem_outNeighbors.mp hc₂m))
            hc₂_nr (mem_outNeighbors.mp hc₂m)).symm
        exact hT.isOutTree.isDAG.acyclic r
          (Relation.TransGen.head' (mem_outNeighbors.mp hc₁) (hpr ▸ hc₁p))
    · have hc₁_nr : c₁ ≠ r := (T.loopless (mem_outNeighbors.mp hc₁)).symm
      rcases Relation.ReflTransGen.cases_tail h21.path with h | ⟨p, hc₂p, hpc₁⟩
      · exact hc₂₁ h.symm
      · have hpr : p = r := (hT.isOutTree.eq_parent (T.snd_mem_verts (mem_outNeighbors.mp hc₁))
          hc₁_nr hpc₁).trans
          (hT.isOutTree.eq_parent (T.snd_mem_verts (mem_outNeighbors.mp hc₁))
            hc₁_nr (mem_outNeighbors.mp hc₁)).symm
        exact hT.isOutTree.isDAG.acyclic r
          (Relation.TransGen.head' (mem_outNeighbors.mp hc₂m) (hpr ▸ hc₂p))
  have hsub : ({ℓ₁, ℓ₂} : Finset V) ⊆ T.leaves :=
    Finset.insert_subset_iff.mpr ⟨hℓ₁L, Finset.singleton_subset_iff.mpr hℓ₂L⟩
  exact (by rw [Finset.card_pair hℓ₁₂] : 2 ≤ ({ℓ₁, ℓ₂} : Finset V).card).trans
    (Finset.card_le_card hsub)

/-- Closed invariant during Rules B and C pruning after reachability filtering. -/
private structure PruneInv (D : FinDigraph V) (L : Finset V) : Prop where
  isDAG : D.IsDAG
  isRooted : D.IsRooted
  leaves_eq : D.leaves = L
  maxInDeg_le : D.maxInDeg ≤ 2
  maxOutDeg_le : D.maxOutDeg ≤ 2
  leaf_inDeg : ∀ ℓ ∈ L, D.inDeg ℓ = 1
  nonroot_deg : ∀ v ∈ D.verts, v ≠ D.root isRooted → v ∉ L →
    (D.inDeg v = 1 ∧ 1 ≤ D.outDeg v) ∨ (D.inDeg v = 2 ∧ D.outDeg v = 1)

/-- Iteratively apply Rules B and C to any digraph satisfying `PruneInv D L` (`2 ≤ L.card`) until
it becomes a binary phylogenetic network with `leaves = L`, preserving `scanwidthOf ≤` and
`FirmlyDisplays · T'` for every tree `T'`. -/
private theorem exists_pruneBC [Infinite V] {L : Finset V} (hL2 : 2 ≤ L.card)
    {N Γ : FinDigraph V} (hInv : PruneInv N L) (hΓ : IsTreeExtension N Γ) :
    ∃ (N' Γ' : FinDigraph V),
      N'.IsNetwork ∧ N'.IsBinary ∧ N'.leaves = L ∧
      IsTreeExtension N' Γ' ∧ scanwidthOf N' Γ' ≤ scanwidthOf N Γ ∧
      (∀ T' : FinDigraph V, T'.IsTree → (FirmlyDisplays N' T' ↔ FirmlyDisplays N T')) := by
  induction hk : N.verts.card using Nat.strong_induction_on generalizing N Γ with
  | ind k ih =>
    by_cases hB : ∃ v ∈ N.verts, N.inDeg v = 1 ∧ N.outDeg v = 1
    · -- Rule B: suppress `(1, 1)` vertex `v`.
      obtain ⟨v, hvN, hvin1, hvout1⟩ := hB
      obtain ⟨p, hp_in⟩ := Finset.card_eq_one.mp hvin1
      obtain ⟨q, hq_out⟩ := Finset.card_eq_one.mp hvout1
      have hpv : (p, v) ∈ N.arcs := mem_inNeighbors.mp (hp_in ▸ Finset.mem_singleton_self _)
      have hvq : (v, q) ∈ N.arcs := mem_outNeighbors.mp (hq_out ▸ Finset.mem_singleton_self _)
      have hpq : p ≠ q := fun h => hInv.isDAG.acyclic p
        (Relation.TransGen.head hpv (Relation.TransGen.single (h ▸ hvq)))
      have hv_ne_r : v ≠ N.root hInv.isRooted := fun hr => by
        rw [hr] at hvin1; have := N.inDeg_root hInv.isRooted; omega
      have hv_ne_rΓ : v ≠ Γ.root hΓ.isOutTree.isRooted :=
        (hΓ.root_eq hInv.isDAG hInv.isRooted).symm ▸ hv_ne_r
      have hvΓ : v ∈ Γ.verts := hΓ.verts_eq ▸ hvN
      let N₁ := suppressVert N v p q hpv hvq hpq
      obtain ⟨hTE₁, hsw₁⟩ := suppressVert_contractVert_treeExt hΓ hvΓ hv_ne_rΓ hpv hvq hpq
      have hN₁_dag : N₁.IsDAG := by
        refine ⟨⟨N.root hInv.isRooted, Finset.mem_erase.mpr
          ⟨hv_ne_r.symm, N.root_mem_verts hInv.isRooted⟩⟩, fun x hx => ?_⟩
        have hlift : ∀ {a b}, Relation.TransGen N₁.toDigraph.Adj a b →
            Relation.TransGen N.toDigraph.Adj a b := by
          intro a b hab
          induction hab with
          | single h =>
            rcases Finset.mem_insert.mp h with h1 | h2
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
              exact Relation.TransGen.head hpv (Relation.TransGen.single hvq)
            · exact Relation.TransGen.single (Finset.mem_filter.mp h2).1
          | tail _ h ih =>
            rcases Finset.mem_insert.mp h with h1 | h2
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
              exact (ih.tail hpv).tail hvq
            · exact ih.tail (Finset.mem_filter.mp h2).1
        exact hInv.isDAG.acyclic x (hlift hx)
      have hN₁_in : ∀ z ∈ N₁.verts, N₁.inNeighbors z =
          if z = q then insert p ((N.inNeighbors q).erase v) else N.inNeighbors z := by
        intro z hz
        obtain ⟨hzv, _⟩ := Finset.mem_erase.mp hz
        ext a
        simp only [N₁, mem_inNeighbors, suppressVert_arcs, Finset.mem_insert, Finset.mem_filter,
          Prod.mk.injEq]
        split_ifs with hzq
        · subst z
          simp only [Finset.mem_insert, Finset.mem_erase, mem_inNeighbors]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨ha, hav, _⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨hav, ha⟩
          · rintro (rfl | ⟨hav, ha⟩)
            · exact Or.inl ⟨rfl, trivial⟩
            · exact Or.inr ⟨ha, hav, hzv⟩
        · simp only [mem_inNeighbors]
          constructor
          · rintro (⟨_, h2⟩ | ⟨ha, _, _⟩)
            · exact absurd h2 hzq
            · exact ha
          · intro ha
            have hav : a ≠ v := fun h =>
              hzq (Finset.mem_singleton.mp (hq_out ▸ mem_outNeighbors.mpr (h ▸ ha)))
            exact Or.inr ⟨ha, hav, hzv⟩
      have hN₁_out : ∀ z ∈ N₁.verts, N₁.outNeighbors z =
          if z = p then insert q ((N.outNeighbors p).erase v) else N.outNeighbors z := by
        intro z hz
        obtain ⟨hzv, _⟩ := Finset.mem_erase.mp hz
        ext b
        simp only [N₁, mem_outNeighbors, suppressVert_arcs, Finset.mem_insert, Finset.mem_filter,
          Prod.mk.injEq]
        split_ifs with hzp
        · subst z
          simp only [Finset.mem_insert, Finset.mem_erase, mem_outNeighbors]
          constructor
          · rintro (⟨_, rfl⟩ | ⟨hb, _, hbv⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨hbv, hb⟩
          · rintro (rfl | ⟨hbv, hb⟩)
            · exact Or.inl ⟨trivial, rfl⟩
            · exact Or.inr ⟨hb, hzv, hbv⟩
        · simp only [mem_outNeighbors]
          constructor
          · rintro (⟨h1, _⟩ | ⟨hb, _, _⟩)
            · exact absurd h1 hzp
            · exact hb
          · intro hb
            have hbv : b ≠ v := fun h =>
              hzp (Finset.mem_singleton.mp (hp_in ▸ mem_inNeighbors.mpr (h ▸ hb)))
            exact Or.inr ⟨hb, hzv, hbv⟩
      have hp_mem : p ∈ N₁.verts := Finset.mem_erase.mpr ⟨N.loopless hpv, N.fst_mem_verts hpv⟩
      have hq_mem : q ∈ N₁.verts :=
        Finset.mem_erase.mpr ⟨(N.loopless hvq).symm, N.snd_mem_verts hvq⟩
      have hq_ne_r : q ≠ N.root hInv.isRooted := fun hr =>
        (inDeg_eq_zero_iff.mp (N.inDeg_root hInv.isRooted)) v (hr ▸ hvq)
      have hq_in_le : N₁.inDeg q ≤ N.inDeg q ∧ 1 ≤ N₁.inDeg q := by
        rw [inDeg, hN₁_in q hq_mem]; simp only [↓reduceIte]
        have hvm : v ∈ N.inNeighbors q := mem_inNeighbors.mpr hvq
        refine ⟨?_, Finset.card_pos.mpr ⟨p, Finset.mem_insert_self _ _⟩⟩
        by_cases hpm : p ∈ (N.inNeighbors q).erase v
        · rw [Finset.insert_eq_of_mem hpm, Finset.card_erase_of_mem hvm]; exact Nat.pred_le _
        · rw [Finset.card_insert_of_notMem hpm, Finset.card_erase_of_mem hvm]
          have := Finset.card_pos.mpr ⟨v, hvm⟩; unfold inDeg; omega
      have hp_out_le : N₁.outDeg p ≤ N.outDeg p ∧ 1 ≤ N₁.outDeg p := by
        rw [outDeg, hN₁_out p hp_mem]; simp only [↓reduceIte]
        have hvm : v ∈ N.outNeighbors p := mem_outNeighbors.mpr hpv
        refine ⟨?_, Finset.card_pos.mpr ⟨q, Finset.mem_insert_self _ _⟩⟩
        by_cases hqm : q ∈ (N.outNeighbors p).erase v
        · rw [Finset.insert_eq_of_mem hqm, Finset.card_erase_of_mem hvm]; exact Nat.pred_le _
        · rw [Finset.card_insert_of_notMem hqm, Finset.card_erase_of_mem hvm]
          have := Finset.card_pos.mpr ⟨v, hvm⟩; unfold outDeg; omega
      have hN₁_root : N₁.IsRooted := by
        have hr1 : N.root hInv.isRooted ∈ N₁.verts :=
          Finset.mem_erase.mpr ⟨hv_ne_r.symm, N.root_mem_verts hInv.isRooted⟩
        refine ⟨N.root hInv.isRooted, ⟨hr1, by
            rw [inDeg, hN₁_in _ hr1]; simp only [hq_ne_r.symm, ↓reduceIte]
            exact N.inDeg_root _⟩,
          fun z ⟨hz, hzin⟩ => ?_⟩
        by_cases hzq : z = q
        · subst hzq; omega
        · rw [inDeg, hN₁_in z hz] at hzin; simp only [hzq, ↓reduceIte] at hzin
          exact N.eq_root_of_isRoot hInv.isRooted ⟨Finset.mem_of_mem_erase hz, hzin⟩
      have hN₁_r_eq : N₁.root hN₁_root = N.root hInv.isRooted :=
        (N₁.eq_root_of_isRoot hN₁_root ⟨Finset.mem_erase.mpr
          ⟨hv_ne_r.symm, N.root_mem_verts hInv.isRooted⟩, by
            rw [inDeg, hN₁_in _ (Finset.mem_erase.mpr ⟨hv_ne_r.symm, N.root_mem_verts _⟩)]
            simp only [hq_ne_r.symm, ↓reduceIte]; exact N.inDeg_root _⟩).symm
      have hv_notL : v ∉ N.leaves := fun h => by
        have := (mem_leaves.mp h).2; omega
      have hN₁_LN : N₁.leaves = N.leaves := by
        ext z
        simp only [mem_leaves]
        constructor
        · rintro ⟨hz, hz0⟩
          have hzN := Finset.mem_of_mem_erase hz
          by_cases hzp : z = p
          · subst hzp; omega
          · rw [outDeg, hN₁_out z hz] at hz0; simp only [hzp, ↓reduceIte] at hz0
            exact ⟨hzN, hz0⟩
        · rintro ⟨hzN, hz0⟩
          have hzv : z ≠ v := fun h => hv_notL (h ▸ mem_leaves.mpr ⟨hzN, hz0⟩)
          have hz1 : z ∈ N₁.verts := Finset.mem_erase.mpr ⟨hzv, hzN⟩
          have hzp : z ≠ p := fun h => by
            have := Finset.card_pos.mpr ⟨v, mem_outNeighbors.mpr (h ▸ hpv)⟩
            unfold outDeg at hz0; omega
          refine ⟨hz1, ?_⟩
          rw [outDeg, hN₁_out z hz1]; simp only [hzp, ↓reduceIte]; exact hz0
      have hN₁_L : N₁.leaves = L := hN₁_LN.trans hInv.leaves_eq
      have hInv₁ : PruneInv N₁ L := by
        refine ⟨hN₁_dag, hN₁_root, hN₁_L, ?_, ?_, ?_, ?_⟩
        · refine Finset.sup_le fun z hz => ?_
          by_cases hzq : z = q
          · subst z
            exact hq_in_le.1.trans ((inDeg_le_maxInDeg (Finset.mem_of_mem_erase hz)).trans
              hInv.maxInDeg_le)
          · rw [inDeg, hN₁_in z hz]; simp only [hzq, ↓reduceIte]
            exact (inDeg_le_maxInDeg (Finset.mem_of_mem_erase hz)).trans hInv.maxInDeg_le
        · refine Finset.sup_le fun z hz => ?_
          by_cases hzp : z = p
          · subst z
            exact hp_out_le.1.trans ((outDeg_le_maxOutDeg (Finset.mem_of_mem_erase hz)).trans
              hInv.maxOutDeg_le)
          · rw [outDeg, hN₁_out z hz]; simp only [hzp, ↓reduceIte]
            exact (outDeg_le_maxOutDeg (Finset.mem_of_mem_erase hz)).trans hInv.maxOutDeg_le
        · intro ℓ hℓ
          have hℓ1 : ℓ ∈ N₁.verts := (mem_leaves.mp (hN₁_L.symm ▸ hℓ)).1
          by_cases hℓq : ℓ = q
          · subst ℓ; have := hInv.leaf_inDeg q hℓ; omega
          · rw [inDeg, hN₁_in ℓ hℓ1]; simp only [hℓq, ↓reduceIte]; exact hInv.leaf_inDeg ℓ hℓ
        · intro z hz hzr hznL
          have hzN := Finset.mem_of_mem_erase hz
          have hzr0 : z ≠ N.root hInv.isRooted := hN₁_r_eq ▸ hzr
          have hdeg0 := hInv.nonroot_deg z hzN hzr0 hznL
          have hz_out_pos : 1 ≤ N₁.outDeg z := by
            by_contra h0; exact hznL (hN₁_L ▸ mem_leaves.mpr ⟨hz, by omega⟩)
          by_cases hzq : z = q
          · subst z
            have hqp : q ≠ p := hpq.symm
            have hq_out_eq : N₁.outDeg q = N.outDeg q := by
              rw [outDeg, hN₁_out q hz]; simp only [hqp, ↓reduceIte]; rfl
            rcases hdeg0 with ⟨hi, _⟩ | ⟨hi, ho⟩
            · exact Or.inl ⟨by omega, hz_out_pos⟩
            · by_cases h1 : N₁.inDeg q = 1
              · exact Or.inl ⟨h1, hz_out_pos⟩
              · exact Or.inr ⟨by omega, hq_out_eq.trans ho⟩
          · have hzin_eq : N₁.inDeg z = N.inDeg z := by
              rw [inDeg, hN₁_in z hz]; simp only [hzq, ↓reduceIte]; rfl
            rcases hdeg0 with ⟨hi, _⟩ | ⟨hi, ho⟩
            · exact Or.inl ⟨hzin_eq.trans hi, hz_out_pos⟩
            · by_cases hzp' : z = p
              · subst z
                exact Or.inr ⟨hzin_eq.trans hi, by omega⟩
              · have hout_eq : N₁.outDeg z = N.outDeg z := by
                  rw [outDeg, hN₁_out z hz]; simp only [hzp', ↓reduceIte]; rfl
                exact Or.inr ⟨hzin_eq.trans hi, hout_eq.trans ho⟩
      have hlt : N₁.verts.card < k := by
        change (N.verts.erase v).card < k
        rw [Finset.card_erase_of_mem hvN, ← hk]
        exact Nat.pred_lt (Finset.card_pos.mpr ⟨v, hvN⟩).ne'
      obtain ⟨N', Γ', hNet', hBin', hL', hTE', hsw', hfd'⟩ := ih _ hlt hInv₁ hTE₁ rfl
      refine ⟨N', Γ', hNet', hBin', hL', hTE', hsw'.trans hsw₁, fun T' hT' => ?_⟩
      exact (hfd' T' hT').trans
        (firmlyDisplays_suppressVert_iff hT' hpv hvq hpq hp_in hq_out hN₁_LN)
    · by_cases hC : N.outDeg (N.root hInv.isRooted) = 1
      · -- Rule C: delete out-degree-1 root `r`.
        set r := N.root hInv.isRooted
        obtain ⟨c, hc_out⟩ := Finset.card_eq_one.mp hC
        obtain ⟨hN₁_dag, hN₁_root, hN₁_r_eq, hTE₁, hsw₁, _, hfd₁⟩ :=
          deleteRoot_spec hInv.isDAG hInv.isRooted hΓ hc_out
        set N₁ := N.deleteVert r
        have hr0 : N.inDeg r = 0 := N.inDeg_root hInv.isRooted
        have hN₁_LN : N₁.leaves = N.leaves := by
          ext z
          simp only [mem_leaves, N₁, deleteVert, deleteVerts, Finset.mem_sdiff,
            Finset.mem_singleton]
          have hr_nl : r ∉ N.leaves := fun h => by
            have := (mem_leaves.mp h).2; omega
          constructor
          · rintro ⟨⟨hzN, hzr⟩, hz0⟩
            refine ⟨hzN, outDeg_eq_zero_iff.mpr fun w hzw => ?_⟩
            have hwr : w ≠ r := fun h =>
              (inDeg_eq_zero_iff.mp hr0) z (h ▸ hzw)
            exact (outDeg_eq_zero_iff.mp hz0) w (Finset.mem_filter.mpr ⟨hzw, hzr, hwr⟩)
          · rintro ⟨hzN, hz0⟩
            have hzr : z ≠ r := fun h => hr_nl (h ▸ mem_leaves.mpr ⟨hzN, hz0⟩)
            exact ⟨⟨hzN, hzr⟩, outDeg_eq_zero_iff.mpr fun w hzw =>
              (outDeg_eq_zero_iff.mp hz0) w (Finset.mem_filter.mp hzw).1⟩
        have hN₁_L : N₁.leaves = L := hN₁_LN.trans hInv.leaves_eq
        have hN₁_deg_other : ∀ z ∈ N₁.verts, z ≠ c →
            N₁.inDeg z = N.inDeg z ∧ N₁.outDeg z = N.outDeg z := by
          intro z hz hzc
          obtain ⟨hzN, hzr⟩ := Finset.mem_sdiff.mp hz
          simp only [Finset.mem_singleton] at hzr
          constructor
          · rw [inDeg, inDeg]; congr 1; ext a
            simp only [N₁, deleteVert, deleteVerts, mem_inNeighbors, Finset.mem_filter,
              Finset.mem_singleton]
            exact ⟨fun h => h.1, fun ha => ⟨ha, fun h => hzc (Finset.mem_singleton.mp
              (hc_out ▸ mem_outNeighbors.mpr (h ▸ ha))), hzr⟩⟩
          · rw [outDeg, outDeg]; congr 1; ext b
            simp only [N₁, deleteVert, deleteVerts, mem_outNeighbors, Finset.mem_filter,
              Finset.mem_singleton]
            exact ⟨fun h => h.1, fun hb => ⟨hb, hzr, fun h =>
              (inDeg_eq_zero_iff.mp hr0) z (h ▸ hb)⟩⟩
        have hc_notL : c ∉ L := fun hcL => by
          have hc0 : N₁.outDeg c = 0 := (mem_leaves.mp (hN₁_L.symm ▸ hcL)).2
          have hsub : L ⊆ {c} := by
            intro ℓ hℓ
            have hℓ1 : ℓ ∈ N₁.verts := (mem_leaves.mp (hN₁_L.symm ▸ hℓ)).1
            have hr_c : N₁.Reaches c ℓ :=
              hN₁_r_eq hN₁_root ▸ hN₁_dag.root_reaches hN₁_root hℓ1
            cases hr_c.path using Relation.ReflTransGen.head_induction_on with
            | refl => exact Finset.mem_singleton_self _
            | head hcw _ _ => exact absurd hcw ((outDeg_eq_zero_iff.mp hc0) _)
          have := (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
          omega
        have hInv₁ : PruneInv N₁ L := by
          refine ⟨hN₁_dag, hN₁_root, hN₁_L, ?_, ?_, ?_, ?_⟩
          · refine Finset.sup_le fun z hz => ?_
            exact (Finset.card_le_card fun a ha => mem_inNeighbors.mpr
              (Finset.mem_filter.mp (mem_inNeighbors.mp ha)).1).trans
              ((inDeg_le_maxInDeg (Finset.mem_sdiff.mp hz).1).trans hInv.maxInDeg_le)
          · refine Finset.sup_le fun z hz => ?_
            exact (Finset.card_le_card fun b hb => mem_outNeighbors.mpr
              (Finset.mem_filter.mp (mem_outNeighbors.mp hb)).1).trans
              ((outDeg_le_maxOutDeg (Finset.mem_sdiff.mp hz).1).trans hInv.maxOutDeg_le)
          · intro ℓ hℓ
            have hℓ1 : ℓ ∈ N₁.verts := (mem_leaves.mp (hN₁_L.symm ▸ hℓ)).1
            have hℓc : ℓ ≠ c := fun h => hc_notL (h ▸ hℓ)
            rw [(hN₁_deg_other ℓ hℓ1 hℓc).1]; exact hInv.leaf_inDeg ℓ hℓ
          · intro z hz hzr hznL
            have hzc : z ≠ c := hN₁_r_eq hN₁_root ▸ hzr
            obtain ⟨hi, ho⟩ := hN₁_deg_other z hz hzc
            rw [hi, ho]
            have hzN : z ∈ N.verts := (Finset.mem_sdiff.mp hz).1
            have hzr0 : z ≠ r := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_singleton.mpr h)
            exact hInv.nonroot_deg z hzN hzr0 hznL
        have hlt : N₁.verts.card < k := by
          have hrN : r ∈ N.verts := N.root_mem_verts hInv.isRooted
          have hEq : N₁.verts = N.verts.erase r := by
            simp only [N₁, deleteVert, deleteVerts, Finset.sdiff_singleton_eq_erase]
          rw [hEq, Finset.card_erase_of_mem hrN, ← hk]
          exact Nat.pred_lt (Finset.card_pos.mpr ⟨r, hrN⟩).ne'
        obtain ⟨N', Γ', hNet', hBin', hL', hTE', hsw', hfd'⟩ := ih _ hlt hInv₁ hTE₁ rfl
        exact ⟨N', Γ', hNet', hBin', hL', hTE', hsw'.trans hsw₁,
          fun T' hT' => (hfd' T' hT').trans (hfd₁ T' hT')⟩
      · -- Neither Rule B nor Rule C applies: `N` is already a binary network with `N.leaves = L`!
        push Not at hB
        have hr_notL : N.root hInv.isRooted ∉ L := fun hrL => by
          have hrL' : N.root hInv.isRooted ∈ N.leaves := by rwa [hInv.leaves_eq]
          have hr0 : N.outDeg (N.root hInv.isRooted) = 0 := (mem_leaves.mp hrL').2
          have hsub : L ⊆ {N.root hInv.isRooted} := by
            intro ℓ hℓ
            have hℓ' : ℓ ∈ N.leaves := by rwa [hInv.leaves_eq]
            have hℓN : ℓ ∈ N.verts := (mem_leaves.mp hℓ').1
            have hreach := hInv.isDAG.root_reaches hInv.isRooted hℓN
            cases hreach.path using Relation.ReflTransGen.head_induction_on with
            | refl => exact Finset.mem_singleton_self _
            | head h _ _ => exact absurd h ((outDeg_eq_zero_iff.mp hr0) _)
          have := (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
          omega
        have hr_out2 : 2 ≤ N.outDeg (N.root hInv.isRooted) := by
          have hne0 : N.outDeg (N.root hInv.isRooted) ≠ 0 := fun h0 => by
            have hmem : N.root hInv.isRooted ∈ N.leaves :=
              mem_leaves.mpr ⟨N.root_mem_verts hInv.isRooted, h0⟩
            rw [hInv.leaves_eq] at hmem
            exact hr_notL hmem
          omega
        have hNet : N.IsNetwork := by
          refine ⟨hInv.isDAG, hInv.isRooted, hr_out2, fun v hv hvr => ?_⟩
          by_cases hvL : v ∈ L
          · left
            have hvL' : v ∈ N.leaves := by rwa [hInv.leaves_eq]
            exact ⟨hInv.leaf_inDeg v hvL, by have := (mem_leaves.mp hvL').2; omega⟩
          · rcases hInv.nonroot_deg v hv hvr hvL with ⟨hi, _⟩ | ⟨hi, ho⟩
            · exact Or.inl ⟨hi, hB v hv hi⟩
            · exact Or.inr ⟨ho, by omega⟩
        exact ⟨N, Γ, hNet, ⟨hInv.maxInDeg_le, hInv.maxOutDeg_le⟩, hInv.leaves_eq, hΓ, le_rfl,
          fun _ _ => Iff.rfl⟩

/-- **Excess-leaf pruning on binary networks (`main.tex:1092-1097`)**: Given a binary network `N`,
a tree `T` with `L(T) ⊆ L(N)`, and a tree extension `Γ` of `N`, there exist a binary network `N'`
with `L(N') = L(T)` and a tree extension `Γ'` of `N'` with `sw_{N'}(Γ') ≤ sw_N(Γ)` such that
`N'` softly displays `T` if and only if `N` softly displays `T`. -/
theorem exists_pruneExcessLeaves [Infinite V] {N T Γ : FinDigraph V}
    (hN : N.IsNetwork) (hbin : N.IsBinary) (hT : T.IsTree)
    (hL : T.leaves ⊆ N.leaves) (hΓ : IsTreeExtension N Γ) :
    ∃ (N' Γ' : FinDigraph V),
      N'.IsNetwork ∧ N'.IsBinary ∧ N'.leaves = T.leaves ∧
      IsTreeExtension N' Γ' ∧ scanwidthOf N' Γ' ≤ scanwidthOf N Γ ∧
      (SoftlyDisplays N' T ↔ SoftlyDisplays N T) := by
  classical
  have hL2 : 2 ≤ T.leaves.card := two_le_card_leaves_of_isTree hT
  let R : Finset V := N.verts.filter fun v => ∃ ℓ ∈ T.leaves, N.Reaches v ℓ
  let U : Finset V := N.verts \ R
  have hrR : N.root hN.isRooted ∈ R := by
    obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp (by omega : 0 < T.leaves.card)
    exact Finset.mem_filter.mpr ⟨N.root_mem_verts hN.isRooted, ℓ, hℓ,
      hN.isDAG.root_reaches hN.isRooted (mem_leaves.mp (hL hℓ)).1⟩
  have hdel_U : ∀ (S : Finset V), S ⊆ U →
      ∃ (Γ_S : FinDigraph V) (hTE_S : IsTreeExtension (N.deleteVerts S) Γ_S),
        Γ_S.root hTE_S.isOutTree.isRooted = N.root hN.isRooted ∧
        scanwidthOf (N.deleteVerts S) Γ_S ≤ scanwidthOf N Γ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have hEq : N.deleteVerts ∅ = N := by apply FinDigraph.ext <;> simp [deleteVerts]
      exact ⟨Γ, hEq.symm ▸ hΓ, hΓ.root_eq hN.isDAG hN.isRooted, by rw [hEq]⟩
    | @insert u S hu ih =>
      intro hsub
      have hsubS : S ⊆ U := (Finset.subset_insert u S).trans hsub
      obtain ⟨Γ_S, hTE_S, hr_S, hsw_S⟩ := ih hsubS
      have huU : u ∈ U := hsub (Finset.mem_insert_self u S)
      have huN : u ∈ N.verts := (Finset.mem_sdiff.mp huU).1
      have hu_notR : u ∉ R := (Finset.mem_sdiff.mp huU).2
      have huS : u ∈ (N.deleteVerts S).verts := Finset.mem_sdiff.mpr ⟨huN, hu⟩
      have huΓ : u ∈ Γ_S.verts := hTE_S.verts_eq ▸ huS
      have hu_ne_r : u ≠ Γ_S.root hTE_S.isOutTree.isRooted := fun h =>
        hu_notR ((hr_S.symm.trans h.symm) ▸ hrR)
      obtain ⟨hTE', hsw'⟩ := deleteVert_contractVert_treeExt hTE_S huΓ hu_ne_r
      have hdel_eq : (N.deleteVerts S).deleteVert u = N.deleteVerts (insert u S) := by
        apply FinDigraph.ext
        · simp only [deleteVert, deleteVerts]; ext z
          simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]; tauto
        · simp only [deleteVert, deleteVerts]; ext e
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]; tauto
      have hroot' := (contractVert_spec hTE_S.isOutTree huΓ hu_ne_r).2.1
      refine ⟨contractVert Γ_S hTE_S.isOutTree u huΓ hu_ne_r, hdel_eq ▸ hTE', ?_, ?_⟩
      · exact (hroot' _).trans hr_S
      · rw [← hdel_eq]; exact hsw'.trans hsw_S
  obtain ⟨Γ₁, hTE₁, _, hsw₁⟩ := hdel_U U (Finset.Subset.refl U)
  set N₁ := N.deleteVerts U
  have hN₁_verts : N₁.verts = R := by
    ext z; simp only [N₁, deleteVerts, U, Finset.mem_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => by by_contra h; exact h2 ⟨h1, h⟩,
      fun h => ⟨(Finset.mem_filter.mp h).1, fun h1 => h1.2 h⟩⟩
  have hN₁_arcs : ∀ e, e ∈ N₁.arcs ↔ e ∈ N.arcs ∧ e.1 ∈ R ∧ e.2 ∈ R := fun e => by
    simp only [N₁, deleteVerts, U, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨he, h1, h2⟩ => ⟨he, by by_contra h; exact h1 ⟨N.fst_mem_verts he, h⟩,
        by by_contra h; exact h2 ⟨N.snd_mem_verts he, h⟩⟩,
      fun ⟨he, h1, h2⟩ => ⟨he, fun h => h.2 h1, fun h => h.2 h2⟩⟩
  have hR_closed_up : ∀ {a b : V}, (a, b) ∈ N.arcs → b ∈ R → a ∈ R := by
    intro a b hab hb
    obtain ⟨_, ℓ, hℓ, hbℓ⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨N.fst_mem_verts hab, ℓ, hℓ, reaches_trans (reaches_of_arc hab) hbℓ⟩
  have hN₁_in_eq : ∀ z ∈ R, N₁.inNeighbors z = N.inNeighbors z := fun z hz => by
    ext a
    simp only [mem_inNeighbors, hN₁_arcs]
    exact ⟨fun h => h.1, fun ha => ⟨ha, hR_closed_up ha hz, hz⟩⟩
  have hN₁_dag : N₁.IsDAG := ⟨⟨N.root hN.isRooted, hN₁_verts ▸ hrR⟩, fun x hx =>
    hN.isDAG.acyclic x (by
      have hlift : ∀ {a b}, Relation.TransGen N₁.toDigraph.Adj a b →
          Relation.TransGen N.toDigraph.Adj a b := by
        intro a b hab
        induction hab with
        | single h => exact Relation.TransGen.single ((hN₁_arcs _).mp h).1
        | tail _ h ih => exact ih.tail ((hN₁_arcs _).mp h).1
      exact hlift hx)⟩
  have hN₁_root : N₁.IsRooted := by
    refine ⟨N.root hN.isRooted, ⟨hN₁_verts ▸ hrR, by
        rw [inDeg, hN₁_in_eq _ hrR]; exact N.inDeg_root _⟩, fun z ⟨hz, hzin⟩ => ?_⟩
    have hzR : z ∈ R := hN₁_verts ▸ hz
    rw [inDeg, hN₁_in_eq z hzR] at hzin
    exact N.eq_root_of_isRoot hN.isRooted ⟨(Finset.mem_filter.mp hzR).1, hzin⟩
  have hN₁_r_eq : N₁.root hN₁_root = N.root hN.isRooted :=
    (N₁.eq_root_of_isRoot hN₁_root ⟨hN₁_verts ▸ hrR, by
      rw [inDeg, hN₁_in_eq _ hrR]; exact N.inDeg_root _⟩).symm
  have hN₁_L : N₁.leaves = T.leaves := by
    ext z
    rw [mem_leaves, hN₁_verts]
    constructor
    · rintro ⟨hzR, hz0⟩
      obtain ⟨_, ℓ, hℓ, hzℓ⟩ := Finset.mem_filter.mp hzR
      rcases Relation.ReflTransGen.cases_head hzℓ.path with rfl | ⟨b, hab, hbℓ⟩
      · exact hℓ
      · have hbR : b ∈ R := Finset.mem_filter.mpr
          ⟨N.snd_mem_verts hab, ℓ, hℓ, ⟨N.snd_mem_verts hab, (mem_leaves.mp (hL hℓ)).1, hbℓ⟩⟩
        exact absurd ((hN₁_arcs (z, b)).mpr ⟨hab, hzR, hbR⟩) ((outDeg_eq_zero_iff.mp hz0) b)
    · intro hzL
      have hzN := (mem_leaves.mp (hL hzL)).1
      have hzR : z ∈ R := Finset.mem_filter.mpr ⟨hzN, z, hzL, reaches_refl hzN⟩
      refine ⟨hzR, outDeg_eq_zero_iff.mpr fun w hzw => ?_⟩
      exact (outDeg_eq_zero_iff.mp (mem_leaves.mp (hL hzL)).2) w ((hN₁_arcs (z, w)).mp hzw).1
  have hInv₁ : PruneInv N₁ T.leaves := by
    refine ⟨hN₁_dag, hN₁_root, hN₁_L, ?_, ?_, ?_, ?_⟩
    · refine Finset.sup_le fun z hz => ?_
      rw [inDeg, hN₁_in_eq z (hN₁_verts ▸ hz)]
      exact (inDeg_le_maxInDeg (Finset.mem_filter.mp (hN₁_verts ▸ hz)).1).trans hbin.maxInDeg_le
    · refine Finset.sup_le fun z hz => ?_
      exact (Finset.card_le_card fun b hb => mem_outNeighbors.mpr
        ((hN₁_arcs _).mp (mem_outNeighbors.mp hb)).1).trans
        ((outDeg_le_maxOutDeg (Finset.mem_filter.mp (hN₁_verts ▸ hz)).1).trans hbin.maxOutDeg_le)
    · intro ℓ hℓ
      have hℓN := (mem_leaves.mp (hL hℓ)).1
      have hℓR : ℓ ∈ R := Finset.mem_filter.mpr ⟨hℓN, ℓ, hℓ, reaches_refl hℓN⟩
      rw [inDeg, hN₁_in_eq ℓ hℓR]
      have hℓ_nr : ℓ ≠ N.root hN.isRooted := fun hr => by
        have h0 := (mem_leaves.mp (hL hℓ)).2; rw [hr] at h0; have := hN.root_outDeg; omega
      rcases hN.nonroot_deg ℓ hℓN hℓ_nr with ⟨hi, _⟩ | ⟨ho, _⟩
      · exact hi
      · have h0 := (mem_leaves.mp (hL hℓ)).2; omega
    · intro v hv hvr hvnL
      have hvR : v ∈ R := hN₁_verts ▸ hv
      have hvN : v ∈ N.verts := (Finset.mem_filter.mp hvR).1
      have hvr0 : v ≠ N.root hN.isRooted := hN₁_r_eq ▸ hvr
      have hv_in : N₁.inDeg v = N.inDeg v := by rw [inDeg, hN₁_in_eq v hvR]; rfl
      have hv_out_pos : 1 ≤ N₁.outDeg v := by
        by_contra h0; exact hvnL (hN₁_L ▸ mem_leaves.mpr ⟨hv, by omega⟩)
      have hv_out_le : N₁.outDeg v ≤ N.outDeg v := Finset.card_le_card fun b hb =>
        mem_outNeighbors.mpr ((hN₁_arcs _).mp (mem_outNeighbors.mp hb)).1
      rcases hN.nonroot_deg v hvN hvr0 with ⟨hi, _⟩ | ⟨ho, hne1⟩
      · exact Or.inl ⟨hv_in.trans hi, hv_out_pos⟩
      · have hi_le := (inDeg_le_maxInDeg hvN).trans hbin.maxInDeg_le
        have hi_ne0 : N.inDeg v ≠ 0 :=
          fun h0 => hvr0 (N.eq_root_of_isRoot hN.isRooted ⟨hvN, h0⟩)
        exact Or.inr ⟨by omega, by omega⟩
  have hfd_N₁ : ∀ T' : FinDigraph V, T'.IsTree → T'.leaves = T.leaves →
      (FirmlyDisplays N₁ T' ↔ FirmlyDisplays N T') := by
    intro T' hT' hT'L
    constructor
    · rintro ⟨T₁, D, ι, hsub, hlm, hι⟩
      refine ⟨T₁, D, ι, hsub,
        ⟨⟨fun x hx => (Finset.mem_sdiff.mp (hlm.isSubdigraph.verts_subset hx)).1,
          fun e he => (Finset.mem_filter.mp (hlm.isSubdigraph.arcs_subset he)).1⟩,
        hlm.leaves_subset.trans (hN₁_L.symm ▸ hL)⟩, hι⟩
    · rintro ⟨T₁, D, ι, hsub, hlm, hι⟩
      have hT₁_ot := (hsub.isOutTree hT'.isOutTree).1
      have hD_ot := hι.isOutTree hT₁_ot
      have hDL : D.leaves = T.leaves := by
        rw [← hι.leaves_eq, (hsub.isOutTree hT'.isOutTree).2.1, hT'L]
      have hD_sub_R : D.verts ⊆ R := by
        intro x hx
        obtain ⟨ℓ, hℓD, hxℓ⟩ := hD_ot.isDAG.exists_leaf_reaches hx
        have hℓT : ℓ ∈ T.leaves := hDL ▸ hℓD
        have hxN : x ∈ N.verts := hlm.isSubdigraph.verts_subset hx
        have hℓN : ℓ ∈ N.verts := hlm.isSubdigraph.verts_subset (mem_leaves.mp hℓD).1
        have hpathN : Relation.ReflTransGen N.toDigraph.Adj x ℓ := by
          have hp := hxℓ.path
          clear hℓD hxℓ hℓT hℓN
          induction hp with
          | refl => exact .refl
          | tail _ h2 ih => exact ih.tail (hlm.isSubdigraph.arcs_subset h2)
        exact Finset.mem_filter.mpr ⟨hxN, ℓ, hℓT, ⟨hxN, hℓN, hpathN⟩⟩
      refine ⟨T₁, D, ι, hsub, ⟨⟨fun x hx => hN₁_verts ▸ hD_sub_R hx,
        fun e he => (hN₁_arcs e).mpr ⟨hlm.isSubdigraph.arcs_subset he,
          hD_sub_R (D.fst_mem_verts he), hD_sub_R (D.snd_mem_verts he)⟩⟩,
        by rw [hDL, hN₁_L]⟩, hι⟩
  obtain ⟨N', Γ', hNet', hBin', hL', hTE', hsw', hfd'⟩ := exists_pruneBC hL2 hInv₁ hTE₁
  refine ⟨N', Γ', hNet', hBin', hL', hTE', hsw'.trans hsw₁, ?_⟩
  constructor
  · rintro ⟨M', T', hM'res, hTres, hfd⟩
    have hEq : M' = N' := (isBinaryResolution_iff_eq_of_isBinary hBin').mp hM'res
    subst hEq
    obtain ⟨hT'_tree, _, hT'L⟩ := hTres.isTree hT
    have hfdN : FirmlyDisplays N T' :=
      (hfd_N₁ T' hT'_tree hT'L).mp ((hfd' T' hT'_tree).mp hfd)
    exact ⟨N, T', (isBinaryResolution_iff_eq_of_isBinary hbin).mpr rfl, hTres, hfdN⟩
  · rintro ⟨M, T', hMres, hTres, hfd⟩
    have hEq : M = N := (isBinaryResolution_iff_eq_of_isBinary hbin).mp hMres
    subst hEq
    obtain ⟨hT'_tree, _, hT'L⟩ := hTres.isTree hT
    have hfdN' : FirmlyDisplays N' T' :=
      (hfd' T' hT'_tree).mpr ((hfd_N₁ T' hT'_tree hT'L).mpr hfd)
    exact ⟨N', T', (isBinaryResolution_iff_eq_of_isBinary hBin').mpr rfl, hTres, hfdN'⟩

/-! ### End-to-End Reduction to `BinNetSetup` (Theorem 1 Mathematical Backbone) -/

/-- **Theorem 1 Reduction (`main.tex:1082-1101`)**: For any phylogenetic network `N`, phylogenetic
tree `T` with `L(T) ⊆ L(N)`, and tree extension `Γ` of `N`, there exists a `BinNetSetup V`
(Assumption 1) with `setup.TStar = T` such that:
1. `SoftlyDisplays N T ↔ SoftlyDisplays setup.NStar T ↔ solveSTC setup = true`, and
2. `scanwidthOf setup.N setup.Gamma ≤ scanwidthOf N Γ + 2 * N.maxOutDeg`. -/
theorem exists_binNetSetup_of_network [Infinite V] {N T Γ : FinDigraph V}
    (hN : N.IsNetwork) (hT : T.IsTree) (hL : T.leaves ⊆ N.leaves) (hΓ : IsTreeExtension N Γ) :
    ∃ setup : BinNetSetup V,
      setup.TStar = T ∧
      (SoftlyDisplays N T ↔ SoftlyDisplays setup.NStar T) ∧
      (SoftlyDisplays N T ↔ solveSTC setup.N setup.T setup.Gamma = true) ∧
      scanwidthOf setup.N setup.Gamma ≤ scanwidthOf N Γ + 2 * N.maxOutDeg := by
  let N_str := stretchNetwork N
  have hstr : IsStretched N_str N := isStretched_stretchNetwork N
  obtain ⟨hN_str_net, hN_str_L, hN_str_maxOut⟩ := hstr.isNetwork hN
  obtain ⟨Γ_str, hTE_str, hsw_str⟩ := exists_treeExtension_isStretched_le hΓ hstr
  have hsd_str : SoftlyDisplays N T ↔ SoftlyDisplays N_str T :=
    softlyDisplays_iff_of_isStretched hN hstr hT
  obtain ⟨N_bin, hin_bin⟩ := exists_binaryInResolution N_str
  obtain ⟨hN_bin_net, hN_bin_L, hN_bin_maxOut⟩ := hin_bin.isNetwork hN_str_net
  have hN_bin_bin : N_bin.IsBinary := ⟨hin_bin.maxInDeg_le, hN_bin_maxOut ▸ hN_str_maxOut⟩
  obtain ⟨Γ_bin, hTE_bin, hsw_bin⟩ :=
    exists_treeExtension_inSplits_le hTE_str hin_bin.steps
  have hsd_bin : SoftlyDisplays N_str T ↔ SoftlyDisplays N_bin T :=
    softlyDisplays_iff_of_binaryInResolution hN_str_net hN_str_maxOut hT hin_bin
  have hL_bin : T.leaves ⊆ N_bin.leaves := by rw [hN_bin_L, hN_str_L]; exact hL
  obtain ⟨N_pr, Γ_pr, hN_pr_net, hN_pr_bin, hN_pr_L, hTE_pr, hsw_pr, hsd_pr⟩ :=
    exists_pruneExcessLeaves hN_bin_net hN_bin_bin hT hL_bin hTE_bin
  obtain ⟨ρN, hρN⟩ := Infinite.exists_notMem_finset N_pr.verts
  obtain ⟨ρT, hρT⟩ := Infinite.exists_notMem_finset T.verts
  obtain ⟨hTE_add, hsw_add⟩ := addRoot_treeExt hN_pr_net.isDAG hN_pr_net.isRooted hTE_pr ρN hρN
  have hN_add_dag := N_pr.addRoot_isDAG hN_pr_net.isDAG ρN hρN hN_pr_net.isRooted
  have hN_add_root := N_pr.addRoot_isRooted ρN hρN hN_pr_net.isRooted
  obtain ⟨Γ_can, hΓ_can, _, hsw_can⟩ :=
    exists_canonicalTreeExtension_le hN_add_dag hN_add_root hTE_add
  let setup : BinNetSetup V :=
    { NStar := N_pr
      TStar := T
      NStar_net := hN_pr_net
      NStar_bin := hN_pr_bin
      TStar_tree := hT
      leaves_eq := hN_pr_L.symm
      rhoN := ρN
      rhoN_notMem := hρN
      rhoT := ρT
      rhoT_notMem := hρT
      Gamma := Γ_can
      Gamma_canon := hΓ_can }
  have hsw_pos : 1 ≤ scanwidthOf N_pr Γ_pr := by
    obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp
      (by have := two_le_card_leaves_of_isTree hT; rw [hN_pr_L]; omega : 0 < N_pr.leaves.card)
    have hℓN := (mem_leaves.mp hℓ).1
    have hℓ_nr : ℓ ≠ N_pr.root hN_pr_net.isRooted := fun hr => by
      have h0 := (mem_leaves.mp hℓ).2; rw [hr] at h0; have := hN_pr_net.root_outDeg; omega
    have hℓ_in_pos : 0 < N_pr.inDeg ℓ := by
      by_contra h0; exact hℓ_nr (N_pr.eq_root_of_isRoot hN_pr_net.isRooted ⟨hℓN, by omega⟩)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hℓ_in_pos
    have hpℓ : (p, ℓ) ∈ N_pr.arcs := mem_inNeighbors.mp hp
    have hmem : (p, ℓ) ∈ gwSet N_pr Γ_pr ℓ :=
      mem_gwSet.mpr ⟨hpℓ, hTE_pr.arc_strictReaches (p, ℓ) hpℓ,
        reaches_refl (hTE_pr.verts_eq ▸ hℓN)⟩
    exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨(p, ℓ), hmem⟩)).trans
      (card_gwSet_le_scanwidthOf (hTE_pr.verts_eq ▸ hℓN))
  have hsd_all : SoftlyDisplays N T ↔ SoftlyDisplays setup.NStar T :=
    hsd_str.trans (hsd_bin.trans hsd_pr.symm)
  refine ⟨setup, rfl, hsd_all, hsd_all.trans (solveSTC_eq_true_iff setup).symm, ?_⟩
  have hmax_eq : max 1 (scanwidthOf N_pr Γ_pr) = scanwidthOf N_pr Γ_pr := max_eq_right hsw_pos
  have h1 : scanwidthOf setup.N setup.Gamma ≤ scanwidthOf N_pr Γ_pr :=
    hsw_can.trans (hmax_eq ▸ hsw_add)
  exact h1.trans (hsw_pr.trans (hsw_bin.trans hsw_str))

end Papers.arxiv_2511_20771
