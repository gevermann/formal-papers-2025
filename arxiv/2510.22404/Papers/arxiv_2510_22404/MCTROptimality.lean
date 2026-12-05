module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Z. Q. Chen, S. Kitaev, X. Lang, A.
   Pyatkin, R. Tang, "Efficient k-mer Dataset Compression Using Eulerian Covers of de Bruijn
   Graphs and BWT", arXiv:2510.22404, https://arxiv.org/abs/2510.22404v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22404.EulerianCircuitSplitting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Optimality and Linear Output Size of MCTR

This module formalizes global minimality of the MCTR word multiset `W` over all word multisets
with `puff(W) = M` (Sections 3.1–3.3, , , and Theorem 2,
) and linear output size `N ≤ k * |M|` (Section 3.6, ):

1. **Global optimality (Sections 3.1–3.3 & Theorem 2)**: any word multiset `W` with `puff(W) = M`
   and `|W| = c₀ + |E'|` achieves the global minimum word count `|W| ≤ |W'|` and minimum
   representation weight `weight(W) ≤ weight(W')` over all word multisets `W'` with
   `puff(W') = M`, and satisfies `IsCompressedTextRep M W` whenever `M` admits a compressed text
   representation; `exists_optimal_mctrWords` combines existence with these guarantees.
2. **Linear output size (Section 3.6)**: for `1 ≤ k` and `M ≠ 0`, `|W| ≤ |M|` and total character
   output length satisfies `N = ∑ w ∈ W, |w| ≤ k * |M|`.

## Main declarations

- `Papers.arxiv_2510_22404.card_mctrWords_le_of_puffMultiset_eq`,
  `Papers.arxiv_2510_22404.card_and_weight_mctrWords_le_of_puffMultiset_eq`,
  `Papers.arxiv_2510_22404.isCompressedTextRep_mctrWords`,
  `Papers.arxiv_2510_22404.card_mctrWords_le_card_kmerMultiset`,
  `Papers.arxiv_2510_22404.totalOutputLength_le_mul_card`,
  `Papers.arxiv_2510_22404.exists_optimal_mctrWords`

## Source correspondence

- `compression-final.tex` (`arXiv:2510.22404`):
  - Sections 3.1–3.3 & Theorem 2:
    `card_mctrWords_le_of_puffMultiset_eq`, `card_and_weight_mctrWords_le_of_puffMultiset_eq`,
    `isCompressedTextRep_mctrWords`, `exists_optimal_mctrWords`.
  - Section 3.6 (, `compression-final.tex:664`):
    `card_mctrWords_le_card_kmerMultiset`, `totalOutputLength_le_mul_card`,
    `exists_optimal_mctrWords`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_22404

open Finset TauCeti

section GlobalOptimality

private def wordStartKmer1 {α : Type*} {k : ℕ} (w : List α) (hw : k ≤ w.length) :
    DeBruijnVertex α (k - 1) :=
  DeBruijnVertex.mk (w.take (k - 1)) (List.length_take_of_le (by omega))

private def wordEndKmer1 {α : Type*} {k : ℕ} (w : List α) (hw : k ≤ w.length) :
    DeBruijnVertex α (k - 1) :=
  DeBruijnVertex.mk (w.drop (w.length - (k - 1))) (by simp; omega)

private lemma count_puffWord_prefix_sub_suffix {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (w : List α) (hw : k ≤ w.length) (u : DeBruijnVertex α (k - 1)) :
    (((puffWord k w).filter fun x ↦ kmerPrefix x = u).card : ℤ) -
      (((puffWord k w).filter fun x ↦ kmerSuffix x = u).card : ℤ) =
      (if wordStartKmer1 w hw = u then 1 else 0) -
        (if wordEndKmer1 w hw = u then 1 else 0) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, w.length = k + m := ⟨w.length - k, by omega⟩
  rw [puffWord_def, dite_eq_left hw]
  have hlen : w.length - k + 1 = m + 1 := by omega
  have hw0 : 0 < w.length := by omega
  have hlen_drop : ∀ i ≤ m, k ≤ (w.drop i).length := fun i hi ↦ by
    rw [List.length_drop, hm]; exact Nat.le_sub_of_add_le (by linarith)
  let f : ℕ → DeBruijnVertex α k := fun i ↦
    if hi : i ≤ m then
      DeBruijnVertex.mk ((w.drop i).take k) (List.length_take_of_le (hlen_drop i hi))
    else
      DeBruijnVertex.mk (List.replicate k (w[0]'hw0)) (List.length_replicate)
  have hf_le : ∀ i (hi : i ≤ m), f i =
      DeBruijnVertex.mk ((w.drop i).take k) (List.length_take_of_le (hlen_drop i hi)) :=
    fun i hi ↦ dite_eq_left hi
  have hlist_eq :
      ((List.range (w.length - k + 1)).attach.map fun ⟨i, hi⟩ ↦
        DeBruijnVertex.mk ((w.drop i).take k)
          (List.length_take_of_le (by
            have hi' := List.mem_range.mp hi; rw [List.length_drop]; omega))) =
      (List.range (m + 1)).map f := by
    apply List.ext_getElem (by simp [hlen])
    intro j hj1 hj2
    have hj_le : j ≤ m := by simp only [List.length_map, List.length_range] at hj2; omega
    simp only [List.getElem_map, List.getElem_attach, List.getElem_range]
    exact (hf_le j hj_le).symm
  rw [hlist_eq, Multiset.filter_coe, Multiset.coe_card, Multiset.filter_coe, Multiset.coe_card,
    ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  have hstep : ∀ i < m, kmerSuffix (f i) = kmerPrefix (f (i + 1)) := by
    intro i hi
    rw [hf_le i (by omega), hf_le (i + 1) (by omega)]; ext1
    simp only [kmerSuffix_val, kmerPrefix_val, DeBruijnVertex.val_mk, List.drop_take,
      List.take_take, List.drop_drop]
    rw [Nat.min_eq_left (by omega)]
  have h0 : kmerPrefix (f 0) = wordStartKmer1 w hw := by
    rw [hf_le 0 (Nat.zero_le m)]; ext1
    simp only [kmerPrefix_val, wordStartKmer1, DeBruijnVertex.val_mk, List.drop_zero,
      List.take_take]
    rw [Nat.min_eq_left (by omega)]
  have hm_end : kmerSuffix (f m) = wordEndKmer1 w hw := by
    rw [hf_le m le_rfl]; ext1
    simp only [kmerSuffix_val, wordEndKmer1, DeBruijnVertex.val_mk, List.drop_take,
      List.drop_drop]
    have htake : ((w.drop (m + 1)).take (k - 1)) = w.drop (m + 1) :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [htake, show w.length - (k - 1) = m + 1 by omega]
  have htel : ∀ n : ℕ, n ≤ m →
      (((List.range (n + 1)).countP fun i ↦ decide (kmerPrefix (f i) = u) : ℕ) : ℤ) -
        (((List.range (n + 1)).countP fun i ↦ decide (kmerSuffix (f i) = u) : ℕ) : ℤ) =
        (if kmerPrefix (f 0) = u then 1 else 0) -
          (if kmerSuffix (f n) = u then 1 else 0) := by
    intro n hn
    induction n with
    | zero => simp [List.range_one]
    | succ n ih =>
      have ih' := ih (Nat.le_of_succ_le hn)
      rw [List.range_succ, List.countP_append, List.countP_append]
      simp only [List.countP_singleton, decide_eq_true_eq]
      push_cast
      rw [hstep n (Nat.lt_of_succ_le hn)] at ih'
      by_cases h1 : kmerPrefix (f (n + 1)) = u <;> by_cases h2 : kmerSuffix (f (n + 1)) = u <;>
        simp [h1, h2] at ih' ⊢ <;> omega
  have hfin := htel m le_rfl
  rw [h0, hm_end] at hfin
  simpa [List.countP_map, Function.comp_def] using hfin

private lemma card_filter_puffMultiset {α : Type*} {k : ℕ}
    (P : DeBruijnVertex α k → Prop) [DecidablePred P] (W : Multiset (List α)) :
    ((puffMultiset k W).filter P).card =
      (W.map fun w ↦ ((puffWord k w).filter P).card).sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons w W ih =>
    rw [← Multiset.singleton_add w W]
    simp only [puffMultiset_add, puffMultiset_singleton, Multiset.filter_add, Multiset.card_add,
      Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton, ih]

private lemma mem_multiset_sum {α : Type*} {S : Multiset (Multiset α)} {a : α} :
    a ∈ S.sum ↔ ∃ s ∈ S, a ∈ s := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons s S ih =>
    rw [← Multiset.singleton_add s S]
    simp [ih]

/-- For `1 ≤ k`, any word multiset `W` with `|W| = c₀ + |E'|` achieves the global minimum word
count `|W| ≤ |W'|` among all word multisets `W'` satisfying `puff(W') = M`. -/
theorem card_mctrWords_le_of_puffMultiset_eq {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) {M : Multiset (DeBruijnVertex α k)}
    {W : Multiset (List α)}
    (hcard : W.card = balancedActiveComponentCount (DBGArrow M) +
      (addedEdgeList (DBGArrow M)).length)
    (W' : Multiset (List α)) (hpuff' : puffMultiset k W' = M) :
    W.card ≤ W'.card := by
  classical
  let W₀ := W'.filter (k ≤ ·.length)
  have hpuff₀ : puffMultiset k W₀ = M := by simpa [W₀] using hpuff'
  have hcard₀_le : W₀.card ≤ W'.card := Multiset.card_le_card (Multiset.filter_le _ _)
  let W₀_att : Multiset { w : List α // w ∈ W₀ } := W₀.attach
  have hW₀_att_card : W₀_att.card = W₀.card := Multiset.card_attach
  have hlen_att : ∀ x : { w : List α // w ∈ W₀ }, k ≤ x.1.length :=
    fun x ↦ (Multiset.mem_filter.mp x.2).2
  have hpuffWord_mem : ∀ (x : { w : List α // w ∈ W₀ }) (idx : ℕ)
      (hidx : idx < x.1.length - k + 1),
      DeBruijnVertex.mk ((x.1.drop idx).take k)
        (List.length_take_of_le (by rw [List.length_drop]; have := hlen_att x; omega)) ∈ M := by
    intro x idx hidx
    have hx_len := hlen_att x
    have hmem_puff :
        DeBruijnVertex.mk ((x.1.drop idx).take k)
          (List.length_take_of_le (by rw [List.length_drop]; omega)) ∈ puffWord k x.1 := by
      rw [puffWord_def, dite_eq_left hx_len, Multiset.mem_coe, List.mem_map]
      exact ⟨⟨idx, List.mem_range.mpr hidx⟩, List.mem_attach _ _, rfl⟩
    rw [← hpuff₀, puffMultiset_def, mem_multiset_sum]
    exact ⟨puffWord k x.1, Multiset.mem_map.mpr ⟨x.1, x.2, rfl⟩, hmem_puff⟩
  have hstart_mem : ∀ x : { w : List α // w ∈ W₀ },
      wordStartKmer1 x.1 (hlen_att x) ∈ dbgVertices M := by
    intro x
    have hx := hlen_att x
    refine mem_dbgVertices_iff.mpr ⟨_, hpuffWord_mem x 0 (by omega), Or.inl ?_⟩
    ext1
    simp only [kmerPrefix_val, wordStartKmer1, DeBruijnVertex.val_mk, List.drop_zero,
      List.take_take]
    rw [Nat.min_eq_left (by omega)]
  have hend_mem : ∀ x : { w : List α // w ∈ W₀ },
      wordEndKmer1 x.1 (hlen_att x) ∈ dbgVertices M := by
    intro x
    have hx := hlen_att x
    refine mem_dbgVertices_iff.mpr ⟨_, hpuffWord_mem x (x.1.length - k) (by omega), Or.inr ?_⟩
    ext1
    simp only [kmerSuffix_val, wordEndKmer1, DeBruijnVertex.val_mk, List.drop_take, List.drop_drop]
    have htake : ((x.1.drop (x.1.length - k + 1)).take (k - 1)) =
        x.1.drop (x.1.length - k + 1) :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [htake, show x.1.length - (k - 1) = x.1.length - k + 1 by omega]
  let startV : { w : List α // w ∈ W₀ } → DBGVertex M := fun x ↦
    ⟨wordStartKmer1 x.1 (hlen_att x), hstart_mem x⟩
  let endV : { w : List α // w ∈ W₀ } → DBGVertex M := fun x ↦
    ⟨wordEndKmer1 x.1 (hlen_att x), hend_mem x⟩
  have hbal_eq : ∀ v : DBGVertex M,
      -imbalance (DBGArrow M) v =
        ((W₀_att.filter fun x ↦ startV x = v).card : ℤ) -
          ((W₀_att.filter fun x ↦ endV x = v).card : ℤ) := by
    intro v
    have hpre_card : (M.filter fun w ↦ kmerPrefix w = v.1).card =
        ((puffMultiset k W₀).filter fun w ↦ kmerPrefix w = v.1).card := by
      congr 1; exact congrArg _ hpuff₀.symm
    have hsuf_card : (M.filter fun w ↦ kmerSuffix w = v.1).card =
        ((puffMultiset k W₀).filter fun w ↦ kmerSuffix w = v.1).card := by
      congr 1; exact congrArg _ hpuff₀.symm
    rw [imbalance_def, outDegree_dbgArrow_eq_card, inDegree_dbgArrow_eq_card,
      hpre_card, hsuf_card, card_filter_puffMultiset, card_filter_puffMultiset]
    have hmap_val : W₀ = W₀_att.map Subtype.val := (Multiset.attach_map_val W₀).symm
    conv_lhs => rw [hmap_val]
    simp only [Multiset.map_map, Function.comp_def]
    push_cast
    simp only [Multiset.map_map, Function.comp_def]
    rw [neg_sub, ← Multiset.sum_map_sub]
    have hfn_eq :
        (W₀_att.map fun x : { w : List α // w ∈ W₀ } ↦
          (((puffWord k x.1).filter fun z ↦ kmerPrefix z = v.1).card : ℤ) -
            (((puffWord k x.1).filter fun z ↦ kmerSuffix z = v.1).card : ℤ)) =
        (W₀_att.map fun x ↦
          (if startV x = v then (1 : ℤ) else 0) - (if endV x = v then 1 else 0)) := by
      refine Multiset.map_congr rfl fun x _ ↦ ?_
      rw [count_puffWord_prefix_sub_suffix hk x.1 (hlen_att x) v.1]
      have hs : (wordStartKmer1 x.1 (hlen_att x) = v.1) ↔ (startV x = v) :=
        ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      have he : (wordEndKmer1 x.1 (hlen_att x) = v.1) ↔ (endV x = v) :=
        ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      simp only [hs, he]
    rw [hfn_eq, Multiset.sum_map_sub]
    have hsum_ind : ∀ (g : { w : List α // w ∈ W₀ } → DBGVertex M),
        (W₀_att.map fun x ↦ if g x = v then (1 : ℤ) else 0).sum =
          ((W₀_att.filter fun x ↦ g x = v).card : ℤ) := by
      intro g
      induction W₀_att using Multiset.induction_on with
      | empty => simp
      | cons x S ih =>
        rw [← Multiset.singleton_add x S]
        by_cases hgx : g x = v <;> simp [hgx, ih]; omega
    rw [hsum_ind startV, hsum_ind endV]
  let mkWCC : DBGVertex M →
      @Quiver.WeaklyConnectedComponent (DBGVertex M) ⟨EulerizedArrow (DBGArrow M)⟩ :=
    @Quiver.WeaklyConnectedComponent.mk (DBGVertex M) ⟨EulerizedArrow (DBGArrow M)⟩
  let compV (C : @Quiver.WeaklyConnectedComponent (DBGVertex M) ⟨EulerizedArrow (DBGArrow M)⟩) :
      Finset (DBGVertex M) :=
    Finset.univ.filter fun v ↦ mkWCC v = C
  have hcomp_bound :
      ∀ C : @Quiver.WeaklyConnectedComponent (DBGVertex M) ⟨EulerizedArrow (DBGArrow M)⟩,
        2 * (if IsBalancedActiveComponent (DBGArrow M) C then 1 else 0) +
          ∑ v ∈ compV C, (imbalance (DBGArrow M) v).natAbs ≤
        ∑ v ∈ compV C,
          ((W₀_att.filter fun x ↦ startV x = v).card +
            (W₀_att.filter fun x ↦ endV x = v).card) := by
    intro C
    by_cases hba : IsBalancedActiveComponent (DBGArrow M) C
    · simp only [hba, ↓reduceIte]
      have himb_zero : ∀ v ∈ compV C, imbalance (DBGArrow M) v = 0 := by
        intro v hv
        have hv' : mkWCC v = C := (Finset.mem_filter.mp hv).2
        have hout_art : outDegree (AddedArrow (DBGArrow M)) v = 0 := by
          rw [outDegree_def, Finset.sum_eq_zero]
          exact fun u _ ↦ Fintype.card_eq_zero_iff.mpr ⟨fun e ↦ hba.2 ⟨v, u, e⟩ hv'⟩
        have hin_art : inDegree (AddedArrow (DBGArrow M)) v = 0 := by
          rw [inDegree_def, Finset.sum_eq_zero]
          exact fun u _ ↦ Fintype.card_eq_zero_iff.mpr ⟨fun e ↦ hba.2 ⟨u, v, e⟩
            ((TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom (.inr e)).trans hv')⟩
        rw [outDegree_addedArrow] at hout_art
        rw [inDegree_addedArrow] at hin_art
        omega
      have hsum_zero : ∑ v ∈ compV C, (imbalance (DBGArrow M) v).natAbs = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by simp [himb_zero v hv]
      rw [hsum_zero, add_zero]
      obtain ⟨a₀, ha₀C⟩ := hba.1
      have hkmer_M : dbgArrowKmer a₀.2.2 ∈ puffMultiset k W₀ := by
        rw [hpuff₀]
        exact Multiset.mem_toList.mp (List.getElem_mem a₀.2.2.1.2)
      rw [puffMultiset_def, mem_multiset_sum] at hkmer_M
      obtain ⟨_, hw_map, hkmer_puff⟩ := hkmer_M
      obtain ⟨w, hwW₀, rfl⟩ := Multiset.mem_map.mp hw_map
      let x₀ : { u : List α // u ∈ W₀ } := ⟨w, hwW₀⟩
      have hw_len : k ≤ w.length := hlen_att x₀
      have hx₀_mem : x₀ ∈ W₀_att := Multiset.mem_attach W₀ ⟨w, hwW₀⟩
      rw [puffWord_def, dite_eq_left hw_len, Multiset.mem_coe, List.mem_map] at hkmer_puff
      obtain ⟨⟨idx, hidx_range⟩, _, hkmer_eq⟩ := hkmer_puff
      have hidx_lt : idx < w.length - k + 1 := List.mem_range.mp hidx_range
      let subK1 (i : ℕ) (hi : i ≤ w.length - k + 1) : DeBruijnVertex α (k - 1) :=
        DeBruijnVertex.mk ((w.drop i).take (k - 1))
          (List.length_take_of_le (by rw [List.length_drop]; omega))
      have hchain : ∀ (i : ℕ) (hi : i ≤ w.length - k) (hi_mem : subK1 i (by omega) ∈ dbgVertices M),
          mkWCC ⟨subK1 i (by omega), hi_mem⟩ = mkWCC (startV x₀) := by
        intro i
        induction i with
        | zero => intro _ hi_mem; congr 1
        | succ i ih =>
          intro hi_le hi_mem
          let wi : DeBruijnVertex α k := DeBruijnVertex.mk ((w.drop i).take k)
            (List.length_take_of_le (by rw [List.length_drop]; omega))
          have hwi_M : wi ∈ M := hpuffWord_mem x₀ i (by dsimp only [x₀]; omega)
          obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem (Multiset.mem_toList.mpr hwi_M)
          have hj_lt' : j < (dbgList M).length := hj_lt
          have hj_eq' : (dbgList M)[j]'hj_lt' = wi := hj_eq
          have hpre_eq : kmerPrefix ((dbgList M)[j]'hj_lt') = subK1 i (by omega) := by
            rw [hj_eq']; ext1
            simp only [kmerPrefix_val, wi, subK1, DeBruijnVertex.val_mk, List.take_take]
            rw [Nat.min_eq_left (by omega)]
          have hsuf_eq : kmerSuffix ((dbgList M)[j]'hj_lt') = subK1 (i + 1) (by omega) := by
            rw [hj_eq']; ext1
            simp only [kmerSuffix_val, wi, subK1, DeBruijnVertex.val_mk, List.drop_take,
              List.drop_drop]
          have hpre_mem : subK1 i (by omega) ∈ dbgVertices M :=
            mem_dbgVertices_iff.mpr ⟨(dbgList M)[j]'hj_lt',
              Multiset.mem_toList.mp (List.getElem_mem hj_lt), Or.inl hpre_eq.symm⟩
          let arr : DBGArrow M ⟨subK1 i (by omega), hpre_mem⟩
              ⟨subK1 (i + 1) (by omega), hi_mem⟩ := ⟨⟨j, hj_lt'⟩, hpre_eq, hsuf_eq⟩
          exact (TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom (.inl arr)).symm.trans
            (ih (by omega) hpre_mem)
      dsimp only at hkmer_eq
      have hsub_idx : kmerPrefix (dbgArrowKmer a₀.2.2) = subK1 idx (by omega) := by
        rw [← hkmer_eq]; ext1
        simp only [kmerPrefix_val, subK1, DeBruijnVertex.val_mk, List.take_take]
        rw [Nat.min_eq_left (by omega)]
      have hidx_mem : subK1 idx (by omega) ∈ dbgVertices M :=
        (a₀.2.2.2.1.symm.trans hsub_idx) ▸ a₀.1.2
      have ha1_eq : a₀.1 = ⟨subK1 idx (by omega), hidx_mem⟩ :=
        Subtype.ext (a₀.2.2.2.1.symm.trans hsub_idx)
      have hstart_in_C : mkWCC (startV x₀) = C := by
        have h1 := hchain idx (by omega) hidx_mem
        have h2 : mkWCC a₀.1 = C := ha₀C
        rw [← h2, ha1_eq]
        exact h1.symm
      have hpos_start : 1 ≤ ∑ v ∈ compV C, (W₀_att.filter fun x ↦ startV x = v).card := by
        have hmem_v : startV x₀ ∈ compV C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstart_in_C⟩
        have hcard1 : 1 ≤ (W₀_att.filter fun x ↦ startV x = startV x₀).card :=
          Multiset.card_pos_iff_exists_mem.mpr ⟨x₀, Multiset.mem_filter.mpr ⟨hx₀_mem, rfl⟩⟩
        exact le_trans hcard1
          (Finset.single_le_sum
            (f := fun v : DBGVertex M ↦ (W₀_att.filter fun x ↦ startV x = v).card)
            (fun _ _ ↦ Nat.zero_le _) hmem_v)
      have hsum_eq_two :
          ∑ v ∈ compV C, ((W₀_att.filter fun x ↦ startV x = v).card +
            (W₀_att.filter fun x ↦ endV x = v).card) =
          2 * ∑ v ∈ compV C, (W₀_att.filter fun x ↦ startV x = v).card := by
        rw [Finset.sum_add_distrib, two_mul]
        congr 1
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have h1 := hbal_eq v
        have h2 := himb_zero v hv
        omega
      omega
    · simp only [hba, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hv := hbal_eq v
      omega
  have : Fintype (@Quiver.WeaklyConnectedComponent (DBGVertex M)
      ⟨EulerizedArrow (DBGArrow M)⟩) :=
    @Fintype.ofFinite _ (Quotient.finite _)
  have htot := Finset.sum_le_sum
      (s := (Finset.univ : Finset (@Quiver.WeaklyConnectedComponent (DBGVertex M)
        ⟨EulerizedArrow (DBGArrow M)⟩)))
      fun C _ ↦ hcomp_bound C
  dsimp only [compV] at htot
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_fiberwise Finset.univ mkWCC (fun v ↦ (imbalance (DBGArrow M) v).natAbs),
    Finset.sum_fiberwise Finset.univ mkWCC
      (fun v ↦ (W₀_att.filter fun x ↦ startV x = v).card +
        (W₀_att.filter fun x ↦ endV x = v).card)] at htot
  have hsum_bal : (∑ C : @Quiver.WeaklyConnectedComponent (DBGVertex M)
      ⟨EulerizedArrow (DBGArrow M)⟩,
      if IsBalancedActiveComponent (DBGArrow M) C then 1 else 0) =
      balancedActiveComponentCount (DBGArrow M) := by
    rw [balancedActiveComponentCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]; simp
  have hpart_multiset : ∀ (g : { w : List α // w ∈ W₀ } → DBGVertex M),
      ∑ v : DBGVertex M, (W₀_att.filter fun x ↦ g x = v).card = W₀_att.card := by
    intro g
    induction W₀_att using Multiset.induction_on with
    | empty => simp
    | cons x S ih =>
      rw [← Multiset.singleton_add x S]
      have hsplit_v : ∀ v : DBGVertex M,
          (({x} + S).filter fun y ↦ g y = v).card =
            (if g x = v then 1 else 0) + (S.filter fun y ↦ g y = v).card := fun v ↦ by
        by_cases hgx : g x = v <;> simp [hgx]; omega
      simp_rw [hsplit_v, Finset.sum_add_distrib, ih, Multiset.card_add, Multiset.card_singleton]
      simp [Finset.sum_ite_eq]
  rw [hsum_bal, ← two_mul_length_addedEdgeList (DBGArrow M), Finset.sum_add_distrib,
    hpart_multiset startV, hpart_multiset endV, hW₀_att_card] at htot
  omega

/-- **Sections 3.1–3.3 & Theorem 2 (Global Optimality of MCTR)**: for `1 ≤ k` and `M ≠ 0`, the
word multiset `W` produced by MCTR minimizes both word count `|W|` and representation weight
`weight(W)` among all word multisets `W'` satisfying `puff(W') = M`. -/
theorem card_and_weight_mctrWords_le_of_puffMultiset_eq {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) {M : Multiset (DeBruijnVertex α k)} (hM : M ≠ 0)
    {W : Multiset (List α)} (hpuff : puffMultiset k W = M)
    (hcard : W.card = balancedActiveComponentCount (DBGArrow M) +
      (addedEdgeList (DBGArrow M)).length)
    {W' : Multiset (List α)} (hpuff' : puffMultiset k W' = M) :
    W.card ≤ W'.card ∧ wordSetWeight W ≤ wordSetWeight W' := by
  have hmin : ∀ U : Multiset (List α), puffMultiset k U = M → W.card ≤ U.card :=
    card_mctrWords_le_of_puffMultiset_eq hk hcard
  exact ⟨hmin W' hpuff', ((isMinWeight_iff_isMinCard hk hM hpuff).mpr hmin) W' hpuff'⟩

private lemma puffMultiset_map_val {α : Type*} {k : ℕ} (M : Multiset (DeBruijnVertex α k)) :
    puffMultiset k (M.map DeBruijnVertex.val) = M := by
  rw [puffMultiset_def, Multiset.map_map]
  have hfn : (puffWord k ∘ DeBruijnVertex.val) =
      fun m : DeBruijnVertex α k ↦ ({m} : Multiset (DeBruijnVertex α k)) := by
    funext m
    have hkm : k ≤ m.val.length := by rw [m.length_val]
    have h1 : (puffWord k m.val).card = 1 := by
      rw [card_puffWord_of_le hkm, m.length_val]; omega
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp h1
    have hmem : m ∈ puffWord k m.val := by
      rw [puffWord_def, dite_eq_left hkm, Multiset.mem_coe, List.mem_map]
      have htake : (m.val.drop 0).take k = m.val := by
        simp [List.take_of_length_le (le_of_eq m.length_val)]
      exact ⟨⟨0, List.mem_range.mpr (by rw [m.length_val]; omega)⟩, List.mem_attach _ _,
        Subtype.ext htake⟩
    rw [hx, Multiset.mem_singleton] at hmem
    rw [Function.comp_apply, hx, hmem]
  rw [hfn, Multiset.sum_map_singleton]

/-- For `1 ≤ k` and `M ≠ 0`, any MCTR word multiset `W` with `puff(W) = M` and
`|W| = c₀ + |E'|` has `weight(W) ≤ weight(M)`, and satisfies `IsCompressedTextRep M W`
whenever `M` admits a compressed text representation. -/
theorem isCompressedTextRep_mctrWords {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) {M : Multiset (DeBruijnVertex α k)} (hM : M ≠ 0)
    {W : Multiset (List α)} (hpuff : puffMultiset k W = M)
    (hcard : W.card = balancedActiveComponentCount (DBGArrow M) +
      (addedEdgeList (DBGArrow M)).length) :
    wordSetWeight W ≤ kmerMultisetWeight M ∧
      ((∃ W', IsCompressedTextRep M W') → IsCompressedTextRep M W) := by
  have hle :=
    (card_and_weight_mctrWords_le_of_puffMultiset_eq hk hM hpuff hcard
      (puffMultiset_map_val M)).2
  rw [← kmerMultisetWeight_def] at hle
  exact ⟨hle, fun ⟨W', hpuff', hlt'⟩ ↦ ⟨hpuff, lt_of_le_of_lt
    (card_and_weight_mctrWords_le_of_puffMultiset_eq hk hM hpuff hcard hpuff').2 hlt'⟩⟩

/-- **Section 3.6 (Linear Word Count Bound)**: for `1 ≤ k` and `M ≠ 0`, any MCTR word multiset `W`
satisfies `|W| ≤ |M|`. -/
theorem card_mctrWords_le_card_kmerMultiset {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {M : Multiset (DeBruijnVertex α k)} (hM : M ≠ 0) {W : Multiset (List α)}
    (hpuff : puffMultiset k W = M)
    (hcard : W.card = balancedActiveComponentCount (DBGArrow M) +
      (addedEdgeList (DBGArrow M)).length) :
    W.card ≤ M.card :=
  (card_and_weight_mctrWords_le_of_puffMultiset_eq hk hM hpuff hcard
    (puffMultiset_map_val M)).1.trans_eq (Multiset.card_map _ _)

/-- **Section 3.6 (Linear Total Output Length `N ≤ k * |M|`)**: for `1 ≤ k` and `M ≠ 0`, any
MCTR word multiset `W` whose words all have length `≥ k` has total character length
`N = ∑ w ∈ W, |w| ≤ k * |M|`. -/
theorem totalOutputLength_le_mul_card {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {M : Multiset (DeBruijnVertex α k)} (hM : M ≠ 0) {W : Multiset (List α)}
    (hpuff : puffMultiset k W = M)
    (hcard : W.card = balancedActiveComponentCount (DBGArrow M) +
      (addedEdgeList (DBGArrow M)).length)
    (hge : ∀ w ∈ W, k ≤ w.length) :
    (W.map List.length).sum ≤ k * M.card := by
  have hsum := card_puffMultiset_of_ge hk hge
  rw [hpuff] at hsum
  have hcard_le : W.card ≤ M.card :=
    card_mctrWords_le_card_kmerMultiset hk hM hpuff hcard
  have hmul_le : (k - 1) * W.card ≤ (k - 1) * M.card :=
    Nat.mul_le_mul_left (k - 1) hcard_le
  have hk_mul : M.card + (k - 1) * M.card = k * M.card := by
    rcases k with _ | k'
    · omega
    · simp only [Nat.add_sub_cancel]
      ring
  omega

/-- **End-to-End Existence and Optimality of MCTR (Sections 3.1–3.3, Theorem 2 & Section 3.6)**:
for `1 ≤ k` and any `k`-mer multiset `M`, there exists a word multiset `W` produced by MCTR with
`puff(W) = M`, `|W| = c₀ + |E'|`, every word of length `≥ k`, globally minimal word count and
weight, compressed-text-representation optimality, and linear bounds `|W| ≤ |M|` and
`∑ w ∈ W, |w| ≤ k * |M|` when `M ≠ 0`. -/
theorem exists_optimal_mctrWords {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (M : Multiset (DeBruijnVertex α k)) :
    ∃ W : Multiset (List α),
      puffMultiset k W = M ∧
      W.card = balancedActiveComponentCount (DBGArrow M) +
        (addedEdgeList (DBGArrow M)).length ∧
      (∀ w ∈ W, k ≤ w.length) ∧
      (∀ W' : Multiset (List α), puffMultiset k W' = M →
        W.card ≤ W'.card ∧ wordSetWeight W ≤ wordSetWeight W') ∧
      (M ≠ 0 → (∃ W', IsCompressedTextRep M W') → IsCompressedTextRep M W) ∧
      (M ≠ 0 → W.card ≤ M.card ∧ (W.map List.length).sum ≤ k * M.card) := by
  obtain ⟨W, hpuff, hcard, hge⟩ := exists_mctrWords hk M
  refine ⟨W, hpuff, hcard, hge, ?_, ?_, ?_⟩
  · intro W' hpuff'
    by_cases hM : M = 0
    · subst hM
      have hW0 : W = 0 := Multiset.card_eq_zero.mp
        (Nat.le_zero.mp (card_mctrWords_le_of_puffMultiset_eq hk hcard 0 (puffMultiset_zero k)))
      subst hW0
      simp
    · exact card_and_weight_mctrWords_le_of_puffMultiset_eq hk hM hpuff hcard hpuff'
  · intro hM
    exact (isCompressedTextRep_mctrWords hk hM hpuff hcard).2
  · intro hM
    exact ⟨card_mctrWords_le_card_kmerMultiset hk hM hpuff hcard,
      totalOutputLength_le_mul_card hk hM hpuff hcard hge⟩

end GlobalOptimality

end Papers.arxiv_2510_22404
