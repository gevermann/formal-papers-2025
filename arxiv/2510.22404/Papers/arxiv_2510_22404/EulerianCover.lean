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
public import Papers.arxiv_2510_22404.MCTROptimality
public import Papers.arxiv_2510_22404.BurrowsWheeler

import Mathlib.Tactic.Linarith

/-!
# Figure 1 Global Optimality, End-to-End MCTR Pipeline, and Algorithm 3 Source Discrepancies

This module builds on `EulerianCircuitSplitting`, `MCTROptimality`, and `BurrowsWheeler` to
formalize the Figure 1 optimality witness, the end-to-end MCTR + BWT + RLE lossless compression
pipeline (Algorithm 1 and the Section 3.5 `MCTR (frequency)` variant), and the Algorithm 3
counterexamples:

1. **Figure 1 global optimality (`fig1_mctr_optimal`)**: on `fig1Multiset`,
   `W = ["ATAC", "CATCAT", "ATGA", "ATGCT"]` attains `c₀ = 1`, `|W| = 4 = c₀ + |E'|`,
   `weight(W) = 22 < 34 = weight(M)`, and the global minimum word count and representation weight
   over all representations of `fig1Multiset`.
2. **End-to-end MCTR + BWT + RLE round-trip (Algorithm 1 & Section 3.5 `MCTR (frequency)`)**: full
   lossless reconstruction, global optimality, and linear serialized length
   `|S| ≤ (k + 1) * |M| + 1` for any `k`-mer multiset `M` (`1 ≤ k`), together with concrete witness
   `mctr_bwt_rle_roundtrip_witness` (using canonical `LinearOrder Char`) and frequency-mode
   reconstruction `mctr_frequency_roundtrip`.
3. **Algorithm 3 source discrepancy counterexamples**: concrete demonstrations that unrotated
   linear tour splitting produces suboptimal word count (`3` words instead of `2` on the Figure 1
   component) and that vertex-pair membership testing `(v_i, v_{i+1}) ∈ E'` misclassifies real
   `k`-mer edges parallel to artificial edges, together with `algorithm3_erratum_tours_valid`
   verifying the vertex imbalances, added edges, and genuine `IsEulerianTrail` circuits realizing
   `unrotatedTour`, `rotatedTour`, and `tour₂`.

## Main declarations

- `Papers.arxiv_2510_22404.fig1_mctr_optimal`,
  `Papers.arxiv_2510_22404.mctr_bwt_rle_roundtrip`,
  `Papers.arxiv_2510_22404.mctr_bwt_rle_roundtrip_witness`,
  `Papers.arxiv_2510_22404.mctr_frequency_roundtrip`
- `Papers.arxiv_2510_22404.naiveSplitVerticesByPair`,
  `Papers.arxiv_2510_22404.vATG`, `Papers.arxiv_2510_22404.vTGC`,
  `Papers.arxiv_2510_22404.vGCT`, `Papers.arxiv_2510_22404.vTGA`,
  `Papers.arxiv_2510_22404.vATA`, `Papers.arxiv_2510_22404.vTAT`,
  `Papers.arxiv_2510_22404.algorithm3_unrotated_and_parallel_erratum`,
  `Papers.arxiv_2510_22404.algorithm3_erratum_tours_valid`

## Source correspondence

- `compression-final.tex` (`arXiv:2510.22404`):
  - Section 3, Fig. 1 (, Stage 4 optimality): `fig1_mctr_optimal`.
  - Section 3.1, Algorithm 1: `mctr_bwt_rle_roundtrip`,
    `mctr_bwt_rle_roundtrip_witness`.
  - Section 3.3, Algorithm 3:
    `algorithm3_unrotated_and_parallel_erratum`, `algorithm3_erratum_tours_valid`.
  - Section 3.5 (`MCTR (frequency)`): `mctr_frequency_roundtrip`.

## Source notes

- Algorithm 3 (, lines 19–35) splits the raw unrotated closed tour `P`
  produced by Hierholzer's loop from an arbitrary start vertex `u` and tests `(v_i, v_{i+1}) ∈ E'`
  by vertex pair rather than edge identity. Rotating `P` so it terminates at an artificial edge
  and splitting by edge identity (`Sum.inr`) avoids splitting an intact trail across the tour
  boundary and preserves real edges parallel to artificial edges
  (`algorithm3_unrotated_and_parallel_erratum`, `algorithm3_erratum_tours_valid`).
-/

@[expose] public section

namespace Papers.arxiv_2510_22404

open Finset TauCeti

section EndToEndPipeline

private def mkChar3 (a b c : Char) : DeBruijnVertex Char 3 :=
  DeBruijnVertex.mk [a, b, c] rfl

private def fig1InCycle3 (u : DeBruijnVertex Char 3) : Bool :=
  u == mkChar3 'A' 'T' 'C' || u == mkChar3 'T' 'C' 'A' || u == mkChar3 'C' 'A' 'T'

private lemma imbalance_dbgArrow_eq {α : Type*} [DecidableEq α] {k : ℕ}
    {M : Multiset (DeBruijnVertex α k)} {L : List (DeBruijnVertex α k)}
    (hM : M = Multiset.ofList L) (v : DBGVertex M) :
    imbalance (DBGArrow M) v =
      (((L.filter fun w ↦ decide (kmerSuffix w = v.1)).length : ℕ) : ℤ) -
        (((L.filter fun w ↦ decide (kmerPrefix w = v.1)).length : ℕ) : ℤ) := by
  subst hM
  rw [imbalance_def, inDegree_dbgArrow_eq_card, outDegree_dbgArrow_eq_card,
    Multiset.filter_coe, Multiset.coe_card, Multiset.filter_coe, Multiset.coe_card]

private lemma sum_abs_imbalance_dbgArrow_eq {α : Type*} [DecidableEq α] {k : ℕ}
    {M : Multiset (DeBruijnVertex α k)} {L : List (DeBruijnVertex α k)}
    (hM : M = Multiset.ofList L) :
    ∑ v : DBGVertex M, (imbalance (DBGArrow M) v).natAbs =
      ∑ u ∈ L.toFinset.biUnion fun w ↦ {kmerPrefix w, kmerSuffix w},
        ((((L.filter fun w ↦ decide (kmerSuffix w = u)).length : ℕ) : ℤ) -
          (((L.filter fun w ↦ decide (kmerPrefix w = u)).length : ℕ) : ℤ)).natAbs := by
  subst hM
  simp_rw [imbalance_dbgArrow_eq rfl]
  have hfin : (Multiset.ofList L).toFinset = L.toFinset := by ext x; simp
  rw [Finset.sum_coe_sort (dbgVertices (Multiset.ofList L))
    (fun u ↦ ((((L.filter fun w ↦ decide (kmerSuffix w = u)).length : ℕ) : ℤ) -
      (((L.filter fun w ↦ decide (kmerPrefix w = u)).length : ℕ) : ℤ)).natAbs)]
  rw [dbgVertices_def, hfin]

private lemma pos_imbalance_of_addedArrow {V : Type*} [Fintype V]
    (Q : V → V → Type*) [∀ x y, Fintype (Q x y)] {x y : V} (e : AddedArrow Q x y) :
    0 < imbalance Q x := by
  classical
  have hmem : x ∈ (addedEdgeList Q).map Prod.fst :=
    List.mem_map.mpr ⟨(addedEdgeList Q)[e.1], List.getElem_mem e.1.2, (Prod.mk.inj e.2).1⟩
  rw [map_fst_addedEdgeList, ← List.count_pos_iff] at hmem
  have hc := count_excessInList Q x; omega

private lemma neg_imbalance_of_addedArrow {V : Type*} [Fintype V]
    (Q : V → V → Type*) [∀ x y, Fintype (Q x y)] {x y : V} (e : AddedArrow Q x y) :
    imbalance Q y < 0 := by
  classical
  have hmem : y ∈ (addedEdgeList Q).map Prod.snd :=
    List.mem_map.mpr ⟨(addedEdgeList Q)[e.1], List.getElem_mem e.1.2, (Prod.mk.inj e.2).2⟩
  rw [map_snd_addedEdgeList, ← List.count_pos_iff] at hmem
  have hc := count_excessOutList Q y; omega

private lemma exists_dbgArrow_of_mem {α : Type*} [DecidableEq α] {k : ℕ}
    {M : Multiset (DeBruijnVertex α k)} {w : DeBruijnVertex α k} (hw : w ∈ M)
    {u v : DBGVertex M} (hu : u.1 = kmerPrefix w) (hv : v.1 = kmerSuffix w) :
    Nonempty (DBGArrow M u v) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Multiset.mem_toList.mpr hw)
  exact ⟨⟨⟨i, hi⟩, hu.symm, hv.symm⟩⟩

private lemma exists_addedArrow_of_pos_imbalance {V : Type*} [Fintype V]
    (Q : V → V → Type*) [∀ x y, Fintype (Q x y)] {u : V} (hpos : 0 < imbalance Q u) :
    ∃ v : V, Nonempty (AddedArrow Q u v) := by
  classical
  have hmem : u ∈ (addedEdgeList Q).map Prod.fst := by
    rw [map_fst_addedEdgeList, ← List.count_pos_iff]
    have hc := count_excessInList Q u; omega
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact ⟨(addedEdgeList Q)[i].2, ⟨⟨⟨i, hi⟩, rfl⟩⟩⟩

private lemma balancedActiveComponentCount_fig1 :
    balancedActiveComponentCount (DBGArrow fig1Multiset) = 1 := by
  let Q := DBGArrow fig1Multiset
  let V := DBGVertex fig1Multiset
  let mkWCC : V → @Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩ :=
    @Quiver.WeaklyConnectedComponent.mk V ⟨EulerizedArrow Q⟩
  have hfig_eq : fig1Multiset = Multiset.ofList fig1Kmers := rfl
  have hnot_cyc : ∀ z : V, imbalance Q z ≠ 0 → fig1InCycle3 z.1 = false := by
    intro z hne
    rw [imbalance_dbgArrow_eq hfig_eq] at hne
    have hz : z.1 ∈ fig1Kmers.toFinset.biUnion fun w ↦ {kmerPrefix w, kmerSuffix w} := by
      have h1 := z.2; simp only [dbgVertices_def, fig1Multiset_def] at h1; simpa using h1
    generalize z.1 = w at hz hne ⊢
    revert w hz hne; decide
  have hinv_edge : ∀ x y : V, EulerizedArrow Q x y → fig1InCycle3 x.1 = fig1InCycle3 y.1 := by
    rintro x y (e₀ | e_art)
    · have hkmer : ∀ w ∈ fig1Kmers,
          fig1InCycle3 (kmerPrefix w) = fig1InCycle3 (kmerSuffix w) := by decide
      have hpre : kmerPrefix (dbgArrowKmer e₀) = x.1 := e₀.2.1
      have hsuf : kmerSuffix (dbgArrowKmer e₀) = y.1 := e₀.2.2
      rw [← hpre, ← hsuf]
      exact hkmer _ (Multiset.mem_coe.mp (Multiset.mem_toList.mp (List.getElem_mem e₀.1.2)))
    · rw [hnot_cyc x (by have := pos_imbalance_of_addedArrow Q e_art; omega),
        hnot_cyc y (by have := neg_imbalance_of_addedArrow Q e_art; omega)]
  have hinv_wcc : ∀ x y : V, mkWCC x = mkWCC y → fig1InCycle3 x.1 = fig1InCycle3 y.1 := by
    intro x y h
    obtain ⟨p⟩ := (@Quiver.WeaklyConnectedComponent.eq V ⟨EulerizedArrow Q⟩ x y).mp h
    clear h
    induction p with
    | nil => rfl
    | @cons u v _ e ih =>
      rcases e with euv | evu
      · exact ih.trans (hinv_edge u v euv)
      · exact ih.trans (hinv_edge v u evu).symm
  let uATC : V := ⟨mkChar3 'A' 'T' 'C', by decide⟩
  let uTAC : V := ⟨mkChar3 'T' 'A' 'C', by decide⟩
  let uTGA : V := ⟨mkChar3 'T' 'G' 'A', by decide⟩
  let C₀ := mkWCC uATC
  have hC₀ : IsBalancedActiveComponent Q C₀ := by
    refine ⟨?_, fun b hbC ↦ ?_⟩
    · obtain ⟨e⟩ := exists_dbgArrow_of_mem
        (by decide : mk4mer 'A' 'T' 'C' 'A' ∈ fig1Multiset)
        (u := uATC) (v := ⟨mkChar3 'T' 'C' 'A', by decide⟩) rfl rfl
      exact ⟨⟨uATC, _, e⟩, rfl⟩
    · have h1 := hinv_wcc b.1 uATC hbC
      rw [hnot_cyc b.1 (by have := pos_imbalance_of_addedArrow Q b.2.2; omega)] at h1
      have h2 : fig1InCycle3 uATC.1 = true := by decide
      rw [h2] at h1; contradiction
  have hwcc_kmer : ∀ w ∈ fig1Kmers,
      ∀ (hu : kmerPrefix w ∈ dbgVertices fig1Multiset)
        (hv : kmerSuffix w ∈ dbgVertices fig1Multiset),
      mkWCC ⟨kmerPrefix w, hu⟩ = mkWCC ⟨kmerSuffix w, hv⟩ := fun w hw hu hv ↦ by
    obtain ⟨e⟩ := exists_dbgArrow_of_mem (Multiset.mem_coe.mpr hw)
      (u := ⟨kmerPrefix w, hu⟩) (v := ⟨kmerSuffix w, hv⟩) rfl rfl
    exact TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom (.inl e)
  have hwcc_cases : ∀ v : V, mkWCC v = C₀ ∨ mkWCC v = mkWCC uTAC ∨ mkWCC v = mkWCC uTGA := by
    intro v
    have hsub : ∀ u ∈ fig1Kmers.toFinset.biUnion fun k ↦ {kmerPrefix k, kmerSuffix k},
        u = mkChar3 'A' 'T' 'C' ∨ u = mkChar3 'T' 'C' 'A' ∨ u = mkChar3 'C' 'A' 'T' ∨
        u = mkChar3 'A' 'T' 'A' ∨ u = mkChar3 'T' 'A' 'C' ∨ u = mkChar3 'A' 'T' 'G' ∨
        u = mkChar3 'T' 'G' 'C' ∨ u = mkChar3 'G' 'C' 'T' ∨ u = mkChar3 'T' 'G' 'A' := by
      decide
    have h1 := hwcc_kmer (mk4mer 'A' 'T' 'C' 'A') (by decide) (by decide) (by decide)
    have h2 := hwcc_kmer (mk4mer 'T' 'C' 'A' 'T') (by decide) (by decide) (by decide)
    have h3 := hwcc_kmer (mk4mer 'A' 'T' 'A' 'C') (by decide) (by decide) (by decide)
    have h4 := hwcc_kmer (mk4mer 'A' 'T' 'G' 'A') (by decide) (by decide) (by decide)
    have h5 := hwcc_kmer (mk4mer 'A' 'T' 'G' 'C') (by decide) (by decide) (by decide)
    have h6 := hwcc_kmer (mk4mer 'T' 'G' 'C' 'T') (by decide) (by decide) (by decide)
    have hv1 : v.1 ∈ fig1Kmers.toFinset.biUnion fun k ↦ {kmerPrefix k, kmerSuffix k} := by
      have hmem := v.2; simp only [dbgVertices_def, fig1Multiset_def] at hmem; simpa using hmem
    rcases hsub v.1 hv1 with h | h | h | h | h | h | h | h | h
    · exact Or.inl ((Subtype.ext h : v = uATC) ▸ rfl)
    · exact Or.inl ((Subtype.ext h : v = ⟨mkChar3 'T' 'C' 'A', by decide⟩) ▸ h1.symm)
    · exact Or.inl ((Subtype.ext h : v = ⟨mkChar3 'C' 'A' 'T', by decide⟩) ▸ (h1.trans h2).symm)
    · exact Or.inr (Or.inl ((Subtype.ext h : v = ⟨mkChar3 'A' 'T' 'A', by decide⟩) ▸ h3))
    · exact Or.inr (Or.inl ((Subtype.ext h : v = uTAC) ▸ rfl))
    · exact Or.inr (Or.inr ((Subtype.ext h : v = ⟨mkChar3 'A' 'T' 'G', by decide⟩) ▸ h4))
    · exact Or.inr (Or.inr
        ((Subtype.ext h : v = ⟨mkChar3 'T' 'G' 'C', by decide⟩) ▸ h5.symm.trans h4))
    · exact Or.inr (Or.inr
        ((Subtype.ext h : v = ⟨mkChar3 'G' 'C' 'T', by decide⟩) ▸ h6.symm.trans (h5.symm.trans h4)))
    · exact Or.inr (Or.inr ((Subtype.ext h : v = uTGA) ▸ rfl))
  have hiff : ∀ C, IsBalancedActiveComponent Q C ↔ C = C₀ := by
    intro C
    refine ⟨?_, fun h ↦ h ▸ hC₀⟩
    rintro ⟨⟨a, haC⟩, hno_art⟩
    have hnot_bal : ∀ u : V, 0 < imbalance Q u → mkWCC u ≠ C := fun u hu ↦ by
      obtain ⟨w, ⟨e⟩⟩ := exists_addedArrow_of_pos_imbalance Q hu
      exact hno_art ⟨u, w, e⟩
    have hTAC_ne := hnot_bal uTAC (by rw [imbalance_dbgArrow_eq hfig_eq]; decide)
    have hTGA_ne := hnot_bal uTGA (by rw [imbalance_dbgArrow_eq hfig_eq]; decide)
    rcases hwcc_cases a.1 with h | h | h
    · exact haC.symm.trans h
    · exact False.elim (hTAC_ne (h.symm.trans haC))
    · exact False.elim (hTGA_ne (h.symm.trans haC))
  have heq : { C : @Quiver.WeaklyConnectedComponent V ⟨EulerizedArrow Q⟩ //
      IsBalancedActiveComponent Q C } ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨C₀, hC₀⟩
      left_inv := fun ⟨C, hC⟩ ↦ Subtype.ext ((hiff C).mp hC).symm, right_inv := fun () ↦ rfl }
  rw [balancedActiveComponentCount_def, Nat.card_congr heq, Nat.card_eq_fintype_card]
  simp

/-- **End-to-End Optimality Witness on Figure 1 (`compression-final.tex:280–430`)**:
on `fig1Multiset`, `W = ["ATAC", "CATCAT", "ATGA", "ATGCT"]` has `puff(W) = fig1Multiset`,
cardinality `4 = c₀ + |E'| = 1 + 3`, `weight(W) = 22 < 34 = weight(M)` (`IsCompressedTextRep`),
and achieves the global minimum word count and representation weight over all word multisets
representing `fig1Multiset`. -/
theorem fig1_mctr_optimal :
    let W : Multiset (List Char) :=
      Multiset.ofList ["ATAC".toList, "CATCAT".toList, "ATGA".toList, "ATGCT".toList]
    puffMultiset 4 W = fig1Multiset ∧
      W.card = 4 ∧
      wordSetWeight W = 22 ∧
      IsCompressedTextRep fig1Multiset W ∧
      balancedActiveComponentCount (DBGArrow fig1Multiset) = 1 ∧
      (∀ W' : Multiset (List Char), puffMultiset 4 W' = fig1Multiset →
        W.card ≤ W'.card ∧ wordSetWeight W ≤ wordSetWeight W') := by
  intro W
  have hpuff : puffMultiset 4 W = fig1Multiset := by decide
  have hcard : W.card = 4 := rfl
  have hwt : wordSetWeight W = 22 := rfl
  have hbal : balancedActiveComponentCount (DBGArrow fig1Multiset) = 1 :=
    balancedActiveComponentCount_fig1
  have hmin_card : W.card = balancedActiveComponentCount (DBGArrow fig1Multiset) +
      (addedEdgeList (DBGArrow fig1Multiset)).length := by
    rw [hcard, hbal, fig1_dbg_counts.2.2.2]
  refine ⟨hpuff, hcard, hwt, ⟨hpuff, ?_⟩, hbal, fun W' hpuff' ↦
    card_and_weight_mctrWords_le_of_puffMultiset_eq (by decide) (by decide) hpuff hmin_card hpuff'⟩
  rw [hwt, fig1_dbg_counts.1]
  decide

private lemma mem_puffMultiset_of_mem_word {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    {W : Multiset (List α)} (hge : ∀ w ∈ W, k ≤ w.length)
    {w : List α} (hw : w ∈ W) {c : α} (hc : c ∈ w) :
    ∃ m ∈ puffMultiset k W, c ∈ m.val := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
  have hw_len : k ≤ w.length := hge w hw
  let start := min idx (w.length - k)
  have hstart_le : start ≤ w.length - k := Nat.min_le_right _ _
  have hstart_idx : start ≤ idx := Nat.min_le_left _ _
  have hidx_lt_add : idx < start + k := by
    dsimp only [start]
    by_cases hle : idx ≤ w.length - k
    · rw [Nat.min_eq_left hle]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  have hdrop_len : k ≤ (w.drop start).length := by rw [List.length_drop]; omega
  let m : DeBruijnVertex α k :=
    DeBruijnVertex.mk ((w.drop start).take k) (List.length_take_of_le hdrop_len)
  have hm_puff : m ∈ puffWord k w := by
    rw [puffWord_def, dite_eq_left hw_len, Multiset.mem_coe, List.mem_map]
    exact ⟨⟨start, List.mem_range.mpr (by omega)⟩, List.mem_attach _ _, rfl⟩
  have hm_sum : ∀ W₀ : Multiset (List α), w ∈ W₀ → m ∈ puffMultiset k W₀ := by
    intro W₀ hw₀
    rw [puffMultiset_def]
    induction W₀ using Multiset.induction_on with
    | empty => simp at hw₀
    | cons u W' ih =>
      rw [← Multiset.singleton_add u W'] at hw₀ ⊢
      simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
        Multiset.sum_singleton, Multiset.mem_add]
      rcases Multiset.mem_add.mp hw₀ with hu | hW'
      · rw [Multiset.mem_singleton] at hu; subst hu; exact Or.inl hm_puff
      · exact Or.inr (ih hW')
  refine ⟨m, hm_sum W hw, ?_⟩
  have hoff_lt : idx - start < k := by omega
  have hm_get : m.val[idx - start]'(by rw [m.length_val]; exact hoff_lt) = w[idx] := by
    simp only [m, DeBruijnVertex.val_mk, List.getElem_take, List.getElem_drop]
    congr 1; omega
  exact hm_get ▸ List.getElem_mem _

private lemma not_mem_flatten_intersperse {α : Type*} (sep term : α) (hne : sep ≠ term) :
    ∀ (L : List (List α)), (∀ w ∈ L, term ∉ w) →
      term ∉ (L.intersperse [sep]).flatten
  | [], _ => by simp
  | [w], h => by simpa using h w List.mem_cons_self
  | w₁ :: w₂ :: Ls, h => by
    simp only [List.intersperse_cons_cons, List.flatten_cons, List.mem_append, List.mem_singleton]
    rintro (h1 | rfl | h2)
    · exact h w₁ List.mem_cons_self h1
    · exact hne rfl
    · exact not_mem_flatten_intersperse sep term hne (w₂ :: Ls)
        (fun w hw ↦ h w (List.mem_cons_of_mem _ hw)) h2

/-- **End-to-End MCTR + BWT + RLE Pipeline (Algorithm 1)**: for any `1 ≤ k`, `k`-mer multiset `M`,
and distinct delimiter/terminator symbols `sep` and `term` fresh with respect to `M`, MCTR produces
a word list `W_list` of globally optimal count `c₀ + |E'|` and weight, free of `sep`, whose
serialized string `S` has length `≤ (k + 1) * |M| + 1` and distinct cyclic rotations, and whose
BWT + RLE encoding losslessly reconstructs `M`. -/
theorem mctr_bwt_rle_roundtrip {α : Type*} [DecidableEq α] [LinearOrder α]
    {k : ℕ} (hk : 1 ≤ k) (M : Multiset (DeBruijnVertex α k)) (sep term : α)
    (hsep : ∀ m ∈ M, sep ∉ m.val) (hterm : ∀ m ∈ M, term ∉ m.val) (hne : sep ≠ term) :
    ∃ W_list : List (List α),
      (∀ w ∈ W_list, sep ∉ w) ∧
      (bwtRotations (serializeWords sep term W_list)).Nodup ∧
      let S := serializeWords sep term W_list
      let rle := rleEncode (bwtLastColumn S)
      let idx := bwtPrimaryIndex S
      puffMultiset k (Multiset.ofList (splitOnDelim sep term (bwtInverse (rleDecode rle) idx))) =
        M ∧
        W_list.length = balancedActiveComponentCount (DBGArrow M) +
          (addedEdgeList (DBGArrow M)).length ∧
        (∀ W' : Multiset (List α), puffMultiset k W' = M →
          W_list.length ≤ W'.card ∧
          wordSetWeight (Multiset.ofList W_list) ≤ wordSetWeight W') ∧
        S.length ≤ (k + 1) * M.card + 1 := by
  obtain ⟨W, hpuff, hcard, hge, hopt, _, hlin⟩ := exists_optimal_mctrWords hk M
  have hfresh : ∀ a : α, (∀ m ∈ M, a ∉ m.val) → ∀ w ∈ W.toList, a ∉ w := by
    intro a ha w hw hmem
    obtain ⟨m, hm, hcm⟩ := mem_puffMultiset_of_mem_word hk hge (Multiset.mem_toList.mp hw) hmem
    rw [hpuff] at hm
    exact ha m hm hcm
  have hdelim := hfresh sep hsep
  have hterm_words := hfresh term hterm
  have hnodup : (bwtRotations (serializeWords sep term W.toList)).Nodup :=
    nodup_bwtRotations_append_unique _ term (not_mem_flatten_intersperse sep term hne _ hterm_words)
  have hne_words : ∀ w ∈ W.toList, w ≠ [] := by
    intro w hw hemp
    have hlen := hge w (Multiset.mem_toList.mp hw)
    simp [hemp] at hlen
    omega
  refine ⟨W.toList, hdelim, hnodup, ?_⟩
  dsimp only
  rw [mctrBwtRle_lossless sep term W.toList hne_words hdelim hnodup, Multiset.coe_toList]
  refine ⟨hpuff, by rw [Multiset.length_toList, hcard], ?_, ?_⟩
  · intro W' hpuff'
    rw [Multiset.length_toList]
    exact hopt W' hpuff'
  · have hser := length_serializeWords_le sep term W.toList
    have hsum_eq : (W.toList.map List.length).sum = (W.map List.length).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [hsum_eq, Multiset.length_toList] at hser
    by_cases hM : M = 0
    · have hW0 : W = 0 := Multiset.card_eq_zero.mp
        (Nat.le_zero.mp (hopt 0 (hM ▸ puffMultiset_zero k)).1)
      subst hW0
      simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.card_zero, zero_add] at hser
      omega
    · obtain ⟨hcard_le, hsum_le⟩ := hlin hM
      have hmul : k * M.card + M.card = (k + 1) * M.card := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Concrete non-vacuity witness instantiating `mctr_bwt_rle_roundtrip` on `fig1Multiset` with
delimiter `','`, terminator `'$'`, and canonical `LinearOrder Char`. -/
theorem mctr_bwt_rle_roundtrip_witness :
    ∃ W_list : List (List Char),
      (∀ w ∈ W_list, ',' ∉ w) ∧
      (bwtRotations (serializeWords ',' '$' W_list)).Nodup ∧
      let S := serializeWords ',' '$' W_list
      let rle := rleEncode (bwtLastColumn S)
      let idx := bwtPrimaryIndex S
      puffMultiset 4
          (Multiset.ofList (splitOnDelim ',' '$' (bwtInverse (rleDecode rle) idx))) =
        fig1Multiset ∧
        W_list.length = balancedActiveComponentCount (DBGArrow fig1Multiset) +
          (addedEdgeList (DBGArrow fig1Multiset)).length ∧
        (∀ W' : Multiset (List Char), puffMultiset 4 W' = fig1Multiset →
          W_list.length ≤ W'.card ∧
          wordSetWeight (Multiset.ofList W_list) ≤ wordSetWeight W') ∧
        S.length ≤ (4 + 1) * fig1Multiset.card + 1 :=
  mctr_bwt_rle_roundtrip (by decide) fig1Multiset ',' '$'
    (by rw [fig1Multiset_def]; decide) (by rw [fig1Multiset_def]; decide) (by decide)

private lemma puffMultiset_map_deBruijnVal {α : Type*} {k : ℕ}
    (U : Multiset (DeBruijnVertex α k)) :
    puffMultiset k (U.map DeBruijnVertex.val) = U := by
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
      exact ⟨⟨0, List.mem_range.mpr (by rw [m.length_val]; omega)⟩, List.mem_attach _ _,
        Subtype.ext (by simp [List.take_of_length_le (le_of_eq m.length_val)])⟩
    rw [hx, Multiset.mem_singleton] at hmem
    rw [Function.comp_apply, hx, hmem]
  rw [hfn, Multiset.sum_map_singleton]

/-- **Section 3.5 / `MCTR (frequency)` Lossless Reconstruction**: for `1 ≤ k`, any `k`-mer
multiset `M`, and fresh delimiter/terminator symbols `sep ≠ term`, applying the MCTR + BWT + RLE
pipeline to the deduplicated `k`-mer multiset `M.toFinset.val` produces `W_list` with
`|W_list| ≤ M.toFinset.card ≤ M.card`, exact recovery of `M.toFinset.val`, and exact lossless
reconstruction of `M` (including multiplicities) via `ofFreqRep`. -/
theorem mctr_frequency_roundtrip {α : Type*} [DecidableEq α] [LinearOrder α]
    {k : ℕ} (hk : 1 ≤ k) (M : Multiset (DeBruijnVertex α k)) (sep term : α)
    (hsep : ∀ m ∈ M, sep ∉ m.val) (hterm : ∀ m ∈ M, term ∉ m.val) (hne : sep ≠ term) :
    ∃ W_list : List (List α),
      (∀ w ∈ W_list, sep ∉ w) ∧
      (bwtRotations (serializeWords sep term W_list)).Nodup ∧
      let S := serializeWords sep term W_list
      let rle := rleEncode (bwtLastColumn S)
      let idx := bwtPrimaryIndex S
      let M_rec := puffMultiset k
        (Multiset.ofList (splitOnDelim sep term (bwtInverse (rleDecode rle) idx)))
      M_rec = M.toFinset.val ∧
        ofFreqRep
            (M_rec.toFinset.map ⟨fun x ↦ (x, M.count x), fun _ _ h ↦ (Prod.mk.inj h).1⟩) =
          M ∧
        W_list.length ≤ M.toFinset.card ∧
        M.toFinset.card ≤ M.card := by
  have hsep_uniq : ∀ m ∈ M.toFinset.val, sep ∉ m.val :=
    fun m hm ↦ hsep m (Multiset.mem_toFinset.mp hm)
  have hterm_uniq : ∀ m ∈ M.toFinset.val, term ∉ m.val :=
    fun m hm ↦ hterm m (Multiset.mem_toFinset.mp hm)
  obtain ⟨W_list, hdelim, hnodup, hpuff, _, hopt, _⟩ :=
    mctr_bwt_rle_roundtrip hk M.toFinset.val sep term hsep_uniq hterm_uniq hne
  refine ⟨W_list, hdelim, hnodup, ?_⟩
  dsimp only
  have hfreq_eq :
      ofFreqRep (M.toFinset.val.toFinset.map
        ⟨fun x ↦ (x, M.count x), fun _ _ h ↦ (Prod.mk.inj h).1⟩) = M := by
    have hfin : M.toFinset.val.toFinset = M.toFinset := by ext x; simp
    rw [hfin, ← freqRep_def, ofFreqRep_freqRep]
  have hlen_le : W_list.length ≤ M.toFinset.card :=
    (hopt (M.toFinset.val.map DeBruijnVertex.val)
      (puffMultiset_map_deBruijnVal M.toFinset.val)).1.trans_eq (Multiset.card_map _ _)
  exact ⟨hpuff, by rw [hpuff]; exact hfreq_eq, hlen_le, Multiset.toFinset_card_le M⟩

end EndToEndPipeline

section Algorithm3SourceDiscrepancies

/-- Naive vertex-pair edge-membership test used in Algorithm 3 line 14: splits a list of vertices
whenever the consecutive pair `(v_i, v_{i+1})` belongs to `E'`, ignoring edge identity. -/
def naiveSplitVerticesByPair (E' : List (DeBruijnVertex Char 3 × DeBruijnVertex Char 3)) :
    List (DeBruijnVertex Char 3) → List Char → List (List Char)
  | [], cur => if cur.isEmpty then [] else [cur]
  | [_], cur => if cur.isEmpty then [] else [cur]
  | u :: v :: rest, cur =>
    let cur' := if cur.isEmpty then u.val else cur
    if (u, v) ∈ E' then
      cur' :: naiveSplitVerticesByPair E' (v :: rest) []
    else
      naiveSplitVerticesByPair E' (v :: rest) (cur' ++ v.val.drop 2)

/-- Helper `3`-mer vertex `ATG`. -/
def vATG : DeBruijnVertex Char 3 := DeBruijnVertex.mk ['A', 'T', 'G'] rfl
/-- Helper `3`-mer vertex `TGC`. -/
def vTGC : DeBruijnVertex Char 3 := DeBruijnVertex.mk ['T', 'G', 'C'] rfl
/-- Helper `3`-mer vertex `GCT`. -/
def vGCT : DeBruijnVertex Char 3 := DeBruijnVertex.mk ['G', 'C', 'T'] rfl
/-- Helper `3`-mer vertex `TGA`. -/
def vTGA : DeBruijnVertex Char 3 := DeBruijnVertex.mk ['T', 'G', 'A'] rfl
/-- Helper `3`-mer vertex `ATA`. -/
def vATA : DeBruijnVertex Char 3 := DeBruijnVertex.mk ['A', 'T', 'A'] rfl
/-- Helper `3`-mer vertex `TAT`. -/
def vTAT : DeBruijnVertex Char 3 := DeBruijnVertex.mk ['T', 'A', 'T'] rfl

private lemma singleton_of_length_one_mem {α : Type*} [DecidableEq α]
    {l : List α} {x : α} (hlen : l.length = 1) (hpos : 0 < l.count x) : l = [x] := by
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hx := List.count_pos_iff.mp hpos
  rw [List.mem_singleton] at hx
  rw [hx]

/-- **Source Discrepancy Counterexample (Algorithm 3, lines 19–35)**:
1. On the `{ATGA, ATGC, TGCT}` component of Figure 1 (`E' = [(GCT, ATG), (TGA, ATG)]`), splitting
   the rotated tour `[ATG, TGC, GCT, ATG, TGA, ATG]` produces the optimal `2` words
   `["ATGCT", "ATGA"]` of weight `10`, whereas splitting the unrotated tour starting at `TGC`
   (`[TGC, GCT, ATG, TGA, ATG, TGC]`) splits the intact trail `ATG → TGC → GCT` across the tour
   boundary into `3` words `["TGCT", "ATGA", "ATGC"]` of strictly worse weight `14` (while
   preserving the exact `4`-mer multiset `⟦ATGA, ATGC, TGCT⟧`).
2. On `M₂ = ⟦TATA, TATA, ATAT⟧`, vertex `ATA` has `δ(ATA) = 1 > 0` and `TAT` has
   `δ(TAT) = -1 < 0`, so local Eulerization adds the unique artificial edge `E' = [(ATA, TAT)]`
   parallel to the real `4`-mer `ATAT : ATA → TAT`. On the rotated Eulerian circuit
   `[TAT, ATA, TAT, ATA, TAT]` ending with the artificial edge `(ATA, TAT)`, edge-identity splitting
   produces `["TATATA"]` (`puff = M₂`), whereas vertex-pair testing `(u, v) ∈ E'` splits at the
   real `ATAT` edge as well, outputting `["TATA", "TATA"]` and dropping `ATAT` from `puff`. -/
theorem algorithm3_unrotated_and_parallel_erratum :
    let E'₁ := [(vGCT, vATG), (vTGA, vATG)]
    let rotatedTour := [vATG, vTGC, vGCT, vATG, vTGA, vATG]
    let unrotatedTour := [vTGC, vGCT, vATG, vTGA, vATG, vTGC]
    let M₁ : Multiset (DeBruijnVertex Char 4) :=
      Multiset.ofList [mk4mer 'A' 'T' 'G' 'A', mk4mer 'A' 'T' 'G' 'C', mk4mer 'T' 'G' 'C' 'T']
    let M₂ : Multiset (DeBruijnVertex Char 4) :=
      Multiset.ofList [mk4mer 'T' 'A' 'T' 'A', mk4mer 'T' 'A' 'T' 'A', mk4mer 'A' 'T' 'A' 'T']
    let tour₂ := [vTAT, vATA, vTAT, vATA, vTAT]
    naiveSplitVerticesByPair E'₁ rotatedTour [] = ["ATGCT".toList, "ATGA".toList] ∧
      naiveSplitVerticesByPair E'₁ unrotatedTour [] =
        ["TGCT".toList, "ATGA".toList, "ATGC".toList] ∧
      puffMultiset 4 (Multiset.ofList (naiveSplitVerticesByPair E'₁ rotatedTour [])) = M₁ ∧
      puffMultiset 4 (Multiset.ofList (naiveSplitVerticesByPair E'₁ unrotatedTour [])) = M₁ ∧
      wordSetWeight (Multiset.ofList (naiveSplitVerticesByPair E'₁ rotatedTour [])) = 10 ∧
      wordSetWeight (Multiset.ofList (naiveSplitVerticesByPair E'₁ unrotatedTour [])) = 14 ∧
      (∃ uATA uTAT : DBGVertex M₂,
        uATA.1 = vATA ∧ uTAT.1 = vTAT ∧
        imbalance (DBGArrow M₂) uATA = 1 ∧
        imbalance (DBGArrow M₂) uTAT = -1 ∧
        addedEdgeList (DBGArrow M₂) = [(uATA, uTAT)] ∧
        (∃ e : DBGArrow M₂ uATA uTAT, dbgArrowKmer e = mk4mer 'A' 'T' 'A' 'T') ∧
        Nonempty (AddedArrow (DBGArrow M₂) uATA uTAT)) ∧
      naiveSplitVerticesByPair [(vATA, vTAT)] tour₂ [] = ["TATA".toList, "TATA".toList] ∧
      puffMultiset 4 (Multiset.ofList (naiveSplitVerticesByPair [(vATA, vTAT)] tour₂ [])) ≠ M₂ ∧
      puffMultiset 4 (Multiset.ofList ["TATATA".toList]) = M₂ := by
  intro E'₁ rotatedTour unrotatedTour M₁ M₂ tour₂
  have hrot : naiveSplitVerticesByPair E'₁ rotatedTour [] = ["ATGCT".toList, "ATGA".toList] := by
    decide
  have hunrot : naiveSplitVerticesByPair E'₁ unrotatedTour [] =
      ["TGCT".toList, "ATGA".toList, "ATGC".toList] := by
    decide
  have hpar_graph : ∃ uATA uTAT : DBGVertex M₂,
      uATA.1 = vATA ∧ uTAT.1 = vTAT ∧
      imbalance (DBGArrow M₂) uATA = 1 ∧
      imbalance (DBGArrow M₂) uTAT = -1 ∧
      addedEdgeList (DBGArrow M₂) = [(uATA, uTAT)] ∧
      (∃ e : DBGArrow M₂ uATA uTAT, dbgArrowKmer e = mk4mer 'A' 'T' 'A' 'T') ∧
      Nonempty (AddedArrow (DBGArrow M₂) uATA uTAT) := by
    let L₂ := [mk4mer 'T' 'A' 'T' 'A', mk4mer 'T' 'A' 'T' 'A', mk4mer 'A' 'T' 'A' 'T']
    have hM₂ : M₂ = Multiset.ofList L₂ := rfl
    let uATA : DBGVertex M₂ := ⟨vATA, by decide⟩
    let uTAT : DBGVertex M₂ := ⟨vTAT, by decide⟩
    have himb_ATA : imbalance (DBGArrow M₂) uATA = 1 := by
      rw [imbalance_dbgArrow_eq hM₂]; decide
    have himb_TAT : imbalance (DBGArrow M₂) uTAT = -1 := by
      rw [imbalance_dbgArrow_eq hM₂]; decide
    have hsum_abs : ∑ v : DBGVertex M₂, (imbalance (DBGArrow M₂) v).natAbs = 2 := by
      rw [sum_abs_imbalance_dbgArrow_eq hM₂]; decide
    have hlen_added : (addedEdgeList (DBGArrow M₂)).length = 1 := by
      have h2 := two_mul_length_addedEdgeList (DBGArrow M₂)
      omega
    have hin_list : excessInList (DBGArrow M₂) = [uATA] :=
      singleton_of_length_one_mem ((length_addedEdgeList (DBGArrow M₂)).symm.trans hlen_added)
        (by rw [count_excessInList, himb_ATA]; decide)
    have hout_list : excessOutList (DBGArrow M₂) = [uTAT] :=
      singleton_of_length_one_mem
        ((length_excessInList_eq_length_excessOutList (DBGArrow M₂)).symm.trans
          ((length_addedEdgeList (DBGArrow M₂)).symm.trans hlen_added))
        (by rw [count_excessOutList, himb_TAT]; decide)
    have hadded_eq : addedEdgeList (DBGArrow M₂) = [(uATA, uTAT)] := by
      rw [addedEdgeList_def, hin_list, hout_list]; rfl
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem
      (Multiset.mem_toList.mpr (by decide : mk4mer 'A' 'T' 'A' 'T' ∈ M₂))
    have hpre_i : kmerPrefix (dbgList M₂)[i] = uATA.1 := by
      change kmerPrefix M₂.toList[i] = vATA; rw [heq]; rfl
    have hsuf_i : kmerSuffix (dbgList M₂)[i] = uTAT.1 := by
      change kmerSuffix M₂.toList[i] = vTAT; rw [heq]; rfl
    have h0_lt : 0 < (addedEdgeList (DBGArrow M₂)).length :=
      hadded_eq ▸ Nat.zero_lt_one
    have h0_eq : (addedEdgeList (DBGArrow M₂))[0] = (uATA, uTAT) := by
      simp only [hadded_eq, List.getElem_cons_zero]
    exact ⟨uATA, uTAT, rfl, rfl, himb_ATA, himb_TAT, hadded_eq,
      ⟨⟨⟨i, hi⟩, hpre_i, hsuf_i⟩, heq⟩, ⟨⟨⟨0, h0_lt⟩, h0_eq⟩⟩⟩
  have hpar_split :
      naiveSplitVerticesByPair [(vATA, vTAT)] tour₂ [] = ["TATA".toList, "TATA".toList] := by
    decide
  refine ⟨hrot, hunrot, ?_, ?_, ?_, ?_, hpar_graph, hpar_split, ?_, by decide⟩
  · rw [hrot]; decide
  · rw [hunrot]; decide
  · rw [hrot]; rfl
  · rw [hunrot]; rfl
  · rw [hpar_split]; decide

private lemma list_eq_pair_of_length_two_count {α : Type*} [DecidableEq α] {l : List α} {a b : α}
    (hlen : l.length = 2) (hne : a ≠ b) (ha : l.count a = 1) (hb : l.count b = 1) :
    l = [a, b] ∨ l = [b, a] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [List.length_nil, List.length_cons,
    Nat.reduceEqDiff, reduceCtorEq] at hlen
  rw [List.count_cons, List.count_cons, List.count_nil] at ha hb
  by_cases hxa : x = a <;> by_cases hya : y = a <;> by_cases hxb : x = b <;> by_cases hyb : y =
    b <;>
    simp_all

private lemma list_eq_dup_of_length_two_count {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (hlen : l.length = 2) (ha : l.count a = 2) : l = [a, a] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [List.length_nil, List.length_cons,
    Nat.reduceEqDiff, reduceCtorEq] at hlen
  rw [List.count_cons, List.count_cons, List.count_nil] at ha
  by_cases hxa : x = a <;> by_cases hya : y = a <;> simp_all

/-- **Genuine Eulerian Trail Realization for Algorithm 3 Counterexamples**:
1. On `M₁ = ⟦ATGA, ATGC, TGCT⟧`, `imbalance (DBGArrow M₁) uGCT = 1`,
   `imbalance (DBGArrow M₁) uTGA = 1`, `imbalance (DBGArrow M₁) uATG = -2`,
   `(addedEdgeList (DBGArrow M₁)).length = 2` with every added edge in
   `[(uGCT, uATG), (uTGA, uATG)]`, and `EulerizedArrow (DBGArrow M₁)` admits closed Eulerian trails
   realizing `unrotatedTour = [vTGC, vGCT, vATG, vTGA, vATG, vTGC]` and
   `rotatedTour = [vATG, vTGC, vGCT, vATG, vTGA, vATG]`.
2. On `M₂ = ⟦TATA, TATA, ATAT⟧`, `EulerizedArrow (DBGArrow M₂)` admits a closed Eulerian trail
   realizing `tour₂ = [vTAT, vATA, vTAT, vATA, vTAT]`. -/
theorem algorithm3_erratum_tours_valid :
    let M₁ : Multiset (DeBruijnVertex Char 4) :=
      Multiset.ofList [mk4mer 'A' 'T' 'G' 'A', mk4mer 'A' 'T' 'G' 'C', mk4mer 'T' 'G' 'C' 'T']
    let M₂ : Multiset (DeBruijnVertex Char 4) :=
      Multiset.ofList [mk4mer 'T' 'A' 'T' 'A', mk4mer 'T' 'A' 'T' 'A', mk4mer 'A' 'T' 'A' 'T']
    let rotatedTour := [vATG, vTGC, vGCT, vATG, vTGA, vATG]
    let unrotatedTour := [vTGC, vGCT, vATG, vTGA, vATG, vTGC]
    let tour₂ := [vTAT, vATA, vTAT, vATA, vTAT]
    (∃ uATG uTGC uGCT uTGA : DBGVertex M₁,
      uATG.1 = vATG ∧ uTGC.1 = vTGC ∧ uGCT.1 = vGCT ∧ uTGA.1 = vTGA ∧
      imbalance (DBGArrow M₁) uGCT = 1 ∧
      imbalance (DBGArrow M₁) uTGA = 1 ∧
      imbalance (DBGArrow M₁) uATG = -2 ∧
      (addedEdgeList (DBGArrow M₁)).length = 2 ∧
      (∀ e ∈ addedEdgeList (DBGArrow M₁), e ∈ [(uGCT, uATG), (uTGA, uATG)]) ∧
      (∃ p₁ : TauCeti.ArrowWalk (EulerizedArrow (DBGArrow M₁)) uTGC uTGC,
        IsEulerianTrail (EulerizedArrow (DBGArrow M₁)) p₁ ∧
        p₁.vertices.map Subtype.val = unrotatedTour) ∧
      (∃ p₁' : TauCeti.ArrowWalk (EulerizedArrow (DBGArrow M₁)) uATG uATG,
        IsEulerianTrail (EulerizedArrow (DBGArrow M₁)) p₁' ∧
        p₁'.vertices.map Subtype.val = rotatedTour)) ∧
    (∃ uTAT : DBGVertex M₂,
      uTAT.1 = vTAT ∧
      ∃ p₂ : TauCeti.ArrowWalk (EulerizedArrow (DBGArrow M₂)) uTAT uTAT,
        IsEulerianTrail (EulerizedArrow (DBGArrow M₂)) p₂ ∧
        p₂.vertices.map Subtype.val = tour₂) := by
  intro M₁ M₂ rotatedTour unrotatedTour tour₂
  refine ⟨?_, ?_⟩
  · let L₁ := [mk4mer 'A' 'T' 'G' 'A', mk4mer 'A' 'T' 'G' 'C', mk4mer 'T' 'G' 'C' 'T']
    have hM₁ : M₁ = Multiset.ofList L₁ := rfl
    let uATG : DBGVertex M₁ := ⟨vATG, by decide⟩
    let uTGC : DBGVertex M₁ := ⟨vTGC, by decide⟩
    let uGCT : DBGVertex M₁ := ⟨vGCT, by decide⟩
    let uTGA : DBGVertex M₁ := ⟨vTGA, by decide⟩
    have himb_GCT : imbalance (DBGArrow M₁) uGCT = 1 := by
      rw [imbalance_dbgArrow_eq hM₁]; decide
    have himb_TGA : imbalance (DBGArrow M₁) uTGA = 1 := by
      rw [imbalance_dbgArrow_eq hM₁]; decide
    have himb_ATG : imbalance (DBGArrow M₁) uATG = -2 := by
      rw [imbalance_dbgArrow_eq hM₁]; decide
    have hsum_abs : ∑ v : DBGVertex M₁, (imbalance (DBGArrow M₁) v).natAbs = 4 := by
      rw [sum_abs_imbalance_dbgArrow_eq hM₁]; decide
    have hlen_added : (addedEdgeList (DBGArrow M₁)).length = 2 := by
      have h2 := two_mul_length_addedEdgeList (DBGArrow M₁)
      omega
    have hGCT_ne_TGA : uGCT ≠ uTGA := by
      intro h; have := congrArg Subtype.val h; revert this; decide
    have hin_list :
        excessInList (DBGArrow M₁) = [uGCT, uTGA] ∨
        excessInList (DBGArrow M₁) = [uTGA, uGCT] :=
      list_eq_pair_of_length_two_count
        ((length_addedEdgeList (DBGArrow M₁)).symm.trans hlen_added) hGCT_ne_TGA
        (by rw [count_excessInList, himb_GCT]; decide)
        (by rw [count_excessInList, himb_TGA]; decide)
    have hout_list : excessOutList (DBGArrow M₁) = [uATG, uATG] :=
      list_eq_dup_of_length_two_count
        ((length_excessInList_eq_length_excessOutList (DBGArrow M₁)).symm.trans
          ((length_addedEdgeList (DBGArrow M₁)).symm.trans hlen_added))
        (by rw [count_excessOutList, himb_ATG]; decide)
    have hadded_cases :
        addedEdgeList (DBGArrow M₁) = [(uGCT, uATG), (uTGA, uATG)] ∨
        addedEdgeList (DBGArrow M₁) = [(uTGA, uATG), (uGCT, uATG)] := by
      rcases hin_list with h | h
      · left; rw [addedEdgeList_def, h, hout_list]; rfl
      · right; rw [addedEdgeList_def, h, hout_list]; rfl
    have hadded_mem :
        ∀ e ∈ addedEdgeList (DBGArrow M₁), e ∈ [(uGCT, uATG), (uTGA, uATG)] := by
      intro e he
      rcases hadded_cases with h | h <;> rw [h] at he <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      · exact he
      · exact he.symm
    have hex_art :
        (∃ e1 : AddedArrow (DBGArrow M₁) uGCT uATG,
          ∃ e2 : AddedArrow (DBGArrow M₁) uTGA uATG,
          ∀ a : Σ x y, AddedArrow (DBGArrow M₁) x y,
            a = ⟨uGCT, uATG, e1⟩ ∨ a = ⟨uTGA, uATG, e2⟩) := by
      rcases hadded_cases with h | h
      · have hl0 : 0 < (addedEdgeList (DBGArrow M₁)).length := hlen_added ▸ by decide
        have hl1 : 1 < (addedEdgeList (DBGArrow M₁)).length := hlen_added ▸ by decide
        let e1 : AddedArrow (DBGArrow M₁) uGCT uATG := ⟨⟨0, hl0⟩, by simp only [h]; rfl⟩
        let e2 : AddedArrow (DBGArrow M₁) uTGA uATG := ⟨⟨1, hl1⟩, by simp only [h]; rfl⟩
        refine ⟨e1, e2, fun ⟨x, y, ⟨i, hi⟩⟩ ↦ ?_⟩
        rcases i with ⟨_ | _ | n, hlt⟩
        · have hxy : (uGCT, uATG) = (x, y) := by simp only [h] at hi; exact hi
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          left
          exact congrArg
            (fun z : AddedArrow (DBGArrow M₁) uGCT uATG ↦
              (⟨uGCT, uATG, z⟩ : Σ u v, AddedArrow (DBGArrow M₁) u v))
            (Subtype.ext rfl)
        · have hxy : (uTGA, uATG) = (x, y) := by simp only [h] at hi; exact hi
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          right
          exact congrArg
            (fun z : AddedArrow (DBGArrow M₁) uTGA uATG ↦
              (⟨uTGA, uATG, z⟩ : Σ u v, AddedArrow (DBGArrow M₁) u v))
            (Subtype.ext rfl)
        · omega
      · have hl0 : 0 < (addedEdgeList (DBGArrow M₁)).length := hlen_added ▸ by decide
        have hl1 : 1 < (addedEdgeList (DBGArrow M₁)).length := hlen_added ▸ by decide
        let e2 : AddedArrow (DBGArrow M₁) uTGA uATG := ⟨⟨0, hl0⟩, by simp only [h]; rfl⟩
        let e1 : AddedArrow (DBGArrow M₁) uGCT uATG := ⟨⟨1, hl1⟩, by simp only [h]; rfl⟩
        refine ⟨e1, e2, fun ⟨x, y, ⟨i, hi⟩⟩ ↦ ?_⟩
        rcases i with ⟨_ | _ | n, hlt⟩
        · have hxy : (uTGA, uATG) = (x, y) := by simp only [h] at hi; exact hi
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          right
          exact congrArg
            (fun z : AddedArrow (DBGArrow M₁) uTGA uATG ↦
              (⟨uTGA, uATG, z⟩ : Σ u v, AddedArrow (DBGArrow M₁) u v))
            (Subtype.ext rfl)
        · have hxy : (uGCT, uATG) = (x, y) := by simp only [h] at hi; exact hi
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          left
          exact congrArg
            (fun z : AddedArrow (DBGArrow M₁) uGCT uATG ↦
              (⟨uGCT, uATG, z⟩ : Σ u v, AddedArrow (DBGArrow M₁) u v))
            (Subtype.ext rfl)
        · omega
    obtain ⟨e_GCT_ATG, e_TGA_ATG, hart_all⟩ := hex_art
    obtain ⟨i1, hi1, heq1⟩ := List.getElem_of_mem
      (Multiset.mem_toList.mpr (by decide : mk4mer 'A' 'T' 'G' 'A' ∈ M₁))
    obtain ⟨i2, hi2, heq2⟩ := List.getElem_of_mem
      (Multiset.mem_toList.mpr (by decide : mk4mer 'A' 'T' 'G' 'C' ∈ M₁))
    obtain ⟨i3, hi3, heq3⟩ := List.getElem_of_mem
      (Multiset.mem_toList.mpr (by decide : mk4mer 'T' 'G' 'C' 'T' ∈ M₁))
    let e_ATGA : DBGArrow M₁ uATG uTGA :=
      ⟨⟨i1, hi1⟩, by change kmerPrefix M₁.toList[i1] = vATG; rw [heq1]; rfl,
        by change kmerSuffix M₁.toList[i1] = vTGA; rw [heq1]; rfl⟩
    let e_ATGC : DBGArrow M₁ uATG uTGC :=
      ⟨⟨i2, hi2⟩, by change kmerPrefix M₁.toList[i2] = vATG; rw [heq2]; rfl,
        by change kmerSuffix M₁.toList[i2] = vTGC; rw [heq2]; rfl⟩
    let e_TGCT : DBGArrow M₁ uTGC uGCT :=
      ⟨⟨i3, hi3⟩, by change kmerPrefix M₁.toList[i3] = vTGC; rw [heq3]; rfl,
        by change kmerSuffix M₁.toList[i3] = vGCT; rw [heq3]; rfl⟩
    have horig_all : ∀ a : Σ x y, DBGArrow M₁ x y,
        a = ⟨uATG, uTGA, e_ATGA⟩ ∨ a = ⟨uATG, uTGC, e_ATGC⟩ ∨ a = ⟨uTGC, uGCT, e_TGCT⟩ := by
      intro ⟨x, y, e⟩
      have hnd : (dbgList M₁).Nodup := by
        rw [← Multiset.coe_nodup, coe_dbgList, hM₁]; decide
      have hmem : dbgArrowKmer e ∈ Multiset.ofList L₁ :=
        hM₁ ▸ Multiset.mem_toList.mp (List.getElem_mem e.1.2)
      have hmem' : dbgArrowKmer e = mk4mer 'A' 'T' 'G' 'A' ∨
          dbgArrowKmer e = mk4mer 'A' 'T' 'G' 'C' ∨
          dbgArrowKmer e = mk4mer 'T' 'G' 'C' 'T' := by
        simpa [L₁] using hmem
      have hinj : ∀ {x' y' : DBGVertex M₁} (e' : DBGArrow M₁ x' y'),
          dbgArrowKmer e = dbgArrowKmer e' →
          (⟨x, y, e⟩ : Σ u v, DBGArrow M₁ u v) = ⟨x', y', e'⟩ := by
        intro x' y' e' hkm
        have hi : e.1 = e'.1 := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hkm)
        have hx : x = x' := Subtype.ext (e.2.1.symm.trans ((congrArg kmerPrefix hkm).trans e'.2.1))
        have hy : y = y' := Subtype.ext (e.2.2.symm.trans ((congrArg kmerSuffix hkm).trans e'.2.2))
        subst hx; subst hy
        exact congrArg
          (fun z : DBGArrow M₁ x y ↦ (⟨x, y, z⟩ : Σ u v, DBGArrow M₁ u v))
          (Subtype.ext hi)
      rcases hmem' with hk | hk | hk
      · left; exact hinj e_ATGA (hk.trans (by change _ = M₁.toList[i1]; rw [heq1]))
      · right; left; exact hinj e_ATGC (hk.trans (by change _ = M₁.toList[i2]; rw [heq2]))
      · right; right; exact hinj e_TGCT (hk.trans (by change _ = M₁.toList[i3]; rw [heq3]))
    let p₁ : TauCeti.ArrowWalk (EulerizedArrow (DBGArrow M₁)) uTGC uTGC :=
      (((((TauCeti.ArrowWalk.nil uTGC).cons (.inl e_TGCT)).cons (.inr e_GCT_ATG)).cons
        (.inl e_ATGA)).cons (.inr e_TGA_ATG)).cons (.inl e_ATGC)
    let p₁' : TauCeti.ArrowWalk (EulerizedArrow (DBGArrow M₁)) uATG uATG :=
      (((((TauCeti.ArrowWalk.nil uATG).cons (.inl e_ATGC)).cons (.inl e_TGCT)).cons
        (.inr e_GCT_ATG)).cons (.inl e_ATGA)).cons (.inr e_TGA_ATG)
    have hp₁_trail : IsEulerianTrail (EulerizedArrow (DBGArrow M₁)) p₁ := by
      refine ⟨?_, ?_⟩
      · refine List.Nodup.of_map (fun a : Σ x y, EulerizedArrow (DBGArrow M₁) x y ↦ (a.1.1, a.2.1))
          ?_
        simp only [p₁, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
          List.nil_append, List.cons_append, List.map_cons, List.map_nil]
        decide
      · rintro ⟨x, y, e | e⟩
        · rcases horig_all ⟨x, y, e⟩ with h | h | h <;>
            have h' := congrArg
              (fun s : Σ u v, DBGArrow M₁ u v ↦
                (⟨s.1, s.2.1, .inl s.2.2⟩ : Σ u v, EulerizedArrow (DBGArrow M₁) u v)) h <;>
            rw [h'] <;>
            simp [p₁, TauCeti.ArrowWalk.arrows_cons]
        · rcases hart_all ⟨x, y, e⟩ with h | h <;>
            have h' := congrArg
              (fun s : Σ u v, AddedArrow (DBGArrow M₁) u v ↦
                (⟨s.1, s.2.1, .inr s.2.2⟩ : Σ u v, EulerizedArrow (DBGArrow M₁) u v)) h <;>
            rw [h'] <;>
            simp [p₁, TauCeti.ArrowWalk.arrows_cons]
    have hp₁'_trail : IsEulerianTrail (EulerizedArrow (DBGArrow M₁)) p₁' := by
      refine ⟨?_, ?_⟩
      · refine List.Nodup.of_map (fun a : Σ x y, EulerizedArrow (DBGArrow M₁) x y ↦ (a.1.1, a.2.1))
          ?_
        simp only [p₁', TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
          List.nil_append, List.cons_append, List.map_cons, List.map_nil]
        decide
      · rintro ⟨x, y, e | e⟩
        · rcases horig_all ⟨x, y, e⟩ with h | h | h <;>
            have h' := congrArg
              (fun s : Σ u v, DBGArrow M₁ u v ↦
                (⟨s.1, s.2.1, .inl s.2.2⟩ : Σ u v, EulerizedArrow (DBGArrow M₁) u v)) h <;>
            rw [h'] <;>
            simp [p₁', TauCeti.ArrowWalk.arrows_cons]
        · rcases hart_all ⟨x, y, e⟩ with h | h <;>
            have h' := congrArg
              (fun s : Σ u v, AddedArrow (DBGArrow M₁) u v ↦
                (⟨s.1, s.2.1, .inr s.2.2⟩ : Σ u v, EulerizedArrow (DBGArrow M₁) u v)) h <;>
            rw [h'] <;>
            simp [p₁', TauCeti.ArrowWalk.arrows_cons]
    have hp₁_verts : p₁.vertices.map Subtype.val = unrotatedTour := by
      simp only [p₁, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
        List.concat_eq_append, List.map_append, List.map_cons, List.map_nil]
      rfl
    have hp₁'_verts : p₁'.vertices.map Subtype.val = rotatedTour := by
      simp only [p₁', TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
        List.concat_eq_append, List.map_append, List.map_cons, List.map_nil]
      rfl
    exact ⟨uATG, uTGC, uGCT, uTGA, rfl, rfl, rfl, rfl, himb_GCT, himb_TGA, himb_ATG,
      hlen_added, hadded_mem, ⟨p₁, hp₁_trail, hp₁_verts⟩, ⟨p₁', hp₁'_trail, hp₁'_verts⟩⟩
  · let L₂ := [mk4mer 'T' 'A' 'T' 'A', mk4mer 'T' 'A' 'T' 'A', mk4mer 'A' 'T' 'A' 'T']
    have hM₂ : M₂ = Multiset.ofList L₂ := rfl
    let uATA : DBGVertex M₂ := ⟨vATA, by decide⟩
    let uTAT : DBGVertex M₂ := ⟨vTAT, by decide⟩
    have himb_ATA : imbalance (DBGArrow M₂) uATA = 1 := by
      rw [imbalance_dbgArrow_eq hM₂]; decide
    have himb_TAT : imbalance (DBGArrow M₂) uTAT = -1 := by
      rw [imbalance_dbgArrow_eq hM₂]; decide
    have hsum_abs : ∑ v : DBGVertex M₂, (imbalance (DBGArrow M₂) v).natAbs = 2 := by
      rw [sum_abs_imbalance_dbgArrow_eq hM₂]; decide
    have hlen_added : (addedEdgeList (DBGArrow M₂)).length = 1 := by
      have h2 := two_mul_length_addedEdgeList (DBGArrow M₂)
      omega
    have hin_list : excessInList (DBGArrow M₂) = [uATA] :=
      singleton_of_length_one_mem ((length_addedEdgeList (DBGArrow M₂)).symm.trans hlen_added)
        (by rw [count_excessInList, himb_ATA]; decide)
    have hout_list : excessOutList (DBGArrow M₂) = [uTAT] :=
      singleton_of_length_one_mem
        ((length_excessInList_eq_length_excessOutList (DBGArrow M₂)).symm.trans
          ((length_addedEdgeList (DBGArrow M₂)).symm.trans hlen_added))
        (by rw [count_excessOutList, himb_TAT]; decide)
    have hadded_eq : addedEdgeList (DBGArrow M₂) = [(uATA, uTAT)] := by
      rw [addedEdgeList_def, hin_list, hout_list]; rfl
    have h0_lt : 0 < (addedEdgeList (DBGArrow M₂)).length := hadded_eq ▸ Nat.zero_lt_one
    let e_art : AddedArrow (DBGArrow M₂) uATA uTAT := ⟨⟨0, h0_lt⟩, by simp only [hadded_eq]; rfl⟩
    have hart_all : ∀ a : Σ x y, AddedArrow (DBGArrow M₂) x y, a = ⟨uATA, uTAT, e_art⟩ := by
      rintro ⟨x, y, ⟨⟨i, hlt⟩, hi⟩⟩
      have hi0 : i = 0 := by rw [hlen_added] at hlt; omega
      subst hi0
      have hxy : (uATA, uTAT) = (x, y) := by simp only [hadded_eq] at hi; exact hi
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact congrArg
        (fun z : AddedArrow (DBGArrow M₂) uATA uTAT ↦
          (⟨uATA, uTAT, z⟩ : Σ u v, AddedArrow (DBGArrow M₂) u v))
        (Subtype.ext rfl)
    let sTATA : Finset (Fin (dbgList M₂).length) :=
      Finset.univ.filter fun i ↦ (dbgList M₂)[i] = mk4mer 'T' 'A' 'T' 'A'
    have hsTATA_card : sTATA.card = 2 := by
      have hofn : List.ofFn (fun i : Fin (dbgList M₂).length ↦ (dbgList M₂)[i]) = dbgList M₂ :=
        List.ofFn_getElem (xs := dbgList M₂)
      have hcnt : sTATA.card = (dbgList M₂).count (mk4mer 'T' 'A' 'T' 'A') := by
        conv_rhs => rw [← hofn, List.count_ofFn]
      rw [hcnt, ← Multiset.coe_count, coe_dbgList, hM₂]
      decide
    obtain ⟨i1, hi1, i2, hi2, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < sTATA.card)
    have hi1_eq : (dbgList M₂)[i1] = mk4mer 'T' 'A' 'T' 'A' := (Finset.mem_filter.mp hi1).2
    have hi2_eq : (dbgList M₂)[i2] = mk4mer 'T' 'A' 'T' 'A' := (Finset.mem_filter.mp hi2).2
    obtain ⟨i3_nat, hi3_lt, hi3_eq⟩ := List.getElem_of_mem
      (Multiset.mem_toList.mpr (by decide : mk4mer 'A' 'T' 'A' 'T' ∈ M₂))
    let i3 : Fin (dbgList M₂).length := ⟨i3_nat, hi3_lt⟩
    have hi3_eq' : (dbgList M₂)[i3] = mk4mer 'A' 'T' 'A' 'T' := hi3_eq
    have hi13 : i1 ≠ i3 := by
      intro h; subst h; exact absurd (hi1_eq.symm.trans hi3_eq') (by decide)
    have hi23 : i2 ≠ i3 := by
      intro h; subst h; exact absurd (hi2_eq.symm.trans hi3_eq') (by decide)
    have huniv_fin : ({i1, i2, i3} : Finset (Fin (dbgList M₂).length)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp [hi12, hi13]),
        Finset.card_insert_of_notMem (by simp [hi23]), Finset.card_singleton,
        Fintype.card_fin, length_dbgList, hM₂]
      decide
    let e_TATA₁ : DBGArrow M₂ uTAT uATA :=
      ⟨i1, by change kmerPrefix (dbgList M₂)[i1] = vTAT; rw [hi1_eq]; rfl,
        by change kmerSuffix (dbgList M₂)[i1] = vATA; rw [hi1_eq]; rfl⟩
    let e_TATA₂ : DBGArrow M₂ uTAT uATA :=
      ⟨i2, by change kmerPrefix (dbgList M₂)[i2] = vTAT; rw [hi2_eq]; rfl,
        by change kmerSuffix (dbgList M₂)[i2] = vATA; rw [hi2_eq]; rfl⟩
    let e_ATAT : DBGArrow M₂ uATA uTAT :=
      ⟨i3, by change kmerPrefix (dbgList M₂)[i3] = vATA; rw [hi3_eq']; rfl,
        by change kmerSuffix (dbgList M₂)[i3] = vTAT; rw [hi3_eq']; rfl⟩
    have horig_all : ∀ a : Σ x y, DBGArrow M₂ x y,
        a = ⟨uTAT, uATA, e_TATA₁⟩ ∨ a = ⟨uTAT, uATA, e_TATA₂⟩ ∨ a = ⟨uATA, uTAT, e_ATAT⟩ := by
      intro ⟨x, y, e⟩
      have hmem : e.1 ∈ ({i1, i2, i3} : Finset (Fin (dbgList M₂).length)) := by
        rw [huniv_fin]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hstep : ∀ {x' y' : DBGVertex M₂} (e' : DBGArrow M₂ x' y'),
          e.1 = e'.1 → (⟨x, y, e⟩ : Σ u v, DBGArrow M₂ u v) = ⟨x', y', e'⟩ := by
        intro x' y' e' heq
        have hx : x = x' := Subtype.ext (e.2.1.symm.trans
          ((congrArg (fun j ↦ kmerPrefix (dbgList M₂)[j]) heq).trans e'.2.1))
        have hy : y = y' := Subtype.ext (e.2.2.symm.trans
          ((congrArg (fun j ↦ kmerSuffix (dbgList M₂)[j]) heq).trans e'.2.2))
        subst hx; subst hy
        exact congrArg
          (fun z : DBGArrow M₂ x y ↦ (⟨x, y, z⟩ : Σ u v, DBGArrow M₂ u v))
          (Subtype.ext heq)
      rcases hmem with h | h | h
      · left; exact hstep e_TATA₁ h
      · right; left; exact hstep e_TATA₂ h
      · right; right; exact hstep e_ATAT h
    let p₂ : TauCeti.ArrowWalk (EulerizedArrow (DBGArrow M₂)) uTAT uTAT :=
      ((((TauCeti.ArrowWalk.nil uTAT).cons (.inl e_TATA₁)).cons (.inl e_ATAT)).cons
        (.inl e_TATA₂)).cons (.inr e_art)
    have hp₂_trail : IsEulerianTrail (EulerizedArrow (DBGArrow M₂)) p₂ := by
      refine ⟨?_, ?_⟩
      · refine List.Nodup.of_map
          (fun a : Σ x y, EulerizedArrow (DBGArrow M₂) x y ↦
            match a.2.2 with | .inl e => some e.1 | .inr _ => none) ?_
        simp only [p₂, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
          List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, reduceCtorEq, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hi13, hi12⟩, hi23.symm⟩
      · rintro ⟨x, y, e | e⟩
        · rcases horig_all ⟨x, y, e⟩ with h | h | h <;>
            have h' := congrArg
              (fun s : Σ u v, DBGArrow M₂ u v ↦
                (⟨s.1, s.2.1, .inl s.2.2⟩ : Σ u v, EulerizedArrow (DBGArrow M₂) u v)) h <;>
            rw [h'] <;>
            simp [p₂, TauCeti.ArrowWalk.arrows_cons]
        · have h' := congrArg
            (fun s : Σ u v, AddedArrow (DBGArrow M₂) u v ↦
              (⟨s.1, s.2.1, .inr s.2.2⟩ : Σ u v, EulerizedArrow (DBGArrow M₂) u v))
            (hart_all ⟨x, y, e⟩)
          rw [h']
          simp [p₂, TauCeti.ArrowWalk.arrows_cons]
    have hp₂_verts : p₂.vertices.map Subtype.val = tour₂ := by
      simp only [p₂, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
        List.concat_eq_append, List.map_append, List.map_cons, List.map_nil]
      rfl
    exact ⟨uTAT, rfl, p₂, hp₂_trail, hp₂_verts⟩

end Algorithm3SourceDiscrepancies

end Papers.arxiv_2510_22404
