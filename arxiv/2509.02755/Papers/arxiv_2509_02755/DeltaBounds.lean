module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beers, Gillian Grindstaff, "Intrinsic
   Bottleneck Distance for Merge Trees", arXiv:2509.02755, https://arxiv.org/abs/2509.02755.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.MergeTree.BottleneckStability
public import Papers.arxiv_2509_02755.LocalSetup

/-!
# Section 3 Bottleneck Closeness, Auxiliary Branch Points, and LCA Bounds

This module proves the bottleneck-distance closeness bounds, the auxiliary branch-point
optimization problem on unmatched target leaves, and the least-common-ancestor height distortion
bounds for critically separated interleaved merge trees, proved under standard Lean axioms.

1. Optimal partial matchings between `T.elderBarcode` and `T'.elderBarcode` match every bar of
   `T`, bound unmatched persistence on `extraIdx` by `2 * δ`, bound aligned leaf and Elder Rule
   death height differences by `δ`, and ensure `> 2 * ε` persistence on matched positive indices.
2. Each `j ∈ extraIdx` admits a unique height-minimizing common ancestor `pPoint` with an earlier
   matched leaf `sigmaIdx i < j`, which is a branch point within `2 * δ` above `ord' j` whose
   least descendant leaf index has a unique preimage `wIdx` under `sigmaIdx`.
3. Every pair of source leaves `ord i, ord j` satisfies `|T (lca) - T' (lca (sigmaIdx))| ≤ δ`.

## Main declarations

- `Papers.arxiv_2509_02755.bottleneckRealDist_le_of_isInterleaving`,
  `Papers.arxiv_2509_02755.sigmaIdx_pos`,
  `Papers.arxiv_2509_02755.extra_elderDeath_sub_le_two_mul_bottleneck`,
  `Papers.arxiv_2509_02755.abs_sigmaLeaf_sub_le_bottleneck`,
  `Papers.arxiv_2509_02755.two_mul_lt_elderDeath_sigmaIdx_sub`,
  `Papers.arxiv_2509_02755.abs_elderDeath_sigmaIdx_sub_le_bottleneck`,
  `Papers.arxiv_2509_02755.lem_deltaclose`.
- `Papers.arxiv_2509_02755.existsUnique_pPoint`, `Papers.arxiv_2509_02755.pPoint`,
  `Papers.arxiv_2509_02755.pPoint_eq_iff`, `Papers.arxiv_2509_02755.le_pPoint`,
  `Papers.arxiv_2509_02755.pPoint_le_of_le`,
  `Papers.arxiv_2509_02755.exists_sigmaIdx_lt_pPoint_eq_lca`,
  `Papers.arxiv_2509_02755.isBranchPoint_pPoint`,
  `Papers.arxiv_2509_02755.pPoint_sub_le_two_mul_bottleneck`,
  `Papers.arxiv_2509_02755.existsUnique_wIdx`, `Papers.arxiv_2509_02755.wIdx`,
  `Papers.arxiv_2509_02755.wIdx_eq_iff`,
  `Papers.arxiv_2509_02755.ord_sigmaIdx_wIdx_le_pPoint`,
  `Papers.arxiv_2509_02755.sigmaIdx_wIdx_le_of_le_pPoint`,
  `Papers.arxiv_2509_02755.sigmaIdx_wIdx_lt`,
  `Papers.arxiv_2509_02755.toFun_sigmaIdx_wIdx_le`,
  `Papers.arxiv_2509_02755.pPoint_le_pPoint_of_le`,
  `Papers.arxiv_2509_02755.pPoint_eq_of_le_of_le`,
  `Papers.arxiv_2509_02755.wIdx_eq_of_pPoint_eq`, `Papers.arxiv_2509_02755.lem_plemma`.
- `Papers.arxiv_2509_02755.lem_lca`,
  `Papers.arxiv_2509_02755.abs_lca_sub_lca_sigmaIdx_le_bottleneck`.

## Source correspondence

- David Beers and Gillian Grindstaff, *Intrinsic Bottleneck Distance for Merge Trees*,
  `arXiv:2509.02755` (`main.tex`, Section 3, lines 461–625):
  Elder Rule barcode setup (lines 461–471), `\label{lem:deltaclose}` (Lemma 11, lines 473–535),
  `\label{lem:plemma}` (Lemma 12, lines 537–569), and `\label{lem:lca}` (Lemma 13, lines 573–625).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02755

open AlgebraicTopology
open ExtendedPersistence
open scoped ENNReal

/-! ### 1. Bottleneck Closeness of Aligned Leaves and Elder Rule Branch Points -/

section DeltaClose

variable {V V' : Type*} [Fintype V] [Fintype V']
  {T : MergeTree V} {T' : MergeTree V'} {ε : ℝ} {α : C(T, T')} {β : C(T', T)}

/-- Under an `ε`-interleaving from `T` to `T'`, the real bottleneck distance between their Elder
Rule barcodes is at most `ε`. -/
theorem bottleneckRealDist_le_of_isInterleaving (hInt : T.IsInterleaving T' ε α β) :
    bottleneckRealDist T.elderBarcode T'.elderBarcode ≤ ε :=
  (T.bottleneckRealDist_le_interleavingDist T').trans (T.interleavingDist_le hInt)

/-- Every positive source leaf index `0 < i.val` maps under `sigmaIdx` to a positive target leaf
index `0 < (sigmaIdx hε hInt i).val`. -/
theorem sigmaIdx_pos (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i : Fin T.leaves.card} (hi : 0 < i.val) : 0 < (sigmaIdx hε hInt i).val := by
  have hσ := sigmaIdx_strictMono hε hInt (show (⟨0, T.one_le_leaves_card⟩ : Fin _) < i from hi)
  rwa [Fin.lt_def, sigmaIdx_zero hε hInt] at hσ

private lemma exists_optimal_matching (T : MergeTree V) (T' : MergeTree V') :
    ∃ M : PartialMatching T.elderBarcode T'.elderBarcode,
      M.cost = ENNReal.ofReal (bottleneckRealDist T.elderBarcode T'.elderBarcode) := by
  obtain ⟨M, hM⟩ := exists_partialMatching_cost_eq T.elderBarcode T'.elderBarcode
  exact ⟨M, hM.trans (ofReal_bottleneckRealDist
    (T.elderBarcode_infiniteCount.trans T'.elderBarcode_infiniteCount.symm)).symm⟩

private lemma pairs_map_fst_eq (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {M : PartialMatching T.elderBarcode T'.elderBarcode}
    (hM : M.cost = ENNReal.ofReal (bottleneckRealDist T.elderBarcode T'.elderBarcode)) :
    M.pairs.map Prod.fst = T.elderBarcode := by
  let ord := alignedSourceOrder hε hInt
  have hunm : M.unmatchedLeft = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun I hI ↦ by
    have hImem : I ∈ T.elderBarcodeWith ord := T.elderBarcode_eq_elderBarcodeWith ord ▸
      M.fst_add_unmatchedLeft ▸ Multiset.mem_add.mpr (Or.inr hI)
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (T.elderBarcodeWith_def ord ▸ hImem)
    have hlt : ENNReal.ofReal (bottleneckRealDist T.elderBarcode T'.elderBarcode) <
        (T.elderInterval ord i).diagCost := by
      by_cases hi : 0 < i.val
      · rw [T.elderInterval_of_pos ord hi,
          BarcodeInterval.diagCost_of_death_eq_coe (BarcodeInterval.ofFinite_death _ _ _),
          BarcodeInterval.ofFinite_birth]
        have hgap := four_mul_lt_elderDeath_sub hε ord i hi
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hε.pos])).mpr
          (by linarith [bottleneckRealDist_le_of_isInterleaving hInt, hε.pos])
      · rw [T.elderInterval_of_eq_zero ord (Nat.eq_zero_of_not_pos hi),
          BarcodeInterval.diagCost_of_death_eq_top (BarcodeInterval.ofInfinite_death _)]
        exact ENNReal.ofReal_lt_top
    exact (not_lt_of_ge (hM ▸ M.diagCost_left_le_cost hI)) hlt
  simpa [hunm] using M.fst_add_unmatchedLeft

private lemma abs_sigmaLeaf_zero_sub_le_bottleneck (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) :
    |T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt ⟨0, T.one_le_leaves_card⟩)) -
        T (alignedSourceOrder hε hInt ⟨0, T.one_le_leaves_card⟩)| ≤
      bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  let ord := alignedSourceOrder hε hInt; let ord' := alignedTargetOrder hε hInt
  let z₀ : Fin T.leaves.card := ⟨0, T.one_le_leaves_card⟩
  obtain ⟨M, hM⟩ := exists_optimal_matching T T'
  have hI₀_mem : T.elderInterval ord z₀ ∈ M.pairs.map Prod.fst := by
    rw [pairs_map_fst_eq hε hInt hM, T.elderBarcode_eq_elderBarcodeWith ord,
      T.elderBarcodeWith_def]; exact Multiset.mem_map.mpr ⟨z₀, Finset.mem_univ z₀, rfl⟩
  obtain ⟨⟨I₀, J⟩, hp, hI₀_eq⟩ := Multiset.mem_map.mp hI₀_mem; dsimp only at hI₀_eq
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp (T'.elderBarcodeWith_def ord' ▸
    T'.elderBarcode_eq_elderBarcodeWith ord' ▸
    Multiset.mem_of_le M.snd_le (Multiset.mem_map.mpr ⟨(I₀, J), hp, rfl⟩))
  have hdist : intervalDist (T.elderInterval ord z₀) (T'.elderInterval ord' j) ≤
      ENNReal.ofReal (bottleneckRealDist T.elderBarcode T'.elderBarcode) :=
    hI₀_eq ▸ hM ▸ M.intervalDist_le_cost hp
  have hI₀_top : (T.elderInterval ord z₀).death = ⊤ :=
    (T.elderInterval_death_eq_top_iff ord z₀).mpr rfl
  have hJ_top : (T'.elderInterval ord' j).death = ⊤ := by
    by_contra hnot
    rw [intervalDist_eq_top_iff.mpr ⟨fun _ ↦ hnot, fun _ ↦ hI₀_top⟩] at hdist
    exact ENNReal.ofReal_lt_top.not_ge hdist
  obtain rfl : j = ⟨0, T'.one_le_leaves_card⟩ :=
    Fin.ext ((T'.elderInterval_death_eq_top_iff ord' j).mp hJ_top)
  rw [intervalDist_top_top hI₀_top hJ_top, T.elderInterval_of_eq_zero ord rfl,
    T'.elderInterval_of_eq_zero ord' rfl, BarcodeInterval.ofInfinite_birth,
    BarcodeInterval.ofInfinite_birth] at hdist
  rw [sigmaIdx_zero_eq hε hInt, abs_sub_comm]
  exact (ENNReal.ofReal_le_ofReal_iff (bottleneckRealDist_nonneg _ _)).mp hdist

private lemma exists_source_of_mem_pairs_snd (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {M : PartialMatching T.elderBarcode T'.elderBarcode}
    (hM : M.cost = ENNReal.ofReal (bottleneckRealDist T.elderBarcode T'.elderBarcode))
    {j : Fin T'.leaves.card} (hj_pos : 0 < j.val)
    (hmem : T'.elderInterval (alignedTargetOrder hε hInt) j ∈ M.pairs.map Prod.snd) :
    ∃ (k : Fin T.leaves.card) (hk : 0 < k.val),
      |T (alignedSourceOrder hε hInt k) - T' (alignedTargetOrder hε hInt j)| ≤
        bottleneckRealDist T.elderBarcode T'.elderBarcode ∧
      |T (T.elderDeath (alignedSourceOrder hε hInt) k hk) -
          T' (T'.elderDeath (alignedTargetOrder hε hInt) j hj_pos)| ≤
        bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  let ord := alignedSourceOrder hε hInt; let ord' := alignedTargetOrder hε hInt
  obtain ⟨⟨I, J⟩, hp, hJ_eq⟩ := Multiset.mem_map.mp hmem; dsimp only at hJ_eq
  obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp (T.elderBarcodeWith_def ord ▸
    T.elderBarcode_eq_elderBarcodeWith ord ▸ pairs_map_fst_eq hε hInt hM ▸
    Multiset.mem_map.mpr ⟨(I, J), hp, rfl⟩)
  have hdist : intervalDist (T.elderInterval ord k) (T'.elderInterval ord' j) ≤
      ENNReal.ofReal (bottleneckRealDist T.elderBarcode T'.elderBarcode) :=
    hJ_eq ▸ hM ▸ M.intervalDist_le_cost hp
  have hJ_fin : (T'.elderInterval ord' j).death =
      (T' (T'.elderDeath ord' j hj_pos) : WithTop ℝ) := by
    rw [T'.elderInterval_of_pos ord' hj_pos, BarcodeInterval.ofFinite_death]
  have hk : 0 < k.val := by
    by_contra hnot
    have hI_top := (T.elderInterval_death_eq_top_iff ord k).mpr (Nat.eq_zero_of_not_pos hnot)
    rw [intervalDist_top_coe hI_top hJ_fin] at hdist; exact ENNReal.ofReal_lt_top.not_ge hdist
  have hI_fin : (T.elderInterval ord k).death = (T (T.elderDeath ord k hk) : WithTop ℝ) := by
    rw [T.elderInterval_of_pos ord hk, BarcodeInterval.ofFinite_death]
  rw [intervalDist_coe_coe hI_fin hJ_fin, T.elderInterval_of_pos ord hk,
    T'.elderInterval_of_pos ord' hj_pos, BarcodeInterval.ofFinite_birth,
    BarcodeInterval.ofFinite_birth] at hdist
  have hmax := (ENNReal.ofReal_le_ofReal_iff (bottleneckRealDist_nonneg _ _)).mp hdist
  exact ⟨k, hk, (le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩

private lemma notMem_pairs_snd_of_mem_extraIdx (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {M : PartialMatching T.elderBarcode T'.elderBarcode}
    (hM : M.cost = ENNReal.ofReal (bottleneckRealDist T.elderBarcode T'.elderBarcode))
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    T'.elderInterval (alignedTargetOrder hε hInt) j ∉ M.pairs.map Prod.snd := fun hmem ↦ by
  obtain ⟨i, hi, hbirth, hdeath⟩ :=
    exists_source_of_mem_pairs_snd hε hInt hM (pos_of_mem_extraIdx hε hInt hj) hmem
  linarith [(abs_le.mp hbirth).1, (abs_le.mp hbirth).2, (abs_le.mp hdeath).1,
    (abs_le.mp hdeath).2, four_mul_lt_elderDeath_sub hε (alignedSourceOrder hε hInt) i hi,
    extra_elderDeath_sub_le hε hInt hj, bottleneckRealDist_le_of_isInterleaving hInt]

/-- Every unmatched index `j ∈ extraIdx` has Elder Rule persistence at most `2 * δ`. -/
theorem extra_elderDeath_sub_le_two_mul_bottleneck (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    T' (T'.elderDeath (alignedTargetOrder hε hInt) j (pos_of_mem_extraIdx hε hInt hj)) -
      T' (alignedTargetOrder hε hInt j) ≤
      2 * bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  classical
  let ord' := alignedTargetOrder hε hInt; let hj_pos := pos_of_mem_extraIdx hε hInt hj
  obtain ⟨M, hM⟩ := exists_optimal_matching T T'
  have hJ_B' : T'.elderInterval ord' j ∈ T'.elderBarcode := by
    rw [T'.elderBarcode_eq_elderBarcodeWith ord', T'.elderBarcodeWith_def]
    exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hdiag := M.diagCost_right_le_cost
    ((Multiset.mem_add.mp (M.snd_add_unmatchedRight.symm ▸ hJ_B')).resolve_left
      (notMem_pairs_snd_of_mem_extraIdx hε hInt hM hj))
  rw [hM, T'.elderInterval_of_pos ord' hj_pos,
    BarcodeInterval.diagCost_of_death_eq_coe (BarcodeInterval.ofFinite_death _ _ _),
    BarcodeInterval.ofFinite_birth] at hdiag
  linarith [(ENNReal.ofReal_le_ofReal_iff (bottleneckRealDist_nonneg _ _)).mp hdiag]

private lemma exists_matched_source_of_pos (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {i : Fin T.leaves.card} (hi : 0 < i.val) :
    ∃ (k : Fin T.leaves.card) (hk : 0 < k.val),
      |T (alignedSourceOrder hε hInt k) -
          T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt i))| ≤
        bottleneckRealDist T.elderBarcode T'.elderBarcode ∧
      |T (T.elderDeath (alignedSourceOrder hε hInt) k hk) -
          T' (T'.elderDeath (alignedTargetOrder hε hInt) (sigmaIdx hε hInt i)
            (sigmaIdx_pos hε hInt hi))| ≤
        bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  classical
  let ord' := alignedTargetOrder hε hInt
  let B'_σ := (Finset.univ : Finset (Fin T.leaves.card)).val.map
    (fun s ↦ T'.elderInterval ord' (sigmaIdx hε hInt s))
  let B'_E := (extraIdx hε hInt).val.map (T'.elderInterval ord')
  have huniv : (Finset.univ : Finset (Fin T'.leaves.card)).val =
      (Finset.univ : Finset (Fin T.leaves.card)).val.map (sigmaIdx hε hInt) +
        (extraIdx hε hInt).val := by
    ext j
    rw [Multiset.count_add, Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_univ j)]
    by_cases hj : j ∈ extraIdx hε hInt
    · have hnot : j ∉ (Finset.univ : Finset (Fin T.leaves.card)).val.map (sigmaIdx hε hInt) := by
        rw [Multiset.mem_map]; rintro ⟨s, _, rfl⟩; exact (mem_extraIdx_iff hε hInt).mp hj s rfl
      rw [Multiset.count_eq_zero_of_notMem hnot,
        Multiset.count_eq_one_of_mem (Finset.nodup _) hj, zero_add]
    · obtain ⟨s, rfl⟩ := (not_mem_extraIdx_iff hε hInt).mp hj
      rw [Multiset.count_eq_zero_of_notMem hj, add_zero,
        Multiset.count_map_eq_count' _ _ (sigmaIdx_injective hε hInt),
        Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_univ s)]
  obtain ⟨M, hM⟩ := exists_optimal_matching T T'
  have hsum : M.pairs.map Prod.snd + M.unmatchedRight = B'_σ + B'_E := by
    rw [M.snd_add_unmatchedRight, T'.elderBarcode_eq_elderBarcodeWith ord',
      T'.elderBarcodeWith_def, huniv, Multiset.map_add, Multiset.map_map]; rfl
  have hsnd_le : M.pairs.map Prod.snd ≤ B'_σ := Multiset.le_iff_count.mpr fun K ↦ by
    by_cases hK : K ∈ B'_E
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hK
      rw [Multiset.count_eq_zero_of_notMem
        (notMem_pairs_snd_of_mem_extraIdx hε hInt hM (Finset.mem_def.mpr hj))]
      exact Nat.zero_le _
    · have hc := congrArg (Multiset.count K) hsum
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero_of_notMem hK] at hc
      omega
  have hcard_eq : (M.pairs.map Prod.snd).card = B'_σ.card := by
    rw [Multiset.card_map, ← Multiset.card_map Prod.fst, pairs_map_fst_eq hε hInt hM,
      T.elderBarcode_card]; simp [B'_σ]
  have hadd : M.pairs.map Prod.snd + (B'_σ - M.pairs.map Prod.snd) = B'_σ := by
    rw [add_comm]; exact Multiset.sub_add_cancel hsnd_le
  have hsub_zero : (B'_σ - M.pairs.map Prod.snd).card = 0 := by
    have hc := congrArg Multiset.card hadd; rw [Multiset.card_add, hcard_eq] at hc; omega
  have hsnd_eq : M.pairs.map Prod.snd = B'_σ := by
    rwa [Multiset.card_eq_zero.mp hsub_zero, add_zero] at hadd
  refine exists_source_of_mem_pairs_snd hε hInt hM (sigmaIdx_pos hε hInt hi) ?_
  rw [hsnd_eq]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- For every source leaf index `i`, the heights of `alignedSourceOrder i` and its matched leaf
`alignedTargetOrder (sigmaIdx i)` differ by at most the Elder Rule bottleneck distance `δ`. -/
theorem abs_sigmaLeaf_sub_le_bottleneck (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) (i : Fin T.leaves.card) :
    |T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt i)) -
        T (alignedSourceOrder hε hInt i)| ≤
      bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  let ord := alignedSourceOrder hε hInt; let ord' := alignedTargetOrder hε hInt
  by_cases hi : 0 < i.val
  · obtain ⟨k, _, hbirth, _⟩ := exists_matched_source_of_pos hε hInt hi
    have hε_leaf : |T' (ord' (sigmaIdx hε hInt i)) - T (ord i)| ≤ ε := by
      rw [alignedTargetOrder_sigmaIdx]
      exact abs_toFun_sigmaLeaf_sub_le hε hInt (ord.mem_leaves i)
    have hki_eq : T (ord k) = T (ord i) := by
      by_contra hne
      linarith [four_mul_lt_abs_toFun_sub_of_isLeaf hε (ord.isLeaf k) (ord.isLeaf i) hne,
        abs_sub_le (T (ord k)) (T' (ord' (sigmaIdx hε hInt i))) (T (ord i)),
        bottleneckRealDist_le_of_isInterleaving hInt, hε.pos]
    rwa [hki_eq, abs_sub_comm] at hbirth
  · obtain rfl : i = ⟨0, T.one_le_leaves_card⟩ := Fin.ext (Nat.eq_zero_of_not_pos hi)
    exact abs_sigmaLeaf_zero_sub_le_bottleneck hε hInt

/-- Every matched non-initial target leaf `sigmaIdx i` (`0 < i.val`) has Elder Rule persistence
strictly exceeding `2 * ε`. -/
theorem two_mul_lt_elderDeath_sigmaIdx_sub (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {i : Fin T.leaves.card} (hi : 0 < i.val) :
    2 * ε < T' (T'.elderDeath (alignedTargetOrder hε hInt) (sigmaIdx hε hInt i)
        (sigmaIdx_pos hε hInt hi)) -
      T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt i)) := by
  obtain ⟨k, hk, hbirth, hdeath⟩ := exists_matched_source_of_pos hε hInt hi
  linarith [(abs_le.mp hbirth).1, (abs_le.mp hbirth).2,
    (abs_le.mp hdeath).1, (abs_le.mp hdeath).2,
    four_mul_lt_elderDeath_sub hε (alignedSourceOrder hε hInt) k hk,
    bottleneckRealDist_le_of_isInterleaving hInt]

/-- For every positive source leaf index `0 < i.val`, the Elder Rule death heights of `ord i` and
`ord' (sigmaIdx i)` differ by at most the bottleneck distance `δ`. -/
theorem abs_elderDeath_sigmaIdx_sub_le_bottleneck (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {i : Fin T.leaves.card} (hi : 0 < i.val) :
    |T' (T'.elderDeath (alignedTargetOrder hε hInt) (sigmaIdx hε hInt i)
          (sigmaIdx_pos hε hInt hi)) -
        T (T.elderDeath (alignedSourceOrder hε hInt) i hi)| ≤
      bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  let ord := alignedSourceOrder hε hInt; let ord' := alignedTargetOrder hε hInt
  let hσi := sigmaIdx_pos hε hInt hi
  let b_i := T.elderDeath ord i hi; let b'_σi := T'.elderDeath ord' (sigmaIdx hε hInt i) hσi
  have h2ε : 0 ≤ 2 * ε := mul_nonneg zero_le_two hInt.nonneg
  have hlow : T b_i - T' b'_σi ≤ ε := by
    obtain ⟨j, hj_lt, hj_le⟩ := T'.exists_lt_le_elderDeath ord' (sigmaIdx hε hInt i) hσi
    have hgap : 2 * ε < T' b'_σi - T' (ord' j) := by
      linarith [two_mul_lt_elderDeath_sigmaIdx_sub hε hInt hi, ord'.monotone_toFun hj_lt.le]
    have hShift_le : T'.iShift (2 * ε) h2ε (ord' j) ≤ b'_σi :=
      (T'.totalOrder_above (T'.le_iShift (2 * ε) h2ε (ord' j)) hj_le).elim id fun hge ↦ by
        have hTle := T'.monotone_toFun hge; rw [T'.toFun_iShift] at hTle; linarith
    obtain ⟨r, hri, hr_le⟩ : ∃ r < i, ord' (sigmaIdx hε hInt r) ≤ b'_σi := by
      by_cases hjE : j ∈ extraIdx hε hInt
      · obtain ⟨r, hr_lt, _, _, hr_shift⟩ := exists_sigmaIdx_lt_of_mem_extraIdx hε hInt hjE
        exact ⟨r, (sigmaIdx_strictMono hε hInt).lt_iff_lt.mp (hr_lt.trans hj_lt),
          ((T'.le_iShift (2 * ε) h2ε _).trans hr_shift).trans hShift_le⟩
      · obtain ⟨r, rfl⟩ := (not_mem_extraIdx_iff hε hInt).mp hjE
        exact ⟨r, (sigmaIdx_strictMono hε hInt).lt_iff_lt.mp hj_lt, hj_le⟩
    have hlr_β : ord r ≤ β b'_σi := (alignedTargetOrder_sigmaIdx hε hInt r ▸
      le_beta_sigmaLeaf hε hInt (ord.mem_leaves r)).trans (hInt.monotone_bwd hr_le)
    have hli_β : ord i ≤ β b'_σi := (alignedTargetOrder_sigmaIdx hε hInt i ▸
      le_beta_sigmaLeaf hε hInt (ord.mem_leaves i)).trans
      (hInt.monotone_bwd (T'.le_elderDeath ord' (sigmaIdx hε hInt i) hσi))
    have hTbi := T.monotone_toFun (T.elderDeath_le_of_le ord i hi hli_β hri hlr_β)
    rw [hInt.map_toFun_bwd] at hTbi; linarith
  have hhigh : T' b'_σi - T b_i ≤ ε := by
    obtain ⟨j, hji, hj_le⟩ := T.exists_lt_le_elderDeath ord i hi
    have hbp_i : T.IsBranchPoint b_i := T.isBranchPoint_elderDeath ord i hi
    have hα : ∀ s, ord s ≤ b_i → ord' (sigmaIdx hε hInt s) ≤ α b_i := fun s hs ↦ by
      have hβs : β (ord' (sigmaIdx hε hInt s)) ≤ b_i := by
        rw [alignedTargetOrder_sigmaIdx]
        exact (beta_sigmaLeaf_le_iShift hε hInt (ord.mem_leaves s)).trans
          (iShift_two_le_branch_of_le hε (ord.isLeaf s) hbp_i hs)
      exact (T'.le_iShift (2 * ε) h2ε _).trans ((hInt.fwd_bwd _).symm ▸ hInt.monotone_fwd hβs)
    have hTb' := T'.monotone_toFun (T'.elderDeath_le_of_le ord' (sigmaIdx hε hInt i) hσi
      (hα i (T.le_elderDeath ord i hi)) (sigmaIdx_strictMono hε hInt hji) (hα j hj_le))
    rw [hInt.map_toFun_fwd] at hTb'; linarith
  have hε_death : |T' b'_σi - T b_i| ≤ ε := abs_le.mpr ⟨by linarith, hhigh⟩
  obtain ⟨k, hk, _, hdeath⟩ := exists_matched_source_of_pos hε hInt hi
  have hbk_eq : T (T.elderDeath ord k hk) = T b_i := by
    by_contra hne
    linarith [hε.sep (T.toFun_elderDeath_mem_criticalValues ord k hk)
      (T.toFun_elderDeath_mem_criticalValues ord i hi) hne,
      abs_sub_le (T (T.elderDeath ord k hk)) (T' b'_σi) (T b_i), hε_death,
      bottleneckRealDist_le_of_isInterleaving hInt, hε.pos]
  rwa [hbk_eq, abs_sub_comm] at hdeath

/-- Bundled bottleneck-closeness theorem for aligned leaves, aligned Elder Rule death branch
points, matched persistence gaps, and unmatched persistence bounds. -/
theorem lem_deltaclose (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β) :
    (∀ (i : Fin T.leaves.card) (hi : 0 < i.val),
      |T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt i)) -
          T (alignedSourceOrder hε hInt i)| ≤
        bottleneckRealDist T.elderBarcode T'.elderBarcode ∧
      |T' (T'.elderDeath (alignedTargetOrder hε hInt) (sigmaIdx hε hInt i)
            (sigmaIdx_pos hε hInt hi)) -
          T (T.elderDeath (alignedSourceOrder hε hInt) i hi)| ≤
        bottleneckRealDist T.elderBarcode T'.elderBarcode ∧
      2 * ε < T' (T'.elderDeath (alignedTargetOrder hε hInt) (sigmaIdx hε hInt i)
          (sigmaIdx_pos hε hInt hi)) -
        T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt i))) ∧
    (∀ (j : Fin T'.leaves.card) (hj : j ∈ extraIdx hε hInt),
      T' (T'.elderDeath (alignedTargetOrder hε hInt) j (pos_of_mem_extraIdx hε hInt hj)) -
        T' (alignedTargetOrder hε hInt j) ≤
        2 * bottleneckRealDist T.elderBarcode T'.elderBarcode) :=
  ⟨fun i hi ↦ ⟨abs_sigmaLeaf_sub_le_bottleneck hε hInt i,
      abs_elderDeath_sigmaIdx_sub_le_bottleneck hε hInt hi,
      two_mul_lt_elderDeath_sigmaIdx_sub hε hInt hi⟩,
    fun _ hj ↦ extra_elderDeath_sub_le_two_mul_bottleneck hε hInt hj⟩

end DeltaClose

/-! ### 2. Auxiliary Branch Points (`pPoint`) and Minimal Matched Descendants (`wIdx`) -/

section PPoint

variable {V V' : Type*} [Fintype V] [Fintype V']
  {T : MergeTree V} {T' : MergeTree V'} {ε : ℝ} {α : C(T, T')} {β : C(T', T)}

/-- For each unmatched leaf index `j ∈ extraIdx`, there is a unique height-minimizing common
ancestor in `T'` of `alignedTargetOrder j` and an earlier matched leaf `alignedTargetOrder
(sigmaIdx i)` with `sigmaIdx i < j`. -/
theorem existsUnique_pPoint (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    ∃! p : T',
      (alignedTargetOrder hε hInt j ≤ p ∧ ∃ i : Fin T.leaves.card,
        sigmaIdx hε hInt i < j ∧ alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ p) ∧
      ∀ x : T', alignedTargetOrder hε hInt j ≤ x →
        (∃ i : Fin T.leaves.card,
          sigmaIdx hε hInt i < j ∧ alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ x) →
        T' p ≤ T' x := by
  classical
  let ord' := alignedTargetOrder hε hInt
  let S : Finset (Fin T.leaves.card) := Finset.univ.filter fun i ↦ sigmaIdx hε hInt i < j
  have hS_ne : S.Nonempty := by
    refine ⟨⟨0, T.one_le_leaves_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Fin.lt_def, sigmaIdx_zero hε hInt]; exact pos_of_mem_extraIdx hε hInt hj
  let cand : Finset T' := S.image fun i ↦ T'.lca (ord' j) (ord' (sigmaIdx hε hInt i))
  obtain ⟨p, hp_mem, hp_min⟩ := cand.exists_min_image T' (hS_ne.image _)
  obtain ⟨i₀, hi₀_S, rfl⟩ := Finset.mem_image.mp hp_mem
  have hle_all : ∀ (x : T') (i : Fin T.leaves.card), ord' j ≤ x → sigmaIdx hε hInt i < j →
      ord' (sigmaIdx hε hInt i) ≤ x → T'.lca (ord' j) (ord' (sigmaIdx hε hInt i₀)) ≤ x :=
    fun x i hjx hi_lt hix ↦ by
      have hc : T'.lca (ord' j) (ord' (sigmaIdx hε hInt i)) ∈ cand :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩, rfl⟩
      have hle_c := (T'.totalOrder_above (T'.le_lca_left _ _) (T'.le_lca_left _ _)).elim id
        fun hge ↦ (eq_of_le_of_not_lt hge fun hlt ↦
          not_lt_of_ge (hp_min _ hc) (T'.strictMono_of_le hlt)).ge
      exact hle_c.trans (T'.lca_le hjx hix)
  have hp_feas : ord' j ≤ T'.lca (ord' j) (ord' (sigmaIdx hε hInt i₀)) ∧
      ∃ i, sigmaIdx hε hInt i < j ∧
        ord' (sigmaIdx hε hInt i) ≤ T'.lca (ord' j) (ord' (sigmaIdx hε hInt i₀)) :=
    ⟨T'.le_lca_left _ _, i₀, (Finset.mem_filter.mp hi₀_S).2, T'.le_lca_right _ _⟩
  refine ⟨_, ⟨hp_feas, fun x hjx ⟨i, hi_lt, hix⟩ ↦ T'.monotone_toFun (hle_all x i hjx hi_lt hix)⟩,
    fun p' ⟨⟨hjp', i, hi_lt, hip'⟩, hp'_min⟩ ↦ ?_⟩
  exact (eq_of_le_of_not_lt (hle_all p' i hjp' hi_lt hip') fun hlt ↦
    not_lt_of_ge (hp'_min _ hp_feas.1 hp_feas.2) (T'.strictMono_of_le hlt)).symm

/-- Auxiliary merge point `p'_j` of an unmatched target leaf `j ∈ extraIdx`: the unique
height-minimizing common ancestor of `alignedTargetOrder j` and an earlier matched leaf
`alignedTargetOrder (sigmaIdx i)` (`sigmaIdx i < j`). -/
noncomputable def pPoint (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) : T' :=
  (existsUnique_pPoint hε hInt hj).choose

lemma pPoint_def (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    pPoint hε hInt hj = (existsUnique_pPoint hε hInt hj).choose := by rfl

/-- Defining optimization characterization of `pPoint hε hInt hj`. -/
@[simp] theorem pPoint_eq_iff (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) {p : T'} :
    pPoint hε hInt hj = p ↔
      (alignedTargetOrder hε hInt j ≤ p ∧ ∃ i : Fin T.leaves.card,
        sigmaIdx hε hInt i < j ∧ alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ p) ∧
      ∀ x : T', alignedTargetOrder hε hInt j ≤ x →
        (∃ i : Fin T.leaves.card,
          sigmaIdx hε hInt i < j ∧ alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ x) →
        T' p ≤ T' x :=
  ⟨by rintro rfl; exact (existsUnique_pPoint hε hInt hj).choose_spec.1,
    fun hp ↦ ((existsUnique_pPoint hε hInt hj).choose_spec.2 p hp).symm⟩

/-- The unmatched leaf `alignedTargetOrder j` precedes `pPoint hε hInt hj`. -/
theorem le_pPoint (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    alignedTargetOrder hε hInt j ≤ pPoint hε hInt hj :=
  (existsUnique_pPoint hε hInt hj).choose_spec.1.1.1

/-- Ancestor minimality of `pPoint`: whenever `ord' j ≤ x` and `ord' (sigmaIdx i) ≤ x` with
`sigmaIdx i < j`, we have `pPoint hε hInt hj ≤ x`. -/
theorem pPoint_le_of_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) {x : T'}
    (hjx : alignedTargetOrder hε hInt j ≤ x) {i : Fin T.leaves.card}
    (hi_lt : sigmaIdx hε hInt i < j)
    (hix : alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ x) :
    pPoint hε hInt hj ≤ x :=
  (T'.totalOrder_above (le_pPoint hε hInt hj) hjx).elim id fun hge ↦
    (eq_of_le_of_not_lt hge fun hlt ↦ not_lt_of_ge
      ((existsUnique_pPoint hε hInt hj).choose_spec.1.2 x hjx ⟨i, hi_lt, hix⟩)
      (T'.strictMono_of_le hlt)).ge

/-- Every `pPoint hε hInt hj` is the least common ancestor of `ord' j` and `ord' (sigmaIdx i)` for
some source index `i` with `sigmaIdx i < j`. -/
theorem exists_sigmaIdx_lt_pPoint_eq_lca (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    ∃ i : Fin T.leaves.card, sigmaIdx hε hInt i < j ∧
      pPoint hε hInt hj = T'.lca (alignedTargetOrder hε hInt j)
        (alignedTargetOrder hε hInt (sigmaIdx hε hInt i)) := by
  obtain ⟨i, hi_lt, hip⟩ := (existsUnique_pPoint hε hInt hj).choose_spec.1.1.2
  exact ⟨i, hi_lt, le_antisymm
    (pPoint_le_of_le hε hInt hj (T'.le_lca_left _ _) hi_lt (T'.le_lca_right _ _))
    (T'.lca_le (le_pPoint hε hInt hj) hip)⟩

/-- Every `pPoint hε hInt hj` is a branch point of `T'`. -/
@[simp] theorem isBranchPoint_pPoint (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    T'.IsBranchPoint (pPoint hε hInt hj) := by
  let ord' := alignedTargetOrder hε hInt
  obtain ⟨i, hi_lt, heq⟩ := exists_sigmaIdx_lt_pPoint_eq_lca hε hInt hj
  rw [T'.isBranchPoint_def]
  exact ⟨ord' j, ord' (sigmaIdx hε hInt i), ord'.isLeaf j, ord'.isLeaf _,
    fun h ↦ hi_lt.ne (ord'.apply_injective h).symm, heq⟩

/-- Height bound `T' (pPoint hε hInt hj) - T' (ord' j) ≤ 2 * δ` for every `j ∈ extraIdx`. -/
theorem pPoint_sub_le_two_mul_bottleneck (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    T' (pPoint hε hInt hj) - T' (alignedTargetOrder hε hInt j) ≤
      2 * bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  classical
  let ord' := alignedTargetOrder hε hInt
  suffices ∀ (n : ℕ) (k : Fin T'.leaves.card) (hk : k ∈ extraIdx hε hInt), k.val = n →
      T' (pPoint hε hInt hk) - T' (ord' k) ≤
        2 * bottleneckRealDist T.elderBarcode T'.elderBarcode from this j.val j hj rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hk hkn; subst hkn
    let hk_pos := pos_of_mem_extraIdx hε hInt hk; let b'_k := T'.elderDeath ord' k hk_pos
    let A : Finset (Fin T'.leaves.card) := Finset.univ.filter fun r ↦ ord' r ≤ b'_k
    have hA_ne : A.Nonempty :=
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, T'.le_elderDeath ord' k hk_pos⟩⟩
    let a : Fin T'.leaves.card := A.min' hA_ne
    have ha_le : ord' a ≤ b'_k := (Finset.mem_filter.mp (A.min'_mem hA_ne)).2
    have ha_lt : a < k := by
      obtain ⟨r, hrk, hr_le⟩ := T'.exists_lt_le_elderDeath ord' k hk_pos
      exact (A.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_le⟩)).trans_lt hrk
    by_cases ha : a ∈ extraIdx hε hInt
    · let ha_pos := pos_of_mem_extraIdx hε hInt ha; let b'_a := T'.elderDeath ord' a ha_pos
      have hbk_le_ba : b'_k ≤ b'_a :=
        (T'.totalOrder_above ha_le (T'.le_elderDeath ord' a ha_pos)).elim id fun hge ↦ by
          obtain ⟨r, hra, hr_le⟩ := T'.exists_lt_le_elderDeath ord' a ha_pos
          exact absurd hra (not_lt_of_ge
            (A.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_le.trans hge⟩)))
      obtain ⟨i, hia_lt, hp_eq⟩ := exists_sigmaIdx_lt_pPoint_eq_lca hε hInt ha
      have hba_le_pa : b'_a ≤ pPoint hε hInt ha :=
        T'.elderDeath_le_of_le ord' a ha_pos (le_pPoint hε hInt ha) hia_lt
          (hp_eq ▸ T'.le_lca_right _ _)
      have hpk_le_pa : pPoint hε hInt hk ≤ pPoint hε hInt ha :=
        pPoint_le_of_le hε hInt hk
          (((T'.le_elderDeath ord' k hk_pos).trans hbk_le_ba).trans hba_le_pa)
          (hia_lt.trans ha_lt) (hp_eq ▸ T'.le_lca_right _ _)
      linarith [ord'.monotone_toFun ha_lt.le, T'.monotone_toFun hpk_le_pa,
        ih a.val ha_lt a ha rfl]
    · obtain ⟨i, hi_eq⟩ := (not_mem_extraIdx_iff hε hInt).mp ha
      have hpk_le_bk : pPoint hε hInt hk ≤ b'_k :=
        pPoint_le_of_le hε hInt hk (T'.le_elderDeath ord' k hk_pos)
          (hi_eq ▸ ha_lt) (hi_eq.symm ▸ ha_le)
      linarith [T'.monotone_toFun hpk_le_bk,
        extra_elderDeath_sub_le_two_mul_bottleneck hε hInt hk]

/-- For each unmatched leaf index `j ∈ extraIdx`, the least target leaf index whose leaf lies
below `pPoint hε hInt hj` belongs to the image of `sigmaIdx` for a unique source index `d`. -/
theorem existsUnique_wIdx (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    ∃! d : Fin T.leaves.card,
      alignedTargetOrder hε hInt (sigmaIdx hε hInt d) ≤ pPoint hε hInt hj ∧
      ∀ r : Fin T'.leaves.card,
        alignedTargetOrder hε hInt r ≤ pPoint hε hInt hj → sigmaIdx hε hInt d ≤ r := by
  classical
  let ord := alignedSourceOrder hε hInt; let ord' := alignedTargetOrder hε hInt
  let Q : Finset (Fin T'.leaves.card) := Finset.univ.filter fun r ↦ ord' r ≤ pPoint hε hInt hj
  have hQ_ne : Q.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_pPoint hε hInt hj⟩⟩
  let q : Fin T'.leaves.card := Q.min' hQ_ne
  have hq_le : ord' q ≤ pPoint hε hInt hj := (Finset.mem_filter.mp (Q.min'_mem hQ_ne)).2
  have hq_min : ∀ r : Fin T'.leaves.card, ord' r ≤ pPoint hε hInt hj → q ≤ r :=
    fun r hr ↦ Q.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
  have hq_not_extra : q ∉ extraIdx hε hInt := fun hq ↦ by
    obtain ⟨k, _, hkp_eq⟩ := exists_sigmaIdx_lt_pPoint_eq_lca hε hInt hj
    have hk_le : ord' (sigmaIdx hε hInt k) ≤ pPoint hε hInt hj := hkp_eq ▸ T'.le_lca_right _ _
    have hqk : q < sigmaIdx hε hInt k :=
      lt_of_le_of_ne (hq_min _ hk_le) ((mem_extraIdx_iff hε hInt).mp hq k).symm
    have hlk_β : ord k ≤ β (pPoint hε hInt hj) := (alignedTargetOrder_sigmaIdx hε hInt k ▸
      le_beta_sigmaLeaf hε hInt (ord.mem_leaves k)).trans (hInt.monotone_bwd hk_le)
    by_cases hTβ : T (β (pPoint hε hInt hj)) ≤ T (ord k) + 4 * ε
    · obtain ⟨l, hl, hlβq⟩ := T.exists_leaf_le (β (ord' q))
      have hl_eq : ord k = l := eq_of_leaves_le_of_toFun_le_add_four hε (ord.isLeaf k)
        (T.mem_leaves_iff.mp hl) hlk_β (hlβq.trans (hInt.monotone_bwd hq_le)) hTβ
      have hT_le : T' (ord' (sigmaIdx hε hInt k)) ≤ T' (ord' q) := by
        rw [alignedTargetOrder_sigmaIdx]
        have hle_k : ord.toFun k ≤ β (ord' q) := by rw [ord.toFun_eq_coe, hl_eq]; exact hlβq
        exact toFun_sigmaLeaf_le_of_le hε hInt (ord.mem_leaves k) hle_k
      exact lt_asymm hqk (sigmaIdx_lt_of_mem_extraIdx hε hInt hq hT_le)
    · have hk_dist : |T' (ord' (sigmaIdx hε hInt k)) - T (ord k)| ≤ ε := by
        rw [alignedTargetOrder_sigmaIdx]
        exact abs_toFun_sigmaLeaf_sub_le hε hInt (ord.mem_leaves k)
      have hTpq_lt : T' (pPoint hε hInt hq) < T' (pPoint hε hInt hj) := by
        have hTβ_eq := hInt.map_toFun_bwd (pPoint hε hInt hj)
        linarith [hTβ_eq, (abs_le.mp hk_dist).2, ord'.monotone_toFun hqk.le,
          pPoint_sub_le_two_mul_bottleneck hε hInt hq,
          bottleneckRealDist_le_of_isInterleaving hInt]
      have hpq_le_pj : pPoint hε hInt hq ≤ pPoint hε hInt hj :=
        (T'.totalOrder_above (le_pPoint hε hInt hq) hq_le).elim id fun hge ↦
          absurd (T'.monotone_toFun hge) (not_le_of_gt hTpq_lt)
      obtain ⟨d, hdq_lt, hdp_eq⟩ := exists_sigmaIdx_lt_pPoint_eq_lca hε hInt hq
      exact not_lt_of_ge (hq_min _ ((hdp_eq ▸ T'.le_lca_right _ _).trans hpq_le_pj)) hdq_lt
  obtain ⟨d, hd_eq⟩ := (not_mem_extraIdx_iff hε hInt).mp hq_not_extra
  exact ⟨d, ⟨hd_eq.symm ▸ hq_le, fun r hr ↦ hd_eq.symm ▸ hq_min r hr⟩,
    fun d' ⟨hd'_le, hd'_min⟩ ↦ sigmaIdx_injective hε hInt
      (le_antisymm (hd'_min _ (hd_eq.symm ▸ hq_le)) (hd_eq.symm ▸ hq_min _ hd'_le))⟩

/-- Source leaf index `w(j)` of an unmatched target index `j ∈ extraIdx` such that
`sigmaIdx (wIdx hε hInt hj)` is the least leaf index below `pPoint hε hInt hj`. -/
noncomputable def wIdx (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) : Fin T.leaves.card :=
  (existsUnique_wIdx hε hInt hj).choose

lemma wIdx_def (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    wIdx hε hInt hj = (existsUnique_wIdx hε hInt hj).choose := by rfl

/-- Defining minimality characterization of `wIdx hε hInt hj`. -/
@[simp] theorem wIdx_eq_iff (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) {d : Fin T.leaves.card} :
    wIdx hε hInt hj = d ↔
      alignedTargetOrder hε hInt (sigmaIdx hε hInt d) ≤ pPoint hε hInt hj ∧
      ∀ r : Fin T'.leaves.card,
        alignedTargetOrder hε hInt r ≤ pPoint hε hInt hj → sigmaIdx hε hInt d ≤ r :=
  ⟨by rintro rfl; exact (existsUnique_wIdx hε hInt hj).choose_spec.1,
    fun hd ↦ ((existsUnique_wIdx hε hInt hj).choose_spec.2 d hd).symm⟩

/-- The matched leaf `ord' (sigmaIdx (wIdx hj))` lies below `pPoint hε hInt hj`. -/
theorem ord_sigmaIdx_wIdx_le_pPoint (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    alignedTargetOrder hε hInt (sigmaIdx hε hInt (wIdx hε hInt hj)) ≤ pPoint hε hInt hj :=
  (existsUnique_wIdx hε hInt hj).choose_spec.1.1

/-- Index minimality of `sigmaIdx (wIdx hj)` among all target leaves below `pPoint hj`. -/
theorem sigmaIdx_wIdx_le_of_le_pPoint (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt)
    (r : Fin T'.leaves.card) (hr : alignedTargetOrder hε hInt r ≤ pPoint hε hInt hj) :
    sigmaIdx hε hInt (wIdx hε hInt hj) ≤ r :=
  (existsUnique_wIdx hε hInt hj).choose_spec.1.2 r hr

/-- Strict inequality `sigmaIdx (wIdx hj) < j` for every `j ∈ extraIdx`. -/
theorem sigmaIdx_wIdx_lt (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    sigmaIdx hε hInt (wIdx hε hInt hj) < j :=
  lt_of_le_of_ne (sigmaIdx_wIdx_le_of_le_pPoint hε hInt hj j (le_pPoint hε hInt hj))
    ((mem_extraIdx_iff hε hInt).mp hj _)

/-- Target leaf-height inequality `T' (ord' (sigmaIdx (wIdx hj))) ≤ T' (ord' j)`. -/
theorem toFun_sigmaIdx_wIdx_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt (wIdx hε hInt hj))) ≤
      T' (alignedTargetOrder hε hInt j) :=
  (alignedTargetOrder hε hInt).monotone_toFun (sigmaIdx_wIdx_lt hε hInt hj).le

/-- If an unmatched leaf `ord' q` (`q ∈ extraIdx`) lies below `pPoint hk`, then `pPoint hq ≤
pPoint hk`. -/
theorem pPoint_le_pPoint_of_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {k q : Fin T'.leaves.card} (hk : k ∈ extraIdx hε hInt) (hq : q ∈ extraIdx hε hInt)
    (hqk : alignedTargetOrder hε hInt q ≤ pPoint hε hInt hk) :
    pPoint hε hInt hq ≤ pPoint hε hInt hk :=
  pPoint_le_of_le hε hInt hq hqk
    (lt_of_le_of_ne (sigmaIdx_wIdx_le_of_le_pPoint hε hInt hk q hqk)
      ((mem_extraIdx_iff hε hInt).mp hq _))
    (ord_sigmaIdx_wIdx_le_pPoint hε hInt hk)

/-- Mutual ancestor bounds `ord' q ≤ pPoint hk` and `ord' k ≤ pPoint hq` force `pPoint hk =
pPoint hq`. -/
theorem pPoint_eq_of_le_of_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {k q : Fin T'.leaves.card} (hk : k ∈ extraIdx hε hInt) (hq : q ∈ extraIdx hε hInt)
    (hqk : alignedTargetOrder hε hInt q ≤ pPoint hε hInt hk)
    (hkq : alignedTargetOrder hε hInt k ≤ pPoint hε hInt hq) :
    pPoint hε hInt hk = pPoint hε hInt hq :=
  le_antisymm (pPoint_le_pPoint_of_le hε hInt hq hk hkq)
    (pPoint_le_pPoint_of_le hε hInt hk hq hqk)

/-- Equal auxiliary branch points `pPoint hk = pPoint hq` yield equal minimal matched indices
`wIdx hk = wIdx hq`. -/
theorem wIdx_eq_of_pPoint_eq (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {k q : Fin T'.leaves.card} (hk : k ∈ extraIdx hε hInt) (hq : q ∈ extraIdx hε hInt)
    (heq : pPoint hε hInt hk = pPoint hε hInt hq) :
    wIdx hε hInt hk = wIdx hε hInt hq :=
  (wIdx_eq_iff hε hInt hk).mpr ⟨heq ▸ ord_sigmaIdx_wIdx_le_pPoint hε hInt hq,
    fun r hr ↦ sigmaIdx_wIdx_le_of_le_pPoint hε hInt hq r (heq ▸ hr)⟩

/-- Bundled existence, uniqueness, branch-point, `2 * δ`-persistence, and minimal-descendant
theorem for `pPoint` on unmatched target leaf indices. -/
theorem lem_plemma (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    (∃! p : T',
      (alignedTargetOrder hε hInt j ≤ p ∧ ∃ i : Fin T.leaves.card,
        sigmaIdx hε hInt i < j ∧ alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ p) ∧
      ∀ x : T', alignedTargetOrder hε hInt j ≤ x →
        (∃ i : Fin T.leaves.card,
          sigmaIdx hε hInt i < j ∧ alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ x) →
        T' p ≤ T' x) ∧
    T'.IsBranchPoint (pPoint hε hInt hj) ∧
    T' (pPoint hε hInt hj) - T' (alignedTargetOrder hε hInt j) ≤
      2 * bottleneckRealDist T.elderBarcode T'.elderBarcode ∧
    ∃ d : Fin T.leaves.card,
      alignedTargetOrder hε hInt (sigmaIdx hε hInt d) ≤ pPoint hε hInt hj ∧
      ∀ r : Fin T'.leaves.card,
        alignedTargetOrder hε hInt r ≤ pPoint hε hInt hj → sigmaIdx hε hInt d ≤ r :=
  ⟨existsUnique_pPoint hε hInt hj, isBranchPoint_pPoint hε hInt hj,
    pPoint_sub_le_two_mul_bottleneck hε hInt hj, wIdx hε hInt hj,
    ord_sigmaIdx_wIdx_le_pPoint hε hInt hj, sigmaIdx_wIdx_le_of_le_pPoint hε hInt hj⟩

end PPoint

/-! ### 3. Least-Common-Ancestor Height Distortion Bounds -/

section LCABounds

variable {V V' : Type*} [Fintype V] [Fintype V']
  {T : MergeTree V} {T' : MergeTree V'} {ε : ℝ} {α : C(T, T')} {β : C(T', T)}

private lemma exists_interior_below_branchPoint {l' b' : T'}
    (hl' : T'.IsLeaf l') (hb' : T'.IsBranchPoint b') (hl'b' : l' ≤ b') :
    ∃ x : T', l' ≤ x ∧ x < b' ∧ ∀ z : T', T'.IsBranchPoint z → z < b' → ¬ x ≤ z := by
  classical
  have hne : l' ≠ b' := by
    rintro rfl; obtain ⟨l₁, l₂, _, _, h12, hlca⟩ := T'.isBranchPoint_def l' ▸ hb'
    exact h12 (((T'.isLeaf_def l' ▸ hl') l₁ (hlca ▸ T'.le_lca_left l₁ l₂)).trans
      ((T'.isLeaf_def l' ▸ hl') l₂ (hlca ▸ T'.le_lca_right l₁ l₂)).symm)
  have hTl'_lt : T' l' < T' b' := T'.strictMono_of_le (lt_of_le_of_ne hl'b' hne)
  let BP : Finset T' := T'.branchPoints.filter fun z ↦ l' ≤ z ∧ z < b'
  let low : ℝ := if hBP : BP.Nonempty then max (T' l') (BP.sup' hBP T') else T' l'
  have hTl'_le_low : T' l' ≤ low := by
    dsimp only [low]; split_ifs <;> [exact le_max_left _ _; rfl]
  have hlow_lt : low < T' b' := by
    dsimp only [low]; split_ifs with hBP
    · refine max_lt hTl'_lt ((Finset.sup'_lt_iff hBP).mpr fun z hz ↦ ?_)
      exact T'.strictMono_of_le (Finset.mem_filter.mp hz).2.2
    · exact hTl'_lt
  let h_mid : ℝ := (low + T' b') / 2
  have ht_nonneg : 0 ≤ h_mid - T' l' := by dsimp only [h_mid]; linarith
  let x : T' := T'.iShift (h_mid - T' l') ht_nonneg l'
  have hl'x : l' ≤ x := T'.le_iShift _ ht_nonneg l'
  have hTx : T' x = h_mid := by
    change T' (T'.iShift (h_mid - T' l') ht_nonneg l') = h_mid; rw [T'.toFun_iShift]; ring
  have hxb' : x < b' := by
    rcases T'.totalOrder_above hl'x hl'b' with hle | hge
    · exact lt_of_le_of_ne hle fun heq ↦ by
        have hEqT := congrArg T' heq; dsimp only [h_mid] at hTx; linarith
    · have hgeT := T'.monotone_toFun hge; dsimp only [h_mid] at hTx; linarith
  refine ⟨x, hl'x, hxb', fun z hz_bp hzb' hxz ↦ ?_⟩
  have hz_BP : z ∈ BP := Finset.mem_filter.mpr
    ⟨T'.mem_branchPoints_iff.mpr hz_bp, hl'x.trans hxz, hzb'⟩
  have hz_le_low : T' z ≤ low := by
    dsimp only [low]; rw [dite_eq_left ⟨z, hz_BP⟩]
    exact (BP.le_sup' T' hz_BP).trans (le_max_right _ _)
  have hTx_le_Tz := T'.monotone_toFun hxz; dsimp only [h_mid] at hTx; linarith

private lemma exists_min_sigmaIdx_below_interior (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) (s : Fin T.leaves.card) {x b' : T'}
    (hsx : alignedTargetOrder hε hInt (sigmaIdx hε hInt s) ≤ x) (hxb' : x < b')
    (hno_bp : ∀ z : T', T'.IsBranchPoint z → z < b' → ¬ x ≤ z) :
    ∃ q : Fin T.leaves.card, alignedTargetOrder hε hInt (sigmaIdx hε hInt q) ≤ x ∧
      ∀ r : Fin T'.leaves.card, alignedTargetOrder hε hInt r ≤ x → sigmaIdx hε hInt q ≤ r := by
  classical
  let ord' := alignedTargetOrder hε hInt
  let S : Finset (Fin T'.leaves.card) := Finset.univ.filter fun r ↦ ord' r ≤ x
  have hS_ne : S.Nonempty := ⟨sigmaIdx hε hInt s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsx⟩⟩
  let τ : Fin T'.leaves.card := S.min' hS_ne
  have hτ_le : ord' τ ≤ x := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
  have hτ_min : ∀ r : Fin T'.leaves.card, ord' r ≤ x → τ ≤ r :=
    fun r hr ↦ S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
  have hτ_not_extra : τ ∉ extraIdx hε hInt := fun hτ ↦ by
    have hτs : τ < sigmaIdx hε hInt s :=
      lt_of_le_of_ne (hτ_min _ hsx) ((mem_extraIdx_iff hε hInt).mp hτ s).symm
    have hs_pos : 0 < s.val := by
      by_contra hnot
      obtain rfl : s = ⟨0, T.one_le_leaves_card⟩ := Fin.ext (Nat.eq_zero_of_not_pos hnot)
      have h0 := sigmaIdx_zero hε hInt; rw [Fin.lt_def, h0] at hτs; omega
    have hb'_le_pτ : b' ≤ pPoint hε hInt hτ := by
      rcases T'.totalOrder_above (hτ_le.trans hxb'.le) (le_pPoint hε hInt hτ) with hle | hge
      · exact hle
      · by_cases heq : pPoint hε hInt hτ = b'
        · exact heq.symm.le
        · have hpτ_le_x : pPoint hε hInt hτ ≤ x :=
            (T'.totalOrder_above hτ_le (le_pPoint hε hInt hτ)).resolve_left
              (hno_bp _ (isBranchPoint_pPoint hε hInt hτ) (lt_of_le_of_ne hge heq))
          obtain ⟨d, hd_lt, hdp_eq⟩ := exists_sigmaIdx_lt_pPoint_eq_lca hε hInt hτ
          exact absurd hd_lt (not_lt_of_ge
            (hτ_min _ ((hdp_eq ▸ T'.le_lca_right _ _).trans hpτ_le_x)))
    let hσs := sigmaIdx_pos hε hInt hs_pos
    have hb'_σs_le : T'.elderDeath ord' (sigmaIdx hε hInt s) hσs ≤ pPoint hε hInt hτ :=
      ((T'.elderDeath_le_of_le ord' (sigmaIdx hε hInt s) hσs hsx hτs hτ_le).trans
        hxb'.le).trans hb'_le_pτ
    linarith [ord'.monotone_toFun hτs.le, T'.monotone_toFun hb'_σs_le,
      two_mul_lt_elderDeath_sigmaIdx_sub hε hInt hs_pos,
      pPoint_sub_le_two_mul_bottleneck hε hInt hτ, bottleneckRealDist_le_of_isInterleaving hInt]
  obtain ⟨q, hq_eq⟩ := (not_mem_extraIdx_iff hε hInt).mp hτ_not_extra
  exact ⟨q, hq_eq.symm ▸ hτ_le, fun r hr ↦ hq_eq.symm ▸ hτ_min r hr⟩

private lemma lca_eq_elderDeath_of_lt (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {u₁ u₂ : Fin T.leaves.card} (hu : u₁ < u₂)
    {x₁ x₂ b' : T'} (hu₁ : alignedTargetOrder hε hInt (sigmaIdx hε hInt u₁) ≤ x₁) (hx₁ : x₁ < b')
    (hu₂ : alignedTargetOrder hε hInt (sigmaIdx hε hInt u₂) ≤ x₂) (hx₂ : x₂ < b')
    (hmin₂ : ∀ r : Fin T'.leaves.card,
      alignedTargetOrder hε hInt r ≤ x₂ → sigmaIdx hε hInt u₂ ≤ r)
    (hno_bp₂ : ∀ z : T', T'.IsBranchPoint z → z < b' → ¬ x₂ ≤ z) :
    ∃ (m : Fin T.leaves.card) (hm : 0 < m.val),
      b' = T'.elderDeath (alignedTargetOrder hε hInt) (sigmaIdx hε hInt m)
        (sigmaIdx_pos hε hInt hm) := by
  let ord' := alignedTargetOrder hε hInt
  have hu₂_pos : 0 < u₂.val := Nat.zero_lt_of_lt hu
  let hσu₂ := sigmaIdx_pos hε hInt hu₂_pos
  have hb'_le := T'.elderDeath_le_of_le ord' (sigmaIdx hε hInt u₂) hσu₂ (hu₂.trans hx₂.le)
    (sigmaIdx_strictMono hε hInt hu) (hu₁.trans hx₁.le)
  refine ⟨u₂, hu₂_pos, (eq_of_le_of_not_lt hb'_le fun hlt ↦ ?_).symm⟩
  have hb'_le_x₂ : T'.elderDeath ord' (sigmaIdx hε hInt u₂) hσu₂ ≤ x₂ :=
    (T'.totalOrder_above hu₂ (T'.le_elderDeath ord' _ hσu₂)).resolve_left
      (hno_bp₂ _ (T'.isBranchPoint_elderDeath ord' _ hσu₂) hlt)
  obtain ⟨r, hr_lt, hr_le⟩ := T'.exists_lt_le_elderDeath ord' (sigmaIdx hε hInt u₂) hσu₂
  exact not_lt_of_ge (hmin₂ r (hr_le.trans hb'_le_x₂)) hr_lt

/-- For any strictly ordered source leaf indices `i < j`, the heights of
`T.lca (ord i) (ord j)` and `T'.lca (ord' (sigmaIdx i)) (ord' (sigmaIdx j))` differ by at most
the Elder Rule bottleneck distance `δ`. -/
theorem lem_lca (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i j : Fin T.leaves.card} (hij : i < j) :
    |T (T.lca (alignedSourceOrder hε hInt i) (alignedSourceOrder hε hInt j)) -
        T' (T'.lca (alignedTargetOrder hε hInt (sigmaIdx hε hInt i))
          (alignedTargetOrder hε hInt (sigmaIdx hε hInt j)))| ≤
      bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  let ord := alignedSourceOrder hε hInt; let ord' := alignedTargetOrder hε hInt
  let b := T.lca (ord i) (ord j)
  let b' := T'.lca (ord' (sigmaIdx hε hInt i)) (ord' (sigmaIdx hε hInt j))
  have h2ε : 0 ≤ 2 * ε := mul_nonneg zero_le_two hInt.nonneg
  have hb : T.IsBranchPoint b := T.isBranchPoint_def b ▸
    ⟨ord i, ord j, ord.isLeaf i, ord.isLeaf j, fun h ↦ hij.ne (ord.apply_injective h), rfl⟩
  have hb' : T'.IsBranchPoint b' := T'.isBranchPoint_def b' ▸
    ⟨ord' (sigmaIdx hε hInt i), ord' (sigmaIdx hε hInt j), ord'.isLeaf _, ord'.isLeaf _,
      fun h ↦ (sigmaIdx_strictMono hε hInt hij).ne (ord'.apply_injective h), rfl⟩
  have hε_lca : |T b - T' b'| ≤ ε := by
    have hα : ∀ s, ord s ≤ b → ord' (sigmaIdx hε hInt s) ≤ α b := fun s hs ↦ by
      have hβs : β (ord' (sigmaIdx hε hInt s)) ≤ b := by
        rw [alignedTargetOrder_sigmaIdx]
        exact (beta_sigmaLeaf_le_iShift hε hInt (ord.mem_leaves s)).trans
          (iShift_two_le_branch_of_le hε (ord.isLeaf s) hb hs)
      exact (T'.le_iShift (2 * ε) h2ε _).trans ((hInt.fwd_bwd _).symm ▸ hInt.monotone_fwd hβs)
    have hTb' := T'.monotone_toFun
      (T'.lca_le (hα i (T.le_lca_left _ _)) (hα j (T.le_lca_right _ _)))
    rw [hInt.map_toFun_fwd] at hTb'
    have hβ : ∀ s, ord' (sigmaIdx hε hInt s) ≤ b' → ord s ≤ β b' := fun s hs ↦
      (alignedTargetOrder_sigmaIdx hε hInt s ▸ le_beta_sigmaLeaf hε hInt (ord.mem_leaves s)).trans
        (hInt.monotone_bwd hs)
    have hTb := T.monotone_toFun
      (T.lca_le (hβ i (T'.le_lca_left _ _)) (hβ j (T'.le_lca_right _ _)))
    rw [hInt.map_toFun_bwd] at hTb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨xi, hxi_ge, hxi_lt, hxi_no_bp⟩ :=
    exists_interior_below_branchPoint (ord'.isLeaf (sigmaIdx hε hInt i)) hb' (T'.le_lca_left _ _)
  obtain ⟨xj, hxj_ge, hxj_lt, hxj_no_bp⟩ :=
    exists_interior_below_branchPoint (ord'.isLeaf (sigmaIdx hε hInt j)) hb' (T'.le_lca_right _ _)
  obtain ⟨q, hq_le, hq_min⟩ :=
    exists_min_sigmaIdx_below_interior hε hInt i hxi_ge hxi_lt hxi_no_bp
  obtain ⟨k, hk_le, hk_min⟩ :=
    exists_min_sigmaIdx_below_interior hε hInt j hxj_ge hxj_lt hxj_no_bp
  have hqk_ne : q ≠ k := by
    rintro rfl; rcases T'.totalOrder_above hq_le hk_le with hle | hge
    · exact hxj_lt.not_ge (T'.lca_le (hxi_ge.trans hle) hxj_ge)
    · exact hxi_lt.not_ge (T'.lca_le hxi_ge (hxj_ge.trans hge))
  obtain ⟨m, hm, hb'_eq⟩ : ∃ (m : Fin T.leaves.card) (hm : 0 < m.val),
      b' = T'.elderDeath ord' (sigmaIdx hε hInt m) (sigmaIdx_pos hε hInt hm) :=
    (lt_or_gt_of_ne hqk_ne).elim
      (fun hqk ↦ lca_eq_elderDeath_of_lt hε hInt hqk hq_le hxi_lt hk_le hxj_lt hk_min hxj_no_bp)
      (fun hkq ↦ lca_eq_elderDeath_of_lt hε hInt hkq hk_le hxj_lt hq_le hxi_lt hq_min hxi_no_bp)
  obtain ⟨r, hr, hbr_eq⟩ := T.exists_elderDeath_eq_of_isBranchPoint ord hb
  have hδ_m : |T' b' - T (T.elderDeath ord m hm)| ≤
      bottleneckRealDist T.elderBarcode T'.elderBarcode := by
    rw [hb'_eq]; exact abs_elderDeath_sigmaIdx_sub_le_bottleneck hε hInt hm
  have hrm_eq : T (T.elderDeath ord r hr) = T (T.elderDeath ord m hm) := by
    by_contra hne
    have hsep := hε.sep (T.toFun_elderDeath_mem_criticalValues ord r hr)
      (T.toFun_elderDeath_mem_criticalValues ord m hm) hne
    have htri := abs_sub_le (T b) (T' b') (T (T.elderDeath ord m hm))
    rw [hbr_eq] at hsep
    linarith [bottleneckRealDist_le_of_isInterleaving hInt, hε.pos]
  change |T b - T' b'| ≤ _
  rw [← hbr_eq, hrm_eq, abs_sub_comm]; exact hδ_m

/-- Unrestricted least-common-ancestor height distortion bound for all pairs of source leaf
indices `i, j : Fin T.leaves.card`. -/
theorem abs_lca_sub_lca_sigmaIdx_le_bottleneck (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) (i j : Fin T.leaves.card) :
    |T (T.lca (alignedSourceOrder hε hInt i) (alignedSourceOrder hε hInt j)) -
        T' (T'.lca (alignedTargetOrder hε hInt (sigmaIdx hε hInt i))
          (alignedTargetOrder hε hInt (sigmaIdx hε hInt j)))| ≤
      bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact lem_lca hε hInt hij
  · rw [T.lca_eq_self_of_le le_rfl, T'.lca_eq_self_of_le le_rfl, abs_sub_comm]
    exact abs_sigmaLeaf_sub_le_bottleneck hε hInt i
  · rw [T.lca_comm, T'.lca_comm]; exact lem_lca hε hInt hji

end LCABounds

end Papers.arxiv_2509_02755
