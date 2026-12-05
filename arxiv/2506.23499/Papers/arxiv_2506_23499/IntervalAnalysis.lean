module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boris Y. Rubinstein, "Unbounded knapsack problem and double partitions", arXiv:2506.23499 (v1),
https://arxiv.org/abs/2506.23499v1. Original paper copyright (c) 2025 Boris Y. Rubinstein,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2506_23499.KnapsackDoublePartition

import Mathlib.Tactic.FinCases

/-!
# Interval Decomposition and Partial-Sum Search for the Unbounded Knapsack Problem

Formalization of Section 3 of Boris Y. Rubinstein,
*"Unbounded knapsack problem and double partitions"* (`arXiv:2506.23499v1`, compiled source
`KnapsackV1.tex` lines 402–499 before `\end{document}`).

## Main declarations

- **Threshold bounds and sign structure (Section 3.1)**:
  `Papers.arxiv_2506_23499.ukpBound_eq_natFloor`,
  `Papers.arxiv_2506_23499.ukpBound_mono`,
  `Papers.arxiv_2506_23499.ukpElimWeights_pos_of_lt`,
  `Papers.arxiv_2506_23499.ukpElimWeights_neg_of_gt`,
  `Papers.arxiv_2506_23499.ukpElimWeights_card_neg`,
  `Papers.arxiv_2506_23499.ukpTarget_sign_iff`,
  `Papers.arxiv_2506_23499.ukpTarget_nonneg_iff_le_ukpBound`,
  `Papers.arxiv_2506_23499.ukp_doublePartition_vanishes_above_last`,
  `Papers.arxiv_2506_23499.ukpOptValue_le_ukpBound_last`,
  `Papers.arxiv_2506_23499.ukpCayleyTerm_zero_eq_zero`,
  `Papers.arxiv_2506_23499.ukpCayleyTerm_eq_alternating_tail`,
  `Papers.arxiv_2506_23499.ukpCayleyTerm_last_eq`,
  `Papers.arxiv_2506_23499.ukpCayleyTerm_pred_last_eq`,
  `Papers.arxiv_2506_23499.ukpCayleyTerm_sub_two_eq`.
- **Interval partition, partial sums, and descending search (Section 3.2)**:
  `Papers.arxiv_2506_23499.ukpInterval_pairwiseDisjoint`,
  `Papers.arxiv_2506_23499.ukpInterval_biUnion_eq`,
  `Papers.arxiv_2506_23499.ukp_partial_sum_of_ukpBound_lt`,
  `Papers.arxiv_2506_23499.ukp_partial_sum_mem_interval`,
  `Papers.arxiv_2506_23499.ukpTarget_strictAnti_in_V`,
  `Papers.arxiv_2506_23499.ukpOptValue_eq_search`,
  `Papers.arxiv_2506_23499.ukpOptValue_eq_of_descending_search`,
  `Papers.arxiv_2506_23499.ukp_I_pred_m_skip_of_last_zero`,
  `Papers.arxiv_2506_23499.ukp_I_sub_two_accept_of_pos`.

## Source correspondence

- `KnapsackV1.tex` (`arXiv:2506.23499v1`, Section 3):
  - Section 3.1 (lines 407–465):
    `ukpBound`, `ukpBound_zero`, `ukpTailShift` (defined in `Defs.lean`),
    `ukpBound_eq_natFloor`, `ukpBound_mono`, `ukpElimWeights_pos_of_lt`,
    `ukpElimWeights_neg_of_gt`, `ukpElimWeights_neg_filter_eq`, `ukpElimWeights_card_neg`,
    `ukpTarget_sign_iff`, `ukpTarget_nonneg_iff_le_ukpBound`, `ukpTarget_neg_iff_ukpBound_lt`,
    `ukpCayleyTerm_eq_zero_of_ukpBound_lt`, `ukp_doublePartition_vanishes_above_last`,
    `ukpOptValue_le_ukpBound_last`, `ukpCayleyTerm_zero_eq_zero`,
    `ukpCayleyTerm_eq_alternating_tail`, `ukpCayleyTerm_last_eq`,
    `ukpCayleyTerm_pred_last_eq`, `ukpCayleyTerm_sub_two_eq`.
  - Section 3.2 (lines 467–499, `\eqref{Wpartial}`):
    `ukpInterval`, `ukpPartialSum` (defined in `Defs.lean`),
    `ukpInterval_pairwiseDisjoint`, `ukpInterval_biUnion_eq`,
    `ukpInterval_insert_zero_biUnion_eq`, `ukp_partial_sum_of_ukpBound_lt`,
    `ukp_partial_sum_mem_interval`, `ukpTarget_strictAnti_in_V`, `ukpOptValue_eq_search`,
    `ukpOptValue_eq_of_descending_search`, `ukp_I_pred_m_skip_of_last_zero`,
    `ukp_I_sub_two_accept_of_pos`.

## Formalization Notes

- Lines 443–444 and 458: `l_m ≥ 0` and `W_m ≥ 0` on `0 ≤ V ≤ v_m` (strict positivity of `l_m`
  can fail when `w_m ∣ W v_m`, and `W_m` or `W_{m-2}` can equal `0`).
- Line 456: the shift in `W_{m-2}` is `d_{m-2,m-1} + d_{m-2,m}` (`ukpCayleyTerm_sub_two_eq`), not
  `d_{m-1,m} + d_{m-2,m-1}`.
- Lines 420 and 470–471: the full search range must include `0`, i.e., `[0, v_m]`, and
  subintervals `I_j = [v_{j-1} + 1, v_j]` may be empty (`ukpOptValue_eq_search`).
- Line 476 (`\eqref{Wpartial}`): the partial sum on `I_j` varies index `k` across `j ≤ k ≤ m` in
  `l_k`, `|d_k|`, and the tail sum `∑_{i > k} d_{k,i}` (`ukp_partial_sum_of_ukpBound_lt`).
- Lines 496–497: in `I_{m-2}`, omitting `W_{m-2}` when `W_m + W_{m-1} ≠ 0` is only sound when
  `0 < W_m + W_{m-1}` (`ukp_I_sub_two_accept_of_pos`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_23499

open PaperLib.Combinatorics Finset

section IntervalBounds

/-- `ukpBound w v W j` agrees with `Nat.floor ((W : ℚ) * ukpRatio w v j)` whenever `∀ i, 0 < w i`.
-/
theorem ukpBound_eq_natFloor {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i) (W : ℕ)
    (j : Fin (m + 1)) :
    ukpBound w v W j = Nat.floor ((W : ℚ) * ukpRatio w v j) := by
  have hw_pos : 0 < ukpWeights w j :=
    Fin.cases (by simp) (fun i ↦ by simpa using hw i) j
  rw [ukpBound_def, ukpRatio_def, mul_div_assoc', ← Nat.cast_mul]
  symm
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hwq : (0 : ℚ) < (ukpWeights w j : ℚ) := Nat.cast_pos.mpr hw_pos
  rw [le_div_iff₀ hwq, div_lt_iff₀ hwq]
  have h1 : (W * ukpValues v j / ukpWeights w j) * ukpWeights w j ≤ W * ukpValues v j :=
    Nat.div_mul_le_self _ _
  have h2 : W * ukpValues v j < (W * ukpValues v j / ukpWeights w j + 1) * ukpWeights w j := by
    rw [mul_comm (W * ukpValues v j / ukpWeights w j + 1) (ukpWeights w j)]
    exact Nat.lt_mul_div_succ _ hw_pos
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Monotonicity of `ukpBound w v W` under `∀ i, 0 < w i` and `StrictMono (ukpRatio w v)`. -/
theorem ukpBound_mono {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (hratio : StrictMono (ukpRatio w v)) (W : ℕ) :
    Monotone (ukpBound w v W) := by
  intro i j hij
  rw [ukpBound_eq_natFloor hw, ukpBound_eq_natFloor hw]
  refine Nat.floor_mono ?_
  exact mul_le_mul_of_nonneg_left (hratio.monotone hij) (Nat.cast_nonneg W)

end IntervalBounds

section SignAndTermAnalysis

/-- Sign of eliminated weights `d_{j,i}` for `i < j` (line 412): `d_{j,i} > 0`. -/
theorem ukpElimWeights_pos_of_lt {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (hratio : StrictMono (ukpRatio w v)) {j : Fin (m + 1)}
    {i : {i : Fin (m + 1) // i ≠ j}} (hij : i.1 < j) :
    0 < ukpElimWeights w v j i := by
  rw [ukpElimWeights_def]
  exact sub_pos.mpr ((ukp_noncollinear_of_strictMono hw hratio).2.2.1 i.1 j hij)

/-- Sign of eliminated weights `d_{j,i}` for `j < i` (line 412): `d_{j,i} < 0`. -/
theorem ukpElimWeights_neg_of_gt {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (hratio : StrictMono (ukpRatio w v)) {j : Fin (m + 1)}
    {i : {i : Fin (m + 1) // i ≠ j}} (hji : j < i.1) :
    ukpElimWeights w v j i < 0 := by
  rw [ukpElimWeights_def]
  have hlt := (ukp_noncollinear_of_strictMono hw hratio).2.2.1 j i.1 hji
  linarith

/-- Under `hw` and `StrictMono (ukpRatio w v)`, the negative eliminated weights in row `j` are
precisely those with `j < i.1`. -/
theorem ukpElimWeights_neg_filter_eq {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (hratio : StrictMono (ukpRatio w v)) (j : Fin (m + 1)) :
    univ.filter (fun i : {i : Fin (m + 1) // i ≠ j} ↦ ukpElimWeights w v j i < 0) =
      univ.filter (fun i : {i : Fin (m + 1) // i ≠ j} ↦ j < i.1) := by
  ext ⟨i, hi⟩
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hneg
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact absurd hneg (not_lt_of_gt (ukpElimWeights_pos_of_lt hw hratio hlt))
    · exact hgt
  · exact fun h ↦ ukpElimWeights_neg_of_gt hw hratio h

/-- Exact count of negative eliminated weights in row `j`:
`#{i ≠ j | d_{j,i} < 0} = m - j`. -/
theorem ukpElimWeights_card_neg {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (hratio : StrictMono (ukpRatio w v)) (j : Fin (m + 1)) :
    #(univ.filter (fun i : {i : Fin (m + 1) // i ≠ j} ↦ ukpElimWeights w v j i < 0)) =
      m - (j : ℕ) := by
  rw [ukpElimWeights_neg_filter_eq hw hratio j, ← Fintype.card_coe]
  let e : {i : {i : Fin (m + 1) // i ≠ j} //
      i ∈ univ.filter (fun i : {i : Fin (m + 1) // i ≠ j} ↦ j < i.1)} ≃ Fin (m - (j : ℕ)) :=
    { toFun := fun x ↦ ⟨x.1.1.1 - (j : ℕ) - 1, by
        have hx := (Finset.mem_filter.mp x.2).2
        have hlt : x.1.1.1 < m + 1 := x.1.1.isLt
        have hv : (j : ℕ) < x.1.1.1 := hx
        omega⟩
      invFun := fun k ↦
        ⟨⟨⟨(j : ℕ) + 1 + k.1, by have hk := k.isLt; omega⟩,
            fun heq ↦ by
              have hval := congrArg Fin.val heq
              dsimp at hval
              omega⟩,
          Finset.mem_filter.mpr ⟨mem_univ _, by
            change (j : ℕ) < (j : ℕ) + 1 + k.1
            omega⟩⟩
      left_inv := fun x ↦ by
        have hx : (j : ℕ) < x.1.1.1 := (Finset.mem_filter.mp x.2).2
        apply Subtype.ext
        apply Subtype.ext
        apply Fin.ext
        dsimp
        omega
      right_inv := fun k ↦ by
        apply Fin.ext
        dsimp
        omega }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Sign of `l_j = W v_j - V w_j` versus slope `V / W` and `γ_j` for `W > 0` (lines 413–415). -/
theorem ukpTarget_sign_iff {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    {W : ℕ} (hW : 0 < W) (V : ℕ) (j : Fin (m + 1)) :
    (0 < ukpTarget w v W V j ↔ (V : ℚ) / (W : ℚ) < ukpRatio w v j) ∧
      (ukpTarget w v W V j < 0 ↔ ukpRatio w v j < (V : ℚ) / (W : ℚ)) ∧
      (ukpTarget w v W V j = 0 ↔ (V : ℚ) / (W : ℚ) = ukpRatio w v j) := by
  have hwj_pos : 0 < ukpWeights w j :=
    Fin.cases (by simp) (fun i ↦ by simpa using hw i) j
  have hWq : (0 : ℚ) < (W : ℚ) := Nat.cast_pos.mpr hW
  have hwq : (0 : ℚ) < (ukpWeights w j : ℚ) := Nat.cast_pos.mpr hwj_pos
  have hdiv_lt : (V : ℚ) / (W : ℚ) < ukpRatio w v j ↔
      V * ukpWeights w j < W * ukpValues v j := by
    rw [ukpRatio_def, div_lt_div_iff₀ hWq hwq, mul_comm (ukpValues v j : ℚ) (W : ℚ)]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  have hdiv_gt : ukpRatio w v j < (V : ℚ) / (W : ℚ) ↔
      W * ukpValues v j < V * ukpWeights w j := by
    rw [ukpRatio_def, div_lt_div_iff₀ hwq hWq, mul_comm (ukpValues v j : ℚ) (W : ℚ)]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  have hdiv_eq : (V : ℚ) / (W : ℚ) = ukpRatio w v j ↔
      V * ukpWeights w j = W * ukpValues v j := by
    rw [ukpRatio_def, div_eq_div_iff hWq.ne' hwq.ne', mul_comm (ukpValues v j : ℚ) (W : ℚ)]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  rw [ukpTarget_def, hdiv_lt, hdiv_gt, hdiv_eq]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩ <;>
    omega

/-- For all `W, V : ℕ` (including `W = 0`) and `∀ i, 0 < w i`, `0 ≤ l_j` iff `V ≤ v_j`. -/
theorem ukpTarget_nonneg_iff_le_ukpBound {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (W V : ℕ) (j : Fin (m + 1)) :
    0 ≤ ukpTarget w v W V j ↔ V ≤ ukpBound w v W j := by
  have hwj_pos : 0 < ukpWeights w j :=
    Fin.cases (by simp) (fun i ↦ by simpa using hw i) j
  rw [ukpTarget_def, ukpBound_def, Nat.le_div_iff_mul_le hwj_pos]
  constructor
  · intro h
    have hZ : (V : ℤ) * (ukpWeights w j : ℤ) ≤ (W : ℤ) * (ukpValues v j : ℤ) := by omega
    exact_mod_cast hZ
  · intro h
    have hZ : (V : ℤ) * (ukpWeights w j : ℤ) ≤ (W : ℤ) * (ukpValues v j : ℤ) := by
      exact_mod_cast h
    omega

/-- For all `W, V : ℕ` and `∀ i, 0 < w i`, `l_j < 0` iff `v_j < V`. -/
theorem ukpTarget_neg_iff_ukpBound_lt {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (W V : ℕ) (j : Fin (m + 1)) :
    ukpTarget w v W V j < 0 ↔ ukpBound w v W j < V := by
  rw [← not_le, ← not_le]
  exact not_congr (ukpTarget_nonneg_iff_le_ukpBound hw W V j)

/-- Whenever `v_j < V`, the `j`-th Cayley term vanishes (`W_j(W, V) = 0`). -/
theorem ukpCayleyTerm_eq_zero_of_ukpBound_lt {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) {W V : ℕ} {j : Fin (m + 1)} (hV : ukpBound w v W j < V) :
    ukpCayleyTerm w v W V j = 0 := by
  rw [ukpCayleyTerm_def]
  exact signedScalarPartitionCount_of_neg _ ((ukpTarget_neg_iff_ukpBound_lt hw W V j).mpr hV)

/-- Vanishing above `v_m = ⌊W γ_m⌋` (lines 417–419): whenever `v_m < V`, every Cayley summand
`W_j`, `doublePartitionCount`, and `vectorPartitionCount` vanish identically. -/
theorem ukp_doublePartition_vanishes_above_last {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hratio : StrictMono (ukpRatio w v))
    {W V : ℕ} (hV : ukpBound w v W (Fin.last m) < V) :
    (∀ j : Fin (m + 1), ukpCayleyTerm w v W V j = 0) ∧
      doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V = 0 ∧
      vectorPartitionCount (ukpMatrix w v) (![W, V] : Fin 2 → ℤ) = 0 := by
  have hterms : ∀ j : Fin (m + 1), ukpCayleyTerm w v W V j = 0 := fun j ↦
    ukpCayleyTerm_eq_zero_of_ukpBound_lt hw
      (lt_of_le_of_lt (ukpBound_mono hw hratio W (Fin.le_last j)) hV)
  have hdbl : doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V = 0 := by
    by_contra hne
    have hpos : 0 < doublePartitionCount (ukpWeights w)
        (fun i ↦ (ukpValues v i : ℤ)) W V := Nat.pos_of_ne_zero hne
    rw [← ukp_feasible_iff_doublePartitionCount_pos hw W V] at hpos
    rcases hpos with ⟨x, hxW, hxV⟩
    have hm_ne : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hxV
      have h0 : ukpBound w v W (Fin.last 0) = 0 := ukpBound_zero w v W
      omega
    have hlast_eq : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
      Fin.ext (by simp; omega)
    have hw_last : ukpWeights w (Fin.last m) = w ⟨m - 1, by omega⟩ := by
      rw [← hlast_eq, ukpWeights_succ]
    have hv_last : ukpValues v (Fin.last m) = v ⟨m - 1, by omega⟩ := by
      rw [← hlast_eq, ukpValues_succ]
    have hlast : ∀ i : Fin m, v i * w ⟨m - 1, by omega⟩ ≤ v ⟨m - 1, by omega⟩ * w i := by
      intro i
      have hle : i.succ ≤ Fin.last m := Fin.le_last i.succ
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hi_eq : i = ⟨m - 1, by omega⟩ := by
          apply Fin.ext
          have hv := congrArg Fin.val heq
          change i.1 + 1 = m at hv
          dsimp
          omega
        rw [hi_eq]
      · have hcross := (ukp_noncollinear_of_strictMono hw hratio).2.2.1 i.succ (Fin.last m) hlt
        rw [ukpWeights_succ, ukpValues_succ, hw_last, hv_last] at hcross
        have hcrossN : v i * w ⟨m - 1, by omega⟩ < w i * v ⟨m - 1, by omega⟩ := by omega
        linarith
    have hmul : V * w ⟨m - 1, by omega⟩ ≤ W * v ⟨m - 1, by omega⟩ := by
      calc V * w ⟨m - 1, by omega⟩
          = (∑ i : Fin m, v i * x i) * w ⟨m - 1, by omega⟩ := by rw [hxV]
        _ = ∑ i : Fin m, (v i * w ⟨m - 1, by omega⟩) * x i := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i : Fin m, (v ⟨m - 1, by omega⟩ * w i) * x i :=
            Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (x i) (hlast i)
        _ = (∑ i : Fin m, w i * x i) * v ⟨m - 1, by omega⟩ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ W * v ⟨m - 1, by omega⟩ := Nat.mul_le_mul_right _ hxW
    have hle_bound : V ≤ ukpBound w v W (Fin.last m) := by
      rw [ukpBound_def, hw_last, hv_last]
      exact (Nat.le_div_iff_mul_le (hw ⟨m - 1, by omega⟩)).mpr hmul
    omega
  refine ⟨hterms, hdbl, ?_⟩
  rw [← ukp_doublePartitionCount_eq_vectorPartitionCount hw]
  exact hdbl

/-- The optimal UKP value satisfies `M(W) ∈ [0, v_m]` (repaired from `[1, v_m]` in lines 420
and 470). -/
theorem ukpOptValue_le_ukpBound_last {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (hratio : StrictMono (ukpRatio w v)) (W : ℕ) :
    ukpOptValue w v W ≤ ukpBound w v W (Fin.last m) ∧
      ukpOptValue w v W ∈ Finset.Icc 0 (ukpBound w v W (Fin.last m)) := by
  have hle : ukpOptValue w v W ≤ ukpBound w v W (Fin.last m) := by
    by_contra hlt
    rw [not_le] at hlt
    have hvan := (ukp_doublePartition_vanishes_above_last hw hratio hlt).2.1
    have hpos := (ukpOptValue_eq_sSup_doublePartitionCount_pos (v := v) hw W).2.1
    omega
  exact ⟨hle, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩⟩

/-- For any nontrivial UKP (`0 < m`), the slack term `W₀(W, V)` vanishes identically for all
`W : ℤ` and `V : ℕ` (including `V = 0`), since every `d_{0,i} = -v_i < 0` (`1 ≤ i ≤ m`) and
`l₀ = -V ≤ 0` (lines 462–463). -/
theorem ukpCayleyTerm_zero_eq_zero {m : ℕ} (hm : 0 < m) {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hratio : StrictMono (ukpRatio w v)) (W : ℤ) (V : ℕ) :
    ukpCayleyTerm w v W V 0 = 0 := by
  rw [ukpCayleyTerm_def]
  refine signedScalarPartitionCount_of_lt_neg_sum _ ?_
  have ht : ukpTarget w v W V 0 = -(V : ℤ) := by
    simp [ukpTarget_def]
  let i1 : {i : Fin (m + 1) // i ≠ 0} := ⟨⟨1, by omega⟩, by intro h; simp [Fin.ext_iff] at h⟩
  have h01 : (0 : Fin (m + 1)) < i1.1 := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  have hmem : i1 ∈ univ.filter (fun i : {i : Fin (m + 1) // i ≠ 0} ↦ ukpElimWeights w v 0 i < 0) :=
    Finset.mem_filter.mpr ⟨mem_univ _, ukpElimWeights_neg_of_gt hw hratio h01⟩
  have hsum_le :
      ∑ i ∈ univ.filter (fun i : {i : Fin (m + 1) // i ≠ 0} ↦ ukpElimWeights w v 0 i < 0),
          ukpElimWeights w v 0 i ≤
        ukpElimWeights w v 0 i1 := by
    rw [← Finset.add_sum_erase _ _ hmem]
    have hnonpos :
        ∑ i ∈ (univ.filter fun i : {i : Fin (m + 1) // i ≠ 0} ↦
            ukpElimWeights w v 0 i < 0).erase i1,
          ukpElimWeights w v 0 i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦
        le_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
    linarith
  have hi1_neg : ukpElimWeights w v 0 i1 < 0 := ukpElimWeights_neg_of_gt hw hratio h01
  omega

/-- Alternating tail-shift evaluation formula for every `j : Fin (m + 1)`:
`W_j(W, V) = (-1)^(m - j) * W(l_j + ukpTailShift w v j, |d_j|)`. -/
theorem ukpCayleyTerm_eq_alternating_tail {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hratio : StrictMono (ukpRatio w v))
    (W V : ℤ) (j : Fin (m + 1)) :
    ukpCayleyTerm w v W V j =
        (-1 : ℤ) ^ (m - (j : ℕ)) *
          (scalarPartitionCount (fun i ↦ (ukpElimWeights w v j i).natAbs)
            (ukpTarget w v W V j + ukpTailShift w v j) : ℤ) ∧
      (Even (m - (j : ℕ)) → 0 ≤ ukpCayleyTerm w v W V j) ∧
      (Odd (m - (j : ℕ)) → ukpCayleyTerm w v W V j ≤ 0) := by
  have heq : ukpCayleyTerm w v W V j =
      (-1 : ℤ) ^ (m - (j : ℕ)) *
        (scalarPartitionCount (fun i ↦ (ukpElimWeights w v j i).natAbs)
          (ukpTarget w v W V j + ukpTailShift w v j) : ℤ) := by
    rw [ukpCayleyTerm_eq_signed_shift hw hratio W V j, ukpElimWeights_card_neg hw hratio j,
      ukpElimWeights_neg_filter_eq hw hratio j, ← ukpTailShift_def]
  refine ⟨heq, fun heven ↦ ?_, fun hodd ↦ ?_⟩
  · rw [heq, heven.neg_one_pow, one_mul]
    exact Int.natCast_nonneg _
  · rw [heq, hodd.neg_one_pow, neg_one_mul]
    exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)

/-- Evaluation of the top term `W_m` (lines 442–445 repaired): all `d_{m,i}` are positive,
`W_m = W(l_m, |d_m|) ≥ 0` everywhere, `0 ≤ l_m` for `0 ≤ V ≤ v_m`. -/
theorem ukpCayleyTerm_last_eq {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (hratio : StrictMono (ukpRatio w v)) (W V : ℤ) :
    ukpCayleyTerm w v W V (Fin.last m) =
        (scalarPartitionCount (fun i ↦ (ukpElimWeights w v (Fin.last m) i).natAbs)
          (ukpTarget w v W V (Fin.last m)) : ℤ) ∧
      0 ≤ ukpCayleyTerm w v W V (Fin.last m) := by
  have h := ukpCayleyTerm_eq_alternating_tail hw hratio W V (Fin.last m)
  have hsub : m - ((Fin.last m : Fin (m + 1)) : ℕ) = 0 := by simp
  rw [hsub, pow_zero, one_mul, ukpTailShift_last, add_zero] at h
  exact ⟨h.1, h.2.1 (by simp)⟩

/-- Explicit formula for `W_{m-1}` when `0 < m` (lines 450–453):
`W_{m-1}(W, V) = - W(l_{m-1} + d_{m-1, m}, |d_{m-1}|) ≤ 0`. -/
theorem ukpCayleyTerm_pred_last_eq {m : ℕ} (hm : 0 < m) {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hratio : StrictMono (ukpRatio w v)) (W V : ℤ) :
    let j : Fin (m + 1) := ⟨m - 1, by omega⟩
    let i_last : {i : Fin (m + 1) // i ≠ j} :=
      ⟨Fin.last m, fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega⟩
    ukpCayleyTerm w v W V j =
        -(scalarPartitionCount (fun i ↦ (ukpElimWeights w v j i).natAbs)
          (ukpTarget w v W V j + ukpElimWeights w v j i_last) : ℤ) ∧
      ukpCayleyTerm w v W V j ≤ 0 := by
  intro j i_last
  have h := ukpCayleyTerm_eq_alternating_tail hw hratio W V j
  have hsub : m - (j : ℕ) = 1 := by dsimp [j]; omega
  have hfilt : univ.filter (fun i : {i : Fin (m + 1) // i ≠ j} ↦ j < i.1) = {i_last} := by
    ext ⟨i, hi⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Subtype.mk.injEq, i_last]
    constructor
    · intro hlt
      apply Fin.ext
      change (j : ℕ) < (i : ℕ) at hlt
      have him : (i : ℕ) ≤ m := Fin.is_le i
      dsimp [j] at hlt
      change (i : ℕ) = m
      omega
    · rintro rfl
      change (j : ℕ) < m
      dsimp [j]; omega
  have htail : ukpTailShift w v j = ukpElimWeights w v j i_last := by
    rw [ukpTailShift_def, hfilt, Finset.sum_singleton]
  rw [hsub, pow_one, neg_one_mul, htail] at h
  exact ⟨h.1, h.2.2 (by simp)⟩

/-- Explicit repaired formula for `W_{m-2}` when `1 < m` (repairing line 456):
`W_{m-2}(W, V) = W(l_{m-2} + d_{m-2, m-1} + d_{m-2, m}, |d_{m-2}|) ≥ 0`. -/
theorem ukpCayleyTerm_sub_two_eq {m : ℕ} (hm : 1 < m) {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hratio : StrictMono (ukpRatio w v)) (W V : ℤ) :
    let j : Fin (m + 1) := ⟨m - 2, by omega⟩
    let i_pred : {i : Fin (m + 1) // i ≠ j} :=
      ⟨⟨m - 1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega⟩
    let i_last : {i : Fin (m + 1) // i ≠ j} :=
      ⟨Fin.last m, fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega⟩
    ukpCayleyTerm w v W V j =
        (scalarPartitionCount (fun i ↦ (ukpElimWeights w v j i).natAbs)
          (ukpTarget w v W V j + ukpElimWeights w v j i_pred +
            ukpElimWeights w v j i_last) : ℤ) ∧
      0 ≤ ukpCayleyTerm w v W V j := by
  intro j i_pred i_last
  have h := ukpCayleyTerm_eq_alternating_tail hw hratio W V j
  have hsub : m - (j : ℕ) = 2 := by dsimp [j]; omega
  have hne : i_pred ≠ i_last := by
    intro heq
    have := congrArg (fun x ↦ x.1.1) heq
    dsimp [i_pred, i_last] at this
    omega
  have hfilt : univ.filter (fun i : {i : Fin (m + 1) // i ≠ j} ↦ j < i.1) =
      {i_pred, i_last} := by
    ext ⟨i, hi⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hlt
      change (j : ℕ) < (i : ℕ) at hlt
      have him : (i : ℕ) ≤ m := Fin.is_le i
      dsimp [j] at hlt
      rcases (by omega : (i : ℕ) = m - 1 ∨ (i : ℕ) = m) with h1 | h2
      · left; exact Subtype.ext (Fin.ext h1)
      · right; exact Subtype.ext (Fin.ext h2)
    · rintro (h | h) <;>
        · have hv := congrArg (fun x : {i : Fin (m + 1) // i ≠ j} ↦ (x.1 : ℕ)) h
          change (j : ℕ) < (i : ℕ)
          dsimp [j, i_pred, i_last] at hv ⊢
          omega
  have htail : ukpTailShift w v j =
      ukpElimWeights w v j i_pred + ukpElimWeights w v j i_last := by
    rw [ukpTailShift_def, hfilt, Finset.sum_pair hne]
  rw [hsub, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_mul, htail, ← add_assoc] at h
  exact ⟨h.1, h.2.1 (by simp)⟩

end SignAndTermAnalysis

section IntervalSearchAndPartialSums

/-- The subintervals `ukpInterval w v W j` (`j : Fin m`) are pairwise disjoint whenever
`ukpBound w v W` is monotone. -/
theorem ukpInterval_pairwiseDisjoint {m : ℕ} {w v : Fin m → ℕ} {W : ℕ}
    (hmono : Monotone (ukpBound w v W)) :
    Pairwise fun i j : Fin m ↦ Disjoint (ukpInterval w v W i) (ukpInterval w v W j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro V hVi hVj
  rw [mem_ukpInterval] at hVi hVj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt)
    have hb := hmono hle
    omega
  · have hle : j.succ ≤ i.castSucc := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt)
    have hb := hmono hle
    omega

/-- The union of `ukpInterval w v W j` over `j : Fin m` equals `Finset.Icc 1 v_m` (notice
individual subintervals `I_j` may be empty when `v_{j-1} = v_j`). -/
theorem ukpInterval_biUnion_eq {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (hratio : StrictMono (ukpRatio w v)) (W : ℕ) :
    (univ : Finset (Fin m)).biUnion (ukpInterval w v W) =
      Finset.Icc 1 (ukpBound w v W (Fin.last m)) := by
  have hmono := ukpBound_mono hw hratio W
  ext V
  simp only [mem_biUnion, mem_univ, true_and, mem_ukpInterval, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hgt, hle⟩
    exact ⟨by omega, hle.trans (hmono (Fin.le_last j.succ))⟩
  · rintro ⟨h1, hle⟩
    let S := univ.filter fun k : Fin (m + 1) ↦ ukpBound w v W k < V
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨mem_univ _, by simp; omega⟩⟩
    let k₀ := S.max' hSne
    have hk₀_mem := Finset.max'_mem S hSne
    have hk₀_lt : ukpBound w v W k₀ < V := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_lt_m : (k₀ : ℕ) < m := by
      by_contra hge
      have hk_le := Fin.is_le k₀
      have hk_last : (Fin.last m : ℕ) = m := rfl
      have hkm : k₀ = Fin.last m := Fin.ext (by omega)
      rw [hkm] at hk₀_lt
      omega
    let j : Fin m := ⟨k₀.1, hk₀_lt_m⟩
    refine ⟨j, ?_, ?_⟩
    · simpa [j] using hk₀_lt
    · by_contra hnot
      rw [not_le] at hnot
      have hj_mem : j.succ ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, hnot⟩
      have hle_max := Finset.le_max' S j.succ hj_mem
      have hle_val : (j.succ : ℕ) ≤ (k₀ : ℕ) := hle_max
      change k₀.1 + 1 ≤ k₀.1 at hle_val
      omega

/-- Inserting `0` into the union of `ukpInterval w v W j` covers the full candidate range
`Finset.Icc 0 (ukpBound w v W (Fin.last m))` (repairing line 420 and line 470). -/
theorem ukpInterval_insert_zero_biUnion_eq {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hratio : StrictMono (ukpRatio w v)) (W : ℕ) :
    insert 0 ((univ : Finset (Fin m)).biUnion (ukpInterval w v W)) =
      Finset.Icc 0 (ukpBound w v W (Fin.last m)) := by
  rw [ukpInterval_biUnion_eq hw hratio W]
  ext V
  simp only [mem_insert, Finset.mem_Icc]
  omega

/-- Repaired partial sum formula (`\eqref{Wpartial}`, line 476): whenever `j : Fin m` and
`ukpBound w v W j.castSucc < V`, the UKP double partition count equals
`ukpPartialSum w v W V j = ∑_{k ≥ j+1} W_k(W, V)` and expands as an alternating sum of scalar
partitions with running index `k`. -/
theorem ukp_partial_sum_of_ukpBound_lt {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hcop : ∀ i : Fin m, Nat.Coprime (w i) (v i))
    (hratio : StrictMono (ukpRatio w v)) (W V : ℕ) {j : Fin m}
    (hV : ukpBound w v W j.castSucc < V) :
    (doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V : ℤ) =
        ukpPartialSum w v W V j ∧
      ukpPartialSum w v W V j =
        ∑ k ∈ univ.filter (fun k : Fin (m + 1) ↦ j.succ ≤ k),
          (-1 : ℤ) ^ (m - (k : ℕ)) *
            (scalarPartitionCount (fun i ↦ (ukpElimWeights w v k i).natAbs)
              (ukpTarget w v W V k + ukpTailShift w v k) : ℤ) := by
  have hcay := (ukp_cayleyReduction hw hcop hratio (Int.natCast_nonneg W) V).1
  rw [← Finset.sum_filter_add_sum_filter_not (s := univ)
    (p := fun k : Fin (m + 1) ↦ j.succ ≤ k)] at hcay
  have hlow0 : ∑ k ∈ univ.filter (fun k : Fin (m + 1) ↦ ¬ j.succ ≤ k),
      ukpCayleyTerm w v W V k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < j.succ := not_le.mp (Finset.mem_filter.mp hk).2
    have hk_le : k ≤ j.castSucc := Fin.le_castSucc_iff.mpr hk_lt
    exact ukpCayleyTerm_eq_zero_of_ukpBound_lt hw
      (lt_of_le_of_lt (ukpBound_mono hw hratio W hk_le) hV)
  rw [hlow0, add_zero, ← ukpPartialSum_def] at hcay
  refine ⟨hcay, ?_⟩
  rw [ukpPartialSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ (ukpCayleyTerm_eq_alternating_tail hw hratio W V k).1

/-- Specialization of `ukp_partial_sum_of_ukpBound_lt` to `V ∈ ukpInterval w v W j`. -/
theorem ukp_partial_sum_mem_interval {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hcop : ∀ i : Fin m, Nat.Coprime (w i) (v i))
    (hratio : StrictMono (ukpRatio w v)) (W V : ℕ) {j : Fin m}
    (hV : V ∈ ukpInterval w v W j) :
    (doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V : ℤ) =
        ukpPartialSum w v W V j :=
  (ukp_partial_sum_of_ukpBound_lt hw hcop hratio W V ((mem_ukpInterval w v W j V).mp hV).1).1

/-- Inside any subinterval, decreasing `V` strictly increases `l_j = W v_j - V w_j`
(lines 484–486). -/
theorem ukpTarget_strictAnti_in_V {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (W : ℕ) (j : Fin (m + 1)) :
    StrictAnti (fun V : ℤ ↦ ukpTarget w v W V j) := by
  intro V₁ V₂ hlt
  have hwj_pos : 0 < ukpWeights w j :=
    Fin.cases (by simp) (fun i ↦ by simpa using hw i) j
  dsimp only
  rw [ukpTarget_def, ukpTarget_def]
  have hmul : V₁ * (ukpWeights w j : ℤ) < V₂ * (ukpWeights w j : ℤ) :=
    mul_lt_mul_of_pos_right hlt (Int.natCast_pos.mpr hwj_pos)
  linarith

/-- Global interval-search characterization of `M(W)` (repaired Section 3.2):
`M(W)` is the supremum over `{0}` union all `V ∈ ukpInterval w v W j` where the active partial
sum `ukpPartialSum w v W V j` is strictly positive. -/
theorem ukpOptValue_eq_search {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hcop : ∀ i : Fin m, Nat.Coprime (w i) (v i))
    (hratio : StrictMono (ukpRatio w v)) (W : ℕ) :
    ukpOptValue w v W =
      sSup ((insert 0 ((univ : Finset (Fin m)).biUnion fun j : Fin m ↦
        (ukpInterval w v W j).filter fun V ↦ 0 < ukpPartialSum w v W V j) : Finset ℕ) : Set ℕ) := by
  let S : Finset ℕ := insert 0 ((univ : Finset (Fin m)).biUnion fun j : Fin m ↦
    (ukpInterval w v W j).filter fun V ↦ 0 < ukpPartialSum w v W V j)
  have hmem_iff : ∀ V : ℕ, V ∈ S ↔
      0 < doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V := by
    intro V
    simp only [S, mem_insert, mem_biUnion, mem_univ, true_and, mem_filter]
    constructor
    · rintro (rfl | ⟨j, hVj, hpos⟩)
      · exact ukp_doublePartitionCount_zero_pos hw W
      · have heq := ukp_partial_sum_mem_interval hw hcop hratio W V hVj
        omega
    · intro hpos
      by_cases hV0 : V = 0
      · exact Or.inl hV0
      · right
        have hV_le : V ≤ ukpBound w v W (Fin.last m) := by
          by_contra hgt
          rw [not_le] at hgt
          have h0 := (ukp_doublePartition_vanishes_above_last hw hratio hgt).2.1
          omega
        have hV_Icc : V ∈ Finset.Icc 1 (ukpBound w v W (Fin.last m)) :=
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hV0, hV_le⟩
        rw [← ukpInterval_biUnion_eq hw hratio W, mem_biUnion] at hV_Icc
        rcases hV_Icc with ⟨j, _, hVj⟩
        refine ⟨j, hVj, ?_⟩
        have heq := ukp_partial_sum_mem_interval hw hcop hratio W V hVj
        omega
  have hopt_mem : ukpOptValue w v W ∈ S :=
    (hmem_iff _).mpr (ukpOptValue_eq_sSup_doublePartitionCount_pos hw W).2.1
  have hSne : (S : Set ℕ).Nonempty := ⟨ukpOptValue w v W, hopt_mem⟩
  apply le_antisymm
  · exact le_csSup S.bddAbove hopt_mem
  · refine csSup_le hSne ?_
    intro V hV
    have hpos := (hmem_iff V).mp hV
    rw [← ukp_feasible_iff_doublePartitionCount_pos hw W V] at hpos
    exact ukpOptValue_le_of_feasible hw hpos

/-- Descending-search correctness (lines 481–490): the largest `V ∈ [1, v_m]` with positive active
partial sum `ukpPartialSum w v W V j > 0` equals `ukpOptValue w v W`, and if every active partial
sum on `[1, v_m]` vanishes, then `ukpOptValue w v W = 0`. -/
theorem ukpOptValue_eq_of_descending_search {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hcop : ∀ i : Fin m, Nat.Coprime (w i) (v i))
    (hratio : StrictMono (ukpRatio w v)) (W : ℕ) :
    (∀ {V : ℕ} {j : Fin m}, V ∈ ukpInterval w v W j → 0 < ukpPartialSum w v W V j →
        (∀ (V' : ℕ) (j' : Fin m), V < V' → V' ∈ ukpInterval w v W j' →
          ukpPartialSum w v W V' j' = 0) →
        ukpOptValue w v W = V) ∧
      ((∀ (j : Fin m) (V : ℕ), V ∈ ukpInterval w v W j → ukpPartialSum w v W V j = 0) →
        ukpOptValue w v W = 0) := by
  have heq := ukpOptValue_eq_search hw hcop hratio W
  let S : Finset ℕ := insert 0 ((univ : Finset (Fin m)).biUnion fun j : Fin m ↦
    (ukpInterval w v W j).filter fun V ↦ 0 < ukpPartialSum w v W V j)
  constructor
  · intro V j hVj hpos habove
    have hmem : V ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨j, mem_univ _, Finset.mem_filter.mpr ⟨hVj, hpos⟩⟩)
    rw [heq]
    apply le_antisymm
    · refine csSup_le ⟨V, hmem⟩ ?_
      rintro V' hV'
      simp only [Finset.mem_coe, mem_insert, mem_biUnion, mem_univ, true_and, mem_filter] at hV'
      rcases hV' with rfl | ⟨j', hV'j, hpos'⟩
      · exact Nat.zero_le V
      · by_contra hgt
        rw [not_le] at hgt
        have := habove V' j' hgt hV'j
        omega
    · exact le_csSup S.bddAbove hmem
  · intro hall
    rw [heq]
    have hS0 : S = {0} := by
      ext V
      simp only [S, mem_insert, mem_biUnion, mem_univ, true_and, mem_filter, mem_singleton]
      constructor
      · rintro (rfl | ⟨j, hVj, hpos⟩)
        · rfl
        · have := hall j V hVj
          omega
      · rintro rfl; left; rfl
    simp [S, hS0]

/-- Valid pruning rule in `I_{m-1}` (lines 493–495): when `1 < m`, for any `V > v_{m-2}` (in
particular `V ∈ I_{m-1}`), the double partition count is `W_m + W_{m-1}` with `W_m ≥ 0` and
`W_{m-1} ≤ 0`, so `W_m = 0` forces `W_{m-1} = 0` and `W((W, V), D) = 0`. -/
theorem ukp_I_pred_m_skip_of_last_zero {m : ℕ} (hm : 1 < m) {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hcop : ∀ i : Fin m, Nat.Coprime (w i) (v i))
    (hratio : StrictMono (ukpRatio w v)) (W V : ℕ)
    (hV : ukpBound w v W ⟨m - 2, by omega⟩ < V)
    (hlast : ukpCayleyTerm w v W V (Fin.last m) = 0) :
    ukpCayleyTerm w v W V ⟨m - 1, by omega⟩ = 0 ∧
      doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V = 0 := by
  let j : Fin m := ⟨m - 2, by omega⟩
  have hj_cast : j.castSucc = ⟨m - 2, by omega⟩ := rfl
  have hps := (ukp_partial_sum_of_ukpBound_lt hw hcop hratio W V (j := j)
    (by simpa [hj_cast] using hV)).1
  rw [ukpPartialSum_def] at hps
  have hpair : univ.filter (fun k : Fin (m + 1) ↦ j.succ ≤ k) =
      {⟨m - 1, by omega⟩, Fin.last m} := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    change m - 2 + 1 ≤ k.1 ↔ k.1 = m - 1 ∨ k.1 = m
    have hk : k.1 ≤ m := Fin.is_le k
    omega
  have hne : (⟨m - 1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [hpair, Finset.sum_pair hne, hlast, add_zero] at hps
  have hpred_le := (ukpCayleyTerm_pred_last_eq (by omega) hw hratio W V).2
  have hnonneg : 0 ≤ (doublePartitionCount (ukpWeights w)
      (fun i ↦ (ukpValues v i : ℤ)) W V : ℤ) := Int.natCast_nonneg _
  have hpred0 : ukpCayleyTerm w v W V ⟨m - 1, by omega⟩ = 0 := by omega
  have hdbl0 : doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V = 0 := by
    omega
  exact ⟨hpred0, hdbl0⟩

/-- Repaired pruning rule in `I_{m-2}` (repairing lines 496–497): when `2 < m` and `V > v_{m-3}`
(in particular `V ∈ I_{m-2}`), since `0 ≤ W_{m-2}`, strict positivity `0 < W_m + W_{m-1}` ensures
`0 < doublePartitionCount` (hence `V ≤ ukpOptValue w v W`). -/
theorem ukp_I_sub_two_accept_of_pos {m : ℕ} (hm : 2 < m) {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hcop : ∀ i : Fin m, Nat.Coprime (w i) (v i))
    (hratio : StrictMono (ukpRatio w v)) (W V : ℕ)
    (hV : ukpBound w v W ⟨m - 3, by omega⟩ < V)
    (hpos : 0 < ukpCayleyTerm w v W V (Fin.last m) + ukpCayleyTerm w v W V ⟨m - 1, by omega⟩) :
    0 < doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V ∧
      V ≤ ukpOptValue w v W := by
  let j : Fin m := ⟨m - 3, by omega⟩
  have hj_cast : j.castSucc = ⟨m - 3, by omega⟩ := rfl
  have hps := (ukp_partial_sum_of_ukpBound_lt hw hcop hratio W V (j := j)
    (by simpa [hj_cast] using hV)).1
  rw [ukpPartialSum_def] at hps
  let k2 : Fin (m + 1) := ⟨m - 2, by omega⟩
  let k1 : Fin (m + 1) := ⟨m - 1, by omega⟩
  let k0 : Fin (m + 1) := Fin.last m
  have htriple : univ.filter (fun k : Fin (m + 1) ↦ j.succ ≤ k) = {k2, k1, k0} := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    change m - 3 + 1 ≤ k.1 ↔ k.1 = m - 2 ∨ k.1 = m - 1 ∨ k.1 = m
    have hk : k.1 ≤ m := Fin.is_le k
    omega
  have h21 : k2 ≠ k1 := by intro h; have := congrArg Fin.val h; dsimp [k2, k1] at this; omega
  have h20 : k2 ≠ k0 := by intro h; have := congrArg Fin.val h; dsimp [k2, k0] at this; omega
  have h10 : k1 ≠ k0 := by intro h; have := congrArg Fin.val h; dsimp [k1, k0] at this; omega
  rw [htriple, Finset.sum_insert (by simp [h21, h20]), Finset.sum_pair h10] at hps
  have hk2_nonneg : 0 ≤ ukpCayleyTerm w v W V k2 :=
    (ukpCayleyTerm_sub_two_eq (by omega) hw hratio W V).2
  have hdbl_pos : 0 < doublePartitionCount (ukpWeights w)
      (fun i ↦ (ukpValues v i : ℤ)) W V := by
    have hZ : (0 : ℤ) < (doublePartitionCount (ukpWeights w)
        (fun i ↦ (ukpValues v i : ℤ)) W V : ℤ) := by
      dsimp [k0, k1, k2] at hps hk2_nonneg hpos ⊢
      omega
    exact_mod_cast hZ
  have hle : V ≤ ukpOptValue w v W := by
    have hf := (ukp_feasible_iff_doublePartitionCount_pos hw W V).mpr hdbl_pos
    exact ukpOptValue_le_of_feasible hw hf
  exact ⟨hdbl_pos, hle⟩

end IntervalSearchAndPartialSums

end Papers.arxiv_2506_23499
