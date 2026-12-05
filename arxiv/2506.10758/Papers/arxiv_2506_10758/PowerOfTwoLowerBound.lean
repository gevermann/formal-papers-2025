module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel C. Gutekunst, "Circulant TSP:
   Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds", arXiv:2506.10758
   (v1), https://arxiv.org/abs/2506.10758. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Order.Lattice
public import Papers.arxiv_2506_10758.CirculantPaths
public import Papers.arxiv_2506_10758.Defs
public import Papers.arxiv_2506_10758.EncodingSequences

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Papers.arxiv_2506_10758.SmallPolytopesCycleTools

/-!
# Superpolynomial Lower Bound on Vertices of `EL(2 ^ k)`

This module formalizes Table 2 (`\label{tab:BLG8}`, Section 4) and Theorem 3.3 (`\label{mainthm}`,
proved in Section 5 `\label{sec:lb}`, `main.tex` lines 572–576,
661–679, and 898–921) of Samuel C. Gutekunst, *"Circulant TSP: Vertices of the Edge-Length
Polytope and Superpolynomial Lower Bounds"* (`arXiv:2506.10758v1`), proved under standard Lean
axioms.

## Main declarations

* `blgExtendedEdgeVec`: the edge-length vector obtained by extending a BLG path with `(s ⟨k - 2,
  _⟩).isSome` by one edge of the final length in `S_k`, updating its multiplicity from `1` to `2`.
* `blgExtendedEdgeVec_mem_elCycleGenerators`: every such `blgExtendedEdgeVec` is realized by a
  Hamiltonian cycle on `K_{2 ^ k}`.
* `blgExtendedEdgeVec_mem_extremePoints`: every such `blgExtendedEdgeVec` is an extreme point
  (vertex) of `EL(2 ^ k)`, proved via Abel summation against `encodingSeqCost s`.
* `blgExtendedEdgeVec_injective`: injectivity of `s ↦ blgExtendedEdgeVec s` on `EncodingSeq k`.
* `ncard_extremePoints_edgeLengthPolytope_two_pow`: **Theorem 3.3** (`\label{mainthm}`), proving
  `2 ^ (k - 2) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) ≤ ((EL (2 ^ k)).extremePoints ℝ).ncard`
  and `2 ^ ((k ^ 2 - 3 * k - 4) / 2) < 2 ^ (k - 2) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1)`
  for `4 ≤ k`.
* `superpolynomial_extremePoints_edgeLengthPolytope_two_pow`: superpolynomial growth corollary
  `∀ C d : ℕ, ∃ K, ∀ k ≥ K, C * (2 ^ k) ^ d < ((EL (2 ^ k)).extremePoints ℝ).ncard`.
* `table2_blg8_examples`: complete verification of all `8` BLG paths on `n = 8` (`Table 2`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_10758

/-! ### 1. Extended Cycle Vectors for `EncodingSeq k` with `s_{k-2}.isSome` -/

section ExtendedCycleVec

/-- The extended edge-length vector (on `ℝ`) associated to an encoding sequence `s : EncodingSeq k`
(`2 ≤ k`): we update the multiplicity at the final slice element `xLast = s (k - 1)` from `1` to
`2`, corresponding to closing the BLG Hamiltonian path into a Hamiltonian cycle when `s (k - 2)` is
`isSome`. -/
noncomputable def blgExtendedEdgeVec {k : ℕ} (hk : 2 ≤ k) (s : EncodingSeq k) :
    Fin (2 ^ k / 2) → ℝ :=
  let xLast := ((s ⟨k - 1, by omega⟩).get (s.isSome_last (by omega))).1
  fun j ↦ (Function.update (encodingSeqEdgeVec s) xLast 2 j : ℝ)

theorem blgExtendedEdgeVec_def {k : ℕ} (hk : 2 ≤ k) (s : EncodingSeq k) :
    blgExtendedEdgeVec hk s =
      let xLast := ((s ⟨k - 1, by omega⟩).get (s.isSome_last (by omega))).1
      fun j ↦ (Function.update (encodingSeqEdgeVec s) xLast 2 j : ℝ) := by rfl

private lemma blgExtendedEdgeVec_nat_eq_update_blgEdgeVec {k : ℕ} (hk : 2 ≤ k)
    (s : EncodingSeq k) :
    let xLast := ((s ⟨k - 1, by omega⟩).get (s.isSome_last (by omega))).1
    let hn2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
    let iLast := (encodingSeqPerm s) ⟨blgStopIndex (2 ^ k) (encodingSeqPerm s) - 1,
      (Nat.sub_lt (one_le_blgStopIndex hn2 (encodingSeqPerm s)) Nat.one_pos).trans_le
        (blgStopIndex_le_half hn2 (encodingSeqPerm s))⟩
    Function.update (encodingSeqEdgeVec s) xLast 2 =
      Function.update (blgEdgeVec (2 ^ k) (encodingSeqPerm s)) iLast 2 := by
  dsimp only
  rw [blgEdgeVec_encodingSeqPerm (by omega : 1 ≤ k) s,
    encodingSeqPerm_blgStopIndex_sub_one (by omega : 1 ≤ k) s]

/-- Every `blgExtendedEdgeVec hk s` with `(s ⟨k - 2, _⟩).isSome` is the edge-length vector of a
Hamiltonian cycle on `K_{2 ^ k}`, hence belongs to `elCycleGenerators (2 ^ k)`. -/
theorem blgExtendedEdgeVec_mem_elCycleGenerators {k : ℕ} (hk : 2 ≤ k) (s : EncodingSeq k)
    (hs : (s ⟨k - 2, by omega⟩).isSome = true) :
    blgExtendedEdgeVec hk s ∈ elCycleGenerators (2 ^ k) := by
  have hk1 : 1 ≤ k := by omega
  have hn3 : 3 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  obtain ⟨C, hC_ham, hC_vec⟩ := exists_blg_extended_cycle hn3 (encodingSeqPerm s)
    (gSeq_encodingSeqPerm_blgStopIndex_sub_one hk s hs)
  refine mem_elCycleGenerators_iff.mpr ⟨⟨0, by omega⟩, C, hC_ham, ?_⟩
  ext j
  rw [hC_vec]
  dsimp only [blgExtendedEdgeVec]
  rw [blgExtendedEdgeVec_nat_eq_update_blgEdgeVec hk s]

end ExtendedCycleVec

/-! ### 2. Abel-Summation Vertex Optimality Proof -/

section VertexOptimality

private lemma abel_sum_fin {d : ℕ} (S W : ℕ → ℝ) :
    (∑ m ∈ Finset.range d, (S (m + 1) - S m) * W m) +
      (∑ m ∈ Finset.range (d - 1), S (m + 1) * (W (m + 1) - W m)) =
      S d * W (d - 1) - S 0 * W 0 := by
  cases d with
  | zero => simp
  | succ d =>
    induction d with
    | zero => simp; ring
    | succ d ih =>
      rw [Nat.add_sub_cancel] at ih ⊢
      rw [Finset.sum_range_succ (fun m ↦ (S (m + 1) - S m) * W m) (d + 1),
        Finset.sum_range_succ (fun m ↦ S (m + 1) * (W (m + 1) - W m)) d]
      linarith

private lemma two_pow_half_pos {k : ℕ} (hk : 1 ≤ k) : 0 < 2 ^ k / 2 := by
  have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

/-- Every `blgExtendedEdgeVec hk s` with `(s ⟨k - 2, _⟩).isSome` strictly minimizes the
circulant objective `encodingSeqCost s` over `elCycleGenerators (2 ^ k)`, hence is an extreme point
(vertex) of `edgeLengthPolytope (2 ^ k)`. -/
theorem blgExtendedEdgeVec_mem_extremePoints {k : ℕ} (hk : 2 ≤ k) (s : EncodingSeq k)
    (hs : (s ⟨k - 2, by omega⟩).isSome = true) :
    blgExtendedEdgeVec hk s ∈ (edgeLengthPolytope (2 ^ k)).extremePoints ℝ := by
  refine mem_extremePoints_edgeLengthPolytope_of_strict_min
    (blgExtendedEdgeVec_mem_elCycleGenerators hk s hs) (encodingSeqCost s) fun y hy hne ↦ ?_
  have hk1 : 1 ≤ k := by omega
  have hn2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
  let φ := encodingSeqPerm s
  have hstrict : IsStrictCostPerm (encodingSeqCost s) φ := isStrictCostPerm_encodingSeqPerm s
  let ℓ := blgStopIndex (2 ^ k) φ
  have hℓ1 : 1 ≤ ℓ := one_le_blgStopIndex hn2 φ
  have hℓ_half : ℓ ≤ 2 ^ k / 2 := blgStopIndex_le_half hn2 φ
  let xLast := ((s ⟨k - 1, by omega⟩).get (s.isSome_last hk1)).1
  have hxLast_pos : ((φ.symm xLast).val + 1) = ℓ := (blgStopIndex_encodingSeqPerm hk1 s).symm
  let p_nat : Fin (2 ^ k / 2) → ℕ := fun j ↦ Function.update (blgEdgeVec (2 ^ k) φ) xLast 2 j
  have hv_eq : blgExtendedEdgeVec hk s = fun j ↦ (p_nat j : ℝ) := by
    ext j; dsimp only [blgExtendedEdgeVec, p_nat]; rw [blgEdgeVec_encodingSeqPerm hk1 s]
  have hp_prefix_lt : ∀ t : ℕ, t < ℓ →
      (∑ j ∈ prefixLengthSet (2 ^ k) φ t, (p_nat j : ℝ)) =
        ((2 ^ k - gSeq (2 ^ k) φ t : ℕ) : ℝ) := by
    intro t ht
    rw [← Nat.cast_sum]; congr 1
    have hsum_blg : ∑ j ∈ prefixLengthSet (2 ^ k) φ t, blgEdgeVec (2 ^ k) φ j =
        2 ^ k - gSeq (2 ^ k) φ t := by
      have hbij : ∑ j ∈ prefixLengthSet (2 ^ k) φ t, blgEdgeVec (2 ^ k) φ j =
          ∑ m ∈ Finset.range t, (gSeq (2 ^ k) φ m - gSeq (2 ^ k) φ (m + 1)) := by
        refine Finset.sum_bij
          (fun j _ ↦ (φ.symm j).val)
          (fun j hj ↦ Finset.mem_range.mpr (mem_prefixLengthSet_iff.mp hj))
          (fun j₁ _ j₂ _ heq ↦ φ.symm.injective (Fin.ext heq))
          (fun m hm ↦ ?_)
          (fun j _ ↦ ?_)
        · have hm_lt : m < 2 ^ k / 2 := (Finset.mem_range.mp hm).trans (ht.trans_le hℓ_half)
          refine ⟨φ ⟨m, hm_lt⟩, mem_prefixLengthSet_iff.mpr ?_, ?_⟩
          · simpa using Finset.mem_range.mp hm
          · simp
        · rw [blgEdgeVec_apply]
      rw [hbij]
      clear hbij
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih (Nat.lt_of_succ_lt ht)]
        have h1 : gSeq (2 ^ k) φ (t + 1) ≤ gSeq (2 ^ k) φ t :=
          gSeq_antitone (2 ^ k) φ (Nat.le_succ t)
        have h2 : gSeq (2 ^ k) φ t ≤ 2 ^ k := by
          simpa using gSeq_antitone (2 ^ k) φ (Nat.zero_le t)
        omega
    rw [← hsum_blg]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j ≠ xLast := by
      intro heq
      rw [heq] at hj
      have h1 := mem_prefixLengthSet_iff.mp hj
      omega
    simp [p_nat, Function.update_of_ne hj_ne]
  have hp_total : (∑ j : Fin (2 ^ k / 2), (p_nat j : ℝ)) = ((2 ^ k : ℕ) : ℝ) := by
    have hmem : blgExtendedEdgeVec hk s ∈ elCycleGenerators (2 ^ k) :=
      blgExtendedEdgeVec_mem_elCycleGenerators hk s hs
    simpa [hv_eq] using (nonneg_and_sum_eq_of_mem_elCycleGenerators hmem).2
  have hp_prefix_ge : ∀ t : ℕ, ℓ ≤ t →
      (∑ j ∈ prefixLengthSet (2 ^ k) φ t, (p_nat j : ℝ)) = ((2 ^ k : ℕ) : ℝ) := by
    intro t ht
    rw [← hp_total]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
    have hj_ge : t ≤ (φ.symm j).val := by
      by_contra hlt
      exact hj_not (mem_prefixLengthSet_iff.mpr (Nat.lt_of_not_ge hlt))
    have hj_ge_ℓ : ℓ ≤ (φ.symm j).val := ht.trans hj_ge
    have hj_ne : j ≠ xLast := fun heq ↦ by rw [heq] at hj_ge_ℓ; omega
    have h0 : blgEdgeVec (2 ^ k) φ j = 0 := by
      have heq := blgEdgeVec_eq_zero_of_blgStopIndex_le hn2 φ (m := φ.symm j) hj_ge_ℓ
      simpa using heq
    dsimp only [p_nat]; rw [Function.update_of_ne hj_ne, h0, Nat.cast_zero]
  obtain ⟨hy_nn, hy_sum⟩ := nonneg_and_sum_eq_of_mem_elCycleGenerators hy
  let S : ℕ → ℝ := fun t ↦
    (∑ j ∈ prefixLengthSet (2 ^ k) φ t, (p_nat j : ℝ)) -
      ∑ j ∈ prefixLengthSet (2 ^ k) φ t, y j
  let W : ℕ → ℝ := fun m ↦ if hm : m < 2 ^ k / 2 then encodingSeqCost s (φ ⟨m, hm⟩) else 0
  have hS0 : S 0 = 0 := by simp [S]
  have hSd : S (2 ^ k / 2) = 0 := by
    simp [S, prefixLengthSet_of_half_le φ le_rfl, hp_total, hy_sum]
  have hS_nn : ∀ t : ℕ, 0 ≤ S t := fun t ↦ by
    dsimp only [S]
    by_cases ht : t < ℓ
    · rw [hp_prefix_lt t ht, sub_nonneg]
      have hg2 : 2 ≤ gSeq (2 ^ k) φ t := one_lt_gSeq_of_lt_blgStopIndex hn2 φ ht
      have hgdvd : gSeq (2 ^ k) φ t ∣ 2 ^ k := gSeq_dvd_n (2 ^ k) φ t
      have hsub : prefixLengthSet (2 ^ k) φ t ⊆
          Finset.univ.filter fun j : Fin (2 ^ k / 2) ↦ gSeq (2 ^ k) φ t ∣ j.val + 1 :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, gSeq_dvd_of_mem_prefixLengthSet hj⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hy_nn j).trans
        (sum_dvd_le_of_mem_edgeLengthPolytope hg2 hgdvd
          (elCycleGenerators_subset_edgeLengthPolytope (2 ^ k) hy))
    · have ht_ge : ℓ ≤ t := Nat.not_lt.mp ht
      rw [hp_prefix_ge t ht_ge, sub_nonneg, ← hy_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hy_nn j
  have hS_step : ∀ {m : ℕ} (hm : m < 2 ^ k / 2), S (m + 1) - S m =
      (p_nat (φ ⟨m, hm⟩) : ℝ) - y (φ ⟨m, hm⟩) := fun hm ↦ by
    dsimp only [S]
    rw [prefixLengthSet_succ_of_lt φ hm,
      Finset.sum_insert (by simp [mem_prefixLengthSet_iff]),
      Finset.sum_insert (by simp [mem_prefixLengthSet_iff])]
    ring
  have habel := abel_sum_fin (d := 2 ^ k / 2) S W
  rw [hS0, hSd, zero_mul, zero_mul, sub_self] at habel
  have hdiff_cost : (∑ m ∈ Finset.range (2 ^ k / 2), (S (m + 1) - S m) * W m) =
      (∑ j : Fin (2 ^ k / 2), encodingSeqCost s j * blgExtendedEdgeVec hk s j) -
        ∑ j : Fin (2 ^ k / 2), encodingSeqCost s j * y j := by
    rw [hv_eq, ← Equiv.sum_comp φ (fun j ↦ encodingSeqCost s j * (p_nat j : ℝ)),
      ← Equiv.sum_comp φ (fun j ↦ encodingSeqCost s j * y j), ← Finset.sum_sub_distrib,
      ← Fin.sum_univ_eq_sum_range (fun m ↦ (S (m + 1) - S m) * W m)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [W, m.isLt, ↓reduceDIte, hS_step m.isLt]; ring
  have htail_nn : 0 ≤ ∑ m ∈ Finset.range (2 ^ k / 2 - 1), S (m + 1) * (W (m + 1) - W m) :=
    Finset.sum_nonneg fun m hm ↦ by
      rw [Finset.mem_range] at hm
      refine mul_nonneg (hS_nn (m + 1)) ?_
      simp only [W, show m + 1 < 2 ^ k / 2 by omega, show m < 2 ^ k / 2 by omega, ↓reduceDIte,
        sub_nonneg]
      exact (isStrictCostPerm_iff.mp hstrict) (by simp) |>.le
  by_contra hle
  push Not at hle
  have hsum_le : ∑ m ∈ Finset.range (2 ^ k / 2 - 1), S (m + 1) * (W (m + 1) - W m) ≤ 0 := by
    linarith
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦ by
    rw [Finset.mem_range] at hm
    refine mul_nonneg (hS_nn (m + 1)) ?_
    simp only [W, show m + 1 < 2 ^ k / 2 by omega, show m < 2 ^ k / 2 by omega, ↓reduceDIte,
      sub_nonneg]
    exact (isStrictCostPerm_iff.mp hstrict) (by simp) |>.le).mp
      (le_antisymm hsum_le htail_nn)
  have hS_zero : ∀ t : ℕ, t ≤ 2 ^ k / 2 → S t = 0 := fun t ht ↦ by
    rcases eq_or_ne t 0 with rfl | ht0
    · exact hS0
    · rcases eq_or_ne t (2 ^ k / 2) with rfl | htd
      · exact hSd
      · have hm_mem : t - 1 ∈ Finset.range (2 ^ k / 2 - 1) :=
          Finset.mem_range.mpr (by omega)
        have hmul0 := hall_zero (t - 1) hm_mem
        rw [show t - 1 + 1 = t by omega] at hmul0
        have hW_pos : 0 < W t - W (t - 1) := by
          simp only [W, show t < 2 ^ k / 2 by omega, show t - 1 < 2 ^ k / 2 by omega, ↓reduceDIte,
            sub_pos]
          exact isStrictCostPerm_iff.mp hstrict (Fin.lt_def.mpr (by dsimp; omega))
        rcases mul_eq_zero.mp hmul0 with hSt | hW0
        · exact hSt
        · exact absurd hW0 hW_pos.ne'
  apply hne
  ext j
  obtain ⟨m, rfl⟩ := φ.surjective j
  have hSm0 := hS_zero m.val m.isLt.le
  have hSm1 := hS_zero (m.val + 1) m.isLt
  have hstep := hS_step m.isLt
  rw [hSm0, hSm1, sub_zero] at hstep
  rw [hv_eq]
  linarith

end VertexOptimality

/-! ### 3. Counting Distinct Extended Cycle Vectors (`≤ 2`-to-`1` Fiber Bound) -/

section FiberAndCount

private lemma blgExtendedEdgeVec_apply {k : ℕ} (hk : 2 ≤ k) (s : EncodingSeq k)
    (j : Fin (2 ^ k / 2)) :
    blgExtendedEdgeVec hk s j =
      if (s (sliceIdx k j)).map Subtype.val = some j then
        if (sliceIdx k j).val = k - 1 then 2
        else (encodingSeqEdgeVec s j : ℝ)
      else 0 := by
  have hk1 : 1 ≤ k := by omega
  let xLast := ((s ⟨k - 1, by omega⟩).get (s.isSome_last hk1)).1
  have hxLast_mem := ((s ⟨k - 1, by omega⟩).get (s.isSome_last hk1)).2
  have hxLast_idx : sliceIdx k xLast = ⟨k - 1, by omega⟩ := sliceIdx_eq_iff.mpr hxLast_mem
  have hxLast_eq : s ⟨k - 1, by omega⟩ = some ⟨xLast, hxLast_mem⟩ := by simp [xLast]
  dsimp only [blgExtendedEdgeVec]
  by_cases hj : j = xLast
  · subst hj
    have hmap : (s (sliceIdx k xLast)).map Subtype.val = some xLast := by
      rw [hxLast_idx, hxLast_eq]; rfl
    rw [Function.update_self, ite_eq_left_iff.mpr (fun h ↦ absurd hmap h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (congrArg Fin.val hxLast_idx) h)]
    norm_num
  · rw [Function.update_of_ne hj]
    by_cases hs : (s (sliceIdx k j)).map Subtype.val = some j
    · have hne_idx : (sliceIdx k j).val ≠ k - 1 := by
        intro heq
        have hidx_eq : sliceIdx k j = ⟨k - 1, by omega⟩ := Fin.ext heq
        rw [hidx_eq, hxLast_eq] at hs
        exact hj (Option.some.inj hs).symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne_idx)]
    · have h0 : encodingSeqEdgeVec s j = 0 := by
        by_contra hne0
        exact hs ((zero_lt_encodingSeqEdgeVec_iff s j).mp (Nat.pos_of_ne_zero hne0))
      rw [h0, Nat.cast_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]

theorem zero_lt_blgExtendedEdgeVec_iff {k : ℕ} (hk : 2 ≤ k) (s : EncodingSeq k)
    (j : Fin (2 ^ k / 2)) :
    0 < blgExtendedEdgeVec hk s j ↔ (s (sliceIdx k j)).map Subtype.val = some j := by
  rw [blgExtendedEdgeVec_apply]
  by_cases hm : (s (sliceIdx k j)).map Subtype.val = some j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    by_cases hlast : (sliceIdx k j).val = k - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlast h)]
      exact ⟨fun _ ↦ hm, fun _ ↦ by norm_num⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast), Nat.cast_pos,
        zero_lt_encodingSeqEdgeVec_iff]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun h ↦ absurd h hm⟩

/-- `blgExtendedEdgeVec hk` is injective on `EncodingSeq k`, since the support of
`blgExtendedEdgeVec hk s` recovers every slice choice of `s`. -/
theorem blgExtendedEdgeVec_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (blgExtendedEdgeVec hk) := fun s₁ s₂ h ↦ by
  refine EncodingSeq.ext fun idx ↦ ?_
  have hmap : ∀ j ∈ sliceSet k idx,
      (s₁ idx).map Subtype.val = some j ↔ (s₂ idx).map Subtype.val = some j := by
    intro j hj
    rw [← sliceIdx_eq_iff.mpr hj, ← zero_lt_blgExtendedEdgeVec_iff hk s₁ j, h,
      zero_lt_blgExtendedEdgeVec_iff hk s₂ j]
  cases h₁ : s₁ idx with
  | none =>
    cases h₂ : s₂ idx with
    | none => rfl
    | some y =>
      have hm := (hmap y.1 y.2).mpr (by rw [h₂]; rfl)
      rw [h₁] at hm; simp at hm
  | some x =>
    have hm := (hmap x.1 x.2).mp (by rw [h₁]; rfl)
    obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.mp hm
    rw [hy, congrArg some (Subtype.ext hyx)]

private lemma card_sliceSet_prev {k : ℕ} (hk : 4 ≤ k) :
    (sliceSet k ⟨k - 2, by omega⟩).card = 2 ^ (k - 3) := by
  simpa [show k - 2 - 1 = k - 3 by omega] using card_sliceSet k ⟨k - 2, by omega⟩

private lemma option_map_val_inj {k : ℕ} (j : Fin k) :
    Function.Injective (Option.map (Subtype.val : sliceSet k j → Fin (2 ^ k / 2))) := by
  intro a b hab
  cases a with
  | none => cases b with | none => rfl | some _ => simp at hab
  | some x => cases b with
    | none => simp at hab
    | some y =>
      simp only [Option.map_some, Option.some.injEq] at hab
      exact congrArg some (Subtype.ext hab)

private lemma option_map_get_eq {α : Type*} {β : Type*} (f : α → β) :
    ∀ (x : Option α) (hx : x.isSome = true), Option.map f x = some (f (x.get hx))
  | some _, _ => rfl

private lemma equivPrevIsSome_aux {k : ℕ} (s : EncodingSeq k)
    {j idx : Fin k} (h : j = idx) (hi : (s idx).isSome = true) :
    Option.map (Subtype.val : sliceSet k j → Fin (2 ^ k / 2)) (s j) =
      some ((s idx).get hi).1 := by
  cases h
  exact option_map_get_eq Subtype.val (s j) hi

private def equivPrevIsSome {k : ℕ} (hk : 4 ≤ k) :
    {s : EncodingSeq k // (s ⟨k - 2, by omega⟩).isSome = true} ≃
      ((i : Fin (k - 2)) → Option (sliceSet k ⟨i.val, by omega⟩)) ×
        sliceSet k ⟨k - 2, by omega⟩ × sliceSet k ⟨k - 1, by omega⟩ where
  toFun s :=
    (fun i ↦ s.1 ⟨i.val, by omega⟩,
      (s.1 ⟨k - 2, by omega⟩).get s.2,
      (s.1 ⟨k - 1, by omega⟩).get (s.1.isSome_last (by omega)))
  invFun p :=
    ⟨{ toFun := fun j ↦
        if hj1 : j.val < k - 2 then p.1 ⟨j.val, hj1⟩
        else if hj2 : j.val = k - 2 then
          some ⟨p.2.1.1, mem_sliceSet_iff.mpr <| by
            rw [hj2]; exact mem_sliceSet_iff.mp p.2.1.2⟩
        else
          some ⟨p.2.2.1, mem_sliceSet_iff.mpr <| by
            have hj3 : j.val = k - 1 := by have := j.isLt; omega
            rw [hj3]; exact mem_sliceSet_iff.mp p.2.2.2⟩
       isSome_of_succ_eq := fun j hj ↦ by
         have hlt1 : ¬ j.val < k - 2 := by omega
         have hne2 : j.val ≠ k - 2 := by omega
         simp [hlt1, hne2] }, by
      have hlt1 : ¬ (k - 2 : ℕ) < k - 2 := Nat.lt_irrefl _
      simp⟩
  left_inv s := Subtype.ext <| EncodingSeq.ext fun j ↦ by
    dsimp
    split_ifs with hj1 hj2
    · rfl
    · refine option_map_val_inj j ?_
      rw [Option.map_some, equivPrevIsSome_aux s.1 (Fin.ext hj2) s.2]
    · refine option_map_val_inj j ?_
      have hj3 : j.val = (⟨k - 1, by omega⟩ : Fin k).val := by
        have hjlt := j.isLt; dsimp; omega
      rw [Option.map_some, equivPrevIsSome_aux s.1 (Fin.ext hj3) (s.1.isSome_last (by omega))]
  right_inv p := by
    rcases p with ⟨f, a, b⟩
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · dsimp; simp [i.isLt]
    · dsimp; simp
    · have h1 : ¬ (⟨k - 1, by omega⟩ : Fin k).val < k - 2 := by dsimp; omega
      have h2 : (⟨k - 1, by omega⟩ : Fin k).val ≠ k - 2 := by dsimp; omega
      dsimp; simp [h1, h2]

/-- Exact number of encoding sequences `s : EncodingSeq k` (`4 ≤ k`) with
`(s ⟨k - 2, _⟩).isSome`. -/
theorem card_encodingSeq_prev_isSome (k : ℕ) (hk : 4 ≤ k) :
    (Finset.univ.filter fun s : EncodingSeq k ↦
      (s ⟨k - 2, by omega⟩).isSome = true).card =
      2 ^ k * 2 ^ (k - 3) * ∏ i ∈ Finset.Icc 1 (k - 4), (2 ^ i + 1) := by
  have hsub : (Finset.univ.filter fun s : EncodingSeq k ↦
      (s ⟨k - 2, by omega⟩).isSome = true).card =
      Fintype.card {s : EncodingSeq k // (s ⟨k - 2, by omega⟩).isSome = true} := by
    rw [Fintype.card_subtype]
  rw [hsub, Fintype.card_congr (equivPrevIsSome hk), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_pi]
  simp_rw [Fintype.card_option, Fintype.card_coe]
  rw [card_sliceSet_prev hk, card_sliceSet_last (by omega : 2 ≤ k)]
  have hprod : (∏ i : Fin (k - 2), ((sliceSet k ⟨i.val, by omega⟩).card + 1)) =
      2 * 2 * ∏ i ∈ Finset.Icc 1 (k - 4), (2 ^ i + 1) := by
    have heq_fn : (∏ i : Fin (k - 2), ((sliceSet k ⟨i.val, by omega⟩).card + 1)) =
        ∏ m ∈ Finset.range (k - 2), (2 ^ (m - 1) + 1) := by
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [card_sliceSet]
    have hsplit : Finset.range (k - 2) =
        insert 0 (insert 1 ((Finset.Icc 1 (k - 4)).image (fun i ↦ i + 1))) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
      refine ⟨fun hm ↦ ?_, ?_⟩
      · rcases eq_or_ne m 0 with rfl | hm0
        · exact Or.inl rfl
        rcases eq_or_ne m 1 with rfl | hm1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩)
      · rintro (rfl | rfl | ⟨i, ⟨_, _⟩, rfl⟩) <;> omega
    rw [heq_fn, hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_image (fun a _ b _ hab ↦ by omega)]
    simp only [Nat.zero_sub, Nat.sub_self, pow_zero, Nat.add_sub_cancel]; ring
  rw [hprod]
  have h2k : 2 * 2 * 2 ^ (k - 2) = 2 ^ k := by
    rw [show (2 : ℕ) * 2 = 2 ^ 2 by rfl, ← pow_add, show 2 + (k - 2) = k by omega]
  calc (2 * 2 * ∏ i ∈ Finset.Icc 1 (k - 4), (2 ^ i + 1)) * (2 ^ (k - 3) * 2 ^ (k - 2))
      = (2 * 2 * 2 ^ (k - 2)) * 2 ^ (k - 3) * ∏ i ∈ Finset.Icc 1 (k - 4), (2 ^ i + 1) := by ring
    _ = 2 ^ k * 2 ^ (k - 3) * ∏ i ∈ Finset.Icc 1 (k - 4), (2 ^ i + 1) := by rw [h2k]

/-- Lower bound comparing `{s | (s ⟨k - 2, _⟩).isSome}` to `(1 / 2) * |EncodingSeq k|`. -/
theorem half_card_encodingSeq_le_prev_isSome (k : ℕ) (hk : 4 ≤ k) :
    2 ^ (k - 1) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) ≤
      (Finset.univ.filter fun s : EncodingSeq k ↦ (s ⟨k - 2, by omega⟩).isSome = true).card := by
  rw [card_encodingSeq_prev_isSome k hk]
  have hsplit : Finset.Icc 1 (k - 3) = insert (k - 3) (Finset.Icc 1 (k - 4)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp; omega)]
  have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have h2 : 2 ^ (k - 3) + 1 ≤ 2 * 2 ^ (k - 3) := by
    have : 2 ^ 1 ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  calc 2 ^ (k - 1) * ((2 ^ (k - 3) + 1) * ∏ i ∈ Finset.Icc 1 (k - 4), (2 ^ i + 1))
      ≤ 2 ^ (k - 1) * ((2 * 2 ^ (k - 3)) * ∏ i ∈ Finset.Icc 1 (k - 4), (2 ^ i + 1)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
    _ = 2 ^ k * 2 ^ (k - 3) * ∏ i ∈ Finset.Icc 1 (k - 4), (2 ^ i + 1) := by
        rw [hpow]; ring

/-- **Theorem 3.3** (`\label{mainthm}`): for `4 ≤ k`, the edge-length polytope `EL(2 ^ k)` has at
least `2 ^ (k - 2) * ∏ i ∈ Icc 1 (k - 3), (2 ^ i + 1)` vertices, and this count strictly exceeds
`2 ^ ((k ^ 2 - 3 * k - 4) / 2)`. -/
theorem ncard_extremePoints_edgeLengthPolytope_two_pow {k : ℕ} (hk : 4 ≤ k) :
    2 ^ (k - 2) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) ≤
        ((edgeLengthPolytope (2 ^ k)).extremePoints ℝ).ncard ∧
      2 ^ ((k ^ 2 - 3 * k - 4) / 2) <
        2 ^ (k - 2) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) := by
  classical
  have hk2 : 2 ≤ k := by omega
  let F := Finset.univ.filter fun s : EncodingSeq k ↦ (s ⟨k - 2, by omega⟩).isSome = true
  let img := F.image (blgExtendedEdgeVec hk2)
  have himg_sub : (img : Set (Fin (2 ^ k / 2) → ℝ)) ⊆
      (edgeLengthPolytope (2 ^ k)).extremePoints ℝ := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_image] at hv
    obtain ⟨s, hsF, rfl⟩ := hv
    exact blgExtendedEdgeVec_mem_extremePoints hk2 s (Finset.mem_filter.mp hsF).2
  have himg_card : img.card = F.card :=
    Finset.card_image_of_injOn fun _ _ _ _ heq ↦ blgExtendedEdgeVec_injective hk2 heq
  have hfin : ((edgeLengthPolytope (2 ^ k)).extremePoints ℝ).Finite := by
    let boxFin : Finset (Fin (2 ^ k / 2) → ℝ) :=
      (Fintype.piFinset fun _ : Fin (2 ^ k / 2) ↦ Finset.range (2 ^ k + 1)).image
        fun f i ↦ (f i : ℝ)
    have hgen_sub : elCycleGenerators (2 ^ k) ⊆ (boxFin : Set (Fin (2 ^ k / 2) → ℝ)) := by
      intro x hx
      rw [mem_elCycleGenerators_iff] at hx
      obtain ⟨u, p, hp, rfl⟩ := hx
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨p.edgeLengthVec, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, rfl⟩
      have hle_sum := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (p.edgeLengthVec j))
        (Finset.mem_univ i)
      have hlen_p : p.length = 2 ^ k := by simpa using hp.length_eq
      rw [p.sum_edgeLengthVec_eq_length, hlen_p] at hle_sum
      exact Nat.lt_succ_of_le hle_sum
    have hext_sub : (edgeLengthPolytope (2 ^ k)).extremePoints ℝ ⊆
        (boxFin : Set (Fin (2 ^ k / 2) → ℝ)) := by
      rw [edgeLengthPolytope_eq_convexHull]
      exact extremePoints_convexHull_subset.trans hgen_sub
    exact boxFin.finite_toSet.subset hext_sub
  have hle_ncard : F.card ≤ ((edgeLengthPolytope (2 ^ k)).extremePoints ℝ).ncard := by
    rw [← himg_card, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard himg_sub hfin
  have hhalf : 2 ^ (k - 2) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) ≤
      2 ^ (k - 1) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨hhalf.trans ((half_card_encodingSeq_le_prev_isSome k hk).trans hle_ncard), ?_⟩
  have hblg := two_pow_lt_blgPathCount k hk
  have hexp : (k ^ 2 - 3 * k - 4) / 2 + 2 = (k ^ 2 - 3 * k) / 2 := by
    have hsq : 4 ≤ k ^ 2 - 3 * k := by
      have : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk
      rw [sq]; omega
    omega
  have hpow4 : (4 : ℕ) = 2 ^ 2 := rfl
  have hk_eq : 2 ^ (k - 2) * 2 ^ 2 = 2 ^ k := by
    rw [← pow_add, show k - 2 + 2 = k by omega]
  have hmul4 : 2 ^ ((k ^ 2 - 3 * k - 4) / 2) * 4 <
      (2 ^ (k - 2) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1)) * 4 := by
    have hrhs : 2 ^ k * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) =
        (2 ^ (k - 2) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1)) * 4 := by
      calc 2 ^ k * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1)
          = (2 ^ (k - 2) * 2 ^ 2) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) := by rw [hk_eq]
        _ = (2 ^ (k - 2) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1)) * 4 := by
          rw [← hpow4]; ring
    calc 2 ^ ((k ^ 2 - 3 * k - 4) / 2) * 4
        = 2 ^ ((k ^ 2 - 3 * k - 4) / 2 + 2) := by rw [hpow4, ← pow_add]
      _ = 2 ^ ((k ^ 2 - 3 * k) / 2) := by rw [hexp]
      _ < 2 ^ k * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1) := hblg
      _ = (2 ^ (k - 2) * ∏ i ∈ Finset.Icc 1 (k - 3), (2 ^ i + 1)) * 4 := hrhs
  omega

/-- Superpolynomial lower bound on the vertices of `EL(2 ^ k)`: for every `C d : ℕ`, there is
`K` such that `C * (2 ^ k) ^ d < ((EL (2 ^ k)).extremePoints ℝ).ncard` for all `k ≥ K`. -/
theorem superpolynomial_extremePoints_edgeLengthPolytope_two_pow (C d : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      C * (2 ^ k) ^ d < ((edgeLengthPolytope (2 ^ k)).extremePoints ℝ).ncard := by
  refine ⟨max 4 (2 * C + 2 * d + 9), fun k hk ↦ ?_⟩
  have hk4 : 4 ≤ k := (le_max_left _ _).trans hk
  have hkB : 2 * C + 2 * d + 9 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨hle, hlt⟩ := ncard_extremePoints_edgeLengthPolytope_two_pow hk4
  have hC : C < 2 ^ C := Nat.lt_two_pow_self
  have hbound : C + k * d < (k ^ 2 - 3 * k - 4) / 2 := by
    have hmul : (2 * C + 2 * d + 9) * k ≤ k * k := Nat.mul_le_mul_right k hkB
    have hk2 : 2 * (C + k * d) + 2 + 3 * k + 4 ≤ k ^ 2 := by rw [sq]; nlinarith
    omega
  have hpow : C * (2 ^ k) ^ d < 2 ^ ((k ^ 2 - 3 * k - 4) / 2) := by
    calc C * (2 ^ k) ^ d
        < 2 ^ C * (2 ^ k) ^ d := Nat.mul_lt_mul_of_pos_right hC (pow_pos (by positivity) d)
      _ = 2 ^ (C + k * d) := by rw [← pow_mul, ← pow_add]
      _ < 2 ^ ((k ^ 2 - 3 * k - 4) / 2) := Nat.pow_lt_pow_right (by decide) hbound
  exact hpow.trans (hlt.trans_le hle)

end FiberAndCount

/-! ### 4. Explicit Enumeration of Table 2 (`n = 8`, `\label{tab:BLG8}`) -/

section Table2BLG8

private def e4_8 : sliceSet 3 ⟨0, by decide⟩ := ⟨⟨3, by decide⟩, mem_sliceSet_iff.mpr (by decide)⟩
private def e2_8 : sliceSet 3 ⟨1, by decide⟩ := ⟨⟨1, by decide⟩, mem_sliceSet_iff.mpr (by decide)⟩
private def e1_8 : sliceSet 3 ⟨2, by decide⟩ := ⟨⟨0, by decide⟩, mem_sliceSet_iff.mpr (by decide)⟩
private def e3_8 : sliceSet 3 ⟨2, by decide⟩ := ⟨⟨2, by decide⟩, mem_sliceSet_iff.mpr (by decide)⟩

private def encSeq3 (o0 : Option (sliceSet 3 ⟨0, by decide⟩))
    (o1 : Option (sliceSet 3 ⟨1, by decide⟩))
    (x2 : sliceSet 3 ⟨2, by decide⟩) : EncodingSeq 3 where
  toFun i := match i with
    | ⟨0, _⟩ => o0
    | ⟨1, _⟩ => o1
    | ⟨2, _⟩ => some x2
  isSome_of_succ_eq i hi := by fin_cases i <;> simp_all

private lemma encSeq3_0 (o0 : Option (sliceSet 3 ⟨0, by decide⟩))
    (o1 : Option (sliceSet 3 ⟨1, by decide⟩)) (x2 : sliceSet 3 ⟨2, by decide⟩) :
    encSeq3 o0 o1 x2 ⟨0, by decide⟩ = o0 := rfl

private lemma encSeq3_1 (o0 : Option (sliceSet 3 ⟨0, by decide⟩))
    (o1 : Option (sliceSet 3 ⟨1, by decide⟩)) (x2 : sliceSet 3 ⟨2, by decide⟩) :
    encSeq3 o0 o1 x2 ⟨1, by decide⟩ = o1 := rfl

private lemma encSeq3_2 (o0 : Option (sliceSet 3 ⟨0, by decide⟩))
    (o1 : Option (sliceSet 3 ⟨1, by decide⟩)) (x2 : sliceSet 3 ⟨2, by decide⟩) :
    encSeq3 o0 o1 x2 ⟨2, by decide⟩ = some x2 := rfl

private lemma encSeq3_eq_iff {o0 o0' : Option (sliceSet 3 ⟨0, by decide⟩)}
    {o1 o1' : Option (sliceSet 3 ⟨1, by decide⟩)}
    {x2 x2' : sliceSet 3 ⟨2, by decide⟩} :
    encSeq3 o0 o1 x2 = encSeq3 o0' o1' x2' ↔ o0 = o0' ∧ o1 = o1' ∧ x2 = x2' :=
  ⟨fun h ↦ ⟨congrArg (fun s ↦ s ⟨0, by decide⟩) h,
    congrArg (fun s ↦ s ⟨1, by decide⟩) h,
    Option.some.inj (congrArg (fun s ↦ s ⟨2, by decide⟩) h)⟩,
   fun ⟨h0, h1, h2⟩ ↦ by subst h0; subst h1; subst h2; rfl⟩

private lemma sliceSet3_0_eq (x : sliceSet 3 ⟨0, by decide⟩) : x = e4_8 := by
  obtain ⟨⟨v, hv⟩, hx⟩ := x
  have hgcd : Nat.gcd 8 (v + 1) = 4 := by simpa using mem_sliceSet_iff.mp hx
  interval_cases v
  · exact absurd hgcd (by decide)
  · exact absurd hgcd (by decide)
  · exact absurd hgcd (by decide)
  · exact Subtype.ext (Fin.ext rfl)

private lemma sliceSet3_1_eq (x : sliceSet 3 ⟨1, by decide⟩) : x = e2_8 := by
  obtain ⟨⟨v, hv⟩, hx⟩ := x
  have hgcd : Nat.gcd 8 (v + 1) = 2 := by simpa using mem_sliceSet_iff.mp hx
  interval_cases v
  · exact absurd hgcd (by decide)
  · exact Subtype.ext (Fin.ext rfl)
  · exact absurd hgcd (by decide)
  · exact absurd hgcd (by decide)

private lemma sliceSet3_2_eq (x : sliceSet 3 ⟨2, by decide⟩) : x = e1_8 ∨ x = e3_8 := by
  obtain ⟨⟨v, hv⟩, hx⟩ := x
  have hgcd : Nat.gcd 8 (v + 1) = 1 := by simpa using mem_sliceSet_iff.mp hx
  interval_cases v
  · exact Or.inl (Subtype.ext (Fin.ext rfl))
  · exact absurd hgcd (by decide)
  · exact Or.inr (Subtype.ext (Fin.ext rfl))
  · exact absurd hgcd (by decide)

private lemma sliceIdx3_0 : sliceIdx 3 ⟨0, by decide⟩ = ⟨2, by decide⟩ :=
  sliceIdx_eq_iff.mpr (mem_sliceSet_iff.mpr (by decide))

private lemma sliceIdx3_1 : sliceIdx 3 ⟨1, by decide⟩ = ⟨1, by decide⟩ :=
  sliceIdx_eq_iff.mpr (mem_sliceSet_iff.mpr (by decide))

private lemma sliceIdx3_2 : sliceIdx 3 ⟨2, by decide⟩ = ⟨2, by decide⟩ :=
  sliceIdx_eq_iff.mpr (mem_sliceSet_iff.mpr (by decide))

private lemma sliceIdx3_3 : sliceIdx 3 ⟨3, by decide⟩ = ⟨0, by decide⟩ :=
  sliceIdx_eq_iff.mpr (mem_sliceSet_iff.mpr (by decide))

private lemma prevExp_encSeq3_0 (o0 : Option (sliceSet 3 ⟨0, by decide⟩))
    (o1 : Option (sliceSet 3 ⟨1, by decide⟩)) (x2 : sliceSet 3 ⟨2, by decide⟩) :
    encodingSeqPrevExp (encSeq3 o0 o1 x2) ⟨0, by decide⟩ = 3 := by
  rw [encodingSeqPrevExp_def]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact absurd (Finset.mem_filter.mp hj).2.1 (Fin.not_lt_zero j)
  · rfl

private lemma prevExp_encSeq3_1 (o0 : Option (sliceSet 3 ⟨0, by decide⟩))
    (o1 : Option (sliceSet 3 ⟨1, by decide⟩)) (x2 : sliceSet 3 ⟨2, by decide⟩) :
    encodingSeqPrevExp (encSeq3 o0 o1 x2) ⟨1, by decide⟩ =
      if o0.isSome then 2 else 3 := by
  rw [encodingSeqPrevExp_def]
  let F := Finset.univ.filter fun j : Fin 3 ↦ j < ⟨1, by decide⟩ ∧ (encSeq3 o0 o1 x2 j).isSome
  cases o0 with
  | none =>
    have hem : ¬ F.Nonempty := fun ⟨j, hj⟩ ↦ by
      fin_cases j <;> simp_all [F, encSeq3, Fin.lt_def]
    simp only [F, hem, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  | some a =>
    have h0 : ⟨0, by decide⟩ ∈ F := by simp [F, encSeq3, Fin.lt_def]
    have hne : F.Nonempty := ⟨_, h0⟩
    have hmax : F.max' hne = ⟨0, by decide⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (Finset.mem_filter.mp (F.max'_mem hne)).2.1)
    simp only [F, hne, ↓reduceDIte, hmax, Option.isSome_some, ↓reduceIte]

private lemma prevExp_encSeq3_2 (o0 : Option (sliceSet 3 ⟨0, by decide⟩))
    (o1 : Option (sliceSet 3 ⟨1, by decide⟩)) (x2 : sliceSet 3 ⟨2, by decide⟩) :
    encodingSeqEdgeVec (encSeq3 o0 o1 x2) x2.1 =
      if o1.isSome then 1 else if o0.isSome then 3 else 7 := by
  rw [encodingSeqEdgeVec_apply_of_eq (encSeq3 o0 o1 x2) (encSeq3_2 o0 o1 x2)]
  let F := Finset.univ.filter fun j : Fin 3 ↦
    j < ⟨2, by decide⟩ ∧ (encSeq3 o0 o1 x2 j).isSome
  have hprev : encodingSeqPrevExp (encSeq3 o0 o1 x2) ⟨2, by decide⟩ =
      if o1.isSome then 1 else if o0.isSome then 2 else 3 := by
    rw [encodingSeqPrevExp_def]
    have hmem (j : Fin 3) : j ∈ F ↔
        (j = ⟨0, by decide⟩ ∧ o0.isSome = true) ∨
        (j = ⟨1, by decide⟩ ∧ o1.isSome = true) := by
      fin_cases j <;> simp [F, encSeq3, Fin.lt_def]
    cases o1 with
    | some b =>
      have h1 : ⟨1, by decide⟩ ∈ F := (hmem _).mpr (Or.inr ⟨rfl, rfl⟩)
      have hne : F.Nonempty := ⟨_, h1⟩
      have hmax : F.max' hne = ⟨1, by decide⟩ := by
        refine le_antisymm ?_ (Finset.le_max' F _ h1)
        exact Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp (F.max'_mem hne)).2.1)
      simp only [F, hne, ↓reduceDIte, hmax, Option.isSome_some, ↓reduceIte]
    | none =>
      cases o0 with
      | some a =>
        have h0 : ⟨0, by decide⟩ ∈ F := (hmem _).mpr (Or.inl ⟨rfl, rfl⟩)
        have hne : F.Nonempty := ⟨_, h0⟩
        have hmax : F.max' hne = ⟨0, by decide⟩ := by
          rcases (hmem _).mp (F.max'_mem hne) with ⟨h0', _⟩ | ⟨_, h1'⟩
          · exact h0'
          · simp at h1'
        simp only [F, hne, ↓reduceDIte, hmax, Option.isSome_none, Option.isSome_some,
          Bool.false_eq_true, ↓reduceIte]
      | none =>
        have hem : ¬ F.Nonempty := fun ⟨j, hj⟩ ↦ by
          rcases (hmem j).mp hj with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
        simp only [F, hem, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [hprev]; split_ifs <;> simp

private lemma encodingSeqEdgeVec_encSeq3 (o0 : Option (sliceSet 3 ⟨0, by decide⟩))
    (o1 : Option (sliceSet 3 ⟨1, by decide⟩)) (x2 : sliceSet 3 ⟨2, by decide⟩) (j : Fin 4) :
    encodingSeqEdgeVec (encSeq3 o0 o1 x2) j =
      match j with
      | ⟨0, _⟩ => if x2 = e1_8 then if o1.isSome then 1 else if o0.isSome then 3 else 7 else 0
      | ⟨1, _⟩ => if o1.isSome then if o0.isSome then 2 else 6 else 0
      | ⟨2, _⟩ => if x2 = e3_8 then if o1.isSome then 1 else if o0.isSome then 3 else 7 else 0
      | ⟨3, _⟩ => if o0.isSome then 4 else 0 := by
  have he1_ne : e1_8 ≠ e3_8 := fun h ↦ by
    have := congrArg (fun x : sliceSet 3 ⟨2, by decide⟩ ↦ x.1.val) h
    simp [e1_8, e3_8] at this
  fin_cases j
  · rcases sliceSet3_2_eq x2 with rfl | rfl
    · simpa [e1_8] using prevExp_encSeq3_2 o0 o1 e1_8
    · change encodingSeqEdgeVec (encSeq3 o0 o1 e3_8) ⟨0, by decide⟩ =
        if e3_8 = e1_8 then if o1.isSome then 1 else if o0.isSome then 3 else 7 else 0
      rw [ite_eq_right he1_ne.symm, encodingSeqEdgeVec_apply, sliceIdx3_0, encSeq3_2]
      exact ite_eq_right_iff.mpr fun h ↦ by
        have hv := congrArg Fin.val (Option.some.inj h); simp [e3_8] at hv
  · cases o1 with
    | none =>
      change encodingSeqEdgeVec (encSeq3 o0 none x2) ⟨1, by decide⟩ = _
      rw [encodingSeqEdgeVec_apply, sliceIdx3_1, encSeq3_1]
      simp
    | some a =>
      have ha := sliceSet3_1_eq a; subst ha
      have h1 := encodingSeqEdgeVec_apply_of_eq (encSeq3 o0 (some e2_8) x2)
        (encSeq3_1 o0 (some e2_8) x2)
      rw [prevExp_encSeq3_1] at h1
      cases o0 <;> simpa [e2_8] using h1
  · rcases sliceSet3_2_eq x2 with rfl | rfl
    · change encodingSeqEdgeVec (encSeq3 o0 o1 e1_8) ⟨2, by decide⟩ =
        if e1_8 = e3_8 then if o1.isSome then 1 else if o0.isSome then 3 else 7 else 0
      rw [ite_eq_right he1_ne, encodingSeqEdgeVec_apply, sliceIdx3_2, encSeq3_2]
      exact ite_eq_right_iff.mpr fun h ↦ by
        have hv := congrArg Fin.val (Option.some.inj h); simp [e1_8] at hv
    · simpa [e3_8] using prevExp_encSeq3_2 o0 o1 e3_8
  · cases o0 with
    | none =>
      rw [encodingSeqEdgeVec_apply, sliceIdx3_3, encSeq3_0]
      simp
    | some a =>
      have ha := sliceSet3_0_eq a; subst ha
      have h0 := encodingSeqEdgeVec_apply_of_eq (encSeq3 (some e4_8) o1 x2)
        (encSeq3_0 (some e4_8) o1 x2)
      rw [prevExp_encSeq3_0] at h0
      simpa [e4_8] using h0

private lemma blgExtendedEdgeVec_encSeq3 (o0 : Option (sliceSet 3 ⟨0, by decide⟩))
    (o1 : Option (sliceSet 3 ⟨1, by decide⟩)) (x2 : sliceSet 3 ⟨2, by decide⟩) (j : Fin 4) :
    blgExtendedEdgeVec (by decide : 2 ≤ 3) (encSeq3 o0 o1 x2) j =
      if j = x2.1 then 2 else (encodingSeqEdgeVec (encSeq3 o0 o1 x2) j : ℝ) := by
  have hxLast : ((encSeq3 o0 o1 x2 ⟨3 - 1, by decide⟩).get
      ((encSeq3 o0 o1 x2).isSome_last (by decide))).1 = x2.1 := rfl
  rw [blgExtendedEdgeVec_def]
  dsimp only
  rw [hxLast]
  by_cases hj : j = x2.1 <;> simp [hj]

private lemma blgEdgeVec_eight_pos_iff {c : Fin 4 → ℝ} {φ : Equiv.Perm (Fin (8 / 2))}
    (hφ : IsStrictCostPerm (n := 8) c φ) (i : Fin (2 ^ 3 / 2)) :
    0 < blgEdgeVec (2 ^ 3) φ i ↔
      match i.val with
      | 0 => c 0 < c 2
      | 1 => c 1 < c 0 ∧ c 1 < c 2
      | 2 => c 2 < c 0
      | _ => c 3 < c 1 ∧ c 3 < c 0 ∧ c 3 < c 2 := by
  have hcinj : Function.Injective c := fun a b hab ↦
    φ.symm.injective ((isStrictCostPerm_iff.mp hφ).injective (by simpa using hab))
  have hcne : ∀ {a b : Fin 4}, a ≠ b → c a ≠ c b := fun h heq ↦ h (hcinj heq)
  rcases i with ⟨iv, hiv⟩
  have hiv4 : iv < 4 := hiv
  interval_cases iv
  · change 0 < blgEdgeVec (2 ^ 3) φ e1_8.1 ↔ c 0 < c 2
    constructor
    · intro hpos
      by_contra hnot
      have hlt : c 2 < c 0 := lt_of_le_of_ne (le_of_not_gt hnot) (hcne (by decide))
      have h0 := blgEdgeVec_eq_zero_of_mem_sliceSet_of_cost_lt hφ e3_8.2 e1_8.2 hlt
      exact (Nat.pos_iff_ne_zero.mp hpos) h0
    · intro h02
      refine (zero_lt_blgEdgeVec_iff_lt_higher_slices hφ e1_8.2 fun j hj ↦ ?_).mpr
        fun idx' hlt ↦ False.elim (by
          rw [Fin.lt_def] at hlt; dsimp at hlt; have := idx'.isLt; omega)
      rcases sliceSet3_2_eq ⟨j, hj⟩ with h | h
      · have hj' : j = e1_8.1 := congrArg Subtype.val h
        rw [hj']
      · have hj' : j = e3_8.1 := congrArg Subtype.val h
        rw [hj']; exact h02.le
  · change 0 < blgEdgeVec (2 ^ 3) φ e2_8.1 ↔ c 1 < c 0 ∧ c 1 < c 2
    rw [zero_lt_blgEdgeVec_iff_lt_higher_slices hφ e2_8.2 fun j hj ↦ by
      have hj' : j = e2_8.1 := congrArg Subtype.val (sliceSet3_1_eq ⟨j, hj⟩)
      rw [hj']]
    refine ⟨fun h ↦ ⟨h ⟨2, by decide⟩ (by decide) e1_8.1 e1_8.2,
      h ⟨2, by decide⟩ (by decide) e3_8.1 e3_8.2⟩, fun ⟨h10, h12⟩ idx' hlt j hj ↦ ?_⟩
    have hidx : idx' = ⟨2, by decide⟩ := Fin.ext (by
      rw [Fin.lt_def] at hlt; dsimp at hlt ⊢; have := idx'.isLt; omega)
    subst hidx
    rcases sliceSet3_2_eq ⟨j, hj⟩ with h | h
    · have hj' : j = e1_8.1 := congrArg Subtype.val h
      rw [hj']; exact h10
    · have hj' : j = e3_8.1 := congrArg Subtype.val h
      rw [hj']; exact h12
  · change 0 < blgEdgeVec (2 ^ 3) φ e3_8.1 ↔ c 2 < c 0
    constructor
    · intro hpos
      by_contra hnot
      have hlt : c 0 < c 2 := lt_of_le_of_ne (le_of_not_gt hnot) (hcne (by decide))
      have h0 := blgEdgeVec_eq_zero_of_mem_sliceSet_of_cost_lt hφ e1_8.2 e3_8.2 hlt
      exact (Nat.pos_iff_ne_zero.mp hpos) h0
    · intro h20
      refine (zero_lt_blgEdgeVec_iff_lt_higher_slices hφ e3_8.2 fun j hj ↦ ?_).mpr
        fun idx' hlt ↦ False.elim (by
          rw [Fin.lt_def] at hlt; dsimp at hlt; have := idx'.isLt; omega)
      rcases sliceSet3_2_eq ⟨j, hj⟩ with h | h
      · have hj' : j = e1_8.1 := congrArg Subtype.val h
        rw [hj']; exact h20.le
      · have hj' : j = e3_8.1 := congrArg Subtype.val h
        rw [hj']
  · change 0 < blgEdgeVec (2 ^ 3) φ e4_8.1 ↔ c 3 < c 1 ∧ c 3 < c 0 ∧ c 3 < c 2
    rw [zero_lt_blgEdgeVec_iff_lt_higher_slices hφ e4_8.2 fun j hj ↦ by
      have hj' : j = e4_8.1 := congrArg Subtype.val (sliceSet3_0_eq ⟨j, hj⟩)
      rw [hj']]
    refine ⟨fun h ↦ ⟨h ⟨1, by decide⟩ (by decide) e2_8.1 e2_8.2,
      h ⟨2, by decide⟩ (by decide) e1_8.1 e1_8.2,
      h ⟨2, by decide⟩ (by decide) e3_8.1 e3_8.2⟩, fun ⟨h31, h30, h32⟩ idx' hlt j hj ↦ ?_⟩
    rcases idx' with ⟨iv', hiv'⟩
    have hiv_pos : 0 < iv' := hlt
    interval_cases iv'
    · have hj' : j = e2_8.1 := congrArg Subtype.val (sliceSet3_1_eq ⟨j, hj⟩)
      rw [hj']; exact h31
    · rcases sliceSet3_2_eq ⟨j, hj⟩ with h | h
      · have hj' : j = e1_8.1 := congrArg Subtype.val h
        rw [hj']; exact h30
      · have hj' : j = e3_8.1 := congrArg Subtype.val h
        rw [hj']; exact h32

private lemma blgEdgeVec_eight_eq_of_support {c : Fin 4 → ℝ} {φ : Equiv.Perm (Fin (8 / 2))}
    (hφ : IsStrictCostPerm (n := 8) c φ) (s : EncodingSeq 3)
    (h0 : c 0 < c 2 ↔ 0 < encodingSeqEdgeVec s ⟨0, by decide⟩)
    (h1 : (c 1 < c 0 ∧ c 1 < c 2) ↔ 0 < encodingSeqEdgeVec s ⟨1, by decide⟩)
    (h2 : c 2 < c 0 ↔ 0 < encodingSeqEdgeVec s ⟨2, by decide⟩)
    (h3 : (c 3 < c 1 ∧ c 3 < c 0 ∧ c 3 < c 2) ↔ 0 < encodingSeqEdgeVec s ⟨3, by decide⟩) :
    blgEdgeVec 8 φ = encodingSeqEdgeVec s := by
  refine blgEdgeVec_eq_of_support_eq
    (isBLGPathVec_iff_exists_perm.mpr ⟨φ, rfl⟩)
    (isBLGPathVec_encodingSeqEdgeVec (by decide : 1 ≤ 3) s) ?_
  ext i
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, blgEdgeVec_eight_pos_iff hφ i]
  rcases i with ⟨iv, hiv⟩
  have hiv4 : iv < 4 := hiv
  interval_cases iv
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma single_eight_mem_extremePoints (i₀ : Fin 4)
    (hv_gen : (8 : ℝ) • Pi.single i₀ (1 : ℝ) ∈ elCycleGenerators 8) :
    (8 : ℝ) • Pi.single i₀ (1 : ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ := by
  let v : Fin (8 / 2) → ℝ := (8 : ℝ) • Pi.single i₀ (1 : ℝ)
  let c : Fin (8 / 2) → ℝ := fun i ↦ if i = i₀ then 0 else 1
  refine mem_extremePoints_edgeLengthPolytope_of_strict_min hv_gen c fun y hy hne ↦ ?_
  obtain ⟨hnn, hsum⟩ := nonneg_and_sum_eq_of_mem_elCycleGenerators hy
  have hv_cost : (∑ i : Fin (8 / 2), c i * v i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i = i₀ <;> simp [c, v, hi]
  have hy_cost : (∑ i : Fin (8 / 2), c i * y i) = ∑ i ∈ Finset.univ.erase i₀, y i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [c, ↓reduceIte, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  rw [hv_cost, hy_cost]
  by_contra hle; push Not at hle
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp
    (le_antisymm hle (Finset.sum_nonneg fun i _ ↦ hnn i))
  have hy0 : y i₀ = 8 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Finset.sum_eq_zero hall, add_zero] at hsum
    exact hsum
  apply hne; ext i
  by_cases hi : i = i₀
  · subst hi; simp [hy0]
  · simp [hi, hall i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]

/-- **Table 2** (`\label{tab:BLG8}`, `main.tex` lines 661–679):
Complete verification of all `8` BLG Hamiltonian path encoding sequences on `n = 8` (`k = 3`,
`Fintype.card (EncodingSeq 3) = 8`), their path edge-length vectors, their sufficient strict
cost-ordering conditions, their extended `+1` edge-length vectors, and membership in
`elCycleGenerators 8` and `(edgeLengthPolytope 8).extremePoints ℝ` for the `6` valid Hamiltonian
cycle rows (rows 5–6 yield `(4, 0, 0, 4)` and `(0, 0, 4, 4)`, which are non-Hamiltonian). -/
theorem table2_blg8_examples :
    Fintype.card (EncodingSeq 3) = 8 ∧
    ∃ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ : EncodingSeq 3,
      ({s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈} : Finset (EncodingSeq 3)) = Finset.univ ∧
      [s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈].Nodup ∧
      (s₁ ⟨0, by decide⟩ = none ∧ s₁ ⟨1, by decide⟩ = none ∧
        (s₁ ⟨2, by decide⟩).map Subtype.val = some ⟨0, by decide⟩ ∧
        encodingSeqEdgeVec s₁ = ![7, 0, 0, 0] ∧
        (∀ (c : Fin 4 → ℝ) (φ : Equiv.Perm (Fin (8 / 2))),
          IsStrictCostPerm (n := 8) c φ → c 0 < c 1 ∧ c 0 < c 2 ∧ c 0 < c 3 →
          blgEdgeVec 8 φ = ![7, 0, 0, 0]) ∧
        (fun j : Fin (8 / 2) ↦
          ((encodingSeqEdgeVec s₁ j + if j = ⟨0, by decide⟩ then 1 else 0 : ℕ) : ℝ)) =
          ![8, 0, 0, 0] ∧
        (![8, 0, 0, 0] : Fin (8 / 2) → ℝ) ∈ elCycleGenerators 8 ∧
        (![8, 0, 0, 0] : Fin (8 / 2) → ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ) ∧
      (s₂ ⟨0, by decide⟩ = none ∧ s₂ ⟨1, by decide⟩ = none ∧
        (s₂ ⟨2, by decide⟩).map Subtype.val = some ⟨2, by decide⟩ ∧
        encodingSeqEdgeVec s₂ = ![0, 0, 7, 0] ∧
        (∀ (c : Fin 4 → ℝ) (φ : Equiv.Perm (Fin (8 / 2))),
          IsStrictCostPerm (n := 8) c φ → c 2 < c 0 ∧ c 2 < c 1 ∧ c 2 < c 3 →
          blgEdgeVec 8 φ = ![0, 0, 7, 0]) ∧
        (fun j : Fin (8 / 2) ↦
          ((encodingSeqEdgeVec s₂ j + if j = ⟨2, by decide⟩ then 1 else 0 : ℕ) : ℝ)) =
          ![0, 0, 8, 0] ∧
        (![0, 0, 8, 0] : Fin (8 / 2) → ℝ) ∈ elCycleGenerators 8 ∧
        (![0, 0, 8, 0] : Fin (8 / 2) → ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ) ∧
      (s₃ ⟨0, by decide⟩ = none ∧
        (s₃ ⟨1, by decide⟩).map Subtype.val = some ⟨1, by decide⟩ ∧
        (s₃ ⟨2, by decide⟩).map Subtype.val = some ⟨0, by decide⟩ ∧
        encodingSeqEdgeVec s₃ = ![1, 6, 0, 0] ∧
        (∀ (c : Fin 4 → ℝ) (φ : Equiv.Perm (Fin (8 / 2))),
          IsStrictCostPerm (n := 8) c φ → c 1 < c 0 ∧ c 0 < c 2 ∧ c 1 < c 3 →
          blgEdgeVec 8 φ = ![1, 6, 0, 0]) ∧
        blgExtendedEdgeVec (by decide : 2 ≤ 3) s₃ = ![2, 6, 0, 0] ∧
        (![2, 6, 0, 0] : Fin (8 / 2) → ℝ) ∈ elCycleGenerators 8 ∧
        (![2, 6, 0, 0] : Fin (8 / 2) → ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ) ∧
      (s₄ ⟨0, by decide⟩ = none ∧
        (s₄ ⟨1, by decide⟩).map Subtype.val = some ⟨1, by decide⟩ ∧
        (s₄ ⟨2, by decide⟩).map Subtype.val = some ⟨2, by decide⟩ ∧
        encodingSeqEdgeVec s₄ = ![0, 6, 1, 0] ∧
        (∀ (c : Fin 4 → ℝ) (φ : Equiv.Perm (Fin (8 / 2))),
          IsStrictCostPerm (n := 8) c φ → c 1 < c 2 ∧ c 2 < c 0 ∧ c 1 < c 3 →
          blgEdgeVec 8 φ = ![0, 6, 1, 0]) ∧
        blgExtendedEdgeVec (by decide : 2 ≤ 3) s₄ = ![0, 6, 2, 0] ∧
        (![0, 6, 2, 0] : Fin (8 / 2) → ℝ) ∈ elCycleGenerators 8 ∧
        (![0, 6, 2, 0] : Fin (8 / 2) → ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ) ∧
      ((s₅ ⟨0, by decide⟩).map Subtype.val = some ⟨3, by decide⟩ ∧
        s₅ ⟨1, by decide⟩ = none ∧
        (s₅ ⟨2, by decide⟩).map Subtype.val = some ⟨0, by decide⟩ ∧
        encodingSeqEdgeVec s₅ = ![3, 0, 0, 4] ∧
        (∀ (c : Fin 4 → ℝ) (φ : Equiv.Perm (Fin (8 / 2))),
          IsStrictCostPerm (n := 8) c φ → c 3 < c 0 ∧ c 0 < c 1 ∧ c 0 < c 2 →
          blgEdgeVec 8 φ = ![3, 0, 0, 4]) ∧
        (fun j : Fin (8 / 2) ↦
          ((encodingSeqEdgeVec s₅ j + if j = ⟨0, by decide⟩ then 1 else 0 : ℕ) : ℝ)) =
          ![4, 0, 0, 4]) ∧
      ((s₆ ⟨0, by decide⟩).map Subtype.val = some ⟨3, by decide⟩ ∧
        s₆ ⟨1, by decide⟩ = none ∧
        (s₆ ⟨2, by decide⟩).map Subtype.val = some ⟨2, by decide⟩ ∧
        encodingSeqEdgeVec s₆ = ![0, 0, 3, 4] ∧
        (∀ (c : Fin 4 → ℝ) (φ : Equiv.Perm (Fin (8 / 2))),
          IsStrictCostPerm (n := 8) c φ → c 3 < c 2 ∧ c 2 < c 0 ∧ c 2 < c 1 →
          blgEdgeVec 8 φ = ![0, 0, 3, 4]) ∧
        (fun j : Fin (8 / 2) ↦
          ((encodingSeqEdgeVec s₆ j + if j = ⟨2, by decide⟩ then 1 else 0 : ℕ) : ℝ)) =
          ![0, 0, 4, 4]) ∧
      ((s₇ ⟨0, by decide⟩).map Subtype.val = some ⟨3, by decide⟩ ∧
        (s₇ ⟨1, by decide⟩).map Subtype.val = some ⟨1, by decide⟩ ∧
        (s₇ ⟨2, by decide⟩).map Subtype.val = some ⟨0, by decide⟩ ∧
        encodingSeqEdgeVec s₇ = ![1, 2, 0, 4] ∧
        (∀ (c : Fin 4 → ℝ) (φ : Equiv.Perm (Fin (8 / 2))),
          IsStrictCostPerm (n := 8) c φ → c 3 < c 1 ∧ c 1 < c 0 ∧ c 0 < c 2 →
          blgEdgeVec 8 φ = ![1, 2, 0, 4]) ∧
        blgExtendedEdgeVec (by decide : 2 ≤ 3) s₇ = ![2, 2, 0, 4] ∧
        (![2, 2, 0, 4] : Fin (8 / 2) → ℝ) ∈ elCycleGenerators 8 ∧
        (![2, 2, 0, 4] : Fin (8 / 2) → ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ) ∧
      ((s₈ ⟨0, by decide⟩).map Subtype.val = some ⟨3, by decide⟩ ∧
        (s₈ ⟨1, by decide⟩).map Subtype.val = some ⟨1, by decide⟩ ∧
        (s₈ ⟨2, by decide⟩).map Subtype.val = some ⟨2, by decide⟩ ∧
        encodingSeqEdgeVec s₈ = ![0, 2, 1, 4] ∧
        (∀ (c : Fin 4 → ℝ) (φ : Equiv.Perm (Fin (8 / 2))),
          IsStrictCostPerm (n := 8) c φ → c 3 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 0 →
          blgEdgeVec 8 φ = ![0, 2, 1, 4]) ∧
        blgExtendedEdgeVec (by decide : 2 ≤ 3) s₈ = ![0, 2, 2, 4] ∧
        (![0, 2, 2, 4] : Fin (8 / 2) → ℝ) ∈ elCycleGenerators 8 ∧
        (![0, 2, 2, 4] : Fin (8 / 2) → ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ) := by
  let s₁ := encSeq3 none none e1_8
  let s₂ := encSeq3 none none e3_8
  let s₃ := encSeq3 none (some e2_8) e1_8
  let s₄ := encSeq3 none (some e2_8) e3_8
  let s₅ := encSeq3 (some e4_8) none e1_8
  let s₆ := encSeq3 (some e4_8) none e3_8
  let s₇ := encSeq3 (some e4_8) (some e2_8) e1_8
  let s₈ := encSeq3 (some e4_8) (some e2_8) e3_8
  have he1_ne : e1_8 ≠ e3_8 := fun h ↦ by
    have := congrArg (fun x : sliceSet 3 ⟨2, by decide⟩ ↦ x.1.val) h
    simp [e1_8, e3_8] at this
  have hnd : [s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈].Nodup := by
    simp [s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, List.nodup_cons, encSeq3_eq_iff, he1_ne, he1_ne.symm]
  have huniv : ({s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈} : Finset (EncodingSeq 3)) = Finset.univ := by
    ext s
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    have h0 : s ⟨0, by decide⟩ = none ∨ s ⟨0, by decide⟩ = some e4_8 := by
      cases hs0 : s ⟨0, by decide⟩ with
      | none => exact Or.inl rfl
      | some a => exact Or.inr (congrArg some (sliceSet3_0_eq a))
    have h1 : s ⟨1, by decide⟩ = none ∨ s ⟨1, by decide⟩ = some e2_8 := by
      cases hs1 : s ⟨1, by decide⟩ with
      | none => exact Or.inl rfl
      | some a => exact Or.inr (congrArg some (sliceSet3_1_eq a))
    have h2 : s ⟨2, by decide⟩ = some e1_8 ∨ s ⟨2, by decide⟩ = some e3_8 := by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (s.isSome_last (by decide))
      rcases sliceSet3_2_eq a with rfl | rfl
      · exact Or.inl ha
      · exact Or.inr ha
    have mk_eq {o0 : Option (sliceSet 3 ⟨0, by decide⟩)}
        {o1 : Option (sliceSet 3 ⟨1, by decide⟩)} {x2 : sliceSet 3 ⟨2, by decide⟩}
        (e0 : s ⟨0, by decide⟩ = o0) (e1 : s ⟨1, by decide⟩ = o1)
        (e2 : s ⟨2, by decide⟩ = some x2) : s = encSeq3 o0 o1 x2 := by
      refine EncodingSeq.ext fun i ↦ ?_
      rcases i with ⟨iv, hiv⟩
      interval_cases iv
      · exact e0
      · exact e1
      · exact e2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (mk_eq h0 h1 h2)
    · exact Or.inr (Or.inl (mk_eq h0 h1 h2))
    · exact Or.inr (Or.inr (Or.inl (mk_eq h0 h1 h2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mk_eq h0 h1 h2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk_eq h0 h1 h2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk_eq h0 h1 h2))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk_eq h0 h1 h2)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mk_eq h0 h1 h2)))))))
  have hcard : Fintype.card (EncodingSeq 3) = 8 := by
    have hset : ([s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈] : List (EncodingSeq 3)).toFinset =
        {s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈} := by ext s; simp
    rw [← Finset.card_univ, ← huniv, ← hset, List.toFinset_card_of_nodup hnd]; rfl
  have hv1 : encodingSeqEdgeVec s₁ = ![7, 0, 0, 0] := by
    ext j; rw [encodingSeqEdgeVec_encSeq3]; fin_cases j <;> simp [he1_ne]
  have hv2 : encodingSeqEdgeVec s₂ = ![0, 0, 7, 0] := by
    ext j; rw [encodingSeqEdgeVec_encSeq3]; fin_cases j <;> simp [he1_ne.symm]
  have hv3 : encodingSeqEdgeVec s₃ = ![1, 6, 0, 0] := by
    ext j; rw [encodingSeqEdgeVec_encSeq3]; fin_cases j <;> simp [he1_ne]
  have hv4 : encodingSeqEdgeVec s₄ = ![0, 6, 1, 0] := by
    ext j; rw [encodingSeqEdgeVec_encSeq3]; fin_cases j <;> simp [he1_ne.symm]
  have hv5 : encodingSeqEdgeVec s₅ = ![3, 0, 0, 4] := by
    ext j; rw [encodingSeqEdgeVec_encSeq3]; fin_cases j <;> simp [he1_ne]
  have hv6 : encodingSeqEdgeVec s₆ = ![0, 0, 3, 4] := by
    ext j; rw [encodingSeqEdgeVec_encSeq3]; fin_cases j <;> simp [he1_ne.symm]
  have hv7 : encodingSeqEdgeVec s₇ = ![1, 2, 0, 4] := by
    ext j; rw [encodingSeqEdgeVec_encSeq3]; fin_cases j <;> simp [he1_ne]
  have hv8 : encodingSeqEdgeVec s₈ = ![0, 2, 1, 4] := by
    ext j; rw [encodingSeqEdgeVec_encSeq3]; fin_cases j <;> simp [he1_ne.symm]
  have hext1 : (fun j : Fin (8 / 2) ↦
      ((encodingSeqEdgeVec s₁ j + if j = ⟨0, by decide⟩ then 1 else 0 : ℕ) : ℝ)) =
      ![8, 0, 0, 0] := by
    ext j; rw [hv1]; fin_cases j <;> norm_num
  have hext2 : (fun j : Fin (8 / 2) ↦
      ((encodingSeqEdgeVec s₂ j + if j = ⟨2, by decide⟩ then 1 else 0 : ℕ) : ℝ)) =
      ![0, 0, 8, 0] := by
    ext j; rw [hv2]; fin_cases j <;> norm_num
  have hext3 : blgExtendedEdgeVec (by decide : 2 ≤ 3) s₃ = ![2, 6, 0, 0] := by
    ext j; rw [blgExtendedEdgeVec_encSeq3, hv3]; fin_cases j <;> simp [e1_8]
  have hext4 : blgExtendedEdgeVec (by decide : 2 ≤ 3) s₄ = ![0, 6, 2, 0] := by
    ext j; rw [blgExtendedEdgeVec_encSeq3, hv4]; fin_cases j <;> simp [e3_8]
  have hext5 : (fun j : Fin (8 / 2) ↦
      ((encodingSeqEdgeVec s₅ j + if j = ⟨0, by decide⟩ then 1 else 0 : ℕ) : ℝ)) =
      ![4, 0, 0, 4] := by
    ext j; rw [hv5]; fin_cases j <;> norm_num
  have hext6 : (fun j : Fin (8 / 2) ↦
      ((encodingSeqEdgeVec s₆ j + if j = ⟨2, by decide⟩ then 1 else 0 : ℕ) : ℝ)) =
      ![0, 0, 4, 4] := by
    ext j; rw [hv6]; fin_cases j <;> norm_num
  have hext7 : blgExtendedEdgeVec (by decide : 2 ≤ 3) s₇ = ![2, 2, 0, 4] := by
    ext j; rw [blgExtendedEdgeVec_encSeq3, hv7]; fin_cases j <;> simp [e1_8]
  have hext8 : blgExtendedEdgeVec (by decide : 2 ≤ 3) s₈ = ![0, 2, 2, 4] := by
    ext j; rw [blgExtendedEdgeVec_encSeq3, hv8]; fin_cases j <;> simp [e3_8]
  have hgen1 : (![8, 0, 0, 0] : Fin (8 / 2) → ℝ) ∈ elCycleGenerators 8 := by
    have ht := mem_elCycleGenerators_of_checkTourList (n := 8) (by decide)
      [0, 1, 2, 3, 4, 5, 6, 7] [8, 0, 0, 0] (by decide)
    have heq : natListToRealVec (8 / 2) [8, 0, 0, 0] = ![8, 0, 0, 0] := by
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    rwa [heq] at ht
  have hgen2 : (![0, 0, 8, 0] : Fin (8 / 2) → ℝ) ∈ elCycleGenerators 8 := by
    have ht := mem_elCycleGenerators_of_checkTourList (n := 8) (by decide)
      [0, 3, 6, 1, 4, 7, 2, 5] [0, 0, 8, 0] (by decide)
    have heq : natListToRealVec (8 / 2) [0, 0, 8, 0] = ![0, 0, 8, 0] := by
      ext j; fin_cases j <;> simp [natListToRealVec_apply]
    rwa [heq] at ht
  have hsing1 : (![8, 0, 0, 0] : Fin (8 / 2) → ℝ) = (8 : ℝ) • Pi.single 0 (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  have hsing2 : (![0, 0, 8, 0] : Fin (8 / 2) → ℝ) = (8 : ℝ) • Pi.single 2 (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  have hpt1 : (![8, 0, 0, 0] : Fin (8 / 2) → ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ := by
    rw [hsing1]; exact single_eight_mem_extremePoints 0 (hsing1 ▸ hgen1)
  have hpt2 : (![0, 0, 8, 0] : Fin (8 / 2) → ℝ) ∈ (edgeLengthPolytope 8).extremePoints ℝ := by
    rw [hsing2]; exact single_eight_mem_extremePoints 2 (hsing2 ▸ hgen2)
  refine ⟨hcard, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, huniv, hnd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, hv1, fun c φ hφ ⟨h01, h02, h03⟩ ↦ ?_, hext1, hgen1, hpt1⟩
    rw [← hv1]
    exact blgEdgeVec_eight_eq_of_support hφ s₁
      (iff_of_true h02 (by rw [hv1]; simp))
      (iff_of_false (fun h ↦ by linarith [h.1]) (by rw [hv1]; simp))
      (iff_of_false (fun _ ↦ by linarith) (by rw [hv1]; simp))
      (iff_of_false (fun h ↦ by linarith [h.2.1]) (by rw [hv1]; simp))
  · refine ⟨rfl, rfl, rfl, hv2, fun c φ hφ ⟨h20, h21, h23⟩ ↦ ?_, hext2, hgen2, hpt2⟩
    rw [← hv2]
    exact blgEdgeVec_eight_eq_of_support hφ s₂
      (iff_of_false (fun _ ↦ by linarith) (by rw [hv2]; simp))
      (iff_of_false (fun h ↦ by linarith [h.2]) (by rw [hv2]; simp))
      (iff_of_true h20 (by rw [hv2]; simp))
      (iff_of_false (fun h ↦ by linarith [h.2.2]) (by rw [hv2]; simp))
  · refine ⟨rfl, rfl, rfl, hv3, fun c φ hφ ⟨h10, h02, h13⟩ ↦ ?_, hext3,
      hext3 ▸ blgExtendedEdgeVec_mem_elCycleGenerators (by decide : 2 ≤ 3) s₃ rfl,
      hext3 ▸ blgExtendedEdgeVec_mem_extremePoints (by decide : 2 ≤ 3) s₃ rfl⟩
    rw [← hv3]
    exact blgEdgeVec_eight_eq_of_support hφ s₃
      (iff_of_true h02 (by rw [hv3]; simp))
      (iff_of_true ⟨h10, h10.trans h02⟩ (by rw [hv3]; simp))
      (iff_of_false (fun _ ↦ by linarith) (by rw [hv3]; simp))
      (iff_of_false (fun h ↦ by linarith [h.1]) (by rw [hv3]; simp))
  · refine ⟨rfl, rfl, rfl, hv4, fun c φ hφ ⟨h12, h20, h13⟩ ↦ ?_, hext4,
      hext4 ▸ blgExtendedEdgeVec_mem_elCycleGenerators (by decide : 2 ≤ 3) s₄ rfl,
      hext4 ▸ blgExtendedEdgeVec_mem_extremePoints (by decide : 2 ≤ 3) s₄ rfl⟩
    rw [← hv4]
    exact blgEdgeVec_eight_eq_of_support hφ s₄
      (iff_of_false (fun _ ↦ by linarith) (by rw [hv4]; simp))
      (iff_of_true ⟨h12.trans h20, h12⟩ (by rw [hv4]; simp))
      (iff_of_true h20 (by rw [hv4]; simp))
      (iff_of_false (fun h ↦ by linarith [h.1]) (by rw [hv4]; simp))
  · refine ⟨rfl, rfl, rfl, hv5, fun c φ hφ ⟨h30, h01, h02⟩ ↦ ?_, hext5⟩
    rw [← hv5]
    exact blgEdgeVec_eight_eq_of_support hφ s₅
      (iff_of_true h02 (by rw [hv5]; simp))
      (iff_of_false (fun h ↦ by linarith [h.1]) (by rw [hv5]; simp))
      (iff_of_false (fun _ ↦ by linarith) (by rw [hv5]; simp))
      (iff_of_true ⟨h30.trans h01, h30, h30.trans h02⟩ (by rw [hv5]; simp))
  · refine ⟨rfl, rfl, rfl, hv6, fun c φ hφ ⟨h32, h20, h21⟩ ↦ ?_, hext6⟩
    rw [← hv6]
    exact blgEdgeVec_eight_eq_of_support hφ s₆
      (iff_of_false (fun _ ↦ by linarith) (by rw [hv6]; simp))
      (iff_of_false (fun h ↦ by linarith [h.2]) (by rw [hv6]; simp))
      (iff_of_true h20 (by rw [hv6]; simp))
      (iff_of_true ⟨h32.trans h21, h32.trans h20, h32⟩ (by rw [hv6]; simp))
  · refine ⟨rfl, rfl, rfl, hv7, fun c φ hφ ⟨h31, h10, h02⟩ ↦ ?_, hext7,
      hext7 ▸ blgExtendedEdgeVec_mem_elCycleGenerators (by decide : 2 ≤ 3) s₇ rfl,
      hext7 ▸ blgExtendedEdgeVec_mem_extremePoints (by decide : 2 ≤ 3) s₇ rfl⟩
    rw [← hv7]
    exact blgEdgeVec_eight_eq_of_support hφ s₇
      (iff_of_true h02 (by rw [hv7]; simp))
      (iff_of_true ⟨h10, h10.trans h02⟩ (by rw [hv7]; simp))
      (iff_of_false (fun _ ↦ by linarith) (by rw [hv7]; simp))
      (iff_of_true ⟨h31, h31.trans h10, h31.trans (h10.trans h02)⟩ (by rw [hv7]; simp))
  · refine ⟨rfl, rfl, rfl, hv8, fun c φ hφ ⟨h31, h12, h20⟩ ↦ ?_, hext8,
      hext8 ▸ blgExtendedEdgeVec_mem_elCycleGenerators (by decide : 2 ≤ 3) s₈ rfl,
      hext8 ▸ blgExtendedEdgeVec_mem_extremePoints (by decide : 2 ≤ 3) s₈ rfl⟩
    rw [← hv8]
    exact blgEdgeVec_eight_eq_of_support hφ s₈
      (iff_of_false (fun _ ↦ by linarith) (by rw [hv8]; simp))
      (iff_of_true ⟨h12.trans h20, h12⟩ (by rw [hv8]; simp))
      (iff_of_true h20 (by rw [hv8]; simp))
      (iff_of_true ⟨h31, h31.trans (h12.trans h20), h31.trans h12⟩ (by rw [hv8]; simp))

end Table2BLG8

end Papers.arxiv_2506_10758

