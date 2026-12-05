module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinhuan Wang, Chengying Huan, Zhibin Wang,
   Chen Tian, Yuede Ji, Hang Liu, "Bingo: Radix-based Bias Factorization for Random Walk on
   Dynamic Graphs", arXiv:2504.10233, https://arxiv.org/abs/2504.10233, DOI:
   https://doi.org/10.1145/3689031.3717456. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10233.Correctness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Updates, Space Complexity, and Two-Phase Parallel Delete-and-Swap

This module formalizes Bingo's dynamic streaming data structure, space/time complexity bounds,
and two-phase parallel delete-and-swap algorithm from Wang et al., *Bingo: Radix-based Bias
Factorization for Random Walk on Dynamic Graphs* (`arXiv:2504.10233`), Sections 4.2, 4.4, and 5.2:

## Main definitions

* `Papers.arxiv_2504_10233.BingoState` and `Papers.arxiv_2504_10233.BingoState.Valid`:
  per-vertex compact intra-group neighbor-index lists, inverted index, and group weights
  (`main.tex:375-410`).
* `Papers.arxiv_2504_10233.BingoState.insertEdge`: `O(K)` streaming edge insertion
  (Section 4.2, `main.tex:387-390`).
* `Papers.arxiv_2504_10233.BingoState.deleteEdge`: `O(K)` streaming edge deletion via
  inverted-index lookup and swap-with-tail (Section 4.2, `main.tex:400-408`).
* `Papers.arxiv_2504_10233.BingoState.samplingPMF`: two-stage sampling directly from the
  maintained compact arrays.
* `Papers.arxiv_2504_10233.frontDeleted`, `Papers.arxiv_2504_10233.tailDeleted`,
  `Papers.arxiv_2504_10233.tailSurvivors`, and `Papers.arxiv_2504_10233.twoPhaseDeleteSwap`:
  two-phase parallel delete-and-swap for batched deletions (Section 5.2, `main.tex:575-577`).

## Main results

* `Papers.arxiv_2504_10233.BingoState.samplingPMF_eq_targetPMF`: sampling from any valid
  `BingoState` reproduces Eq. (2) (`targetPMF`).
* `Papers.arxiv_2504_10233.BingoState.insertEdge_valid`,
  `Papers.arxiv_2504_10233.BingoState.deleteEdge_valid`: both streaming operations preserve
  `BingoState.Valid`, update at most `K` radix groups, and preserve exact transition sampling.
* `Papers.arxiv_2504_10233.BingoState.intraGroupSpace_eq_sum_popcount` and
  `Papers.arxiv_2504_10233.BingoState.totalSpace_le`: exact space consumption
  `d · K + ∑_i popc(w_i) ≤ 2 · d · K` (`main.tex:478-479`).
* `Papers.arxiv_2504_10233.card_frontDeleted_eq_card_tailSurvivors`,
  `Papers.arxiv_2504_10233.frontDeleted_lt_tailSurvivors`,
  `Papers.arxiv_2504_10233.twoPhaseDeleteSwap_injective`, and
  `Papers.arxiv_2504_10233.twoPhaseDeleteSwap_uniformPMF`: exactness, conflict-freedom,
  compactness, and uniform-sampling invariance of two-phase parallel delete-and-swap.
* `Papers.arxiv_2504_10233.streaming_runningExample_witness`: end-to-end streaming insertion
  and deletion witness matching Figures 4–6 (`main.tex:365, 388, 407`).
-/

public section

namespace Papers.arxiv_2504_10233

open Finset
open scoped ENNReal

/-! ### Per-Vertex Streaming Data Structure (Section 4.2, `main.tex:375-410`) -/

/-- Per-vertex streaming Bingo state for `K` binary radix groups (`main.tex:375-410`):
stores the neighbor list, integer edge biases, compact intra-group neighbor-index arrays,
per-group inverted indices mapping neighbor indices to positions in each group, and group
weights `W(p_k)`. -/
@[ext]
structure BingoState (V : Type*) (K : ℕ) where
  /-- Adjacent vertices `v_0, ..., v_{d-1}`. -/
  neighbors : List V
  /-- Integer biases `w_0, ..., w_{d-1}`. -/
  biases : List ℕ
  /-- Compact intra-group neighbor-index list for each radix group `k : Fin K`. -/
  groupList : Fin K → List ℕ
  /-- Inverted index for each radix group `k : Fin K`, mapping neighbor index `i` to `some pos`
  if `i` resides at slot `pos` of `groupList k`, or `none` if `w_i ∧ 2^k = 0`. -/
  invIndex : Fin K → List (Option ℕ)
  /-- Cached group weight `W(p_k) = |groupList k| · 2^k`. -/
  groupWeightVal : Fin K → ℕ

/-- The bias function `Fin st.biases.length → ℕ` induced by a `BingoState`. -/
def BingoState.biasFn {V : Type*} {K : ℕ} (st : BingoState V K) :
    Fin st.biases.length → ℕ :=
  fun i ↦ st.biases[i]

/-- Pointwise evaluation of `BingoState.biasFn`. -/
@[simp]
theorem BingoState.biasFn_apply {V : Type*} {K : ℕ} (st : BingoState V K)
    (i : Fin st.biases.length) :
    st.biasFn i = st.biases[i] := by rfl

/-- Representation invariant for `BingoState` (`main.tex:403-407`): every `groupList k` and
`invIndex k` are exact mutual inverses witnessing membership in `radixGroup st.biasFn k`, and
`groupWeightVal k = |groupList k| · 2^k`. -/
structure BingoState.Valid {V : Type*} {K : ℕ} (st : BingoState V K) : Prop where
  /-- Neighbor list and bias list have the same degree `d`. -/
  biases_length : st.biases.length = st.neighbors.length
  /-- Every bias fits in `K` bits (`w_i < 2^K`). -/
  bias_lt : ∀ (i : ℕ) (hi : i < st.biases.length), st.biases[i]'hi < 2 ^ K
  /-- Each inverted index has length `d`. -/
  invIndex_length : ∀ k, (st.invIndex k).length = st.biases.length
  /-- Every entry stored in `groupList k` is a valid neighbor index `< d`. -/
  groupList_lt : ∀ k (p : ℕ) (hp : p < (st.groupList k).length),
    (st.groupList k)[p]'hp < st.biases.length
  /-- Forward inverse law: the inverted index at `(groupList k)[p]` points back to `some p`. -/
  groupList_to_inv : ∀ k (p : ℕ) (hp : p < (st.groupList k).length),
    (st.invIndex k)[(st.groupList k)[p]'hp]'(by
      rw [invIndex_length]; exact groupList_lt k p hp) = some p
  /-- Reverse inverse law: if `(invIndex k)[i] = some p`, then `(groupList k)[p] = i`. -/
  inv_to_groupList : ∀ k (i : ℕ) (hi : i < st.biases.length) (p : ℕ),
    (st.invIndex k)[i]'(by rw [invIndex_length]; exact hi) = some p →
      ∃ hp : p < (st.groupList k).length, (st.groupList k)[p]'hp = i
  /-- Exact membership law: `(invIndex k)[i]` is `some` iff bit `k` of `biases[i]` is set. -/
  inv_isSome_iff : ∀ k (i : ℕ) (hi : i < st.biases.length),
    ((st.invIndex k)[i]'(by rw [invIndex_length]; exact hi)).isSome ↔
      st.biases[i]'hi &&& 2 ^ k.val ≠ 0
  /-- Cached group weight equals `(groupList k).length * 2 ^ k`. -/
  groupWeight_eq : ∀ k, st.groupWeightVal k = (st.groupList k).length * 2 ^ k.val

/-- Empty per-vertex Bingo state for `K` radix groups. -/
def BingoState.empty (V : Type*) (K : ℕ) : BingoState V K where
  neighbors := []
  biases := []
  groupList := fun _ ↦ []
  invIndex := fun _ ↦ []
  groupWeightVal := fun _ ↦ 0

/-- The empty `BingoState` satisfies `BingoState.Valid`. -/
theorem BingoState.empty_valid (V : Type*) (K : ℕ) : (BingoState.empty V K).Valid where
  biases_length := rfl
  bias_lt := fun _ hi ↦ (Nat.not_lt_zero _ hi).elim
  invIndex_length := fun _ ↦ rfl
  groupList_lt := fun _ _ hp ↦ (Nat.not_lt_zero _ hp).elim
  groupList_to_inv := fun _ _ hp ↦ (Nat.not_lt_zero _ hp).elim
  inv_to_groupList := fun _ _ hi ↦ (Nat.not_lt_zero _ hi).elim
  inv_isSome_iff := fun _ _ hi ↦ (Nat.not_lt_zero _ hi).elim
  groupWeight_eq := fun _ ↦ by simp [BingoState.empty]

/-- In a valid `BingoState`, every entry of `st.biasFn` is strictly less than `2 ^ K`. -/
theorem BingoState.Valid.biasFn_lt {V : Type*} {K : ℕ} {st : BingoState V K} (hv : st.Valid)
    (i : Fin st.biases.length) : st.biasFn i < 2 ^ K :=
  hv.bias_lt i.val i.isLt

/-- In a valid `BingoState`, `groupList k` has no duplicate neighbor indices. -/
theorem BingoState.Valid.groupList_injective {V : Type*} {K : ℕ} {st : BingoState V K}
    (hv : st.Valid) (k : Fin K) :
    Function.Injective (fun p : Fin (st.groupList k).length ↦
      (⟨(st.groupList k)[p.val]'p.isLt, hv.groupList_lt k p.val p.isLt⟩ :
        Fin st.biases.length)) := by
  intro p₁ p₂ heq
  have hval : (st.groupList k)[p₁.val]'p₁.isLt = (st.groupList k)[p₂.val]'p₂.isLt :=
    congrArg Fin.val heq
  have h1 := hv.groupList_to_inv k p₁.val p₁.isLt
  have h2 := hv.groupList_to_inv k p₂.val p₂.isLt
  have h12 : some p₁.val = some p₂.val := by
    rw [← h1, ← h2]
    congr 1
  exact Fin.ext (Option.some.inj h12)

/-- Every slot in `groupList k` maps into `radixGroup st.biasFn k.val`. -/
theorem BingoState.Valid.groupList_mem_radixGroup {V : Type*} {K : ℕ} {st : BingoState V K}
    (hv : st.Valid) (k : Fin K) (p : Fin (st.groupList k).length) :
    (⟨(st.groupList k)[p.val]'p.isLt, hv.groupList_lt k p.val p.isLt⟩ : Fin st.biases.length) ∈
      radixGroup st.biasFn k.val := by
  rw [mem_radixGroup_iff, BingoState.biasFn_apply]
  have hsome := hv.groupList_to_inv k p.val p.isLt
  have hisSome :
      ((st.invIndex k)[(st.groupList k)[p.val]'p.isLt]'(by
        rw [hv.invIndex_length]; exact hv.groupList_lt k p.val p.isLt)).isSome := by
    rw [hsome]; rfl
  exact (hv.inv_isSome_iff k _ (hv.groupList_lt k p.val p.isLt)).mp hisSome

/-- In a valid `BingoState`, `(groupList k).length` equals the cardinality of
`radixGroup st.biasFn k.val`. -/
theorem BingoState.Valid.groupList_length_eq_card {V : Type*} {K : ℕ} {st : BingoState V K}
    (hv : st.Valid) (k : Fin K) :
    (st.groupList k).length = (radixGroup st.biasFn k.val).card := by
  symm
  rw [← Fintype.card_fin (st.groupList k).length, ← Finset.card_univ]
  refine Finset.card_bij
    (fun (i : Fin st.biases.length) (hi : i ∈ radixGroup st.biasFn k.val) ↦
      let hsome : ((st.invIndex k)[i.val]'(by rw [hv.invIndex_length]; exact i.isLt)).isSome :=
        (hv.inv_isSome_iff k i.val i.isLt).mpr (by simpa [mem_radixGroup_iff] using hi)
      let p : ℕ := ((st.invIndex k)[i.val]'(by rw [hv.invIndex_length]; exact i.isLt)).get hsome
      have hp_eq : (st.invIndex k)[i.val]'(by rw [hv.invIndex_length]; exact i.isLt) = some p := by
        simp [p]
      ⟨p, (hv.inv_to_groupList k i.val i.isLt p hp_eq).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    have hs1 : ((st.invIndex k)[i₁.val]'(by rw [hv.invIndex_length]; exact i₁.isLt)).isSome :=
      (hv.inv_isSome_iff k i₁.val i₁.isLt).mpr (by simpa [mem_radixGroup_iff] using hi₁)
    have hs2 : ((st.invIndex k)[i₂.val]'(by rw [hv.invIndex_length]; exact i₂.isLt)).isSome :=
      (hv.inv_isSome_iff k i₂.val i₂.isLt).mpr (by simpa [mem_radixGroup_iff] using hi₂)
    have hp1_eq :
        (st.invIndex k)[i₁.val]'(by rw [hv.invIndex_length]; exact i₁.isLt) =
          some (((st.invIndex k)[i₁.val]'(by rw [hv.invIndex_length]; exact i₁.isLt)).get hs1) :=
      by simp
    have hp2_eq :
        (st.invIndex k)[i₂.val]'(by rw [hv.invIndex_length]; exact i₂.isLt) =
          some (((st.invIndex k)[i₂.val]'(by rw [hv.invIndex_length]; exact i₂.isLt)).get hs2) :=
      by simp
    have hval :
        ((st.invIndex k)[i₁.val]'(by rw [hv.invIndex_length]; exact i₁.isLt)).get hs1 =
          ((st.invIndex k)[i₂.val]'(by rw [hv.invIndex_length]; exact i₂.isLt)).get hs2 :=
      congrArg Fin.val heq
    have hg1 := (hv.inv_to_groupList k i₁.val i₁.isLt _ hp1_eq).2
    have hg2 := (hv.inv_to_groupList k i₂.val i₂.isLt _ hp2_eq).2
    apply Fin.ext
    rw [← hg1, ← hg2]
    congr 1
  · intro p _
    let i : Fin st.biases.length :=
      ⟨(st.groupList k)[p.val]'p.isLt, hv.groupList_lt k p.val p.isLt⟩
    refine ⟨i, hv.groupList_mem_radixGroup k p, ?_⟩
    apply Fin.ext
    have hinv := hv.groupList_to_inv k p.val p.isLt
    simp only [i]
    generalize_proofs hlt hlen hsome
    have hget : some (((st.invIndex k)[(st.groupList k)[p.val]'hlt]'hlen).get hsome) =
        some p.val := by
      rw [Option.some_get, hinv]
    exact Option.some.inj hget

/-- In a valid `BingoState`, the cached weight `groupWeightVal k` equals `groupWeight st.biasFn k`.
-/
theorem BingoState.Valid.groupWeightVal_eq {V : Type*} {K : ℕ} {st : BingoState V K}
    (hv : st.Valid) (k : Fin K) :
    st.groupWeightVal k = groupWeight st.biasFn k.val := by
  rw [hv.groupWeight_eq k, hv.groupList_length_eq_card k, groupWeight_eq_card_mul_two_pow]

/-- Uniformly drawing a slot `p` from `st.groupList k` and returning `(st.groupList k)[p]` yields
exactly `intraGroupPMF st.biasFn k.val`. -/
theorem BingoState.Valid.uniformGroupList_eq_intraGroupPMF {V : Type*} {K : ℕ}
    {st : BingoState V K} (hv : st.Valid) (k : Fin K) (hlen : 0 < (st.groupList k).length) :
    let _ : Nonempty (Fin (st.groupList k).length) := Fin.pos_iff_nonempty.mp hlen
    have hne : (radixGroup st.biasFn k.val).Nonempty := by
      rw [← Finset.card_pos, ← hv.groupList_length_eq_card k]
      exact hlen
    (Cslib.Probability.PMF.uniformOfFintype (Fin (st.groupList k).length)).map
        (fun p : Fin (st.groupList k).length ↦
          (⟨(st.groupList k)[p.val]'p.isLt, hv.groupList_lt k p.val p.isLt⟩ :
            Fin st.biases.length)) =
      intraGroupPMF st.biasFn k.val hne := by
  intro _ hne
  ext i
  rw [PMF.map_apply, tsum_fintype, intraGroupPMF_apply]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
    hv.groupList_length_eq_card k]
  by_cases hi : st.biasFn i &&& 2 ^ k.val ≠ 0
  · rw [ite_eq_left hi]
    have hsome : ((st.invIndex k)[i.val]'(by rw [hv.invIndex_length]; exact i.isLt)).isSome :=
      (hv.inv_isSome_iff k i.val i.isLt).mpr (by simpa [BingoState.biasFn_apply] using hi)
    let p0 : ℕ := ((st.invIndex k)[i.val]'(by rw [hv.invIndex_length]; exact i.isLt)).get hsome
    have hp0_eq : (st.invIndex k)[i.val]'(by rw [hv.invIndex_length]; exact i.isLt) = some p0 :=
      by simp [p0]
    obtain ⟨hp0_lt, hp0_val⟩ := hv.inv_to_groupList k i.val i.isLt p0 hp0_eq
    let p : Fin (st.groupList k).length := ⟨p0, hp0_lt⟩
    rw [Finset.sum_eq_single p]
    · have heq :
          i = (⟨(st.groupList k)[p.val]'p.isLt, hv.groupList_lt k p.val p.isLt⟩ :
            Fin st.biases.length) := Fin.ext hp0_val.symm
      rw [ite_eq_left heq]
    · intro q _ hqp
      have hne_i :
          i ≠ (⟨(st.groupList k)[q.val]'q.isLt, hv.groupList_lt k q.val q.isLt⟩ :
            Fin st.biases.length) := by
        intro h
        have hqp' :
            (⟨(st.groupList k)[q.val]'q.isLt, hv.groupList_lt k q.val q.isLt⟩ :
              Fin st.biases.length) =
              ⟨(st.groupList k)[p.val]'p.isLt, hv.groupList_lt k p.val p.isLt⟩ := by
          rw [← h]; exact Fin.ext hp0_val.symm
        exact hqp (hv.groupList_injective k hqp')
      rw [ite_eq_right hne_i]
    · intro hnot; exact absurd (Finset.mem_univ p) hnot
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne_i :
        i ≠ (⟨(st.groupList k)[p.val]'p.isLt, hv.groupList_lt k p.val p.isLt⟩ :
          Fin st.biases.length) := by
      intro h
      have hmem := hv.groupList_mem_radixGroup k p
      rw [← h, mem_radixGroup_iff] at hmem
      exact hi hmem
    rw [ite_eq_right hne_i]

/-- Direct two-stage sampling from a valid `BingoState`: sample group `k` proportional to
`st.groupWeightVal k`, then pick a uniformly random slot in `st.groupList k` (`main.tex:371-372`).
-/
noncomputable def BingoState.samplingPMF {V : Type*} {K : ℕ} (st : BingoState V K)
    (hv : st.Valid) (hpos : 0 < ∑ j, st.biasFn j) : PMF (Fin st.biases.length) :=
  have hWpos : 0 < ∑ k : Fin K, st.groupWeightVal k := by
    have heq : ∑ k : Fin K, st.groupWeightVal k = ∑ j, st.biasFn j := by
      simp_rw [hv.groupWeightVal_eq]
      exact sum_groupWeight_eq_sum st.biasFn K hv.biasFn_lt
    rwa [heq]
  (targetPMF st.groupWeightVal hWpos).bindOnSupport fun k hk ↦
    have hlen : 0 < (st.groupList k).length := by
      rw [mem_support_targetPMF_iff, hv.groupWeight_eq k] at hk
      exact Nat.pos_of_ne_zero fun h0 ↦ hk (by simp [h0])
    have : Nonempty (Fin (st.groupList k).length) := Fin.pos_iff_nonempty.mp hlen
    (Cslib.Probability.PMF.uniformOfFintype (Fin (st.groupList k).length)).map
      (fun p : Fin (st.groupList k).length ↦
        ⟨(st.groupList k)[p.val]'p.isLt, hv.groupList_lt k p.val p.isLt⟩)

/-- **Sampling Correctness of `BingoState`**: direct hierarchical sampling from the compact
arrays of any valid `BingoState` equals `targetPMF st.biasFn hpos`. -/
theorem BingoState.samplingPMF_eq_targetPMF {V : Type*} {K : ℕ} (st : BingoState V K)
    (hv : st.Valid) (hpos : 0 < ∑ j, st.biasFn j) :
    st.samplingPMF hv hpos = targetPMF st.biasFn hpos := by
  rw [← bingoPMF_eq_targetPMF st.biasFn K hv.biasFn_lt hpos]
  have hWpos : 0 < ∑ k : Fin K, st.groupWeightVal k := by
    have heq : ∑ k : Fin K, st.groupWeightVal k = ∑ j, st.biasFn j := by
      simp_rw [hv.groupWeightVal_eq]
      exact sum_groupWeight_eq_sum st.biasFn K hv.biasFn_lt
    rwa [heq]
  have hinter :
      targetPMF st.groupWeightVal hWpos = interGroupPMF st.biasFn K hv.biasFn_lt hpos := by
    ext k
    rw [targetPMF_apply, interGroupPMF_apply]
    simp_rw [hv.groupWeightVal_eq]
  ext i
  rw [BingoState.samplingPMF, PMF.bindOnSupport_apply, tsum_fintype, bingoPMF_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hgw : 0 < groupWeight st.biasFn k.val
  · have hgw_st : 0 < st.groupWeightVal k := by rwa [hv.groupWeightVal_eq k]
    have hne0 : targetPMF st.groupWeightVal hWpos k ≠ 0 := by
      exact (PMF.mem_support_iff _ _).mp ((mem_support_targetPMF_iff _ _ k).mpr hgw_st.ne')
    rw [dite_eq_right hne0, dite_eq_left hgw, hinter]
    congr 1
    have hlen : 0 < (st.groupList k).length := by
      rw [hv.groupList_length_eq_card k, Finset.card_pos]
      exact (groupWeight_pos_iff st.biasFn k.val).mp hgw
    exact congrArg (fun p : PMF (Fin st.biases.length) ↦ p i)
      (hv.uniformGroupList_eq_intraGroupPMF k hlen)
  · have hgw0 : groupWeight st.biasFn k.val = 0 := Nat.eq_zero_of_not_pos hgw
    have h0 : targetPMF st.groupWeightVal hWpos k = 0 := by
      rw [hinter, interGroupPMF_apply, hgw0, Nat.cast_zero, ENNReal.zero_div]
    rw [dite_eq_left h0, dite_eq_right hgw, mul_zero, mul_zero]

/-! ### Streaming Insertion (Section 4.2, `main.tex:387-390`) -/

/-- Streaming edge insertion (`main.tex:387-390`): append neighbor `v` with bias `w` and append
its new neighbor index to every active radix group `k` where `w ∧ 2^k ≠ 0`. -/
def BingoState.insertEdge {V : Type*} {K : ℕ} (st : BingoState V K) (v : V) (w : ℕ) :
    BingoState V K where
  neighbors := st.neighbors ++ [v]
  biases := st.biases ++ [w]
  groupList k :=
    if w &&& 2 ^ k.val ≠ 0 then st.groupList k ++ [st.biases.length] else st.groupList k
  invIndex k :=
    st.invIndex k ++ [if w &&& 2 ^ k.val ≠ 0 then some (st.groupList k).length else none]
  groupWeightVal k :=
    if w &&& 2 ^ k.val ≠ 0 then st.groupWeightVal k + 2 ^ k.val else st.groupWeightVal k

/-- Streaming edge insertion preserves `BingoState.Valid` whenever `w < 2 ^ K` (`main.tex:387-390`).
-/
theorem BingoState.Valid.insertEdge {V : Type*} {K : ℕ} {st : BingoState V K} (hv : st.Valid)
    (v : V) {w : ℕ} (hw : w < 2 ^ K) :
    (st.insertEdge v w).Valid := by
  refine
    { biases_length := by simp [BingoState.insertEdge, hv.biases_length]
      bias_lt := fun i hi ↦ ?_
      invIndex_length := fun k ↦ by simp [BingoState.insertEdge, hv.invIndex_length k]
      groupList_lt := fun k p hp ↦ ?_
      groupList_to_inv := fun k p hp ↦ ?_
      inv_to_groupList := fun k i hi p hinv ↦ ?_
      inv_isSome_iff := fun k i hi ↦ ?_
      groupWeight_eq := fun k ↦ ?_ }
  · simp only [BingoState.insertEdge] at hi ⊢
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hlt | heq
    · rw [List.getElem_append_left hlt]
      exact hv.bias_lt i hlt
    · rw [List.getElem_append_right (by omega)]
      have h0 : i - st.biases.length = 0 := by omega
      simp [h0, hw]
  · simp only [BingoState.insertEdge, List.length_append, List.length_singleton] at hp ⊢
    by_cases hbit : w &&& 2 ^ k.val ≠ 0
    · simp only [ite_eq_left hbit] at hp ⊢
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hp)) with hlt | heq
      · rw [List.getElem_append_left hlt]
        exact Nat.lt_succ_of_lt (hv.groupList_lt k p hlt)
      · rw [List.getElem_append_right (by omega)]
        simp [heq]
    · simp only [ite_eq_right hbit] at hp ⊢
      exact Nat.lt_succ_of_lt (hv.groupList_lt k p hp)
  · simp only [BingoState.insertEdge] at hp ⊢
    by_cases hbit : w &&& 2 ^ k.val ≠ 0
    · simp only [ite_eq_left hbit] at hp ⊢
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hp)) with hlt | heq
      · have hlt_i : (st.groupList k)[p]'hlt < (st.invIndex k).length := by
          rw [hv.invIndex_length k]; exact hv.groupList_lt k p hlt
        simp only [List.getElem_append_left hlt, List.getElem_append_left hlt_i]
        exact hv.groupList_to_inv k p hlt
      · have hidx_eq : (st.groupList k ++ [st.biases.length])[p]'hp = st.biases.length := by
          rw [List.getElem_append_right (by omega)]
          simp [heq]
        simp only [hidx_eq]
        rw [List.getElem_append_right (by rw [hv.invIndex_length k])]
        simp [hv.invIndex_length k, heq]
    · simp only [ite_eq_right hbit] at hp ⊢
      have hlt_i : (st.groupList k)[p]'hp < (st.invIndex k).length := by
        rw [hv.invIndex_length k]; exact hv.groupList_lt k p hp
      rw [List.getElem_append_left hlt_i]
      exact hv.groupList_to_inv k p hp
  · simp only [BingoState.insertEdge] at hi hinv ⊢
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hlt | heq
    · have hlt_inv : i < (st.invIndex k).length := by rw [hv.invIndex_length k]; exact hlt
      rw [List.getElem_append_left hlt_inv] at hinv
      obtain ⟨hp_lt, hp_val⟩ := hv.inv_to_groupList k i hlt p hinv
      by_cases hbit : w &&& 2 ^ k.val ≠ 0
      · refine ⟨by simp [ite_eq_left hbit]; omega, ?_⟩
        simp only [ite_eq_left hbit, List.getElem_append_left hp_lt, hp_val]
      · exact ⟨by simpa [ite_eq_right hbit] using hp_lt, by
          simpa [ite_eq_right hbit] using hp_val⟩
    · rw [List.getElem_append_right (by rw [hv.invIndex_length k]; omega)] at hinv
      have h0 : i - (st.invIndex k).length = 0 := by rw [hv.invIndex_length k]; omega
      simp only [h0, List.getElem_singleton] at hinv
      by_cases hbit : w &&& 2 ^ k.val ≠ 0
      · rw [ite_eq_left hbit] at hinv
        have hp_eq : p = (st.groupList k).length := (Option.some.inj hinv).symm
        refine ⟨by simp [ite_eq_left hbit, hp_eq], ?_⟩
        simp only [ite_eq_left hbit]
        rw [List.getElem_append_right (by omega)]
        simp [hp_eq, heq]
      · rw [ite_eq_right hbit] at hinv
        cases hinv
  · simp only [BingoState.insertEdge] at hi ⊢
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hlt | heq
    · have hlt_inv : i < (st.invIndex k).length := by rw [hv.invIndex_length k]; exact hlt
      rw [List.getElem_append_left hlt_inv, List.getElem_append_left hlt]
      exact hv.inv_isSome_iff k i hlt
    · rw [List.getElem_append_right (by rw [hv.invIndex_length k]; omega),
        List.getElem_append_right (by omega)]
      have h0a : i - (st.invIndex k).length = 0 := by rw [hv.invIndex_length k]; omega
      have h0b : i - st.biases.length = 0 := by omega
      simp only [h0a, h0b, List.getElem_singleton]
      by_cases hbit : w &&& 2 ^ k.val ≠ 0
      · simp [hbit]
      · simp [hbit]
  · simp only [BingoState.insertEdge]
    by_cases hbit : w &&& 2 ^ k.val ≠ 0
    · simp only [ite_eq_left hbit, List.length_append, List.length_singleton, hv.groupWeight_eq k]
      ring
    · simp only [ite_eq_right hbit, hv.groupWeight_eq k]

/-- Exact number of radix groups modified by `insertEdge`: equals `popcount K w ≤ K`
(`O(K)` insertion complexity, `main.tex:442`). -/
theorem BingoState.insertEdge_modifiedGroups_card {V : Type*} {K : ℕ} (st : BingoState V K)
    (v : V) (w : ℕ) :
    (Finset.univ.filter (fun k : Fin K ↦ (st.insertEdge v w).groupList k ≠ st.groupList k)).card =
      popcount K w ∧ popcount K w ≤ K := by
  refine ⟨?_, popcount_le K w⟩
  rw [popcount_eq_sum_ite, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hbit : w &&& 2 ^ k.val ≠ 0
  · have hne : (st.insertEdge v w).groupList k ≠ st.groupList k := by
      simp only [BingoState.insertEdge, ite_eq_left hbit]
      intro h
      have hlen := congrArg List.length h
      simp at hlen
    simp [hbit, hne]
  · push Not at hbit
    have heq : (st.insertEdge v w).groupList k = st.groupList k := by
      simp [BingoState.insertEdge, hbit]
    simp [hbit, heq]

/-- Sampling after streaming insertion yields the exact target distribution of the updated
neighbor list. -/
theorem BingoState.insertEdge_samplingPMF_eq {V : Type*} {K : ℕ} {st : BingoState V K}
    (hv : st.Valid) (v : V) {w : ℕ} (hw : w < 2 ^ K)
    (hpos : 0 < ∑ j, (st.insertEdge v w).biasFn j) :
    (st.insertEdge v w).samplingPMF (hv.insertEdge v hw) hpos =
      targetPMF (st.insertEdge v w).biasFn hpos :=
  BingoState.samplingPMF_eq_targetPMF (st.insertEdge v w) (hv.insertEdge v hw) hpos

/-! ### Streaming Deletion via Swap-with-Tail (Section 4.2, `main.tex:400-408`) -/

/-- Helper updating one radix group's compact array and inverted index on deletion of neighbor
index `idx` via `O(1)` lookup and swap-with-tail (`main.tex:400-407`). -/
def deleteFromGroup (L : List ℕ) (inv : List (Option ℕ)) (idx : ℕ) :
    List ℕ × List (Option ℕ) :=
  match inv[idx]? with
  | some (some pos) =>
    let tailIdx := L.getLastD idx
    ((L.set pos tailIdx).dropLast, (inv.set tailIdx (some pos)).set idx none)
  | _ => (L, inv)

/-- Streaming edge deletion (`main.tex:400-408`, Figure 6): deactivate neighbor index `idx` by
removing it from every active radix group via inverted-index lookup and swap-with-tail, updating
the swapped tail neighbor's inverted index entry in `O(1)` per group (`O(K)` total). -/
def BingoState.deleteEdge {V : Type*} {K : ℕ} (st : BingoState V K) (idx : ℕ) :
    BingoState V K where
  neighbors := st.neighbors
  biases := st.biases.set idx 0
  groupList k := (deleteFromGroup (st.groupList k) (st.invIndex k) idx).1
  invIndex k := (deleteFromGroup (st.groupList k) (st.invIndex k) idx).2
  groupWeightVal k :=
    match (st.invIndex k)[idx]? with
    | some (some _) => st.groupWeightVal k - 2 ^ k.val
    | _ => st.groupWeightVal k

private theorem list_getLastD_eq_getElem {α : Type*} (L : List α) (d : α) (h : 0 < L.length) :
    L.getLastD d = L[L.length - 1]'(by omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  rfl

/-- Streaming edge deletion via swap-with-tail preserves `BingoState.Valid` (`main.tex:400-408`).
-/
theorem BingoState.Valid.deleteEdge {V : Type*} {K : ℕ} {st : BingoState V K} (hv : st.Valid)
    {idx : ℕ} (hidx : idx < st.biases.length) :
    (st.deleteEdge idx).Valid := by
  have hlen_b : (st.deleteEdge idx).biases.length = st.biases.length := by
    simp [BingoState.deleteEdge]
  have hinv_len : ∀ k, ((st.deleteEdge idx).invIndex k).length = st.biases.length := by
    intro k
    simp only [BingoState.deleteEdge, deleteFromGroup]
    cases h : (st.invIndex k)[idx]? with
    | none => exact hv.invIndex_length k
    | some o =>
      cases o with
      | none => exact hv.invIndex_length k
      | some pos => simp [hv.invIndex_length k]
  refine
    { biases_length := by simp [BingoState.deleteEdge, hv.biases_length]
      bias_lt := fun i hi ↦ ?_
      invIndex_length := fun k ↦ by rw [hinv_len k, hlen_b]
      groupList_lt := fun k p hp ↦ ?_
      groupList_to_inv := fun k p hp ↦ ?_
      inv_to_groupList := fun k i hi p hinv ↦ ?_
      inv_isSome_iff := fun k i hi ↦ ?_
      groupWeight_eq := fun k ↦ ?_ }
  · simp only [BingoState.deleteEdge] at hi ⊢
    have hi' : i < st.biases.length := by simpa using hi
    by_cases heq : i = idx
    · subst heq
      rw [List.getElem_set_self (by simpa using hidx)]
      positivity
    · rw [List.getElem_set_ne (Ne.symm heq)]
      exact hv.bias_lt i hi'
  · -- groupList_lt
    have hidx_inv : idx < (st.invIndex k).length := by rw [hv.invIndex_length k]; exact hidx
    have hopt_cases :
        (st.invIndex k)[idx]'hidx_inv = none ∨ ∃ pos, (st.invIndex k)[idx]'hidx_inv = some pos := by
      cases (st.invIndex k)[idx]'hidx_inv <;> simp
    rcases hopt_cases with hopt | ⟨pos, hopt⟩
    · simp only [BingoState.deleteEdge, deleteFromGroup, List.getElem?_eq_getElem hidx_inv, hopt,
        List.length_set] at hp ⊢
      exact hv.groupList_lt k p hp
    · simp only [BingoState.deleteEdge, deleteFromGroup, List.getElem?_eq_getElem hidx_inv, hopt,
        List.length_set] at hp ⊢
      obtain ⟨hpos_lt, _⟩ := hv.inv_to_groupList k idx hidx pos hopt
      have hlast_lt : (st.groupList k).length - 1 < (st.groupList k).length := by omega
      have htail_eq : (st.groupList k).getLastD idx =
          (st.groupList k)[(st.groupList k).length - 1]'hlast_lt :=
        list_getLastD_eq_getElem (st.groupList k) idx (by omega)
      have hp_lt_orig : p < (st.groupList k).length := by
        simp only [List.length_dropLast, List.length_set] at hp; omega
      rw [List.getElem_dropLast]
      by_cases hpeq : p = pos
      · subst hpeq
        rw [List.getElem_set_self (by simpa using hpos_lt), htail_eq]
        exact hv.groupList_lt k ((st.groupList k).length - 1) hlast_lt
      · rw [List.getElem_set_ne (Ne.symm hpeq)]
        exact hv.groupList_lt k p hp_lt_orig
  · -- groupList_to_inv
    have hidx_inv : idx < (st.invIndex k).length := by rw [hv.invIndex_length k]; exact hidx
    have hopt_cases :
        (st.invIndex k)[idx]'hidx_inv = none ∨ ∃ pos, (st.invIndex k)[idx]'hidx_inv = some pos := by
      cases (st.invIndex k)[idx]'hidx_inv <;> simp
    rcases hopt_cases with hopt | ⟨pos, hopt⟩
    · simp only [BingoState.deleteEdge, deleteFromGroup, List.getElem?_eq_getElem hidx_inv, hopt]
        at hp ⊢
      exact hv.groupList_to_inv k p hp
    · simp only [BingoState.deleteEdge, deleteFromGroup, List.getElem?_eq_getElem hidx_inv, hopt]
        at hp ⊢
      obtain ⟨hpos_lt, hpos_val⟩ := hv.inv_to_groupList k idx hidx pos hopt
      have hlast_lt : (st.groupList k).length - 1 < (st.groupList k).length := by omega
      have htail_eq : (st.groupList k).getLastD idx =
          (st.groupList k)[(st.groupList k).length - 1]'hlast_lt :=
        list_getLastD_eq_getElem (st.groupList k) idx (by omega)
      have hp_lt_sub : p < (st.groupList k).length - 1 := by
        simpa [List.length_dropLast, List.length_set] using hp
      have hp_lt_orig : p < (st.groupList k).length := by omega
      simp only [List.getElem_dropLast]
      by_cases hpeq : p = pos
      · subst hpeq
        have hlast_ne_pos : (st.groupList k).length - 1 ≠ p := by omega
        have htail_ne_idx : (st.groupList k).getLastD idx ≠ idx := by
          intro heq
          rw [htail_eq] at heq
          have hinj := hv.groupList_injective k (a₁ := ⟨(st.groupList k).length - 1, hlast_lt⟩)
            (a₂ := ⟨p, hpos_lt⟩) (Fin.ext (by simp [heq, hpos_val]))
          exact hlast_ne_pos (congrArg Fin.val hinj)
        have htail_lt_inv : (st.groupList k).getLastD idx < (st.invIndex k).length := by
          rw [htail_eq, hv.invIndex_length k]
          exact hv.groupList_lt k _ hlast_lt
        simp only [List.getElem_set_self (by simpa using hpos_lt)]
        rw [List.getElem_set_ne htail_ne_idx.symm,
          List.getElem_set_self (by simpa using htail_lt_inv)]
      · have hne_idx : (st.groupList k)[p]'hp_lt_orig ≠ idx := by
          intro heq
          have hinj := hv.groupList_injective k (a₁ := ⟨p, hp_lt_orig⟩) (a₂ := ⟨pos, hpos_lt⟩)
            (Fin.ext (by simp [heq, hpos_val]))
          exact hpeq (congrArg Fin.val hinj)
        have hne_tail : (st.groupList k)[p]'hp_lt_orig ≠ (st.groupList k).getLastD idx := by
          intro heq
          rw [htail_eq] at heq
          have hinj := hv.groupList_injective k (a₁ := ⟨p, hp_lt_orig⟩)
            (a₂ := ⟨(st.groupList k).length - 1, hlast_lt⟩) (Fin.ext (by simp [heq]))
          have hval := congrArg Fin.val hinj
          simp at hval
          omega
        simp only [List.getElem_set_ne (Ne.symm hpeq)]
        rw [List.getElem_set_ne hne_idx.symm, List.getElem_set_ne hne_tail.symm]
        exact hv.groupList_to_inv k p hp_lt_orig
  · -- inv_to_groupList
    have hi_orig : i < st.biases.length := by rwa [hlen_b] at hi
    have hidx_inv : idx < (st.invIndex k).length := by rw [hv.invIndex_length k]; exact hidx
    have hopt_cases :
        (st.invIndex k)[idx]'hidx_inv = none ∨ ∃ pos, (st.invIndex k)[idx]'hidx_inv = some pos := by
      cases (st.invIndex k)[idx]'hidx_inv <;> simp
    rcases hopt_cases with hopt | ⟨pos, hopt⟩
    · simp only [BingoState.deleteEdge, deleteFromGroup, List.getElem?_eq_getElem hidx_inv, hopt]
        at hinv ⊢
      exact hv.inv_to_groupList k i hi_orig p hinv
    · simp only [BingoState.deleteEdge, deleteFromGroup, List.getElem?_eq_getElem hidx_inv, hopt]
        at hinv ⊢
      obtain ⟨hpos_lt, hpos_val⟩ := hv.inv_to_groupList k idx hidx pos hopt
      have hlast_lt : (st.groupList k).length - 1 < (st.groupList k).length := by omega
      have htail_eq : (st.groupList k).getLastD idx =
          (st.groupList k)[(st.groupList k).length - 1]'hlast_lt :=
        list_getLastD_eq_getElem (st.groupList k) idx (by omega)
      by_cases hi_idx : i = idx
      · subst hi_idx
        rw [List.getElem_set_self (by simp [hidx_inv])] at hinv
        cases hinv
      · rw [List.getElem_set_ne (Ne.symm hi_idx)] at hinv
        by_cases hi_tail : i = (st.groupList k).getLastD idx
        · have hpos_ne_last : pos ≠ (st.groupList k).length - 1 := by
            intro heq
            apply hi_idx
            rw [hi_tail, htail_eq]
            simpa [← heq] using hpos_val
          have hpos_lt_new :
              pos < ((st.groupList k).set pos ((st.groupList k).getLastD idx)).dropLast.length := by
            simp only [List.length_dropLast, List.length_set]; omega
          simp only [hi_tail, List.getElem_set_self] at hinv
          have hp_eq : p = pos := (Option.some.inj hinv).symm
          subst hp_eq
          refine ⟨hpos_lt_new, ?_⟩
          rw [List.getElem_dropLast, List.getElem_set_self (by simpa using hpos_lt), hi_tail]
        · rw [List.getElem_set_ne (Ne.symm hi_tail)] at hinv
          obtain ⟨hp_lt, hp_val⟩ := hv.inv_to_groupList k i hi_orig p hinv
          have hp_ne_pos : p ≠ pos := by
            intro heq; subst heq; exact hi_idx (by rw [← hp_val, hpos_val])
          have hp_ne_last : p ≠ (st.groupList k).length - 1 := by
            intro heq; subst heq; exact hi_tail (by rw [htail_eq, hp_val])
          have hp_lt_new :
              p < ((st.groupList k).set pos ((st.groupList k).getLastD idx)).dropLast.length := by
            simp only [List.length_dropLast, List.length_set]; omega
          refine ⟨hp_lt_new, ?_⟩
          rw [List.getElem_dropLast, List.getElem_set_ne (Ne.symm hp_ne_pos), hp_val]
  · -- inv_isSome_iff
    have hi_orig : i < st.biases.length := by rwa [hlen_b] at hi
    have hidx_inv : idx < (st.invIndex k).length := by rw [hv.invIndex_length k]; exact hidx
    have hopt_cases :
        (st.invIndex k)[idx]'hidx_inv = none ∨ ∃ pos, (st.invIndex k)[idx]'hidx_inv = some pos := by
      cases (st.invIndex k)[idx]'hidx_inv <;> simp
    rcases hopt_cases with hopt | ⟨pos, hopt⟩
    · simp only [BingoState.deleteEdge, deleteFromGroup, List.getElem?_eq_getElem hidx_inv, hopt]
      by_cases hi_idx : i = idx
      · subst hi_idx
        simp [List.getElem_set_self, hopt]
      · rw [List.getElem_set_ne (Ne.symm hi_idx)]
        exact hv.inv_isSome_iff k i hi_orig
    · simp only [BingoState.deleteEdge, deleteFromGroup, List.getElem?_eq_getElem hidx_inv, hopt]
      by_cases hi_idx : i = idx
      · subst hi_idx
        simp [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hi_idx), List.getElem_set_ne (Ne.symm hi_idx)]
        by_cases hi_tail : i = (st.groupList k).getLastD idx
        · obtain ⟨hpos_lt, _⟩ := hv.inv_to_groupList k idx hidx pos hopt
          have hlast_lt : (st.groupList k).length - 1 < (st.groupList k).length := by omega
          have htail_eq : (st.groupList k).getLastD idx =
              (st.groupList k)[(st.groupList k).length - 1]'hlast_lt :=
            list_getLastD_eq_getElem (st.groupList k) idx (by omega)
          have htail_some :
              ((st.invIndex k)[i]'(by rw [hv.invIndex_length k]; exact hi_orig)).isSome := by
            have hinv_tail := hv.groupList_to_inv k ((st.groupList k).length - 1) hlast_lt
            have heq_i : (st.groupList k)[(st.groupList k).length - 1]'hlast_lt = i :=
              htail_eq.symm.trans hi_tail.symm
            have hinv_i : (st.invIndex k)[i]'(by rw [hv.invIndex_length k]; exact hi_orig) =
                some ((st.groupList k).length - 1) := by
              convert hinv_tail using 2
              exact heq_i.symm
            rw [hinv_i]; rfl
          have hbit_i : st.biases[i]'hi_orig &&& 2 ^ k.val ≠ 0 :=
            (hv.inv_isSome_iff k i hi_orig).mp htail_some
          rw [iff_true_intro hbit_i, iff_true]
          simp [hi_tail, List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm hi_tail)]
          exact hv.inv_isSome_iff k i hi_orig
  · -- groupWeight_eq
    have hidx_inv : idx < (st.invIndex k).length := by rw [hv.invIndex_length k]; exact hidx
    simp only [BingoState.deleteEdge, deleteFromGroup, List.getElem?_eq_getElem hidx_inv]
    cases hopt : (st.invIndex k)[idx]'hidx_inv with
    | none => exact hv.groupWeight_eq k
    | some pos =>
      simp only [List.length_dropLast, List.length_set, hv.groupWeight_eq k]
      obtain ⟨hpos_lt, _⟩ := hv.inv_to_groupList k idx hidx pos hopt
      have hlen_pos : 1 ≤ (st.groupList k).length := by omega
      rw [Nat.sub_mul, one_mul]

/-- Exact number of radix groups modified by `deleteEdge`: equals `popcount K st.biases[idx] ≤ K`
(`O(K)` deletion complexity, `main.tex:443`). -/
theorem BingoState.deleteEdge_modifiedGroups_card {V : Type*} {K : ℕ} {st : BingoState V K}
    (hv : st.Valid) {idx : ℕ} (hidx : idx < st.biases.length) :
    (Finset.univ.filter (fun k : Fin K ↦
        (st.deleteEdge idx).groupList k ≠ st.groupList k)).card =
      popcount K (st.biases[idx]'hidx) ∧ popcount K (st.biases[idx]'hidx) ≤ K := by
  refine ⟨?_, popcount_le K _⟩
  rw [popcount_eq_sum_ite, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hidx_inv : idx < (st.invIndex k).length := by rw [hv.invIndex_length k]; exact hidx
  by_cases hbit : st.biases[idx]'hidx &&& 2 ^ k.val ≠ 0
  · have hsome : ((st.invIndex k)[idx]'hidx_inv).isSome := (hv.inv_isSome_iff k idx hidx).mpr hbit
    obtain ⟨pos, hopt⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hpos_lt, _⟩ := hv.inv_to_groupList k idx hidx pos hopt
    have hne : (st.deleteEdge idx).groupList k ≠ st.groupList k := by
      intro heq
      have hlen := congrArg List.length heq
      simp only [BingoState.deleteEdge, deleteFromGroup, List.getElem?_eq_getElem hidx_inv, hopt,
        List.length_dropLast, List.length_set] at hlen
      omega
    simp [hbit, hne]
  · push Not at hbit
    have hnone : (st.invIndex k)[idx]'hidx_inv = none := by
      rw [← Option.not_isSome_iff_eq_none]
      intro hsome
      exact ((hv.inv_isSome_iff k idx hidx).mp hsome) hbit
    have heq : (st.deleteEdge idx).groupList k = st.groupList k := by
      simp [BingoState.deleteEdge, deleteFromGroup, List.getElem?_eq_getElem hidx_inv, hnone]
    simp [hbit, heq]

/-- Sampling after streaming deletion yields `0` on the deleted index and the exact renormalized
target distribution on the remaining neighbors. -/
theorem BingoState.deleteEdge_samplingPMF_eq {V : Type*} {K : ℕ} {st : BingoState V K}
    (hv : st.Valid) {idx : ℕ} (hidx : idx < st.biases.length)
    (hpos : 0 < ∑ j, (st.deleteEdge idx).biasFn j) :
    (st.deleteEdge idx).samplingPMF (hv.deleteEdge hidx) hpos =
      targetPMF (st.deleteEdge idx).biasFn hpos :=
  BingoState.samplingPMF_eq_targetPMF (st.deleteEdge idx) (hv.deleteEdge hidx) hpos

/-! ### Space Complexity Analysis (Section 4.4, `main.tex:478-479`) -/

/-- Total inverted-index memory footprint `∑_k |(invIndex k)|` (`main.tex:479`). -/
def BingoState.invIndexSpace {V : Type*} {K : ℕ} (st : BingoState V K) : ℕ :=
  ∑ k : Fin K, (st.invIndex k).length

/-- Total intra-group neighbor-index list memory footprint `∑_k |(groupList k)|` (`main.tex:479`).
-/
def BingoState.intraGroupSpace {V : Type*} {K : ℕ} (st : BingoState V K) : ℕ :=
  ∑ k : Fin K, (st.groupList k).length

/-- Inverted-index memory equals `d · K` (`main.tex:479`). -/
theorem BingoState.Valid.invIndexSpace_eq {V : Type*} {K : ℕ} {st : BingoState V K}
    (hv : st.Valid) :
    st.invIndexSpace = st.biases.length * K := by
  rw [BingoState.invIndexSpace]
  simp_rw [hv.invIndex_length]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Intra-group neighbor-index list memory equals `∑_i popc(w_i)` by double counting
(`main.tex:479`). -/
theorem BingoState.Valid.intraGroupSpace_eq_sum_popcount {V : Type*} {K : ℕ}
    {st : BingoState V K} (hv : st.Valid) :
    st.intraGroupSpace = ∑ i : Fin st.biases.length, popcount K st.biases[i] := by
  rw [BingoState.intraGroupSpace]
  simp_rw [hv.groupList_length_eq_card, popcount_eq_sum_ite]
  have hcard :
      ∀ k : Fin K,
        (radixGroup st.biasFn k.val).card =
          ∑ i : Fin st.biases.length, if st.biases[i] &&& 2 ^ k.val ≠ 0 then 1 else 0 := by
    intro k
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp [mem_radixGroup_iff]
  simp_rw [hcard]
  exact Finset.sum_comm

/-- **Space Complexity Theorem** (`main.tex:478-479`): if every edge has `popc(w_i) ≤ t`, total
auxiliary space is at most `d · (K + t)`; unconditionally, total space is at most `2 · d · K`
(`O(d · K)`). -/
theorem BingoState.Valid.totalSpace_le_of_popcount_le {V : Type*} {K : ℕ} {st : BingoState V K}
    (hv : st.Valid) {t : ℕ} (ht : ∀ i : Fin st.biases.length, popcount K st.biases[i] ≤ t) :
    st.invIndexSpace + st.intraGroupSpace ≤ st.biases.length * (K + t) := by
  rw [hv.invIndexSpace_eq, hv.intraGroupSpace_eq_sum_popcount, mul_add]
  refine Nat.add_le_add_left ?_ _
  calc ∑ i : Fin st.biases.length, popcount K st.biases[i]
      ≤ ∑ _i : Fin st.biases.length, t := Finset.sum_le_sum fun i _ ↦ ht i
    _ = st.biases.length * t := by simp

/-- Unconditional `2 · d · K` space complexity bound (`main.tex:479`). -/
theorem BingoState.Valid.totalSpace_le {V : Type*} {K : ℕ} {st : BingoState V K}
    (hv : st.Valid) :
    st.invIndexSpace + st.intraGroupSpace ≤ 2 * (st.biases.length * K) := by
  have h := hv.totalSpace_le_of_popcount_le (t := K) (fun i ↦ popcount_le K st.biases[i])
  linarith

/-! ### Two-Phase Parallel Delete-and-Swap (Section 5.2, `main.tex:575-577`) -/

/-- Front indices `{0, ..., L - N - 1}` of an array of length `L` with `N` deletions. -/
def frontIndices (L N : ℕ) : Finset (Fin L) :=
  Finset.univ.filter (fun p : Fin L ↦ p.val < L - N)

/-- Tail indices `{L - N, ..., L - 1}` of an array of length `L` with `N` deletions. -/
def tailIndices (L N : ℕ) : Finset (Fin L) :=
  Finset.univ.filter (fun p : Fin L ↦ L - N ≤ p.val)

/-- Deleted entries located in the front segment (to be overwritten in Phase (ii)). -/
def frontDeleted {L : ℕ} (D : Finset (Fin L)) : Finset (Fin L) :=
  D ∩ frontIndices L D.card

/-- Deleted entries located in the tail segment (removed in Phase (i), cardinality `γ`). -/
def tailDeleted {L : ℕ} (D : Finset (Fin L)) : Finset (Fin L) :=
  D ∩ tailIndices L D.card

/-- Surviving entries located in the tail segment (copied into `frontDeleted D` in Phase (ii)). -/
def tailSurvivors {L : ℕ} (D : Finset (Fin L)) : Finset (Fin L) :=
  tailIndices L D.card \ D

/-- The tail segment has exact cardinality `N` whenever `N ≤ L`. -/
theorem card_tailIndices_eq {L N : ℕ} (hN : N ≤ L) :
    (tailIndices L N).card = N := by
  rw [tailIndices]
  have hbij : (Finset.univ.filter (fun p : Fin L ↦ L - N ≤ p.val)).card =
      (Finset.Ico (L - N) L).card := by
    refine Finset.card_bij (fun p _ ↦ p.val) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_Ico.mpr ⟨hp.2, p.isLt⟩
    · intro p₁ _ p₂ _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
  rw [hbij, Nat.card_Ico]
  omega

private theorem card_deleted_le {L : ℕ} (D : Finset (Fin L)) : D.card ≤ L := by
  simpa using Finset.card_le_univ D

/-- Phase (i) leaves exactly `N - γ` surviving elements in the tail (`main.tex:577`). -/
theorem card_tailSurvivors_eq {L : ℕ} (D : Finset (Fin L)) :
    (tailSurvivors D).card = D.card - (tailDeleted D).card := by
  rw [tailSurvivors, tailDeleted, Finset.card_sdiff, Finset.inter_comm,
    card_tailIndices_eq (card_deleted_le D)]

/-- Phase (ii) must fill exactly `N - γ` deleted slots in the front (`main.tex:577`). -/
theorem card_frontDeleted_eq {L : ℕ} (D : Finset (Fin L)) :
    (frontDeleted D).card = D.card - (tailDeleted D).card := by
  have hdisj : Disjoint (frontDeleted D) (tailDeleted D) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [frontDeleted, frontIndices, Finset.mem_inter, Finset.mem_filter] at hp1
    rw [tailDeleted, tailIndices, Finset.mem_inter, Finset.mem_filter] at hp2
    omega
  have hunion : frontDeleted D ∪ tailDeleted D = D := by
    ext p
    simp only [frontDeleted, tailDeleted, frontIndices, tailIndices, Finset.mem_union,
      Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hD, _⟩ | ⟨hD, _⟩) <;> exact hD
    · intro hD
      rcases lt_or_ge p.val (L - D.card) with hlt | hge
      · exact Or.inl ⟨hD, hlt⟩
      · exact Or.inr ⟨hD, hge⟩
  have hadd : (frontDeleted D).card + (tailDeleted D).card = D.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

/-- **Exact Match Theorem for Two-Phase Parallel Delete-and-Swap** (`main.tex:577`):
the number of front deletions equals the number of surviving tail elements (`N - γ`). -/
theorem card_frontDeleted_eq_card_tailSurvivors {L : ℕ} (D : Finset (Fin L)) :
    (frontDeleted D).card = (tailSurvivors D).card := by
  rw [card_frontDeleted_eq, card_tailSurvivors_eq]

/-- **Conflict-Freedom**: every write index in `frontDeleted D` is strictly smaller than every
read index in `tailSurvivors D`, guaranteeing zero read/write hazards in parallel Phase (ii). -/
theorem frontDeleted_lt_tailSurvivors {L : ℕ} (D : Finset (Fin L))
    {p q : Fin L} (hp : p ∈ frontDeleted D) (hq : q ∈ tailSurvivors D) :
    p.val < q.val := by
  rw [frontDeleted, frontIndices, Finset.mem_inter, Finset.mem_filter] at hp
  rw [tailSurvivors, tailIndices, Finset.mem_sdiff, Finset.mem_filter] at hq
  omega

/-- Two-phase parallel delete-and-swap (`main.tex:575-577`): given any parallel pairing
`φ : frontDeleted D ≃ tailSurvivors D`, overwrite each deleted front slot `p` with `a (φ p)`
and truncate the array to length `L - D.card`. -/
def twoPhaseDeleteSwap {α : Type*} {L : ℕ} (a : Fin L → α) (D : Finset (Fin L))
    (φ : {p : Fin L // p ∈ frontDeleted D} ≃ {q : Fin L // q ∈ tailSurvivors D}) :
    Fin (L - D.card) → α :=
  fun p ↦
    let pL : Fin L := ⟨p.val, by omega⟩
    if hD : pL ∈ D then
      have hfd : pL ∈ frontDeleted D := by
        rw [frontDeleted, frontIndices, Finset.mem_inter, Finset.mem_filter]
        exact ⟨hD, Finset.mem_univ _, p.isLt⟩
      a (φ ⟨pL, hfd⟩).1
    else
      a pL

/-- Explicit bijection `Fin (L - D.card) ≃ {q : Fin L // q ∉ D}` induced by two-phase parallel
delete-and-swap. -/
def twoPhaseDeleteSwapEquiv {L : ℕ} (D : Finset (Fin L))
    (φ : {p : Fin L // p ∈ frontDeleted D} ≃ {q : Fin L // q ∈ tailSurvivors D}) :
    Fin (L - D.card) ≃ {q : Fin L // q ∉ D} where
  toFun p :=
    let pL : Fin L := ⟨p.val, by omega⟩
    if hD : pL ∈ D then
      have hfd : pL ∈ frontDeleted D := by
        rw [frontDeleted, frontIndices, Finset.mem_inter, Finset.mem_filter]
        exact ⟨hD, Finset.mem_univ _, p.isLt⟩
      ⟨(φ ⟨pL, hfd⟩).1, (Finset.mem_sdiff.mp (φ ⟨pL, hfd⟩).2).2⟩
    else
      ⟨pL, hD⟩
  invFun q :=
    if hlt : q.1.val < L - D.card then
      ⟨q.1.val, hlt⟩
    else
      have hts : q.1 ∈ tailSurvivors D := by
        rw [tailSurvivors, tailIndices, Finset.mem_sdiff, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, by omega⟩, q.2⟩
      have hfd := (φ.symm ⟨q.1, hts⟩).2
      have hlt' : (φ.symm ⟨q.1, hts⟩).1.val < L - D.card := by
        simp only [frontDeleted, frontIndices, Finset.mem_inter, Finset.mem_filter] at hfd
        exact hfd.2.2
      ⟨(φ.symm ⟨q.1, hts⟩).1.val, hlt'⟩
  left_inv p := by
    dsimp only
    let pL : Fin L := ⟨p.val, by omega⟩
    by_cases hD : pL ∈ D
    · simp only [pL] at hD ⊢
      rw [dite_eq_left hD]
      have hfd : pL ∈ frontDeleted D := by
        rw [frontDeleted, frontIndices, Finset.mem_inter, Finset.mem_filter]
        exact ⟨hD, Finset.mem_univ _, p.isLt⟩
      have hnot_lt : ¬ (φ ⟨pL, hfd⟩).1.val < L - D.card := by
        have hts := (φ ⟨pL, hfd⟩).2
        simp only [tailSurvivors, tailIndices, Finset.mem_sdiff, Finset.mem_filter] at hts
        omega
      dsimp only [pL] at hnot_lt
      rw [dite_eq_right hnot_lt]
      apply Fin.ext
      have hsymm : φ.symm ⟨(φ ⟨pL, hfd⟩).1, (φ ⟨pL, hfd⟩).2⟩ = ⟨pL, hfd⟩ :=
        φ.symm_apply_apply ⟨pL, hfd⟩
      exact congrArg (fun x ↦ x.1.val) hsymm
    · simp only [dite_eq_right hD, pL]
      rw [dite_eq_left p.isLt]
  right_inv q := by
    dsimp only
    by_cases hlt : q.1.val < L - D.card
    · simp only [dite_eq_left hlt]
      have hnotD : (⟨q.1.val, by omega⟩ : Fin L) ∉ D := by
        convert q.2
      rw [dite_eq_right hnotD]
    · simp only [dite_eq_right hlt]
      have hts : q.1 ∈ tailSurvivors D := by
        rw [tailSurvivors, tailIndices, Finset.mem_sdiff, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, by omega⟩, q.2⟩
      have hfd := (φ.symm ⟨q.1, hts⟩).2
      have hfin : (⟨(φ.symm ⟨q.1, hts⟩).1.val, by omega⟩ : Fin L) = (φ.symm ⟨q.1, hts⟩).1 :=
        Fin.eta _ _
      have hmemD : (⟨(φ.symm ⟨q.1, hts⟩).1.val, by omega⟩ : Fin L) ∈ D := by
        rw [hfin]
        exact (Finset.mem_inter.mp hfd).1
      rw [dite_eq_left hmemD]
      apply Subtype.ext
      have harg :
          (⟨(⟨(φ.symm ⟨q.1, hts⟩).1.val, by omega⟩ : Fin L), by
            simp only [frontDeleted, frontIndices, Finset.mem_inter, Finset.mem_filter] at hfd ⊢
            exact ⟨hmemD, Finset.mem_univ _, hfd.2.2⟩⟩ :
            {p : Fin L // p ∈ frontDeleted D}) = φ.symm ⟨q.1, hts⟩ :=
        Subtype.ext hfin
      simp [harg]

/-- `twoPhaseDeleteSwap` equals `a` composed with the bijection `twoPhaseDeleteSwapEquiv`. -/
theorem twoPhaseDeleteSwap_eq_comp {α : Type*} {L : ℕ} (a : Fin L → α) (D : Finset (Fin L))
    (φ : {p : Fin L // p ∈ frontDeleted D} ≃ {q : Fin L // q ∈ tailSurvivors D})
    (p : Fin (L - D.card)) :
    twoPhaseDeleteSwap a D φ p = a (twoPhaseDeleteSwapEquiv D φ p).1 := by
  unfold twoPhaseDeleteSwap twoPhaseDeleteSwapEquiv
  simp only [Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- **Compactness / No-Duplicates Preservation**: if the original intra-group list `a` is
injective, then `twoPhaseDeleteSwap a D φ` is injective with zero bubbles or duplicates. -/
theorem twoPhaseDeleteSwap_injective {α : Type*} {L : ℕ} {a : Fin L → α}
    (ha : Function.Injective a) (D : Finset (Fin L))
    (φ : {p : Fin L // p ∈ frontDeleted D} ≃ {q : Fin L // q ∈ tailSurvivors D}) :
    Function.Injective (twoPhaseDeleteSwap a D φ) := by
  intro p₁ p₂ h
  rw [twoPhaseDeleteSwap_eq_comp, twoPhaseDeleteSwap_eq_comp] at h
  exact (twoPhaseDeleteSwapEquiv D φ).injective (Subtype.ext (ha h))

/-- **Exact Surviving Element Set**: the range of `twoPhaseDeleteSwap a D φ` equals the image
of the surviving indices `{q | q ∉ D}` under `a`. -/
theorem twoPhaseDeleteSwap_range {α : Type*} {L : ℕ} (a : Fin L → α) (D : Finset (Fin L))
    (φ : {p : Fin L // p ∈ frontDeleted D} ≃ {q : Fin L // q ∈ tailSurvivors D}) :
    Set.range (twoPhaseDeleteSwap a D φ) = a '' {q : Fin L | q ∉ D} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    rw [twoPhaseDeleteSwap_eq_comp]
    exact ⟨(twoPhaseDeleteSwapEquiv D φ p).1, (twoPhaseDeleteSwapEquiv D φ p).2, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(twoPhaseDeleteSwapEquiv D φ).symm ⟨q, hq⟩, ?_⟩
    rw [twoPhaseDeleteSwap_eq_comp, Equiv.apply_symm_apply]

/-- **Uniform Sampling Preservation**: uniform intra-group sampling on the compacted array
produced by two-phase parallel delete-and-swap equals uniform sampling on the surviving elements
(`main.tex:573-577`). -/
theorem twoPhaseDeleteSwap_uniformPMF {α : Type*} {L : ℕ} (a : Fin L → α) (D : Finset (Fin L))
    (φ : {p : Fin L // p ∈ frontDeleted D} ≃ {q : Fin L // q ∈ tailSurvivors D})
    (hrem : 0 < L - D.card) :
    let _ : Nonempty (Fin (L - D.card)) := Fin.pos_iff_nonempty.mp hrem
    have hne : (Finset.univ \ D).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin]
      exact hrem
    (Cslib.Probability.PMF.uniformOfFintype (Fin (L - D.card))).map
        (twoPhaseDeleteSwap a D φ) =
      (Cslib.Probability.PMF.uniformOfFinset (Finset.univ \ D) hne).map a := by
  intro _ hne
  classical
  have hfun : twoPhaseDeleteSwap a D φ = (fun q : {q : Fin L // q ∉ D} ↦ a q.1) ∘
      twoPhaseDeleteSwapEquiv D φ := by
    ext p; exact twoPhaseDeleteSwap_eq_comp a D φ p
  have hne_sub : Nonempty {q : Fin L // q ∉ D} :=
    ⟨twoPhaseDeleteSwapEquiv D φ ⟨0, hrem⟩⟩
  rw [hfun, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (twoPhaseDeleteSwapEquiv D φ)]
  have hset_eq :
      (Finset.univ \ D : Finset (Fin L)) = Finset.univ.filter (fun q : Fin L ↦ q ∉ D) := by
    ext q; simp
  ext x
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  have hcard : Fintype.card {q : Fin L // q ∉ D} = (Finset.univ \ D).card := by
    rw [Fintype.card_subtype, ← hset_eq]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply,
    Cslib.Probability.PMF.uniformOfFinset_apply, hcard]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ D))
    (fun q _ hq ↦ by simp [hq])]
  refine Finset.sum_bij (fun q _ ↦ q.1) (fun q _ ↦ by simp [q.2])
    (fun q₁ _ q₂ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_sdiff.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
    (fun q _ ↦ by simp [q.2])

/-! ### Concrete Streaming Witness Matching Figures 4–6 (`main.tex:365, 388, 407`) -/

/-- Concrete end-to-end streaming witness starting from `BingoState.empty ℕ 3`, inserting the
running-example edges `(1, 5), (4, 4), (5, 3)`, inserting `(3, 3)` (Figure 5, `main.tex:388`),
and deleting index `0` (`(2, 1, 5)`, Figure 6, `main.tex:407`): preserves `BingoState.Valid`,
exact group weights, and space bound `≤ 2 · d · K`. -/
theorem streaming_runningExample_witness :
    let st0 : BingoState ℕ 3 := BingoState.empty ℕ 3
    let st1 := ((st0.insertEdge 1 5).insertEdge 4 4).insertEdge 5 3
    let st2 := st1.insertEdge 3 3
    let st3 := st2.deleteEdge 0
    st1.Valid ∧ st2.Valid ∧ st3.Valid ∧
    st1.groupWeightVal 0 = 2 ∧ st1.groupWeightVal 1 = 2 ∧ st1.groupWeightVal 2 = 8 ∧
    st2.groupWeightVal 0 = 3 ∧ st2.groupWeightVal 1 = 4 ∧ st2.groupWeightVal 2 = 8 ∧
    st3.groupWeightVal 0 = 2 ∧ st3.groupWeightVal 1 = 4 ∧ st3.groupWeightVal 2 = 4 ∧
    st2.invIndexSpace + st2.intraGroupSpace ≤ 2 * (st2.biases.length * 3) := by
  intro st0 st1 st2 st3
  have hv0 : st0.Valid := BingoState.empty_valid ℕ 3
  have hv1a : (st0.insertEdge 1 5).Valid := hv0.insertEdge 1 (by decide)
  have hv1b : ((st0.insertEdge 1 5).insertEdge 4 4).Valid := hv1a.insertEdge 4 (by decide)
  have hv1 : st1.Valid := hv1b.insertEdge 5 (by decide)
  have hv2 : st2.Valid := hv1.insertEdge 3 (by decide)
  have hv3 : st3.Valid := hv2.deleteEdge (by decide)
  refine ⟨hv1, hv2, hv3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hv2.totalSpace_le⟩ <;>
  · decide

end Papers.arxiv_2504_10233
