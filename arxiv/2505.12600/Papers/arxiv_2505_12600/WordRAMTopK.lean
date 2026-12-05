module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Luan Nguyen, Hoa T. Vu, "Fast and
   Simple Densest Subgraph with Predictions", arXiv:2505.12600,
   https://arxiv.org/abs/2505.12600. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Sorting.Counting
public import CslibFrontier.Computability.WordRAM.Structured
public import Papers.arxiv_2505_12600.Defs

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.Finset.Card

/-!
# Deterministic Linear-Time Word-RAM Top-`k` Augmentation (`arXiv:2505.12600`)

This module defines and verifies a deterministic `O(n)` Word-RAM subroutine
`topKAugmentCode` that, given an `n`-vertex membership indicator array `inS[0..n-1]`, an integer
score array `score[0..n-1]` with values in `{0, …, n}`, and a budget `k`, writes to `out[0..n-1]`
the indicator array of `S ∪ U` where `U ⊆ V \ S` is a top-`k` subset under `score`
(`IsTopKSubset`).

The subroutine assigns key `0` to vertices in `S` and `score(v) + 1 ∈ {1, …, n + 1}` to vertices
outside `S`, then executes an exact ascending stable counting sort (verified against
`Cslib.Algorithms.CountingSort.position`) and marks the last `min k (n - |S|)` entries of the
sorted permutation in `out`. Both Algorithm 1 (undirected / clique-density) and Algorithm 2
(directed, called twice) invoke this shared subroutine.

## Main definitions

* `Papers.«arxiv-2505.12600».countingKey`, `Papers.«arxiv-2505.12600».countingTopK`,
  `Papers.«arxiv-2505.12600».countingAugmentWords`: pure counting-sort specification of top-`k`
  augmentation.
* `Papers.«arxiv-2505.12600».topKAugmentCode`: 24-register Word-RAM subroutine executing the
  4-loop counting-sort top-`k` augmentation.

## Main results

* `Papers.«arxiv-2505.12600».countingTopK_isTopKSubset`: proves `countingTopK` satisfies
  `IsTopKSubset score (Finset.univ \ S) k`.
* `Papers.«arxiv-2505.12600».topKAugmentCode_spec`: verifies that `topKAugmentCode` computes
  `S ∪ countingTopK` in at most `46 * n + 40` Word-RAM instructions while preserving caller
  registers and memory outside the output and scratch blocks.
-/

public section

namespace Papers.arxiv_2505_12600

open Finset
open Cslib.WordRAM
open Cslib.Algorithms.CountingSort

section PureModel

/-- Bucket key for unified counting sort over `Fin n`: vertices in `S` receive key `0`, while
vertices outside `S` receive `score v + 1`. -/
def countingKey (n : ℕ) (inS : Fin n → Bool) (score : Fin n → ℕ) (v : ℕ) : ℕ :=
  if h : v < n then if inS ⟨v, h⟩ then 0 else score ⟨v, h⟩ + 1 else 0

/-- Deterministic top-`k` subset of `V \ S` produced by taking the last `min k (n - |S|)`
positions of the stable ascending counting sort under `countingKey`. -/
def countingTopK (n : ℕ) (inS : Fin n → Bool) (score : Fin n → ℕ) (k : ℕ) : Finset (Fin n) :=
  let S : Finset (Fin n) := Finset.univ.filter (fun v ↦ inS v = true)
  let start : ℕ := n - min k (n - #S)
  Finset.univ.filter (fun v : Fin n ↦ start ≤ position (countingKey n inS score) n v.val)

/-- Length-`n` `0`/`1` word-list encoding of the augmented vertex set `S ∪ countingTopK`. -/
def countingAugmentWords (n : ℕ) (inS : Fin n → Bool) (score : Fin n → ℕ) (k : ℕ) : List ℕ :=
  let S : Finset (Fin n) := Finset.univ.filter (fun v ↦ inS v = true)
  let U : Finset (Fin n) := countingTopK n inS score k
  (List.finRange n).map fun v ↦ if v ∈ S ∪ U then 1 else 0

/-- Length of `countingAugmentWords` is `n`. -/
@[simp]
theorem length_countingAugmentWords (n : ℕ) (inS : Fin n → Bool) (score : Fin n → ℕ) (k : ℕ) :
    (countingAugmentWords n inS score k).length = n := by
  simp [countingAugmentWords]

/-- Every key of a vertex `v < n` is at most `n + 1` whenever `score ≤ n`. -/
theorem countingKey_lt_add_two {n : ℕ} {inS : Fin n → Bool} {score : Fin n → ℕ}
    (hscore : ∀ v : Fin n, score v ≤ n) {v : ℕ} (hv : v < n) :
    countingKey n inS score v < n + 2 := by
  simp only [countingKey, dite_eq_left hv]
  split_ifs
  · omega
  · have := hscore ⟨v, hv⟩
    omega

/-- The number of vertices with `countingKey = 0` equals `#S`. -/
theorem count_countingKey_zero (n : ℕ) (inS : Fin n → Bool) (score : Fin n → ℕ) :
    Nat.count (fun v ↦ countingKey n inS score v = 0) n =
      #(Finset.univ.filter (fun v : Fin n ↦ inS v = true)) := by
  rw [Nat.count_eq_card_filter_range]
  refine Finset.card_bij (fun i hi ↦ ⟨i, mem_range.mp (mem_filter.mp hi).1⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun v hv ↦ ?_)
  · have hmem := mem_filter.mp hi
    have hlt : i < n := mem_range.mp hmem.1
    have hkey : countingKey n inS score i = 0 := hmem.2
    simp only [countingKey, dite_eq_left hlt] at hkey
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hne
    have hfalse : inS ⟨i, hlt⟩ = false := Bool.eq_false_iff.mpr hne
    simp [hfalse] at hkey
  · refine ⟨v.val, mem_filter.mpr ⟨mem_range.mpr v.isLt, ?_⟩, rfl⟩
    have htrue : inS v = true := (mem_filter.mp hv).2
    simp [countingKey, v.isLt, htrue]

/-- A vertex `v : Fin n` lies in `S` iff its counting-sort position is strictly less than `#S`. -/
theorem position_lt_card_iff_mem (n : ℕ) (inS : Fin n → Bool) (score : Fin n → ℕ) (v : Fin n) :
    position (countingKey n inS score) n v.val <
        #(Finset.univ.filter (fun u : Fin n ↦ inS u = true)) ↔
      inS v = true := by
  have h0 : Nat.count (fun k ↦ countingKey n inS score k < 0) n = 0 := by
    simp [Nat.count_eq_card_filter_range]
  have h1 : Nat.count (fun k ↦ countingKey n inS score k < 1) n =
      #(Finset.univ.filter (fun u : Fin n ↦ inS u = true)) := by
    rw [← count_countingKey_zero n inS score, Nat.count_eq_card_filter_range,
      Nat.count_eq_card_filter_range]
    congr 1
    ext i
    simp only [mem_filter, mem_range, Nat.lt_one_iff]
  have hiff := position_mem_iff (countingKey n inS score) v.isLt 0
  rw [h0, h1] at hiff
  constructor
  · intro hlt
    have hkey0 : countingKey n inS score v.val = 0 := hiff.mp ⟨Nat.zero_le _, hlt⟩
    simp only [countingKey, dite_eq_left v.isLt] at hkey0
    by_contra hne
    have hfalse : inS v = false := Bool.eq_false_iff.mpr hne
    simp [hfalse] at hkey0
  · intro htrue
    have hkey0 : countingKey n inS score v.val = 0 := by simp [countingKey, v.isLt, htrue]
    exact (hiff.mpr hkey0).2

/-- `countingTopK n inS score k` is a genuine top-`k` subset of `Finset.univ \ S` under `score`. -/
theorem countingTopK_isTopKSubset (n : ℕ) (inS : Fin n → Bool) (score : Fin n → ℕ) (k : ℕ) :
    IsTopKSubset score
      (Finset.univ \ Finset.univ.filter (fun v : Fin n ↦ inS v = true)) k
      (countingTopK n inS score k) := by
  set S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ inS v = true)
  set start : ℕ := n - min k (n - #S)
  have hScard : #S ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin n)
  have hrem : #(Finset.univ \ S) = n - #S := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  have hS_le_start : #S ≤ start := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hv_ge : start ≤ position (countingKey n inS score) n v.val := by
      simpa only [countingTopK, mem_filter, mem_univ, true_and] using hv
    refine mem_sdiff.mpr ⟨mem_univ _, fun hvS ↦ ?_⟩
    have hlt : position (countingKey n inS score) n v.val < #S :=
      (position_lt_card_iff_mem n inS score v).mpr (mem_filter.mp hvS).2
    omega
  · rw [hrem]
    let e : Fin n → Fin n := fun v ↦
      ⟨position (countingKey n inS score) n v.val, position_lt _ v.isLt⟩
    have he_bij : Function.Bijective e := position_bijective (countingKey n inS score) n
    have hcard_eq : #(countingTopK n inS score k) =
        #(Finset.univ.filter (fun j : Fin n ↦ start ≤ j.val)) := by
      refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ he_bij.1 h) (fun j hj ↦ ?_)
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simpa only [countingTopK, mem_filter, mem_univ, true_and] using hv
      · obtain ⟨v, rfl⟩ := he_bij.2 j
        exact ⟨v, by simpa only [countingTopK, mem_filter, mem_univ, true_and] using
          (mem_filter.mp hj).2, rfl⟩
    have htail : #(Finset.univ.filter (fun j : Fin n ↦ start ≤ j.val)) = n - start := by
      have hbij : #(Finset.univ.filter (fun j : Fin n ↦ start ≤ j.val)) =
          #(Ico start n) := by
        refine Finset.card_bij (fun j _ ↦ j.val)
          (fun j hj ↦ mem_Ico.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (mem_Ico.mp hm).2⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hm).1⟩, rfl⟩)
      rw [hbij, Nat.card_Ico]
    rw [hcard_eq, htail]
    omega
  · intro u hu v hv
    have hu_ge : start ≤ position (countingKey n inS score) n u.val := by
      simpa only [countingTopK, mem_filter, mem_univ, true_and] using hu
    have hv_not : ¬(start ≤ position (countingKey n inS score) n v.val) := by
      have := (mem_sdiff.mp hv).2
      simpa only [countingTopK, mem_filter, mem_univ, true_and] using this
    have hu_notS : inS u = false := by
      have hnotS : u ∉ S := fun huS ↦ by
        have hlt : position (countingKey n inS score) n u.val < #S :=
          (position_lt_card_iff_mem n inS score u).mpr (mem_filter.mp huS).2
        omega
      exact Bool.eq_false_iff.mpr fun ht ↦ hnotS (mem_filter.mpr ⟨mem_univ _, ht⟩)
    have hv_notS : inS v = false := by
      have hnotS : v ∉ S := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
      exact Bool.eq_false_iff.mpr fun ht ↦ hnotS (mem_filter.mpr ⟨mem_univ _, ht⟩)
    by_contra hlt
    have hscore_lt : score u < score v := by omega
    have hkey_lt : countingKey n inS score u.val < countingKey n inS score v.val := by
      simp only [countingKey, dite_eq_left u.isLt, dite_eq_left v.isLt, Fin.eta, hu_notS, hv_notS,
        Bool.false_eq_true, ↓reduceIte]
      omega
    have hpos_lt := position_lt_key (countingKey n inS score) u.isLt hkey_lt
    have h1 : position (countingKey n inS score) n v.val < start := Nat.lt_of_not_ge hv_not
    exact absurd (hpos_lt.trans h1) (Nat.not_lt.mpr hu_ge)

/-- Entrywise characterization of `countingAugmentWords`. -/
theorem getElem_countingAugmentWords (n : ℕ) (inS : Fin n → Bool) (score : Fin n → ℕ) (k : ℕ)
    (v : Fin n) :
    (countingAugmentWords n inS score k)[v.val]'(by simp [v.isLt]) =
      if v ∈ Finset.univ.filter (fun u : Fin n ↦ inS u = true) ∪ countingTopK n inS score k
      then 1 else 0 := by
  simp [countingAugmentWords]

end PureModel

section WordRAMCode

/-! ### Shared 24-register allocation

Registers `0..17` are used by `topKAugmentCode`; registers `18..23` are caller-preserved. -/
namespace Reg

/-- Constant `0`. -/
abbrev rZero : Fin 24 := 0
/-- Constant `1`. -/
abbrev rOne : Fin 24 := 1
/-- Vertex count `n`. -/
abbrev rN : Fin 24 := 2
/-- Augmentation budget `k`. -/
abbrev rK : Fin 24 := 3
/-- Base address of `inS[0..n-1]`. -/
abbrev rInS : Fin 24 := 4
/-- Base address of `score[0..n-1]`. -/
abbrev rScore : Fin 24 := 5
/-- Base address of `out[0..n-1]`. -/
abbrev rOut : Fin 24 := 6
/-- Base address of zeroed scratch memory (`4 * n + 4` words). -/
abbrev rWork : Fin 24 := 7
/-- Base address of bucket counts `cnt[0..n+1] = rWork + n`. -/
abbrev rCntB : Fin 24 := 8
/-- Base address of bucket offsets `pos[0..n+1] = rWork + 2 * n + 2`. -/
abbrev rPosB : Fin 24 := 9
/-- Base address of sorted permutation `sorted[0..n-1] = rWork + 3 * n + 4`. -/
abbrev rSortB : Fin 24 := 10
/-- Loop bound `n + 2`. -/
abbrev rLim : Fin 24 := 11
/-- Loop index. -/
abbrev rIdx : Fin 24 := 12
/-- Address scratch register. -/
abbrev rAddr : Fin 24 := 13
/-- Value scratch register. -/
abbrev rVal : Fin 24 := 14
/-- Bucket key register. -/
abbrev rKey : Fin 24 := 15
/-- Prefix-sum accumulator / remaining-node register. -/
abbrev rAcc : Fin 24 := 16
/-- General temporary register. -/
abbrev rTmp : Fin 24 := 17
/-- Caller register: edge/arc count `m`. -/
abbrev rM : Fin 24 := 18
/-- Caller register: base address of edge/arc list. -/
abbrev rEdges : Fin 24 := 19
/-- Caller register: address of length-prefixed output list header. -/
abbrev rOutHdr : Fin 24 := 20
/-- Caller register: base address of second predicted set `inS₂`. -/
abbrev rInS2 : Fin 24 := 21
/-- Caller register: base address of second score array `w₂`. -/
abbrev rScore2 : Fin 24 := 22
/-- Caller register: second augmentation budget `k₂`. -/
abbrev rK2 : Fin 24 := 23

end Reg

open Reg

private def topKSetup : Code .standard 24 := ram[
  rCntB ← rWork + rN;
  rLim ← rN + rOne;
  rLim ← rLim + rOne;
  rPosB ← rCntB + rLim;
  rSortB ← rPosB + rLim ]

private def topKCountBody : Code .standard 24 := ram[
  rAddr ← rInS + rIdx; rVal ← *rAddr;
  rAddr ← rOut + rIdx; *rAddr ← rVal;
  if rVal = rOne then [ rKey ← #0 ]
  else [ rAddr ← rScore + rIdx; rKey ← *rAddr; rKey ← rKey + rOne ];
  rAddr ← rWork + rIdx; *rAddr ← rKey;
  rAddr ← rCntB + rKey; rTmp ← *rAddr; rTmp ← rTmp + rOne; *rAddr ← rTmp;
  rIdx ← rIdx + rOne ]

private def topKCountLoop : Code .standard 24 := ram[
  rIdx ← #0; while rIdx < rN do [ ⟪topKCountBody⟫ ] ]

private def topKPrefixBody : Code .standard 24 := ram[
  rAddr ← rPosB + rIdx; *rAddr ← rAcc;
  rAddr ← rCntB + rIdx; rTmp ← *rAddr;
  rAcc ← rAcc + rTmp;
  rIdx ← rIdx + rOne ]

private def topKPrefixLoop : Code .standard 24 :=
  .seq (ram[ rIdx ← #0; rAcc ← #0 ]) (.loop (.lt rIdx rLim) topKPrefixBody)

private def topKScatterBody : Code .standard 24 := ram[
  rAddr ← rWork + rIdx; rKey ← *rAddr;
  rAddr ← rPosB + rKey; rVal ← *rAddr;
  rTmp ← rVal + rOne; *rAddr ← rTmp;
  rAddr ← rSortB + rVal; *rAddr ← rIdx;
  rIdx ← rIdx + rOne ]

private def topKScatterLoop : Code .standard 24 :=
  .seq (ram[ rIdx ← #0 ]) (.loop (.lt rIdx rN) topKScatterBody)

private def topKMarkBody : Code .standard 24 := ram[
  rAddr ← rSortB + rIdx; rVal ← *rAddr;
  rAddr ← rOut + rVal; *rAddr ← rOne;
  rIdx ← rIdx + rOne ]

private def topKMarkInit : Code .standard 24 := ram[
  rVal ← *rCntB;
  rAcc ← rN - rVal;
  if rK < rAcc then [ rIdx ← rN - rK ] else [ rIdx ← rVal ] ]

private def topKMarkLoop : Code .standard 24 :=
  .seq topKMarkInit (.loop (.lt rIdx rN) topKMarkBody)

/-- Complete deterministic `O(n)` Word-RAM subroutine computing `S ∪ countingTopK` into
`out[0..n-1]`. -/
def topKAugmentCode : Code .standard 24 :=
  topKSetup.seq <| topKCountLoop.seq <| topKPrefixLoop.seq <| topKScatterLoop.seq topKMarkLoop

/-- `topKAugmentCode` does not read the machine word width. -/
theorem not_readsWidth_topKAugmentCode : ¬topKAugmentCode.ReadsWidth := by decide +kernel

/-- `topKAugmentCode` is deterministic (`rand`-free). -/
theorem isRandFree_topKAugmentCode : topKAugmentCode.IsRandFree := by decide +kernel

private theorem topKCountBody_mem {w n inSB outB workB i : ℕ}
    (inS : Fin n → Bool) (score : Fin n → ℕ)
    (hi : i < n) (hmemS : inS ⟨i, hi⟩ = true)
    (hdisj_out_work : outB + n ≤ workB ∨ workB + 4 * n + 4 ≤ outB)
    (hfitInS : Fits w (inSB + n)) (hfitOut : Fits w (outB + n))
    (hfitWork : Fits w (workB + 4 * n + 4))
    {x y : Data 24}
    (hidx : y.regs rIdx = i) (hr1 : y.regs rOne = 1)
    (hrInS : y.regs rInS = inSB) (hrOut : y.regs rOut = outB)
    (hrWork : y.regs rWork = workB) (hrCntB : y.regs rCntB = workB + n)
    (hreg : ∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r)
    (hout : ∀ j (_hj : j < i) (hjn : j < n), y.mem (outB + j) = if inS ⟨j, hjn⟩ then 1 else 0)
    (hkeym : ∀ j < i, y.mem (workB + j) = countingKey n inS score j)
    (hcnt : ∀ b < n + 2, y.mem (workB + n + b) =
      Nat.count (fun j ↦ countingKey n inS score j = b) i)
    (hfr : ∀ a, ¬(outB ≤ a ∧ a < outB + n) → ¬(workB ≤ a ∧ a < workB + 4 * n + 4) →
      y.mem a = x.mem a)
    (hreadInS : y.mem (inSB + i) = 1) :
    ∃ z, ExecWithin w topKCountBody y z 18 ∧
      (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → z.regs r = x.regs r) ∧
      (∀ j (_hj : j < i + 1) (hjn : j < n), z.mem (outB + j) = if inS ⟨j, hjn⟩ then 1 else 0) ∧
      (∀ j < i + 1, z.mem (workB + j) = countingKey n inS score j) ∧
      (∀ b < n + 2, z.mem (workB + n + b) =
        Nat.count (fun j ↦ countingKey n inS score j = b) (i + 1)) ∧
      (∀ a, ¬(outB ≤ a ∧ a < outB + n) → ¬(workB ≤ a ∧ a < workB + 4 * n + 4) →
        z.mem a = x.mem a) ∧
      z.regs rIdx = i + 1 := by
  have hkey0 : countingKey n inS score i = 0 := by simp [countingKey, hi, hmemS]
  have hcnt0 : y.mem (workB + n) = Nat.count (fun j ↦ countingKey n inS score j = 0) i := by
    simpa only [Nat.add_zero] using hcnt 0 (by omega)
  have hcnt0_le : Nat.count (fun j ↦ countingKey n inS score j = 0) i ≤ i := Nat.count_le _
  apply WP.exists_execWithin
  unfold topKCountBody
  wram_exec [hidx, hr1, hrInS, hrOut, hrWork, hrCntB, hreadInS, hcnt0]
  refine ⟨fun r hr ↦ ?_, ?_, ?_, ?_, ?_, by wram_simp [hidx, hr1]⟩
  · have hne : r ≠ rIdx ∧ r ≠ rAddr ∧ r ≠ rVal ∧ r ≠ rKey ∧ r ≠ rTmp := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hr (by decide)
    wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
    exact hreg r hr
  · intro j hj hjn
    wram_simp [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hji : j = i
    · subst hji; simp [hmemS]
    · rw [Function.update_of_ne (by omega)]
      exact hout j (by omega) hjn
  · intro j hj
    wram_simp [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    by_cases hji : j = i
    · subst hji; simp [hkey0]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hkeym j (by omega)
  · intro b hb
    wram_simp [Data.set_mem, Data.write_mem]
    rw [Nat.count_succ]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [Nat.add_zero, Function.update_self, hkey0, ↓reduceIte]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hcnt b hb]
      have hne : countingKey n inS score i ≠ b := by omega
      simp [hne]
  · intro a ha1 ha2
    wram_simp [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hfr a ha1 ha2

private theorem topKCountBody_not_mem {w n inSB scoreB outB workB i : ℕ}
    (inS : Fin n → Bool) (score : Fin n → ℕ)
    (hscore : ∀ v : Fin n, score v ≤ n)
    (hi : i < n) (hfalse : inS ⟨i, hi⟩ = false)
    (hdisj_sc_out : scoreB + n ≤ outB ∨ outB + n ≤ scoreB)
    (hdisj_sc_work : scoreB + n ≤ workB ∨ workB + 4 * n + 4 ≤ scoreB)
    (hdisj_out_work : outB + n ≤ workB ∨ workB + 4 * n + 4 ≤ outB)
    (hfitInS : Fits w (inSB + n)) (hfitSc : Fits w (scoreB + n))
    (hfitOut : Fits w (outB + n)) (hfitWork : Fits w (workB + 4 * n + 4))
    {x y : Data 24}
    (hidx : y.regs rIdx = i) (hr1 : y.regs rOne = 1)
    (hrInS : y.regs rInS = inSB) (hrSc : y.regs rScore = scoreB)
    (hrOut : y.regs rOut = outB) (hrWork : y.regs rWork = workB)
    (hrCntB : y.regs rCntB = workB + n)
    (hreg : ∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r)
    (hout : ∀ j (_hj : j < i) (hjn : j < n), y.mem (outB + j) = if inS ⟨j, hjn⟩ then 1 else 0)
    (hkeym : ∀ j < i, y.mem (workB + j) = countingKey n inS score j)
    (hcnt : ∀ b < n + 2, y.mem (workB + n + b) =
      Nat.count (fun j ↦ countingKey n inS score j = b) i)
    (hfr : ∀ a, ¬(outB ≤ a ∧ a < outB + n) → ¬(workB ≤ a ∧ a < workB + 4 * n + 4) →
      y.mem a = x.mem a)
    (hreadInS : y.mem (inSB + i) = 0) (hreadSc : y.mem (scoreB + i) = score ⟨i, hi⟩) :
    ∃ z, ExecWithin w topKCountBody y z 18 ∧
      (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → z.regs r = x.regs r) ∧
      (∀ j (_hj : j < i + 1) (hjn : j < n), z.mem (outB + j) = if inS ⟨j, hjn⟩ then 1 else 0) ∧
      (∀ j < i + 1, z.mem (workB + j) = countingKey n inS score j) ∧
      (∀ b < n + 2, z.mem (workB + n + b) =
        Nat.count (fun j ↦ countingKey n inS score j = b) (i + 1)) ∧
      (∀ a, ¬(outB ≤ a ∧ a < outB + n) → ¬(workB ≤ a ∧ a < workB + 4 * n + 4) →
        z.mem a = x.mem a) ∧
      z.regs rIdx = i + 1 := by
  have hkeyS : countingKey n inS score i = score ⟨i, hi⟩ + 1 := by simp [countingKey, hi, hfalse]
  have hsc_le : score ⟨i, hi⟩ ≤ n := hscore ⟨i, hi⟩
  have hcntS : y.mem (workB + n + (score ⟨i, hi⟩ + 1)) =
      Nat.count (fun j ↦ countingKey n inS score j = score ⟨i, hi⟩ + 1) i :=
    hcnt (score ⟨i, hi⟩ + 1) (by omega)
  have hcntS_le : Nat.count (fun j ↦ countingKey n inS score j = score ⟨i, hi⟩ + 1) i ≤ i :=
    Nat.count_le _
  apply WP.exists_execWithin
  unfold topKCountBody
  wram_exec [hidx, hr1, hrInS, hrSc, hrOut, hrWork, hrCntB, hreadInS, hreadSc, hcntS]
  refine ⟨fun r hr ↦ ?_, ?_, ?_, ?_, ?_, by wram_simp [hidx, hr1]⟩
  · have hne : r ≠ rIdx ∧ r ≠ rAddr ∧ r ≠ rVal ∧ r ≠ rKey ∧ r ≠ rTmp := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hr (by decide)
    wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
    exact hreg r hr
  · intro j hj hjn
    wram_simp [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hji : j = i
    · subst hji; simp [hfalse]
    · rw [Function.update_of_ne (by omega)]
      exact hout j (by omega) hjn
  · intro j hj
    wram_simp [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    by_cases hji : j = i
    · subst hji; simp [hkeyS]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hkeym j (by omega)
  · intro b hb
    wram_simp [Data.set_mem, Data.write_mem]
    rw [Nat.count_succ]
    by_cases hbk : score ⟨i, hi⟩ + 1 = b
    · subst hbk
      simp only [Function.update_self, hkeyS, ↓reduceIte]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hcnt b hb]
      have hne : countingKey n inS score i ≠ b := by omega
      simp [hne]
  · intro a ha1 ha2
    wram_simp [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hfr a ha1 ha2

private theorem topKCountLoop_spec {w n inSB scoreB outB workB : ℕ}
    (inS : Fin n → Bool) (score : Fin n → ℕ)
    (hscore : ∀ v : Fin n, score v ≤ n)
    (hdisj_in_out : inSB + n ≤ outB ∨ outB + n ≤ inSB)
    (hdisj_in_work : inSB + n ≤ workB ∨ workB + 4 * n + 4 ≤ inSB)
    (hdisj_sc_out : scoreB + n ≤ outB ∨ outB + n ≤ scoreB)
    (hdisj_sc_work : scoreB + n ≤ workB ∨ workB + 4 * n + 4 ≤ scoreB)
    (hdisj_out_work : outB + n ≤ workB ∨ workB + 4 * n + 4 ≤ outB)
    (hfitInS : Fits w (inSB + n)) (hfitSc : Fits w (scoreB + n))
    (hfitOut : Fits w (outB + n)) (hfitWork : Fits w (workB + 4 * n + 4))
    {x : Data 24}
    (h1 : x.regs rOne = 1) (hn : x.regs rN = n)
    (hInS : x.regs rInS = inSB) (hSc : x.regs rScore = scoreB)
    (hOut : x.regs rOut = outB) (hWork : x.regs rWork = workB)
    (hCntB : x.regs rCntB = workB + n)
    (hmemInS : ∀ v : Fin n, x.mem (inSB + v.val) = if inS v then 1 else 0)
    (hmemSc : ∀ v : Fin n, x.mem (scoreB + v.val) = score v)
    (hmemCnt0 : ∀ b < n + 2, x.mem (workB + n + b) = 0) :
    ∃ y, ExecWithin w topKCountLoop x y (n * 20 + 3) ∧
      (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
      (∀ v : Fin n, y.mem (outB + v.val) = if inS v then 1 else 0) ∧
      (∀ v : Fin n, y.mem (workB + v.val) = countingKey n inS score v.val) ∧
      (∀ b < n + 2, y.mem (workB + n + b) =
        Nat.count (fun j ↦ countingKey n inS score j = b) n) ∧
      (∀ a, ¬(outB ≤ a ∧ a < outB + n) → ¬(workB ≤ a ∧ a < workB + 4 * n + 4) →
        y.mem a = x.mem a) := by
  let key := countingKey n inS score
  let P (i : ℕ) (y : Data 24) : Prop :=
    (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
    (∀ j (_hj : j < i) (hjn : j < n), y.mem (outB + j) = if inS ⟨j, hjn⟩ then 1 else 0) ∧
    (∀ j < i, y.mem (workB + j) = key j) ∧
    (∀ b < n + 2, y.mem (workB + n + b) = Nat.count (fun j ↦ key j = b) i) ∧
    (∀ a, ¬(outB ≤ a ∧ a < outB + n) → ¬(workB ≤ a ∧ a < workB + 4 * n + 4) →
      y.mem a = x.mem a)
  have hbody (y : Data 24) (hy : P (y.regs rIdx) y) (hi : y.regs rIdx < n) :
      ∃ z, ExecWithin w topKCountBody y z 18 ∧ P (y.regs rIdx + 1) z ∧
        z.regs rIdx = y.regs rIdx + 1 := by
    obtain ⟨hreg, hout, hkeym, hcnt, hfr⟩ := hy
    generalize hidx : y.regs rIdx = i at hi hout hkeym hcnt ⊢
    have hr1 : y.regs rOne = 1 := (hreg rOne (by decide)).trans h1
    have hrInS : y.regs rInS = inSB := (hreg rInS (by decide)).trans hInS
    have hrSc : y.regs rScore = scoreB := (hreg rScore (by decide)).trans hSc
    have hrOut : y.regs rOut = outB := (hreg rOut (by decide)).trans hOut
    have hrWork : y.regs rWork = workB := (hreg rWork (by decide)).trans hWork
    have hrCntB : y.regs rCntB = workB + n := (hreg rCntB (by decide)).trans hCntB
    have hreadInS : y.mem (inSB + i) = if inS ⟨i, hi⟩ then 1 else 0 := by
      rw [hfr _ (by omega) (by omega)]
      exact hmemInS ⟨i, hi⟩
    have hreadSc : y.mem (scoreB + i) = score ⟨i, hi⟩ := by
      rw [hfr _ (by omega) (by omega)]
      exact hmemSc ⟨i, hi⟩
    by_cases hmemS : inS ⟨i, hi⟩ = true
    · obtain ⟨z, hz, hr, ho, hk', hc, hf, hzi⟩ := topKCountBody_mem inS score hi hmemS
        hdisj_out_work hfitInS hfitOut hfitWork hidx hr1 hrInS hrOut
        hrWork hrCntB hreg hout hkeym hcnt hfr (by simp [hreadInS, hmemS])
      exact ⟨z, hz, ⟨hr, ho, hk', hc, hf⟩, hzi⟩
    · have hfalse : inS ⟨i, hi⟩ = false := Bool.eq_false_iff.mpr hmemS
      obtain ⟨z, hz, hr, ho, hk', hc, hf, hzi⟩ := topKCountBody_not_mem inS score hscore hi hfalse
        hdisj_sc_out hdisj_sc_work hdisj_out_work hfitInS hfitSc
        hfitOut hfitWork hidx hr1 hrInS hrSc hrOut hrWork hrCntB hreg hout hkeym hcnt hfr
        (by simp [hreadInS, hfalse]) hreadSc
      exact ⟨z, hz, ⟨hr, ho, hk', hc, hf⟩, hzi⟩
  let x₀ := x.set rIdx 0
  have hx₀ : P (x₀.regs rIdx) x₀ := by
    refine ⟨fun r hr ↦ ?_, fun _ hj _ ↦ by simp [x₀] at hj, fun _ hj ↦ by simp [x₀] at hj,
      fun b hb ↦ by simpa [x₀] using hmemCnt0 b hb, fun _ _ _ ↦ rfl⟩
    have hne : r ≠ rIdx := by rintro rfl; exact absurd hr (by decide)
    simp [x₀, hne]
  have hinit : ExecWithin (B := .standard) w (ram[ rIdx ← #0 ]) x x₀ 1 := by wram_exec
  obtain ⟨y, hy, ⟨hreg, hout, hkeym, hcnt, hfr⟩, _⟩ := ExecWithin.loop_count P
    (fun y hy ↦ (hy.1 rN (by decide)).trans hn) hbody (by simp [x₀]) hx₀
  refine ⟨y, (hinit.seq hy).mono (by simp [x₀]; omega), hreg,
    fun v ↦ hout v.val v.isLt v.isLt, fun v ↦ hkeym v.val v.isLt, hcnt, hfr⟩

private theorem topKPrefixLoop_spec {w n workB : ℕ} (key : ℕ → ℕ)
    (hfitWork : Fits w (workB + 4 * n + 4))
    {x : Data 24}
    (h1 : x.regs rOne = 1) (hCntB : x.regs rCntB = workB + n)
    (hPosB : x.regs rPosB = workB + 2 * n + 2) (hLim : x.regs rLim = n + 2)
    (hmemCnt : ∀ b < n + 2, x.mem (workB + n + b) = Nat.count (fun j ↦ key j = b) n) :
    ∃ y, ExecWithin w topKPrefixLoop x y (n * 8 + 20) ∧
      (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
      (∀ b < n + 2, y.mem (workB + 2 * n + 2 + b) = Nat.count (fun j ↦ key j < b) n) ∧
      (∀ a, ¬(workB + 2 * n + 2 ≤ a ∧ a < workB + 3 * n + 4) → y.mem a = x.mem a) := by
  let P (b : ℕ) (y : Data 24) : Prop :=
    (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
    y.regs rAcc = Nat.count (fun j ↦ key j < b) n ∧
    (∀ c < b, y.mem (workB + 2 * n + 2 + c) = Nat.count (fun j ↦ key j < c) n) ∧
    (∀ a, ¬(workB + 2 * n + 2 ≤ a ∧ a < workB + 3 * n + 4) → y.mem a = x.mem a)
  have hbody (y : Data 24) (hy : P (y.regs rIdx) y) (hb : y.regs rIdx < n + 2) :
      ∃ z, ExecWithin w topKPrefixBody y z 6 ∧ P (y.regs rIdx + 1) z ∧
        z.regs rIdx = y.regs rIdx + 1 := by
    obtain ⟨hreg, hacc, hpos, hfr⟩ := hy
    generalize hidx : y.regs rIdx = b at hb hacc hpos ⊢
    have hr1 : y.regs rOne = 1 := (hreg rOne (by decide)).trans h1
    have hrCntB : y.regs rCntB = workB + n := (hreg rCntB (by decide)).trans hCntB
    have hrPosB : y.regs rPosB = workB + 2 * n + 2 := (hreg rPosB (by decide)).trans hPosB
    have hreadCnt : y.mem (workB + n + b) = Nat.count (fun j ↦ key j = b) n := by
      rw [hfr _ (by omega)]
      exact hmemCnt b hb
    have hsucc : Nat.count (fun j ↦ key j < b) n + Nat.count (fun j ↦ key j = b) n =
        Nat.count (fun j ↦ key j < b + 1) n := (count_lt_succ key n b).symm
    have hnext_le : Nat.count (fun j ↦ key j < b + 1) n ≤ n := Nat.count_le _
    apply WP.exists_execWithin
    unfold topKPrefixBody
    wram_exec [hidx, hr1, hrCntB, hrPosB, hacc, hreadCnt]
    refine ⟨⟨fun r hr ↦ ?_, ?_, ?_, ?_⟩, by wram_simp [hidx, hr1]⟩
    · have hne : r ≠ rIdx ∧ r ≠ rAddr ∧ r ≠ rAcc ∧ r ≠ rTmp := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hr (by decide)
      wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
      exact hreg r hr
    · wram_simp [hsucc]
    · intro c hc
      wram_simp [Data.set_mem, Data.write_mem]
      by_cases hcb : c = b
      · subst hcb; simp [Function.update_self]
      · rw [Function.update_of_ne (by omega)]
        exact hpos c (by omega)
    · intro a ha
      wram_simp
      exact hfr a ha
  let x₀ := (x.set rIdx 0).set rAcc 0
  have hx₀_idx : x₀.regs rIdx = 0 := by simp +decide [x₀]
  have hx₀ : P (x₀.regs rIdx) x₀ := by
    rw [hx₀_idx]
    refine ⟨fun r hr ↦ ?_, by simp +decide [x₀], fun _ hc ↦ by omega, fun _ _ ↦ rfl⟩
    have hne : r ≠ rIdx ∧ r ≠ rAcc := ⟨by rintro rfl; exact absurd hr (by decide),
      by rintro rfl; exact absurd hr (by decide)⟩
    simp [x₀, hne.1, hne.2]
  have hinit : ExecWithin (B := .standard) w (ram[ rIdx ← #0; rAcc ← #0 ]) x x₀ 2 := by wram_exec
  obtain ⟨y, hy, ⟨hreg, _, hpos, hfr⟩, _⟩ := ExecWithin.loop_count P
    (fun y hy ↦ (hy.1 rLim (by decide)).trans hLim) hbody (by omega) hx₀
  rw [hx₀_idx] at hy
  refine ⟨y, ?_, hreg, hpos, hfr⟩
  unfold topKPrefixLoop
  exact (hinit.seq hy).mono (by omega)

private theorem topKScatterLoop_spec {w n workB : ℕ} (key : ℕ → ℕ)
    (hkey_lt : ∀ i < n, key i < n + 2)
    (hfitWork : Fits w (workB + 4 * n + 4))
    {x : Data 24}
    (h1 : x.regs rOne = 1) (hn : x.regs rN = n)
    (hWork : x.regs rWork = workB) (hPosB : x.regs rPosB = workB + 2 * n + 2)
    (hSortB : x.regs rSortB = workB + 3 * n + 4)
    (hmemKey : ∀ i < n, x.mem (workB + i) = key i)
    (hmemPos : ∀ b < n + 2, x.mem (workB + 2 * n + 2 + b) = Nat.count (fun j ↦ key j < b) n) :
    ∃ y, ExecWithin w topKScatterLoop x y (n * 11 + 3) ∧
      (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
      (∀ i < n, y.mem (workB + 3 * n + 4 + position key n i) = i) ∧
      (∀ a, ¬(workB + 2 * n + 2 ≤ a ∧ a < workB + 4 * n + 4) → y.mem a = x.mem a) := by
  let P (i : ℕ) (y : Data 24) : Prop :=
    (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
    (∀ b < n + 2, y.mem (workB + 2 * n + 2 + b) =
      Nat.count (fun j ↦ key j < b) n + Nat.count (fun j ↦ key j = b) i) ∧
    (∀ j < i, y.mem (workB + 3 * n + 4 + position key n j) = j) ∧
    (∀ a, ¬(workB + 2 * n + 2 ≤ a ∧ a < workB + 4 * n + 4) → y.mem a = x.mem a)
  have hbody (y : Data 24) (hy : P (y.regs rIdx) y) (hi : y.regs rIdx < n) :
      ∃ z, ExecWithin w topKScatterBody y z 9 ∧ P (y.regs rIdx + 1) z ∧
        z.regs rIdx = y.regs rIdx + 1 := by
    obtain ⟨hreg, hpos, hsort, hfr⟩ := hy
    generalize hidx : y.regs rIdx = i at hi hpos hsort ⊢
    have hr1 : y.regs rOne = 1 := (hreg rOne (by decide)).trans h1
    have hrWork : y.regs rWork = workB := (hreg rWork (by decide)).trans hWork
    have hrPosB : y.regs rPosB = workB + 2 * n + 2 := (hreg rPosB (by decide)).trans hPosB
    have hrSortB : y.regs rSortB = workB + 3 * n + 4 := (hreg rSortB (by decide)).trans hSortB
    have hki : key i < n + 2 := hkey_lt i hi
    have hreadKey : y.mem (workB + i) = key i := by
      rw [hfr _ (by omega)]
      exact hmemKey i hi
    have hreadPos : y.mem (workB + 2 * n + 2 + key i) = position key n i := hpos (key i) hki
    have hpos_lt_n : position key n i < n := position_lt key hi
    apply WP.exists_execWithin
    unfold topKScatterBody
    wram_exec [hidx, hr1, hrWork, hrPosB, hrSortB, hreadKey, hreadPos]
    refine ⟨⟨fun r hr ↦ ?_, ?_, ?_, ?_⟩, by wram_simp [hidx, hr1]⟩
    · have hne : r ≠ rIdx ∧ r ≠ rAddr ∧ r ≠ rVal ∧ r ≠ rKey ∧ r ≠ rTmp := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hr (by decide)
      wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
      exact hreg r hr
    · intro b hb
      wram_simp [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega), Nat.count_succ]
      by_cases hbk : key i = b
      · subst hbk
        simp only [Function.update_self, ↓reduceIte]
        unfold position
        omega
      · rw [Function.update_of_ne (by omega), hpos b hb]
        simp [hbk]
    · intro j hj
      wram_simp [Data.set_mem, Data.write_mem]
      by_cases hji : j = i
      · subst hji; exact Function.update_self _ _ _
      · have hne_pos : position key n j ≠ position key n i := by
          intro heq
          have hinj := position_injective key n (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i, hi⟩) heq
          exact hji (congrArg Fin.val hinj)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hsort j (by omega)
    · intro a ha
      wram_simp
      exact hfr a ha
  let x₀ := x.set rIdx 0
  have hx₀ : P (x₀.regs rIdx) x₀ := by
    refine ⟨fun r hr ↦ ?_, fun b hb ↦ by simpa [x₀] using hmemPos b hb,
      fun _ hj ↦ by simp [x₀] at hj, fun _ _ ↦ rfl⟩
    have hne : r ≠ rIdx := by rintro rfl; exact absurd hr (by decide)
    simp [x₀, hne]
  have hinit : ExecWithin (B := .standard) w (ram[ rIdx ← #0 ]) x x₀ 1 := by wram_exec
  obtain ⟨y, hy, ⟨hreg, _, hsort, hfr⟩, _⟩ := ExecWithin.loop_count P
    (fun y hy ↦ (hy.1 rN (by decide)).trans hn) hbody (by simp [x₀]) hx₀
  refine ⟨y, (hinit.seq hy).mono (by simp [x₀]; omega), hreg, hsort, hfr⟩

private theorem topKMarkLoop_spec {w n k outB workB : ℕ}
    (inS : Fin n → Bool) (score : Fin n → ℕ)
    (hdisj_out_work : outB + n ≤ workB ∨ workB + 4 * n + 4 ≤ outB)
    (hfitOut : Fits w (outB + n)) (hfitWork : Fits w (workB + 4 * n + 4))
    {x : Data 24}
    (h1 : x.regs rOne = 1) (hn : x.regs rN = n) (hk : x.regs rK = k)
    (hOut : x.regs rOut = outB) (hCntB : x.regs rCntB = workB + n)
    (hSortB : x.regs rSortB = workB + 3 * n + 4)
    (hmemOut : ∀ v : Fin n, x.mem (outB + v.val) = if inS v then 1 else 0)
    (hmemCnt0 : x.mem (workB + n) = #(Finset.univ.filter (fun v : Fin n ↦ inS v = true)))
    (hmemSort : ∀ i < n,
      x.mem (workB + 3 * n + 4 + position (countingKey n inS score) n i) = i) :
    ∃ y, ExecWithin w topKMarkLoop x y (n * 7 + 8) ∧
      (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
      (∀ v : Fin n, y.mem (outB + v.val) =
        if v ∈ Finset.univ.filter (fun u : Fin n ↦ inS u = true) ∪ countingTopK n inS score k
        then 1 else 0) ∧
      (∀ a, ¬(outB ≤ a ∧ a < outB + n) → y.mem a = x.mem a) := by
  let key := countingKey n inS score
  set S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ inS v = true)
  set start : ℕ := n - min k (n - #S)
  have hScard : #S ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin n)
  have hstart_le : start ≤ n := by omega
  have hbij := position_bijective key n
  have hsort_inv : ∀ j < n, ∃ v : Fin n,
      position key n v.val = j ∧ x.mem (workB + 3 * n + 4 + j) = v.val := by
    intro j hj
    obtain ⟨v, hv⟩ := hbij.2 ⟨j, hj⟩
    have hpos : position key n v.val = j := congrArg Fin.val hv
    exact ⟨v, hpos, hpos ▸ hmemSort v.val v.isLt⟩
  let P' (idx : ℕ) (y : Data 24) : Prop :=
    start ≤ idx ∧
    (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
    (∀ v : Fin n, y.mem (outB + v.val) =
      if inS v = true ∨ (start ≤ position key n v.val ∧ position key n v.val < idx)
      then 1 else 0) ∧
    (∀ a, ¬(outB ≤ a ∧ a < outB + n) → y.mem a = x.mem a)
  have hbody' (y : Data 24) (hy : P' (y.regs rIdx) y) (hj : y.regs rIdx < n) :
      ∃ z, ExecWithin w topKMarkBody y z 5 ∧ P' (y.regs rIdx + 1) z ∧
        z.regs rIdx = y.regs rIdx + 1 := by
    obtain ⟨hst, hreg, hout, hfr⟩ := hy
    generalize hidx : y.regs rIdx = j at hj hst hout ⊢
    have hr1 : y.regs rOne = 1 := (hreg rOne (by decide)).trans h1
    have hrOut : y.regs rOut = outB := (hreg rOut (by decide)).trans hOut
    have hrSortB : y.regs rSortB = workB + 3 * n + 4 := (hreg rSortB (by decide)).trans hSortB
    obtain ⟨v₀, hv₀_pos, hv₀_mem⟩ := hsort_inv j hj
    have hreadSort : y.mem (workB + 3 * n + 4 + j) = v₀.val := by
      rw [hfr _ (by omega)]
      exact hv₀_mem
    apply WP.exists_execWithin
    unfold topKMarkBody
    wram_exec [hidx, hr1, hrOut, hrSortB, hreadSort]
    refine ⟨⟨by omega, fun r hr ↦ ?_, ?_, ?_⟩, by wram_simp [hidx, hr1]⟩
    · have hne : r ≠ rIdx ∧ r ≠ rAddr ∧ r ≠ rVal := by
        refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hr (by decide)
      wram_simp [hne.1, hne.2.1, hne.2.2]
      exact hreg r hr
    · intro v
      wram_simp [Data.set_mem, Data.write_mem]
      by_cases hvv₀ : v = v₀
      · subst hvv₀
        rw [Function.update_self, hv₀_pos]
        simp [hst]
      · rw [Function.update_of_ne (fun h ↦ hvv₀ (Fin.ext (by omega))), hout v]
        have hne_pos : position key n v.val ≠ j := by
          intro heq
          have hinj := hbij.1 (Fin.ext (heq.trans hv₀_pos.symm) :
            (⟨position key n v.val, position_lt _ v.isLt⟩ : Fin n) =
              ⟨position key n v₀.val, position_lt _ v₀.isLt⟩)
          exact hvv₀ hinj
        have hiff : (inS v = true ∨ (start ≤ position key n v.val ∧ position key n v.val < j + 1))
            ↔ (inS v = true ∨ (start ≤ position key n v.val ∧ position key n v.val < j)) := by
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨h1, by omega⟩
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨h1, by omega⟩
        exact if_congr hiff.symm rfl rfl
    · intro a ha
      wram_simp
      exact hfr a ha
  have hpre : ∃ x₀, ExecWithin w topKMarkInit x x₀ 5 ∧
      x₀.regs rIdx = start ∧ P' start x₀ := by
    apply WP.exists_execWithin
    unfold topKMarkInit
    wram_exec [hn, hk, hCntB, hmemCnt0]
    · refine ⟨by wram_simp [start]; omega, by omega, fun r hr ↦ ?_, fun v ↦ ?_,
        fun _ _ ↦ rfl⟩
      · have hne : r ≠ rVal ∧ r ≠ rAcc ∧ r ≠ rIdx := by
          refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hr (by decide)
        wram_simp [hne.1, hne.2.1, hne.2.2]
      · wram_simp [hmemOut v]
        have hfalse : ¬(start ≤ position key n v.val ∧ position key n v.val < start) := by omega
        simp [hfalse]
    · refine ⟨by wram_simp [start]; omega, by omega, fun r hr ↦ ?_, fun v ↦ ?_,
        fun _ _ ↦ rfl⟩
      · have hne : r ≠ rVal ∧ r ≠ rAcc ∧ r ≠ rIdx := by
          refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hr (by decide)
        wram_simp [hne.1, hne.2.1, hne.2.2]
      · wram_simp [hmemOut v]
        have hfalse : ¬(start ≤ position key n v.val ∧ position key n v.val < start) := by omega
        simp [hfalse]
  obtain ⟨x₀, hx₀_ex, hx₀_idx, hx₀_P⟩ := hpre
  obtain ⟨y, hy_ex, ⟨_, hreg, hout, hfr⟩, _⟩ := ExecWithin.loop_count P'
    (fun y hy ↦ (hy.2.1 rN (by decide)).trans hn) hbody' (hx₀_idx ▸ hstart_le) (hx₀_idx ▸ hx₀_P)
  have hseq : ExecWithin w topKMarkLoop x y (n * 7 + 8) := by
    unfold topKMarkLoop
    rw [hx₀_idx] at hy_ex
    have hmul : (n - start) * 7 ≤ n * 7 := Nat.mul_le_mul_right 7 (Nat.sub_le _ _)
    exact (hx₀_ex.seq hy_ex).mono (by omega)
  refine ⟨y, hseq, hreg, fun v ↦ ?_, hfr⟩
  rw [hout v]
  have hlt_n : position key n v.val < n := position_lt key v.isLt
  have hiff : (inS v = true ∨ (start ≤ position key n v.val ∧ position key n v.val < n)) ↔
      v ∈ S ∪ countingTopK n inS score k := by
    simp [S, countingTopK, key, start, hlt_n]
  simp [hiff]

/-- **Correctness and `O(n)` step bound of `topKAugmentCode`**: computes the exact indicator array
of `S ∪ countingTopK n inS score k` into `outB[0..n-1]` in at most `46 * n + 45` Word-RAM
instructions, preserving registers `rZero, rOne, rN` and caller registers `18..23`, and modifying
only `[outB, outB + n)` and `[workB, workB + 4 * n + 4)`. -/
theorem topKAugmentCode_spec {w n k inSB scoreB outB workB : ℕ}
    (inS : Fin n → Bool) (score : Fin n → ℕ)
    (hscore : ∀ v : Fin n, score v ≤ n)
    (hdisj_in_out : inSB + n ≤ outB ∨ outB + n ≤ inSB)
    (hdisj_in_work : inSB + n ≤ workB ∨ workB + 4 * n + 4 ≤ inSB)
    (hdisj_sc_out : scoreB + n ≤ outB ∨ outB + n ≤ scoreB)
    (hdisj_sc_work : scoreB + n ≤ workB ∨ workB + 4 * n + 4 ≤ scoreB)
    (hdisj_out_work : outB + n ≤ workB ∨ workB + 4 * n + 4 ≤ outB)
    (hfitInS : Fits w (inSB + n)) (hfitSc : Fits w (scoreB + n))
    (hfitOut : Fits w (outB + n)) (hfitWork : Fits w (workB + 4 * n + 4))
    {x : Data 24}
    (h1 : x.regs rOne = 1) (hn : x.regs rN = n) (hk : x.regs rK = k)
    (hInS : x.regs rInS = inSB) (hSc : x.regs rScore = scoreB)
    (hOut : x.regs rOut = outB) (hWork : x.regs rWork = workB)
    (hmemInS : ∀ v : Fin n, x.mem (inSB + v.val) = if inS v then 1 else 0)
    (hmemSc : ∀ v : Fin n, x.mem (scoreB + v.val) = score v)
    (hmemCnt0 : ∀ b < n + 2, x.mem (workB + n + b) = 0) :
    ∃ y, ExecWithin w topKAugmentCode x y (46 * n + 45) ∧
      (∀ r : Fin 24, r.val ≤ 7 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
      (∀ v : Fin n, y.mem (outB + v.val) =
        if v ∈ Finset.univ.filter (fun u : Fin n ↦ inS u = true) ∪ countingTopK n inS score k
        then 1 else 0) ∧
      (∀ a, ¬(outB ≤ a ∧ a < outB + n) → ¬(workB ≤ a ∧ a < workB + 4 * n + 4) →
        y.mem a = x.mem a) := by
  -- Step 0: Setup pointers.
  have hsetup : ∃ s₀, ExecWithin w topKSetup x s₀ 5 ∧
      (∀ r : Fin 24, r.val ≤ 7 ∨ 18 ≤ r.val → s₀.regs r = x.regs r) ∧
      s₀.regs rCntB = workB + n ∧ s₀.regs rPosB = workB + 2 * n + 2 ∧
      s₀.regs rSortB = workB + 3 * n + 4 ∧ s₀.regs rLim = n + 2 ∧ s₀.mem = x.mem := by
    apply WP.exists_execWithin
    unfold topKSetup
    wram_exec [h1, hn, hWork]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp; omega,
      by wram_simp; omega, by wram_simp, rfl⟩
    have hne : r ≠ rCntB ∧ r ≠ rLim ∧ r ≠ rPosB ∧ r ≠ rSortB := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hr (by decide)
    wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
  obtain ⟨s₀, hs₀_ex, hs₀_reg, hs₀_cnt, hs₀_pos, hs₀_sort, hs₀_lim, hs₀_mem⟩ := hsetup
  -- Step 1: Count loop.
  obtain ⟨s₁, hs₁_ex, hs₁_reg, hs₁_out, hs₁_key, hs₁_cnt, hs₁_fr⟩ :=
    topKCountLoop_spec inS score hscore hdisj_in_out hdisj_in_work hdisj_sc_out hdisj_sc_work
      hdisj_out_work hfitInS hfitSc hfitOut hfitWork
      ((hs₀_reg rOne (by decide)).trans h1)
      ((hs₀_reg rN (by decide)).trans hn)
      ((hs₀_reg rInS (by decide)).trans hInS)
      ((hs₀_reg rScore (by decide)).trans hSc)
      ((hs₀_reg rOut (by decide)).trans hOut)
      ((hs₀_reg rWork (by decide)).trans hWork)
      hs₀_cnt
      (fun v ↦ hs₀_mem ▸ hmemInS v) (fun v ↦ hs₀_mem ▸ hmemSc v)
      (fun b hb ↦ hs₀_mem ▸ hmemCnt0 b hb)
  -- Step 2: Prefix-sum loop.
  obtain ⟨s₂, hs₂_ex, hs₂_reg, hs₂_pos, hs₂_fr⟩ :=
    topKPrefixLoop_spec (countingKey n inS score) hfitWork
      ((hs₁_reg rOne (by decide)).trans ((hs₀_reg rOne (by decide)).trans h1))
      ((hs₁_reg rCntB (by decide)).trans hs₀_cnt)
      ((hs₁_reg rPosB (by decide)).trans hs₀_pos)
      ((hs₁_reg rLim (by decide)).trans hs₀_lim)
      hs₁_cnt
  -- Step 3: Scatter loop.
  obtain ⟨s₃, hs₃_ex, hs₃_reg, hs₃_sort, hs₃_fr⟩ :=
    topKScatterLoop_spec (countingKey n inS score) (fun i hi ↦ countingKey_lt_add_two hscore hi)
      hfitWork
      ((hs₂_reg rOne (by decide)).trans ((hs₁_reg rOne (by decide)).trans
        ((hs₀_reg rOne (by decide)).trans h1)))
      ((hs₂_reg rN (by decide)).trans ((hs₁_reg rN (by decide)).trans
        ((hs₀_reg rN (by decide)).trans hn)))
      ((hs₂_reg rWork (by decide)).trans ((hs₁_reg rWork (by decide)).trans
        ((hs₀_reg rWork (by decide)).trans hWork)))
      ((hs₂_reg rPosB (by decide)).trans ((hs₁_reg rPosB (by decide)).trans hs₀_pos))
      ((hs₂_reg rSortB (by decide)).trans ((hs₁_reg rSortB (by decide)).trans hs₀_sort))
      (fun i hi ↦ (hs₂_fr _ (by omega)).trans (hs₁_key ⟨i, hi⟩))
      hs₂_pos
  -- Step 4: Mark top-k loop.
  have hs₃_out : ∀ v : Fin n, s₃.mem (outB + v.val) = if inS v then 1 else 0 := fun v ↦
    (hs₃_fr _ (by omega)).trans ((hs₂_fr _ (by omega)).trans (hs₁_out v))
  have hs₃_cnt0 : s₃.mem (workB + n) = #(Finset.univ.filter (fun v : Fin n ↦ inS v = true)) := by
    have h1' : s₃.mem (workB + n) = s₁.mem (workB + n) :=
      (hs₃_fr _ (by omega)).trans (hs₂_fr _ (by omega))
    rw [h1', show workB + n = workB + n + 0 by omega, hs₁_cnt 0 (by omega)]
    exact count_countingKey_zero n inS score
  obtain ⟨s₄, hs₄_ex, hs₄_reg, hs₄_out, hs₄_fr⟩ :=
    topKMarkLoop_spec inS score hdisj_out_work hfitOut hfitWork
      ((hs₃_reg rOne (by decide)).trans ((hs₂_reg rOne (by decide)).trans
        ((hs₁_reg rOne (by decide)).trans ((hs₀_reg rOne (by decide)).trans h1))))
      ((hs₃_reg rN (by decide)).trans ((hs₂_reg rN (by decide)).trans
        ((hs₁_reg rN (by decide)).trans ((hs₀_reg rN (by decide)).trans hn))))
      ((hs₃_reg rK (by decide)).trans ((hs₂_reg rK (by decide)).trans
        ((hs₁_reg rK (by decide)).trans ((hs₀_reg rK (by decide)).trans hk))))
      ((hs₃_reg rOut (by decide)).trans ((hs₂_reg rOut (by decide)).trans
        ((hs₁_reg rOut (by decide)).trans ((hs₀_reg rOut (by decide)).trans hOut))))
      ((hs₃_reg rCntB (by decide)).trans ((hs₂_reg rCntB (by decide)).trans
        ((hs₁_reg rCntB (by decide)).trans hs₀_cnt)))
      ((hs₃_reg rSortB (by decide)).trans ((hs₂_reg rSortB (by decide)).trans
        ((hs₁_reg rSortB (by decide)).trans hs₀_sort)))
      hs₃_out hs₃_cnt0 hs₃_sort
  refine ⟨s₄, ?_, fun r hr ↦ ?_, hs₄_out, fun a ha1 ha2 ↦ ?_⟩
  · unfold topKAugmentCode
    exact (hs₀_ex.seq (hs₁_ex.seq (hs₂_ex.seq (hs₃_ex.seq hs₄_ex)))).mono (by omega)
  · have hr11 : r.val ≤ 11 ∨ 18 ≤ r.val := by omega
    exact (hs₄_reg r hr11).trans ((hs₃_reg r hr11).trans ((hs₂_reg r hr11).trans
      ((hs₁_reg r hr11).trans (hs₀_reg r hr))))
  · exact (hs₄_fr a ha1).trans ((hs₃_fr a (by omega)).trans
      ((hs₂_fr a (by omega)).trans ((hs₁_fr a ha1 ha2).trans (by rw [hs₀_mem]))))

end WordRAMCode

end Papers.arxiv_2505_12600
