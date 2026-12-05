module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18584.Paths
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith

/-!
# `O(|P|^3)` WordRAM Algorithm for Weighted Treedepth on Paths (`thm:td-path`)

This module implements the `O(|P|^3)` dynamic programming algorithm of Theorem 2 (`thm:td-path`,
`main.tex:382-399`) on the standard Word RAM model (`Cslib.WordRAM`), computing both the optimal
weighted treedepth value and the parent-pointer array of an optimal treedepth decomposition.

## Main definitions

* `Papers.arxiv_2510_18584.pathOptCode`, `Papers.arxiv_2510_18584.pathOptProgram`,
  `Papers.arxiv_2510_18584.pathValueProgram`: structured and compiled WordRAM programs.

## Main results

* `Papers.arxiv_2510_18584.theorem_td_path_wordram`: `pathOptProgram` outputs the parent array
  of `pathOptDecomp` in at most `36 * (n + 1) ^ 3 + 40` instructions, and `pathValueProgram`
  returns `weightedTreedepth (pathGraph n) w` in at most `36 * (n + 1) ^ 3 + 43` instructions.
* `Papers.arxiv_2510_18584.theorem_td_path`: combined statement of Theorem 2 (`thm:td-path`).

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open Cslib.WordRAM

/-! ### `O(|P|^3)` WordRAM algorithm (`thm:td-path`, `main.tex:382-399`) -/

section WordRAMPathDP

/-- WordRAM register holding the path length `n`. -/
abbrev rN : Fin 16 := 0
/-- WordRAM register holding the DP table row stride `n + 1`. -/
abbrev rStride : Fin 16 := 1
/-- WordRAM register holding `pathDpBase n`. -/
abbrev rDpBase : Fin 16 := 2
/-- WordRAM register holding `pathRootBase n`. -/
abbrev rRootBase : Fin 16 := 3
/-- WordRAM register holding `pathOutBase n`. -/
abbrev rOutBase : Fin 16 := 4
/-- WordRAM register holding the constant `1`. -/
abbrev rOne : Fin 16 := 5
/-- WordRAM register holding the outer DP interval length `len`. -/
abbrev rLen : Fin 16 := 6
/-- WordRAM register holding the interval start index `i`. -/
abbrev rI : Fin 16 := 7
/-- WordRAM register holding the split offset `d`. -/
abbrev rD : Fin 16 := 8
/-- WordRAM register holding the current best DP value. -/
abbrev rBestVal : Fin 16 := 9
/-- WordRAM register holding the current best split root. -/
abbrev rBestRoot : Fin 16 := 10
/-- WordRAM register holding the loop upper bound `n + 1 - len`. -/
abbrev rLim : Fin 16 := 11
/-- WordRAM scratch register 1. -/
abbrev rTmp1 : Fin 16 := 12
/-- WordRAM scratch register 2. -/
abbrev rTmp2 : Fin 16 := 13
/-- WordRAM scratch register 3. -/
abbrev rTmp3 : Fin 16 := 14
/-- WordRAM scratch register 4. -/
abbrev rTmp4 : Fin 16 := 15

/-- Base address of the DP value table `dp[len, i]` in memory. -/
def pathDpBase (n : ℕ) : ℕ := n + 2

/-- Base address of the split-root table `root[len, i]` in memory. -/
def pathRootBase (n : ℕ) : ℕ := n + 2 + (n + 1) * (n + 1)

/-- Base address of the length-prefixed parent output array in memory. -/
def pathOutBase (n : ℕ) : ℕ := n + 2 + (n + 1) * (n + 1) + (n + 1) * (n + 1)

/-- Total word-size ceiling sufficient for all addresses, weights, and DP entries on `weights`. -/
def pathWordCeiling (weights : List ℕ) : ℕ :=
  weights.sum + pathOutBase weights.length + weights.length + 4

/-- Setup phase: load `n = mem 0`, compute table bases, and store output list header `n`. -/
def pathDPSetupCode : Code .standard 16 :=
  ram[
    rTmp1 ← #0;
    rN ← *rTmp1;
    rOne ← #1;
    rStride ← rN + rOne;
    rDpBase ← rStride + rOne;
    rTmp1 ← rStride * rStride;
    rRootBase ← rDpBase + rTmp1;
    rOutBase ← rRootBase + rTmp1;
    *rOutBase ← rN
  ]

/-- Evaluate `w(i + d) + max(dp[d, i], dp[len - 1 - d, i + d + 1])` into `rTmp1`. -/
def pathDPCandCode : Code .standard 16 :=
  ram[
    rTmp2 ← rD * rStride;
    rTmp2 ← rDpBase + rTmp2;
    rTmp2 ← rTmp2 + rI;
    rTmp1 ← *rTmp2;
    rTmp3 ← rLen - rOne;
    rTmp3 ← rTmp3 - rD;
    rTmp4 ← rI + rD;
    rTmp4 ← rTmp4 + rOne;
    rTmp2 ← rTmp3 * rStride;
    rTmp2 ← rDpBase + rTmp2;
    rTmp2 ← rTmp2 + rTmp4;
    rTmp2 ← *rTmp2;
    if rTmp1 < rTmp2 then [ rTmp1 ← rTmp2 ] else [ rTmp1 ← rTmp1 ];
    rTmp2 ← *rTmp4;
    rTmp1 ← rTmp2 + rTmp1
  ]

/-- One iteration of the inner `d` loop over split points `1 ≤ d < len`. -/
def pathDPInnerStepCode : Code .standard 16 :=
  ram[
    ⟪pathDPCandCode⟫;
    if rTmp1 < rBestVal then [
      rBestVal ← rTmp1;
      rBestRoot ← rD
    ] else [
      rBestVal ← rBestVal
    ];
    rD ← rD + rOne
  ]

/-- One iteration of the middle `i` loop for subpath `P_{[i, i + len - 1]}`. -/
def pathDPMidStepCode : Code .standard 16 :=
  ram[
    rD ← #0;
    ⟪pathDPCandCode⟫;
    rBestVal ← rTmp1;
    rBestRoot ← #0;
    rD ← #1;
    while rD < rLen do [ ⟪pathDPInnerStepCode⟫ ];
    rTmp2 ← rLen * rStride;
    rTmp3 ← rDpBase + rTmp2;
    rTmp3 ← rTmp3 + rI;
    *rTmp3 ← rBestVal;
    rTmp3 ← rRootBase + rTmp2;
    rTmp3 ← rTmp3 + rI;
    *rTmp3 ← rBestRoot;
    rI ← rI + rOne
  ]

/-- One iteration of the outer `len` loop (`1 ≤ len ≤ n`). -/
def pathDPOuterStepCode : Code .standard 16 :=
  ram[
    rI ← #0;
    rLim ← rStride - rLen;
    while rI < rLim do [ ⟪pathDPMidStepCode⟫ ];
    rLen ← rLen + rOne
  ]

/-- Inner step of parent reconstruction for vertex `rLen = v`. -/
def pathReconInnerCode : Code .standard 16 :=
  ram[
    rTmp1 ← rD * rStride;
    rTmp1 ← rRootBase + rTmp1;
    rTmp1 ← rTmp1 + rI;
    rTmp1 ← *rTmp1;
    rTmp2 ← rI + rTmp1;
    if rLen = rTmp2 then [
      rTmp3 ← rOutBase + rOne;
      rTmp3 ← rTmp3 + rLen;
      *rTmp3 ← rBestVal;
      rBestRoot ← #1
    ] else [
      rBestVal ← rTmp2;
      if rLen < rTmp2 then [
        rD ← rTmp1
      ] else [
        rD ← rD - rTmp1;
        rD ← rD - rOne;
        rI ← rTmp2 + rOne
      ]
    ]
  ]

/-- Reconstruct parent pointers `mem (outBase + 1 + v) = pathOptParent w n v` for all `v < n`. -/
def pathReconCode : Code .standard 16 :=
  ram[
    rLen ← #0;
    while rLen < rN do [
      rI ← #0;
      rD ← rN;
      rBestVal ← rN;
      rBestRoot ← #0;
      while rBestRoot < rOne do [ ⟪pathReconInnerCode⟫ ];
      rLen ← rLen + rOne
    ]
  ]

/-- Complete structured WordRAM program computing both the DP/split tables and the parent-pointer
array of the optimal treedepth decomposition. -/
def pathOptCode : Code .standard 16 :=
  ram[
    ⟪pathDPSetupCode⟫;
    rLen ← #1;
    while rLen < rStride do [ ⟪pathDPOuterStepCode⟫ ];
    ⟪pathReconCode⟫
  ]

/-- Compiled flat WordRAM program outputting the length-prefixed parent array of the optimal
treedepth decomposition of the input weighted path (`thm:td-path`, `main.tex:382-399`). -/
def pathOptProgram : Program .standard 16 :=
  pathOptCode.program rOutBase

/-- Compiled flat WordRAM program halting with the exact optimal weighted treedepth value
`weightedTreedepth (pathGraph n) w` in `rBestVal`. -/
def pathValueProgram : Program .standard 16 :=
  (ram[
    ⟪pathOptCode⟫;
    rTmp1 ← rN * rStride;
    rTmp1 ← rDpBase + rTmp1;
    rBestVal ← *rTmp1
  ]).program rBestVal

private def BaseRegs (n : ℕ) (x : Data 16) : Prop :=
  x.regs rN = n ∧ x.regs rOne = 1 ∧ x.regs rStride = n + 1 ∧
  x.regs rDpBase = pathDpBase n ∧ x.regs rRootBase = pathRootBase n ∧
  x.regs rOutBase = pathOutBase n

private def InputWeightsMem (weights : List ℕ) (mem : ℕ → ℕ) : Prop :=
  mem 0 = weights.length ∧
  (∀ j < weights.length, mem (1 + j) = weights.getD j 0) ∧
  mem (pathOutBase weights.length) = weights.length

private def DPTableInv (weights : List ℕ) (curLen curI : ℕ) (mem : ℕ → ℕ) : Prop :=
  let n := weights.length
  let w := fun j => weights.getD j 0
  InputWeightsMem weights mem ∧
  (∀ len i, (len < curLen ∨ (len = curLen ∧ i < curI)) → i + len ≤ n →
    mem (pathDpBase n + len * (n + 1) + i) = pathDP w i len) ∧
  (∀ len i, 1 ≤ len → (len < curLen ∨ (len = curLen ∧ i < curI)) → i + len ≤ n →
    mem (pathRootBase n + len * (n + 1) + i) = pathOptRoot w i len)

private theorem pathDPSetup_exec {w : ℕ} (weights : List ℕ)
    (hfit : Fits w (pathWordCeiling weights)) :
    ∃ y, ExecWithin w pathDPSetupCode (.init weights) y 9 ∧
      BaseRegs weights.length y ∧ DPTableInv weights 1 0 y.mem := by
  set n := weights.length
  have hceil : pathWordCeiling weights =
      weights.sum + (n + 2 + (n + 1) * (n + 1) + (n + 1) * (n + 1)) + n + 4 := rfl
  have hfit_le : ∀ v, v ≤ pathWordCeiling weights → Fits w v := fun _ hv => hfit.of_le hv
  have hmem0 : (Data.init (r := 16) weights).mem 0 = n := Data.init_mem_zero weights
  unfold pathDPSetupCode
  wram_exec [hfit_le, hceil, hmem0, pathDpBase, pathRootBase, pathOutBase]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [pathDpBase, pathRootBase, pathOutBase]
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · wram_simp [Data.init_mem_zero, pathOutBase]
    · intro j hj
      wram_simp [pathOutBase]
      simp [Nat.add_comm]
    · wram_simp [pathOutBase]; rfl
    · intro len i hlt hi
      have hlen0 : len = 0 := by omega
      subst hlen0
      rw [pathDP_zero]
      dsimp only [pathDpBase, pathOutBase, n]
      rw [Nat.zero_mul, Nat.add_zero]
      have hne : weights.length + 2 + i ≠
          weights.length + 1 + 1 + (weights.length + 1) * (weights.length + 1) +
            (weights.length + 1) * (weights.length + 1) := by
        have hsq : 1 ≤ (weights.length + 1) * (weights.length + 1) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hle : weights.length + 1 ≤ (weights.length + 1) * (weights.length + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
      rw [Data.write_mem_of_ne hne]
      wram_simp
      have hgt : weights.length + 2 + i = (weights.length + 1 + i) + 1 := by omega
      rw [hgt, Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : weights.length ≤ weights.length + 1 + i)]
      rfl
    · intro len i h1 hlt; omega

private theorem pathDPCand_exec {w : ℕ} (weights : List ℕ) {curLen curI : ℕ} {x : Data 16}
    (hfit : Fits w (pathWordCeiling weights))
    (hbase : BaseRegs weights.length x)
    (hinv : DPTableInv weights curLen curI x.mem)
    (hlen_eq : x.regs rLen = curLen) (hlen_pos : 1 ≤ curLen) (hlen_le : curLen ≤ weights.length)
    (hi_le : x.regs rI + curLen ≤ weights.length) (hd_lt : x.regs rD < curLen) :
    let ww := fun j => weights.getD j 0
    ∃ y, ExecWithin w pathDPCandCode x y 18 ∧
      y.mem = x.mem ∧
      (∀ r : Fin 16, r.1 < 12 → y.regs r = x.regs r) ∧
      y.regs rTmp1 = ww (x.regs rI + x.regs rD) +
        max (pathDP ww (x.regs rI) (x.regs rD))
            (pathDP ww (x.regs rI + x.regs rD + 1) (curLen - 1 - x.regs rD)) := by
  set n := weights.length
  set i := x.regs rI
  set d := x.regs rD
  obtain ⟨hN, hOne, hStride, hDp, hRoot, hOut⟩ := hbase
  have hceil : pathWordCeiling weights =
      weights.sum + (n + 2 + (n + 1) * (n + 1) + (n + 1) * (n + 1)) + n + 4 := rfl
  have hfit_le : ∀ v, v ≤ pathWordCeiling weights → Fits w v := fun _ hv => hfit.of_le hv
  have hmul1 : d * (n + 1) ≤ (n + 1) * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) (by omega)
  have hmul2 : (curLen - 1 - d) * (n + 1) ≤ (n + 1) * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) (by omega)
  have hleft : x.mem (pathDpBase n + d * (n + 1) + i) = pathDP (fun j => weights.getD j 0) i d :=
    hinv.2.1 d i (Or.inl hd_lt) (by omega)
  have hright : x.mem (pathDpBase n + (curLen - 1 - d) * (n + 1) + (i + d + 1)) =
      pathDP (fun j => weights.getD j 0) (i + d + 1) (curLen - 1 - d) :=
    hinv.2.1 (curLen - 1 - d) (i + d + 1) (Or.inl (by omega)) (by omega)
  have hwt : x.mem (i + d + 1) = weights.getD (i + d) 0 := by
    have := hinv.1.2.1 (i + d) (by omega)
    rwa [Nat.add_comm 1 (i + d)] at this
  have hcand_le : weights.getD (i + d) 0 +
      max (pathDP (fun j => weights.getD j 0) i d)
          (pathDP (fun j => weights.getD j 0) (i + d + 1) (curLen - 1 - d)) ≤ weights.sum :=
    pathDP_cand_le_sum weights hi_le hd_lt
  have hsum_l : weights.getD (i + d) 0 + pathDP (fun j => weights.getD j 0) i d ≤ weights.sum :=
    le_trans (Nat.add_le_add_left (le_max_left _ _) _) hcand_le
  have hsum_r : weights.getD (i + d) 0 +
      pathDP (fun j => weights.getD j 0) (i + d + 1) (curLen - 1 - d) ≤ weights.sum :=
    le_trans (Nat.add_le_add_left (le_max_right _ _) _) hcand_le
  dsimp only [pathDpBase, i, d] at hleft hright hwt hsum_l hsum_r
  unfold pathDPCandCode
  wram_exec [hfit_le, hceil, hN, hOne, hStride, hDp, hRoot, hOut, hlen_eq, hleft, hright, hwt,
    pathDpBase, pathRootBase, pathOutBase]
  · refine ⟨rfl, ?_, ?_⟩
    · intro r hr; fin_cases r <;> first | (simp only at hr; omega) | wram_simp
    · dsimp only [i, d]; wram_simp [max_eq_right (Nat.le_of_lt ‹_›)]
  · refine ⟨rfl, ?_, ?_⟩
    · intro r hr; fin_cases r <;> first | (simp only at hr; omega) | wram_simp
    · dsimp only [i, d]; wram_simp [max_eq_left (Nat.le_of_not_lt ‹_›)]

private theorem pathDPMidStep_exec {w : ℕ} (weights : List ℕ) {curLen curI : ℕ} {x : Data 16}
    (hfit : Fits w (pathWordCeiling weights))
    (hbase : BaseRegs weights.length x)
    (hinv : DPTableInv weights curLen curI x.mem)
    (hlen_eq : x.regs rLen = curLen) (hlen_pos : 1 ≤ curLen) (hlen_le : curLen ≤ weights.length)
    (hi_eq : x.regs rI = curI) (hlim_eq : x.regs rLim = weights.length + 1 - curLen)
    (hi_lt : curI < weights.length + 1 - curLen) :
    ∃ y, ExecWithin w pathDPMidStepCode x y (30 * (weights.length + 1)) ∧
      BaseRegs weights.length y ∧ DPTableInv weights curLen (curI + 1) y.mem ∧
      y.regs rLen = curLen ∧ y.regs rLim = weights.length + 1 - curLen ∧
      y.regs rI = curI + 1 := by
  set n := weights.length
  set ww : ℕ → ℕ := fun j => weights.getD j 0
  set f : ℕ → ℕ := fun d =>
    if d < curLen then
      ww (curI + d) + max (pathDP ww curI d) (pathDP ww (curI + d + 1) (curLen - 1 - d))
    else 0
  have hceil : pathWordCeiling weights =
      weights.sum + (n + 2 + (n + 1) * (n + 1) + (n + 1) * (n + 1)) + n + 4 := rfl
  have hfit_le : ∀ v, v ≤ pathWordCeiling weights → Fits w v := fun _ hv => hfit.of_le hv
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : curLen ≠ 0)
  let prefixBest : ℕ → ℕ × ℕ := fun k =>
    (List.range k).foldl
      (fun acc j => if f (j + 1) < acc.1 then (f (j + 1), j + 1) else acc)
      (f 0, 0)
  have hprefix_eq : prefixBest m = pathDPRec ww curLen curI := by
    rw [hm, pathDP_succ_eq_bestSplit, bestSplit_succ]
    dsimp only [prefixBest, f]
    simp only [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  let LoopInv (d : ℕ) (y : Data 16) : Prop :=
    1 ≤ d ∧ d ≤ curLen ∧ BaseRegs n y ∧ y.mem = x.mem ∧
    y.regs rLen = curLen ∧ y.regs rI = curI ∧ y.regs rLim = n + 1 - curLen ∧
    y.regs rBestVal = (prefixBest (d - 1)).1 ∧ y.regs rBestRoot = (prefixBest (d - 1)).2
  unfold pathDPMidStepCode
  refine WP.exists_execWithin ?_
  wram_exec [hfit_le, hceil]
  refine WP.name fun s hs => ?_
  have hsBase : BaseRegs n s := by
    subst hs; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hbase.1, hbase.2.1,
      hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2]
  have hsMem : s.mem = x.mem := by subst hs; rfl
  obtain ⟨s1, hs1, hs1m, hs1r, hs1t⟩ := pathDPCand_exec weights hfit hsBase (hsMem ▸ hinv)
    (by subst hs; wram_simp [hlen_eq]) hlen_pos hlen_le
    (by subst hs; wram_simp [hi_eq]; omega) (by subst hs; wram_simp; omega)
  refine WP.of_execWithin hs1 ?_
  wram_exec [hfit_le, hceil]
  refine WP.name fun x₁ hx₁ => ?_
  have h0r : s.regs rI = curI := by subst hs; wram_simp [hi_eq]
  have h0d : s.regs rD = 0 := by subst hs; wram_simp
  have hx₁Base : BaseRegs n x₁ := by
    subst hx₁
    exact ⟨by wram_simp [hs1r]; exact hsBase.1, by wram_simp [hs1r]; exact hsBase.2.1,
      by wram_simp [hs1r]; exact hsBase.2.2.1, by wram_simp [hs1r]; exact hsBase.2.2.2.1,
      by wram_simp [hs1r]; exact hsBase.2.2.2.2.1, by wram_simp [hs1r]; exact hsBase.2.2.2.2.2⟩
  have hx₁Mem : x₁.mem = x.mem := by subst hx₁; wram_simp [hs1m, hsMem]
  have hx₁Len : x₁.regs rLen = curLen := by
    subst hx₁; wram_simp [hs1r]; subst hs; wram_simp [hlen_eq]
  have hx₁I : x₁.regs rI = curI := by subst hx₁; wram_simp [hs1r, h0r]
  have hx₁Lim : x₁.regs rLim = n + 1 - curLen := by
    subst hx₁; wram_simp [hs1r]; subst hs; wram_simp [hlim_eq]
  have hx₁D : x₁.regs rD = 1 := by subst hx₁; wram_simp
  have hx₁BV : x₁.regs rBestVal = (prefixBest 0).1 := by
    subst hx₁; wram_simp; rw [hs1t, h0r, h0d]
    dsimp only [prefixBest, f, List.range_zero, List.foldl_nil]
    split_ifs <;> first | rfl | omega
  have hx₁BR : x₁.regs rBestRoot = (prefixBest 0).2 := by subst hx₁; wram_simp; rfl
  obtain ⟨x₂, hx₂, hx₂Inv, _⟩ := ExecWithin.loop_count (w := w) (index := rD) (limit := rLen)
    (body := pathDPInnerStepCode) (N := curLen) (T := 25) LoopInv
    (fun y hy => hy.2.2.2.2.1)
    (fun y hy hlt => by
      obtain ⟨hd1, hdle, hyBase, hyMem, hyLen, hyI, hyLim, hyBV, hyBR⟩ := hy
      obtain ⟨t1, ht1, ht1m, ht1r, ht1t⟩ := pathDPCand_exec weights hfit hyBase (hyMem ▸ hinv)
        hyLen hlen_pos hlen_le (by rw [hyI]; omega) hlt
      have ht1One : t1.regs rOne = 1 := by rw [ht1r rOne (by decide)]; exact hyBase.2.1
      have ht1D : t1.regs rD = y.regs rD := ht1r rD (by decide)
      have ht1BV : t1.regs rBestVal = y.regs rBestVal := ht1r rBestVal (by decide)
      have ht1BR : t1.regs rBestRoot = y.regs rBestRoot := ht1r rBestRoot (by decide)
      have hstep : prefixBest (y.regs rD) =
          (if f (y.regs rD) < (prefixBest (y.regs rD - 1)).1 then
            (f (y.regs rD), y.regs rD) else prefixBest (y.regs rD - 1)) := by
        have heq : y.regs rD = (y.regs rD - 1) + 1 := by omega
        conv_lhs => rw [heq]
        simp only [prefixBest, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [← heq]
      have hfval : t1.regs rTmp1 = f (y.regs rD) := by
        rw [ht1t, hyI]; dsimp only [f]; split_ifs; rfl
      unfold pathDPInnerStepCode
      refine WP.exists_execWithin ?_
      refine WP.seq (WP.of_execWithin ht1 ?_)
      wram_exec [hfit_le, hceil, ht1One, ht1D, ht1BV, ht1BR]
      · refine ⟨⟨by omega, by omega, ?_, by wram_simp [ht1m, hyMem], ?_, ?_, ?_, ?_, ?_⟩,
          by wram_simp [ht1D, ht1One]⟩
        · exact ⟨by wram_simp [ht1r]; exact hyBase.1, by wram_simp [ht1r]; exact hyBase.2.1,
            by wram_simp [ht1r]; exact hyBase.2.2.1, by wram_simp [ht1r]; exact hyBase.2.2.2.1,
            by wram_simp [ht1r]; exact hyBase.2.2.2.2.1,
            by wram_simp [ht1r]; exact hyBase.2.2.2.2.2⟩
        · wram_simp [ht1r, hyLen]
        · wram_simp [ht1r, hyI]
        · wram_simp [ht1r, hyLim]
        · wram_simp; rw [hstep]; split_ifs
          · exact hfval
          · rw [← hfval, ← hyBV] at *; omega
        · wram_simp [ht1D]; rw [hstep]; split_ifs
          · rfl
          · rw [← hfval, ← hyBV] at *; omega
      · refine ⟨⟨by omega, by omega, ?_, by wram_simp [ht1m, hyMem], ?_, ?_, ?_, ?_, ?_⟩,
          by wram_simp [ht1D, ht1One]⟩
        · exact ⟨by wram_simp [ht1r]; exact hyBase.1, by wram_simp [ht1r]; exact hyBase.2.1,
            by wram_simp [ht1r]; exact hyBase.2.2.1, by wram_simp [ht1r]; exact hyBase.2.2.2.1,
            by wram_simp [ht1r]; exact hyBase.2.2.2.2.1,
            by wram_simp [ht1r]; exact hyBase.2.2.2.2.2⟩
        · wram_simp [ht1r, hyLen]
        · wram_simp [ht1r, hyI]
        · wram_simp [ht1r, hyLim]
        · wram_simp [ht1BV, hyBV]; rw [hstep]; split_ifs
          · rw [← hfval, ← hyBV] at *; omega
          · rfl
        · wram_simp [ht1BR, hyBR]; rw [hstep]; split_ifs
          · rw [← hfval, ← hyBV] at *; omega
          · rfl)
    (by rw [hx₁D]; exact hlen_pos)
    (by rw [hx₁D]; exact ⟨le_rfl, hlen_pos, hx₁Base, hx₁Mem, hx₁Len, hx₁I, hx₁Lim, hx₁BV, hx₁BR⟩)
  obtain ⟨_, _, hx₂Base, hx₂Mem, hx₂Len, hx₂I, hx₂Lim, hx₂BV, hx₂BR⟩ := hx₂Inv
  have hbv_eq : x₂.regs rBestVal = pathDP ww curI curLen := by
    rw [hx₂BV, show curLen - 1 = m by omega, hprefix_eq, pathDP_eq_fst]
  have hbr_eq : x₂.regs rBestRoot = pathOptRoot ww curI curLen := by
    rw [hx₂BR, show curLen - 1 = m by omega, hprefix_eq, pathOptRoot_eq_snd]
  have hmul_cur : curLen * (n + 1) ≤ (n + 1) * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) (by omega)
  obtain ⟨hN, hOne, hStride, hDp, hRoot, hOut⟩ := hx₂Base
  refine WP.of_execWithin hx₂ ?_
  wram_exec [hfit_le, hceil, hN, hOne, hStride, hDp, hRoot, hOut, hx₂Len, hx₂I, hx₂Lim,
    hbv_eq, hbr_eq, pathDpBase, pathRootBase, pathOutBase]
  refine ⟨?_, ?_, by wram_simp [hx₂Len], by wram_simp [hx₂Lim], by wram_simp [hx₂I, hOne]⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hN, hOne, hStride, hDp, hRoot, hOut]
  · set aDp := pathDpBase n + curLen * (n + 1) + curI
    set aRt := pathRootBase n + curLen * (n + 1) + curI
    have hsq_split : (n + 1) * (n + 1) = n * (n + 1) + (n + 1) := Nat.succ_mul n (n + 1)
    have hcur_lt : curLen * (n + 1) + curI < (n + 1) * (n + 1) := by
      have h1 : curLen * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hlen_le
      omega
    have hlt_dp_rt : aDp < pathRootBase n := by
      dsimp only [aDp, pathDpBase, pathRootBase]; omega
    have hlt_rt_out : aRt < pathOutBase n := by
      dsimp only [aRt, pathRootBase, pathOutBase]; omega
    have hne_dp_rt : aDp ≠ aRt := by
      have : pathRootBase n ≤ aRt := by dsimp only [aRt]; omega
      omega
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · wram_simp
      rw [hx₂Mem]
      exact hinv.1.1
    · intro j hj
      wram_simp
      rw [hx₂Mem]
      exact hinv.1.2.1 j hj
    · wram_simp
      dsimp only [pathOutBase, n]
      rw [Data.write_mem_of_ne (by
        dsimp only [aRt, pathRootBase, pathOutBase, n] at hlt_rt_out ⊢; omega)]
      wram_simp
      rw [hx₂Mem]
      exact hinv.1.2.2
    · intro len i hlt hi
      wram_simp
      dsimp only [pathDpBase, n]
      have hnot_rt : weights.length + 2 + len * (weights.length + 1) + i ≠
          weights.length + 2 + (weights.length + 1) * (weights.length + 1) +
            curLen * (weights.length + 1) + curI := by
        have hmul_l : len * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
        dsimp only [n] at hmul_l hsq_split ⊢; omega
      rw [Data.write_mem_of_ne hnot_rt]
      wram_simp
      by_cases hcur : len = curLen ∧ i = curI
      · rcases hcur with ⟨rfl, rfl⟩
        exact Data.write_mem_self _ _ _
      · have hne : weights.length + 2 + len * (weights.length + 1) + i ≠
            weights.length + 2 + curLen * (weights.length + 1) + curI := by
          intro heq
          have hdiv : (n + 1) * len + i = (n + 1) * curLen + curI := by
            dsimp only [n]
            rw [Nat.mul_comm (weights.length + 1) len, Nat.mul_comm (weights.length + 1) curLen]
            omega
          have hi1 : i < n + 1 := by omega
          have hi2 : curI < n + 1 := by omega
          have hq : len = curLen := by
            have := congrArg (· / (n + 1)) hdiv
            simp only [Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hi1,
              Nat.div_eq_of_lt hi2, Nat.add_zero] at this
            exact this
          exact hcur ⟨hq, by rw [hq] at hdiv; omega⟩
        rw [Data.write_mem_of_ne hne]
        wram_simp
        rw [hx₂Mem]
        exact hinv.2.1 len i (by
          rcases hlt with h | ⟨rfl, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨rfl, by have : i ≠ curI := fun he => hcur ⟨rfl, he⟩; omega⟩) hi
    · intro len i h1 hlt hi
      wram_simp
      dsimp only [pathRootBase, n]
      by_cases hcur : len = curLen ∧ i = curI
      · rcases hcur with ⟨rfl, rfl⟩
        exact Data.write_mem_self _ _ _
      · have hne_rt : weights.length + 2 + (weights.length + 1) * (weights.length + 1) +
            len * (weights.length + 1) + i ≠
            weights.length + 2 + (weights.length + 1) * (weights.length + 1) +
              curLen * (weights.length + 1) + curI := by
          intro heq
          have hdiv : (n + 1) * len + i = (n + 1) * curLen + curI := by
            dsimp only [n]
            rw [Nat.mul_comm (weights.length + 1) len, Nat.mul_comm (weights.length + 1) curLen]
            omega
          have hi1 : i < n + 1 := by omega
          have hi2 : curI < n + 1 := by omega
          have hq : len = curLen := by
            have := congrArg (· / (n + 1)) hdiv
            simp only [Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hi1,
              Nat.div_eq_of_lt hi2, Nat.add_zero] at this
            exact this
          exact hcur ⟨hq, by rw [hq] at hdiv; omega⟩
        rw [Data.write_mem_of_ne hne_rt]
        wram_simp
        rw [hx₂Mem]
        exact hinv.2.2 len i h1 (by
          rcases hlt with h | ⟨rfl, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨rfl, by have : i ≠ curI := fun he => hcur ⟨rfl, he⟩; omega⟩) hi

private theorem pathDPOuterStep_exec {w : ℕ} (weights : List ℕ) {curLen : ℕ} {x : Data 16}
    (hfit : Fits w (pathWordCeiling weights))
    (hbase : BaseRegs weights.length x)
    (hinv : DPTableInv weights curLen 0 x.mem)
    (hlen_eq : x.regs rLen = curLen) (hlen_pos : 1 ≤ curLen) (hlen_le : curLen ≤ weights.length) :
    ∃ y, ExecWithin w pathDPOuterStepCode x y (34 * (weights.length + 1) ^ 2) ∧
      BaseRegs weights.length y ∧ DPTableInv weights (curLen + 1) 0 y.mem ∧
      y.regs rLen = curLen + 1 := by
  set n := weights.length
  have hceil : pathWordCeiling weights =
      weights.sum + (n + 2 + (n + 1) * (n + 1) + (n + 1) * (n + 1)) + n + 4 := rfl
  have hfit_le : ∀ v, v ≤ pathWordCeiling weights → Fits w v := fun _ hv => hfit.of_le hv
  obtain ⟨hN, hOne, hStride, hDp, hRoot, hOut⟩ := hbase
  unfold pathDPOuterStepCode
  refine WP.exists_execWithin ?_
  wram_exec [hfit_le, hceil, hN, hOne, hStride, hDp, hRoot, hOut, hlen_eq]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁Base : BaseRegs n x₁ := by
    subst hx₁; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hN, hOne, hStride, hDp, hRoot, hOut]
  have hx₁Mem : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁Len : x₁.regs rLen = curLen := by subst hx₁; wram_simp [hlen_eq]
  have hx₁I : x₁.regs rI = 0 := by subst hx₁; wram_simp
  have hx₁Lim : x₁.regs rLim = n + 1 - curLen := by subst hx₁; wram_simp [hStride, hlen_eq]
  let MidInv (i : ℕ) (y : Data 16) : Prop :=
    BaseRegs n y ∧ DPTableInv weights curLen i y.mem ∧
    y.regs rLen = curLen ∧ y.regs rLim = n + 1 - curLen
  obtain ⟨x₂, hx₂, hx₂Inv, _⟩ := ExecWithin.loop_count (index := rI) (limit := rLim)
    (body := pathDPMidStepCode) (N := n + 1 - curLen) (T := 30 * (n + 1)) MidInv
    (fun y hy => hy.2.2.2)
    (fun y hy hlt => by
      obtain ⟨hyBase, hyInv, hyLen, hyLim⟩ := hy
      obtain ⟨z, hz, hzBase, hzInv, hzLen, hzLim, hzI⟩ :=
        pathDPMidStep_exec weights hfit hyBase hyInv hyLen hlen_pos hlen_le rfl hyLim hlt
      exact ⟨z, hz, ⟨hzBase, hzInv, hzLen, hzLim⟩, hzI⟩)
    (by rw [hx₁I]; exact Nat.zero_le _)
    (by rw [hx₁I]; exact ⟨hx₁Base, hx₁Mem ▸ hinv, hx₁Len, hx₁Lim⟩)
  obtain ⟨hx₂Base, hx₂Inv, hx₂Len, _⟩ := hx₂Inv
  obtain ⟨hN2, hOne2, hStride2, hDp2, hRoot2, hOut2⟩ := hx₂Base
  refine WP.of_execWithin hx₂ ?_
  wram_exec [hfit_le, hceil, hN2, hOne2, hStride2, hDp2, hRoot2, hOut2, hx₂Len]
  refine ⟨?_, ?_, ?_, by wram_simp [hx₂Len, hOne2]⟩
  · rw [hx₁I, Nat.sub_zero]
    have hsub : n + 1 - curLen ≤ n + 1 := Nat.sub_le _ _
    nlinarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hN2, hOne2, hStride2, hDp2, hRoot2, hOut2]
  · refine ⟨hx₂Inv.1, fun len i hlt hi => ?_, fun len i h1 hlt hi => ?_⟩
    · apply hx₂Inv.2.1 len i _ hi
      rcases hlt with h | ⟨_, h⟩
      · by_cases hcur : len = curLen
        · subst hcur; exact Or.inr ⟨rfl, by omega⟩
        · exact Or.inl (by omega)
      · omega
    · apply hx₂Inv.2.2 len i h1 _ hi
      rcases hlt with h | ⟨_, h⟩
      · by_cases hcur : len = curLen
        · subst hcur; exact Or.inr ⟨rfl, by omega⟩
        · exact Or.inl (by omega)
      · omega

private theorem pathRecon_exec {w : ℕ} (weights : List ℕ) {x : Data 16}
    (hfit : Fits w (pathWordCeiling weights))
    (hbase : BaseRegs weights.length x)
    (hinv : DPTableInv weights (weights.length + 1) 0 x.mem) :
    ∃ y, ExecWithin w pathReconCode x y (26 * (weights.length + 1) ^ 2 + 4) ∧
      BaseRegs weights.length y ∧
      y.mem (pathOutBase weights.length) = weights.length ∧
      y.mem (pathDpBase weights.length + weights.length * (weights.length + 1)) =
        pathDP (fun j => weights.getD j 0) 0 weights.length ∧
      ∀ v < weights.length,
        y.mem (pathOutBase weights.length + 1 + v) =
          pathOptParent (fun j => weights.getD j 0) weights.length v := by
  set n := weights.length
  set ww : ℕ → ℕ := fun j => weights.getD j 0
  have hceil : pathWordCeiling weights =
      weights.sum + (n + 2 + (n + 1) * (n + 1) + (n + 1) * (n + 1)) + n + 4 := rfl
  have hfit_le : ∀ v, v ≤ pathWordCeiling weights → Fits w v := fun _ hv => hfit.of_le hv
  obtain ⟨hN, hOne, hStride, hDp, hRoot, hOut⟩ := hbase
  unfold pathReconCode
  refine WP.exists_execWithin ?_
  wram_exec [hfit_le, hceil, hN, hOne, hStride, hDp, hRoot, hOut]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁Base : BaseRegs n x₁ := by
    subst hx₁; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hN, hOne, hStride, hDp, hRoot, hOut]
  have hx₁Mem : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁Len : x₁.regs rLen = 0 := by subst hx₁; wram_simp
  let OutInv (k : ℕ) (y : Data 16) : Prop :=
    BaseRegs n y ∧
    DPTableInv weights (n + 1) 0 y.mem ∧
    (∀ v < k, y.mem (pathOutBase n + 1 + v) = pathOptParent ww n v)
  obtain ⟨y, hy, hyInv, _⟩ := ExecWithin.loop_count (w := w) (index := rLen) (limit := rN)
    (body := ram[
      rI ← #0;
      rD ← rN;
      rBestVal ← rN;
      rBestRoot ← #0;
      while rBestRoot < rOne do [ ⟪pathReconInnerCode⟫ ];
      rLen ← rLen + rOne
    ]) (N := n) (T := 22 * (n + 1) + 7) OutInv
    (fun s hs => hs.1.1)
    (fun s hs hv => by
      set v := s.regs rLen
      obtain ⟨hsBase, hsDP, hsOut⟩ := hs
      obtain ⟨hNs, hOnes, hStrides, hDps, hRoots, hOuts⟩ := hsBase
      refine WP.exists_execWithin ?_
      wram_exec [hfit_le, hceil, hNs, hOnes, hStrides, hDps, hRoots, hOuts]
      refine WP.name fun s₁ hs₁ => ?_
      have hs₁Base : BaseRegs n s₁ := by
        subst hs₁; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          wram_simp [hNs, hOnes, hStrides, hDps, hRoots, hOuts]
      have hs₁Mem : s₁.mem = s.mem := by subst hs₁; rfl
      have hs₁V : s₁.regs rLen = v := by subst hs₁; wram_simp; rfl
      have hs₁I : s₁.regs rI = 0 := by subst hs₁; wram_simp
      have hs₁D : s₁.regs rD = n := by subst hs₁; wram_simp [hNs]
      have hs₁Par : s₁.regs rBestVal = n := by subst hs₁; wram_simp [hNs]
      have hs₁Done : s₁.regs rBestRoot = 0 := by subst hs₁; wram_simp
      let InnerInv (z : Data 16) : Prop :=
        BaseRegs n z ∧ z.regs rLen = v ∧ z.regs rBestRoot ≤ 1 ∧
        ((z.regs rBestRoot = 0 ∧
            z.mem = s.mem ∧
            z.regs rI ≤ v ∧ v < z.regs rI + z.regs rD ∧ z.regs rI + z.regs rD ≤ n ∧
            pathOptParentRec ww (z.regs rBestVal) (z.regs rD) (z.regs rI) v =
              pathOptParent ww n v) ∨
         (z.regs rBestRoot = 1 ∧
            z.mem = Function.update s.mem (pathOutBase n + 1 + v) (pathOptParent ww n v)))
      let rank (z : Data 16) : ℕ := if z.regs rBestRoot = 0 then z.regs rD + 1 else 0
      obtain ⟨s₂, hs₂, hs₂Inv, hs₂Stop⟩ := ExecWithin.loop_invariant
        (cond := .lt rBestRoot rOne) (body := pathReconInnerCode) (T := 20) InnerInv rank
        (fun z hz hcond => by
          obtain ⟨hzBase, hzV, _, hzCase⟩ := hz
          obtain ⟨hNz, hOnez, hStridez, hDpz, hRootz, hOutz⟩ := hzBase
          have hdone0 : z.regs rBestRoot = 0 := by
            simp only [Cond.holds_lt, hOnez] at hcond; omega
          rcases hzCase with ⟨_, hzMem, hIv, hvID, hIDn, hrec⟩ | ⟨h1, _⟩
          · have hDpos : 1 ≤ z.regs rD := by omega
            have hDle : z.regs rD ≤ n := by omega
            have hmul : z.regs rD * (n + 1) ≤ (n + 1) * (n + 1) :=
              Nat.mul_le_mul_right (n + 1) (by omega)
            have hrt_mem : z.mem (pathRootBase n + z.regs rD * (n + 1) + z.regs rI) =
                pathOptRoot ww (z.regs rI) (z.regs rD) := by
              rw [hzMem]
              exact hsDP.2.2 (z.regs rD) (z.regs rI) hDpos (Or.inl (by omega)) hIDn
            have hr_lt : pathOptRoot ww (z.regs rI) (z.regs rD) < z.regs rD :=
              pathOptRoot_lt (by omega)
            obtain ⟨dm, hdm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z.regs rD ≠ 0)
            have hrec_unfold : pathOptParentRec ww (z.regs rBestVal) (z.regs rD) (z.regs rI) v =
                let r := pathOptRoot ww (z.regs rI) (z.regs rD)
                if v = z.regs rI + r then z.regs rBestVal
                else if v < z.regs rI + r then
                  pathOptParentRec ww (z.regs rI + r) r (z.regs rI) v
                else pathOptParentRec ww (z.regs rI + r) (z.regs rD - 1 - r)
                  (z.regs rI + r + 1) v := by
              rw [hdm, pathOptParentRec_succ]
              simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
            dsimp only [pathRootBase] at hrt_mem
            unfold pathReconInnerCode
            have hstep : ∃ z', ExecWithin w (ram[
                rTmp1 ← rD * rStride;
                rTmp1 ← rRootBase + rTmp1;
                rTmp1 ← rTmp1 + rI;
                rTmp1 ← *rTmp1;
                rTmp2 ← rI + rTmp1;
                if rLen = rTmp2 then [
                  rTmp3 ← rOutBase + rOne;
                  rTmp3 ← rTmp3 + rLen;
                  *rTmp3 ← rBestVal;
                  rBestRoot ← #1
                ] else [
                  rBestVal ← rTmp2;
                  if rLen < rTmp2 then [
                    rD ← rTmp1
                  ] else [
                    rD ← rD - rTmp1;
                    rD ← rD - rOne;
                    rI ← rTmp2 + rOne
                  ]
                ]
              ]) z z' 20 ∧ InnerInv z' ∧ rank z' < rank z := by
              wram_exec [hfit_le, hceil, hNz, hOnez, hStridez, hDpz, hRootz, hOutz, hzV, hrt_mem,
                pathDpBase, pathRootBase, pathOutBase]
              · refine ⟨⟨?_, by wram_simp [hzV], by wram_simp, Or.inr ⟨by wram_simp, ?_⟩⟩,
                  by dsimp only [rank]; wram_simp [hdone0]⟩
                · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                    wram_simp [hNz, hOnez, hStridez, hDpz, hRootz, hOutz]
                · rw [hrec_unfold] at hrec; dsimp only at hrec
                  split_ifs at hrec
                  wram_simp [hzMem, hrec, pathOutBase]
              · refine ⟨⟨?_, by wram_simp [hzV], by wram_simp [hdone0],
                  Or.inl ⟨by wram_simp [hdone0], hzMem, by wram_simp; omega, by wram_simp; omega,
                    by wram_simp; omega, ?_⟩⟩,
                  by dsimp only [rank]; wram_simp [hdone0]; omega⟩
                · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                    wram_simp [hNz, hOnez, hStridez, hDpz, hRootz, hOutz]
                · rw [hrec_unfold] at hrec; dsimp only at hrec
                  split_ifs at hrec; wram_simp [hrec]
              · refine ⟨⟨?_, by wram_simp [hzV], by wram_simp [hdone0],
                  Or.inl ⟨by wram_simp [hdone0], hzMem, by wram_simp; omega, by wram_simp; omega,
                    by wram_simp; omega, ?_⟩⟩,
                  by dsimp only [rank]; wram_simp [hdone0]; omega⟩
                · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                    wram_simp [hNz, hOnez, hStridez, hDpz, hRootz, hOutz]
                · rw [hrec_unfold] at hrec; dsimp only at hrec
                  split_ifs at hrec
                  wram_simp
                  have he1 : z.regs rD - pathOptRoot ww (z.regs rI) (z.regs rD) - 1 =
                      z.regs rD - 1 - pathOptRoot ww (z.regs rI) (z.regs rD) := by omega
                  rw [he1]; exact hrec
            exact hstep
          · omega)
        (by
          refine ⟨hs₁Base, hs₁V, by omega, Or.inl ⟨hs₁Done, hs₁Mem, by omega, by omega,
            by omega, ?_⟩⟩
          rw [hs₁Par, hs₁D, hs₁I, pathOptParent_eq])
      obtain ⟨hs₂Base, hs₂V, _, hs₂Case⟩ := hs₂Inv
      obtain ⟨hN2, hOne2, hStride2, hDp2, hRoot2, hOut2⟩ := hs₂Base
      have hs₂Done1 : s₂.regs rBestRoot = 1 := by
        simp only [Cond.holds_lt, hOne2, not_lt] at hs₂Stop; omega
      have hs₂Mem : s₂.mem = Function.update s.mem (pathOutBase n + 1 + v)
          (pathOptParent ww n v) := by
        rcases hs₂Case with ⟨h0, _⟩ | ⟨_, hm⟩
        · omega
        · exact hm
      have hrank : rank s₁ = n + 1 := by simp [rank, hs₁Done, hs₁D]
      refine WP.of_execWithin hs₂ ?_
      wram_exec [hfit_le, hceil, hrank, hN2, hOne2, hStride2, hDp2, hRoot2, hOut2, hs₂V]
      refine ⟨⟨?_, ?_, ?_⟩, by wram_simp [hs₂V, hOne2]⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          wram_simp [hN2, hOne2, hStride2, hDp2, hRoot2, hOut2]
      · wram_simp
        rw [hs₂Mem]
        have hsq_split : (n + 1) * (n + 1) = n * (n + 1) + (n + 1) := Nat.succ_mul n (n + 1)
        have hlt_dp : ∀ len i, i + len ≤ n →
            pathDpBase n + len * (n + 1) + i < pathOutBase n + 1 + v := by
          intro len i hi; dsimp only [pathDpBase, pathOutBase]
          have : len * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
          omega
        have hlt_rt : ∀ len i, i + len ≤ n →
            pathRootBase n + len * (n + 1) + i < pathOutBase n + 1 + v := by
          intro len i hi; dsimp only [pathRootBase, pathOutBase]
          have : len * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
          omega
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [Function.update_of_ne (by dsimp only [pathOutBase]; omega)]; exact hsDP.1.1
        · intro j hj
          rw [Function.update_of_ne (by dsimp only [pathOutBase]; omega)]; exact hsDP.1.2.1 j hj
        · rw [Function.update_of_ne (by dsimp only [pathOutBase, n]; omega)]; exact hsDP.1.2.2
        · intro len i hlt hi
          rw [Function.update_of_ne (Nat.ne_of_lt (hlt_dp len i hi))]
          exact hsDP.2.1 len i hlt hi
        · intro len i h1 hlt hi
          rw [Function.update_of_ne (Nat.ne_of_lt (hlt_rt len i hi))]
          exact hsDP.2.2 len i h1 hlt hi
      · intro u hu
        wram_simp
        rw [hs₂Mem]
        by_cases huv : u = v
        · subst huv; exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega)]; exact hsOut u (by omega))
    (by rw [hx₁Len]; exact Nat.zero_le _)
    (by rw [hx₁Len]; exact ⟨hx₁Base, hx₁Mem ▸ hinv, fun _ h => by omega⟩)
  refine WP.of_execWithin hy ⟨by rw [hx₁Len, Nat.sub_zero]; nlinarith, hyInv.1,
    hyInv.2.1.1.2.2, ?_, hyInv.2.2⟩
  have h := hyInv.2.1.2.1 n 0 (Or.inl (Nat.lt_succ_self n)) (by omega)
  simpa only [Nat.add_zero] using h

/-- **Theorem 2** (`thm:td-path`, `main.tex:382-399`, WordRAM model):
Given a weighted path `weights : List ℕ` of length `n`, the fixed standard WordRAM program
`pathOptProgram` halts in at most `36 * (n + 1) ^ 3 + 40` instructions and outputs the
parent-pointer array of an optimal treedepth decomposition (`pathOptDecomp`), at every word width
`w` large enough to hold `pathWordCeiling weights`. Moreover, `pathValueProgram` halts in at most
`36 * (n + 1) ^ 3 + 43` instructions returning `weightedTreedepth (pathGraph n) w`. -/
theorem theorem_td_path_wordram (weights : List ℕ) {w : ℕ}
    (hfit : Fits w (pathWordCeiling weights)) :
    let n := weights.length
    let wFn : ℕ → ℕ := fun j => weights.getD j 0
    (∃ t ≤ 36 * (n + 1) ^ 3 + 40,
      ExecutesList w pathOptProgram (.init weights)
        ((List.range n).map (pathOptParent wFn n)) t) ∧
    (∃ t ≤ 36 * (n + 1) ^ 3 + 43,
      Executes w pathValueProgram (.init weights)
        (weightedTreedepth (pathGraph n) (fun j => wFn j.1)) t) := by
  set n := weights.length
  set ww : ℕ → ℕ := fun j => weights.getD j 0
  have hceil : pathWordCeiling weights =
      weights.sum + (n + 2 + (n + 1) * (n + 1) + (n + 1) * (n + 1)) + n + 4 := rfl
  have hfit_le : ∀ v, v ≤ pathWordCeiling weights → Fits w v := fun _ hv => hfit.of_le hv
  have hopt_spec : ∃ y, ExecWithin w pathOptCode (.init weights) y (36 * (n + 1) ^ 3 + 38) ∧
      BaseRegs n y ∧
      y.mem (pathOutBase n) = n ∧
      y.mem (pathDpBase n + n * (n + 1)) = pathDP ww 0 n ∧
      ∀ v < n, y.mem (pathOutBase n + 1 + v) = pathOptParent ww n v := by
    obtain ⟨x₁, hx₁, hx₁Base, hx₁Inv⟩ := pathDPSetup_exec weights hfit
    obtain ⟨hN, hOne, hStride, hDp, hRoot, hOut⟩ := hx₁Base
    unfold pathOptCode
    refine WP.exists_execWithin ?_
    refine WP.seq (WP.of_execWithin hx₁ ?_)
    wram_exec [hfit_le, hceil, hN, hOne, hStride, hDp, hRoot, hOut]
    refine WP.name fun x₂ hx₂ => ?_
    have hx₂Base : BaseRegs n x₂ := by
      subst hx₂; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        wram_simp [hN, hOne, hStride, hDp, hRoot, hOut] <;> rfl
    have hx₂Mem : x₂.mem = x₁.mem := by subst hx₂; rfl
    have hx₂Len : x₂.regs rLen = 1 := by subst hx₂; wram_simp
    let OuterInv (len : ℕ) (z : Data 16) : Prop :=
      1 ≤ len ∧ BaseRegs n z ∧ DPTableInv weights len 0 z.mem
    obtain ⟨x₃, hx₃, hx₃Inv, _⟩ := ExecWithin.loop_count (w := w) (index := rLen) (limit := rStride)
      (body := pathDPOuterStepCode) (N := n + 1) (T := 34 * (n + 1) ^ 2) OuterInv
      (fun z hz => hz.2.1.2.2.1)
      (fun z hz hlt => by
        obtain ⟨h1, hzBase, hzInv⟩ := hz
        obtain ⟨t, ht, htBase, htInv, htLen⟩ :=
          pathDPOuterStep_exec weights hfit hzBase hzInv rfl h1 (by omega)
        exact ⟨t, ht, ⟨by omega, htBase, htInv⟩, htLen⟩)
      (by rw [hx₂Len]; omega)
      (by rw [hx₂Len]; exact ⟨le_rfl, hx₂Base, hx₂Mem ▸ hx₁Inv⟩)
    obtain ⟨y, hy, hyBase, hyOutHdr, hyDpVal, hyParents⟩ :=
      pathRecon_exec weights hfit hx₃Inv.2.1 hx₃Inv.2.2
    refine WP.of_execWithin hx₃ ?_
    refine WP.of_execWithin hy ⟨?_, hyBase, hyOutHdr, hyDpVal, hyParents⟩
    rw [hx₂Len, Nat.add_sub_cancel]
    change 26 * (n + 1) ^ 2 + 4 + (n * (34 * (n + 1) ^ 2 + 2) + 2) + 1 + 9 ≤ 36 * (n + 1) ^ 3 + 38
    have hsq : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by nlinarith
    nlinarith
  obtain ⟨y, hopt_exec, hyBase, hyOutHdr, hyDpVal, hyParents⟩ := hopt_spec
  have hout_eq : outputList y.mem (y.regs rOutBase) = (List.range n).map (pathOptParent ww n) := by
    rw [hyBase.2.2.2.2.2]
    refine outputList_eq_iff.mpr ⟨by simp [hyOutHdr], fun i => ?_⟩
    change y.mem (pathOutBase n + 1 + i.1) = ((List.range n).map (pathOptParent ww n))[i.1]
    rw [List.getElem_map, List.getElem_range]
    exact hyParents i.1 (by simpa using i.2)
  have hout_fit : Fits w (y.regs rOutBase + ((List.range n).map (pathOptParent ww n)).length) := by
    rw [hyBase.2.2.2.2.2, List.length_map, List.length_range]
    exact hfit.of_le (by dsimp only [pathWordCeiling, pathOutBase, n]; omega)
  constructor
  · obtain ⟨t, ht_le, ht_exec⟩ := hopt_exec
    refine ⟨t + 1, by omega, ?_⟩
    have hel := ht_exec.executesList rOutBase (by rwa [hout_eq])
    rwa [hout_eq] at hel
  · have hval_spec : ∃ z, ExecWithin w
        (ram[ ⟪pathOptCode⟫; rTmp1 ← rN * rStride; rTmp1 ← rDpBase + rTmp1; rBestVal ← *rTmp1 ])
        (.init weights) z (36 * (n + 1) ^ 3 + 41) ∧
        z.regs rBestVal = pathDP ww 0 n := by
      obtain ⟨hN, hOne, hStride, hDp, hRoot, hOut⟩ := hyBase
      have hmul : n * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
      dsimp only [pathDpBase] at hyDpVal
      refine WP.exists_execWithin ?_
      refine WP.seq (WP.of_execWithin hopt_exec ?_)
      wram_exec [hfit_le, hceil, hN, hOne, hStride, hDp, hRoot, hOut, hyDpVal, pathDpBase]
      wram_simp [hyDpVal]
    obtain ⟨z, hval_exec, hzVal⟩ := hval_spec
    obtain ⟨t, ht_le, ht_exec⟩ := hval_exec
    have hwtd : weightedTreedepth (pathGraph n) (fun j => ww j.1) = pathDP ww 0 n := by
      simpa only [Nat.zero_add] using weightedTreedepth_pathGraph_eq_pathDP ww 0 n
    refine ⟨t + 1, by omega, ?_⟩
    have hex := ht_exec.executes rBestVal
    rwa [hzVal, ← hwtd] at hex

end WordRAMPathDP


/-- Combined statement of **Theorem 2** (`thm:td-path`, `main.tex:382-399`):
(1) exact DP and optimal decomposition `pathOptDecomp`,
(2) `O(|P|^3)` WordRAM program `pathOptProgram` / `pathValueProgram`, and
(3) polynomial-time membership `WeightedPathTreedepth ∈ P`. -/
theorem theorem_td_path :
    (∀ (w : ℕ → ℕ) (n : ℕ),
      IsTreedepthDecomposition (pathGraph n) (pathOptDecomp w 0 n) ∧
      weightedDepth (pathOptDecomp w 0 n) (fun j => w j.1) =
        weightedTreedepth (pathGraph n) (fun j => w j.1)) ∧
    (∀ (weights : List ℕ) (w : ℕ), Fits w (pathWordCeiling weights) →
      ∃ t ≤ 36 * (weights.length + 1) ^ 3 + 40,
        ExecutesList w pathOptProgram (.init weights)
          ((List.range weights.length).map (pathOptParent (fun j => weights.getD j 0)
            weights.length)) t) ∧
    WeightedPathTreedepth ∈ Cslib.Complexity.P encWeightedPathInstance :=
  ⟨fun w n => ⟨(pathOptDecomp_isOptimal w n).1, (pathOptDecomp_isOptimal w n).2.1⟩,
   fun weights _ hfit => (theorem_td_path_wordram weights hfit).1,
   WeightedPathTreedepth_mem_P⟩

end Papers.arxiv_2510_18584

