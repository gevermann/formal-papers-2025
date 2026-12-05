module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_07923.Basic
public import Papers.arxiv_2507_07923.FiniteTriangle
public import Papers.arxiv_2507_07923.FiniteTriangleOpt

/-!
# DP Evaluator and Uniform 7-Point Constrained Quantization (`arXiv:2507.07923v2`, `§3`)

This module formalizes the kernel-verified integer dynamic programming engine for 7-point
equilateral-triangle partitions and all results of Section 3 of Prabhat Tamrakar,
Bismark Bimpong, S. K. Katiyar, Sayandip Pandit, and Mrinal Kanti Roychowdhury, *"Optimal Sets and
Quantization Errors under Geometric Constraints for Discrete Distributions"*
(`arXiv:2507.07923v2`). Section 4 (`\label{sec2}`, nonuniform 7-point distribution) is formalized
in `Papers/arxiv_2507_07923/FiniteNonuniform.lean`.

## Main declarations

- **Integer DP certification engine**:
  `Papers.arxiv_2507_07923.DPEntry`, `Papers.arxiv_2507_07923.DPTable`,
  `Papers.arxiv_2507_07923.dpDead`, `Papers.arxiv_2507_07923.dpGet`,
  `Papers.arxiv_2507_07923.dpInit`, `Papers.arxiv_2507_07923.dpStep`,
  `Papers.arxiv_2507_07923.dpRun`, `Papers.arxiv_2507_07923.DPReady`,
  `Papers.arxiv_2507_07923.dpReadyB`, `Papers.arxiv_2507_07923.dpReady_of_b`,
  `Papers.arxiv_2507_07923.triMinErrQ_eq_of_dp`,
  `Papers.arxiv_2507_07923.triMinErrQ_strictAnti_of_dp`,
  `Papers.arxiv_2507_07923.triOptimalSets_eq_of_dp`,
  `Papers.arxiv_2507_07923.triError_eq_of_dp`,
  `Papers.arxiv_2507_07923.triOptimalSets_eq_explicit_of_dp`,
  `Papers.arxiv_2507_07923.isConstrainedOptimalSet_triSet3_of_dp`.
- **Uniform 7-point distribution (`§3`)**:
  `Papers.arxiv_2507_07923.uniformWeights`, `Papers.arxiv_2507_07923.uniformMeasure`,
  `Papers.arxiv_2507_07923.uniformSemicircle_error_one`,
  `Papers.arxiv_2507_07923.uniformSemicircle_opt_one`,
  `Papers.arxiv_2507_07923.uniformSemicircle_error_two`,
  `Papers.arxiv_2507_07923.uniformSemicircle_opt_two`,
  `Papers.arxiv_2507_07923.uniformSemicircle_not_opt_ge3`,
  `Papers.arxiv_2507_07923.uniform_hanti`,
  `Papers.arxiv_2507_07923.uniformTri_opt_iff`,
  `Papers.arxiv_2507_07923.uniformTri_error_one`..
    `Papers.arxiv_2507_07923.uniformTri_error_seven`,
  `Papers.arxiv_2507_07923.uniformTri_opt_one`,
  `Papers.arxiv_2507_07923.uniformTri_opt_two`,
  `Papers.arxiv_2507_07923.uniformTri_opt_three`,
  `Papers.arxiv_2507_07923.uniformTri_card_four`,
  `Papers.arxiv_2507_07923.uniformTri_opt_four_mem`,
  `Papers.arxiv_2507_07923.uniformTri_card_five`,
  `Papers.arxiv_2507_07923.uniformTri_opt_five_mem`,
  `Papers.arxiv_2507_07923.uniformTri_card_six`,
  `Papers.arxiv_2507_07923.uniformTri_opt_six_mem`,
  `Papers.arxiv_2507_07923.uniformTri_opt_seven`,
  `Papers.arxiv_2507_07923.uniformTri_not_opt_ge8`.

## Source correspondence

- `Pbt.tex` (Section 3):
  - `§3.1` Semicircular arc: Propositions 3.1.1, 3.1.2, and `n ≥ 3`
    non-existence (`uniformSemicircle_*`).
  - `§3.2` Equilateral triangle: Propositions 3.2.1, 3.2.2,
    3.2.3, Remark 3.2.4, Propositions 3.2.5–3.2.8, and Remark 3.2.9
    (`uniformTri_*`).

## Formalization Notes

In `arXiv:2507.07923v2` (`§3.2`): Proposition 3.2.6 reports `7` optimal 5-point sets (omitting
the `7` reflected sets with `2` points on `AC` and `3` on `BC`; exact count `14`), and Proposition
3.2.7 reports `6` optimal 6-point sets (omitting `4` extra sets placing `{0}` on `BC`; exact count
`10`).
-/

@[expose] public section

namespace Papers.arxiv_2507_07923

section

/-! ### 1. Computable integer DP partition evaluator -/

/-- Integer-scaled total weight of the contiguous index block `Ico lo (lo + len)` in `Fin 7`. -/
def blockWZ (wZ : Fin 7 → ℤ) (lo len : ℕ) : ℤ :=
  ((List.range' lo len).map fun m ↦ if h : m < 7 then wZ ⟨m, h⟩ else 0).sum

/-- Integer-scaled first moment of `Ico lo (lo + len)` around `0`. -/
def blockS1Z (wZ : Fin 7 → ℤ) (lo len : ℕ) : ℤ :=
  ((List.range' lo len).map fun m ↦ if h : m < 7 then wZ ⟨m, h⟩ * ((m : ℤ) - 3) else 0).sum

/-- Integer-scaled second moment of `Ico lo (lo + len)` around `0`. -/
def blockS2Z (wZ : Fin 7 → ℤ) (lo len : ℕ) : ℤ :=
  ((List.range' lo len).map fun m ↦
    if h : m < 7 then wZ ⟨m, h⟩ * ((m : ℤ) - 3) ^ 2 else 0).sum

/-- Integer-scaled block distortion `D * triBlockErrQ w lo len s`. -/
def mkErrZ (wZ : Fin 7 → ℤ) (Wden D lo len : ℕ) (s : Bool) : ℤ :=
  let W := blockWZ wZ lo len
  let S1 := blockS1Z wZ lo len
  let S2 := blockS2Z wZ lo len
  ((D : ℤ) * (4 * W * S2 + (if s then -18 else 18) * W * S1 + 27 * W ^ 2 - S1 ^ 2)) /
    (4 * (Wden : ℤ) * W)

/-- Integer-scaled cluster mean `M * triBlockMeanQ w lo len`. -/
def mkMeanZ (wZ : Fin 7 → ℤ) (M lo len : ℕ) : ℤ :=
  ((M : ℤ) * blockS1Z wZ lo len) / blockWZ wZ lo len

/-- Sentinel error value representing an infeasible partition state. -/
def dpDead : ℤ := 1000000000000000

/-- Definitional equation for `dpDead`. -/
theorem dpDead_def : dpDead = 1000000000000000 :=
  rfl

/-- Bound lemma `e < dpDead` from `e < 10 ^ 12`. -/
theorem lt_dpDead_of_lt {e : ℤ} (h : e < 10 ^ 12) : e < dpDead := by
  rw [dpDead_def]
  omega

/-- Minimum integer-scaled error paired with all achieving `(side, scaledMean)` tuples. -/
abbrev DPEntry := ℤ × List (List (Bool × ℤ))

/-- Dynamic-programming state indexing `(lo, minSide)` for `0 ≤ lo ≤ 7`. -/
structure DPTable where
  /-- State at `(0, false)`. -/
  f0 : DPEntry
  /-- State at `(0, true)`. -/
  t0 : DPEntry
  /-- State at `(1, false)`. -/
  f1 : DPEntry
  /-- State at `(1, true)`. -/
  t1 : DPEntry
  /-- State at `(2, false)`. -/
  f2 : DPEntry
  /-- State at `(2, true)`. -/
  t2 : DPEntry
  /-- State at `(3, false)`. -/
  f3 : DPEntry
  /-- State at `(3, true)`. -/
  t3 : DPEntry
  /-- State at `(4, false)`. -/
  f4 : DPEntry
  /-- State at `(4, true)`. -/
  t4 : DPEntry
  /-- State at `(5, false)`. -/
  f5 : DPEntry
  /-- State at `(5, true)`. -/
  t5 : DPEntry
  /-- State at `(6, false)`. -/
  f6 : DPEntry
  /-- State at `(6, true)`. -/
  t6 : DPEntry
  /-- State at `(7, false)`. -/
  f7 : DPEntry
  /-- State at `(7, true)`. -/
  t7 : DPEntry
  deriving DecidableEq

/-- Lookup `(lo, s)` in a `DPTable`. -/
def dpGet (st : DPTable) (lo : ℕ) (s : Bool) : DPEntry :=
  match lo, s with
  | 0, false => st.f0 | 0, true => st.t0
  | 1, false => st.f1 | 1, true => st.t1
  | 2, false => st.f2 | 2, true => st.t2
  | 3, false => st.f3 | 3, true => st.t3
  | 4, false => st.f4 | 4, true => st.t4
  | 5, false => st.f5 | 5, true => st.t5
  | 6, false => st.f6 | 6, true => st.t6
  | 7, false => st.f7 | 7, true => st.t7
  | _, _ => (dpDead, [])

/-- Base `k = 0` DP table (empty suffix feasible only at `lo = 7`). -/
def dpInit : DPTable :=
  let dead : DPEntry := (dpDead, [])
  { f0 := dead, t0 := dead, f1 := dead, t1 := dead, f2 := dead, t2 := dead,
    f3 := dead, t3 := dead, f4 := dead, t4 := dead, f5 := dead, t5 := dead,
    f6 := dead, t6 := dead, f7 := (0, [[]]), t7 := (0, [[]]) }

/-- Transitions an accumulator `DPEntry` by prepending interval `(lo, len)` on side `s`. -/
def dpComb (errZ : ℕ → ℕ → Bool → ℤ) (meanZ : ℕ → ℕ → ℤ)
    (st : DPTable) (lo len : ℕ) (s : Bool) (acc : DPEntry) : DPEntry :=
  let sub := dpGet st (lo + len) s
  let e := errZ lo len s + sub.1
  let tups := sub.2.map ((s, meanZ lo len) :: ·)
  if e < acc.1 then (e, tups)
  else if e == acc.1 then (acc.1, acc.2 ++ tups)
  else acc

/-- Accumulates all block lengths `len, ..., len + m - 1` starting at `lo` on side `s`. -/
def dpEvalSide (errZ : ℕ → ℕ → Bool → ℤ) (meanZ : ℕ → ℕ → ℤ)
    (st : DPTable) (lo : ℕ) (s : Bool) : ℕ → ℕ → DPEntry → DPEntry
  | _, 0, acc => acc
  | len, m + 1, acc =>
    dpEvalSide errZ meanZ st lo s (len + 1) m (dpComb errZ meanZ st lo len s acc)

/-- Evaluates optimal suffix partitions from `lo` with minimum allowed side `minSide`. -/
def dpEval (errZ : ℕ → ℕ → Bool → ℤ) (meanZ : ℕ → ℕ → ℤ)
    (st : DPTable) (lo : ℕ) (minSide : Bool) : DPEntry :=
  let r0 := if minSide then (dpDead, [])
    else dpEvalSide errZ meanZ st lo false 1 (7 - lo) (dpDead, [])
  dpEvalSide errZ meanZ st lo true 1 (7 - lo) r0

/-- Performs one DP step adding one block to all states `0 ≤ lo ≤ 6`. -/
def dpStep (errZ : ℕ → ℕ → Bool → ℤ) (meanZ : ℕ → ℕ → ℤ) (st : DPTable) : DPTable :=
  { f0 := dpEval errZ meanZ st 0 false, t0 := dpEval errZ meanZ st 0 true
    f1 := dpEval errZ meanZ st 1 false, t1 := dpEval errZ meanZ st 1 true
    f2 := dpEval errZ meanZ st 2 false, t2 := dpEval errZ meanZ st 2 true
    f3 := dpEval errZ meanZ st 3 false, t3 := dpEval errZ meanZ st 3 true
    f4 := dpEval errZ meanZ st 4 false, t4 := dpEval errZ meanZ st 4 true
    f5 := dpEval errZ meanZ st 5 false, t5 := dpEval errZ meanZ st 5 true
    f6 := dpEval errZ meanZ st 6 false, t6 := dpEval errZ meanZ st 6 true
    f7 := (dpDead, []), t7 := (dpDead, []) }

/-- Runs `k` steps of the integer DP partition evaluator starting from `dpInit`. -/
def dpRun (errZ : ℕ → ℕ → Bool → ℤ) (meanZ : ℕ → ℕ → ℤ) : ℕ → DPTable
  | 0 => dpInit
  | k + 1 => dpStep errZ meanZ (dpRun errZ meanZ k)

/-- Step-zero equation for `dpRun`. -/
theorem dpRun_zero (errZ : ℕ → ℕ → Bool → ℤ) (meanZ : ℕ → ℕ → ℤ) :
    dpRun errZ meanZ 0 = dpInit :=
  rfl

/-- Successor step equation for `dpRun`. -/
theorem dpRun_succ (errZ : ℕ → ℕ → Bool → ℤ) (meanZ : ℕ → ℕ → ℤ) (k : ℕ) :
    dpRun errZ meanZ (k + 1) = dpStep errZ meanZ (dpRun errZ meanZ k) :=
  rfl

/-- Exact divisibility and boundedness preconditions for scaling 7-point DP to integers. -/
def DPReady (wZ : Fin 7 → ℤ) (Wden D M : ℕ) : Prop :=
  0 < Wden ∧ 0 < D ∧ 0 < M ∧
    ∀ lo : Fin 7, ∀ len : Fin 8, 1 ≤ len.1 → lo.1 + len.1 ≤ 7 →
      0 < blockWZ wZ lo.1 len.1 ∧
      (blockWZ wZ lo.1 len.1) ∣ ((M : ℤ) * blockS1Z wZ lo.1 len.1) ∧
      ∀ s : Bool,
        (4 * (Wden : ℤ) * blockWZ wZ lo.1 len.1) ∣
          ((D : ℤ) * (4 * blockWZ wZ lo.1 len.1 * blockS2Z wZ lo.1 len.1 +
            (if s then -18 else 18) * blockWZ wZ lo.1 len.1 * blockS1Z wZ lo.1 len.1 +
            27 * blockWZ wZ lo.1 len.1 ^ 2 - blockS1Z wZ lo.1 len.1 ^ 2)) ∧
        0 ≤ mkErrZ wZ Wden D lo.1 len.1 s ∧
        mkErrZ wZ Wden D lo.1 len.1 s ≤ 10 ^ 12

/-- Boolean verifier for a single `(lo, len, s)` side condition of `DPReady`. -/
def dpSideReadyB (wZ : Fin 7 → ℤ) (Wden D lo len : ℕ) (s : Bool) : Bool :=
  let W := blockWZ wZ lo len
  let S1 := blockS1Z wZ lo len
  let S2 := blockS2Z wZ lo len
  let num := (D : ℤ) * (4 * W * S2 + (if s then -18 else 18) * W * S1 + 27 * W ^ 2 - S1 ^ 2)
  decide ((4 * (Wden : ℤ) * W) ∣ num) &&
    decide (0 ≤ mkErrZ wZ Wden D lo len s) &&
    decide (mkErrZ wZ Wden D lo len s ≤ 10 ^ 12)

/-- Boolean verifier for a single `(lo, len)` block of `DPReady`. -/
def dpBlockReadyB (wZ : Fin 7 → ℤ) (Wden D M : ℕ) (lo : Fin 7) (len : Fin 8) : Bool :=
  if 1 ≤ len.1 ∧ lo.1 + len.1 ≤ 7 then
    decide (0 < blockWZ wZ lo.1 len.1) &&
      decide ((blockWZ wZ lo.1 len.1) ∣ ((M : ℤ) * blockS1Z wZ lo.1 len.1)) &&
      dpSideReadyB wZ Wden D lo.1 len.1 false &&
      dpSideReadyB wZ Wden D lo.1 len.1 true
  else true

/-- Boolean verifier certifying `DPReady wZ Wden D M`. -/
def dpReadyB (wZ : Fin 7 → ℤ) (Wden D M : ℕ) : Bool :=
  decide (0 < Wden) && decide (0 < D) && decide (0 < M) &&
    (List.finRange 7).all fun lo ↦ (List.finRange 8).all fun len ↦
      dpBlockReadyB wZ Wden D M lo len

/-- Soundness of the boolean verifier `dpReadyB` for `DPReady`. -/
theorem dpReady_of_b {wZ : Fin 7 → ℤ} {Wden D M : ℕ}
    (hb : dpReadyB wZ Wden D M = true) : DPReady wZ Wden D M := by
  simp only [dpReadyB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at hb
  refine ⟨hb.1.1.1, hb.1.1.2, hb.1.2, fun lo len hlen htot ↦ ?_⟩
  have hblk := hb.2 lo len
  simp only [dpBlockReadyB, hlen, htot, and_self, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hblk
  refine ⟨hblk.1.1.1, hblk.1.1.2, fun s ↦ ?_⟩
  cases s
  · simpa [dpSideReadyB, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hblk.1.2
  · simpa [dpSideReadyB, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hblk.2

end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 2. Kernel-to-rational DP verification bridge -/

private theorem sum_Ico_eq_list_sum_div (f : ℕ → ℚ) (fZ : ℕ → ℤ) (Wden : ℕ)
    (hf : ∀ m, f m = (fZ m : ℚ) / (Wden : ℚ)) (lo len : ℕ) :
    (∑ m ∈ Finset.Ico lo (lo + len), f m) =
      (((List.range' lo len).map fZ).sum : ℚ) / (Wden : ℚ) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), List.range'_concat, one_mul,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih, hf]
    push_cast
    ring

private theorem triBlockWeightQ_eq_div (w : Fin 7 → ℚ) (wZ : Fin 7 → ℤ) (Wden : ℕ)
    (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ)) (lo len : ℕ) :
    triBlockWeightQ w lo len = (blockWZ wZ lo len : ℚ) / (Wden : ℚ) := by
  rw [triBlockWeightQ_def, blockWZ]
  refine sum_Ico_eq_list_sum_div _ _ Wden (fun m ↦ ?_) lo len
  split_ifs with hm
  · exact hw ⟨m, hm⟩
  · simp

private theorem triBlockSum1Q_eq_div (w : Fin 7 → ℚ) (wZ : Fin 7 → ℤ) (Wden : ℕ)
    (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ)) (lo len : ℕ) :
    triBlockSum1Q w lo len = (blockS1Z wZ lo len : ℚ) / (Wden : ℚ) := by
  rw [triBlockSum1Q_def, blockS1Z]
  refine sum_Ico_eq_list_sum_div _ _ Wden (fun m ↦ ?_) lo len
  split_ifs with hm
  · rw [hw ⟨m, hm⟩, sevenPointXQ_def]
    push_cast
    ring
  · simp

private theorem triBlockSum2Q_eq_div (w : Fin 7 → ℚ) (wZ : Fin 7 → ℤ) (Wden : ℕ)
    (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ)) (lo len : ℕ) :
    triBlockSum2Q w lo len = (blockS2Z wZ lo len : ℚ) / (Wden : ℚ) := by
  rw [triBlockSum2Q_def, blockS2Z]
  refine sum_Ico_eq_list_sum_div _ _ Wden (fun m ↦ ?_) lo len
  split_ifs with hm
  · rw [hw ⟨m, hm⟩, sevenPointXQ_def]
    push_cast
    ring
  · simp

private theorem triBlockErrQ_eq_mkErrZ {w : Fin 7 → ℚ} {wZ : Fin 7 → ℤ} {Wden D M : ℕ}
    (hready : DPReady wZ Wden D M) (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ))
    {lo len : ℕ} (hlen : 1 ≤ len) (htot : lo + len ≤ 7) (s : Bool) :
    triBlockErrQ w lo len s = (mkErrZ wZ Wden D lo len s : ℚ) / (D : ℚ) := by
  obtain ⟨hWden, hD, _, hblk⟩ := hready
  obtain ⟨hWpos, _, hs⟩ := hblk ⟨lo, by omega⟩ ⟨len, by omega⟩ hlen htot
  obtain ⟨hdvd, _, _⟩ := hs s
  have hWdenR : (0 : ℚ) < Wden := Nat.cast_pos.2 hWden
  have hDR : (0 : ℚ) < D := Nat.cast_pos.2 hD
  have hWposR : (0 : ℚ) < blockWZ wZ lo len := Int.cast_pos.2 hWpos
  have hid : (D : ℤ) * (4 * blockWZ wZ lo len * blockS2Z wZ lo len +
      (if s then -18 else 18) * blockWZ wZ lo len * blockS1Z wZ lo len +
      27 * blockWZ wZ lo len ^ 2 - blockS1Z wZ lo len ^ 2) =
      4 * (Wden : ℤ) * blockWZ wZ lo len * mkErrZ wZ Wden D lo len s := by
    rw [mkErrZ]
    exact (Int.mul_ediv_cancel' hdvd).symm
  rw [triBlockErrQ_def, triBlockWeightQ_eq_div w wZ Wden hw,
    triBlockSum1Q_eq_div w wZ Wden hw, triBlockSum2Q_eq_div w wZ Wden hw]
  have hidR : (D : ℚ) * (4 * (blockWZ wZ lo len : ℚ) * (blockS2Z wZ lo len : ℚ) +
      (if s then (-18 : ℚ) else 18) * (blockWZ wZ lo len : ℚ) * (blockS1Z wZ lo len : ℚ) +
      27 * (blockWZ wZ lo len : ℚ) ^ 2 - (blockS1Z wZ lo len : ℚ) ^ 2) =
      4 * (Wden : ℚ) * (blockWZ wZ lo len : ℚ) * (mkErrZ wZ Wden D lo len s : ℚ) := by
    cases s <;> exact_mod_cast hid
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hidR ⊢
  · field_simp [hWdenR.ne', hDR.ne', hWposR.ne']
    have hq : 4 * (Wden : ℚ) * (blockWZ wZ lo len : ℚ) * (mkErrZ wZ Wden D lo len false : ℚ) =
        (D : ℚ) * (4 * (blockWZ wZ lo len : ℚ) * (blockS2Z wZ lo len : ℚ) +
          18 * (blockWZ wZ lo len : ℚ) * (blockS1Z wZ lo len : ℚ) +
          27 * (blockWZ wZ lo len : ℚ) ^ 2 - (blockS1Z wZ lo len : ℚ) ^ 2) := hidR.symm
    linarith
  · field_simp [hWdenR.ne', hDR.ne', hWposR.ne']
    have hq : 4 * (Wden : ℚ) * (blockWZ wZ lo len : ℚ) * (mkErrZ wZ Wden D lo len true : ℚ) =
        (D : ℚ) * (4 * (blockWZ wZ lo len : ℚ) * (blockS2Z wZ lo len : ℚ) +
          (-18) * (blockWZ wZ lo len : ℚ) * (blockS1Z wZ lo len : ℚ) +
          27 * (blockWZ wZ lo len : ℚ) ^ 2 - (blockS1Z wZ lo len : ℚ) ^ 2) := hidR.symm
    linarith

private theorem triBlockMeanQ_eq_mkMeanZ {w : Fin 7 → ℚ} {wZ : Fin 7 → ℤ} {Wden D M : ℕ}
    (hready : DPReady wZ Wden D M) (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ))
    {lo len : ℕ} (hlen : 1 ≤ len) (htot : lo + len ≤ 7) :
    triBlockMeanQ w lo len = (mkMeanZ wZ M lo len : ℚ) / (M : ℚ) := by
  obtain ⟨hWden, _, hM, hblk⟩ := hready
  obtain ⟨hWpos, hdvd, _⟩ := hblk ⟨lo, by omega⟩ ⟨len, by omega⟩ hlen htot
  have hWdenR : (0 : ℚ) < Wden := Nat.cast_pos.2 hWden
  have hMR : (0 : ℚ) < M := Nat.cast_pos.2 hM
  have hWposR : (0 : ℚ) < blockWZ wZ lo len := Int.cast_pos.2 hWpos
  have hid : (M : ℤ) * blockS1Z wZ lo len = blockWZ wZ lo len * mkMeanZ wZ M lo len := by
    rw [mkMeanZ]
    exact (Int.mul_ediv_cancel' hdvd).symm
  rw [triBlockMeanQ_def, triBlockWeightQ_eq_div w wZ Wden hw,
    triBlockSum1Q_eq_div w wZ Wden hw]
  have hidR : (M : ℚ) * (blockS1Z wZ lo len : ℚ) =
      (blockWZ wZ lo len : ℚ) * (mkMeanZ wZ M lo len : ℚ) := by
    exact_mod_cast hid
  field_simp [hWdenR.ne', hMR.ne', hWposR.ne']
  linarith

/-- Rescales a tuple of `(side, M * mean)` integer entries to rational `(side, mean)` pairs. -/
def scaleTup (M : ℕ) (ts : List (Bool × ℤ)) : List (Bool × ℚ) :=
  ts.map fun p ↦ (p.1, (p.2 : ℚ) / (M : ℚ))

private theorem scaleTup_injective {M : ℕ} (hM : 0 < M) :
    Function.Injective (scaleTup M) := by
  refine List.map_injective_iff.2 fun a b hab ↦ ?_
  have hMR : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [Prod.mk.injEq] at hab
  refine Prod.ext hab.1 (Int.cast_inj (α := ℚ).1 ?_)
  calc (a.2 : ℚ) = ((a.2 : ℚ) / M) * M := (div_mul_cancel₀ _ hMR).symm
    _ = ((b.2 : ℚ) / M) * M := by rw [hab.2]
    _ = (b.2 : ℚ) := div_mul_cancel₀ _ hMR

private structure EntrySpec (D M k : ℕ) (cands : List (ℚ × List (Bool × ℚ)))
    (acc : DPEntry) : Prop where
  nonneg : 0 ≤ acc.1
  le_dead : acc.1 ≤ dpDead
  le_cand : ∀ p ∈ cands, (acc.1 : ℚ) / (D : ℚ) ≤ p.1
  dead_empty : acc.1 = dpDead → acc.2 = []
  live_bound : acc.1 < dpDead → acc.1 ≤ (k : ℤ) * 10 ^ 12
  live_nonempty : acc.1 < dpDead → acc.2 ≠ []
  live_sound : acc.1 < dpDead →
    ∀ t ∈ acc.2, ((acc.1 : ℚ) / (D : ℚ), scaleTup M t) ∈ cands
  live_complete : acc.1 < dpDead →
    ∀ p ∈ cands, p.1 = (acc.1 : ℚ) / (D : ℚ) → ∃ t ∈ acc.2, scaleTup M t = p.2

private theorem entrySpec_empty (D M k : ℕ) : EntrySpec D M k [] (dpDead, []) where
  nonneg := by norm_num [dpDead_def]
  le_dead := le_rfl
  le_cand _ hp := False.elim (List.not_mem_nil hp)
  dead_empty _ := rfl
  live_bound h := False.elim ((lt_irrefl _) h)
  live_nonempty h := False.elim ((lt_irrefl _) h)
  live_sound h := False.elim ((lt_irrefl _) h)
  live_complete h := False.elim ((lt_irrefl _) h)

private theorem entrySpec_congr {D M k : ℕ} {c₁ c₂ : List (ℚ × List (Bool × ℚ))}
    {acc : DPEntry} (hiff : ∀ p, p ∈ c₁ ↔ p ∈ c₂) (hs : EntrySpec D M k c₁ acc) :
    EntrySpec D M k c₂ acc where
  nonneg := hs.nonneg
  le_dead := hs.le_dead
  le_cand p hp := hs.le_cand p ((hiff p).2 hp)
  dead_empty := hs.dead_empty
  live_bound := hs.live_bound
  live_nonempty := hs.live_nonempty
  live_sound h t ht := (hiff _).1 (hs.live_sound h t ht)
  live_complete h p hp heq := hs.live_complete h p ((hiff p).2 hp) heq

private theorem entrySpec_dpComb {D M k lo len : ℕ} {w : Fin 7 → ℚ}
    {errZ : ℕ → ℕ → Bool → ℤ} {meanZ : ℕ → ℕ → ℤ}
    (hD : (0 : ℚ) < D) (hk : k + 1 ≤ 7) (s : Bool)
    (herr_eq : triBlockErrQ w lo len s = (errZ lo len s : ℚ) / (D : ℚ))
    (hmean_eq : triBlockMeanQ w lo len = (meanZ lo len : ℚ) / (M : ℚ))
    (herr_nonneg : 0 ≤ errZ lo len s) (herr_ub : errZ lo len s ≤ 10 ^ 12)
    {st : DPTable}
    (hsub : EntrySpec D M k (triEnumPartitionsAux w k (lo + len) 7 s) (dpGet st (lo + len) s))
    {cands : List (ℚ × List (Bool × ℚ))} {acc : DPEntry}
    (hacc : EntrySpec D M (k + 1) cands acc) :
    EntrySpec D M (k + 1)
      (cands ++ (triEnumPartitionsAux w k (lo + len) 7 s).map fun q ↦
        (triBlockErrQ w lo len s + q.1, (s, triBlockMeanQ w lo len) :: q.2))
      (dpComb errZ meanZ st lo len s acc) := by
  dsimp only [dpComb]
  set sub := dpGet st (lo + len) s
  set e := errZ lo len s + sub.1
  set tups := sub.2.map ((s, meanZ lo len) :: ·)
  set newCands := (triEnumPartitionsAux w k (lo + len) 7 s).map fun q ↦
    (triBlockErrQ w lo len s + q.1, (s, triBlockMeanQ w lo len) :: q.2)
  have he_nonneg : 0 ≤ e := add_nonneg herr_nonneg hsub.nonneg
  have he_div : (e : ℚ) / (D : ℚ) = triBlockErrQ w lo len s + (sub.1 : ℚ) / (D : ℚ) := by
    simp only [e, Int.cast_add, add_div, herr_eq]
  have he_cand : ∀ p ∈ newCands, (e : ℚ) / (D : ℚ) ≤ p.1 := by
    rintro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact he_div ▸ add_le_add_right (hsub.le_cand q hq) _
  have hsub_lt : e < dpDead → sub.1 < dpDead := fun he ↦ by
    by_contra hnot
    have := le_antisymm hsub.le_dead (not_lt.1 hnot)
    omega
  have he_live : sub.1 < dpDead → e ≤ ((k + 1 : ℕ) : ℤ) * 10 ^ 12 ∧ e < dpDead := fun hlt ↦ by
    have h1 := hsub.live_bound hlt
    have hk_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    have h2 : e ≤ ((k + 1 : ℕ) : ℤ) * 10 ^ 12 := by rw [hk_cast]; nlinarith
    have h3 : ((k + 1 : ℕ) : ℤ) * 10 ^ 12 < dpDead := by
      have hk7 : ((k + 1 : ℕ) : ℤ) ≤ 7 := by omega
      calc ((k + 1 : ℕ) : ℤ) * 10 ^ 12 ≤ 7 * 10 ^ 12 :=
            mul_le_mul_of_nonneg_right hk7 (by positivity)
        _ < dpDead := by rw [dpDead_def]; decide
    exact ⟨h2, h2.trans_lt h3⟩
  have htups_live : sub.1 < dpDead →
      tups ≠ [] ∧ (∀ t ∈ tups, ((e : ℚ) / (D : ℚ), scaleTup M t) ∈ newCands) ∧
      (∀ p ∈ newCands, p.1 = (e : ℚ) / (D : ℚ) → ∃ t ∈ tups, scaleTup M t = p.2) := by
    intro hlt
    refine ⟨fun hemp ↦ hsub.live_nonempty hlt (List.map_eq_nil_iff.1 hemp), ?_, ?_⟩
    · intro t' ht'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      refine List.mem_map.2
        ⟨((sub.1 : ℚ) / (D : ℚ), scaleTup M t), hsub.live_sound hlt t ht, ?_⟩
      ext <;> simp [he_div, scaleTup, hmean_eq]
    · intro p hp hp1
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨t, ht, hsc⟩ := hsub.live_complete hlt q hq (add_left_cancel (he_div ▸ hp1))
      refine ⟨(s, meanZ lo len) :: t, List.mem_map.2 ⟨t, ht, rfl⟩, ?_⟩
      simp only [scaleTup] at hsc ⊢
      simp [hmean_eq, hsc]
  split_ifs with hlt heq
  · have he_dead : e < dpDead := hlt.trans_le hacc.le_dead
    obtain ⟨hne, hsound, hcomp⟩ := htups_live (hsub_lt he_dead)
    refine ⟨he_nonneg, he_dead.le, fun p hp ↦ ?_, fun h ↦ absurd h he_dead.ne,
      fun _ ↦ (he_live (hsub_lt he_dead)).1, fun _ ↦ hne,
      fun _ t ht ↦ List.mem_append_right cands (hsound t ht), fun _ p hp hp1 ↦ ?_⟩
    · rcases List.mem_append.1 hp with hp | hp
      · exact (div_lt_div_of_pos_right (Int.cast_lt (R := ℚ).2 hlt) hD).le.trans (hacc.le_cand p hp)
      · exact he_cand p hp
    · rcases List.mem_append.1 hp with hp | hp
      · linarith [(div_lt_div_of_pos_right (Int.cast_lt (R := ℚ).2 hlt) hD).trans_le
          (hacc.le_cand p hp)]
      · exact hcomp p hp hp1
  · have he_acc : e = acc.1 := beq_iff_eq.1 heq
    refine ⟨hacc.nonneg, hacc.le_dead, fun p hp ↦ ?_, fun hdead ↦ ?_, hacc.live_bound,
      fun hlt' ↦ List.append_ne_nil_of_left_ne_nil (hacc.live_nonempty hlt') _,
      fun hlt' t ht ↦ ?_, fun hlt' p hp hp1 ↦ ?_⟩
    · rcases List.mem_append.1 hp with hp | hp
      · exact hacc.le_cand p hp
      · exact he_acc ▸ he_cand p hp
    · have hsub_dead : sub.1 = dpDead := by
        by_contra hnot
        exact (he_acc.trans hdead).not_lt (he_live (lt_of_le_of_ne hsub.le_dead hnot)).2
      simp [tups, hacc.dead_empty hdead, hsub.dead_empty hsub_dead]
    · obtain ⟨_, hsound, _⟩ := htups_live (hsub_lt (he_acc.trans_lt hlt'))
      rcases List.mem_append.1 ht with ht | ht
      · exact List.mem_append_left newCands (hacc.live_sound hlt' t ht)
      · exact he_acc ▸ List.mem_append_right cands (hsound t ht)
    · obtain ⟨_, _, hcomp⟩ := htups_live (hsub_lt (he_acc.trans_lt hlt'))
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨t, ht, hsc⟩ := hacc.live_complete hlt' p hp hp1
        exact ⟨t, List.mem_append_left tups ht, hsc⟩
      · obtain ⟨t, ht, hsc⟩ := hcomp p hp (hp1.trans (by rw [he_acc]))
        exact ⟨t, List.mem_append_right acc.2 ht, hsc⟩
  · have hlt_acc : acc.1 < e := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm (by simpa using heq))
    refine ⟨hacc.nonneg, hacc.le_dead, fun p hp ↦ ?_, hacc.dead_empty, hacc.live_bound,
      hacc.live_nonempty, fun hlt' t ht ↦ List.mem_append_left newCands (hacc.live_sound hlt' t ht),
      fun hlt' p hp hp1 ↦ ?_⟩
    · rcases List.mem_append.1 hp with hp | hp
      · exact hacc.le_cand p hp
      · exact (div_lt_div_of_pos_right (Int.cast_lt (R := ℚ).2 hlt_acc) hD).le.trans
          (he_cand p hp)
    · rcases List.mem_append.1 hp with hp | hp
      · exact hacc.live_complete hlt' p hp hp1
      · linarith [(div_lt_div_of_pos_right (Int.cast_lt (R := ℚ).2 hlt_acc) hD).trans_le
          (he_cand p hp)]

private def sideCands (w : Fin 7 → ℚ) (k lo : ℕ) (s : Bool) (len m : ℕ) :
    List (ℚ × List (Bool × ℚ)) :=
  (List.range' len m).flatMap fun l ↦
    (triEnumPartitionsAux w k (lo + l) 7 s).map fun q ↦
      (triBlockErrQ w lo l s + q.1, (s, triBlockMeanQ w lo l) :: q.2)

private theorem entrySpec_dpEvalSide {w : Fin 7 → ℚ} {wZ : Fin 7 → ℤ} {Wden D M : ℕ}
    (hready : DPReady wZ Wden D M) (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ))
    {k : ℕ} (hk : k + 1 ≤ 7) {st : DPTable}
    (hst : ∀ lo' ≤ 7, ∀ s',
      EntrySpec D M k (triEnumPartitionsAux w k lo' 7 s') (dpGet st lo' s'))
    (lo : ℕ) (s : Bool) :
    ∀ len m, 1 ≤ len → lo + len + m ≤ 8 →
      ∀ {cands : List (ℚ × List (Bool × ℚ))} {acc : DPEntry},
        EntrySpec D M (k + 1) cands acc →
        EntrySpec D M (k + 1) (cands ++ sideCands w k lo s len m)
          (dpEvalSide (mkErrZ wZ Wden D) (mkMeanZ wZ M) st lo s len m acc)
  | _, 0, _, _, cands, acc, hacc => by simpa [dpEvalSide, sideCands] using hacc
  | len, m + 1, hlen, htot, cands, acc, hacc => by
    rw [dpEvalSide]
    have hm1 : lo + len ≤ 7 := by omega
    have hblk := hready.2.2.2 ⟨lo, by omega⟩ ⟨len, by omega⟩ hlen hm1
    have hcomb := entrySpec_dpComb (Nat.cast_pos.2 hready.2.1) hk s
      (triBlockErrQ_eq_mkErrZ hready hw hlen hm1 s)
      (triBlockMeanQ_eq_mkMeanZ hready hw hlen hm1)
      (hblk.2.2 s).2.1 (hblk.2.2 s).2.2 (hst (lo + len) hm1 s) hacc
    have hih := entrySpec_dpEvalSide hready hw hk hst lo s (len + 1) m
      (by omega) (by omega) hcomb
    have hsc : sideCands w k lo s len (m + 1) =
        ((triEnumPartitionsAux w k (lo + len) 7 s).map fun q ↦
          (triBlockErrQ w lo len s + q.1, (s, triBlockMeanQ w lo len) :: q.2)) ++
          sideCands w k lo s (len + 1) m := by
      dsimp only [sideCands]
      rw [show List.range' len (m + 1) = len :: List.range' (len + 1) m from rfl,
        List.flatMap_cons]
    rw [hsc, ← List.append_assoc]
    exact hih

private theorem dpGet_dpStep (errZ : ℕ → ℕ → Bool → ℤ) (meanZ : ℕ → ℕ → ℤ)
    (st : DPTable) {lo : ℕ} (hlo : lo ≤ 7) (minSide : Bool) :
    dpGet (dpStep errZ meanZ st) lo minSide = dpEval errZ meanZ st lo minSide := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · cases minSide <;> rfl
  · have : lo = 0 ∨ lo = 1 ∨ lo = 2 ∨ lo = 3 ∨ lo = 4 ∨ lo = 5 ∨ lo = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases minSide <;> rfl

private theorem dpRun_spec {w : Fin 7 → ℚ} {wZ : Fin 7 → ℤ} {Wden D M : ℕ}
    (hready : DPReady wZ Wden D M) (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ)) :
    ∀ k ≤ 7, ∀ lo ≤ 7, ∀ minSide : Bool,
      EntrySpec D M k (triEnumPartitionsAux w k lo 7 minSide)
        (dpGet (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) k) lo minSide)
  | 0, _, lo, hlo, minSide => by
    rw [dpRun, triEnumPartitionsAux_zero]
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · have hget : dpGet dpInit 7 minSide = (0, [[]]) := by cases minSide <;> rfl
      rw [hget]
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨le_rfl, by norm_num [dpDead_def], fun p hp ↦ ?_,
        fun h ↦ by norm_num [dpDead_def] at h,
        fun _ ↦ le_rfl, fun _ ↦ List.cons_ne_nil _ _, fun _ t ht ↦ ?_, fun _ p hp _ ↦ ?_⟩
      · rw [List.mem_singleton.1 hp]; simp
      · rw [List.mem_singleton.1 ht]; simp [scaleTup]
      · rw [List.mem_singleton.1 hp]; exact ⟨[], List.mem_singleton_self _, rfl⟩
    · have hne : (lo == 7) = false := beq_false_of_ne (by omega)
      have hget : dpGet dpInit lo minSide = (dpDead, []) := by
        have : lo = 0 ∨ lo = 1 ∨ lo = 2 ∨ lo = 3 ∨ lo = 4 ∨ lo = 5 ∨ lo = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases minSide <;> rfl
      rw [hne, hget]
      exact entrySpec_empty D M 0
  | k + 1, hk, lo, hlo, minSide => by
    rw [dpRun, dpGet_dpStep _ _ _ hlo minSide, dpEval]
    have hih := dpRun_spec hready hw k (by omega)
    cases minSide
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr0 := entrySpec_dpEvalSide hready hw hk hih lo false 1 (7 - lo)
        le_rfl (by omega) (entrySpec_empty D M (k + 1))
      have hr1 := entrySpec_dpEvalSide hready hw hk hih lo true 1 (7 - lo) le_rfl (by omega) hr0
      refine entrySpec_congr (fun p ↦ ?_) hr1
      rw [triEnumPartitionsAux_succ]
      simp [sideCands]
    · simp only [↓reduceIte]
      have hr1 := entrySpec_dpEvalSide hready hw hk hih lo true 1 (7 - lo)
        le_rfl (by omega) (entrySpec_empty D M (k + 1))
      refine entrySpec_congr (fun p ↦ ?_) hr1
      rw [triEnumPartitionsAux_succ]
      simp [sideCands]

private theorem foldl_min_eq_of_mem_le {α : Type*} (f : α → ℚ) (m : ℚ) :
    ∀ (l : List α) (init : ℚ), m ≤ init → (∀ x ∈ l, m ≤ f x) →
      (m = init ∨ ∃ x ∈ l, f x = m) →
      l.foldl (fun acc x ↦ min acc (f x)) init = m
  | [], init, _, _, Or.inl hm => hm.symm
  | [], _, _, _, Or.inr ⟨_, hx, _⟩ => False.elim (List.not_mem_nil hx)
  | x :: xs, init, hle, hall, hor => by
    rw [List.foldl_cons]
    refine foldl_min_eq_of_mem_le f m xs (min init (f x))
      (le_min hle (hall x List.mem_cons_self))
      (fun y hy ↦ hall y (List.mem_cons_of_mem x hy)) ?_
    rcases hor with rfl | ⟨y, hy, rfl⟩
    · exact Or.inl (min_eq_left (hall x List.mem_cons_self)).symm
    · rcases List.mem_cons.1 hy with rfl | hy'
      · exact Or.inl (min_eq_right hle).symm
      · exact Or.inr ⟨y, hy', rfl⟩

/-- Certifies `triMinErrQ w n = eVal / D` from the `n`th DP table entry. -/
theorem triMinErrQ_eq_of_dp {w : Fin 7 → ℚ} {wZ : Fin 7 → ℤ} {Wden D M n : ℕ}
    (hready : DPReady wZ Wden D M) (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ))
    (hn7 : n ≤ 7) {eVal : ℤ} {tupsVal : List (List (Bool × ℤ))}
    (hdp : (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) n).f0 = (eVal, tupsVal))
    (he : eVal < dpDead) (hne : tupsVal ≠ []) :
    triMinErrQ w n = (eVal : ℚ) / (D : ℚ) := by
  have hspec := dpRun_spec hready hw n hn7 0 (by omega) false
  change EntrySpec D M n (triPartitionsQ w n)
    (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) n).f0 at hspec
  rw [hdp] at hspec
  obtain ⟨t₀, _, htail⟩ := List.exists_cons_of_ne_nil hne
  have hmem0 := hspec.live_sound he t₀ (htail ▸ List.mem_cons_self)
  rw [triMinErrQ_def]
  cases hP : triPartitionsQ w n with
  | nil => simp [hP] at hmem0
  | cons p ps =>
    rw [hP] at hmem0
    refine foldl_min_eq_of_mem_le Prod.fst ((eVal : ℚ) / (D : ℚ)) ps p.1
      (hspec.le_cand p (hP ▸ List.mem_cons_self))
      (fun q hq ↦ hspec.le_cand q (hP ▸ List.mem_cons_of_mem p hq)) ?_
    rcases List.mem_cons.1 hmem0 with h0 | hps
    · exact Or.inl (congrArg Prod.fst h0)
    · exact Or.inr ⟨_, hps, rfl⟩

/-- Certifies strict antitonicity `triMinErrQ w k < triMinErrQ w (k - 1)` for `2 ≤ k ≤ 7`
from the `1..7`-step DP table entries. -/
theorem triMinErrQ_strictAnti_of_dp {w : Fin 7 → ℚ} {wZ : Fin 7 → ℤ} {Wden D M : ℕ}
    (hready : DPReady wZ Wden D M) (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ))
    {e1 e2 e3 e4 e5 e6 e7 : ℤ} {t1 t2 t3 t4 t5 t6 t7 : List (List (Bool × ℤ))}
    (h1 : (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) 1).f0 = (e1, t1))
    (h2 : (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) 2).f0 = (e2, t2))
    (h3 : (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) 3).f0 = (e3, t3))
    (h4 : (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) 4).f0 = (e4, t4))
    (h5 : (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) 5).f0 = (e5, t5))
    (h6 : (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) 6).f0 = (e6, t6))
    (h7 : (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) 7).f0 = (e7, t7))
    (hdead : e1 < dpDead)
    (hlt12 : e2 < e1) (hlt23 : e3 < e2) (hlt34 : e4 < e3)
    (hlt45 : e5 < e4) (hlt56 : e6 < e5) (hlt67 : e7 < e6)
    (hn1 : t1 ≠ []) (hn2 : t2 ≠ []) (hn3 : t3 ≠ []) (hn4 : t4 ≠ [])
    (hn5 : t5 ≠ []) (hn6 : t6 ≠ []) (hn7 : t7 ≠ []) :
    ∀ k ∈ Finset.Icc 2 7, triMinErrQ w k < triMinErrQ w (k - 1) := by
  have hD : (0 : ℚ) < D := Nat.cast_pos.2 hready.2.1
  have hm1 := triMinErrQ_eq_of_dp hready hw (by omega) h1 hdead hn1
  have hm2 := triMinErrQ_eq_of_dp hready hw (by omega) h2 (by omega) hn2
  have hm3 := triMinErrQ_eq_of_dp hready hw (by omega) h3 (by omega) hn3
  have hm4 := triMinErrQ_eq_of_dp hready hw (by omega) h4 (by omega) hn4
  have hm5 := triMinErrQ_eq_of_dp hready hw (by omega) h5 (by omega) hn5
  have hm6 := triMinErrQ_eq_of_dp hready hw (by omega) h6 (by omega) hn6
  have hm7 := triMinErrQ_eq_of_dp hready hw (by omega) h7 (by omega) hn7
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceSub] at *
  · rw [hm2, hm1]; exact div_lt_div_of_pos_right (Int.cast_lt.2 hlt12) hD
  · rw [hm3, hm2]; exact div_lt_div_of_pos_right (Int.cast_lt.2 hlt23) hD
  · rw [hm4, hm3]; exact div_lt_div_of_pos_right (Int.cast_lt.2 hlt34) hD
  · rw [hm5, hm4]; exact div_lt_div_of_pos_right (Int.cast_lt.2 hlt45) hD
  · rw [hm6, hm5]; exact div_lt_div_of_pos_right (Int.cast_lt.2 hlt56) hD
  · rw [hm7, hm6]; exact div_lt_div_of_pos_right (Int.cast_lt.2 hlt67) hD

/-- Certifies `triOptimalSets w n` and its cardinality from the `n`th DP table entry. -/
theorem triOptimalSets_eq_of_dp {w : Fin 7 → ℚ} {wZ : Fin 7 → ℤ} {Wden D M n : ℕ}
    (hready : DPReady wZ Wden D M) (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ))
    (hw_pos : ∀ i, 0 < w i) (hn7 : n ≤ 7)
    {eVal : ℤ} {tupsVal : List (List (Bool × ℤ))}
    (hdp : (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) n).f0 = (eVal, tupsVal))
    (he : eVal < dpDead) (hne : tupsVal ≠ []) (hnodup : tupsVal.Nodup) :
    triOptimalSets w n =
      (tupsVal.map fun t ↦ triOptimalFinsetOfTuple (scaleTup M t)).toFinset ∧
      (triOptimalSets w n).card = tupsVal.length := by
  have hmin := triMinErrQ_eq_of_dp hready hw hn7 hdp he hne
  have hspec := dpRun_spec hready hw n hn7 0 (by omega) false
  change EntrySpec D M n (triPartitionsQ w n)
    (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) n).f0 at hspec
  rw [hdp] at hspec
  have hmem_iff : ∀ ts : List (Bool × ℚ),
      ts ∈ triOptimalTuplesQ w n ↔ ts ∈ tupsVal.map (scaleTup M) := by
    intro ts
    rw [triOptimalTuplesQ_def, List.mem_dedup, List.mem_map]
    simp only [List.mem_filter, beq_iff_eq, Prod.exists]
    constructor
    · rintro ⟨err, ts', ⟨hmem, rfl⟩, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hspec.live_complete he _ (hmin ▸ hmem) rfl
      exact List.mem_map.2 ⟨t, ht, rfl⟩
    · intro hts
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hts
      exact ⟨(eVal : ℚ) / (D : ℚ), scaleTup M t, ⟨hspec.live_sound he t ht, hmin.symm⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [triOptimalSets_def]
    ext β
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨ts, hts, rfl⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ((hmem_iff ts).1 hts)
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨scaleTup M t, (hmem_iff _).2 (List.mem_map.2 ⟨t, ht, rfl⟩), rfl⟩
  · rw [card_triOptimalSets w hw_pos]
    have hnodup_q : (triOptimalTuplesQ w n).Nodup := by
      rw [triOptimalTuplesQ_def]
      exact List.nodup_dedup _
    have hnodup_map : (tupsVal.map (scaleTup M)).Nodup :=
      hnodup.map (scaleTup_injective hready.2.2.1)
    rw [← List.toFinset_card_of_nodup hnodup_q, ← List.length_map (scaleTup M),
      ← List.toFinset_card_of_nodup hnodup_map]
    congr 1
    ext ts
    simp [hmem_iff]

/-- Certifies `constrainedQuantizationError (sevenPointMeasure w) triSet3 n = q` from the `n`th DP
entry. -/
theorem triError_eq_of_dp {w : Fin 7 → ℚ} {wZ : Fin 7 → ℤ} {Wden D M n : ℕ}
    (hready : DPReady wZ Wden D M) (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ))
    (hw_pos : ∀ i, 0 < w i) (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    {eVal : ℤ} {tupsVal : List (List (Bool × ℤ))}
    (hdp : (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) n).f0 = (eVal, tupsVal))
    (he : eVal < dpDead) (hne : tupsVal ≠ []) {q : ℝ}
    (hq : (((eVal : ℚ) / (D : ℚ) : ℚ) : ℝ) = q) :
    constrainedQuantizationError (sevenPointMeasure w) triSet3 n = q := by
  rw [constrainedQuantizationError_triSet3 w hw_pos hn1 hn7,
    triMinErrQ_eq_of_dp hready hw hn7 hdp he hne, hq]

/-- Rational `(x, y / √3)` coordinates of a `(side, integer-scaled mean)` entry with scale `M`. -/
def triSpecPt (M : ℕ) : Bool × ℤ → ℚ × ℚ
  | (false, m) => ((-9 + (m : ℚ) / M) / 4, ((m : ℚ) / M + 3) / 4)
  | (true, m) => ((9 + (m : ℚ) / M) / 4, (3 - (m : ℚ) / M) / 4)

private theorem triPtRat_scale (M : ℕ) (p : Bool × ℤ) :
    triPtRat (p.1, (p.2 : ℚ) / (M : ℚ)) =
      mkPlane ((triSpecPt M p).1 : ℝ) (((triSpecPt M p).2 : ℝ) * Real.sqrt 3) := by
  rcases p with ⟨_ | _, m⟩
  · rw [triPtRat_def, ite_eq_right (Bool.false_ne_true), triLeftPt_def, triSpecPt, mkPlane_eq_iff]
    push_cast
    exact ⟨by ring, by ring⟩
  · rw [triPtRat_def, ite_eq_left rfl, triRightPt_def, triSpecPt, mkPlane_eq_iff]
    push_cast
    exact ⟨by ring, by ring⟩

/-- Rewrites `triOptimalFinsetOfTuple (scaleTup M t)` directly as a `Finset` of `mkPlane` points. -/
theorem triOptimalFinsetOfTuple_scale_eq (M : ℕ) (t : List (Bool × ℤ)) :
    triOptimalFinsetOfTuple (scaleTup M t) =
      (t.map fun p ↦
        if p.1 then mkPlane ((9 + (p.2 : ℝ) / (M : ℝ)) / 4)
          ((3 - (p.2 : ℝ) / (M : ℝ)) / 4 * Real.sqrt 3)
        else mkPlane ((-9 + (p.2 : ℝ) / (M : ℝ)) / 4)
          (((p.2 : ℝ) / (M : ℝ) + 3) / 4 * Real.sqrt 3)).toFinset := by
  rw [triOptimalFinsetOfTuple_def, scaleTup, List.map_map]
  refine congrArg List.toFinset (List.map_congr_left fun p _ ↦ ?_)
  rw [Function.comp_apply, triPtRat_scale]
  rcases p with ⟨_ | _, m⟩
  · simp [triSpecPt]
  · simp [triSpecPt]

/-- Rewrites `triOptimalSets w n` to an explicit `Finset` of codebooks from a certified DP
list. -/
theorem triOptimalSets_eq_explicit_of_dp {w : Fin 7 → ℚ} {wZ : Fin 7 → ℤ} {Wden D M n : ℕ}
    (hready : DPReady wZ Wden D M) (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ))
    (hw_pos : ∀ i, 0 < w i) (hn7 : n ≤ 7)
    {eVal : ℤ} {tupsVal : List (List (Bool × ℤ))}
    (hdp : (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) n).f0 = (eVal, tupsVal))
    (he : eVal < dpDead) (hne : tupsVal ≠ []) (hnodup : tupsVal.Nodup) :
    triOptimalSets w n =
      (tupsVal.map fun t ↦ (t.map fun p ↦
        if p.1 then mkPlane ((9 + (p.2 : ℝ) / (M : ℝ)) / 4)
          ((3 - (p.2 : ℝ) / (M : ℝ)) / 4 * Real.sqrt 3)
        else mkPlane ((-9 + (p.2 : ℝ) / (M : ℝ)) / 4)
          (((p.2 : ℝ) / (M : ℝ) + 3) / 4 * Real.sqrt 3)).toFinset).toFinset := by
  rw [(triOptimalSets_eq_of_dp hready hw hw_pos hn7 hdp he hne hnodup).1]
  exact congrArg List.toFinset
    (List.map_congr_left fun t _ ↦ triOptimalFinsetOfTuple_scale_eq M t)

/-- Characterizes `IsConstrainedOptimalSet (sevenPointMeasure w) triSet3 n β` directly via a
certified DP optimal list `tupsVal`. -/
theorem isConstrainedOptimalSet_triSet3_of_dp {w : Fin 7 → ℚ} {wZ : Fin 7 → ℤ}
    {Wden D M n : ℕ} (hready : DPReady wZ Wden D M)
    (hw : ∀ i, w i = (wZ i : ℚ) / (Wden : ℚ))
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i : Fin 7, w i = 1)
    (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (hanti : ∀ k ∈ Finset.Icc 2 7, triMinErrQ w k < triMinErrQ w (k - 1))
    {eVal : ℤ} {tupsVal : List (List (Bool × ℤ))}
    (hdp : (dpRun (mkErrZ wZ Wden D) (mkMeanZ wZ M) n).f0 = (eVal, tupsVal))
    (he : eVal < dpDead) (hne : tupsVal ≠ []) (hnodup : tupsVal.Nodup)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet (sevenPointMeasure w) triSet3 n β ↔
      β ∈ (tupsVal.map fun t ↦ (t.map fun p ↦
        if p.1 then mkPlane ((9 + (p.2 : ℝ) / (M : ℝ)) / 4)
          ((3 - (p.2 : ℝ) / (M : ℝ)) / 4 * Real.sqrt 3)
        else mkPlane ((-9 + (p.2 : ℝ) / (M : ℝ)) / 4)
          (((p.2 : ℝ) / (M : ℝ) + 3) / 4 * Real.sqrt 3)).toFinset).toFinset := by
  rw [isConstrainedOptimalSet_triSet3_iff w hw_pos hw_sum hn1 hn7
    (fun k hk ↦ hanti k (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1,
      (Finset.mem_Icc.1 hk).2.trans hn7⟩)),
    triOptimalSets_eq_explicit_of_dp hready hw hw_pos hn7 hdp he hne hnodup]

/-! ### 3. Section 3: Uniform 7-point distribution on `{-3..3}` -/

/-- Uniform probability weights `1 / 7` on the 7-point support `{-3, -2, -1, 0, 1, 2, 3}`. -/
def uniformWeights : Fin 7 → ℚ :=
  fun _ ↦ 1 / 7

/-- Definitional equation for `uniformWeights`. -/
theorem uniformWeights_def : uniformWeights = fun _ ↦ 1 / 7 :=
  rfl

@[simp, grind =]
theorem uniformWeights_apply (i : Fin 7) : uniformWeights i = 1 / 7 :=
  rfl

/-- Strict positivity of `uniformWeights`. -/
theorem uniformWeights_pos : ∀ i : Fin 7, 0 < uniformWeights i :=
  fun _ ↦ by norm_num

/-- Total mass `1` of `uniformWeights`. -/
theorem uniformWeights_sum : ∑ i : Fin 7, uniformWeights i = 1 := by
  norm_num

/-- Uniform discrete probability measure on `{-3, -2, -1, 0, 1, 2, 3}` embedded in `ℝ²`. -/
def uniformMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  sevenPointMeasure uniformWeights

/-- Definitional equation for `uniformMeasure`. -/
theorem uniformMeasure_def : uniformMeasure = sevenPointMeasure uniformWeights :=
  rfl

/-- `uniformMeasure` is a probability measure. -/
theorem isProbabilityMeasure_uniformMeasure : IsProbabilityMeasure uniformMeasure := by
  rw [uniformMeasure_def]
  exact isProbabilityMeasure_sevenPointMeasure uniformWeights uniformWeights_pos uniformWeights_sum

private def uWZ : Fin 7 → ℤ := fun _ ↦ 1

private theorem uReady : DPReady uWZ 7 56 2 :=
  dpReady_of_b (by decide)

private def uTab1 : DPTable where
  f0 := (602, [[(false, 0)], [(true, 0)]])
  t0 := (602, [[(true, 0)]])
  f1 := (365, [[(true, 1)]])
  t1 := (365, [[(true, 1)]])
  f2 := (200, [[(true, 2)]])
  t2 := (200, [[(true, 2)]])
  f3 := (94, [[(true, 3)]])
  t3 := (94, [[(true, 3)]])
  f4 := (34, [[(true, 4)]])
  t4 := (34, [[(true, 4)]])
  f5 := (7, [[(true, 5)]])
  t5 := (7, [[(true, 5)]])
  f6 := (0, [[(true, 6)]])
  t6 := (0, [[(true, 6)]])
  f7 := (dpDead, [])
  t7 := (dpDead, [])

private def uTab2 : DPTable where
  f0 := (128, [[(false, -4), (true, 3)], [(false, -3), (true, 4)]])
  t0 := (560, [[(true, -4), (true, 3)], [(true, -3), (true, 4)]])
  f1 := (122, [[(false, -2), (true, 4)]])
  t1 := (338, [[(true, -2), (true, 4)]])
  f2 := (113, [[(false, -1), (true, 4)]])
  t2 := (185, [[(true, -1), (true, 4)], [(true, 0), (true, 5)]])
  f3 := (86, [[(true, 1), (true, 5)]])
  t3 := (86, [[(true, 1), (true, 5)]])
  f4 := (31, [[(true, 2), (true, 5)], [(true, 3), (true, 6)]])
  t4 := (31, [[(true, 2), (true, 5)], [(true, 3), (true, 6)]])
  f5 := (6, [[(true, 4), (true, 6)]])
  t5 := (6, [[(true, 4), (true, 6)]])
  f6 := (dpDead, [])
  t6 := (dpDead, [])
  f7 := (dpDead, [])
  t7 := (dpDead, [])

private def uTab3 : DPTable where
  f0 := (120, [[(false, -5), (false, -1), (true, 4)], [(false, -4), (true, 1), (true, 5)]])
  t0 := (552,
        [[(true, -5), (true, -1), (true, 4)],
         [(true, -5), (true, 0), (true, 5)],
         [(true, -4), (true, 1), (true, 5)]])
  f1 := (117, [[(false, -3), (true, 1), (true, 5)]])
  t1 := (333, [[(true, -3), (true, 1), (true, 5)]])
  f2 := (110,
        [[(false, -2), (true, 1), (true, 5)],
         [(false, -1), (true, 2), (true, 5)],
         [(false, -1), (true, 3), (true, 6)]])
  t2 := (182,
        [[(true, -2), (true, 1), (true, 5)],
         [(true, -1), (true, 2), (true, 5)],
         [(true, -1), (true, 3), (true, 6)]])
  f3 := (85,
        [[(false, 0), (true, 2), (true, 5)],
         [(false, 0), (true, 3), (true, 6)],
         [(true, 0), (true, 2), (true, 5)],
         [(true, 0), (true, 3), (true, 6)],
         [(true, 1), (true, 4), (true, 6)]])
  t3 := (85,
        [[(true, 0), (true, 2), (true, 5)],
         [(true, 0), (true, 3), (true, 6)],
         [(true, 1), (true, 4), (true, 6)]])
  f4 := (30, [[(true, 2), (true, 4), (true, 6)]])
  t4 := (30, [[(true, 2), (true, 4), (true, 6)]])
  f5 := (dpDead, [])
  t5 := (dpDead, [])
  f6 := (dpDead, [])
  t6 := (dpDead, [])
  f7 := (dpDead, [])
  t7 := (dpDead, [])

private def uTab4 : DPTable where
  f0 := (117,
        [[(false, -6), (false, -3), (true, 1), (true, 5)],
         [(false, -5), (false, -2), (true, 1), (true, 5)],
         [(false, -5), (false, -1), (true, 2), (true, 5)],
         [(false, -5), (false, -1), (true, 3), (true, 6)]])
  t0 := (549,
        [[(true, -6), (true, -3), (true, 1), (true, 5)],
         [(true, -5), (true, -2), (true, 1), (true, 5)],
         [(true, -5), (true, -1), (true, 2), (true, 5)],
         [(true, -5), (true, -1), (true, 3), (true, 6)]])
  f1 := (116,
        [[(false, -4), (false, -2), (true, 1), (true, 5)],
         [(false, -4), (false, -1), (true, 2), (true, 5)],
         [(false, -4), (false, -1), (true, 3), (true, 6)],
         [(false, -3), (false, 0), (true, 2), (true, 5)],
         [(false, -3), (false, 0), (true, 3), (true, 6)],
         [(false, -3), (true, 0), (true, 2), (true, 5)],
         [(false, -3), (true, 0), (true, 3), (true, 6)],
         [(false, -3), (true, 1), (true, 4), (true, 6)]])
  t1 := (332,
        [[(true, -4), (true, -2), (true, 1), (true, 5)],
         [(true, -4), (true, -1), (true, 2), (true, 5)],
         [(true, -4), (true, -1), (true, 3), (true, 6)],
         [(true, -3), (true, 0), (true, 2), (true, 5)],
         [(true, -3), (true, 0), (true, 3), (true, 6)],
         [(true, -3), (true, 1), (true, 4), (true, 6)]])
  f2 := (109,
        [[(false, -2), (false, 0), (true, 2), (true, 5)],
         [(false, -2), (false, 0), (true, 3), (true, 6)],
         [(false, -2), (true, 0), (true, 2), (true, 5)],
         [(false, -2), (true, 0), (true, 3), (true, 6)],
         [(false, -2), (true, 1), (true, 4), (true, 6)],
         [(false, -1), (true, 2), (true, 4), (true, 6)]])
  t2 := (181,
        [[(true, -2), (true, 0), (true, 2), (true, 5)],
         [(true, -2), (true, 0), (true, 3), (true, 6)],
         [(true, -2), (true, 1), (true, 4), (true, 6)],
         [(true, -1), (true, 2), (true, 4), (true, 6)]])
  f3 := (84,
        [[(false, 0), (true, 2), (true, 4), (true, 6)],
         [(true, 0), (true, 2), (true, 4), (true, 6)]])
  t3 := (84, [[(true, 0), (true, 2), (true, 4), (true, 6)]])
  f4 := (dpDead, [])
  t4 := (dpDead, [])
  f5 := (dpDead, [])
  t5 := (dpDead, [])
  f6 := (dpDead, [])
  t6 := (dpDead, [])
  f7 := (dpDead, [])
  t7 := (dpDead, [])

private def uTab5 : DPTable where
  f0 := (116,
        [[(false, -6), (false, -4), (false, -2), (true, 1), (true, 5)],
         [(false, -6), (false, -4), (false, -1), (true, 2), (true, 5)],
         [(false, -6), (false, -4), (false, -1), (true, 3), (true, 6)],
         [(false, -6), (false, -3), (false, 0), (true, 2), (true, 5)],
         [(false, -6), (false, -3), (false, 0), (true, 3), (true, 6)],
         [(false, -6), (false, -3), (true, 0), (true, 2), (true, 5)],
         [(false, -6), (false, -3), (true, 0), (true, 3), (true, 6)],
         [(false, -6), (false, -3), (true, 1), (true, 4), (true, 6)],
         [(false, -5), (false, -2), (false, 0), (true, 2), (true, 5)],
         [(false, -5), (false, -2), (false, 0), (true, 3), (true, 6)],
         [(false, -5), (false, -2), (true, 0), (true, 2), (true, 5)],
         [(false, -5), (false, -2), (true, 0), (true, 3), (true, 6)],
         [(false, -5), (false, -2), (true, 1), (true, 4), (true, 6)],
         [(false, -5), (false, -1), (true, 2), (true, 4), (true, 6)]])
  t0 := (548,
        [[(true, -6), (true, -4), (true, -2), (true, 1), (true, 5)],
         [(true, -6), (true, -4), (true, -1), (true, 2), (true, 5)],
         [(true, -6), (true, -4), (true, -1), (true, 3), (true, 6)],
         [(true, -6), (true, -3), (true, 0), (true, 2), (true, 5)],
         [(true, -6), (true, -3), (true, 0), (true, 3), (true, 6)],
         [(true, -6), (true, -3), (true, 1), (true, 4), (true, 6)],
         [(true, -5), (true, -2), (true, 0), (true, 2), (true, 5)],
         [(true, -5), (true, -2), (true, 0), (true, 3), (true, 6)],
         [(true, -5), (true, -2), (true, 1), (true, 4), (true, 6)],
         [(true, -5), (true, -1), (true, 2), (true, 4), (true, 6)]])
  f1 := (115,
        [[(false, -4), (false, -2), (false, 0), (true, 2), (true, 5)],
         [(false, -4), (false, -2), (false, 0), (true, 3), (true, 6)],
         [(false, -4), (false, -2), (true, 0), (true, 2), (true, 5)],
         [(false, -4), (false, -2), (true, 0), (true, 3), (true, 6)],
         [(false, -4), (false, -2), (true, 1), (true, 4), (true, 6)],
         [(false, -4), (false, -1), (true, 2), (true, 4), (true, 6)],
         [(false, -3), (false, 0), (true, 2), (true, 4), (true, 6)],
         [(false, -3), (true, 0), (true, 2), (true, 4), (true, 6)]])
  t1 := (331,
        [[(true, -4), (true, -2), (true, 0), (true, 2), (true, 5)],
         [(true, -4), (true, -2), (true, 0), (true, 3), (true, 6)],
         [(true, -4), (true, -2), (true, 1), (true, 4), (true, 6)],
         [(true, -4), (true, -1), (true, 2), (true, 4), (true, 6)],
         [(true, -3), (true, 0), (true, 2), (true, 4), (true, 6)]])
  f2 := (108,
        [[(false, -2), (false, 0), (true, 2), (true, 4), (true, 6)],
         [(false, -2), (true, 0), (true, 2), (true, 4), (true, 6)]])
  t2 := (180, [[(true, -2), (true, 0), (true, 2), (true, 4), (true, 6)]])
  f3 := (dpDead, [])
  t3 := (dpDead, [])
  f4 := (dpDead, [])
  t4 := (dpDead, [])
  f5 := (dpDead, [])
  t5 := (dpDead, [])
  f6 := (dpDead, [])
  t6 := (dpDead, [])
  f7 := (dpDead, [])
  t7 := (dpDead, [])

private def uTab6 : DPTable where
  f0 := (115,
        [[(false, -6), (false, -4), (false, -2), (false, 0), (true, 2), (true, 5)],
         [(false, -6), (false, -4), (false, -2), (false, 0), (true, 3), (true, 6)],
         [(false, -6), (false, -4), (false, -2), (true, 0), (true, 2), (true, 5)],
         [(false, -6), (false, -4), (false, -2), (true, 0), (true, 3), (true, 6)],
         [(false, -6), (false, -4), (false, -2), (true, 1), (true, 4), (true, 6)],
         [(false, -6), (false, -4), (false, -1), (true, 2), (true, 4), (true, 6)],
         [(false, -6), (false, -3), (false, 0), (true, 2), (true, 4), (true, 6)],
         [(false, -6), (false, -3), (true, 0), (true, 2), (true, 4), (true, 6)],
         [(false, -5), (false, -2), (false, 0), (true, 2), (true, 4), (true, 6)],
         [(false, -5), (false, -2), (true, 0), (true, 2), (true, 4), (true, 6)]])
  t0 := (547,
        [[(true, -6), (true, -4), (true, -2), (true, 0), (true, 2), (true, 5)],
         [(true, -6), (true, -4), (true, -2), (true, 0), (true, 3), (true, 6)],
         [(true, -6), (true, -4), (true, -2), (true, 1), (true, 4), (true, 6)],
         [(true, -6), (true, -4), (true, -1), (true, 2), (true, 4), (true, 6)],
         [(true, -6), (true, -3), (true, 0), (true, 2), (true, 4), (true, 6)],
         [(true, -5), (true, -2), (true, 0), (true, 2), (true, 4), (true, 6)]])
  f1 := (114,
        [[(false, -4), (false, -2), (false, 0), (true, 2), (true, 4), (true, 6)],
         [(false, -4), (false, -2), (true, 0), (true, 2), (true, 4), (true, 6)]])
  t1 := (330, [[(true, -4), (true, -2), (true, 0), (true, 2), (true, 4), (true, 6)]])
  f2 := (dpDead, [])
  t2 := (dpDead, [])
  f3 := (dpDead, [])
  t3 := (dpDead, [])
  f4 := (dpDead, [])
  t4 := (dpDead, [])
  f5 := (dpDead, [])
  t5 := (dpDead, [])
  f6 := (dpDead, [])
  t6 := (dpDead, [])
  f7 := (dpDead, [])
  t7 := (dpDead, [])

private theorem u_step1 : dpStep (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) dpInit = uTab1 := by
  decide

private theorem u_step2 : dpStep (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) uTab1 = uTab2 := by
  decide

private theorem u_step3 : dpStep (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) uTab2 = uTab3 := by
  decide

private theorem u_step4 : dpStep (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) uTab3 = uTab4 := by
  decide

private theorem u_step5 : dpStep (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) uTab4 = uTab5 := by
  decide

private theorem u_step6 : dpStep (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) uTab5 = uTab6 := by
  decide

private theorem u_run1 : dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 1 = uTab1 := by
  rw [dpRun_succ, dpRun_zero, u_step1]

private theorem u_run2 : dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 2 = uTab2 := by
  rw [dpRun_succ, u_run1, u_step2]

private theorem u_run3 : dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 3 = uTab3 := by
  rw [dpRun_succ, u_run2, u_step3]

private theorem u_run4 : dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 4 = uTab4 := by
  rw [dpRun_succ, u_run3, u_step4]

private theorem u_run5 : dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 5 = uTab5 := by
  rw [dpRun_succ, u_run4, u_step5]

private theorem u_run6 : dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 6 = uTab6 := by
  rw [dpRun_succ, u_run5, u_step6]

private theorem uniform_hw (i : Fin 7) : uniformWeights i = (uWZ i : ℚ) / (7 : ℕ) := by
  simp [uniformWeights_apply, uWZ]

private theorem uniform_moment1Q : moment1Q uniformWeights = 0 := by
  rw [moment1Q_def, Fin.sum_univ_seven]
  norm_num [sevenPointXQ_def, uniformWeights_apply]

private theorem uniform_moment2Q : moment2Q uniformWeights = 4 := by
  rw [moment2Q_def, Fin.sum_univ_seven]
  norm_num [sevenPointXQ_def, uniformWeights_apply]

private theorem uniform_posMomentQ : posMomentQ uniformWeights = 6 / 7 := by
  rw [posMomentQ_def, Finset.sum_filter, Fin.sum_univ_seven]
  norm_num [sevenPointXQ_def, uniformWeights_apply]

private theorem uniform_negMomentQ : negMomentQ uniformWeights = 6 / 7 := by
  rw [negMomentQ_def, Finset.sum_filter, Fin.sum_univ_seven]
  norm_num [sevenPointXQ_def, uniformWeights_apply]

private theorem uniformSemicircle_singleton_err {b : EuclideanSpace ℝ (Fin 2)}
    (hb : b ∈ semicircleSet 0 3) :
    distortionError uniformMeasure ({b} : Finset (EuclideanSpace ℝ (Fin 2))) = 13 := by
  rw [uniformMeasure_def, distortionError_sevenPointMeasure_semicircle_singleton
    uniformWeights uniformWeights_pos uniformWeights_sum hb, uniform_moment1Q, uniform_moment2Q]
  norm_num

/-- First constrained quantization error `Q_1(uniformMeasure; semicircleSet 0 3) = 13`. -/
theorem uniformSemicircle_error_one :
    constrainedQuantizationError uniformMeasure (semicircleSet 0 3) 1 = 13 := by
  have hb0 : mkPlane 3 0 ∈ semicircleSet 0 3 := by rw [mem_semicircleSet_iff]; simp
  refine le_antisymm
    ((constrainedQuantizationError_le (by simp [hb0]) (by simp) le_rfl).trans_eq
      (uniformSemicircle_singleton_err hb0)) ?_
  refine le_constrainedQuantizationError ⟨mkPlane 3 0, hb0⟩ le_rfl fun β hsub h1 hle ↦ ?_
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 (by omega : β.card = 1)
  exact (uniformSemicircle_singleton_err (hsub (Finset.mem_singleton_self b))).ge

/-- Every singleton `{b}` on `semicircleSet 0 3` is a constrained optimal `1`-point set for
`uniformMeasure`. -/
theorem uniformSemicircle_opt_one (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet uniformMeasure (semicircleSet 0 3) 1 β ↔
      ∃ b ∈ semicircleSet 0 3, β = {b} := by
  have := isProbabilityMeasure_uniformMeasure
  constructor
  · rintro ⟨hsub, _, hcard, _⟩
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hcard
    exact ⟨b, hsub (Finset.mem_singleton_self b), rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact isConstrainedOptimalSet_singleton hb
      ((uniformSemicircle_singleton_err hb).trans uniformSemicircle_error_one.symm)

/-- Second constrained quantization error `Q_2(uniformMeasure; semicircleSet 0 3) = 19 / 7`. -/
theorem uniformSemicircle_error_two :
    constrainedQuantizationError uniformMeasure (semicircleSet 0 3) 2 = 19 / 7 := by
  rw [uniformMeasure_def, constrainedQuantizationError_sevenPointMeasure_semicircle_two
    uniformWeights uniformWeights_pos uniformWeights_sum
    (by rw [uniform_posMomentQ]; norm_num) (by rw [uniform_negMomentQ]; norm_num),
    uniform_moment2Q, uniform_posMomentQ, uniform_negMomentQ]
  norm_num

/-- Unique constrained optimal `2`-point set `{(-3, 0), (3, 0)}` for `uniformMeasure` on
`semicircleSet 0 3`. -/
theorem uniformSemicircle_opt_two (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet uniformMeasure (semicircleSet 0 3) 2 β ↔
      β = {mkPlane (-3) 0, mkPlane 3 0} := by
  rw [uniformMeasure_def]
  exact isConstrainedOptimalSet_sevenPointMeasure_semicircle_two
    uniformWeights uniformWeights_pos uniformWeights_sum
    (by rw [uniform_posMomentQ]; norm_num) (by rw [uniform_negMomentQ]; norm_num) β

/-- Non-existence of constrained optimal `n`-point sets for `uniformMeasure` on `semicircleSet 0 3`
when `n ≥ 3`. -/
theorem uniformSemicircle_not_opt_ge3 {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ β : Finset (EuclideanSpace ℝ (Fin 2)),
      IsConstrainedOptimalSet uniformMeasure (semicircleSet 0 3) n β := by
  rw [uniformMeasure_def]
  exact not_exists_isConstrainedOptimalSet_sevenPointMeasure_semicircle_ge3 uniformWeights hn

private theorem uniform_dp1 :
    (dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 1).f0 = (602, [[(false, 0)], [(true, 0)]]) := by
  rw [u_run1]; rfl

private theorem uniform_dp2 :
    (dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 2).f0 =
      (128, [[(false, -4), (true, 3)], [(false, -3), (true, 4)]]) := by
  rw [u_run2]; rfl

private theorem uniform_dp3 :
    (dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 3).f0 =
      (120, [[(false, -5), (false, -1), (true, 4)], [(false, -4), (true, 1), (true, 5)]]) := by
  rw [u_run3]; rfl

private theorem uniform_dp4 :
    (dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 4).f0 =
      (117, [[(false, -6), (false, -3), (true, 1), (true, 5)],
             [(false, -5), (false, -2), (true, 1), (true, 5)],
             [(false, -5), (false, -1), (true, 2), (true, 5)],
             [(false, -5), (false, -1), (true, 3), (true, 6)]]) := by rw [u_run4]; rfl

private theorem uniform_dp5 :
    (dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 5).f0 =
      (116, [[(false, -6), (false, -4), (false, -2), (true, 1), (true, 5)],
             [(false, -6), (false, -4), (false, -1), (true, 2), (true, 5)],
             [(false, -6), (false, -4), (false, -1), (true, 3), (true, 6)],
             [(false, -6), (false, -3), (false, 0), (true, 2), (true, 5)],
             [(false, -6), (false, -3), (false, 0), (true, 3), (true, 6)],
             [(false, -6), (false, -3), (true, 0), (true, 2), (true, 5)],
             [(false, -6), (false, -3), (true, 0), (true, 3), (true, 6)],
             [(false, -6), (false, -3), (true, 1), (true, 4), (true, 6)],
             [(false, -5), (false, -2), (false, 0), (true, 2), (true, 5)],
             [(false, -5), (false, -2), (false, 0), (true, 3), (true, 6)],
             [(false, -5), (false, -2), (true, 0), (true, 2), (true, 5)],
             [(false, -5), (false, -2), (true, 0), (true, 3), (true, 6)],
             [(false, -5), (false, -2), (true, 1), (true, 4), (true, 6)],
             [(false, -5), (false, -1), (true, 2), (true, 4), (true, 6)]]) := by rw [u_run5]; rfl

private theorem uniform_dp6 :
    (dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 6).f0 =
      (115, [[(false, -6), (false, -4), (false, -2), (false, 0), (true, 2), (true, 5)],
             [(false, -6), (false, -4), (false, -2), (false, 0), (true, 3), (true, 6)],
             [(false, -6), (false, -4), (false, -2), (true, 0), (true, 2), (true, 5)],
             [(false, -6), (false, -4), (false, -2), (true, 0), (true, 3), (true, 6)],
             [(false, -6), (false, -4), (false, -2), (true, 1), (true, 4), (true, 6)],
             [(false, -6), (false, -4), (false, -1), (true, 2), (true, 4), (true, 6)],
             [(false, -6), (false, -3), (false, 0), (true, 2), (true, 4), (true, 6)],
             [(false, -6), (false, -3), (true, 0), (true, 2), (true, 4), (true, 6)],
             [(false, -5), (false, -2), (false, 0), (true, 2), (true, 4), (true, 6)],
             [(false, -5), (false, -2), (true, 0), (true, 2), (true, 4), (true, 6)]]) := by
  rw [u_run6]; rfl

private theorem uniform_dp7 :
    (dpRun (mkErrZ uWZ 7 56) (mkMeanZ uWZ 2) 7).f0 =
      (114,
        [[(false, -6), (false, -4), (false, -2), (false, 0), (true, 2), (true, 4), (true, 6)],
         [(false, -6), (false, -4), (false, -2), (true, 0), (true, 2), (true, 4), (true, 6)]]) := by
  rw [dpRun_succ, u_run6]; decide

/-- Strict decrease of `triMinErrQ uniformWeights` for `2 ≤ k ≤ 7`. -/
theorem uniform_hanti :
    ∀ k ∈ Finset.Icc 2 7, triMinErrQ uniformWeights k < triMinErrQ uniformWeights (k - 1) :=
  triMinErrQ_strictAnti_of_dp uReady uniform_hw uniform_dp1 uniform_dp2 uniform_dp3 uniform_dp4
    uniform_dp5 uniform_dp6 uniform_dp7 (lt_dpDead_of_lt (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Equivalence between `IsConstrainedOptimalSet uniformMeasure triSet3 n` and membership in
`triOptimalSets uniformWeights n` for `1 ≤ n ≤ 7`. -/
theorem uniformTri_opt_iff {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet uniformMeasure triSet3 n β ↔ β ∈ triOptimalSets uniformWeights n := by
  rw [uniformMeasure_def]
  exact isConstrainedOptimalSet_triSet3_iff uniformWeights uniformWeights_pos uniformWeights_sum
    hn1 hn7 (fun k hk ↦ uniform_hanti k
      (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, (Finset.mem_Icc.1 hk).2.trans hn7⟩)) β

private theorem ncard_uniformTri_opt {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet uniformMeasure triSet3 n β}.ncard =
      (triOptimalSets uniformWeights n).card := by
  have heq : {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet uniformMeasure triSet3 n β} =
      (triOptimalSets uniformWeights n : Set (Finset (EuclideanSpace ℝ (Fin 2)))) := by
    ext β; exact uniformTri_opt_iff hn1 hn7 β
  rw [heq, Set.ncard_coe_finset]

/-- First constrained quantization error `Q_1(uniformMeasure; triSet3) = 43 / 4`. -/
theorem uniformTri_error_one :
    constrainedQuantizationError uniformMeasure triSet3 1 = 43 / 4 :=
  triError_eq_of_dp uReady uniform_hw uniformWeights_pos le_rfl (by omega)
    uniform_dp1 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Constrained optimal `1`-point sets for `uniformMeasure` on `triSet3`. -/
theorem uniformTri_opt_one (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet uniformMeasure triSet3 1 β ↔
      β = {mkPlane (-9 / 4) (3 * Real.sqrt 3 / 4)} ∨
        β = {mkPlane (9 / 4) (3 * Real.sqrt 3 / 4)} := by
  rw [uniformMeasure_def, isConstrainedOptimalSet_triSet3_of_dp uReady uniform_hw
    uniformWeights_pos uniformWeights_sum le_rfl (by omega) uniform_hanti
    uniform_dp1 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_insert, Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Second constrained quantization error `Q_2(uniformMeasure; triSet3) = 16 / 7`. -/
theorem uniformTri_error_two :
    constrainedQuantizationError uniformMeasure triSet3 2 = 16 / 7 :=
  triError_eq_of_dp uReady uniform_hw uniformWeights_pos (by omega) (by omega)
    uniform_dp2 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Constrained optimal `2`-point sets for `uniformMeasure` on `triSet3`. -/
theorem uniformTri_opt_two (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet uniformMeasure triSet3 2 β ↔
      β = {mkPlane (-11 / 4) (Real.sqrt 3 / 4), mkPlane (21 / 8) (3 * Real.sqrt 3 / 8)} ∨
        β = {mkPlane (-21 / 8) (3 * Real.sqrt 3 / 8), mkPlane (11 / 4) (Real.sqrt 3 / 4)} := by
  rw [uniformMeasure_def, isConstrainedOptimalSet_triSet3_of_dp uReady uniform_hw
    uniformWeights_pos uniformWeights_sum (by omega) (by omega) uniform_hanti
    uniform_dp2 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_insert, Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Third constrained quantization error `Q_3(uniformMeasure; triSet3) = 15 / 7`. -/
theorem uniformTri_error_three :
    constrainedQuantizationError uniformMeasure triSet3 3 = 15 / 7 :=
  triError_eq_of_dp uReady uniform_hw uniformWeights_pos (by omega) (by omega)
    uniform_dp3 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Constrained optimal `3`-point sets for `uniformMeasure` on `triSet3`. -/
theorem uniformTri_opt_three (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet uniformMeasure triSet3 3 β ↔
      β = {mkPlane (-23 / 8) (Real.sqrt 3 / 8), mkPlane (-19 / 8) (5 * Real.sqrt 3 / 8),
           mkPlane (11 / 4) (Real.sqrt 3 / 4)} ∨
        β = {mkPlane (-11 / 4) (Real.sqrt 3 / 4), mkPlane (19 / 8) (5 * Real.sqrt 3 / 8),
             mkPlane (23 / 8) (Real.sqrt 3 / 8)} := by
  rw [uniformMeasure_def, isConstrainedOptimalSet_triSet3_of_dp uReady uniform_hw
    uniformWeights_pos uniformWeights_sum (by omega) (by omega) uniform_hanti
    uniform_dp3 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_insert, Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Fourth constrained quantization error `Q_4(uniformMeasure; triSet3) = 117 / 56`. -/
theorem uniformTri_error_four :
    constrainedQuantizationError uniformMeasure triSet3 4 = 117 / 56 :=
  triError_eq_of_dp uReady uniform_hw uniformWeights_pos (by omega) (by omega)
    uniform_dp4 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Exact count `4` of distinct constrained optimal `4`-point sets for `uniformMeasure` on
`triSet3`. -/
theorem uniformTri_card_four :
    {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet uniformMeasure triSet3 4 β}.ncard = 4 := by
  rw [ncard_uniformTri_opt (by omega) (by omega)]
  exact (triOptimalSets_eq_of_dp uReady uniform_hw uniformWeights_pos
    (by omega) uniform_dp4 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)).2

/-- Explicit constrained optimal `4`-point set for `uniformMeasure` on `triSet3`. -/
theorem uniformTri_opt_four_mem :
    IsConstrainedOptimalSet uniformMeasure triSet3 4
      {mkPlane (-3) 0, mkPlane (-21 / 8) (3 * Real.sqrt 3 / 8),
       mkPlane (19 / 8) (5 * Real.sqrt 3 / 8), mkPlane (23 / 8) (Real.sqrt 3 / 8)} := by
  rw [uniformTri_opt_iff (by omega) (by omega),
    triOptimalSets_eq_explicit_of_dp uReady uniform_hw uniformWeights_pos
      (by omega) uniform_dp4 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide),
    List.mem_toFinset]
  refine List.mem_map.2 ⟨[(false, -6), (false, -3), (true, 1), (true, 5)], by decide, ?_⟩
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Fifth constrained quantization error `Q_5(uniformMeasure; triSet3) = 29 / 14`. -/
theorem uniformTri_error_five :
    constrainedQuantizationError uniformMeasure triSet3 5 = 29 / 14 :=
  triError_eq_of_dp uReady uniform_hw uniformWeights_pos (by omega) (by omega)
    uniform_dp5 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Exact count `14` (and disproof of `7`) of distinct constrained optimal `5`-point sets for
`uniformMeasure` on `triSet3`. -/
theorem uniformTri_card_five :
    {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet uniformMeasure triSet3 5 β}.ncard = 14 ∧
    {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet uniformMeasure triSet3 5 β}.ncard ≠ 7 := by
  rw [ncard_uniformTri_opt (by omega) (by omega)]
  have hc := (triOptimalSets_eq_of_dp uReady uniform_hw uniformWeights_pos
    (by omega) uniform_dp5 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)).2
  exact ⟨hc, by rw [hc]; decide⟩

/-- Explicit constrained optimal `5`-point set for `uniformMeasure` on `triSet3`. -/
theorem uniformTri_opt_five_mem :
    IsConstrainedOptimalSet uniformMeasure triSet3 5
      {mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
       mkPlane (-5 / 2) (Real.sqrt 3 / 2), mkPlane (19 / 8) (5 * Real.sqrt 3 / 8),
       mkPlane (23 / 8) (Real.sqrt 3 / 8)} := by
  rw [uniformTri_opt_iff (by omega) (by omega),
    triOptimalSets_eq_explicit_of_dp uReady uniform_hw uniformWeights_pos
      (by omega) uniform_dp5 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide),
    List.mem_toFinset]
  refine List.mem_map.2
    ⟨[(false, -6), (false, -4), (false, -2), (true, 1), (true, 5)], by decide, ?_⟩
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Sixth constrained quantization error `Q_6(uniformMeasure; triSet3) = 115 / 56`. -/
theorem uniformTri_error_six :
    constrainedQuantizationError uniformMeasure triSet3 6 = 115 / 56 :=
  triError_eq_of_dp uReady uniform_hw uniformWeights_pos (by omega) (by omega)
    uniform_dp6 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Exact count `10` (and disproof of `6`) of distinct constrained optimal `6`-point sets for
`uniformMeasure` on `triSet3`. -/
theorem uniformTri_card_six :
    {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet uniformMeasure triSet3 6 β}.ncard = 10 ∧
    {β : Finset (EuclideanSpace ℝ (Fin 2)) |
      IsConstrainedOptimalSet uniformMeasure triSet3 6 β}.ncard ≠ 6 := by
  rw [ncard_uniformTri_opt (by omega) (by omega)]
  have hc := (triOptimalSets_eq_of_dp uReady uniform_hw uniformWeights_pos
    (by omega) uniform_dp6 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)).2
  exact ⟨hc, by rw [hc]; decide⟩

/-- Explicit constrained optimal `6`-point set for `uniformMeasure` on `triSet3`. -/
theorem uniformTri_opt_six_mem :
    IsConstrainedOptimalSet uniformMeasure triSet3 6
      {mkPlane (-23 / 8) (Real.sqrt 3 / 8), mkPlane (-5 / 2) (Real.sqrt 3 / 2),
       mkPlane (-9 / 4) (3 * Real.sqrt 3 / 4), mkPlane (5 / 2) (Real.sqrt 3 / 2),
       mkPlane (11 / 4) (Real.sqrt 3 / 4), mkPlane 3 0} := by
  rw [uniformTri_opt_iff (by omega) (by omega),
    triOptimalSets_eq_explicit_of_dp uReady uniform_hw uniformWeights_pos
      (by omega) uniform_dp6 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide),
    List.mem_toFinset]
  refine List.mem_map.2
    ⟨[(false, -5), (false, -2), (false, 0), (true, 2), (true, 4), (true, 6)], by decide, ?_⟩
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Seventh constrained quantization error `Q_7(uniformMeasure; triSet3) = 57 / 28`. -/
theorem uniformTri_error_seven :
    constrainedQuantizationError uniformMeasure triSet3 7 = 57 / 28 :=
  triError_eq_of_dp uReady uniform_hw uniformWeights_pos (by omega) (by omega)
    uniform_dp7 (lt_dpDead_of_lt (by norm_num)) (by simp) (by norm_num)

/-- Constrained optimal `7`-point sets for `uniformMeasure` on `triSet3`. -/
theorem uniformTri_opt_seven (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet uniformMeasure triSet3 7 β ↔
      β = {mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
           mkPlane (-5 / 2) (Real.sqrt 3 / 2), mkPlane (-9 / 4) (3 * Real.sqrt 3 / 4),
           mkPlane (5 / 2) (Real.sqrt 3 / 2), mkPlane (11 / 4) (Real.sqrt 3 / 4), mkPlane 3 0} ∨
        β = {mkPlane (-3) 0, mkPlane (-11 / 4) (Real.sqrt 3 / 4),
             mkPlane (-5 / 2) (Real.sqrt 3 / 2), mkPlane (9 / 4) (3 * Real.sqrt 3 / 4),
             mkPlane (5 / 2) (Real.sqrt 3 / 2), mkPlane (11 / 4) (Real.sqrt 3 / 4),
             mkPlane 3 0} := by
  rw [uniformMeasure_def, isConstrainedOptimalSet_triSet3_of_dp uReady uniform_hw
    uniformWeights_pos uniformWeights_sum (by omega) (by omega) uniform_hanti
    uniform_dp7 (lt_dpDead_of_lt (by norm_num)) (by simp) (by decide)]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_insert, Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte]
  norm_num; ring_nf

/-- Non-existence of constrained optimal `n`-point sets for `uniformMeasure` on `triSet3` when
`n ≥ 8`. -/
theorem uniformTri_not_opt_ge8 {n : ℕ} (hn : 8 ≤ n) :
    ¬ ∃ β : Finset (EuclideanSpace ℝ (Fin 2)),
      IsConstrainedOptimalSet uniformMeasure triSet3 n β := by
  rw [uniformMeasure_def]
  exact not_exists_isConstrainedOptimalSet_sevenPointMeasure_ge8 uniformWeights triSet3 hn

end

end Papers.arxiv_2507_07923
