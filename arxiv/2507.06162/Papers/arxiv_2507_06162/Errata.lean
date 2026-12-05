module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns,
   "Shifting Zeckendorf and Chung-Graham representations", arXiv:2507.06162 (v1),
   https://arxiv.org/abs/2507.06162v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06162.Defs

import Mathlib.Tactic.Linarith

/-!
# Source Discrepancies and Sharp Repaired Statements for `arXiv:2507.06162v1`

This module formalizes counterexamples and repaired statements for the compiled-source
discrepancies and boundary conventions in Rob Burns,
*"Shifting Zeckendorf and Chung-Graham representations"* (`arXiv:2507.06162v1`, `FCG.tex`):

1. **Zero omission in `U_k`** (`FCG.tex` line 448 vs. lines 450, 462, 489, 518):
   Defining $U_k = \bigcup_{i \ge k+2} A_i$ (`zeckendorfZeroPrefixPos k`) omits `0`, since every
   minimal-index class $A_i$ contains only positive integers. However, `0` lies in the right-hand
   side of Lemma `\label{bklem}` at `n = 1`, and omitting `0` makes the decomposition steps at
   lines 489 and 518 fail at `1`. Including `0` (`zeckendorfZeroPrefix k`) repairs
   `\label{bklem}` cleanly for all `1 ≤ k`.
2. **Formula mismatch for OEIS A276885** (`FCG.tex` line 640 vs. `\label{feunion}` line 645):
   Line 640 states `${\tt sc}(n) = 2 \lfloor n/\phi \rfloor + n + 1$`, whereas line 650 defines
   `sc` via `phinlsd` (`2 \lfloor n \phi \rfloor + n + 1`). With `2 \lfloor n/\phi \rfloor + n + 1`,
   `n = 1` produces `2 ∉ F_{even}` (and `2 ∈ B_2`) while `4 ∈ F_{even} ∩ B_2` is omitted.
3. **Zero boundary in Lemma `\label{fibcgsh}`**:
   At `n = 0`, `cgDoubleShift 0 = 0 = fibSuccShift (fibSuccShift 0)`, while `0` belongs to
   neither `zeckendorfFibEven` nor `zeckendorfFibOdd`.

## Main declarations

* `erratum_bklem_zero_counterexample`: `0` lies in the `n ≥ 1` Beatty–Fibonacci family of
  line 462 for every `1 ≤ k`, but `0 ∉ zeckendorfZeroPrefixPos k`.
* `erratum_thm482_one_notMem_sum_pos`: `1` avoids `F_3` yet cannot be written as `j + y` with
  `j < F_3` and `y ∈ zeckendorfZeroPrefixPos 2`.
* `erratum_dekking_one_notMem_sum_pos`: `1` begins with `10` in Zeckendorf form yet does not
  belong to `1 + zeckendorfZeroPrefixPos 2`.
* `erratum_bklem_repaired`: sharp repaired characterization of `zeckendorfZeroPrefix k` for all
  `1 ≤ k`.
* `paperScFormula`, `paperScFormula_def`, `paperScFormula_zero`: the printed
  `2 * ⌊n / φ⌋₊ + n + 1` formula from line 640.
* `repairedScFormula`, `repairedScFormula_def`, `repairedScFormula_zero`: the repaired
  `2 * ⌊n * φ⌋₊ + n + 1` formula matching line 650.
* `erratum_feunion_two_counterexample`: `paperScFormula 1 = 2`, `2 ∉ zeckendorfFibEven`, and
  `2 ∈ cgMinClass 1`.
* `erratum_feunion_four_missed`: `4 ∈ zeckendorfFibEven`, `4 ∈ cgMinClass 1`, and
  `4 ∉ Set.range paperScFormula`.
* `erratum_feunion_repaired_witnesses`: witnesses at `n = 0, 1` confirming `repairedScFormula`
  hits `1` and `4` inside `zeckendorfFibEven ∩ cgMinClass 1`.
* `erratum_fibcgsh_zero_counterexample`: boundary witness at `n = 0` for `\label{fibcgsh}`.

## Source correspondence

* `FCG.tex` lines 448–523: `erratum_bklem_zero_counterexample`,
  `erratum_thm482_one_notMem_sum_pos`, `erratum_dekking_one_notMem_sum_pos`,
  `erratum_bklem_repaired`.
* `FCG.tex` lines 640–668: `paperScFormula`, `repairedScFormula`,
  `erratum_feunion_two_counterexample`, `erratum_feunion_four_missed`,
  `erratum_feunion_repaired_witnesses`.
* `FCG.tex` Lemma `\label{fibcgsh}`: `erratum_fibcgsh_zero_counterexample`.

## Formalization Notes

See the compiled-source discrepancies and boundary witnesses documented above.
-/

public section

namespace Papers.arxiv_2507_06162

open Nat
open PaperLib.Nat

/-! ### Private helpers -/

private lemma floor_one_mul_goldenRatio : ⌊((1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = 1 := by
  rw [Nat.cast_one, one_mul, Nat.floor_eq_iff Real.goldenRatio_pos.le, Nat.cast_one]
  exact ⟨Real.one_lt_goldenRatio.le, by linarith [Real.goldenRatio_lt_two]⟩

private lemma zeckendorf_one_eq : (1 : ℕ).zeckendorf = [2] := by
  have hf2 : fib 2 = 1 := rfl
  rw [← hf2, zeckendorf_fib (by decide)]

private lemma zeckendorf_two_eq : (2 : ℕ).zeckendorf = [3] := by
  have hf3 : fib 3 = 2 := rfl
  rw [← hf3, zeckendorf_fib (by decide)]

private lemma zeckendorf_four_eq : (4 : ℕ).zeckendorf = [4, 2] := by
  have hrep : ([4, 2] : List ℕ).IsZeckendorfRep := by
    simp [List.isZeckendorfRep_cons_iff]
  have hsum : ([4, 2].map fib).sum = 4 := by decide
  rw [← hsum]
  exact zeckendorf_sum_fib hrep

private lemma zero_notMem_zeckendorfZeroPrefixPos (k : ℕ) :
    0 ∉ zeckendorfZeroPrefixPos k := by
  rw [mem_zeckendorfZeroPrefixPos_iff]
  rintro ⟨i, _, hi⟩
  have him : i ∈ (0 : ℕ).zeckendorf := (mem_zeckendorfMinClass_iff.mp hi).1
  simp at him

private lemma fib_le_of_mem_zeckendorfZeroPrefixPos {k y : ℕ}
    (hy : y ∈ zeckendorfZeroPrefixPos k) : fib (k + 2) ≤ y := by
  rw [mem_zeckendorfZeroPrefixPos_iff] at hy
  rcases hy with ⟨i, hik, hi⟩
  have him : i ∈ y.zeckendorf := (mem_zeckendorfMinClass_iff.mp hi).1
  have hle : fib i ≤ y := by
    have hsum : (y.zeckendorf.map fib).sum = y := sum_zeckendorf_fib y
    exact (List.le_sum_of_mem (List.mem_map.mpr ⟨i, him, rfl⟩)).trans hsum.le
  exact (fib_mono hik).trans hle

private lemma zeckendorfZeroPrefix_one_eq_range :
    zeckendorfZeroPrefix 1 = Set.range fibSuccShift := by
  ext x
  rw [mem_zeckendorfZeroPrefix_iff, mem_range_fibSuccShift_iff]
  constructor
  · intro hx h2
    have := hx 2 h2
    omega
  · intro hnot2 j hj
    have hj2 : 2 ≤ j := (isZeckendorfRep_zeckendorf x).two_le_of_mem hj
    have hjne : j ≠ 2 := fun hjeq ↦ hnot2 (hjeq ▸ hj)
    omega

private lemma image_fibSuccShift_zeckendorfZeroPrefix (k : ℕ) :
    fibSuccShift '' zeckendorfZeroPrefix k = zeckendorfZeroPrefix (k + 1) := by
  ext y
  simp only [Set.mem_image, mem_zeckendorfZeroPrefix_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ j hj
    rw [zeckendorf_fibSuccShift, List.mem_map] at hj
    rcases hj with ⟨i, hi, rfl⟩
    have := hx i hi
    omega
  · intro hy
    have hy_range : y ∈ Set.range fibSuccShift := by
      rw [mem_range_fibSuccShift_iff]
      intro h2
      have := hy 2 h2
      omega
    obtain ⟨x, rfl⟩ := hy_range
    refine ⟨x, fun j hj ↦ ?_, rfl⟩
    have hj1 : j + 1 ∈ (fibSuccShift x).zeckendorf := by
      rw [zeckendorf_fibSuccShift]
      exact List.mem_map_of_mem hj
    have := hy (j + 1) hj1
    omega

private lemma one_mem_zeckendorfFibEven : 1 ∈ zeckendorfFibEven := by
  rw [mem_zeckendorfFibEven_iff, zeckendorf_one_eq]
  refine ⟨2, by simp, ⟨1, rfl⟩, fun j hj ↦ ?_⟩
  simp only [List.mem_singleton] at hj
  omega

private lemma two_notMem_zeckendorfFibEven : 2 ∉ zeckendorfFibEven := by
  rw [mem_zeckendorfFibEven_iff, zeckendorf_two_eq]
  rintro ⟨k, hk, hev, _⟩
  simp only [List.mem_singleton] at hk
  subst hk
  exact absurd hev (by decide)

private lemma four_mem_zeckendorfFibEven : 4 ∈ zeckendorfFibEven := by
  rw [mem_zeckendorfFibEven_iff, zeckendorf_four_eq]
  refine ⟨2, by simp, ⟨1, rfl⟩, fun j hj ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  omega

private lemma mem_cgMinClass_one_of_digit_pos {n : ℕ} (hn : 0 < cgDigit n 0) :
    n ∈ cgMinClass 1 := by
  rw [mem_cgMinClass_iff]
  exact ⟨le_rfl, hn, fun r hr ↦ by omega⟩

/-! ### Discrepancy 1: Zero omission in `U_k = ⋃ i ≥ k + 2, A_i` -/

/-- Counterexample showing that for every `k ≥ 1`, `0` lies in the `n ≥ 1` Beatty–Fibonacci set
`{⌊n * φ⌋₊ * fib k + n * fib (k - 1) - fib (k + 1) | n ≥ 1}` (attained at `n = 1`), yet
`0 ∉ zeckendorfZeroPrefixPos k`. -/
theorem erratum_bklem_zero_counterexample {k : ℕ} (hk : 1 ≤ k) :
    0 ∈ {x : ℕ | ∃ n ≥ (1 : ℕ),
        x = ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib k + n * fib (k - 1) - fib (k + 1)} ∧
      0 ∉ zeckendorfZeroPrefixPos k := by
  refine ⟨?_, zero_notMem_zeckendorfZeroPrefixPos k⟩
  rw [Set.mem_ofPred_eq]
  refine ⟨1, le_rfl, ?_⟩
  have hfib : fib (k + 1) = fib (k - 1) + fib k := by
    rw [show k + 1 = (k - 1) + 2 by omega, fib_add_two, Nat.sub_add_cancel hk]
  rw [floor_one_mul_goldenRatio]
  omega

/-- Counterexample showing that the positive integer `1` avoids `F_3` in its Zeckendorf
representation (`3 ∉ (1 : ℕ).zeckendorf`), yet cannot be written as `j + y` with `j < fib 3` and
`y ∈ zeckendorfZeroPrefixPos 2` because every element of `zeckendorfZeroPrefixPos 2` is at least
`fib 4 = 3`. -/
theorem erratum_thm482_one_notMem_sum_pos :
    3 ∉ (1 : ℕ).zeckendorf ∧ 0 < (1 : ℕ) ∧
      (1 : ℕ) ∉ {x : ℕ | ∃ j < fib 3, ∃ y ∈ zeckendorfZeroPrefixPos 2, x = j + y} := by
  refine ⟨?_, Nat.one_pos, ?_⟩
  · rw [zeckendorf_one_eq]
    decide
  · rw [Set.mem_ofPred_eq]
    rintro ⟨j, _, y, hy, hsum⟩
    have hy3 : 3 ≤ y := by
      simpa [show fib (2 + 2) = 3 by decide] using fib_le_of_mem_zeckendorfZeroPrefixPos hy
    omega

/-- Counterexample showing that `1` begins with prefix `10` in its Zeckendorf sequence
(`zeckendorfSeq 1 0 = 1` and `zeckendorfSeq 1 1 = 0`), yet does not lie in
`{1 + y | y ∈ zeckendorfZeroPrefixPos 2}` because every element of `zeckendorfZeroPrefixPos 2`
is at least `3`. -/
theorem erratum_dekking_one_notMem_sum_pos :
    zeckendorfSeq 1 0 = 1 ∧ zeckendorfSeq 1 1 = 0 ∧
      (1 : ℕ) ∉ {x : ℕ | ∃ y ∈ zeckendorfZeroPrefixPos 2, x = 1 + y} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zeckendorfSeq_apply, zeckendorf_one_eq]
    decide
  · rw [zeckendorfSeq_apply, zeckendorf_one_eq]
    decide
  · rw [Set.mem_ofPred_eq]
    rintro ⟨y, hy, hsum⟩
    have hy3 : 3 ≤ y := by
      simpa [show fib (2 + 2) = 3 by decide] using fib_le_of_mem_zeckendorfZeroPrefixPos hy
    omega

/-- Sharp repaired characterization of the zero-prefix set `U_k` (including `0`): for every
`k ≥ 1`, `zeckendorfZeroPrefix k` equals
`{⌊n * φ⌋₊ * fib k + n * fib (k - 1) - fib (k + 1) | n ≥ 1}`. -/
theorem erratum_bklem_repaired {k : ℕ} (hk : 1 ≤ k) :
    zeckendorfZeroPrefix k =
      {x : ℕ | ∃ n ≥ (1 : ℕ),
        x = ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib k + n * fib (k - 1) - fib (k + 1)} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    rw [zero_add, zeckendorfZeroPrefix_one_eq_range]
    ext x
    rw [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨n + 1, by omega, ?_⟩
      rw [fibSuccShift_eq_floor]
      simp [fib_zero, fib_one, fib_two]
    · rintro ⟨n, hn, rfl⟩
      refine ⟨n - 1, ?_⟩
      rw [fibSuccShift_eq_floor, Nat.sub_add_cancel hn]
      simp [fib_zero, fib_one, fib_two]
  | succ m ih =>
    have hk1 : 1 ≤ m + 1 := by omega
    have hstep := image_fibSuccShift_zeckendorfZeroPrefix (m + 1)
    rw [ih] at hstep
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, ← hstep]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
      refine ⟨n, hn, ?_⟩
      rw [fibSuccShift_beatty_mul_sub_fib hn hk1, Nat.add_sub_cancel]
    · rintro ⟨n, hn, rfl⟩
      refine ⟨⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib (m + 1) +
          n * fib ((m + 1) - 1) - fib ((m + 1) + 1), ⟨n, hn, rfl⟩, ?_⟩
      rw [fibSuccShift_beatty_mul_sub_fib hn hk1, Nat.add_sub_cancel]

/-! ### Discrepancy 2: `2 * ⌊n / φ⌋₊ + n + 1` vs. `2 * ⌊n * φ⌋₊ + n + 1` -/

/-- The sequence `2 * ⌊n / φ⌋₊ + n + 1` contrasting inverse-golden-ratio division against
golden-ratio multiplication. -/
@[expose] noncomputable def paperScFormula (n : ℕ) : ℕ :=
  2 * ⌊(n : ℝ) / Real.goldenRatio⌋₊ + n + 1

/-- Definitional unfolding of `paperScFormula`. -/
theorem paperScFormula_def (n : ℕ) :
    paperScFormula n = 2 * ⌊(n : ℝ) / Real.goldenRatio⌋₊ + n + 1 :=
  rfl

/-- Value of `paperScFormula` at `0`: `paperScFormula 0 = 1`. -/
@[simp, grind =]
theorem paperScFormula_zero : paperScFormula 0 = 1 := by
  rw [paperScFormula_def]
  simp

/-- The sequence `2 * ⌊n * φ⌋₊ + n + 1` enumerating OEIS A276885 (`zeckendorfFibEven ∩ B_2`). -/
@[expose] noncomputable def repairedScFormula (n : ℕ) : ℕ :=
  2 * ⌊(n : ℝ) * Real.goldenRatio⌋₊ + n + 1

/-- Definitional unfolding of `repairedScFormula`. -/
theorem repairedScFormula_def (n : ℕ) :
    repairedScFormula n = 2 * ⌊(n : ℝ) * Real.goldenRatio⌋₊ + n + 1 :=
  rfl

/-- Value of `repairedScFormula` at `0`: `repairedScFormula 0 = 1`. -/
@[simp, grind =]
theorem repairedScFormula_zero : repairedScFormula 0 = 1 := by
  rw [repairedScFormula_def]
  simp

/-- Counterexample showing that at `n = 1`, `paperScFormula 1 = 2`, which neither belongs to
`zeckendorfFibEven` nor lies outside `cgMinClass 1`. -/
theorem erratum_feunion_two_counterexample :
    paperScFormula 1 = 2 ∧ 2 ∉ zeckendorfFibEven ∧ 2 ∈ cgMinClass 1 := by
  refine ⟨?_, two_notMem_zeckendorfFibEven, mem_cgMinClass_one_of_digit_pos ?_⟩
  · rw [paperScFormula_def, floor_div_goldenRatio_eq 1, floor_one_mul_goldenRatio]
  · rw [cgDigit_small_values.2.2.1.1]
    decide

/-- Counterexample showing that `4 ∈ zeckendorfFibEven ∩ cgMinClass 1` is missed by
`Set.range paperScFormula` (since `paperScFormula 0 = 1`, `paperScFormula 1 = 2`, and
`paperScFormula n ≥ 5` for all `n ≥ 2`). -/
theorem erratum_feunion_four_missed :
    4 ∈ zeckendorfFibEven ∧ 4 ∈ cgMinClass 1 ∧ 4 ∉ Set.range paperScFormula := by
  refine ⟨four_mem_zeckendorfFibEven, mem_cgMinClass_one_of_digit_pos ?_, ?_⟩
  · rw [cgDigit_small_values.2.2.2.2.1.1]
    decide
  · rintro ⟨n, hn⟩
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · rw [paperScFormula_zero] at hn
      omega
    · rw [erratum_feunion_two_counterexample.1] at hn
      omega
    · have hfl : 1 ≤ ⌊(n : ℝ) / Real.goldenRatio⌋₊ := by
        rw [Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg n) Real.goldenRatio_pos.le),
          Nat.cast_one, le_div_iff₀ Real.goldenRatio_pos, one_mul]
        have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith [Real.goldenRatio_lt_two]
      rw [paperScFormula_def] at hn
      omega

/-- Concrete witness confirming that `repairedScFormula` produces `1` at `n = 0` and `4` at
`n = 1`, both lying in `zeckendorfFibEven ∩ cgMinClass 1`. -/
theorem erratum_feunion_repaired_witnesses :
    repairedScFormula 0 = 1 ∧ 1 ∈ zeckendorfFibEven ∧ 1 ∈ cgMinClass 1 ∧
      repairedScFormula 1 = 4 ∧ 4 ∈ zeckendorfFibEven ∧ 4 ∈ cgMinClass 1 := by
  refine ⟨repairedScFormula_zero, one_mem_zeckendorfFibEven, mem_cgMinClass_one_of_digit_pos ?_,
    ?_, four_mem_zeckendorfFibEven, mem_cgMinClass_one_of_digit_pos ?_⟩
  · rw [cgDigit_small_values.2.1.1]
    decide
  · rw [repairedScFormula_def, floor_one_mul_goldenRatio]
  · rw [cgDigit_small_values.2.2.2.2.1.1]
    decide

/-! ### Discrepancy 3: Zero boundary in Lemma `\label{fibcgsh}` -/

/-- Boundary witness at `n = 0` showing `cgDoubleShift 0 = fibSuccShift (fibSuccShift 0)` while `0`
lies in neither `zeckendorfFibEven` nor `zeckendorfFibOdd`. -/
theorem erratum_fibcgsh_zero_counterexample :
    cgDoubleShift 0 = fibSuccShift (fibSuccShift 0) ∧
      0 ∉ zeckendorfFibEven ∧ 0 ∉ zeckendorfFibOdd := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cgDoubleShift_zero, fibSuccShift_zero]
  · rw [mem_zeckendorfFibEven_iff]
    simp
  · rw [mem_zeckendorfFibOdd_iff]
    simp

end Papers.arxiv_2507_06162
