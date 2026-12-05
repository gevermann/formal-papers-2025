module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Cloitre's Self-Generating
   Sequence", arXiv:2501.00784v1, https://arxiv.org/abs/2501.00784v1. Original paper copyright (c)
   2025 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00784.Paperfolding
public import PaperLib.Combinatorics.Words.InfiniteRun

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Sequences and Run Decompositions

This module formalizes the Section 3 sequence hierarchy, run decompositions, self-generating
identity, prefix `1`-count formulas, and Table 1 verification from Jeffrey Shallit, *Cloitre's
Self-Generating Sequence* (`arXiv:2501.00784v1`), under standard Lean axioms:

1. **Sequence hierarchy (`dSeq`, `dPrime`, `ePrime`, `sPrime`, `bSeq`, `eSeq`, `sSeq`, `rSeq`,
   `sigmaSeq`, `gSeq`, `hSeq`, `epsSeq`)**:
   the first-difference sequence `d_n` of `regQ`, its absolute value `d'_n`, its run endpoints
   `e'_n`, run starts `s'_n`, and run lengths `b_n`, the second-level run endpoints `e_n`, run
   starts `s_n`, run lengths `r_n`, and run sums `\sigma_n` of `b_n`, the prefix `1`-count `g_n`,
   the discrepancy sequence `h_n = 3 g_n - 2 n`, and the auxiliary parity-mismatch indicator
   `\varepsilon_k`.
2. **Closed-form recurrences for `dSeq` and `dPrime`**:
   exact residue-class formulas modulo `4` (`dPrime_four_mul`, `dPrime_four_mul_add_one`,
   `dPrime_four_mul_add_two`, `dPrime_four_mul_add_three`), `{0, 1}`-alphabet closure
   (`dPrime_eq_zero_or_one`), and finite-run alternation (`hasFiniteRuns_dPrime`).
3. **Three-run / four-block decomposition of `dPrime`**:
   exact closed forms for `ePrime`, `sPrime`, and `bSeq` modulo `3` via
   `InfiniteWord.runEnd_eq_of_spec'`, `{1, 2}`-alphabet closure `bSeq_eq_one_or_two`, and the
   prefix-sum identity `ePrime_eq_sum_bSeq`.
4. **Six-run / twelve-block decomposition of `bSeq` and self-generation**:
   finite-run property `hasFiniteRuns_bSeq`, exact closed forms for `eSeq`, `sSeq`, and `rSeq`
   modulo `6`, `{1, 2, 4}` run-length closure `rSeq_mem_one_two_four`, prefix-sum identity
   `eSeq_eq_sum_rSeq`, and Cloitre's self-generating identity `\sigma_n = 2 b_n`
   (`sigmaSeq_eq_two_mul_bSeq`).
5. **Prefix `1`-count closed form and Table 1 verification**:
   exact formulas for `gSeq` modulo `3` (`gSeq_one`, `gSeq_three_mul_add_two`,
   `gSeq_three_mul_add_three`, `gSeq_three_mul_add_four`) and exact verification of all `15`
   initial values (`n = 1 .. 15`) of all `13` sequences in Table 1 (`table1_values`).

## Main declarations

- `Papers.arxiv_2501_00784.dSeq`, `dPrime`, `ePrime`, `sPrime`, `bSeq`, `eSeq`, `sSeq`, `rSeq`,
  `sigmaSeq`, `gSeq`, `hSeq`, `epsSeq` and their `_def` and `@[simp, grind =]` APIs.
- `Papers.arxiv_2501_00784.dPrime_four_mul`, `dPrime_four_mul_add_one`,
  `dPrime_four_mul_add_two`, `dPrime_four_mul_add_three`, `dPrime_two_mul_ne_succ`,
  `hasFiniteRuns_dPrime`, `dPrime_eq_zero_or_one`.
- `Papers.arxiv_2501_00784.ePrime_one`, `ePrime_three_mul_add_two`,
  `ePrime_three_mul_add_three`, `ePrime_three_mul_add_four`, `bSeq_one`, `bSeq_two`,
  `bSeq_three_mul_add_three`, `bSeq_three_mul_add_four`, `bSeq_three_mul_add_five`,
  `bSeq_eq_one_or_two`, `ePrime_eq_sum_bSeq`.
- `Papers.arxiv_2501_00784.hasFiniteRuns_bSeq`, `eSeq_one`, `eSeq_two`,
  `eSeq_six_mul_add_three`, `eSeq_six_mul_add_four`, `eSeq_six_mul_add_five`,
  `eSeq_six_mul_add_six`, `eSeq_six_mul_add_seven`, `eSeq_six_mul_add_eight`,
  `rSeq_one`, `rSeq_two`, `rSeq_six_mul_add_three`, `rSeq_six_mul_add_four`,
  `rSeq_six_mul_add_five`, `rSeq_six_mul_add_six`, `rSeq_six_mul_add_seven`,
  `rSeq_six_mul_add_eight`, `rSeq_mem_one_two_four`, `eSeq_eq_sum_rSeq`, `sigmaSeq_odd`,
  `sigmaSeq_even`, `sigmaSeq_eq_two_mul_bSeq`.
- `Papers.arxiv_2501_00784.gSeq_one`, `gSeq_three_mul_add_two`, `gSeq_three_mul_add_three`,
  `gSeq_three_mul_add_four`, `table1_values`.

## Source correspondence

- Section 3 (`cloitre.tex`, lines 204–270, Table 1): sequence definitions,
  closed-form recurrences, and `table1_values`.
- Section 4 (`cloitre.tex`, lines 338–522): run decompositions of `d'_n` and `b_n`, and the
  self-generating identity `\sigma_n = 2 b_n` (`sigmaSeq_eq_two_mul_bSeq`).
- Section 5 (`cloitre.tex`, lines 524–565): prefix `1`-count formulas `gSeq_three_mul_add_two`,
  `gSeq_three_mul_add_three`, `gSeq_three_mul_add_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00784

/-! ### 1. Section 3 Sequence Definitions and Basic API -/

/-- The first-difference sequence `d_n` of `regQ`, with `dSeq 0 = 0`, `dSeq 1 = 1`, and
`dSeq n = regQ n - regQ (n - 1)` for `n ≥ 2`. -/
def dSeq (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 1 else (regQ n : ℤ) - (regQ (n - 1) : ℤ)

/-- Definitional unfolding of `dSeq`. -/
theorem dSeq_def (n : ℕ) :
    dSeq n = if n = 0 then 0 else if n = 1 then 1 else (regQ n : ℤ) - (regQ (n - 1) : ℤ) := (rfl)

/-- At index `0`, `dSeq 0 = 0`. -/
@[simp, grind =]
theorem dSeq_zero : dSeq 0 = 0 := (rfl)

/-- At index `1`, `dSeq 1 = 1`. -/
@[simp, grind =]
theorem dSeq_one : dSeq 1 = 1 := (rfl)

/-- For `n ≥ 2`, `dSeq n = (regQ n : ℤ) - (regQ (n - 1) : ℤ)`. -/
theorem dSeq_eq_sub {n : ℕ} (hn : 2 ≤ n) :
    dSeq n = (regQ n : ℤ) - (regQ (n - 1) : ℤ) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [dSeq_def, h0, h1]

/-- The `{0, 1}`-valued sequence `d'_n = |d_n|`. -/
def dPrime (n : ℕ) : ℕ :=
  (dSeq n).natAbs

/-- Definitional unfolding of `dPrime`. -/
theorem dPrime_def (n : ℕ) : dPrime n = (dSeq n).natAbs := (rfl)

/-- At index `0`, `dPrime 0 = 0`. -/
@[simp, grind =]
theorem dPrime_zero : dPrime 0 = 0 := (rfl)

/-- At index `1`, `dPrime 1 = 1`. -/
@[simp, grind =]
theorem dPrime_one : dPrime 1 = 1 := (rfl)

/-- The `n`-th run endpoint `e'_n` of `dPrime` (with `ePrime 0 = 0`). -/
noncomputable def ePrime (n : ℕ) : ℕ :=
  InfiniteWord.runEnd dPrime n

/-- Definitional unfolding of `ePrime`. -/
theorem ePrime_def (n : ℕ) : ePrime n = InfiniteWord.runEnd dPrime n := (rfl)

/-- At index `0`, `ePrime 0 = 0`. -/
@[simp, grind =]
theorem ePrime_zero : ePrime 0 = 0 :=
  InfiniteWord.runEnd_zero dPrime

/-- The `n`-th run starting position `s'_n` of `dPrime` (with `sPrime 0 = 0`). -/
noncomputable def sPrime (n : ℕ) : ℕ :=
  InfiniteWord.runStart dPrime n

/-- Definitional unfolding of `sPrime`. -/
theorem sPrime_def (n : ℕ) : sPrime n = InfiniteWord.runStart dPrime n := (rfl)

/-- At index `0`, `sPrime 0 = 0`. -/
@[simp, grind =]
theorem sPrime_zero : sPrime 0 = 0 :=
  InfiniteWord.runStart_zero dPrime

/-- For `n + 1`, `sPrime (n + 1) = ePrime n + 1`. -/
@[simp, grind =]
theorem sPrime_succ (n : ℕ) : sPrime (n + 1) = ePrime n + 1 :=
  InfiniteWord.runStart_succ dPrime n

/-- The `n`-th run length `b_n` of `dPrime` (with `bSeq 0 = 0`). -/
noncomputable def bSeq (n : ℕ) : ℕ :=
  InfiniteWord.runLength dPrime n

/-- Definitional unfolding of `bSeq`. -/
theorem bSeq_def (n : ℕ) : bSeq n = InfiniteWord.runLength dPrime n := (rfl)

/-- At index `0`, `bSeq 0 = 0`. -/
@[simp, grind =]
theorem bSeq_zero : bSeq 0 = 0 :=
  InfiniteWord.runLength_zero dPrime

/-- For `n + 1`, `bSeq (n + 1) = ePrime (n + 1) - ePrime n`. -/
theorem bSeq_succ (n : ℕ) : bSeq (n + 1) = ePrime (n + 1) - ePrime n :=
  InfiniteWord.runLength_succ dPrime n

/-- The `n`-th run endpoint `e_n` of `bSeq` (with `eSeq 0 = 0`). -/
noncomputable def eSeq (n : ℕ) : ℕ :=
  InfiniteWord.runEnd bSeq n

/-- Definitional unfolding of `eSeq`. -/
theorem eSeq_def (n : ℕ) : eSeq n = InfiniteWord.runEnd bSeq n := (rfl)

/-- At index `0`, `eSeq 0 = 0`. -/
@[simp, grind =]
theorem eSeq_zero : eSeq 0 = 0 :=
  InfiniteWord.runEnd_zero bSeq

/-- The `n`-th run starting position `s_n` of `bSeq` (with `sSeq 0 = 0`). -/
noncomputable def sSeq (n : ℕ) : ℕ :=
  InfiniteWord.runStart bSeq n

/-- Definitional unfolding of `sSeq`. -/
theorem sSeq_def (n : ℕ) : sSeq n = InfiniteWord.runStart bSeq n := (rfl)

/-- At index `0`, `sSeq 0 = 0`. -/
@[simp, grind =]
theorem sSeq_zero : sSeq 0 = 0 :=
  InfiniteWord.runStart_zero bSeq

/-- For `n + 1`, `sSeq (n + 1) = eSeq n + 1`. -/
@[simp, grind =]
theorem sSeq_succ (n : ℕ) : sSeq (n + 1) = eSeq n + 1 :=
  InfiniteWord.runStart_succ bSeq n

/-- The `n`-th run length `r_n` of `bSeq` (with `rSeq 0 = 0`). -/
noncomputable def rSeq (n : ℕ) : ℕ :=
  InfiniteWord.runLength bSeq n

/-- Definitional unfolding of `rSeq`. -/
theorem rSeq_def (n : ℕ) : rSeq n = InfiniteWord.runLength bSeq n := (rfl)

/-- At index `0`, `rSeq 0 = 0`. -/
@[simp, grind =]
theorem rSeq_zero : rSeq 0 = 0 :=
  InfiniteWord.runLength_zero bSeq

/-- For `n + 1`, `rSeq (n + 1) = eSeq (n + 1) - eSeq n`. -/
theorem rSeq_succ (n : ℕ) : rSeq (n + 1) = eSeq (n + 1) - eSeq n :=
  InfiniteWord.runLength_succ bSeq n

/-- The `n`-th run sum `\sigma_n` of `bSeq` (with `sigmaSeq 0 = 0`). -/
noncomputable def sigmaSeq (n : ℕ) : ℕ :=
  InfiniteWord.runSum bSeq n

/-- Definitional unfolding of `sigmaSeq`. -/
theorem sigmaSeq_def (n : ℕ) : sigmaSeq n = InfiniteWord.runSum bSeq n := (rfl)

/-- At index `0`, `sigmaSeq 0 = 0`. -/
@[simp, grind =]
theorem sigmaSeq_zero : sigmaSeq 0 = 0 :=
  InfiniteWord.runSum_zero bSeq

/-- The prefix count `g_n` of `1`'s appearing in `bSeq 1, ..., bSeq n`. -/
noncomputable def gSeq (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).filter (fun i ↦ bSeq i = 1) |>.card

/-- Definitional unfolding of `gSeq`. -/
theorem gSeq_def (n : ℕ) :
    gSeq n = ((Finset.Icc 1 n).filter (fun i ↦ bSeq i = 1)).card := (rfl)

/-- At index `0`, `gSeq 0 = 0`. -/
@[simp, grind =]
theorem gSeq_zero : gSeq 0 = 0 := by
  simp [gSeq_def]

/-- Step recurrence for `gSeq (n + 1)`. -/
@[simp, grind =]
theorem gSeq_succ (n : ℕ) :
    gSeq (n + 1) = gSeq n + if bSeq (n + 1) = 1 then 1 else 0 := by
  classical
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ (Finset.Icc 1 n).filter (fun i ↦ bSeq i = 1) := by
    simp
  rw [gSeq_def, gSeq_def, hIcc]
  by_cases h1 : bSeq (n + 1) = 1
  · rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      Finset.card_insert_of_notMem hnotmem, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  · rw [Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1), add_zero]

/-- The discrepancy sequence `h_n = 3 g_n - 2 n`. -/
noncomputable def hSeq (n : ℕ) : ℤ :=
  3 * (gSeq n : ℤ) - 2 * (n : ℤ)

/-- Definitional unfolding of `hSeq`. -/
theorem hSeq_def (n : ℕ) : hSeq n = 3 * (gSeq n : ℤ) - 2 * (n : ℤ) := (rfl)

/-- Evaluation formula `hSeq n = 3 * (gSeq n : ℤ) - 2 * (n : ℤ)`. -/
@[simp, grind =]
theorem hSeq_apply (n : ℕ) : hSeq n = 3 * (gSeq n : ℤ) - 2 * (n : ℤ) := (rfl)

/-- Auxiliary parity-mismatch indicator `\varepsilon_k`, equal to `0` at `k = 0` and
`if regQ (2 * k + 1) = regQ (k + 1) then 0 else 1` for `k ≥ 1`. -/
def epsSeq (k : ℕ) : ℕ :=
  if k = 0 then 0 else if regQ (2 * k + 1) = regQ (k + 1) then 0 else 1

/-- Definitional unfolding of `epsSeq`. -/
theorem epsSeq_def (k : ℕ) :
    epsSeq k = if k = 0 then 0 else if regQ (2 * k + 1) = regQ (k + 1) then 0 else 1 := (rfl)

/-- At index `0`, `epsSeq 0 = 0`. -/
@[simp, grind =]
theorem epsSeq_zero : epsSeq 0 = 0 := (rfl)

/-- Every value of `epsSeq` is at most `1`. -/
theorem epsSeq_le_one (k : ℕ) : epsSeq k ≤ 1 := by
  rw [epsSeq_def]
  split_ifs <;> omega

/-- At even indices `2 * r`, `epsSeq (2 * r) = r % 2`. -/
@[simp, grind =]
theorem epsSeq_two_mul (r : ℕ) : epsSeq (2 * r) = r % 2 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have h2r : 2 * r ≠ 0 := by omega
    have h4r1 : regQ (2 * (2 * r) + 1) = 0 := by
      rw [show 2 * (2 * r) + 1 = 4 * r + 1 by ring, regQ_four_mul_add_one]
    rw [epsSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h2r), h4r1, regQ_two_mul_add_one]
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]

/-- At odd indices `2 * r + 1`, `epsSeq (2 * r + 1) = 1 - regQ (r + 1)`. -/
@[simp, grind =]
theorem epsSeq_two_mul_add_one (r : ℕ) : epsSeq (2 * r + 1) = 1 - regQ (r + 1) := by
  have hne : 2 * r + 1 ≠ 0 := Nat.succ_ne_zero _
  have h4r3 : regQ (2 * (2 * r + 1) + 1) = 1 := by
    rw [show 2 * (2 * r + 1) + 1 = 4 * r + 3 by ring, regQ_four_mul_add_three]
  have h2r2 : regQ (2 * r + 1 + 1) = regQ (r + 1) := by
    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring, regQ_two_mul]
  rw [epsSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), h4r3, h2r2]
  rcases regQ_eq_zero_or_one (r + 1) with h | h <;> simp [h]

/-! ### 2. Closed-Form Recurrences for `dSeq` and `dPrime` -/

/-- At index `2`, `dPrime 2 = 0`. -/
theorem dPrime_two : dPrime 2 = 0 := by
  have h1 : regQ 1 = 0 := by simpa using regQ_four_mul_add_one 0
  have h2 : regQ 2 = 0 := by simpa [h1] using regQ_two_mul 1
  simp [dPrime_def, dSeq_eq_sub (by omega : 2 ≤ 2), h1, h2]

/-- At index `3`, `dPrime 3 = 1`. -/
theorem dPrime_three : dPrime 3 = 1 := by
  have h1 : regQ 1 = 0 := by simpa using regQ_four_mul_add_one 0
  have h2 : regQ 2 = 0 := by simpa [h1] using regQ_two_mul 1
  have h3 : regQ 3 = 1 := by simpa using regQ_four_mul_add_three 0
  simp [dPrime_def, dSeq_eq_sub (by omega : 2 ≤ 3), h2, h3]

/-- At multiples `4 * k` (`k ≥ 1`), `dPrime (4 * k) = 1 - regQ k`. -/
theorem dPrime_four_mul {k : ℕ} (hk : 1 ≤ k) : dPrime (4 * k) = 1 - regQ k := by
  have h4k : regQ (4 * k) = regQ k := by
    rw [show 4 * k = 2 * (2 * k) by ring, regQ_two_mul, regQ_two_mul]
  have hprev : regQ (4 * k - 1) = 1 := by
    rw [show 4 * k - 1 = 4 * (k - 1) + 3 by omega, regQ_four_mul_add_three]
  rw [dPrime_def, dSeq_eq_sub (by omega : 2 ≤ 4 * k), h4k, hprev]
  rcases regQ_eq_zero_or_one k with h | h <;> simp [h]

/-- At indices `4 * k + 1` (`k ≥ 1`), `dPrime (4 * k + 1) = regQ k`. -/
theorem dPrime_four_mul_add_one {k : ℕ} (hk : 1 ≤ k) : dPrime (4 * k + 1) = regQ k := by
  have h4k1 : regQ (4 * k + 1) = 0 := regQ_four_mul_add_one k
  have h4k : regQ (4 * k + 1 - 1) = regQ k := by
    rw [show 4 * k + 1 - 1 = 2 * (2 * k) by omega, regQ_two_mul, regQ_two_mul]
  rw [dPrime_def, dSeq_eq_sub (by omega : 2 ≤ 4 * k + 1), h4k1, h4k]
  rcases regQ_eq_zero_or_one k with h | h <;> simp [h]

/-- At indices `4 * k + 2`, `dPrime (4 * k + 2) = regQ (2 * k + 1)`. -/
theorem dPrime_four_mul_add_two (k : ℕ) : dPrime (4 * k + 2) = regQ (2 * k + 1) := by
  have h4k2 : regQ (4 * k + 2) = regQ (2 * k + 1) := by
    rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, regQ_two_mul]
  have h4k1 : regQ (4 * k + 2 - 1) = 0 := by
    rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega, regQ_four_mul_add_one]
  rw [dPrime_def, dSeq_eq_sub (by omega : 2 ≤ 4 * k + 2), h4k2, h4k1]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

/-- At indices `4 * k + 3`, `dPrime (4 * k + 3) = 1 - regQ (2 * k + 1)`. -/
theorem dPrime_four_mul_add_three (k : ℕ) : dPrime (4 * k + 3) = 1 - regQ (2 * k + 1) := by
  have h4k3 : regQ (4 * k + 3) = 1 := regQ_four_mul_add_three k
  have h4k2 : regQ (4 * k + 3 - 1) = regQ (2 * k + 1) := by
    rw [show 4 * k + 3 - 1 = 2 * (2 * k + 1) by omega, regQ_two_mul]
  rw [dPrime_def, dSeq_eq_sub (by omega : 2 ≤ 4 * k + 3), h4k3, h4k2]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

/-- For every `m ≥ 1`, `dPrime (2 * m) ≠ dPrime (2 * m + 1)`. -/
theorem dPrime_two_mul_ne_succ {m : ℕ} (hm : 1 ≤ m) :
    dPrime (2 * m) ≠ dPrime (2 * m + 1) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    rw [show 2 * (2 * k) = 4 * k by ring, dPrime_four_mul hk, dPrime_four_mul_add_one hk]
    have hle : regQ k ≤ 1 := by have := regQ_lt_two k; omega
    omega
  · rw [show 2 * (2 * k + 1) = 4 * k + 2 by ring,
      show 4 * k + 2 + 1 = 4 * k + 3 by ring,
      dPrime_four_mul_add_two k, dPrime_four_mul_add_three k]
    have hle : regQ (2 * k + 1) ≤ 1 := by have := regQ_lt_two (2 * k + 1); omega
    omega

/-- The sequence `dPrime` has finite runs. -/
theorem hasFiniteRuns_dPrime : InfiniteWord.HasFiniteRuns dPrime :=
  InfiniteWord.HasFiniteRuns.of_even_ne_odd (fun _ hm ↦ dPrime_two_mul_ne_succ hm)

/-- Every value of `dPrime` is `0` or `1`. -/
theorem dPrime_eq_zero_or_one (n : ℕ) : dPrime n = 0 ∨ dPrime n = 1 := by
  rcases le_or_gt 2 n with hn | hn
  · rw [dPrime_def, dSeq_eq_sub hn]
    rcases regQ_eq_zero_or_one n with h1 | h1 <;>
      rcases regQ_eq_zero_or_one (n - 1) with h2 | h2 <;> simp [h1, h2]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn0 | rfl
    · rcases Nat.lt_one_iff.mp hn0 with rfl
      simp
    · simp

/-! ### 3. Three-Run / Four-Block Characterization of `ePrime`, `sPrime`, and `bSeq` -/

private lemma regQ_two_mul_add_three (k : ℕ) :
    regQ (2 * k + 3) = 1 - regQ (2 * k + 1) := by
  rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring, regQ_two_mul_add_one, regQ_two_mul_add_one]
  omega

private lemma regQ_succ_of_epsSeq_eq_zero {k : ℕ} (hk : epsSeq k = 0) :
    regQ (k + 1) = regQ (2 * k + 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rfl
  · rw [epsSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hk
    split_ifs at hk with h
    exact h.symm

private lemma regQ_succ_of_epsSeq_eq_one {k : ℕ} (hk : epsSeq k = 1) :
    regQ (k + 1) = 1 - regQ (2 * k + 1) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  rw [epsSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hk
  split_ifs at hk with h
  rcases regQ_eq_zero_or_one (k + 1) with h1 | h1 <;>
    rcases regQ_eq_zero_or_one (2 * k + 1) with h2 | h2 <;> simp_all

private def ePrimeCand (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else if (n - 2) % 3 = 0 then 4 * ((n - 2) / 3) + 2
  else if (n - 2) % 3 = 1 then 4 * ((n - 2) / 3) + 4 - epsSeq ((n - 2) / 3)
  else 4 * ((n - 2) / 3) + 5 - epsSeq ((n - 2) / 3)

private lemma ePrimeCand_zero : ePrimeCand 0 = 0 := rfl

private lemma ePrimeCand_one : ePrimeCand 1 = 1 := rfl

private lemma ePrimeCand_three_mul_add_two (k : ℕ) :
    ePrimeCand (3 * k + 2) = 4 * k + 2 := by
  unfold ePrimeCand
  have h0 : 3 * k + 2 ≠ 0 := by omega
  have h1 : 3 * k + 2 ≠ 1 := by omega
  have hdiv : (3 * k + 2 - 2) / 3 = k := by omega
  have hmod : (3 * k + 2 - 2) % 3 = 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), hdiv]

private lemma ePrimeCand_three_mul_add_three (k : ℕ) :
    ePrimeCand (3 * k + 3) = 4 * k + 4 - epsSeq k := by
  unfold ePrimeCand
  have h0 : 3 * k + 3 ≠ 0 := by omega
  have h1 : 3 * k + 3 ≠ 1 := by omega
  have hdiv : (3 * k + 3 - 2) / 3 = k := by omega
  have hmod : (3 * k + 3 - 2) % 3 = 1 := by omega
  have hne0 : (3 * k + 3 - 2) % 3 ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), ite_eq_left_iff.mpr (fun h ↦ absurd hmod h),
    hdiv]

private lemma ePrimeCand_three_mul_add_four (k : ℕ) :
    ePrimeCand (3 * k + 4) = 4 * k + 5 - epsSeq k := by
  unfold ePrimeCand
  have h0 : 3 * k + 4 ≠ 0 := by omega
  have h1 : 3 * k + 4 ≠ 1 := by omega
  have hdiv : (3 * k + 4 - 2) / 3 = k := by omega
  have hne0 : (3 * k + 4 - 2) % 3 ≠ 0 := by omega
  have hne1 : (3 * k + 4 - 2) % 3 ≠ 1 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
    hdiv]

private lemma nat_cases_mod_three (n : ℕ) :
    n = 0 ∨ n = 1 ∨ ∃ k : ℕ, n = 3 * k + 2 ∨ n = 3 * k + 3 ∨ n = 3 * k + 4 := by
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · exact Or.inl (Nat.lt_one_iff.mp hn0)
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨(n - 2) / 3, ?_⟩)
    have hmod : (n - 2) % 3 < 3 := Nat.mod_lt _ (by omega)
    omega

private lemma dPrime_ePrimeCand_three_mul_add_two (k : ℕ) :
    dPrime (ePrimeCand (3 * k + 2) + 1) = 1 - regQ (2 * k + 1) := by
  rw [ePrimeCand_three_mul_add_two, dPrime_four_mul_add_three]

private lemma dPrime_ePrimeCand_three_mul_add_three (k : ℕ) :
    dPrime (ePrimeCand (3 * k + 3) + 1) = regQ (2 * k + 1) := by
  rw [ePrimeCand_three_mul_add_three]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one k) with hk | hk
  · rw [hk, Nat.sub_zero, show 4 * k + 4 + 1 = 4 * (k + 1) + 1 by ring,
      dPrime_four_mul_add_one (by omega), regQ_succ_of_epsSeq_eq_zero hk]
  · rw [hk, show 4 * k + 4 - 1 + 1 = 4 * (k + 1) by omega,
      dPrime_four_mul (by omega), regQ_succ_of_epsSeq_eq_one hk]
    have hle : regQ (2 * k + 1) ≤ 1 := by have := regQ_lt_two (2 * k + 1); omega
    omega

private lemma dPrime_ePrimeCand_three_mul_add_four (k : ℕ) :
    dPrime (ePrimeCand (3 * k + 4) + 1) = 1 - regQ (2 * k + 1) := by
  rw [ePrimeCand_three_mul_add_four]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one k) with hk | hk
  · rw [hk, Nat.sub_zero, show 4 * k + 5 + 1 = 4 * (k + 1) + 2 by ring,
      dPrime_four_mul_add_two, show 2 * (k + 1) + 1 = 2 * k + 3 by ring,
      regQ_two_mul_add_three]
  · rw [hk, show 4 * k + 5 - 1 + 1 = 4 * (k + 1) + 1 by omega,
      dPrime_four_mul_add_one (by omega), regQ_succ_of_epsSeq_eq_one hk]

private lemma ePrime_eq_cand (n : ℕ) : ePrime n = ePrimeCand n := by
  rw [ePrime_def]
  refine InfiniteWord.runEnd_eq_of_spec' ePrimeCand_zero ?_ ?_ ?_ n
  · intro m
    rcases nat_cases_mod_three m with rfl | rfl | ⟨k, rfl | rfl | rfl⟩
    · simp [ePrimeCand_zero, ePrimeCand_one]
    · rw [ePrimeCand_one, show (1 : ℕ) + 1 = 3 * 0 + 2 by rfl, ePrimeCand_three_mul_add_two]
      omega
    · rw [ePrimeCand_three_mul_add_two, ePrimeCand_three_mul_add_three]
      have := epsSeq_le_one k
      omega
    · rw [ePrimeCand_three_mul_add_three, ePrimeCand_three_mul_add_four]
      have := epsSeq_le_one k
      omega
    · rw [ePrimeCand_three_mul_add_four, show 3 * k + 4 + 1 = 3 * (k + 1) + 2 by ring,
        ePrimeCand_three_mul_add_two]
      omega
  · intro m hm
    rcases nat_cases_mod_three m with rfl | rfl | ⟨k, rfl | rfl | rfl⟩
    · omega
    · simp [ePrimeCand_zero, ePrimeCand_one, dPrime_two]
    · rcases eq_or_ne k 0 with rfl | hk0
      · have h1 : regQ 1 = 0 := by simpa using regQ_four_mul_add_one 0
        rw [show 3 * 0 + 2 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
          show (2 : ℕ) = 3 * 0 + 2 by rfl, dPrime_ePrimeCand_three_mul_add_two,
          ePrimeCand_one, dPrime_two, h1]
        omega
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [show 3 * (t + 1) + 2 - 1 = 3 * t + 4 by omega,
          dPrime_ePrimeCand_three_mul_add_two, dPrime_ePrimeCand_three_mul_add_four,
          show 2 * (t + 1) + 1 = 2 * t + 3 by ring, regQ_two_mul_add_three]
        have hle : regQ (2 * t + 1) ≤ 1 := by have := regQ_lt_two (2 * t + 1); omega
        omega
    · rw [show 3 * k + 3 - 1 = 3 * k + 2 by omega,
        dPrime_ePrimeCand_three_mul_add_three, dPrime_ePrimeCand_three_mul_add_two]
      have hle : regQ (2 * k + 1) ≤ 1 := by have := regQ_lt_two (2 * k + 1); omega
      omega
    · rw [show 3 * k + 4 - 1 = 3 * k + 3 by omega,
        dPrime_ePrimeCand_three_mul_add_four, dPrime_ePrimeCand_three_mul_add_three]
      have hle : regQ (2 * k + 1) ≤ 1 := by have := regQ_lt_two (2 * k + 1); omega
      omega
  · intro m j hm hj1 hj2
    rcases nat_cases_mod_three m with rfl | rfl | ⟨k, rfl | rfl | rfl⟩
    · omega
    · simp [ePrimeCand_zero, ePrimeCand_one] at hj1 hj2
      omega
    · rcases eq_or_ne k 0 with rfl | hk0
      · rw [show 3 * 0 + 2 - 1 = 1 by rfl] at hj1
        rw [show 3 * 0 + 2 = 2 by rfl] at hj2
        rw [ePrimeCand_one] at hj1
        rw [show (2 : ℕ) = 3 * 0 + 2 by rfl, ePrimeCand_three_mul_add_two] at hj2
        omega
      · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
        rw [show 3 * (t + 1) + 2 - 1 = 3 * t + 4 by omega] at hj1 ⊢
        rw [ePrimeCand_three_mul_add_four] at hj1
        rw [ePrimeCand_three_mul_add_two] at hj2
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one t) with ht | ht
        · omega
        · have hj : j = 4 * (t + 1) + 2 := by omega
          rw [hj, dPrime_four_mul_add_two, dPrime_ePrimeCand_three_mul_add_four,
            show 2 * (t + 1) + 1 = 2 * t + 3 by ring, regQ_two_mul_add_three]
    · rw [show 3 * k + 3 - 1 = 3 * k + 2 by omega] at hj1 ⊢
      rw [ePrimeCand_three_mul_add_two] at hj1
      rw [ePrimeCand_three_mul_add_three] at hj2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one k) with hk | hk
      · have hj : j = 4 * (k + 1) := by omega
        rw [hj, dPrime_four_mul (by omega), regQ_succ_of_epsSeq_eq_zero hk,
          dPrime_ePrimeCand_three_mul_add_two]
      · omega
    · rw [show 3 * k + 4 - 1 = 3 * k + 3 by omega] at hj1
      rw [ePrimeCand_three_mul_add_three] at hj1
      rw [ePrimeCand_three_mul_add_four] at hj2
      omega

/-- At index `1`, `ePrime 1 = 1`. -/
theorem ePrime_one : ePrime 1 = 1 := by
  rw [ePrime_eq_cand, ePrimeCand_one]

/-- At indices `3 * k + 2`, `ePrime (3 * k + 2) = 4 * k + 2`. -/
theorem ePrime_three_mul_add_two (k : ℕ) : ePrime (3 * k + 2) = 4 * k + 2 := by
  rw [ePrime_eq_cand, ePrimeCand_three_mul_add_two]

/-- At indices `3 * k + 3`, `ePrime (3 * k + 3) = 4 * k + 4 - epsSeq k`. -/
theorem ePrime_three_mul_add_three (k : ℕ) : ePrime (3 * k + 3) = 4 * k + 4 - epsSeq k := by
  rw [ePrime_eq_cand, ePrimeCand_three_mul_add_three]

/-- At indices `3 * k + 4`, `ePrime (3 * k + 4) = 4 * k + 5 - epsSeq k`. -/
theorem ePrime_three_mul_add_four (k : ℕ) : ePrime (3 * k + 4) = 4 * k + 5 - epsSeq k := by
  rw [ePrime_eq_cand, ePrimeCand_three_mul_add_four]

/-- At index `1`, `sPrime 1 = 1`. -/
theorem sPrime_one : sPrime 1 = 1 := by
  simp [sPrime_succ]

/-- At index `2`, `sPrime 2 = 2`. -/
theorem sPrime_two : sPrime 2 = 2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, sPrime_succ, ePrime_one]

/-- At indices `3 * k + 3`, `sPrime (3 * k + 3) = 4 * k + 3`. -/
theorem sPrime_three_mul_add_three (k : ℕ) : sPrime (3 * k + 3) = 4 * k + 3 := by
  rw [show 3 * k + 3 = (3 * k + 2) + 1 by ring, sPrime_succ, ePrime_three_mul_add_two]

/-- At indices `3 * k + 4`, `sPrime (3 * k + 4) = 4 * k + 5 - epsSeq k`. -/
theorem sPrime_three_mul_add_four (k : ℕ) : sPrime (3 * k + 4) = 4 * k + 5 - epsSeq k := by
  rw [show 3 * k + 4 = (3 * k + 3) + 1 by ring, sPrime_succ, ePrime_three_mul_add_three]
  have := epsSeq_le_one k
  omega

/-- At indices `3 * k + 5`, `sPrime (3 * k + 5) = 4 * k + 6 - epsSeq k`. -/
theorem sPrime_three_mul_add_five (k : ℕ) : sPrime (3 * k + 5) = 4 * k + 6 - epsSeq k := by
  rw [show 3 * k + 5 = (3 * k + 4) + 1 by ring, sPrime_succ, ePrime_three_mul_add_four]
  have := epsSeq_le_one k
  omega

/-- At index `1`, `bSeq 1 = 1`. -/
theorem bSeq_one : bSeq 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, bSeq_succ, ePrime_one, ePrime_zero]

/-- At index `2`, `bSeq 2 = 1`. -/
theorem bSeq_two : bSeq 2 = 1 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, bSeq_succ,
    show 1 + 1 = 3 * 0 + 2 by rfl, ePrime_three_mul_add_two, ePrime_one]

/-- At indices `3 * k + 3`, `bSeq (3 * k + 3) = 2 - epsSeq k`. -/
theorem bSeq_three_mul_add_three (k : ℕ) : bSeq (3 * k + 3) = 2 - epsSeq k := by
  rw [show 3 * k + 3 = (3 * k + 2) + 1 by ring, bSeq_succ,
    ePrime_three_mul_add_three, ePrime_three_mul_add_two]
  have := epsSeq_le_one k
  omega

/-- At indices `3 * k + 4`, `bSeq (3 * k + 4) = 1`. -/
theorem bSeq_three_mul_add_four (k : ℕ) : bSeq (3 * k + 4) = 1 := by
  rw [show 3 * k + 4 = (3 * k + 3) + 1 by ring, bSeq_succ,
    ePrime_three_mul_add_four, ePrime_three_mul_add_three]
  have := epsSeq_le_one k
  omega

/-- At indices `3 * k + 5`, `bSeq (3 * k + 5) = 1 + epsSeq k`. -/
theorem bSeq_three_mul_add_five (k : ℕ) : bSeq (3 * k + 5) = 1 + epsSeq k := by
  rw [show 3 * k + 5 = (3 * k + 4) + 1 by ring, bSeq_succ,
    show 3 * k + 4 + 1 = 3 * (k + 1) + 2 by ring,
    ePrime_three_mul_add_two, ePrime_three_mul_add_four]
  have := epsSeq_le_one k
  omega

/-- Every positive run length `bSeq n` (`n ≥ 1`) is `1` or `2`. -/
theorem bSeq_eq_one_or_two {n : ℕ} (hn : 1 ≤ n) : bSeq n = 1 ∨ bSeq n = 2 := by
  rcases nat_cases_mod_three n with rfl | rfl | ⟨k, rfl | rfl | rfl⟩
  · omega
  · exact Or.inl bSeq_one
  · rcases eq_or_ne k 0 with rfl | hk0
    · exact Or.inl bSeq_two
    · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      rw [show 3 * (t + 1) + 2 = 3 * t + 5 by ring, bSeq_three_mul_add_five]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one t) with ht | ht <;> simp [ht]
  · rw [bSeq_three_mul_add_three]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one k) with hk | hk <;> simp [hk]
  · exact Or.inl (bSeq_three_mul_add_four k)

/-- The `n`-th run endpoint `ePrime n` equals the prefix sum of `bSeq 1, ..., bSeq n`. -/
theorem ePrime_eq_sum_bSeq (n : ℕ) :
    ePrime n = ∑ i ∈ Finset.Icc 1 n, bSeq i :=
  (InfiniteWord.sum_runLength_eq_runEnd dPrime n).symm

/-! ### 4. Six-Run / Twelve-Block Characterization of `eSeq`, `sSeq`, `rSeq`, and `sigmaSeq` -/

/-- The sequence `bSeq` has finite runs. -/
theorem hasFiniteRuns_bSeq : InfiniteWord.HasFiniteRuns bSeq := by
  rw [InfiniteWord.hasFiniteRuns_iff]
  intro m hm
  refine ⟨3 * (4 * m) + 3, by omega, ?_⟩
  rw [show 3 * (4 * m) + 3 + 1 = 3 * (4 * m) + 4 by ring,
    bSeq_three_mul_add_four, bSeq_three_mul_add_three,
    show 4 * m = 2 * (2 * m) by ring, epsSeq_two_mul]
  simp

private lemma epsSeq_four_mul (r : ℕ) : epsSeq (4 * r) = 0 := by
  rw [show 4 * r = 2 * (2 * r) by ring, epsSeq_two_mul]
  simp

private lemma epsSeq_four_mul_add_one (r : ℕ) : epsSeq (4 * r + 1) = 1 - epsSeq (2 * r) := by
  rw [show 4 * r + 1 = 2 * (2 * r) + 1 by ring, epsSeq_two_mul_add_one,
    epsSeq_two_mul, regQ_two_mul_add_one]

private lemma epsSeq_four_mul_add_two (r : ℕ) : epsSeq (4 * r + 2) = 1 := by
  rw [show 4 * r + 2 = 2 * (2 * r + 1) by ring, epsSeq_two_mul]
  omega

private lemma epsSeq_four_mul_add_three (r : ℕ) : epsSeq (4 * r + 3) = epsSeq (2 * r + 1) := by
  rw [show 4 * r + 3 = 2 * (2 * r + 1) + 1 by ring, epsSeq_two_mul_add_one,
    epsSeq_two_mul_add_one, show 2 * r + 1 + 1 = 2 * (r + 1) by ring, regQ_two_mul]

private lemma bSeq_three : bSeq 3 = 2 := by
  rw [show (3 : ℕ) = 3 * 0 + 3 by rfl, bSeq_three_mul_add_three, epsSeq_zero]

private lemma bSeq_twelve_mul_add_four (r : ℕ) : bSeq (12 * r + 4) = 1 := by
  rw [show 12 * r + 4 = 3 * (4 * r) + 4 by ring, bSeq_three_mul_add_four]

private lemma bSeq_twelve_mul_add_five (r : ℕ) : bSeq (12 * r + 5) = 1 := by
  rw [show 12 * r + 5 = 3 * (4 * r) + 5 by ring, bSeq_three_mul_add_five, epsSeq_four_mul]

private lemma bSeq_twelve_mul_add_six (r : ℕ) : bSeq (12 * r + 6) = 1 + epsSeq (2 * r) := by
  rw [show 12 * r + 6 = 3 * (4 * r + 1) + 3 by ring, bSeq_three_mul_add_three,
    epsSeq_four_mul_add_one]
  have := epsSeq_le_one (2 * r)
  omega

private lemma bSeq_twelve_mul_add_seven (r : ℕ) : bSeq (12 * r + 7) = 1 := by
  rw [show 12 * r + 7 = 3 * (4 * r + 1) + 4 by ring, bSeq_three_mul_add_four]

private lemma bSeq_twelve_mul_add_eight (r : ℕ) : bSeq (12 * r + 8) = 2 - epsSeq (2 * r) := by
  rw [show 12 * r + 8 = 3 * (4 * r + 1) + 5 by ring, bSeq_three_mul_add_five,
    epsSeq_four_mul_add_one]
  have := epsSeq_le_one (2 * r)
  omega

private lemma bSeq_twelve_mul_add_nine (r : ℕ) : bSeq (12 * r + 9) = 1 := by
  rw [show 12 * r + 9 = 3 * (4 * r + 2) + 3 by ring, bSeq_three_mul_add_three,
    epsSeq_four_mul_add_two]

private lemma bSeq_twelve_mul_add_ten (r : ℕ) : bSeq (12 * r + 10) = 1 := by
  rw [show 12 * r + 10 = 3 * (4 * r + 2) + 4 by ring, bSeq_three_mul_add_four]

private lemma bSeq_twelve_mul_add_eleven (r : ℕ) : bSeq (12 * r + 11) = 2 := by
  rw [show 12 * r + 11 = 3 * (4 * r + 2) + 5 by ring, bSeq_three_mul_add_five,
    epsSeq_four_mul_add_two]

private lemma bSeq_twelve_mul_add_twelve (r : ℕ) :
    bSeq (12 * r + 12) = 2 - epsSeq (2 * r + 1) := by
  rw [show 12 * r + 12 = 3 * (4 * r + 3) + 3 by ring, bSeq_three_mul_add_three,
    epsSeq_four_mul_add_three]

private lemma bSeq_twelve_mul_add_thirteen (r : ℕ) : bSeq (12 * r + 13) = 1 := by
  rw [show 12 * r + 13 = 3 * (4 * r + 3) + 4 by ring, bSeq_three_mul_add_four]

private lemma bSeq_twelve_mul_add_fourteen (r : ℕ) :
    bSeq (12 * r + 14) = 1 + epsSeq (2 * r + 1) := by
  rw [show 12 * r + 14 = 3 * (4 * r + 3) + 5 by ring, bSeq_three_mul_add_five,
    epsSeq_four_mul_add_three]

private lemma bSeq_twelve_mul_add_fifteen (r : ℕ) : bSeq (12 * r + 15) = 2 := by
  rw [show 12 * r + 15 = 3 * (4 * (r + 1)) + 3 by ring, bSeq_three_mul_add_three,
    epsSeq_four_mul]

private def eSeqBlock (r : ℕ) : Fin 6 → ℕ
  | 0 => 12 * r + 7 - 2 * epsSeq (2 * r)
  | 1 => 12 * r + 8 - 2 * epsSeq (2 * r)
  | 2 => 12 * r + 10
  | 3 => 12 * r + 12 - epsSeq (2 * r + 1)
  | 4 => 12 * r + 14 - epsSeq (2 * r + 1)
  | 5 => 12 * r + 15

private def eSeqCand : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | n + 3 => eSeqBlock (n / 6) ⟨n % 6, Nat.mod_lt _ (by omega)⟩

private lemma eSeqCand_add_three (r : ℕ) (rem : Fin 6) :
    eSeqCand (6 * r + 3 + rem.val) = eSeqBlock r rem := by
  have hdiv : (6 * r + rem.val) / 6 = r := by omega
  have hmod : (6 * r + rem.val) % 6 = rem.val := by omega
  rw [show 6 * r + 3 + rem.val = (6 * r + rem.val) + 3 by ring, eSeqCand]
  simp only [hdiv, hmod, Fin.eta]

private lemma eSeqCand_six_mul_add_three (r : ℕ) :
    eSeqCand (6 * r + 3) = 12 * r + 7 - 2 * epsSeq (2 * r) :=
  eSeqCand_add_three r 0

private lemma eSeqCand_six_mul_add_four (r : ℕ) :
    eSeqCand (6 * r + 4) = 12 * r + 8 - 2 * epsSeq (2 * r) :=
  eSeqCand_add_three r 1

private lemma eSeqCand_six_mul_add_five (r : ℕ) :
    eSeqCand (6 * r + 5) = 12 * r + 10 :=
  eSeqCand_add_three r 2

private lemma eSeqCand_six_mul_add_six (r : ℕ) :
    eSeqCand (6 * r + 6) = 12 * r + 12 - epsSeq (2 * r + 1) :=
  eSeqCand_add_three r 3

private lemma eSeqCand_six_mul_add_seven (r : ℕ) :
    eSeqCand (6 * r + 7) = 12 * r + 14 - epsSeq (2 * r + 1) :=
  eSeqCand_add_three r 4

private lemma eSeqCand_six_mul_add_eight (r : ℕ) :
    eSeqCand (6 * r + 8) = 12 * r + 15 :=
  eSeqCand_add_three r 5

private lemma nat_cases_mod_six (n : ℕ) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ ∃ r : ℕ,
      n = 6 * r + 3 ∨ n = 6 * r + 4 ∨ n = 6 * r + 5 ∨
      n = 6 * r + 6 ∨ n = 6 * r + 7 ∨ n = 6 * r + 8 := by
  rcases lt_trichotomy n 2 with hn0 | rfl | hn3
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hn0 with hn0' | rfl
    · exact Or.inl (Nat.lt_one_iff.mp hn0')
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · refine Or.inr (Or.inr (Or.inr ⟨(n - 3) / 6, ?_⟩))
    have hmod : (n - 3) % 6 < 6 := Nat.mod_lt _ (by omega)
    omega

private def altOneTwo (n : ℕ) : ℕ :=
  if n % 2 = 1 then 2 else 1

private lemma altOneTwo_odd (k : ℕ) : altOneTwo (2 * k + 1) = 2 := by
  unfold altOneTwo
  rw [ite_eq_left_iff.mpr (by omega)]

private lemma altOneTwo_even (k : ℕ) : altOneTwo (2 * k) = 1 := by
  unfold altOneTwo
  rw [ite_eq_right_iff.mpr (by omega)]

private lemma altOneTwo_ne_pred {m : ℕ} (hm : 1 ≤ m) :
    altOneTwo m ≠ altOneTwo (m - 1) := by
  unfold altOneTwo
  split_ifs <;> omega

private lemma bSeq_eSeqCand_succ (n : ℕ) :
    bSeq (eSeqCand n + 1) = altOneTwo n := by
  rcases nat_cases_mod_six n with rfl | rfl | rfl | ⟨r, rfl | rfl | rfl | rfl | rfl | rfl⟩
  · simp [eSeqCand, bSeq_one, altOneTwo]
  · simp [eSeqCand, bSeq_three, altOneTwo]
  · simp [eSeqCand, show (3 : ℕ) + 1 = 12 * 0 + 4 by rfl,
      bSeq_twelve_mul_add_four, altOneTwo]
  · rw [eSeqCand_six_mul_add_three, show 6 * r + 3 = 2 * (3 * r + 1) + 1 by ring, altOneTwo_odd]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r)) with hu | hu
    · rw [hu, mul_zero, Nat.sub_zero, show 12 * r + 7 + 1 = 12 * r + 8 by ring,
        bSeq_twelve_mul_add_eight, hu]
    · rw [hu, mul_one, show 12 * r + 7 - 2 + 1 = 12 * r + 6 by omega,
        bSeq_twelve_mul_add_six, hu]
  · rw [eSeqCand_six_mul_add_four, show 6 * r + 4 = 2 * (3 * r + 2) by ring, altOneTwo_even]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r)) with hu | hu
    · rw [hu, mul_zero, Nat.sub_zero, show 12 * r + 8 + 1 = 12 * r + 9 by ring,
        bSeq_twelve_mul_add_nine]
    · rw [hu, mul_one, show 12 * r + 8 - 2 + 1 = 12 * r + 7 by omega,
        bSeq_twelve_mul_add_seven]
  · rw [eSeqCand_six_mul_add_five, show 6 * r + 5 = 2 * (3 * r + 2) + 1 by ring, altOneTwo_odd,
      show 12 * r + 10 + 1 = 12 * r + 11 by ring, bSeq_twelve_mul_add_eleven]
  · rw [eSeqCand_six_mul_add_six, show 6 * r + 6 = 2 * (3 * r + 3) by ring, altOneTwo_even]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r + 1)) with hv | hv
    · rw [hv, Nat.sub_zero, show 12 * r + 12 + 1 = 12 * r + 13 by ring,
        bSeq_twelve_mul_add_thirteen]
    · rw [hv, show 12 * r + 12 - 1 + 1 = 12 * r + 12 by omega,
        bSeq_twelve_mul_add_twelve, hv]
  · rw [eSeqCand_six_mul_add_seven, show 6 * r + 7 = 2 * (3 * r + 3) + 1 by ring, altOneTwo_odd]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r + 1)) with hv | hv
    · rw [hv, Nat.sub_zero, show 12 * r + 14 + 1 = 12 * r + 15 by ring,
        bSeq_twelve_mul_add_fifteen]
    · rw [hv, show 12 * r + 14 - 1 + 1 = 12 * r + 14 by omega,
        bSeq_twelve_mul_add_fourteen, hv]
  · rw [eSeqCand_six_mul_add_eight, show 6 * r + 8 = 2 * (3 * r + 4) by ring, altOneTwo_even,
      show 12 * r + 15 + 1 = 12 * (r + 1) + 4 by ring, bSeq_twelve_mul_add_four]

private lemma eSeq_eq_cand (n : ℕ) : eSeq n = eSeqCand n := by
  rw [eSeq_def]
  refine InfiniteWord.runEnd_eq_of_spec' rfl ?_ ?_ ?_ n
  · intro m
    rcases nat_cases_mod_six m with rfl | rfl | rfl | ⟨r, rfl | rfl | rfl | rfl | rfl | rfl⟩
    · simp [eSeqCand]
    · simp [eSeqCand]
    · have h0 : eSeqCand 2 < eSeqCand (6 * 0 + 3) := by
        rw [eSeqCand_six_mul_add_three]
        simp [eSeqCand]
      exact h0
    · rw [eSeqCand_six_mul_add_three, eSeqCand_six_mul_add_four]
      have := epsSeq_le_one (2 * r)
      omega
    · rw [eSeqCand_six_mul_add_four, eSeqCand_six_mul_add_five]
      have := epsSeq_le_one (2 * r)
      omega
    · rw [eSeqCand_six_mul_add_five, eSeqCand_six_mul_add_six]
      have := epsSeq_le_one (2 * r + 1)
      omega
    · rw [eSeqCand_six_mul_add_six, eSeqCand_six_mul_add_seven]
      have := epsSeq_le_one (2 * r + 1)
      omega
    · rw [eSeqCand_six_mul_add_seven, eSeqCand_six_mul_add_eight]
      have := epsSeq_le_one (2 * r + 1)
      omega
    · rw [eSeqCand_six_mul_add_eight, show 6 * r + 8 + 1 = 6 * (r + 1) + 3 by ring,
        eSeqCand_six_mul_add_three]
      have := epsSeq_le_one (2 * (r + 1))
      omega
  · intro m hm
    rw [bSeq_eSeqCand_succ, bSeq_eSeqCand_succ]
    exact altOneTwo_ne_pred hm
  · intro m j hm hj1 hj2
    rcases nat_cases_mod_six m with rfl | rfl | rfl | ⟨r, rfl | rfl | rfl | rfl | rfl | rfl⟩
    · omega
    · simp only [Nat.sub_self, eSeqCand] at hj1 hj2
      have hj : j = 2 := by omega
      rw [hj, bSeq_two, show (1 : ℕ) - 1 = 0 by rfl, bSeq_eSeqCand_succ]
      rfl
    · simp only [Nat.reduceSub, eSeqCand] at hj1 hj2
      omega
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r)) with hu | hu
      · rcases eq_or_ne r 0 with rfl | hr0
        · rw [show 6 * 0 + 3 - 1 = 2 by rfl] at hj1 ⊢
          rw [show 6 * 0 + 3 = 6 * 0 + 3 by rfl, eSeqCand_six_mul_add_three] at hj2
          simp only [eSeqCand, hu] at hj1 hj2
          rw [bSeq_eSeqCand_succ, show (2 : ℕ) = 2 * 1 by rfl, altOneTwo_even]
          rcases (by omega : j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl
          · rw [show (5 : ℕ) = 12 * 0 + 5 by rfl, bSeq_twelve_mul_add_five]
          · rw [show (6 : ℕ) = 12 * 0 + 6 by rfl, bSeq_twelve_mul_add_six, hu]
          · rw [show (7 : ℕ) = 12 * 0 + 7 by rfl, bSeq_twelve_mul_add_seven]
        · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
          rw [show 6 * (t + 1) + 3 - 1 = 6 * t + 8 by omega] at hj1 ⊢
          rw [eSeqCand_six_mul_add_eight] at hj1
          rw [eSeqCand_six_mul_add_three, hu] at hj2
          rw [bSeq_eSeqCand_succ, show 6 * t + 8 = 2 * (3 * t + 4) by ring, altOneTwo_even]
          rcases (by omega : j = 12 * (t + 1) + 5 ∨ j = 12 * (t + 1) + 6 ∨
              j = 12 * (t + 1) + 7) with rfl | rfl | rfl
          · rw [bSeq_twelve_mul_add_five]
          · rw [bSeq_twelve_mul_add_six, hu]
          · rw [bSeq_twelve_mul_add_seven]
      · rcases eq_or_ne r 0 with rfl | hr0
        · rw [show 6 * 0 + 3 - 1 = 2 by rfl] at hj1 ⊢
          rw [show 6 * 0 + 3 = 6 * 0 + 3 by rfl, eSeqCand_six_mul_add_three] at hj2
          simp only [eSeqCand, hu] at hj1 hj2
          have hj : j = 5 := by omega
          rw [hj, bSeq_eSeqCand_succ, show (5 : ℕ) = 12 * 0 + 5 by rfl, bSeq_twelve_mul_add_five]
          rfl
        · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
          rw [show 6 * (t + 1) + 3 - 1 = 6 * t + 8 by omega] at hj1 ⊢
          rw [eSeqCand_six_mul_add_eight] at hj1
          rw [eSeqCand_six_mul_add_three, hu] at hj2
          have hj : j = 12 * (t + 1) + 5 := by omega
          rw [hj, bSeq_eSeqCand_succ, show 6 * t + 8 = 2 * (3 * t + 4) by ring,
            altOneTwo_even, bSeq_twelve_mul_add_five]
    · rw [show 6 * r + 4 - 1 = 6 * r + 3 by omega] at hj1
      rw [eSeqCand_six_mul_add_three] at hj1
      rw [eSeqCand_six_mul_add_four] at hj2
      omega
    · rw [show 6 * r + 5 - 1 = 6 * r + 4 by omega] at hj1 ⊢
      rw [eSeqCand_six_mul_add_four] at hj1
      rw [eSeqCand_six_mul_add_five] at hj2
      rw [bSeq_eSeqCand_succ, show 6 * r + 4 = 2 * (3 * r + 2) by ring, altOneTwo_even]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r)) with hu | hu
      · rw [hu] at hj1
        have hj : j = 12 * r + 10 := by omega
        rw [hj, bSeq_twelve_mul_add_ten]
      · rw [hu] at hj1
        rcases (by omega : j = 12 * r + 8 ∨ j = 12 * r + 9 ∨ j = 12 * r + 10) with
          rfl | rfl | rfl
        · rw [bSeq_twelve_mul_add_eight, hu]
        · rw [bSeq_twelve_mul_add_nine]
        · rw [bSeq_twelve_mul_add_ten]
    · rw [show 6 * r + 6 - 1 = 6 * r + 5 by omega] at hj1 ⊢
      rw [eSeqCand_six_mul_add_five] at hj1
      rw [eSeqCand_six_mul_add_six] at hj2
      rw [bSeq_eSeqCand_succ, show 6 * r + 5 = 2 * (3 * r + 2) + 1 by ring, altOneTwo_odd]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r + 1)) with hv | hv
      · rw [hv] at hj2
        have hj : j = 12 * r + 12 := by omega
        rw [hj, bSeq_twelve_mul_add_twelve, hv]
      · omega
    · rw [show 6 * r + 7 - 1 = 6 * r + 6 by omega] at hj1 ⊢
      rw [eSeqCand_six_mul_add_six] at hj1
      rw [eSeqCand_six_mul_add_seven] at hj2
      rw [bSeq_eSeqCand_succ, show 6 * r + 6 = 2 * (3 * r + 3) by ring, altOneTwo_even]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r + 1)) with hv | hv
      · rw [hv] at hj1 hj2
        have hj : j = 12 * r + 14 := by omega
        rw [hj, bSeq_twelve_mul_add_fourteen, hv]
      · rw [hv] at hj1 hj2
        have hj : j = 12 * r + 13 := by omega
        rw [hj, bSeq_twelve_mul_add_thirteen]
    · rw [show 6 * r + 8 - 1 = 6 * r + 7 by omega] at hj1 ⊢
      rw [eSeqCand_six_mul_add_seven] at hj1
      rw [eSeqCand_six_mul_add_eight] at hj2
      rw [bSeq_eSeqCand_succ, show 6 * r + 7 = 2 * (3 * r + 3) + 1 by ring, altOneTwo_odd]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r + 1)) with hv | hv
      · omega
      · rw [hv] at hj1
        have hj : j = 12 * r + 15 := by omega
        rw [hj, bSeq_twelve_mul_add_fifteen]

/-- At index `1`, `eSeq 1 = 2`. -/
theorem eSeq_one : eSeq 1 = 2 := by
  rw [eSeq_eq_cand, eSeqCand]

/-- At index `2`, `eSeq 2 = 3`. -/
theorem eSeq_two : eSeq 2 = 3 := by
  rw [eSeq_eq_cand, eSeqCand]

/-- At indices `6 * r + 3`, `eSeq (6 * r + 3) = 12 * r + 7 - 2 * epsSeq (2 * r)`. -/
theorem eSeq_six_mul_add_three (r : ℕ) :
    eSeq (6 * r + 3) = 12 * r + 7 - 2 * epsSeq (2 * r) := by
  rw [eSeq_eq_cand, show 6 * r + 3 = 6 * r + 3 + (0 : Fin 6).val by rfl, eSeqCand_add_three]
  rfl

/-- At indices `6 * r + 4`, `eSeq (6 * r + 4) = 12 * r + 8 - 2 * epsSeq (2 * r)`. -/
theorem eSeq_six_mul_add_four (r : ℕ) :
    eSeq (6 * r + 4) = 12 * r + 8 - 2 * epsSeq (2 * r) := by
  rw [eSeq_eq_cand, show 6 * r + 4 = 6 * r + 3 + (1 : Fin 6).val by rfl, eSeqCand_add_three]
  rfl

/-- At indices `6 * r + 5`, `eSeq (6 * r + 5) = 12 * r + 10`. -/
theorem eSeq_six_mul_add_five (r : ℕ) :
    eSeq (6 * r + 5) = 12 * r + 10 := by
  rw [eSeq_eq_cand, show 6 * r + 5 = 6 * r + 3 + (2 : Fin 6).val by rfl, eSeqCand_add_three]
  rfl

/-- At indices `6 * r + 6`, `eSeq (6 * r + 6) = 12 * r + 12 - epsSeq (2 * r + 1)`. -/
theorem eSeq_six_mul_add_six (r : ℕ) :
    eSeq (6 * r + 6) = 12 * r + 12 - epsSeq (2 * r + 1) := by
  rw [eSeq_eq_cand, show 6 * r + 6 = 6 * r + 3 + (3 : Fin 6).val by rfl, eSeqCand_add_three]
  rfl

/-- At indices `6 * r + 7`, `eSeq (6 * r + 7) = 12 * r + 14 - epsSeq (2 * r + 1)`. -/
theorem eSeq_six_mul_add_seven (r : ℕ) :
    eSeq (6 * r + 7) = 12 * r + 14 - epsSeq (2 * r + 1) := by
  rw [eSeq_eq_cand, show 6 * r + 7 = 6 * r + 3 + (4 : Fin 6).val by rfl, eSeqCand_add_three]
  rfl

/-- At indices `6 * r + 8`, `eSeq (6 * r + 8) = 12 * r + 15`. -/
theorem eSeq_six_mul_add_eight (r : ℕ) :
    eSeq (6 * r + 8) = 12 * r + 15 := by
  rw [eSeq_eq_cand, show 6 * r + 8 = 6 * r + 3 + (5 : Fin 6).val by rfl, eSeqCand_add_three]
  rfl

/-- At index `1`, `sSeq 1 = 1`. -/
theorem sSeq_one : sSeq 1 = 1 := by
  simp [sSeq_succ]

/-- At index `2`, `sSeq 2 = 3`. -/
theorem sSeq_two : sSeq 2 = 3 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, sSeq_succ, eSeq_one]

/-- At indices `6 * r + 3`, `sSeq (6 * r + 3) = 12 * r + 4`. -/
theorem sSeq_six_mul_add_three (r : ℕ) : sSeq (6 * r + 3) = 12 * r + 4 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [show 6 * 0 + 3 = 2 + 1 by rfl, sSeq_succ, eSeq_two]
  · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    rw [show 6 * (t + 1) + 3 = (6 * t + 8) + 1 by ring, sSeq_succ, eSeq_six_mul_add_eight]
    ring

/-- At indices `6 * r + 4`, `sSeq (6 * r + 4) = 12 * r + 8 - 2 * epsSeq (2 * r)`. -/
theorem sSeq_six_mul_add_four (r : ℕ) :
    sSeq (6 * r + 4) = 12 * r + 8 - 2 * epsSeq (2 * r) := by
  rw [show 6 * r + 4 = (6 * r + 3) + 1 by ring, sSeq_succ, eSeq_six_mul_add_three]
  have := epsSeq_le_one (2 * r)
  omega

/-- At indices `6 * r + 5`, `sSeq (6 * r + 5) = 12 * r + 9 - 2 * epsSeq (2 * r)`. -/
theorem sSeq_six_mul_add_five (r : ℕ) :
    sSeq (6 * r + 5) = 12 * r + 9 - 2 * epsSeq (2 * r) := by
  rw [show 6 * r + 5 = (6 * r + 4) + 1 by ring, sSeq_succ, eSeq_six_mul_add_four]
  have := epsSeq_le_one (2 * r)
  omega

/-- At indices `6 * r + 6`, `sSeq (6 * r + 6) = 12 * r + 11`. -/
theorem sSeq_six_mul_add_six (r : ℕ) : sSeq (6 * r + 6) = 12 * r + 11 := by
  rw [show 6 * r + 6 = (6 * r + 5) + 1 by ring, sSeq_succ, eSeq_six_mul_add_five]

/-- At indices `6 * r + 7`, `sSeq (6 * r + 7) = 12 * r + 13 - epsSeq (2 * r + 1)`. -/
theorem sSeq_six_mul_add_seven (r : ℕ) :
    sSeq (6 * r + 7) = 12 * r + 13 - epsSeq (2 * r + 1) := by
  rw [show 6 * r + 7 = (6 * r + 6) + 1 by ring, sSeq_succ, eSeq_six_mul_add_six]
  have := epsSeq_le_one (2 * r + 1)
  omega

/-- At indices `6 * r + 8`, `sSeq (6 * r + 8) = 12 * r + 15 - epsSeq (2 * r + 1)`. -/
theorem sSeq_six_mul_add_eight (r : ℕ) :
    sSeq (6 * r + 8) = 12 * r + 15 - epsSeq (2 * r + 1) := by
  rw [show 6 * r + 8 = (6 * r + 7) + 1 by ring, sSeq_succ, eSeq_six_mul_add_seven]
  have := epsSeq_le_one (2 * r + 1)
  omega

/-- At index `1`, `rSeq 1 = 2`. -/
theorem rSeq_one : rSeq 1 = 2 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, rSeq_succ, eSeq_one, eSeq_zero]

/-- At index `2`, `rSeq 2 = 1`. -/
theorem rSeq_two : rSeq 2 = 1 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, rSeq_succ, eSeq_two, eSeq_one]

/-- At indices `6 * r + 3`, `rSeq (6 * r + 3) = 4 - 2 * epsSeq (2 * r)`. -/
theorem rSeq_six_mul_add_three (r : ℕ) :
    rSeq (6 * r + 3) = 4 - 2 * epsSeq (2 * r) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [show 6 * 0 + 3 = 2 + 1 by rfl, rSeq_succ,
      show 2 + 1 = 6 * 0 + 3 by rfl, eSeq_six_mul_add_three, eSeq_two, epsSeq_zero]
  · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    rw [show 6 * (t + 1) + 3 = (6 * t + 8) + 1 by ring, rSeq_succ,
      show 6 * t + 8 + 1 = 6 * (t + 1) + 3 by ring,
      eSeq_six_mul_add_three, eSeq_six_mul_add_eight]
    have := epsSeq_le_one (2 * (t + 1))
    omega

/-- At indices `6 * r + 4`, `rSeq (6 * r + 4) = 1`. -/
theorem rSeq_six_mul_add_four (r : ℕ) : rSeq (6 * r + 4) = 1 := by
  rw [show 6 * r + 4 = (6 * r + 3) + 1 by ring, rSeq_succ,
    eSeq_six_mul_add_four, eSeq_six_mul_add_three]
  have := epsSeq_le_one (2 * r)
  omega

/-- At indices `6 * r + 5`, `rSeq (6 * r + 5) = 2 + 2 * epsSeq (2 * r)`. -/
theorem rSeq_six_mul_add_five (r : ℕ) :
    rSeq (6 * r + 5) = 2 + 2 * epsSeq (2 * r) := by
  rw [show 6 * r + 5 = (6 * r + 4) + 1 by ring, rSeq_succ,
    eSeq_six_mul_add_five, eSeq_six_mul_add_four]
  have := epsSeq_le_one (2 * r)
  omega

/-- At indices `6 * r + 6`, `rSeq (6 * r + 6) = 2 - epsSeq (2 * r + 1)`. -/
theorem rSeq_six_mul_add_six (r : ℕ) :
    rSeq (6 * r + 6) = 2 - epsSeq (2 * r + 1) := by
  rw [show 6 * r + 6 = (6 * r + 5) + 1 by ring, rSeq_succ,
    eSeq_six_mul_add_six, eSeq_six_mul_add_five]
  have := epsSeq_le_one (2 * r + 1)
  omega

/-- At indices `6 * r + 7`, `rSeq (6 * r + 7) = 2`. -/
theorem rSeq_six_mul_add_seven (r : ℕ) : rSeq (6 * r + 7) = 2 := by
  rw [show 6 * r + 7 = (6 * r + 6) + 1 by ring, rSeq_succ,
    eSeq_six_mul_add_seven, eSeq_six_mul_add_six]
  have := epsSeq_le_one (2 * r + 1)
  omega

/-- At indices `6 * r + 8`, `rSeq (6 * r + 8) = 1 + epsSeq (2 * r + 1)`. -/
theorem rSeq_six_mul_add_eight (r : ℕ) :
    rSeq (6 * r + 8) = 1 + epsSeq (2 * r + 1) := by
  rw [show 6 * r + 8 = (6 * r + 7) + 1 by ring, rSeq_succ,
    eSeq_six_mul_add_eight, eSeq_six_mul_add_seven]
  have := epsSeq_le_one (2 * r + 1)
  omega

/-- Every positive run length `rSeq n` (`n ≥ 1`) lies in `{1, 2, 4}`. -/
theorem rSeq_mem_one_two_four {n : ℕ} (hn : 1 ≤ n) :
    rSeq n = 1 ∨ rSeq n = 2 ∨ rSeq n = 4 := by
  rcases nat_cases_mod_six n with rfl | rfl | rfl | ⟨r, rfl | rfl | rfl | rfl | rfl | rfl⟩
  · omega
  · exact Or.inr (Or.inl rSeq_one)
  · exact Or.inl rSeq_two
  · rw [rSeq_six_mul_add_three]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r)) with h | h <;> simp [h]
  · rw [rSeq_six_mul_add_four]
    exact Or.inl rfl
  · rw [rSeq_six_mul_add_five]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r)) with h | h <;> simp [h]
  · rw [rSeq_six_mul_add_six]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r + 1)) with h | h <;>
      · rw [h]; simp
  · rw [rSeq_six_mul_add_seven]
    exact Or.inr (Or.inl rfl)
  · rw [rSeq_six_mul_add_eight]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one (2 * r + 1)) with h | h <;>
      · rw [h]; simp

/-- The `n`-th run endpoint `eSeq n` equals the prefix sum of `rSeq 1, ..., rSeq n`. -/
theorem eSeq_eq_sum_rSeq (n : ℕ) :
    eSeq n = ∑ i ∈ Finset.Icc 1 n, rSeq i :=
  (InfiniteWord.sum_runLength_eq_runEnd bSeq n).symm

/-- Every odd-indexed run sum `sigmaSeq (2 * k + 1)` equals `rSeq (2 * k + 1)`. -/
theorem sigmaSeq_odd (k : ℕ) : sigmaSeq (2 * k + 1) = rSeq (2 * k + 1) := by
  rw [sigmaSeq_def, rSeq_def]
  exact InfiniteWord.runSum_one_two_odd hasFiniteRuns_bSeq (fun _ hn ↦ bSeq_eq_one_or_two hn)
    bSeq_one k

/-- Every even-indexed run sum `sigmaSeq (2 * k)` equals `2 * rSeq (2 * k)`. -/
theorem sigmaSeq_even (k : ℕ) : sigmaSeq (2 * k) = 2 * rSeq (2 * k) := by
  rw [sigmaSeq_def, rSeq_def]
  exact InfiniteWord.runSum_one_two_even hasFiniteRuns_bSeq (fun _ hn ↦ bSeq_eq_one_or_two hn)
    bSeq_one k

/-- **Self-generating identity**: for every `n ≥ 1`, `sigmaSeq n = 2 * bSeq n`. -/
theorem sigmaSeq_eq_two_mul_bSeq {n : ℕ} (hn : 1 ≤ n) : sigmaSeq n = 2 * bSeq n := by
  rcases nat_cases_mod_six n with rfl | rfl | rfl | ⟨r, rfl | rfl | rfl | rfl | rfl | rfl⟩
  · omega
  · rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, sigmaSeq_odd, rSeq_one, bSeq_one]
  · rw [show (2 : ℕ) = 2 * 1 by rfl, sigmaSeq_even, rSeq_two, bSeq_two]
  · have hu := epsSeq_le_one (2 * r)
    rw [show 6 * r + 3 = 2 * (3 * r + 1) + 1 by ring, sigmaSeq_odd,
      show 2 * (3 * r + 1) + 1 = 6 * r + 3 by ring, rSeq_six_mul_add_three,
      show 6 * r + 3 = 3 * (2 * r) + 3 by ring, bSeq_three_mul_add_three]
    omega
  · rw [show 6 * r + 4 = 2 * (3 * r + 2) by ring, sigmaSeq_even,
      show 2 * (3 * r + 2) = 6 * r + 4 by ring, rSeq_six_mul_add_four,
      show 6 * r + 4 = 3 * (2 * r) + 4 by ring, bSeq_three_mul_add_four]
  · have hu := epsSeq_le_one (2 * r)
    rw [show 6 * r + 5 = 2 * (3 * r + 2) + 1 by ring, sigmaSeq_odd,
      show 2 * (3 * r + 2) + 1 = 6 * r + 5 by ring, rSeq_six_mul_add_five,
      show 6 * r + 5 = 3 * (2 * r) + 5 by ring, bSeq_three_mul_add_five]
    omega
  · rw [show 6 * r + 6 = 2 * (3 * r + 3) by ring, sigmaSeq_even,
      show 2 * (3 * r + 3) = 6 * r + 6 by ring, rSeq_six_mul_add_six,
      show 6 * r + 6 = 3 * (2 * r + 1) + 3 by ring, bSeq_three_mul_add_three]
  · rw [show 6 * r + 7 = 2 * (3 * r + 3) + 1 by ring, sigmaSeq_odd,
      show 2 * (3 * r + 3) + 1 = 6 * r + 7 by ring, rSeq_six_mul_add_seven,
      show 6 * r + 7 = 3 * (2 * r + 1) + 4 by ring, bSeq_three_mul_add_four]
  · rw [show 6 * r + 8 = 2 * (3 * r + 4) by ring, sigmaSeq_even,
      show 2 * (3 * r + 4) = 6 * r + 8 by ring, rSeq_six_mul_add_eight,
      show 6 * r + 8 = 3 * (2 * r + 1) + 5 by ring, bSeq_three_mul_add_five]

/-! ### 5. Closed-Form Prefix Count `gSeq` and Table 1 Verification -/

/-- At index `1`, `gSeq 1 = 1`. -/
theorem gSeq_one : gSeq 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, gSeq_succ, gSeq_zero, bSeq_one]
  simp

/-- At indices `3 * k + 2`, `gSeq (3 * k + 2) = 2 * k + 2`. -/
theorem gSeq_three_mul_add_two (k : ℕ) : gSeq (3 * k + 2) = 2 * k + 2 := by
  induction k with
  | zero =>
    rw [show 3 * 0 + 2 = 1 + 1 by rfl, gSeq_succ, gSeq_one, bSeq_two]
    simp
  | succ k ih =>
    rw [show 3 * (k + 1) + 2 = (3 * k + 4) + 1 by ring, gSeq_succ,
      show 3 * k + 4 = (3 * k + 3) + 1 by ring, gSeq_succ,
      show 3 * k + 3 = (3 * k + 2) + 1 by ring, gSeq_succ, ih,
      show 3 * k + 2 + 1 = 3 * k + 3 by ring, bSeq_three_mul_add_three,
      show 3 * k + 3 + 1 = 3 * k + 4 by ring, bSeq_three_mul_add_four,
      show 3 * k + 4 + 1 = 3 * k + 5 by ring, bSeq_three_mul_add_five]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one k) with hk | hk <;>
      simp [hk] <;> omega

/-- At indices `3 * k + 3`, `gSeq (3 * k + 3) = 2 * k + 2 + epsSeq k`. -/
theorem gSeq_three_mul_add_three (k : ℕ) : gSeq (3 * k + 3) = 2 * k + 2 + epsSeq k := by
  rw [show 3 * k + 3 = (3 * k + 2) + 1 by ring, gSeq_succ,
    gSeq_three_mul_add_two, bSeq_three_mul_add_three]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (epsSeq_le_one k) with hk | hk <;> simp [hk]

/-- At indices `3 * k + 4`, `gSeq (3 * k + 4) = 2 * k + 3 + epsSeq k`. -/
theorem gSeq_three_mul_add_four (k : ℕ) : gSeq (3 * k + 4) = 2 * k + 3 + epsSeq k := by
  rw [show 3 * k + 4 = (3 * k + 3) + 1 by ring, gSeq_succ,
    gSeq_three_mul_add_three, bSeq_three_mul_add_four]
  simp only [↓reduceIte]
  omega

private lemma regQ_eval_0_to_19 :
    regQ 0 = 0 ∧ regQ 1 = 0 ∧ regQ 2 = 0 ∧ regQ 3 = 1 ∧ regQ 4 = 0 ∧
    regQ 5 = 0 ∧ regQ 6 = 1 ∧ regQ 7 = 1 ∧ regQ 8 = 0 ∧ regQ 9 = 0 ∧
    regQ 10 = 0 ∧ regQ 11 = 1 ∧ regQ 12 = 1 ∧ regQ 13 = 0 ∧ regQ 14 = 1 ∧
    regQ 15 = 1 ∧ regQ 16 = 0 ∧ regQ 17 = 0 ∧ regQ 18 = 0 ∧ regQ 19 = 1 := by
  have h1 : regQ 1 = 0 := by simpa using regQ_four_mul_add_one 0
  have h2 : regQ 2 = 0 := by simpa [h1] using regQ_two_mul 1
  have h3 : regQ 3 = 1 := by simpa using regQ_four_mul_add_three 0
  have h4 : regQ 4 = 0 := by simpa [h2] using regQ_two_mul 2
  have h5 : regQ 5 = 0 := by simpa using regQ_four_mul_add_one 1
  have h6 : regQ 6 = 1 := by simpa [h3] using regQ_two_mul 3
  have h7 : regQ 7 = 1 := by simpa using regQ_four_mul_add_three 1
  have h8 : regQ 8 = 0 := by simpa [h4] using regQ_two_mul 4
  have h9 : regQ 9 = 0 := by simpa using regQ_four_mul_add_one 2
  have h10 : regQ 10 = 0 := by simpa [h5] using regQ_two_mul 5
  have h11 : regQ 11 = 1 := by simpa using regQ_four_mul_add_three 2
  have h12 : regQ 12 = 1 := by simpa [h6] using regQ_two_mul 6
  have h13 : regQ 13 = 0 := by simpa using regQ_four_mul_add_one 3
  have h14 : regQ 14 = 1 := by simpa [h7] using regQ_two_mul 7
  have h15 : regQ 15 = 1 := by simpa using regQ_four_mul_add_three 3
  have h16 : regQ 16 = 0 := by simpa [h8] using regQ_two_mul 8
  have h17 : regQ 17 = 0 := by simpa using regQ_four_mul_add_one 4
  have h18 : regQ 18 = 0 := by simpa [h9] using regQ_two_mul 9
  have h19 : regQ 19 = 1 := by simpa using regQ_four_mul_add_three 4
  exact ⟨regQ_zero, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19⟩

private lemma epsSeq_eval_0_to_9 :
    epsSeq 0 = 0 ∧ epsSeq 1 = 1 ∧ epsSeq 2 = 1 ∧ epsSeq 3 = 1 ∧ epsSeq 4 = 0 ∧
    epsSeq 5 = 0 ∧ epsSeq 6 = 1 ∧ epsSeq 7 = 1 ∧ epsSeq 8 = 0 ∧ epsSeq 9 = 1 := by
  obtain ⟨_, h1, h2, h3, h4, h5, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := regQ_eval_0_to_19
  refine ⟨epsSeq_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, epsSeq_two_mul_add_one, h1]
  · rw [show (2 : ℕ) = 2 * 1 by rfl, epsSeq_two_mul]
  · rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, epsSeq_two_mul_add_one, h2]
  · rw [show (4 : ℕ) = 2 * 2 by rfl, epsSeq_two_mul]
  · rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, epsSeq_two_mul_add_one, h3]
  · rw [show (6 : ℕ) = 2 * 3 by rfl, epsSeq_two_mul]
  · rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, epsSeq_two_mul_add_one, h4]
  · rw [show (8 : ℕ) = 2 * 4 by rfl, epsSeq_two_mul]
  · rw [show (9 : ℕ) = 2 * 4 + 1 by rfl, epsSeq_two_mul_add_one, h5]

/-- Verification of all `15` initial values (`n = 1 .. 15`) of the `13` sequences in Table 1:
`regPaperfolding`, `regQ`, `dSeq`, `dPrime`, `ePrime`, `sPrime`, `bSeq`, `eSeq`, `sSeq`, `rSeq`,
`sigmaSeq`, `gSeq`, and `hSeq`. -/
theorem table1_values :
    List.ofFn (fun i : Fin 15 ↦ regPaperfolding (i + 1)) =
      [1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1] ∧
    List.ofFn (fun i : Fin 15 ↦ regQ (i + 1)) =
      [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1] ∧
    List.ofFn (fun i : Fin 15 ↦ dSeq (i + 1)) =
      [1, 0, 1, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0] ∧
    List.ofFn (fun i : Fin 15 ↦ dPrime (i + 1)) =
      [1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0] ∧
    List.ofFn (fun i : Fin 15 ↦ ePrime (i + 1)) =
      [1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18, 20] ∧
    List.ofFn (fun i : Fin 15 ↦ sPrime (i + 1)) =
      [1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19] ∧
    List.ofFn (fun i : Fin 15 ↦ bSeq (i + 1)) =
      [1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2] ∧
    List.ofFn (fun i : Fin 15 ↦ eSeq (i + 1)) =
      [2, 3, 7, 8, 10, 11, 13, 15, 17, 18, 22, 23, 25, 27, 31] ∧
    List.ofFn (fun i : Fin 15 ↦ sSeq (i + 1)) =
      [1, 3, 4, 8, 9, 11, 12, 14, 16, 18, 19, 23, 24, 26, 28] ∧
    List.ofFn (fun i : Fin 15 ↦ rSeq (i + 1)) =
      [2, 1, 4, 1, 2, 1, 2, 2, 2, 1, 4, 1, 2, 2, 4] ∧
    List.ofFn (fun i : Fin 15 ↦ sigmaSeq (i + 1)) =
      [2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 4, 4] ∧
    List.ofFn (fun i : Fin 15 ↦ gSeq (i + 1)) =
      [1, 2, 2, 3, 4, 5, 6, 6, 7, 8, 8, 9, 10, 10, 10] ∧
    List.ofFn (fun i : Fin 15 ↦ hSeq (i + 1)) =
      [1, 2, 0, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 0] := by
  obtain ⟨_, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13,
    hq14, hq15, _, _, _, _⟩ := regQ_eval_0_to_19
  obtain ⟨he0, he1, he2, he3, he4, _, _, _, _, _⟩ := epsSeq_eval_0_to_9
  have hqList : List.ofFn (fun i : Fin 15 ↦ regQ (i + 1)) =
      [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1] := by
    simp [List.ofFn_succ, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10,
      hq11, hq12, hq13, hq14, hq15]
  have hpList : List.ofFn (fun i : Fin 15 ↦ regPaperfolding (i + 1)) =
      [1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1] := by
    simp [List.ofFn_succ, regPaperfolding_eq_neg_one_pow, hq1, hq2, hq3, hq4, hq5,
      hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15]
  have hdList : List.ofFn (fun i : Fin 15 ↦ dSeq (i + 1)) =
      [1, 0, 1, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1, 1, 0] := by
    simp [List.ofFn_succ, dSeq_def, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9,
      hq10, hq11, hq12, hq13, hq14, hq15]
  have hdpList : List.ofFn (fun i : Fin 15 ↦ dPrime (i + 1)) =
      [1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0] := by
    simp [List.ofFn_succ, dPrime_def, dSeq_def, hq1, hq2, hq3, hq4, hq5, hq6,
      hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15]
  have hep2 : ePrime 2 = 2 := by simpa using ePrime_three_mul_add_two 0
  have hep3 : ePrime 3 = 4 := by simpa [he0] using ePrime_three_mul_add_three 0
  have hep4 : ePrime 4 = 5 := by simpa [he0] using ePrime_three_mul_add_four 0
  have hep5 : ePrime 5 = 6 := by simpa using ePrime_three_mul_add_two 1
  have hep6 : ePrime 6 = 7 := by simpa [he1] using ePrime_three_mul_add_three 1
  have hep7 : ePrime 7 = 8 := by simpa [he1] using ePrime_three_mul_add_four 1
  have hep8 : ePrime 8 = 10 := by simpa using ePrime_three_mul_add_two 2
  have hep9 : ePrime 9 = 11 := by simpa [he2] using ePrime_three_mul_add_three 2
  have hep10 : ePrime 10 = 12 := by simpa [he2] using ePrime_three_mul_add_four 2
  have hep11 : ePrime 11 = 14 := by simpa using ePrime_three_mul_add_two 3
  have hep12 : ePrime 12 = 15 := by simpa [he3] using ePrime_three_mul_add_three 3
  have hep13 : ePrime 13 = 16 := by simpa [he3] using ePrime_three_mul_add_four 3
  have hep14 : ePrime 14 = 18 := by simpa using ePrime_three_mul_add_two 4
  have hep15 : ePrime 15 = 20 := by simpa [he4] using ePrime_three_mul_add_three 4
  have hepList : List.ofFn (fun i : Fin 15 ↦ ePrime (i + 1)) =
      [1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18, 20] := by
    simp [List.ofFn_succ, ePrime_one, hep2, hep3, hep4, hep5, hep6, hep7, hep8,
      hep9, hep10, hep11, hep12, hep13, hep14, hep15]
  have hspList : List.ofFn (fun i : Fin 15 ↦ sPrime (i + 1)) =
      [1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19] := by
    simp [List.ofFn_succ, sPrime_succ, ePrime_one, hep2, hep3, hep4,
      hep5, hep6, hep7, hep8, hep9, hep10, hep11, hep12, hep13, hep14]
  have hbList : List.ofFn (fun i : Fin 15 ↦ bSeq (i + 1)) =
      [1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2] := by
    simp [List.ofFn_succ, bSeq_succ, ePrime_one, hep2, hep3, hep4, hep5,
      hep6, hep7, hep8, hep9, hep10, hep11, hep12, hep13, hep14, hep15]
  have hes3 : eSeq 3 = 7 := by simpa [he0] using eSeq_six_mul_add_three 0
  have hes4 : eSeq 4 = 8 := by simpa [he0] using eSeq_six_mul_add_four 0
  have hes5 : eSeq 5 = 10 := by simpa using eSeq_six_mul_add_five 0
  have hes6 : eSeq 6 = 11 := by simpa [he1] using eSeq_six_mul_add_six 0
  have hes7 : eSeq 7 = 13 := by simpa [he1] using eSeq_six_mul_add_seven 0
  have hes8 : eSeq 8 = 15 := by simpa using eSeq_six_mul_add_eight 0
  have hes9 : eSeq 9 = 17 := by simpa [he2] using eSeq_six_mul_add_three 1
  have hes10 : eSeq 10 = 18 := by simpa [he2] using eSeq_six_mul_add_four 1
  have hes11 : eSeq 11 = 22 := by simpa using eSeq_six_mul_add_five 1
  have hes12 : eSeq 12 = 23 := by simpa [he3] using eSeq_six_mul_add_six 1
  have hes13 : eSeq 13 = 25 := by simpa [he3] using eSeq_six_mul_add_seven 1
  have hes14 : eSeq 14 = 27 := by simpa using eSeq_six_mul_add_eight 1
  have hes15 : eSeq 15 = 31 := by simpa [he4] using eSeq_six_mul_add_three 2
  have heList : List.ofFn (fun i : Fin 15 ↦ eSeq (i + 1)) =
      [2, 3, 7, 8, 10, 11, 13, 15, 17, 18, 22, 23, 25, 27, 31] := by
    simp [List.ofFn_succ, eSeq_one, eSeq_two, hes3, hes4, hes5, hes6, hes7, hes8,
      hes9, hes10, hes11, hes12, hes13, hes14, hes15]
  have hsList : List.ofFn (fun i : Fin 15 ↦ sSeq (i + 1)) =
      [1, 3, 4, 8, 9, 11, 12, 14, 16, 18, 19, 23, 24, 26, 28] := by
    simp [List.ofFn_succ, sSeq_succ, eSeq_one, eSeq_two, hes3, hes4, hes5,
      hes6, hes7, hes8, hes9, hes10, hes11, hes12, hes13, hes14]
  have hrList : List.ofFn (fun i : Fin 15 ↦ rSeq (i + 1)) =
      [2, 1, 4, 1, 2, 1, 2, 2, 2, 1, 4, 1, 2, 2, 4] := by
    simp [List.ofFn_succ, rSeq_succ, eSeq_one, eSeq_two, hes3, hes4, hes5,
      hes6, hes7, hes8, hes9, hes10, hes11, hes12, hes13, hes14, hes15]
  have hsigList : List.ofFn (fun i : Fin 15 ↦ sigmaSeq (i + 1)) =
      [2, 2, 4, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 4, 4] := by
    have hcongr : List.ofFn (fun i : Fin 15 ↦ sigmaSeq (i + 1)) =
        List.ofFn (fun i : Fin 15 ↦ 2 * bSeq (i + 1)) := by
      refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
      simp only [List.getElem_ofFn]
      exact sigmaSeq_eq_two_mul_bSeq (by omega)
    rw [hcongr]
    have hmap : List.ofFn (fun i : Fin 15 ↦ 2 * bSeq (i + 1)) =
        (List.ofFn (fun i : Fin 15 ↦ bSeq (i + 1))).map (2 * ·) := by
      simp [List.ofFn_succ]
    rw [hmap, hbList]
    rfl
  have hg2 : gSeq 2 = 2 := by simpa using gSeq_three_mul_add_two 0
  have hg3 : gSeq 3 = 2 := by simpa [he0] using gSeq_three_mul_add_three 0
  have hg4 : gSeq 4 = 3 := by simpa [he0] using gSeq_three_mul_add_four 0
  have hg5 : gSeq 5 = 4 := by simpa using gSeq_three_mul_add_two 1
  have hg6 : gSeq 6 = 5 := by simpa [he1] using gSeq_three_mul_add_three 1
  have hg7 : gSeq 7 = 6 := by simpa [he1] using gSeq_three_mul_add_four 1
  have hg8 : gSeq 8 = 6 := by simpa using gSeq_three_mul_add_two 2
  have hg9 : gSeq 9 = 7 := by simpa [he2] using gSeq_three_mul_add_three 2
  have hg10 : gSeq 10 = 8 := by simpa [he2] using gSeq_three_mul_add_four 2
  have hg11 : gSeq 11 = 8 := by simpa using gSeq_three_mul_add_two 3
  have hg12 : gSeq 12 = 9 := by simpa [he3] using gSeq_three_mul_add_three 3
  have hg13 : gSeq 13 = 10 := by simpa [he3] using gSeq_three_mul_add_four 3
  have hg14 : gSeq 14 = 10 := by simpa using gSeq_three_mul_add_two 4
  have hg15 : gSeq 15 = 10 := by simpa [he4] using gSeq_three_mul_add_three 4
  have hgList : List.ofFn (fun i : Fin 15 ↦ gSeq (i + 1)) =
      [1, 2, 2, 3, 4, 5, 6, 6, 7, 8, 8, 9, 10, 10, 10] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceAdd]
    rw [gSeq_one, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11, hg12, hg13, hg14, hg15]
  have hhList : List.ofFn (fun i : Fin 15 ↦ hSeq (i + 1)) =
      [1, 2, 0, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 2, 0] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, zero_add,
      Nat.reduceAdd, hSeq_apply]
    rw [gSeq_one, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11, hg12, hg13, hg14, hg15]
    norm_num
  exact ⟨hpList, hqList, hdList, hdpList, hepList, hspList, hbList, heList, hsList,
    hrList, hsigList, hgList, hhList⟩

end Papers.arxiv_2501_00784
