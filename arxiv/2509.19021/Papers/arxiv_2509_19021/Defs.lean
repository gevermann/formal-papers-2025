module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atharv Pandey, Lakshmanan Kuppusamy,
   "Optimization of Base-n Radix Sort for Skewed Datasets", arXiv:2509.19021v1,
   https://arxiv.org/abs/2509.19021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Data.Nat.Radix
public import Mathlib.Data.Nat.Log

/-!
# Core Definitions for Base-$n$ Radix Sort (BNRS) and SLPR

Formalizes the algorithmic definitions from Pandey and Kuppusamy, *Optimization of Base-$n$ Radix
Sort for Skewed Datasets* (`arXiv:2509.19021v1`, Sections 2 and 4):

- `digitOf`: base-`base` digit extraction `⌊x / div⌋ mod base`, agreeing with `Cslib.Radix.digit`
  at powers `div = base ^ r` (Section 2; Algorithm 2, line 317).
- `listMax` and `numRounds`: maximum key `k` and round count `R = ⌊log_n k⌋ + 1` (Section 2,
  line 127; Algorithm 1, line 282).
- `countingSortByDigit` and `countingSortByDigitTimeM`: stable digit-wise counting sort
  (Algorithm 2, lines 306–334) instrumented in `Cslib.Algorithms.Lean.TimeM`.
- `bnrsRounds`, `bnrsTimeM`, `bnrs`, `bnrsNat`: Base-$n$ Radix Sort (Section 2, lines 126–128).
- `stablePartitionTimeM`, `slprLoop`, `slprSortTimeM`, `slprSort`, `slprSortNat`: Stable Logical
  Partition Radix Sort (Algorithm 1, lines 270–304).
- `activeCount` and `smallCount`: exact active-region and first-round-partitioned cardinalities
  connecting Algorithm 1 to the Section 5 cost analysis.

All algorithms are parameterized by a universe-polymorphic element type `α : Type*` and key
function `key : α → ℕ` so that stability on equal keys with distinct payloads is stated and proved
nontrivially, with `List ℕ` specializations via `key = id`.
-/

public section

namespace Papers.arxiv_2509_19021

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

section Helpers

variable {α : Type*}

/-- Extracts the digit `⌊x / div⌋ mod base` used in Algorithm 2 (`Counting-Sort-by-Digit`,
`main.tex:317`). -/
@[expose] def digitOf (div base x : ℕ) : ℕ :=
  x / div % base

/-- At `div = base ^ r`, `digitOf` agrees with `Cslib.Radix.digit`. -/
theorem digitOf_pow_eq_radix_digit (base r x : ℕ) :
    digitOf (base ^ r) base x = Cslib.Radix.digit base x r :=
  (Cslib.Radix.digit_eq_div_pow_mod base x r).symm

/-- For positive `base`, every extracted digit is strictly less than `base`. -/
theorem digitOf_lt (div : ℕ) {base : ℕ} (hbase : 0 < base) (x : ℕ) :
    digitOf div base x < base :=
  Nat.mod_lt _ hbase

/-- Radix remainder decomposition using `digitOf`: `x % (div * base) = x % div + div * digitOf`. -/
theorem mod_mul_eq_mod_add_mul_digitOf (div base x : ℕ) :
    x % (div * base) = x % div + div * digitOf div base x := by
  rw [Nat.mod_mul, digitOf]

/-- Maximum key value of a list (returning `0` on the empty list), corresponding to `k` /
`max_val` in Section 2 (`main.tex:127`) and Algorithm 1 (`main.tex:278`). -/
@[expose] def listMax (key : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: xs => max (key a) (listMax key xs)

@[simp]
theorem listMax_nil (key : α → ℕ) : listMax key [] = 0 := rfl

@[simp]
theorem listMax_cons (key : α → ℕ) (a : α) (xs : List α) :
    listMax key (a :: xs) = max (key a) (listMax key xs) := rfl

/-- Every element's key is bounded above by `listMax`. -/
theorem le_listMax_of_mem {key : α → ℕ} {xs : List α} {a : α} (ha : a ∈ xs) :
    key a ≤ listMax key xs := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [listMax_cons, List.mem_cons] at ha ⊢
    rcases ha with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

/-- A nonempty list contains an element attaining `listMax`. -/
theorem exists_mem_listMax {key : α → ℕ} {xs : List α} (hne : xs ≠ []) :
    ∃ a ∈ xs, key a = listMax key xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    rcases xs with _ | ⟨y, ys⟩
    · exact ⟨x, List.mem_cons_self, by simp⟩
    · obtain ⟨b, hb, hkb⟩ := ih (List.cons_ne_nil y ys)
      rw [listMax_cons]
      rcases le_total (key x) (listMax key (y :: ys)) with hle | hle
      · exact ⟨b, List.mem_cons_of_mem x hb, by rw [max_eq_right hle, hkb]⟩
      · exact ⟨x, List.mem_cons_self, by rw [max_eq_left hle]⟩

/-- Number of radix rounds `R = ⌊log_base k⌋ + 1` (Section 2, `main.tex:127`; Algorithm 1,
`main.tex:282`; Table 4, `main.tex:953`). -/
@[expose] def numRounds (base k : ℕ) : ℕ :=
  Nat.log base k + 1

/-- Every key bounded by `k` is strictly below `base ^ numRounds base k` when `1 < base`. -/
theorem lt_pow_numRounds {base k : ℕ} (hbase : 1 < base) :
    k < base ^ numRounds base k :=
  Nat.lt_pow_succ_log_self hbase k

/-- For `1 < base` and `1 ≤ k`, `base ^ (numRounds base k - 1) ≤ k`. -/
theorem pow_pred_numRounds_le {base k : ℕ} (hk : k ≠ 0) :
    base ^ (numRounds base k - 1) ≤ k := by
  simpa [numRounds] using Nat.pow_log_le_self base hk

/-- Every round count is at least `1`. -/
theorem one_le_numRounds (base k : ℕ) : 1 ≤ numRounds base k :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Subtracting one from `numRounds` recovers `Nat.log`. -/
theorem numRounds_sub_one_eq_log (base k : ℕ) : numRounds base k - 1 = Nat.log base k :=
  Nat.add_sub_cancel _ 1

/-- Exact round count when `k` lies in `[base ^ r, base ^ (r + 1))` for `1 < base`. -/
theorem numRounds_eq_of_pow_le_of_lt_pow {base k r : ℕ} (hbase : 1 < base)
    (hlo : base ^ r ≤ k) (hhi : k < base ^ (r + 1)) :
    numRounds base k = r + 1 := by
  have hk_ne : k ≠ 0 := by
    have hpos : 0 < base ^ r := Nat.pow_pos (by omega)
    omega
  have h1 : r ≤ Nat.log base k := Nat.le_log_of_pow_le hbase hlo
  have h2 : Nat.log base k < r + 1 := Nat.log_lt_of_lt_pow hk_ne hhi
  simp only [numRounds]
  omega

/-- Number of elements whose key is at least `base ^ r` (elements remaining in the active region
after partitioning at divisor `base ^ r`). -/
@[expose] def activeCount (key : α → ℕ) (base r : ℕ) (xs : List α) : ℕ :=
  (xs.filter (fun a => decide (base ^ r ≤ key a))).length

/-- Number of elements whose key is strictly less than `xs.length`, i.e., elements partitioned
into the sorted region during Round 2 (divisor `n^1 = n`). -/
@[expose] def smallCount (key : α → ℕ) (xs : List α) : ℕ :=
  (xs.filter (fun a => decide (key a < xs.length))).length

/-- Partitioning at divisor `n = xs.length` splits `xs` into `smallCount` sorted elements and
`activeCount key xs.length 1 xs` active elements. -/
theorem smallCount_add_activeCount_one (key : α → ℕ) (xs : List α) :
    smallCount key xs + activeCount key xs.length 1 xs = xs.length := by
  have hnot :
      (fun a : α => decide (xs.length ^ 1 ≤ key a)) =
        (fun a : α => !decide (key a < xs.length)) := by
    funext a
    simp only [pow_one]
    by_cases h : key a < xs.length <;> simp [h, Nat.not_lt.mp, Nat.not_le.mpr]
  have hperm :
      (xs.filter (fun a => decide (key a < xs.length)) ++
        xs.filter (fun a => decide (xs.length ^ 1 ≤ key a))).Perm xs := by
    rw [hnot]
    exact List.filter_append_perm (fun a => decide (key a < xs.length)) xs
  simpa [smallCount, activeCount, List.length_append] using hperm.length_eq

/-- Active-region counts are antitone in the round exponent `r` whenever `1 ≤ base`. -/
theorem activeCount_antitone (key : α → ℕ) {base : ℕ} (hbase : 1 ≤ base) (xs : List α)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    activeCount key base r₂ xs ≤ activeCount key base r₁ xs := by
  have hpow : base ^ r₁ ≤ base ^ r₂ := Nat.pow_le_pow_right hbase hr
  induction xs with
  | nil => simp [activeCount]
  | cons a xs ih =>
    simp only [activeCount, List.filter_cons] at ih ⊢
    by_cases h2 : base ^ r₂ ≤ key a
    · have h1 : base ^ r₁ ≤ key a := hpow.trans h2
      simp only [decide_eq_true_eq.mpr h2, decide_eq_true_eq.mpr h1]
      exact Nat.succ_le_succ ih
    · simp only [decide_eq_false_iff_not.mpr h2]
      by_cases h1 : base ^ r₁ ≤ key a
      · simp only [decide_eq_true_eq.mpr h1]
        exact ih.trans (Nat.le_succ _)
      · simp only [decide_eq_false_iff_not.mpr h1]
        exact ih

end Helpers

section Algorithms

variable {α : Type*}

/-- Algorithm 2 (`Counting-Sort-by-Digit`, `main.tex:306-334`): stably sorts `xs` by the digit
`⌊key a / div⌋ mod base`, returning immediately when `xs.length ≤ 1`. -/
@[expose] def countingSortByDigit (key : α → ℕ) (div base : ℕ) (xs : List α) : List α :=
  if xs.length ≤ 1 then
    xs
  else
    (List.range base).flatMap fun d =>
      xs.filter (fun a => decide (digitOf div base (key a) = d))

/-- Algorithm 2 instrumented in `Cslib.Algorithms.Lean.TimeM` under the Section 5 element-pass
cost model, charging `xs.length` element operations for the pass. -/
@[expose] def countingSortByDigitTimeM (key : α → ℕ) (div base : ℕ) (xs : List α) :
    TimeM ℕ (List α) :=
  ⟨countingSortByDigit key div base xs, xs.length⟩

@[simp]
theorem ret_countingSortByDigitTimeM (key : α → ℕ) (div base : ℕ) (xs : List α) :
    ⟪countingSortByDigitTimeM key div base xs⟫ = countingSortByDigit key div base xs := rfl

@[simp]
theorem time_countingSortByDigitTimeM (key : α → ℕ) (div base : ℕ) (xs : List α) :
    (countingSortByDigitTimeM key div base xs).time = xs.length := rfl

/-- `countingSortByDigit` is the identity on lists of length at most `1`. -/
theorem countingSortByDigit_of_length_le_one (key : α → ℕ) (div base : ℕ) {xs : List α}
    (hlen : xs.length ≤ 1) :
    countingSortByDigit key div base xs = xs := by
  simp [countingSortByDigit, hlen]

/-- On lists of length greater than `1`, `countingSortByDigit` concatenates the digit buckets
`0, ..., base - 1` in order. -/
theorem countingSortByDigit_of_one_lt_length (key : α → ℕ) (div base : ℕ) {xs : List α}
    (hlen : 1 < xs.length) :
    countingSortByDigit key div base xs =
      (List.range base).flatMap fun d =>
        xs.filter (fun a => decide (digitOf div base (key a) = d)) := by
  simp [countingSortByDigit, Nat.not_le.mpr hlen]

/-- Runs `rounds` least-significant-digit passes of `countingSortByDigitTimeM` with divisors
`base ^ 0, base ^ 1, ..., base ^ (rounds - 1)`. -/
@[expose] def bnrsRounds (key : α → ℕ) (base : ℕ) : ℕ → List α → TimeM ℕ (List α)
  | 0, xs => pure xs
  | r + 1, xs => do
    let prev ← bnrsRounds key base r xs
    countingSortByDigitTimeM key (base ^ r) base prev

@[simp]
theorem bnrsRounds_zero (key : α → ℕ) (base : ℕ) (xs : List α) :
    bnrsRounds key base 0 xs = pure xs := rfl

@[simp]
theorem bnrsRounds_succ (key : α → ℕ) (base r : ℕ) (xs : List α) :
    bnrsRounds key base (r + 1) xs =
      (bnrsRounds key base r xs >>= countingSortByDigitTimeM key (base ^ r) base) := rfl

/-- Base-$n$ Radix Sort (BNRS, Section 2, `main.tex:126-128`) instrumented in `TimeM`: fixes the
radix to `n = xs.length` and executes `R = ⌊log_n k⌋ + 1` rounds of `countingSortByDigitTimeM`. -/
@[expose] def bnrsTimeM (key : α → ℕ) (xs : List α) : TimeM ℕ (List α) :=
  let n := xs.length
  if n ≤ 1 then
    pure xs
  else
    bnrsRounds key n (numRounds n (listMax key xs)) xs

/-- Pure output of Base-$n$ Radix Sort (BNRS) on keyed records. -/
@[expose] def bnrs (key : α → ℕ) (xs : List α) : List α :=
  ⟪bnrsTimeM key xs⟫

/-- Pure output of Base-$n$ Radix Sort (BNRS) on natural-number lists (`key = id`). -/
@[expose] def bnrsNat (xs : List ℕ) : List ℕ :=
  bnrs id xs

/-- On lists of length at most `1`, `bnrsTimeM` returns immediately with zero cost. -/
theorem bnrsTimeM_of_length_le_one (key : α → ℕ) {xs : List α} (hlen : xs.length ≤ 1) :
    bnrsTimeM key xs = pure xs := by
  simp [bnrsTimeM, hlen]

/-- On lists of length at least `2`, `bnrsTimeM` runs `numRounds n k` rounds of base-`n` counting
sort. -/
theorem bnrsTimeM_of_two_le_length (key : α → ℕ) {xs : List α} (hlen : 2 ≤ xs.length) :
    bnrsTimeM key xs = bnrsRounds key xs.length (numRounds xs.length (listMax key xs)) xs := by
  have hnot : ¬ xs.length ≤ 1 := by omega
  simp [bnrsTimeM, hnot]

/-- Pure BNRS is the identity on lists of length at most `1`. -/
theorem bnrs_of_length_le_one (key : α → ℕ) {xs : List α} (hlen : xs.length ≤ 1) :
    bnrs key xs = xs := by
  simp [bnrs, bnrsTimeM_of_length_le_one key hlen]

/-- Pure BNRS runs `numRounds n k` passes of `bnrsRounds` on lists of length at least `2`. -/
theorem bnrs_of_two_le_length (key : α → ℕ) {xs : List α} (hlen : 2 ≤ xs.length) :
    bnrs key xs = ⟪bnrsRounds key xs.length (numRounds xs.length (listMax key xs)) xs⟫ := by
  simp [bnrs, bnrsTimeM_of_two_le_length key hlen]

/-- Stable partition separating elements satisfying `p` before elements failing `p` while
preserving relative order in both segments (Algorithm 1, `main.tex:293`), charging `xs.length`
element operations in `TimeM`. -/
@[expose] def stablePartitionTimeM (p : α → Bool) (xs : List α) : TimeM ℕ (List α × List α) :=
  ⟨xs.partition p, xs.length⟩

@[simp]
theorem ret_stablePartitionTimeM (p : α → Bool) (xs : List α) :
    ⟪stablePartitionTimeM p xs⟫ = xs.partition p := rfl

@[simp]
theorem time_stablePartitionTimeM (p : α → Bool) (xs : List α) :
    (stablePartitionTimeM p xs).time = xs.length := rfl

/-- Stage 2 core optimization loop of Algorithm 1 (`SLPR-Sort`, `main.tex:291-299`): executes
`count` rounds starting at round index `r` (divisor `base ^ (r - 1)`), stably partitioning the
active suffix by `⌊key a / div⌋ = 0`, sorting only the remaining active suffix, and exiting early
when the active suffix becomes empty (`first_active = A.end`, `main.tex:296-298`). -/
@[expose] def slprLoop (key : α → ℕ) (base : ℕ) :
    ℕ → ℕ → List α → List α → TimeM ℕ (List α × List α)
  | _, 0, sorted, active => pure (sorted, active)
  | r, count + 1, sorted, active => do
    let div := base ^ (r - 1)
    let (newlySorted, stillActive) ←
      stablePartitionTimeM (fun a => decide (key a / div = 0)) active
    let sortedActive ← countingSortByDigitTimeM key div base stillActive
    let sorted' := sorted ++ newlySorted
    if sortedActive.isEmpty then
      pure (sorted', [])
    else
      slprLoop key base (r + 1) count sorted' sortedActive

@[simp]
theorem slprLoop_zero (key : α → ℕ) (base r : ℕ) (sorted active : List α) :
    slprLoop key base r 0 sorted active = pure (sorted, active) := rfl

/-- One step unfolding of the Stage 2 SLPR optimization loop. -/
theorem slprLoop_succ (key : α → ℕ) (base r count : ℕ) (sorted active : List α) :
    slprLoop key base r (count + 1) sorted active = (do
      let div := base ^ (r - 1)
      let (newlySorted, stillActive) ←
        stablePartitionTimeM (fun a => decide (key a / div = 0)) active
      let sortedActive ← countingSortByDigitTimeM key div base stillActive
      let sorted' := sorted ++ newlySorted
      if sortedActive.isEmpty then
        pure (sorted', [])
      else
        slprLoop key base (r + 1) count sorted' sortedActive) := rfl

/-- Algorithm 1 (`SLPR-Sort`, `main.tex:270-304`) instrumented in `TimeM`:
- If `n ≤ 1`, returns immediately (`main.tex:275-277`).
- Computes `R = ⌊log_n max_val⌋ + 1`; if `R ≤ 1`, performs one pass of `Counting-Sort-by-Digit`
  and returns (`main.tex:282-286`).
- Stage 1 (Round 1): sorts the full array by digit `0` (`div = 1`, `main.tex:288`).
- Stage 2 (Rounds `2` to `R - 1`): runs `slprLoop` (`main.tex:291-299`).
- Stage 3 (Round `R`): if active elements remain, sorts the active suffix with `div = n ^ (R - 1)`
  and appends it to the sorted prefix (`main.tex:301-302`). -/
@[expose] def slprSortTimeM (key : α → ℕ) (xs : List α) : TimeM ℕ (List α) :=
  let n := xs.length
  if n ≤ 1 then
    pure xs
  else
    let maxVal := listMax key xs
    let R := numRounds n maxVal
    if R ≤ 1 then
      countingSortByDigitTimeM key 1 n xs
    else do
      let s1 ← countingSortByDigitTimeM key 1 n xs
      let (sorted, active) ← slprLoop key n 2 (R - 2) [] s1
      if active.isEmpty then
        pure sorted
      else do
        let finalActive ← countingSortByDigitTimeM key (n ^ (R - 1)) n active
        pure (sorted ++ finalActive)

/-- Pure output of Stable Logical Partition Radix Sort (SLPR) on keyed records. -/
@[expose] def slprSort (key : α → ℕ) (xs : List α) : List α :=
  ⟪slprSortTimeM key xs⟫

/-- Pure output of Stable Logical Partition Radix Sort (SLPR) on natural-number lists
(`key = id`). -/
@[expose] def slprSortNat (xs : List ℕ) : List ℕ :=
  slprSort id xs

/-- On lists of length at most `1`, `slprSortTimeM` returns immediately with zero cost. -/
theorem slprSortTimeM_of_length_le_one (key : α → ℕ) {xs : List α} (hlen : xs.length ≤ 1) :
    slprSortTimeM key xs = pure xs := by
  simp [slprSortTimeM, hlen]

/-- When `n ≥ 2` and `R ≤ 1`, `slprSortTimeM` runs a single base-`n` counting-sort pass. -/
theorem slprSortTimeM_of_rounds_le_one (key : α → ℕ) {xs : List α}
    (hlen : 2 ≤ xs.length) (hR : numRounds xs.length (listMax key xs) ≤ 1) :
    slprSortTimeM key xs = countingSortByDigitTimeM key 1 xs.length xs := by
  have hnot : ¬ xs.length ≤ 1 := by omega
  simp [slprSortTimeM, hnot, hR]

/-- When `n ≥ 2` and `R ≥ 2`, `slprSortTimeM` executes Stages 1, 2, and 3 of Algorithm 1. -/
theorem slprSortTimeM_of_two_le_rounds (key : α → ℕ) {xs : List α}
    (hlen : 2 ≤ xs.length) (hR : 2 ≤ numRounds xs.length (listMax key xs)) :
    slprSortTimeM key xs = (do
      let n := xs.length
      let R := numRounds n (listMax key xs)
      let s1 ← countingSortByDigitTimeM key 1 n xs
      let (sorted, active) ← slprLoop key n 2 (R - 2) [] s1
      if active.isEmpty then
        pure sorted
      else do
        let finalActive ← countingSortByDigitTimeM key (n ^ (R - 1)) n active
        pure (sorted ++ finalActive)) := by
  have hnot1 : ¬ xs.length ≤ 1 := by omega
  have hnotR : ¬ numRounds xs.length (listMax key xs) ≤ 1 := by omega
  simp [slprSortTimeM, hnot1, hnotR]

/-- Pure SLPR is the identity on lists of length at most `1`. -/
theorem slprSort_of_length_le_one (key : α → ℕ) {xs : List α} (hlen : xs.length ≤ 1) :
    slprSort key xs = xs := by
  simp [slprSort, slprSortTimeM_of_length_le_one key hlen]

/-- Pure SLPR executes a single counting-sort pass when `n ≥ 2` and `R ≤ 1`. -/
theorem slprSort_of_rounds_le_one (key : α → ℕ) {xs : List α}
    (hlen : 2 ≤ xs.length) (hR : numRounds xs.length (listMax key xs) ≤ 1) :
    slprSort key xs = countingSortByDigit key 1 xs.length xs := by
  simp [slprSort, slprSortTimeM_of_rounds_le_one key hlen hR]

/-- Pure SLPR stage decomposition when `n ≥ 2` and `R ≥ 2`. -/
theorem slprSort_of_two_le_rounds (key : α → ℕ) {xs : List α}
    (hlen : 2 ≤ xs.length) (hR : 2 ≤ numRounds xs.length (listMax key xs)) :
    let R := numRounds xs.length (listMax key xs)
    let res := ⟪slprLoop key xs.length 2 (R - 2) [] (countingSortByDigit key 1 xs.length xs)⟫
    slprSort key xs =
      if res.2.isEmpty then res.1
      else res.1 ++ countingSortByDigit key (xs.length ^ (R - 1)) xs.length res.2 := by
  intro R res
  have hret_if :
      slprSort key xs =
        (if res.2.isEmpty = true then pure res.1
         else do
           let finalActive ← countingSortByDigitTimeM key (xs.length ^ (R - 1)) xs.length res.2
           pure (res.1 ++ finalActive)).ret := by
    simp only [slprSort, slprSortTimeM_of_two_le_rounds key hlen hR, ret_bind,
      ret_countingSortByDigitTimeM, R, res]
  rw [hret_if]
  by_cases he : res.2.isEmpty = true
  · simp only [he, ite_true, ret_pure]
  · simp only [he, Bool.false_eq_true, ite_false, ret_bind, ret_countingSortByDigitTimeM,
      ret_pure]

end Algorithms

end Papers.arxiv_2509_19021
