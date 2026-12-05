module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "Simultaneous
   Novelty from First-Appearance Times in the Calkin-Wilf Enumeration", arXiv:2509.10485 (v1),
   https://arxiv.org/abs/2509.10485v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ContinuedFractions.SternBrocot.CalkinWilf
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Structural Identities for `arXiv:2509.10485v1`

This module formalizes the core definitions and sound structural identities of Paul Alexander
Bilokon's preprint *"Simultaneous Novelty from First-Appearance Times in the Calkin--Wilf
Enumeration"* (`arXiv:2509.10485v1`):

- The unreduced denominator-first rows `denomFirstRowPairs a`, `denomFirstRow a`, concatenated
  array prefix `denomFirstPrefix a`, and triangular row-start index `denomFirstStart a`
  (`main.tex:54-61`, equations `eq:Ua` and `eq:i0`).
- The first-appearance index `firstApp d` in the 0-based Calkin--Wilf enumeration (`main.tex:65-67`,
  `def:pi`), together with its oddness for all `d ≥ 2` and Fibonacci lower bounds.
- The locking predicate `levelLocks a` (`main.tex:99-101`, `def:locking`) and the congruence
  obstruction `a ≡ 1, 2 (mod 4) → ¬ levelLocks a`.
- The shift functions `FPlus n i`, `FMinus n i` and mirror window `mirrorWindow n`
  (`main.tex:105-112`, equations `eq:Fpm` and `eq:mirror`).
- The `SL_2(ℤ)` generators `cwMatrixL`, `cwMatrixR` (`main.tex:88-91`, `eq:LR`) and the literal
  `(2, 1)`-entry first-appearance maps `firstAppMat21`, `firstAppMat21Rev` (`main.tex:92-95`,
  `eq:pi-def`).

## Main declarations

- `Papers.arxiv_2509_10485.denomFirstRowPairs`, `denomFirstRow`, `denomFirstPrefix`,
  `denomFirstStart`, `denomFirstStart_eq_sum_Ico`, `denomFirstStart_eq_length_denomFirstPrefix`.
- `Papers.arxiv_2509_10485.firstApp`, `odd_firstApp`, `two_pow_sub_one_le_firstApp_of_fib_lt`.
- `Papers.arxiv_2509_10485.levelLocks`, `not_levelLocks_of_mod_four`.
- `Papers.arxiv_2509_10485.FPlus`, `FMinus`, `mirrorWindow`.
- `Papers.arxiv_2509_10485.cwMatrixL`, `cwMatrixR`, `cwWordSL2`, `cwWordSL2Rev`,
  `firstAppMat21`, `firstAppMat21Rev`.

## Source correspondence

* `main.tex` (`arXiv:2509.10485v1`):
  - `eq:Ua` (`main.tex:54-56`): `denomFirstRowPairs`, `denomFirstRow`, `denomFirstPrefix`.
  - `eq:i0` (`main.tex:58-61`): `denomFirstStart`, `denomFirstStart_eq_sum_Ico`,
    `denomFirstStart_eq_length_denomFirstPrefix`.
  - `def:pi` (`main.tex:65-67`): `firstApp`.
  - `eq:LR` (`main.tex:88-91`): `cwMatrixL`, `cwMatrixR`, `cwWordSL2`, `cwWordSL2Rev`.
  - `eq:pi-def` (`main.tex:92-95`): `firstAppMat21`, `firstAppMat21Rev`.
  - `def:locking` (`main.tex:99-101`): `levelLocks`.
  - `eq:Fpm` (`main.tex:105-108`): `FPlus`, `FMinus`.
  - `eq:mirror` (`main.tex:110-112`): `mirrorWindow`.

## Formalization Notes

See `README.md#formalization-notes` for verified discrepancies in `eq:pi-def`
(`main.tex:92-95`), `lem:coherence` (`main.tex:116-123`), `thm:pairing` (`main.tex:71-79`), and
`sec:monoid` (`main.tex:136-137`).
-/

public section

namespace Papers.arxiv_2509_10485

open PaperLib

/-! ### Denominator-First Array and Row-Start Index (`eq:Ua`, `eq:i0`) -/

/-- The unreduced numerator-denominator pairs `(1, a), (2, a), ..., (a - 1, a)` forming row
`U(a)` in the denominator-first array (`main.tex:54-56`, `eq:Ua`). -/
def denomFirstRowPairs (a : ℕ) : List (ℕ × ℕ) :=
  (List.range (a - 1)).map (fun k ↦ (k + 1, a))

/-- Definitional unfolding of `denomFirstRowPairs`. -/
theorem denomFirstRowPairs_def (a : ℕ) :
    denomFirstRowPairs a = (List.range (a - 1)).map (fun k ↦ (k + 1, a)) := by rfl

@[simp, grind =]
theorem length_denomFirstRowPairs (a : ℕ) : (denomFirstRowPairs a).length = a - 1 := by
  simp [denomFirstRowPairs]

@[simp, grind =]
theorem getElem_denomFirstRowPairs (a k : ℕ)
    (hk : k < (denomFirstRowPairs a).length) :
    (denomFirstRowPairs a)[k]'hk = (k + 1, a) := by
  simp [denomFirstRowPairs]

@[simp, grind =]
theorem denomFirstRowPairs_of_le_one {a : ℕ} (ha : a ≤ 1) : denomFirstRowPairs a = [] := by
  have h0 : a - 1 = 0 := by omega
  simp [denomFirstRowPairs, h0]

/-- Row `U(a) = (1/a, 2/a, ..., (a-1)/a)` in `ℚ`, of unreduced length `a - 1` (`main.tex:54-56`,
`eq:Ua`). -/
def denomFirstRow (a : ℕ) : List ℚ :=
  (denomFirstRowPairs a).map (fun p ↦ (p.1 : ℚ) / (p.2 : ℚ))

/-- Definitional unfolding of `denomFirstRow`. -/
theorem denomFirstRow_def (a : ℕ) :
    denomFirstRow a = (denomFirstRowPairs a).map (fun p ↦ (p.1 : ℚ) / (p.2 : ℚ)) := by rfl

@[simp, grind =]
theorem length_denomFirstRow (a : ℕ) : (denomFirstRow a).length = a - 1 := by
  simp [denomFirstRow]

@[simp, grind =]
theorem getElem_denomFirstRow (a k : ℕ) (hk : k < (denomFirstRow a).length) :
    (denomFirstRow a)[k]'hk = ((k + 1 : ℕ) : ℚ) / (a : ℚ) := by
  simp [denomFirstRow, denomFirstRowPairs]

/-- Prefix concatenation `U(2) | U(3) | ... | U(a - 1)` of unreduced rows preceding `U(a)` in
the denominator-first array `D` (`main.tex:53-61`). -/
def denomFirstPrefix (a : ℕ) : List (ℕ × ℕ) :=
  (List.range (a - 2)).flatMap (fun k ↦ denomFirstRowPairs (k + 2))

/-- Definitional unfolding of `denomFirstPrefix`. -/
theorem denomFirstPrefix_def (a : ℕ) :
    denomFirstPrefix a = (List.range (a - 2)).flatMap (fun k ↦ denomFirstRowPairs (k + 2)) := by
  rfl

@[simp, grind =]
theorem denomFirstPrefix_of_le_two {a : ℕ} (ha : a ≤ 2) : denomFirstPrefix a = [] := by
  have h0 : a - 2 = 0 := by omega
  simp [denomFirstPrefix, h0]

/-- Appending row `U(a)` advances `denomFirstPrefix a` to `denomFirstPrefix (a + 1)` for
`a ≥ 2`. -/
theorem denomFirstPrefix_succ {a : ℕ} (ha : 2 ≤ a) :
    denomFirstPrefix (a + 1) = denomFirstPrefix a ++ denomFirstRowPairs a := by
  have hsub : a + 1 - 2 = (a - 2) + 1 := by omega
  have hadd : a - 2 + 2 = a := by omega
  simp [denomFirstPrefix, hsub, List.range_succ, List.flatMap_append, hadd]

/-- The 0-based row-start index `i_0(a) = (a - 2) * (a - 1) / 2` of `U(a)` in `D`
(`main.tex:58-61`, `eq:i0`). -/
def denomFirstStart (a : ℕ) : ℕ :=
  (a - 2) * (a - 1) / 2

/-- Definitional unfolding of `denomFirstStart`. -/
theorem denomFirstStart_def (a : ℕ) : denomFirstStart a = (a - 2) * (a - 1) / 2 := by rfl

@[simp, grind =]
theorem denomFirstStart_of_le_two {a : ℕ} (ha : a ≤ 2) : denomFirstStart a = 0 := by
  rcases Nat.lt_or_eq_of_le ha with hlt | rfl
  · have h1 : a = 0 ∨ a = 1 := by omega
    rcases h1 with rfl | rfl <;> simp [denomFirstStart]
  · simp [denomFirstStart]

/-- Recurrence `i_0(a + 1) = i_0(a) + (a - 1)` for `a ≥ 2`. -/
theorem denomFirstStart_succ {a : ℕ} (ha : 2 ≤ a) :
    denomFirstStart (a + 1) = denomFirstStart a + (a - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
  rw [denomFirstStart_def, denomFirstStart_def]
  have ha1 : m + 2 + 1 - 2 = m + 1 := by omega
  have ha2 : m + 2 + 1 - 1 = m + 2 := by omega
  have ha3 : m + 2 - 2 = m := by omega
  have ha4 : m + 2 - 1 = m + 1 := by omega
  have ha5 : m + 2 - 1 = m + 1 := by omega
  rw [ha1, ha2, ha3, ha4, show (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) by ring,
    Nat.add_mul_div_left _ _ (by omega)]

/-- Sum-formula identity `i_0(a) = ∑ t ∈ [2, a), (t - 1)` (`main.tex:58-61`, `eq:i0`). -/
theorem denomFirstStart_eq_sum_Ico (a : ℕ) :
    denomFirstStart a = ∑ t ∈ Finset.Ico 2 a, (t - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    by_cases ha : 2 ≤ a
    · rw [denomFirstStart_succ ha, ih, Nat.Ico_succ_right_eq_insert_Ico ha,
        Finset.sum_insert Finset.right_notMem_Ico, Nat.add_comm]
    · have hle : a + 1 ≤ 2 := by omega
      have hico : Finset.Ico 2 (a + 1) = ∅ := Finset.Ico_eq_empty_of_le hle
      rw [denomFirstStart_of_le_two hle, hico, Finset.sum_empty]

/-- Prefix-length verification of `eq:i0`: `(denomFirstPrefix a).length = denomFirstStart a`
for every `a ≥ 2`. -/
theorem denomFirstStart_eq_length_denomFirstPrefix {a : ℕ} (ha : 2 ≤ a) :
    denomFirstStart a = (denomFirstPrefix a).length := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 2 ≤ m + 2 := by omega
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, denomFirstStart_succ hm, denomFirstPrefix_succ hm,
      List.length_append, length_denomFirstRowPairs, ih hm]

/-- Monotonicity of `denomFirstStart`. -/
theorem denomFirstStart_mono : Monotone denomFirstStart := by
  intro a b hab
  rw [denomFirstStart_eq_sum_Ico a, denomFirstStart_eq_sum_Ico b]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hab)

/-- Parity congruence obstruction: when `a ≡ 1 (mod 4)` or `a ≡ 2 (mod 4)`, `i_0(a)` is even. -/
theorem denomFirstStart_even_of_mod_four {a : ℕ} (ha : a % 4 = 1 ∨ a % 4 = 2) :
    Even (denomFirstStart a) := by
  rw [denomFirstStart_def]
  by_cases hle : a ≤ 2
  · have : (a - 2) * (a - 1) / 2 = 0 := by
      have h1 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases h1 with rfl | rfl | rfl <;> decide
    rw [this]
    exact ⟨0, rfl⟩
  · have hq : ∃ q, a = 4 * q + 1 ∨ a = 4 * q + 2 := ⟨a / 4, by omega⟩
    rcases hq with ⟨q, rfl | rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      have h1 : 4 * (k + 1) + 1 - 2 = 4 * k + 3 := by omega
      have h2 : 4 * (k + 1) + 1 - 1 = 4 * (k + 1) := by omega
      rw [h1, h2, show (4 * k + 3) * (4 * (k + 1)) = 2 * (2 * ((4 * k + 3) * (k + 1))) by ring,
        Nat.mul_div_right _ (by omega)]
      exact ⟨(4 * k + 3) * (k + 1), by ring⟩
    · have h1 : 4 * q + 2 - 2 = 4 * q := by omega
      have h2 : 4 * q + 2 - 1 = 4 * q + 1 := by omega
      rw [h1, h2, show (4 * q) * (4 * q + 1) = 2 * (2 * (q * (4 * q + 1))) by ring,
        Nat.mul_div_right _ (by omega)]
      exact ⟨q * (4 * q + 1), by ring⟩

/-- Strict super-linearity on right shifts: for `n ≥ 3` and `i ≥ 1`,
`i_0(n) + i < i_0(n + i)`. -/
theorem denomFirstStart_shift_add {n i : ℕ} (hn : 3 ≤ n) (hi : 1 ≤ i) :
    denomFirstStart n + i < denomFirstStart (n + i) := by
  induction i with
  | zero => omega
  | succ j ih =>
    rcases j with _ | j'
    · rw [denomFirstStart_succ (by omega)]
      omega
    · have hj : 1 ≤ j' + 1 := by omega
      have h1 := ih hj
      have h2 := denomFirstStart_succ (a := n + (j' + 1)) (by omega)
      rw [show n + (j' + 1 + 1) = n + (j' + 1) + 1 by omega, h2]
      omega

/-- Left-shift bound: for `i ≤ n - 2`, `i_0(n - i) ≤ i_0(n) - i`. -/
theorem denomFirstStart_shift_sub_le {n i : ℕ} (hle : i ≤ n - 2) :
    denomFirstStart (n - i) ≤ denomFirstStart n - i := by
  induction i with
  | zero => simp
  | succ j ih =>
    have h1 := ih (by omega)
    have hge : 2 ≤ n - (j + 1) := by omega
    have hs := denomFirstStart_succ hge
    rw [show n - (j + 1) + 1 = n - j by omega] at hs
    have h2 : 1 ≤ n - (j + 1) - 1 := by omega
    omega

/-- Strict left-shift bound: for `1 ≤ i ≤ n - 3`, `i_0(n - i) < i_0(n) - i`. -/
theorem denomFirstStart_shift_sub_lt {n i : ℕ} (hi : 1 ≤ i) (hle : i ≤ n - 3) :
    denomFirstStart (n - i) < denomFirstStart n - i := by
  induction i with
  | zero => omega
  | succ j ih =>
    have hge : 2 ≤ n - (j + 1) := by omega
    have hs := denomFirstStart_succ hge
    rw [show n - (j + 1) + 1 = n - j by omega] at hs
    rcases j with _ | j'
    · rw [Nat.sub_zero] at hs
      have hlt : 1 < n - 1 - 1 := by omega
      omega
    · have h1 := ih (by omega) (by omega)
      have hpos : 1 ≤ n - (j' + 2) - 1 := by omega
      omega

/-! ### First-Appearance Index `firstApp` (`def:pi`) and Locking (`def:locking`) -/

/-- The first-appearance index `\pi(d)` of denominator `d` in the 0-based breadth-first
Calkin--Wilf enumeration (`main.tex:65-67`, `def:pi`), totalized to `0` for `d = 0`. -/
noncomputable def firstApp (d : ℕ) : ℕ := by
  classical
  exact if hd : 1 ≤ d then Nat.find (Rat.exists_calkinWilfEnum_den_eq hd) else 0

/-- For `d ≥ 1`, `Rat.calkinWilfEnum (firstApp d)` has reduced denominator `d`. -/
theorem firstApp_den_eq {d : ℕ} (hd : 1 ≤ d) :
    (Rat.calkinWilfEnum (firstApp d)).1.den = d := by
  classical
  simp only [firstApp, hd, ↓reduceDIte]
  exact Nat.find_spec (Rat.exists_calkinWilfEnum_den_eq hd)

/-- For `d ≥ 1`, `Nat.fusc (firstApp d + 2) = d`. -/
theorem firstApp_fusc_eq {d : ℕ} (hd : 1 ≤ d) : Nat.fusc (firstApp d + 2) = d := by
  rw [← Rat.den_calkinWilfEnum, firstApp_den_eq hd]

/-- Minimality in terms of `Rat.calkinWilfEnum`: any occurrence of denominator `d` gives
`firstApp d ≤ m`. -/
theorem firstApp_le {d m : ℕ} (hm : (Rat.calkinWilfEnum m).1.den = d) : firstApp d ≤ m := by
  classical
  have hd : 1 ≤ d := hm ▸ (Rat.calkinWilfEnum m).1.den_pos
  simp only [firstApp, hd, ↓reduceDIte]
  exact Nat.find_le hm

/-- Minimality in terms of `Nat.fusc`: `Nat.fusc (m + 2) = d` implies `firstApp d ≤ m`. -/
theorem firstApp_le_of_fusc {d m : ℕ} (hm : Nat.fusc (m + 2) = d) : firstApp d ≤ m :=
  firstApp_le (by rw [Rat.den_calkinWilfEnum, hm])

/-- Strict lower bound from absence of denominator `d` in indices `0..m`. -/
theorem lt_firstApp_of_forall {d m : ℕ} (hd : 1 ≤ d)
    (h : ∀ k ≤ m, Nat.fusc (k + 2) ≠ d) : m < firstApp d := by
  by_contra hle
  have hfa : firstApp d ≤ m := by omega
  exact h (firstApp d) hfa (firstApp_fusc_eq hd)

/-- Equivalence characterizing `firstApp d = m` via `Nat.fusc` for `d ≥ 1`. -/
theorem firstApp_eq_iff {d m : ℕ} (hd : 1 ≤ d) :
    firstApp d = m ↔ Nat.fusc (m + 2) = d ∧ ∀ k < m, Nat.fusc (k + 2) ≠ d := by
  constructor
  · rintro rfl
    refine ⟨firstApp_fusc_eq hd, ?_⟩
    intro k hk hfk
    have := firstApp_le_of_fusc hfk
    omega
  · rintro ⟨hm, hmin⟩
    have hle : firstApp d ≤ m := firstApp_le_of_fusc hm
    by_contra hne
    have hlt : firstApp d < m := by omega
    exact hmin (firstApp d) hlt (firstApp_fusc_eq hd)

/-- Equivalence characterizing `firstApp d = m` via `Rat.calkinWilfEnum` for `d ≥ 1`. -/
theorem firstApp_eq_iff_den {d m : ℕ} (hd : 1 ≤ d) :
    firstApp d = m ↔
      (Rat.calkinWilfEnum m).1.den = d ∧ ∀ k < m, (Rat.calkinWilfEnum k).1.den ≠ d := by
  simp only [Rat.den_calkinWilfEnum, firstApp_eq_iff hd]

@[simp, grind =]
theorem firstApp_one : firstApp 1 = 0 := by
  rw [firstApp_eq_iff (by omega)]
  exact ⟨by simp, fun k hk ↦ by omega⟩

/-- Positivity: for `d ≥ 2`, `0 < firstApp d`. -/
theorem firstApp_pos {d : ℕ} (hd : 2 ≤ d) : 0 < firstApp d := by
  apply lt_firstApp_of_forall (by omega)
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Nat.zero_add, Nat.fusc_two]
  omega

/-- Every first-appearance index `firstApp d` for `d ≥ 2` is odd (`firstApp d % 2 = 1`),
because any even index `2k ≥ 2` repeats `fusc (k + 1)` at earlier index `k - 1 < 2k`. -/
theorem odd_firstApp {d : ℕ} (hd : 2 ≤ d) : Odd (firstApp d) := by
  rcases Nat.even_or_odd (firstApp d) with ⟨k, hk⟩ | hodd
  · rcases k with _ | k'
    · have hpos := firstApp_pos hd
      omega
    · have hf' : Nat.fusc (k' + 2) = d := by
        have hf := firstApp_fusc_eq (show 1 ≤ d by omega)
        have hidx : firstApp d + 2 = 2 * (k' + 2) := by omega
        rw [hidx, Nat.fusc_two_mul] at hf
        exact hf
      have hle := firstApp_le_of_fusc hf'
      omega
  · exact hodd

/-- Leftmost-branch upper bound: `firstApp d ≤ 2 ^ (d - 1) - 1` for `d ≥ 1`. -/
theorem firstApp_le_two_pow_sub_one {d : ℕ} (hd : 1 ≤ d) :
    firstApp d ≤ 2 ^ (d - 1) - 1 := by
  apply firstApp_le
  have hp : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  rw [Rat.den_calkinWilfEnum, show 2 ^ (d - 1) - 1 + 2 = 2 ^ (d - 1) + 1 by omega,
    Nat.fusc_two_pow_add_one]
  omega

/-- Fibonacci depth lower bound: whenever `Nat.fib (k + 2) < d`, `2 ^ (k + 1) - 1 ≤ firstApp d`. -/
theorem two_pow_sub_one_le_firstApp_of_fib_lt {k d : ℕ} (hd : Nat.fib (k + 2) < d) :
    2 ^ (k + 1) - 1 ≤ firstApp d := by
  by_contra hlt
  have h1 : firstApp d < 2 ^ (k + 1) - 1 := by omega
  have hfib := Rat.den_calkinWilfEnum_le_fib h1
  have hden := firstApp_den_eq (show 1 ≤ d by omega)
  omega

/-- Locking predicate (`main.tex:99-101`, `def:locking`): level `a ≥ 2` locks iff
`\pi(a) = i_0(a)`. -/
def levelLocks (a : ℕ) : Prop :=
  2 ≤ a ∧ firstApp a = denomFirstStart a

@[simp, grind =]
theorem levelLocks_iff {a : ℕ} :
    levelLocks a ↔ 2 ≤ a ∧ firstApp a = denomFirstStart a := by rfl

/-- Infinite congruence obstruction to locking: since `firstApp a` is always odd for `a ≥ 2`,
no level `a ≡ 1 (mod 4)` or `a ≡ 2 (mod 4)` can lock. -/
theorem not_levelLocks_of_mod_four {a : ℕ} (ha : 2 ≤ a)
    (hmod : a % 4 = 1 ∨ a % 4 = 2) : ¬ levelLocks a := by
  rw [levelLocks_iff]
  rintro ⟨_, heq⟩
  have hodd := odd_firstApp ha
  have heven := denomFirstStart_even_of_mod_four hmod
  rw [heq] at hodd
  exact Nat.not_even_iff_odd.mpr hodd heven

/-! ### Local Coherence Shift Functions and Mirror Window (`eq:Fpm`, `eq:mirror`) -/

/-- Upper shift discrepancy `F_+(i) := \pi(n + i) - (i_0(n) + i)` (`main.tex:105-108`, `eq:Fpm`). -/
noncomputable def FPlus (n i : ℕ) : ℤ :=
  (firstApp (n + i) : ℤ) - ((denomFirstStart n : ℤ) + (i : ℤ))

/-- Lower shift discrepancy `F_-(i) := (i_0(n) - i) - \pi(n - i)` (`main.tex:105-108`, `eq:Fpm`). -/
noncomputable def FMinus (n i : ℕ) : ℤ :=
  ((denomFirstStart n : ℤ) - (i : ℤ)) - (firstApp (n - i) : ℤ)

/-- Definitional unfolding of `FPlus`. -/
theorem FPlus_def (n i : ℕ) :
    FPlus n i = (firstApp (n + i) : ℤ) - ((denomFirstStart n : ℤ) + (i : ℤ)) := by rfl

/-- Definitional unfolding of `FMinus`. -/
theorem FMinus_def (n i : ℕ) :
    FMinus n i = ((denomFirstStart n : ℤ) - (i : ℤ)) - (firstApp (n - i) : ℤ) := by rfl

/-- Zero characterization for `FPlus`. -/
theorem FPlus_eq_zero_iff {n i : ℕ} :
    FPlus n i = 0 ↔ firstApp (n + i) = denomFirstStart n + i := by
  rw [FPlus_def]
  omega

/-- Zero characterization for `FMinus` (requiring `i ≤ i_0(n)` so `ℕ`-subtraction agrees with
integer subtraction). -/
theorem FMinus_eq_zero_iff {n i : ℕ} (hi : i ≤ denomFirstStart n) :
    FMinus n i = 0 ↔ firstApp (n - i) = denomFirstStart n - i := by
  rw [FMinus_def]
  omega

/-- Mirror window `J_n = [i_0(n) - (n - 2), i_0(n) + (n - 2)]` in `ℤ` (`main.tex:110-112`,
`eq:mirror`). -/
def mirrorWindow (n : ℕ) : Set ℤ :=
  Set.Icc ((denomFirstStart n : ℤ) - ((n : ℤ) - 2))
    ((denomFirstStart n : ℤ) + ((n : ℤ) - 2))

/-- Definitional unfolding of `mirrorWindow`. -/
theorem mirrorWindow_def (n : ℕ) :
    mirrorWindow n = Set.Icc ((denomFirstStart n : ℤ) - ((n : ℤ) - 2))
      ((denomFirstStart n : ℤ) + ((n : ℤ) - 2)) := by rfl

@[simp, grind =]
theorem mem_mirrorWindow_iff {n : ℕ} {x : ℤ} :
    x ∈ mirrorWindow n ↔
      (denomFirstStart n : ℤ) - ((n : ℤ) - 2) ≤ x ∧
        x ≤ (denomFirstStart n : ℤ) + ((n : ℤ) - 2) := by
  rw [mirrorWindow_def, Set.mem_Icc]

/-! ### `SL_2(ℤ)` Generators and Literal `(w)_{21}` First-Appearance Map (`eq:LR`, `eq:pi-def`) -/

/-- Left shear generator `L = [[1, 0], [1, 1]] ∈ SL_2(ℤ)` (`main.tex:88-91`, `eq:LR`). -/
def cwMatrixL : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.cwGenL ℤ

/-- Right shear generator `R = [[1, 1], [0, 1]] ∈ SL_2(ℤ)` (`main.tex:88-91`, `eq:LR`). -/
def cwMatrixR : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.cwGenR ℤ

/-- Free-monoid `SL_2(ℤ)` product of a word `w : List Bool` (`false ↦ L`, `true ↦ R`) in
left-to-right multiplication order. -/
def cwWordSL2 (w : List Bool) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.cwWordHom ℤ (FreeMonoid.ofList w)

/-- Free-monoid `SL_2(ℤ)` product of `w.reverse`, matching `mulVec_one_one_cwWordHom_reverse`. -/
def cwWordSL2Rev (w : List Bool) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.cwWordHom ℤ (FreeMonoid.ofList w.reverse)

/-- Definitional unfolding of `cwMatrixL`. -/
theorem cwMatrixL_def : cwMatrixL = Matrix.SpecialLinearGroup.cwGenL ℤ := by rfl

/-- Definitional unfolding of `cwMatrixR`. -/
theorem cwMatrixR_def : cwMatrixR = Matrix.SpecialLinearGroup.cwGenR ℤ := by rfl

/-- Definitional unfolding of `cwWordSL2`. -/
theorem cwWordSL2_def (w : List Bool) :
    cwWordSL2 w = Matrix.SpecialLinearGroup.cwWordHom ℤ (FreeMonoid.ofList w) := by rfl

/-- Definitional unfolding of `cwWordSL2Rev`. -/
theorem cwWordSL2Rev_def (w : List Bool) :
    cwWordSL2Rev w = Matrix.SpecialLinearGroup.cwWordHom ℤ (FreeMonoid.ofList w.reverse) := by
  rfl

/-- Explicit matrix entries of `cwMatrixL`: `[[1, 0], [1, 1]]`. -/
theorem cwMatrixL_entries :
    (cwMatrixL : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∧
      (cwMatrixL : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 ∧
      (cwMatrixL : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 ∧
      (cwMatrixL : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
  rw [cwMatrixL_def, Matrix.SpecialLinearGroup.cwGenL_def]
  refine ⟨by simp, by simp, by simp, by simp⟩

/-- Explicit matrix entries of `cwMatrixR`: `[[1, 1], [0, 1]]`. -/
theorem cwMatrixR_entries :
    (cwMatrixR : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∧
      (cwMatrixR : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 ∧
      (cwMatrixR : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 ∧
      (cwMatrixR : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
  rw [cwMatrixR_def, Matrix.SpecialLinearGroup.cwGenR_def]
  refine ⟨by simp, by simp, by simp, by simp⟩

@[simp, grind =]
theorem cwMatrixL_00 : (cwMatrixL : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := cwMatrixL_entries.1

@[simp, grind =]
theorem cwMatrixL_01 : (cwMatrixL : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := cwMatrixL_entries.2.1

@[simp, grind =]
theorem cwMatrixL_10 : (cwMatrixL : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := cwMatrixL_entries.2.2.1

@[simp, grind =]
theorem cwMatrixL_11 : (cwMatrixL : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := cwMatrixL_entries.2.2.2

@[simp, grind =]
theorem cwMatrixR_00 : (cwMatrixR : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := cwMatrixR_entries.1

@[simp, grind =]
theorem cwMatrixR_01 : (cwMatrixR : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 := cwMatrixR_entries.2.1

@[simp, grind =]
theorem cwMatrixR_10 : (cwMatrixR : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := cwMatrixR_entries.2.2.1

@[simp, grind =]
theorem cwMatrixR_11 : (cwMatrixR : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := cwMatrixR_entries.2.2.2

@[simp, grind =]
theorem cwWordSL2_nil : cwWordSL2 [] = 1 := by
  simp [cwWordSL2_def]

@[simp, grind =]
theorem cwWordSL2_append (u v : List Bool) :
    cwWordSL2 (u ++ v) = cwWordSL2 u * cwWordSL2 v := by
  simp [cwWordSL2_def, FreeMonoid.ofList_append]

@[simp, grind =]
theorem cwWordSL2_singleton_false : cwWordSL2 [false] = cwMatrixL := by
  simp [cwWordSL2_def, cwMatrixL_def]

@[simp, grind =]
theorem cwWordSL2_singleton_true : cwWordSL2 [true] = cwMatrixR := by
  simp [cwWordSL2_def, cwMatrixR_def]

@[simp, grind =]
theorem cwWordSL2Rev_nil : cwWordSL2Rev [] = 1 := by
  simp [cwWordSL2Rev_def]

@[simp, grind =]
theorem cwWordSL2Rev_append (u v : List Bool) :
    cwWordSL2Rev (u ++ v) = cwWordSL2Rev v * cwWordSL2Rev u := by
  simp [cwWordSL2Rev_def, FreeMonoid.ofList_append]

@[simp, grind =]
theorem cwWordSL2Rev_singleton_false : cwWordSL2Rev [false] = cwMatrixL := by
  simp [cwWordSL2Rev_def, cwMatrixL_def]

@[simp, grind =]
theorem cwWordSL2Rev_singleton_true : cwWordSL2Rev [true] = cwMatrixR := by
  simp [cwWordSL2Rev_def, cwMatrixR_def]

/-- Entrywise power formula for `L^d`: `cwWordSL2 (List.replicate d false)` has entries
`[[1, 0], [d, 1]]`. -/
theorem cwWordSL2_replicate_false (d : ℕ) :
    (cwWordSL2 (List.replicate d false) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∧
      (cwWordSL2 (List.replicate d false) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 ∧
      (cwWordSL2 (List.replicate d false) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (d : ℤ) ∧
      (cwWordSL2 (List.replicate d false) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [List.replicate_succ, show false :: List.replicate d false =
      [false] ++ List.replicate d false from rfl, cwWordSL2_append,
      Matrix.SpecialLinearGroup.coe_mul, cwWordSL2_singleton_false]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, cwMatrixL_00, cwMatrixL_01,
      cwMatrixL_10, cwMatrixL_11, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    omega

/-- Power formula for `L^d` under `cwWordSL2Rev`. -/
theorem cwWordSL2Rev_replicate_false (d : ℕ) :
    cwWordSL2Rev (List.replicate d false) = cwWordSL2 (List.replicate d false) := by
  simp [cwWordSL2Rev_def, cwWordSL2_def]

/-- Literal matrix `(2, 1)`-entry first-appearance index (`main.tex:92-95`, `eq:pi-def`) using
left-to-right word multiplication `cwWordSL2`. -/
noncomputable def firstAppMat21 (d : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ w : List Bool, Nat.lengthLexRank w = r ∧
    (cwWordSL2 w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (d : ℤ)}

/-- Literal matrix `(2, 1)`-entry first-appearance index (`main.tex:92-95`, `eq:pi-def`) using
right-to-left path multiplication `cwWordSL2Rev`. -/
noncomputable def firstAppMat21Rev (d : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ w : List Bool, Nat.lengthLexRank w = r ∧
    (cwWordSL2Rev w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (d : ℤ)}

private lemma firstAppMat21_set_nonempty (d : ℕ) :
    {r : ℕ | ∃ w : List Bool, Nat.lengthLexRank w = r ∧
      (cwWordSL2 w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (d : ℤ)}.Nonempty :=
  ⟨Nat.lengthLexRank (List.replicate d false), List.replicate d false, rfl,
    (cwWordSL2_replicate_false d).2.2.1⟩

private lemma firstAppMat21Rev_set_nonempty (d : ℕ) :
    {r : ℕ | ∃ w : List Bool, Nat.lengthLexRank w = r ∧
      (cwWordSL2Rev w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (d : ℤ)}.Nonempty := by
  refine ⟨Nat.lengthLexRank (List.replicate d false), List.replicate d false, rfl, ?_⟩
  rw [cwWordSL2Rev_replicate_false]
  exact (cwWordSL2_replicate_false d).2.2.1

/-- Existence of a word attaining `firstAppMat21 d`. -/
theorem firstAppMat21_spec (d : ℕ) :
    ∃ w : List Bool, Nat.lengthLexRank w = firstAppMat21 d ∧
      (cwWordSL2 w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (d : ℤ) :=
  Nat.sInf_mem (firstAppMat21_set_nonempty d)

/-- Minimality bound for `firstAppMat21 d`. -/
theorem firstAppMat21_le {d : ℕ} {w : List Bool}
    (hw : (cwWordSL2 w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (d : ℤ)) :
    firstAppMat21 d ≤ Nat.lengthLexRank w :=
  Nat.sInf_le ⟨w, rfl, hw⟩

/-- Existence of a word attaining `firstAppMat21Rev d`. -/
theorem firstAppMat21Rev_spec (d : ℕ) :
    ∃ w : List Bool, Nat.lengthLexRank w = firstAppMat21Rev d ∧
      (cwWordSL2Rev w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (d : ℤ) :=
  Nat.sInf_mem (firstAppMat21Rev_set_nonempty d)

/-- Minimality bound for `firstAppMat21Rev d`. -/
theorem firstAppMat21Rev_le {d : ℕ} {w : List Bool}
    (hw : (cwWordSL2Rev w : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (d : ℤ)) :
    firstAppMat21Rev d ≤ Nat.lengthLexRank w :=
  Nat.sInf_le ⟨w, rfl, hw⟩

end Papers.arxiv_2509_10485
