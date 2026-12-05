module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. C. Cem Say, "Short and useful quantum
   proofs for sublogarithmic-space verifiers", arXiv:2505.08462,
   https://arxiv.org/abs/2505.08462. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08462.BinaryPadding
public import Papers.arxiv_2505_08462.CounterMachine

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Subroutines for the Stearns–Hartmanis–Lewis `O(log log n)`-Space Verifier

This module formalizes the deterministic two-way `O(log log n)`-space, polynomial-time algorithm of
Stearns, Hartmanis, and Lewis (1965) recognizing the binary counter language
`L_S = { bin(0)$bin(1)$...$bin(k) | k > 0 }` (`shlLang`).

We implement the verifier as a reusable four-counter subroutine (`ShlLbl`, `shlStepCode`) operating
on any alphabet `α` equipped with a projection `proj : α → UpperSym`, prove its exact correctness,
quadratic abstract time bound, and `O(log log n)` binary-register space bound on *all* inputs
(`shlCore_spec`), and instantiate it with `proj := id` to obtain the standalone compiled
single-work-tape `ClassicalMachine` (`shlMachine`) deciding `shlLang` in `O(log log n)` space and
polynomial time (`shlLang_decidable_loglog_space`).
-/

public section

namespace Papers.arxiv_2505_08462

/-! ### Binary Block Lemmas for `binUpper` and `shlWord` -/

private theorem bits_two_pow (L : ℕ) : (2 ^ L).bits = List.replicate L false ++ [true] := by
  induction L with
  | zero => decide
  | succ L ih =>
    have hbit : 2 ^ (L + 1) = Nat.bit false (2 ^ L) := by
      simp [Nat.bit, pow_succ]; ring
    rw [hbit, Nat.bits_append_bit _ _ (by intro h; exact absurd h (by positivity)), ih]
    rfl

theorem binUpper_two_pow (L : ℕ) :
    binUpper (2 ^ L) = UpperSym.one :: List.replicate L UpperSym.zero := by
  have hpos : 0 < 2 ^ L := by positivity
  simp only [binUpper_eq, binStr_of_pos hpos, bits_two_pow, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.reverse_replicate, List.singleton_append,
    List.map_cons, List.map_replicate, boolToUpper_eq]

theorem binUpper_two_pow_sub_one {L : ℕ} (hL : 1 ≤ L) :
    binUpper (2 ^ L - 1) = List.replicate L UpperSym.one := by
  simp [binUpper_eq, binStr_two_pow_sub_one hL, boolToUpper_eq]

private theorem bits_getElem_eq_testBit {n i : ℕ} (hi : i < n.bits.length) :
    n.bits[i] = n.testBit i := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp at hi
  | bit b m ih =>
    by_cases h0 : m = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp at hi
    · have hne : m = 0 → b = true := fun hm => by cases b <;> simp_all
      have hbits : (Nat.bit b m).bits = b :: m.bits := Nat.bits_append_bit m b hne
      cases i with
      | zero => simp [hbits]
      | succ i =>
        have hi' : i < m.bits.length := by rw [hbits] at hi; simpa using hi
        simp only [hbits, List.getElem_cons_succ, Nat.testBit_bit_succ]
        exact ih hi'

theorem binUpper_getElem_of_pos {k j : ℕ} (hk : 0 < k)
    (hj : j < Nat.log 2 k + 1) :
    (binUpper k)[j]'(by rw [binUpper_length]; exact hj) =
      boolToUpper (k.testBit (Nat.log 2 k - j)) := by
  have hlen : k.bits.length = Nat.log 2 k + 1 := by
    rw [← List.length_reverse, ← binStr_of_pos hk, binStr_length_eq]
  simp only [binUpper_eq, binStr_of_pos hk, List.getElem_map, List.getElem_reverse]
  congr 1
  have hidx : k.bits.length - 1 - j = Nat.log 2 k - j := by omega
  simp only [hidx]
  exact bits_getElem_eq_testBit (by omega)

theorem testBit_succ_of_trailing_ones {k t : ℕ}
    (h1 : ∀ i < t, k.testBit i = true) (h0 : k.testBit t = false) :
    ∀ i, (k + 1).testBit i = if i < t then false else if i = t then true else k.testBit i := by
  have hmod : k % 2 ^ (t + 1) = 2 ^ t - 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < t + 1
    · simp only [hi, decide_true, Bool.true_and]
      by_cases hit : i < t
      · rw [h1 i hit, Nat.testBit_two_pow_sub_one, decide_eq_true hit]
      · obtain rfl : i = t := by omega
        rw [h0, Nat.testBit_two_pow_sub_one, decide_eq_false (lt_irrefl _)]
    · simp only [hi, decide_false, Bool.false_and]
      rw [Nat.testBit_two_pow_sub_one, decide_eq_false (by omega)]
  have hdiv : k + 1 = 2 ^ (t + 1) * (k / 2 ^ (t + 1)) + 2 ^ t := by
    have hdm := Nat.div_add_mod k (2 ^ (t + 1))
    have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
  intro i
  by_cases hi : i < t + 1
  · have hmod' : (k + 1) % 2 ^ (t + 1) = 2 ^ t := by
      rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
    have := congrArg (fun x => x.testBit i) hmod'
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_two_pow] at this
    rw [this]
    by_cases hit : i < t
    · simp [hit, show t ≠ i by omega]
    · obtain rfl : i = t := by omega
      simp
  · have hge : t + 1 ≤ i := by omega
    have h1' : (k + 1) / 2 ^ (t + 1) = k / 2 ^ (t + 1) := by
      rw [hdiv, Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)), add_zero]
    have htb : ∀ n, n.testBit i = (n / 2 ^ (t + 1)).testBit (i - (t + 1)) := fun n => by
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hge]
    rw [htb (k + 1), htb k, h1']
    simp [show ¬ i < t by omega, show i ≠ t by omega]

theorem exists_trailing_ones_lt {k : ℕ} (_hk : 0 < k)
    (hlt : k < 2 ^ (Nat.log 2 k + 1) - 1) :
    ∃ t < Nat.log 2 k + 1,
      (∀ i < t, k.testBit i = true) ∧ k.testBit t = false := by
  have hex : ∃ t < Nat.log 2 k + 1, k.testBit t = false := by
    by_contra hall
    push Not at hall
    have heq : k = 2 ^ (Nat.log 2 k + 1) - 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hi : i < Nat.log 2 k + 1
      · simp [hi, hall i hi]
      · simp only [hi, decide_false]
        exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) k)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
    omega
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2⟩
  intro i hi
  have hni := Nat.find_min hex hi
  push Not at hni
  exact Bool.eq_true_of_not_eq_false (hni (lt_trans hi (Nat.find_spec hex).1))

theorem log_succ_of_lt {k : ℕ} (hk : 0 < k) (hlt : k < 2 ^ (Nat.log 2 k + 1) - 1) :
    Nat.log 2 (k + 1) = Nat.log 2 k := by
  apply le_antisymm
  · exact Nat.log_lt_of_lt_pow (by omega) (by omega) |> Nat.lt_succ_iff.mp
  · exact Nat.log_mono_right (Nat.le_succ k)

theorem shlWord_length_gt (k : ℕ) : k < (shlWord k).length := by
  induction k with
  | zero => simp [shlWord_zero]
  | succ k ih =>
    simp only [shlWord_succ, List.length_append, List.length_singleton]
    have := binUpper_length (k + 1)
    omega

theorem shlWord_prefix_of_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (shlWord k₂).take (shlWord k₁).length = shlWord k₁ := by
  induction h with
  | refl => simp
  | @step m hm ih =>
    rw [shlWord_succ, List.append_assoc, List.take_append_of_le_length]
    · exact ih
    · have : (shlWord k₁).length ≤ (shlWord m).length := by
        rw [← ih]; simp
      exact this

theorem shlWord_getElem_sep_of_lt {k₁ k₂ : ℕ} (h : k₁ < k₂) :
    (shlWord k₂)[(shlWord k₁).length]'(by
      have hpre := shlWord_prefix_of_le (Nat.succ_le_of_lt h)
      have hlen : (shlWord (k₁ + 1)).length ≤ (shlWord k₂).length := by
        rw [← hpre]; simp
      simp only [shlWord, List.length_append, List.length_singleton] at hlen
      omega) = UpperSym.sep := by
  have hpre := shlWord_prefix_of_le (Nat.succ_le_of_lt h)
  have hlt1 : (shlWord k₁).length < (shlWord (k₁ + 1)).length := by
    simp [shlWord_succ]
  have h1 : (shlWord k₂)[(shlWord k₁).length]'(by
      have hlen : (shlWord (k₁ + 1)).length ≤ (shlWord k₂).length := by
        rw [← hpre]; simp
      omega) = (shlWord (k₁ + 1))[(shlWord k₁).length]'hlt1 := by
    have := List.getElem_take (xs := shlWord k₂) (j := (shlWord (k₁ + 1)).length)
      (i := (shlWord k₁).length) (h := by
        have hlen : (shlWord (k₁ + 1)).length ≤ (shlWord k₂).length := by
          rw [← hpre]; simp
        simp [hlt1, hlen])
    simp only [hpre] at this
    exact this.symm
  rw [h1]
  simp [shlWord_succ, List.getElem_append_right]

theorem not_mem_shlLang_of_prefix_ne {u : List UpperSym} {k : ℕ}
    (hpre : u.take (shlWord k).length = shlWord k)
    (hne : u.length ≠ (shlWord k).length)
    (hbad : u.take (shlWord (k + 1)).length ≠ shlWord (k + 1)) :
    u ∉ shlLang := by
  rintro ⟨k', _, rfl⟩
  have hlen_le : (shlWord k).length ≤ (shlWord k').length := by
    by_contra hlt
    push Not at hlt
    have := congrArg List.length hpre
    simp [hlt.le] at this
    omega
  rcases lt_trichotomy k' k with hlt | rfl | hgt
  · have hpre' := shlWord_prefix_of_le (Nat.succ_le_of_lt hlt)
    have hlen' : (shlWord (k' + 1)).length ≤ (shlWord k).length := by
      rw [← hpre']; simp
    simp only [shlWord_succ, List.length_append, List.length_singleton] at hlen'
    omega
  · exact hne rfl
  · exact hbad (shlWord_prefix_of_le (Nat.succ_le_of_lt hgt))

/-! ### Reusable Four-Counter Subroutine for `shlLang` -/

/-- Control labels of the four-counter Stearns–Hartmanis–Lewis verifier subroutine. -/
inductive ShlLbl : Type where
  | start | p1 | p2 | p3 | p4 | p5 | p6 | p7
  | mainLoop
  | scanT_step | scanT_chk | scanT_inc
  | roll_findSep | roll_findSepChk | roll_clear1 | roll_stepOne | roll_chkOne
  | roll_copyL | roll_zeroLoop | roll_stepZero | roll_chkZero | roll_afterZeros | roll_incL
  | nr_copyL1 | nr_goR1_init | nr_goR1_loop | nr_goR1_dec | nr_goR1_step
  | nr_chkOne | nr_copyT1 | nr_zeroLoop | nr_zeroStep | nr_zeroChk | nr_chkEnd | nr_chkEndBr
  | nr_backT_copy | nr_backT_init | nr_backT_loop | nr_backT_step
  | nr_backL_copy | nr_backL_init | nr_backL_loop | nr_backL_step
  | nr_prefStep | nr_prefBr
  | nr_cmp0_copy | nr_cmp0_init | nr_cmp0_loop | nr_cmp0_step | nr_cmp0_chk
  | nr_cmp1_copy | nr_cmp1_init | nr_cmp1_loop | nr_cmp1_step | nr_cmp1_chk
  | nr_ret_copy | nr_ret_init | nr_ret_loop | nr_ret_step
  | nr_done_clear1
  | nr_adv1_copy | nr_adv1_init | nr_adv1_loop | nr_adv1_step
  | nr_adv2_copy | nr_adv2_init | nr_adv2_loop | nr_adv2_step
  deriving DecidableEq, Repr

/-- Explicit enumeration of `ShlLbl` establishing finiteness. -/
def shlLblList : List ShlLbl :=
  [.start, .p1, .p2, .p3, .p4, .p5, .p6, .p7,
   .mainLoop,
   .scanT_step, .scanT_chk, .scanT_inc,
   .roll_findSep, .roll_findSepChk, .roll_clear1, .roll_stepOne, .roll_chkOne,
   .roll_copyL, .roll_zeroLoop, .roll_stepZero, .roll_chkZero, .roll_afterZeros, .roll_incL,
   .nr_copyL1, .nr_goR1_init, .nr_goR1_loop, .nr_goR1_dec, .nr_goR1_step,
   .nr_chkOne, .nr_copyT1, .nr_zeroLoop, .nr_zeroStep, .nr_zeroChk, .nr_chkEnd, .nr_chkEndBr,
   .nr_backT_copy, .nr_backT_init, .nr_backT_loop, .nr_backT_step,
   .nr_backL_copy, .nr_backL_init, .nr_backL_loop, .nr_backL_step,
   .nr_prefStep, .nr_prefBr,
   .nr_cmp0_copy, .nr_cmp0_init, .nr_cmp0_loop, .nr_cmp0_step, .nr_cmp0_chk,
   .nr_cmp1_copy, .nr_cmp1_init, .nr_cmp1_loop, .nr_cmp1_step, .nr_cmp1_chk,
   .nr_ret_copy, .nr_ret_init, .nr_ret_loop, .nr_ret_step,
   .nr_done_clear1,
   .nr_adv1_copy, .nr_adv1_init, .nr_adv1_loop, .nr_adv1_step,
   .nr_adv2_copy, .nr_adv2_init, .nr_adv2_loop, .nr_adv2_step]

instance : Fintype ShlLbl where
  elems := shlLblList.toFinset
  complete l := List.mem_toFinset.mpr (by cases l <;> decide)

/-- Map a tape symbol on `α` to an `UpperSym` tape symbol via `proj`. -/
@[expose] def mapTapeSym {α : Type} (proj : α → UpperSym) : TapeSym α → TapeSym UpperSym
  | .leftEnd => .leftEnd
  | .sym a => .sym (proj a)
  | .rightEnd => .rightEnd

theorem mapTapeSym_readInput {α : Type} (proj : α → UpperSym) (w : List α) (pos : ℕ) :
    mapTapeSym proj (readInput w pos) = readInput (w.map proj) pos := by
  by_cases h0 : pos = 0
  · subst h0; rfl
  · simp only [readInput_eq, h0, ↓reduceIte]
    cases h : w[pos - 1]? with
    | none =>
      have hge : w.length ≤ pos - 1 := List.getElem?_eq_none_iff.mp h
      have hge' : (w.map proj).length ≤ pos - 1 := by simpa using hge
      rw [List.getElem?_eq_none hge']; rfl
    | some a =>
      have hlt : pos - 1 < w.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h; simp at h
      have ha : w[pos - 1] = a := by simpa [hlt] using h
      simp [hlt, ha, mapTapeSym]

/-- Reusable four-counter instruction table checking whether the projected input `w.map proj` lies
in `shlLang`. On success it jumps to `onDone` with `posI = |w| + 1` and `regs = ![L, 0, 0, 0]`
where `L = Nat.log 2 k + 1` is the length of the final block `bin(k)`. On failure it jumps to
`rej`. -/
@[expose] def shlStepCode {α L : Type} (proj : α → UpperSym)
    (embed : ShlLbl → L) (onDone rej : L) : ShlLbl → CounterInstr α L
  | .start => .moveI .right (embed .p1)
  | .p1 => .branchI fun s => match mapTapeSym proj s with
      | .sym .zero => embed .p2
      | _ => rej
  | .p2 => .moveI .right (embed .p3)
  | .p3 => .branchI fun s => match mapTapeSym proj s with
      | .sym .sep => embed .p4
      | _ => rej
  | .p4 => .moveI .right (embed .p5)
  | .p5 => .branchI fun s => match mapTapeSym proj s with
      | .sym .one => embed .p6
      | _ => rej
  | .p6 => .moveI .right (embed .p7)
  | .p7 => .inc 0 (embed .mainLoop)
  | .mainLoop => .branchI fun s => match mapTapeSym proj s with
      | .rightEnd => onDone
      | .sym .sep => embed .scanT_step
      | _ => rej
  | .scanT_step => .moveI .left (embed .scanT_chk)
  | .scanT_chk => .branchI fun s => match mapTapeSym proj s with
      | .sym .one => embed .scanT_inc
      | .sym .zero => embed .nr_copyL1
      | .sym .sep => embed .roll_findSep
      | _ => rej
  | .scanT_inc => .inc 1 (embed .scanT_step)
  | .roll_findSep => .moveI .right (embed .roll_findSepChk)
  | .roll_findSepChk => .branchI fun s => match mapTapeSym proj s with
      | .sym .one => embed .roll_findSep
      | .sym .sep => embed .roll_clear1
      | _ => rej
  | .roll_clear1 => .clear 1 (embed .roll_stepOne)
  | .roll_stepOne => .moveI .right (embed .roll_chkOne)
  | .roll_chkOne => .branchI fun s => match mapTapeSym proj s with
      | .sym .one => embed .roll_copyL
      | _ => rej
  | .roll_copyL => .copy 0 2 (embed .roll_zeroLoop)
  | .roll_zeroLoop => .decBranch 2 (embed .roll_afterZeros) (embed .roll_stepZero)
  | .roll_stepZero => .moveI .right (embed .roll_chkZero)
  | .roll_chkZero => .branchI fun s => match mapTapeSym proj s with
      | .sym .zero => embed .roll_zeroLoop
      | _ => rej
  | .roll_afterZeros => .moveI .right (embed .roll_incL)
  | .roll_incL => .inc 0 (embed .mainLoop)
  | .nr_copyL1 => .copy 0 2 (embed .nr_goR1_init)
  | .nr_goR1_init => .moveI .right (embed .nr_goR1_loop)
  | .nr_goR1_loop => .branchI fun s => match mapTapeSym proj s with
      | .rightEnd => rej
      | _ => embed .nr_goR1_dec
  | .nr_goR1_dec => .decBranch 2 (embed .nr_chkOne) (embed .nr_goR1_step)
  | .nr_goR1_step => .moveI .right (embed .nr_goR1_loop)
  | .nr_chkOne => .branchI fun s => match mapTapeSym proj s with
      | .sym .one => embed .nr_copyT1
      | _ => rej
  | .nr_copyT1 => .copy 1 2 (embed .nr_zeroLoop)
  | .nr_zeroLoop => .decBranch 2 (embed .nr_chkEnd) (embed .nr_zeroStep)
  | .nr_zeroStep => .moveI .right (embed .nr_zeroChk)
  | .nr_zeroChk => .branchI fun s => match mapTapeSym proj s with
      | .sym .zero => embed .nr_zeroLoop
      | _ => rej
  | .nr_chkEnd => .moveI .right (embed .nr_chkEndBr)
  | .nr_chkEndBr => .branchI fun s => match mapTapeSym proj s with
      | .sym .sep => embed .nr_backT_copy
      | .rightEnd => embed .nr_backT_copy
      | _ => rej
  | .nr_backT_copy => .copy 1 2 (embed .nr_backT_init)
  | .nr_backT_init => .moveI .left (embed .nr_backT_loop)
  | .nr_backT_loop => .decBranch 2 (embed .nr_backL_copy) (embed .nr_backT_step)
  | .nr_backT_step => .moveI .left (embed .nr_backT_loop)
  | .nr_backL_copy => .copy 0 2 (embed .nr_backL_init)
  | .nr_backL_init => .moveI .left (embed .nr_backL_loop)
  | .nr_backL_loop => .decBranch 2 (embed .nr_prefStep) (embed .nr_backL_step)
  | .nr_backL_step => .moveI .left (embed .nr_backL_loop)
  | .nr_prefStep => .moveI .left (embed .nr_prefBr)
  | .nr_prefBr => .branchI fun s => match mapTapeSym proj s with
      | .sym .zero => embed .nr_cmp0_copy
      | .sym .one => embed .nr_cmp1_copy
      | .sym .sep => embed .nr_done_clear1
      | _ => rej
  | .nr_cmp0_copy => .copy 0 2 (embed .nr_cmp0_init)
  | .nr_cmp0_init => .moveI .right (embed .nr_cmp0_loop)
  | .nr_cmp0_loop => .decBranch 2 (embed .nr_cmp0_chk) (embed .nr_cmp0_step)
  | .nr_cmp0_step => .moveI .right (embed .nr_cmp0_loop)
  | .nr_cmp0_chk => .branchI fun s => match mapTapeSym proj s with
      | .sym .zero => embed .nr_ret_copy
      | _ => rej
  | .nr_cmp1_copy => .copy 0 2 (embed .nr_cmp1_init)
  | .nr_cmp1_init => .moveI .right (embed .nr_cmp1_loop)
  | .nr_cmp1_loop => .decBranch 2 (embed .nr_cmp1_chk) (embed .nr_cmp1_step)
  | .nr_cmp1_step => .moveI .right (embed .nr_cmp1_loop)
  | .nr_cmp1_chk => .branchI fun s => match mapTapeSym proj s with
      | .sym .one => embed .nr_ret_copy
      | _ => rej
  | .nr_ret_copy => .copy 0 2 (embed .nr_ret_init)
  | .nr_ret_init => .moveI .left (embed .nr_ret_loop)
  | .nr_ret_loop => .decBranch 2 (embed .nr_prefStep) (embed .nr_ret_step)
  | .nr_ret_step => .moveI .left (embed .nr_ret_loop)
  | .nr_done_clear1 => .clear 1 (embed .nr_adv1_copy)
  | .nr_adv1_copy => .copy 0 2 (embed .nr_adv1_init)
  | .nr_adv1_init => .moveI .right (embed .nr_adv1_loop)
  | .nr_adv1_loop => .decBranch 2 (embed .nr_adv2_copy) (embed .nr_adv1_step)
  | .nr_adv1_step => .moveI .right (embed .nr_adv1_loop)
  | .nr_adv2_copy => .copy 0 2 (embed .nr_adv2_init)
  | .nr_adv2_init => .moveI .right (embed .nr_adv2_loop)
  | .nr_adv2_loop => .decBranch 2 (embed .mainLoop) (embed .nr_adv2_step)
  | .nr_adv2_step => .moveI .right (embed .nr_adv2_loop)

/-! ### Reusable Execution Trace Helpers for `CounterProg` -/

/-- Stronger reachability tracking that all strictly intermediate labels stay non-halting. -/
@[expose] def CounterProg.ReachesNH {α : Type} (P : CounterProg α) (w : List α)
    (st₁ st₂ : CounterState P.L) (T S : ℕ) : Prop :=
  P.Reaches w st₁ st₂ T S ∧
  ∀ k < T, ((P.step w)^[k] st₁).lbl ≠ P.acc ∧ ((P.step w)^[k] st₁).lbl ≠ P.rej

theorem CounterProg.ReachesNH.refl {α : Type} {P : CounterProg α} {w : List α}
    {st : CounterState P.L} {S : ℕ} (hS : maxRegSize st.regs ≤ S) :
    P.ReachesNH w st st 0 S :=
  ⟨CounterProg.Reaches.refl hS, fun _ h => by omega⟩

theorem CounterProg.ReachesNH.trans {α : Type} {P : CounterProg α} {w : List α}
    {st₁ st₂ st₃ : CounterState P.L} {T₁ T₂ S₁ S₂ : ℕ}
    (h₁ : P.ReachesNH w st₁ st₂ T₁ S₁) (h₂ : P.ReachesNH w st₂ st₃ T₂ S₂) :
    P.ReachesNH w st₁ st₃ (T₁ + T₂) (max S₁ S₂) := by
  refine ⟨h₁.1.trans h₂.1, fun k hk => ?_⟩
  rcases lt_or_ge k T₁ with hlt | hge
  · exact h₁.2 k hlt
  · have : k = T₁ + (k - T₁) := by omega
    rw [this, add_comm, Function.iterate_add_apply, h₁.1.1]
    exact h₂.2 (k - T₁) (by omega)

theorem CounterProg.ReachesNH.mono_space {α : Type} {P : CounterProg α} {w : List α}
    {st₁ st₂ : CounterState P.L} {T S S' : ℕ}
    (h : P.ReachesNH w st₁ st₂ T S) (hS : S ≤ S') :
    P.ReachesNH w st₁ st₂ T S' :=
  ⟨⟨h.1.1, fun k hk => (h.1.2.1 k hk).trans hS, h.1.2.2⟩, h.2⟩

theorem CounterProg.ReachesNH.single {α : Type} {P : CounterProg α} {w : List α}
    {st : CounterState P.L} {S : ℕ}
    (hnh : st.lbl ≠ P.acc ∧ st.lbl ≠ P.rej)
    (hsafe : P.SafeStep w st)
    (hS0 : maxRegSize st.regs ≤ S) (hS1 : maxRegSize (P.step w st).regs ≤ S) :
    P.ReachesNH w st (P.step w st) 1 S :=
  ⟨CounterProg.Reaches.single hsafe hS0 hS1, fun k hk => by
    obtain rfl : k = 0 := by omega
    exact hnh⟩

theorem CounterProg.ReachesNH.step_left {α : Type} {P : CounterProg α} {w : List α}
    {st₁ st₂ : CounterState P.L} {T S : ℕ}
    (hnh : st₁.lbl ≠ P.acc ∧ st₁.lbl ≠ P.rej)
    (hsafe : P.SafeStep w st₁) (hS0 : maxRegSize st₁.regs ≤ S)
    (hrest : P.ReachesNH w (P.step w st₁) st₂ T S) :
    P.ReachesNH w st₁ st₂ (T + 1) S := by
  have h1 : P.ReachesNH w st₁ (P.step w st₁) 1 S :=
    CounterProg.ReachesNH.single hnh hsafe hS0 (hrest.1.2.1 0 (Nat.zero_le _))
  simpa [Nat.add_comm, max_self] using h1.trans hrest

theorem CounterProg.ReachesNH.step_moveI {α : Type} {P : CounterProg α} {w : List α}
    {l next : P.L} {d : Move} {posI T S : ℕ} {regs : Fin 4 → ℕ} {st₂ : CounterState P.L}
    (hnh : l ≠ P.acc ∧ l ≠ P.rej) (hcode : P.code l = .moveI d next)
    (hpos : posI ≤ w.length + 1)
    (hbd : (posI = 0 → d ≠ .left) ∧ (posI = w.length + 1 → d ≠ .right))
    (hS0 : maxRegSize regs ≤ S)
    (hrest : P.ReachesNH w ⟨next, d.apply posI, regs⟩ st₂ T S) :
    P.ReachesNH w ⟨l, posI, regs⟩ st₂ (T + 1) S := by
  apply CounterProg.ReachesNH.step_left hnh ⟨hpos, fun _ _ => by rw [hcode]; exact hbd⟩ hS0
  simpa [CounterProg.step_eq, hnh.1, hnh.2, hcode] using hrest

theorem CounterProg.ReachesNH.step_branchI {α : Type} {P : CounterProg α} {w : List α}
    {l : P.L} {f : TapeSym α → P.L} {posI T S : ℕ} {regs : Fin 4 → ℕ} {st₂ : CounterState P.L}
    (hnh : l ≠ P.acc ∧ l ≠ P.rej) (hcode : P.code l = .branchI f)
    (hpos : posI ≤ w.length + 1) (hS0 : maxRegSize regs ≤ S)
    (hrest : P.ReachesNH w ⟨f (readInput w posI), posI, regs⟩ st₂ T S) :
    P.ReachesNH w ⟨l, posI, regs⟩ st₂ (T + 1) S := by
  apply CounterProg.ReachesNH.step_left hnh ⟨hpos, fun _ _ => by rw [hcode]; trivial⟩ hS0
  simpa [CounterProg.step_eq, hnh.1, hnh.2, hcode] using hrest

theorem CounterProg.ReachesNH.step_inc {α : Type} {P : CounterProg α} {w : List α}
    {l next : P.L} {r : Fin 4} {posI T S : ℕ} {regs : Fin 4 → ℕ} {st₂ : CounterState P.L}
    (hnh : l ≠ P.acc ∧ l ≠ P.rej) (hcode : P.code l = .inc r next)
    (hpos : posI ≤ w.length + 1) (hS0 : maxRegSize regs ≤ S)
    (hrest : P.ReachesNH w ⟨next, posI, Function.update regs r (regs r + 1)⟩ st₂ T S) :
    P.ReachesNH w ⟨l, posI, regs⟩ st₂ (T + 1) S := by
  apply CounterProg.ReachesNH.step_left hnh ⟨hpos, fun _ _ => by rw [hcode]; trivial⟩ hS0
  simpa [CounterProg.step_eq, hnh.1, hnh.2, hcode] using hrest

theorem CounterProg.ReachesNH.step_decZero {α : Type} {P : CounterProg α} {w : List α}
    {l onZ onP : P.L} {r : Fin 4} {posI T S : ℕ} {regs : Fin 4 → ℕ} {st₂ : CounterState P.L}
    (hnh : l ≠ P.acc ∧ l ≠ P.rej) (hcode : P.code l = .decBranch r onZ onP)
    (hpos : posI ≤ w.length + 1) (hz : regs r = 0) (hS0 : maxRegSize regs ≤ S)
    (hrest : P.ReachesNH w ⟨onZ, posI, regs⟩ st₂ T S) :
    P.ReachesNH w ⟨l, posI, regs⟩ st₂ (T + 1) S := by
  apply CounterProg.ReachesNH.step_left hnh ⟨hpos, fun _ _ => by rw [hcode]; trivial⟩ hS0
  simpa [CounterProg.step_eq, hnh.1, hnh.2, hcode, hz] using hrest

theorem CounterProg.ReachesNH.step_decPos {α : Type} {P : CounterProg α} {w : List α}
    {l onZ onP : P.L} {r : Fin 4} {posI T S : ℕ} {regs : Fin 4 → ℕ} {st₂ : CounterState P.L}
    (hnh : l ≠ P.acc ∧ l ≠ P.rej) (hcode : P.code l = .decBranch r onZ onP)
    (hpos : posI ≤ w.length + 1) (hne : regs r ≠ 0) (hS0 : maxRegSize regs ≤ S)
    (hrest : P.ReachesNH w ⟨onP, posI, Function.update regs r (regs r - 1)⟩ st₂ T S) :
    P.ReachesNH w ⟨l, posI, regs⟩ st₂ (T + 1) S := by
  apply CounterProg.ReachesNH.step_left hnh ⟨hpos, fun _ _ => by rw [hcode]; trivial⟩ hS0
  simpa [CounterProg.step_eq, hnh.1, hnh.2, hcode, hne] using hrest

theorem CounterProg.ReachesNH.step_copy {α : Type} {P : CounterProg α} {w : List α}
    {l next : P.L} {src dst : Fin 4} {posI T S : ℕ} {regs : Fin 4 → ℕ} {st₂ : CounterState P.L}
    (hnh : l ≠ P.acc ∧ l ≠ P.rej) (hcode : P.code l = .copy src dst next)
    (hpos : posI ≤ w.length + 1) (hS0 : maxRegSize regs ≤ S)
    (hrest : P.ReachesNH w ⟨next, posI, Function.update regs dst (regs src)⟩ st₂ T S) :
    P.ReachesNH w ⟨l, posI, regs⟩ st₂ (T + 1) S := by
  apply CounterProg.ReachesNH.step_left hnh ⟨hpos, fun _ _ => by rw [hcode]; trivial⟩ hS0
  simpa [CounterProg.step_eq, hnh.1, hnh.2, hcode] using hrest

theorem CounterProg.ReachesNH.step_clear {α : Type} {P : CounterProg α} {w : List α}
    {l next : P.L} {r : Fin 4} {posI T S : ℕ} {regs : Fin 4 → ℕ} {st₂ : CounterState P.L}
    (hnh : l ≠ P.acc ∧ l ≠ P.rej) (hcode : P.code l = .clear r next)
    (hpos : posI ≤ w.length + 1) (hS0 : maxRegSize regs ≤ S)
    (hrest : P.ReachesNH w ⟨next, posI, Function.update regs r 0⟩ st₂ T S) :
    P.ReachesNH w ⟨l, posI, regs⟩ st₂ (T + 1) S := by
  apply CounterProg.ReachesNH.step_left hnh ⟨hpos, fun _ _ => by rw [hcode]; trivial⟩ hS0
  simpa [CounterProg.step_eq, hnh.1, hnh.2, hcode] using hrest

theorem CounterProg.ReachesNH.step_div2 {α : Type} {P : CounterProg α} {w : List α}
    {l next : P.L} {r : Fin 4} {posI T S : ℕ} {regs : Fin 4 → ℕ} {st₂ : CounterState P.L}
    (hnh : l ≠ P.acc ∧ l ≠ P.rej) (hcode : P.code l = .div2 r next)
    (hpos : posI ≤ w.length + 1) (hS0 : maxRegSize regs ≤ S)
    (hrest : P.ReachesNH w ⟨next, posI, Function.update regs r (regs r / 2)⟩ st₂ T S) :
    P.ReachesNH w ⟨l, posI, regs⟩ st₂ (T + 1) S := by
  apply CounterProg.ReachesNH.step_left hnh ⟨hpos, fun _ _ => by rw [hcode]; trivial⟩ hS0
  simpa [CounterProg.step_eq, hnh.1, hnh.2, hcode] using hrest

theorem CounterProg.ReachesNH.step_mul2 {α : Type} {P : CounterProg α} {w : List α}
    {l next : P.L} {r : Fin 4} {posI T S : ℕ} {regs : Fin 4 → ℕ} {st₂ : CounterState P.L}
    (hnh : l ≠ P.acc ∧ l ≠ P.rej) (hcode : P.code l = .mul2 r next)
    (hpos : posI ≤ w.length + 1) (hS0 : maxRegSize regs ≤ S)
    (hrest : P.ReachesNH w ⟨next, posI, Function.update regs r (2 * regs r)⟩ st₂ T S) :
    P.ReachesNH w ⟨l, posI, regs⟩ st₂ (T + 1) S := by
  apply CounterProg.ReachesNH.step_left hnh ⟨hpos, fun _ _ => by rw [hcode]; trivial⟩ hS0
  simpa [CounterProg.step_eq, hnh.1, hnh.2, hcode] using hrest

/-- Helper: construct a 4-register assignment `(r0, r1, r2, r3)`. -/
@[expose] def mkRegs (r0 r1 r2 r3 : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2
  | ⟨3, _⟩ => r3

@[simp] theorem mkRegs_0 (r0 r1 r2 r3 : ℕ) : mkRegs r0 r1 r2 r3 0 = r0 := rfl
@[simp] theorem mkRegs_1 (r0 r1 r2 r3 : ℕ) : mkRegs r0 r1 r2 r3 1 = r1 := rfl
@[simp] theorem mkRegs_2 (r0 r1 r2 r3 : ℕ) : mkRegs r0 r1 r2 r3 2 = r2 := rfl
@[simp] theorem mkRegs_3 (r0 r1 r2 r3 : ℕ) : mkRegs r0 r1 r2 r3 3 = r3 := rfl

theorem mkRegs_eq (r0 r1 r2 r3 : ℕ) (i : Fin 4) :
    mkRegs r0 r1 r2 r3 i = match i with
      | ⟨0, _⟩ => r0 | ⟨1, _⟩ => r1 | ⟨2, _⟩ => r2 | ⟨3, _⟩ => r3 := by
  match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem maxRegSize_mkRegs {a b c d M : ℕ}
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M) :
    maxRegSize (mkRegs a b c d) ≤ M.size := by
  rw [maxRegSize_eq]
  exact max_le
    (max_le (Nat.size_le_size ha) (Nat.size_le_size hb))
    (max_le (Nat.size_le_size hc) (Nat.size_le_size hd))

theorem update_mkRegs_0 (a b c d v : ℕ) :
    Function.update (mkRegs a b c d) 0 v = mkRegs v b c d := by
  funext r; match r with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem update_mkRegs_1 (a b c d v : ℕ) :
    Function.update (mkRegs a b c d) 1 v = mkRegs a v c d := by
  funext r; match r with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem update_mkRegs_2 (a b c d v : ℕ) :
    Function.update (mkRegs a b c d) 2 v = mkRegs a b v d := by
  funext r; match r with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem update_mkRegs_3 (a b c d v : ℕ) :
    Function.update (mkRegs a b c d) 3 v = mkRegs a b c v := by
  funext r; match r with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem mkRegs_zero : mkRegs 0 0 0 0 = fun _ => 0 := by
  funext r; match r with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-! ### Subroutine Loop Lemmas for `shlStepCode` -/

theorem read_sym_eq {α : Type} (proj : α → UpperSym) (w : List α) {pos : ℕ} {s : UpperSym}
    (hpos : 1 ≤ pos) (hget : (w.map proj)[pos - 1]? = some s) :
    mapTapeSym proj (readInput w pos) = .sym s := by
  rw [mapTapeSym_readInput, readInput_eq]
  have hne : pos ≠ 0 := by omega
  simp [hne, hget]

theorem read_sym_ne {α : Type} (proj : α → UpperSym) (w : List α) {pos : ℕ} {s : UpperSym}
    (hpos : 1 ≤ pos) (hget : (w.map proj)[pos - 1]? ≠ some s) :
    mapTapeSym proj (readInput w pos) ≠ .sym s := by
  rw [mapTapeSym_readInput, readInput_eq]
  have hne : pos ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  cases hg : (w.map proj)[pos - 1]? with
  | none => simp
  | some s' =>
    simp only [ne_eq, TapeSym.sym.injEq]
    intro hs; subst hs; exact hget hg

theorem read_rightEnd_eq {α : Type} (proj : α → UpperSym) (w : List α) :
    mapTapeSym proj (readInput w (w.length + 1)) = .rightEnd := by
  rw [mapTapeSym_readInput, readInput_eq]
  simp

theorem read_ne_rightEnd {α : Type} (proj : α → UpperSym) (w : List α)
    {pos : ℕ} (hpos : pos ≤ w.length) :
    mapTapeSym proj (readInput w pos) ≠ .rightEnd := by
  rw [mapTapeSym_readInput, readInput_eq]
  by_cases h0 : pos = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hlt : pos - 1 < (w.map proj).length := by simp; omega
    rw [List.getElem?_eq_getElem hlt]; simp

section ShlSubroutines

variable {α : Type} (P : CounterProg α) (proj : α → UpperSym)
  (embed : ShlLbl → P.L) (onDone rej : P.L)
  (hnhE : ∀ l, embed l ≠ P.acc ∧ embed l ≠ P.rej)
  (hcodeE : ∀ l, P.code (embed l) = shlStepCode proj embed onDone rej l)
  (w : List α)

include hnhE hcodeE

private theorem shl_dec2_zero_exit (loopLbl stepLbl : ShlLbl) (next : P.L)
    (hloop : shlStepCode proj embed onDone rej loopLbl = .decBranch 2 next (embed stepLbl))
    (r0 r1 posI M : ℕ) (hpos : posI ≤ w.length + 1) (hr0 : r0 ≤ M) (hr1 : r1 ≤ M) :
    P.ReachesNH w ⟨embed loopLbl, posI, mkRegs r0 r1 0 0⟩
      ⟨next, posI, mkRegs r0 r1 0 0⟩ 1 M.size := by
  apply CounterProg.ReachesNH.step_decZero (hnhE loopLbl) (by rw [hcodeE, hloop])
    hpos rfl (maxRegSize_mkRegs hr0 hr1 (Nat.zero_le _) (Nat.zero_le _))
  exact CounterProg.ReachesNH.refl (P := P) (w := w)
    (maxRegSize_mkRegs hr0 hr1 (Nat.zero_le _) (Nat.zero_le _))

private theorem shl_dec2_step_right (loopLbl stepLbl : ShlLbl) (loopNext stepNext : P.L)
    (hloop : shlStepCode proj embed onDone rej loopLbl = .decBranch 2 loopNext (embed stepLbl))
    (hstep : shlStepCode proj embed onDone rej stepLbl = .moveI .right stepNext)
    (r0 r1 d posI M T : ℕ) (hpos : posI ≤ w.length)
    (hr0 : r0 ≤ M) (hr1 : r1 ≤ M) (hd : d + 1 ≤ M) (dst : CounterState P.L)
    (hrest : P.ReachesNH w ⟨stepNext, posI + 1, mkRegs r0 r1 d 0⟩ dst T M.size) :
    P.ReachesNH w ⟨embed loopLbl, posI, mkRegs r0 r1 (d + 1) 0⟩ dst (T + 2) M.size := by
  apply CounterProg.ReachesNH.step_decPos (hnhE loopLbl) (by rw [hcodeE, hloop])
    (by omega) (by simp [mkRegs]) (maxRegSize_mkRegs hr0 hr1 hd (Nat.zero_le _))
  simp only [mkRegs, Nat.add_sub_cancel, update_mkRegs_2]
  apply CounterProg.ReachesNH.step_moveI (hnhE stepLbl) (by rw [hcodeE, hstep])
    (by omega) ⟨fun _ h => by simp at h, by omega⟩
    (maxRegSize_mkRegs hr0 hr1 (by omega) (Nat.zero_le _))
  simpa [Move.apply_eq] using hrest

-- Generic loop lemma: walk right `d` steps using `r2`.
theorem walkR_loop_reaches (loopLbl stepLbl : ShlLbl) (next : P.L)
    (hloop : shlStepCode proj embed onDone rej loopLbl = .decBranch 2 next (embed stepLbl))
    (hstep : shlStepCode proj embed onDone rej stepLbl = .moveI .right (embed loopLbl))
    (r0 r1 d posI M : ℕ) (hpos : posI + d ≤ w.length + 1)
    (hr0 : r0 ≤ M) (hr1 : r1 ≤ M) (hd : d ≤ M) :
    P.ReachesNH w ⟨embed loopLbl, posI, mkRegs r0 r1 d 0⟩
      ⟨next, posI + d, mkRegs r0 r1 0 0⟩ (2 * d + 1) M.size := by
  induction d generalizing posI with
  | zero =>
    simpa using shl_dec2_zero_exit P proj embed onDone rej hnhE hcodeE w loopLbl stepLbl next
      hloop r0 r1 posI M (by omega) hr0 hr1
  | succ d ih =>
    have hrec := ih (posI + 1) (by omega) (by omega)
    refine shl_dec2_step_right P proj embed onDone rej hnhE hcodeE w loopLbl stepLbl next
      (embed loopLbl) hloop hstep r0 r1 d posI M (2 * d + 1) (by omega) hr0 hr1 hd _ ?_
    simpa [show posI + 1 + d = posI + (d + 1) by omega] using hrec

-- Generic loop lemma: walk left `d` steps using `r2`.
theorem walkL_loop_reaches (loopLbl stepLbl : ShlLbl) (next : P.L)
    (hloop : shlStepCode proj embed onDone rej loopLbl = .decBranch 2 next (embed stepLbl))
    (hstep : shlStepCode proj embed onDone rej stepLbl = .moveI .left (embed loopLbl))
    (r0 r1 d posI M : ℕ) (hposL : d ≤ posI) (hposR : posI ≤ w.length + 1)
    (hr0 : r0 ≤ M) (hr1 : r1 ≤ M) (hd : d ≤ M) :
    P.ReachesNH w ⟨embed loopLbl, posI, mkRegs r0 r1 d 0⟩
      ⟨next, posI - d, mkRegs r0 r1 0 0⟩ (2 * d + 1) M.size := by
  induction d generalizing posI with
  | zero =>
    simpa using shl_dec2_zero_exit P proj embed onDone rej hnhE hcodeE w loopLbl stepLbl next
      hloop r0 r1 posI M hposR hr0 hr1
  | succ d ih =>
    apply CounterProg.ReachesNH.step_decPos (hnhE loopLbl) (by rw [hcodeE, hloop])
      (by omega) (by simp [mkRegs]) (maxRegSize_mkRegs hr0 hr1 hd (Nat.zero_le _))
    simp only [mkRegs, Nat.add_sub_cancel, update_mkRegs_2]
    apply CounterProg.ReachesNH.step_moveI (hnhE stepLbl) (by rw [hcodeE, hstep])
      (by omega) ⟨by omega, fun _ h => by simp at h⟩
      (maxRegSize_mkRegs hr0 hr1 (by omega) (Nat.zero_le _))
    have hrec := ih (posI - 1) (by omega) (by omega) (by omega)
    simpa [Move.apply_eq, show posI - 1 - d = posI - (d + 1) by omega] using hrec

-- Generic zero-checking loop (`roll_zeroLoop` / `nr_zeroLoop`).
theorem checkZeros_reaches (loopLbl stepLbl chkLbl afterLbl : ShlLbl)
    (hloop : shlStepCode proj embed onDone rej loopLbl =
      .decBranch 2 (embed afterLbl) (embed stepLbl))
    (hstep : shlStepCode proj embed onDone rej stepLbl = .moveI .right (embed chkLbl))
    (hchk : shlStepCode proj embed onDone rej chkLbl = .branchI fun s =>
      match mapTapeSym proj s with | .sym .zero => embed loopLbl | _ => rej)
    (r0 r1 d posI M : ℕ) (hpos : posI ≤ w.length)
    (hr0 : r0 ≤ M) (hr1 : r1 ≤ M) (hd : d ≤ M)
    (hall : ∀ j < d, (w.map proj)[posI + j]? = some .zero) :
    P.ReachesNH w ⟨embed loopLbl, posI, mkRegs r0 r1 d 0⟩
      ⟨embed afterLbl, posI + d, mkRegs r0 r1 0 0⟩ (3 * d + 1) M.size := by
  induction d generalizing posI with
  | zero =>
    simpa using shl_dec2_zero_exit P proj embed onDone rej hnhE hcodeE w loopLbl stepLbl
      (embed afterLbl) hloop r0 r1 posI M (by omega) hr0 hr1
  | succ d ih =>
    have h0 : (w.map proj)[posI]? = some .zero := by simpa using hall 0 (Nat.succ_pos d)
    have hlt0 : posI < w.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at h0; simp at h0
    refine shl_dec2_step_right P proj embed onDone rej hnhE hcodeE w loopLbl stepLbl
      (embed afterLbl) (embed chkLbl) hloop hstep r0 r1 d posI M (3 * d + 2) hlt0.le
      hr0 hr1 hd _ ?_
    apply CounterProg.ReachesNH.step_branchI (hnhE chkLbl) (by rw [hcodeE, hchk])
      (by omega) (maxRegSize_mkRegs hr0 hr1 (by omega) (Nat.zero_le _))
    have hread : mapTapeSym proj (readInput w (posI + 1)) = .sym .zero :=
      read_sym_eq proj w (by omega) (by simpa using h0)
    simp only [hread]
    have hrec := ih (posI + 1) (by omega) (by omega) fun j hj => by
      have := hall (j + 1) (by omega); rwa [show posI + (j + 1) = posI + 1 + j by omega] at this
    simpa [show posI + 1 + d = posI + (d + 1) by omega] using hrec

theorem checkZeros_reject (loopLbl stepLbl chkLbl afterLbl : ShlLbl)
    (hloop : shlStepCode proj embed onDone rej loopLbl =
      .decBranch 2 (embed afterLbl) (embed stepLbl))
    (hstep : shlStepCode proj embed onDone rej stepLbl = .moveI .right (embed chkLbl))
    (hchk : shlStepCode proj embed onDone rej chkLbl = .branchI fun s =>
      match mapTapeSym proj s with | .sym .zero => embed loopLbl | _ => rej)
    (r0 r1 d posI M : ℕ) (hpos : posI ≤ w.length)
    (hr0 : r0 ≤ M) (hr1 : r1 ≤ M) (hd : d ≤ M)
    (hfail : ¬ ∀ j < d, (w.map proj)[posI + j]? = some .zero) :
    ∃ T ≤ 3 * d, ∃ posI' regs',
      P.ReachesNH w ⟨embed loopLbl, posI, mkRegs r0 r1 d 0⟩ ⟨rej, posI', regs'⟩ T M.size := by
  induction d generalizing posI with
  | zero => exact absurd (fun _ h => by omega) hfail
  | succ d ih =>
    by_cases h0 : (w.map proj)[posI]? = some .zero
    · have hlt0 : posI < w.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by simp; omega)] at h0; simp at h0
      have hfail' : ¬ ∀ j < d, (w.map proj)[posI + 1 + j]? = some .zero := by
        intro hall; apply hfail; intro j hj
        cases j with
        | zero => simpa using h0
        | succ j => rw [show posI + (j + 1) = posI + 1 + j by omega]; exact hall j (by omega)
      obtain ⟨T', hT', posI', regs', hrec⟩ := ih (posI + 1) (by omega) (by omega) hfail'
      refine ⟨T' + 3, by omega, posI', regs', ?_⟩
      refine shl_dec2_step_right P proj embed onDone rej hnhE hcodeE w loopLbl stepLbl
        (embed afterLbl) (embed chkLbl) hloop hstep r0 r1 d posI M (T' + 1) hlt0.le
        hr0 hr1 hd _ ?_
      apply CounterProg.ReachesNH.step_branchI (hnhE chkLbl) (by rw [hcodeE, hchk])
        (by omega) (maxRegSize_mkRegs hr0 hr1 (by omega) (Nat.zero_le _))
      have hread : mapTapeSym proj (readInput w (posI + 1)) = .sym .zero :=
        read_sym_eq proj w (by omega) (by simpa using h0)
      simpa [hread] using hrec
    · refine ⟨3, by omega, posI + 1, mkRegs r0 r1 d 0, ?_⟩
      apply CounterProg.ReachesNH.step_decPos (hnhE loopLbl) (by rw [hcodeE, hloop])
        (by omega) (by simp [mkRegs]) (maxRegSize_mkRegs hr0 hr1 hd (Nat.zero_le _))
      simp only [mkRegs, Nat.add_sub_cancel, update_mkRegs_2]
      apply CounterProg.ReachesNH.step_moveI (hnhE stepLbl) (by rw [hcodeE, hstep])
        (by omega) ⟨fun _ h => by simp at h, by omega⟩
        (maxRegSize_mkRegs hr0 hr1 (by omega) (Nat.zero_le _))
      apply CounterProg.ReachesNH.step_branchI (hnhE chkLbl) (by rw [hcodeE, hchk])
        (by simp [Move.apply_eq]; omega) (maxRegSize_mkRegs hr0 hr1 (by omega) (Nat.zero_le _))
      have hne := read_sym_ne proj w (pos := posI + 1) (by omega) (by simpa using h0)
      simp only [Move.apply_eq]
      cases hm : mapTapeSym proj (readInput w (posI + 1)) with
      | leftEnd | rightEnd =>
        exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hr0 hr1 (by omega) (Nat.zero_le _))
      | sym s =>
        cases s with
        | zero => exact absurd hm hne
        | one | sep =>
          exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hr0 hr1 (by omega) (Nat.zero_le _))

-- Scan `t` trailing 1s leftward from `posI` (`scanT_step`).
theorem scanT_reaches (L t0 t posI M : ℕ)
    (hposL : t + 1 ≤ posI) (hposR : posI ≤ w.length + 1)
    (hL : L ≤ M) (ht : t0 + t ≤ M)
    (hones : ∀ j < t, (w.map proj)[posI - 2 - j]? = some .one) :
    P.ReachesNH w ⟨embed .scanT_step, posI, mkRegs L t0 0 0⟩
      ⟨embed .scanT_step, posI - t, mkRegs L (t0 + t) 0 0⟩ (3 * t) M.size := by
  induction t generalizing posI t0 with
  | zero =>
    have ht0 : t0 ≤ M := by omega
    simpa using CounterProg.ReachesNH.refl (P := P) (w := w)
      (maxRegSize_mkRegs hL ht0 (Nat.zero_le _) (Nat.zero_le _))
  | succ t ih =>
    have h1 : (w.map proj)[posI - 2]? = some .one := by simpa using hones 0 (Nat.succ_pos t)
    apply CounterProg.ReachesNH.step_moveI (hnhE .scanT_step) (hcodeE .scanT_step)
      (by omega) ⟨by omega, fun _ h => by simp at h⟩
      (maxRegSize_mkRegs hL (by omega) (Nat.zero_le _) (Nat.zero_le _))
    apply CounterProg.ReachesNH.step_branchI (hnhE .scanT_chk) (hcodeE .scanT_chk)
      (by simp [Move.apply_eq]; omega)
      (maxRegSize_mkRegs hL (by omega) (Nat.zero_le _) (Nat.zero_le _))
    have hread : mapTapeSym proj (readInput w (posI - 1)) = .sym .one :=
      read_sym_eq proj w (by omega) (by rwa [show posI - 1 - 1 = posI - 2 by omega])
    simp only [Move.apply_eq, hread]
    apply CounterProg.ReachesNH.step_inc (hnhE .scanT_inc) (hcodeE .scanT_inc)
      (by omega) (maxRegSize_mkRegs hL (by omega) (Nat.zero_le _) (Nat.zero_le _))
    simp only [mkRegs, update_mkRegs_1]
    have hrec := ih (t0 + 1) (posI - 1) (by omega) (by omega) (by omega) fun j hj => by
      have := hones (j + 1) (by omega)
      rwa [show posI - 2 - (j + 1) = posI - 1 - 2 - j by omega] at this
    simpa [show posI - 1 - t = posI - (t + 1) by omega,
      show t0 + 1 + t = t0 + (t + 1) by omega] using hrec

-- Walk right over `d` consecutive `.one`s to `.sep` (`roll_findSep`).
theorem roll_findSep_reaches (L r1 d posI M : ℕ)
    (hpos : posI + d + 1 ≤ w.length + 1) (hL : L ≤ M) (hr1 : r1 ≤ M)
    (hones : ∀ j < d, (w.map proj)[posI + j]? = some .one)
    (hsep : (w.map proj)[posI + d]? = some .sep) :
    P.ReachesNH w ⟨embed .roll_findSep, posI, mkRegs L r1 0 0⟩
      ⟨embed .roll_clear1, posI + d + 1, mkRegs L r1 0 0⟩ (2 * d + 2) M.size := by
  induction d generalizing posI with
  | zero =>
    apply CounterProg.ReachesNH.step_moveI (hnhE .roll_findSep) (hcodeE .roll_findSep)
      (by omega) ⟨fun _ h => by simp at h, by omega⟩
      (maxRegSize_mkRegs hL hr1 (Nat.zero_le _) (Nat.zero_le _))
    apply CounterProg.ReachesNH.step_branchI (hnhE .roll_findSepChk) (hcodeE .roll_findSepChk)
      (by simp [Move.apply_eq]; omega) (maxRegSize_mkRegs hL hr1 (Nat.zero_le _) (Nat.zero_le _))
    have hread : mapTapeSym proj (readInput w (posI + 1)) = .sym .sep :=
      read_sym_eq proj w (by omega) (by simpa using hsep)
    simp only [Move.apply_eq, hread, Nat.add_zero]
    exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hL hr1 (Nat.zero_le _) (Nat.zero_le _))
  | succ d ih =>
    have h0 : (w.map proj)[posI]? = some .one := by simpa using hones 0 (Nat.succ_pos d)
    apply CounterProg.ReachesNH.step_moveI (hnhE .roll_findSep) (hcodeE .roll_findSep)
      (by omega) ⟨fun _ h => by simp at h, by omega⟩
      (maxRegSize_mkRegs hL hr1 (Nat.zero_le _) (Nat.zero_le _))
    apply CounterProg.ReachesNH.step_branchI (hnhE .roll_findSepChk) (hcodeE .roll_findSepChk)
      (by simp [Move.apply_eq]; omega) (maxRegSize_mkRegs hL hr1 (Nat.zero_le _) (Nat.zero_le _))
    have hread : mapTapeSym proj (readInput w (posI + 1)) = .sym .one :=
      read_sym_eq proj w (by omega) (by simpa using h0)
    simp only [Move.apply_eq, hread]
    have hrec := ih (posI + 1) (by omega)
      (fun j hj => by
        have := hones (j + 1) (by omega); rwa [show posI + (j + 1) = posI + 1 + j by omega] at this)
      (by rwa [show posI + (d + 1) = posI + 1 + d by omega] at hsep)
    simpa [show posI + 1 + d + 1 = posI + (d + 1) + 1 by omega,
      show 2 * d + 2 = 2 * (d + 1) by omega] using hrec

-- Bounds-checked rightward walk `nr_goR1_loop`.
theorem nr_goR1_reaches (L t d posI M : ℕ)
    (hpos : posI + d ≤ w.length) (hL : L ≤ M) (ht : t ≤ M) (hd : d ≤ M) :
    P.ReachesNH w ⟨embed .nr_goR1_loop, posI, mkRegs L t d 0⟩
      ⟨embed .nr_chkOne, posI + d, mkRegs L t 0 0⟩ (3 * d + 2) M.size := by
  induction d generalizing posI with
  | zero =>
    have hne := read_ne_rightEnd proj w (pos := posI) (by omega)
    apply CounterProg.ReachesNH.step_branchI (hnhE .nr_goR1_loop) (hcodeE .nr_goR1_loop)
      (by omega) (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
    cases hm : mapTapeSym proj (readInput w posI) with
    | rightEnd => exact absurd hm hne
    | leftEnd | sym _ =>
      apply CounterProg.ReachesNH.step_decZero (hnhE .nr_goR1_dec) (hcodeE .nr_goR1_dec)
        (by omega) rfl (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      simpa using CounterProg.ReachesNH.refl (P := P) (w := w)
        (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
  | succ d ih =>
    have hne := read_ne_rightEnd proj w (pos := posI) (by omega)
    apply CounterProg.ReachesNH.step_branchI (hnhE .nr_goR1_loop) (hcodeE .nr_goR1_loop)
      (by omega) (maxRegSize_mkRegs hL ht hd (Nat.zero_le _))
    cases hm : mapTapeSym proj (readInput w posI) with
    | rightEnd => exact absurd hm hne
    | leftEnd | sym _ =>
      apply CounterProg.ReachesNH.step_decPos (hnhE .nr_goR1_dec) (hcodeE .nr_goR1_dec)
        (by omega) (by simp [mkRegs]) (maxRegSize_mkRegs hL ht hd (Nat.zero_le _))
      simp only [mkRegs, Nat.add_sub_cancel, update_mkRegs_2]
      apply CounterProg.ReachesNH.step_moveI (hnhE .nr_goR1_step) (hcodeE .nr_goR1_step)
        (by omega) ⟨fun _ h => by simp at h, by omega⟩
        (maxRegSize_mkRegs hL ht (by omega) (Nat.zero_le _))
      have hrec := ih (posI + 1) (by omega) (by omega)
      simpa [Move.apply_eq, show posI + 1 + d = posI + (d + 1) by omega] using hrec

theorem nr_goR1_reject (L t d posI M : ℕ)
    (hpos : posI ≤ w.length + 1) (hover : w.length < posI + d)
    (hL : L ≤ M) (ht : t ≤ M) (hd : d ≤ M) :
    ∃ T ≤ 3 * d + 1, ∃ posI' regs',
      P.ReachesNH w ⟨embed .nr_goR1_loop, posI, mkRegs L t d 0⟩ ⟨rej, posI', regs'⟩ T M.size := by
  induction d generalizing posI with
  | zero =>
    obtain rfl : posI = w.length + 1 := by omega
    refine ⟨1, by omega, w.length + 1, mkRegs L t 0 0, ?_⟩
    apply CounterProg.ReachesNH.step_branchI (hnhE .nr_goR1_loop) (hcodeE .nr_goR1_loop)
      (le_refl _) (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
    simp only [read_rightEnd_eq proj w]
    exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
  | succ d ih =>
    by_cases hend : posI = w.length + 1
    · subst hend
      refine ⟨1, by omega, w.length + 1, mkRegs L t (d + 1) 0, ?_⟩
      apply CounterProg.ReachesNH.step_branchI (hnhE .nr_goR1_loop) (hcodeE .nr_goR1_loop)
        (le_refl _) (maxRegSize_mkRegs hL ht hd (Nat.zero_le _))
      simp only [read_rightEnd_eq proj w]
      exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hL ht hd (Nat.zero_le _))
    · have hne := read_ne_rightEnd proj w (pos := posI) (by omega)
      obtain ⟨T', hT', posI', regs', hrec⟩ := ih (posI + 1) (by omega) (by omega) (by omega)
      refine ⟨T' + 3, by omega, posI', regs', ?_⟩
      apply CounterProg.ReachesNH.step_branchI (hnhE .nr_goR1_loop) (hcodeE .nr_goR1_loop)
        (by omega) (maxRegSize_mkRegs hL ht hd (Nat.zero_le _))
      cases hm : mapTapeSym proj (readInput w posI) with
      | rightEnd => exact absurd hm hne
      | leftEnd | sym _ =>
        apply CounterProg.ReachesNH.step_decPos (hnhE .nr_goR1_dec) (hcodeE .nr_goR1_dec)
          (by omega) (by simp [mkRegs]) (maxRegSize_mkRegs hL ht hd (Nat.zero_le _))
        simp only [mkRegs, Nat.add_sub_cancel, update_mkRegs_2]
        apply CounterProg.ReachesNH.step_moveI (hnhE .nr_goR1_step) (hcodeE .nr_goR1_step)
          (by omega) ⟨fun _ h => by simp at h, by omega⟩
          (maxRegSize_mkRegs hL ht (by omega) (Nat.zero_le _))
        simpa [Move.apply_eq] using hrec

-- Helper: walk from `nr_prefStep` to `nr_cmp0_chk` or `nr_cmp1_chk` (5 + 2*L steps).
private theorem nr_pref_to_chk (B L t p M : ℕ) (s : UpperSym)
    (hbound : B + L + 2 + p ≤ w.length + 1) (hL : L ≤ M) (ht : t ≤ M)
    (hs : s = .zero ∨ s = .one) (hget : (w.map proj)[B + p]? = some s) :
    P.ReachesNH w ⟨embed .nr_prefStep, B + 1 + (p + 1), mkRegs L t 0 0⟩
      ⟨embed (match s with | .zero => .nr_cmp0_chk | _ => .nr_cmp1_chk),
        B + L + 2 + p, mkRegs L t 0 0⟩ (2 * L + 5) M.size := by
  have hread : mapTapeSym proj (readInput w (B + 1 + p)) = .sym s :=
    read_sym_eq proj w (by omega) (by rwa [show B + 1 + p - 1 = B + p by omega])
  rcases hs with rfl | rfl
  · have hpre : P.ReachesNH w ⟨embed .nr_prefStep, B + 1 + (p + 1), mkRegs L t 0 0⟩
        ⟨embed .nr_cmp0_loop, B + 2 + p, mkRegs L t L 0⟩ 4 M.size := by
      apply CounterProg.ReachesNH.step_moveI (hnhE .nr_prefStep) (hcodeE .nr_prefStep)
        (by omega) ⟨by omega, fun _ h => by simp at h⟩
        (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      simp only [Move.apply_eq, show B + 1 + (p + 1) - 1 = B + 1 + p by omega]
      apply CounterProg.ReachesNH.step_branchI (hnhE .nr_prefBr) (hcodeE .nr_prefBr)
        (by omega) (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      simp only [hread]
      apply CounterProg.ReachesNH.step_copy (hnhE .nr_cmp0_copy) (hcodeE .nr_cmp0_copy)
        (by omega) (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      simp only [mkRegs, update_mkRegs_2]
      apply CounterProg.ReachesNH.step_moveI (hnhE .nr_cmp0_init) (hcodeE .nr_cmp0_init)
        (by omega) ⟨fun _ h => by simp at h, by omega⟩
        (maxRegSize_mkRegs hL ht hL (Nat.zero_le _))
      simpa [Move.apply_eq, show B + 1 + p + 1 = B + 2 + p by omega] using
        CounterProg.ReachesNH.refl (P := P) (w := w) (maxRegSize_mkRegs hL ht hL (Nat.zero_le _))
    have hwalk := walkR_loop_reaches P proj embed onDone rej hnhE hcodeE w
      .nr_cmp0_loop .nr_cmp0_step (embed .nr_cmp0_chk) rfl rfl L t L (B + 2 + p) M
      (by omega) hL ht hL
    rw [show B + 2 + p + L = B + L + 2 + p by omega] at hwalk
    simpa [max_self, show 4 + (2 * L + 1) = 2 * L + 5 by omega] using hpre.trans hwalk
  · have hpre : P.ReachesNH w ⟨embed .nr_prefStep, B + 1 + (p + 1), mkRegs L t 0 0⟩
        ⟨embed .nr_cmp1_loop, B + 2 + p, mkRegs L t L 0⟩ 4 M.size := by
      apply CounterProg.ReachesNH.step_moveI (hnhE .nr_prefStep) (hcodeE .nr_prefStep)
        (by omega) ⟨by omega, fun _ h => by simp at h⟩
        (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      simp only [Move.apply_eq, show B + 1 + (p + 1) - 1 = B + 1 + p by omega]
      apply CounterProg.ReachesNH.step_branchI (hnhE .nr_prefBr) (hcodeE .nr_prefBr)
        (by omega) (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      simp only [hread]
      apply CounterProg.ReachesNH.step_copy (hnhE .nr_cmp1_copy) (hcodeE .nr_cmp1_copy)
        (by omega) (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      simp only [mkRegs, update_mkRegs_2]
      apply CounterProg.ReachesNH.step_moveI (hnhE .nr_cmp1_init) (hcodeE .nr_cmp1_init)
        (by omega) ⟨fun _ h => by simp at h, by omega⟩
        (maxRegSize_mkRegs hL ht hL (Nat.zero_le _))
      simpa [Move.apply_eq, show B + 1 + p + 1 = B + 2 + p by omega] using
        CounterProg.ReachesNH.refl (P := P) (w := w) (maxRegSize_mkRegs hL ht hL (Nat.zero_le _))
    have hwalk := walkR_loop_reaches P proj embed onDone rej hnhE hcodeE w
      .nr_cmp1_loop .nr_cmp1_step (embed .nr_cmp1_chk) rfl rfl L t L (B + 2 + p) M
      (by omega) hL ht hL
    rw [show B + 2 + p + L = B + L + 2 + p by omega] at hwalk
    simpa [max_self, show 4 + (2 * L + 1) = 2 * L + 5 by omega] using hpre.trans hwalk

private theorem nr_pref_step_ok (B L t p M : ℕ)
    (hbound : B + L + 2 + p ≤ w.length + 1) (hL : L ≤ M) (ht : t ≤ M)
    (hbit : (w.map proj)[B + p]? = some .zero ∨ (w.map proj)[B + p]? = some .one)
    (hmp : (w.map proj)[B + L + 1 + p]? = (w.map proj)[B + p]?) :
    P.ReachesNH w ⟨embed .nr_prefStep, B + 1 + (p + 1), mkRegs L t 0 0⟩
      ⟨embed .nr_prefStep, B + 1 + p, mkRegs L t 0 0⟩ (4 * L + 9) M.size := by
  have hret : P.ReachesNH w ⟨embed .nr_ret_copy, B + L + 2 + p, mkRegs L t 0 0⟩
      ⟨embed .nr_prefStep, B + 1 + p, mkRegs L t 0 0⟩ (2 * L + 3) M.size := by
    have hpre : P.ReachesNH w ⟨embed .nr_ret_copy, B + L + 2 + p, mkRegs L t 0 0⟩
        ⟨embed .nr_ret_loop, B + L + 1 + p, mkRegs L t L 0⟩ 2 M.size := by
      apply CounterProg.ReachesNH.step_copy (hnhE .nr_ret_copy) (hcodeE .nr_ret_copy)
        (by omega) (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      simp only [mkRegs, update_mkRegs_2]
      apply CounterProg.ReachesNH.step_moveI (hnhE .nr_ret_init) (hcodeE .nr_ret_init)
        (by omega) ⟨by omega, fun _ h => by simp at h⟩
        (maxRegSize_mkRegs hL ht hL (Nat.zero_le _))
      simpa [Move.apply_eq, show B + L + 2 + p - 1 = B + L + 1 + p by omega] using
        CounterProg.ReachesNH.refl (P := P) (w := w) (maxRegSize_mkRegs hL ht hL (Nat.zero_le _))
    have hwalk := walkL_loop_reaches P proj embed onDone rej hnhE hcodeE w
      .nr_ret_loop .nr_ret_step (embed .nr_prefStep) rfl rfl L t L (B + L + 1 + p) M
      (by omega) (by omega) hL ht hL
    rw [show B + L + 1 + p - L = B + 1 + p by omega] at hwalk
    simpa [max_self, show 2 + (2 * L + 1) = 2 * L + 3 by omega] using hpre.trans hwalk
  rcases hbit with h0 | h1
  · have hto := nr_pref_to_chk P proj embed onDone rej hnhE hcodeE w B L t p M .zero
      hbound hL ht (Or.inl rfl) h0
    have hchk : P.ReachesNH w ⟨embed .nr_cmp0_chk, B + L + 2 + p, mkRegs L t 0 0⟩
        ⟨embed .nr_ret_copy, B + L + 2 + p, mkRegs L t 0 0⟩ 1 M.size := by
      apply CounterProg.ReachesNH.step_branchI (hnhE .nr_cmp0_chk) (hcodeE .nr_cmp0_chk)
        (by omega) (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      have hread : mapTapeSym proj (readInput w (B + L + 2 + p)) = .sym .zero :=
        read_sym_eq proj w (by omega)
          (by rw [show B + L + 2 + p - 1 = B + L + 1 + p by omega]; exact hmp.trans h0)
      simp only [hread]
      exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
    simpa [max_self, show 2 * L + 5 + 1 + (2 * L + 3) = 4 * L + 9 by omega] using
      (hto.trans hchk).trans hret
  · have hto := nr_pref_to_chk P proj embed onDone rej hnhE hcodeE w B L t p M .one
      hbound hL ht (Or.inr rfl) h1
    have hchk : P.ReachesNH w ⟨embed .nr_cmp1_chk, B + L + 2 + p, mkRegs L t 0 0⟩
        ⟨embed .nr_ret_copy, B + L + 2 + p, mkRegs L t 0 0⟩ 1 M.size := by
      apply CounterProg.ReachesNH.step_branchI (hnhE .nr_cmp1_chk) (hcodeE .nr_cmp1_chk)
        (by omega) (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      have hread : mapTapeSym proj (readInput w (B + L + 2 + p)) = .sym .one :=
        read_sym_eq proj w (by omega)
          (by rw [show B + L + 2 + p - 1 = B + L + 1 + p by omega]; exact hmp.trans h1)
      simp only [hread]
      exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
    simpa [max_self, show 2 * L + 5 + 1 + (2 * L + 3) = 4 * L + 9 by omega] using
      (hto.trans hchk).trans hret

private theorem nr_pref_step_rej (B L t p M : ℕ)
    (hbound : B + L + 2 + p ≤ w.length + 1) (hL : L ≤ M) (ht : t ≤ M)
    (hbit : (w.map proj)[B + p]? = some .zero ∨ (w.map proj)[B + p]? = some .one)
    (hmp : (w.map proj)[B + L + 1 + p]? ≠ (w.map proj)[B + p]?) :
    P.ReachesNH w ⟨embed .nr_prefStep, B + 1 + (p + 1), mkRegs L t 0 0⟩
      ⟨rej, B + L + 2 + p, mkRegs L t 0 0⟩ (2 * L + 6) M.size := by
  rcases hbit with h0 | h1
  · have hto := nr_pref_to_chk P proj embed onDone rej hnhE hcodeE w B L t p M .zero
      hbound hL ht (Or.inl rfl) h0
    have hne := read_sym_ne proj w (pos := B + L + 2 + p) (s := .zero) (by omega)
      (by rw [show B + L + 2 + p - 1 = B + L + 1 + p by omega, ← h0]; exact hmp)
    have hchk : P.ReachesNH w ⟨embed .nr_cmp0_chk, B + L + 2 + p, mkRegs L t 0 0⟩
        ⟨rej, B + L + 2 + p, mkRegs L t 0 0⟩ 1 M.size := by
      apply CounterProg.ReachesNH.step_branchI (hnhE .nr_cmp0_chk) (hcodeE .nr_cmp0_chk)
        (by omega) (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      cases hm : mapTapeSym proj (readInput w (B + L + 2 + p)) with
      | leftEnd | rightEnd =>
        exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      | sym s =>
        cases s with
        | zero => exact absurd hm hne
        | one | sep =>
          exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
    simpa [max_self, show 2 * L + 5 + 1 = 2 * L + 6 by omega] using hto.trans hchk
  · have hto := nr_pref_to_chk P proj embed onDone rej hnhE hcodeE w B L t p M .one
      hbound hL ht (Or.inr rfl) h1
    have hne := read_sym_ne proj w (pos := B + L + 2 + p) (s := .one) (by omega)
      (by rw [show B + L + 2 + p - 1 = B + L + 1 + p by omega, ← h1]; exact hmp)
    have hchk : P.ReachesNH w ⟨embed .nr_cmp1_chk, B + L + 2 + p, mkRegs L t 0 0⟩
        ⟨rej, B + L + 2 + p, mkRegs L t 0 0⟩ 1 M.size := by
      apply CounterProg.ReachesNH.step_branchI (hnhE .nr_cmp1_chk) (hcodeE .nr_cmp1_chk)
        (by omega) (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      cases hm : mapTapeSym proj (readInput w (B + L + 2 + p)) with
      | leftEnd | rightEnd =>
        exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
      | sym s =>
        cases s with
        | one => exact absurd hm hne
        | zero | sep =>
          exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
    simpa [max_self, show 2 * L + 5 + 1 = 2 * L + 6 by omega] using hto.trans hchk

theorem nr_pref_reaches (B L t p M : ℕ)
    (hB : 1 ≤ B) (hbound : B + L + 1 + p ≤ w.length)
    (hL : L ≤ M) (ht : t ≤ M)
    (hsep : (w.map proj)[B - 1]? = some .sep)
    (hbits : ∀ j < p, (w.map proj)[B + j]? = some .zero ∨ (w.map proj)[B + j]? = some .one)
    (hmatch : ∀ j < p, (w.map proj)[B + L + 1 + j]? = (w.map proj)[B + j]?) :
    P.ReachesNH w ⟨embed .nr_prefStep, B + 1 + p, mkRegs L t 0 0⟩
      ⟨embed .nr_done_clear1, B, mkRegs L t 0 0⟩ (p * (4 * L + 9) + 2) M.size := by
  induction p with
  | zero =>
    simp only [Nat.add_zero, zero_mul, zero_add]
    apply CounterProg.ReachesNH.step_moveI (hnhE .nr_prefStep) (hcodeE .nr_prefStep)
      (by omega) ⟨by omega, fun _ h => by simp at h⟩
      (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
    simp only [Move.apply_eq, Nat.add_sub_cancel]
    apply CounterProg.ReachesNH.step_branchI (hnhE .nr_prefBr) (hcodeE .nr_prefBr)
      (by omega) (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
    simp only [read_sym_eq proj w hB hsep]
    exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hL ht (Nat.zero_le _) (Nat.zero_le _))
  | succ p ih =>
    have hstep1 := nr_pref_step_ok P proj embed onDone rej hnhE hcodeE w B L t p M
      (by omega) hL ht (hbits p (Nat.lt_succ_self p)) (hmatch p (Nat.lt_succ_self p))
    have hrec := ih (by omega) (fun j hj => hbits j (by omega)) (fun j hj => hmatch j (by omega))
    simpa [max_self, show 4 * L + 9 + (p * (4 * L + 9) + 2) = (p + 1) * (4 * L + 9) + 2 by ring]
      using hstep1.trans hrec

theorem nr_pref_reject (B L t p M : ℕ)
    (hbound : B + L + 1 + p ≤ w.length) (hL : L ≤ M) (ht : t ≤ M)
    (hbits : ∀ j < p, (w.map proj)[B + j]? = some .zero ∨ (w.map proj)[B + j]? = some .one)
    (hfail : ¬ ∀ j < p, (w.map proj)[B + L + 1 + j]? = (w.map proj)[B + j]?) :
    ∃ T ≤ p * (4 * L + 9), ∃ posI' regs',
      P.ReachesNH w ⟨embed .nr_prefStep, B + 1 + p, mkRegs L t 0 0⟩
        ⟨rej, posI', regs'⟩ T M.size := by
  induction p with
  | zero => exact absurd (fun _ h => by omega) hfail
  | succ p ih =>
    by_cases hmp : (w.map proj)[B + L + 1 + p]? = (w.map proj)[B + p]?
    · have hfail' : ¬ ∀ j < p, (w.map proj)[B + L + 1 + j]? = (w.map proj)[B + j]? := by
        intro hall; apply hfail; intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hall j hlt
        · exact hmp
      obtain ⟨T', hT', posI', regs', hrec⟩ :=
        ih (by omega) (fun j hj => hbits j (by omega)) hfail'
      have hstep1 := nr_pref_step_ok P proj embed onDone rej hnhE hcodeE w B L t p M
        (by omega) hL ht (hbits p (Nat.lt_succ_self p)) hmp
      refine ⟨4 * L + 9 + T', by nlinarith, posI', regs', ?_⟩
      simpa [max_self] using hstep1.trans hrec
    · refine ⟨2 * L + 6, by nlinarith, B + L + 2 + p, mkRegs L t 0 0, ?_⟩
      exact nr_pref_step_rej P proj embed onDone rej hnhE hcodeE w B L t p M
        (by omega) hL ht (hbits p (Nat.lt_succ_self p)) hmp

end ShlSubroutines

-- Helper: characterizing `u.take (shlWord (k+1)).length = shlWord (k+1)` from prefix `shlWord k`.
theorem take_shlWord_succ_of_elems {u : List UpperSym} {k : ℕ}
    (hpre : u.take (shlWord k).length = shlWord k)
    (hlen : (shlWord (k + 1)).length ≤ u.length)
    (hsep : u[(shlWord k).length]? = some .sep)
    (hblk : ∀ j (hj : j < (binUpper (k + 1)).length),
      u[(shlWord k).length + 1 + j]? = some ((binUpper (k + 1))[j]'hj)) :
    u.take (shlWord (k + 1)).length = shlWord (k + 1) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    rw [List.getElem_take]
    have hlt_u : i < u.length := lt_of_lt_of_le hi2 hlen
    by_cases h1 : i < (shlWord k).length
    · have hget := congrArg (fun l => l[i]?) hpre
      rw [List.getElem?_take_of_lt h1, List.getElem?_eq_getElem hlt_u,
        List.getElem?_eq_getElem h1] at hget
      rw [Option.some.inj hget]
      simp [shlWord_succ, List.append_assoc, List.getElem_append_left h1]
    · by_cases h2 : i = (shlWord k).length
      · subst h2
        rw [List.getElem?_eq_getElem hlt_u] at hsep
        rw [Option.some.inj hsep]
        simp [shlWord_succ, List.getElem_append_right]
      · set j := i - ((shlWord k).length + 1)
        have hj : j < (binUpper (k + 1)).length := by
          simp only [shlWord_succ, List.length_append, List.length_singleton] at hi2; omega
        have hb := hblk j hj
        rw [show (shlWord k).length + 1 + j = i by omega, List.getElem?_eq_getElem hlt_u] at hb
        rw [Option.some.inj hb]
        have hget2 : (shlWord (k + 1))[i]? = some (binUpper (k + 1))[j] := by
          simp only [shlWord_succ]
          rw [List.getElem?_append_right (by simp; omega)]
          have hsub : i - (shlWord k ++ [UpperSym.sep]).length = j := by simp [j]
          rw [hsub, List.getElem?_eq_getElem hj]
        rw [List.getElem?_eq_getElem hi2] at hget2
        exact (Option.some.inj hget2).symm

-- Helper: reading elements from `shlWord k` given prefix match.
theorem getElem?_of_take_shlWord {u : List UpperSym} {k : ℕ} (hk : 0 < k)
    (hpre : u.take (shlWord k).length = shlWord k) :
    let L := Nat.log 2 k + 1
    let B := (shlWord k).length - L
    1 ≤ B ∧ B + L = (shlWord k).length ∧ u[B - 1]? = some .sep ∧
      ∀ j (hj : j < L), u[B + j]? = some ((binUpper k)[j]'(by rw [binUpper_length]; exact hj)) := by
  intro L B
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hshl : shlWord (k' + 1) = shlWord k' ++ [.sep] ++ binUpper (k' + 1) := rfl
  have hlen : (shlWord (k' + 1)).length = (shlWord k').length + 1 + L := by
    simp [hshl, L, binUpper_length]; omega
  have hB : B = (shlWord k').length + 1 := by omega
  have hlen_k' : 1 ≤ (shlWord k').length := by
    cases k' with | zero => simp [shlWord_zero] | succ m => have := shlWord_length_gt (m + 1); omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have hget := congrArg (fun l => l[B - 1]?) hpre
    rw [List.getElem?_take_of_lt (by omega)] at hget
    rw [hget, show B - 1 = (shlWord k').length by omega, hshl, List.append_assoc,
      List.getElem?_append_right (le_refl _)]
    simp
  · intro j hj
    have hget := congrArg (fun l => l[B + j]?) hpre
    rw [List.getElem?_take_of_lt (by omega)] at hget
    rw [hget, hshl, List.getElem?_append_right (by simp; omega)]
    have hsub : B + j - (shlWord k' ++ [UpperSym.sep]).length = j := by simp [hB]
    rw [hsub, List.getElem?_eq_getElem (by rw [binUpper_length]; exact hj)]



end Papers.arxiv_2505_08462
