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

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Bits

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Counter Strings, Padded Problems, and Subexponential Asymptotics

This module formalizes the binary counter languages `L_S` (Stearns–Hartmanis–Lewis 1965) and
`L_u`, the two-track padding alphabet `Σ = {0, 1, $} × {0, 1, #}`, the padding construction of
Section 3.1 (`eq:lowtrack`, `def:F`), the deterministic reduction of Figure 1 (`fig:reduction`),
and the asymptotic estimates of Sections 3.2 and 3.3 (`eq:obs`, `eq:ll`–`eq:son`).
-/

public section

namespace Papers.arxiv_2505_08462

open Filter Asymptotics

/-! ### Shortest Binary Representation -/

/-- Shortest MSB-first binary string of a natural number (`bin(0) = "0"`). -/
@[expose] def binStr (n : ℕ) : List Bool :=
  if n = 0 then [false] else n.bits.reverse

@[simp] theorem binStr_zero : binStr 0 = [false] := rfl

theorem binStr_of_pos {n : ℕ} (hn : 0 < n) : binStr n = n.bits.reverse := by
  simp [binStr, hn.ne']

@[simp] theorem binStr_one : binStr 1 = [true] := by
  simp [binStr]

private theorem size_eq_log_add_one {n : ℕ} (hn : 0 < n) :
    n.size = Nat.log 2 n + 1 := by
  apply le_antisymm
  · rw [Nat.size_le]
    exact Nat.lt_pow_succ_log_self (by norm_num) n
  · rw [Nat.succ_le_iff, Nat.lt_size]
    exact Nat.pow_log_le_self 2 hn.ne'

theorem binStr_length_of_pos {n : ℕ} (hn : 0 < n) :
    (binStr n).length = Nat.log 2 n + 1 := by
  rw [binStr_of_pos hn, List.length_reverse, Nat.size_eq_bits_len,
    size_eq_log_add_one hn]

theorem binStr_length_pos (n : ℕ) : 0 < (binStr n).length := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [binStr_length_of_pos hn]; omega

theorem binStr_length_eq (n : ℕ) : (binStr n).length = Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact binStr_length_of_pos hn

theorem binStr_head_of_pos {n : ℕ} (hn : 0 < n) :
    (binStr n).head? = some true := by
  rw [binStr_of_pos hn]
  have hne : n.bits ≠ [] := by
    intro h
    have hsz : n.size = 0 := by rw [← Nat.size_eq_bits_len, h]; rfl
    exact hn.ne' (Nat.size_eq_zero.mp hsz)
  have hlast : n.bits.getLast hne = true := by
    induction n using Nat.binaryRec with
    | zero => exact absurd rfl hn.ne'
    | bit b m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · cases b
        · simp at hn
        · simp
      · have hm_ne : m.bits ≠ [] := by
          intro h
          have hsz : m.size = 0 := by rw [← Nat.size_eq_bits_len, h]; rfl
          exact hm.ne' (Nat.size_eq_zero.mp hsz)
        have hbit : (Nat.bit b m).bits = b :: m.bits :=
          Nat.bits_append_bit m b (fun h => absurd h hm.ne')
        simpa [hbit, List.getLast_cons hm_ne] using ih hm hm_ne
  rw [List.head?_reverse, List.getLast?_eq_some_getLast hne, hlast]

private theorem bits_injective : Function.Injective Nat.bits := by
  intro a
  induction a using Nat.binaryRec with
  | zero =>
    intro b hb
    rcases Nat.eq_zero_or_pos b with rfl | hbp
    · rfl
    · have hsz : b.size = 0 := by rw [← Nat.size_eq_bits_len, ← hb]; rfl
      exact absurd (Nat.size_eq_zero.mp hsz) hbp.ne'
  | bit ba a' ih =>
    intro b hb
    induction b using Nat.binaryRec with
    | zero =>
      by_cases h0 : Nat.bit ba a' = 0
      · exact h0
      · have hsz : (Nat.bit ba a').size = 0 := by rw [← Nat.size_eq_bits_len, hb]; rfl
        exact absurd (Nat.size_eq_zero.mp hsz) h0
    | bit bb b' _ =>
      by_cases ha0 : a' = 0 ∧ ba = false
      · rcases ha0 with ⟨rfl, rfl⟩
        simp only [Nat.bit_false, mul_zero] at hb ⊢
        rcases Nat.eq_zero_or_pos (Nat.bit bb b') with h | h
        · exact h.symm
        · have hsz : (Nat.bit bb b').size = 0 := by rw [← Nat.size_eq_bits_len, ← hb]; rfl
          exact absurd (Nat.size_eq_zero.mp hsz) h.ne'
      · by_cases hb0 : b' = 0 ∧ bb = false
        · rcases hb0 with ⟨rfl, rfl⟩
          simp only [Nat.bit_false, mul_zero] at hb ⊢
          rcases Nat.eq_zero_or_pos (Nat.bit ba a') with h | h
          · exact h
          · have hsz : (Nat.bit ba a').size = 0 := by rw [← Nat.size_eq_bits_len, hb]; rfl
            exact absurd (Nat.size_eq_zero.mp hsz) h.ne'
        · have hba : (Nat.bit ba a').bits = ba :: a'.bits :=
            Nat.bits_append_bit a' ba (fun h => by cases ba <;> simp_all)
          have hbb : (Nat.bit bb b').bits = bb :: b'.bits :=
            Nat.bits_append_bit b' bb (fun h => by cases bb <;> simp_all)
          rw [hba, hbb] at hb
          obtain ⟨rfl, htail⟩ := List.cons.inj hb
          rw [ih htail]

theorem binStr_injective : Function.Injective binStr := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rfl
    · have h1 := binStr_head_of_pos hb
      rw [← hab, binStr_zero] at h1
      simp at h1
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · have h1 := binStr_head_of_pos ha
      rw [hab, binStr_zero] at h1
      simp at h1
    · rw [binStr_of_pos ha, binStr_of_pos hb] at hab
      exact bits_injective (List.reverse_injective hab)

theorem binStr_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    binStr (2 ^ m - 1) = List.replicate m true := by
  have hpos : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  rw [binStr_of_pos hpos]
  suffices h : (2 ^ m - 1).bits = List.replicate m true by
    rw [h, List.reverse_replicate]
  clear hpos
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h1 : 2 ^ (k + 1) - 1 = Nat.bit true (2 ^ k - 1) := by
        have hle : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hbit : Nat.bit true (2 ^ k - 1) = 2 * (2 ^ k - 1) + 1 := rfl
        rw [hbit, pow_succ]
        omega
      have hkpos : 2 ^ k - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
        omega
      rw [h1, Nat.bits_append_bit _ _ (fun h => absurd h hkpos), ih (by omega), List.replicate_succ]

/-! ### Two-Track Alphabet and Encoding -/

/-- Upper track alphabet `{0, 1, $}` of the problem family `ℱ`. -/
inductive UpperSym : Type where
  | zero : UpperSym
  | one : UpperSym
  | sep : UpperSym
  deriving DecidableEq, Repr

instance : Fintype UpperSym where
  elems := {.zero, .one, .sep}
  complete x := by cases x <;> simp

/-- Lower track alphabet `{0, 1, #}` of the problem family `ℱ`. -/
inductive LowerSym : Type where
  | zero : LowerSym
  | one : LowerSym
  | pad : LowerSym
  deriving DecidableEq, Repr

instance : Fintype LowerSym where
  elems := {.zero, .one, .pad}
  complete x := by cases x <;> simp

/-- Two-track alphabet `Σ = {0, 1, $} × {0, 1, #}` of Definition 4 (`def:F`). -/
abbrev PadSym : Type := UpperSym × LowerSym

/-- Map a bit to the corresponding upper-track symbol. -/
@[expose] def boolToUpper : Bool → UpperSym
  | false => .zero
  | true => .one

/-- Map a bit to the corresponding lower-track symbol. -/
@[expose] def boolToLower : Bool → LowerSym
  | false => .zero
  | true => .one

theorem boolToUpper_injective : Function.Injective boolToUpper := by
  intro a b h; cases a <;> cases b <;> simp_all [boolToUpper]

theorem boolToLower_injective : Function.Injective boolToLower := by
  intro a b h; cases a <;> cases b <;> simp_all [boolToLower]

/-- Fixed 2-bit encoding of `UpperSym`. -/
@[expose] def encUpper : UpperSym → List Bool
  | .zero => [false, false]
  | .one => [false, true]
  | .sep => [true, false]

/-- Fixed 2-bit encoding of `LowerSym`. -/
@[expose] def encLower : LowerSym → List Bool
  | .zero => [false, false]
  | .one => [false, true]
  | .pad => [true, false]

/-- Fixed 4-bit encoding of `PadSym`. -/
@[expose] def encPadSym (σ : PadSym) : List Bool :=
  encUpper σ.1 ++ encLower σ.2

theorem encPadSym_length (σ : PadSym) : (encPadSym σ).length = 4 := by
  rcases σ with ⟨u, l⟩
  cases u <;> cases l <;> rfl

theorem encPadSym_injective : Function.Injective encPadSym := by
  rintro ⟨u₁, l₁⟩ ⟨u₂, l₂⟩ h
  cases u₁ <;> cases u₂ <;> cases l₁ <;> cases l₂ <;> simp_all [encPadSym, encUpper, encLower]

theorem flatMap_encPadSym_injective :
    Function.Injective (fun x : List PadSym => x.flatMap encPadSym) := by
  intro x y h
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b bs =>
      have hlen := congrArg List.length h
      simp [encPadSym_length] at hlen; omega
  | cons a as ih =>
    cases y with
    | nil =>
      have hlen := congrArg List.length h
      simp [encPadSym_length] at hlen
    | cons b bs =>
      simp only [List.flatMap_cons] at h
      have hlen : (encPadSym a).length = (encPadSym b).length := by
        rw [encPadSym_length, encPadSym_length]
      have h1 := List.append_inj h hlen
      rw [encPadSym_injective h1.1, ih h1.2]

/-- Canonical binary encoding of strings over `Σ = {0, 1, $} × {0, 1, #}`, using 4 bits/symbol. -/
@[expose] def encPadWord : List PadSym ↪ List Bool :=
  ⟨fun x => x.flatMap encPadSym, flatMap_encPadSym_injective⟩

@[simp] theorem encPadWord_apply (x : List PadSym) :
    encPadWord x = x.flatMap encPadSym := rfl

theorem encPadWord_length (x : List PadSym) : (encPadWord x).length = 4 * x.length := by
  induction x with
  | nil => simp
  | cons a as ih =>
    simp only [encPadWord_apply, List.flatMap_cons, List.length_append, encPadSym_length,
      List.length_cons]
    have : (as.flatMap encPadSym).length = 4 * as.length := ih
    omega

/-! ### The Stearns–Hartmanis–Lewis Language `L_S` and Prefix Language `L_u` -/

/-- Upper-track binary representation of `n`. -/
@[expose] def binUpper (n : ℕ) : List UpperSym :=
  (binStr n).map boolToUpper

theorem binUpper_length (n : ℕ) : (binUpper n).length = Nat.log 2 n + 1 := by
  simp [binUpper, binStr_length_eq]

theorem sep_not_mem_binUpper (n : ℕ) : UpperSym.sep ∉ binUpper n := by
  intro h
  simp only [binUpper, List.mem_map] at h
  obtain ⟨b, _, hb⟩ := h
  cases b <;> simp [boolToUpper] at hb

/-- The counter string `bin(0)$bin(1)$...$bin(k)`. -/
@[expose] def shlWord : ℕ → List UpperSym
  | 0 => [.zero]
  | k + 1 => shlWord k ++ [.sep] ++ binUpper (k + 1)

/-- The Stearns–Hartmanis–Lewis language `L_S = {bin(0)$...$bin(k) | k > 0}`. -/
@[expose] def shlLang : Set (List UpperSym) :=
  { u | ∃ k, 0 < k ∧ u = shlWord k }

/-- The string `u_m = bin(0)$bin(1)$...$bin(2^m - 1)` ending with `$1^m`. -/
@[expose] def uWord (m : ℕ) : List UpperSym :=
  shlWord (2 ^ m - 1)

/-- The language `L_u = {u_m | m ≥ 1}` of Section 3.1. -/
@[expose] def uLang : Set (List UpperSym) :=
  { u | ∃ m, 1 ≤ m ∧ u = uWord m }

theorem count_sep_shlWord (k : ℕ) : (shlWord k).count UpperSym.sep = k := by
  induction k with
  | zero => simp [shlWord]
  | succ k ih =>
    simp only [shlWord, List.count_append, ih, List.count_singleton]
    have h0 : (binUpper (k + 1)).count UpperSym.sep = 0 :=
      List.count_eq_zero.mpr (sep_not_mem_binUpper (k + 1))
    simp [h0]

theorem shlWord_injective : Function.Injective shlWord := by
  intro a b h
  have := congrArg (List.count UpperSym.sep) h
  simpa [count_sep_shlWord] using this

theorem uWord_injective {m₁ m₂ : ℕ} (h : uWord m₁ = uWord m₂) : m₁ = m₂ := by
  have h1 : 2 ^ m₁ - 1 = 2 ^ m₂ - 1 := shlWord_injective h
  have h2 : 2 ^ m₁ = 2 ^ m₂ := by
    have ha : 1 ≤ 2 ^ m₁ := Nat.one_le_two_pow
    have hb : 1 ≤ 2 ^ m₂ := Nat.one_le_two_pow
    omega
  exact Nat.pow_right_injective (by norm_num) h2

theorem uLang_ssubset_shlLang : uLang ⊂ shlLang := by
  refine ⟨?_, ?_⟩
  · rintro u ⟨m, hm, rfl⟩
    refine ⟨2 ^ m - 1, ?_, rfl⟩
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  · intro hsub
    have h2 : shlWord 2 ∈ shlLang := ⟨2, by omega, rfl⟩
    obtain ⟨m, hm, hm2⟩ := hsub h2
    have hpow : 2 ^ m - 1 = 2 := (shlWord_injective hm2).symm
    have : 2 ^ m = 3 := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    rcases lt_or_ge m 2 with hm' | hm'
    · interval_cases m; simp at this
    · have : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm'
      omega

/-- Exact length formula for `shlWord (2^m - 1)`: `|u_m| = m * 2^m + 1` for `m ≥ 1`. -/
theorem uWord_length {m : ℕ} (hm : 1 ≤ m) :
    (uWord m).length = m * 2 ^ m + 1 := by
  have hsum : ∀ n, (shlWord n).length = 1 + ∑ r ∈ Finset.Icc 1 n, (Nat.log 2 r + 2) := by
    intro n
    induction n with
    | zero => simp [shlWord]
    | succ k ih =>
      rw [shlWord, List.length_append, List.length_append, ih, List.length_singleton,
        binUpper_length]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      omega
  rw [uWord, hsum]
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · have hsplit : Finset.Icc 1 (2 ^ (k + 1) - 1) =
          Finset.Icc 1 (2 ^ k - 1) ∪ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
        omega
      have hdisj : Disjoint (Finset.Icc 1 (2 ^ k - 1)) (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hconst : ∀ r ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1), Nat.log 2 r + 2 = k + 2 := by
        intro r hr
        simp only [Finset.mem_Icc] at hr
        have hlt : r < 2 ^ (k + 1) := by
          have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
          omega
        have hlog : Nat.log 2 r = k :=
          (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨hr.1, hlt⟩
        omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc]
      have hcard : 2 ^ (k + 1) - 1 + 1 - 2 ^ k = 2 ^ k := by
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        rw [pow_succ]; omega
      rw [hcard, smul_eq_mul]
      have ih' := ih (by omega)
      rw [pow_succ]
      linarith

theorem uWord_length_ge_two_pow {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m < (uWord m).length := by
  rw [uWord_length hm]
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  nlinarith

theorem uWord_length_ge_two_pow_mul {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m ≤ (uWord m).length :=
  (uWord_length_ge_two_pow hm).le

/-! ### Padding Relations (Eq. `eq:lowtrack` and Section 3.2 Ceiling Bound) -/

/-- Ceiling quotient `⌈m / |bin(m)|⌉` computed by Section 3.2's verifier. -/
@[expose] def ceilDivBin (m : ℕ) : ℕ :=
  (m + (binStr m).length - 1) / (binStr m).length

theorem ceilDivBin_eq_natCeil (m : ℕ) :
    ceilDivBin m = ⌈(m : ℝ) / ((binStr m).length : ℝ)⌉₊ := by
  have hd : 0 < (binStr m).length := binStr_length_pos m
  have hdR : (0 : ℝ) < ((binStr m).length : ℝ) := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ceilDivBin, binStr_zero]
  · set d := (binStr m).length with hd_eq
    have hpos : 1 ≤ (m + d - 1) / d := by
      rw [Nat.le_div_iff_mul_le hd]; omega
    have hne : ceilDivBin m ≠ 0 := by
      simp only [ceilDivBin, ← hd_eq]; omega
    symm
    rw [Nat.ceil_eq_iff hne]
    simp only [ceilDivBin, ← hd_eq]
    have hdiv : m ≤ (m + d - 1) / d * d := by
      have hdm := Nat.div_add_mod (m + d - 1) d
      have hmod := Nat.mod_lt (m + d - 1) hd
      have hcomm : d * ((m + d - 1) / d) = (m + d - 1) / d * d := Nat.mul_comm _ _
      omega
    have hdiv_lt : ((m + d - 1) / d - 1) * d < m := by
      have hle := Nat.div_mul_le_self (m + d - 1) d
      rw [Nat.sub_mul, one_mul]
      omega
    constructor
    · rw [lt_div_iff₀ hdR]
      exact_mod_cast hdiv_lt
    · rw [div_le_iff₀ hdR]
      exact_mod_cast hdiv

theorem ceilDivBin_le_self (m : ℕ) : ceilDivBin m ≤ m := by
  have hd : 1 ≤ (binStr m).length := binStr_length_pos m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ceilDivBin, binStr_zero]
  · simp only [ceilDivBin]
    rw [Nat.div_le_iff_le_mul_add_pred hd]
    have : 1 * m ≤ (binStr m).length * m := Nat.mul_le_mul_right m hd
    omega

theorem ceilDivBin_of_mul {i m : ℕ} (hm : m = i * (binStr m).length) :
    ceilDivBin m = i := by
  have hd : 0 < (binStr m).length := binStr_length_pos m
  unfold ceilDivBin
  generalize (binStr m).length = d at hm hd ⊢
  rw [hm]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [zero_mul, zero_add]
    exact Nat.div_eq_of_lt (show d - 1 < d by omega)
  · have h : i * d + d - 1 = (d - 1) + d * i := by rw [Nat.mul_comm i d]; omega
    rw [h, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]

theorem two_pow_ceilDivBin_lt_uWord_length {m : ℕ} (hm : 1 ≤ m) :
    2 ^ ceilDivBin m < (uWord m).length := by
  calc 2 ^ ceilDivBin m ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (ceilDivBin_le_self m)
    _ < (uWord m).length := uWord_length_ge_two_pow hm

/-- Construct the two-track padding `(u_m, w #^{|u_m| - |w|})`. -/
@[expose] def makePadding (m : ℕ) (w : List Bool) : List PadSym :=
  (uWord m).zip (w.map boolToLower ++ List.replicate ((uWord m).length - w.length) .pad)

theorem makePadding_length {m : ℕ} {w : List Bool} (hw : w.length ≤ (uWord m).length) :
    (makePadding m w).length = (uWord m).length := by
  simp [makePadding, hw]

theorem makePadding_map_fst {m : ℕ} {w : List Bool} (hw : w.length ≤ (uWord m).length) :
    (makePadding m w).map Prod.fst = uWord m := by
  rw [makePadding, List.map_fst_zip]
  simp [hw]

theorem makePadding_map_snd {m : ℕ} {w : List Bool} (hw : w.length ≤ (uWord m).length) :
    (makePadding m w).map Prod.snd =
      w.map boolToLower ++ List.replicate ((uWord m).length - w.length) .pad := by
  rw [makePadding, List.map_snd_zip]
  simp [hw]

/-- Literal Eq. (1) (`eq:lowtrack`) padding predicate: `x = (u_m, w #^{|u_m| - |w|})` with
`m ≥ 1` and `|w| ≤ 2 ^ (m / |bin(m)|)`. -/
@[expose] def IsPadding (x : List PadSym) (w : List Bool) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧
    (w.length : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / ((binStr m).length : ℝ)) ∧
    x = makePadding m w

/-- Section 3.2 ceiling padding predicate: `x = (u_m, w #^{|u_m| - |w|})` with
`m ≥ 1` and `|w| ≤ 2 ^ ⌈m / |bin(m)|⌉`. -/
@[expose] def IsCeilPadding (x : List PadSym) (w : List Bool) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ w.length ≤ 2 ^ ceilDivBin m ∧ x = makePadding m w

theorem IsPadding.isCeilPadding {x : List PadSym} {w : List Bool} (h : IsPadding x w) :
    IsCeilPadding x w := by
  obtain ⟨m, hm, hlen, rfl⟩ := h
  refine ⟨m, hm, ?_, rfl⟩
  have h1 : (m : ℝ) / ((binStr m).length : ℝ) ≤ (ceilDivBin m : ℝ) := by
    rw [ceilDivBin_eq_natCeil]
    exact Nat.le_ceil _
  have h2 : (2 : ℝ) ^ ((m : ℝ) / ((binStr m).length : ℝ)) ≤ (2 : ℝ) ^ (ceilDivBin m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_natCast] at h2
  exact_mod_cast hlen.trans h2

/-- Extract the binary prefix from the lower track before the first `#`. -/
@[expose] def decodeLower : List LowerSym → List Bool
  | [] => []
  | .zero :: t => false :: decodeLower t
  | .one :: t => true :: decodeLower t
  | .pad :: _ => []

theorem decodeLower_append_replicate_pad (w : List Bool) (k : ℕ) :
    decodeLower (w.map boolToLower ++ List.replicate k .pad) = w := by
  induction w with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => simp [List.replicate_succ, decodeLower]
  | cons b bs ih =>
    cases b <;> simp [boolToLower, decodeLower, ih]

theorem IsCeilPadding.unique {x : List PadSym} {w₁ w₂ : List Bool}
    (h₁ : IsCeilPadding x w₁) (h₂ : IsCeilPadding x w₂) : w₁ = w₂ := by
  obtain ⟨m₁, hm₁, hl₁, hx₁⟩ := h₁
  obtain ⟨m₂, hm₂, hl₂, hx₂⟩ := h₂
  have hle₁ : w₁.length ≤ (uWord m₁).length :=
    hl₁.trans (two_pow_ceilDivBin_lt_uWord_length hm₁).le
  have hle₂ : w₂.length ≤ (uWord m₂).length :=
    hl₂.trans (two_pow_ceilDivBin_lt_uWord_length hm₂).le
  have hsnd := congrArg (fun l => decodeLower (l.map Prod.snd)) (hx₁.symm.trans hx₂)
  rw [makePadding_map_snd hle₁, makePadding_map_snd hle₂,
    decodeLower_append_replicate_pad, decodeLower_append_replicate_pad] at hsnd
  exact hsnd

theorem IsPadding.unique {x : List PadSym} {w₁ w₂ : List Bool}
    (h₁ : IsPadding x w₁) (h₂ : IsPadding x w₂) : w₁ = w₂ :=
  h₁.isCeilPadding.unique h₂.isCeilPadding

/-- `pad(L)` using literal Eq. (1). -/
@[expose] def padLang (L : Set (List Bool)) : Set (List PadSym) :=
  { x | ∃ w ∈ L, IsPadding x w }

/-- `pad_⌈·⌉(L)` using the Section 3.2 ceiling bound. -/
@[expose] def padLangCeil (L : Set (List Bool)) : Set (List PadSym) :=
  { x | ∃ w ∈ L, IsCeilPadding x w }

/-- Padded promise problem `A'` from Definition 4 (`def:F`), literal Eq. (1). -/
@[expose] def padPromise (A : Cslib.Complexity.PromiseProblem (List Bool)) :
    Cslib.Complexity.PromiseProblem (List PadSym) where
  yes := padLang A.yes
  no := padLang A.no ∪ (padLang Set.univ)ᶜ
  disjoint := by
    rw [Set.disjoint_left]
    rintro x ⟨w₁, hw₁, hx₁⟩ (⟨w₂, hw₂, hx₂⟩ | hnot)
    · have heq := hx₁.unique hx₂
      subst heq
      exact Set.disjoint_left.mp A.disjoint hw₁ hw₂
    · exact hnot ⟨w₁, trivial, hx₁⟩

/-- Padded promise problem `A'` using the Section 3.2 ceiling bound `j ≤ 2 ^ ⌈m / |bin(m)|⌉`. -/
@[expose] def padPromiseCeil (A : Cslib.Complexity.PromiseProblem (List Bool)) :
    Cslib.Complexity.PromiseProblem (List PadSym) where
  yes := padLangCeil A.yes
  no := padLangCeil A.no ∪ (padLangCeil Set.univ)ᶜ
  disjoint := by
    rw [Set.disjoint_left]
    rintro x ⟨w₁, hw₁, hx₁⟩ (⟨w₂, hw₂, hx₂⟩ | hnot)
    · have heq := hx₁.unique hx₂
      subst heq
      exact Set.disjoint_left.mp A.disjoint hw₁ hw₂
    · exact hnot ⟨w₁, trivial, hx₁⟩

/-- **Formalization Note witness**: At `m = 5` (`|bin(5)| = 3`) and `w = [0, 0, 0, 0]` (`|w| = 4`),
`w` satisfies the Section 3.2 verifier's check `|w| ≤ 2 ^ ⌈5 / 3⌉ = 4`, so `makePadding 5 w` lies
in `IsCeilPadding`, yet violates literal Eq. (1) `|w| ≤ 2 ^ (5 / 3)` (since
`4 ^ 3 = 64 > 32 = 2 ^ 5`). -/
theorem ceil_vs_exact_padding_discrepancy :
    let w : List Bool := [false, false, false, false]
    IsCeilPadding (makePadding 5 w) w ∧ ¬ IsPadding (makePadding 5 w) w := by
  dsimp only
  constructor
  · refine ⟨5, by omega, ?_, rfl⟩
    have : ceilDivBin 5 = 2 := by decide
    rw [this]; decide
  · rintro ⟨m, hm, hlen, hpad⟩
    have hle5 : ([false, false, false, false] : List Bool).length ≤ (uWord 5).length := by
      have : (uWord 5).length = 5 * 2 ^ 5 + 1 := uWord_length (by omega)
      simp [this]
    have hlem : ([false, false, false, false] : List Bool).length ≤ (uWord m).length := by
      have h2 : (2 : ℝ) ^ ((m : ℝ) / ((binStr m).length : ℝ)) ≤ (2 : ℝ) ^ (m : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact div_le_self (Nat.cast_nonneg m) (by exact_mod_cast binStr_length_pos m)
      rw [Real.rpow_natCast] at h2
      have h3 : ([false, false, false, false] : List Bool).length ≤ 2 ^ m := by
        exact_mod_cast hlen.trans h2
      exact h3.trans (uWord_length_ge_two_pow_mul hm)
    have hu := congrArg (List.map Prod.fst) hpad
    rw [makePadding_map_fst hle5, makePadding_map_fst hlem] at hu
    have hm5 : m = 5 := (uWord_injective hu).symm
    subst hm5
    have hbin5 : (binStr 5).length = 3 := by decide
    rw [hbin5] at hlen
    have hpow : ((4 : ℝ)) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((5 : ℝ) / (3 : ℝ))) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by simpa using hlen) 3
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at hpow
    have hsimp : (5 : ℝ) / 3 * (3 : ℕ) = (5 : ℝ) := by norm_num
    rw [hsimp] at hpow
    norm_num at hpow

/-! ### Figure 1 Reduction (`fig:reduction`) -/

/-- Stage 1 of Figure 1: `i = ⌈log₂ |w|⌉` for `|w| ≥ 3`, and `i = 2` for `|w| < 3`. -/
@[expose] def stage1 (j : ℕ) : ℕ :=
  if j < 3 then 2 else Nat.clog 2 j

theorem two_le_stage1 (j : ℕ) : 2 ≤ stage1 j := by
  unfold stage1
  split_ifs with h
  · exact le_rfl
  · have h3 : 3 ≤ j := by omega
    have : 2 < 2 ^ Nat.clog 2 j := lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by norm_num) j)
    by_contra hlt
    have hle1 : Nat.clog 2 j ≤ 1 := by omega
    have : 2 ^ Nat.clog 2 j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle1
    omega

theorem le_two_pow_stage1 (j : ℕ) : j ≤ 2 ^ stage1 j := by
  unfold stage1
  split_ifs with h
  · omega
  · exact Nat.le_pow_clog (by norm_num) j

theorem two_pow_pred_stage1_lt {j : ℕ} (hj : 3 ≤ j) : 2 ^ (stage1 j - 1) < j := by
  have hnot : ¬ j < 3 := by omega
  simp only [stage1, hnot, ↓reduceIte]
  exact Nat.pow_pred_clog_lt_self (b := 2) (show 1 < j by omega)

/-- Footnote 5 inequality: `2^(d-1) / d ≤ (2^(d-1) - 1) / (d - 1)` for all `d > 1`. -/
theorem footnote_ineq {d : ℕ} (hd : 1 < d) :
    ((2 ^ (d - 1) : ℕ) : ℝ) / (d : ℝ) ≤ ((2 ^ (d - 1) - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  rw [div_le_div_iff₀ hd0 hd1]
  have hpow : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  have hkey : d ≤ 2 ^ (d - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    clear hd hd0 hd1 hpow
    induction k with
    | zero => simp
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        omega
  have hnat : 2 ^ (d - 1) * (d - 1) ≤ (2 ^ (d - 1) - 1) * d := by
    rw [Nat.mul_sub_left_distrib, Nat.sub_mul, mul_one, one_mul]
    have hmul : d ≤ 2 ^ (d - 1) * d := Nat.le_mul_of_pos_left d hpow
    omega
  exact_mod_cast hnat

private theorem exists_stage2D_bound (i : ℕ) :
    1 ≤ 2 * Nat.log 2 i + 4 ∧ i * (2 * Nat.log 2 i + 4) ≤ 2 ^ (2 * Nat.log 2 i + 4) - 1 := by
  refine ⟨by omega, ?_⟩
  rcases Nat.lt_or_ge i 2 with hi | hi
  · interval_cases i <;> decide
  · set L := Nat.log 2 i
    have hL : 1 ≤ L := by
      have : 2 ^ 1 ≤ i := by omega
      exact Nat.le_log_of_pow_le (by norm_num) this
    have hi_lt : i < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) i
    have hL2 : L + 2 ≤ 2 ^ (L + 1) := by
      clear hi hi_lt hL
      induction L with
      | zero => decide
      | succ k ih =>
        rw [pow_succ]
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
    have hmul : i * (2 * L + 4) < 2 ^ (2 * L + 4) := by
      calc i * (2 * L + 4) < 2 ^ (L + 1) * (2 * L + 4) :=
            Nat.mul_lt_mul_of_pos_right hi_lt (by omega)
        _ = 2 ^ (L + 2) * (L + 2) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (L + 2) * 2 ^ (L + 1) := Nat.mul_le_mul_left _ hL2
        _ = 2 ^ (2 * L + 3) := by rw [← pow_add]; congr 1; omega
        _ < 2 ^ (2 * L + 4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

/-- Smallest positive integer `d` such that `i * d ≤ 2^d - 1`. -/
@[expose] def stage2D (i : ℕ) : ℕ :=
  ((List.range (2 * Nat.log 2 i + 5)).find? (fun d => decide (1 ≤ d ∧ i * d ≤ 2 ^ d - 1))).getD
    (2 * Nat.log 2 i + 4)

/-- Stage 2 of Figure 1: smallest positive `m` satisfying `m = i * |bin(m)|`. -/
@[expose] def stage2 (i : ℕ) : ℕ :=
  i * stage2D i

private theorem stage2D_props (i : ℕ) :
    1 ≤ stage2D i ∧ i * stage2D i ≤ 2 ^ stage2D i - 1 ∧
      stage2D i ≤ 2 * Nat.log 2 i + 4 ∧
      ∀ d, 1 ≤ d → i * d ≤ 2 ^ d - 1 → stage2D i ≤ d := by
  set B := 2 * Nat.log 2 i + 4
  set p : ℕ → Bool := fun d => decide (1 ≤ d ∧ i * d ≤ 2 ^ d - 1)
  have hB : p B = true := by
    simp only [p, decide_eq_true_eq]
    exact exists_stage2D_bound i
  have hBmem : B ∈ List.range (B + 1) := List.mem_range.mpr (by omega)
  have hex : ∃ d ∈ List.range (B + 1), p d = true := ⟨B, hBmem, hB⟩
  cases hfind : (List.range (B + 1)).find? p with
  | none =>
    exfalso
    obtain ⟨d, hd, hpd⟩ := hex
    exact absurd (List.find?_eq_none.mp hfind d hd) (by simp [hpd])
  | some d₀ =>
    have hstage : stage2D i = ((List.range (B + 1)).find? p).getD B := rfl
    have hd₀_eq : stage2D i = d₀ := by rw [hstage, hfind]; rfl
    have hd₀_p : p d₀ = true := List.find?_some hfind
    have hd₀_mem : d₀ ∈ List.range (B + 1) := List.mem_of_find?_eq_some hfind
    have hd₀_spec : 1 ≤ d₀ ∧ i * d₀ ≤ 2 ^ d₀ - 1 := by simpa [p] using hd₀_p
    have hd₀_leB : d₀ ≤ B := by
      rw [List.mem_range] at hd₀_mem; omega
    refine ⟨hd₀_eq ▸ hd₀_spec.1, hd₀_eq ▸ hd₀_spec.2, hd₀_eq ▸ hd₀_leB, fun d hd1 hdi => ?_⟩
    rw [hd₀_eq]
    by_contra hlt
    have hd_lt : d < d₀ := by omega
    have hfalse := List.find?_eq_some_iff_getElem.mp hfind
    obtain ⟨_, k, hk, hget, hbefore⟩ := hfalse
    have hk : k = d₀ := by simpa using hget
    have hd_lt_k : d < k := by omega
    have hpd_false := hbefore d hd_lt_k
    have hpd_true : p d = true := by simp [p, hd1, hdi]
    simp [hpd_true] at hpd_false

theorem stage2D_le (i : ℕ) : stage2D i ≤ 2 * Nat.log 2 i + 4 :=
  (stage2D_props i).2.2.1

theorem stage2D_ge_three {i : ℕ} (hi : 2 ≤ i) : 3 ≤ stage2D i := by
  have ⟨h1, h2, _, _⟩ := stage2D_props i
  by_contra hlt
  have : stage2D i = 1 ∨ stage2D i = 2 := by omega
  rcases this with h | h <;> rw [h] at h2 <;> omega

theorem stage2_pos {i : ℕ} (hi : 2 ≤ i) : 1 ≤ stage2 i := by
  have := stage2D_ge_three hi
  simp only [stage2]
  nlinarith

theorem stage2_bounds {i : ℕ} (hi : 2 ≤ i) :
    2 ^ (stage2D i - 1) ≤ stage2 i ∧ stage2 i ≤ 2 ^ stage2D i - 1 := by
  have ⟨_, hle, _, hmin⟩ := stage2D_props i
  have hd3 := stage2D_ge_three hi
  refine ⟨?_, hle⟩
  have hprev : ¬ (i * (stage2D i - 1) ≤ 2 ^ (stage2D i - 1) - 1) := by
    intro h
    have := hmin (stage2D i - 1) (by omega) h
    omega
  have hge : 2 ^ (stage2D i - 1) ≤ i * (stage2D i - 1) := by omega
  simp only [stage2]
  calc 2 ^ (stage2D i - 1) ≤ i * (stage2D i - 1) := hge
    _ ≤ i * stage2D i := Nat.mul_le_mul_left i (by omega)

theorem binStr_length_stage2 {i : ℕ} (hi : 2 ≤ i) :
    (binStr (stage2 i)).length = stage2D i := by
  have ⟨hlo, hhi⟩ := stage2_bounds hi
  have hd3 := stage2D_ge_three hi
  have hpos : 0 < stage2 i := stage2_pos hi
  rw [binStr_length_of_pos hpos]
  have hlt : stage2 i < 2 ^ stage2D i := by
    have : 1 ≤ 2 ^ stage2D i := Nat.one_le_two_pow
    omega
  have hlog : Nat.log 2 (stage2 i) = stage2D i - 1 :=
    (Nat.log_eq_iff (Or.inr ⟨by norm_num, hpos.ne'⟩)).mpr
      ⟨hlo, by simpa [Nat.sub_add_cancel (show 1 ≤ stage2D i by omega)] using hlt⟩
  omega

/-- Stage 2 finds an integer `m` satisfying `m = i * |bin(m)|`. -/
theorem stage2_spec {i : ℕ} (hi : 2 ≤ i) :
    stage2 i = i * (binStr (stage2 i)).length := by
  rw [binStr_length_stage2 hi]; rfl

/-- Stage 2 finds the *smallest* positive integer `m` satisfying `m = i * |bin(m)|`. -/
theorem stage2_minimal {i m : ℕ} (hm : 1 ≤ m)
    (heq : m = i * (binStr m).length) : stage2 i ≤ m := by
  have hd_pos : 1 ≤ (binStr m).length := binStr_length_pos m
  have hlt : m < 2 ^ (binStr m).length := by
    rw [binStr_length_of_pos hm]
    exact Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : i * (binStr m).length ≤ 2 ^ (binStr m).length - 1 := by omega
  have hd_le := (stage2D_props i).2.2.2 (binStr m).length hd_pos hle
  calc stage2 i = i * stage2D i := rfl
    _ ≤ i * (binStr m).length := Nat.mul_le_mul_left i hd_le
    _ = m := heq.symm

/-- The deterministic reduction of Figure 1 (`fig:reduction`), mapping `w ∈ {0, 1}^*` to a padding
of `w`. -/
@[expose] def padReduce (w : List Bool) : List PadSym :=
  makePadding (stage2 (stage1 w.length)) w

/-- The length of `padReduce w`, which depends only on `|w|`. -/
@[expose] def padReduceLen (j : ℕ) : ℕ :=
  (uWord (stage2 (stage1 j))).length

theorem padReduce_isPadding (w : List Bool) : IsPadding (padReduce w) w := by
  set i := stage1 w.length
  have hi : 2 ≤ i := two_le_stage1 w.length
  set m := stage2 i
  have hm : 1 ≤ m := stage2_pos hi
  refine ⟨m, hm, ?_, rfl⟩
  have hdiv : (m : ℝ) / ((binStr m).length : ℝ) = (i : ℝ) := by
    have hspec : (m : ℝ) = (i : ℝ) * ((binStr m).length : ℝ) := by
      exact_mod_cast stage2_spec hi
    have hpos : ((binStr m).length : ℝ) ≠ 0 := by
      exact_mod_cast (binStr_length_pos m).ne'
    rw [hspec, mul_div_cancel_right₀ _ hpos]
  rw [hdiv, Real.rpow_natCast]
  exact_mod_cast le_two_pow_stage1 w.length

theorem padReduce_isCeilPadding (w : List Bool) : IsCeilPadding (padReduce w) w :=
  (padReduce_isPadding w).isCeilPadding

theorem padReduce_length (w : List Bool) :
    (padReduce w).length = padReduceLen w.length := by
  have hi := two_le_stage1 w.length
  have hm := stage2_pos hi
  have hle : w.length ≤ (uWord (stage2 (stage1 w.length))).length := by
    have h1 := le_two_pow_stage1 w.length
    have h2 : stage1 w.length ≤ stage2 (stage1 w.length) := by
      have hd := stage2D_ge_three hi
      simp only [stage2]; nlinarith
    calc w.length ≤ 2 ^ stage1 w.length := h1
      _ ≤ 2 ^ stage2 (stage1 w.length) := Nat.pow_le_pow_right (by norm_num) h2
      _ ≤ (uWord (stage2 (stage1 w.length))).length := uWord_length_ge_two_pow_mul hm
  exact makePadding_length hle

theorem padReduce_mem_yes_iff (A : Cslib.Complexity.PromiseProblem (List Bool)) (w : List Bool) :
    padReduce w ∈ (padPromise A).yes ↔ w ∈ A.yes := by
  constructor
  · rintro ⟨w', hw', hpad⟩
    have := (padReduce_isPadding w).unique hpad
    simpa [this] using hw'
  · intro hw
    exact ⟨w, hw, padReduce_isPadding w⟩

theorem padReduce_mem_no_iff (A : Cslib.Complexity.PromiseProblem (List Bool)) (w : List Bool) :
    padReduce w ∈ (padPromise A).no ↔ w ∈ A.no := by
  constructor
  · rintro (⟨w', hw', hpad⟩ | hnot)
    · have := (padReduce_isPadding w).unique hpad
      simpa [this] using hw'
    · exact absurd ⟨w, trivial, padReduce_isPadding w⟩ hnot
  · intro hw
    exact Or.inl ⟨w, hw, padReduce_isPadding w⟩

theorem padReduce_mem_yes_ceil_iff (A : Cslib.Complexity.PromiseProblem (List Bool))
    (w : List Bool) : padReduce w ∈ (padPromiseCeil A).yes ↔ w ∈ A.yes := by
  constructor
  · rintro ⟨w', hw', hpad⟩
    have := (padReduce_isCeilPadding w).unique hpad
    simpa [this] using hw'
  · intro hw
    exact ⟨w, hw, padReduce_isCeilPadding w⟩

theorem padReduce_mem_no_ceil_iff (A : Cslib.Complexity.PromiseProblem (List Bool))
    (w : List Bool) : padReduce w ∈ (padPromiseCeil A).no ↔ w ∈ A.no := by
  constructor
  · rintro (⟨w', hw', hpad⟩ | hnot)
    · have := (padReduce_isCeilPadding w).unique hpad
      simpa [this] using hw'
    · exact absurd ⟨w, trivial, padReduce_isCeilPadding w⟩ hnot
  · intro hw
    exact Or.inl ⟨w, hw, padReduce_isCeilPadding w⟩

/-! ### Asymptotics (Eq. `eq:obs`, Space Regime, and Subexponential Bounds `2^{n^{o(1)}}`) -/

/-- Observation (`eq:obs`, Section 3.2): `2 ^ (log₂ n / log₂ log₂ n) = n ^ (1 / log₂ log₂ n)`. -/
theorem two_rpow_logb_div_logb_logb {n : ℝ} (hn : 2 < n) :
    (2 : ℝ) ^ (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) =
      n ^ (1 / Real.logb 2 (Real.logb 2 n)) := by
  have hn0 : 0 < n := by linarith
  conv_rhs =>
    lhs
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hn0]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]

/-- A function `t : ℕ → ℕ` is subexponential in the sense of Section 2 (`t(n) ∈ 2^{n^{o(1)}}`),
meaning `t(n) ≤ 2 ^ (n ^ ε)` eventually for every `ε > 0`. -/
@[expose] def IsSubexponential (t : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε)

/-- Discrete sublogarithmic space bound `s(n) = ⌊log₂ n / max 1 (log₂ log₂ n)⌋`. -/
@[expose] def sublogSpace (n : ℕ) : ℕ :=
  Nat.log 2 n / max 1 (Nat.log 2 (Nat.log 2 n))

/-- Upper bound `⌈m / |bin(m)|⌉ ≤ sublogSpace(|u_m|) + 1` for every `m ≥ 1`. -/
theorem ceilDivBin_le_sublogSpace_uWord {m : ℕ} (hm : 1 ≤ m) :
    ceilDivBin m ≤ sublogSpace (uWord m).length + 1 := by
  set n := (uWord m).length
  have hm_le_log : m ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) (uWord_length_ge_two_pow_mul hm)
  have hd_pos : 0 < (binStr m).length := binStr_length_pos m
  have hceil_le : ceilDivBin m ≤ m / (binStr m).length + 1 := by
    simp only [ceilDivBin]
    rw [Nat.div_le_iff_le_mul_add_pred hd_pos]
    have hdm := Nat.div_add_mod m (binStr m).length
    have hmod := Nat.mod_lt m hd_pos
    have hcomm : (binStr m).length * (m / (binStr m).length + 1) =
        (binStr m).length * (m / (binStr m).length) + (binStr m).length := by ring
    omega
  rcases lt_or_ge m 2 with hm1 | hm2
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    have : ceilDivBin 1 = 1 := by decide
    have : sublogSpace (uWord 1).length = 1 := by decide
    omega
  · have hn_lt : n < 2 ^ (2 * m) := by
      have hu : n = m * 2 ^ m + 1 := uWord_length hm
      have hm_lt : m + 1 ≤ 2 ^ m := by
        clear hu hm_le_log hceil_le hm hd_pos n
        induction m with
        | zero => omega
        | succ k ih =>
          rcases lt_or_ge k 2 with hk | hk
          · interval_cases k <;> decide
          · have := ih hk
            rw [pow_succ]; omega
      rw [hu, show 2 * m = m + m by omega, pow_add]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      nlinarith
    have hn_ne : n ≠ 0 := by
      have hge := uWord_length_ge_two_pow hm
      exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le (2 ^ m)) hge)
    have hlog_lt : Nat.log 2 n < 2 * m :=
      (Nat.log_lt_iff_lt_pow (by norm_num) hn_ne).mpr hn_lt
    have hloglog : Nat.log 2 (Nat.log 2 n) ≤ (binStr m).length := by
      rw [binStr_length_of_pos hm]
      have h1 : Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 (2 * m) := Nat.log_mono_right hlog_lt.le
      have h2 : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
        rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
      omega
    have hmax_le : max 1 (Nat.log 2 (Nat.log 2 n)) ≤ (binStr m).length :=
      max_le hd_pos hloglog
    have hdiv : m / (binStr m).length ≤ sublogSpace n := by
      rw [sublogSpace]
      calc m / (binStr m).length ≤ Nat.log 2 n / (binStr m).length := Nat.div_le_div_right hm_le_log
        _ ≤ Nat.log 2 n / max 1 (Nat.log 2 (Nat.log 2 n)) :=
            Nat.div_le_div_left hmax_le (by omega)
    omega

theorem sublogSpace_isLittleO_log :
    (fun n : ℕ => (sublogSpace n : ℝ)) =o[atTop] (fun n : ℕ => (Nat.log 2 n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / c)
  filter_upwards [eventually_ge_atTop (2 ^ (2 ^ (K + 1)))] with n hn
  have hlog1 : 2 ^ (K + 1) ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have hlog2 : K + 1 ≤ Nat.log 2 (Nat.log 2 n) := Nat.le_log_of_pow_le (by norm_num) hlog1
  have hden_pos : 0 < max 1 (Nat.log 2 (Nat.log 2 n)) := by omega
  have hdiv : (sublogSpace n : ℝ) ≤
      (Nat.log 2 n : ℝ) / (max 1 (Nat.log 2 (Nat.log 2 n)) : ℝ) := by
    rw [sublogSpace, le_div_iff₀ (by exact_mod_cast hden_pos)]
    exact_mod_cast Nat.div_mul_le_self _ _
  have hinv : (1 : ℝ) / (max 1 (Nat.log 2 (Nat.log 2 n)) : ℝ) ≤ c := by
    have hK' : 1 / c < (max 1 (Nat.log 2 (Nat.log 2 n)) : ℝ) := by
      have : (K : ℝ) < (max 1 (Nat.log 2 (Nat.log 2 n)) : ℝ) := by
        exact_mod_cast (show K < _ by omega)
      linarith
    rw [div_le_iff₀ (by exact_mod_cast hden_pos)]
    have := (div_lt_iff₀ hc).mp hK'
    linarith
  rw [Real.norm_natCast, Real.norm_natCast]
  calc (sublogSpace n : ℝ) ≤ (Nat.log 2 n : ℝ) / (max 1 (Nat.log 2 (Nat.log 2 n)) : ℝ) := hdiv
    _ = (Nat.log 2 n : ℝ) * (1 / (max 1 (Nat.log 2 (Nat.log 2 n)) : ℝ)) := by ring
    _ ≤ (Nat.log 2 n : ℝ) * c := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
    _ = c * (Nat.log 2 n : ℝ) := mul_comm _ _

theorem loglog_isLittleO_sublogSpace :
    (fun n : ℕ => (Nat.log 2 (Nat.log 2 n) : ℝ)) =o[atTop] (fun n : ℕ => (sublogSpace n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / c)
  have hcube : ∀ k : ℕ, 10 ≤ k → k * k * k ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases lt_or_ge k 10 with hk' | hk'
      · have : k = 9 := by omega
        subst this; decide
      · have hih := ih hk'
        rw [pow_succ]
        nlinarith
  set M := max 10 (K + 1)
  filter_upwards [eventually_ge_atTop (2 ^ (2 ^ M))] with n hn
  have hlog1 : 2 ^ M ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have hlog1_pos : Nat.log 2 n ≠ 0 := by
    have : 1 ≤ 2 ^ M := Nat.one_le_two_pow; omega
  set l := Nat.log 2 (Nat.log 2 n)
  have hl : M ≤ l := Nat.le_log_of_pow_le (by norm_num) hlog1
  have hmax : max 1 l = l := max_eq_right (by omega)
  have hlog1_ge : 2 ^ l ≤ Nat.log 2 n := Nat.pow_log_le_self 2 hlog1_pos
  have hc3 : l * (l * l) ≤ 2 ^ l := by
    have := hcube l (by omega); nlinarith
  have hsub_ge : l * l ≤ sublogSpace n := by
    have h1 : (l * (l * l)) / l ≤ sublogSpace n := by
      rw [sublogSpace, hmax]
      exact Nat.div_le_div_right (hc3.trans hlog1_ge)
    rwa [Nat.mul_div_cancel_left (l * l) (by omega)] at h1
  have hK' : 1 / c < (l : ℝ) := by
    have : (K : ℝ) < (l : ℝ) := by exact_mod_cast (show K < l by omega)
    linarith
  have hcl : 1 < c * (l : ℝ) := by
    have := (div_lt_iff₀ hc).mp hK'
    linarith
  have hsubR : (l : ℝ) * (l : ℝ) ≤ (sublogSpace n : ℝ) := by exact_mod_cast hsub_ge
  have hbound : (l : ℝ) ≤ c * (sublogSpace n : ℝ) := by
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    nlinarith
  simpa [Real.norm_natCast] using hbound

/-- Section 3.2 proof-length bound: any fixed polynomial in `2 ^ ⌈m / |bin(m)|⌉` is `o(|u_m|)`. -/
theorem poly_maxPayload_isLittleO_uWord_length (p : Polynomial ℕ) :
    (fun m : ℕ => ((p.eval (2 ^ ceilDivBin m) : ℕ) : ℝ)) =o[atTop]
      (fun m : ℕ => ((uWord m).length : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, d, hpd⟩ : ∃ C d : ℕ, ∀ x, p.eval x ≤ C * (x + 1) ^ d := by
    refine ⟨(p.support.sum fun k => p.coeff k) + 1, p.natDegree, fun x => ?_⟩
    rw [Polynomial.eval_eq_sum]
    calc ∑ k ∈ p.support, p.coeff k * x ^ k
        ≤ ∑ k ∈ p.support, p.coeff k * (x + 1) ^ p.natDegree := by
          refine Finset.sum_le_sum fun k hk => Nat.mul_le_mul_left _ ?_
          exact (Nat.pow_le_pow_left (Nat.le_succ x) k).trans
            (Nat.pow_le_pow_right (by omega) (Polynomial.le_natDegree_of_mem_supp k hk))
      _ = (∑ k ∈ p.support, p.coeff k) * (x + 1) ^ p.natDegree := (Finset.sum_mul ..).symm
      _ ≤ ((∑ k ∈ p.support, p.coeff k) + 1) * (x + 1) ^ p.natDegree :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
  obtain ⟨K, hK⟩ := exists_nat_gt ((C * 2 ^ d : ℝ) / c)
  set D := max (2 * d + 2) (K + 1)
  filter_upwards [eventually_ge_atTop (2 ^ D)] with m hm
  have hm1 : 1 ≤ m := le_trans (by have := Nat.one_le_two_pow (n := D); omega) hm
  have hlogm : D ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) hm
  have hbin : D + 1 ≤ (binStr m).length := by rw [binStr_length_of_pos hm1]; omega
  have hceil : d * ceilDivBin m ≤ m := by
    have hd_pos : 0 < (binStr m).length := binStr_length_pos m
    have hcd : ceilDivBin m ≤ m / (binStr m).length + 1 := by
      simp only [ceilDivBin]
      rw [Nat.div_le_iff_le_mul_add_pred hd_pos]
      have hdm := Nat.div_add_mod m (binStr m).length
      have hmod := Nat.mod_lt m hd_pos
      have hcomm : (binStr m).length * (m / (binStr m).length + 1) =
          (binStr m).length * (m / (binStr m).length) + (binStr m).length := by ring
      omega
    have hdiv_le : m / (binStr m).length ≤ m / (2 * d + 2) :=
      Nat.div_le_div_left (by omega) (by omega)
    have hq : ceilDivBin m ≤ m / (2 * d + 2) + 1 := by omega
    have h1 : (2 * d + 2) * (m / (2 * d + 2)) ≤ m := Nat.mul_div_le m (2 * d + 2)
    have hm_big : 2 * d ≤ m := by
      calc 2 * d ≤ D := by omega
        _ ≤ 2 ^ D := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ m := hm
    have hd_q : d * ceilDivBin m ≤ d * (m / (2 * d + 2)) + d := by
      calc d * ceilDivBin m ≤ d * (m / (2 * d + 2) + 1) := Nat.mul_le_mul_left d hq
        _ = d * (m / (2 * d + 2)) + d := by ring
    have h2 : 2 * (d * ceilDivBin m) ≤ 2 * (d * (m / (2 * d + 2))) + 2 * d := by omega
    have h3 : (2 * d + 2) * (m / (2 * d + 2)) =
        2 * (d * (m / (2 * d + 2))) + 2 * (m / (2 * d + 2)) := by ring
    omega
  have hx : p.eval (2 ^ ceilDivBin m) ≤ C * 2 ^ d * 2 ^ (d * ceilDivBin m) := by
    have h1 := hpd (2 ^ ceilDivBin m)
    have h2 : 2 ^ ceilDivBin m + 1 ≤ 2 * 2 ^ ceilDivBin m := by
      have := Nat.one_le_two_pow (n := ceilDivBin m); omega
    calc p.eval (2 ^ ceilDivBin m) ≤ C * (2 ^ ceilDivBin m + 1) ^ d := h1
      _ ≤ C * (2 * 2 ^ ceilDivBin m) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h2 d)
      _ = C * (2 ^ d * (2 ^ ceilDivBin m) ^ d) := by rw [mul_pow]
      _ = C * 2 ^ d * 2 ^ (d * ceilDivBin m) := by
          rw [← pow_mul, mul_comm (ceilDivBin m) d, mul_assoc]
  have h2pow : 2 ^ (d * ceilDivBin m) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hceil
  have hm_ge_K : (K : ℝ) < (m : ℝ) := by
    have : K < m := by
      calc K < D := by omega
        _ < 2 ^ D := Nat.lt_two_pow_self
        _ ≤ m := hm
    exact_mod_cast this
  have hC_lt : (C * 2 ^ d : ℝ) ≤ c * (m : ℝ) := by
    have h1 := (div_lt_iff₀ hc).mp hK
    nlinarith
  have hu_ge : (m : ℝ) * (2 ^ m : ℝ) ≤ ((uWord m).length : ℝ) := by
    rw [uWord_length hm1]; push_cast; linarith
  rw [Real.norm_natCast, Real.norm_natCast]
  calc ((p.eval (2 ^ ceilDivBin m) : ℕ) : ℝ)
      ≤ (C * 2 ^ d : ℝ) * (2 ^ (d * ceilDivBin m) : ℝ) := by exact_mod_cast hx
    _ ≤ (C * 2 ^ d : ℝ) * (2 ^ m : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast h2pow
    _ ≤ (c * (m : ℝ)) * (2 ^ m : ℝ) := mul_le_mul_of_nonneg_right hC_lt (by positivity)
    _ = c * ((m : ℝ) * (2 ^ m : ℝ)) := by ring
    _ ≤ c * ((uWord m).length : ℝ) := mul_le_mul_of_nonneg_left hu_ge hc.le

/-- Any fixed polynomial in `padReduceLen j` is subexponential (`2^{j^{o(1)}}`). -/
theorem poly_padReduceLen_isSubexponential (p : Polynomial ℕ) :
    IsSubexponential (fun j => p.eval (padReduceLen j)) := by
  intro ε hε
  obtain ⟨C, d, hpd⟩ : ∃ C d : ℕ, ∀ x, p.eval x ≤ C * (x + 1) ^ d := by
    refine ⟨(p.support.sum fun k => p.coeff k) + 1, p.natDegree, fun x => ?_⟩
    rw [Polynomial.eval_eq_sum]
    calc ∑ k ∈ p.support, p.coeff k * x ^ k
        ≤ ∑ k ∈ p.support, p.coeff k * (x + 1) ^ p.natDegree := by
          refine Finset.sum_le_sum fun k hk => Nat.mul_le_mul_left _ ?_
          exact (Nat.pow_le_pow_left (Nat.le_succ x) k).trans
            (Nat.pow_le_pow_right (by omega) (Polynomial.le_natDegree_of_mem_supp k hk))
      _ = (∑ k ∈ p.support, p.coeff k) * (x + 1) ^ p.natDegree := (Finset.sum_mul ..).symm
      _ ≤ ((∑ k ∈ p.support, p.coeff k) + 1) * (x + 1) ^ p.natDegree :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hlog_o : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (ε / 2)) :=
    isLittleO_log_rpow_atTop (by linarith)
  have hlog2_o : (fun x : ℝ => (Real.log x) ^ 2) =o[atTop] (fun x : ℝ => x ^ ε) := by
    have hmul := hlog_o.mul hlog_o
    refine hmul.congr' (Eventually.of_forall fun x => by ring) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx]
    congr 1; ring
  have hK_const : 0 < ((2 * d + 1) * 50 + C + 1 : ℝ) := by positivity
  have hbd : ∀ᶠ j : ℕ in atTop,
      ‖(Real.log (j : ℝ)) ^ 2‖ ≤
        (1 / ((2 * d + 1) * 50 + C + 1 : ℝ)) * ‖(j : ℝ) ^ ε‖ :=
    tendsto_natCast_atTop_atTop.eventually
      (hlog2_o.bound (show 0 < 1 / ((2 * d + 1) * 50 + C + 1 : ℝ) by positivity))
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  filter_upwards [hbd, eventually_ge_atTop (max 16 (C + 2))] with j hj hbig
  have hj3 : 4 ≤ j := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (j : ℝ) := by
    have : Real.exp 1 ≤ (j : ℝ) := by
      have h1 : Real.exp 1 ≤ 4 := by
        have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
        nlinarith
      have h2 : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
      linarith
    exact (Real.le_log_iff_exp_le hj_pos).mpr this
  set i := stage1 j
  have hi : 2 ≤ i := two_le_stage1 j
  set m := stage2 i
  have hm : 1 ≤ m := stage2_pos hi
  have hi_le : i ≤ Nat.log 2 j + 1 := by
    have hnot : ¬ j < 3 := by omega
    simp only [i, stage1, hnot, ↓reduceIte]
    exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_pow_succ_log_self (by norm_num) j).le
  have hlog2_tight : (Nat.log 2 j : ℝ) ≤ 2 * Real.log (j : ℝ) := by
    have h1 : ((2 : ℕ) ^ Nat.log 2 j : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 : (Nat.log 2 j : ℝ) * Real.log 2 ≤ Real.log (j : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by simpa using h1)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 :=
      (Real.le_log_iff_exp_le (by norm_num)).mpr hexp_half
    nlinarith
  have hi_tight : (i : ℝ) ≤ 3 * Real.log (j : ℝ) := by
    have : (i : ℝ) ≤ (Nat.log 2 j : ℝ) + 1 := by exact_mod_cast hi_le
    linarith
  have hlogi_le : Nat.log 2 i ≤ Nat.log 2 j :=
    Nat.log_mono_right (hi_le.trans (by
      have := Nat.log_lt_self 2 (show j ≠ 0 by omega)
      omega))
  have hd_tight : (stage2D i : ℝ) ≤ 8 * Real.log (j : ℝ) := by
    have h1 : stage2D i ≤ 2 * Nat.log 2 j + 4 := by
      have := stage2D_le i; omega
    have h2 : (stage2D i : ℝ) ≤ 2 * (Nat.log 2 j : ℝ) + 4 := by exact_mod_cast h1
    linarith
  have hm_tight : (m : ℝ) ≤ 24 * (Real.log (j : ℝ)) ^ 2 := by
    have : (m : ℝ) = (i : ℝ) * (stage2D i : ℝ) := by exact_mod_cast (rfl : m = i * stage2D i)
    rw [this]
    nlinarith
  have hu_le : padReduceLen j + 1 ≤ 2 ^ (2 * m + 1) := by
    rw [padReduceLen, uWord_length hm]
    have hmlt : m + 2 ≤ 2 ^ (m + 1) := by
      clear hm_tight hd_tight hlogi_le hi_tight hlog2_tight hi_le hlog_ge1 hj_pos hj3 hbig hj hm
      induction m with
      | zero => decide
      | succ k ih =>
        rw [pow_succ]
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
    calc m * 2 ^ m + 1 + 1 ≤ (m + 2) * 2 ^ m := by
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; nlinarith
      _ ≤ 2 ^ (m + 1) * 2 ^ m := Nat.mul_le_mul_right _ hmlt
      _ = 2 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega
  have hC_le : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
  have hp_le : p.eval (padReduceLen j) ≤ 2 ^ (C + d * (2 * m + 1)) := by
    calc p.eval (padReduceLen j) ≤ C * (padReduceLen j + 1) ^ d := hpd _
      _ ≤ 2 ^ C * (2 ^ (2 * m + 1)) ^ d :=
          Nat.mul_le_mul hC_le (Nat.pow_le_pow_left hu_le d)
      _ = 2 ^ (C + d * (2 * m + 1)) := by rw [← pow_mul, ← pow_add, mul_comm (2 * m + 1) d]
  have hexp_le : ((C + d * (2 * m + 1) : ℕ) : ℝ) ≤ (j : ℝ) ^ ε := by
    simp only [Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) ^ ε)] at hj
    have hsq : (Real.log (j : ℝ)) ^ 2 ≤ (j : ℝ) ^ ε / ((2 * d + 1) * 50 + C + 1 : ℝ) := by
      have : (Real.log (j : ℝ)) ^ 2 = |Real.log (j : ℝ)| ^ 2 := by rw [sq_abs]
      rw [this]
      calc |Real.log (j : ℝ)| ^ 2 ≤ 1 / ((2 * d + 1) * 50 + C + 1 : ℝ) * (j : ℝ) ^ ε := hj
        _ = (j : ℝ) ^ ε / ((2 * d + 1) * 50 + C + 1 : ℝ) := by ring
    have hmul : ((2 * d + 1) * 50 + C + 1 : ℝ) * (Real.log (j : ℝ)) ^ 2 ≤ (j : ℝ) ^ ε :=
      (le_div_iff₀ hK_const).mp hsq |> fun h => by linarith
    have hlogj_le_sq : (1 : ℝ) ≤ (Real.log (j : ℝ)) ^ 2 := by nlinarith
    push_cast
    nlinarith
  calc ((p.eval (padReduceLen j) : ℕ) : ℝ)
      ≤ ((2 ^ (C + d * (2 * m + 1)) : ℕ) : ℝ) := by exact_mod_cast hp_le
    _ = (2 : ℝ) ^ ((C + d * (2 * m + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.rpow_natCast]; norm_num
    _ ≤ (2 : ℝ) ^ ((j : ℝ) ^ ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le

/-! ### Public Characterization Lemmas -/

theorem binStr_eq (n : ℕ) : binStr n = if n = 0 then [false] else n.bits.reverse := rfl

theorem boolToUpper_eq (b : Bool) :
    boolToUpper b = match b with | false => .zero | true => .one := by
  cases b <;> rfl

theorem boolToLower_eq (b : Bool) :
    boolToLower b = match b with | false => .zero | true => .one := by
  cases b <;> rfl

theorem encUpper_eq (u : UpperSym) :
    encUpper u = match u with
      | .zero => [false, false] | .one => [false, true] | .sep => [true, false] := by
  cases u <;> rfl

theorem encLower_eq (l : LowerSym) :
    encLower l = match l with
      | .zero => [false, false] | .one => [false, true] | .pad => [true, false] := by
  cases l <;> rfl

theorem encPadSym_eq (σ : PadSym) : encPadSym σ = encUpper σ.1 ++ encLower σ.2 := rfl

theorem binUpper_eq (n : ℕ) : binUpper n = (binStr n).map boolToUpper := rfl

theorem shlWord_zero : shlWord 0 = [.zero] := rfl

theorem shlWord_succ (k : ℕ) : shlWord (k + 1) = shlWord k ++ [.sep] ++ binUpper (k + 1) := rfl

theorem uWord_eq (m : ℕ) : uWord m = shlWord (2 ^ m - 1) := rfl

theorem ceilDivBin_eq (m : ℕ) :
    ceilDivBin m = (m + (binStr m).length - 1) / (binStr m).length :=
  rfl

theorem decodeLower_nil : decodeLower [] = [] := rfl

theorem decodeLower_cons (a : LowerSym) (t : List LowerSym) :
    decodeLower (a :: t) = match a with
      | .zero => false :: decodeLower t
      | .one => true :: decodeLower t
      | .pad => [] := by
  cases a <;> rfl

theorem stage2_eq (i : ℕ) : stage2 i = i * stage2D i := rfl

theorem padReduce_eq (w : List Bool) :
    padReduce w = makePadding (stage2 (stage1 w.length)) w :=
  rfl

theorem padReduceLen_eq (j : ℕ) : padReduceLen j = (uWord (stage2 (stage1 j))).length := rfl

theorem sublogSpace_eq (n : ℕ) :
    sublogSpace n = Nat.log 2 n / max 1 (Nat.log 2 (Nat.log 2 n)) :=
  rfl

end Papers.arxiv_2505_08462
