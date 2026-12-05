module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Dioph
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diophantine Bitwise Masking and Base-`2^B` Packing

This module establishes the Diophantine bit-parallel arithmetic primitives used in the DPRM
encoding of multi-tape Turing machines (`Papers.arxiv_2502_00680.DiophantineTM`):

1. Binomial coefficients (`dioph_choose`) and bitwise masking `BitLe a b` (`dioph_bitLe`), via
   Mathlib's `Dioph.pow_dioph` and Lucas's theorem modulo `2`.
2. Leading-`1` binary word encoding `wordToNat : List Bool → ℕ` and its inverse `natToWord`.
3. Carry-free base-`2^B` digit extraction (`digitAt`), packing (`packDigits`), and cell-mask
   helpers (`cellMask`, `inpMask_props`, `one_hot_three_partition`, `one_hot_five_partition`).

## Main definitions

* `Papers.arxiv_2502_00680.BitLe`: bitwise masking relation `∀ i, a.testBit i → b.testBit i`.
* `Papers.arxiv_2502_00680.wordToNat`: injective leading-`1` binary encoding `List Bool → ℕ`.
* `Papers.arxiv_2502_00680.digitAt`, `Papers.arxiv_2502_00680.packDigits`: base-`2^B` digit
  extraction and packing.

## Main results

* `Papers.arxiv_2502_00680.dioph_choose`: `Nat.choose` is Diophantine.
* `Papers.arxiv_2502_00680.bitLe_iff_choose_mod_two`, `Papers.arxiv_2502_00680.dioph_bitLe`:
  bitwise masking is Diophantine.
-/

public section

namespace Papers.arxiv_2502_00680

open Dioph
open scoped Dioph

/-! ### Binomial coefficients and bitwise masking are Diophantine -/

private theorem choose_eq_div_mod {n k : ℕ} (hk : k ≤ n) :
    Nat.choose n k = (2 ^ n + 2) ^ n / (2 ^ n + 1) ^ k % (2 ^ n + 1) := by
  set B := 2 ^ n + 1
  have hB : 2 ≤ B := by dsimp [B]; exact Nat.succ_le_succ Nat.one_le_two_pow
  have hBpos : 0 < B := by omega
  have hpow : (B + 1) ^ n = ∑ j ∈ Finset.range (n + 1), Nat.choose n j * B ^ j := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  have hsum_le : ∑ j ∈ Finset.range (n + 1), Nat.choose n j = 2 ^ n := Nat.sum_range_choose n
  have hltB : Nat.choose n k < B := by
    have hle : Nat.choose n k ≤ ∑ j ∈ Finset.range (n + 1), Nat.choose n j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    omega
  have hsplit : (B + 1) ^ n =
      (∑ j ∈ Finset.range k, Nat.choose n j * B ^ j) +
        Nat.choose n k * B ^ k +
        B ^ (k + 1) * (∑ j ∈ Finset.Ico (k + 1) (n + 1), Nat.choose n j * B ^ (j - (k + 1))) := by
    rw [hpow]
    have h1 : Finset.range (n + 1) = Finset.range (k + 1) ∪ Finset.Ico (k + 1) (n + 1) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (n + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [← mul_assoc, mul_comm (B ^ (k + 1)), mul_assoc, ← pow_add, Nat.add_sub_cancel' hjk]
  have hlow : ∑ j ∈ Finset.range k, Nat.choose n j * B ^ j < B ^ k := by
    cases k with
    | zero => simp
    | succ k' =>
      calc
        ∑ j ∈ Finset.range (k' + 1), Nat.choose n j * B ^ j
            ≤ ∑ j ∈ Finset.range (k' + 1), Nat.choose n j * B ^ k' := by
              refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ?_
              exact Nat.pow_le_pow_right hBpos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        _ = (∑ j ∈ Finset.range (k' + 1), Nat.choose n j) * B ^ k' := by
              rw [Finset.sum_mul]
        _ ≤ (∑ j ∈ Finset.range (n + 1), Nat.choose n j) * B ^ k' := by
              refine Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset ?_)
              intro j hj
              simp only [Finset.mem_range] at hj ⊢
              omega
        _ = 2 ^ n * B ^ k' := by rw [hsum_le]
        _ < B * B ^ k' := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hBpos k')
        _ = B ^ (k' + 1) := by rw [pow_succ']
  have hdiv : (B + 1) ^ n / B ^ k =
      Nat.choose n k +
        B * (∑ j ∈ Finset.Ico (k + 1) (n + 1), Nat.choose n j * B ^ (j - (k + 1))) := by
    rw [hsplit]
    have hBkpos : 0 < B ^ k := pow_pos hBpos k
    have hrew : (∑ j ∈ Finset.range k, Nat.choose n j * B ^ j) +
        Nat.choose n k * B ^ k +
        B ^ (k + 1) *
          (∑ j ∈ Finset.Ico (k + 1) (n + 1), Nat.choose n j * B ^ (j - (k + 1))) =
        (∑ j ∈ Finset.range k, Nat.choose n j * B ^ j) +
          B ^ k * (Nat.choose n k +
            B * (∑ j ∈ Finset.Ico (k + 1) (n + 1), Nat.choose n j * B ^ (j - (k + 1)))) := by
      rw [pow_succ]
      ring
    rw [hrew, Nat.add_mul_div_left _ _ hBkpos, Nat.div_eq_of_lt hlow, zero_add]
  have hB1 : B + 1 = 2 ^ n + 2 := rfl
  rw [← hB1, hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltB]

/-- **Binomial coefficients are Diophantine.** -/
theorem dioph_choose {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.choose (f v) (g v) := by
  have hcore : Dioph {v : Vector3 ℕ 3 |
      (v &1 < v &2 ∧ v &0 = 0) ∨
      (v &2 ≤ v &1 ∧ v &0 = (2 ^ v &1 + 2) ^ v &1 / (2 ^ v &1 + 1) ^ v &2 % (2 ^ v &1 + 1))} := by
    have hpow2 : DiophFn fun v : Vector3 ℕ 3 => 2 ^ v &1 := Dioph.pow_dioph (D.2) (D&1)
    have hnum : DiophFn fun v : Vector3 ℕ 3 => (2 ^ v &1 + 2) ^ v &1 :=
      Dioph.pow_dioph (hpow2 D+ D.2) (D&1)
    have hden : DiophFn fun v : Vector3 ℕ 3 => (2 ^ v &1 + 1) ^ v &2 :=
      Dioph.pow_dioph (hpow2 D+ D.1) (D&2)
    have hquot : DiophFn fun v : Vector3 ℕ 3 =>
        (2 ^ v &1 + 2) ^ v &1 / (2 ^ v &1 + 1) ^ v &2 % (2 ^ v &1 + 1) :=
      (hnum D/ hden) D% (hpow2 D+ D.1)
    exact (D&1 D< D&2 D∧ D&0 D= D.0) D∨ (D&2 D≤ D&1 D∧ D&0 D= hquot)
  refine Dioph.diophFn_comp2 df dg ((Dioph.diophFn_vec _).2 (Dioph.ext hcore fun v => ?_))
  change (v &1 < v &2 ∧ v &0 = 0 ∨
    v &2 ≤ v &1 ∧
      v &0 = (2 ^ v &1 + 2) ^ v &1 / (2 ^ v &1 + 1) ^ v &2 % (2 ^ v &1 + 1)) ↔
    Nat.choose (v &1) (v &2) = v &0
  by_cases hkn : v &2 ≤ v &1
  · have hnot : ¬ v &1 < v &2 := Nat.not_lt.mpr hkn
    simp [hkn, hnot, choose_eq_div_mod hkn, eq_comm]
  · have hlt : v &1 < v &2 := Nat.lt_of_not_ge hkn
    simp [hkn, hlt, Nat.choose_eq_zero_of_lt hlt, eq_comm]

/-- Bitwise masking order `a ≼ b`: every `1`-bit of `a` is also a `1`-bit of `b`. -/
@[expose] def BitLe (a b : ℕ) : Prop :=
  ∀ i : ℕ, a.testBit i = true → b.testBit i = true

/-- Lucas's theorem modulo `2`: `a ≼ b` iff `Nat.choose b a` is odd. -/
theorem bitLe_iff_choose_mod_two (a b : ℕ) : BitLe a b ↔ Nat.choose b a % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set r := max a b + 1
  have ha : a < 2 ^ r := lt_of_le_of_lt (le_max_left a b) (lt_of_lt_of_le (Nat.lt_succ_self _)
    Nat.lt_two_pow_self.le)
  have hb : b < 2 ^ r := lt_of_le_of_lt (le_max_right a b) (lt_of_lt_of_le (Nat.lt_succ_self _)
    Nat.lt_two_pow_self.le)
  have hluc := Choose.choose_modEq_prod_range_choose_nat (p := 2) (n := b) (k := a) hb ha
  change Nat.choose b a % 2 = (∏ i ∈ Finset.range r, Nat.choose (b / 2 ^ i % 2) (a / 2 ^ i % 2)) % 2
    at hluc
  rw [hluc]
  have hbit (n i : ℕ) : n / 2 ^ i % 2 = if n.testBit i then 1 else 0 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    cases h : n / 2 ^ i % 2 with
    | zero => simp
    | succ m =>
      have hlt : n / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
      have hm : m = 0 := by omega
      subst hm
      simp
  have hprod_val : ∀ s : Finset ℕ,
      (∏ i ∈ s, Nat.choose (b / 2 ^ i % 2) (a / 2 ^ i % 2)) =
        if ∀ i ∈ s, a.testBit i = true → b.testBit i = true then 1 else 0 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.prod_insert his, ih, hbit b i, hbit a i]
      by_cases hai : a.testBit i = true <;> by_cases hbi : b.testBit i = true <;>
        by_cases hs : ∀ j ∈ s, a.testBit j = true → b.testBit j = true <;>
        simp [hai, hbi, hs]
  rw [hprod_val]
  constructor
  · intro h
    rw [ite_eq_left (fun i _ hi => h i hi)]
  · intro h i hi
    have hforall : ∀ j ∈ Finset.range r, a.testBit j = true → b.testBit j = true := by
      by_contra hneg
      simp only [hneg, ↓reduceIte] at h
      simp at h
    by_cases hir : i < r
    · exact hforall i (Finset.mem_range.mpr hir) hi
    · exfalso
      have hpow_le : 2 ^ r ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hir)
      have hdiv0 : a / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le ha hpow_le)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0] at hi
      simp at hi

/-- **Bitwise masking `a ≼ b` is Diophantine.** -/
theorem dioph_bitLe {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    Dioph {v | BitLe (f v) (g v)} :=
  Dioph.ext ((dioph_choose dg df D% D.2) D= D.1) fun v =>
    (bitLe_iff_choose_mod_two (f v) (g v)).symm

/-! ### Leading-`1` binary encoding of bitstrings -/

/-- Injective leading-`1` binary encoding of a bitstring as a positive natural number:
`wordToNat w = 2 ^ w.length + ∑_{i < w.length} w[i] * 2^i`. -/
def wordToNat : List Bool → ℕ
  | [] => 1
  | b :: bs => 2 * wordToNat bs + if b then 1 else 0

/-- Lower bound `2 ^ w.length ≤ wordToNat w`. -/
theorem wordToNat_ge (w : List Bool) : 2 ^ w.length ≤ wordToNat w := by
  induction w with
  | nil => simp [wordToNat]
  | cons b bs ih =>
    simp only [wordToNat, List.length_cons, pow_succ']
    omega

/-- Upper bound `wordToNat w < 2 ^ (w.length + 1)`. -/
theorem wordToNat_lt (w : List Bool) : wordToNat w < 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [wordToNat]
  | cons b bs ih =>
    simp only [wordToNat, List.length_cons, pow_succ']
    split_ifs <;> omega

/-- Bit `i` of `wordToNat w` is `w[i]` for `i < w.length`, `true` at `i = w.length`, and `false`
above `w.length`. -/
theorem testBit_wordToNat (w : List Bool) (i : ℕ) :
    (wordToNat w).testBit i = if h : i < w.length then w[i] else decide (i = w.length) := by
  induction w generalizing i with
  | nil =>
    cases i with
    | zero => simp [wordToNat]
    | succ j => simp [wordToNat, Nat.testBit_succ]
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [wordToNat, Nat.testBit_zero]
    | succ j =>
      have hdiv : (2 * wordToNat bs + if b then 1 else 0) / 2 = wordToNat bs := by
        cases b
        · simp
        · simp; omega
      rw [wordToNat, Nat.testBit_succ, hdiv, ih j]
      by_cases hj : j < bs.length
      · simp [hj]
      · simp [hj]

/-- `wordToNat` is injective. -/
theorem wordToNat_injective : Function.Injective wordToNat := by
  intro w₁ w₂ h
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := wordToNat_lt w₁; have h2 := wordToNat_ge w₂
      have hpow : 2 ^ (w₁.length + 1) ≤ 2 ^ w₂.length := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have h1 := wordToNat_lt w₂; have h2 := wordToNat_ge w₁
      have hpow : 2 ^ (w₂.length + 1) ≤ 2 ^ w₁.length := Nat.pow_le_pow_right (by decide) hgt
      omega
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hb := congrArg (fun n => n.testBit i) h
  rw [testBit_wordToNat, testBit_wordToNat] at hb
  simpa [hi₁, hi₂] using hb

/-- Recover the unique bitstring of length `L` from any `N` with `2^L ≤ N < 2^(L+1)`. -/
@[expose] def natToWord (L N : ℕ) : List Bool :=
  List.ofFn fun i : Fin L => N.testBit i.val

/-- `wordToNat` inverts `natToWord` on `[2^L, 2^(L+1))`. -/
theorem wordToNat_natToWord {L N : ℕ} (hlo : 2 ^ L ≤ N) (hhi : N < 2 ^ (L + 1)) :
    wordToNat (natToWord L N) = N := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_wordToNat]
  simp only [natToWord, List.length_ofFn, List.getElem_ofFn]
  by_cases hi : i < L
  · simp [hi]
  · simp only [hi, ↓reduceDIte]
    by_cases heq : i = L
    · subst heq
      have hdiv : N / 2 ^ i = 1 := by
        have hpos : 0 < 2 ^ i := pow_pos (by decide) i
        have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
        exact Nat.le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega)))
          ((Nat.le_div_iff_mul_le hpos).mpr (by omega))
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    · have hgt : L + 1 ≤ i := by omega
      have hdiv : N / 2 ^ i = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) hgt))
      simp [heq, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

/-! ### Base-`2^B` digit arithmetic and bitwise lemmas -/

/-- The `t`-th base-`2^B` digit of `X`. -/
@[expose] def digitAt (B t X : ℕ) : ℕ :=
  X / 2 ^ (t * B) % 2 ^ B

/-- Every base-`2^B` digit is strictly below `2^B`. -/
theorem digitAt_lt (B t X : ℕ) : digitAt B t X < 2 ^ B :=
  Nat.mod_lt _ (pow_pos (by decide) B)

/-- Bit `j` of `digitAt B t X` is bit `t * B + j` of `X` for `j < B`, and `false` otherwise. -/
theorem testBit_digitAt (B t X j : ℕ) :
    (digitAt B t X).testBit j = if j < B then X.testBit (t * B + j) else false := by
  unfold digitAt
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < B
  · simp [hj, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  · simp [hj]

/-- Bit `k` of `X` is bit `k % B` of `digitAt B (k / B) X`. -/
theorem testBit_eq_digitAt_testBit {B : ℕ} (hB : 0 < B) (X k : ℕ) :
    X.testBit k = (digitAt B (k / B) X).testBit (k % B) := by
  rw [testBit_digitAt]
  simp only [Nat.mod_lt k hB, ↓reduceIte, mul_comm, Nat.div_add_mod]

/-- Two natural numbers with identical base-`2^B` digits are equal. -/
theorem eq_of_digitAt_eq {B : ℕ} (hB : 0 < B) {X Y : ℕ}
    (h : ∀ t, digitAt B t X = digitAt B t Y) : X = Y := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_eq_digitAt_testBit hB X k, testBit_eq_digitAt_testBit hB Y k, h (k / B)]

/-- `BitLe X Y` holds iff it holds digitwise in base `2^B`. -/
theorem bitLe_iff_forall_digitAt {B : ℕ} (hB : 0 < B) (X Y : ℕ) :
    BitLe X Y ↔ ∀ t, BitLe (digitAt B t X) (digitAt B t Y) := by
  constructor
  · intro h t j hj
    rw [testBit_digitAt] at hj ⊢
    split_ifs at hj with hjB
    simp [hjB, h (t * B + j) hj]
  · intro h k hk
    rw [testBit_eq_digitAt_testBit hB X k] at hk
    rw [testBit_eq_digitAt_testBit hB Y k]
    exact h (k / B) (k % B) hk

/-- Bitwise masking implies `≤`. -/
theorem le_of_bitLe {a b : ℕ} (h : BitLe a b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hex : ∃ n, a < 2 ^ n ∧ b < 2 ^ n := ⟨max a b + 1,
    lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _ |>.trans_le Nat.lt_two_pow_self.le),
    lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _ |>.trans_le Nat.lt_two_pow_self.le)⟩
  obtain ⟨n, ha, hb⟩ := hex
  have hle : ∀ m a b, a < 2 ^ m → b < 2 ^ m → BitLe a b → a ≤ b := by
    intro m
    induction m with
    | zero => intro a b ha hb _; omega
    | succ m ih =>
      intro a b ha hb hab
      have ha' : a / 2 < 2 ^ m := by rw [pow_succ'] at ha; omega
      have hb' : b / 2 < 2 ^ m := by rw [pow_succ'] at hb; omega
      have hdiv : BitLe (a / 2) (b / 2) := fun i hi => by
        have := hab (i + 1)
        simpa [Nat.testBit_succ] using this (by simpa [Nat.testBit_succ] using hi)
      have hd := ih (a / 2) (b / 2) ha' hb' hdiv
      have h0 := hab 0
      simp only [Nat.testBit_zero, decide_eq_true_eq] at h0
      omega
  exact absurd (hle n a b ha hb h) (not_le.mpr hlt)

/-- Reflexivity of `BitLe`. -/
theorem bitLe_refl (a : ℕ) : BitLe a a := fun _ h => h

/-- Transitivity of `BitLe`. -/
theorem bitLe_trans {a b c : ℕ} (h1 : BitLe a b) (h2 : BitLe b c) : BitLe a c :=
  fun i hi => h2 i (h1 i hi)

/-- `0` is bitwise below every natural number. -/
theorem bitLe_zero_left (b : ℕ) : BitLe 0 b := by intro i hi; simp at hi

/-- Only `0` is bitwise below `0`. -/
theorem bitLe_zero_right {a : ℕ} (h : BitLe a 0) : a = 0 :=
  Nat.eq_zero_of_le_zero (le_of_bitLe h)

/-- A natural number is bitwise below `2^p` iff it is `0` or `2^p`. -/
theorem bitLe_two_pow_iff (a p : ℕ) : BitLe a (2 ^ p) ↔ a = 0 ∨ a = 2 ^ p := by
  constructor
  · intro h
    by_cases hp : a.testBit p = true
    · right
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_two_pow]
      by_cases hi : i = p
      · subst hi; simp [hp]
      · simp only [Ne.symm hi, decide_false]
        by_contra hne
        have htrue : a.testBit i = true := by cases ha : a.testBit i <;> simp_all
        have := h i htrue
        rw [Nat.testBit_two_pow] at this
        simp [Ne.symm hi] at this
    · left
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.zero_testBit]
      by_contra hne
      have htrue : a.testBit i = true := by cases ha : a.testBit i <;> simp_all
      have := h i htrue
      rw [Nat.testBit_two_pow] at this
      have hip : p = i := by simpa using this
      subst hip
      exact hp htrue
  · rintro (rfl | rfl)
    · exact bitLe_zero_left _
    · exact bitLe_refl _

/-- Disjoint binary addition computes bitwise OR with zero carries. -/
theorem testBit_add_of_disjoint {a b : ℕ}
    (h : ∀ i, ¬ (a.testBit i = true ∧ b.testBit i = true)) (i : ℕ) :
    (a + b).testBit i = (a.testBit i || b.testBit i) := by
  have haux : ∀ m a b, a < 2 ^ m → b < 2 ^ m →
      (∀ i, ¬ (a.testBit i = true ∧ b.testBit i = true)) →
      ∀ i, (a + b).testBit i = (a.testBit i || b.testBit i) := by
    intro m
    induction m with
    | zero =>
      intro a b ha hb _ i
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      simp [ha0, hb0]
    | succ m ih =>
      intro a b ha hb hdisj i
      have h0 : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
        have := hdisj 0; simpa [Nat.testBit_zero] using this
      have hdiv_add : (a + b) / 2 = a / 2 + b / 2 := by omega
      have hdisj' : ∀ j, ¬ ((a / 2).testBit j = true ∧ (b / 2).testBit j = true) := fun j => by
        have := hdisj (j + 1); simpa [Nat.testBit_succ] using this
      cases i with
      | zero =>
        simp only [Nat.testBit_zero]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all <;> omega
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv_add]
        exact ih (a / 2) (b / 2) (by rw [pow_succ'] at ha; omega)
          (by rw [pow_succ'] at hb; omega) hdisj' j
  exact haux (max a b + 1) a b
    (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _ |>.trans_le Nat.lt_two_pow_self.le))
    (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _ |>.trans_le Nat.lt_two_pow_self.le))
    h i

/-- Borrow-free subtraction when `BitLe a b`. -/
theorem testBit_sub_of_bitLe {a b : ℕ} (h : BitLe a b) (i : ℕ) :
    (b - a).testBit i = (b.testBit i && !(a.testBit i)) := by
  have haux : ∀ m a b, a < 2 ^ m → b < 2 ^ m → BitLe a b →
      ∀ i, (b - a).testBit i = (b.testBit i && !(a.testBit i)) := by
    intro m
    induction m with
    | zero =>
      intro a b ha hb _ i
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      simp [ha0, hb0]
    | succ m ih =>
      intro a b ha hb hab i
      have h0 : a % 2 = 1 → b % 2 = 1 := by
        have := hab 0; simpa [Nat.testBit_zero] using this
      have hle : a ≤ b := le_of_bitLe hab
      have hdiv_sub : (b - a) / 2 = b / 2 - a / 2 := by omega
      have hab' : BitLe (a / 2) (b / 2) := fun j hj => by
        have := hab (j + 1)
        simpa [Nat.testBit_succ] using this (by simpa [Nat.testBit_succ] using hj)
      cases i with
      | zero =>
        simp only [Nat.testBit_zero]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2
        · simp [show (b - a) % 2 = 0 by omega, ha2, hb2]
        · simp [show (b - a) % 2 = 1 by omega, ha2, hb2]
        · exact absurd (h0 ha2) (by omega)
        · simp [show (b - a) % 2 = 0 by omega, ha2, hb2]
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv_sub]
        exact ih (a / 2) (b / 2) (by rw [pow_succ'] at ha; omega)
          (by rw [pow_succ'] at hb; omega) hab' j
  exact haux (max a b + 1) a b
    (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _ |>.trans_le Nat.lt_two_pow_self.le))
    (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _ |>.trans_le Nat.lt_two_pow_self.le))
    h i

/-- `BitLe a (U - b)` characterizes `BitLe a U` together with bit-disjointness of `a` and `b`. -/
theorem bitLe_sub_iff {a b U : ℕ} (hb : BitLe b U) :
    BitLe a (U - b) ↔ BitLe a U ∧ ∀ i, ¬ (a.testBit i = true ∧ b.testBit i = true) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i ⟨ha, hb'⟩ => ?_⟩
    · have := h i hi; rw [testBit_sub_of_bitLe hb] at this
      exact (Bool.and_eq_true _ _ |>.mp this).1
    · have := h i ha; rw [testBit_sub_of_bitLe hb, hb'] at this; simp at this
  · rintro ⟨haU, hdisj⟩ i hi
    rw [testBit_sub_of_bitLe hb, haU i hi]
    cases hbi : b.testBit i
    · rfl
    · exact absurd ⟨hi, hbi⟩ (hdisj i)

private theorem nat_mod_mul (n P M : ℕ) : n % (P * M) = n % P + P * (n / P % M) := by
  have h1 := (Nat.mod_add_div n P).symm
  have h2 := (Nat.mod_add_div (n / P) M).symm
  have h3 : n = (n % P + P * (n / P % M)) + (P * M) * (n / P / M) := by
    calc n = n % P + P * (n / P) := h1
      _ = n % P + P * (n / P % M + M * (n / P / M)) := by rw [← h2]
      _ = (n % P + P * (n / P % M)) + (P * M) * (n / P / M) := by ring
  by_cases hP : P = 0
  · subst hP; simp
  by_cases hM : M = 0
  · subst hM; simp [Nat.mod_add_div]
  have hlt : n % P + P * (n / P % M) < P * M := by
    have hltP : n % P < P := Nat.mod_lt _ (Nat.pos_of_ne_zero hP)
    have hltM : n / P % M < M := Nat.mod_lt _ (Nat.pos_of_ne_zero hM)
    have hle : n / P % M + 1 ≤ M := hltM
    nlinarith [Nat.mul_le_mul_left P hle]
  conv_lhs => rw [h3]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Carry-free base-`2^B` addition up to block `t`. -/
theorem mod_and_digitAt_add_of_noCarry {B t X Y : ℕ}
    (h : ∀ j ≤ t, digitAt B j X + digitAt B j Y < 2 ^ B) :
    (X + Y) % 2 ^ ((t + 1) * B) = X % 2 ^ ((t + 1) * B) + Y % 2 ^ ((t + 1) * B) ∧
      digitAt B t (X + Y) = digitAt B t X + digitAt B t Y := by
  induction t with
  | zero =>
    have h0 := h 0 le_rfl
    simp only [digitAt, zero_mul, pow_zero, Nat.div_one] at h0 ⊢
    rw [zero_add, one_mul]
    have hmod : (X + Y) % 2 ^ B = X % 2 ^ B + Y % 2 ^ B := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
    exact ⟨hmod, hmod⟩
  | succ t ih =>
    obtain ⟨hprev, _⟩ := ih fun j hj => h j (Nat.le_succ_of_le hj)
    set M := 2 ^ B
    set P := 2 ^ ((t + 1) * B)
    have hMpos : 0 < M := pow_pos (by decide) B
    have hPpos : 0 < P := pow_pos (by decide) _
    have hPM : 2 ^ ((t + 2) * B) = P * M := by
      dsimp only [P, M]; rw [← pow_add, show (t + 1) * B + B = (t + 2) * B by ring]
    have hrem : X % P + Y % P < P := by rw [← hprev]; exact Nat.mod_lt _ hPpos
    have hdiv : (X + Y) / P = X / P + Y / P := by
      have hX : X = X % P + P * (X / P) := (Nat.mod_add_div X P).symm
      have hY : Y = Y % P + P * (Y / P) := (Nat.mod_add_div Y P).symm
      have hsum : X + Y = (X % P + Y % P) + P * (X / P + Y / P) := by linarith
      rw [hsum, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hrem, zero_add]
    have hdig : digitAt B (t + 1) (X + Y) = digitAt B (t + 1) X + digitAt B (t + 1) Y := by
      have h1 : X / P % M + Y / P % M < M := h (t + 1) le_rfl
      unfold digitAt
      change (X + Y) / P % M = X / P % M + Y / P % M
      rw [hdiv, Nat.add_mod, Nat.mod_eq_of_lt h1]
    refine ⟨?_, hdig⟩
    rw [hPM, nat_mod_mul, nat_mod_mul, nat_mod_mul]
    have hdig' : (X + Y) / P % M = X / P % M + Y / P % M := hdig
    rw [hprev, hdig']
    ring

/-- Carry-free base-`2^B` finite sum up to block `t`. -/
theorem digitAt_sum_of_noCarry {ι : Type*} (s : Finset ι) (f : ι → ℕ) {B t : ℕ}
    (h : ∀ j ≤ t, ∑ i ∈ s, digitAt B j (f i) < 2 ^ B) :
    digitAt B t (∑ i ∈ s, f i) = ∑ i ∈ s, digitAt B t (f i) := by
  classical
  induction s using Finset.induction generalizing t with
  | empty => simp [digitAt]
  | insert a s has ih =>
    have hs : ∀ j ≤ t, ∑ i ∈ s, digitAt B j (f i) < 2 ^ B := fun j hj => by
      have h1 := h j hj; rw [Finset.sum_insert has] at h1; omega
    have hpair : ∀ j ≤ t, digitAt B j (f a) + digitAt B j (∑ i ∈ s, f i) < 2 ^ B := fun j hj => by
      rw [ih (t := j) fun j' hj' => hs j' (hj'.trans hj)]
      have h1 := h j hj; rwa [Finset.sum_insert has] at h1
    rw [Finset.sum_insert has, (mod_and_digitAt_add_of_noCarry hpair).2,
      ih hs, Finset.sum_insert has]

/-! ### Packing digits into base `2^B` -/

/-- Pack `d 0, d 1, ..., d (T - 1)` into base `2^B`: `∑_{t < T} d t * 2^(t * B)`. -/
@[expose] def packDigits (B T : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, d t * 2 ^ (t * B)

/-- Step recurrence for `packDigits`. -/
theorem packDigits_succ (B T : ℕ) (d : ℕ → ℕ) :
    packDigits B (T + 1) d = packDigits B T d + d T * 2 ^ (T * B) := by
  unfold packDigits; rw [Finset.sum_range_succ]

/-- Upper bound for `packDigits`. -/
theorem packDigits_lt {B T : ℕ} {d : ℕ → ℕ} (hd : ∀ t < T, d t < 2 ^ B) :
    packDigits B T d < 2 ^ (T * B) := by
  induction T with
  | zero => simp [packDigits]
  | succ T ih =>
    unfold packDigits at ih ⊢
    rw [Finset.sum_range_succ]
    have h1 := ih fun t ht => hd t (Nat.lt_succ_of_lt ht)
    have h2 := hd T (Nat.lt_succ_self T)
    have hpow : 2 ^ ((T + 1) * B) = 2 ^ B * 2 ^ (T * B) := by
      rw [← pow_add, show B + T * B = (T + 1) * B by ring]
    rw [hpow]
    have hle : d T + 1 ≤ 2 ^ B := h2
    nlinarith [Nat.mul_le_mul_right (2 ^ (T * B)) hle]

/-- Extracting the `t`-th base-`2^B` digit of `packDigits B T d` recovers `d t` for `t < T`. -/
theorem digitAt_packDigits {B T : ℕ} {d : ℕ → ℕ} (hd : ∀ t < T, d t < 2 ^ B) (t : ℕ) :
    digitAt B t (packDigits B T d) = if t < T then d t else 0 := by
  unfold digitAt
  by_cases ht : t < T
  · simp only [ht, ↓reduceIte]
    have hsplit : packDigits B T d =
        packDigits B t d + d t * 2 ^ (t * B) +
          2 ^ ((t + 1) * B) *
            (∑ j ∈ Finset.Ico (t + 1) T, d j * 2 ^ ((j - (t + 1)) * B)) := by
      unfold packDigits
      have hu : Finset.range T = Finset.range (t + 1) ∪ Finset.Ico (t + 1) T := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (t + 1)) (Finset.Ico (t + 1) T) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
      rw [hu, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjt : t + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [← mul_assoc, mul_comm (2 ^ ((t + 1) * B)), mul_assoc, ← pow_add,
        ← Nat.add_mul, Nat.add_sub_cancel' hjt]
    have hlow : packDigits B t d < 2 ^ (t * B) :=
      packDigits_lt fun j hj => hd j (hj.trans ht)
    have hPpos : 0 < 2 ^ (t * B) := pow_pos (by decide) _
    have hrew : packDigits B T d =
        packDigits B t d + 2 ^ (t * B) *
          (d t + 2 ^ B * ∑ j ∈ Finset.Ico (t + 1) T, d j * 2 ^ ((j - (t + 1)) * B)) := by
      rw [hsplit, show 2 ^ ((t + 1) * B) = 2 ^ (t * B) * 2 ^ B by
        rw [← pow_add, show t * B + B = (t + 1) * B by ring]]
      ring
    rw [hrew, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hlow, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd t ht)]
  · simp only [ht, ↓reduceIte]
    have hlt : packDigits B T d < 2 ^ (t * B) :=
      lt_of_lt_of_le (packDigits_lt hd)
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B (Nat.le_of_not_lt ht)))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

/-- Multiplying by `2^B` shifts base-`2^B` digits upward by `1`. -/
theorem digitAt_mul_two_pow (B t X : ℕ) :
    digitAt B t (2 ^ B * X) = if t = 0 then 0 else digitAt B (t - 1) X := by
  unfold digitAt
  cases t with
  | zero => simp
  | succ t' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpow : 2 ^ ((t' + 1) * B) = 2 ^ B * 2 ^ (t' * B) := by
      rw [← pow_add, show B + t' * B = (t' + 1) * B by ring]
    rw [hpow, Nat.mul_div_mul_left _ _ (pow_pos (by decide) B)]

/-- Base-`2^B` digits of `c0 + 2^B * Y` when `c0 < 2^B`. -/
theorem digitAt_const_add_shift {B c0 Y : ℕ} (hc0 : c0 < 2 ^ B) (t : ℕ) :
    digitAt B t (c0 + 2 ^ B * Y) = if t = 0 then c0 else digitAt B (t - 1) Y := by
  have hc_dig (j : ℕ) : digitAt B j c0 = if j = 0 then c0 else 0 := by
    cases j with
    | zero => unfold digitAt; simp [Nat.mod_eq_of_lt hc0]
    | succ j' =>
      by_cases hB : B = 0
      · subst hB
        have hc : c0 = 0 := by omega
        subst hc
        simp [digitAt]
      · unfold digitAt
        have hlt : c0 < 2 ^ ((j' + 1) * B) :=
          lt_of_lt_of_le hc0 (Nat.pow_le_pow_right (by decide) (by nlinarith))
        rw [Nat.div_eq_of_lt hlt]; simp
  have hnc : ∀ j ≤ t, digitAt B j c0 + digitAt B j (2 ^ B * Y) < 2 ^ B := fun j _ => by
    rw [hc_dig j, digitAt_mul_two_pow]
    cases j with
    | zero => simpa using hc0
    | succ j' => simpa using digitAt_lt B j' Y
  rw [(mod_and_digitAt_add_of_noCarry hnc).2, hc_dig t, digitAt_mul_two_pow]
  cases t <;> simp

/-- Base-`2^B` digits of the geometric sum `((2^B)^T - 1) / (2^B - 1)`. -/
theorem digitAt_geomSum {B T : ℕ} (hB : 0 < B) (t : ℕ) :
    digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1)) = if t < T then 1 else 0 := by
  have hMgt : 1 < 2 ^ B := Nat.one_lt_two_pow (Nat.ne_of_gt hB)
  have hpack : packDigits B T (fun _ => 1) * (2 ^ B - 1) = (2 ^ B) ^ T - 1 := by
    induction T with
    | zero => simp [packDigits]
    | succ T ih =>
      unfold packDigits at ih ⊢
      rw [Finset.sum_range_succ, add_mul, ih, one_mul, mul_tsub, mul_one]
      have h1 : 1 ≤ (2 ^ B) ^ T := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ^ (T * B) = (2 ^ B) ^ T := by rw [← pow_mul, mul_comm]
      have h3 : (2 ^ B) ^ T * 2 ^ B = (2 ^ B) ^ (T + 1) := by rw [pow_succ]
      rw [h2, h3]
      have hle : (2 ^ B) ^ T ≤ (2 ^ B) ^ (T + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ T)
      omega
  have heq : ((2 ^ B) ^ T - 1) / (2 ^ B - 1) = packDigits B T (fun _ => 1) := by
    rw [← hpack, Nat.mul_div_cancel _ (by omega)]
  rw [heq, digitAt_packDigits fun _ _ => hMgt]

/-- Base-`2^B` digits of `geomSum * c` for `c < 2^B`. -/
theorem digitAt_mul_geom {B T c : ℕ} (hB : 0 < B) (hc : c < 2 ^ B) (t : ℕ) :
    digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * c) = if t < T then c else 0 := by
  have hMgt : 1 < 2 ^ B := Nat.one_lt_two_pow (Nat.ne_of_gt hB)
  have hpack : ((2 ^ B) ^ T - 1) / (2 ^ B - 1) = packDigits B T (fun _ => 1) := by
    apply eq_of_digitAt_eq hB
    intro j
    rw [digitAt_geomSum hB, digitAt_packDigits fun _ _ => hMgt]
  rw [hpack]
  have hmul : packDigits B T (fun _ => 1) * c = packDigits B T (fun _ => c) := by
    unfold packDigits
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmul, digitAt_packDigits fun _ _ => hc]

/-- Base-`2^B` digits of `E * (2^B - 1)` when `E` has `0/1` digits. -/
theorem digitAt_mul_mask {B E : ℕ} (hB : 0 < B)
    (hE : ∀ t, digitAt B t E = 0 ∨ digitAt B t E = 1) (t : ℕ) :
    digitAt B t (E * (2 ^ B - 1)) = if digitAt B t E = 1 then 2 ^ B - 1 else 0 := by
  have hex : ∃ T, E < 2 ^ (T * B) := ⟨E + 1,
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by nlinarith))⟩
  obtain ⟨T, hT⟩ := hex
  have hEeq : E = packDigits B T (fun j => digitAt B j E) := by
    apply eq_of_digitAt_eq hB
    intro j
    rw [digitAt_packDigits fun j' _ => digitAt_lt B j' E]
    split_ifs with hj
    · rfl
    · unfold digitAt
      have hlt : E < 2 ^ (j * B) := lt_of_lt_of_le hT
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B (Nat.le_of_not_lt hj)))
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
  have hmul : E * (2 ^ B - 1) = packDigits B T (fun j => digitAt B j E * (2 ^ B - 1)) := by
    conv_lhs => rw [hEeq]
    unfold packDigits
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmul, digitAt_packDigits]
  · by_cases ht : t < T
    · simp only [ht, ↓reduceIte]
      rcases hE t with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp only [ht, ↓reduceIte]
      have h0 : digitAt B t E = 0 := by
        unfold digitAt
        have hlt : E < 2 ^ (t * B) := lt_of_lt_of_le hT
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B (Nat.le_of_not_lt ht)))
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
      simp [h0]
  · intro j _
    rcases hE j with h0 | h1
    · rw [h0, zero_mul]; exact pow_pos (by decide) B
    · rw [h1, one_mul]; exact Nat.sub_lt (pow_pos (by decide) B) Nat.zero_lt_one

/-- Base-`2^B` digits of `(2^B)^T - 1`. -/
theorem digitAt_two_pow_sub_one_mul {B T : ℕ} (hB : 0 < B) (t : ℕ) :
    digitAt B t ((2 ^ B) ^ T - 1) = if t < T then 2 ^ B - 1 else 0 := by
  have hMgt : 1 < 2 ^ B := Nat.one_lt_two_pow (Nat.ne_of_gt hB)
  have hrew : (2 ^ B) ^ T - 1 = ((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 ^ B - 1) := by
    have hpack : packDigits B T (fun _ => 1) * (2 ^ B - 1) = (2 ^ B) ^ T - 1 := by
      induction T with
      | zero => simp [packDigits]
      | succ T ih =>
        unfold packDigits at ih ⊢
        rw [Finset.sum_range_succ, add_mul, ih, one_mul, mul_tsub, mul_one]
        have h1 : 1 ≤ (2 ^ B) ^ T := Nat.one_le_pow _ _ (by omega)
        have h2 : 2 ^ (T * B) = (2 ^ B) ^ T := by rw [← pow_mul, mul_comm]
        have h3 : (2 ^ B) ^ T * 2 ^ B = (2 ^ B) ^ (T + 1) := by rw [pow_succ]
        rw [h2, h3]
        have hle : (2 ^ B) ^ T ≤ (2 ^ B) ^ (T + 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ T)
        omega
    rw [← hpack, Nat.mul_div_cancel _ (by omega)]
  rw [hrew, digitAt_mul_geom hB (Nat.sub_lt (pow_pos (by decide) B) Nat.zero_lt_one)]

/-- Base-`2^B` digits of `(2^B)^T * (2^B - 1)`. -/
theorem digitAt_lastMask {B T : ℕ} (_hB : 0 < B) (t : ℕ) :
    digitAt B t ((2 ^ B) ^ T * (2 ^ B - 1)) = if t = T then 2 ^ B - 1 else 0 := by
  have h1 : (2 ^ B) ^ T * (2 ^ B - 1) =
      packDigits B (T + 1) (fun j => if j = T then 2 ^ B - 1 else 0) := by
    unfold packDigits
    rw [Finset.sum_range_succ]
    have hzero : ∑ j ∈ Finset.range T, (if j = T then 2 ^ B - 1 else 0) * 2 ^ (j * B) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [Nat.ne_of_lt (Finset.mem_range.mp hj)]
    rw [hzero, zero_add]
    simp only [↓reduceIte]
    rw [mul_comm ((2 ^ B) ^ T), ← pow_mul, mul_comm B T]
  rw [h1, digitAt_packDigits]
  · by_cases ht : t = T
    · subst ht; simp
    · simp [ht]
  · intro j _
    split_ifs
    · exact Nat.sub_lt (pow_pos (by decide) B) Nat.zero_lt_one
    · exact pow_pos (by decide) B

/-- Base-`2^B` digits of `(2^B)^T`. -/
theorem digitAt_pow_base {B T : ℕ} (hB : 0 < B) (t : ℕ) :
    digitAt B t ((2 ^ B) ^ T) = if t = T then 1 else 0 := by
  have hMgt : 1 < 2 ^ B := Nat.one_lt_two_pow (Nat.ne_of_gt hB)
  have h1 : (2 ^ B) ^ T = packDigits B (T + 1) (fun j => if j = T then 1 else 0) := by
    unfold packDigits
    rw [Finset.sum_range_succ]
    have hzero : ∑ j ∈ Finset.range T, (if j = T then 1 else 0) * 2 ^ (j * B) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [Nat.ne_of_lt (Finset.mem_range.mp hj)]
    rw [hzero, zero_add]
    simp only [↓reduceIte, one_mul]
    rw [← pow_mul, mul_comm]
  rw [h1, digitAt_packDigits]
  · by_cases ht : t = T
    · subst ht; simp
    · simp [ht]
  · intro j _; split_ifs <;> omega

/-- Base-`2^B` borrow-free digit subtraction when `BitLe X Y`. -/
theorem digitAt_sub_of_bitLe {B : ℕ} (hB : 0 < B) {X Y : ℕ} (h : BitLe X Y) (t : ℕ) :
    digitAt B t (Y - X) = digitAt B t Y - digitAt B t X := by
  have hdig : BitLe (digitAt B t X) (digitAt B t Y) :=
    (bitLe_iff_forall_digitAt hB X Y).mp h t
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_digitAt, testBit_sub_of_bitLe hdig, testBit_digitAt, testBit_digitAt]
  by_cases hj : j < B
  · simp [hj, testBit_sub_of_bitLe h]
  · simp [hj]

/-- Splitting a `(T + 1)`-block number into blocks `0 .. T - 1` and block `T`. -/
theorem digitAt_of_split {B T X Xprev Xlast : ℕ} (hB : 0 < B)
    (hsum : X = Xprev + Xlast)
    (hprev : BitLe Xprev ((2 ^ B) ^ T - 1))
    (hlast : BitLe Xlast ((2 ^ B) ^ T * (2 ^ B - 1))) :
    (∀ t < T, digitAt B t Xprev = digitAt B t X ∧ digitAt B t Xlast = 0) ∧
    (∀ t ≥ T, digitAt B t Xprev = 0) ∧
    digitAt B T Xlast = digitAt B T X := by
  have hp : ∀ t, digitAt B t Xprev ≤ if t < T then 2 ^ B - 1 else 0 := fun t => by
    have := le_of_bitLe ((bitLe_iff_forall_digitAt hB _ _).mp hprev t)
    rwa [digitAt_two_pow_sub_one_mul hB t] at this
  have hl : ∀ t, digitAt B t Xlast ≤ if t = T then 2 ^ B - 1 else 0 := fun t => by
    have := le_of_bitLe ((bitLe_iff_forall_digitAt hB _ _).mp hlast t)
    rwa [digitAt_lastMask hB t] at this
  have hnc : ∀ j, digitAt B j Xprev + digitAt B j Xlast < 2 ^ B := fun j => by
    have h1 := hp j; have h2 := hl j; have hpos : 0 < 2 ^ B := pow_pos (by decide) B
    split_ifs at h1 h2 <;> omega
  have hadd : ∀ t, digitAt B t X = digitAt B t Xprev + digitAt B t Xlast := fun t => by
    rw [hsum]; exact (mod_and_digitAt_add_of_noCarry (fun j _ => hnc j)).2
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have h2 : digitAt B t Xlast = 0 := by
      have := hl t; simp only [show t ≠ T by omega, ↓reduceIte] at this; omega
    have h1 := hadd t; omega
  · have := hp t; simp only [show ¬ t < T by omega, ↓reduceIte] at this; omega
  · have h1 : digitAt B T Xprev = 0 := by
      have := hp T; simp only [lt_irrefl, ↓reduceIte] at this; omega
    have h2 := hadd T; omega

/-- Base-`2^B` digits of the low-bit mask `G * (2^(B - 2) - 1)`. -/
theorem digitAt_uhalf {B T : ℕ} (hB : 2 ≤ B) (t : ℕ) :
    digitAt B t ((((2 ^ B) ^ T - 1) / (2 ^ B - 1) + (2 ^ B) ^ T) * (2 ^ (B - 2) - 1)) =
      if t < T + 1 then 2 ^ (B - 2) - 1 else 0 := by
  have hBpos : 0 < B := by omega
  have hMgt : 1 < 2 ^ B := Nat.one_lt_two_pow (by omega)
  have hGeq : ((2 ^ B) ^ T - 1) / (2 ^ B - 1) + (2 ^ B) ^ T =
      ((2 ^ B) ^ (T + 1) - 1) / (2 ^ B - 1) := by
    apply eq_of_digitAt_eq hBpos
    intro j
    have hnc : ∀ i, digitAt B i (((2 ^ B) ^ T - 1) / (2 ^ B - 1)) +
        digitAt B i ((2 ^ B) ^ T) < 2 ^ B := fun i => by
      rw [digitAt_geomSum hBpos, digitAt_pow_base hBpos]; split_ifs <;> omega
    rw [(mod_and_digitAt_add_of_noCarry fun i _ => hnc i).2,
      digitAt_geomSum hBpos, digitAt_pow_base hBpos, digitAt_geomSum hBpos]
    split_ifs <;> omega
  have hlt_pow : 2 ^ (B - 2) - 1 < 2 ^ B := by
    have h1 : 2 ^ (B - 2) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 0 < 2 ^ (B - 2) := pow_pos (by decide) _
    omega
  rw [hGeq, digitAt_mul_geom hBpos hlt_pow]

/-- Doubling a number masked by `G * (2^(B - 2) - 1)` is carry-free across blocks. -/
theorem digitAt_two_mul_of_bitLe_uhalf {B T X : ℕ} (hB : 2 ≤ B)
    (hX : BitLe X ((((2 ^ B) ^ T - 1) / (2 ^ B - 1) + (2 ^ B) ^ T) * (2 ^ (B - 2) - 1))) :
    (∀ t, digitAt B t X < 2 ^ (B - 2)) ∧ ∀ t, digitAt B t (2 * X) = 2 * digitAt B t X := by
  have hBpos : 0 < B := by omega
  have hdig : ∀ t, digitAt B t X < 2 ^ (B - 2) := fun t => by
    have hle := le_of_bitLe ((bitLe_iff_forall_digitAt hBpos _ _).mp hX t)
    rw [digitAt_uhalf hB] at hle
    have hpos : 0 < 2 ^ (B - 2) := pow_pos (by decide) _
    split_ifs at hle <;> omega
  refine ⟨hdig, fun t => ?_⟩
  have hnc : ∀ j ≤ t, digitAt B j X + digitAt B j X < 2 ^ B := fun j _ => by
    have hj := hdig j
    have h4 : 4 * 2 ^ (B - 2) = 2 ^ B := by
      have : 4 = 2 ^ 2 := rfl
      rw [this, ← pow_add, show 2 + (B - 2) = B by omega]
    omega
  have := (mod_and_digitAt_add_of_noCarry hnc).2
  simpa [two_mul] using this

/-- Three-way one-hot partition of `2^p`. -/
theorem one_hot_three_partition {p a b c : ℕ}
    (ha : BitLe a (2 ^ p)) (hb : BitLe b (2 ^ p)) (hc : BitLe c (2 ^ p))
    (hsum : a + b + c = 2 ^ p) :
    (a = 2 ^ p ∧ b = 0 ∧ c = 0) ∨
    (a = 0 ∧ b = 2 ^ p ∧ c = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 2 ^ p) := by
  have hpos : 0 < 2 ^ p := pow_pos (by decide) p
  rcases (bitLe_two_pow_iff a p).mp ha with rfl | rfl <;>
    rcases (bitLe_two_pow_iff b p).mp hb with rfl | rfl <;>
    rcases (bitLe_two_pow_iff c p).mp hc with rfl | rfl <;>
    omega

/-- Five-way one-hot partition of `2^p`. -/
theorem one_hot_five_partition {p a b c d e : ℕ}
    (ha : BitLe a (2 ^ p)) (hb : BitLe b (2 ^ p)) (hc : BitLe c (2 ^ p))
    (hd : BitLe d (2 ^ p)) (he : BitLe e (2 ^ p))
    (hsum : a + b + c + d + e = 2 ^ p) :
    (a = 2 ^ p ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
    (a = 0 ∧ b = 2 ^ p ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 2 ^ p ∧ d = 0 ∧ e = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 2 ^ p ∧ e = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 2 ^ p) := by
  have hpos : 0 < 2 ^ p := pow_pos (by decide) p
  rcases (bitLe_two_pow_iff a p).mp ha with rfl | rfl <;>
    rcases (bitLe_two_pow_iff b p).mp hb with rfl | rfl <;>
    rcases (bitLe_two_pow_iff c p).mp hc with rfl | rfl <;>
    rcases (bitLe_two_pow_iff d p).mp hd with rfl | rfl <;>
    rcases (bitLe_two_pow_iff e p).mp he with rfl | rfl <;>
    omega

/-- A positive mask below `if P then 2^B - 1 else 0` forces `P`. -/
theorem bitLe_mask_pos {B x : ℕ} {P : Prop} [Decidable P]
    (h : BitLe x (if P then 2 ^ B - 1 else 0)) (hx : 0 < x) : P := by
  by_contra hnot
  simp only [hnot, ↓reduceIte] at h
  have := bitLe_zero_right h
  omega

/-- Bitmask of positions `j < B` satisfying `P j`. -/
def cellMask (B : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ∑ j ∈ Finset.range B, if P j then 2 ^ j else 0

/-- `cellMask B P < 2^B`. -/
theorem cellMask_lt (B : ℕ) (P : ℕ → Prop) [DecidablePred P] : cellMask B P < 2 ^ B := by
  induction B with
  | zero => simp [cellMask]
  | succ B ih =>
    unfold cellMask at ih ⊢
    rw [Finset.sum_range_succ, pow_succ']
    split_ifs <;> omega

/-- Bit `j` of `cellMask B P` is `decide (P j)` for `j < B` and `false` otherwise. -/
theorem testBit_cellMask (B : ℕ) (P : ℕ → Prop) [DecidablePred P] (j : ℕ) :
    (cellMask B P).testBit j = if j < B then decide (P j) else false := by
  induction B generalizing j with
  | zero => simp [cellMask]
  | succ B ih =>
    unfold cellMask at ih ⊢
    rw [Finset.sum_range_succ]
    have hdisj : ∀ i, ¬ ((∑ k ∈ Finset.range B, if P k then 2 ^ k else 0).testBit i = true ∧
        (if P B then 2 ^ B else 0).testBit i = true) := by
      intro i ⟨h1, h2⟩
      split_ifs at h2 with hPB
      · rw [Nat.testBit_two_pow] at h2
        have hiB : B = i := by simpa using h2
        subst hiB; rw [ih B] at h1; simp at h1
      · simp at h2
    rw [testBit_add_of_disjoint hdisj, ih j]
    by_cases hj : j < B
    · have hjS : j < B + 1 := by omega
      have h2 : (if P B then 2 ^ B else 0).testBit j = false := by
        split_ifs
        · rw [Nat.testBit_two_pow]; simp [Nat.ne_of_gt hj]
        · exact Nat.zero_testBit j
      simp [hj, hjS, h2]
    · by_cases hjB : j = B
      · subst hjB
        simp only [lt_irrefl, ↓reduceIte, Bool.false_or, Nat.lt_succ_self]
        split_ifs with hPB <;> simp [hPB]
      · have hjS : ¬ j < B + 1 := by omega
        have h2 : (if P B then 2 ^ B else 0).testBit j = false := by
          split_ifs
          · rw [Nat.testBit_two_pow]; simp [Ne.symm hjB]
          · exact Nat.zero_testBit j
        simp [hj, hjS, h2]

/-- Bit-level characterization of the shifted input-tape masks `inp1 = 2 * (N - 2^L)` and
`inp0 = 2 * (2^L - 1) - inp1`. -/
theorem inpMask_props {L N B : ℕ} (hlo : 2 ^ L ≤ N) (hhi : N < 2 ^ (L + 1)) (hB : L + 2 < B) :
    let inp1 := 2 * (N - 2 ^ L)
    let inp0 := 2 * (2 ^ L - 1) - inp1
    inp1 < 2 ^ B ∧ inp0 < 2 ^ B ∧ inp0 + inp1 = 2 * (2 ^ L - 1) ∧
    BitLe (inp0 + inp1) (2 ^ B - 1) ∧
    (∀ j, inp1.testBit j =
      if h : 1 ≤ j ∧ j ≤ L then (natToWord L N)[j - 1]'(by simp [natToWord]; omega) else false) ∧
    (∀ j, inp0.testBit j =
      if h : 1 ≤ j ∧ j ≤ L then !(natToWord L N)[j - 1]'(by simp [natToWord]; omega)
      else false) := by
  intro inp1 inp0
  have h1le : inp1 ≤ 2 * (2 ^ L - 1) := by
    have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
    omega
  have hpowB : 2 * (2 ^ L - 1) < 2 ^ B := by
    have h1 : 2 ^ (L + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
    have h3 : 0 < 2 ^ L := pow_pos (by decide) L
    omega
  have hbit_sub : ∀ k, (N - 2 ^ L).testBit k = if k < L then N.testBit k else false := by
    intro k
    have h2Lle : BitLe (2 ^ L) N := by
      intro i hi
      rw [Nat.testBit_two_pow] at hi
      have hiL : L = i := by simpa using hi
      subst hiL
      have hdiv : N / 2 ^ L = 1 := by
        have hpos : 0 < 2 ^ L := pow_pos (by decide) L
        have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
        exact Nat.le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega)))
          ((Nat.le_div_iff_mul_le hpos).mpr (by omega))
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [testBit_sub_of_bitLe h2Lle, Nat.testBit_two_pow]
    by_cases hk : k < L
    · simp [hk, Nat.ne_of_gt hk]
    · by_cases hkL : k = L
      · subst hkL; simp
      · have hgt : L + 1 ≤ k := by omega
        have hdiv : N / 2 ^ k = 0 :=
          Nat.div_eq_of_lt (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) hgt))
        simp [hk, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  have hbit1 : ∀ j, inp1.testBit j =
      if h : 1 ≤ j ∧ j ≤ L then (natToWord L N)[j - 1]'(by simp [natToWord]; omega)
      else false := by
    intro j
    cases j with
    | zero => simp [inp1]
    | succ j' =>
      have hdiv : (2 * (N - 2 ^ L)) / 2 = N - 2 ^ L := Nat.mul_div_right _ (by decide)
      rw [show inp1 = 2 * (N - 2 ^ L) from rfl, Nat.testBit_succ, hdiv, hbit_sub j']
      by_cases hj : j' < L
      · have h1 : 1 ≤ j' + 1 ∧ j' + 1 ≤ L := by omega
        simp [hj, h1, natToWord]
      · simp [hj]
  have hbit_tot : ∀ j, (2 * (2 ^ L - 1)).testBit j = decide (1 ≤ j ∧ j ≤ L) := by
    intro j
    cases j with
    | zero => simp
    | succ j' =>
      rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide), Nat.testBit_two_pow_sub_one]
      by_cases hj : j' < L <;> simp [hj]
  have hbitLe1 : BitLe inp1 (2 * (2 ^ L - 1)) := by
    intro j hj
    rw [hbit1] at hj
    rw [hbit_tot]
    split_ifs at hj with h
    simp [h]
  have hbit0 : ∀ j, inp0.testBit j =
      if h : 1 ≤ j ∧ j ≤ L then !(natToWord L N)[j - 1]'(by simp [natToWord]; omega)
      else false := by
    intro j
    rw [show inp0 = 2 * (2 ^ L - 1) - inp1 from rfl, testBit_sub_of_bitLe hbitLe1,
      hbit_tot, hbit1]
    by_cases h : 1 ≤ j ∧ j ≤ L <;> simp [h]
  refine ⟨by omega, by omega, by omega, ?_, hbit1, hbit0⟩
  intro j hj
  rw [Nat.sub_add_cancel h1le, hbit_tot] at hj
  rw [Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq] at hj ⊢
  omega

/-- Finite sums of Diophantine functions are Diophantine. -/
theorem diophFn_finset_sum {α ι : Type} (s : Finset ι) (f : ι → (α → ℕ) → ℕ)
    (hf : ∀ i ∈ s, DiophFn (f i)) :
    DiophFn fun v => ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Dioph.const_dioph 0
  | insert a s has ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1 D+ h2
    have heq : (fun v => ∑ i ∈ insert a s, f i v) = fun v => f a v + ∑ i ∈ s, f i v := by
      funext v; rw [Finset.sum_insert has]
    rwa [heq]

/-- Finite conjunctions of Diophantine predicates are Diophantine. -/
theorem dioph_finset_forall {α ι : Type} (s : Finset ι) (P : ι → Set (α → ℕ))
    (hP : ∀ i ∈ s, Dioph (P i)) :
    Dioph {v | ∀ i ∈ s, v ∈ P i} := by
  classical
  induction s using Finset.induction with
  | empty => refine Dioph.ext (Dioph.of_no_dummies Set.univ 0 fun _ => by simp) fun _ => by simp
  | insert a s has ih =>
    have h1 := hP a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hP i (Finset.mem_insert_of_mem hi)
    refine Dioph.ext (h1 D∧ h2) fun _ => by simp

end Papers.arxiv_2502_00680
