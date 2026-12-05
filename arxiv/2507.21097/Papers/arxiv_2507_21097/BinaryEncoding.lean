module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Itzhak Weinberg, "Singularity
   Cipher: A Topology-Driven Cryptographic Scheme Based on Visual Paradox and Klein Bottle
   Illusions", arXiv:2507.21097, https://arxiv.org/abs/2507.21097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Tactic.Ring

/-!
# Fixed-Width Binary Encoding (`toBinary` / `fromBinary`)

This module formalizes the binary conversion stage between the Topological Cipher Layer and the
Paradox Encoding Layer in Abraham Itzhak Weinberg, *Singularity Cipher: A Topology-Driven
Cryptographic Scheme Based on Visual Paradox and Klein Bottle Illusions* (`arXiv:2507.21097`,
Section 4.3 `main.tex:219`, Algorithm 1 `main.tex:253`, and Algorithm 2 `main.tex:282`).

## Main definitions

- `natToBits`, `bitsToNat`: LSB-first fixed-width binary encoding and decoding of natural numbers.
- `minBitWidth`: minimal positive fixed bit width $\max(1, \lceil \log_2 n \rceil)$ for an
  alphabet of size $n$.
- `toBinary`, `fromBinary`: fixed-width binary serialization and partial inverse decoding of
  strings $m \in \mathcal{A}^*$ over a finite alphabet indexed by `e : α ≃ Fin n`.

## Main results

- `bitsToNat_natToBits`, `natToBits_bitsToNat`: exact bijection between `Fin (2 ^ w)` and
  length-`w` bitstrings.
- `fromBinary_toBinary`: round-trip correctness `fromBinary w hw e (toBinary w e m) = some m`
  whenever `0 < w` and `n ≤ 2 ^ w`.
- `fromBinary_eq_some_iff`: complete characterization `fromBinary w hw e bs = some m ↔
  toBinary w e m = bs`.
- `toBinary_injective`: injectivity of binary serialization on $\mathcal{A}^*$.
-/

public section

namespace Papers.arxiv_2507_21097

section NatBinary

/-- Fixed-width LSB-first binary representation of `x : ℕ` using `w` bits. -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, x => decide (x % 2 = 1) :: natToBits w (x / 2)

/-- Inverse evaluation of an LSB-first bit list to a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `natToBits 0 x` is the empty bit list. -/
@[simp]
theorem natToBits_zero (x : ℕ) : natToBits 0 x = [] := by
  rfl

/-- Step equation for `natToBits (w + 1) x`. -/
@[simp]
theorem natToBits_succ (w x : ℕ) :
    natToBits (w + 1) x = decide (x % 2 = 1) :: natToBits w (x / 2) := by
  rfl

/-- `bitsToNat` of the empty bit list is `0`. -/
@[simp]
theorem bitsToNat_nil : bitsToNat [] = 0 := by
  rfl

/-- Step equation for `bitsToNat (b :: bs)`. -/
@[simp]
theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := by
  rfl

/-- `natToBits w x` always has length `w`. -/
@[simp]
theorem natToBits_length (w x : ℕ) : (natToBits w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [ih]

/-- Any bitstring of length `L` decodes to a natural number strictly less than `2 ^ L`. -/
theorem bitsToNat_lt_two_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases b <;> simp [pow_succ] <;> omega

/-- `bitsToNat` is a left inverse to `natToBits w` on numbers `x < 2 ^ w`. -/
theorem bitsToNat_natToBits {w x : ℕ} (hx : x < 2 ^ w) :
    bitsToNat (natToBits w x) = x := by
  induction w generalizing x with
  | zero =>
    simp at hx
    simp [hx]
  | succ w ih =>
    have hdiv : x / 2 < 2 ^ w := by
      rw [pow_succ'] at hx
      omega
    rw [natToBits_succ, bitsToNat_cons, ih hdiv]
    by_cases hodd : x % 2 = 1
    · simp [hodd]
      omega
    · have heven : x % 2 = 0 := by omega
      simp [hodd]
      omega

/-- `natToBits bs.length` is a left inverse to `bitsToNat` on all bit lists `bs`. -/
@[simp]
theorem natToBits_bitsToNat (bs : List Bool) :
    natToBits bs.length (bitsToNat bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [List.length_cons, bitsToNat_cons, Bool.false_eq_true, ↓reduceIte, zero_add,
        natToBits_succ]
      have hdiv : (2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
      simp [hdiv, ih]
    · simp only [List.length_cons, bitsToNat_cons, ↓reduceIte, natToBits_succ]
      have hdiv : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
      simp [hdiv, ih]

/-- Minimal positive bit width sufficient to encode an alphabet of cardinality `n`. -/
def minBitWidth (n : ℕ) : ℕ :=
  max 1 (Nat.clog 2 n)

/-- `minBitWidth n` is always strictly positive. -/
theorem minBitWidth_pos (n : ℕ) : 0 < minBitWidth n := by
  change 0 < max 1 (Nat.clog 2 n)
  omega

/-- An alphabet of cardinality `n` always fits in `2 ^ minBitWidth n` bit patterns. -/
theorem le_two_pow_minBitWidth (n : ℕ) : n ≤ 2 ^ minBitWidth n := by
  have hclog : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hle : Nat.clog 2 n ≤ minBitWidth n := le_max_right 1 (Nat.clog 2 n)
  exact hclog.trans (Nat.pow_le_pow_right (by decide) hle)

end NatBinary

section AlphabetBinary

variable {α : Type*} {n : ℕ}

/-- Fixed-width binary encoding `toBinary` of a string $m \in \mathcal{A}^*$ (`main.tex:253`). -/
def toBinary (w : ℕ) (e : α ≃ Fin n) (m : List α) : List Bool :=
  m.flatMap (fun c ↦ natToBits w (e c).val)

/-- `toBinary` maps the empty string to the empty bitstring. -/
@[simp]
theorem toBinary_nil (w : ℕ) (e : α ≃ Fin n) :
    toBinary w e [] = [] := by
  rfl

/-- `toBinary` concatenates fixed-width symbol bitstrings. -/
@[simp]
theorem toBinary_cons (w : ℕ) (e : α ≃ Fin n) (c : α) (m : List α) :
    toBinary w e (c :: m) = natToBits w (e c).val ++ toBinary w e m := by
  rfl

/-- `toBinary` produces exactly `w * m.length` bits. -/
@[simp]
theorem toBinary_length (w : ℕ) (e : α ≃ Fin n) (m : List α) :
    (toBinary w e m).length = w * m.length := by
  induction m with
  | nil => simp
  | cons c m ih =>
    rw [toBinary_cons, List.length_append, natToBits_length, ih, List.length_cons]
    ring

/-- Fixed-width binary decoding `fromBinary` (`main.tex:282`), returning `none` if the bitstring
length is not a multiple of `w` or any `w`-bit block decodes outside `Fin n`. -/
def fromBinary (w : ℕ) (hw : 0 < w) (e : α ≃ Fin n) (bs : List Bool) : Option (List α) :=
  if bs.isEmpty then
    some []
  else if w ≤ bs.length then
    let x := bitsToNat (bs.take w)
    if hx : x < n then
      match fromBinary w hw e (bs.drop w) with
      | some rest => some (e.symm ⟨x, hx⟩ :: rest)
      | none => none
    else
      none
  else
    none
termination_by bs.length
decreasing_by
  simp_all
  omega

/-- `fromBinary` decodes the empty bitstring to `some []`. -/
@[simp]
theorem fromBinary_nil (w : ℕ) (hw : 0 < w) (e : α ≃ Fin n) :
    fromBinary w hw e [] = some [] := by
  rw [fromBinary]
  simp

/-- Decoding a concatenated fixed-width block followed by a tail bitstring. -/
theorem fromBinary_append_block (w : ℕ) (hw : 0 < w) (e : α ≃ Fin n)
    (blk rest : List Bool) (hblk : blk.length = w) :
    fromBinary w hw e (blk ++ rest) =
      if hx : bitsToNat blk < n then
        match fromBinary w hw e rest with
        | some ms => some (e.symm ⟨bitsToNat blk, hx⟩ :: ms)
        | none => none
      else
        none := by
  rw [fromBinary]
  have hne : (blk ++ rest).isEmpty = false := by
    cases blk with
    | nil => simp at hblk; omega
    | cons _ _ => rfl
  have hlen : w ≤ (blk ++ rest).length := by
    rw [List.length_append, hblk]
    omega
  have htake : (blk ++ rest).take w = blk := by
    rw [← hblk, List.take_left]
  have hdrop : (blk ++ rest).drop w = rest := by
    rw [← hblk, List.drop_left]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen, htake, hdrop]
  split_ifs <;> rfl

/-- Exact round-trip correctness of binary serialization (`main.tex:253, 282`):
`fromBinary w hw e (toBinary w e m) = some m` whenever `0 < w` and `n ≤ 2 ^ w`. -/
theorem fromBinary_toBinary {w : ℕ} (hw : 0 < w) (hn : n ≤ 2 ^ w)
    (e : α ≃ Fin n) (m : List α) :
    fromBinary w hw e (toBinary w e m) = some m := by
  induction m with
  | nil =>
    simp
  | cons c m ih =>
    rw [toBinary_cons, fromBinary_append_block w hw e _ _ (natToBits_length w (e c).val)]
    have hlt : (e c).val < 2 ^ w := lt_of_lt_of_le (e c).isLt hn
    have hval : bitsToNat (natToBits w (e c).val) = (e c).val := bitsToNat_natToBits hlt
    have hxn : bitsToNat (natToBits w (e c).val) < n := by
      rw [hval]
      exact (e c).isLt
    simp only [hxn, ↓reduceDIte, ih]
    congr 1
    have hfin : (⟨bitsToNat (natToBits w (e c).val), hxn⟩ : Fin n) = e c := by
      ext
      exact hval
    rw [hfin, Equiv.symm_apply_apply]

/-- Soundness of `fromBinary`: whenever `fromBinary w hw e bs = some m`, re-encoding `m`
recovers the exact bitstring `bs`. -/
theorem toBinary_of_fromBinary_eq_some {w : ℕ} (hw : 0 < w) (e : α ≃ Fin n) :
    ∀ (bs : List Bool) (m : List α), fromBinary w hw e bs = some m → toBinary w e m = bs := by
  intro bs
  induction hlen : bs.length using Nat.strong_induction_on generalizing bs with
  | ind k ih =>
    intro m hdec
    rw [fromBinary] at hdec
    by_cases hemp : bs.isEmpty = true
    · simp only [hemp, ↓reduceIte, Option.some.injEq] at hdec
      have hbs : bs = [] := List.isEmpty_iff.mp hemp
      rw [← hdec, hbs]
      rfl
    · have hemp' : bs.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hemp', Bool.false_eq_true, ↓reduceIte] at hdec
      by_cases hwle : w ≤ bs.length
      · simp only [hwle, ↓reduceIte] at hdec
        by_cases hx : bitsToNat (bs.take w) < n
        · simp only [hx, ↓reduceDIte] at hdec
          cases hrest : fromBinary w hw e (bs.drop w) with
          | none =>
            simp [hrest] at hdec
          | some rest =>
            simp only [hrest, Option.some.injEq] at hdec
            have hdrop_lt : (bs.drop w).length < k := by
              rw [← hlen, List.length_drop]
              omega
            have hrec : toBinary w e rest = bs.drop w :=
              ih (bs.drop w).length hdrop_lt (bs.drop w) rfl rest hrest
            rw [← hdec, toBinary_cons, Equiv.apply_symm_apply, hrec]
            have htake_len : (bs.take w).length = w := by
              rw [List.length_take]
              omega
            have hhead : natToBits w (bitsToNat (bs.take w)) = bs.take w := by
              simpa [htake_len] using natToBits_bitsToNat (bs.take w)
            rw [hhead, List.take_append_drop]
        · simp [hx] at hdec
      · simp [hwle] at hdec

/-- Complete characterization of `fromBinary` as the exact partial inverse of `toBinary`. -/
theorem fromBinary_eq_some_iff {w : ℕ} (hw : 0 < w) (hn : n ≤ 2 ^ w)
    (e : α ≃ Fin n) (bs : List Bool) (m : List α) :
    fromBinary w hw e bs = some m ↔ toBinary w e m = bs := by
  constructor
  · exact toBinary_of_fromBinary_eq_some hw e bs m
  · intro h
    rw [← h]
    exact fromBinary_toBinary hw hn e m

/-- Fixed-width binary encoding `toBinary` is injective on $\mathcal{A}^*$. -/
theorem toBinary_injective {w : ℕ} (hw : 0 < w) (hn : n ≤ 2 ^ w) (e : α ≃ Fin n) :
    Function.Injective (toBinary w e) := by
  intro m₁ m₂ h
  have hdec := congrArg (fromBinary w hw e) h
  rw [fromBinary_toBinary hw hn e m₁, fromBinary_toBinary hw hn e m₂] at hdec
  exact Option.some.inj hdec

/-- The minimal fixed bit width for the 256-symbol byte alphabet (`main.tex:310`) is exactly `8`,
satisfying `256 ≤ 2 ^ minBitWidth 256`. -/
theorem minBitWidth_256 : minBitWidth 256 = 8 := by
  have hclog : Nat.clog 2 256 = 8 := by
    have h := Nat.clog_pow 2 8 (by decide)
    simpa using h
  change max 1 (Nat.clog 2 256) = 8
  rw [hclog]
  decide

end AlphabetBinary

end Papers.arxiv_2507_21097

end
