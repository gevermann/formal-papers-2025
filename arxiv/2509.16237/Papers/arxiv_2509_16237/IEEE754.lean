module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Krahl, Matthias Güdemann, Stefan
   Wallentowitz, "parSAT: Parallel Solving of Floating-Point Satisfiability", arXiv:2509.16237,
   https://arxiv.org/abs/2509.16237, DOI: https://doi.org/10.4204/EPTCS.427.8. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# IEEE-754 Binary Floating-Point Representation, Order, and Widening

Bit-faithful formalization of IEEE-754 binary floating-point formats `(_ FloatingPoint eb sb)`
(in particular `Float32 = IEEE754 8 24` and `Float64 = IEEE754 11 53`), their bit-vector
encodings, exact rational and extended-real semantics, IEEE-754 comparison predicates (including
signed zeros, infinities, and NaN payloads), and the exact widening map `Float32 → Float64`,
providing the floating-point carrier `FP` of Section 3 (`main.tex:235-238`, `main.tex:299-358`,
`main.tex:453-461`) of Krahl–Güdemann–Wallentowitz (`arXiv:2509.16237`).

## Main definitions

* `IEEE754`: IEEE-754 binary floating-point datum with `eb` exponent bits and `sb - 1` trailing
  significand bits.
* `Float32`, `Float64`: IEEE-754 binary32 (`8, 24`) and binary64 (`11, 53`).
* `IEEE754.toBits`, `IEEE754.ofBits`, `IEEE754.toBitsNat`: bijective bit encodings.
* `IEEE754.isNaN`, `IEEE754.isInf`, `IEEE754.isZero`, `IEEE754.isFinite`: classification.
* `IEEE754.toRat`, `IEEE754.toEReal`: exact mathematical values for finite and infinite floats.
* `IEEE754.fpEq`, `IEEE754.fpNeq`, `IEEE754.fpLt`, `IEEE754.fpLe`, `IEEE754.fpGt`,
  `IEEE754.fpGe`: IEEE-754 comparison predicates.
* `IEEE754.toDouble`: exact value-preserving embedding `Float32 → Float64`.

## Main results

* `IEEE754.toBitsNat_injective`, `IEEE754.ofBits_toBits`, `IEEE754.toBits_ofBits`: bit bijection.
* `IEEE754.fpEq_iff_toEReal`, `IEEE754.fpLt_iff_toEReal`, `IEEE754.fpLe_iff_toEReal`:
  equivalence of bit-level IEEE-754 comparisons with extended-real order on non-NaNs.
* `IEEE754.not_fpLt_eq_fpGe` (and duals): negation-comparison duality on non-NaNs.
* `IEEE754.toDouble_toRat`, `IEEE754.toDouble_toEReal`: exact widening from `Float32` to `Float64`.
-/

public section

namespace Papers.arxiv_2509_16237

/-- An IEEE-754 binary floating-point datum with `eb` exponent bits and `sb - 1` trailing
significand bits (`(_ FloatingPoint eb sb)` in SMT-LIB2). -/
@[ext]
structure IEEE754 (eb sb : ℕ) where
  /-- Sign bit (`false` = positive, `true` = negative). -/
  sign : Bool
  /-- Biased exponent field (`eb` bits). -/
  exp : BitVec eb
  /-- Trailing significand (mantissa) field (`sb - 1` bits). -/
  sig : BitVec (sb - 1)
deriving DecidableEq, Repr

/-- IEEE-754 binary32 single-precision floating-point numbers (`(_ FloatingPoint 8 24)`). -/
abbrev Float32 : Type := IEEE754 8 24

/-- IEEE-754 binary64 double-precision floating-point numbers (`(_ FloatingPoint 11 53)`),
the carrier `FP` of Section 3 (`main.tex:235-238`). -/
abbrev Float64 : Type := IEEE754 11 53

namespace IEEE754

variable {eb sb : ℕ}

private theorem two_zpow_pos (z : ℤ) : (0 : ℚ) < (2 : ℚ) ^ z :=
  zpow_pos (by norm_num) z

private theorem two_zpow_nonneg (z : ℤ) : (0 : ℚ) ≤ (2 : ℚ) ^ z :=
  le_of_lt (two_zpow_pos z)

private theorem two_pow_eq_two_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n = 2 * 2 ^ (n - 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega]
  rw [pow_succ, mul_comm]

private theorem bitVec_zero_toNat (w : ℕ) : (0 : BitVec w).toNat = 0 := rfl

private theorem bitVec_eq_zero_iff_toNat {w : ℕ} (x : BitVec w) : x = 0 ↔ x.toNat = 0 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact BitVec.eq_of_toNat_eq h

private theorem bitVec_eq_allOnes_iff_toNat {w : ℕ} (x : BitVec w) :
    x = BitVec.allOnes w ↔ x.toNat = 2 ^ w - 1 := by
  constructor
  · intro h; rw [h, BitVec.toNat_allOnes]
  · intro h; exact BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_allOnes])

/-! ### Bit-vector encoding -/

/-- Unsigned integer value of the IEEE-754 bit pattern `(sign, exp, sig)`. -/
def toBitsNat (f : IEEE754 eb sb) : ℕ :=
  (if f.sign then 1 else 0) * 2 ^ (eb + (sb - 1)) + f.exp.toNat * 2 ^ (sb - 1) + f.sig.toNat

/-- Raw IEEE-754 bit vector of width `1 + eb + (sb - 1)` encoding `(sign, exp, sig)`. -/
def toBits (f : IEEE754 eb sb) : BitVec (1 + eb + (sb - 1)) :=
  BitVec.ofNat (1 + eb + (sb - 1)) f.toBitsNat

/-- Decode a raw IEEE-754 bit vector of width `1 + eb + (sb - 1)` into `(sign, exp, sig)`. -/
def ofBits (b : BitVec (1 + eb + (sb - 1))) : IEEE754 eb sb where
  sign := decide (b.toNat / 2 ^ (eb + (sb - 1)) = 1)
  exp := BitVec.ofNat eb (b.toNat / 2 ^ (sb - 1))
  sig := BitVec.ofNat (sb - 1) b.toNat

/-- Decode a 32-bit IEEE-754 bit pattern into `Float32`. -/
def ofBits32 (b : BitVec 32) : Float32 := ofBits b

/-- Decode a 64-bit IEEE-754 bit pattern into `Float64`. -/
def ofBits64 (b : BitVec 64) : Float64 := ofBits b

/-- `toBitsNat` is strictly bounded by `2 ^ (1 + eb + (sb - 1))`. -/
theorem toBitsNat_lt (f : IEEE754 eb sb) : f.toBitsNat < 2 ^ (1 + eb + (sb - 1)) := by
  unfold toBitsNat
  have hExp : f.exp.toNat < 2 ^ eb := f.exp.isLt
  have hSig : f.sig.toNat < 2 ^ (sb - 1) := f.sig.isLt
  have hPow : 2 ^ (1 + eb + (sb - 1)) = 2 * 2 ^ (eb + (sb - 1)) := by
    rw [show 1 + eb + (sb - 1) = (eb + (sb - 1)) + 1 by omega, pow_succ, mul_comm]
  have hPow2 : 2 ^ (eb + (sb - 1)) = 2 ^ eb * 2 ^ (sb - 1) := pow_add 2 eb (sb - 1)
  have hRest : f.exp.toNat * 2 ^ (sb - 1) + f.sig.toNat < 2 ^ (eb + (sb - 1)) := by
    rw [hPow2]
    have h1 : (f.exp.toNat + 1) * 2 ^ (sb - 1) ≤ 2 ^ eb * 2 ^ (sb - 1) :=
      Nat.mul_le_mul_right _ hExp
    nlinarith
  cases f.sign <;> simp <;> omega

/-- `toBitsNat` uniquely determines the IEEE-754 bit fields `(sign, exp, sig)`. -/
theorem toBitsNat_injective : Function.Injective (toBitsNat (eb := eb) (sb := sb)) := by
  intro a b h
  unfold toBitsNat at h
  have hSa : a.sig.toNat < 2 ^ (sb - 1) := a.sig.isLt
  have hSb : b.sig.toNat < 2 ^ (sb - 1) := b.sig.isLt
  have hEa : a.exp.toNat < 2 ^ eb := a.exp.isLt
  have hEb : b.exp.toNat < 2 ^ eb := b.exp.isLt
  have hPow : 2 ^ (eb + (sb - 1)) = 2 ^ eb * 2 ^ (sb - 1) := pow_add 2 eb (sb - 1)
  have hPosS : 0 < 2 ^ (sb - 1) := Nat.two_pow_pos _
  have hSigEq : a.sig.toNat = b.sig.toNat := by
    have hMod := congrArg (· % 2 ^ (sb - 1)) h
    have hRewrite : ∀ (s : Bool) (e m : ℕ),
        ((if s then 1 else 0) * 2 ^ (eb + (sb - 1)) + e * 2 ^ (sb - 1) + m) % 2 ^ (sb - 1) =
        m % 2 ^ (sb - 1) := by
      intro s e m
      rw [hPow, ← mul_assoc, ← add_mul, Nat.mul_add_mod_self_right]
    rw [hRewrite, hRewrite, Nat.mod_eq_of_lt hSa, Nat.mod_eq_of_lt hSb] at hMod
    exact hMod
  have hDiv : ((if a.sign then 1 else 0) * 2 ^ eb + a.exp.toNat) =
      ((if b.sign then 1 else 0) * 2 ^ eb + b.exp.toNat) := by
    have hSub : (if a.sign then 1 else 0) * (2 ^ eb * 2 ^ (sb - 1)) + a.exp.toNat * 2 ^ (sb - 1) =
        (if b.sign then 1 else 0) * (2 ^ eb * 2 ^ (sb - 1)) + b.exp.toNat * 2 ^ (sb - 1) := by
      rw [← hPow]; omega
    have hFac : ((if a.sign then 1 else 0) * 2 ^ eb + a.exp.toNat) * 2 ^ (sb - 1) =
        ((if b.sign then 1 else 0) * 2 ^ eb + b.exp.toNat) * 2 ^ (sb - 1) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_right hPosS hFac
  have hExpEq : a.exp.toNat = b.exp.toNat := by
    have hMod := congrArg (· % 2 ^ eb) hDiv
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hEa, Nat.mod_eq_of_lt hEb] at hMod
    exact hMod
  have hSignEq : a.sign = b.sign := by
    cases ha : a.sign <;> cases hb : b.sign <;> simp [ha, hb] at hDiv <;> try rfl
    · omega
    · omega
  exact IEEE754.ext hSignEq (BitVec.eq_of_toNat_eq hExpEq) (BitVec.eq_of_toNat_eq hSigEq)

/-- `(toBits f).toNat` agrees with `f.toBitsNat`. -/
@[simp]
theorem toBits_toNat (f : IEEE754 eb sb) : (f.toBits).toNat = f.toBitsNat := by
  unfold toBits
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt f.toBitsNat_lt]

/-- `toBits` is injective. -/
theorem toBits_injective : Function.Injective (toBits (eb := eb) (sb := sb)) := by
  intro a b h
  apply toBitsNat_injective
  rw [← toBits_toNat, ← toBits_toNat, h]

/-- `ofBits` is a left inverse of `toBits`. -/
@[simp]
theorem ofBits_toBits (f : IEEE754 eb sb) : ofBits (toBits f) = f := by
  have hSigLt : f.sig.toNat < 2 ^ (sb - 1) := f.sig.isLt
  have hExpLt : f.exp.toNat < 2 ^ eb := f.exp.isLt
  have hPow : 2 ^ (eb + (sb - 1)) = 2 ^ eb * 2 ^ (sb - 1) := pow_add 2 eb (sb - 1)
  have hRest : f.exp.toNat * 2 ^ (sb - 1) + f.sig.toNat < 2 ^ (eb + (sb - 1)) := by
    rw [hPow]
    have h1 : (f.exp.toNat + 1) * 2 ^ (sb - 1) ≤ 2 ^ eb * 2 ^ (sb - 1) :=
      Nat.mul_le_mul_right _ hExpLt
    nlinarith
  have hSign : decide ((toBits f).toNat / 2 ^ (eb + (sb - 1)) = 1) = f.sign := by
    rw [toBits_toNat]
    unfold toBitsNat
    cases f.sign
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add,
        Nat.div_eq_of_lt hRest, Nat.zero_ne_one, decide_false]
    · simp only [↓reduceIte, one_mul, add_assoc]
      rw [Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hRest]
      simp
  have hExp : BitVec.ofNat eb ((toBits f).toNat / 2 ^ (sb - 1)) = f.exp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, toBits_toNat]
    unfold toBitsNat
    have hDiv : ((if f.sign then 1 else 0) * 2 ^ (eb + (sb - 1)) + f.exp.toNat * 2 ^ (sb - 1) +
        f.sig.toNat) / 2 ^ (sb - 1) = (if f.sign then 1 else 0) * 2 ^ eb + f.exp.toNat := by
      rw [hPow, ← mul_assoc, ← add_mul, mul_comm _ (2 ^ (sb - 1)),
          Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hSigLt, add_zero]
    rw [hDiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hExpLt]
  have hSig : BitVec.ofNat (sb - 1) (toBits f).toNat = f.sig := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, toBits_toNat]
    unfold toBitsNat
    rw [hPow, ← mul_assoc, ← add_mul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hSigLt]
  exact IEEE754.ext hSign hExp hSig

/-- `toBits` is a left inverse of `ofBits`. -/
@[simp]
theorem toBits_ofBits (b : BitVec (1 + eb + (sb - 1))) : toBits (ofBits b) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [toBits_toNat]
  unfold toBitsNat ofBits
  simp only [BitVec.toNat_ofNat]
  have hPow : 2 ^ (eb + (sb - 1)) = 2 ^ eb * 2 ^ (sb - 1) := pow_add 2 eb (sb - 1)
  have hLt : b.toNat < 2 * 2 ^ (eb + (sb - 1)) := by
    have h1 := b.isLt
    have h2 : 2 ^ (1 + eb + (sb - 1)) = 2 * 2 ^ (eb + (sb - 1)) := by
      rw [show 1 + eb + (sb - 1) = (eb + (sb - 1)) + 1 by omega, pow_succ, mul_comm]
    omega
  have hDivLt : b.toNat / 2 ^ (eb + (sb - 1)) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    omega
  have hSign : (if decide (b.toNat / 2 ^ (eb + (sb - 1)) = 1) then 1 else 0) =
      b.toNat / 2 ^ (eb + (sb - 1)) := by
    cases hq : b.toNat / 2 ^ (eb + (sb - 1)) with
    | zero => simp
    | succ m =>
      have hm : m = 0 := by omega
      subst hm
      simp
  rw [hSign]
  have hDiv2 : b.toNat / 2 ^ (eb + (sb - 1)) = (b.toNat / 2 ^ (sb - 1)) / 2 ^ eb := by
    rw [hPow, mul_comm, Nat.div_div_eq_div_mul]
  have hEq1 : (b.toNat / 2 ^ (sb - 1)) / 2 ^ eb * 2 ^ eb +
      (b.toNat / 2 ^ (sb - 1)) % 2 ^ eb = b.toNat / 2 ^ (sb - 1) := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  have hEq2 : (b.toNat / 2 ^ (sb - 1)) * 2 ^ (sb - 1) + b.toNat % 2 ^ (sb - 1) = b.toNat := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  calc
    b.toNat / 2 ^ (eb + (sb - 1)) * 2 ^ (eb + (sb - 1)) +
        b.toNat / 2 ^ (sb - 1) % 2 ^ eb * 2 ^ (sb - 1) +
        b.toNat % 2 ^ (sb - 1)
      = ((b.toNat / 2 ^ (sb - 1)) / 2 ^ eb * 2 ^ eb +
          (b.toNat / 2 ^ (sb - 1)) % 2 ^ eb) * 2 ^ (sb - 1) +
          b.toNat % 2 ^ (sb - 1) := by
        rw [hDiv2, hPow]; ring
    _ = b.toNat := by rw [hEq1, hEq2]

/-! ### Classification predicates and canonical constants -/

/-- Whether an IEEE-754 datum is NaN (all-ones exponent and nonzero significand). -/
def isNaN (f : IEEE754 eb sb) : Bool :=
  f.exp == BitVec.allOnes eb && f.sig != 0

/-- Whether an IEEE-754 datum is `±∞` (all-ones exponent and zero significand). -/
def isInf (f : IEEE754 eb sb) : Bool :=
  f.exp == BitVec.allOnes eb && f.sig == 0

/-- Whether an IEEE-754 datum is `±0.0` (zero exponent and zero significand). -/
def isZero (f : IEEE754 eb sb) : Bool :=
  f.exp == 0 && f.sig == 0

/-- Whether an IEEE-754 datum is subnormal (zero exponent and nonzero significand). -/
def isSubnormal (f : IEEE754 eb sb) : Bool :=
  f.exp == 0 && f.sig != 0

/-- Whether an IEEE-754 datum is finite (exponent not all ones). -/
def isFinite (f : IEEE754 eb sb) : Bool :=
  f.exp != BitVec.allOnes eb

/-- Whether an IEEE-754 datum is normal (exponent neither zero nor all ones). -/
def isNormal (f : IEEE754 eb sb) : Bool :=
  f.exp != 0 && f.exp != BitVec.allOnes eb

/-- Signed zero (`false` = `+0.0`, `true` = `-0.0`). -/
def zero (s : Bool) : IEEE754 eb sb := ⟨s, 0, 0⟩

/-- Positive zero `+0.0`. -/
def posZero : IEEE754 eb sb := zero false

/-- Negative zero `-0.0`. -/
def negZero : IEEE754 eb sb := zero true

/-- Signed infinity (`false` = `+∞`, `true` = `-∞`). -/
def inf (s : Bool) : IEEE754 eb sb := ⟨s, BitVec.allOnes eb, 0⟩

/-- Positive infinity `+∞`. -/
def posInf : IEEE754 eb sb := inf false

/-- Negative infinity `-∞`. -/
def negInf : IEEE754 eb sb := inf true

/-- Canonical quiet NaN (all-ones exponent, MSB of trailing significand set). -/
def qNaN : IEEE754 eb sb := ⟨false, BitVec.allOnes eb, BitVec.ofNat (sb - 1) (2 ^ (sb - 2))⟩

/-- Canonical signaling NaN (all-ones exponent, LSB of trailing significand set). -/
def sNaN : IEEE754 eb sb := ⟨false, BitVec.allOnes eb, BitVec.ofNat (sb - 1) 1⟩

/-- Exponent bias `2^(eb - 1) - 1` (`127` for binary32, `1023` for binary64). -/
def bias (eb : ℕ) : ℕ := 2 ^ (eb - 1) - 1

/-- Minimum unbiased normal exponent `1 - bias eb` (`-126` for binary32, `-1022` for binary64). -/
def emin (eb : ℕ) : ℤ := 1 - (bias eb : ℤ)

/-- Maximum unbiased normal exponent `bias eb` (`127` for binary32, `1023` for binary64). -/
def emax (eb : ℕ) : ℤ := (bias eb : ℤ)

/-- Positive one `+1.0` (biased exponent `bias eb`, zero trailing significand). -/
def one : IEEE754 eb sb := ⟨false, BitVec.ofNat eb (bias eb), 0⟩

/-- Characterization of `isNaN` in terms of field `toNat` values. -/
theorem isNaN_iff_toNat (f : IEEE754 eb sb) :
    f.isNaN = true ↔ f.exp.toNat = 2 ^ eb - 1 ∧ f.sig.toNat ≠ 0 := by
  unfold isNaN
  rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      bitVec_eq_allOnes_iff_toNat, bitVec_eq_zero_iff_toNat]

/-- Characterization of `isInf` in terms of field `toNat` values. -/
theorem isInf_iff_toNat (f : IEEE754 eb sb) :
    f.isInf = true ↔ f.exp.toNat = 2 ^ eb - 1 ∧ f.sig.toNat = 0 := by
  unfold isInf
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
      bitVec_eq_allOnes_iff_toNat, bitVec_eq_zero_iff_toNat]

/-- Characterization of `isZero` in terms of field `toNat` values. -/
theorem isZero_iff_toNat (f : IEEE754 eb sb) :
    f.isZero = true ↔ f.exp.toNat = 0 ∧ f.sig.toNat = 0 := by
  unfold isZero
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
      bitVec_eq_zero_iff_toNat, bitVec_eq_zero_iff_toNat]

/-- Characterization of `isFinite` in terms of `exp.toNat`. -/
theorem isFinite_iff_toNat (f : IEEE754 eb sb) :
    f.isFinite = true ↔ f.exp.toNat ≠ 2 ^ eb - 1 := by
  unfold isFinite
  rw [bne_iff_ne, ne_eq, bitVec_eq_allOnes_iff_toNat]

/-- A datum is finite iff it is neither NaN nor infinite. -/
theorem isFinite_iff (f : IEEE754 eb sb) :
    f.isFinite = true ↔ f.isNaN = false ∧ f.isInf = false := by
  rw [isFinite_iff_toNat, Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq, ne_eq,
      isNaN_iff_toNat, isInf_iff_toNat]
  by_cases h1 : f.exp.toNat = 2 ^ eb - 1 <;> by_cases h2 : f.sig.toNat = 0 <;> simp [h1, h2]

/-- `isNaN` and `isInf` are mutually exclusive. -/
theorem isNaN_and_isInf_false (f : IEEE754 eb sb) : ¬(f.isNaN = true ∧ f.isInf = true) := by
  rw [isNaN_iff_toNat, isInf_iff_toNat]
  intro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  exact h1 h2

/-- `isNaN` and `isFinite` are mutually exclusive. -/
theorem isNaN_and_isFinite_false (f : IEEE754 eb sb) :
    ¬(f.isNaN = true ∧ f.isFinite = true) := by
  rw [isNaN_iff_toNat, isFinite_iff_toNat]
  intro ⟨⟨h1, _⟩, h2⟩
  exact h2 h1

/-- `isInf` and `isFinite` are mutually exclusive. -/
theorem isInf_and_isFinite_false (f : IEEE754 eb sb) :
    ¬(f.isInf = true ∧ f.isFinite = true) := by
  rw [isInf_iff_toNat, isFinite_iff_toNat]
  intro ⟨⟨h1, _⟩, h2⟩
  exact h2 h1

/-- Every non-NaN datum is either finite or infinite. -/
theorem isFinite_or_isInf_of_not_isNaN {f : IEEE754 eb sb} (h : f.isNaN = false) :
    f.isFinite = true ∨ f.isInf = true := by
  cases hinf : f.isInf
  · exact Or.inl ((isFinite_iff f).mpr ⟨h, hinf⟩)
  · exact Or.inr rfl

/-- `zero s` is zero. -/
@[simp]
theorem isZero_zero (s : Bool) : (zero s : IEEE754 eb sb).isZero = true :=
  (isZero_iff_toNat _).mpr ⟨rfl, rfl⟩

/-- `zero s` is not NaN. -/
@[simp]
theorem isNaN_zero (s : Bool) : (zero s : IEEE754 eb sb).isNaN = false := by
  rw [Bool.eq_false_iff, ne_eq, isNaN_iff_toNat]
  intro ⟨_, h⟩
  exact h rfl

/-- `zero s` is not infinite when `1 ≤ eb`. -/
theorem isInf_zero (heb : 1 ≤ eb) (s : Bool) : (zero s : IEEE754 eb sb).isInf = false := by
  rw [Bool.eq_false_iff, ne_eq, isInf_iff_toNat]
  intro ⟨hExp, _⟩
  change (0 : BitVec eb).toNat = 2 ^ eb - 1 at hExp
  rw [bitVec_zero_toNat] at hExp
  have h2 : 2 ≤ 2 ^ eb := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ eb := Nat.pow_le_pow_right (by omega) heb
  omega

/-- `zero s` is finite when `1 ≤ eb`. -/
theorem isFinite_zero (heb : 1 ≤ eb) (s : Bool) : (zero s : IEEE754 eb sb).isFinite = true :=
  (isFinite_iff _).mpr ⟨isNaN_zero s, isInf_zero heb s⟩

/-- `inf s` is infinite. -/
@[simp]
theorem isInf_inf (s : Bool) : (inf s : IEEE754 eb sb).isInf = true :=
  (isInf_iff_toNat _).mpr ⟨BitVec.toNat_allOnes, rfl⟩

/-- `inf s` is not NaN. -/
@[simp]
theorem isNaN_inf (s : Bool) : (inf s : IEEE754 eb sb).isNaN = false := by
  rw [Bool.eq_false_iff, ne_eq, isNaN_iff_toNat]
  intro ⟨_, h⟩
  exact h rfl

/-- `inf s` is not zero when `1 ≤ eb`. -/
theorem isZero_inf (heb : 1 ≤ eb) (s : Bool) : (inf s : IEEE754 eb sb).isZero = false := by
  rw [Bool.eq_false_iff, ne_eq, isZero_iff_toNat]
  intro ⟨hExp, _⟩
  change (BitVec.allOnes eb).toNat = 0 at hExp
  rw [BitVec.toNat_allOnes] at hExp
  have h2 : 2 ≤ 2 ^ eb := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ eb := Nat.pow_le_pow_right (by omega) heb
  omega

/-- `qNaN` is NaN whenever `2 ≤ sb`. -/
theorem isNaN_qNaN (hsb : 2 ≤ sb) : (qNaN : IEEE754 eb sb).isNaN = true := by
  rw [isNaN_iff_toNat]
  refine ⟨BitVec.toNat_allOnes, ?_⟩
  change (BitVec.ofNat (sb - 1) (2 ^ (sb - 2))).toNat ≠ 0
  have hLt : 2 ^ (sb - 2) < 2 ^ (sb - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hPos : 0 < 2 ^ (sb - 2) := Nat.two_pow_pos _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  omega

/-- `sNaN` is NaN whenever `2 ≤ sb`. -/
theorem isNaN_sNaN (hsb : 2 ≤ sb) : (sNaN : IEEE754 eb sb).isNaN = true := by
  rw [isNaN_iff_toNat]
  refine ⟨BitVec.toNat_allOnes, ?_⟩
  change (BitVec.ofNat (sb - 1) 1).toNat ≠ 0
  have hLt : 1 < 2 ^ (sb - 1) := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (sb - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  omega

/-- `qNaN` and `sNaN` are distinct NaN payloads whenever `3 ≤ sb`. -/
theorem qNaN_ne_sNaN (hsb : 3 ≤ sb) : (qNaN : IEEE754 eb sb) ≠ sNaN := by
  intro h
  have hSig := congrArg (fun f ↦ f.sig.toNat) h
  unfold qNaN sNaN at hSig
  have hLt1 : 2 ^ (sb - 2) < 2 ^ (sb - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hLt2 : 1 < 2 ^ (sb - 1) := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (sb - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hGe2 : 2 ≤ 2 ^ (sb - 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (sb - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt1, Nat.mod_eq_of_lt hLt2] at hSig
  omega

/-- `posZero` and `negZero` have distinct bit patterns. -/
theorem posZero_ne_negZero : (posZero : IEEE754 eb sb) ≠ negZero := by
  intro h
  have hs := congrArg IEEE754.sign h
  simp [posZero, negZero, zero] at hs

/-- For `2 ≤ eb`, `bias eb` is strictly positive and strictly below `2 ^ eb - 1`. -/
theorem bias_pos_and_lt (heb : 2 ≤ eb) : 0 < bias eb ∧ bias eb < 2 ^ eb - 1 := by
  unfold bias
  have h1 : 2 ≤ 2 ^ (eb - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (eb - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ eb = 2 * 2 ^ (eb - 1) := two_pow_eq_two_mul_pred (by omega)
  omega

/-- `one` is finite when `2 ≤ eb`. -/
theorem isFinite_one (heb : 2 ≤ eb) : (one : IEEE754 eb sb).isFinite = true := by
  have ⟨_, hLt⟩ := bias_pos_and_lt heb
  have hLt2 : bias eb < 2 ^ eb := by omega
  rw [isFinite_iff_toNat]
  change (BitVec.ofNat eb (bias eb)).toNat ≠ 2 ^ eb - 1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt2]
  omega

/-- `one` is not NaN when `2 ≤ eb`. -/
theorem isNaN_one (heb : 2 ≤ eb) : (one : IEEE754 eb sb).isNaN = false :=
  ((isFinite_iff one).mp (isFinite_one heb)).1

/-- A zero datum is always finite when `1 ≤ eb`. -/
theorem isFinite_of_isZero {f : IEEE754 eb sb} (heb : 1 ≤ eb) (hz : f.isZero = true) :
    f.isFinite = true := by
  rw [isZero_iff_toNat] at hz
  rw [isFinite_iff_toNat]
  have h2 : 2 ≤ 2 ^ eb := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ eb := Nat.pow_le_pow_right (by omega) heb
  omega

/-! ### Exact rational and extended-real values -/

/-- Non-negative rational magnitude of a finite IEEE-754 floating-point number. -/
def magRat (f : IEEE754 eb sb) : ℚ :=
  if f.exp.toNat = 0 then
    (f.sig.toNat : ℚ) * (2 : ℚ) ^ (emin eb - ((sb - 1 : ℕ) : ℤ))
  else
    ((2 ^ (sb - 1) + f.sig.toNat : ℕ) : ℚ) *
      (2 : ℚ) ^ ((f.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ))

/-- Signed rational value of a finite IEEE-754 floating-point number. -/
def toRat (f : IEEE754 eb sb) : ℚ :=
  if f.sign then -f.magRat else f.magRat

/-- Exact extended-real value of a non-NaN IEEE-754 datum (`±∞` map to `⊤`/`⊥`). -/
noncomputable def toEReal (f : IEEE754 eb sb) : EReal :=
  if f.isInf then
    if f.sign then ⊥ else ⊤
  else
    ((f.toRat : ℝ) : EReal)

/-- Magnitude is always non-negative. -/
theorem magRat_nonneg (f : IEEE754 eb sb) : 0 ≤ f.magRat := by
  unfold magRat
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (two_zpow_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (two_zpow_nonneg _)

/-- Magnitude is zero iff the datum is `±0.0`. -/
theorem magRat_eq_zero_iff (f : IEEE754 eb sb) : f.magRat = 0 ↔ f.isZero = true := by
  rw [isZero_iff_toNat]
  unfold magRat
  split_ifs with hExp
  · simp only [mul_eq_zero, Nat.cast_eq_zero, (two_zpow_pos _).ne', or_false, hExp, true_and]
  · have hPos : (0 : ℚ) < ((2 ^ (sb - 1) + f.sig.toNat : ℕ) : ℚ) *
        (2 : ℚ) ^ ((f.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ)) := by
      have h1 : (0 : ℚ) < ((2 ^ (sb - 1) + f.sig.toNat : ℕ) : ℚ) := by
        exact_mod_cast Nat.add_pos_left (Nat.two_pow_pos (sb - 1)) f.sig.toNat
      exact mul_pos h1 (two_zpow_pos _)
    constructor
    · intro h0; linarith
    · intro ⟨hE, _⟩; exact absurd hE hExp

/-- Magnitude is strictly positive iff the datum is not zero. -/
theorem magRat_pos_iff (f : IEEE754 eb sb) : 0 < f.magRat ↔ f.isZero = false := by
  have h0 := f.magRat_nonneg
  have hEq := f.magRat_eq_zero_iff
  constructor
  · intro hPos
    cases hz : f.isZero
    · rfl
    · linarith [hEq.mpr hz]
  · intro hz
    have hNe : f.magRat ≠ 0 := fun h ↦ by
      have := hEq.mp h; simp_all
    exact lt_of_le_of_ne h0 hNe.symm

/-- `toRat` of `zero s` is `0`. -/
@[simp]
theorem toRat_zero (s : Bool) : (zero s : IEEE754 eb sb).toRat = 0 := by
  unfold toRat
  have h : (zero s : IEEE754 eb sb).magRat = 0 := (magRat_eq_zero_iff _).mpr (isZero_zero s)
  simp [h]

/-- `toRat` of `one` is `1` when `2 ≤ eb`. -/
theorem toRat_one (heb : 2 ≤ eb) : (one : IEEE754 eb sb).toRat = 1 := by
  have ⟨hPos, hLt⟩ := bias_pos_and_lt heb
  have hLt2 : bias eb < 2 ^ eb := by omega
  unfold toRat one magRat
  have hExp : (BitVec.ofNat eb (bias eb)).toNat = bias eb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt2]
  have hPosNe : bias eb ≠ 0 := by omega
  simp only [Bool.false_eq_true, ↓reduceIte, hExp, hPosNe, bitVec_zero_toNat, add_zero, sub_self,
    zero_sub]
  rw [zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hNe : ((2 : ℚ) ^ (sb - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_inv_cancel₀ hNe

/-- `toRat` is zero iff the datum is `±0.0`. -/
theorem toRat_eq_zero_iff (f : IEEE754 eb sb) : f.toRat = 0 ↔ f.isZero = true := by
  unfold toRat
  cases f.sign <;> simp [magRat_eq_zero_iff]

/-- Magnitude is strictly monotone in the lexicographic `(exp, sig)` pair. -/
theorem magRat_lt_iff (a b : IEEE754 eb sb) :
    a.magRat < b.magRat ↔
      a.exp.toNat < b.exp.toNat ∨ (a.exp = b.exp ∧ a.sig.toNat < b.sig.toNat) := by
  have hEmin : emin eb = 1 - (bias eb : ℤ) := rfl
  have hMono : ∀ (x y : IEEE754 eb sb),
      (x.exp.toNat < y.exp.toNat ∨ (x.exp = y.exp ∧ x.sig.toNat < y.sig.toNat)) →
      x.magRat < y.magRat := by
    intro x y h
    have hSigX : x.sig.toNat < 2 ^ (sb - 1) := x.sig.isLt
    rcases h with hExpLt | ⟨hExpEq, hSigLt⟩
    · unfold magRat
      split_ifs with hx hy
      · omega
      · have hyGe : (1 : ℤ) ≤ (y.exp.toNat : ℤ) := by omega
        have hExpLe : emin eb - ((sb - 1 : ℕ) : ℤ) ≤
            (y.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ) := by
          rw [hEmin]; omega
        have hPowLe : (2 : ℚ) ^ (emin eb - ((sb - 1 : ℕ) : ℤ)) ≤
            (2 : ℚ) ^ ((y.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) hExpLe
        have hMantLt : (x.sig.toNat : ℚ) < ((2 ^ (sb - 1) + y.sig.toNat : ℕ) : ℚ) := by
          exact_mod_cast (show x.sig.toNat < 2 ^ (sb - 1) + y.sig.toNat by omega)
        calc
          (x.sig.toNat : ℚ) * (2 : ℚ) ^ (emin eb - ((sb - 1 : ℕ) : ℤ))
            < ((2 ^ (sb - 1) + y.sig.toNat : ℕ) : ℚ) *
                (2 : ℚ) ^ (emin eb - ((sb - 1 : ℕ) : ℤ)) :=
              mul_lt_mul_of_pos_right hMantLt (two_zpow_pos _)
          _ ≤ ((2 ^ (sb - 1) + y.sig.toNat : ℕ) : ℚ) *
                (2 : ℚ) ^ ((y.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left hPowLe (Nat.cast_nonneg _)
      · omega
      · have hMantLt : ((2 ^ (sb - 1) + x.sig.toNat : ℕ) : ℚ) < (2 : ℚ) * (2 ^ (sb - 1) : ℚ) := by
          have : 2 ^ (sb - 1) + x.sig.toNat < 2 * 2 ^ (sb - 1) := by omega
          exact_mod_cast this
        have hMantGe : (2 ^ (sb - 1) : ℚ) ≤ ((2 ^ (sb - 1) + y.sig.toNat : ℕ) : ℚ) := by
          have : 2 ^ (sb - 1) ≤ 2 ^ (sb - 1) + y.sig.toNat := Nat.le_add_right _ _
          exact_mod_cast this
        have hExpStep :
            (x.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ) + 1 ≤
            (y.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ) := by omega
        have hPowLe :
            (2 : ℚ) ^ ((x.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ) + 1) ≤
            (2 : ℚ) ^ ((y.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) hExpStep
        have hPowSucc :
            (2 : ℚ) * (2 : ℚ) ^ ((x.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ)) =
            (2 : ℚ) ^ ((x.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ) + 1) := by
          rw [zpow_add_one₀ (by norm_num), mul_comm]
        calc
          ((2 ^ (sb - 1) + x.sig.toNat : ℕ) : ℚ) *
              (2 : ℚ) ^ ((x.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ))
            < (2 : ℚ) * (2 ^ (sb - 1) : ℚ) *
                (2 : ℚ) ^ ((x.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ)) :=
              mul_lt_mul_of_pos_right hMantLt (two_zpow_pos _)
          _ = (2 ^ (sb - 1) : ℚ) *
                (2 : ℚ) ^ ((x.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ) + 1) := by
              rw [← hPowSucc]; ring
          _ ≤ ((2 ^ (sb - 1) + y.sig.toNat : ℕ) : ℚ) *
                (2 : ℚ) ^ ((y.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ)) :=
              mul_le_mul hMantGe hPowLe (two_zpow_nonneg _) (Nat.cast_nonneg _)
    · unfold magRat
      rw [hExpEq]
      split_ifs
      · exact mul_lt_mul_of_pos_right (by exact_mod_cast hSigLt) (two_zpow_pos _)
      · have hLt : 2 ^ (sb - 1) + x.sig.toNat < 2 ^ (sb - 1) + y.sig.toNat := by omega
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hLt) (two_zpow_pos _)
  constructor
  · intro hLt
    rcases lt_trichotomy a.exp.toNat b.exp.toNat with h1 | h1 | h1
    · exact Or.inl h1
    · have hExpEq : a.exp = b.exp := BitVec.eq_of_toNat_eq h1
      rcases lt_trichotomy a.sig.toNat b.sig.toNat with h2 | h2 | h2
      · exact Or.inr ⟨hExpEq, h2⟩
      · have hSigEq : a.sig = b.sig := BitVec.eq_of_toNat_eq h2
        have hMagEq : a.magRat = b.magRat := by unfold magRat; rw [hExpEq, hSigEq]
        linarith
      · have hRev := hMono b a (Or.inr ⟨hExpEq.symm, h2⟩)
        linarith
    · have hRev := hMono b a (Or.inl h1)
      linarith
  · exact hMono a b

/-- Equal magnitudes imply identical `(exp, sig)` fields. -/
theorem exp_sig_eq_of_magRat_eq {a b : IEEE754 eb sb} (h : a.magRat = b.magRat) :
    a.exp = b.exp ∧ a.sig = b.sig := by
  have h1 : ¬(a.magRat < b.magRat) := by linarith
  have h2 : ¬(b.magRat < a.magRat) := by linarith
  rw [magRat_lt_iff] at h1 h2
  push Not at h1 h2
  have hExpEq : a.exp = b.exp := BitVec.eq_of_toNat_eq (by omega)
  have hSigEq : a.sig = b.sig := BitVec.eq_of_toNat_eq (by
    have ha := h1.2 hExpEq
    have hb := h2.2 hExpEq.symm
    omega)
  exact ⟨hExpEq, hSigEq⟩

/-- Every finite IEEE-754 number has magnitude strictly below `2 ^ (emax eb + 1)`. -/
theorem magRat_lt_two_pow_emax_succ (heb : 2 ≤ eb) {f : IEEE754 eb sb} (hf : f.isFinite = true) :
    f.magRat < (2 : ℚ) ^ (emax eb + 1) := by
  rw [isFinite_iff_toNat] at hf
  have hExpLt : f.exp.toNat < 2 ^ eb - 1 := by
    have h1 := f.exp.isLt
    omega
  have hTwoEb : 2 ^ eb = 2 * 2 ^ (eb - 1) := two_pow_eq_two_mul_pred (by omega)
  have hExpMax : (f.exp.toNat : ℤ) - (bias eb : ℤ) ≤ emax eb := by
    unfold emax bias
    have hPos : 1 ≤ 2 ^ (eb - 1) := Nat.one_le_two_pow
    omega
  have hSigLt : f.sig.toNat < 2 ^ (sb - 1) := f.sig.isLt
  unfold magRat
  split_ifs with h0
  · have hEminLe : emin eb ≤ emax eb := by
      unfold emin emax bias
      have hPos : 2 ≤ 2 ^ (eb - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (eb - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h1 : (f.sig.toNat : ℚ) < (2 : ℚ) ^ ((sb - 1 : ℕ) : ℤ) := by
      rw [zpow_natCast]; exact_mod_cast hSigLt
    calc
      (f.sig.toNat : ℚ) * (2 : ℚ) ^ (emin eb - ((sb - 1 : ℕ) : ℤ))
        < (2 : ℚ) ^ ((sb - 1 : ℕ) : ℤ) * (2 : ℚ) ^ (emin eb - ((sb - 1 : ℕ) : ℤ)) :=
          mul_lt_mul_of_pos_right h1 (two_zpow_pos _)
      _ = (2 : ℚ) ^ (emin eb) := by
          rw [← zpow_add₀ (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℚ) ^ (emax eb + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  · have h1 : ((2 ^ (sb - 1) + f.sig.toNat : ℕ) : ℚ) < (2 : ℚ) ^ ((sb - 1 : ℕ) + 1 : ℤ) := by
      rw [show (((sb - 1 : ℕ) : ℤ) + 1) = ((sb - 1 + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      have : 2 ^ (sb - 1) + f.sig.toNat < 2 ^ (sb - 1 + 1) := by
        rw [pow_succ]; omega
      exact_mod_cast this
    calc
      ((2 ^ (sb - 1) + f.sig.toNat : ℕ) : ℚ) *
          (2 : ℚ) ^ ((f.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ))
        < (2 : ℚ) ^ (((sb - 1 : ℕ) : ℤ) + 1) *
            (2 : ℚ) ^ ((f.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ)) :=
          mul_lt_mul_of_pos_right h1 (two_zpow_pos _)
      _ = (2 : ℚ) ^ ((f.exp.toNat : ℤ) - (bias eb : ℤ) + 1) := by
          rw [← zpow_add₀ (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℚ) ^ (emax eb + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)

/-! ### IEEE-754 comparison predicates -/

/-- IEEE-754 numerical equality (`fp.eq` / `==`): false if either operand is NaN, true for
`+0.0 == -0.0`, and otherwise bitwise equality. -/
def fpEq (a b : IEEE754 eb sb) : Bool :=
  if a.isNaN || b.isNaN then false
  else (a.isZero && b.isZero) || (a.sign == b.sign && a.exp == b.exp && a.sig == b.sig)

/-- IEEE-754 numerical inequality (`!=`, i.e., `¬(a == b)`): true if either operand is NaN. -/
def fpNeq (a b : IEEE754 eb sb) : Bool := !(fpEq a b)

/-- IEEE-754 strict less-than (`fp.lt` / `<`): false if either operand is NaN. -/
def fpLt (a b : IEEE754 eb sb) : Bool :=
  if a.isNaN || b.isNaN then false
  else if a.isZero && b.isZero then false
  else match a.sign, b.sign with
    | true, false => true
    | false, true => false
    | false, false => a.exp.toNat < b.exp.toNat || (a.exp == b.exp && a.sig.toNat < b.sig.toNat)
    | true, true => b.exp.toNat < a.exp.toNat || (a.exp == b.exp && b.sig.toNat < a.sig.toNat)

/-- IEEE-754 less-than-or-equal (`fp.leq` / `≤`): false if either operand is NaN. -/
def fpLe (a b : IEEE754 eb sb) : Bool := fpLt a b || fpEq a b

/-- IEEE-754 strict greater-than (`fp.gt` / `>`): false if either operand is NaN. -/
def fpGt (a b : IEEE754 eb sb) : Bool := fpLt b a

/-- IEEE-754 greater-than-or-equal (`fp.geq` / `≥`): false if either operand is NaN. -/
def fpGe (a b : IEEE754 eb sb) : Bool := fpLe b a

/-- `fpEq` is symmetric. -/
theorem fpEq_symm (a b : IEEE754 eb sb) : fpEq a b = fpEq b a := by
  unfold fpEq
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp only [Bool.or_false, Bool.or_true,
    ↓reduceIte]
  have hTail : (a.sign == b.sign && a.exp == b.exp && a.sig == b.sig) =
      (b.sign == a.sign && b.exp == a.exp && b.sig == a.sig) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    tauto
  rw [Bool.and_comm a.isZero b.isZero, hTail]

/-- `fpEq` is reflexive on non-NaN datums. -/
theorem fpEq_refl_of_not_isNaN {a : IEEE754 eb sb} (h : a.isNaN = false) :
    fpEq a a = true := by
  simp [fpEq, h]

/-- Equal non-NaN datums satisfy `fpEq`. -/
theorem fpEq_of_eq_of_not_isNaN {a b : IEEE754 eb sb} (hab : a = b) (ha : a.isNaN = false) :
    fpEq a b = true := by
  subst hab
  exact fpEq_refl_of_not_isNaN ha

/-- `fpEq` returns `false` when either argument is NaN. -/
theorem fpEq_eq_false_of_isNaN {a b : IEEE754 eb sb} (h : a.isNaN = true ∨ b.isNaN = true) :
    fpEq a b = false := by
  unfold fpEq
  rcases h with ha | hb
  · simp [ha]
  · simp [hb]

/-- `fpNeq` returns `true` when either argument is NaN. -/
theorem fpNeq_eq_true_of_isNaN {a b : IEEE754 eb sb} (h : a.isNaN = true ∨ b.isNaN = true) :
    fpNeq a b = true := by
  simp [fpNeq, fpEq_eq_false_of_isNaN h]

/-- `fpLt` returns `false` when either argument is NaN. -/
theorem fpLt_eq_false_of_isNaN {a b : IEEE754 eb sb} (h : a.isNaN = true ∨ b.isNaN = true) :
    fpLt a b = false := by
  unfold fpLt
  rcases h with ha | hb
  · simp [ha]
  · simp [hb]

/-- `fpLe` returns `false` when either argument is NaN. -/
theorem fpLe_eq_false_of_isNaN {a b : IEEE754 eb sb} (h : a.isNaN = true ∨ b.isNaN = true) :
    fpLe a b = false := by
  simp [fpLe, fpLt_eq_false_of_isNaN h, fpEq_eq_false_of_isNaN h]

/-- `fpGt` returns `false` when either argument is NaN. -/
theorem fpGt_eq_false_of_isNaN {a b : IEEE754 eb sb} (h : a.isNaN = true ∨ b.isNaN = true) :
    fpGt a b = false :=
  fpLt_eq_false_of_isNaN h.symm

/-- `fpGe` returns `false` when either argument is NaN. -/
theorem fpGe_eq_false_of_isNaN {a b : IEEE754 eb sb} (h : a.isNaN = true ∨ b.isNaN = true) :
    fpGe a b = false :=
  fpLe_eq_false_of_isNaN h.symm

/-- Signed zeros `+0.0` and `-0.0` are equal under IEEE-754 `fpEq`. -/
@[simp]
theorem fpEq_posZero_negZero : fpEq (posZero : IEEE754 eb sb) negZero = true := by
  unfold fpEq posZero negZero
  simp only [isNaN_zero, Bool.or_self, Bool.false_eq_true, ↓reduceIte, isZero_zero, Bool.and_self,
    Bool.true_or]

/-- `fpEq a b = true` implies `fpLe a b = true`. -/
theorem fpLe_of_fpEq {a b : IEEE754 eb sb} (h : fpEq a b = true) : fpLe a b = true := by
  simp [fpLe, h]

/-- `fpEq a b = true` implies `fpGe a b = true`. -/
theorem fpGe_of_fpEq {a b : IEEE754 eb sb} (h : fpEq a b = true) : fpGe a b = true := by
  rw [fpGe, fpLe, fpEq_symm]
  simp [h]

/-- `fpEq` holds iff neither datum is NaN and they share the same extended-real value. -/
theorem fpEq_iff_toEReal (heb : 1 ≤ eb) (a b : IEEE754 eb sb) :
    fpEq a b = true ↔ a.isNaN = false ∧ b.isNaN = false ∧ a.toEReal = b.toEReal := by
  constructor
  · intro h
    cases ha : a.isNaN
    · cases hb : b.isNaN
      · refine ⟨rfl, rfl, ?_⟩
        unfold fpEq at h
        simp only [ha, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨hza, hzb⟩ | ⟨⟨hs, he⟩, hm⟩
        · have hfa := isFinite_of_isZero heb hza
          have hfb := isFinite_of_isZero heb hzb
          have hia := ((isFinite_iff a).mp hfa).2
          have hib := ((isFinite_iff b).mp hfb).2
          unfold toEReal
          simp [hia, hib, (toRat_eq_zero_iff a).mpr hza, (toRat_eq_zero_iff b).mpr hzb]
        · have hab : a = b := IEEE754.ext hs he hm
          rw [hab]
      · simp [fpEq_eq_false_of_isNaN (Or.inr hb)] at h
    · simp [fpEq_eq_false_of_isNaN (Or.inl ha)] at h
  · intro ⟨ha, hb, hER⟩
    unfold fpEq
    simp only [ha, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq]
    unfold toEReal at hER
    cases hia : a.isInf <;> cases hib : b.isInf <;> simp only [hia, hib, Bool.false_eq_true,
      ↓reduceIte] at hER
    · have hRat : a.toRat = b.toRat := by
        have hReal : (a.toRat : ℝ) = (b.toRat : ℝ) := EReal.coe_injective hER
        exact_mod_cast hReal
      by_cases hz : a.isZero = true
      · left
        have hRa : a.toRat = 0 := (toRat_eq_zero_iff a).mpr hz
        have hRb : b.toRat = 0 := hRat.symm.trans hRa
        exact ⟨hz, (toRat_eq_zero_iff b).mp hRb⟩
      · right
        have hMa : 0 < a.magRat := (magRat_pos_iff a).mpr (by simpa using hz)
        have hSign : a.sign = b.sign := by
          unfold toRat at hRat
          have hMb := b.magRat_nonneg
          cases hsa : a.sign <;> cases hsb : b.sign <;> simp [hsa, hsb] at hRat <;> try rfl
          · linarith
          · linarith
        have hMag : a.magRat = b.magRat := by
          unfold toRat at hRat
          cases hsa : a.sign <;> simp [hsa, ← hSign] at hRat <;> linarith
        obtain ⟨he, hm⟩ := exp_sig_eq_of_magRat_eq hMag
        exact ⟨⟨hSign, he⟩, hm⟩
    · cases hsb : b.sign
      · simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hER
        exact absurd hER (EReal.coe_ne_top _)
      · simp only [hsb, ↓reduceIte] at hER
        exact absurd hER (EReal.coe_ne_bot _)
    · cases hsa : a.sign
      · simp only [hsa, Bool.false_eq_true, ↓reduceIte] at hER
        exact absurd hER (EReal.top_ne_coe _)
      · simp only [hsa, ↓reduceIte] at hER
        exact absurd hER (EReal.bot_ne_coe _)
    · right
      have hSign : a.sign = b.sign := by
        cases hsa : a.sign <;> cases hsb : b.sign <;> simp [hsa, hsb] at hER <;> rfl
      unfold isInf at hia hib
      simp only [Bool.and_eq_true, beq_iff_eq] at hia hib
      exact ⟨⟨hSign, hia.1.trans hib.1.symm⟩, hia.2.trans hib.2.symm⟩

/-- `fpLt` holds iff neither datum is NaN and `a.toEReal < b.toEReal`. -/
theorem fpLt_iff_toEReal (heb : 1 ≤ eb) (a b : IEEE754 eb sb) :
    fpLt a b = true ↔ a.isNaN = false ∧ b.isNaN = false ∧ a.toEReal < b.toEReal := by
  have hNonNaNCases : ∀ (x y : IEEE754 eb sb), x.isNaN = false → y.isNaN = false →
      (fpLt x y = true ↔ x.toEReal < y.toEReal) := by
    intro x y hx hy
    unfold fpLt toEReal
    simp only [hx, hy, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hExpAllLt : ∀ (u v : IEEE754 eb sb), u.isFinite = true → v.isInf = true →
        u.exp.toNat < v.exp.toNat := by
      intro u v hu hv
      rw [isFinite_iff_toNat] at hu
      rw [isInf_iff_toNat] at hv
      have hLt := u.exp.isLt
      omega
    cases hix : x.isInf <;> cases hiy : y.isInf
    · simp only [Bool.false_eq_true, ↓reduceIte, EReal.coe_lt_coe_iff, Rat.cast_lt]
      by_cases hzz : x.isZero = true ∧ y.isZero = true
      · simp only [hzz.1, hzz.2, Bool.and_self, ↓reduceIte, Bool.false_eq_true, false_iff, not_lt]
        rw [(toRat_eq_zero_iff x).mpr hzz.1, (toRat_eq_zero_iff y).mpr hzz.2]
      · have hzzb : (x.isZero && y.isZero) = false := by
          cases h1 : x.isZero <;> cases h2 : y.isZero <;> simp_all
        simp only [hzzb, Bool.false_eq_true, ↓reduceIte]
        cases hsx : x.sign <;> cases hsy : y.sign
        · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          unfold toRat
          simp only [hsx, hsy, Bool.false_eq_true, ↓reduceIte]
          exact (magRat_lt_iff x y).symm
        · simp only [Bool.false_eq_true, false_iff, not_lt]
          unfold toRat
          simp only [hsx, hsy, Bool.false_eq_true, ↓reduceIte]
          linarith [x.magRat_nonneg, y.magRat_nonneg]
        · simp only [true_iff]
          unfold toRat
          simp only [hsx, hsy, Bool.false_eq_true, ↓reduceIte]
          have hPos : 0 < x.magRat ∨ 0 < y.magRat := by
            by_cases h1 : x.isZero = true
            · right
              have h2 : y.isZero = false := by
                cases hy0 : y.isZero <;> simp_all
              exact (magRat_pos_iff y).mpr h2
            · left
              exact (magRat_pos_iff x).mpr (by simpa using h1)
          rcases hPos with hPos | hPos <;> linarith [x.magRat_nonneg, y.magRat_nonneg]
        · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          unfold toRat
          simp only [hsx, hsy, ↓reduceIte, neg_lt_neg_iff]
          rw [magRat_lt_iff y x, eq_comm (a := x.exp) (b := y.exp)]
    · have hfx : x.isFinite = true := (isFinite_iff x).mpr ⟨hx, hix⟩
      have hzy : y.isZero = false := by
        unfold isInf at hiy
        simp only [Bool.and_eq_true, beq_iff_eq] at hiy
        have hEq : y = inf y.sign := IEEE754.ext rfl hiy.1 hiy.2
        rw [hEq]; exact isZero_inf heb y.sign
      have hExpLt := hExpAllLt x y hfx hiy
      simp only [hzy, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      cases hsx : x.sign <;> cases hsy : y.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, hExpLt,
          true_or, true_iff]
        exact EReal.coe_lt_top _
      · simp only [↓reduceIte, Bool.false_eq_true, false_iff]
        exact not_lt.mpr bot_le
      · simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
        exact EReal.coe_lt_top _
      · simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro (h1 | ⟨h1, _⟩)
          · omega
          · have := congrArg BitVec.toNat h1; omega
        · intro h; exact absurd h (not_lt.mpr bot_le)
    · have hfy : y.isFinite = true := (isFinite_iff y).mpr ⟨hy, hiy⟩
      have hzx : x.isZero = false := by
        unfold isInf at hix
        simp only [Bool.and_eq_true, beq_iff_eq] at hix
        have hEq : x = inf x.sign := IEEE754.ext rfl hix.1 hix.2
        rw [hEq]; exact isZero_inf heb x.sign
      have hExpLt := hExpAllLt y x hfy hix
      simp only [hzx, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases hsx : x.sign <;> cases hsy : y.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro (h1 | ⟨h1, _⟩)
          · omega
          · have := congrArg BitVec.toNat h1; omega
        · intro h; exact absurd h (not_lt.mpr le_top)
      · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
        exact not_lt.mpr le_top
      · simp only [↓reduceIte, true_iff]
        exact EReal.bot_lt_coe _
      · simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, hExpLt, true_or, true_iff]
        exact EReal.bot_lt_coe _
    · have hzx : x.isZero = false := by
        unfold isInf at hix
        simp only [Bool.and_eq_true, beq_iff_eq] at hix
        have hEq : x = inf x.sign := IEEE754.ext rfl hix.1 hix.2
        rw [hEq]; exact isZero_inf heb x.sign
      unfold isInf at hix hiy
      simp only [Bool.and_eq_true, beq_iff_eq] at hix hiy
      simp only [hzx, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases hsx : x.sign <;> cases hsy : y.sign
      · simp [hix.1, hix.2, hiy.1, hiy.2]
      · simp [not_lt.mpr bot_le]
      · simp only [↓reduceIte, Bool.false_eq_true, true_iff]
        exact bot_lt_top
      · simp [hix.1, hix.2, hiy.1, hiy.2]
  constructor
  · intro h
    cases ha : a.isNaN
    · cases hb : b.isNaN
      · exact ⟨rfl, rfl, (hNonNaNCases a b ha hb).mp h⟩
      · simp [fpLt_eq_false_of_isNaN (Or.inr hb)] at h
    · simp [fpLt_eq_false_of_isNaN (Or.inl ha)] at h
  · intro ⟨ha, hb, hLt⟩
    exact (hNonNaNCases a b ha hb).mpr hLt

/-- `fpLe` holds iff neither datum is NaN and `a.toEReal ≤ b.toEReal`. -/
theorem fpLe_iff_toEReal (heb : 1 ≤ eb) (a b : IEEE754 eb sb) :
    fpLe a b = true ↔ a.isNaN = false ∧ b.isNaN = false ∧ a.toEReal ≤ b.toEReal := by
  unfold fpLe
  rw [Bool.or_eq_true, fpLt_iff_toEReal heb, fpEq_iff_toEReal heb]
  constructor
  · rintro (⟨ha, hb, h⟩ | ⟨ha, hb, h⟩)
    · exact ⟨ha, hb, le_of_lt h⟩
    · exact ⟨ha, hb, le_of_eq h⟩
  · rintro ⟨ha, hb, h⟩
    rcases lt_or_eq_of_le h with h1 | h1
    · exact Or.inl ⟨ha, hb, h1⟩
    · exact Or.inr ⟨ha, hb, h1⟩

/-- Negation of `fpLt` agrees with `fpGe` on non-NaNs (`main.tex:300-308`). -/
theorem not_fpLt_eq_fpGe (heb : 1 ≤ eb) {a b : IEEE754 eb sb}
    (ha : a.isNaN = false) (hb : b.isNaN = false) :
    (!fpLt a b) = fpGe a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', fpGe]
  rw [fpLe_iff_toEReal heb]
  have hLt : fpLt a b = false ↔ ¬(fpLt a b = true) := by cases fpLt a b <;> simp
  rw [hLt, fpLt_iff_toEReal heb]
  simp [ha, hb, not_lt]

/-- Negation of `fpLe` agrees with `fpGt` on non-NaNs. -/
theorem not_fpLe_eq_fpGt (heb : 1 ≤ eb) {a b : IEEE754 eb sb}
    (ha : a.isNaN = false) (hb : b.isNaN = false) :
    (!fpLe a b) = fpGt a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', fpGt]
  rw [fpLt_iff_toEReal heb]
  have hLe : fpLe a b = false ↔ ¬(fpLe a b = true) := by cases fpLe a b <;> simp
  rw [hLe, fpLe_iff_toEReal heb]
  simp [ha, hb, not_le]

/-- Negation of `fpGt` agrees with `fpLe` on non-NaNs. -/
theorem not_fpGt_eq_fpLe (heb : 1 ≤ eb) {a b : IEEE754 eb sb}
    (ha : a.isNaN = false) (hb : b.isNaN = false) :
    (!fpGt a b) = fpLe a b := by
  simpa [fpGt, fpGe] using not_fpLt_eq_fpGe heb hb ha

/-- Negation of `fpGe` agrees with `fpLt` on non-NaNs. -/
theorem not_fpGe_eq_fpLt (heb : 1 ≤ eb) {a b : IEEE754 eb sb}
    (ha : a.isNaN = false) (hb : b.isNaN = false) :
    (!fpGe a b) = fpLt a b := by
  simpa [fpGe, fpGt] using not_fpLe_eq_fpGt heb hb ha

/-! ### Exact widening from `Float32` to `Float64` (`main.tex:236-238, 456-458`) -/

/-- Exact IEEE-754 widening from single precision (`Float32`) to double precision (`Float64`),
preserving sign, NaN, infinity, zero, and exact rational values (including subnormals). -/
def toDouble (f : Float32) : Float64 :=
  if f.isNaN then
    ⟨f.sign, BitVec.allOnes 11, BitVec.ofNat 52 (f.sig.toNat * 2 ^ 29)⟩
  else if f.isInf then
    inf f.sign
  else if f.isZero then
    zero f.sign
  else if f.exp.toNat = 0 then
    let k := Nat.log 2 f.sig.toNat
    ⟨f.sign, BitVec.ofNat 11 (k + 874),
      BitVec.ofNat 52 ((f.sig.toNat - 2 ^ k) * 2 ^ (52 - k))⟩
  else
    ⟨f.sign, BitVec.ofNat 11 (f.exp.toNat + 896), BitVec.ofNat 52 (f.sig.toNat * 2 ^ 29)⟩

/-- `toDouble` preserves `isNaN`. -/
theorem toDouble_isNaN (f : Float32) : (toDouble f).isNaN = f.isNaN := by
  unfold toDouble
  split_ifs with hNaN hInf hZero hExp0
  · rw [hNaN, isNaN_iff_toNat]
    have ⟨_, hSigNe⟩ := (isNaN_iff_toNat f).mp hNaN
    have hSigLt : f.sig.toNat < 2 ^ 23 := f.sig.isLt
    have hProdLt : f.sig.toNat * 2 ^ 29 < 2 ^ 52 := by
      calc f.sig.toNat * 2 ^ 29 < 2 ^ 23 * 2 ^ 29 :=
            Nat.mul_lt_mul_of_pos_right hSigLt (by norm_num)
        _ = 2 ^ 52 := by norm_num
    refine ⟨BitVec.toNat_allOnes, ?_⟩
    change (BitVec.ofNat 52 (f.sig.toNat * 2 ^ 29)).toNat ≠ 0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hProdLt]
    omega
  · rw [Bool.eq_false_iff.mpr hNaN]; exact isNaN_inf f.sign
  · rw [Bool.eq_false_iff.mpr hNaN]; exact isNaN_zero f.sign
  · rw [Bool.eq_false_iff.mpr hNaN, Bool.eq_false_iff, ne_eq, isNaN_iff_toNat]
    have hSigPos : f.sig.toNat ≠ 0 := fun h0 ↦ hZero ((isZero_iff_toNat f).mpr ⟨hExp0, h0⟩)
    have hk : Nat.log 2 f.sig.toNat < 23 := Nat.log_lt_of_lt_pow hSigPos f.sig.isLt
    intro ⟨hExp, _⟩
    change (BitVec.ofNat 11 (Nat.log 2 f.sig.toNat + 874)).toNat = 2 ^ 11 - 1 at hExp
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hExp
    omega
  · have hFin : f.isFinite = true :=
      (isFinite_iff f).mpr ⟨Bool.eq_false_iff.mpr hNaN, Bool.eq_false_iff.mpr hInf⟩
    have hExpNe := (isFinite_iff_toNat f).mp hFin
    have hExpLt : f.exp.toNat < 255 := by have := f.exp.isLt; omega
    rw [Bool.eq_false_iff.mpr hNaN, Bool.eq_false_iff, ne_eq, isNaN_iff_toNat]
    intro ⟨hExp, _⟩
    change (BitVec.ofNat 11 (f.exp.toNat + 896)).toNat = 2 ^ 11 - 1 at hExp
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hExp
    omega

/-- `toDouble` preserves `isInf`. -/
theorem toDouble_isInf (f : Float32) : (toDouble f).isInf = f.isInf := by
  unfold toDouble
  split_ifs with hNaN hInf hZero hExp0
  · have hInfF : f.isInf = false := by
      cases h : f.isInf
      · rfl
      · exact absurd ⟨hNaN, h⟩ (isNaN_and_isInf_false f)
    have ⟨_, hSigNe⟩ := (isNaN_iff_toNat f).mp hNaN
    have hSigLt : f.sig.toNat < 2 ^ 23 := f.sig.isLt
    have hProdLt : f.sig.toNat * 2 ^ 29 < 2 ^ 52 := by
      calc f.sig.toNat * 2 ^ 29 < 2 ^ 23 * 2 ^ 29 :=
            Nat.mul_lt_mul_of_pos_right hSigLt (by norm_num)
        _ = 2 ^ 52 := by norm_num
    rw [hInfF, Bool.eq_false_iff, ne_eq, isInf_iff_toNat]
    intro ⟨_, hSig⟩
    change (BitVec.ofNat 52 (f.sig.toNat * 2 ^ 29)).toNat = 0 at hSig
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hProdLt] at hSig
    omega
  · rw [hInf]; exact isInf_inf f.sign
  · rw [Bool.eq_false_iff.mpr hInf]; exact isInf_zero (by omega) f.sign
  · rw [Bool.eq_false_iff.mpr hInf, Bool.eq_false_iff, ne_eq, isInf_iff_toNat]
    have hSigPos : f.sig.toNat ≠ 0 := fun h0 ↦ hZero ((isZero_iff_toNat f).mpr ⟨hExp0, h0⟩)
    have hk : Nat.log 2 f.sig.toNat < 23 := Nat.log_lt_of_lt_pow hSigPos f.sig.isLt
    intro ⟨hExp, _⟩
    change (BitVec.ofNat 11 (Nat.log 2 f.sig.toNat + 874)).toNat = 2 ^ 11 - 1 at hExp
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hExp
    omega
  · have hFin : f.isFinite = true :=
      (isFinite_iff f).mpr ⟨Bool.eq_false_iff.mpr hNaN, Bool.eq_false_iff.mpr hInf⟩
    have hExpNe := (isFinite_iff_toNat f).mp hFin
    have hExpLt : f.exp.toNat < 255 := by have := f.exp.isLt; omega
    rw [Bool.eq_false_iff.mpr hInf, Bool.eq_false_iff, ne_eq, isInf_iff_toNat]
    intro ⟨hExp, _⟩
    change (BitVec.ofNat 11 (f.exp.toNat + 896)).toNat = 2 ^ 11 - 1 at hExp
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hExp
    omega

/-- `toDouble` preserves `isFinite`. -/
theorem toDouble_isFinite (f : Float32) : (toDouble f).isFinite = f.isFinite := by
  apply Bool.eq_iff_iff.mpr
  rw [isFinite_iff, isFinite_iff, toDouble_isNaN, toDouble_isInf]

/-- `toDouble` preserves the sign bit. -/
theorem toDouble_sign (f : Float32) : (toDouble f).sign = f.sign := by
  unfold toDouble
  split_ifs <;> rfl

/-- `toDouble` preserves the exact rational value of every finite `Float32`
(`main.tex:236-238, 456-458`). -/
theorem toDouble_toRat {f : Float32} (hf : f.isFinite = true) :
    (toDouble f).toRat = f.toRat := by
  have ⟨hNaN, hInf⟩ := (isFinite_iff f).mp hf
  have hExpNe := (isFinite_iff_toNat f).mp hf
  have hExpLt : f.exp.toNat < 255 := by have := f.exp.isLt; omega
  have hSigLt : f.sig.toNat < 2 ^ 23 := f.sig.isLt
  unfold toDouble
  simp only [hNaN, hInf, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hZero hExp0
  · simp [(toRat_eq_zero_iff f).mpr hZero]
  · have hSigPos : f.sig.toNat ≠ 0 := fun h0 ↦ hZero ((isZero_iff_toNat f).mpr ⟨hExp0, h0⟩)
    set k := Nat.log 2 f.sig.toNat
    have hkLe : 2 ^ k ≤ f.sig.toNat := Nat.pow_log_le_self 2 hSigPos
    have hkLt : f.sig.toNat < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) f.sig.toNat
    have hkBound : k < 23 := Nat.log_lt_of_lt_pow hSigPos hSigLt
    have hExpMod : (k + 874) % 2 ^ 11 = k + 874 := Nat.mod_eq_of_lt (by omega)
    have hMantBound : (f.sig.toNat - 2 ^ k) * 2 ^ (52 - k) < 2 ^ 52 := by
      have hSubLt : f.sig.toNat - 2 ^ k < 2 ^ k := by rw [pow_succ] at hkLt; omega
      calc (f.sig.toNat - 2 ^ k) * 2 ^ (52 - k)
          < 2 ^ k * 2 ^ (52 - k) := Nat.mul_lt_mul_of_pos_right hSubLt (Nat.two_pow_pos _)
        _ = 2 ^ 52 := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hSigMod : ((f.sig.toNat - 2 ^ k) * 2 ^ (52 - k)) % 2 ^ 52 =
        (f.sig.toNat - 2 ^ k) * 2 ^ (52 - k) := Nat.mod_eq_of_lt hMantBound
    have hMantEq : 2 ^ 52 + (f.sig.toNat - 2 ^ k) * 2 ^ (52 - k) =
        f.sig.toNat * 2 ^ (52 - k) := by
      have hSplit : 2 ^ 52 = 2 ^ k * 2 ^ (52 - k) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hSplit, ← add_mul, Nat.add_sub_of_le hkLe]
    have hMag : (⟨f.sign, BitVec.ofNat 11 (k + 874),
        BitVec.ofNat 52 ((f.sig.toNat - 2 ^ k) * 2 ^ (52 - k))⟩ : Float64).magRat = f.magRat := by
      unfold magRat
      have hExpVal : (BitVec.ofNat 11 (k + 874)).toNat = k + 874 := by
        rw [BitVec.toNat_ofNat, hExpMod]
      have hSigVal : (BitVec.ofNat 52 ((f.sig.toNat - 2 ^ k) * 2 ^ (52 - k))).toNat =
          (f.sig.toNat - 2 ^ k) * 2 ^ (52 - k) := by
        rw [BitVec.toNat_ofNat, hSigMod]
      rw [hExpVal, hSigVal]
      simp only [show k + 874 ≠ 0 by omega, hExp0, ↓reduceIte, show (53 : ℕ) - 1 = 52 by rfl,
        hMantEq]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← zpow_natCast (2 : ℚ) (52 - k),
        ← zpow_add₀ (by norm_num)]
      have hEq2 : (((52 - k : ℕ) : ℤ) + (((k + 874 : ℕ) : ℤ) - (bias 11 : ℤ) - ((52 : ℕ) : ℤ))) =
          emin 8 - ((24 - 1 : ℕ) : ℤ) := by
        have hb11 : bias 11 = 1023 := by norm_num [bias]
        have he8 : emin 8 = -126 := by norm_num [emin, bias]
        rw [hb11, he8]
        omega
      rw [hEq2]
    unfold toRat
    simp only [hMag]
  · have hExpMod : (f.exp.toNat + 896) % 2 ^ 11 = f.exp.toNat + 896 :=
      Nat.mod_eq_of_lt (by omega)
    have hProdLt : f.sig.toNat * 2 ^ 29 < 2 ^ 52 := by
      calc f.sig.toNat * 2 ^ 29 < 2 ^ 23 * 2 ^ 29 :=
            Nat.mul_lt_mul_of_pos_right hSigLt (by norm_num)
        _ = 2 ^ 52 := by norm_num
    have hSigMod : (f.sig.toNat * 2 ^ 29) % 2 ^ 52 = f.sig.toNat * 2 ^ 29 :=
      Nat.mod_eq_of_lt hProdLt
    have hMantEq : 2 ^ 52 + f.sig.toNat * 2 ^ 29 = (2 ^ 23 + f.sig.toNat) * 2 ^ 29 := by
      ring
    have hMag : (⟨f.sign, BitVec.ofNat 11 (f.exp.toNat + 896),
        BitVec.ofNat 52 (f.sig.toNat * 2 ^ 29)⟩ : Float64).magRat = f.magRat := by
      unfold magRat
      have hExpVal : (BitVec.ofNat 11 (f.exp.toNat + 896)).toNat = f.exp.toNat + 896 := by
        rw [BitVec.toNat_ofNat, hExpMod]
      have hSigVal : (BitVec.ofNat 52 (f.sig.toNat * 2 ^ 29)).toNat = f.sig.toNat * 2 ^ 29 := by
        rw [BitVec.toNat_ofNat, hSigMod]
      rw [hExpVal, hSigVal]
      simp only [show f.exp.toNat + 896 ≠ 0 by omega, hExp0, ↓reduceIte,
        show (53 : ℕ) - 1 = 52 by rfl, show (24 : ℕ) - 1 = 23 by rfl, hMantEq]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← zpow_natCast (2 : ℚ) 29,
        ← zpow_add₀ (by norm_num)]
      have hEq2 : (((29 : ℕ) : ℤ) + (((f.exp.toNat + 896 : ℕ) : ℤ) - (bias 11 : ℤ) -
          ((52 : ℕ) : ℤ))) = (f.exp.toNat : ℤ) - (bias 8 : ℤ) - ((23 : ℕ) : ℤ) := by
        have hb11 : bias 11 = 1023 := by norm_num [bias]
        have hb8 : bias 8 = 127 := by norm_num [bias]
        rw [hb11, hb8]
        omega
      rw [hEq2]
    unfold toRat
    simp only [hMag]

/-- `toDouble` preserves the exact extended-real value of every non-NaN `Float32`. -/
theorem toDouble_toEReal {f : Float32} (h : f.isNaN = false) :
    (toDouble f).toEReal = f.toEReal := by
  unfold toEReal
  rw [toDouble_isInf, toDouble_sign]
  by_cases hInf : f.isInf = true
  · simp [hInf]
  · have hInfF : f.isInf = false := Bool.eq_false_iff.mpr hInf
    have hf : f.isFinite = true := (isFinite_iff f).mpr ⟨h, hInfF⟩
    simp [hInfF, toDouble_toRat hf]

/-- `toDouble` preserves IEEE-754 equality `fpEq`. -/
theorem toDouble_fpEq (a b : Float32) : fpEq (toDouble a) (toDouble b) = fpEq a b := by
  apply Bool.eq_iff_iff.mpr
  rw [fpEq_iff_toEReal (by omega), fpEq_iff_toEReal (by omega), toDouble_isNaN, toDouble_isNaN]
  constructor
  · intro ⟨ha, hb, h⟩
    exact ⟨ha, hb, by rwa [toDouble_toEReal ha, toDouble_toEReal hb] at h⟩
  · intro ⟨ha, hb, h⟩
    exact ⟨ha, hb, by rwa [toDouble_toEReal ha, toDouble_toEReal hb]⟩

/-- `toDouble` preserves IEEE-754 strict order `fpLt`. -/
theorem toDouble_fpLt (a b : Float32) : fpLt (toDouble a) (toDouble b) = fpLt a b := by
  apply Bool.eq_iff_iff.mpr
  rw [fpLt_iff_toEReal (by omega), fpLt_iff_toEReal (by omega), toDouble_isNaN, toDouble_isNaN]
  constructor
  · intro ⟨ha, hb, h⟩
    exact ⟨ha, hb, by rwa [toDouble_toEReal ha, toDouble_toEReal hb] at h⟩
  · intro ⟨ha, hb, h⟩
    exact ⟨ha, hb, by rwa [toDouble_toEReal ha, toDouble_toEReal hb]⟩

/-- `toDouble` preserves IEEE-754 non-strict order `fpLe`. -/
theorem toDouble_fpLe (a b : Float32) : fpLe (toDouble a) (toDouble b) = fpLe a b := by
  simp [fpLe, toDouble_fpLt, toDouble_fpEq]

/-- `toDouble` preserves IEEE-754 strict greater-than `fpGt`. -/
theorem toDouble_fpGt (a b : Float32) : fpGt (toDouble a) (toDouble b) = fpGt a b :=
  toDouble_fpLt b a

/-- `toDouble` preserves IEEE-754 greater-than-or-equal `fpGe`. -/
theorem toDouble_fpGe (a b : Float32) : fpGe (toDouble a) (toDouble b) = fpGe a b :=
  toDouble_fpLe b a

/-- `toDouble` preserves IEEE-754 inequality `fpNeq`. -/
theorem toDouble_fpNeq (a b : Float32) : fpNeq (toDouble a) (toDouble b) = fpNeq a b := by
  simp [fpNeq, toDouble_fpEq]

/-! ### Additional semantic API lemmas -/

/-- Sign bit of `zero s`. -/
@[simp]
theorem sign_zero (s : Bool) : (zero s : IEEE754 eb sb).sign = s := by rfl

/-- Sign bit of `inf s`. -/
@[simp]
theorem sign_inf (s : Bool) : (inf s : IEEE754 eb sb).sign = s := by rfl

/-- `posZero` is zero. -/
@[simp]
theorem isZero_posZero : (posZero : IEEE754 eb sb).isZero = true := isZero_zero false

/-- `posZero` is not NaN. -/
@[simp]
theorem isNaN_posZero : (posZero : IEEE754 eb sb).isNaN = false := isNaN_zero false

/-- `posZero` is not infinite when `1 ≤ eb`. -/
theorem isInf_posZero (heb : 1 ≤ eb) : (posZero : IEEE754 eb sb).isInf = false :=
  isInf_zero heb false

/-- `posZero` has `sign = false`. -/
@[simp]
theorem sign_posZero : (posZero : IEEE754 eb sb).sign = false := by rfl

/-- `posInf` is infinite. -/
@[simp]
theorem isInf_posInf : (posInf : IEEE754 eb sb).isInf = true := isInf_inf false

/-- `posInf` is not NaN. -/
@[simp]
theorem isNaN_posInf : (posInf : IEEE754 eb sb).isNaN = false := isNaN_inf false

/-- `posInf` is not zero when `1 ≤ eb`. -/
theorem isZero_posInf (heb : 1 ≤ eb) : (posInf : IEEE754 eb sb).isZero = false :=
  isZero_inf heb false

/-- `posInf` has `sign = false`. -/
@[simp]
theorem sign_posInf : (posInf : IEEE754 eb sb).sign = false := by rfl

/-- `inf false` equals `posInf`. -/
theorem inf_false_eq_posInf : (inf false : IEEE754 eb sb) = posInf := by rfl

/-- `zero false` equals `posZero`. -/
theorem zero_false_eq_posZero : (zero false : IEEE754 eb sb) = posZero := by rfl

/-- `zero true` equals `negZero`. -/
theorem zero_true_eq_negZero : (zero true : IEEE754 eb sb) = negZero := by rfl

/-- A zero datum is never NaN. -/
theorem isNaN_eq_false_of_isZero {f : IEEE754 eb sb} (hz : f.isZero = true) :
    f.isNaN = false := by
  rw [isZero_iff_toNat] at hz
  rw [Bool.eq_false_iff, ne_eq, isNaN_iff_toNat]
  intro ⟨_, hSig⟩
  exact hSig hz.2

/-- Explicit formula for `bias eb`. -/
theorem bias_eq (eb : ℕ) : bias eb = 2 ^ (eb - 1) - 1 := by rfl

/-- Explicit formula for `emin eb`. -/
theorem emin_eq (eb : ℕ) : emin eb = 1 - (bias eb : ℤ) := by rfl

/-- Explicit formula for `emax eb`. -/
theorem emax_eq (eb : ℕ) : emax eb = (bias eb : ℤ) := by rfl

/-- For `2 ≤ eb`, `emin eb ≤ 0`. -/
theorem emin_le_zero (heb : 2 ≤ eb) : emin eb ≤ 0 := by
  have ⟨hPos, _⟩ := bias_pos_and_lt heb
  rw [emin_eq]; omega

/-- For `2 ≤ eb`, `emin eb < emax eb`. -/
theorem emin_lt_emax (heb : 2 ≤ eb) : emin eb < emax eb := by
  have ⟨hPos, _⟩ := bias_pos_and_lt heb
  rw [emin_eq, emax_eq]; omega

/-- `magRat` formula when `exp = 0` (zero or subnormal). -/
theorem magRat_of_exp_zero {f : IEEE754 eb sb} (h : f.exp.toNat = 0) :
    f.magRat = (f.sig.toNat : ℚ) * (2 : ℚ) ^ (emin eb - ((sb - 1 : ℕ) : ℤ)) := by
  unfold magRat; simp [h]

/-- `magRat` formula when `exp ≠ 0` (normal). -/
theorem magRat_of_exp_ne_zero {f : IEEE754 eb sb} (h : f.exp.toNat ≠ 0) :
    f.magRat = ((2 ^ (sb - 1) + f.sig.toNat : ℕ) : ℚ) *
      (2 : ℚ) ^ ((f.exp.toNat : ℤ) - (bias eb : ℤ) - ((sb - 1 : ℕ) : ℤ)) := by
  unfold magRat; simp [h]

/-- `toRat` equals `±magRat` according to `sign`. -/
theorem toRat_eq_if (f : IEEE754 eb sb) :
    f.toRat = if f.sign then -f.magRat else f.magRat := by rfl

/-- Absolute value of `toRat` equals `magRat`. -/
theorem abs_toRat (f : IEEE754 eb sb) : |f.toRat| = f.magRat := by
  unfold toRat
  cases f.sign <;> simp [abs_of_nonneg f.magRat_nonneg]

/-- Strictly positive `toRat` implies `sign = false`. -/
theorem sign_eq_false_of_toRat_pos {f : IEEE754 eb sb} (h : 0 < f.toRat) : f.sign = false := by
  unfold toRat at h
  cases hs : f.sign
  · rfl
  · simp [hs] at h; linarith [f.magRat_nonneg]

/-- For non-zero datums, `toRat < 0` iff `sign = true`. -/
theorem toRat_lt_zero_iff {f : IEEE754 eb sb} (hnz : f.isZero = false) :
    f.toRat < 0 ↔ f.sign = true := by
  have hPos : 0 < f.magRat := (magRat_pos_iff f).mpr hnz
  unfold toRat
  cases f.sign
  · simp [not_lt.mpr (le_of_lt hPos)]
  · simp [hPos]

/-- `toEReal` of `posZero` is `0` when `1 ≤ eb`. -/
theorem toEReal_posZero (heb : 1 ≤ eb) : (posZero : IEEE754 eb sb).toEReal = 0 := by
  unfold toEReal
  rw [isInf_posZero heb]
  simp [posZero]

/-- `toEReal` of `posInf` is `⊤`. -/
theorem toEReal_posInf : (posInf : IEEE754 eb sb).toEReal = ⊤ := by
  unfold toEReal
  simp [isInf_posInf]

/-- `toEReal` of a finite datum equals `(toRat : ℝ) : EReal`. -/
theorem toEReal_of_isFinite {f : IEEE754 eb sb} (hf : f.isFinite = true) :
    f.toEReal = ((f.toRat : ℝ) : EReal) := by
  have hInf : f.isInf = false := ((isFinite_iff f).mp hf).2
  unfold toEReal
  simp [hInf]

/-- `fpGe` equals flipped `fpLe`. -/
theorem fpGe_eq_fpLe (a b : IEEE754 eb sb) : fpGe a b = fpLe b a := by rfl

/-- `fpGt` equals flipped `fpLt`. -/
theorem fpGt_eq_fpLt (a b : IEEE754 eb sb) : fpGt a b = fpLt b a := by rfl

/-- `fpNeq` equals negated `fpEq`. -/
theorem fpNeq_eq_not_fpEq (a b : IEEE754 eb sb) : fpNeq a b = !(fpEq a b) := by rfl

/-- Exact bit-decoding evaluation for `ofBits32`: `sign`, `exp.toNat`, `sig.toNat`. -/
theorem ofBits32_fields (b : BitVec 32) :
    (ofBits32 b).sign = decide (b.toNat / 2 ^ 31 = 1) ∧
    (ofBits32 b).exp = BitVec.ofNat 8 (b.toNat / 2 ^ 23) ∧
    (ofBits32 b).sig = BitVec.ofNat 23 b.toNat := by
  exact ⟨rfl, rfl, rfl⟩

/-- `toBitsNat` of `posZero` is `0`. -/
@[simp]
theorem toBitsNat_posZero : (posZero : IEEE754 eb sb).toBitsNat = 0 := by
  unfold posZero zero toBitsNat
  simp

/-- `toBitsNat` of `negInf` is at least `2 ^ (eb + (sb - 1))`. -/
theorem toBitsNat_negInf_ge : 2 ^ (eb + (sb - 1)) ≤ (negInf : IEEE754 eb sb).toBitsNat := by
  unfold negInf inf toBitsNat
  simp

/-- `negInf` is not NaN. -/
@[simp]
theorem isNaN_negInf : (negInf : IEEE754 eb sb).isNaN = false := isNaN_inf true

/-- `toEReal` of `negInf` is `⊥`. -/
theorem toEReal_negInf : (negInf : IEEE754 eb sb).toEReal = ⊥ := by
  unfold toEReal negInf
  simp

end IEEE754

end Papers.arxiv_2509_16237
