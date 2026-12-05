module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjan Bellamkonda, Laksh Bharani,
   Harivatsan Selvam, "AbsInf: A Lightweight Object to Represent float('inf') in Dijkstra's
   Algorithm", arXiv:2504.04302, https://arxiv.org/abs/2504.04302. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2504_04302.AbsInf

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# IEEE-754 Binary64 `+∞` Representation and Welch's One-Tailed $t$-Test

This module formalizes two supporting mathematical components of `arXiv:2504.04302`:

1. **IEEE-754 binary64 representation of positive infinity (`main.tex:68-74`, Figure 1)**:
   the 64-bit sign/exponent/fraction decomposition (`1 + 11 + 52` bits), exact `BitVec 64`
   bijection, `+∞` bit pattern `0x7ff0000000000000`, `EReal` denotation, and exact order
   correspondence with `AbsInfVal ℝ` under `pyLt`.
2. **Welch's one-tailed $t$-test & percent-improvement metrics
   (`main.tex:216-227, 236, 259-262, 269`)**:
   the Welch standard error, test statistic, Welch–Satterthwaite degrees of freedom `ν`, the
   classical bounds `min (n₁ - 1) (n₂ - 1) ≤ ν ≤ n₁ + n₂ - 2`, the `n = 40` specialization
   `39 ≤ ν ≤ 78`, the `α = 0.01` rejection check for `p = 0.0002175`, and the percent-improvement
   monotonicity properties for Tables 1 and 2.

## Main definitions

* `Papers.arxiv_2504_04302.Binary64`: IEEE-754 binary64 sign/exponent/fraction triple.
* `Papers.arxiv_2504_04302.Binary64.bitsEquiv`: exact bijection `Binary64 ≃ BitVec 64`.
* `Papers.arxiv_2504_04302.Binary64.posInf`, `Binary64.toReal`, `Binary64.toEReal`,
  `Binary64.ieeeLt`, `Binary64.toAbsInfVal`.
* `Papers.arxiv_2504_04302.welchSE`, `welchTStat`, `welchDF`, `welchRejectsNull`,
  `percentImprovement`.

## Main results

* `Papers.arxiv_2504_04302.Binary64.toBits_posInf`: `posInf` encodes to `0x7ff0000000000000#64`.
* `Papers.arxiv_2504_04302.Binary64.ieeeLt_eq_pyLt`: on all finite binary64 values and `+∞`,
  IEEE-754 `<` agrees identically with `AbsInf`'s C-level `<` dispatch `pyLt`.
* `Papers.arxiv_2504_04302.welchTStat_neg_iff`: negative Welch $t$-statistic characterizes
  `μ₁ < μ₂` (`H_a`).
* `Papers.arxiv_2504_04302.welchDF_ge_min` and `Papers.arxiv_2504_04302.welchDF_le_add`:
  Welch–Satterthwaite degrees-of-freedom bounds `min (n₁ - 1) (n₂ - 1) ≤ ν ≤ n₁ + n₂ - 2`.
* `Papers.arxiv_2504_04302.paper_welch_df_bounds`,
  `Papers.arxiv_2504_04302.paper_welch_rejects_null`,
  `Papers.arxiv_2504_04302.percentImprovement_pos_iff`.
-/

public section

namespace Papers.arxiv_2504_04302

/-! ### IEEE-754 Binary64 Bit Layout and `+∞` Correspondence (`main.tex:68-74`, Fig. 1) -/

/-- IEEE-754 binary64 floating-point format (`main.tex:68-74`, Figure 1):
1 sign bit, 11 biased exponent bits (`0..2047`), and 52 significand fraction bits (`0..2^52-1`).
-/
@[ext]
structure Binary64 where
  /-- Sign bit (`false` for positive, `true` for negative). -/
  sign : Bool
  /-- 11-bit biased exponent (`0` for zero/subnormal, `1..2046` for normal, `2047` for `±∞`/NaN).
  -/
  exponent : Fin 2048
  /-- 52-bit significand fraction field. -/
  fraction : Fin (2 ^ 52)
  deriving DecidableEq, Repr

namespace Binary64

/-- Pack a `Binary64` into its canonical 64-bit IEEE-754 bit vector (`1 + 11 + 52 = 64` bits). -/
def toBits (f : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 ((if f.sign then 2 ^ 63 else 0) + f.exponent.val * 2 ^ 52 + f.fraction.val)

/-- Unpack a 64-bit bit vector into its IEEE-754 `Binary64` fields. -/
def ofBits (b : BitVec 64) : Binary64 where
  sign := decide (b.toNat / 2 ^ 63 = 1)
  exponent := ⟨(b.toNat / 2 ^ 52) % 2048, Nat.mod_lt _ (by decide)⟩
  fraction := ⟨b.toNat % 2 ^ 52, Nat.mod_lt _ (by decide)⟩

private theorem toBits_toNat (f : Binary64) :
    f.toBits.toNat =
      (if f.sign then 2 ^ 63 else 0) + f.exponent.val * 2 ^ 52 + f.fraction.val := by
  have hlt :
      (if f.sign then 2 ^ 63 else 0) + f.exponent.val * 2 ^ 52 + f.fraction.val < 2 ^ 64 := by
    have he := f.exponent.isLt
    have hf := f.fraction.isLt
    cases f.sign <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  simp only [toBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- `ofBits` is a left inverse to `toBits`. -/
@[simp]
theorem ofBits_toBits (f : Binary64) : ofBits (toBits f) = f := by
  ext
  · simp only [ofBits, toBits_toNat]
    have he := f.exponent.isLt
    have hf := f.fraction.isLt
    cases f.sign <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have h0 : (0 + f.exponent.val * 2 ^ 52 + f.fraction.val) / 2 ^ 63 = 0 := by omega
      simp only [h0, zero_ne_one, decide_false]
    · have h1 : (2 ^ 63 + f.exponent.val * 2 ^ 52 + f.fraction.val) / 2 ^ 63 = 1 := by omega
      simp only [h1, decide_true]
  · simp only [ofBits, toBits_toNat]
    have he := f.exponent.isLt
    have hf := f.fraction.isLt
    cases f.sign <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · simp only [ofBits, toBits_toNat]
    have hf := f.fraction.isLt
    cases f.sign <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- `toBits` is a left inverse to `ofBits`. -/
@[simp]
theorem toBits_ofBits (b : BitVec 64) : toBits (ofBits b) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [toBits_toNat]
  simp only [ofBits]
  have hb : b.toNat < 2 ^ 64 := b.isLt
  by_cases hsign : b.toNat / 2 ^ 63 = 1
  · simp only [hsign, decide_true, ↓reduceIte]
    omega
  · simp only [hsign, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Canonical bijection between IEEE-754 `Binary64` field triples and `BitVec 64`. -/
def bitsEquiv : Binary64 ≃ BitVec 64 where
  toFun := toBits
  invFun := ofBits
  left_inv := ofBits_toBits
  right_inv := toBits_ofBits

/-- IEEE-754 binary64 positive infinity (`float('inf')`, `main.tex:70-74`, Figure 1):
sign bit `0`, all-ones exponent `2047 = 0x7FF`, zero fraction `0`. -/
def posInf : Binary64 :=
  ⟨false, ⟨2047, by decide⟩, ⟨0, by decide⟩⟩

/-- IEEE-754 binary64 negative infinity (`-float('inf')`). -/
def negInf : Binary64 :=
  ⟨true, ⟨2047, by decide⟩, ⟨0, by decide⟩⟩

/-- IEEE-754 binary64 positive zero (`+0.0`). -/
def posZero : Binary64 :=
  ⟨false, ⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- IEEE-754 binary64 positive one (`+1.0`, biased exponent `1023`, fraction `0`). -/
def posOne : Binary64 :=
  ⟨false, ⟨1023, by decide⟩, ⟨0, by decide⟩⟩

/-- **Figure 1 (`main.tex:70-74`)**: IEEE-754 binary64 positive infinity has the exact 64-bit
encoding `0x7ff0000000000000`. -/
theorem toBits_posInf : posInf.toBits = 0x7ff0000000000000#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [toBits_toNat]
  rfl

/-- `f` is a binary64 NaN (all-ones exponent and nonzero fraction). -/
def isNaN (f : Binary64) : Bool :=
  decide (f.exponent.val = 2047 ∧ f.fraction.val ≠ 0)

/-- `f` is binary64 positive infinity (`+∞`). -/
def isPosInf (f : Binary64) : Bool :=
  decide (f.sign = false ∧ f.exponent.val = 2047 ∧ f.fraction.val = 0)

/-- `f` is binary64 negative infinity (`-∞`). -/
def isNegInf (f : Binary64) : Bool :=
  decide (f.sign = true ∧ f.exponent.val = 2047 ∧ f.fraction.val = 0)

/-- `f` is a finite binary64 value (normal, subnormal, or signed zero). -/
def isFinite (f : Binary64) : Bool :=
  decide (f.exponent.val < 2047)

/-- `posInf` satisfies `isPosInf`. -/
@[simp]
theorem isPosInf_posInf : posInf.isPosInf = true := by rfl

/-- `posInf` is not finite. -/
@[simp]
theorem isFinite_posInf : posInf.isFinite = false := by rfl

/-- `posInf` is not NaN. -/
@[simp]
theorem isNaN_posInf : posInf.isNaN = false := by rfl

/-- `posZero` is finite. -/
@[simp]
theorem isFinite_posZero : posZero.isFinite = true := by rfl

/-- `posOne` is finite. -/
@[simp]
theorem isFinite_posOne : posOne.isFinite = true := by rfl

/-- Every `Binary64` value falls into exactly one of the four IEEE-754 classes:
finite, `+∞`, `-∞`, or `NaN`. -/
theorem classification_exhaustive (f : Binary64) :
    f.isFinite = true ∨ f.isPosInf = true ∨ f.isNegInf = true ∨ f.isNaN = true := by
  have he := f.exponent.isLt
  by_cases hlt : f.exponent.val < 2047
  · exact Or.inl (by simp only [isFinite, hlt, decide_true])
  · have heq : f.exponent.val = 2047 := by omega
    by_cases hfrac : f.fraction.val = 0
    · cases hs : f.sign
      · exact Or.inr (Or.inl (by simp only [isPosInf, hs, heq, hfrac, and_self, decide_true]))
      · exact Or.inr (Or.inr (Or.inl
          (by simp only [isNegInf, hs, heq, hfrac, and_self, decide_true])))
    · exact Or.inr (Or.inr (Or.inr (by simp only [isNaN, heq, hfrac, ne_eq, not_false_eq_true,
        and_self, decide_true])))

/-- Real mathematical value of a finite IEEE-754 binary64 number (returning `0` on non-finite
inputs, which are always guarded by `isFinite`). -/
noncomputable def toReal (f : Binary64) : ℝ :=
  if f.exponent.val = 0 then
    (if f.sign then (-1 : ℝ) else 1) * ((f.fraction.val : ℝ) * (2 : ℝ) ^ (-1074 : ℤ))
  else if f.exponent.val < 2047 then
    (if f.sign then (-1 : ℝ) else 1) *
      (1 + (f.fraction.val : ℝ) * (2 : ℝ) ^ (-52 : ℤ)) *
      (2 : ℝ) ^ ((f.exponent.val : ℤ) - 1023)
  else
    0

/-- `posZero` has real value `0`. -/
@[simp]
theorem toReal_posZero : posZero.toReal = 0 := by
  simp only [toReal, posZero, ↓reduceIte, Bool.false_eq_true, Nat.cast_zero, zero_mul, mul_zero]

/-- `posOne` has real value `1`. -/
@[simp]
theorem toReal_posOne : posOne.toReal = 1 := by
  unfold toReal posOne
  norm_num

/-- Extended-real denotation of a `Binary64` value (`none` for `NaN`, `some ⊤` for `+∞`,
`some ⊥` for `-∞`, and `some (f.toReal : EReal)` for finite numbers). -/
noncomputable def toEReal (f : Binary64) : Option EReal :=
  if f.isFinite then some (f.toReal : EReal)
  else if f.isPosInf then some ⊤
  else if f.isNegInf then some ⊥
  else none

/-- `posInf` denotes `some ⊤ : Option EReal`. -/
@[simp]
theorem toEReal_posInf : posInf.toEReal = some ⊤ := by
  simp only [toEReal, isFinite_posInf, Bool.false_eq_true, ↓reduceIte, isPosInf_posInf]

/-- IEEE-754 strict less-than comparison on `Binary64`: returns `false` if either operand is
`NaN`, and compares extended-real values otherwise. -/
noncomputable def ieeeLt (f₁ f₂ : Binary64) : Bool :=
  match f₁.toEReal, f₂.toEReal with
  | some x, some y => decide (x < y)
  | _, _ => false

/-- Projection from finite-or-`+∞` `Binary64` values into `AbsInfVal ℝ` (`none` for `-∞` and
`NaN`). -/
noncomputable def toAbsInfVal (f : Binary64) : Option (AbsInfVal ℝ) :=
  if f.isFinite then some (.finite f.toReal)
  else if f.isPosInf then some .absInf
  else none

/-- `posInf` projects to `some AbsInfVal.absInf`. -/
@[simp]
theorem toAbsInfVal_posInf : posInf.toAbsInfVal = some .absInf := by
  simp only [toAbsInfVal, isFinite_posInf, Bool.false_eq_true, ↓reduceIte, isPosInf_posInf]

/-- A finite `Binary64` projects to `some (.finite f.toReal)`. -/
theorem toAbsInfVal_of_isFinite {f : Binary64} (hf : f.isFinite = true) :
    f.toAbsInfVal = some (.finite f.toReal) := by
  simp only [toAbsInfVal, hf, ↓reduceIte]

/-- IEEE-754 comparison dominance: every finite binary64 value is strictly less than `posInf`. -/
theorem ieeeLt_posInf_of_isFinite {f : Binary64} (hf : f.isFinite = true) :
    ieeeLt f posInf = true := by
  simp only [ieeeLt, toEReal, hf, ↓reduceIte, isFinite_posInf, Bool.false_eq_true, isPosInf_posInf,
    EReal.coe_lt_top, decide_true]

/-- IEEE-754 comparison dominance: `posInf` is never strictly less than any `Binary64` value. -/
theorem ieeeLt_posInf_left (f : Binary64) : ieeeLt posInf f = false := by
  simp only [ieeeLt, toEReal_posInf]
  cases f.toEReal with
  | none => rfl
  | some y => simp only [not_top_lt, decide_false]

/-- **IEEE-754 Binary64 / `AbsInf` Comparison Correspondence (`main.tex:68-76`)**:
On every pair of finite-or-`+∞` IEEE-754 binary64 values, IEEE-754 strict `<` agrees identically
with `AbsInf`'s CPython `<` dispatch `pyLt`. -/
theorem ieeeLt_eq_pyLt {f₁ f₂ : Binary64} {v₁ v₂ : AbsInfVal ℝ}
    (h₁ : f₁.toAbsInfVal = some v₁) (h₂ : f₂.toAbsInfVal = some v₂) :
    ieeeLt f₁ f₂ = pyLt v₁ v₂ := by
  rw [pyLt_eq_decide_toWithTop]
  unfold toAbsInfVal at h₁ h₂
  by_cases hf₁ : f₁.isFinite = true
  · simp only [hf₁, ↓reduceIte, Option.some.injEq] at h₁
    subst h₁
    by_cases hf₂ : f₂.isFinite = true
    · simp only [hf₂, ↓reduceIte, Option.some.injEq] at h₂
      subst h₂
      simp only [ieeeLt, toEReal, hf₁, hf₂, ↓reduceIte, EReal.coe_lt_coe_iff,
        toWithTop_finite, WithTop.coe_lt_coe]
    · by_cases hp₂ : f₂.isPosInf = true
      · simp only [hf₂, Bool.false_eq_true, ↓reduceIte, hp₂, Option.some.injEq] at h₂
        subst h₂
        simp only [ieeeLt, toEReal, hf₁, hf₂, Bool.false_eq_true, ↓reduceIte, hp₂,
          EReal.coe_lt_top, toWithTop_finite, toWithTop_absInf, WithTop.coe_lt_top, decide_true]
      · simp only [hf₂, Bool.false_eq_true, ↓reduceIte, hp₂, reduceCtorEq] at h₂
  · by_cases hp₁ : f₁.isPosInf = true
    · simp only [hf₁, Bool.false_eq_true, ↓reduceIte, hp₁, Option.some.injEq] at h₁
      subst h₁
      by_cases hf₂ : f₂.isFinite = true
      · simp only [hf₂, ↓reduceIte, Option.some.injEq] at h₂
        subst h₂
        simp only [ieeeLt, toEReal, hf₁, Bool.false_eq_true, ↓reduceIte, hp₁, hf₂,
          not_top_lt, toWithTop_absInf, toWithTop_finite, decide_false]
      · by_cases hp₂ : f₂.isPosInf = true
        · simp only [hf₂, Bool.false_eq_true, ↓reduceIte, hp₂, Option.some.injEq] at h₂
          subst h₂
          simp only [ieeeLt, toEReal, hf₁, hf₂, Bool.false_eq_true, ↓reduceIte, hp₁, hp₂,
            lt_self_iff_false, toWithTop_absInf, decide_false]
        · simp only [hf₂, Bool.false_eq_true, ↓reduceIte, hp₂, reduceCtorEq] at h₂
    · simp only [hf₁, Bool.false_eq_true, ↓reduceIte, hp₁, reduceCtorEq] at h₁

end Binary64

/-! ### Welch's One-Tailed $t$-Test and Benchmark Improvement Metrics (`main.tex` §2.5, §3) -/

/-- Welch's unpooled standard error `√(s₁² / n₁ + s₂² / n₂)` (`main.tex:216-227`). -/
noncomputable def welchSE (s₁Sq s₂Sq : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  Real.sqrt (s₁Sq / n₁ + s₂Sq / n₂)

/-- Welch's two-sample $t$-statistic `(μ₁ - μ₂) / √(s₁² / n₁ + s₂² / n₂)` (`main.tex:216-227`). -/
noncomputable def welchTStat (μ₁ μ₂ s₁Sq s₂Sq : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  (μ₁ - μ₂) / welchSE s₁Sq s₂Sq n₁ n₂

/-- Welch–Satterthwaite effective degrees of freedom
`ν = (s₁²/n₁ + s₂²/n₂)² / ((s₁²/n₁)²/(n₁ - 1) + (s₂²/n₂)²/(n₂ - 1))`. -/
noncomputable def welchDF (s₁Sq s₂Sq : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  let v₁ := s₁Sq / (n₁ : ℝ)
  let v₂ := s₂Sq / (n₂ : ℝ)
  (v₁ + v₂) ^ 2 / (v₁ ^ 2 / ((n₁ : ℝ) - 1) + v₂ ^ 2 / ((n₂ : ℝ) - 1))

/-- One-tailed significance rejection criterion `p < α` (`main.tex:226, 261`). -/
def welchRejectsNull (p α : ℝ) : Prop :=
  p < α

/-- Relative percentage runtime improvement `(tBasic - tAbs) / tBasic * 100`
(`main.tex:236, 269`). -/
noncomputable def percentImprovement (tBasic tAbs : ℝ) : ℝ :=
  (tBasic - tAbs) / tBasic * 100

/-- Welch's standard error is strictly positive when both sample sizes are positive and at least
one sample variance is positive. -/
theorem welchSE_pos {s₁Sq s₂Sq : ℝ} {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hs₁ : 0 ≤ s₁Sq) (hs₂ : 0 ≤ s₂Sq)
    (hpos : 0 < s₁Sq ∨ 0 < s₂Sq) :
    0 < welchSE s₁Sq s₂Sq n₁ n₂ := by
  unfold welchSE
  apply Real.sqrt_pos.mpr
  have h1 : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have h2 : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  rcases hpos with h | h
  · exact add_pos_of_pos_of_nonneg (div_pos h h1) (div_nonneg hs₂ (le_of_lt h2))
  · exact add_pos_of_nonneg_of_pos (div_nonneg hs₁ (le_of_lt h1)) (div_pos h h2)

/-- **Direction of Alternative Hypothesis (`main.tex:222-223`)**: Welch's $t$-statistic is
strictly negative if and only if `μ₁ < μ₂` (`μ_AbsInf < μ_float-inf`). -/
theorem welchTStat_neg_iff {μ₁ μ₂ s₁Sq s₂Sq : ℝ} {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hs₁ : 0 ≤ s₁Sq) (hs₂ : 0 ≤ s₂Sq)
    (hpos : 0 < s₁Sq ∨ 0 < s₂Sq) :
    welchTStat μ₁ μ₂ s₁Sq s₂Sq n₁ n₂ < 0 ↔ μ₁ < μ₂ := by
  have hse := welchSE_pos hn₁ hn₂ hs₁ hs₂ hpos
  unfold welchTStat
  rw [div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inr ⟨sub_neg.mpr hlt, hse⟩

/-- Helper: denominator of Welch–Satterthwaite degrees of freedom is strictly positive. -/
private theorem welchDF_denom_pos {s₁Sq s₂Sq : ℝ} {n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hpos : 0 < s₁Sq ∨ 0 < s₂Sq) :
    0 < (s₁Sq / (n₁ : ℝ)) ^ 2 / ((n₁ : ℝ) - 1) + (s₂Sq / (n₂ : ℝ)) ^ 2 / ((n₂ : ℝ) - 1) := by
  have h1 : (0 : ℝ) < n₁ := by exact_mod_cast (by omega : 0 < n₁)
  have h2 : (0 : ℝ) < n₂ := by exact_mod_cast (by omega : 0 < n₂)
  have hd1 : (0 : ℝ) < (n₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
    linarith
  have hd2 : (0 : ℝ) < (n₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
    linarith
  rcases hpos with h | h
  · have hv1 : 0 < s₁Sq / (n₁ : ℝ) := div_pos h h1
    exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_pos hv1) hd1)
      (div_nonneg (sq_nonneg _) (le_of_lt hd2))
  · have hv2 : 0 < s₂Sq / (n₂ : ℝ) := div_pos h h2
    exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (le_of_lt hd1))
      (div_pos (sq_pos_of_pos hv2) hd2)

/-- Welch–Satterthwaite degrees of freedom are strictly positive for sample sizes `≥ 2`. -/
theorem welchDF_pos {s₁Sq s₂Sq : ℝ} {n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hs₁ : 0 ≤ s₁Sq) (hs₂ : 0 ≤ s₂Sq)
    (hpos : 0 < s₁Sq ∨ 0 < s₂Sq) :
    0 < welchDF s₁Sq s₂Sq n₁ n₂ := by
  have h1 : (0 : ℝ) < n₁ := by exact_mod_cast (by omega : 0 < n₁)
  have h2 : (0 : ℝ) < n₂ := by exact_mod_cast (by omega : 0 < n₂)
  have hsum : 0 < s₁Sq / (n₁ : ℝ) + s₂Sq / (n₂ : ℝ) := by
    rcases hpos with h | h
    · exact add_pos_of_pos_of_nonneg (div_pos h h1) (div_nonneg hs₂ (le_of_lt h2))
    · exact add_pos_of_nonneg_of_pos (div_nonneg hs₁ (le_of_lt h1)) (div_pos h h2)
  exact div_pos (sq_pos_of_pos hsum) (welchDF_denom_pos hn₁ hn₂ hpos)

/-- **Welch–Satterthwaite Lower Bound**: `min (n₁ - 1) (n₂ - 1) ≤ welchDF`. -/
theorem welchDF_ge_min {s₁Sq s₂Sq : ℝ} {n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hs₁ : 0 ≤ s₁Sq) (hs₂ : 0 ≤ s₂Sq)
    (hpos : 0 < s₁Sq ∨ 0 < s₂Sq) :
    min ((n₁ : ℝ) - 1) ((n₂ : ℝ) - 1) ≤ welchDF s₁Sq s₂Sq n₁ n₂ := by
  have hden := welchDF_denom_pos hn₁ hn₂ hpos
  have h1 : (0 : ℝ) < n₁ := by exact_mod_cast (by omega : 0 < n₁)
  have h2 : (0 : ℝ) < n₂ := by exact_mod_cast (by omega : 0 < n₂)
  have hd1 : (0 : ℝ) < (n₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
    linarith
  have hd2 : (0 : ℝ) < (n₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
    linarith
  set v₁ := s₁Sq / (n₁ : ℝ)
  set v₂ := s₂Sq / (n₂ : ℝ)
  set m := min ((n₁ : ℝ) - 1) ((n₂ : ℝ) - 1)
  have hv₁ : 0 ≤ v₁ := div_nonneg hs₁ (le_of_lt h1)
  have hv₂ : 0 ≤ v₂ := div_nonneg hs₂ (le_of_lt h2)
  unfold welchDF
  rw [le_div_iff₀ hden]
  have hle1 : m * (v₁ ^ 2 / ((n₁ : ℝ) - 1)) ≤ v₁ ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hd1, mul_comm (v₁ ^ 2)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg v₁)
  have hle2 : m * (v₂ ^ 2 / ((n₂ : ℝ) - 1)) ≤ v₂ ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hd2, mul_comm (v₂ ^ 2)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg v₂)
  have hcross : 0 ≤ 2 * v₁ * v₂ := mul_nonneg (mul_nonneg (by norm_num) hv₁) hv₂
  calc
    m * (v₁ ^ 2 / ((n₁ : ℝ) - 1) + v₂ ^ 2 / ((n₂ : ℝ) - 1))
        = m * (v₁ ^ 2 / ((n₁ : ℝ) - 1)) + m * (v₂ ^ 2 / ((n₂ : ℝ) - 1)) := by ring
    _ ≤ v₁ ^ 2 + v₂ ^ 2 := add_le_add hle1 hle2
    _ ≤ v₁ ^ 2 + 2 * v₁ * v₂ + v₂ ^ 2 := by linarith
    _ = (v₁ + v₂) ^ 2 := by ring

/-- **Welch–Satterthwaite Upper Bound (Cauchy–Schwarz)**: `welchDF ≤ (n₁ - 1) + (n₂ - 1)`. -/
theorem welchDF_le_add {s₁Sq s₂Sq : ℝ} {n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hpos : 0 < s₁Sq ∨ 0 < s₂Sq) :
    welchDF s₁Sq s₂Sq n₁ n₂ ≤ ((n₁ : ℝ) - 1) + ((n₂ : ℝ) - 1) := by
  have hden := welchDF_denom_pos hn₁ hn₂ hpos
  have hd1 : (0 : ℝ) < (n₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
    linarith
  have hd2 : (0 : ℝ) < (n₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
    linarith
  set v₁ := s₁Sq / (n₁ : ℝ)
  set v₂ := s₂Sq / (n₂ : ℝ)
  set d₁ := (n₁ : ℝ) - 1
  set d₂ := (n₂ : ℝ) - 1
  unfold welchDF
  rw [div_le_iff₀ hden]
  have hsq : 0 ≤ (v₁ * d₂ - v₂ * d₁) ^ 2 := sq_nonneg _
  have hprod : 0 < d₁ * d₂ := mul_pos hd1 hd2
  have hkey : (v₁ + v₂) ^ 2 * (d₁ * d₂) ≤ (d₁ + d₂) * (v₁ ^ 2 * d₂ + v₂ ^ 2 * d₁) := by
    nlinarith
  have heq : (d₁ + d₂) * (v₁ ^ 2 / d₁ + v₂ ^ 2 / d₂) =
      (d₁ + d₂) * (v₁ ^ 2 * d₂ + v₂ ^ 2 * d₁) / (d₁ * d₂) := by
    field_simp [ne_of_gt hd1, ne_of_gt hd2]
  rw [heq, le_div_iff₀ hprod]
  exact hkey

/-- **Paper Sample-Size Specialization (`main.tex:226`)**: For equal sample sizes `n₁ = n₂ = 40`,
the Welch–Satterthwaite degrees of freedom satisfy `39 ≤ ν ≤ 78`. -/
theorem paper_welch_df_bounds {s₁Sq s₂Sq : ℝ} (hs₁ : 0 ≤ s₁Sq) (hs₂ : 0 ≤ s₂Sq)
    (hpos : 0 < s₁Sq ∨ 0 < s₂Sq) :
    39 ≤ welchDF s₁Sq s₂Sq 40 40 ∧ welchDF s₁Sq s₂Sq 40 40 ≤ 78 := by
  have hlo := welchDF_ge_min (by decide : 2 ≤ 40) (by decide : 2 ≤ 40) hs₁ hs₂ hpos
  have hhi := welchDF_le_add (by decide : 2 ≤ 40) (by decide : 2 ≤ 40) hpos
  norm_num at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **Paper Decision Check (`main.tex:226, 261`)**: The reported one-tailed $p$-value
`p = 0.0002175` satisfies `p < 0.01`, rejecting the null hypothesis `H_0` at `α = 0.01`. -/
theorem paper_welch_rejects_null :
    welchRejectsNull (2175 / 10000000 : ℝ) (1 / 100 : ℝ) := by
  unfold welchRejectsNull
  norm_num

/-- Positive percentage improvement is equivalent to strictly faster runtime (`tAbs < tBasic`)
whenever `tBasic > 0` (`main.tex:236, 269`). -/
theorem percentImprovement_pos_iff {tBasic tAbs : ℝ} (hpos : 0 < tBasic) :
    0 < percentImprovement tBasic tAbs ↔ tAbs < tBasic := by
  unfold percentImprovement
  constructor
  · intro h
    have hdiv : 0 < (tBasic - tAbs) / tBasic := by linarith
    have hsub : 0 < tBasic - tAbs := (div_pos_iff_of_pos_right hpos).mp hdiv
    linarith
  · intro hlt
    have hdiv : 0 < (tBasic - tAbs) / tBasic := div_pos (sub_pos.mpr hlt) hpos
    linarith

/-- Positive runtimes yield strictly less than `100%` improvement. -/
theorem percentImprovement_lt_hundred {tBasic tAbs : ℝ} (hb : 0 < tBasic) (ha : 0 < tAbs) :
    percentImprovement tBasic tAbs < 100 := by
  unfold percentImprovement
  have hdiv : (tBasic - tAbs) / tBasic < 1 := by
    rw [div_lt_one hb]
    linarith
  linarith

end Papers.arxiv_2504_04302

end
