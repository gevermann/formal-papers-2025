module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Numerical Considerations
   in Weighted Model Counting", arXiv:2508.06264 (v1), https://arxiv.org/abs/2508.06264v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat
public import Papers.arxiv_2508_06264.ApproximationAndIntervals

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Extended-Range Double (ERD) Floating-Point Representation (`arXiv:2508.06264v1`)

Formalizes Section 7 (`\label{sect:erd}`, lines 1568–1628) and the exponent-range analysis in
Section 3 (`\label{sect:background:numbers}`, lines 508–553) of
Randal E. Bryant, *Numerical Considerations in Weighted Model Counting* (`arXiv:2508.06264v1`),
under standard Lean axioms: normal IEEE-754 doubles (`NormalIEEE64`) embedding into
`FloatingPoint.IsFiniteBinaryFloat binary64Format` with left-binary-point exponent range
$[-1021, 1024]$ and overflow/underflow of $10^{\pm 1000}$, canonical `ERD` normalization and
`HasInt64Exp` encoding of extreme counts $(2 \cdot 10^{1000})^{10^{12}}$ and
$(10^{-1000})^{10^{12}}$, the MPF 64-bit signed exponent range covering $10^{\pm 10^{18}}$,
binary, batch ($n \le 1023$), and arbitrary-length sequential `ERD` products with rounding-depth
and relative-error bounds, and 5-branch `ERD` addition matching `rnBinade 53` with sharp cutoff
at $e_1 - e_2 = 54$.

## Main declarations

- `Papers.arxiv_2508_06264.NormalIEEE64`, `Papers.arxiv_2508_06264.NormalIEEE64.fexp`,
  `Papers.arxiv_2508_06264.NormalIEEE64.ffrac`, `Papers.arxiv_2508_06264.NormalIEEE64.fsgn`,
  `Papers.arxiv_2508_06264.NormalIEEE64.isFiniteBinaryFloat`,
  `Papers.arxiv_2508_06264.NormalIEEE64.smallestNormal_le_abs`,
  `Papers.arxiv_2508_06264.NormalIEEE64.abs_le_largestFinite`,
  `Papers.arxiv_2508_06264.NormalIEEE64.ofNonzero`,
  `Papers.arxiv_2508_06264.NormalIEEE64.ofNonzero_val`,
  `Papers.arxiv_2508_06264.NormalIEEE64.exists_leftPoint_repr`,
  `Papers.arxiv_2508_06264.NormalIEEE64.ten_pow_thousand_overflow`,
  `Papers.arxiv_2508_06264.NormalIEEE64.ten_pow_neg_thousand_underflow`.
- `Papers.arxiv_2508_06264.ERD`, `Papers.arxiv_2508_06264.ERD.toReal`,
  `Papers.arxiv_2508_06264.ERD.HasInt64Exp`, `Papers.arxiv_2508_06264.ERD.IsNormalized`,
  `Papers.arxiv_2508_06264.ERD.normalize`, `Papers.arxiv_2508_06264.ERD.ofReal`,
  `Papers.arxiv_2508_06264.ERD.eq_of_isNormalized_of_toReal_eq`,
  `Papers.arxiv_2508_06264.ERD.hasInt64Exp_ofReal_extreme_upper`,
  `Papers.arxiv_2508_06264.ERD.hasInt64Exp_ofReal_extreme_lower`,
  `Papers.arxiv_2508_06264.mpf_int64Exp_covers_ten_pow_ten_pow_18`,
  `Papers.arxiv_2508_06264.approxError_erd_ofReal_le`.
- `Papers.arxiv_2508_06264.ERD.mul`, `Papers.arxiv_2508_06264.ERD.toReal_mul`,
  `Papers.arxiv_2508_06264.approxError_erd_mul_le`,
  `Papers.arxiv_2508_06264.ERD.sigProdExact_bounds`,
  `Papers.arxiv_2508_06264.ERD.sigProdFl_in_normal_range`,
  `Papers.arxiv_2508_06264.ERD.exists_batch_sigProd_overflow`,
  `Papers.arxiv_2508_06264.ERD.batchMul`,
  `Papers.arxiv_2508_06264.ERD.isNormalized_batchMul`,
  `Papers.arxiv_2508_06264.ERD.toReal_batchMul`,
  `Papers.arxiv_2508_06264.ERD.hasRoundDepth_batchMul`,
  `Papers.arxiv_2508_06264.ERD.approxError_batchMul_le`,
  `Papers.arxiv_2508_06264.ERD.seqMul`,
  `Papers.arxiv_2508_06264.ERD.isNormalized_seqMul`,
  `Papers.arxiv_2508_06264.ERD.hasRoundDepth_seqMul`.
- `Papers.arxiv_2508_06264.ERD.add`, `Papers.arxiv_2508_06264.ERD.toReal_add`,
  `Papers.arxiv_2508_06264.approxError_erd_add_le`,
  `Papers.arxiv_2508_06264.erd_add_cutoff_54_sharp`.

## Source correspondence

- Section 3 (`\label{sect:background:numbers}`, lines 508–553) and
  Section 7 (`\label{sect:erd}`, lines 1571–1600): `NormalIEEE64`,
  `NormalIEEE64.isFiniteBinaryFloat`, `NormalIEEE64.smallestNormal_le_abs`,
  `NormalIEEE64.abs_le_largestFinite`, `NormalIEEE64.ofNonzero`,
  `NormalIEEE64.exists_leftPoint_repr`, `ERD`, `ERD.normalize`, `ERD.ofReal`,
  `ERD.hasInt64Exp_ofReal_extreme_upper`, `ERD.hasInt64Exp_ofReal_extreme_lower`,
  `mpf_int64Exp_covers_ten_pow_ten_pow_18`.
- Section 7 (`\label{sect:erd}`, lines 1601–1620): `ERD.mul`, `ERD.sigProdFl_in_normal_range`,
  `ERD.exists_batch_sigProd_overflow`, `ERD.batchMul`, `ERD.toReal_batchMul`,
  `ERD.hasRoundDepth_batchMul`, `ERD.approxError_batchMul_le`, `ERD.seqMul`,
  `ERD.hasRoundDepth_seqMul`, `ERD.add`, `ERD.toReal_add`, `erd_add_cutoff_54_sharp`.

## Formalization notes

None (line 1587 has a minor typo writing `\fexp(d)` before `1.0 \leq \ffrac(d) < 2.0`).
-/

public section

namespace Papers.arxiv_2508_06264

open FloatingPoint NumericalAnalysis

private lemma isBinaryFloat_mul_zpow_two {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (k : ℤ) : IsBinaryFloat p (x * (2 : ℝ) ^ k) :=
  (rnBinade_eq_self_iff hp).mp (by rw [rnBinade_mul_zpow_two, (rnBinade_eq_self_iff hp).mpr hx])
private lemma abs_rnBinade53 (x : ℝ) : |rnBinade 53 x| = rnBinade 53 |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by simpa using rnBinade_mono (by omega) hx)]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by simpa using rnBinade_mono (by omega) hx), rnBinade_neg]
private lemma binadeExponent_ge_of_zpow_le {x : ℝ} {k : ℤ} (hlo : (2 : ℝ) ^ k ≤ |x|) :
    k ≤ binadeExponent x := by
  have hx : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hlo)
  by_contra h
  linarith [abs_lt_zpow_binadeExponent_add_one hx,
    zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show binadeExponent x + 1 ≤ k by omega)]
private lemma binadeExponent_bounds_of_zpow_bounds {x : ℝ} {k₁ k₂ : ℤ}
    (hlo : (2 : ℝ) ^ k₁ ≤ |x|) (hhi : |x| ≤ (2 : ℝ) ^ k₂) :
    x ≠ 0 ∧ k₁ ≤ binadeExponent x ∧ binadeExponent x ≤ k₂ := by
  have hx : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hlo)
  refine ⟨hx, binadeExponent_ge_of_zpow_le hlo, ?_⟩; by_contra h
  linarith [zpow_binadeExponent_le_abs hx,
    zpow_lt_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show k₂ < k₂ + 1 by omega),
    zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show k₂ + 1 ≤ binadeExponent x by omega)]
private lemma rnBinade53_bounds_of_zpow_bounds {w : ℝ} {k₁ k₂ : ℤ}
    (hlo : (2 : ℝ) ^ k₁ ≤ |w|) (hhi : |w| ≤ (2 : ℝ) ^ k₂) :
    rnBinade 53 w ≠ 0 ∧ (2 : ℝ) ^ k₁ ≤ |rnBinade 53 w| ∧ |rnBinade 53 w| ≤ (2 : ℝ) ^ k₂ ∧
      k₁ ≤ binadeExponent (rnBinade 53 w) ∧ binadeExponent (rnBinade 53 w) ≤ k₂ := by
  have hp : 1 ≤ 53 := by omega
  have hr_lo : (2 : ℝ) ^ k₁ ≤ |rnBinade 53 w| := by
    rw [abs_rnBinade53, ← rnBinade_zpow_two hp k₁]; exact rnBinade_mono hp hlo
  have hr_hi : |rnBinade 53 w| ≤ (2 : ℝ) ^ k₂ := by
    rw [abs_rnBinade53, ← rnBinade_zpow_two hp k₂]; exact rnBinade_mono hp hhi
  obtain ⟨hne, he₁, he₂⟩ := binadeExponent_bounds_of_zpow_bounds hr_lo hr_hi
  exact ⟨hne, hr_lo, hr_hi, he₁, he₂⟩
private lemma binadeUlp53_of_mem_binade {z : ℝ} {k : ℤ}
    (hlo : (2 : ℝ) ^ k ≤ z) (hhi : z < (2 : ℝ) ^ (k + 1)) :
    binadeUlp 53 z = (2 : ℝ) ^ (k - 52) := by
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hlo
  have hexp : binadeExponent z = k := by
    rw [binadeExponent_eq_iff hz.ne', abs_of_pos hz]; exact ⟨hlo, hhi⟩
  rw [binadeUlp_of_ne_zero 53 hz.ne', hexp]; congr 1; omega
private lemma bernoulli_one_add_pow {x : ℝ} (hx : -1 ≤ x) :
    ∀ n : ℕ, 1 + (n : ℝ) * x ≤ (1 + x) ^ n
  | 0 => by simp
  | n + 1 => by
    have hmul := mul_le_mul_of_nonneg_right (bernoulli_one_add_pow hx n) (by linarith : 0 ≤ 1 + x)
    rw [pow_succ, Nat.cast_succ]; nlinarith [sq_nonneg x]

/-! ### Normal IEEE-754 double-precision floating-point values (`NormalIEEE64`) -/

/-- Normal IEEE-754 double (`p = 53`) float: `0` or unbiased exponent in `[-1022, 1023]`. -/
@[ext]
structure NormalIEEE64 where
  /-- Underlying real number represented by the IEEE double. -/
  val : ℝ
  /-- Significand membership on the radix-2 precision-53 grid. -/
  isFloat : IsBinaryFloat 53 val
  /-- Zero or normal unbiased exponent range `-1022 ≤ binadeExponent val ≤ 1023`. -/
  inRange : val = 0 ∨ (-1022 ≤ binadeExponent val ∧ binadeExponent val ≤ 1023)

namespace NormalIEEE64

/-- Exact zero as a `NormalIEEE64`. -/
def zero : NormalIEEE64 := ⟨0, isBinaryFloat_zero 53, Or.inl rfl⟩
/-- Exact unit `1` as a `NormalIEEE64`. -/
def one : NormalIEEE64 := ⟨1, isBinaryFloat_one (by omega), Or.inr ⟨by simp, by simp⟩⟩
/-- Underlying real value of `NormalIEEE64.zero`. -/
@[simp, grind =] theorem zero_val : zero.val = 0 := by rfl
/-- Underlying real value of `NormalIEEE64.one`. -/
@[simp, grind =] theorem one_val : one.val = 1 := by rfl
/-- `NormalIEEE64` is inhabited by `0`. -/
instance instInhabited : Inhabited NormalIEEE64 := ⟨zero⟩
/-- `NormalIEEE64` is nontrivial, witnessed by `0 ≠ 1`. -/
instance instNontrivial : Nontrivial NormalIEEE64 :=
  ⟨⟨zero, one, fun h ↦ by have := congrArg val h; norm_num at this⟩⟩

/-- Unbiased exponent `⌊log₂ |d|⌋` of a `NormalIEEE64` value (`0` at `d = 0`). -/
noncomputable def fexp (d : NormalIEEE64) : ℤ := binadeExponent d.val
/-- Definitional expansion of `NormalIEEE64.fexp`. -/
theorem fexp_def (d : NormalIEEE64) : d.fexp = binadeExponent d.val := by rfl
/-- Unbiased exponent of `NormalIEEE64.zero`. -/
@[simp, grind =] theorem fexp_zero : zero.fexp = 0 := by simp [fexp_def]
/-- Unbiased exponent of `NormalIEEE64.one`. -/
@[simp, grind =] theorem fexp_one : one.fexp = 0 := by simp [fexp_def]
/-- Nonzero `NormalIEEE64` values have unbiased exponent in `[-1022, 1023]`. -/
theorem fexp_bounds {d : NormalIEEE64} (hd : d.val ≠ 0) : -1022 ≤ d.fexp ∧ d.fexp ≤ 1023 :=
  d.inRange.resolve_left hd

/-- Normalized significand fraction `|d| * 2 ^ (-fexp d)` (`0` when `d = 0`). -/
noncomputable def ffrac (d : NormalIEEE64) : ℝ :=
  if d.val = 0 then 0 else |d.val| * (2 : ℝ) ^ (-d.fexp)
/-- Definitional expansion of `NormalIEEE64.ffrac`. -/
theorem ffrac_def (d : NormalIEEE64) :
    d.ffrac = if d.val = 0 then 0 else |d.val| * (2 : ℝ) ^ (-d.fexp) := by rfl
/-- Significand fraction of `NormalIEEE64.zero`. -/
@[simp, grind =] theorem ffrac_zero : zero.ffrac = 0 := by simp [ffrac_def]
/-- Evaluation of `NormalIEEE64.ffrac` for nonzero `d`. -/
theorem ffrac_of_ne_zero {d : NormalIEEE64} (hd : d.val ≠ 0) :
    d.ffrac = |d.val| * (2 : ℝ) ^ (-d.fexp) := by simp [ffrac_def, hd]
/-- Every nonzero `NormalIEEE64` has fraction `1 ≤ d.ffrac ∧ d.ffrac < 2`. -/
theorem ffrac_bounds {d : NormalIEEE64} (hd : d.val ≠ 0) : 1 ≤ d.ffrac ∧ d.ffrac < 2 := by
  have hz : (0 : ℝ) < (2 : ℝ) ^ (-binadeExponent d.val) := by positivity
  have h1 : (2 : ℝ) ^ binadeExponent d.val * (2 : ℝ) ^ (-binadeExponent d.val) = 1 := by
    rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have h2 : (2 : ℝ) ^ (binadeExponent d.val + 1) * (2 : ℝ) ^ (-binadeExponent d.val) = 2 := by
    rw [← zpow_add₀ (by norm_num), add_right_comm, add_neg_cancel, zero_add, zpow_one]
  rw [ffrac_of_ne_zero hd, fexp_def]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right (zpow_binadeExponent_le_abs hd) hz.le],
    by linarith [mul_lt_mul_of_pos_right (abs_lt_zpow_binadeExponent_add_one hd) hz]⟩

/-- Multiplicative sign factor (`1` for `0 ≤ d.val`, `-1` for `d.val < 0`). -/
noncomputable def fsgn (d : NormalIEEE64) : ℝ := if 0 ≤ d.val then 1 else -1
/-- Definitional expansion of `NormalIEEE64.fsgn`. -/
theorem fsgn_def (d : NormalIEEE64) : d.fsgn = if 0 ≤ d.val then 1 else -1 := by rfl
/-- Exact reconstruction `d.val = d.fsgn * d.ffrac * 2 ^ d.fexp` for every nonzero `d`. -/
theorem val_eq_fsgn_mul_ffrac_mul_zpow {d : NormalIEEE64} (hd : d.val ≠ 0) :
    d.val = d.fsgn * d.ffrac * (2 : ℝ) ^ d.fexp := by
  have hsgn : d.fsgn * |d.val| = d.val := by
    rw [fsgn_def]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]; ring
  rw [ffrac_of_ne_zero hd, mul_assoc, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel,
    zpow_zero, mul_one, hsgn]

/-- Strict upper magnitude bound `|d.val| < 2 ^ 1024` for all `NormalIEEE64` values. -/
theorem abs_val_lt (d : NormalIEEE64) : |d.val| < ((2 ^ 1024 : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
  by_cases hd : d.val = 0
  · rw [hd, abs_zero]; positivity
  · have hf : binadeExponent d.val ≤ 1023 := by rw [← fexp_def]; exact (d.fexp_bounds hd).2
    exact lt_of_lt_of_le (abs_lt_zpow_binadeExponent_add_one hd)
      (zpow_le_zpow_right₀ (by norm_num) (by omega))
/-- Positive lower magnitude bound `2 ^ (-1022) ≤ |d.val|` for every nonzero `NormalIEEE64`. -/
theorem zpow_le_abs_val {d : NormalIEEE64} (hd : d.val ≠ 0) : (2 : ℝ) ^ (-1022 : ℤ) ≤ |d.val| :=
  le_trans (zpow_le_zpow_right₀ (by norm_num) (d.fexp_bounds hd).1) (zpow_binadeExponent_le_abs hd)

/-- Every `NormalIEEE64` value is a finite IEEE-754 binary64 float
(`IsFiniteBinaryFloat binary64Format`). -/
theorem isFiniteBinaryFloat (d : NormalIEEE64) : IsFiniteBinaryFloat binary64Format d.val := by
  rcases (isBinaryFloat_iff 53 d.val).mp d.isFloat with hd0 | ⟨e, m, hm_lo, hm_hi, hval⟩
  · exact Or.inl hd0
  · simp only [Nat.cast_ofNat] at hval
    have hm_pos : (0 : ℝ) < (m.natAbs : ℝ) := Nat.cast_pos.mpr (by omega)
    have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (53 : ℤ)) := zpow_pos (by norm_num) _
    have habs_val : |d.val| = (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (53 : ℤ)) := by
      rw [hval, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, abs_of_pos hz_pos]
    have hd_ne : d.val ≠ 0 := abs_pos.mp (habs_val ▸ mul_pos hm_pos hz_pos)
    have hexp_eq : binadeExponent d.val = e := by
      rw [binadeExponent_eq_iff hd_ne, habs_val]
      have he0 : (2 : ℝ) ^ e = ((2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (e + 1 - (53 : ℤ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      have he1 : (2 : ℝ) ^ (e + 1) = ((2 ^ 53 : ℕ) : ℝ) * (2 : ℝ) ^ (e + 1 - (53 : ℤ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      exact ⟨he0 ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_lo) hz_pos.le,
        he1 ▸ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hm_hi) hz_pos⟩
    have hbds := d.fexp_bounds hd_ne
    rw [fexp_def, hexp_eq] at hbds
    have hparams := binary64Format_params
    refine Or.inr (Or.inl ⟨e, m, ?_, ?_, ?_, ?_, ?_⟩)
    · linarith [hparams.2.2.1]
    · linarith [hparams.2.2.2]
    · simpa [binary64Format_def] using hm_lo
    · simpa [binary64Format_def] using hm_hi
    · rw [hval, binary64Format_def]; congr 2; ring

/-- Every nonzero `NormalIEEE64` has magnitude at least `smallestNormal binary64Format`. -/
theorem smallestNormal_le_abs {d : NormalIEEE64} (hd : d.val ≠ 0) :
    smallestNormal binary64Format ≤ |d.val| := by
  have hmin : smallestNormal binary64Format = (2 : ℝ) ^ (-1022 : ℤ) := by
    rw [smallestNormal_def, binary64Format_params.2.2.1]
  rw [hmin]
  exact d.zpow_le_abs_val hd

/-- Every `NormalIEEE64` has magnitude at most `largestFinite binary64Format`. -/
theorem abs_le_largestFinite (d : NormalIEEE64) : |d.val| ≤ largestFinite binary64Format :=
  abs_le_largestFinite_of_isFiniteBinaryFloat d.isFiniteBinaryFloat

/-- Construct a `NormalIEEE64` from a precision-53 binary float whose binade exponent lies in
`[-1022, 1023]`. -/
def ofNonzero {x : ℝ} (hx_fl : IsBinaryFloat 53 x)
    (hx_lo : -1022 ≤ binadeExponent x) (hx_hi : binadeExponent x ≤ 1023) : NormalIEEE64 :=
  ⟨x, hx_fl, Or.inr ⟨hx_lo, hx_hi⟩⟩

/-- Underlying real value of `NormalIEEE64.ofNonzero`. -/
@[simp, grind =] theorem ofNonzero_val {x : ℝ} (hx_fl : IsBinaryFloat 53 x)
    (hx_lo : -1022 ≤ binadeExponent x) (hx_hi : binadeExponent x ≤ 1023) :
    (ofNonzero hx_fl hx_lo hx_hi).val = x := by rfl

/-- Every `NormalIEEE64` has magnitude strictly below `10 ^ 1000` (overflowing IEEE double). -/
theorem ten_pow_thousand_overflow (d : NormalIEEE64) : |d.val| < ((10 ^ 1000 : ℕ) : ℝ) := by
  have h10 : (1.798 : ℝ) * (10 : ℝ) ^ (308 : ℤ) < ((10 ^ 1000 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
    calc (1.798 : ℝ) * (10 : ℝ) ^ (308 : ℤ)
        < (10 : ℝ) * (10 : ℝ) ^ (999 : ℤ) :=
          mul_lt_mul'' (by norm_num) (zpow_lt_zpow_right₀ (by norm_num) (by omega))
            (by norm_num) (by positivity)
      _ = (10 : ℝ) ^ ((1000 : ℕ) : ℤ) := by
          rw [← zpow_one_add₀ (by norm_num)]; congr 1
  exact lt_of_le_of_lt d.abs_le_largestFinite (lt_trans binary64_largestFinite_bounds.2 h10)

/-- Nonzero `NormalIEEE64` values have magnitude strictly above `(10 ^ 1000)⁻¹ = 10 ^ (-1000)`. -/
theorem ten_pow_neg_thousand_underflow {d : NormalIEEE64} (hd : d.val ≠ 0) :
    (((10 ^ 1000 : ℕ) : ℝ))⁻¹ < |d.val| := by
  have h10 : (((10 ^ 1000 : ℕ) : ℝ))⁻¹ < (2.224 : ℝ) * (10 : ℝ) ^ (-308 : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_neg]
    calc (10 : ℝ) ^ (-((1000 : ℕ) : ℤ))
        ≤ (10 : ℝ) ^ (-308 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ < (2.224 : ℝ) * (10 : ℝ) ^ (-308 : ℤ) :=
          lt_mul_of_one_lt_left (by positivity) (by norm_num)
  exact lt_of_lt_of_le (lt_trans h10 binary64_smallestNormal_bounds.1)
    (d.smallestNormal_le_abs hd)

/-- Every `NormalIEEE64` admits the left-binary-point encoding
$d = (-1)^s \cdot (k \cdot 2^{-53}) \cdot 2^e$ with $s \in \{0, 1\}$, $0 \le k \le 2^{53} - 1$,
and exponent range $-1021 \le e \le 1024$ (`e = d.fexp + 1` when $d \neq 0$). -/
theorem exists_leftPoint_repr (d : NormalIEEE64) :
    ∃ (s k : ℕ) (e : ℤ), s ≤ 1 ∧ k ≤ 2 ^ 53 - 1 ∧ -1021 ≤ e ∧ e ≤ 1024 ∧
      d.val = (-1 : ℝ) ^ s * ((k : ℝ) * (2 : ℝ) ^ (-53 : ℤ)) * (2 : ℝ) ^ e := by
  rcases (isBinaryFloat_iff 53 d.val).mp d.isFloat with hd0 | ⟨e₀, m, hm_lo, hm_hi, hval⟩
  · exact ⟨0, 0, 0, by omega, by omega, by omega, by omega, by simp [hd0]⟩
  · simp only [Nat.cast_ofNat] at hval
    set k := m.natAbs
    have hm_abs_eq : |(m : ℝ)| = (k : ℝ) := by
      by_cases hm0 : 0 ≤ m
      · have h1 : m = (k : ℤ) := by omega
        rw [h1, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      · have h1 : m = -(k : ℤ) := by omega
        rw [h1, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (e₀ + 1 - (53 : ℤ)) := zpow_pos (by norm_num) _
    have habs_val : |d.val| = (m.natAbs : ℝ) * (2 : ℝ) ^ (e₀ + 1 - (53 : ℤ)) := by
      rw [hval, abs_mul, hm_abs_eq, abs_of_pos hz_pos]
    have hd_ne : d.val ≠ 0 := by
      have hm_pos : (0 : ℝ) < (m.natAbs : ℝ) := Nat.cast_pos.mpr (by omega)
      exact abs_pos.mp (habs_val ▸ mul_pos hm_pos hz_pos)
    have hexp_eq : binadeExponent d.val = e₀ := by
      rw [binadeExponent_eq_iff hd_ne, habs_val]
      have hlo_cast : ((2 ^ 52 : ℕ) : ℝ) ≤ (m.natAbs : ℝ) := Nat.cast_le.mpr hm_lo
      have hhi_cast : (m.natAbs : ℝ) < ((2 ^ 53 : ℕ) : ℝ) := Nat.cast_lt.mpr hm_hi
      have he0 : (2 : ℝ) ^ e₀ = ((2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (e₀ + 1 - (53 : ℤ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      have he1 : (2 : ℝ) ^ (e₀ + 1) = ((2 ^ 53 : ℕ) : ℝ) * (2 : ℝ) ^ (e₀ + 1 - (53 : ℤ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      exact ⟨he0 ▸ mul_le_mul_of_nonneg_right hlo_cast hz_pos.le,
        he1 ▸ mul_lt_mul_of_pos_right hhi_cast hz_pos⟩
    have hexp_bds := d.fexp_bounds hd_ne
    rw [fexp_def, hexp_eq] at hexp_bds
    refine ⟨if 0 ≤ m then 0 else 1, m.natAbs, e₀ + 1,
      by split_ifs <;> omega, by omega, by omega, by omega, ?_⟩
    have hm_sgn : (-1 : ℝ) ^ (if 0 ≤ m then 0 else 1) * (m.natAbs : ℝ) = (m : ℝ) := by
      by_cases hm0 : 0 ≤ m
      · have h1 : (m.natAbs : ℤ) = m := by omega
        rw [ite_eq_left hm0, pow_zero, one_mul, ← Int.cast_natCast, h1]
      · have h1 : (m.natAbs : ℤ) = -m := by omega
        rw [ite_eq_right hm0, pow_one, ← Int.cast_natCast, h1, Int.cast_neg]; ring
    calc d.val = (m : ℝ) * (2 : ℝ) ^ (e₀ + 1 - (53 : ℤ)) := hval
      _ = ((-1 : ℝ) ^ (if 0 ≤ m then 0 else 1) * (m.natAbs : ℝ)) *
            ((2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (e₀ + 1)) := by
          rw [hm_sgn, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring
      _ = (-1 : ℝ) ^ (if 0 ≤ m then 0 else 1) *
            ((m.natAbs : ℝ) * (2 : ℝ) ^ (-53 : ℤ)) * (2 : ℝ) ^ (e₀ + 1) := by ring

end NormalIEEE64

/-! ### Extended-Range Double (`ERD`) representation, normalization, and encoding -/

/-- Extended-Range Double (`ERD`) floating-point pair `⟨d, e⟩` representing `d.val * 2 ^ e`. -/
@[ext]
structure ERD where
  /-- Normal IEEE-754 double-precision significand component. -/
  d : NormalIEEE64
  /-- Binary scale exponent (modeled as an integer; bounded by `HasInt64Exp` in 64-bit storage). -/
  e : ℤ

namespace ERD

/-- Canonical zero `⟨0.0, 0⟩` in `ERD`. -/
def zero : ERD := ⟨NormalIEEE64.zero, 0⟩
/-- Canonical unit `⟨1.0, 0⟩` in `ERD`. -/
def one : ERD := ⟨NormalIEEE64.one, 0⟩
/-- `ERD` is inhabited by `ERD.zero`. -/
instance instInhabited : Inhabited ERD := ⟨zero⟩
/-- `ERD` is nontrivial, witnessed by `ERD.zero ≠ ERD.one`. -/
instance instNontrivial : Nontrivial ERD :=
  ⟨⟨zero, one, fun h ↦ by have := congrArg (fun x ↦ x.d.val) h; norm_num [zero, one] at this⟩⟩

/-- Real value `d.val * 2 ^ e` represented by an `ERD` pair `⟨d, e⟩`. -/
noncomputable def toReal (x : ERD) : ℝ := x.d.val * (2 : ℝ) ^ x.e
/-- Definitional expansion of `ERD.toReal`. -/
theorem toReal_def (x : ERD) : x.toReal = x.d.val * (2 : ℝ) ^ x.e := by rfl
/-- Decoded real value of `ERD.zero`. -/
@[simp, grind =] theorem toReal_zero : zero.toReal = 0 := by simp [toReal_def, zero]
/-- Decoded real value of `ERD.one`. -/
@[simp, grind =] theorem toReal_one : one.toReal = 1 := by simp [toReal_def, one]

/-- Predicate asserting that `x.e` fits in a 64-bit signed integer `[-2 ^ 63, 2 ^ 63 - 1]`. -/
def HasInt64Exp (x : ERD) : Prop := -(2 ^ 63 : ℤ) ≤ x.e ∧ x.e ≤ 2 ^ 63 - 1
/-- Characterization of `ERD.HasInt64Exp`. -/
@[simp, grind =] theorem hasInt64Exp_iff (x : ERD) :
    x.HasInt64Exp ↔ -(2 ^ 63 : ℤ) ≤ x.e ∧ x.e ≤ 2 ^ 63 - 1 := by rfl

/-- An `ERD` pair `⟨d, e⟩` is normalized when either `d = 0 ∧ e = 0` or `d ≠ 0 ∧ d.fexp = 0`. -/
def IsNormalized (x : ERD) : Prop := (x.d.val = 0 ∧ x.e = 0) ∨ (x.d.val ≠ 0 ∧ x.d.fexp = 0)
/-- Characterization of `ERD.IsNormalized`. -/
@[simp, grind =] theorem isNormalized_iff (x : ERD) :
    x.IsNormalized ↔ (x.d.val = 0 ∧ x.e = 0) ∨ (x.d.val ≠ 0 ∧ x.d.fexp = 0) := by rfl
/-- `ERD.zero` is normalized. -/
theorem isNormalized_zero : zero.IsNormalized := Or.inl ⟨rfl, rfl⟩
/-- `ERD.one` is normalized. -/
theorem isNormalized_one : one.IsNormalized := Or.inr ⟨by norm_num [one], NormalIEEE64.fexp_one⟩

private lemma abs_d_bounds_of_isNormalized {x : ERD} (hx : x.IsNormalized) (hd : x.d.val ≠ 0) :
    x.d.fexp = 0 ∧ 1 ≤ |x.d.val| ∧ |x.d.val| < 2 := by
  have hf : x.d.fexp = 0 := (hx.resolve_left fun h ↦ hd h.1).2
  have hlo := zpow_binadeExponent_le_abs hd; have hhi := abs_lt_zpow_binadeExponent_add_one hd
  rw [← NormalIEEE64.fexp_def, hf, zpow_zero] at hlo
  rw [← NormalIEEE64.fexp_def, hf, zero_add, zpow_one] at hhi
  exact ⟨hf, hlo, hhi⟩

/-- Canonical normalization: `⟨0.0, 0⟩` if `d = 0`, else `⟨d * 2 ^ (-d.fexp), e + d.fexp⟩`. -/
noncomputable def normalize (x : ERD) : ERD :=
  if hd : x.d.val = 0 then zero
  else ⟨⟨x.d.val * (2 : ℝ) ^ (-x.d.fexp),
      isBinaryFloat_mul_zpow_two (by omega) x.d.isFloat (-x.d.fexp),
      Or.inr (by rw [binadeExponent_mul_zpow_two hd, NormalIEEE64.fexp_def]; omega)⟩,
    x.e + x.d.fexp⟩
/-- `ERD.normalize` always produces a normalized `ERD` pair. -/
theorem isNormalized_normalize (x : ERD) : x.normalize.IsNormalized := by
  unfold normalize; split_ifs with hd
  · exact isNormalized_zero
  · refine Or.inr ⟨mul_ne_zero hd (by positivity), ?_⟩
    rw [NormalIEEE64.fexp_def, binadeExponent_mul_zpow_two hd, NormalIEEE64.fexp_def]; ring
/-- Normalization preserves the represented real value `toReal`. -/
@[simp, grind =] theorem toReal_normalize (x : ERD) : x.normalize.toReal = x.toReal := by
  unfold normalize; split_ifs with hd
  · simp [toReal_def, zero, hd]
  · rw [toReal_def, toReal_def, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
/-- Normalized `ERD` values are fixed points of `ERD.normalize`. -/
theorem normalize_eq_self_of_isNormalized {x : ERD} (hx : x.IsNormalized) : x.normalize = x := by
  rcases hx with ⟨hd, he⟩ | ⟨hd, hf⟩
  · unfold normalize; rw [dite_eq_left hd]; ext <;> simp [zero, hd, he]
  · unfold normalize; rw [dite_eq_right hd]; ext <;> simp [hf]
/-- Canonical uniqueness: two normalized `ERD` pairs representing the same real number are equal. -/
theorem eq_of_isNormalized_of_toReal_eq {x y : ERD} (hx : x.IsNormalized)
    (hy : y.IsNormalized) (heq : x.toReal = y.toReal) : x = y := by
  rcases hx with ⟨hx0, hxe⟩ | ⟨hx0, hxf⟩
  · have hy0 : y.d.val = 0 := by
      rw [toReal_def, hx0, zero_mul, toReal_def] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_right (by positivity)
    rcases hy with ⟨_, hye⟩ | ⟨hy_ne, _⟩
    · ext <;> simp [hx0, hy0, hxe, hye]
    · exact (hy_ne hy0).elim
  · have hx_ne : x.toReal ≠ 0 := by rw [toReal_def]; exact mul_ne_zero hx0 (by positivity)
    have hy0 : y.d.val ≠ 0 := fun h ↦ hx_ne (by rw [heq, toReal_def, h, zero_mul])
    have hyf : y.d.fexp = 0 := (hy.resolve_left fun h ↦ hy0 h.1).2
    have hbx : binadeExponent x.toReal = x.e := by
      rw [toReal_def, binadeExponent_mul_zpow_two hx0, ← NormalIEEE64.fexp_def, hxf, zero_add]
    have hby : binadeExponent y.toReal = y.e := by
      rw [toReal_def, binadeExponent_mul_zpow_two hy0, ← NormalIEEE64.fexp_def, hyf, zero_add]
    have he_eq : x.e = y.e := by rw [← hbx, heq, hby]
    rw [toReal_def, toReal_def, he_eq] at heq
    ext; exacts [mul_right_cancel₀ (by positivity) heq, he_eq]

/-- Canonical encoding of a real number `v` into normalized `ERD` via `rnBinade 53 v`. -/
noncomputable def ofReal (v : ℝ) : ERD :=
  if hr : rnBinade 53 v = 0 then zero
  else
    let e := binadeExponent (rnBinade 53 v)
    ⟨⟨rnBinade 53 v * (2 : ℝ) ^ (-e),
        isBinaryFloat_mul_zpow_two (by omega) (isBinaryFloat_rnBinade (by omega) v) (-e),
        Or.inr (by rw [binadeExponent_mul_zpow_two hr]; omega)⟩, e⟩
/-- `ERD.ofReal v` is always normalized. -/
theorem isNormalized_ofReal (v : ℝ) : (ofReal v).IsNormalized := by
  unfold ofReal; split_ifs with hr
  · exact isNormalized_zero
  · refine Or.inr ⟨mul_ne_zero hr (by positivity), ?_⟩
    rw [NormalIEEE64.fexp_def, binadeExponent_mul_zpow_two hr]; ring
/-- `ERD.ofReal v` decodes to `rnBinade 53 v`. -/
@[simp, grind =] theorem toReal_ofReal (v : ℝ) : (ofReal v).toReal = rnBinade 53 v := by
  unfold ofReal; split_ifs with hr
  · simp [hr]
  · dsimp only
    rw [toReal_def, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]

private lemma ten_pow_1000_le_two_pow_4000 : (10 : ℝ) ^ (1000 : ℤ) ≤ (2 : ℝ) ^ (4000 : ℤ) := by
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10)
    (by norm_num : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℤ)) 1000
  have hr : ((2 : ℝ) ^ (4 : ℤ)) ^ (1000 : ℕ) = (2 : ℝ) ^ (4000 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  rwa [← zpow_natCast, hr] at hp
private lemma hasInt64Exp_ofReal_of_zpow_bounds {v : ℝ} {k₁ k₂ : ℤ} (hv_pos : 0 < v)
    (hlo : (2 : ℝ) ^ k₁ ≤ v) (hhi : v ≤ (2 : ℝ) ^ k₂)
    (hk₁ : -(2 ^ 63 : ℤ) < k₁) (hk₂ : k₂ ≤ 2 ^ 63 - 1) :
    0 < (ofReal v).toReal ∧ (ofReal v).HasInt64Exp ∧ |(ofReal v).e| < (2 ^ 63 : ℤ) := by
  rw [← abs_of_pos hv_pos] at hlo hhi
  obtain ⟨hne, _, _, he_lo, he_hi⟩ := rnBinade53_bounds_of_zpow_bounds hlo hhi
  have he_eq : (ofReal v).e = binadeExponent (rnBinade 53 v) := by
    unfold ofReal; rw [dite_eq_right hne]
  have hpos : 0 < (ofReal v).toReal := by
    rw [toReal_ofReal]
    exact lt_of_le_of_ne (by simpa using rnBinade_mono (by omega : 1 ≤ 53) hv_pos.le) (Ne.symm hne)
  rw [hasInt64Exp_iff, he_eq, abs_lt]
  exact ⟨hpos, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Extreme count `(2 * 10 ^ 1000) ^ (10 ^ 12)` encodes positively in `ERD` within `HasInt64Exp`. -/
theorem hasInt64Exp_ofReal_extreme_upper :
    let v := (2 * (10 : ℝ) ^ (1000 : ℤ)) ^ (10 ^ 12)
    0 < (ofReal v).toReal ∧ (ofReal v).HasInt64Exp ∧ |(ofReal v).e| < (2 ^ 63 : ℤ) := by
  intro v
  have hbase_lo : (1 : ℝ) ≤ 2 * (10 : ℝ) ^ (1000 : ℤ) := le_trans
    (one_le_zpow₀ (by norm_num) (by omega)) (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hbase_hi : 2 * (10 : ℝ) ^ (1000 : ℤ) ≤ (2 : ℝ) ^ (4001 : ℤ) := by
    rw [show (4001 : ℤ) = 1 + 4000 by omega, zpow_add₀ (by norm_num), zpow_one]
    exact mul_le_mul_of_nonneg_left ten_pow_1000_le_two_pow_4000 (by norm_num)
  have hpow := pow_le_pow_left₀ (by positivity) hbase_hi (10 ^ 12)
  have hr : ((2 : ℝ) ^ (4001 : ℤ)) ^ (10 ^ 12) = (2 : ℝ) ^ ((4001 : ℤ) * 10 ^ 12) := by
    rw [← zpow_natCast, ← zpow_mul]; push_cast; rfl
  rw [hr] at hpow
  have hlo : (2 : ℝ) ^ (0 : ℤ) ≤ v := by rw [zpow_zero]; exact one_le_pow₀ hbase_lo
  exact hasInt64Exp_ofReal_of_zpow_bounds (by positivity) hlo hpow (by norm_num) (by norm_num)
/-- Extreme count `(10 ^ (-1000)) ^ (10 ^ 12)` encodes positively in `ERD` within `HasInt64Exp`. -/
theorem hasInt64Exp_ofReal_extreme_lower :
    let v := ((10 : ℝ) ^ (-1000 : ℤ)) ^ (10 ^ 12)
    0 < (ofReal v).toReal ∧ (ofReal v).HasInt64Exp ∧ |(ofReal v).e| < (2 ^ 63 : ℤ) := by
  intro v
  have hinv : (2 : ℝ) ^ (-4000 : ℤ) ≤ (10 : ℝ) ^ (-1000 : ℤ) := by
    rw [zpow_neg, zpow_neg]; exact inv_anti₀ (by positivity) ten_pow_1000_le_two_pow_4000
  have hpow := pow_le_pow_left₀ (by positivity) hinv (10 ^ 12)
  have hr : ((2 : ℝ) ^ (-4000 : ℤ)) ^ (10 ^ 12) = (2 : ℝ) ^ (-(4000 : ℤ) * 10 ^ 12) := by
    rw [← zpow_natCast, ← zpow_mul]; push_cast; ring_nf
  rw [hr] at hpow
  have hhi : v ≤ (2 : ℝ) ^ (0 : ℤ) := by
    rw [zpow_zero]; exact pow_le_one₀ (by positivity)
      (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  exact hasInt64Exp_ofReal_of_zpow_bounds (by positivity) hpow hhi (by norm_num) (by norm_num)

/-! ### ERD multiplication and batch significand products -/

/-- Binary `ERD` multiplication: rounds normalized significand product in IEEE double precision. -/
noncomputable def mul (x y : ERD) : ERD :=
  let x' := x.normalize; let y' := y.normalize; let prod := x'.d.val * y'.d.val
  let dprod : NormalIEEE64 := ⟨rnBinade 53 prod, isBinaryFloat_rnBinade (by omega) prod,
    if h0 : prod = 0 then Or.inl (by simp [h0]) else Or.inr (by
      obtain ⟨_, hx1, hx2⟩ := abs_d_bounds_of_isNormalized (isNormalized_normalize x)
        (left_ne_zero_of_mul h0)
      obtain ⟨_, hy1, hy2⟩ := abs_d_bounds_of_isNormalized (isNormalized_normalize y)
        (right_ne_zero_of_mul h0)
      have hlo : (2 : ℝ) ^ (0 : ℤ) ≤ |prod| := by rw [zpow_zero, abs_mul]; nlinarith
      have hhi : |prod| ≤ (2 : ℝ) ^ (2 : ℤ) := by
        rw [abs_mul, show (2 : ℝ) ^ (2 : ℤ) = 2 * 2 by norm_num]
        exact mul_le_mul hx2.le hy2.le (abs_nonneg _) (by norm_num)
      have h := rnBinade53_bounds_of_zpow_bounds hlo hhi; omega)⟩
  (ERD.mk dprod (x'.e + y'.e)).normalize
/-- `ERD.mul x y` is always normalized. -/
theorem isNormalized_mul (x y : ERD) : (mul x y).IsNormalized := isNormalized_normalize _
/-- `ERD.mul x y` decodes to `rnBinade 53 (x.toReal * y.toReal)`. -/
@[simp, grind =] theorem toReal_mul (x y : ERD) :
    (mul x y).toReal = rnBinade 53 (x.toReal * y.toReal) := by
  unfold mul
  rw [toReal_normalize, toReal_def, ← rnBinade_mul_zpow_two, zpow_add₀ (by norm_num),
    show x.normalize.d.val * y.normalize.d.val * ((2 : ℝ) ^ x.normalize.e * (2 : ℝ) ^ y.normalize.e)
      = x.normalize.toReal * y.normalize.toReal by rw [toReal_def, toReal_def]; ring,
    toReal_normalize, toReal_normalize]

/-- Exact unnormalized product `∏ dᵢ` of the `NormalIEEE64` significands of a list of `ERD`s. -/
def sigProdExact (xs : List ERD) : ℝ := (xs.map (fun x ↦ x.d.val)).prod
/-- Sum `∑ eᵢ` of the binary scale exponents of a list of `ERD`s. -/
def expSum (xs : List ERD) : ℤ := (xs.map ERD.e).sum
/-- Left-to-right IEEE double significand product `∏ dᵢ` rounded at each step via `rnBinade 53`. -/
noncomputable def sigProdFl (xs : List ERD) : ℝ :=
  xs.foldl (fun acc x ↦ rnBinade 53 (acc * x.d.val)) 1
/-- Exact factorization `(xs.map ERD.toReal).prod = sigProdExact xs * 2 ^ expSum xs`. -/
theorem prod_toReal_eq_sigProdExact_mul_zpow (xs : List ERD) :
    (xs.map ERD.toReal).prod = sigProdExact xs * (2 : ℝ) ^ expSum xs := by
  unfold sigProdExact expSum; induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, toReal_def,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
/-- Nonempty normalized nonzero `ERD` lists satisfy `1 ≤ |sigProdExact xs| < 2 ^ xs.length`. -/
theorem sigProdExact_bounds {xs : List ERD} (hne : 1 ≤ xs.length)
    (hnorm : ∀ x ∈ xs, x.IsNormalized ∧ x.d.val ≠ 0) :
    1 ≤ |sigProdExact xs| ∧ |sigProdExact xs| < (2 : ℝ) ^ xs.length := by
  unfold sigProdExact; induction xs with
  | nil => simp at hne
  | cons x tl ih =>
    obtain ⟨_, hx_lo, hx_hi⟩ := abs_d_bounds_of_isNormalized (hnorm x List.mem_cons_self).1
      (hnorm x List.mem_cons_self).2
    cases tl with
    | nil => simpa using ⟨hx_lo, hx_hi⟩
    | cons y rest =>
      obtain ⟨htl_lo, htl_hi⟩ := ih (by simp) (fun z hz ↦ hnorm z (List.mem_cons_of_mem x hz))
      have hcons : |((x :: y :: rest).map (fun z ↦ z.d.val)).prod| =
          |x.d.val| * |((y :: rest).map (fun z ↦ z.d.val)).prod| := by simp [abs_mul]
      rw [hcons, show (x :: y :: rest).length = (y :: rest).length + 1 by simp, pow_succ']
      exact ⟨by nlinarith, mul_lt_mul'' hx_hi htl_hi (abs_nonneg _) (abs_nonneg _)⟩

private lemma foldl_rnBinade_bounds :
    ∀ (xs : List ERD) (acc : ℝ) (k : ℤ),
      IsBinaryFloat 53 acc → (2 : ℝ) ^ (0 : ℤ) ≤ |acc| → |acc| ≤ (2 : ℝ) ^ k →
      (∀ x ∈ xs, x.IsNormalized ∧ x.d.val ≠ 0) →
      let res := xs.foldl (fun a x ↦ rnBinade 53 (a * x.d.val)) acc
      IsBinaryFloat 53 res ∧ (2 : ℝ) ^ (0 : ℤ) ≤ |res| ∧ |res| ≤ (2 : ℝ) ^ (k + (xs.length : ℤ))
  | [], acc, _, hfl, hlo, hhi, _ => by simpa using ⟨hfl, hlo, hhi⟩
  | x :: tl, acc, k, _, hlo, hhi, hnorm => by
    obtain ⟨_, hx_lo, hx_hi⟩ := abs_d_bounds_of_isNormalized (hnorm x List.mem_cons_self).1
      (hnorm x List.mem_cons_self).2
    have hp_lo : (2 : ℝ) ^ (0 : ℤ) ≤ |acc * x.d.val| := by
      rw [abs_mul]; rw [zpow_zero] at hlo ⊢; nlinarith
    have hp_hi : |acc * x.d.val| ≤ (2 : ℝ) ^ (k + 1) := by
      rw [abs_mul, zpow_add_one₀ (by norm_num)]
      exact mul_le_mul hhi hx_hi.le (abs_nonneg _) (by positivity)
    obtain ⟨_, hr_lo, hr_hi, _, _⟩ := rnBinade53_bounds_of_zpow_bounds hp_lo hp_hi
    simpa [List.foldl_cons, List.length_cons, add_assoc, add_comm (1 : ℤ)] using
      foldl_rnBinade_bounds tl (rnBinade 53 (acc * x.d.val)) (k + 1)
        (isBinaryFloat_rnBinade (by omega) _) hr_lo hr_hi
        (fun z hz ↦ hnorm z (List.mem_cons_of_mem x hz))

/-- For `xs.length ≤ 1023` normalized nonzero `ERD`s, `sigProdFl xs` stays in `[1, 2 ^ 1023]`. -/
theorem sigProdFl_in_normal_range {xs : List ERD} (hlen : xs.length ≤ 1023)
    (hnorm : ∀ x ∈ xs, x.IsNormalized ∧ x.d.val ≠ 0) :
    IsBinaryFloat 53 (sigProdFl xs) ∧
      (2 : ℝ) ^ (0 : ℤ) ≤ |sigProdFl xs| ∧ |sigProdFl xs| ≤ (2 : ℝ) ^ (1023 : ℤ) ∧
      0 ≤ binadeExponent (sigProdFl xs) ∧ binadeExponent (sigProdFl xs) ≤ 1023 := by
  obtain ⟨hfl, hlo, hhi_len⟩ := foldl_rnBinade_bounds xs 1 0 (isBinaryFloat_one (by omega))
    (by norm_num) (by norm_num) hnorm
  have hhi : |sigProdFl xs| ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    le_trans hhi_len (zpow_le_zpow_right₀ (by norm_num) (by omega))
  obtain ⟨_, he₁, he₂⟩ := binadeExponent_bounds_of_zpow_bounds hlo hhi
  exact ⟨hfl, hlo, hhi, he₁, he₂⟩

private lemma foldl_rnBinade_lower_pos :
    ∀ (n : ℕ) (acc : ℝ) (x : ERD), 0 < acc → 0 < x.d.val →
      acc * (x.d.val * (1 - unitRoundoff 53)) ^ n ≤
        (List.replicate n x).foldl (fun a z ↦ rnBinade 53 (a * z.d.val)) acc
  | 0, acc, _, _, _ => by simp
  | n + 1, acc, x, hacc, hd => by
    obtain ⟨δ, hδ, hround⟩ := (isFloatRound_iff (unitRoundoff 53) (acc * x.d.val)
      (rnBinade 53 (acc * x.d.val))).mp (isFloatRound_rnBinade 53 (acc * x.d.val))
    have h1u : 0 < 1 - unitRoundoff 53 := by rw [unitRoundoff_def]; norm_num
    have hge : acc * x.d.val * (1 - unitRoundoff 53) ≤ rnBinade 53 (acc * x.d.val) := by
      rw [hround]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hδ).1]) (mul_pos hacc hd).le
    have hpos : 0 < rnBinade 53 (acc * x.d.val) :=
      lt_of_lt_of_le (mul_pos (mul_pos hacc hd) h1u) hge
    have hm := mul_le_mul_of_nonneg_right hge (pow_nonneg (mul_pos hd h1u).le n)
    simpa [List.replicate_succ, List.foldl_cons, pow_succ', mul_assoc] using
      le_trans hm (foldl_rnBinade_lower_pos n _ x hpos hd)

/-- **Batch significand overflow witness above `1023` operands**: for `n = 1025 > 1023` copies of
`d = 2 - binary64MachineEps`, both `sigProdExact xs` and `sigProdFl xs` exceed `2 ^ 1024`. -/
theorem exists_batch_sigProd_overflow :
    ∃ xs : List ERD, 1023 < xs.length ∧ (∀ x ∈ xs, x.IsNormalized ∧ x.d.val ≠ 0) ∧
      (2 : ℝ) ^ (1024 : ℤ) < sigProdExact xs ∧ (2 : ℝ) ^ (1024 : ℤ) < sigProdFl xs ∧
      1024 ≤ binadeExponent (sigProdFl xs) := by
  have hd_nz : (2 : ℝ) - binary64MachineEps ≠ 0 := by rw [binary64MachineEps_eq]; norm_num
  have hd_fl : IsBinaryFloat 53 (2 - binary64MachineEps) := by
    rw [isBinaryFloat_iff]
    refine Or.inr ⟨0, (2 ^ 53 - 1 : ℤ), by norm_num, by norm_num, ?_⟩
    rw [binary64MachineEps_eq]; norm_num
  have hd_bin : binadeExponent (2 - binary64MachineEps) = 0 := by
    rw [binadeExponent_eq_iff hd_nz, binary64MachineEps_eq]; norm_num
  let x : ERD := ⟨⟨2 - binary64MachineEps, hd_fl, Or.inr (by rw [hd_bin]; omega)⟩, 0⟩
  have hhalf : ∀ {m : ℕ}, m ≤ 4000 → (1 : ℝ) / 2 < (1 + (-unitRoundoff 53)) ^ m := fun {m} hm ↦ by
    have hu : unitRoundoff 53 = (2 : ℝ) ^ (-53 : ℤ) := by rw [unitRoundoff_def]; norm_num
    have hb := bernoulli_one_add_pow (by rw [hu]; norm_num : -1 ≤ -unitRoundoff 53) m
    have hm' : (m : ℝ) ≤ 4000 := by exact_mod_cast hm
    have h4 : (1 : ℝ) / 2 < 1 - 4000 * unitRoundoff 53 := by rw [hu]; norm_num
    nlinarith [unitRoundoff_pos 53]
  have hd_eq : x.d.val = 2 * (1 + (-unitRoundoff 53)) := by
    change 2 - binary64MachineEps = _
    rw [binary64MachineEps_def, machineEps_eq_two_mul_unitRoundoff]; ring
  have hd_pos : 0 < x.d.val := by
    change 0 < 2 - binary64MachineEps; rw [binary64MachineEps_eq]; norm_num
  suffices ∀ {N : ℕ}, 1025 ≤ N → N ≤ 2000 →
      (2 : ℝ) ^ (1024 : ℤ) < sigProdExact (List.replicate N x) ∧
        (2 : ℝ) ^ (1024 : ℤ) < sigProdFl (List.replicate N x) by
    obtain ⟨hex, hfl⟩ := this (N := 1025) le_rfl (by omega)
    exact ⟨List.replicate 1025 x, by rw [List.length_replicate]; omega,
      fun z hz ↦ (List.mem_replicate.mp hz).2 ▸ ⟨Or.inr ⟨hd_nz, hd_bin⟩, hd_nz⟩,
      hex, hfl, binadeExponent_ge_of_zpow_le (le_trans hfl.le (le_abs_self _))⟩
  intro N hN_lo hN_hi
  have h2_le : (2 : ℝ) ^ (1024 : ℤ) ≤ (2 : ℝ) ^ N * (1 / 2) := by
    have hsplit : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (1025 : ℤ) * (1 / 2) := by
      rw [show (1024 : ℤ) = (1025 : ℤ) + (-1 : ℤ) by omega, zpow_add₀ (by norm_num)]; norm_num
    rw [hsplit, ← zpow_natCast]
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)
  have hlow := foldl_rnBinade_lower_pos N 1 x zero_lt_one hd_pos
  rw [show 1 - unitRoundoff 53 = 1 + (-unitRoundoff 53) by ring, hd_eq, one_mul, mul_assoc,
    ← sq, mul_pow, ← pow_mul] at hlow
  refine ⟨?_, lt_of_le_of_lt h2_le
    (lt_of_lt_of_le (mul_lt_mul_of_pos_left (hhalf (by omega)) (by positivity)) hlow)⟩
  simp only [sigProdExact, List.map_replicate, List.prod_replicate, hd_eq, mul_pow]
  exact lt_of_le_of_lt h2_le (mul_lt_mul_of_pos_left (hhalf (by omega)) (by positivity))

private lemma foldl_rnBinade_perturbation :
    ∀ (xs : List ERD) (acc : ℝ),
      ∃ θ : ℝ, |θ| ≤ (1 + unitRoundoff 53) ^ xs.length - 1 ∧
        xs.foldl (fun a x ↦ rnBinade 53 (a * x.d.val)) acc =
          acc * (xs.map (fun x ↦ x.d.val)).prod * (1 + θ)
  | [], acc => ⟨0, by simp, by simp⟩
  | x :: tl, acc => by
    set u := unitRoundoff 53
    obtain ⟨δ, hδ, hrnd⟩ := (isFloatRound_iff u (acc * x.d.val)
      (rnBinade 53 (acc * x.d.val))).mp (isFloatRound_rnBinade 53 (acc * x.d.val))
    obtain ⟨θ', hθ', hih⟩ := foldl_rnBinade_perturbation tl (rnBinade 53 (acc * x.d.val))
    refine ⟨(1 + δ) * (1 + θ') - 1, ?_, ?_⟩
    · have hid : (1 + δ) * (1 + θ') - 1 = δ + θ' + δ * θ' := by ring
      have h1 : (1 + u) ^ (x :: tl).length - 1 =
          u + ((1 + u) ^ tl.length - 1) + u * ((1 + u) ^ tl.length - 1) := by
        rw [List.length_cons, pow_succ']; ring
      have hprod : |δ * θ'| ≤ u * ((1 + u) ^ tl.length - 1) := by
        rw [abs_mul]
        exact mul_le_mul hδ hθ' (abs_nonneg _) (unitRoundoff_pos 53).le
      rw [hid, h1]
      linarith [abs_add_le (δ + θ') (δ * θ'), abs_add_le δ θ']
    · simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [hih, hrnd]
      ring

private lemma foldl_rnBinade_sandwich :
    ∀ (xs : List ERD) (acc : ℝ),
      ∃ μ : ℝ, (1 - unitRoundoff 53) ^ xs.length ≤ μ ∧
        μ ≤ (1 + unitRoundoff 53) ^ xs.length ∧
        xs.foldl (fun a x ↦ rnBinade 53 (a * x.d.val)) acc =
          acc * (xs.map (fun x ↦ x.d.val)).prod * μ
  | [], acc => ⟨1, by simp, by simp, by simp⟩
  | x :: tl, acc => by
    set u := unitRoundoff 53
    have hu1 : u ≤ 1 := le_trans (unitRoundoff_le_half (by omega)) (by norm_num)
    obtain ⟨δ, hδ, hrnd⟩ := (isFloatRound_iff u (acc * x.d.val)
      (rnBinade 53 (acc * x.d.val))).mp (isFloatRound_rnBinade 53 (acc * x.d.val))
    obtain ⟨hδ_lo, hδ_hi⟩ := abs_le.mp hδ
    obtain ⟨μ', hμ'_lo, hμ'_hi, hih⟩ := foldl_rnBinade_sandwich tl (rnBinade 53 (acc * x.d.val))
    refine ⟨(1 + δ) * μ', ?_, ?_, ?_⟩
    · rw [List.length_cons, pow_succ']
      exact mul_le_mul (by linarith) hμ'_lo (pow_nonneg (by linarith) _) (by linarith)
    · rw [List.length_cons, pow_succ']
      exact mul_le_mul (by linarith) hμ'_hi (le_trans (pow_nonneg (by linarith) _) hμ'_lo)
        (by linarith [unitRoundoff_pos 53])
    · simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [hih, hrnd]
      ring

private lemma one_add_pow_sub_one_le_div_of_lt_one {u : ℝ} (hu0 : 0 ≤ u) :
    ∀ {n : ℕ}, (n : ℝ) * u < 1 → (1 + u) ^ n - 1 ≤ ((n : ℝ) * u) / (1 - (n : ℝ) * u)
  | 0, _ => by simp
  | n + 1, hn1 => by
    have hn : (n : ℝ) * u < 1 := by push_cast at hn1; linarith
    have ih := one_add_pow_sub_one_le_div_of_lt_one hu0 hn
    have hp0 : 0 < 1 - (n : ℝ) * u := sub_pos.mpr hn
    have hp1 : 0 < 1 - ((n + 1 : ℕ) : ℝ) * u := sub_pos.mpr hn1
    have hstep : (1 + u) ^ (n + 1) ≤ (1 + ((n : ℝ) * u) / (1 - (n : ℝ) * u)) * (1 + u) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hfrac : (1 + ((n : ℝ) * u) / (1 - (n : ℝ) * u)) * (1 + u) - 1 ≤
        (((n + 1 : ℕ) : ℝ) * u) / (1 - ((n + 1 : ℕ) : ℝ) * u) := by
      rw [sub_le_iff_le_add, div_add_one hp1.ne', le_div_iff₀ hp1]
      calc ((1 + ((n : ℝ) * u) / (1 - (n : ℝ) * u)) * (1 + u)) * (1 - ((n + 1 : ℕ) : ℝ) * u)
          = ((1 - (n : ℝ) * u + (n : ℝ) * u) / (1 - (n : ℝ) * u)) * (1 + u) *
              (1 - ((n + 1 : ℕ) : ℝ) * u) := by rw [one_add_div hp0.ne']
        _ = ((1 + u) * (1 - ((n + 1 : ℕ) : ℝ) * u)) / (1 - (n : ℝ) * u) := by ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * u + (1 - ((n + 1 : ℕ) : ℝ) * u) := by
            rw [div_le_iff₀ hp0]
            push_cast
            nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (sq_nonneg u)]
    linarith

/-- Batch `ERD` product for `xs.length ≤ 1023` normalized nonzero operands: accumulates the
rounded significand product `sigProdFl xs` and exponent sum `expSum xs` without intermediate
normalization, normalizing once at the end. -/
noncomputable def batchMul (xs : List ERD) (hlen : xs.length ≤ 1023)
    (hnorm : ∀ x ∈ xs, x.IsNormalized ∧ x.d.val ≠ 0) : ERD :=
  let h := sigProdFl_in_normal_range hlen hnorm
  (ERD.mk (NormalIEEE64.ofNonzero h.1 (by omega) h.2.2.2.2) (expSum xs)).normalize

/-- `ERD.batchMul` always produces a normalized `ERD` pair. -/
theorem isNormalized_batchMul (xs : List ERD) (hlen : xs.length ≤ 1023)
    (hnorm : ∀ x ∈ xs, x.IsNormalized ∧ x.d.val ≠ 0) :
    (batchMul xs hlen hnorm).IsNormalized :=
  isNormalized_normalize _

/-- `ERD.batchMul` decodes to `sigProdFl xs * 2 ^ expSum xs`. -/
@[simp, grind =] theorem toReal_batchMul (xs : List ERD) (hlen : xs.length ≤ 1023)
    (hnorm : ∀ x ∈ xs, x.IsNormalized ∧ x.d.val ≠ 0) :
    (batchMul xs hlen hnorm).toReal = sigProdFl xs * (2 : ℝ) ^ expSum xs := by
  unfold batchMul
  rw [toReal_normalize, toReal_def, NormalIEEE64.ofNonzero_val]

private lemma toReal_batchMul_eq_prod_mul_one_add (xs : List ERD) (hlen : xs.length ≤ 1023)
    (hnorm : ∀ x ∈ xs, x.IsNormalized ∧ x.d.val ≠ 0) :
    ∃ θ : ℝ, |θ| ≤ (1 + unitRoundoff 53) ^ xs.length - 1 ∧
      (batchMul xs hlen hnorm).toReal = (xs.map ERD.toReal).prod * (1 + θ) := by
  obtain ⟨θ, hθ, hfl⟩ := foldl_rnBinade_perturbation xs 1
  refine ⟨θ, hθ, ?_⟩
  rw [toReal_batchMul, prod_toReal_eq_sigProdExact_mul_zpow, sigProdFl, sigProdExact, hfl, one_mul]
  ring

/-- Rounding-depth sandwich bound (`HasRoundDepth (unitRoundoff 53) xs.length`) for
`ERD.batchMul` on nonnegative normalized nonzero `ERD` operands. -/
theorem hasRoundDepth_batchMul (xs : List ERD) (hlen : xs.length ≤ 1023)
    (hnorm : ∀ x ∈ xs, x.IsNormalized ∧ x.d.val ≠ 0)
    (hnonneg : ∀ x ∈ xs, 0 ≤ x.toReal) :
    0 ≤ (xs.map ERD.toReal).prod ∧
      ((xs.map ERD.toReal).prod = 0 ↔ (batchMul xs hlen hnorm).toReal = 0) ∧
      (1 - unitRoundoff 53) ^ xs.length * (xs.map ERD.toReal).prod ≤
        (batchMul xs hlen hnorm).toReal ∧
      (batchMul xs hlen hnorm).toReal ≤
        (1 + unitRoundoff 53) ^ xs.length * (xs.map ERD.toReal).prod := by
  have hv_nonneg : 0 ≤ (xs.map ERD.toReal).prod := by
    refine List.prod_nonneg fun y hy ↦ ?_
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hnonneg x hx
  obtain ⟨μ, hμ_lo, hμ_hi, hfl⟩ := foldl_rnBinade_sandwich xs 1
  have hval : (batchMul xs hlen hnorm).toReal = (xs.map ERD.toReal).prod * μ := by
    rw [toReal_batchMul, prod_toReal_eq_sigProdExact_mul_zpow, sigProdFl, sigProdExact, hfl,
      one_mul]
    ring
  have h1u : 0 < 1 - unitRoundoff 53 := by
    linarith [unitRoundoff_lt_one (by omega : 1 ≤ 53)]
  have hμ_pos : 0 < μ := lt_of_lt_of_le (pow_pos h1u _) hμ_lo
  refine ⟨hv_nonneg, ?_, ?_, ?_⟩
  · rw [hval, mul_eq_zero, or_iff_left hμ_pos.ne']
  · rw [hval, mul_comm ((xs.map ERD.toReal).prod)]
    exact mul_le_mul_of_nonneg_right hμ_lo hv_nonneg
  · rw [hval, mul_comm ((xs.map ERD.toReal).prod)]
    exact mul_le_mul_of_nonneg_right hμ_hi hv_nonneg

/-- Relative approximation error bound for `ERD.batchMul` whenever
`xs.length * unitRoundoff 53 < 1`. -/
theorem approxError_batchMul_le (xs : List ERD) (hlen : xs.length ≤ 1023)
    (hnorm : ∀ x ∈ xs, x.IsNormalized ∧ x.d.val ≠ 0)
    (hm : (xs.length : ℝ) * unitRoundoff 53 < 1) :
    approxError (batchMul xs hlen hnorm).toReal (xs.map ERD.toReal).prod ≤
      ((xs.length : ℝ) * unitRoundoff 53) / (1 - (xs.length : ℝ) * unitRoundoff 53) := by
  obtain ⟨θ, hθ, hval⟩ := toReal_batchMul_eq_prod_mul_one_add xs hlen hnorm
  refine le_trans (approxError_le_of_isFloatRound ((isFloatRound_iff _ _ _).mpr ⟨θ, hθ, hval⟩)) ?_
  exact one_add_pow_sub_one_le_div_of_lt_one (unitRoundoff_pos 53).le hm

/-- Sequential `ERD` product with intermediate normalization after every multiplication,
supporting arbitrary-length sequences (including `xs.length > 1023`). -/
noncomputable def seqMul (xs : List ERD) : ERD := xs.foldl ERD.mul ERD.one

private lemma isNormalized_foldl_mul :
    ∀ (xs : List ERD) (acc : ERD), acc.IsNormalized → (xs.foldl ERD.mul acc).IsNormalized
  | [], _, hacc => hacc
  | x :: tl, acc, _ => isNormalized_foldl_mul tl (ERD.mul acc x) (isNormalized_mul acc x)

/-- `ERD.seqMul` always produces a normalized `ERD` pair. -/
theorem isNormalized_seqMul (xs : List ERD) : (seqMul xs).IsNormalized :=
  isNormalized_foldl_mul xs ERD.one isNormalized_one

private lemma roundDepth_foldl_mul :
    ∀ (xs : List ERD) (acc : ERD) (m : ℕ) (a : ℝ),
      0 ≤ a → (a = 0 ↔ acc.toReal = 0) →
      (1 - unitRoundoff 53) ^ m * a ≤ acc.toReal →
      acc.toReal ≤ (1 + unitRoundoff 53) ^ m * a →
      (∀ x ∈ xs, 0 ≤ x.toReal) →
      let res := xs.foldl ERD.mul acc
      0 ≤ a * (xs.map ERD.toReal).prod ∧
        (a * (xs.map ERD.toReal).prod = 0 ↔ res.toReal = 0) ∧
        (1 - unitRoundoff 53) ^ (m + xs.length) * (a * (xs.map ERD.toReal).prod) ≤ res.toReal ∧
        res.toReal ≤ (1 + unitRoundoff 53) ^ (m + xs.length) * (a * (xs.map ERD.toReal).prod)
  | [], acc, m, a, ha, hz, hlo, hhi, _ => by simpa using ⟨ha, hz, hlo, hhi⟩
  | x :: tl, acc, m, a, ha, hz, hlo, hhi, hnonneg => by
    set u := unitRoundoff 53
    have hu0 : 0 ≤ u := (unitRoundoff_pos 53).le
    have hu1 : u ≤ 1 := le_trans (unitRoundoff_le_half (by omega)) (by norm_num)
    have hx : 0 ≤ x.toReal := hnonneg x List.mem_cons_self
    have hacc_nn : 0 ≤ acc.toReal := le_trans (mul_nonneg (pow_nonneg (by linarith) m) ha) hlo
    obtain ⟨δ, hδ, hrnd⟩ := (isFloatRound_iff u (acc.toReal * x.toReal)
      (rnBinade 53 (acc.toReal * x.toReal))).mp (isFloatRound_rnBinade 53 (acc.toReal * x.toReal))
    obtain ⟨hδ_lo, hδ_hi⟩ := abs_le.mp hδ
    have h1δ_pos : 0 < 1 + δ := by
      have : u < 1 := lt_of_le_of_lt (unitRoundoff_le_half (by omega)) (by norm_num)
      linarith
    have hmul_val : (ERD.mul acc x).toReal = (acc.toReal * x.toReal) * (1 + δ) := by
      rw [toReal_mul, hrnd]
    have hz' : a * x.toReal = 0 ↔ (ERD.mul acc x).toReal = 0 := by
      rw [hmul_val, mul_eq_zero, mul_eq_zero, or_iff_left h1δ_pos.ne', hz]
      exact mul_eq_zero.symm
    have hlo' : (1 - u) ^ (m + 1) * (a * x.toReal) ≤ (ERD.mul acc x).toReal := by
      have h1 : (1 - u) * ((1 - u) ^ m * a * x.toReal) ≤
          (1 - u) * (acc.toReal * x.toReal) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo hx) (by linarith)
      have h2 : (1 - u) * (acc.toReal * x.toReal) ≤ (acc.toReal * x.toReal) * (1 + δ) := by
        rw [mul_comm (1 - u)]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hacc_nn hx)
      calc (1 - u) ^ (m + 1) * (a * x.toReal)
          = (1 - u) * ((1 - u) ^ m * a * x.toReal) := by rw [pow_succ']; ring
        _ ≤ (ERD.mul acc x).toReal := by rw [hmul_val]; exact le_trans h1 h2
    have hhi' : (ERD.mul acc x).toReal ≤ (1 + u) ^ (m + 1) * (a * x.toReal) := by
      have h1 : (acc.toReal * x.toReal) * (1 + δ) ≤ (1 + u) * (acc.toReal * x.toReal) := by
        rw [mul_comm (1 + u)]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hacc_nn hx)
      have h2 : (1 + u) * (acc.toReal * x.toReal) ≤
          (1 + u) * ((1 + u) ^ m * a * x.toReal) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhi hx) (by linarith)
      calc (ERD.mul acc x).toReal
          ≤ (1 + u) * ((1 + u) ^ m * a * x.toReal) := by rw [hmul_val]; exact le_trans h1 h2
        _ = (1 + u) ^ (m + 1) * (a * x.toReal) := by rw [pow_succ']; ring
    have ih := roundDepth_foldl_mul tl (ERD.mul acc x) (m + 1) (a * x.toReal)
      (mul_nonneg ha hx) hz' hlo' hhi' (fun z hz ↦ hnonneg z (List.mem_cons_of_mem x hz))
    have hlen_eq : (m + 1) + tl.length = m + (x :: tl).length := by simp; omega
    have hprod_eq : (a * x.toReal) * (tl.map ERD.toReal).prod =
        a * ((x :: tl).map ERD.toReal).prod := by simp [mul_assoc]
    simpa only [List.foldl_cons, hlen_eq, hprod_eq] using ih

/-- Rounding-depth sandwich bound (`HasRoundDepth (unitRoundoff 53) xs.length`) for
sequential `ERD.seqMul` across arbitrary-length lists of nonnegative `ERD`s. -/
theorem hasRoundDepth_seqMul (xs : List ERD) (hnonneg : ∀ x ∈ xs, 0 ≤ x.toReal) :
    0 ≤ (xs.map ERD.toReal).prod ∧
      ((xs.map ERD.toReal).prod = 0 ↔ (seqMul xs).toReal = 0) ∧
      (1 - unitRoundoff 53) ^ xs.length * (xs.map ERD.toReal).prod ≤ (seqMul xs).toReal ∧
      (seqMul xs).toReal ≤ (1 + unitRoundoff 53) ^ xs.length * (xs.map ERD.toReal).prod := by
  simpa [seqMul] using roundDepth_foldl_mul xs ERD.one 0 1 zero_le_one (by simp)
    (by simp) (by simp) hnonneg

/-! ### ERD addition and exact `54`-bit exponent-gap cutoff -/

private lemma isBinaryFloat53_unit_int_mul {v : ℝ} (hv_fl : IsBinaryFloat 53 v) (hv : v ≠ 0)
    (hexp : binadeExponent v = 0) : ∃ m : ℤ, v = (m : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
  have hfix := rnBinade_eq_self_of_isBinaryFloat (by omega : 1 ≤ 53) hv_fl
  rw [rnBinade_of_ne_zero 53 hv, binadeUlp_of_ne_zero 53 hv, hexp,
    show (0 : ℤ) + 1 - ((53 : ℕ) : ℤ) = -52 by norm_num] at hfix
  exact ⟨_, hfix.symm⟩
private lemma aligned_sum_in_normal_range {x' y' : ERD} (hx : x'.IsNormalized)
    (hy : y'.IsNormalized) (hx0 : x'.d.val ≠ 0) (hy0 : y'.d.val ≠ 0)
    (hΔ_lo : -54 ≤ x'.e - y'.e) (hΔ_hi : x'.e - y'.e ≤ 54) :
    let w := x'.d.val * (2 : ℝ) ^ (x'.e - y'.e) + y'.d.val
    rnBinade 53 w = 0 ∨
      (-1022 ≤ binadeExponent (rnBinade 53 w) ∧ binadeExponent (rnBinade 53 w) ≤ 1023) := by
  intro w; by_cases hw0 : w = 0
  · exact Or.inl (by simp [hw0])
  · obtain ⟨hxe, _, hx_lt⟩ := abs_d_bounds_of_isNormalized hx hx0
    obtain ⟨hye, _, hy_lt⟩ := abs_d_bounds_of_isNormalized hy hy0
    obtain ⟨m₁, hm₁⟩ := isBinaryFloat53_unit_int_mul x'.d.isFloat hx0 hxe
    obtain ⟨m₂, hm₂⟩ := isBinaryFloat53_unit_int_mul y'.d.isFloat hy0 hye
    set Δe := x'.e - y'.e; set n : ℕ := (Δe + 54).toNat
    have hn : (n : ℤ) + (-106 : ℤ) = -52 + Δe := by dsimp [n]; omega
    have hw_int : w = ((m₁ * 2 ^ n + m₂ * 2 ^ 54 : ℤ) : ℝ) * (2 : ℝ) ^ (-106 : ℤ) := by
      dsimp [w]
      rw [hm₁, hm₂, mul_assoc, ← zpow_add₀ (by norm_num), ← hn,
        show (-52 : ℤ) = ((54 : ℕ) : ℤ) + (-106 : ℤ) by omega,
        zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
      push_cast; ring
    have hM_nz : (m₁ * 2 ^ n + m₂ * 2 ^ 54 : ℤ) ≠ 0 := fun hM ↦ hw0 (by rw [hw_int, hM]; simp)
    have h1 : (1 : ℝ) ≤ |((m₁ * 2 ^ n + m₂ * 2 ^ 54 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hM_nz
    have hw_lo : (2 : ℝ) ^ (-106 : ℤ) ≤ |w| := by
      have hk : (0 : ℝ) < (2 : ℝ) ^ (-106 : ℤ) := by positivity
      rw [hw_int, abs_mul, abs_of_pos hk]; simpa using mul_le_mul_of_nonneg_right h1 hk.le
    have hterm1 : |x'.d.val * (2 : ℝ) ^ Δe| ≤ (2 : ℝ) ^ (55 : ℤ) := by
      have hΔ_pos : (0 : ℝ) < (2 : ℝ) ^ Δe := by positivity
      rw [abs_mul, abs_of_pos hΔ_pos, show (2 : ℝ) ^ (55 : ℤ) = 2 * (2 : ℝ) ^ (54 : ℤ) by norm_num]
      exact mul_le_mul hx_lt.le (zpow_le_zpow_right₀ (by norm_num) hΔ_hi) hΔ_pos.le (by norm_num)
    have hw_hi : |w| ≤ (2 : ℝ) ^ (56 : ℤ) :=
      by linarith [abs_add_le (x'.d.val * (2 : ℝ) ^ Δe) y'.d.val,
        (by norm_num : (2 : ℝ) ^ (55 : ℤ) + 2 ≤ (2 : ℝ) ^ (56 : ℤ))]
    have hb := rnBinade53_bounds_of_zpow_bounds hw_lo hw_hi; exact Or.inr ⟨by omega, by omega⟩

/-- Binary `ERD` addition implementing the 5-branch exponent-alignment algorithm. -/
noncomputable def add (x y : ERD) : ERD :=
  let x' := x.normalize; let y' := y.normalize
  if hx0 : x'.d.val = 0 then y' else if hy0 : y'.d.val = 0 then x'
  else if hgt1 : 54 + y'.e < x'.e then x' else if hgt2 : 54 + x'.e < y'.e then y'
  else (ERD.mk ⟨rnBinade 53 (x'.d.val * (2 : ℝ) ^ (x'.e - y'.e) + y'.d.val),
      isBinaryFloat_rnBinade (by omega) _,
      aligned_sum_in_normal_range (isNormalized_normalize x) (isNormalized_normalize y) hx0 hy0
        (by omega) (by omega)⟩ y'.e).normalize
/-- `ERD.add x y` is always normalized. -/
theorem isNormalized_add (x y : ERD) : (add x y).IsNormalized := by
  unfold add; dsimp only; split_ifs <;> exact isNormalized_normalize _

private lemma rnBinade53_sub_eq_of_lt_half_ulp {X δ u : ℝ} {m : ℤ}
    (hsub_pos : 0 < X - δ) (hu_pos : 0 < u) (hXm : (m : ℝ) * u = X)
    (hulp : binadeUlp 53 (X - δ) = u) (hδ_pos : 0 < δ) (hδ_lt : δ < u / 2) :
    rnBinade 53 (X - δ) = X := by
  have hdist : |(X - δ) / u - (m : ℝ)| < 1 / 2 := by
    have hq : (X - δ) / u - (m : ℝ) = -(δ / u) := by
      rw [sub_div, ← hXm, mul_div_cancel_right₀ _ hu_pos.ne']; ring
    rw [hq, abs_neg, abs_of_pos (div_pos hδ_pos hu_pos), div_lt_iff₀ hu_pos]; linarith
  rw [rnBinade_of_ne_zero 53 hsub_pos.ne', hulp, roundEven_eq_of_abs_sub_lt_half hdist, hXm]
private lemma rnBinade53_absorb_large_gap_pos {d₁ Y : ℝ} {e₁ : ℤ}
    (hd₁_fl : IsBinaryFloat 53 d₁) (hd₁_lo : 1 ≤ d₁) (hd₁_hi : d₁ < 2)
    (hY : |Y| < (2 : ℝ) ^ (e₁ - 54)) :
    rnBinade 53 (d₁ * (2 : ℝ) ^ e₁ + Y) = d₁ * (2 : ℝ) ^ e₁ := by
  set X : ℝ := d₁ * (2 : ℝ) ^ e₁
  have he₁_pos : (0 : ℝ) < (2 : ℝ) ^ e₁ := by positivity
  have hX_fl : IsBinaryFloat 53 X := isBinaryFloat_mul_zpow_two (by omega) hd₁_fl e₁
  have hX_lo : (2 : ℝ) ^ e₁ ≤ X := by simpa [X] using mul_le_mul_of_nonneg_right hd₁_lo he₁_pos.le
  have hX_hi : X < (2 : ℝ) ^ (e₁ + 1) := by
    rw [zpow_add_one₀ (by norm_num), mul_comm ((2 : ℝ) ^ e₁) 2]
    exact mul_lt_mul_of_pos_right hd₁_hi he₁_pos
  rcases le_or_gt 0 Y with hY_nn | hY_neg
  · exact rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp (by omega) e₁ hX_fl hX_lo hX_hi
      hY_nn (lt_trans (lt_of_le_of_lt (le_abs_self Y) hY)
        (zpow_lt_zpow_right₀ (by norm_num) (by omega)))
  · set δ : ℝ := -Y
    have hδ_pos : 0 < δ := neg_pos.mpr hY_neg
    have hδ_lt : δ < (2 : ℝ) ^ (e₁ - 54) := by have := abs_lt.mp hY; dsimp [δ]; linarith
    rw [show X + Y = X - δ by dsimp [δ]; ring]
    rcases hd₁_lo.eq_or_lt with hd₁_eq | hd₁_gt
    · rw [show X = (2 : ℝ) ^ e₁ by dsimp [X]; rw [← hd₁_eq, one_mul]]
      have h54 : (2 : ℝ) ^ (e₁ - 54) = (2 : ℝ) ^ (e₁ - 53) / 2 := by
        rw [show e₁ - 53 = (e₁ - 54) + 1 by omega, zpow_add_one₀ (by norm_num)]; ring
      have h53_top : ((2 ^ 53 : ℤ) : ℝ) * (2 : ℝ) ^ (e₁ - 53) = (2 : ℝ) ^ e₁ := by
        rw [show ((2 ^ 53 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) by norm_num,
          ← zpow_add₀ (by norm_num)]; congr 1; omega
      have hsub_lo : (2 : ℝ) ^ (e₁ - 1) ≤ (2 : ℝ) ^ e₁ - δ := by
        have h2e : (2 : ℝ) ^ e₁ = (2 : ℝ) ^ (e₁ - 1) * 2 := by
          rw [← zpow_add_one₀ (by norm_num), sub_add_cancel]
        have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show e₁ - 54 ≤ e₁ - 1 by omega)
        linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (e₁ - 1))]
      have hulp : binadeUlp 53 ((2 : ℝ) ^ e₁ - δ) = (2 : ℝ) ^ (e₁ - 53) := by
        rw [binadeUlp53_of_mem_binade hsub_lo (by rw [sub_add_cancel]; linarith)]; congr 1; omega
      exact rnBinade53_sub_eq_of_lt_half_ulp (lt_of_lt_of_le (by positivity) hsub_lo)
        (by positivity) h53_top hulp hδ_pos (by linarith [h54])
    · have hstep_ge : machineEps 53 ≤ d₁ - 1 :=
        (isLeast_isBinaryFloat_one_add (by omega : 1 ≤ 53)).2 ⟨sub_pos.mpr hd₁_gt, by simpa⟩
      have hX_ge : (2 : ℝ) ^ e₁ + (2 : ℝ) ^ (e₁ - 52) ≤ X := by
        have heps_mul : machineEps 53 * (2 : ℝ) ^ e₁ = (2 : ℝ) ^ (e₁ - 52) := by
          rw [machineEps_def, ← zpow_add₀ (by norm_num)]; congr 1; omega
        have hm := mul_le_mul_of_nonneg_right hstep_ge he₁_pos.le; dsimp [X]; linarith [heps_mul]
      have h54_lt : (2 : ℝ) ^ (e₁ - 54) < (2 : ℝ) ^ (e₁ - 52) / 2 := by
        have : (2 : ℝ) ^ (e₁ - 52) = 4 * (2 : ℝ) ^ (e₁ - 54) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
          congr 1; omega
        linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (e₁ - 54))]
      have hsub_lo : (2 : ℝ) ^ e₁ ≤ X - δ :=
        by linarith [hX_ge, h54_lt, (by positivity : (0 : ℝ) < (2 : ℝ) ^ (e₁ - 52))]
      have hX_pos : 0 < X := lt_of_lt_of_le he₁_pos hX_lo
      have hX_fix := rnBinade_eq_self_of_isBinaryFloat (by omega) hX_fl
      rw [rnBinade_of_ne_zero 53 hX_pos.ne', binadeUlp53_of_mem_binade hX_lo hX_hi] at hX_fix
      exact rnBinade53_sub_eq_of_lt_half_ulp (lt_of_lt_of_le he₁_pos hsub_lo) (by positivity)
        hX_fix (binadeUlp53_of_mem_binade hsub_lo (by linarith)) hδ_pos (lt_trans hδ_lt h54_lt)
private lemma rnBinade53_absorb_large_gap {x' y' : ERD}
    (hx_n : x'.IsNormalized) (hy_n : y'.IsNormalized)
    (hx0 : x'.d.val ≠ 0) (hy0 : y'.d.val ≠ 0) (hgap : 54 + y'.e < x'.e) :
    rnBinade 53 (x'.toReal + y'.toReal) = x'.toReal := by
  obtain ⟨_, hx_lo, hx_hi⟩ := abs_d_bounds_of_isNormalized hx_n hx0
  obtain ⟨_, _, hy_hi⟩ := abs_d_bounds_of_isNormalized hy_n hy0
  have hye_pos : (0 : ℝ) < (2 : ℝ) ^ y'.e := by positivity
  have hY_lt : |y'.toReal| < (2 : ℝ) ^ (x'.e - 54) := by
    rw [toReal_def, abs_mul, abs_of_pos hye_pos]
    exact lt_of_lt_of_le (b := (2 : ℝ) ^ (y'.e + 1))
      (by rw [zpow_add_one₀ (by norm_num), mul_comm ((2 : ℝ) ^ y'.e) 2]
          exact mul_lt_mul_of_pos_right hy_hi hye_pos)
      (zpow_le_zpow_right₀ (by norm_num) (by omega))
  rcases lt_or_ge x'.d.val 0 with hx_neg | hx_nn
  · rw [abs_of_neg hx_neg] at hx_lo hx_hi
    have habs := rnBinade53_absorb_large_gap_pos x'.d.isFloat.neg hx_lo hx_hi
      (by rwa [abs_neg] : |-y'.toReal| < (2 : ℝ) ^ (x'.e - 54))
    rw [show x'.toReal + y'.toReal = -((-x'.d.val) * (2 : ℝ) ^ x'.e + (-y'.toReal)) by
      rw [toReal_def]; ring, rnBinade_neg, habs, toReal_def]; ring
  · rw [abs_of_nonneg hx_nn] at hx_lo hx_hi
    simpa [toReal_def] using rnBinade53_absorb_large_gap_pos x'.d.isFloat hx_lo hx_hi hY_lt

/-- **Exact IEEE-754 double rounding semantics of `ERD.add`**: `(ERD.add x y).toReal` equals
`rnBinade 53 (x.toReal + y.toReal)` across all five branches. -/
@[simp, grind =] theorem toReal_add (x y : ERD) :
    (add x y).toReal = rnBinade 53 (x.toReal + y.toReal) := by
  set x' := x.normalize; set y' := y.normalize
  have hx_n := isNormalized_normalize x; have hy_n := isNormalized_normalize y
  rw [← toReal_normalize x, ← toReal_normalize y]
  change (if hx0 : x'.d.val = 0 then y' else if hy0 : y'.d.val = 0 then x'
    else if hgt1 : 54 + y'.e < x'.e then x' else if hgt2 : 54 + x'.e < y'.e then y'
    else _).toReal = rnBinade 53 (x'.toReal + y'.toReal)
  split_ifs with hx0 hy0 hgt1 hgt2
  · rw [show x'.toReal = 0 by simp [toReal_def, hx0], zero_add, toReal_def, rnBinade_mul_zpow_two,
      rnBinade_eq_self_of_isBinaryFloat (by omega) y'.d.isFloat]
  · rw [show y'.toReal = 0 by simp [toReal_def, hy0], add_zero, toReal_def, rnBinade_mul_zpow_two,
      rnBinade_eq_self_of_isBinaryFloat (by omega) x'.d.isFloat]
  · exact (rnBinade53_absorb_large_gap hx_n hy_n hx0 hy0 hgt1).symm
  · rw [add_comm]; exact (rnBinade53_absorb_large_gap hy_n hx_n hy0 hx0 hgt2).symm
  · rw [toReal_normalize, toReal_def, ← rnBinade_mul_zpow_two]; congr 1
    rw [add_mul, mul_assoc, ← zpow_add₀ (by norm_num), sub_add_cancel, toReal_def, toReal_def]

end ERD

/-- `ERD.ofReal v` approximates `v` with `approxError ≤ binary64UnitRoundoff`. -/
theorem approxError_erd_ofReal_le (v : ℝ) :
    approxError (ERD.ofReal v).toReal v ≤ binary64UnitRoundoff := by
  rw [ERD.toReal_ofReal, binary64UnitRoundoff_def]; exact approxError_rnBinade_le_unitRoundoff 53 v
/-- `ERD.mul x y` approximates `x.toReal * y.toReal` with `approxError ≤ binary64UnitRoundoff`. -/
theorem approxError_erd_mul_le (x y : ERD) :
    approxError (ERD.mul x y).toReal (x.toReal * y.toReal) ≤ binary64UnitRoundoff := by
  rw [ERD.toReal_mul, binary64UnitRoundoff_def]; exact approxError_rnBinade_le_unitRoundoff 53 _
/-- `ERD.add x y` approximates `x.toReal + y.toReal` with `approxError ≤ binary64UnitRoundoff`. -/
theorem approxError_erd_add_le (x y : ERD) :
    approxError (ERD.add x y).toReal (x.toReal + y.toReal) ≤ binary64UnitRoundoff := by
  rw [ERD.toReal_add, binary64UnitRoundoff_def]; exact approxError_rnBinade_le_unitRoundoff 53 _

/-- **Sharpness of the `54`-bit exponent-gap cutoff in `ERD.add`** at `e₁ - e₂ = 54`. -/
theorem erd_add_cutoff_54_sharp :
    ∃ x y : ERD, x.IsNormalized ∧ y.IsNormalized ∧ x.e - y.e = 54 ∧
      rnBinade 53 (x.toReal + y.toReal) = (2 : ℝ) ^ (54 : ℤ) - 2 ∧
      rnBinade 53 (x.toReal + y.toReal) ≠ x.toReal := by
  have hy_fl : IsBinaryFloat 53 (-(3 / 2 : ℝ)) :=
    (isBinaryFloat_iff (p := 53) (x := -(3 / 2 : ℝ))).mpr
      (Or.inr ⟨0, -(3 * 2 ^ 51 : ℤ), by norm_num, by norm_num, by norm_num⟩)
  have hy_exp : binadeExponent (-(3 / 2 : ℝ)) = 0 := by
    rw [binadeExponent_eq_iff (by norm_num)]; norm_num
  let x : ERD := ⟨NormalIEEE64.one, 54⟩
  let y : ERD := ⟨⟨-(3 / 2 : ℝ), hy_fl, Or.inr (by rw [hy_exp]; omega)⟩, 0⟩
  have hsum : x.toReal + y.toReal = (2 : ℝ) ^ (54 : ℤ) - 3 / 2 := by
    simp [ERD.toReal_def, x, y]; ring
  have hs_pos : (0 : ℝ) < (2 : ℝ) ^ (54 : ℤ) - 3 / 2 := by norm_num
  have hulp : binadeUlp 53 ((2 : ℝ) ^ (54 : ℤ) - 3 / 2) = 2 := by
    rw [binadeUlp53_of_mem_binade (k := 53) (by norm_num) (by norm_num)]; norm_num
  have hdist : |((2 : ℝ) ^ (54 : ℤ) - 3 / 2) / 2 - ((2 ^ 53 - 1 : ℤ) : ℝ)| < 1 / 2 := by norm_num
  have hrn : rnBinade 53 (x.toReal + y.toReal) = (2 : ℝ) ^ (54 : ℤ) - 2 := by
    rw [hsum, rnBinade_of_ne_zero 53 hs_pos.ne', hulp, roundEven_eq_of_abs_sub_lt_half hdist]
    norm_num
  refine ⟨x, y, Or.inr ⟨by norm_num [x], NormalIEEE64.fexp_one⟩,
    Or.inr ⟨by norm_num [y], hy_exp⟩, by simp [x, y], hrn, by rw [hrn, ERD.toReal_def]; simp [x]⟩

/-- MPF 64-bit signed exponent range `[-2^63, 2^63 - 1]` covers `10 ^ (± 10 ^ 18)`
(Section 3, line 536 of `arXiv:2508.06264v1`). -/
theorem mpf_int64Exp_covers_ten_pow_ten_pow_18 :
    (10 : ℝ) ^ (10 ^ 18 : ℕ) < (2 : ℝ) ^ (2 ^ 63 - 1 : ℤ) ∧
      (2 : ℝ) ^ (-(2 ^ 63 : ℤ)) < ((10 : ℝ) ^ (10 ^ 18 : ℕ))⁻¹ := by
  have h10_lt : ((10 : ℝ) ^ (3 : ℕ)) ^ (34 * 10 ^ 16 : ℕ) <
      ((2 : ℝ) ^ (10 : ℕ)) ^ (34 * 10 ^ 16 : ℕ) :=
    pow_lt_pow_left₀ (by norm_num : (10 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (10 : ℕ))
      (by positivity) (by decide)
  rw [← pow_mul, ← pow_mul] at h10_lt
  have hupper : (10 : ℝ) ^ (10 ^ 18 : ℕ) < (2 : ℝ) ^ (2 ^ 63 - 1 : ℤ) :=
    calc (10 : ℝ) ^ (10 ^ 18 : ℕ)
        ≤ (10 : ℝ) ^ (3 * (34 * 10 ^ 16) : ℕ) :=
          pow_le_pow_right₀ (by norm_num) (by decide)
      _ < (2 : ℝ) ^ (10 * (34 * 10 ^ 16) : ℕ) := h10_lt
      _ = (2 : ℝ) ^ (((10 * (34 * 10 ^ 16) : ℕ) : ℤ)) := (zpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (2 ^ 63 - 1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hupper63 : (10 : ℝ) ^ (10 ^ 18 : ℕ) < (2 : ℝ) ^ (2 ^ 63 : ℤ) :=
    lt_of_lt_of_le hupper (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hlower : (2 : ℝ) ^ (-(2 ^ 63 : ℤ)) < ((10 : ℝ) ^ (10 ^ 18 : ℕ))⁻¹ := by
    rw [zpow_neg]
    exact inv_strictAnti₀ (by positivity) hupper63
  exact ⟨hupper, hlower⟩

end Papers.arxiv_2508_06264
