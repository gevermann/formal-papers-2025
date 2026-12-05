module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11099.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Nat.Log

/-!
# Rational Bit-Complexity Computation Model and Elementary Approximations

Rational representation bit-length `ratBitLen`, dyadic rounding `roundDyadic`, the structured
rational arithmetic computation model `RatRAMProg` with operation count `arithCost` and operand
bit-length invariant `maxOperandBitLen`, and bit-complexity-certified rational algorithms for
`π`, `1 / √π`, and the Taylor partial sums of the Gauss error function (`arXiv:2503.11099v1`,
Section 1 and Appendix A `prop:err`).

## Main definitions

* `ratBitLen`, `roundDyadic`: rational bit-length `Nat.log2 q.num.natAbs + Nat.log2 q.den + 2` and
  precision-`2 ^ (-B)` downward dyadic rounding.
* `RatUnaryOp`, `RatBinaryOp`, `RatRAMProg`: structured rational computation model with unary
  negation, binary arithmetic/comparison/min/max primitives, evaluation `RatRAMProg.run`, operation
  count `RatRAMProg.arithCost`, and peak operand bit-length `RatRAMProg.maxOperandBitLen`.
* `arctanInvRatSeries`, `approxPiRat`, `approxPiRatProg`: Euler's Machin-like series
  approximation to `π` and its `RatRAMProg` implementation.
* `approxInvSqrtPiAuxProg`, `approxInvSqrtPiAux`, `approxInvSqrtPiProg`, `approxInvSqrtPi`:
  pure rational bisection approximations to `1 / √π` within `(1 / 2) ^ k` and `η > 0`.
* `erfRatSeriesTerm`, `erfRatSeriesProg`: Maclaurin summands and iterative `RatRAMProg`
  summation for `erf q`.

## Main results

* `nat_log2_mono`, `nat_log2_le_of_le_two_pow`, `lt_two_pow_log2_succ`, `ratBitLen_mul_le`,
  `ratBitLen_div_le`, `ratBitLen_add_le`, `ratBitLen_sub_le`, `ratBitLen_inv`: bit-length bounds
  under base-2 logarithm monotonicity and rational arithmetic operations.
* `abs_approxPiRat_sub_pi_le`, `ratBitLen_approxPiRat_le`, `approxPiRatProg_arithCost_le`,
  `approxPiRatProg_maxOperandBitLen_le`: accuracy, cost, and operand bit-length bounds for `π`.
* `abs_approxInvSqrtPi_sub_le`, `ratBitLen_approxInvSqrtPi_le`, `approxInvSqrtPiProg_arithCost_le`,
  `approxInvSqrtPiProg_maxOperandBitLen_le`: accuracy, cost, and operand bit-length bounds for
  `1 / √π` (`O(log(1 / η) log log(1 / η))` operand bit-length).
* `ratBitLen_erfRatSeriesTerm_le`, `ratBitLen_erfRatSeriesPartialSum_le`,
  `erfRatSeriesProg_run`, `erfRatSeriesProg_arithCost`, `erfRatSeriesProg_maxOperandBitLen_le`:
  exact cost `6 * N + 4` and `O(ratBitLen q · N log N)` operand bit-length for partial sums of
  `erf q`.

## References

* Arnab Bhattacharyya, Weiming Feng, and Piyush Srivastava,
  "Approximating the Total Variation Distance between Gaussians",
  `arXiv:2503.11099v1` (2025), Section 1 and Appendix A (`prop:err`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_11099

open Real

/-! ### 1. Rational Bit-Length and Dyadic Rounding -/

section RationalBitLength

/-- Bit-length representation size `len(q)` of a rational number `q = num / den` in lowest terms. -/
def ratBitLen (q : ℚ) : ℕ := Nat.log2 q.num.natAbs + Nat.log2 q.den + 2

lemma ratBitLen_def (q : ℚ) : ratBitLen q = Nat.log2 q.num.natAbs + Nat.log2 q.den + 2 := by rfl
lemma two_le_ratBitLen (q : ℚ) : 2 ≤ ratBitLen q := by rw [ratBitLen_def]; omega
lemma ratBitLen_pos (q : ℚ) : 0 < ratBitLen q :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_ratBitLen q)

@[simp] lemma ratBitLen_zero : ratBitLen 0 = 2 := by simp [ratBitLen_def]
@[simp] lemma ratBitLen_one : ratBitLen 1 = 2 := by simp [ratBitLen_def]
@[simp] lemma ratBitLen_neg (q : ℚ) : ratBitLen (-q) = ratBitLen q := by simp [ratBitLen_def]

lemma nat_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h

lemma nat_log2_le_of_le_two_pow {a k : ℕ} (h : a ≤ 2 ^ k) : Nat.log2 a ≤ k :=
  (nat_log2_mono h).trans_eq (by rw [Nat.log2_eq_log_two, Nat.log_pow Nat.one_lt_two])

lemma lt_two_pow_log2_succ (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) := by
  rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self Nat.one_lt_two n

private lemma nat_log2_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Nat.log2 n :=
  (by decide : 1 ≤ Nat.log2 2).trans (nat_log2_mono hn)

private lemma nat_log2_lt_of_lt_two_pow {a k : ℕ} (hk : 1 ≤ k) (h : a < 2 ^ k) :
    Nat.log2 a ≤ k - 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have hpow : 2 ^ Nat.log2 a ≤ a := by
      rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 ha.ne'
    have hlt : Nat.log2 a < k := by
      by_contra! hge
      have h1 : 2 ^ k ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by decide) hge
      omega
    omega

private lemma nat_log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  have hmul : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) :=
    (Nat.mul_lt_mul'' (lt_two_pow_log2_succ a) (lt_two_pow_log2_succ b)).trans_eq
      (by rw [← pow_add]; congr 1; omega)
  have hle := nat_log2_lt_of_lt_two_pow (by omega) hmul; omega

/-- Reducing `a / b` (`b > 0`) to lowest terms never increases `|a|` or `b`. -/
lemma ratBitLen_divInt_le (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ratBitLen ((a : ℚ) / (b : ℚ)) ≤ Nat.log2 a.natAbs + Nat.log2 b + 2 := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have h_eq_rat : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
  have h_cross_rat : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    field_simp [hb_ne, hqd_ne] at h_eq_rat; linarith
  have h_cross_int : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast h_cross_rat
  have h_abs : q.num.natAbs * b = a.natAbs * q.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs h_cross_int
  have hden_le : q.den ≤ b :=
    Nat.le_of_dvd hb (q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by rw [h_abs, mul_comm]⟩)
  have hnum_le : q.num.natAbs ≤ a.natAbs :=
    Nat.le_of_mul_le_mul_right (by rw [h_abs]; exact Nat.mul_le_mul_left a.natAbs hden_le) hb
  rw [ratBitLen_def]
  have h1 := nat_log2_mono hnum_le; have h2 := nat_log2_mono hden_le; omega

lemma ratBitLen_natCast_le (n : ℕ) : ratBitLen (n : ℚ) ≤ Nat.log2 n + 2 := by
  simpa using ratBitLen_divInt_le (n : ℤ) (b := 1) (by decide)

lemma ratBitLen_inv (q : ℚ) : ratBitLen q⁻¹ = ratBitLen q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hqn : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
    have hinv_rev : ((q⁻¹).num : ℚ) / ((q⁻¹).den : ℚ) = (q.den : ℚ) / (q.num : ℚ) := by
      rw [Rat.num_div_den]; conv_lhs => rw [← Rat.num_div_den q, inv_div]
    have h_cross_rat : ((q⁻¹).num : ℚ) * (q.num : ℚ) = (q.den : ℚ) * ((q⁻¹).den : ℚ) :=
      (div_eq_div_iff (Nat.cast_ne_zero.mpr (q⁻¹).den_pos.ne')
        (Int.cast_ne_zero.mpr hqn)).mp hinv_rev
    have h_cross_int : (q⁻¹).num * q.num = (q.den : ℤ) * ((q⁻¹).den : ℤ) := by
      exact_mod_cast h_cross_rat
    have h_abs : (q⁻¹).num.natAbs * q.num.natAbs = q.den * (q⁻¹).den := by
      rw [← Int.natAbs_mul, h_cross_int, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have hd1 : q.den ∣ (q⁻¹).num.natAbs :=
      q.reduced.symm.dvd_of_dvd_mul_right ⟨(q⁻¹).den, h_abs⟩
    have hd2 : (q⁻¹).num.natAbs ∣ q.den :=
      (q⁻¹).reduced.dvd_of_dvd_mul_right ⟨q.num.natAbs, h_abs.symm⟩
    have hnum_eq : (q⁻¹).num.natAbs = q.den := Nat.dvd_antisymm hd2 hd1
    have hden_eq : (q⁻¹).den = q.num.natAbs :=
      Nat.eq_of_mul_eq_mul_left q.den_pos (by rw [← h_abs, hnum_eq])
    simp only [ratBitLen_def, hnum_eq, hden_eq]; ring

private lemma ratBitLen_natDiv_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ratBitLen ((a : ℚ) / (b : ℚ)) ≤ Nat.log2 a + Nat.log2 b + 2 := by
  have h := ratBitLen_divInt_le (a : ℤ) hb
  rwa [Int.cast_natCast, Int.natAbs_natCast] at h

lemma ratBitLen_mul_le (x y : ℚ) : ratBitLen (x * y) ≤ ratBitLen x + ratBitLen y := by
  have hxy : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; ring
  rw [hxy]
  have hlen := ratBitLen_divInt_le (x.num * y.num) (b := x.den * y.den)
    (Nat.mul_pos x.den_pos y.den_pos)
  have h1 : Nat.log2 (x.num * y.num).natAbs ≤
      Nat.log2 x.num.natAbs + Nat.log2 y.num.natAbs + 1 := by
    rw [Int.natAbs_mul]; exact nat_log2_mul_le _ _
  have h2 : Nat.log2 (x.den * y.den) ≤ Nat.log2 x.den + Nat.log2 y.den + 1 :=
    nat_log2_mul_le _ _
  simp only [ratBitLen_def] at hlen ⊢; omega

lemma ratBitLen_div_le (x y : ℚ) : ratBitLen (x / y) ≤ ratBitLen x + ratBitLen y := by
  rw [div_eq_mul_inv]; exact (ratBitLen_mul_le x y⁻¹).trans_eq (by rw [ratBitLen_inv])

lemma ratBitLen_add_le (x y : ℚ) : ratBitLen (x + y) ≤ 2 * (ratBitLen x + ratBitLen y) := by
  have hxy : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
      ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr x.den_pos.ne', Nat.cast_ne_zero.mpr y.den_pos.ne']
  rw [hxy]
  have hlen := ratBitLen_divInt_le (x.num * (y.den : ℤ) + y.num * (x.den : ℤ))
    (b := x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos)
  set a1 := Nat.log2 x.num.natAbs; set b1 := Nat.log2 x.den
  set a2 := Nat.log2 y.num.natAbs; set b2 := Nat.log2 y.den
  have ht1 : x.num.natAbs * y.den < 2 ^ (a1 + b1 + a2 + b2 + 2) :=
    (Nat.mul_lt_mul'' (lt_two_pow_log2_succ _) (lt_two_pow_log2_succ _)).trans_le
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have ht2 : y.num.natAbs * x.den < 2 ^ (a1 + b1 + a2 + b2 + 2) :=
    (Nat.mul_lt_mul'' (lt_two_pow_log2_succ _) (lt_two_pow_log2_succ _)).trans_le
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hsum_lt : (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)).natAbs <
      2 ^ (a1 + b1 + a2 + b2 + 3) := by
    have htri : (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)).natAbs ≤
        x.num.natAbs * y.den + y.num.natAbs * x.den := by
      simpa [Int.natAbs_mul] using Int.natAbs_add_le (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ))
    have h2pow : 2 ^ (a1 + b1 + a2 + b2 + 2) + 2 ^ (a1 + b1 + a2 + b2 + 2) =
        2 ^ (a1 + b1 + a2 + b2 + 3) := by rw [pow_succ]; ring
    omega
  have hlog_num : Nat.log2 (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)).natAbs ≤
      a1 + b1 + a2 + b2 + 2 := by
    have := nat_log2_lt_of_lt_two_pow (by omega) hsum_lt; omega
  have hlog_den : Nat.log2 (x.den * y.den) ≤ b1 + b2 + 1 := nat_log2_mul_le _ _
  simp only [ratBitLen_def] at hlen ⊢; dsimp only [a1, b1, a2, b2] at hlog_num hlog_den; omega

lemma ratBitLen_sub_le (x y : ℚ) : ratBitLen (x - y) ≤ 2 * (ratBitLen x + ratBitLen y) := by
  rw [sub_eq_add_neg]
  exact (ratBitLen_add_le x (-y)).trans_eq (by rw [ratBitLen_neg])

/-- Dyadic downward rounding of a rational `r` to precision `2 ^ (-B)`. -/
def roundDyadic (B : ℕ) (r : ℚ) : ℚ := (Int.floor (r * (2 : ℚ) ^ B) : ℚ) / (2 : ℚ) ^ B

lemma roundDyadic_def (B : ℕ) (r : ℚ) :
    roundDyadic B r = (Int.floor (r * (2 : ℚ) ^ B) : ℚ) / (2 : ℚ) ^ B := by rfl

lemma roundDyadic_nonneg (B : ℕ) {r : ℚ} (hr : 0 ≤ r) : 0 ≤ roundDyadic B r := by
  rw [roundDyadic_def]
  have hfloor : (0 : ℤ) ≤ Int.floor (r * (2 : ℚ) ^ B) :=
    Int.floor_nonneg.mpr (mul_nonneg hr (by positivity))
  exact div_nonneg (by exact_mod_cast hfloor) (by positivity)

lemma roundDyadic_le_self (B : ℕ) (r : ℚ) : roundDyadic B r ≤ r := by
  rw [roundDyadic_def, div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ B)]
  exact Int.floor_le (r * (2 : ℚ) ^ B)

lemma abs_roundDyadic_sub_le (B : ℕ) (r : ℚ) :
    |((roundDyadic B r : ℚ) : ℝ) - (r : ℝ)| ≤ (1 / 2 : ℝ) ^ B := by
  have hle : ((roundDyadic B r : ℚ) : ℝ) ≤ (r : ℝ) := Rat.cast_le.mpr (roundDyadic_le_self B r)
  have hgt_q : r - (1 / 2 : ℚ) ^ B ≤ roundDyadic B r := by
    rw [roundDyadic_def, one_div, inv_pow, le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ B),
      sub_mul, inv_mul_cancel₀ (by positivity : ((2 : ℚ) ^ B) ≠ 0)]
    linarith [Int.lt_floor_add_one (r * (2 : ℚ) ^ B)]
  have hgt : (r : ℝ) - (1 / 2 : ℝ) ^ B ≤ ((roundDyadic B r : ℚ) : ℝ) := by
    simpa using Rat.cast_le (K := ℝ).mpr hgt_q
  rw [abs_le]; constructor <;> linarith

lemma ratBitLen_roundDyadic_le_of_bdd (B : ℕ) {r : ℚ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    ratBitLen (roundDyadic B r) ≤ 2 * B + 3 := by
  rw [roundDyadic_def]
  set m : ℤ := Int.floor (r * (2 : ℚ) ^ B)
  have hm0 : 0 ≤ m := Int.floor_nonneg.mpr (mul_nonneg hr0 (by positivity))
  have hm_le : m ≤ (2 : ℤ) ^ (B + 1) := by
    have h2 : m ≤ Int.floor ((2 : ℚ) ^ (B + 1)) :=
      Int.floor_mono (by rw [pow_succ']; exact mul_le_mul_of_nonneg_right hr2 (by positivity))
    rwa [show ((2 : ℚ) ^ (B + 1)) = (((2 : ℤ) ^ (B + 1) : ℤ) : ℚ) by push_cast; rfl,
      Int.floor_intCast] at h2
  have hm_nat : m.natAbs ≤ 2 ^ (B + 1) := by
    exact_mod_cast (show (m.natAbs : ℤ) ≤ (2 : ℤ) ^ (B + 1) by rwa [Int.natAbs_of_nonneg hm0])
  rw [show ((2 : ℚ) ^ B) = ((2 ^ B : ℕ) : ℚ) by push_cast; rfl]
  have hlen := ratBitLen_divInt_le m (b := 2 ^ B) (by positivity)
  have hlog_m := nat_log2_le_of_le_two_pow hm_nat
  have hlog_b : Nat.log2 (2 ^ B) ≤ B := nat_log2_le_of_le_two_pow le_rfl
  omega

end RationalBitLength

/-! ### 2. Structured Rational Computation Model (`RatRAMProg`) -/

section RationalComputationModel

/-- Primitive unary arithmetic operations in the rational bit-complexity model. -/
inductive RatUnaryOp : Type
  | neg
  deriving DecidableEq, Repr

/-- Evaluates a unary rational primitive on `ℚ`. -/
@[expose] def evalRatUnaryOp : RatUnaryOp → ℚ → ℚ
  | .neg, x => -x

lemma evalRatUnaryOp_neg (x : ℚ) : evalRatUnaryOp .neg x = -x := rfl

/-- Primitive binary arithmetic and comparison operations in the rational bit-complexity model. -/
inductive RatBinaryOp : Type
  | add
  | sub
  | mul
  | div
  | lt
  | le
  | max
  | min
  deriving DecidableEq, Repr

/-- Evaluates a binary rational primitive on `ℚ` (with `1`/`0` indicator for comparisons). -/
@[expose] def evalRatBinaryOp : RatBinaryOp → ℚ → ℚ → ℚ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .lt, x, y => if x < y then 1 else 0
  | .le, x, y => if x ≤ y then 1 else 0
  | .max, x, y => max x y
  | .min, x, y => min x y

lemma evalRatBinaryOp_add (x y : ℚ) : evalRatBinaryOp .add x y = x + y := rfl
lemma evalRatBinaryOp_sub (x y : ℚ) : evalRatBinaryOp .sub x y = x - y := rfl
lemma evalRatBinaryOp_mul (x y : ℚ) : evalRatBinaryOp .mul x y = x * y := rfl
lemma evalRatBinaryOp_div (x y : ℚ) : evalRatBinaryOp .div x y = x / y := rfl
lemma evalRatBinaryOp_lt (x y : ℚ) : evalRatBinaryOp .lt x y = if x < y then 1 else 0 := rfl
lemma evalRatBinaryOp_le (x y : ℚ) : evalRatBinaryOp .le x y = if x ≤ y then 1 else 0 := rfl
lemma evalRatBinaryOp_max (x y : ℚ) : evalRatBinaryOp .max x y = max x y := rfl
lemma evalRatBinaryOp_min (x y : ℚ) : evalRatBinaryOp .min x y = min x y := rfl

/-- Structured rational arithmetic program returning a value of type `α`, tracking every primitive
operation and intermediate operand bit-length. -/
inductive RatRAMProg (α : Type*) : Type _
  | pure (a : α) : RatRAMProg α
  | op1 (op : RatUnaryOp) (x : ℚ) (k : ℚ → RatRAMProg α) : RatRAMProg α
  | op2 (op : RatBinaryOp) (x y : ℚ) (k : ℚ → RatRAMProg α) : RatRAMProg α

namespace RatRAMProg

/-- Sequential composition (monadic bind) for rational programs. -/
@[expose] def bind {α β : Type*} : RatRAMProg α → (α → RatRAMProg β) → RatRAMProg β
  | .pure a, f => f a
  | .op1 op x k, f => .op1 op x fun r ↦ bind (k r) f
  | .op2 op x y k, f => .op2 op x y fun r ↦ bind (k r) f

/-- Functorial map for rational programs. -/
@[expose] def map {α β : Type*} (f : α → β) (p : RatRAMProg α) : RatRAMProg β :=
  p.bind fun a ↦ .pure (f a)

/-- Output value produced by executing a rational program. -/
@[expose] def run {α : Type*} : RatRAMProg α → α
  | .pure a => a
  | .op1 op x k => run (k (evalRatUnaryOp op x))
  | .op2 op x y k => run (k (evalRatBinaryOp op x y))

/-- Exact number of unary and binary rational operations executed by a program. -/
@[expose] def arithCost {α : Type*} : RatRAMProg α → ℕ
  | .pure _ => 0
  | .op1 op x k => 1 + arithCost (k (evalRatUnaryOp op x))
  | .op2 op x y k => 1 + arithCost (k (evalRatBinaryOp op x y))

/-- Maximum `ratBitLen` over all primitive operation inputs, outputs, and continuations. -/
@[expose] def maxOperandBitLen {α : Type*} : RatRAMProg α → ℕ
  | .pure _ => 0
  | .op1 op x k =>
      max (max (ratBitLen x) (ratBitLen (evalRatUnaryOp op x)))
        (maxOperandBitLen (k (evalRatUnaryOp op x)))
  | .op2 op x y k =>
      max (max (max (ratBitLen x) (ratBitLen y)) (ratBitLen (evalRatBinaryOp op x y)))
        (maxOperandBitLen (k (evalRatBinaryOp op x y)))

@[simp] lemma run_pure {α : Type*} (a : α) : (pure a).run = a := rfl
lemma run_op1 {α : Type*} (op : RatUnaryOp) (x : ℚ) (k : ℚ → RatRAMProg α) :
    (op1 op x k).run = (k (evalRatUnaryOp op x)).run := rfl
lemma run_op2 {α : Type*} (op : RatBinaryOp) (x y : ℚ) (k : ℚ → RatRAMProg α) :
    (op2 op x y k).run = (k (evalRatBinaryOp op x y)).run := rfl

lemma run_bind {α β : Type*} (p : RatRAMProg α) (f : α → RatRAMProg β) :
    (p.bind f).run = (f p.run).run := by
  induction p with
  | pure a => rfl
  | op1 op x k ih => exact ih (evalRatUnaryOp op x)
  | op2 op x y k ih => exact ih (evalRatBinaryOp op x y)

@[simp] lemma arithCost_pure {α : Type*} (a : α) : (pure a).arithCost = 0 := rfl
lemma arithCost_op1 {α : Type*} (op : RatUnaryOp) (x : ℚ) (k : ℚ → RatRAMProg α) :
    (op1 op x k).arithCost = 1 + (k (evalRatUnaryOp op x)).arithCost := rfl
lemma arithCost_op2 {α : Type*} (op : RatBinaryOp) (x y : ℚ) (k : ℚ → RatRAMProg α) :
    (op2 op x y k).arithCost = 1 + (k (evalRatBinaryOp op x y)).arithCost := rfl

lemma arithCost_bind {α β : Type*} (p : RatRAMProg α) (f : α → RatRAMProg β) :
    (p.bind f).arithCost = p.arithCost + (f p.run).arithCost := by
  induction p with
  | pure a => simp [bind, arithCost, run]
  | op1 op x k ih =>
      simp only [bind, arithCost, run]; rw [ih (evalRatUnaryOp op x)]; omega
  | op2 op x y k ih =>
      simp only [bind, arithCost, run]; rw [ih (evalRatBinaryOp op x y)]; omega

lemma arithCost_bind_le {α β : Type*} (p : RatRAMProg α) (f : α → RatRAMProg β) {C : ℕ}
    (hC : (f p.run).arithCost ≤ C) : (p.bind f).arithCost ≤ p.arithCost + C := by
  rw [arithCost_bind]; omega

@[simp] lemma maxOperandBitLen_pure {α : Type*} (a : α) : (pure a).maxOperandBitLen = 0 := rfl

lemma maxOperandBitLen_op1 {α : Type*} (op : RatUnaryOp) (x : ℚ) (k : ℚ → RatRAMProg α) :
    (op1 op x k).maxOperandBitLen =
      max (max (ratBitLen x) (ratBitLen (evalRatUnaryOp op x)))
        (k (evalRatUnaryOp op x)).maxOperandBitLen := rfl

lemma maxOperandBitLen_op2 {α : Type*} (op : RatBinaryOp) (x y : ℚ) (k : ℚ → RatRAMProg α) :
    (op2 op x y k).maxOperandBitLen =
      max (max (max (ratBitLen x) (ratBitLen y)) (ratBitLen (evalRatBinaryOp op x y)))
        (k (evalRatBinaryOp op x y)).maxOperandBitLen := rfl

lemma maxOperandBitLen_bind {α β : Type*} (p : RatRAMProg α) (f : α → RatRAMProg β) :
    (p.bind f).maxOperandBitLen = max p.maxOperandBitLen (f p.run).maxOperandBitLen := by
  induction p with
  | pure a => simp [bind, maxOperandBitLen, run]
  | op1 op x k ih =>
      simp only [bind, maxOperandBitLen, run]
      rw [ih (evalRatUnaryOp op x)]; ac_rfl
  | op2 op x y k ih =>
      simp only [bind, maxOperandBitLen, run]
      rw [ih (evalRatBinaryOp op x y)]; ac_rfl

lemma maxOperandBitLen_bind_le {α β : Type*} (p : RatRAMProg α) (f : α → RatRAMProg β) {B : ℕ}
    (hp : p.maxOperandBitLen ≤ B) (hf : (f p.run).maxOperandBitLen ≤ B) :
    (p.bind f).maxOperandBitLen ≤ B := by
  rw [maxOperandBitLen_bind]; exact max_le hp hf

end RatRAMProg

end RationalComputationModel

/-! ### 3. Rational Approximation of `π` and Its `RatRAMProg` -/

section PiApprox

/-- Partial sum of the rational Maclaurin series of `arctan (1 / b)` of order `M`. -/
def arctanInvRatSeries (b M : ℕ) : ℚ :=
  ∑ n ∈ Finset.range M, (-1 : ℚ) ^ n / ((2 * n + 1 : ℚ) * (b : ℚ) ^ (2 * n + 1))

/-- Euler's rational Machin-like approximation `4 * (arctan(1/2) + arctan(1/3))` to `π`. -/
def approxPiRat (M : ℕ) : ℚ := 4 * (arctanInvRatSeries 2 M + arctanInvRatSeries 3 M)

lemma approxPiRat_def (M : ℕ) :
    approxPiRat M = 4 * (arctanInvRatSeries 2 M + arctanInvRatSeries 3 M) := by rfl

private lemma pi_eq_four_mul_arctan_half_add_third :
    Real.pi = 4 * (Real.arctan (1 / 2 : ℝ) + Real.arctan (1 / 3 : ℝ)) := by
  have hadd : Real.arctan (1 / 2 : ℝ) + Real.arctan (1 / 3 : ℝ) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num : (1 / 2 : ℝ) * (1 / 3 : ℝ) < 1)]; congr 1; norm_num
  rw [hadd, Real.arctan_one]; ring

private lemma abs_arctanInvRatSeries_sub_le {b : ℕ} (hb : 2 ≤ b) (M : ℕ) :
    |((arctanInvRatSeries b M : ℚ) : ℝ) - Real.arctan (1 / (b : ℝ))| ≤ (1 / 4 : ℝ) ^ M := by
  set x : ℝ := 1 / (b : ℝ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 2) hb)
  have hx_nonneg : 0 ≤ x := div_nonneg zero_le_one hb_pos.le
  have hx_le_half : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb)
  have hx_norm : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx_nonneg]; linarith
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (2 * n + 1 : ℝ)
  have hsum : HasSum f (Real.arctan x) := by simpa [f] using Real.hasSum_arctan hx_norm
  have hcast : ((arctanInvRatSeries b M : ℚ) : ℝ) = ∑ n ∈ Finset.range M, f n := by
    simp only [arctanInvRatSeries, f, x, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast, one_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inv_pow]; field_simp [hb_pos.ne', (by positivity : (2 * (n : ℝ) + 1) ≠ 0)]
  rw [hcast]
  have htail_hasSum : HasSum (fun k ↦ f (k + M)) (Real.arctan x - ∑ n ∈ Finset.range M, f n) :=
    (hasSum_nat_add_iff M).mpr (by simpa [sub_add_cancel] using hsum)
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (2 * M + 1) * (1 / 4 : ℝ) ^ k)
      ((1 / 2 : ℝ) ^ (2 * M + 1) * (1 - 1 / 4 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm_le : ∀ k : ℕ, ‖f (k + M)‖ ≤ (1 / 2 : ℝ) ^ (2 * M + 1) * (1 / 4 : ℝ) ^ k := fun k ↦ by
    dsimp only [f]
    have hkm_nn : (0 : ℝ) ≤ ((k + M : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hx_nonneg _), abs_of_pos (by linarith)]
    refine (div_le_self (pow_nonneg hx_nonneg _) (by linarith)).trans ?_
    exact (pow_le_pow_left₀ hx_nonneg hx_le_half _).trans_eq
      (by rw [show 2 * (k + M) + 1 = (2 * M + 1) + 2 * k by omega, pow_add, pow_mul]; norm_num)
  have hnorm_sum : Summable (fun k ↦ ‖f (k + M)‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [abs_sub_comm, ← Real.norm_eq_abs, ← htail_hasSum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    (((hnorm_sum.tsum_le_tsum hterm_le hgeom.summable).trans_eq hgeom.tsum_eq).trans
      ((by rw [pow_succ, pow_mul]; norm_num; ring :
        (1 / 2 : ℝ) ^ (2 * M + 1) * (1 - 1 / 4 : ℝ)⁻¹ = (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ M).le.trans
        (mul_le_of_le_one_left (by positivity) (by norm_num))))

/-- `approxPiRat M` approximates `π` within `8 * (1 / 4) ^ M`. -/
theorem abs_approxPiRat_sub_pi_le (M : ℕ) :
    |((approxPiRat M : ℚ) : ℝ) - Real.pi| ≤ 8 * (1 / 4 : ℝ) ^ M := by
  rw [approxPiRat_def, pi_eq_four_mul_arctan_half_add_third]; push_cast
  have h2 : |((arctanInvRatSeries 2 M : ℚ) : ℝ) - Real.arctan (1 / 2)| ≤ (1 / 4 : ℝ) ^ M := by
    simpa using abs_arctanInvRatSeries_sub_le (b := 2) le_rfl M
  have h3 : |((arctanInvRatSeries 3 M : ℚ) : ℝ) - Real.arctan (1 / 3)| ≤ (1 / 4 : ℝ) ^ M := by
    simpa using abs_arctanInvRatSeries_sub_le (b := 3) (by decide) M
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    show (((arctanInvRatSeries 2 M : ℚ) : ℝ) + ((arctanInvRatSeries 3 M : ℚ) : ℝ)) -
      (Real.arctan (1 / 2) + Real.arctan (1 / 3)) =
      (((arctanInvRatSeries 2 M : ℚ) : ℝ) - Real.arctan (1 / 2)) +
        (((arctanInvRatSeries 3 M : ℚ) : ℝ) - Real.arctan (1 / 3)) by ring]
  linarith [abs_add_le (((arctanInvRatSeries 2 M : ℚ) : ℝ) - Real.arctan (1 / 2))
    (((arctanInvRatSeries 3 M : ℚ) : ℝ) - Real.arctan (1 / 3))]

private lemma natAbs_sum_le_sum_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Bit-length bound on every partial sum `arctanInvRatSeries b k` (`2 ≤ b ≤ 3`, `k ≤ M`) via
common denominator `b ^ (2 * M + 1) * (2 * M + 1)!`. -/
theorem ratBitLen_arctanInvRatSeries_le {b : ℕ} (hb2 : 2 ≤ b) (hb3 : b ≤ 3) {k M : ℕ}
    (hk : k ≤ M) :
    ratBitLen (arctanInvRatSeries b k) ≤ 8 * (M + 1) * (Nat.log2 (M + 2) + 2) := by
  set K : ℕ := Nat.log2 (M + 2) + 2
  have hK_ge3 : 3 ≤ K := by
    have := nat_log2_ge_one (by omega : 2 ≤ M + 2); dsimp only [K]; omega
  set D : ℕ := b ^ (2 * M + 1) * (2 * M + 1).factorial
  have hb_pos : 0 < b := by omega
  have hD_pos : 0 < D := mul_pos (pow_pos hb_pos _) (Nat.factorial_pos _)
  set A : ℤ := ∑ n ∈ Finset.range k, (-1 : ℤ) ^ n *
    ((b ^ (2 * M - 2 * n) : ℕ) : ℤ) * (((2 * M + 1).factorial / (2 * n + 1) : ℕ) : ℤ)
  have h_eq : arctanInvRatSeries b k = (A : ℚ) / (D : ℚ) := by
    rw [arctanInvRatSeries]; dsimp only [A]
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ M := (Finset.mem_range.mp hn).le.trans hk
    have hdvd : 2 * n + 1 ∣ (2 * M + 1).factorial := Nat.dvd_factorial (by omega) (by omega)
    set c : ℕ := (2 * M + 1).factorial / (2 * n + 1)
    have hc_eq : (c : ℚ) * (2 * (n : ℚ) + 1) = ((2 * M + 1).factorial : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hb_pow : (b : ℚ) ^ (2 * M - 2 * n) * (b : ℚ) ^ (2 * n + 1) = (b : ℚ) ^ (2 * M + 1) := by
      rw [← pow_add]; congr 1; omega
    have hden_ne : (2 * (n : ℚ) + 1) * (b : ℚ) ^ (2 * n + 1) ≠ 0 := by positivity
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      Nat.cast_pow]
    rw [div_eq_div_iff hden_ne hD_ne]
    dsimp only [D]; rw [Nat.cast_mul, Nat.cast_pow, ← hc_eq, ← hb_pow]; ring
  rw [h_eq]
  have hlen := ratBitLen_divInt_le A hD_pos
  have hM2_le : 2 * M + 1 ≤ 2 ^ K := by
    have h1 := lt_two_pow_log2_succ (M + 2)
    have h2 : 2 ^ K = 2 * 2 ^ (Nat.log2 (M + 2) + 1) := by dsimp only [K]; rw [pow_succ']
    omega
  have hfac_le : (2 * M + 1).factorial ≤ 2 ^ ((2 * M + 1) * K) :=
    (Nat.factorial_le_pow _).trans
      ((Nat.pow_le_pow_left hM2_le _).trans_eq (by rw [← pow_mul, mul_comm]))
  have hb_pow_le : ∀ e : ℕ, e ≤ 2 * M + 1 → b ^ e ≤ 2 ^ (2 * (2 * M + 1)) := fun e he ↦
    (Nat.pow_le_pow_left hb3 e).trans ((Nat.pow_le_pow_right (by decide) he).trans
      ((Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _).trans_eq (by rw [← pow_mul])))
  have hA_abs : A.natAbs ≤ 2 ^ (K + (2 * (2 * M + 1) + (2 * M + 1) * K)) := by
    have hterm : ∀ n ∈ Finset.range k,
        ((-1 : ℤ) ^ n * ((b ^ (2 * M - 2 * n) : ℕ) : ℤ) *
          (((2 * M + 1).factorial / (2 * n + 1) : ℕ) : ℤ)).natAbs ≤
        2 ^ (2 * (2 * M + 1) + (2 * M + 1) * K) := fun n hn ↦ by
      have hn_le : n ≤ M := (Finset.mem_range.mp hn).le.trans hk
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
        one_pow, one_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      exact (Nat.mul_le_mul (hb_pow_le _ (by omega))
        ((Nat.div_le_self _ _).trans hfac_le)).trans_eq (by rw [← pow_add])
    have hsum : A.natAbs ≤ k * 2 ^ (2 * (2 * M + 1) + (2 * M + 1) * K) :=
      (natAbs_sum_le_sum_natAbs _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by simp))
    exact hsum.trans
      ((Nat.mul_le_mul_right _ (hk.trans (by omega : M ≤ 2 ^ K))).trans_eq (by rw [← pow_add]))
  have hD_le : D ≤ 2 ^ (2 * (2 * M + 1) + (2 * M + 1) * K) :=
    (Nat.mul_le_mul (hb_pow_le (2 * M + 1) le_rfl) hfac_le).trans_eq (by rw [← pow_add])
  have hlogA := nat_log2_le_of_le_two_pow hA_abs
  have hlogD := nat_log2_le_of_le_two_pow hD_le
  have h1 : 8 * M + 6 ≤ 3 * (M + 1) * K := by
    have := Nat.mul_le_mul_left (3 * (M + 1)) hK_ge3; nlinarith
  have h2 : (4 * M + 3) * K ≤ 5 * (M + 1) * K := Nat.mul_le_mul_right K (by omega)
  nlinarith

/-- Bit-length bound on `approxPiRat M`. -/
theorem ratBitLen_approxPiRat_le (M : ℕ) :
    ratBitLen (approxPiRat M) ≤ 40 * (M + 1) * (Nat.log2 (M + 2) + 2) := by
  rw [approxPiRat_def]
  have h2 := ratBitLen_arctanInvRatSeries_le (b := 2) le_rfl (by decide) (le_refl M)
  have h3 := ratBitLen_arctanInvRatSeries_le (b := 3) (by decide) le_rfl (le_refl M)
  have h4 : ratBitLen 4 ≤ 4 := by simpa using ratBitLen_natCast_le 4
  have hmul := ratBitLen_mul_le 4 (arctanInvRatSeries 2 M + arctanInvRatSeries 3 M)
  have hadd := ratBitLen_add_le (arctanInvRatSeries 2 M) (arctanInvRatSeries 3 M)
  have hK : 3 ≤ Nat.log2 (M + 2) + 2 := by have := nat_log2_ge_one (by omega : 2 ≤ M + 2); omega
  nlinarith

/-- Iterative `RatRAMProg` loop accumulating `arctanInvRatSeries b M`. -/
def arctanInvRatSeriesLoopProg (negInvB2 : ℚ) : ℕ → ℚ → ℚ → ℚ → RatRAMProg ℚ
  | 0, acc, powTerm, odd =>
      .op2 .div powTerm odd fun term ↦ .op2 .add acc term fun acc' ↦ .pure acc'
  | rem + 1, acc, powTerm, odd =>
      .op2 .div powTerm odd fun term ↦ .op2 .add acc term fun acc' ↦
        .op2 .mul powTerm negInvB2 fun powTerm' ↦ .op2 .add odd 2 fun odd' ↦
          arctanInvRatSeriesLoopProg negInvB2 rem acc' powTerm' odd'

/-- Structured `RatRAMProg` computing `arctanInvRatSeries b M`. -/
def arctanInvRatSeriesProg (b M : ℕ) : RatRAMProg ℚ :=
  match M with
  | 0 => .pure 0
  | M' + 1 =>
      .op2 .mul (b : ℚ) (b : ℚ) fun b2 ↦
        .op2 .div 1 b2 fun invB2 ↦
          .op1 .neg invB2 fun negInvB2 ↦
            .op2 .div 1 (b : ℚ) fun initPow ↦
              arctanInvRatSeriesLoopProg negInvB2 M' 0 initPow 1

/-- Structured `RatRAMProg` computing Euler's approximation `approxPiRat M`. -/
def approxPiRatProg (M : ℕ) : RatRAMProg ℚ :=
  (arctanInvRatSeriesProg 2 M).bind fun s2 ↦
    (arctanInvRatSeriesProg 3 M).bind fun s3 ↦
      .op2 .add s2 s3 fun sum ↦
        .op2 .mul 4 sum fun res ↦ .pure res

private lemma arctanInvRatSeries_div_odd (b n : ℕ) :
    (-1 : ℚ) ^ n / (b : ℚ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℚ) =
      (-1 : ℚ) ^ n / ((2 * n + 1 : ℚ) * (b : ℚ) ^ (2 * n + 1)) := by
  push_cast; rw [div_div, mul_comm ((b : ℚ) ^ (2 * n + 1))]

private lemma arctanInvRatSeries_step_pow {b : ℕ} (hb : b ≠ 0) (n : ℕ) :
    (-1 : ℚ) ^ n / (b : ℚ) ^ (2 * n + 1) * -(1 / ((b : ℚ) * (b : ℚ))) =
      (-1 : ℚ) ^ (n + 1) / (b : ℚ) ^ (2 * (n + 1) + 1) := by
  have hb_q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, pow_add]
  field_simp [hb_q]; ring

private lemma arctanInvRatSeriesLoopProg_run (b : ℕ) (hb : b ≠ 0) :
    ∀ (rem n : ℕ),
      (arctanInvRatSeriesLoopProg (-(1 / ((b : ℚ) * (b : ℚ)))) rem
        (arctanInvRatSeries b n) ((-1 : ℚ) ^ n / (b : ℚ) ^ (2 * n + 1))
        ((2 * n + 1 : ℕ) : ℚ)).run =
        arctanInvRatSeries b (n + rem + 1)
  | 0, n => by
      simp only [arctanInvRatSeriesLoopProg, RatRAMProg.run_op2, RatRAMProg.run_pure,
        evalRatBinaryOp_div, evalRatBinaryOp_add, arctanInvRatSeries_div_odd]
      rw [Nat.add_zero, arctanInvRatSeries, arctanInvRatSeries, Finset.sum_range_succ]
  | rem + 1, n => by
      simp only [arctanInvRatSeriesLoopProg, RatRAMProg.run_op2, evalRatBinaryOp_div,
        evalRatBinaryOp_add, evalRatBinaryOp_mul, arctanInvRatSeries_div_odd,
        arctanInvRatSeries_step_pow hb]
      rw [show arctanInvRatSeries b n + (-1 : ℚ) ^ n / ((2 * n + 1 : ℚ) * (b : ℚ) ^ (2 * n + 1)) =
          arctanInvRatSeries b (n + 1) by
        rw [arctanInvRatSeries, arctanInvRatSeries, Finset.sum_range_succ],
        show ((2 * n + 1 : ℕ) : ℚ) + 2 = ((2 * (n + 1) + 1 : ℕ) : ℚ) by push_cast; ring]
      have hrec := arctanInvRatSeriesLoopProg_run b hb rem (n + 1)
      rwa [show n + 1 + rem + 1 = n + (rem + 1) + 1 by omega] at hrec

private lemma arctanInvRatSeriesProg_run {b : ℕ} (hb : b ≠ 0) (M : ℕ) :
    (arctanInvRatSeriesProg b M).run = arctanInvRatSeries b M := by
  cases M with
  | zero => simp [arctanInvRatSeriesProg, arctanInvRatSeries]
  | succ M' =>
      simp only [arctanInvRatSeriesProg, RatRAMProg.run_op2, RatRAMProg.run_op1,
        evalRatBinaryOp_mul, evalRatBinaryOp_div, evalRatUnaryOp_neg]
      simpa [arctanInvRatSeries] using arctanInvRatSeriesLoopProg_run b hb M' 0

lemma approxPiRatProg_run (M : ℕ) : (approxPiRatProg M).run = approxPiRat M := by
  rw [approxPiRatProg, RatRAMProg.run_bind, arctanInvRatSeriesProg_run (by decide),
    RatRAMProg.run_bind, arctanInvRatSeriesProg_run (by decide)]
  simp only [RatRAMProg.run_op2, RatRAMProg.run_pure, evalRatBinaryOp_add, evalRatBinaryOp_mul,
    approxPiRat_def]

private lemma arctanInvRatSeriesLoopProg_arithCost (negInvB2 : ℚ) :
    ∀ (rem : ℕ) (acc powTerm odd : ℚ),
      (arctanInvRatSeriesLoopProg negInvB2 rem acc powTerm odd).arithCost = 4 * rem + 2
  | 0, _, _, _ => by simp [arctanInvRatSeriesLoopProg, RatRAMProg.arithCost_op2]
  | rem + 1, _, _, _ => by
      simp only [arctanInvRatSeriesLoopProg, RatRAMProg.arithCost_op2,
        arctanInvRatSeriesLoopProg_arithCost negInvB2 rem]; omega

private lemma arctanInvRatSeriesProg_arithCost_le (b M : ℕ) :
    (arctanInvRatSeriesProg b M).arithCost ≤ 4 * M + 2 := by
  cases M with
  | zero => simp [arctanInvRatSeriesProg]
  | succ M' =>
      simp only [arctanInvRatSeriesProg, RatRAMProg.arithCost_op2, RatRAMProg.arithCost_op1,
        arctanInvRatSeriesLoopProg_arithCost]; omega

theorem approxPiRatProg_arithCost_le (M : ℕ) :
    (approxPiRatProg M).arithCost ≤ 8 * M + 6 := by
  rw [approxPiRatProg, RatRAMProg.arithCost_bind, RatRAMProg.arithCost_bind]
  simp only [RatRAMProg.arithCost_op2, RatRAMProg.arithCost_pure]
  have h2 := arctanInvRatSeriesProg_arithCost_le 2 M
  have h3 := arctanInvRatSeriesProg_arithCost_le 3 M
  omega

private lemma arctanInvRatSeriesLoopProg_maxOperandBitLen_le {b : ℕ} (hb2 : 2 ≤ b) (hb3 : b ≤ 3)
    (M : ℕ) :
    ∀ (rem n : ℕ), n + rem + 1 ≤ M →
      (arctanInvRatSeriesLoopProg (-(1 / ((b : ℚ) * (b : ℚ)))) rem
        (arctanInvRatSeries b n) ((-1 : ℚ) ^ n / (b : ℚ) ^ (2 * n + 1))
        ((2 * n + 1 : ℕ) : ℚ)).maxOperandBitLen ≤
        8 * (M + 1) * (Nat.log2 (M + 2) + 2) := by
  set B : ℕ := 8 * (M + 1) * (Nat.log2 (M + 2) + 2)
  have hK3 : 3 ≤ Nat.log2 (M + 2) + 2 := by have := nat_log2_ge_one (by omega : 2 ≤ M + 2); omega
  have hM2_le : 2 * M + 1 ≤ 2 ^ (Nat.log2 (M + 2) + 2) := by
    have := lt_two_pow_log2_succ (M + 2); rw [pow_succ']; omega
  have hb_len : ratBitLen (b : ℚ) ≤ 4 := by
    have := ratBitLen_natCast_le b; have := nat_log2_le_of_le_two_pow (by omega : b ≤ 2 ^ 2); omega
  have hneg_le : ratBitLen (-(1 / ((b : ℚ) * (b : ℚ)))) ≤ 10 := by
    rw [ratBitLen_neg]
    have h1 := ratBitLen_mul_le (b : ℚ) (b : ℚ)
    have h2 := ratBitLen_div_le 1 ((b : ℚ) * (b : ℚ)); rw [ratBitLen_one] at h2; omega
  have hpow_le : ∀ j ≤ M, ratBitLen ((-1 : ℚ) ^ j / (b : ℚ) ^ (2 * j + 1)) ≤ 4 * M + 4 :=
    fun j hj ↦ by
      rw [show (-1 : ℚ) ^ j / (b : ℚ) ^ (2 * j + 1) =
          (((-1 : ℤ) ^ j : ℤ) : ℚ) / ((b ^ (2 * j + 1) : ℕ) : ℚ) by push_cast; rfl]
      have hlen := ratBitLen_divInt_le ((-1 : ℤ) ^ j) (b := b ^ (2 * j + 1)) (pow_pos (by omega) _)
      have hnum : Nat.log2 ((-1 : ℤ) ^ j).natAbs = 0 := by
        rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow]; simp
      have hden := nat_log2_le_of_le_two_pow <|
        (Nat.pow_le_pow_left hb3 (2 * j + 1)).trans ((Nat.pow_le_pow_right (by decide)
          (by omega)).trans ((Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) (2 * M + 1)).trans_eq
            (by rw [← pow_mul])))
      omega
  have hodd_le : ∀ j ≤ M, ratBitLen ((2 * j + 1 : ℕ) : ℚ) ≤ Nat.log2 (M + 2) + 4 :=
    fun j hj ↦ by
      have := ratBitLen_natCast_le (2 * j + 1)
      have := nat_log2_le_of_le_two_pow (by omega : 2 * j + 1 ≤ 2 ^ (Nat.log2 (M + 2) + 2)); omega
  have hpow_B : ∀ j ≤ M, ratBitLen ((-1 : ℚ) ^ j / (b : ℚ) ^ (2 * j + 1)) ≤ B := fun j hj ↦
    (hpow_le j hj).trans (by dsimp only [B]; nlinarith)
  have hodd_B : ∀ j ≤ M, ratBitLen ((2 * j + 1 : ℕ) : ℚ) ≤ B := fun j hj ↦
    (hodd_le j hj).trans (by dsimp only [B]; nlinarith)
  have hterm_B : ∀ j ≤ M,
      ratBitLen ((-1 : ℚ) ^ j / (b : ℚ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℚ)) ≤ B :=
    fun j hj ↦ by
      have := ratBitLen_div_le ((-1 : ℚ) ^ j / (b : ℚ) ^ (2 * j + 1)) ((2 * j + 1 : ℕ) : ℚ)
      have := hpow_le j hj; have := hodd_le j hj; dsimp only [B]; nlinarith
  have hneg_B : ratBitLen (-(1 / ((b : ℚ) * (b : ℚ)))) ≤ B :=
    hneg_le.trans (by dsimp only [B]; nlinarith)
  have hacc_B : ∀ k ≤ M, ratBitLen (arctanInvRatSeries b k) ≤ B := fun k hk ↦
    ratBitLen_arctanInvRatSeries_le hb2 hb3 hk
  intro rem
  induction rem with
  | zero =>
      intro n hn
      have ha2 : ratBitLen (arctanInvRatSeries b n +
          (-1 : ℚ) ^ n / (b : ℚ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℚ)) ≤ B := by
        rw [arctanInvRatSeries_div_odd, arctanInvRatSeries, ← Finset.sum_range_succ]
        exact hacc_B (n + 1) (by omega)
      simp only [arctanInvRatSeriesLoopProg, RatRAMProg.maxOperandBitLen_op2,
        RatRAMProg.maxOperandBitLen_pure, evalRatBinaryOp_div, evalRatBinaryOp_add,
        max_le_iff, and_assoc]
      exact ⟨hpow_B n (by omega), hodd_B n (by omega), hterm_B n (by omega), hacc_B n (by omega),
        hterm_B n (by omega), ha2, Nat.zero_le _⟩
  | succ rem ih =>
      intro n hn
      have h_acc' : arctanInvRatSeries b n +
          (-1 : ℚ) ^ n / ((2 * n + 1 : ℚ) * (b : ℚ) ^ (2 * n + 1)) =
          arctanInvRatSeries b (n + 1) := by
        rw [arctanInvRatSeries, arctanInvRatSeries, Finset.sum_range_succ]
      have hodd' : ((2 * n + 1 : ℕ) : ℚ) + 2 = ((2 * (n + 1) + 1 : ℕ) : ℚ) := by push_cast; ring
      have ha2 : ratBitLen (arctanInvRatSeries b n +
          (-1 : ℚ) ^ n / (b : ℚ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℚ)) ≤ B := by
        rw [arctanInvRatSeries_div_odd, h_acc']; exact hacc_B (n + 1) (by omega)
      have h2_len : ratBitLen (2 : ℚ) ≤ B := by
        have : ratBitLen (2 : ℚ) ≤ 3 := by simpa using ratBitLen_natCast_le 2
        dsimp only [B]; nlinarith
      have hrec := ih (n + 1) (by omega)
      simp only [arctanInvRatSeriesLoopProg, RatRAMProg.maxOperandBitLen_op2, evalRatBinaryOp_div,
        evalRatBinaryOp_add, evalRatBinaryOp_mul, max_le_iff, and_assoc]
      refine ⟨hpow_B n (by omega), hodd_B n (by omega), hterm_B n (by omega), hacc_B n (by omega),
        hterm_B n (by omega), ha2, hpow_B n (by omega), hneg_B,
        by rw [arctanInvRatSeries_step_pow (by omega)]; exact hpow_B (n + 1) (by omega),
        hodd_B n (by omega), h2_len, by rw [hodd']; exact hodd_B (n + 1) (by omega), ?_⟩
      rwa [arctanInvRatSeries_div_odd, h_acc', arctanInvRatSeries_step_pow (by omega), hodd']

private lemma arctanInvRatSeriesProg_maxOperandBitLen_le {b : ℕ} (hb2 : 2 ≤ b) (hb3 : b ≤ 3)
    (M : ℕ) :
    (arctanInvRatSeriesProg b M).maxOperandBitLen ≤ 8 * (M + 1) * (Nat.log2 (M + 2) + 2) := by
  set B : ℕ := 8 * (M + 1) * (Nat.log2 (M + 2) + 2)
  have hK3 : 3 ≤ Nat.log2 (M + 2) + 2 := by have := nat_log2_ge_one (by omega : 2 ≤ M + 2); omega
  have h24_le_B : 24 ≤ B := by dsimp only [B]; nlinarith
  cases M with
  | zero => simp [arctanInvRatSeriesProg]
  | succ M' =>
      simp only [arctanInvRatSeriesProg, RatRAMProg.maxOperandBitLen_op2,
        RatRAMProg.maxOperandBitLen_op1, evalRatBinaryOp_mul, evalRatBinaryOp_div,
        evalRatUnaryOp_neg, max_le_iff, and_assoc]
      have hb_len : ratBitLen (b : ℚ) ≤ 4 := by
        have := ratBitLen_natCast_le b; have := nat_log2_le_of_le_two_pow (by omega : b ≤ 2 ^ 2)
        omega
      have hb2_len : ratBitLen ((b : ℚ) * (b : ℚ)) ≤ 8 := (ratBitLen_mul_le _ _).trans (by omega)
      have hinv_len : ratBitLen (1 / ((b : ℚ) * (b : ℚ))) ≤ 10 := by
        have := ratBitLen_div_le 1 ((b : ℚ) * (b : ℚ)); rw [ratBitLen_one] at this; omega
      have hneg_len : ratBitLen (-(1 / ((b : ℚ) * (b : ℚ)))) ≤ 10 := by rwa [ratBitLen_neg]
      have h1b_len : ratBitLen (1 / (b : ℚ)) ≤ 6 := by
        have := ratBitLen_div_le 1 (b : ℚ); rw [ratBitLen_one] at this; omega
      have hloop := arctanInvRatSeriesLoopProg_maxOperandBitLen_le hb2 hb3 (M' + 1) M' 0 (by omega)
      simp only [arctanInvRatSeries, Finset.range_zero, Finset.sum_empty, pow_zero, mul_zero,
        zero_add, pow_one, Nat.cast_one] at hloop
      exact ⟨hb_len.trans (by omega), hb_len.trans (by omega), hb2_len.trans (by omega),
        ratBitLen_one.le.trans (by omega), hb2_len.trans (by omega), hinv_len.trans (by omega),
        hinv_len.trans (by omega), hneg_len.trans (by omega), ratBitLen_one.le.trans (by omega),
        hb_len.trans (by omega), h1b_len.trans (by omega), hloop⟩

theorem approxPiRatProg_maxOperandBitLen_le (M : ℕ) :
    (approxPiRatProg M).maxOperandBitLen ≤ 40 * (M + 1) * (Nat.log2 (M + 2) + 2) := by
  set K : ℕ := Nat.log2 (M + 2) + 2
  set B : ℕ := 40 * (M + 1) * K
  have hK3 : 3 ≤ K := by have := nat_log2_ge_one (by omega : 2 ≤ M + 2); dsimp only [K]; omega
  have h4_le : ratBitLen (4 : ℚ) ≤ 4 := by simpa using ratBitLen_natCast_le 4
  have hp2 : (arctanInvRatSeriesProg 2 M).maxOperandBitLen ≤ B :=
    (arctanInvRatSeriesProg_maxOperandBitLen_le (b := 2) le_rfl (by decide) M).trans
      (by dsimp only [B, K]; nlinarith)
  have hp3 : (arctanInvRatSeriesProg 3 M).maxOperandBitLen ≤ B :=
    (arctanInvRatSeriesProg_maxOperandBitLen_le (b := 3) (by decide) le_rfl M).trans
      (by dsimp only [B, K]; nlinarith)
  rw [approxPiRatProg]
  refine RatRAMProg.maxOperandBitLen_bind_le _ _ hp2 ?_
  rw [arctanInvRatSeriesProg_run (by decide)]
  refine RatRAMProg.maxOperandBitLen_bind_le _ _ hp3 ?_
  rw [arctanInvRatSeriesProg_run (by decide)]
  simp only [RatRAMProg.maxOperandBitLen_op2, RatRAMProg.maxOperandBitLen_pure,
    evalRatBinaryOp_add, evalRatBinaryOp_mul, max_le_iff, and_assoc]
  have hs2 := ratBitLen_arctanInvRatSeries_le (b := 2) le_rfl (by decide) (le_refl M)
  have hs3 := ratBitLen_arctanInvRatSeries_le (b := 3) (by decide) le_rfl (le_refl M)
  have hsum : ratBitLen (arctanInvRatSeries 2 M + arctanInvRatSeries 3 M) ≤ 32 * (M + 1) * K := by
    have := ratBitLen_add_le (arctanInvRatSeries 2 M) (arctanInvRatSeries 3 M)
    dsimp only [K] at *; nlinarith
  have hres : ratBitLen (4 * (arctanInvRatSeries 2 M + arctanInvRatSeries 3 M)) ≤ B := by
    have := ratBitLen_mul_le 4 (arctanInvRatSeries 2 M + arctanInvRatSeries 3 M)
    dsimp only [B, K] at *; nlinarith
  exact ⟨hs2.trans (by dsimp only [B, K]; nlinarith), hs3.trans (by dsimp only [B, K]; nlinarith),
    hsum.trans (by dsimp only [B, K]; nlinarith), h4_le.trans (by dsimp only [B, K]; nlinarith),
    hsum.trans (by dsimp only [B, K]; nlinarith), hres, Nat.zero_le _⟩

end PiApprox

/-! ### 4. Pure Rational Bisection Approximation of `1 / √π` -/

section InvSqrtPiApprox

/-- Pure rational bisection loop narrowing `[lo, hi]` for `1 / √P` in `rem` halving steps using
only `add`, `div`, `mul`, and `le`. -/
def bisectInvSqrtPiLoopProg (P : ℚ) : ℕ → ℚ → ℚ → RatRAMProg ℚ
  | 0, lo, _ => .pure lo
  | rem + 1, lo, hi =>
      .op2 .add lo hi fun s ↦
        .op2 .div s 2 fun mid ↦
          .op2 .mul mid mid fun mid2 ↦
            .op2 .mul P mid2 fun lhs ↦
              .op2 .le lhs 1 fun cmp ↦
                if cmp = 1 then bisectInvSqrtPiLoopProg P rem mid hi
                else bisectInvSqrtPiLoopProg P rem lo mid

/-- Structured `RatRAMProg` computing the rational approximation to `1 / √π` at precision
`(1 / 2) ^ k`. -/
def approxInvSqrtPiAuxProg (k : ℕ) : RatRAMProg ℚ :=
  (approxPiRatProg (k + 5)).bind fun P ↦ bisectInvSqrtPiLoopProg P (k + 2) 0 1

/-- Computable dyadic rational approximation to `1 / √π` within `(1 / 2) ^ k`. -/
def approxInvSqrtPiAux (k : ℕ) : ℚ := (approxInvSqrtPiAuxProg k).run

lemma approxInvSqrtPiAux_def (k : ℕ) :
    approxInvSqrtPiAux k = (approxInvSqrtPiAuxProg k).run := by rfl

private lemma bisectInvSqrtPiLoopProg_arithCost (P : ℚ) :
    ∀ (rem : ℕ) (lo hi : ℚ), (bisectInvSqrtPiLoopProg P rem lo hi).arithCost = 5 * rem
  | 0, _, _ => rfl
  | rem + 1, _, _ => by
      simp only [bisectInvSqrtPiLoopProg, RatRAMProg.arithCost_op2, evalRatBinaryOp_le]
      split_ifs <;> rw [bisectInvSqrtPiLoopProg_arithCost P rem] <;> omega

private lemma bisectInvSqrtPiLoopProg_dyadic (P : ℚ) (K : ℕ) :
    ∀ (rem d : ℕ) (lo hi : ℚ) (a b : ℕ),
      d + rem = K → a ≤ 2 ^ d → b ≤ 2 ^ d →
      lo = (a : ℚ) / (2 : ℚ) ^ d → hi = (b : ℚ) / (2 : ℚ) ^ d →
      ∃ a' : ℕ, a' ≤ 2 ^ K ∧ (bisectInvSqrtPiLoopProg P rem lo hi).run = (a' : ℚ) / (2 : ℚ) ^ K
  | 0, d, lo, _, a, _, hK, ha, _, hlo, _ => by
      have hd : d = K := by omega
      subst hd; exact ⟨a, ha, hlo⟩
  | rem + 1, d, lo, hi, a, b, hK, ha, hb, hlo, hhi => by
      have hmid_eq : (lo + hi) / 2 = ((a + b : ℕ) : ℚ) / (2 : ℚ) ^ (d + 1) := by
        rw [hlo, hhi, pow_succ]; push_cast; ring
      have hlo_eq : lo = ((2 * a : ℕ) : ℚ) / (2 : ℚ) ^ (d + 1) := by
        rw [hlo, pow_succ]; push_cast; ring
      have hhi_eq : hi = ((2 * b : ℕ) : ℚ) / (2 : ℚ) ^ (d + 1) := by
        rw [hhi, pow_succ]; push_cast; ring
      have hab_le : a + b ≤ 2 ^ (d + 1) := by rw [pow_succ']; omega
      have h2a_le : 2 * a ≤ 2 ^ (d + 1) := by rw [pow_succ']; omega
      have h2b_le : 2 * b ≤ 2 ^ (d + 1) := by rw [pow_succ']; omega
      by_cases hcmp : P * (((lo + hi) / 2) * ((lo + hi) / 2)) ≤ 1
      · simp only [bisectInvSqrtPiLoopProg, RatRAMProg.run_op2, evalRatBinaryOp_add,
          evalRatBinaryOp_div, evalRatBinaryOp_mul, evalRatBinaryOp_le, hcmp, ↓reduceIte]
        exact bisectInvSqrtPiLoopProg_dyadic P K rem (d + 1) ((lo + hi) / 2) hi (a + b) (2 * b)
          (by omega) hab_le h2b_le hmid_eq hhi_eq
      · simp only [bisectInvSqrtPiLoopProg, RatRAMProg.run_op2, evalRatBinaryOp_add,
          evalRatBinaryOp_div, evalRatBinaryOp_mul, evalRatBinaryOp_le, hcmp, ↓reduceIte,
          zero_ne_one]
        exact bisectInvSqrtPiLoopProg_dyadic P K rem (d + 1) lo ((lo + hi) / 2) (2 * a) (a + b)
          (by omega) h2a_le hab_le hlo_eq hmid_eq

private lemma bisectInvSqrtPiLoopProg_maxOperandBitLen_le (P : ℚ) (K : ℕ) :
    ∀ (rem d : ℕ) (lo hi : ℚ) (a b : ℕ),
      d + rem = K → a ≤ 2 ^ d → b ≤ 2 ^ d →
      lo = (a : ℚ) / (2 : ℚ) ^ d → hi = (b : ℚ) / (2 : ℚ) ^ d →
      (bisectInvSqrtPiLoopProg P rem lo hi).maxOperandBitLen ≤ ratBitLen P + 4 * K + 4
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp [bisectInvSqrtPiLoopProg]
  | rem + 1, d, lo, hi, a, b, hK, ha, hb, hlo, hhi => by
      have h_dyad_len : ∀ (n e eb : ℕ), n ≤ 2 ^ eb →
          ratBitLen ((n : ℚ) / (2 : ℚ) ^ e) ≤ e + eb + 2 := fun n e eb hn ↦ by
        rw [show ((2 : ℚ) ^ e) = ((2 ^ e : ℕ) : ℚ) by push_cast; rfl]
        have := ratBitLen_natDiv_le n (b := 2 ^ e) (by positivity)
        have := nat_log2_le_of_le_two_pow hn
        have := nat_log2_le_of_le_two_pow (le_refl (2 ^ e)); omega
      have hlo_len : ratBitLen lo ≤ 2 * K + 2 := by
        rw [hlo]; exact (h_dyad_len a d d ha).trans (by omega)
      have hhi_len : ratBitLen hi ≤ 2 * K + 2 := by
        rw [hhi]; exact (h_dyad_len b d d hb).trans (by omega)
      have hs_eq : lo + hi = ((a + b : ℕ) : ℚ) / (2 : ℚ) ^ d := by rw [hlo, hhi]; push_cast; ring
      have hs_len : ratBitLen (lo + hi) ≤ 2 * K + 3 := by
        rw [hs_eq]; exact (h_dyad_len (a + b) d (d + 1) (by rw [pow_succ']; omega)).trans (by omega)
      have hmid_eq : (lo + hi) / 2 = ((a + b : ℕ) : ℚ) / (2 : ℚ) ^ (d + 1) := by
        rw [hs_eq, pow_succ]; push_cast; ring
      have hmid_len : ratBitLen ((lo + hi) / 2) ≤ 2 * K + 2 := by
        rw [hmid_eq]
        exact (h_dyad_len (a + b) (d + 1) (d + 1) (by rw [pow_succ']; omega)).trans (by omega)
      have hmid2_len : ratBitLen (((lo + hi) / 2) * ((lo + hi) / 2)) ≤ 4 * K + 4 :=
        (ratBitLen_mul_le _ _).trans (by omega)
      have hlhs_len : ratBitLen (P * (((lo + hi) / 2) * ((lo + hi) / 2))) ≤
          ratBitLen P + 4 * K + 4 := (ratBitLen_mul_le _ _).trans (by omega)
      have h2_len : ratBitLen (2 : ℚ) ≤ 3 := by simpa using ratBitLen_natCast_le 2
      have hcmp_len : ratBitLen (if P * (((lo + hi) / 2) * ((lo + hi) / 2)) ≤ 1 then (1 : ℚ)
          else 0) ≤ 2 := by split_ifs <;> simp
      have hlo_eq : lo = ((2 * a : ℕ) : ℚ) / (2 : ℚ) ^ (d + 1) := by
        rw [hlo, pow_succ]; push_cast; ring
      have hhi_eq : hi = ((2 * b : ℕ) : ℚ) / (2 : ℚ) ^ (d + 1) := by
        rw [hhi, pow_succ]; push_cast; ring
      have hrec : (if (if P * (((lo + hi) / 2) * ((lo + hi) / 2)) ≤ 1 then (1 : ℚ) else 0) = 1
          then bisectInvSqrtPiLoopProg P rem ((lo + hi) / 2) hi
          else bisectInvSqrtPiLoopProg P rem lo ((lo + hi) / 2)).maxOperandBitLen ≤
          ratBitLen P + 4 * K + 4 := by
        by_cases hcmp : P * (((lo + hi) / 2) * ((lo + hi) / 2)) ≤ 1 <;>
          simp only [hcmp, ↓reduceIte, zero_ne_one]
        · exact bisectInvSqrtPiLoopProg_maxOperandBitLen_le P K rem (d + 1) ((lo + hi) / 2) hi
            (a + b) (2 * b) (by omega) (by rw [pow_succ']; omega) (by rw [pow_succ']; omega)
            hmid_eq hhi_eq
        · exact bisectInvSqrtPiLoopProg_maxOperandBitLen_le P K rem (d + 1) lo ((lo + hi) / 2)
            (2 * a) (a + b) (by omega) (by rw [pow_succ']; omega) (by rw [pow_succ']; omega)
            hlo_eq hmid_eq
      simp only [bisectInvSqrtPiLoopProg, RatRAMProg.maxOperandBitLen_op2, evalRatBinaryOp_add,
        evalRatBinaryOp_div, evalRatBinaryOp_mul, evalRatBinaryOp_le, max_le_iff, and_assoc]
      exact ⟨hlo_len.trans (by omega), hhi_len.trans (by omega), hs_len.trans (by omega),
        hs_len.trans (by omega), h2_len.trans (by omega), hmid_len.trans (by omega),
        hmid_len.trans (by omega), hmid_len.trans (by omega), hmid2_len.trans (by omega),
        (by omega : ratBitLen P ≤ ratBitLen P + 4 * K + 4), hmid2_len.trans (by omega), hlhs_len,
        hlhs_len, ratBitLen_one.le.trans (by omega), hcmp_len.trans (by omega), hrec⟩

private lemma bisectInvSqrtPiLoopProg_bounds (P : ℚ) :
    ∀ (rem : ℕ) (lo hi : ℚ),
      0 ≤ lo → lo ≤ hi → P * (lo * lo) ≤ 1 → 1 ≤ P * (hi * hi) →
      let out := (bisectInvSqrtPiLoopProg P rem lo hi).run
      0 ≤ out ∧ P * (out * out) ≤ 1 ∧
        ∃ hi' : ℚ, out ≤ hi' ∧ 1 ≤ P * (hi' * hi') ∧ hi' - out = (hi - lo) * (1 / 2 : ℚ) ^ rem
  | 0, lo, hi, hlo0, hlohi, hlo_sq, hhi_sq => by
      simp only [bisectInvSqrtPiLoopProg, RatRAMProg.run_pure]
      exact ⟨hlo0, hlo_sq, hi, hlohi, hhi_sq, by simp⟩
  | rem + 1, lo, hi, hlo0, hlohi, hlo_sq, hhi_sq => by
      dsimp only; set mid : ℚ := (lo + hi) / 2
      have hlo_mid : lo ≤ mid := by dsimp only [mid]; linarith
      have hmid_hi : mid ≤ hi := by dsimp only [mid]; linarith
      simp only [bisectInvSqrtPiLoopProg, RatRAMProg.run_op2, evalRatBinaryOp_add,
        evalRatBinaryOp_div, evalRatBinaryOp_mul, evalRatBinaryOp_le]
      change let out := (if (if P * (mid * mid) ≤ 1 then (1 : ℚ) else 0) = 1
        then bisectInvSqrtPiLoopProg P rem mid hi else bisectInvSqrtPiLoopProg P rem lo mid).run
        0 ≤ out ∧ P * (out * out) ≤ 1 ∧ ∃ hi', out ≤ hi' ∧ 1 ≤ P * (hi' * hi') ∧
          hi' - out = (hi - lo) * (1 / 2 : ℚ) ^ (rem + 1)
      by_cases hcmp : P * (mid * mid) ≤ 1 <;> simp only [hcmp, ↓reduceIte, zero_ne_one]
      · obtain ⟨h1, h2, hi', h3, h4, h5⟩ :=
          bisectInvSqrtPiLoopProg_bounds P rem mid hi (hlo0.trans hlo_mid) hmid_hi hcmp hhi_sq
        exact ⟨h1, h2, hi', h3, h4, by rw [h5, pow_succ]; dsimp only [mid]; ring⟩
      · obtain ⟨h1, h2, hi', h3, h4, h5⟩ :=
          bisectInvSqrtPiLoopProg_bounds P rem lo mid hlo0 hlo_mid hlo_sq (by linarith)
        exact ⟨h1, h2, hi', h3, h4, by rw [h5, pow_succ]; dsimp only [mid]; ring⟩

private lemma approxPiRat_gt_two_lt_four (k : ℕ) :
    (2 : ℝ) < ((approxPiRat (k + 5) : ℚ) : ℝ) ∧ ((approxPiRat (k + 5) : ℚ) : ℝ) < 4 := by
  have hP_err := abs_approxPiRat_sub_pi_le (k + 5)
  have h_small : 8 * (1 / 4 : ℝ) ^ (k + 5) ≤ (1 / 128 : ℝ) := by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      (by omega : 5 ≤ k + 5); linarith
  have habs := abs_le.mp hP_err
  constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_d2]

lemma approxInvSqrtPiAux_nonneg (k : ℕ) : 0 ≤ approxInvSqrtPiAux k := by
  rw [approxInvSqrtPiAux_def, approxInvSqrtPiAuxProg, RatRAMProg.run_bind, approxPiRatProg_run]
  have hP_gt2 : (2 : ℚ) < approxPiRat (k + 5) := by exact_mod_cast (approxPiRat_gt_two_lt_four k).1
  exact (bisectInvSqrtPiLoopProg_bounds (approxPiRat (k + 5)) (k + 2) 0 1 le_rfl zero_le_one
    (by norm_num) (by linarith)).1

lemma ratBitLen_approxInvSqrtPiAux_le (k : ℕ) :
    ratBitLen (approxInvSqrtPiAux k) ≤ 2 * k + 6 := by
  rw [approxInvSqrtPiAux_def, approxInvSqrtPiAuxProg, RatRAMProg.run_bind, approxPiRatProg_run]
  obtain ⟨a, ha, hout⟩ := bisectInvSqrtPiLoopProg_dyadic (approxPiRat (k + 5)) (k + 2) (k + 2) 0 0 1
    0 1 (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hout, show ((2 : ℚ) ^ (k + 2)) = ((2 ^ (k + 2) : ℕ) : ℚ) by push_cast; rfl]
  have hlen := ratBitLen_natDiv_le a (b := 2 ^ (k + 2)) (by positivity)
  have hlog1 := nat_log2_le_of_le_two_pow ha
  have hlog2 := nat_log2_le_of_le_two_pow (le_refl (2 ^ (k + 2)))
  omega

/-- `approxInvSqrtPiAux k` approximates `1 / √π` within `(1 / 2) ^ k`. -/
theorem abs_approxInvSqrtPiAux_sub_le (k : ℕ) :
    |((approxInvSqrtPiAux k : ℚ) : ℝ) - 1 / √Real.pi| ≤ (1 / 2 : ℝ) ^ k := by
  rw [approxInvSqrtPiAux_def, approxInvSqrtPiAuxProg, RatRAMProg.run_bind, approxPiRatProg_run]
  set P : ℚ := approxPiRat (k + 5); set K : ℕ := k + 2
  have hP_err := abs_approxPiRat_sub_pi_le (k + 5)
  have h_err_small : 8 * (1 / 4 : ℝ) ^ (k + 5) ≤ (1 / 2 : ℝ) ^ (K + 1) := by
    have h1 : (1 / 4 : ℝ) ^ (k + 5) = (1 / 1024 : ℝ) * (1 / 4 : ℝ) ^ k := by rw [pow_add]; ring
    have h2 : (1 / 4 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h3 : (1 / 2 : ℝ) ^ (K + 1) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
      dsimp only [K]; rw [pow_add]; ring
    nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
  have hP_gt2 : (2 : ℝ) < (P : ℝ) := (approxPiRat_gt_two_lt_four k).1
  obtain ⟨hout0, hout_sq, hi', h_le_hi', hhi'_sq, hdiff⟩ :=
    bisectInvSqrtPiLoopProg_bounds P K 0 1 le_rfl zero_le_one (by norm_num)
      (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (P : ℝ) * (1 * 1)))
  set out : ℚ := (bisectInvSqrtPiLoopProg P K 0 1).run
  have hsqrtP_pos : 0 < √(P : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hout0_r : (0 : ℝ) ≤ (out : ℝ) := by exact_mod_cast hout0
  have hhi'0_r : (0 : ℝ) ≤ (hi' : ℝ) := by exact_mod_cast (hout0.trans h_le_hi')
  have hout_sq_r : (out : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    have : (P : ℝ) * ((out : ℝ) * (out : ℝ)) ≤ 1 := by exact_mod_cast hout_sq
    linarith [show (out : ℝ) ^ 2 * (P : ℝ) = (P : ℝ) * ((out : ℝ) * (out : ℝ)) by ring]
  have hhi'_sq_r : 1 / (P : ℝ) ≤ (hi' : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 ≤ (P : ℝ) * ((hi' : ℝ) * (hi' : ℝ)) := by exact_mod_cast hhi'_sq
    linarith [show (hi' : ℝ) ^ 2 * (P : ℝ) = (P : ℝ) * ((hi' : ℝ) * (hi' : ℝ)) by ring]
  have h_inv_sq : (1 / √(P : ℝ)) ^ 2 = 1 / (P : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  have hout_le : (out : ℝ) ≤ 1 / √(P : ℝ) := by nlinarith [show 0 < 1 / √(P : ℝ) by positivity]
  have h_le_hi'_r : 1 / √(P : ℝ) ≤ (hi' : ℝ) := by nlinarith [show 0 < 1 / √(P : ℝ) by positivity]
  have hdiff_r : (hi' : ℝ) - (out : ℝ) = (1 / 2 : ℝ) ^ K := by
    simpa using congrArg (fun q : ℚ ↦ (q : ℝ)) hdiff
  have h_step1 : |(out : ℝ) - 1 / √(P : ℝ)| ≤ (1 / 2 : ℝ) ^ K := by
    rw [abs_le]; constructor <;> linarith
  have h_step2 : |1 / √(P : ℝ) - 1 / √Real.pi| ≤ (1 / 2 : ℝ) ^ (K + 1) := by
    have hsqrtPi_gt1 : 1 < √Real.pi := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
    have hsqrtP_gt1 : 1 < √(P : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hsqrtPi_pos : 0 < √Real.pi := by linarith
    have hden_pos : 0 < √(P : ℝ) * √Real.pi * (√Real.pi + √(P : ℝ)) := by positivity
    have hprod_ge1 : 1 ≤ √(P : ℝ) * √Real.pi :=
      one_le_mul_of_one_le_of_one_le hsqrtP_gt1.le hsqrtPi_gt1.le
    have hden_gt2 : 2 ≤ √(P : ℝ) * √Real.pi * (√Real.pi + √(P : ℝ)) := by nlinarith
    have h_id : 1 / √(P : ℝ) - 1 / √Real.pi =
        (Real.pi - (P : ℝ)) / (√(P : ℝ) * √Real.pi * (√Real.pi + √(P : ℝ))) := by
      rw [show Real.pi - (P : ℝ) = (√Real.pi - √(P : ℝ)) * (√Real.pi + √(P : ℝ)) by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by linarith)]]
      field_simp [hsqrtP_pos.ne', hsqrtPi_pos.ne', (by positivity : √Real.pi + √(P : ℝ) ≠ 0)]
    rw [h_id, abs_div, abs_of_pos hden_pos, abs_sub_comm]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden_gt2).trans
      ((div_le_self (abs_nonneg _) (by norm_num)).trans (hP_err.trans h_err_small))
  have htri : |(out : ℝ) - 1 / √Real.pi| ≤
      |(out : ℝ) - 1 / √(P : ℝ)| + |1 / √(P : ℝ) - 1 / √Real.pi| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le ((out : ℝ) - 1 / √(P : ℝ)) (1 / √(P : ℝ) - 1 / √Real.pi)
  have hsum_k : (1 / 2 : ℝ) ^ K + (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ k := by
    rw [show K + 1 = k + 3 from rfl, show K = k + 2 from rfl, pow_add, pow_add]
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    norm_num; linarith
  linarith

theorem approxInvSqrtPiAuxProg_arithCost_le (k : ℕ) :
    (approxInvSqrtPiAuxProg k).arithCost ≤ 13 * k + 56 := by
  rw [approxInvSqrtPiAuxProg]
  have h1 := approxPiRatProg_arithCost_le (k + 5)
  have h2 := RatRAMProg.arithCost_bind_le (approxPiRatProg (k + 5))
    (fun P ↦ bisectInvSqrtPiLoopProg P (k + 2) 0 1) (C := 5 * (k + 2))
    (by rw [bisectInvSqrtPiLoopProg_arithCost])
  omega

theorem approxInvSqrtPiAuxProg_maxOperandBitLen_le (k : ℕ) :
    (approxInvSqrtPiAuxProg k).maxOperandBitLen ≤ 44 * (k + 6) * (Nat.log2 (k + 7) + 2) := by
  rw [approxInvSqrtPiAuxProg]
  set B : ℕ := 44 * (k + 6) * (Nat.log2 (k + 7) + 2)
  have hK4 : 4 ≤ Nat.log2 (k + 7) + 2 := by
    have := (by decide : 2 ≤ Nat.log2 4).trans (nat_log2_mono (by omega : 4 ≤ k + 7)); omega
  have hp1 : (approxPiRatProg (k + 5)).maxOperandBitLen ≤ B :=
    (approxPiRatProg_maxOperandBitLen_le (k + 5)).trans (by dsimp only [B]; nlinarith)
  refine RatRAMProg.maxOperandBitLen_bind_le _ _ hp1 ?_
  rw [approxPiRatProg_run]
  have hloop := bisectInvSqrtPiLoopProg_maxOperandBitLen_le (approxPiRat (k + 5)) (k + 2) (k + 2)
    0 0 1 0 1 (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP := ratBitLen_approxPiRat_le (k + 5)
  have h4k12 : 4 * (k + 2) + 4 ≤ 4 * (k + 6) * (Nat.log2 (k + 7) + 2) := by nlinarith
  dsimp only [B]; nlinarith

lemma half_pow_two_mul_ceil_log_le {η : ℝ} (hη : 0 < η) :
    (1 / 2 : ℝ) ^ (2 * Nat.ceil (Real.log (1 / η)) + 1) ≤ η := by
  set L : ℕ := Nat.ceil (Real.log (1 / η))
  rcases le_or_gt 1 η with h1 | h1
  · exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (show 1 ≤ 2 * L + 1 by omega)).trans (by linarith)
  · have hexp_le4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h_inv_le : 1 / η ≤ (2 : ℝ) ^ (2 * L + 1) :=
      ((Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr (Nat.le_ceil _))).trans
        ((by rw [← Real.exp_nat_mul, mul_one] : Real.exp (L : ℝ) = (Real.exp 1) ^ L).le.trans
          ((pow_le_pow_left₀ (Real.exp_pos 1).le hexp_le4 L).trans
            ((by rw [pow_mul]; norm_num : (4 : ℝ) ^ L = (2 : ℝ) ^ (2 * L)).le.trans
              (by rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * L) by positivity]))))
    rw [one_div_pow]
    exact (one_div_le_one_div_of_le (by positivity) h_inv_le).trans_eq (one_div_one_div η)

/-- Structured `RatRAMProg` computing `approxInvSqrtPi η` within additive error `η > 0`. -/
def approxInvSqrtPiProg (η : ℝ) : RatRAMProg ℚ :=
  approxInvSqrtPiAuxProg (2 * Nat.ceil (Real.log (1 / η)) + 1)

/-- Rational approximation to `1 / √π` within additive error `η > 0` using bit-length
`O(log^2(1 / η))`. -/
def approxInvSqrtPi (η : ℝ) : ℚ := approxInvSqrtPiAux (2 * Nat.ceil (Real.log (1 / η)) + 1)

lemma approxInvSqrtPi_def (η : ℝ) :
    approxInvSqrtPi η = approxInvSqrtPiAux (2 * Nat.ceil (Real.log (1 / η)) + 1) := by rfl

lemma approxInvSqrtPiProg_run (η : ℝ) : (approxInvSqrtPiProg η).run = approxInvSqrtPi η := by rfl

lemma approxInvSqrtPi_nonneg (η : ℝ) : 0 ≤ approxInvSqrtPi η := by
  rw [approxInvSqrtPi_def]; exact approxInvSqrtPiAux_nonneg _

/-- `approxInvSqrtPi η` approximates `1 / √π` within additive error `η` for all `η > 0`. -/
theorem abs_approxInvSqrtPi_sub_le {η : ℝ} (hη : 0 < η) :
    |((approxInvSqrtPi η : ℚ) : ℝ) - 1 / √Real.pi| ≤ η := by
  rw [approxInvSqrtPi_def]
  exact (abs_approxInvSqrtPiAux_sub_le _).trans (half_pow_two_mul_ceil_log_le hη)

/-- `approxInvSqrtPi η` has bit-length at most `8 * (⌈log(1 / η)⌉₊ + 1) ^ 2`. -/
theorem ratBitLen_approxInvSqrtPi_le (η : ℝ) :
    ratBitLen (approxInvSqrtPi η) ≤ 8 * (Nat.ceil (Real.log (1 / η)) + 1) ^ 2 := by
  rw [approxInvSqrtPi_def]
  have h1 := ratBitLen_approxInvSqrtPiAux_le (2 * Nat.ceil (Real.log (1 / η)) + 1); nlinarith

theorem approxInvSqrtPiProg_arithCost_le (η : ℝ) :
    (approxInvSqrtPiProg η).arithCost ≤ 26 * Nat.ceil (Real.log (1 / η)) + 69 := by
  rw [approxInvSqrtPiProg]
  have := approxInvSqrtPiAuxProg_arithCost_le (2 * Nat.ceil (Real.log (1 / η)) + 1); omega

theorem approxInvSqrtPiProg_maxOperandBitLen_le (η : ℝ) :
    (approxInvSqrtPiProg η).maxOperandBitLen ≤
      616 * (Nat.ceil (Real.log (1 / η)) + 1) * (Nat.log2 (Nat.ceil (Real.log (1 / η)) + 2) +
        2) := by
  rw [approxInvSqrtPiProg]
  set L : ℕ := Nat.ceil (Real.log (1 / η))
  have h := approxInvSqrtPiAuxProg_maxOperandBitLen_le (2 * L + 1)
  have hlog : Nat.log2 (2 * L + 1 + 7) + 2 ≤ 2 * (Nat.log2 (L + 2) + 2) := by
    have hf1 := nat_log2_ge_one (by omega : 2 ≤ L + 2)
    have h3 : 4 * (L + 2) ≤ 2 ^ (Nat.log2 (L + 2) + 3) := by
      have : 2 ^ (Nat.log2 (L + 2) + 3) = 4 * 2 ^ (Nat.log2 (L + 2) + 1) := by
        rw [show Nat.log2 (L + 2) + 3 = (Nat.log2 (L + 2) + 1) + 2 by omega, pow_add]; ring
      have := lt_two_pow_log2_succ (L + 2); omega
    have := nat_log2_le_of_le_two_pow ((by omega : 2 * L + 1 + 7 ≤ 4 * (L + 2)).trans h3); omega
  have hmul := Nat.mul_le_mul (by omega : 2 * L + 1 + 6 ≤ 7 * (L + 1)) hlog
  nlinarith

end InvSqrtPiApprox

/-! ### 5. Rational Taylor Series for `erf q` and Its `RatRAMProg` -/

section ErfRatSeries

/-- `n`-th rational summand `(-1) ^ n * q ^ (2 * n + 1) / ((2 * n + 1) * n!)` of `erf q`. -/
def erfRatSeriesTerm (q : ℚ) (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * q ^ (2 * n + 1) / ((2 * n + 1 : ℚ) * (n.factorial : ℚ))

lemma erfRatSeriesTerm_def (q : ℚ) (n : ℕ) :
    erfRatSeriesTerm q n =
      (-1 : ℚ) ^ n * q ^ (2 * n + 1) / ((2 * n + 1 : ℚ) * (n.factorial : ℚ)) := by rfl

private lemma ratBitLen_erfRatSeriesTerm_scaled_le (q : ℚ) {n N c : ℕ}
    (hn : n ≤ N) (hc0 : 0 < c) (hc : c ≤ 2 * N + 1) :
    ratBitLen ((-1 : ℚ) ^ n * q ^ (2 * n + 1) / ((c : ℚ) * (n.factorial : ℚ))) ≤
      4 * ratBitLen q * (N + 1) * (Nat.log2 (N + 2) + 2) := by
  set a : ℤ := (-1 : ℤ) ^ n * q.num ^ (2 * n + 1)
  set b : ℕ := q.den ^ (2 * n + 1) * c * n.factorial
  have hb_pos : 0 < b := mul_pos (mul_pos (pow_pos q.den_pos _) hc0) n.factorial_pos
  have hterm_eq : (-1 : ℚ) ^ n * q ^ (2 * n + 1) / ((c : ℚ) * (n.factorial : ℚ)) =
      (a : ℚ) / (b : ℚ) := by
    dsimp only [a, b]
    conv_lhs => rw [(Rat.num_div_den q).symm]
    push_cast; rw [div_pow, mul_div_assoc, div_div]; ring
  rw [hterm_eq]
  have hlen := ratBitLen_divInt_le a hb_pos
  have hnum_lt := (lt_two_pow_log2_succ q.num.natAbs).le
  have hden_lt := (lt_two_pow_log2_succ q.den).le
  have ha_abs : a.natAbs ≤ 2 ^ ((2 * N + 1) * (Nat.log2 q.num.natAbs + 1)) := by
    dsimp only [a]
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_pow]
    exact (Nat.pow_le_pow_left hnum_lt _).trans
      ((Nat.pow_mul _ _ _).symm.le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith)))
  have hfac_le : n.factorial ≤ (N + 2) ^ N :=
    (Nat.factorial_le_pow n).trans
      ((Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) hn))
  have hN2_le : N + 2 ≤ 2 ^ (Nat.log2 (N + 2) + 1) := (lt_two_pow_log2_succ (N + 2)).le
  have hb_le : b ≤ 2 ^ ((2 * N + 1) * (Nat.log2 q.den + 1) + (Nat.log2 (N + 2) + 2) +
      N * (Nat.log2 (N + 2) + 1)) := by
    have h1 : q.den ^ (2 * n + 1) ≤ 2 ^ ((2 * N + 1) * (Nat.log2 q.den + 1)) :=
      (Nat.pow_le_pow_left hden_lt _).trans
        ((Nat.pow_mul _ _ _).symm.le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith)))
    have h2 : c ≤ 2 ^ (Nat.log2 (N + 2) + 2) := by rw [Nat.pow_succ]; omega
    have h3 : n.factorial ≤ 2 ^ (N * (Nat.log2 (N + 2) + 1)) :=
      hfac_le.trans ((Nat.pow_le_pow_left hN2_le N).trans_eq (by rw [← Nat.pow_mul, mul_comm]))
    exact (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3).trans_eq (by rw [← Nat.pow_add, ← Nat.pow_add])
  have hlog_a := nat_log2_le_of_le_two_pow ha_abs
  have hlog_b := nat_log2_le_of_le_two_pow hb_le
  have hLq_eq : ratBitLen q = Nat.log2 q.num.natAbs + Nat.log2 q.den + 2 := rfl
  have hLq_ge2 : 2 ≤ ratBitLen q := two_le_ratBitLen q
  set K2 : ℕ := Nat.log2 (N + 2) + 2
  have hK2_ge2 : 2 ≤ K2 := by dsimp only [K2]; omega
  have hstep1 : Nat.log2 a.natAbs + Nat.log2 b + 2 ≤
      (2 * N + 1) * ratBitLen q + (N + 1) * K2 + 2 := by
    have hK_rel : Nat.log2 (N + 2) + 1 ≤ K2 := by dsimp only [K2]; omega
    nlinarith
  have hstep2 : (2 * N + 1) * ratBitLen q + (N + 1) * K2 + 2 ≤ 4 * ratBitLen q * (N + 1) * K2 := by
    have hprod1 : (2 * N + 1) * ratBitLen q * 2 ≤ 2 * ratBitLen q * (N + 1) * K2 := by
      have := Nat.mul_le_mul_left ((2 * N + 1) * ratBitLen q) hK2_ge2; nlinarith
    have hprod2 : 2 * (N + 1) * K2 ≤ ratBitLen q * (N + 1) * K2 :=
      Nat.mul_le_mul_right K2 (Nat.mul_le_mul_right (N + 1) hLq_ge2)
    nlinarith
  exact hlen.trans (hstep1.trans hstep2)

/-- Bit-length bound `\tilde{O}(len(q) · N)` on each rational Maclaurin summand (`n ≤ N`). -/
theorem ratBitLen_erfRatSeriesTerm_le (q : ℚ) {n N : ℕ} (hn : n ≤ N) :
    ratBitLen (erfRatSeriesTerm q n) ≤
      4 * ratBitLen q * (N + 1) * (Nat.log2 (N + 2) + 2) := by
  rw [erfRatSeriesTerm_def]
  exact_mod_cast ratBitLen_erfRatSeriesTerm_scaled_le q (c := 2 * n + 1) hn (by omega) (by omega)

/-- Bit-length bound on every partial sum `∑ n ∈ Finset.range m, erfRatSeriesTerm q n`
(`m ≤ N + 1`) via common denominator `q.den ^ (2 * N + 1) * (2 * N + 1)!`. -/
theorem ratBitLen_erfRatSeriesPartialSum_le (q : ℚ) {m N : ℕ} (hm : m ≤ N + 1) :
    ratBitLen (∑ n ∈ Finset.range m, erfRatSeriesTerm q n) ≤
      5 * ratBitLen q * (N + 1) * (Nat.log2 (N + 2) + 2) := by
  set K2 : ℕ := Nat.log2 (N + 2) + 2
  have hK2_ge3 : 3 ≤ K2 := by
    have := nat_log2_ge_one (by omega : 2 ≤ N + 2); dsimp only [K2]; omega
  set D : ℕ := q.den ^ (2 * N + 1) * (2 * N + 1).factorial
  have hD_pos : 0 < D := mul_pos (pow_pos q.den_pos _) (Nat.factorial_pos _)
  set A : ℤ := ∑ n ∈ Finset.range m, (-1 : ℤ) ^ n * q.num ^ (2 * n + 1) *
    ((q.den ^ (2 * N - 2 * n) : ℕ) : ℤ) *
    (((2 * N + 1).factorial / ((2 * n + 1) * n.factorial) : ℕ) : ℤ)
  have h_eq : ∑ n ∈ Finset.range m, erfRatSeriesTerm q n = (A : ℚ) / (D : ℚ) := by
    dsimp only [A]; rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ N := by have := Finset.mem_range.mp hn; omega
    have hdvd1 : (2 * n + 1) * n.factorial ∣ (2 * n + 1).factorial := by
      rw [Nat.factorial_succ]
      exact Nat.mul_dvd_mul_left (2 * n + 1) (Nat.factorial_dvd_factorial (by omega))
    have hdvd := hdvd1.trans (Nat.factorial_dvd_factorial (by omega : 2 * n + 1 ≤ 2 * N + 1))
    set c : ℕ := (2 * N + 1).factorial / ((2 * n + 1) * n.factorial)
    have hc_eq : (c : ℚ) * ((2 * (n : ℚ) + 1) * (n.factorial : ℚ)) =
        ((2 * N + 1).factorial : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
    have hq_pow : (q.den : ℚ) ^ (2 * N - 2 * n) * (q.den : ℚ) ^ (2 * n + 1) =
        (q.den : ℚ) ^ (2 * N + 1) := by rw [← pow_add]; congr 1; omega
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have hden_ne : (q.den : ℚ) ^ (2 * n + 1) * ((2 * (n : ℚ) + 1) * (n.factorial : ℚ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hq_den)
        (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
    rw [erfRatSeriesTerm_def]
    conv_lhs => rw [(Rat.num_div_den q).symm]
    rw [div_pow, mul_div_assoc, div_div]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      Nat.cast_pow]
    rw [mul_div_assoc', div_eq_div_iff hden_ne hD_ne]
    dsimp only [D]; rw [Nat.cast_mul, Nat.cast_pow, ← hc_eq, ← hq_pow]; ring
  rw [h_eq]
  have hlen := ratBitLen_divInt_le A hD_pos
  set aq : ℕ := Nat.log2 q.num.natAbs + 1
  set bq : ℕ := Nat.log2 q.den + 1
  have hnum_le : q.num.natAbs ≤ 2 ^ aq := (lt_two_pow_log2_succ q.num.natAbs).le
  have hden_le : q.den ≤ 2 ^ bq := (lt_two_pow_log2_succ q.den).le
  have h2N1_le : 2 * N + 1 ≤ 2 ^ K2 := by
    have h1 := lt_two_pow_log2_succ (N + 2)
    have h2 : 2 ^ K2 = 2 * 2 ^ (Nat.log2 (N + 2) + 1) := by dsimp only [K2]; rw [pow_succ']
    omega
  have hfac_le : (2 * N + 1).factorial ≤ 2 ^ ((2 * N + 1) * K2) :=
    (Nat.factorial_le_pow _).trans
      ((Nat.pow_le_pow_left h2N1_le _).trans_eq (by rw [← pow_mul, mul_comm]))
  have hA_abs : A.natAbs ≤ 2 ^ (K2 + ((2 * N + 1) * aq + 2 * N * bq + (2 * N + 1) * K2)) := by
    have hterm : ∀ n ∈ Finset.range m,
        ((-1 : ℤ) ^ n * q.num ^ (2 * n + 1) * ((q.den ^ (2 * N - 2 * n) : ℕ) : ℤ) *
          (((2 * N + 1).factorial / ((2 * n + 1) * n.factorial) : ℕ) : ℤ)).natAbs ≤
        2 ^ ((2 * N + 1) * aq + 2 * N * bq + (2 * N + 1) * K2) := fun n hn ↦ by
      have hn_le : n ≤ N := by have := Finset.mem_range.mp hn; omega
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
        Int.natAbs_one, one_pow, one_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
      have h1 : q.num.natAbs ^ (2 * n + 1) ≤ 2 ^ ((2 * N + 1) * aq) :=
        (Nat.pow_le_pow_left hnum_le (2 * n + 1)).trans
          ((Nat.pow_le_pow_right (Nat.one_le_pow aq 2 (by decide))
            (by omega : 2 * n + 1 ≤ 2 * N + 1)).trans_eq (by rw [← pow_mul, mul_comm]))
      have h2 : q.den ^ (2 * N - 2 * n) ≤ 2 ^ (2 * N * bq) :=
        (Nat.pow_le_pow_left hden_le (2 * N - 2 * n)).trans
          ((Nat.pow_le_pow_right (Nat.one_le_pow bq 2 (by decide))
            (by omega : 2 * N - 2 * n ≤ 2 * N)).trans_eq (by rw [← pow_mul, mul_comm]))
      exact (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) ((Nat.div_le_self _ _).trans hfac_le)).trans_eq
        (by rw [← pow_add, ← pow_add])
    have hsum : A.natAbs ≤ m * 2 ^ ((2 * N + 1) * aq + 2 * N * bq + (2 * N + 1) * K2) :=
      (natAbs_sum_le_sum_natAbs _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by simp))
    exact hsum.trans
      ((Nat.mul_le_mul_right _ (hm.trans (by omega : N + 1 ≤ 2 ^ K2))).trans_eq
        (by rw [← pow_add]))
  have hD_le : D ≤ 2 ^ ((2 * N + 1) * bq + (2 * N + 1) * K2) :=
    (Nat.mul_le_mul ((Nat.pow_le_pow_left hden_le _).trans_eq
      (by rw [← pow_mul, mul_comm])) hfac_le).trans_eq (by rw [← pow_add])
  have hlogA := nat_log2_le_of_le_two_pow hA_abs
  have hlogD := nat_log2_le_of_le_two_pow hD_le
  have hLq_eq : ratBitLen q = aq + bq := by rw [ratBitLen_def]; omega
  have hLq_ge2 : 2 ≤ ratBitLen q := two_le_ratBitLen q
  have h1 : (2 * N + 1) * aq + (4 * N + 1) * bq ≤ (4 * N + 1) * ratBitLen q := by nlinarith
  have h2 : (4 * N + 1) * ratBitLen q ≤ 2 * ratBitLen q * (N + 1) * K2 := by
    have : 4 * N + 1 ≤ 2 * (N + 1) * K2 := by nlinarith
    nlinarith
  have h3 : (4 * N + 3) * K2 ≤ 2 * ratBitLen q * (N + 1) * K2 :=
    Nat.mul_le_mul_right K2 (by nlinarith)
  have h4 : 2 ≤ ratBitLen q * (N + 1) * K2 := by nlinarith
  nlinarith

/-- Iterative `RatRAMProg` loop accumulating partial sums of `erfRatSeriesTerm q n`. -/
def erfRatSeriesLoopProg (negQ2 : ℚ) : ℕ → ℚ → ℚ → ℚ → ℚ → RatRAMProg ℚ
  | 0, acc, term, odd, _ =>
      .op2 .div term odd fun s ↦ .op2 .add acc s fun acc' ↦ .pure acc'
  | rem + 1, acc, term, odd, nRat =>
      .op2 .div term odd fun s ↦ .op2 .add acc s fun acc' ↦
        .op2 .mul term negQ2 fun t1 ↦ .op2 .div t1 nRat fun term' ↦
          .op2 .add odd 2 fun odd' ↦ .op2 .add nRat 1 fun nRat' ↦
            erfRatSeriesLoopProg negQ2 rem acc' term' odd' nRat'

/-- Structured `RatRAMProg` computing `∑ n ∈ Finset.range (N + 1), erfRatSeriesTerm q n`. -/
def erfRatSeriesProg (N : ℕ) (q : ℚ) : RatRAMProg ℚ :=
  .op2 .mul q q fun q2 ↦ .op1 .neg q2 fun negQ2 ↦
    erfRatSeriesLoopProg negQ2 N 0 q 1 1

private lemma erfRatSeries_div_odd (q : ℚ) (n : ℕ) :
    (-1 : ℚ) ^ n * q ^ (2 * n + 1) / (n.factorial : ℚ) / ((2 * n + 1 : ℕ) : ℚ) =
      erfRatSeriesTerm q n := by
  rw [erfRatSeriesTerm_def]; push_cast; rw [div_div, mul_comm (n.factorial : ℚ)]

private lemma erfRatSeries_step_term (q : ℚ) (n : ℕ) :
    (-1 : ℚ) ^ n * q ^ (2 * n + 1) / (n.factorial : ℚ) * -(q * q) / ((n + 1 : ℕ) : ℚ) =
      (-1 : ℚ) ^ (n + 1) * q ^ (2 * (n + 1) + 1) / ((n + 1).factorial : ℚ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, pow_add]
  field_simp [hfac, hn1]; ring

private lemma erfRatSeriesLoopProg_run (q : ℚ) :
    ∀ (rem n : ℕ),
      (erfRatSeriesLoopProg (-(q * q)) rem
        (∑ j ∈ Finset.range n, erfRatSeriesTerm q j)
        ((-1 : ℚ) ^ n * q ^ (2 * n + 1) / (n.factorial : ℚ))
        ((2 * n + 1 : ℕ) : ℚ) ((n + 1 : ℕ) : ℚ)).run =
        ∑ j ∈ Finset.range (n + rem + 1), erfRatSeriesTerm q j
  | 0, n => by
      simp only [erfRatSeriesLoopProg, RatRAMProg.run_op2, RatRAMProg.run_pure,
        evalRatBinaryOp_div, evalRatBinaryOp_add, erfRatSeries_div_odd]
      rw [Nat.add_zero, Finset.sum_range_succ]
  | rem + 1, n => by
      simp only [erfRatSeriesLoopProg, RatRAMProg.run_op2, evalRatBinaryOp_div,
        evalRatBinaryOp_add, evalRatBinaryOp_mul, erfRatSeries_div_odd, erfRatSeries_step_term]
      rw [← Finset.sum_range_succ,
        show ((2 * n + 1 : ℕ) : ℚ) + 2 = ((2 * (n + 1) + 1 : ℕ) : ℚ) by push_cast; ring,
        show ((n + 1 : ℕ) : ℚ) + 1 = ((n + 1 + 1 : ℕ) : ℚ) by push_cast; ring]
      have hrec := erfRatSeriesLoopProg_run q rem (n + 1)
      rwa [show n + 1 + rem + 1 = n + (rem + 1) + 1 by omega] at hrec

lemma erfRatSeriesProg_run (N : ℕ) (q : ℚ) :
    (erfRatSeriesProg N q).run = ∑ n ∈ Finset.range (N + 1), erfRatSeriesTerm q n := by
  simp only [erfRatSeriesProg, RatRAMProg.run_op2, RatRAMProg.run_op1, evalRatBinaryOp_mul,
    evalRatUnaryOp_neg]
  have h := erfRatSeriesLoopProg_run q N 0
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_zero, zero_add, pow_one,
    one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at h
  exact h

private lemma erfRatSeriesLoopProg_arithCost (negQ2 : ℚ) :
    ∀ (rem : ℕ) (acc term odd nRat : ℚ),
      (erfRatSeriesLoopProg negQ2 rem acc term odd nRat).arithCost = 6 * rem + 2
  | 0, _, _, _, _ => by simp [erfRatSeriesLoopProg, RatRAMProg.arithCost_op2]
  | rem + 1, _, _, _, _ => by
      simp only [erfRatSeriesLoopProg, RatRAMProg.arithCost_op2,
        erfRatSeriesLoopProg_arithCost negQ2 rem]; omega

theorem erfRatSeriesProg_arithCost (N : ℕ) (q : ℚ) :
    (erfRatSeriesProg N q).arithCost = 6 * N + 4 := by
  simp only [erfRatSeriesProg, RatRAMProg.arithCost_op2, RatRAMProg.arithCost_op1,
    erfRatSeriesLoopProg_arithCost]; omega

private lemma erfRatSeriesLoopProg_maxOperandBitLen_le (N : ℕ) (q : ℚ) :
    ∀ (rem n : ℕ), n + rem = N →
      (erfRatSeriesLoopProg (-(q * q)) rem
        (∑ j ∈ Finset.range n, erfRatSeriesTerm q j)
        ((-1 : ℚ) ^ n * q ^ (2 * n + 1) / (n.factorial : ℚ))
        ((2 * n + 1 : ℕ) : ℚ) ((n + 1 : ℕ) : ℚ)).maxOperandBitLen ≤
        6 * ratBitLen q * (N + 1) * (Nat.log2 (N + 2) + 2) := by
  set K2 : ℕ := Nat.log2 (N + 2) + 2
  set Lq : ℕ := ratBitLen q
  set B : ℕ := 6 * Lq * (N + 1) * K2
  have hLq2 : 2 ≤ Lq := two_le_ratBitLen q
  have hK2_3 : 3 ≤ K2 := by have := nat_log2_ge_one (by omega : 2 ≤ N + 2); dsimp only [K2]; omega
  have h_2N1_lt : 2 * N + 1 < 2 ^ K2 := by
    have := lt_two_pow_log2_succ (N + 2)
    have h2 : 2 ^ K2 = 2 * 2 ^ (Nat.log2 (N + 2) + 1) := by dsimp only [K2]; rw [pow_succ']
    omega
  have h_negQ2 : ratBitLen (-(q * q)) ≤ 2 * Lq := by
    rw [ratBitLen_neg]; exact (ratBitLen_mul_le q q).trans_eq (by ring)
  have h_prod_ge3 : 3 ≤ (N + 1) * K2 := by nlinarith
  have h_prod_ge2 : 2 ≤ Lq * (N + 1) := by nlinarith
  have h_2Lq_B : 2 * Lq ≤ B := by dsimp only [B]; nlinarith
  have h_2K2_B : K2 + 2 ≤ B := by dsimp only [B]; nlinarith
  have h_small_nat : ∀ k : ℕ, k ≤ 2 * N + 1 → ratBitLen (k : ℚ) ≤ B := fun k hk ↦ by
    have := ratBitLen_natCast_le k
    have := nat_log2_le_of_le_two_pow (hk.trans h_2N1_lt.le); omega
  have hraw : ∀ j : ℕ, j ≤ N →
      ratBitLen ((-1 : ℚ) ^ j * q ^ (2 * j + 1) / (j.factorial : ℚ)) ≤
        4 * Lq * (N + 1) * K2 := fun j hj ↦ by
    simpa using ratBitLen_erfRatSeriesTerm_scaled_le q (c := 1) hj (by decide) (by omega)
  have hraw_B : ∀ j ≤ N, ratBitLen ((-1 : ℚ) ^ j * q ^ (2 * j + 1) / (j.factorial : ℚ)) ≤ B :=
    fun j hj ↦ (hraw j hj).trans (by dsimp only [B]; nlinarith)
  have hs_B : ∀ j ≤ N,
      ratBitLen ((-1 : ℚ) ^ j * q ^ (2 * j + 1) / (j.factorial : ℚ) /
        ((2 * j + 1 : ℕ) : ℚ)) ≤ B := fun j hj ↦ by
    rw [erfRatSeries_div_odd]
    exact (ratBitLen_erfRatSeriesTerm_le q hj).trans (by dsimp only [B, Lq, K2]; nlinarith)
  have hacc_B : ∀ m ≤ N + 1, ratBitLen (∑ j ∈ Finset.range m, erfRatSeriesTerm q j) ≤ B :=
    fun m hm ↦ (ratBitLen_erfRatSeriesPartialSum_le q hm).trans
      (by dsimp only [B, Lq, K2]; nlinarith)
  intro rem
  induction rem with
  | zero =>
      intro n hn
      have ha2 : ratBitLen (∑ j ∈ Finset.range n, erfRatSeriesTerm q j +
          (-1 : ℚ) ^ n * q ^ (2 * n + 1) / (n.factorial : ℚ) / ((2 * n + 1 : ℕ) : ℚ)) ≤ B := by
        rw [erfRatSeries_div_odd, ← Finset.sum_range_succ]; exact hacc_B (n + 1) (by omega)
      simp only [erfRatSeriesLoopProg, RatRAMProg.maxOperandBitLen_op2,
        RatRAMProg.maxOperandBitLen_pure, evalRatBinaryOp_div, evalRatBinaryOp_add,
        max_le_iff, and_assoc]
      exact ⟨hraw_B n (by omega), h_small_nat (2 * n + 1) (by omega), hs_B n (by omega),
        hacc_B n (by omega), hs_B n (by omega), ha2, Nat.zero_le _⟩
  | succ rem ih =>
      intro n hn
      have hn_le : n ≤ N := by omega
      have hodd' : ((2 * n + 1 : ℕ) : ℚ) + 2 = ((2 * (n + 1) + 1 : ℕ) : ℚ) := by push_cast; ring
      have hn' : ((n + 1 : ℕ) : ℚ) + 1 = ((n + 1 + 1 : ℕ) : ℚ) := by push_cast; ring
      have ha2 : ratBitLen (∑ j ∈ Finset.range n, erfRatSeriesTerm q j +
          (-1 : ℚ) ^ n * q ^ (2 * n + 1) / (n.factorial : ℚ) / ((2 * n + 1 : ℕ) : ℚ)) ≤ B := by
        rw [erfRatSeries_div_odd, ← Finset.sum_range_succ]; exact hacc_B (n + 1) (by omega)
      have ht1 : ratBitLen ((-1 : ℚ) ^ n * q ^ (2 * n + 1) / (n.factorial : ℚ) * -(q * q)) ≤ B := by
        have hmul := ratBitLen_mul_le ((-1 : ℚ) ^ n * q ^ (2 * n + 1) / (n.factorial : ℚ))
          (-(q * q))
        have hr := hraw n hn_le; have : 2 * Lq ≤ Lq * (N + 1) * K2 := by nlinarith
        dsimp only [B] at *; nlinarith
      have hterm'_len : ratBitLen ((-1 : ℚ) ^ n * q ^ (2 * n + 1) / (n.factorial : ℚ) * -(q * q) /
          ((n + 1 : ℕ) : ℚ)) ≤ B := by
        rw [erfRatSeries_step_term]; exact hraw_B (n + 1) (by omega)
      have h1_len : ratBitLen (1 : ℚ) ≤ B := by rw [ratBitLen_one]; dsimp only [B]; nlinarith
      have hodd'_len : ratBitLen (((2 * n + 1 : ℕ) : ℚ) + 2) ≤ B := by
        rw [hodd']; exact h_small_nat (2 * (n + 1) + 1) (by omega)
      have hn'_len : ratBitLen (((n + 1 : ℕ) : ℚ) + 1) ≤ B := by
        rw [hn']; exact h_small_nat (n + 2) (by omega)
      have hrec := ih (n + 1) (by omega)
      simp only [erfRatSeriesLoopProg, RatRAMProg.maxOperandBitLen_op2, evalRatBinaryOp_div,
        evalRatBinaryOp_add, evalRatBinaryOp_mul, max_le_iff, and_assoc]
      refine ⟨hraw_B n hn_le, h_small_nat (2 * n + 1) (by omega), hs_B n hn_le,
        hacc_B n (by omega), hs_B n hn_le, ha2, hraw_B n hn_le, h_negQ2.trans h_2Lq_B, ht1,
        ht1, h_small_nat (n + 1) (by omega), hterm'_len, h_small_nat (2 * n + 1) (by omega),
        h_small_nat 2 (by omega), hodd'_len, h_small_nat (n + 1) (by omega), h1_len, hn'_len, ?_⟩
      rwa [erfRatSeries_div_odd, ← Finset.sum_range_succ, erfRatSeries_step_term, hodd', hn']

theorem erfRatSeriesProg_maxOperandBitLen_le (N : ℕ) (q : ℚ) :
    (erfRatSeriesProg N q).maxOperandBitLen ≤
      6 * ratBitLen q * (N + 1) * (Nat.log2 (N + 2) + 2) := by
  set K2 : ℕ := Nat.log2 (N + 2) + 2
  set Lq : ℕ := ratBitLen q
  set B : ℕ := 6 * Lq * (N + 1) * K2
  have hLq2 : 2 ≤ Lq := two_le_ratBitLen q
  have hK2_3 : 3 ≤ K2 := by have := nat_log2_ge_one (by omega : 2 ≤ N + 2); dsimp only [K2]; omega
  have h_prod_ge3 : 3 ≤ (N + 1) * K2 := by nlinarith
  have hq_B : ratBitLen q ≤ B := by dsimp only [B, Lq]; nlinarith
  have hq2_B : ratBitLen (q * q) ≤ B :=
    (ratBitLen_mul_le q q).trans (by dsimp only [B, Lq]; nlinarith)
  have hnegQ2_B : ratBitLen (-(q * q)) ≤ B := by rwa [ratBitLen_neg]
  have hloop := erfRatSeriesLoopProg_maxOperandBitLen_le N q N 0 (by omega)
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_zero, zero_add, pow_one,
    one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at hloop
  simp only [erfRatSeriesProg, RatRAMProg.maxOperandBitLen_op2, RatRAMProg.maxOperandBitLen_op1,
    evalRatBinaryOp_mul, evalRatUnaryOp_neg, max_le_iff, and_assoc]
  exact ⟨hq_B, hq_B, hq2_B, hq2_B, hnegQ2_B, hloop⟩

end ErfRatSeries

end Papers.arxiv_2503_11099
