module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadisetty Sai Yashwanth, "On the Structure
   of Floating-Point Noise in Batch-Invariant GPU Matrix Multiplication", arXiv:2511.00025,
   https://arxiv.org/abs/2511.00025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Non-Associativity and Reduction-Order Divergence in Matrix Multiplication

This module formalizes the IEEE-754 floating-point foundations, non-associativity of floating-point
addition, reduction-order divergence between single-input and batched matrix multiplication, and
Higham forward rounding-error bounds for Tadisetty Sai Yashwanth's preprint
*On the Structure of Floating-Point Noise in Batch-Invariant GPU Matrix Multiplication*
(`arXiv:2511.00025`).

## Main declarations

- Precision formats and benchmark parameters:
  `bfloat16Precision`, `float16Precision`, `bfloat16UnitRoundoff_eq`, `float16UnitRoundoff_eq`,
  `float16UnitRoundoff_lt_bfloat16UnitRoundoff`, `bfloat16UnitRoundoff_eq_eight_mul_float16`,
  `benchTrials`, `benchDin`, `benchDout`, `benchBatchSize`, `two_le_benchBatchSize`,
  `three_le_benchDin`, `two_le_benchDout`, `two_le_benchTrials`.
- IEEE-754 round-to-nearest arithmetic and addition non-associativity:
  `rnAdd`, `rnMul`, `rnAdd_comm`, `rnMul_comm`, `rnAdd_zero`, `rnMul_zero`, `isFloatRound_rnAdd`,
  `isFloatRound_rnMul`, `isBinaryFloat_two_pow_add_two`, `isBinaryFloat_half`,
  `rnAdd_two_pow_add_two_half_left`, `rnAdd_two_pow_add_two_half_right`,
  `rnAdd_not_assoc_of_two_le`, `exists_rnAdd_not_assoc_bfloat16`,
  `exists_rnAdd_not_assoc_float16`, `exists_flAdd_not_assoc`.
- Reduction-order divergence and forward error bounds in single vs. batched matrix multiplication:
  `rnSumLeft`, `rnSumRight`, `rnDotLeft`, `rnDotRight`, `rnSingleMatVec`, `rnBatchedMatMul`,
  `exact_single_eq_batched_row_zero`, `exists_single_ne_batched_matmul`,
  `exists_single_ne_batched_matmul_bfloat16`, `exists_single_ne_batched_matmul_float16`,
  `single_batched_flMatMul_diff_le`, `rnSumRight_eq_rnSumLeft_rev`,
  `single_batched_rnMatMul_diff_le`.

## Source correspondence

- `neurips_2025.tex` (Introduction, Background, and Results):
  - Precision formats (`bfloat16` with $p = 8$, `float16` with $p = 11$) and experimental setup
    ($N = 10{,}000$, $d_{\mathrm{in}} = 512$, $d_{\mathrm{out}} = 1024$, $B = 16$).
  - Non-associativity $(a + b) + c \neq a + (b + c)$ under IEEE-754 round-to-nearest-even and
    general relative-perturbation floating-point addition.
  - Divergence between left-to-right single-vector matrix-vector multiplication and right-to-left
    batched matrix multiplication on identical exact row inputs, together with Higham forward
    rounding-error bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00025

/-! ### IEEE-754 half-precision formats and benchmark dimensions -/

section PrecisionAndBench

/-- Significand precision `p = 8` of IEEE/Google `bfloat16` (1 sign, 8 exponent, 7 explicit
mantissa bits). -/
def bfloat16Precision : ℕ := 8

/-- Definitional expansion of `bfloat16Precision`. -/
theorem bfloat16Precision_def : bfloat16Precision = 8 := by rfl

/-- Simplification lemma for `bfloat16Precision`. -/
@[simp, grind =] theorem bfloat16Precision_eq : bfloat16Precision = 8 := by rfl

/-- Significand precision `p = 11` of IEEE-754 `float16` (binary16: 1 sign, 5 exponent, 10
explicit mantissa bits). -/
def float16Precision : ℕ := 11

/-- Definitional expansion of `float16Precision`. -/
theorem float16Precision_def : float16Precision = 11 := by rfl

/-- Simplification lemma for `float16Precision`. -/
@[simp, grind =] theorem float16Precision_eq : float16Precision = 11 := by rfl

/-- Unit roundoff `u = 2 ^ (-8)` for `bfloat16`. -/
theorem bfloat16UnitRoundoff_eq :
    FloatingPoint.unitRoundoff bfloat16Precision = (2 : ℝ) ^ (-8 : ℤ) := by
  rw [FloatingPoint.unitRoundoff_def, bfloat16Precision_def]
  norm_num

/-- Unit roundoff `u = 2 ^ (-11)` for `float16`. -/
theorem float16UnitRoundoff_eq :
    FloatingPoint.unitRoundoff float16Precision = (2 : ℝ) ^ (-11 : ℤ) := by
  rw [FloatingPoint.unitRoundoff_def, float16Precision_def]
  norm_num

/-- `float16` has strictly smaller unit roundoff than `bfloat16`. -/
theorem float16UnitRoundoff_lt_bfloat16UnitRoundoff :
    FloatingPoint.unitRoundoff float16Precision < FloatingPoint.unitRoundoff bfloat16Precision := by
  rw [float16UnitRoundoff_eq, bfloat16UnitRoundoff_eq]
  norm_num

/-- `bfloat16` unit roundoff is `8` times `float16` unit roundoff (`2 ^ (-8) = 8 * 2 ^ (-11)`). -/
theorem bfloat16UnitRoundoff_eq_eight_mul_float16 :
    FloatingPoint.unitRoundoff bfloat16Precision =
      8 * FloatingPoint.unitRoundoff float16Precision := by
  rw [bfloat16UnitRoundoff_eq, float16UnitRoundoff_eq]
  norm_num

/-- Number of independent matrix multiplication trials `N = 10000` in the GPU benchmark. -/
def benchTrials : ℕ := 10000

/-- Definitional expansion of `benchTrials`. -/
theorem benchTrials_def : benchTrials = 10000 := by rfl

/-- Simplification lemma for `benchTrials`. -/
@[simp, grind =] theorem benchTrials_eq : benchTrials = 10000 := by rfl

/-- Input dimension `d_in = 512` in the GPU benchmark. -/
def benchDin : ℕ := 512

/-- Definitional expansion of `benchDin`. -/
theorem benchDin_def : benchDin = 512 := by rfl

/-- Simplification lemma for `benchDin`. -/
@[simp, grind =] theorem benchDin_eq : benchDin = 512 := by rfl

/-- Output dimension `d_out = 1024` in the GPU benchmark. -/
def benchDout : ℕ := 1024

/-- Definitional expansion of `benchDout`. -/
theorem benchDout_def : benchDout = 1024 := by rfl

/-- Simplification lemma for `benchDout`. -/
@[simp, grind =] theorem benchDout_eq : benchDout = 1024 := by rfl

/-- Batch size `B = 16` in the GPU benchmark. -/
def benchBatchSize : ℕ := 16

/-- Definitional expansion of `benchBatchSize`. -/
theorem benchBatchSize_def : benchBatchSize = 16 := by rfl

/-- Simplification lemma for `benchBatchSize`. -/
@[simp, grind =] theorem benchBatchSize_eq : benchBatchSize = 16 := by rfl

/-- The benchmark batch size satisfies `2 ≤ benchBatchSize` (so `benchBatchSize - 1` is nonzero
and row index `0` is valid). -/
theorem two_le_benchBatchSize : 2 ≤ benchBatchSize := by
  rw [benchBatchSize_def]
  decide

/-- The benchmark input dimension satisfies `3 ≤ benchDin`. -/
theorem three_le_benchDin : 3 ≤ benchDin := by
  rw [benchDin_def]
  decide

/-- The benchmark output dimension satisfies `2 ≤ benchDout`. -/
theorem two_le_benchDout : 2 ≤ benchDout := by
  rw [benchDout_def]
  decide

/-- The benchmark trial count satisfies `2 ≤ benchTrials` (so sample covariance denominator `N - 1`
is positive). -/
theorem two_le_benchTrials : 2 ≤ benchTrials := by
  rw [benchTrials_def]
  decide

end PrecisionAndBench

/-! ### IEEE-754 round-to-nearest arithmetic and addition non-associativity -/

section RoundToNearestArith

/-- IEEE-754 precision-`p` round-to-nearest ties-to-even floating-point addition
`fl(a + b) = rnBinade p (a + b)`. -/
noncomputable def rnAdd (p : ℕ) (a b : ℝ) : ℝ := FloatingPoint.rnBinade p (a + b)

/-- Definitional expansion of `rnAdd`. -/
theorem rnAdd_def (p : ℕ) (a b : ℝ) : rnAdd p a b = FloatingPoint.rnBinade p (a + b) := by rfl

/-- IEEE-754 precision-`p` round-to-nearest ties-to-even floating-point multiplication
`fl(a * b) = rnBinade p (a * b)`. -/
noncomputable def rnMul (p : ℕ) (a b : ℝ) : ℝ := FloatingPoint.rnBinade p (a * b)

/-- Definitional expansion of `rnMul`. -/
theorem rnMul_def (p : ℕ) (a b : ℝ) : rnMul p a b = FloatingPoint.rnBinade p (a * b) := by rfl

/-- Floating-point addition `rnAdd` is commutative. -/
theorem rnAdd_comm (p : ℕ) (a b : ℝ) : rnAdd p a b = rnAdd p b a := by
  rw [rnAdd_def, rnAdd_def, add_comm]

/-- Floating-point multiplication `rnMul` is commutative. -/
theorem rnMul_comm (p : ℕ) (a b : ℝ) : rnMul p a b = rnMul p b a := by
  rw [rnMul_def, rnMul_def, mul_comm]

/-- Adding `0` on the right preserves any exact precision-`p` binary float. -/
theorem rnAdd_zero {p : ℕ} {a : ℝ} (ha : FloatingPoint.IsBinaryFloat p a) :
    rnAdd p a 0 = a := by
  rw [rnAdd_def, add_zero]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [FloatingPoint.isBinaryFloat_iff] at ha
    rcases ha with rfl | ⟨_, _, hlo, hhi, _⟩
    · exact FloatingPoint.rnBinade_zero 0
    · exfalso
      simp at hlo hhi
      omega
  · exact FloatingPoint.rnBinade_eq_self_of_isBinaryFloat hp ha

/-- Adding `0` on the left preserves any exact precision-`p` binary float. -/
theorem zero_rnAdd {p : ℕ} {a : ℝ} (ha : FloatingPoint.IsBinaryFloat p a) :
    rnAdd p 0 a = a := by
  rw [rnAdd_comm, rnAdd_zero ha]

/-- Multiplying by `0` on the right yields `0`. -/
@[simp, grind =] theorem rnMul_zero (p : ℕ) (a : ℝ) : rnMul p a 0 = 0 := by
  rw [rnMul_def, mul_zero, FloatingPoint.rnBinade_zero]

/-- Multiplying by `0` on the left yields `0`. -/
@[simp, grind =] theorem zero_rnMul (p : ℕ) (a : ℝ) : rnMul p 0 a = 0 := by
  rw [rnMul_def, zero_mul, FloatingPoint.rnBinade_zero]

/-- `rnAdd p a b` satisfies the standard relative rounding model with `unitRoundoff p`. -/
theorem isFloatRound_rnAdd (p : ℕ) (a b : ℝ) :
    FloatingPoint.IsFloatRound (FloatingPoint.unitRoundoff p) (a + b) (rnAdd p a b) := by
  rw [rnAdd_def]
  exact FloatingPoint.isFloatRound_rnBinade p (a + b)

/-- `rnMul p a b` satisfies the standard relative rounding model with `unitRoundoff p`. -/
theorem isFloatRound_rnMul (p : ℕ) (a b : ℝ) :
    FloatingPoint.IsFloatRound (FloatingPoint.unitRoundoff p) (a * b) (rnMul p a b) := by
  rw [rnMul_def]
  exact FloatingPoint.isFloatRound_rnBinade p (a * b)

/-- `rnAdd p a b` lies in the precision-`p` binary floating-point grid whenever `1 ≤ p`. -/
theorem isBinaryFloat_rnAdd {p : ℕ} (hp : 1 ≤ p) (a b : ℝ) :
    FloatingPoint.IsBinaryFloat p (rnAdd p a b) := by
  rw [rnAdd_def]
  exact FloatingPoint.isBinaryFloat_rnBinade hp (a + b)

/-- `rnMul p a b` lies in the precision-`p` binary floating-point grid whenever `1 ≤ p`. -/
theorem isBinaryFloat_rnMul {p : ℕ} (hp : 1 ≤ p) (a b : ℝ) :
    FloatingPoint.IsBinaryFloat p (rnMul p a b) := by
  rw [rnMul_def]
  exact FloatingPoint.isBinaryFloat_rnBinade hp (a * b)

/-- For `2 ≤ p`, `(2 : ℝ) ^ p + 2 = (2 ^ (p - 1) + 1) * 2 ^ 1` is an exact precision-`p` binary
float. -/
theorem isBinaryFloat_two_pow_add_two {p : ℕ} (hp : 2 ≤ p) :
    FloatingPoint.IsBinaryFloat p ((2 : ℝ) ^ p + 2) := by
  rw [FloatingPoint.isBinaryFloat_iff]
  refine Or.inr ⟨(p : ℤ), ((2 ^ (p - 1) + 1 : ℕ) : ℤ), ?_, ?_, ?_⟩
  · have hnat : ((2 ^ (p - 1) + 1 : ℕ) : ℤ).natAbs = 2 ^ (p - 1) + 1 :=
      Int.natAbs_natCast _
    omega
  · have hnat : ((2 ^ (p - 1) + 1 : ℕ) : ℤ).natAbs = 2 ^ (p - 1) + 1 :=
      Int.natAbs_natCast _
    have hp1 : p = (p - 1) + 1 := by omega
    have hpow : 2 ^ p = 2 ^ (p - 1) + 2 ^ (p - 1) := by
      conv_lhs => rw [hp1, pow_succ]
      omega
    have hge2 : 2 ≤ 2 ^ (p - 1) :=
      @Nat.pow_le_pow_right 2 (by norm_num) 1 (p - 1) (by omega)
    omega
  · have hp1 : p = (p - 1) + 1 := by omega
    have hpow : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 := by
      conv_lhs => rw [hp1, pow_succ]
    rw [add_sub_cancel_left, zpow_one]
    push_cast
    rw [hpow]
    ring

/-- For `1 ≤ p`, `1 / 2 = 2 ^ (-1 : ℤ)` is an exact precision-`p` binary float. -/
theorem isBinaryFloat_half {p : ℕ} (hp : 1 ≤ p) :
    FloatingPoint.IsBinaryFloat p (1 / 2) := by
  rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
  exact FloatingPoint.isBinaryFloat_zpow_two hp (-1)

/-- Left-associated addition `((2 ^ p + 2) ⊕ 1/2) ⊕ 1/2` absorbs both `1/2` terms and evaluates
to `2 ^ p + 2` for every `2 ≤ p`. -/
theorem rnAdd_two_pow_add_two_half_left {p : ℕ} (hp : 2 ≤ p) :
    rnAdd p (rnAdd p ((2 : ℝ) ^ p + 2) (1 / 2)) (1 / 2) = (2 : ℝ) ^ p + 2 := by
  have hp_nat : 4 ≤ 2 ^ p := @Nat.pow_le_pow_right 2 (by norm_num) 2 p hp
  have hp_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast hp_nat
  have hlo : (2 : ℝ) ^ (p : ℤ) ≤ (2 : ℝ) ^ p + 2 := by
    rw [zpow_natCast]
    linarith
  have hhi : (2 : ℝ) ^ p + 2 < (2 : ℝ) ^ ((p : ℤ) + 1) := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    linarith
  have hhalf_lt : (1 / 2 : ℝ) < (2 : ℝ) ^ ((p : ℤ) - (p : ℤ)) := by
    rw [sub_self, zpow_zero]
    norm_num
  have hstep : rnAdd p ((2 : ℝ) ^ p + 2) (1 / 2) = (2 : ℝ) ^ p + 2 := by
    rw [rnAdd_def]
    exact FloatingPoint.rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp
      (by omega) (p : ℤ) (isBinaryFloat_two_pow_add_two hp) hlo hhi (by norm_num) hhalf_lt
  rw [hstep, hstep]

/-- Right-associated addition `(2 ^ p + 2) ⊕ (1/2 ⊕ 1/2)` combines `1/2 + 1/2 = 1` first and then
rounds the exact half-ULP tie `(2 ^ p + 2) + 1` to the even grid point `2 ^ p + 4` for `2 ≤ p`. -/
theorem rnAdd_two_pow_add_two_half_right {p : ℕ} (hp : 2 ≤ p) :
    rnAdd p ((2 : ℝ) ^ p + 2) (rnAdd p (1 / 2) (1 / 2)) = (2 : ℝ) ^ p + 4 := by
  have hhalf : rnAdd p (1 / 2) (1 / 2) = 1 := by
    rw [rnAdd_def, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, FloatingPoint.rnBinade_one (by omega)]
  set z : ℝ := (2 : ℝ) ^ p + 3
  have hz_pos : 0 < z := by positivity
  have hp_nat : 4 ≤ 2 ^ p := @Nat.pow_le_pow_right 2 (by norm_num) 2 p hp
  have hp_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast hp_nat
  have hz_exp : FloatingPoint.binadeExponent z = (p : ℤ) := by
    rw [FloatingPoint.binadeExponent_eq_iff hz_pos.ne', abs_of_pos hz_pos]
    refine ⟨?_, ?_⟩
    · rw [zpow_natCast]
      linarith
    · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
      linarith
  have hulp : FloatingPoint.binadeUlp p z = 2 := by
    rw [FloatingPoint.binadeUlp_of_ne_zero p hz_pos.ne', hz_exp, add_sub_cancel_left, zpow_one]
  set n : ℤ := ((2 ^ (p - 1) + 2 : ℕ) : ℤ)
  have hn_even : Even n := by
    have hp1 : p - 1 = (p - 2) + 1 := by omega
    refine ⟨((2 ^ (p - 2) + 1 : ℕ) : ℤ), ?_⟩
    push_cast [n]
    rw [hp1, pow_succ']
    ring
  have hp_succ : p = (p - 1) + 1 := by omega
  have hpow : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 := by
    conv_lhs => rw [hp_succ, pow_succ]
  have hn_real : (n : ℝ) = (2 : ℝ) ^ (p - 1) + 2 := by simp [n]
  have hdist : |z / 2 - (n : ℝ)| ≤ 1 / 2 := by
    have hsub : z / 2 - (n : ℝ) = -1 / 2 := by
      rw [hn_real]
      change ((2 : ℝ) ^ p + 3) / 2 - ((2 : ℝ) ^ (p - 1) + 2) = -1 / 2
      rw [hpow]
      ring
    rw [hsub]
    norm_num
  have hround : FloatingPoint.roundEven (z / 2) = n :=
    FloatingPoint.roundEven_eq_of_even_of_abs_sub_le_half hn_even hdist
  rw [rnAdd_def, hhalf, show (2 : ℝ) ^ p + 2 + 1 = z by ring,
    FloatingPoint.rnBinade_of_ne_zero p hz_pos.ne', hulp, hround, hn_real, hpow]
  ring

/-- Non-associativity of IEEE-754 round-to-nearest addition on exact binary floats for every
precision `2 ≤ p`. -/
theorem rnAdd_not_assoc_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    ∃ a b c : ℝ,
      FloatingPoint.IsBinaryFloat p a ∧
      FloatingPoint.IsBinaryFloat p b ∧
      FloatingPoint.IsBinaryFloat p c ∧
      rnAdd p (rnAdd p a b) c ≠ rnAdd p a (rnAdd p b c) := by
  refine ⟨(2 : ℝ) ^ p + 2, 1 / 2, 1 / 2, isBinaryFloat_two_pow_add_two hp,
    isBinaryFloat_half (by omega), isBinaryFloat_half (by omega), fun h ↦ ?_⟩
  rw [rnAdd_two_pow_add_two_half_left hp, rnAdd_two_pow_add_two_half_right hp] at h
  linarith

/-- Non-associativity of `bfloat16` round-to-nearest addition on exact `bfloat16` operands. -/
theorem exists_rnAdd_not_assoc_bfloat16 :
    ∃ a b c : ℝ,
      FloatingPoint.IsBinaryFloat bfloat16Precision a ∧
      FloatingPoint.IsBinaryFloat bfloat16Precision b ∧
      FloatingPoint.IsBinaryFloat bfloat16Precision c ∧
      rnAdd bfloat16Precision (rnAdd bfloat16Precision a b) c ≠
        rnAdd bfloat16Precision a (rnAdd bfloat16Precision b c) :=
  rnAdd_not_assoc_of_two_le (by rw [bfloat16Precision_def]; decide)

/-- Non-associativity of `float16` round-to-nearest addition on exact `float16` operands. -/
theorem exists_rnAdd_not_assoc_float16 :
    ∃ a b c : ℝ,
      FloatingPoint.IsBinaryFloat float16Precision a ∧
      FloatingPoint.IsBinaryFloat float16Precision b ∧
      FloatingPoint.IsBinaryFloat float16Precision c ∧
      rnAdd float16Precision (rnAdd float16Precision a b) c ≠
        rnAdd float16Precision a (rnAdd float16Precision b c) :=
  rnAdd_not_assoc_of_two_le (by rw [float16Precision_def]; decide)

/-- Non-associativity of `FloatingPoint.flAdd` for any positive unit roundoff bound `0 < u`. -/
theorem exists_flAdd_not_assoc {u : ℝ} (hu : 0 < u) :
    ∃ a b c : ℝ, ∃ δ₁ δ₂ δ₃ δ₄ : ℝ,
      |δ₁| ≤ u ∧ |δ₂| ≤ u ∧ |δ₃| ≤ u ∧ |δ₄| ≤ u ∧
      FloatingPoint.flAdd (FloatingPoint.flAdd a b δ₁) c δ₂ ≠
        FloatingPoint.flAdd a (FloatingPoint.flAdd b c δ₃) δ₄ := by
  refine ⟨1, 1, 1, 0, 0, 0, u, by simpa using hu.le, by simpa using hu.le,
    by simpa using hu.le, by rw [abs_of_pos hu], fun h ↦ ?_⟩
  simp only [FloatingPoint.flAdd_def] at h
  linarith

end RoundToNearestArith

/-! ### Reduction-order divergence and forward error bounds in matrix multiplication -/

section ReductionOrderDivergence

/-- Left-to-right IEEE-754 precision-`p` floating-point summation `((v₀ ⊕ v₁) ⊕ ⋯) ⊕ v_{n-1}`. -/
noncomputable def rnSumLeft (p : ℕ) : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | 1, x => x 0
  | _ + 2, x => rnAdd p (rnSumLeft p (Fin.init x)) (x (Fin.last _))

/-- Empty left-to-right floating-point sum is `0`. -/
@[simp, grind =] theorem rnSumLeft_zero (p : ℕ) (x : Fin 0 → ℝ) : rnSumLeft p x = 0 := by rfl

/-- Singleton left-to-right floating-point sum is `x 0`. -/
@[simp, grind =] theorem rnSumLeft_one (p : ℕ) (x : Fin 1 → ℝ) : rnSumLeft p x = x 0 := by rfl

/-- Recursive step of `rnSumLeft` on length `n + 2`. -/
@[simp, grind =] theorem rnSumLeft_succ_succ (p : ℕ) {n : ℕ} (x : Fin (n + 2) → ℝ) :
    rnSumLeft p x = rnAdd p (rnSumLeft p (Fin.init x)) (x (Fin.last _)) := by rfl

/-- Right-to-left IEEE-754 precision-`p` floating-point summation
`v₀ ⊕ (v₁ ⊕ (⋯ ⊕ v_{n-1}))`. -/
noncomputable def rnSumRight (p : ℕ) : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | 1, x => x 0
  | _ + 2, x => rnAdd p (x 0) (rnSumRight p (Fin.tail x))

/-- Empty right-to-left floating-point sum is `0`. -/
@[simp, grind =] theorem rnSumRight_zero (p : ℕ) (x : Fin 0 → ℝ) : rnSumRight p x = 0 := by rfl

/-- Singleton right-to-left floating-point sum is `x 0`. -/
@[simp, grind =] theorem rnSumRight_one (p : ℕ) (x : Fin 1 → ℝ) : rnSumRight p x = x 0 := by rfl

/-- Recursive step of `rnSumRight` on length `n + 2`. -/
@[simp, grind =] theorem rnSumRight_succ_succ (p : ℕ) {n : ℕ} (x : Fin (n + 2) → ℝ) :
    rnSumRight p x = rnAdd p (x 0) (rnSumRight p (Fin.tail x)) := by rfl

/-- Right-to-left floating-point summation equals left-to-right floating-point summation on the
reversed tuple, by commutativity of `rnAdd`. -/
theorem rnSumRight_eq_rnSumLeft_rev (p : ℕ) :
    ∀ {n : ℕ} (v : Fin n → ℝ), rnSumRight p v = rnSumLeft p (fun i ↦ v (Fin.rev i))
  | 0, _ => by simp
  | 1, v => by simp
  | n + 2, v => by
    rw [rnSumRight_succ_succ, rnSumLeft_succ_succ, rnAdd_comm]
    congr 1
    · have hinit : Fin.init (fun i : Fin (n + 2) ↦ v (Fin.rev i)) =
          fun i : Fin (n + 1) ↦ (Fin.tail v) (Fin.rev i) := by
        ext i
        simp [Fin.init, Fin.tail, Fin.rev_castSucc]
      rw [hinit]
      exact rnSumRight_eq_rnSumLeft_rev p (Fin.tail v)
    · rw [Fin.rev_last]

/-- Left-to-right IEEE-754 precision-`p` inner product of `u, v : Fin n → ℝ`. -/
noncomputable def rnDotLeft (p : ℕ) {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  rnSumLeft p (fun i ↦ rnMul p (u i) (v i))

/-- Definitional expansion of `rnDotLeft`. -/
theorem rnDotLeft_def (p : ℕ) {n : ℕ} (u v : Fin n → ℝ) :
    rnDotLeft p u v = rnSumLeft p (fun i ↦ rnMul p (u i) (v i)) := by rfl

/-- Right-to-left IEEE-754 precision-`p` inner product of `u, v : Fin n → ℝ`. -/
noncomputable def rnDotRight (p : ℕ) {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  rnSumRight p (fun i ↦ rnMul p (u i) (v i))

/-- Definitional expansion of `rnDotRight`. -/
theorem rnDotRight_def (p : ℕ) {n : ℕ} (u v : Fin n → ℝ) :
    rnDotRight p u v = rnSumRight p (fun i ↦ rnMul p (u i) (v i)) := by rfl

/-- Single-input floating-point matrix-vector multiplication `x * W` using left-to-right
inner-product reduction `rnDotLeft`. -/
noncomputable def rnSingleMatVec (p : ℕ) {dIn dOut : ℕ}
    (x : Fin dIn → ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) : Fin dOut → ℝ :=
  fun j ↦ rnDotLeft p x (fun i ↦ W i j)

/-- Definitional expansion of `rnSingleMatVec`. -/
theorem rnSingleMatVec_def (p : ℕ) {dIn dOut : ℕ}
    (x : Fin dIn → ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) :
    rnSingleMatVec p x W = fun j ↦ rnDotLeft p x (fun i ↦ W i j) := by rfl

/-- Entrywise evaluation of `rnSingleMatVec`. -/
@[simp, grind =] theorem rnSingleMatVec_apply (p : ℕ) {dIn dOut : ℕ}
    (x : Fin dIn → ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) (j : Fin dOut) :
    rnSingleMatVec p x W j = rnDotLeft p x (fun i ↦ W i j) := by rfl

/-- Batched floating-point matrix multiplication `X * W` using right-to-left inner-product
reduction `rnDotRight`. -/
noncomputable def rnBatchedMatMul (p : ℕ) {B dIn dOut : ℕ}
    (X : Matrix (Fin B) (Fin dIn) ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) :
    Matrix (Fin B) (Fin dOut) ℝ :=
  Matrix.of fun b j ↦ rnDotRight p (X b) (fun i ↦ W i j)

/-- Definitional expansion of `rnBatchedMatMul`. -/
theorem rnBatchedMatMul_def (p : ℕ) {B dIn dOut : ℕ}
    (X : Matrix (Fin B) (Fin dIn) ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ) :
    rnBatchedMatMul p X W = Matrix.of fun b j ↦ rnDotRight p (X b) (fun i ↦ W i j) := by rfl

/-- Entrywise evaluation of `rnBatchedMatMul`. -/
@[simp, grind =] theorem rnBatchedMatMul_apply (p : ℕ) {B dIn dOut : ℕ}
    (X : Matrix (Fin B) (Fin dIn) ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ)
    (b : Fin B) (j : Fin dOut) :
    rnBatchedMatMul p X W b j = rnDotRight p (X b) (fun i ↦ W i j) := by rfl

/-- Exact real arithmetic agrees on single-input `x * W` and row `0` of batched `X * W` whenever
`X ⟨0, hB⟩ = x`. -/
theorem exact_single_eq_batched_row_zero {B dIn dOut : ℕ} (hB : 0 < B)
    (x : Fin dIn → ℝ) (X : Matrix (Fin B) (Fin dIn) ℝ) (hX : X ⟨0, hB⟩ = x)
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (j : Fin dOut) :
    (∑ i : Fin dIn, x i * W i j) = (X * W) ⟨0, hB⟩ j := by
  rw [Matrix.mul_apply, hX]

private lemma isBinaryFloat_rnSumLeft {p : ℕ} (hp : 1 ≤ p) :
    ∀ {n : ℕ} (v : Fin n → ℝ),
      (∀ i, FloatingPoint.IsBinaryFloat p (v i)) →
      FloatingPoint.IsBinaryFloat p (rnSumLeft p v)
  | 0, _, _ => FloatingPoint.isBinaryFloat_zero p
  | 1, v, hv => hv 0
  | _ + 2, _, _ => by
      rw [rnSumLeft_succ_succ]
      exact isBinaryFloat_rnAdd hp _ _

private def prefixVec {n : ℕ} (v : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) : Fin k → ℝ :=
  fun i ↦ v ⟨i.1, lt_of_lt_of_le i.2 hk⟩

private lemma rnSumLeft_prefixVec_eq {p n k : ℕ} (v : Fin n → ℝ)
    (hk : k ≤ n) (hkn : k = n) :
    rnSumLeft p (prefixVec v k hk) = rnSumLeft p v := by
  subst hkn
  rfl

private lemma rnSumLeft_prefixVec_add {p n : ℕ} (hp : 1 ≤ p) (v : Fin n → ℝ)
    (hv : ∀ i, FloatingPoint.IsBinaryFloat p (v i))
    (hv_zero : ∀ i : Fin n, 3 ≤ i.1 → v i = 0) :
    ∀ (m : ℕ) (hm : m + 3 ≤ n),
      rnSumLeft p (prefixVec v (m + 3) hm) = rnSumLeft p (prefixVec v 3 (by omega))
  | 0, _ => rfl
  | k + 1, hm => by
      rw [rnSumLeft_succ_succ]
      have hinit : Fin.init (prefixVec v ((k + 2) + 2) hm) =
          prefixVec v (k + 3) (by omega) := by
        ext i
        rfl
      have hlast : prefixVec v ((k + 2) + 2) hm (Fin.last (k + 3)) = 0 :=
        hv_zero ⟨k + 3, hm⟩ (by simp)
      have hbin := isBinaryFloat_rnSumLeft hp (prefixVec v (k + 3) (by omega)) fun i ↦ hv _
      rw [hinit, hlast, rnAdd_zero hbin]
      exact rnSumLeft_prefixVec_add hp v hv hv_zero k (by omega)

private lemma rnSumLeft_three_eq {p n : ℕ} (hp : 2 ≤ p) (hn : 3 ≤ n) (v : Fin n → ℝ)
    (hv0 : v ⟨0, by omega⟩ = (2 : ℝ) ^ p + 2)
    (hv1 : v ⟨1, by omega⟩ = 1 / 2)
    (hv2 : v ⟨2, by omega⟩ = 1 / 2)
    (hv_zero : ∀ i : Fin n, 3 ≤ i.1 → v i = 0) :
    rnSumLeft p v = (2 : ℝ) ^ p + 2 := by
  have hv_bin : ∀ i : Fin n, FloatingPoint.IsBinaryFloat p (v i) := by
    intro i
    rcases lt_trichotomy i.1 1 with h0 | h1 | hgt1
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp h0)
      rw [hi, hv0]
      exact isBinaryFloat_two_pow_add_two hp
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
      rw [hi, hv1]
      exact isBinaryFloat_half (by omega)
    · rcases lt_trichotomy i.1 2 with hlt2 | h2 | hgt2
      · omega
      · have hi : i = ⟨2, by omega⟩ := Fin.ext h2
        rw [hi, hv2]
        exact isBinaryFloat_half (by omega)
      · rw [hv_zero i hgt2]
        exact FloatingPoint.isBinaryFloat_zero p
  rw [← rnSumLeft_prefixVec_eq v (by omega : (n - 3) + 3 ≤ n) (by omega),
    rnSumLeft_prefixVec_add (by omega) v hv_bin hv_zero (n - 3) (by omega),
    rnSumLeft_succ_succ, rnSumLeft_succ_succ, rnSumLeft_one]
  have h0 : Fin.init (Fin.init (prefixVec v 3 (by omega))) 0 = (2 : ℝ) ^ p + 2 := hv0
  have h1 : Fin.init (prefixVec v 3 (by omega)) (Fin.last 1) = 1 / 2 := hv1
  have h2 : prefixVec v 3 (by omega) (Fin.last 2) = 1 / 2 := hv2
  rw [h0, h1, h2]
  exact rnAdd_two_pow_add_two_half_left hp

private def suffixVec {n : ℕ} (v : Fin n → ℝ) (k m : ℕ) (h : k + m = n) : Fin m → ℝ :=
  fun i ↦ v ⟨k + i.1, by omega⟩

private lemma rnSumRight_suffixVec_eq {p n m : ℕ} (v : Fin n → ℝ)
    (hm : m = n) (h : 0 + m = n) :
    rnSumRight p (suffixVec v 0 m h) = rnSumRight p v := by
  subst hm
  congr 1
  ext i
  exact congrArg v (Fin.ext (by simp))

private lemma rnSumRight_suffixVec_zero {p n : ℕ} (v : Fin n → ℝ)
    (hv_zero : ∀ i : Fin n, 3 ≤ i.1 → v i = 0) :
    ∀ (m k : ℕ), 3 ≤ k → ∀ (h : k + m = n), rnSumRight p (suffixVec v k m h) = 0
  | 0, _, _, _ => by simp
  | 1, k, hk, h => by simp [suffixVec, hv_zero ⟨k, by omega⟩ hk]
  | r + 2, k, hk, h => by
      rw [rnSumRight_succ_succ]
      have h0 : suffixVec v k (r + 2) h 0 = 0 := hv_zero ⟨k, by omega⟩ hk
      have htail : Fin.tail (suffixVec v k (r + 2) h) =
          suffixVec v (k + 1) (r + 1) (by omega) := by
        ext i
        exact congrArg v (Fin.ext (by simp; omega))
      rw [h0, htail, rnSumRight_suffixVec_zero v hv_zero (r + 1) (k + 1) (by omega) (by omega),
        rnAdd_def, add_zero, FloatingPoint.rnBinade_zero]

private lemma rnSumRight_three_eq {p n : ℕ} (hp : 2 ≤ p) (hn : 3 ≤ n) (v : Fin n → ℝ)
    (hv0 : v ⟨0, by omega⟩ = (2 : ℝ) ^ p + 2)
    (hv1 : v ⟨1, by omega⟩ = 1 / 2)
    (hv2 : v ⟨2, by omega⟩ = 1 / 2)
    (hv_zero : ∀ i : Fin n, 3 ≤ i.1 → v i = 0) :
    rnSumRight p v = (2 : ℝ) ^ p + 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsuf2 : rnSumRight p (suffixVec v 2 (m + 1) (by omega)) = 1 / 2 := by
    cases m with
    | zero =>
        rw [rnSumRight_one, ← hv2]
        exact congrArg v (Fin.ext (by simp))
    | succ r =>
        rw [rnSumRight_succ_succ]
        have h0 : suffixVec v 2 (r + 2) (by omega) 0 = 1 / 2 := hv2
        have htail : Fin.tail (suffixVec v 2 (r + 2) (by omega)) =
            suffixVec v 3 (r + 1) (by omega) := by
          ext i
          exact congrArg v (Fin.ext (by simp; omega))
        rw [h0, htail, rnSumRight_suffixVec_zero v hv_zero (r + 1) 3 le_rfl (by omega),
          rnAdd_zero (isBinaryFloat_half (by omega))]
  have hsuf1 : rnSumRight p (suffixVec v 1 (m + 2) (by omega)) = 1 := by
    rw [rnSumRight_succ_succ]
    have h0 : suffixVec v 1 (m + 2) (by omega) 0 = 1 / 2 := hv1
    have htail : Fin.tail (suffixVec v 1 (m + 2) (by omega)) =
        suffixVec v 2 (m + 1) (by omega) := by
      ext i
      exact congrArg v (Fin.ext (by simp; omega))
    rw [h0, htail, hsuf2, rnAdd_def, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      FloatingPoint.rnBinade_one (by omega)]
  rw [← rnSumRight_suffixVec_eq v (rfl : m + 3 = m + 3) (by omega : 0 + (m + 3) = m + 3),
    rnSumRight_succ_succ]
  have h0 : suffixVec v 0 (m + 3) (by omega) 0 = (2 : ℝ) ^ p + 2 := hv0
  have htail : Fin.tail (suffixVec v 0 (m + 3) (by omega)) =
      suffixVec v 1 (m + 2) (by omega) := by
    ext i
    exact congrArg v (Fin.ext (by simp; omega))
  rw [h0, htail, hsuf1, ← show rnAdd p (1 / 2) (1 / 2) = 1 by
    rw [rnAdd_def, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, FloatingPoint.rnBinade_one (by omega)]]
  exact rnAdd_two_pow_add_two_half_right hp

/-- Reduction-order divergence in matrix multiplication: for every precision `2 ≤ p` and
dimensions `0 < B`, `3 ≤ dIn`, `0 < dOut`, there exist exact precision-`p` binary float inputs
`x`, `X`, `W` such that `X ⟨0, hB⟩ = x` and exact real arithmetic agrees on row `0`, yet
left-to-right single-vector `rnSingleMatVec p x W` differs from row `0` of right-to-left
batched `rnBatchedMatMul p X W`. -/
theorem exists_single_ne_batched_matmul {p B dIn dOut : ℕ}
    (hp : 2 ≤ p) (hB : 0 < B) (hdIn : 3 ≤ dIn) (hdOut : 0 < dOut) :
    ∃ (x : Fin dIn → ℝ) (X : Matrix (Fin B) (Fin dIn) ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ),
      (∀ i, FloatingPoint.IsBinaryFloat p (x i)) ∧
      (∀ b i, FloatingPoint.IsBinaryFloat p (X b i)) ∧
      (∀ i j, FloatingPoint.IsBinaryFloat p (W i j)) ∧
      X ⟨0, hB⟩ = x ∧
      (∀ j, (∑ i : Fin dIn, x i * W i j) = (X * W) ⟨0, hB⟩ j) ∧
      rnSingleMatVec p x W ≠ rnBatchedMatMul p X W ⟨0, hB⟩ := by
  let x : Fin dIn → ℝ := fun i ↦
    if i.1 = 0 then (2 : ℝ) ^ p + 2
    else if i.1 = 1 then 1 / 2
    else if i.1 = 2 then 1 / 2
    else 0
  let X : Matrix (Fin B) (Fin dIn) ℝ := Matrix.of fun _b i ↦ x i
  let W : Matrix (Fin dIn) (Fin dOut) ℝ := Matrix.of fun _i _j ↦ 1
  have hx_bin : ∀ i, FloatingPoint.IsBinaryFloat p (x i) := by
    intro i
    dsimp [x]
    split_ifs
    · exact isBinaryFloat_two_pow_add_two hp
    · exact isBinaryFloat_half (by omega)
    · exact isBinaryFloat_half (by omega)
    · exact FloatingPoint.isBinaryFloat_zero p
  have hX_row : X ⟨0, hB⟩ = x := by
    ext i
    rfl
  refine ⟨x, X, W, hx_bin, fun _b i ↦ hx_bin i,
    fun _i _j ↦ FloatingPoint.isBinaryFloat_one (by omega), hX_row,
    fun j ↦ exact_single_eq_batched_row_zero hB x X hX_row W j, fun hne ↦ ?_⟩
  let j₀ : Fin dOut := ⟨0, hdOut⟩
  have hj_eq : rnSingleMatVec p x W j₀ = rnBatchedMatMul p X W ⟨0, hB⟩ j₀ :=
    congrFun hne j₀
  have hmul : (fun i : Fin dIn ↦ rnMul p (x i) (W i j₀)) = x := by
    ext i
    change rnMul p (x i) 1 = x i
    rw [rnMul_def, mul_one]
    exact FloatingPoint.rnBinade_eq_self_of_isBinaryFloat (by omega) (hx_bin i)
  have hleft : rnSingleMatVec p x W j₀ = (2 : ℝ) ^ p + 2 := by
    rw [rnSingleMatVec_apply, rnDotLeft_def, hmul]
    exact rnSumLeft_three_eq hp hdIn x (by simp [x]) (by simp [x]) (by simp [x])
      (fun i hi ↦ by simp [x, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega])
  have hright : rnBatchedMatMul p X W ⟨0, hB⟩ j₀ = (2 : ℝ) ^ p + 4 := by
    rw [rnBatchedMatMul_apply, hX_row, rnDotRight_def, hmul]
    exact rnSumRight_three_eq hp hdIn x (by simp [x]) (by simp [x]) (by simp [x])
      (fun i hi ↦ by simp [x, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega])
  rw [hleft, hright] at hj_eq
  linarith

/-- Concrete `bfloat16` reduction-order divergence witness on the benchmark dimensions
`B = 16`, `d_in = 512`, `d_out = 1024`. -/
theorem exists_single_ne_batched_matmul_bfloat16 :
    ∃ (x : Fin benchDin → ℝ) (X : Matrix (Fin benchBatchSize) (Fin benchDin) ℝ)
      (W : Matrix (Fin benchDin) (Fin benchDout) ℝ),
      (∀ i, FloatingPoint.IsBinaryFloat bfloat16Precision (x i)) ∧
      (∀ b i, FloatingPoint.IsBinaryFloat bfloat16Precision (X b i)) ∧
      (∀ i j, FloatingPoint.IsBinaryFloat bfloat16Precision (W i j)) ∧
      X ⟨0, by have := two_le_benchBatchSize; omega⟩ = x ∧
      (∀ j, (∑ i : Fin benchDin, x i * W i j) =
        (X * W) ⟨0, by have := two_le_benchBatchSize; omega⟩ j) ∧
      rnSingleMatVec bfloat16Precision x W ≠
        rnBatchedMatMul bfloat16Precision X W ⟨0, by have := two_le_benchBatchSize; omega⟩ :=
  exists_single_ne_batched_matmul (by rw [bfloat16Precision_def]; decide)
    (by have := two_le_benchBatchSize; omega) three_le_benchDin
    (by have := two_le_benchDout; omega)

/-- Concrete `float16` reduction-order divergence witness on the benchmark dimensions
`B = 16`, `d_in = 512`, `d_out = 1024`. -/
theorem exists_single_ne_batched_matmul_float16 :
    ∃ (x : Fin benchDin → ℝ) (X : Matrix (Fin benchBatchSize) (Fin benchDin) ℝ)
      (W : Matrix (Fin benchDin) (Fin benchDout) ℝ),
      (∀ i, FloatingPoint.IsBinaryFloat float16Precision (x i)) ∧
      (∀ b i, FloatingPoint.IsBinaryFloat float16Precision (X b i)) ∧
      (∀ i j, FloatingPoint.IsBinaryFloat float16Precision (W i j)) ∧
      X ⟨0, by have := two_le_benchBatchSize; omega⟩ = x ∧
      (∀ j, (∑ i : Fin benchDin, x i * W i j) =
        (X * W) ⟨0, by have := two_le_benchBatchSize; omega⟩ j) ∧
      rnSingleMatVec float16Precision x W ≠
        rnBatchedMatMul float16Precision X W ⟨0, by have := two_le_benchBatchSize; omega⟩ :=
  exists_single_ne_batched_matmul (by rw [float16Precision_def]; decide)
    (by have := two_le_benchBatchSize; omega) three_le_benchDin
    (by have := two_le_benchDout; omega)

/-- Higham forward rounding-error bound for single vs. batched matrix multiplication: for `0 ≤ u`,
single-row matrix `S : Matrix (Fin 1) (Fin dIn) ℝ := Matrix.of fun _ i ↦ x i`, batch matrix
`X : Matrix (Fin B) (Fin dIn) ℝ` with `X ⟨0, hB⟩ = x`, weight matrix
`W : Matrix (Fin dIn) (Fin dOut) ℝ`, and rounding perturbations bounded by `u`, the entrywise
discrepancy is bounded by `2 * ((1 + u) ^ dIn - 1) * (Matrix.entryAbs S * Matrix.entryAbs W) 0 j`.
-/
theorem single_batched_flMatMul_diff_le {B dIn dOut : ℕ} (hB : 0 < B)
    (x : Fin dIn → ℝ) (X : Matrix (Fin B) (Fin dIn) ℝ) (hX : X ⟨0, hB⟩ = x)
    (W : Matrix (Fin dIn) (Fin dOut) ℝ)
    (δS ηS : Fin 1 → Fin dOut → Fin dIn → ℝ)
    (δX ηX : Fin B → Fin dOut → Fin dIn → ℝ)
    {u : ℝ} (hu : 0 ≤ u)
    (hδS : ∀ i j k, |δS i j k| ≤ u) (hηS : ∀ i j k, |ηS i j k| ≤ u)
    (hδX : ∀ b j k, |δX b j k| ≤ u) (hηX : ∀ b j k, |ηX b j k| ≤ u)
    (j : Fin dOut) :
    let S : Matrix (Fin 1) (Fin dIn) ℝ := Matrix.of fun _b i ↦ x i
    |FloatingPoint.flMatMul S W δS ηS 0 j -
        FloatingPoint.flMatMul X W δX ηX ⟨0, hB⟩ j| ≤
      2 * ((1 + u) ^ dIn - 1) * (Matrix.entryAbs S * Matrix.entryAbs W) 0 j := by
  intro S
  have hS_bound := FloatingPoint.entryAbs_mul_sub_flMatMul_le_mul S W δS ηS hu hδS hηS 0 j
  have hX_bound := FloatingPoint.entryAbs_mul_sub_flMatMul_le_mul X W δX ηX hu hδX hηX ⟨0, hB⟩ j
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    at hS_bound hX_bound
  have hexact : (X * W) ⟨0, hB⟩ j = (S * W) 0 j := by
    simp only [Matrix.mul_apply, hX, S, Matrix.of_apply]
  have habs_mat : (Matrix.entryAbs X * Matrix.entryAbs W) ⟨0, hB⟩ j =
      (Matrix.entryAbs S * Matrix.entryAbs W) 0 j := by
    simp only [Matrix.mul_apply, Matrix.entryAbs_apply, hX, S, Matrix.of_apply]
  rw [hexact, habs_mat] at hX_bound
  have htri : |FloatingPoint.flMatMul S W δS ηS 0 j -
      FloatingPoint.flMatMul X W δX ηX ⟨0, hB⟩ j| ≤
      |(S * W) 0 j - FloatingPoint.flMatMul X W δX ηX ⟨0, hB⟩ j| +
      |(S * W) 0 j - FloatingPoint.flMatMul S W δS ηS 0 j| := by
    rw [show FloatingPoint.flMatMul S W δS ηS 0 j - FloatingPoint.flMatMul X W δX ηX ⟨0, hB⟩ j =
      ((S * W) 0 j - FloatingPoint.flMatMul X W δX ηX ⟨0, hB⟩ j) -
      ((S * W) 0 j - FloatingPoint.flMatMul S W δS ηS 0 j) by ring]
    exact abs_sub _ _
  linarith

private lemma rnSumLeft_eq_flSum {p : ℕ} :
    ∀ {n : ℕ} (v : Fin n → ℝ),
      ∃ η : Fin n → ℝ,
        (∀ i, |η i| ≤ FloatingPoint.unitRoundoff p) ∧
        rnSumLeft p v = FloatingPoint.flSum v η
  | 0, _ => ⟨0, fun i ↦ Fin.elim0 i, by simp⟩
  | 1, v => ⟨0, fun _i ↦ by simp [(FloatingPoint.unitRoundoff_pos p).le], by simp⟩
  | _ + 2, v => by
      obtain ⟨η₀, hη₀, hsum⟩ := rnSumLeft_eq_flSum (Fin.init v)
      have hadd := isFloatRound_rnAdd p (rnSumLeft p (Fin.init v)) (v (Fin.last _))
      rw [FloatingPoint.isFloatRound_iff] at hadd
      rcases hadd with ⟨e, he, hadd⟩
      refine ⟨Fin.snoc η₀ e, fun i ↦ ?_, ?_⟩
      · induction i using Fin.lastCases with
        | last => simpa using he
        | cast j => simpa using hη₀ j
      · rw [rnSumLeft_succ_succ, FloatingPoint.flSum_succ_succ, Fin.init_snoc,
          Fin.snoc_last, ← hsum]
        exact hadd

private lemma rnDotLeft_eq_flDot {p n : ℕ} (x y : Fin n → ℝ) :
    ∃ δ η : Fin n → ℝ,
      (∀ i, |δ i| ≤ FloatingPoint.unitRoundoff p) ∧
      (∀ i, |η i| ≤ FloatingPoint.unitRoundoff p) ∧
      rnDotLeft p x y = FloatingPoint.flDot x y δ η := by
  classical
  have hmul : ∀ i : Fin n, ∃ d : ℝ,
      |d| ≤ FloatingPoint.unitRoundoff p ∧ rnMul p (x i) (y i) = x i * y i * (1 + d) :=
    fun i ↦ (FloatingPoint.isFloatRound_iff _ _ _).mp (isFloatRound_rnMul p (x i) (y i))
  choose δ hδ hmul_eq using hmul
  obtain ⟨η, hη, hsum⟩ := rnSumLeft_eq_flSum (fun i ↦ x i * y i * (1 + δ i))
  refine ⟨δ, η, hδ, hη, ?_⟩
  rw [rnDotLeft_def, FloatingPoint.flDot_def]
  have hfun : (fun i ↦ rnMul p (x i) (y i)) = fun i ↦ x i * y i * (1 + δ i) := funext hmul_eq
  rw [hfun]
  exact hsum

/-- Higham forward rounding-error bound specialized to IEEE-754 round-to-nearest single vs.
batched matrix multiplication (`rnSingleMatVec` vs. `rnBatchedMatMul`) with `u = unitRoundoff p`.
-/
theorem single_batched_rnMatMul_diff_le {p B dIn dOut : ℕ} (hB : 0 < B)
    (x : Fin dIn → ℝ) (X : Matrix (Fin B) (Fin dIn) ℝ) (hX : X ⟨0, hB⟩ = x)
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (j : Fin dOut) :
    let S : Matrix (Fin 1) (Fin dIn) ℝ := Matrix.of fun _b i ↦ x i
    |rnSingleMatVec p x W j - rnBatchedMatMul p X W ⟨0, hB⟩ j| ≤
      2 * ((1 + FloatingPoint.unitRoundoff p) ^ dIn - 1) *
        (Matrix.entryAbs S * Matrix.entryAbs W) 0 j := by
  intro S
  set u : ℝ := FloatingPoint.unitRoundoff p
  have hu : 0 ≤ u := (FloatingPoint.unitRoundoff_pos p).le
  obtain ⟨δL, ηL, hδL, hηL, hdotL⟩ := rnDotLeft_eq_flDot (p := p) x (fun i ↦ W i j)
  obtain ⟨δR, ηR, hδR, hηR, hdotR⟩ :=
    rnDotLeft_eq_flDot (p := p) (fun i ↦ x (Fin.rev i)) (fun i ↦ W (Fin.rev i) j)
  have hboundL := FloatingPoint.abs_dot_sub_flDot_le_mul x (fun i ↦ W i j) δL ηL hu hδL hηL
  have hboundR := FloatingPoint.abs_dot_sub_flDot_le_mul
    (fun i ↦ x (Fin.rev i)) (fun i ↦ W (Fin.rev i) j) δR ηR hu hδR hηR
  have hexact_rev : (∑ i : Fin dIn, x (Fin.rev i) * W (Fin.rev i) j) =
      ∑ i : Fin dIn, x i * W i j :=
    Equiv.sum_comp Fin.revPerm (fun i ↦ x i * W i j)
  have habs_rev : (∑ i : Fin dIn, |x (Fin.rev i)| * |W (Fin.rev i) j|) =
      ∑ i : Fin dIn, |x i| * |W i j| :=
    Equiv.sum_comp Fin.revPerm (fun i ↦ |x i| * |W i j|)
  have hright_eq : rnBatchedMatMul p X W ⟨0, hB⟩ j =
      FloatingPoint.flDot (fun i ↦ x (Fin.rev i)) (fun i ↦ W (Fin.rev i) j) δR ηR := by
    rw [rnBatchedMatMul_apply, hX, rnDotRight_def, rnSumRight_eq_rnSumLeft_rev, ← rnDotLeft_def]
    exact hdotR
  rw [rnSingleMatVec_apply, hdotL, hright_eq]
  rw [hexact_rev, habs_rev] at hboundR
  have habs_mat : (Matrix.entryAbs S * Matrix.entryAbs W) 0 j =
      ∑ i : Fin dIn, |x i| * |W i j| := by
    simp only [Matrix.mul_apply, Matrix.entryAbs_apply, S, Matrix.of_apply]
  rw [habs_mat]
  have htri : |FloatingPoint.flDot x (fun i ↦ W i j) δL ηL -
      FloatingPoint.flDot (fun i ↦ x (Fin.rev i)) (fun i ↦ W (Fin.rev i) j) δR ηR| ≤
      |(∑ i : Fin dIn, x i * W i j) -
        FloatingPoint.flDot (fun i ↦ x (Fin.rev i)) (fun i ↦ W (Fin.rev i) j) δR ηR| +
      |(∑ i : Fin dIn, x i * W i j) -
        FloatingPoint.flDot x (fun i ↦ W i j) δL ηL| := by
    rw [show FloatingPoint.flDot x (fun i ↦ W i j) δL ηL -
        FloatingPoint.flDot (fun i ↦ x (Fin.rev i)) (fun i ↦ W (Fin.rev i) j) δR ηR =
      ((∑ i : Fin dIn, x i * W i j) -
        FloatingPoint.flDot (fun i ↦ x (Fin.rev i)) (fun i ↦ W (Fin.rev i) j) δR ηR) -
      ((∑ i : Fin dIn, x i * W i j) -
        FloatingPoint.flDot x (fun i ↦ W i j) δL ηL) by ring]
    exact abs_sub _ _
  linarith

end ReductionOrderDivergence

end Papers.arxiv_2511_00025
