module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mao Shi, "Counterexamples to a Conjecture
   on First Derivative Bounds of Rational Bézier Curves", arXiv:2510.17300,
   https://arxiv.org/abs/2510.17300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17300.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples Refuting the Li et al. First-Derivative Bound Conjecture

Formalizes the two concrete counterexamples from Mao Shi, *"Counterexamples to a Conjecture
on First Derivative Bounds of Rational Bézier Curves"* (`arXiv:2510.17300v1`):

1. **Section 2, Example 1 (`n = 7, d = 2`)**: A planar degree-`7` rational Bézier curve with
   weights `w_i = (11/10)^|i - 3|` and symmetric control points whose adjacent weight variation is
   `M = 11/10`, whose Zhang--Ma conjectured bound lies strictly between `77018/10000` and
   `77019/10000`, and whose first derivative at `t = 11/25 = 0.44 ∈ [0, 1]` has Euclidean norm
   strictly exceeding `77064/10000 > 77019/10000`, thereby refuting `LiConjectureAt 7 2` and
   `LiConjecture`. Also verifies the exact denominator polynomial identity `P(t) = -10 * ω(t)`
   and exhibits at `t = 0` that the true denominator is `ω(t)^2 = P(t)^2 / 100` rather than
   `P(t)^4`.
2. **Section 4, Example 3 (`n = 11, d = 2`)**: The collinear degree-`n` family with weights
   `w_i = 2^(-i)` (`0 ≤ i < n`) and `w_n = 2^(-(n - 2))` and control points `(i, 0)`, proving
   `M = 2`, maximum edge length `1`, and Zhang--Ma bound `2n` for all `n ≥ 2`, and refuting
   `LiConjectureAt 11 2` at `t = 8/9 ∈ [0, 1]` where `‖r'(8/9)‖ > 22`.

## Main declarations

* `Papers.«arxiv-2510.17300».example1Weights`, `Papers.«arxiv-2510.17300».example1Ctrl`,
  `Papers.«arxiv-2510.17300».example1Weights_pos`,
  `Papers.«arxiv-2510.17300».weightVariation_example1`,
  `Papers.«arxiv-2510.17300».zhangMaBound_example1_lt`,
  `Papers.«arxiv-2510.17300».zhangMaBound_example1_gt`: Example 1 data and conjectured bound.
* `Papers.«arxiv-2510.17300».example1DenomPoly`, `Papers.«arxiv-2510.17300».example1DenomPoly_eq`,
  `Papers.«arxiv-2510.17300».example1Denom_sq_eq`,
  `Papers.«arxiv-2510.17300».example1_denom_exponent_discrepancy_at_zero`: polynomial
  denominator verification and `t = 0` exponent witness.
* `Papers.«arxiv-2510.17300».norm_deriv_example1_gt`,
  `Papers.«arxiv-2510.17300».example1_violates_zhangMaBound`,
  `Papers.«arxiv-2510.17300».not_liConjectureAt_seven`,
  `Papers.«arxiv-2510.17300».not_liConjecture`: refutation of the Li et al. conjecture at
  degree `n = 7`.
* `Papers.«arxiv-2510.17300».example3Weights`, `Papers.«arxiv-2510.17300».example3Ctrl`,
  `Papers.«arxiv-2510.17300».example3Weights_pos`,
  `Papers.«arxiv-2510.17300».weightVariation_example3`,
  `Papers.«arxiv-2510.17300».maxControlEdge_example3`,
  `Papers.«arxiv-2510.17300».zhangMaBound_example3`,
  `Papers.«arxiv-2510.17300».norm_deriv_example3_eleven_gt`,
  `Papers.«arxiv-2510.17300».example3_eleven_violates_zhangMaBound`,
  `Papers.«arxiv-2510.17300».not_liConjectureAt_eleven`: Example 3 family analysis and degree-`11`
  refutation.

## Source correspondence

`Zhengshigao.tex` (`arXiv:2510.17300v1`):
* Section 2, Example 1 (lines 108--153): `Papers.«arxiv-2510.17300».example1Weights`,
  `Papers.«arxiv-2510.17300».example1Ctrl`, `Papers.«arxiv-2510.17300».weightVariation_example1`,
  `Papers.«arxiv-2510.17300».zhangMaBound_example1_lt`,
  `Papers.«arxiv-2510.17300».zhangMaBound_example1_gt`,
  `Papers.«arxiv-2510.17300».example1DenomPoly`, `Papers.«arxiv-2510.17300».example1DenomPoly_eq`,
  `Papers.«arxiv-2510.17300».norm_deriv_example1_gt`,
  `Papers.«arxiv-2510.17300».example1_violates_zhangMaBound`,
  `Papers.«arxiv-2510.17300».not_liConjectureAt_seven`,
  `Papers.«arxiv-2510.17300».not_liConjecture`.
* Section 4, Example 3 (lines 605--667, Table 2): `Papers.«arxiv-2510.17300».example3Weights`,
  `Papers.«arxiv-2510.17300».example3Ctrl`, `Papers.«arxiv-2510.17300».weightVariation_example3`,
  `Papers.«arxiv-2510.17300».maxControlEdge_example3`,
  `Papers.«arxiv-2510.17300».zhangMaBound_example3`,
  `Papers.«arxiv-2510.17300».norm_deriv_example3_eleven_gt`,
  `Papers.«arxiv-2510.17300».example3_eleven_violates_zhangMaBound`,
  `Papers.«arxiv-2510.17300».not_liConjectureAt_eleven`.
-/

public section

namespace Papers.arxiv_2510_17300

/-! ### Euclidean `ℝ²` Coordinate and Rational Bézier Derivative Helpers -/

private lemma norm_sq_euclid2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_euclid2_sub_sq (x₁ y₁ x₂ y₂ : ℝ) :
    ‖(WithLp.toLp 2 ![x₂, y₂] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![x₁, y₁]‖ ^ 2 =
      (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 := by
  rw [norm_sq_euclid2]
  simp

private lemma norm_euclid2_gt_of_sq_gt {c : ℝ} (v : EuclideanSpace ℝ (Fin 2))
    (hsq : c ^ 2 < (v 0) ^ 2 + (v 1) ^ 2) :
    c < ‖v‖ := by
  have hnorm : c ^ 2 < ‖v‖ ^ 2 := by rwa [norm_sq_euclid2]
  nlinarith [norm_nonneg v]

private lemma deriv_rationalBezierEval_coord (n : ℕ) (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (hden : NumericalAnalysis.rationalBezierDenom n w t ≠ 0) (k : Fin 2) :
    deriv (NumericalAnalysis.rationalBezierEval n w r) t k =
      ((∑ i : Fin (n + 1), w i * NumericalAnalysis.bezierBasis n i t) ^ 2)⁻¹ *
        ((∑ i : Fin (n + 1), w i * NumericalAnalysis.bezierBasis n i t) *
            (∑ i : Fin (n + 1),
              w i * ((n : ℝ) *
                ((if 0 < (i : ℕ) then NumericalAnalysis.bezierBasis (n - 1) (i - 1) t else 0) -
                  NumericalAnalysis.bezierBasis (n - 1) i t)) * r i k) -
          (∑ i : Fin (n + 1),
            w i * ((n : ℝ) *
              ((if 0 < (i : ℕ) then NumericalAnalysis.bezierBasis (n - 1) (i - 1) t else 0) -
                NumericalAnalysis.bezierBasis (n - 1) i t))) *
            (∑ i : Fin (n + 1), w i * NumericalAnalysis.bezierBasis n i t * r i k)) := by
  rw [NumericalAnalysis.deriv_rationalBezierEval n w r hden,
    (NumericalAnalysis.hasDerivAt_rationalBezierDenom n w t).deriv,
    (NumericalAnalysis.hasDerivAt_rationalBezierNumer n w r t).deriv,
    NumericalAnalysis.rationalBezierNumer_apply, NumericalAnalysis.rationalBezierDenom_apply]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  congr 1
  congr 1
  · congr 1
    simp [Finset.sum_apply]
  · congr 1
    simp [Finset.sum_apply]

/-! ### Section 2, Example 1 (`n = 7, d = 2`) -/

/-- Weights `ω = (1.3310, 1.2100, 1.1000, 1.0000, 1.1000, 1.2100, 1.3310, 1.4641)` of the
degree-`7` counterexample in Section 2, Example 1 (`w_i = (11/10)^|i - 3|`). -/
noncomputable def example1Weights : Fin 8 → ℝ :=
  fun i ↦ (11 / 10 : ℝ) ^ Int.natAbs ((i : ℤ) - 3)

theorem example1Weights_def :
    example1Weights = fun i : Fin 8 ↦ (11 / 10 : ℝ) ^ Int.natAbs ((i : ℤ) - 3) := by
  unfold example1Weights; rfl

@[simp]
theorem example1Weights_apply (i : Fin 8) :
    example1Weights i = (11 / 10 : ℝ) ^ Int.natAbs ((i : ℤ) - 3) := by
  unfold example1Weights; rfl

/-- Explicit rational values of all eight weights in `example1Weights`. -/
theorem example1Weights_vals :
    example1Weights 0 = 1331 / 1000 ∧
    example1Weights 1 = 121 / 100 ∧
    example1Weights 2 = 11 / 10 ∧
    example1Weights 3 = 1 ∧
    example1Weights 4 = 11 / 10 ∧
    example1Weights 5 = 121 / 100 ∧
    example1Weights 6 = 1331 / 1000 ∧
    example1Weights 7 = 14641 / 10000 := by
  norm_num

/-- Positivity of all weights in `example1Weights`. -/
theorem example1Weights_pos : ∀ i : Fin 8, 0 < example1Weights i := by
  intro i
  fin_cases i <;> norm_num

/-- Planar control points
`((0, 0), (1, 0.0217), (2, 0.0391), (3, 0.0487), (4, 0.0487), (5, 0.0391), (6, 0.0217), (7, 0))`
of the degree-`7` counterexample in Section 2, Example 1. -/
noncomputable def example1Ctrl : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 217 / 10000]
  | 2 => WithLp.toLp 2 ![2, 391 / 10000]
  | 3 => WithLp.toLp 2 ![3, 487 / 10000]
  | 4 => WithLp.toLp 2 ![4, 487 / 10000]
  | 5 => WithLp.toLp 2 ![5, 391 / 10000]
  | 6 => WithLp.toLp 2 ![6, 217 / 10000]
  | 7 => WithLp.toLp 2 ![7, 0]

@[simp]
theorem example1Ctrl_zero : example1Ctrl 0 = WithLp.toLp 2 ![0, 0] := by
  unfold example1Ctrl; rfl

@[simp]
theorem example1Ctrl_one : example1Ctrl 1 = WithLp.toLp 2 ![1, 217 / 10000] := by
  unfold example1Ctrl; rfl

@[simp]
theorem example1Ctrl_two : example1Ctrl 2 = WithLp.toLp 2 ![2, 391 / 10000] := by
  unfold example1Ctrl; rfl

@[simp]
theorem example1Ctrl_three : example1Ctrl 3 = WithLp.toLp 2 ![3, 487 / 10000] := by
  unfold example1Ctrl; rfl

@[simp]
theorem example1Ctrl_four : example1Ctrl 4 = WithLp.toLp 2 ![4, 487 / 10000] := by
  unfold example1Ctrl; rfl

@[simp]
theorem example1Ctrl_five : example1Ctrl 5 = WithLp.toLp 2 ![5, 391 / 10000] := by
  unfold example1Ctrl; rfl

@[simp]
theorem example1Ctrl_six : example1Ctrl 6 = WithLp.toLp 2 ![6, 217 / 10000] := by
  unfold example1Ctrl; rfl

@[simp]
theorem example1Ctrl_seven : example1Ctrl 7 = WithLp.toLp 2 ![7, 0] := by
  unfold example1Ctrl; rfl

/-- Exact adjacent weight variation `M = 11/10 = 1.100` for `example1Weights`. -/
theorem weightVariation_example1 :
    weightVariation (by decide : 0 < 7) example1Weights = 11 / 10 := by
  refine le_antisymm ?_ ?_
  · rw [weightVariation_le_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  · have h0 := div_succ_le_weightVariation (by decide : 0 < 7) example1Weights ⟨0, by decide⟩
    norm_num at h0
    exact h0

/-- Exact squared maximum control-polygon edge length `1 + (217/10000)^2 = 100047089/100000000`
for `example1Ctrl`. -/
theorem maxControlEdge_example1_sq :
    maxControlEdge (by decide : 0 < 7) example1Ctrl ^ 2 = 100047089 / 100000000 := by
  have hnonneg : 0 ≤ maxControlEdge (by decide : 0 < 7) example1Ctrl :=
    maxControlEdge_nonneg (by decide : 0 < 7) example1Ctrl
  have hle : maxControlEdge (by decide : 0 < 7) example1Ctrl ≤
      Real.sqrt (100047089 / 100000000) := by
    rw [maxControlEdge_le_iff]
    intro i
    refine Real.le_sqrt_of_sq_le ?_
    fin_cases i <;> simp [norm_euclid2_sub_sq] <;> norm_num
  have hge : Real.sqrt (100047089 / 100000000) ≤
      maxControlEdge (by decide : 0 < 7) example1Ctrl := by
    have h0 := norm_sub_le_maxControlEdge (by decide : 0 < 7) example1Ctrl ⟨0, by decide⟩
    have h0sq : ‖example1Ctrl (⟨0, by decide⟩ : Fin 7).succ -
        example1Ctrl (⟨0, by decide⟩ : Fin 7).castSucc‖ ^ 2 = 100047089 / 100000000 := by
      simp [norm_euclid2_sub_sq]
      norm_num
    refine Real.sqrt_le_iff.mpr ⟨hnonneg, ?_⟩
    rw [← h0sq]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg]; exact h0)
  have heq : maxControlEdge (by decide : 0 < 7) example1Ctrl =
      Real.sqrt (100047089 / 100000000) := le_antisymm hle hge
  rw [heq, Real.sq_sqrt (by norm_num)]

/-- Strict upper bound `zhangMaBound < 77019/10000` (matching `7.7018` in Example 1). -/
theorem zhangMaBound_example1_lt :
    zhangMaBound (by decide : 0 < 7) example1Weights example1Ctrl < 77019 / 10000 := by
  have hnonneg : 0 ≤ zhangMaBound (by decide : 0 < 7) example1Weights example1Ctrl :=
    zhangMaBound_nonneg (by decide : 0 < 7) example1Weights_pos example1Ctrl
  have hsq : zhangMaBound (by decide : 0 < 7) example1Weights example1Ctrl ^ 2 =
      (77 / 10) ^ 2 * (100047089 / 100000000) := by
    rw [zhangMaBound_apply, weightVariation_example1, mul_pow, maxControlEdge_example1_sq]
    norm_num
  nlinarith

/-- Strict lower bound `77018/10000 < zhangMaBound` (matching `7.7018` in Example 1). -/
theorem zhangMaBound_example1_gt :
    77018 / 10000 < zhangMaBound (by decide : 0 < 7) example1Weights example1Ctrl := by
  have hnonneg : 0 ≤ zhangMaBound (by decide : 0 < 7) example1Weights example1Ctrl :=
    zhangMaBound_nonneg (by decide : 0 < 7) example1Weights_pos example1Ctrl
  have hsq : zhangMaBound (by decide : 0 < 7) example1Weights example1Ctrl ^ 2 =
      (77 / 10) ^ 2 * (100047089 / 100000000) := by
    rw [zhangMaBound_apply, weightVariation_example1, mul_pow, maxControlEdge_example1_sq]
    norm_num
  nlinarith

/-- The expanded degree-`7` polynomial
`P(t) = -13.31 + 8.47 t - 2.31 t^2 + 0.35 t^3 - 66.85 t^4 + 119.91 t^5 - 79.94 t^6 + 19.039 t^7`
appearing in Section 2, Example 1. -/
noncomputable def example1DenomPoly (t : ℝ) : ℝ :=
  -1331 / 100 + (847 / 100) * t - (231 / 100) * t ^ 2 + (35 / 100) * t ^ 3 -
    (6685 / 100) * t ^ 4 + (11991 / 100) * t ^ 5 - (7994 / 100) * t ^ 6 +
    (19039 / 1000) * t ^ 7

theorem example1DenomPoly_def :
    example1DenomPoly = fun t : ℝ ↦
      -1331 / 100 + (847 / 100) * t - (231 / 100) * t ^ 2 + (35 / 100) * t ^ 3 -
        (6685 / 100) * t ^ 4 + (11991 / 100) * t ^ 5 - (7994 / 100) * t ^ 6 +
        (19039 / 1000) * t ^ 7 := by
  unfold example1DenomPoly; rfl

@[simp]
theorem example1DenomPoly_apply (t : ℝ) :
    example1DenomPoly t =
      -1331 / 100 + (847 / 100) * t - (231 / 100) * t ^ 2 + (35 / 100) * t ^ 3 -
        (6685 / 100) * t ^ 4 + (11991 / 100) * t ^ 5 - (7994 / 100) * t ^ 6 +
        (19039 / 1000) * t ^ 7 := by
  unfold example1DenomPoly; rfl

/-- Exact polynomial identity `P(t) = -10 * ω(t)` linking `example1DenomPoly` to the
rational Bézier denominator `ω(t)` of Example 1. -/
theorem example1DenomPoly_eq (t : ℝ) :
    example1DenomPoly t =
      -10 * NumericalAnalysis.rationalBezierDenom 7 example1Weights t := by
  rw [example1DenomPoly_apply, NumericalAnalysis.rationalBezierDenom_apply,
    Finset.sum_fin_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, show (0 : ℕ) < 8 by decide,
    show (1 : ℕ) < 8 by decide, show (2 : ℕ) < 8 by decide, show (3 : ℕ) < 8 by decide,
    show (4 : ℕ) < 8 by decide, show (5 : ℕ) < 8 by decide, show (6 : ℕ) < 8 by decide,
    show (7 : ℕ) < 8 by decide, ↓reduceDIte, example1Weights_apply,
    NumericalAnalysis.bezierBasis_apply, Nat.choose_succ_succ, Nat.choose_zero_right]
  norm_num
  ring

/-- Consequently, `ω(t)^2 = P(t)^2 / 100` for every `t : ℝ`. -/
theorem example1Denom_sq_eq (t : ℝ) :
    NumericalAnalysis.rationalBezierDenom 7 example1Weights t ^ 2 =
      example1DenomPoly t ^ 2 / 100 := by
  rw [example1DenomPoly_eq]
  ring

/-- Concrete witness at `t = 0` showing that `‖r'(0)‖ = √Q(0) / P(0)^2` whereas
`‖r'(0)‖ ≠ √Q(0) / P(0)^4`, clarifying the exponent `P(t)^4` printed in `Zhengshigao.tex`
line 125. -/
theorem example1_denom_exponent_discrepancy_at_zero :
    let q0 : ℝ :=
      10000 *
        ‖NumericalAnalysis.rationalBezierDenom 7 example1Weights 0 •
            deriv (NumericalAnalysis.rationalBezierNumer 7 example1Weights example1Ctrl) 0 -
          deriv (NumericalAnalysis.rationalBezierDenom 7 example1Weights) 0 •
            NumericalAnalysis.rationalBezierNumer 7 example1Weights example1Ctrl 0‖ ^ 2
    ‖deriv (NumericalAnalysis.rationalBezierEval 7 example1Weights example1Ctrl) 0‖ =
        Real.sqrt q0 / example1DenomPoly 0 ^ 2 ∧
      ‖deriv (NumericalAnalysis.rationalBezierEval 7 example1Weights example1Ctrl) 0‖ ≠
        Real.sqrt q0 / example1DenomPoly 0 ^ 4 := by
  have hden0 : NumericalAnalysis.rationalBezierDenom 7 example1Weights 0 ≠ 0 :=
    (NumericalAnalysis.rationalBezierDenom_pos 7 example1Weights_pos le_rfl zero_le_one).ne'
  have hr0 : ‖deriv (NumericalAnalysis.rationalBezierEval 7 example1Weights example1Ctrl) 0‖ =
      ‖NumericalAnalysis.rationalBezierDenom 7 example1Weights 0 •
          deriv (NumericalAnalysis.rationalBezierNumer 7 example1Weights example1Ctrl) 0 -
        deriv (NumericalAnalysis.rationalBezierDenom 7 example1Weights) 0 •
          NumericalAnalysis.rationalBezierNumer 7 example1Weights example1Ctrl 0‖ /
        NumericalAnalysis.rationalBezierDenom 7 example1Weights 0 ^ 2 := by
    rw [NumericalAnalysis.deriv_rationalBezierEval 7 example1Weights example1Ctrl hden0,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), inv_mul_eq_div]
  have hP0 : example1DenomPoly 0 = -1331 / 100 := by
    rw [example1DenomPoly_apply]
    norm_num
  have hdom0 : NumericalAnalysis.rationalBezierDenom 7 example1Weights 0 = 1331 / 1000 := by
    have h := example1DenomPoly_eq 0
    linarith
  have hc0 : deriv (NumericalAnalysis.rationalBezierEval 7 example1Weights example1Ctrl) 0 0 =
      70 / 11 := by
    rw [deriv_rationalBezierEval_coord 7 example1Weights example1Ctrl hden0 0]
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      show (0 : ℕ) < 8 by decide, show (1 : ℕ) < 8 by decide, show (2 : ℕ) < 8 by decide,
      show (3 : ℕ) < 8 by decide, show (4 : ℕ) < 8 by decide, show (5 : ℕ) < 8 by decide,
      show (6 : ℕ) < 8 by decide, show (7 : ℕ) < 8 by decide, ↓reduceDIte,
      example1Weights_apply, example1Ctrl, NumericalAnalysis.bezierBasis_apply]
    norm_num
  have hpos_eval :
      0 < ‖deriv (NumericalAnalysis.rationalBezierEval 7 example1Weights example1Ctrl) 0‖ := by
    refine norm_euclid2_gt_of_sq_gt _ ?_
    rw [hc0]
    nlinarith [sq_nonneg
      (deriv (NumericalAnalysis.rationalBezierEval 7 example1Weights example1Ctrl) 0 1)]
  have hnum0 :
      0 < ‖NumericalAnalysis.rationalBezierDenom 7 example1Weights 0 •
            deriv (NumericalAnalysis.rationalBezierNumer 7 example1Weights example1Ctrl) 0 -
          deriv (NumericalAnalysis.rationalBezierDenom 7 example1Weights) 0 •
            NumericalAnalysis.rationalBezierNumer 7 example1Weights example1Ctrl 0‖ := by
    rw [hr0] at hpos_eval
    exact (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hden0)).mp hpos_eval
  dsimp only
  set numNorm :=
    ‖NumericalAnalysis.rationalBezierDenom 7 example1Weights 0 •
        deriv (NumericalAnalysis.rationalBezierNumer 7 example1Weights example1Ctrl) 0 -
      deriv (NumericalAnalysis.rationalBezierDenom 7 example1Weights) 0 •
        NumericalAnalysis.rationalBezierNumer 7 example1Weights example1Ctrl 0‖
  have hsqrt : Real.sqrt (10000 * numNorm ^ 2) = 100 * numNorm := by
    have h100 : (10000 : ℝ) * numNorm ^ 2 = (100 * numNorm) ^ 2 := by ring
    rw [h100, Real.sqrt_sq (by positivity)]
  have heq : ‖deriv (NumericalAnalysis.rationalBezierEval 7 example1Weights example1Ctrl) 0‖ =
      Real.sqrt (10000 * numNorm ^ 2) / example1DenomPoly 0 ^ 2 := by
    rw [hr0, hsqrt, hdom0, hP0]
    ring
  refine ⟨heq, ?_⟩
  rw [heq, hsqrt, hP0]
  intro hbad
  have hmul : (100 * numNorm) * (-1331 / 100 : ℝ) ^ 4 =
      (100 * numNorm) * (-1331 / 100 : ℝ) ^ 2 := by
    have h1 : (-1331 / 100 : ℝ) ^ 2 ≠ 0 := by norm_num
    have h2 : (-1331 / 100 : ℝ) ^ 4 ≠ 0 := by norm_num
    exact (div_eq_div_iff h1 h2).mp hbad
  nlinarith

/-- Lower bound `77064/10000 < ‖r'(11/25)‖` on the first-derivative norm of Example 1 at
`t = 11/25 = 0.44 ∈ [0, 1]`. -/
theorem norm_deriv_example1_gt :
    77064 / 10000 <
      ‖deriv (NumericalAnalysis.rationalBezierEval 7 example1Weights example1Ctrl) (11 / 25)‖ := by
  have hden : NumericalAnalysis.rationalBezierDenom 7 example1Weights (11 / 25) ≠ 0 :=
    (NumericalAnalysis.rationalBezierDenom_pos 7 example1Weights_pos
      (by norm_num) (by norm_num)).ne'
  have hc0 :
      deriv (NumericalAnalysis.rationalBezierEval 7 example1Weights example1Ctrl) (11 / 25) 0 =
        24175464657243403743750 / 3137036788004639430779 := by
    rw [deriv_rationalBezierEval_coord 7 example1Weights example1Ctrl hden 0]
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      show (0 : ℕ) < 8 by decide, show (1 : ℕ) < 8 by decide, show (2 : ℕ) < 8 by decide,
      show (3 : ℕ) < 8 by decide, show (4 : ℕ) < 8 by decide, show (5 : ℕ) < 8 by decide,
      show (6 : ℕ) < 8 by decide, show (7 : ℕ) < 8 by decide, ↓reduceDIte,
      example1Weights_apply, example1Ctrl, NumericalAnalysis.bezierBasis_apply,
      Nat.choose_succ_succ, Nat.choose_zero_right]
    norm_num
  refine norm_euclid2_gt_of_sq_gt _ ?_
  rw [hc0]
  nlinarith [sq_nonneg
    (deriv (NumericalAnalysis.rationalBezierEval 7 example1Weights example1Ctrl) (11 / 25) 1)]

/-- Example 1 strictly violates the Zhang--Ma bound at `t = 11/25 ∈ [0, 1]`. -/
theorem example1_violates_zhangMaBound :
    zhangMaBound (by decide : 0 < 7) example1Weights example1Ctrl <
      ‖deriv (NumericalAnalysis.rationalBezierEval 7 example1Weights example1Ctrl) (11 / 25)‖ :=
  lt_trans zhangMaBound_example1_lt (lt_trans (by norm_num) norm_deriv_example1_gt)

/-- Refutation of the Li et al. conjecture at degree `n = 7` and dimension `d = 2`. -/
theorem not_liConjectureAt_seven : ¬ LiConjectureAt 7 2 (by decide) := by
  intro h
  have hle := (liConjectureAt_iff 7 2 (by decide)).mp h
    example1Weights example1Weights_pos example1Ctrl (11 / 25) ⟨by norm_num, by norm_num⟩
  exact not_lt_of_ge hle example1_violates_zhangMaBound

/-- Main refutation theorem: the general-degree derivative bound conjecture of Li et al. (2013)
is false. -/
theorem not_liConjecture : ¬ LiConjecture :=
  fun h ↦ not_liConjectureAt_seven (liConjecture_iff.mp h 7 2 (by decide))

/-! ### Section 4, Example 3 (`n ≥ 2` Collinear Family and `n = 11` Counterexample) -/

/-- Weight sequence `ω_i = 2^(-i)` for `0 ≤ i < n` and `ω_n = 2^(-(n - 2))` of the degree-`n`
collinear rational Bézier family in Section 4, Example 3. -/
noncomputable def example3Weights (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  if (i : ℕ) < n then (1 / 2 : ℝ) ^ (i : ℕ) else (1 / 2 : ℝ) ^ (n - 2)

theorem example3Weights_def (n : ℕ) :
    example3Weights n = fun i : Fin (n + 1) ↦
      if (i : ℕ) < n then (1 / 2 : ℝ) ^ (i : ℕ) else (1 / 2 : ℝ) ^ (n - 2) := by
  unfold example3Weights; rfl

@[simp]
theorem example3Weights_apply (n : ℕ) (i : Fin (n + 1)) :
    example3Weights n i =
      if (i : ℕ) < n then (1 / 2 : ℝ) ^ (i : ℕ) else (1 / 2 : ℝ) ^ (n - 2) := by
  unfold example3Weights; rfl

/-- Positivity of all weights in `example3Weights n`. -/
theorem example3Weights_pos (n : ℕ) (i : Fin (n + 1)) : 0 < example3Weights n i := by
  rw [example3Weights_apply]
  split_ifs <;> positivity

/-- Collinear planar control points `r_i = (i, 0) ∈ ℝ²` (`0 ≤ i ≤ n`) of Section 4, Example 3. -/
noncomputable def example3Ctrl (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(i : ℝ), 0]

theorem example3Ctrl_def (n : ℕ) :
    example3Ctrl n = fun i : Fin (n + 1) ↦ WithLp.toLp 2 ![(i : ℝ), 0] := by
  unfold example3Ctrl; rfl

@[simp]
theorem example3Ctrl_apply (n : ℕ) (i : Fin (n + 1)) :
    example3Ctrl n i = WithLp.toLp 2 ![(i : ℝ), 0] := by
  unfold example3Ctrl; rfl

/-- For every degree `n ≥ 2`, the weight variation of `example3Weights n` equals `2`. -/
theorem weightVariation_example3 {n : ℕ} (hn : 2 ≤ n) :
    weightVariation (by omega : 0 < n) (example3Weights n) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [weightVariation_le_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [example3Weights_apply, Fin.val_castSucc, Fin.val_succ, i.isLt, ↓reduceIte]
      by_cases hlt : (i : ℕ) + 1 < n
      · simp only [hlt, ↓reduceIte, pow_succ]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (i : ℕ) := by positivity
        field_simp [hpos.ne']
        norm_num
      · have hsub : (i : ℕ) = (n - 2) + 1 := by omega
        simp only [hlt, ↓reduceIte]
        rw [hsub, pow_succ]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n - 2) := by positivity
        field_simp [hpos.ne']
        norm_num
    · simp only [example3Weights_apply, Fin.val_castSucc, Fin.val_succ, i.isLt, ↓reduceIte]
      by_cases hlt : (i : ℕ) + 1 < n
      · simp only [hlt, ↓reduceIte, pow_succ]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (i : ℕ) := by positivity
        field_simp [hpos.ne']
        norm_num
      · have hsub : (i : ℕ) = (n - 2) + 1 := by omega
        simp only [hlt, ↓reduceIte]
        rw [hsub, pow_succ]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n - 2) := by positivity
        field_simp [hpos.ne']
        norm_num
  · have h0 := div_succ_le_weightVariation (by omega : 0 < n) (example3Weights n) ⟨0, by omega⟩
    have h1 : (1 : ℕ) < n := by omega
    simp only [example3Weights_apply, Fin.val_castSucc, Fin.val_succ, show (0 : ℕ) < n by omega,
      h1, ↓reduceIte, pow_zero] at h0
    linarith

/-- For every degree `n ≥ 1`, the maximum control-polygon edge length of `example3Ctrl n`
equals `1`. -/
theorem maxControlEdge_example3 {n : ℕ} (hn : 0 < n) :
    maxControlEdge hn (example3Ctrl n) = 1 := by
  have hedge : ∀ i : Fin n, ‖example3Ctrl n i.succ - example3Ctrl n i.castSucc‖ = 1 := by
    intro i
    have hsq : ‖example3Ctrl n i.succ - example3Ctrl n i.castSucc‖ ^ 2 = 1 := by
      simp only [example3Ctrl_apply, norm_euclid2_sub_sq, Fin.val_succ, Fin.val_castSucc,
        Nat.cast_add, Nat.cast_one]
      ring
    nlinarith [norm_nonneg (example3Ctrl n i.succ - example3Ctrl n i.castSucc)]
  refine le_antisymm ?_ ?_
  · rw [maxControlEdge_le_iff]
    exact fun i ↦ (hedge i).le
  · exact (hedge ⟨0, hn⟩).symm.trans_le (norm_sub_le_maxControlEdge hn (example3Ctrl n) ⟨0, hn⟩)

/-- For every degree `n ≥ 2`, the Zhang--Ma conjectured derivative bound for Example 3 equals
`2 * n` (verifying `Zhengshigao.tex` line 664). -/
theorem zhangMaBound_example3 {n : ℕ} (hn : 2 ≤ n) :
    zhangMaBound (by omega : 0 < n) (example3Weights n) (example3Ctrl n) = 2 * (n : ℝ) := by
  rw [zhangMaBound_apply, weightVariation_example3 hn, maxControlEdge_example3]
  ring

/-- Lower bound `22 < ‖r'(8/9)‖` for Example 3 at degree `n = 11` and `t = 8/9 ∈ [0, 1]`. -/
theorem norm_deriv_example3_eleven_gt :
    22 <
      ‖deriv (NumericalAnalysis.rationalBezierEval 11
        (example3Weights 11) (example3Ctrl 11)) (8 / 9)‖ := by
  have hden :
      NumericalAnalysis.rationalBezierDenom 11 (example3Weights 11) (8 / 9) ≠ 0 :=
    (NumericalAnalysis.rationalBezierDenom_pos 11 (example3Weights_pos 11)
      (by norm_num) (by norm_num)).ne'
  have hc0 :
      deriv (NumericalAnalysis.rationalBezierEval 11
          (example3Weights 11) (example3Ctrl 11)) (8 / 9) 0 =
        167086941591796875 / 7542630930830738 := by
    rw [deriv_rationalBezierEval_coord 11 (example3Weights 11) (example3Ctrl 11) hden 0]
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      show (0 : ℕ) < 12 by decide, show (1 : ℕ) < 12 by decide, show (2 : ℕ) < 12 by decide,
      show (3 : ℕ) < 12 by decide, show (4 : ℕ) < 12 by decide, show (5 : ℕ) < 12 by decide,
      show (6 : ℕ) < 12 by decide, show (7 : ℕ) < 12 by decide, show (8 : ℕ) < 12 by decide,
      show (9 : ℕ) < 12 by decide, show (10 : ℕ) < 12 by decide, show (11 : ℕ) < 12 by decide,
      ↓reduceDIte, example3Weights_apply, example3Ctrl_apply, NumericalAnalysis.bezierBasis_apply,
      Nat.choose_succ_succ, Nat.choose_zero_right]
    norm_num
  refine norm_euclid2_gt_of_sq_gt _ ?_
  rw [hc0]
  nlinarith [sq_nonneg
    (deriv (NumericalAnalysis.rationalBezierEval 11
      (example3Weights 11) (example3Ctrl 11)) (8 / 9) 1)]

/-- Example 3 at `n = 11` strictly violates the Zhang--Ma bound `22` at `t = 8/9 ∈ [0, 1]`. -/
theorem example3_eleven_violates_zhangMaBound :
    zhangMaBound (by decide : 0 < 11) (example3Weights 11) (example3Ctrl 11) <
      ‖deriv (NumericalAnalysis.rationalBezierEval 11
        (example3Weights 11) (example3Ctrl 11)) (8 / 9)‖ := by
  have hzm : zhangMaBound (by decide : 0 < 11) (example3Weights 11) (example3Ctrl 11) = 22 := by
    rw [zhangMaBound_apply]
    have h := zhangMaBound_example3 (n := 11) (by decide)
    norm_num at h
    exact h
  rw [hzm]
  exact norm_deriv_example3_eleven_gt

/-- Second independent refutation of the Li et al. conjecture at degree `n = 11` and dimension
`d = 2` (confirming Section 4, Table 2 and Figure 3). -/
theorem not_liConjectureAt_eleven : ¬ LiConjectureAt 11 2 (by decide) := by
  intro h
  have hle := (liConjectureAt_iff 11 2 (by decide)).mp h
    (example3Weights 11) (example3Weights_pos 11) (example3Ctrl 11) (8 / 9)
    ⟨by norm_num, by norm_num⟩
  exact not_lt_of_ge hle example3_eleven_violates_zhangMaBound

end Papers.arxiv_2510_17300
