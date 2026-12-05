module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Serena and William J Buchanan,
   "Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions",
   arXiv:2503.02663 (2025-03-04), https://arxiv.org/abs/2503.02663.
   Original paper copyright (c) 2025 David Serena and William J Buchanan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_02663.TwoColorSeries

/-!
# Quadratic Equations, Formal Inverses, and Main Functional Equation for `M(x, y)`

This module completes the formalization of Section `\label{TCRNIBT}` of David Serena and
William J Buchanan, *Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions*
(`arXiv:2503.02663v1`, https://arxiv.org/abs/2503.02663), under standard Lean axioms:

1. Repaired quadratic equations (`\label{EQQQUAD}`, `\label{EQRQUAD}`) and repaired positive-branch
   formal square-root identities (`\label{QA}`, `\label{RA}` via `mvPosSqrt`) for `Q(x, y)` and
   `R(x, y)`, together with counterexamples on the genuine series refuting the literal intermediate
   displays in `main.tex` lines 886–890 and 910–914.
2. Formal-inverse (`⁻¹`) representations for `P_0(x, y)` and `P_1(x, y)` in `MvPowerSeries (Fin 2)
   ℚ`: the unsimplified common-denominator formulas (`\label{EQP0A}`, `\label{EQP1A}`, lines
   902–905 and 935–937), the simplified common-denominator formulas using
   `P_0(x, 0) (1 - x Q(x, 0)) = 1` (lines 965–967), and the coupled formal-inverse formulas (lines
   1012–1014 and 1023–1024).
3. The complete algebraic elimination chain (`\label{M2}`, `\label{M3}`, `\label{MFirst}`,
   `\label{MSecond}`, `\label{EQUATION40}`, `\label{MFirstOnlySquares}`,
   `\label{MSecondOnlySquares}`, `\label{MEQUATE}`, `\label{EQM12}`, `\label{QNOW}`, cross-term
   subtraction identities on lines 1068–1084, and elimination identities on lines 1097–1108).
4. The main bivariate functional equation
   `M(x, y) = x (1 + y) (M(x, y)^2 + M(x^2, y^2)) / 2 + 1` (`\label{GEN2}`, line 1114), uniqueness
   of formal power series solutions, and specialization at `y = 0` recovering `\label{GFE}` (lines
   1117–1121).

## Main declarations

* Quadratics, formal square roots, and literal-display refutations:
  `Papers.arxiv_2503_02663.twoColorQuadConstQ`,
  `Papers.arxiv_2503_02663.twoColorQuadConstR`,
  `Papers.arxiv_2503_02663.twoColorOddEvenSeries_quadratic_eq`,
  `Papers.arxiv_2503_02663.twoColorOddEvenSeries_half_quadratic_eq`,
  `Papers.arxiv_2503_02663.twoColorOddEvenSeries_not_literal_quadratic`,
  `Papers.arxiv_2503_02663.twoColorOddOddSeries_quadratic_eq`,
  `Papers.arxiv_2503_02663.twoColorOddOddSeries_half_quadratic_eq`,
  `Papers.arxiv_2503_02663.twoColorOddOddSeries_not_literal_quadratic`,
  `Papers.arxiv_2503_02663.twoColorOddEvenSeries_mvPosSqrt_eq`,
  `Papers.arxiv_2503_02663.twoColorOddEvenSeries_not_literal_mvPosSqrt_sub`,
  `Papers.arxiv_2503_02663.twoColorOddEvenSeries_not_literal_mvPosSqrt_add`,
  `Papers.arxiv_2503_02663.twoColorOddOddSeries_mvPosSqrt_eq`,
  `Papers.arxiv_2503_02663.twoColorOddOddSeries_not_literal_mvPosSqrt_sub`,
  `Papers.arxiv_2503_02663.twoColorOddOddSeries_not_literal_mvPosSqrt_add`.
* Formal-inverse formulas for `P_0` and `P_1`:
  `Papers.arxiv_2503_02663.twoColorEvenDenom`,
  `Papers.arxiv_2503_02663.twoColorEvenEvenSeries_eq_inv_unsimplified`,
  `Papers.arxiv_2503_02663.twoColorEvenOddSeries_eq_inv_unsimplified`,
  `Papers.arxiv_2503_02663.twoColorEvenEvenSeries_eq_inv`,
  `Papers.arxiv_2503_02663.twoColorEvenOddSeries_eq_inv`,
  `Papers.arxiv_2503_02663.twoColorEvenEvenSeries_eq_coupled_inv`,
  `Papers.arxiv_2503_02663.twoColorEvenOddSeries_eq_coupled_inv`.
* Algebraic elimination chain and main functional equation (Eq. (53)):
  `Papers.arxiv_2503_02663.twoColorNonIsoSeries_eq_m2`,
  `Papers.arxiv_2503_02663.twoColorNonIsoSeries_eq_mfirst`,
  `Papers.arxiv_2503_02663.twoColorNonIsoSeries_eq_msecond`,
  `Papers.arxiv_2503_02663.twoColorOddEven_sub_oddOdd_eq`,
  `Papers.arxiv_2503_02663.twoColorNonIsoSeries_eq_mfirst_only_squares`,
  `Papers.arxiv_2503_02663.twoColorNonIsoSeries_eq_msecond_only_squares`,
  `Papers.arxiv_2503_02663.one_sub_X1_mul_twoColorNonIsoSeries_eq_mfirst_only_squares`,
  `Papers.arxiv_2503_02663.one_sub_X1_mul_twoColorNonIsoSeries_eq_msecond_only_squares`,
  `Papers.arxiv_2503_02663.twoColorNonIsoSeries_eq_mequate`,
  `Papers.arxiv_2503_02663.one_sub_X1_mul_twoColorNonIsoSeries_eq`,
  `Papers.arxiv_2503_02663.twoColorQNow_first`,
  `Papers.arxiv_2503_02663.twoColorQNow_second`,
  `Papers.arxiv_2503_02663.one_sub_X1_mul_twoColorQNow_first`,
  `Papers.arxiv_2503_02663.one_sub_X1_mul_twoColorQNow_second`,
  `Papers.arxiv_2503_02663.twoColorCrossTerm_Q_sub_R`,
  `Papers.arxiv_2503_02663.twoColorCrossTerm_subst_Q_sub_R`,
  `Papers.arxiv_2503_02663.twoColorEvenOdd_sub_evenEven_eq`,
  `Papers.arxiv_2503_02663.twoColorEvenEven_sub_X1_mul_evenOdd_eq`,
  `Papers.arxiv_2503_02663.twoColorCrossTerm_first_cleared`,
  `Papers.arxiv_2503_02663.twoColorCrossTerm_second_cleared`,
  `Papers.arxiv_2503_02663.twoColorCrossTerm_subst_first_cleared`,
  `Papers.arxiv_2503_02663.twoColorCrossTerm_subst_second_cleared`,
  `Papers.arxiv_2503_02663.X0_sq_mul_one_sub_X1_sq_mul_sq_add_subst_eq_split`,
  `Papers.arxiv_2503_02663.X0_sq_mul_one_sub_X1_sq_mul_sq_add_subst_eq`,
  `Papers.arxiv_2503_02663.X0_mul_one_add_X1_mul_sq_add_subst_eq`,
  `Papers.arxiv_2503_02663.twoColorNonIsoSeries_functional_eq`,
  `Papers.arxiv_2503_02663.twoColorNonIsoSeries_unique`,
  `Papers.arxiv_2503_02663.twoColorNonIsoSeries_subst_X0_zero_functional_eq`,
  `Papers.arxiv_2503_02663.twoColorNonIsoSeries_subst_zero_functional_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663v1`), Section 5 (lines 882–1121; see
`README.md#formalization-notes` for lines 886–890 and 910–914).
-/

public section

open Finset

namespace Papers.arxiv_2503_02663

/-! ### Quadratics, Square Roots, and Counterexamples (`\label{EQQQUAD}`, `\label{EQRQUAD}`,
`\label{QA}`, `\label{RA}`, `main.tex` lines 885–915) -/

section QuadraticsAndSquareRoots

/-- Constant-term block in the quadratic equation for `Q(x, y)` (`main.tex` lines 887–888). -/
noncomputable def twoColorQuadConstQ : MvPowerSeries (Fin 2) ℚ :=
  twoColorNonIsoSeries - twoColorNonIsoSeries.subst ![MvPowerSeries.X 0, 0] +
    twoColorEvenEvenSeries ^ 2 -
    (twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, 0]) ^ 2 +
    2 * MvPowerSeries.X 1 * twoColorEvenEvenSeries * twoColorEvenOddSeries +
    MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
    2 * twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, 0] -
    MvPowerSeries.X 0 * (twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, 0]) ^ 2 +
    MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2

/-- Definitional unfolding of `twoColorQuadConstQ`. -/
theorem twoColorQuadConstQ_def :
    twoColorQuadConstQ =
      twoColorNonIsoSeries - twoColorNonIsoSeries.subst ![MvPowerSeries.X 0, 0] +
        twoColorEvenEvenSeries ^ 2 -
        (twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, 0]) ^ 2 +
        2 * MvPowerSeries.X 1 * twoColorEvenEvenSeries * twoColorEvenOddSeries +
        MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
        2 * twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, 0] -
        MvPowerSeries.X 0 * (twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, 0]) ^ 2 +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 := by
  rfl

/-- Constant coefficient of `twoColorQuadConstQ` equals `2`. -/
@[simp, grind =]
theorem constantCoeff_twoColorQuadConstQ :
    MvPowerSeries.constantCoeff twoColorQuadConstQ = 2 := by
  rw [twoColorQuadConstQ_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPowerSeries.constantCoeff_X,
    constantCoeff_subst_X0_zero, constantCoeff_twoColorNonIsoSeries,
    constantCoeff_twoColorEvenEvenSeries, constantCoeff_twoColorEvenOddSeries,
    constantCoeff_twoColorOddEvenSeries, constantCoeff_twoColorOddOddSeries]
  norm_num

/-- Constant-term block in the quadratic equation for `R(x, y)` (`main.tex` line 890). -/
noncomputable def twoColorQuadConstR : MvPowerSeries (Fin 2) ℚ :=
  twoColorNonIsoSeries + twoColorEvenEvenSeries ^ 2 +
    2 * twoColorEvenEvenSeries * twoColorEvenOddSeries +
    MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
    MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2

/-- Definitional unfolding of `twoColorQuadConstR`. -/
theorem twoColorQuadConstR_def :
    twoColorQuadConstR =
      twoColorNonIsoSeries + twoColorEvenEvenSeries ^ 2 +
        2 * twoColorEvenEvenSeries * twoColorEvenOddSeries +
        MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
        MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 := by
  rfl

/-- Constant coefficient of `twoColorQuadConstR` equals `2`. -/
@[simp, grind =]
theorem constantCoeff_twoColorQuadConstR :
    MvPowerSeries.constantCoeff twoColorQuadConstR = 2 := by
  rw [twoColorQuadConstR_def]
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPowerSeries.constantCoeff_X,
    constantCoeff_twoColorNonIsoSeries, constantCoeff_twoColorEvenEvenSeries,
    constantCoeff_twoColorEvenOddSeries, constantCoeff_twoColorOddEvenSeries]
  norm_num

/-- Repaired cleared quadratic equation for `Q(x, y)` (`\label{EQQQUAD}` on `main.tex` lines
886–888, restoring the factor `2` on the quadratic and linear terms). -/
theorem twoColorOddEvenSeries_quadratic_eq :
    MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 -
        2 * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) *
          twoColorOddEvenSeries +
        twoColorQuadConstQ =
      0 := by
  have hQ := congrArg (2 * ·) twoColorOddEvenSeries_eq
  simp only [mul_add, two_mul_smul_half] at hQ
  rw [twoColorQuadConstQ_def]
  linear_combination -hQ

/-- Repaired half-scaled quadratic equation for `Q(x, y)` (`\label{EQQQUAD}` on `main.tex` lines
886–888, dividing `twoColorQuadConstQ` by `2`). -/
theorem twoColorOddEvenSeries_half_quadratic_eq :
    (1 / 2 : ℚ) • (MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2) -
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) *
          twoColorOddEvenSeries +
        (1 / 2 : ℚ) • twoColorQuadConstQ =
      0 := by
  refine eq_of_two_mul_eq ?_
  simp only [mul_add, mul_sub, mul_zero, two_mul_smul_half]
  linear_combination twoColorOddEvenSeries_quadratic_eq

/-- Refutation of the literal printed quadratic equation `\label{EQQQUAD}` (`main.tex` lines
886–888), which fails at the constant coefficient (`1 ≠ 0`). -/
theorem twoColorOddEvenSeries_not_literal_quadratic :
    (1 / 2 : ℚ) • (MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2) -
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) *
          twoColorOddEvenSeries +
        twoColorQuadConstQ ≠
      0 := by
  intro h
  have hc := congrArg MvPowerSeries.constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero,
    MvPowerSeries.constantCoeff_smul, smul_eq_mul, MvPowerSeries.constantCoeff_X,
    constantCoeff_twoColorOddEvenSeries, constantCoeff_twoColorOddOddSeries,
    constantCoeff_twoColorQuadConstQ] at hc
  norm_num at hc

/-- Repaired cleared quadratic equation for `R(x, y)` (`\label{EQRQUAD}` on `main.tex` lines
889–890, restoring the factor `2` on the quadratic and linear terms). -/
theorem twoColorOddOddSeries_quadratic_eq :
    MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 -
        2 * (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries) * twoColorOddOddSeries +
        twoColorQuadConstR =
      0 := by
  have hR := congrArg (2 * ·) twoColorOddOddSeries_eq
  simp only [mul_add, two_mul_smul_half] at hR
  rw [twoColorQuadConstR_def]
  linear_combination -hR

/-- Repaired half-scaled quadratic equation for `R(x, y)` (`\label{EQRQUAD}` on `main.tex` lines
889–890, dividing `twoColorQuadConstR` by `2`). -/
theorem twoColorOddOddSeries_half_quadratic_eq :
    (1 / 2 : ℚ) • (MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2) -
        (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries) * twoColorOddOddSeries +
        (1 / 2 : ℚ) • twoColorQuadConstR =
      0 := by
  refine eq_of_two_mul_eq ?_
  simp only [mul_add, mul_sub, mul_zero, two_mul_smul_half]
  linear_combination twoColorOddOddSeries_quadratic_eq

/-- Refutation of the literal printed quadratic equation `\label{EQRQUAD}` (`main.tex` lines
889–890), which fails at the constant coefficient (`1 ≠ 0`). -/
theorem twoColorOddOddSeries_not_literal_quadratic :
    (1 / 2 : ℚ) • (MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2) -
        (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries) * twoColorOddOddSeries +
        twoColorQuadConstR ≠
      0 := by
  intro h
  have hc := congrArg MvPowerSeries.constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero,
    MvPowerSeries.constantCoeff_smul, smul_eq_mul, MvPowerSeries.constantCoeff_X,
    constantCoeff_twoColorOddEvenSeries, constantCoeff_twoColorOddOddSeries,
    constantCoeff_twoColorQuadConstR] at hc
  norm_num at hc

/-- Repaired positive-branch formal square-root identity for `Q(x, y)` (`\label{QA}` on `main.tex`
lines 910–912, cleared of `1 / x`). -/
theorem twoColorOddEvenSeries_mvPosSqrt_eq :
    MvPowerSeries.X 0 * twoColorOddEvenSeries =
      1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries -
        mvPosSqrt
          ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) ^ 2 -
            MvPowerSeries.X 0 * twoColorQuadConstQ) := by
  have hsq :
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries -
          MvPowerSeries.X 0 * twoColorOddEvenSeries) ^ 2 =
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) ^ 2 -
          MvPowerSeries.X 0 * twoColorQuadConstQ := by
    linear_combination MvPowerSeries.X 0 * twoColorOddEvenSeries_quadratic_eq
  have hroot := sub_eq_mvPosSqrt_of_sq_eq (by simp) (by simp) hsq
  linear_combination -hroot

private lemma X_ne_zero_fin2 (i : Fin 2) : (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  simp [MvPowerSeries.coeff_X] at hc

/-- Refutation of the minus-branch of the literal cleared display `\label{QA}` (`main.tex` lines
910–912) on the genuine series. -/
theorem twoColorOddEvenSeries_not_literal_mvPosSqrt_sub :
    2 * MvPowerSeries.X 0 * twoColorOddEvenSeries ≠
      1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries -
        mvPosSqrt
          ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) ^ 2 -
            4 * MvPowerSeries.X 0 * twoColorQuadConstQ) := by
  intro h
  set b : MvPowerSeries (Fin 2) ℚ :=
    1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries
  set D : MvPowerSeries (Fin 2) ℚ := b ^ 2 - 4 * MvPowerSeries.X 0 * twoColorQuadConstQ
  have hD : MvPowerSeries.constantCoeff D = 1 := by simp [D, b]
  have hsub : b - 2 * MvPowerSeries.X 0 * twoColorOddEvenSeries = mvPosSqrt D := by
    linear_combination -h
  have hsq : (b - 2 * MvPowerSeries.X 0 * twoColorOddEvenSeries) ^ 2 = D := by
    rw [hsub, mvPosSqrt_sq hD]
  have hx :
      MvPowerSeries.X 0 *
        (4 * (MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 - b * twoColorOddEvenSeries +
          twoColorQuadConstQ)) = 0 := by
    linear_combination hsq
  have hzero := (mul_eq_zero.mp hx).resolve_left (X_ne_zero_fin2 0)
  have hc := congrArg MvPowerSeries.constantCoeff hzero
  simp only [b, map_mul, map_add, map_sub, map_pow, map_one, map_zero, map_ofNat,
    MvPowerSeries.constantCoeff_X, constantCoeff_twoColorOddEvenSeries,
    constantCoeff_twoColorOddOddSeries, constantCoeff_twoColorQuadConstQ] at hc
  norm_num at hc

/-- Refutation of the plus-branch of the literal cleared display `\label{QA}` (`main.tex` lines
910–912) on the genuine series (failing at the constant coefficient: `0 ≠ 2`). -/
theorem twoColorOddEvenSeries_not_literal_mvPosSqrt_add :
    2 * MvPowerSeries.X 0 * twoColorOddEvenSeries ≠
      1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries +
        mvPosSqrt
          ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) ^ 2 -
            4 * MvPowerSeries.X 0 * twoColorQuadConstQ) := by
  intro h
  have hD :
      MvPowerSeries.constantCoeff
        ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) ^ 2 -
          4 * MvPowerSeries.X 0 * twoColorQuadConstQ) = 1 := by
    simp
  have hc := congrArg MvPowerSeries.constantCoeff h
  rw [map_add, constantCoeff_mvPosSqrt hD] at hc
  simp only [map_mul, map_sub, map_one, map_ofNat, MvPowerSeries.constantCoeff_X,
    constantCoeff_twoColorOddEvenSeries, constantCoeff_twoColorOddOddSeries] at hc
  norm_num at hc

/-- Repaired positive-branch formal square-root identity for `R(x, y)` (`\label{RA}` on `main.tex`
lines 913–914, cleared of `1 / (x y)`). -/
theorem twoColorOddOddSeries_mvPosSqrt_eq :
    MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries =
      1 - MvPowerSeries.X 0 * twoColorOddEvenSeries -
        mvPosSqrt
          ((1 - MvPowerSeries.X 0 * twoColorOddEvenSeries) ^ 2 -
            MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorQuadConstR) := by
  have hsq :
      (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) ^ 2 =
        (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries) ^ 2 -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorQuadConstR := by
    linear_combination MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries_quadratic_eq
  have hroot := sub_eq_mvPosSqrt_of_sq_eq (by simp) (by simp) hsq
  linear_combination -hroot

/-- Refutation of the minus-branch of the literal cleared display `\label{RA}` (`main.tex` lines
913–914) on the genuine series. -/
theorem twoColorOddOddSeries_not_literal_mvPosSqrt_sub :
    2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ≠
      1 - MvPowerSeries.X 0 * twoColorOddEvenSeries -
        mvPosSqrt
          ((1 - MvPowerSeries.X 0 * twoColorOddEvenSeries) ^ 2 -
            4 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorQuadConstR) := by
  intro h
  set b : MvPowerSeries (Fin 2) ℚ := 1 - MvPowerSeries.X 0 * twoColorOddEvenSeries
  set D : MvPowerSeries (Fin 2) ℚ :=
    b ^ 2 - 4 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorQuadConstR
  have hD : MvPowerSeries.constantCoeff D = 1 := by simp [D, b]
  have hsub :
      b - 2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries = mvPosSqrt D := by
    linear_combination -h
  have hsq : (b - 2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) ^ 2 = D := by
    rw [hsub, mvPosSqrt_sq hD]
  have hxy :
      MvPowerSeries.X 0 *
        (MvPowerSeries.X 1 *
          (4 * (MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 -
            b * twoColorOddOddSeries + twoColorQuadConstR))) = 0 := by
    linear_combination hsq
  have hy := (mul_eq_zero.mp hxy).resolve_left (X_ne_zero_fin2 0)
  have hzero := (mul_eq_zero.mp hy).resolve_left (X_ne_zero_fin2 1)
  have hc := congrArg MvPowerSeries.constantCoeff hzero
  simp only [b, map_mul, map_add, map_sub, map_pow, map_one, map_zero, map_ofNat,
    MvPowerSeries.constantCoeff_X, constantCoeff_twoColorOddEvenSeries,
    constantCoeff_twoColorOddOddSeries, constantCoeff_twoColorQuadConstR] at hc
  norm_num at hc

/-- Refutation of the plus-branch of the literal cleared display `\label{RA}` (`main.tex` lines
913–914) on the genuine series (failing at the constant coefficient: `0 ≠ 2`). -/
theorem twoColorOddOddSeries_not_literal_mvPosSqrt_add :
    2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ≠
      1 - MvPowerSeries.X 0 * twoColorOddEvenSeries +
        mvPosSqrt
          ((1 - MvPowerSeries.X 0 * twoColorOddEvenSeries) ^ 2 -
            4 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorQuadConstR) := by
  intro h
  have hD :
      MvPowerSeries.constantCoeff
        ((1 - MvPowerSeries.X 0 * twoColorOddEvenSeries) ^ 2 -
          4 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorQuadConstR) = 1 := by
    simp
  have hc := congrArg MvPowerSeries.constantCoeff h
  rw [map_add, constantCoeff_mvPosSqrt hD] at hc
  simp only [map_mul, map_sub, map_one, map_ofNat, MvPowerSeries.constantCoeff_X,
    constantCoeff_twoColorOddEvenSeries, constantCoeff_twoColorOddOddSeries] at hc
  norm_num at hc

end QuadraticsAndSquareRoots

/-! ### Formal-Inverse Formulas for `P_0(x, y)` and `P_1(x, y)` (`\label{EQP0A}`, `\label{EQP1A}`,
`main.tex` lines 902–905, 935–937, 965–967, 1012–1014, 1023–1024) -/

section FormalInverses

/-- Common formal-power-series denominator
`(1 - x Q(x, y) - x y R(x, y))^2 - x^2 y (Q(x, y) + R(x, y))^2` in `\label{EQP0A}` and
`\label{EQP1A}` (`main.tex` lines 902–905). -/
noncomputable def twoColorEvenDenom : MvPowerSeries (Fin 2) ℚ :=
  (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries -
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) ^ 2 -
    MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 * (twoColorOddEvenSeries + twoColorOddOddSeries) ^ 2

/-- Definitional unfolding of `twoColorEvenDenom`. -/
theorem twoColorEvenDenom_def :
    twoColorEvenDenom =
      (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) ^ 2 -
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 *
          (twoColorOddEvenSeries + twoColorOddOddSeries) ^ 2 := by
  rfl

/-- Constant coefficient of `twoColorEvenDenom` equals `1` (so `twoColorEvenDenom` is a unit in
`MvPowerSeries (Fin 2) ℚ`). -/
@[simp, grind =]
theorem constantCoeff_twoColorEvenDenom :
    MvPowerSeries.constantCoeff twoColorEvenDenom = 1 := by
  rw [twoColorEvenDenom_def]
  simp

private lemma constantCoeff_twoColorEvenDenom_ne_zero :
    MvPowerSeries.constantCoeff twoColorEvenDenom ≠ 0 := by
  simp

private lemma constantCoeff_one_sub_X0_Q_sub_X0_X1_R_ne_zero :
    MvPowerSeries.constantCoeff
        (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) ≠
      0 := by
  simp

/-- Unsimplified common-denominator formal-inverse formula for `P_0(x, y)` (`\label{EQP0A}` on
`main.tex` lines 902–903 and 935–936). -/
theorem twoColorEvenEvenSeries_eq_inv_unsimplified :
    twoColorEvenEvenSeries =
      (twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, 0] *
        (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, 0]) *
        (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries)) *
        twoColorEvenDenom⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_twoColorEvenDenom_ne_zero,
    twoColorEvenDenom_def]
  linear_combination
    (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) *
      twoColorEvenEvenSeries_eq +
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (twoColorOddEvenSeries + twoColorOddOddSeries) *
        twoColorEvenOddSeries_eq

/-- Unsimplified common-denominator formal-inverse formula for `P_1(x, y)` (`\label{EQP1A}` on
`main.tex` lines 904–905 and 937). -/
theorem twoColorEvenOddSeries_eq_inv_unsimplified :
    twoColorEvenOddSeries =
      (MvPowerSeries.X 0 * twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, 0] *
        (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, 0]) *
        (twoColorOddEvenSeries + twoColorOddOddSeries)) *
        twoColorEvenDenom⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_twoColorEvenDenom_ne_zero,
    twoColorEvenDenom_def]
  linear_combination
    MvPowerSeries.X 0 * (twoColorOddEvenSeries + twoColorOddOddSeries) *
      twoColorEvenEvenSeries_eq +
      (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) *
        twoColorEvenOddSeries_eq

/-- Simplified common-denominator formal-inverse formula for `P_0(x, y)` (`main.tex` lines
965–966, using `P_0(x, 0) (1 - x Q(x, 0)) = 1`). -/
theorem twoColorEvenEvenSeries_eq_inv :
    twoColorEvenEvenSeries =
      (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries) *
        twoColorEvenDenom⁻¹ := by
  have hc0 :
      twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] *
          (1 -
            MvPowerSeries.X 0 *
              twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) =
        1 := by
    linear_combination twoColorEvenEvenSeries_subst_X0_zero_sub_mul_eq_one
  rw [twoColorEvenEvenSeries_eq_inv_unsimplified, hc0, one_mul]

/-- Simplified common-denominator formal-inverse formula for `P_1(x, y)` (`main.tex` line 967,
using `P_0(x, 0) (1 - x Q(x, 0)) = 1`). -/
theorem twoColorEvenOddSeries_eq_inv :
    twoColorEvenOddSeries =
      (MvPowerSeries.X 0 * (twoColorOddEvenSeries + twoColorOddOddSeries)) *
        twoColorEvenDenom⁻¹ := by
  have hc0 :
      twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] *
          (1 -
            MvPowerSeries.X 0 *
              twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) =
        1 := by
    linear_combination twoColorEvenEvenSeries_subst_X0_zero_sub_mul_eq_one
  rw [twoColorEvenOddSeries_eq_inv_unsimplified]
  have hnum :
      MvPowerSeries.X 0 *
          twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] *
          (1 -
            MvPowerSeries.X 0 *
              twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]) *
          (twoColorOddEvenSeries + twoColorOddOddSeries) =
        MvPowerSeries.X 0 * (twoColorOddEvenSeries + twoColorOddOddSeries) := by
    linear_combination MvPowerSeries.X 0 * (twoColorOddEvenSeries + twoColorOddOddSeries) * hc0
  rw [hnum]

/-- Coupled formal-inverse formula for `P_0(x, y)` (`main.tex` lines 1012 and 1023). -/
theorem twoColorEvenEvenSeries_eq_coupled_inv :
    twoColorEvenEvenSeries =
      (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorEvenOddSeries * twoColorOddEvenSeries +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorEvenOddSeries * twoColorOddOddSeries) *
        (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_one_sub_X0_Q_sub_X0_X1_R_ne_zero]
  linear_combination twoColorEvenEvenSeries_eq_simplified

/-- Coupled formal-inverse formula for `P_1(x, y)` (`main.tex` lines 1013 and 1024). -/
theorem twoColorEvenOddSeries_eq_coupled_inv :
    twoColorEvenOddSeries =
      (MvPowerSeries.X 0 * twoColorEvenEvenSeries * twoColorOddEvenSeries +
        MvPowerSeries.X 0 * twoColorEvenEvenSeries * twoColorOddOddSeries) *
        (1 - MvPowerSeries.X 0 * twoColorOddEvenSeries -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_one_sub_X0_Q_sub_X0_X1_R_ne_zero]
  linear_combination twoColorEvenOddSeries_eq

end FormalInverses

/-! ### Algebraic Elimination Chain (`\label{M2}`–`\label{QNOW}`, `main.tex` lines 919–1108) -/

section AlgebraicElimination

/-- Unsimplified `Q`-elimination equation for `M(x, y)` (`\label{M2}` on `main.tex` lines 920–921
and 930–932). -/
theorem twoColorNonIsoSeries_eq_m2 :
    twoColorNonIsoSeries =
      twoColorNonIsoSeries.subst ![MvPowerSeries.X 0, 0] - twoColorEvenEvenSeries ^ 2 +
        (twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0, 0]) ^ 2 -
        2 * MvPowerSeries.X 1 * twoColorEvenEvenSeries * twoColorEvenOddSeries -
        MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
        2 * twoColorOddEvenSeries - MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 -
        2 * twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, 0] +
        MvPowerSeries.X 0 * (twoColorOddEvenSeries.subst ![MvPowerSeries.X 0, 0]) ^ 2 -
        2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddEvenSeries * twoColorOddOddSeries -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 := by
  have hQ := twoColorOddEvenSeries_quadratic_eq
  rw [twoColorQuadConstQ_def] at hQ
  linear_combination hQ

/-- Simplified `Q`-elimination equation for `M(x, y)` (`\label{M3}` on `main.tex` lines 953–954 and
`\label{MFirst}` on lines 961–962, using `\label{I2}`). -/
theorem twoColorNonIsoSeries_eq_mfirst :
    twoColorNonIsoSeries =
      2 * twoColorOddEvenSeries - twoColorEvenEvenSeries ^ 2 -
        2 * MvPowerSeries.X 1 * twoColorEvenEvenSeries * twoColorEvenOddSeries -
        MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 -
        MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 -
        2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddEvenSeries * twoColorOddOddSeries -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 := by
  linear_combination twoColorNonIsoSeries_eq_m2 - two_mul_twoColorOddEvenSeries_subst_X0_zero

/-- `R`-elimination equation for `M(x, y)` (`main.tex` lines 922–923, 933–934, and
`\label{MSecond}` on lines 963–964). -/
theorem twoColorNonIsoSeries_eq_msecond :
    twoColorNonIsoSeries =
      2 * twoColorOddOddSeries - twoColorEvenEvenSeries ^ 2 -
        2 * twoColorEvenEvenSeries * twoColorEvenOddSeries -
        MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 -
        MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 -
        2 * MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 := by
  have hR := twoColorOddOddSeries_quadratic_eq
  rw [twoColorQuadConstR_def] at hR
  linear_combination hR

/-- Cross-term difference identity `Q(x, y) - R(x, y) = (y - 1) (P_0(x, y) P_1(x, y) + x Q(x, y)
R(x, y))` (`\label{EQUATION40}` on `main.tex` line 973). -/
theorem twoColorOddEven_sub_oddOdd_eq :
    twoColorOddEvenSeries - twoColorOddOddSeries =
      (MvPowerSeries.X 1 - 1) *
        (twoColorEvenEvenSeries * twoColorEvenOddSeries +
          MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries) := by
  refine eq_of_two_mul_eq ?_
  linear_combination -twoColorNonIsoSeries_eq_mfirst + twoColorNonIsoSeries_eq_msecond

private lemma constantCoeff_one_sub_X1_ne_zero :
    MvPowerSeries.constantCoeff (1 - (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)) ≠ 0 := by
  simp

private lemma constantCoeff_one_sub_X1_sq_ne_zero :
    MvPowerSeries.constantCoeff (1 - (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) ^ 2) ≠ 0 := by
  simp

private lemma oddEven_sub_oddOdd_mul_inv_one_sub_X1 :
    (twoColorOddEvenSeries - twoColorOddOddSeries) * (1 - MvPowerSeries.X 1)⁻¹ =
      -(twoColorEvenEvenSeries * twoColorEvenOddSeries +
        MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries) := by
  rw [eq_comm, MvPowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_one_sub_X1_ne_zero]
  linear_combination -twoColorOddEven_sub_oddOdd_eq

/-- Cross-term-eliminated `Q`-form for `M(x, y)` (`\label{MFirstOnlySquares}` on `main.tex` lines
979–980, where `(1 - y)⁻¹` is a genuine unit inverse in `MvPowerSeries (Fin 2) ℚ`). -/
theorem twoColorNonIsoSeries_eq_mfirst_only_squares :
    twoColorNonIsoSeries =
      2 * twoColorOddEvenSeries - twoColorEvenEvenSeries ^ 2 +
        2 * MvPowerSeries.X 1 *
          ((twoColorOddEvenSeries - twoColorOddOddSeries) * (1 - MvPowerSeries.X 1)⁻¹) -
        MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 -
        MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 := by
  rw [oddEven_sub_oddOdd_mul_inv_one_sub_X1]
  linear_combination twoColorNonIsoSeries_eq_mfirst

/-- Cross-term-eliminated `R`-form for `M(x, y)` (`\label{MSecondOnlySquares}` on `main.tex` lines
981–982). -/
theorem twoColorNonIsoSeries_eq_msecond_only_squares :
    twoColorNonIsoSeries =
      2 * twoColorOddOddSeries - twoColorEvenEvenSeries ^ 2 +
        2 * ((twoColorOddEvenSeries - twoColorOddOddSeries) * (1 - MvPowerSeries.X 1)⁻¹) -
        MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 -
        MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 := by
  rw [oddEven_sub_oddOdd_mul_inv_one_sub_X1]
  linear_combination twoColorNonIsoSeries_eq_msecond

/-- Cleared `(1 - y)` form of `\label{MFirstOnlySquares}` (`main.tex` lines 979–980). -/
theorem one_sub_X1_mul_twoColorNonIsoSeries_eq_mfirst_only_squares :
    (1 - MvPowerSeries.X 1) * twoColorNonIsoSeries =
      (1 - MvPowerSeries.X 1) * (2 * twoColorOddEvenSeries - twoColorEvenEvenSeries ^ 2 -
          MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 -
          MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2) +
        2 * MvPowerSeries.X 1 * (twoColorOddEvenSeries - twoColorOddOddSeries) := by
  linear_combination
    (1 - MvPowerSeries.X 1) * twoColorNonIsoSeries_eq_mfirst -
      2 * MvPowerSeries.X 1 * twoColorOddEven_sub_oddOdd_eq

/-- Cleared `(1 - y)` form of `\label{MSecondOnlySquares}` (`main.tex` lines 981–982). -/
theorem one_sub_X1_mul_twoColorNonIsoSeries_eq_msecond_only_squares :
    (1 - MvPowerSeries.X 1) * twoColorNonIsoSeries =
      (1 - MvPowerSeries.X 1) * (2 * twoColorOddOddSeries - twoColorEvenEvenSeries ^ 2 -
          MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 -
          MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2) +
        2 * (twoColorOddEvenSeries - twoColorOddOddSeries) := by
  linear_combination
    (1 - MvPowerSeries.X 1) * twoColorNonIsoSeries_eq_msecond -
      2 * twoColorOddEven_sub_oddOdd_eq

/-- Cleared `(1 - y)` equation for `M(x, y)` in terms of pure squares (`\label{EQM12}` on
`main.tex` lines 991–992 and 1021–1022). -/
theorem one_sub_X1_mul_twoColorNonIsoSeries_eq :
    (1 - MvPowerSeries.X 1) * twoColorNonIsoSeries =
      2 * (twoColorOddEvenSeries - MvPowerSeries.X 1 * twoColorOddOddSeries) -
        (1 - MvPowerSeries.X 1) *
          (twoColorEvenEvenSeries ^ 2 +
            MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
            MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 +
            MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2) := by
  linear_combination
    twoColorNonIsoSeries_eq_mfirst - MvPowerSeries.X 1 * twoColorNonIsoSeries_eq_msecond

/-- Formal-inverse pure-squares equation for `M(x, y)` (`\label{MEQUATE}` on `main.tex` lines
989–990). -/
theorem twoColorNonIsoSeries_eq_mequate :
    twoColorNonIsoSeries =
      2 * ((twoColorOddEvenSeries - MvPowerSeries.X 1 * twoColorOddOddSeries) *
          (1 - MvPowerSeries.X 1)⁻¹) -
        twoColorEvenEvenSeries ^ 2 -
        MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 -
        MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 := by
  have hquot :
      (2 * (twoColorOddEvenSeries - MvPowerSeries.X 1 * twoColorOddOddSeries)) *
          (1 - MvPowerSeries.X 1)⁻¹ =
        twoColorNonIsoSeries + twoColorEvenEvenSeries ^ 2 +
          MvPowerSeries.X 1 * twoColorEvenOddSeries ^ 2 +
          MvPowerSeries.X 0 * twoColorOddEvenSeries ^ 2 +
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddOddSeries ^ 2 := by
    rw [eq_comm, MvPowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_one_sub_X1_ne_zero]
    linear_combination one_sub_X1_mul_twoColorNonIsoSeries_eq
  linear_combination -hquot

/-- First non-squared part identity (`\label{QNOW}` on `main.tex` lines 1047–1048). -/
theorem twoColorQNow_first :
    2 * ((twoColorOddEvenSeries - MvPowerSeries.X 1 * twoColorOddOddSeries) *
        (1 - MvPowerSeries.X 1)⁻¹) =
      2 * twoColorOddEvenSeries -
        2 * MvPowerSeries.X 1 * twoColorEvenEvenSeries * twoColorEvenOddSeries -
        2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddEvenSeries *
          twoColorOddOddSeries := by
  linear_combination -twoColorNonIsoSeries_eq_mequate + twoColorNonIsoSeries_eq_mfirst

/-- Second non-squared part identity (`\label{QNOW}` on `main.tex` lines 1047 and 1049). -/
theorem twoColorQNow_second :
    2 * ((twoColorOddEvenSeries - MvPowerSeries.X 1 * twoColorOddOddSeries) *
        (1 - MvPowerSeries.X 1)⁻¹) =
      2 * twoColorOddOddSeries -
        2 * twoColorEvenEvenSeries * twoColorEvenOddSeries -
        2 * MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries := by
  linear_combination -twoColorNonIsoSeries_eq_mequate + twoColorNonIsoSeries_eq_msecond

/-- Cleared `(1 - y)` form of the first `\label{QNOW}` identity (`main.tex` lines 1047–1048). -/
theorem one_sub_X1_mul_twoColorQNow_first :
    2 * (twoColorOddEvenSeries - MvPowerSeries.X 1 * twoColorOddOddSeries) =
      (1 - MvPowerSeries.X 1) *
        (2 * twoColorOddEvenSeries -
          2 * MvPowerSeries.X 1 * twoColorEvenEvenSeries * twoColorEvenOddSeries -
          2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorOddEvenSeries *
            twoColorOddOddSeries) := by
  linear_combination 2 * MvPowerSeries.X 1 * twoColorOddEven_sub_oddOdd_eq

/-- Cleared `(1 - y)` form of the second `\label{QNOW}` identity (`main.tex` lines 1047 and
1049). -/
theorem one_sub_X1_mul_twoColorQNow_second :
    2 * (twoColorOddEvenSeries - MvPowerSeries.X 1 * twoColorOddOddSeries) =
      (1 - MvPowerSeries.X 1) *
        (2 * twoColorOddOddSeries -
          2 * twoColorEvenEvenSeries * twoColorEvenOddSeries -
          2 * MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries) := by
  linear_combination 2 * twoColorOddEven_sub_oddOdd_eq

/-- Cross-term quotient identity `2 (Q - R) (1 - y)⁻¹ = -2 P_0 P_1 - 2 x Q R` (`main.tex` line
1055). -/
theorem twoColorCrossTerm_Q_sub_R :
    2 * ((twoColorOddEvenSeries - twoColorOddOddSeries) * (1 - MvPowerSeries.X 1)⁻¹) =
      -2 * twoColorEvenEvenSeries * twoColorEvenOddSeries -
        2 * MvPowerSeries.X 0 * twoColorOddEvenSeries * twoColorOddOddSeries := by
  rw [oddEven_sub_oddOdd_mul_inv_one_sub_X1]
  ring

private lemma subst_one_fin2 (a : Fin 2 → MvPowerSeries (Fin 2) ℚ) :
    MvPowerSeries.subst a (1 : MvPowerSeries (Fin 2) ℚ) = 1 := by
  rw [show (1 : MvPowerSeries (Fin 2) ℚ) = MvPowerSeries.C 1 from (map_one MvPowerSeries.C).symm,
    MvPowerSeries.subst_C, map_one]

/-- Cross-term identity at `(x^2, y^2)` (`main.tex` lines 1061–1062). -/
theorem twoColorCrossTerm_subst_Q_sub_R :
    2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) *
        ((twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] -
            twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) *
          (1 - MvPowerSeries.X 1 ^ 2)⁻¹) =
      -2 * MvPowerSeries.X 1 *
          twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
          twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] -
        2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 *
          twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
          twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] := by
  have h22 := hasSubst_X_pow_pair two_ne_zero two_ne_zero
  have hs := congrArg
    (MvPowerSeries.subst
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2])
    twoColorOddEven_sub_oddOdd_eq
  simp only [MvPowerSeries.subst_sub h22, MvPowerSeries.subst_mul h22, MvPowerSeries.subst_add h22,
    MvPowerSeries.subst_X h22, subst_one_fin2, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  have hq :
      (twoColorOddEvenSeries.subst
          ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2] -
        twoColorOddOddSeries.subst
          ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2]) *
        (1 - MvPowerSeries.X 1 ^ 2)⁻¹ =
      -(twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
          twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
        MvPowerSeries.X 0 ^ 2 *
          twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
          twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) := by
    rw [eq_comm, MvPowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_one_sub_X1_sq_ne_zero]
    linear_combination -hs
  rw [hq]
  ring

/-- First cross-term subtraction identity `P_1(x, y) - P_0(x, y) = (1 - y) (x P_1 Q + x P_0 R) - 1`
(`main.tex` line 1068, from `\label{EQP0B}` and `\label{EQP1B}`). -/
theorem twoColorEvenOdd_sub_evenEven_eq :
    twoColorEvenOddSeries - twoColorEvenEvenSeries =
      (1 - MvPowerSeries.X 1) *
          (MvPowerSeries.X 0 * twoColorEvenOddSeries * twoColorOddEvenSeries +
            MvPowerSeries.X 0 * twoColorEvenEvenSeries * twoColorOddOddSeries) -
        1 := by
  linear_combination twoColorEvenOddSeries_eq - twoColorEvenEvenSeries_eq_simplified

/-- Second cross-term subtraction identity
`P_0(x, y) - y P_1(x, y) = (1 - y) (x P_0 Q + x y P_1 R) + 1` (`main.tex` line 1069, from
`\label{EQP0B}` and `\label{EQP1B}`). -/
theorem twoColorEvenEven_sub_X1_mul_evenOdd_eq :
    twoColorEvenEvenSeries - MvPowerSeries.X 1 * twoColorEvenOddSeries =
      (1 - MvPowerSeries.X 1) *
          (MvPowerSeries.X 0 * twoColorEvenEvenSeries * twoColorOddEvenSeries +
            MvPowerSeries.X 0 * MvPowerSeries.X 1 * twoColorEvenOddSeries * twoColorOddOddSeries) +
        1 := by
  linear_combination
    twoColorEvenEvenSeries_eq_simplified - MvPowerSeries.X 1 * twoColorEvenOddSeries_eq

/-- Cleared form of the first cross-term quotient identity (`main.tex` line 1073). -/
theorem twoColorCrossTerm_first_cleared :
    twoColorEvenOddSeries - twoColorEvenEvenSeries + 1 =
      MvPowerSeries.X 0 * (1 - MvPowerSeries.X 1) *
        (twoColorEvenOddSeries * twoColorOddEvenSeries +
          twoColorEvenEvenSeries * twoColorOddOddSeries) := by
  linear_combination twoColorEvenOdd_sub_evenEven_eq

/-- Cleared form of the second cross-term quotient identity (`main.tex` line 1074). -/
theorem twoColorCrossTerm_second_cleared :
    twoColorEvenEvenSeries - MvPowerSeries.X 1 * twoColorEvenOddSeries - 1 =
      MvPowerSeries.X 0 * (1 - MvPowerSeries.X 1) *
        (twoColorEvenEvenSeries * twoColorOddEvenSeries +
          MvPowerSeries.X 1 * twoColorEvenOddSeries * twoColorOddOddSeries) := by
  linear_combination twoColorEvenEven_sub_X1_mul_evenOdd_eq

/-- Cleared `(x^2, y^2)`-substituted first cross-term identity (`main.tex` lines 1080–1081). -/
theorem twoColorCrossTerm_subst_first_cleared :
    2 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) * MvPowerSeries.X 1 *
        (twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] -
          twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] + 1) =
      MvPowerSeries.X 0 ^ 2 * (1 - MvPowerSeries.X 1 ^ 2) *
        (2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
            twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
            twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
          2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
            twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
            twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) := by
  have h22 := hasSubst_X_pow_pair two_ne_zero two_ne_zero
  have hs := congrArg
    (MvPowerSeries.subst
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2])
    twoColorCrossTerm_first_cleared
  simp only [MvPowerSeries.subst_add h22, MvPowerSeries.subst_sub h22, MvPowerSeries.subst_mul h22,
    MvPowerSeries.subst_X h22, subst_one_fin2, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  linear_combination 2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * hs

/-- Cleared `(x^2, y^2)`-substituted second cross-term identity (`main.tex` lines 1082–1083). -/
theorem twoColorCrossTerm_subst_second_cleared :
    2 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) *
        (twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] -
          MvPowerSeries.X 1 ^ 2 *
            twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] - 1) =
      MvPowerSeries.X 0 ^ 2 * (1 - MvPowerSeries.X 1 ^ 2) *
        (2 * MvPowerSeries.X 0 *
            twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
            twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
          2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 *
            twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] *
            twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) := by
  have h22 := hasSubst_X_pow_pair two_ne_zero two_ne_zero
  have hs := congrArg
    (MvPowerSeries.subst
      ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2])
    twoColorCrossTerm_second_cleared
  simp only [MvPowerSeries.subst_add h22, MvPowerSeries.subst_sub h22, MvPowerSeries.subst_mul h22,
    MvPowerSeries.subst_X h22, subst_one_fin2, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  linear_combination 2 * MvPowerSeries.X 0 * hs

/-- Substituted cross-term elimination step for `x^2 (1 - y^2) (M(x, y)^2 + M(x^2, y^2))`
(`main.tex` lines 1097–1100). -/
theorem X0_sq_mul_one_sub_X1_sq_mul_sq_add_subst_eq_split :
    MvPowerSeries.X 0 ^ 2 * (1 - MvPowerSeries.X 1 ^ 2) *
        (twoColorNonIsoSeries ^ 2 +
          twoColorNonIsoSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) =
      2 * MvPowerSeries.X 0 *
          (-1 + twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
            MvPowerSeries.X 1 *
              twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
            MvPowerSeries.X 0 *
              twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
            MvPowerSeries.X 0 * MvPowerSeries.X 1 *
              twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) -
        2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
          (-1 + twoColorEvenEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
            MvPowerSeries.X 1 *
              twoColorEvenOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
            MvPowerSeries.X 0 *
              twoColorOddEvenSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2] +
            MvPowerSeries.X 0 * MvPowerSeries.X 1 *
              twoColorOddOddSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) := by
  have h22 := hasSubst_X_pow_pair two_ne_zero two_ne_zero
  have h2 : (2 : MvPowerSeries (Fin 2) ℚ) = MvPowerSeries.C 2 := (map_ofNat MvPowerSeries.C 2).symm
  let S : Fin 2 → MvPowerSeries (Fin 2) ℚ := ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]
  have hM12 := congrArg (MvPowerSeries.subst S) one_sub_X1_mul_twoColorNonIsoSeries_eq
  have hQR := congrArg (MvPowerSeries.subst S) twoColorOddEven_sub_oddOdd_eq
  have hC1 := congrArg (MvPowerSeries.subst S) twoColorCrossTerm_first_cleared
  have hC2 := congrArg (MvPowerSeries.subst S) twoColorCrossTerm_second_cleared
  dsimp only [S] at hM12 hQR hC1 hC2
  simp only [MvPowerSeries.subst_add h22, MvPowerSeries.subst_sub h22, MvPowerSeries.subst_mul h22,
    MvPowerSeries.subst_pow h22, MvPowerSeries.subst_X h22, subst_one_fin2, h2,
    MvPowerSeries.subst_C, Matrix.cons_val_zero, Matrix.cons_val_one] at hM12 hQR hC1 hC2
  simp only [← h2] at hM12
  linear_combination
    MvPowerSeries.X 0 ^ 2 * (1 - MvPowerSeries.X 1 ^ 2) * twoColorNonIsoSeries_sq_eq_split +
      MvPowerSeries.X 0 ^ 2 * hM12 +
      2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 * hQR -
      2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * hC1 -
      2 * MvPowerSeries.X 0 * hC2

/-- Elimination identity `x^2 (1 - y^2) (M(x, y)^2 + M(x^2, y^2)) = 2 x (1 - y) (M(x, y) - 1)`
(`main.tex` line 1103). -/
theorem X0_sq_mul_one_sub_X1_sq_mul_sq_add_subst_eq :
    MvPowerSeries.X 0 ^ 2 * (1 - MvPowerSeries.X 1 ^ 2) *
        (twoColorNonIsoSeries ^ 2 +
          twoColorNonIsoSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) =
      2 * MvPowerSeries.X 0 * (1 - MvPowerSeries.X 1) * (twoColorNonIsoSeries - 1) := by
  linear_combination
    X0_sq_mul_one_sub_X1_sq_mul_sq_add_subst_eq_split -
      2 * MvPowerSeries.X 0 * (1 - MvPowerSeries.X 1) * twoColorNonIsoSeries_eq_split

/-- Cancelled elimination identity `x (1 + y) (M(x, y)^2 + M(x^2, y^2)) = 2 (M(x, y) - 1)`
(`main.tex` line 1107). -/
theorem X0_mul_one_add_X1_mul_sq_add_subst_eq :
    MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) *
        (twoColorNonIsoSeries ^ 2 +
          twoColorNonIsoSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) =
      2 * (twoColorNonIsoSeries - 1) := by
  have hfac :
      MvPowerSeries.X 0 *
        ((1 - MvPowerSeries.X 1) *
          (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) *
              (twoColorNonIsoSeries ^ 2 +
                twoColorNonIsoSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]) -
            2 * (twoColorNonIsoSeries - 1))) = 0 := by
    linear_combination X0_sq_mul_one_sub_X1_sq_mul_sq_add_subst_eq
  have h1 := (mul_eq_zero.mp hfac).resolve_left (X_ne_zero_fin2 0)
  have hne : (1 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by
    intro hz
    exact constantCoeff_one_sub_X1_ne_zero (by rw [hz, map_zero])
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hne)

end AlgebraicElimination

/-! ### Main Bivariate Functional Equation `\label{GEN2}`, Uniqueness, and `y = 0` Specialization
(`main.tex` lines 1114–1121) -/

section MainFunctionalEquation

/-- Main bivariate generating-function functional equation
`M(x, y) = x (1 + y) ((M(x, y)^2 + M(x^2, y^2)) / 2) + 1` (`\label{GEN2}` on `main.tex` line
1114). -/
theorem twoColorNonIsoSeries_functional_eq :
    twoColorNonIsoSeries =
      MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) *
          ((1 / 2 : ℚ) •
            (twoColorNonIsoSeries ^ 2 +
              twoColorNonIsoSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2])) +
        1 := by
  refine eq_of_two_mul_eq ?_
  have h := X0_mul_one_add_X1_mul_sq_add_subst_eq
  have h2 :
      2 * (MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) *
          ((1 / 2 : ℚ) •
            (twoColorNonIsoSeries ^ 2 +
              twoColorNonIsoSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2])) + 1) =
        MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) *
          (2 * ((1 / 2 : ℚ) •
            (twoColorNonIsoSeries ^ 2 +
              twoColorNonIsoSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2]))) +
          2 := by
    ring
  rw [h2, two_mul_smul_half, h]
  ring

/-- Uniqueness of formal power series solutions `F : MvPowerSeries (Fin 2) ℚ` to `\label{GEN2}`. -/
theorem twoColorNonIsoSeries_unique {F : MvPowerSeries (Fin 2) ℚ}
    (hF :
      F =
        MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) *
            ((1 / 2 : ℚ) •
              (F ^ 2 + F.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2])) +
          1) :
    F = twoColorNonIsoSeries := by
  have hall : ∀ n k,
      MvPowerSeries.coeff (twoColorBideg n k) F =
        MvPowerSeries.coeff (twoColorBideg n k) twoColorNonIsoSeries := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k
      cases n with
      | zero =>
        have h1 := congrArg (MvPowerSeries.coeff (twoColorBideg 0 k)) hF
        have h2 := congrArg (MvPowerSeries.coeff (twoColorBideg 0 k))
          twoColorNonIsoSeries_functional_eq
        simp only [map_add, mul_assoc, coeff_X0_mul_bideg, twoColorBideg_zero, ↓reduceIte,
          zero_add] at h1 h2
        rw [h1, h2]
      | succ n =>
        have h1 := congrArg (MvPowerSeries.coeff (twoColorBideg (n + 1) k)) hF
        have h2 := congrArg (MvPowerSeries.coeff (twoColorBideg (n + 1) k))
          twoColorNonIsoSeries_functional_eq
        simp only [map_add, mul_assoc, coeff_X0_mul_bideg, twoColorBideg_zero, twoColorBideg_one,
          Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
        rw [h1, h2]
        congr 1
        have hstep : ∀ c,
            MvPowerSeries.coeff (twoColorBideg n c)
                ((1 / 2 : ℚ) •
                  (F ^ 2 + F.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2])) =
              MvPowerSeries.coeff (twoColorBideg n c)
                ((1 / 2 : ℚ) •
                  (twoColorNonIsoSeries ^ 2 +
                    twoColorNonIsoSeries.subst
                      ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2])) := by
          intro c
          rw [pow_two F, pow_two twoColorNonIsoSeries]
          simp only [MvPowerSeries.coeff_smul, map_add, coeff_mul_twoColorBideg,
            coeff_subst_X_pow_pair two_ne_zero two_ne_zero, twoColorBideg_zero, twoColorBideg_one]
          congr 1
          congr 1
          · refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            have hl' : l < n + 1 := Finset.mem_range.mp hl
            rw [ih l hl' m, ih (n - l) (by omega) (c - m)]
          · split_ifs with hdiv
            · rw [ih (n / 2) (by omega) (c / 2)]
            · rfl
        simp only [add_mul, one_mul, map_add, coeff_X1_mul_bideg, twoColorBideg_zero,
          twoColorBideg_one]
        rw [hstep k]
        split_ifs
        · rfl
        · rw [hstep (k - 1)]
  ext d
  rw [eq_twoColorBideg d]
  exact hall (d 0) (d 1)

/-- Specialization of `\label{GEN2}` to `y = 0` in `MvPowerSeries (Fin 2) ℚ`:
`M(x, 0) = x ((M(x, 0)^2 + M(x^2, 0)) / 2) + 1` (`main.tex` line 1120). -/
theorem twoColorNonIsoSeries_subst_X0_zero_functional_eq :
    twoColorNonIsoSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)] =
      MvPowerSeries.X 0 *
          ((1 / 2 : ℚ) •
            ((twoColorNonIsoSeries.subst ![MvPowerSeries.X 0, 0]) ^ 2 +
              twoColorNonIsoSeries.subst ![MvPowerSeries.X 0 ^ 2, 0])) +
        1 := by
  have hz := MvPowerSeries.HasSubst.X_zero (R := ℚ) (i := (0 : Fin 2))
  have h22 := hasSubst_X_pow_pair two_ne_zero two_ne_zero
  have hs := congrArg
    (MvPowerSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)])
    twoColorNonIsoSeries_functional_eq
  have hcomp :
      (fun s ↦
          MvPowerSeries.subst ![MvPowerSeries.X 0, (0 : MvPowerSeries (Fin 2) ℚ)]
            (![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2, MvPowerSeries.X 1 ^ 2] s)) =
        ![MvPowerSeries.X 0 ^ 2, (0 : MvPowerSeries (Fin 2) ℚ)] := by
    ext s
    fin_cases s <;> simp [MvPowerSeries.subst_pow hz, MvPowerSeries.subst_X hz]
  simp only [MvPowerSeries.subst_add hz, MvPowerSeries.subst_mul hz, MvPowerSeries.subst_pow hz,
    MvPowerSeries.subst_smul hz, MvPowerSeries.subst_X hz, subst_one_fin2,
    MvPowerSeries.subst_comp_subst_apply h22 hz, hcomp, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_zero, mul_one] at hs
  exact hs

/-- Specialization of `\label{GEN2}` to `y = 0` in `PowerSeries ℚ`:
`M(x, 0) = x ((M(x, 0)^2 + M(x^2, 0)) / 2) + 1`, recovering Etherington's functional equation
`\label{GFE}` (`main.tex` lines 1117–1121). -/
theorem twoColorNonIsoSeries_subst_zero_functional_eq :
    twoColorNonIsoSeries.subst ![PowerSeries.X, (0 : PowerSeries ℚ)] =
      PowerSeries.X *
          ((1 / 2 : ℚ) •
            ((twoColorNonIsoSeries.subst ![PowerSeries.X, (0 : PowerSeries ℚ)]) ^ 2 +
              PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℚ)
                (twoColorNonIsoSeries.subst
                  (![PowerSeries.X, (0 : PowerSeries ℚ)] : Fin 2 → PowerSeries ℚ)))) +
        1 := by
  rw [twoColorNonIsoSeries_subst_zero]
  have h := nonIsoBinaryTreeSeries_functional_eq
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  simp only [map_add, smul_mul_assoc, mul_smul_comm, PowerSeries.coeff_smul] at hn ⊢
  rw [hn]
  ring

end MainFunctionalEquation

end Papers.arxiv_2503_02663
