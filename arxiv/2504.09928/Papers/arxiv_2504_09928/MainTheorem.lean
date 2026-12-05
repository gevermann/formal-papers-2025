module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Obradovic, N. Tuneski, "On the
   difference of the two initial logarithmic coefficients for Bazilevic class of univalent
   functions", arXiv:2504.09928, https://arxiv.org/abs/2504.09928v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import Papers.arxiv_2504_09928.Defs
public import Papers.arxiv_2504_09928.Extremals
public import Papers.arxiv_2504_09928.TheoremA

/-!
# Sharp Bounds on $|\gamma_2| - |\gamma_1|$ for the Bazilevic Class

This module establishes the sharp upper and lower bounds on $|\gamma_2(f)| - |\gamma_1(f)|$ for
functions $f$ in the Bazilevic class `IsBazilevic α` ($0 < \alpha$) on the open unit disc
`Metric.ball (0 : ℂ) 1`:
$$-\frac{1}{\sqrt{(\alpha + 1)^2 + 1}} \le |\gamma_2(f)| - |\gamma_1(f)| \le \frac{1}{\alpha + 2},$$
proves sharpness of both bounds for every $\alpha > 0$ via the integral realizations
`upperExtremalF` and `lowerExtremalF`, characterizes the algebraic root constants `alphaOne`,
`alphaTwo`, and `alphaThree` together with the quadratic function `paperPsi` on $[-1, 1]$, and
provides explicit counterexamples refuting the cubic polynomial ansatz `paperLowerPoly` and its
truncated quadratic Carathéodory candidate `paperLowerH2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2504_09928.main_theorem_upper`, `Papers.arxiv_2504_09928.main_theorem_lower`,
  `Papers.arxiv_2504_09928.main_theorem`, `Papers.arxiv_2504_09928.main_theorem_upper_sharp`,
  `Papers.arxiv_2504_09928.main_theorem_lower_sharp`: sharp bounds and extremals for all `0 < α`.
- `Papers.arxiv_2504_09928.alphaOne`, `Papers.arxiv_2504_09928.alphaTwo`,
  `Papers.arxiv_2504_09928.alphaThree`, `Papers.arxiv_2504_09928.alphaOne_alphaTwo_eq_iff`,
  `Papers.arxiv_2504_09928.alphaThree_eq_iff`: algebraic root characterizations.
- `Papers.arxiv_2504_09928.paperPsi`, `Papers.arxiv_2504_09928.paperPsiVertex`,
  `Papers.arxiv_2504_09928.paperPsiVertex_ge_neg_one_iff`,
  `Papers.arxiv_2504_09928.paperPsi_paperPsiVertex`,
  `Papers.arxiv_2504_09928.paperPsi_neg_one_neg_of_le_alphaThree`,
  `Papers.arxiv_2504_09928.paperPsi_nonneg_on_Icc_iff`: quadratic $\psi(\alpha, t)$ analysis.
- `Papers.arxiv_2504_09928.paperLowerPoly`, `Papers.arxiv_2504_09928.paperLowerH2`,
  `Papers.arxiv_2504_09928.not_isBazilevic_paperLowerPoly`,
  `Papers.arxiv_2504_09928.not_isBazilevic_paperLowerPoly_of_mem_Icc`,
  `Papers.arxiv_2504_09928.bazilevicTransform_paperLowerPoly_two_ne_paperLowerH2`,
  `Papers.arxiv_2504_09928.one_third_mem_Icc`,
  `Papers.arxiv_2504_09928.not_isNormalizedCaratheodory_paperLowerH2_one_third`.

## Source correspondence

Anchored to `arXiv:2504.09928v1` (`main.tex`, lines 120–258):
- Theorem 1 (`main.tex`, lines 120–125), upper bound (`\label{eq5}`–`\label{eq7}`, lines 128–181),
  and lower bound (`\label{eq8}`, lines 186–227): `main_theorem_upper`, `main_theorem_lower`,
  `main_theorem`, `main_theorem_upper_sharp`.
- Root constants and quadratic $\psi(t)$ analysis (`main.tex`, lines 123–125 and 240–258):
  `alphaOne`, `alphaTwo`, `alphaThree`, `paperPsi`, `paperPsiVertex`,
  `paperPsi_nonneg_on_Icc_iff`.

## Formalization Notes

See `README.md#formalization-notes` for three formalization notes on the lower-bound sharpness
argument in `arXiv:2504.09928v1` (`main.tex`, lines 123–125 and 231–258): (1) `paperLowerPoly α θ`
omits degree-$\ge 3$ terms in $(f(z)/z)^{\alpha - 1} f'(z)$ and has an interior critical point in
the unit disc for $0 < \alpha < \sqrt{5} - 1$; (2) line 240 omits the factor $b_2^2$ on
$-\alpha(\alpha + 2)/2$ in $\psi(t)$, and `paperLowerH2 (1 / 3) 0` is not Carathéodory despite
$1/3 \in [\alpha_1, \alpha_2]$; (3) via `lowerExtremalF α 0`, the lower bound is sharp for all
$\alpha > 0$ (`main_theorem_lower_sharp`).
-/

public section

namespace Papers.arxiv_2504_09928

open Complex Metric Set Filter Topology

/-! ### Sharp upper and lower bounds on `‖logCoeff f 2‖ - ‖logCoeff f 1‖` -/

section MainBounds

/-- Upper bound on the difference of the first two logarithmic coefficients in `IsBazilevic α`
for `0 < α`: `‖logCoeff f 2‖ - ‖logCoeff f 1‖ ≤ 1 / (α + 2)`. -/
theorem main_theorem_upper {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ≤ 1 / (α + 2) := by
  let a₂ : ℂ := iteratedDeriv 2 f 0 / 2
  let a₃ : ℂ := iteratedDeriv 3 f 0 / 6
  have hα2 : α + 2 ≠ 0 := by linarith
  have hα2C : ((α + 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα2
  have hγ1 : ‖logCoeff f 1‖ = ‖a₂‖ / 2 := by
    rw [hf.isNormalizedAnalytic.logCoeff_one, norm_div, Complex.norm_ofNat]
  have hγ2 : ‖logCoeff f 2‖ = ‖2 * a₃ - a₂ ^ 2‖ / 4 := by
    rw [hf.isNormalizedAnalytic.logCoeff_two, norm_div, Complex.norm_ofNat]
  have hdecomp : 2 * a₃ - a₂ ^ 2 =
      2 * (a₃ - (((α + 3) / (2 * (α + 2)) : ℝ) : ℂ) * a₂ ^ 2) +
        ((1 / (α + 2) : ℝ) : ℂ) * a₂ ^ 2 := by
    push_cast at hα2C ⊢; field_simp [hα2C]; ring
  have htri : ‖2 * a₃ - a₂ ^ 2‖ ≤
      2 * ‖a₃ - (((α + 3) / (2 * (α + 2)) : ℝ) : ℂ) * a₂ ^ 2‖ +
        (1 / (α + 2)) * ‖a₂‖ ^ 2 := by
    rw [hdecomp]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_ofNat, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hsch := hf.norm_a3_sub_coeff_a2_sq_le hα
  have hcomb : 2 * (2 / (α + 2) - (α + 1) ^ 2 / (2 * (α + 2)) * ‖a₂‖ ^ 2) +
      (1 / (α + 2)) * ‖a₂‖ ^ 2 = 4 / (α + 2) - α * ‖a₂‖ ^ 2 := by field_simp [hα2]; ring
  rw [hγ1, hγ2]
  have h4 : ‖2 * a₃ - a₂ ^ 2‖ ≤ 4 / (α + 2) - α * ‖a₂‖ ^ 2 := by linarith [htri, hsch, hcomb]
  have hnonneg : 0 ≤ (α / 4) * ‖a₂‖ ^ 2 + ‖a₂‖ / 2 := by positivity
  linarith [show (4 / (α + 2) - α * ‖a₂‖ ^ 2) / 4 = 1 / (α + 2) - (α / 4) * ‖a₂‖ ^ 2 by ring]

/-- Lower bound on the difference of the first two logarithmic coefficients in `IsBazilevic α`
for `0 < α`: `-1 / Real.sqrt ((α + 1) ^ 2 + 1) ≤ ‖logCoeff f 2‖ - ‖logCoeff f 1‖`. -/
theorem main_theorem_lower {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    -1 / Real.sqrt ((α + 1) ^ 2 + 1) ≤ ‖logCoeff f 2‖ - ‖logCoeff f 1‖ := by
  let a₂ : ℂ := iteratedDeriv 2 f 0 / 2
  let a₃ : ℂ := iteratedDeriv 3 f 0 / 6
  let R : ℝ := Real.sqrt ((α + 1) ^ 2 + 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = (α + 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hα2_pos : 0 < α + 2 := by linarith
  have hα2 : α + 2 ≠ 0 := hα2_pos.ne'
  have hα2C : ((α + 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα2
  have hγ1 : ‖logCoeff f 1‖ = ‖a₂‖ / 2 := by
    rw [hf.isNormalizedAnalytic.logCoeff_one, norm_div, Complex.norm_ofNat]
  have hγ2 : ‖logCoeff f 2‖ = ‖a₃ - a₂ ^ 2 / 2‖ / 2 := by
    rw [hf.isNormalizedAnalytic.logCoeff_two,
      show (2 * a₃ - a₂ ^ 2) / 4 = (a₃ - a₂ ^ 2 / 2) / 2 by ring,
      norm_div, Complex.norm_ofNat]
  suffices hmain : ‖a₂‖ - 2 / R ≤ ‖a₃ - a₂ ^ 2 / 2‖ by
    rw [hγ1, hγ2]
    change -1 / R ≤ ‖a₃ - a₂ ^ 2 / 2‖ / 2 - ‖a₂‖ / 2
    have hdiv : -1 / R = -(2 / R) / 2 := by ring
    linarith
  by_cases hlt : ‖a₂‖ < 2 / R
  · linarith [norm_nonneg (a₃ - a₂ ^ 2 / 2)]
  · have hge : 2 / R ≤ ‖a₂‖ := not_lt.mp hlt
    have hdecomp : a₃ - a₂ ^ 2 / 2 =
        ((1 / (2 * (α + 2)) : ℝ) : ℂ) * a₂ ^ 2 -
          ((((α + 3) / (2 * (α + 2)) : ℝ) : ℂ) * a₂ ^ 2 - a₃) := by
      push_cast at hα2C ⊢
      field_simp [hα2C]
      ring
    have hrev : (1 / (2 * (α + 2))) * ‖a₂‖ ^ 2 -
        ‖a₃ - (((α + 3) / (2 * (α + 2)) : ℝ) : ℂ) * a₂ ^ 2‖ ≤ ‖a₃ - a₂ ^ 2 / 2‖ := by
      rw [hdecomp]
      have hsub := norm_sub_norm_le (((1 / (2 * (α + 2)) : ℝ) : ℂ) * a₂ ^ 2)
        ((((α + 3) / (2 * (α + 2)) : ℝ) : ℂ) * a₂ ^ 2 - a₃)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_sub_rev] at hsub
      exact hsub
    have hsch : ‖a₃ - (((α + 3) / (2 * (α + 2)) : ℝ) : ℂ) * a₂ ^ 2‖ ≤
        2 / (α + 2) - (α + 1) ^ 2 / (2 * (α + 2)) * ‖a₂‖ ^ 2 :=
      hf.norm_a3_sub_coeff_a2_sq_le hα
    have hquad : R ^ 2 / (2 * (α + 2)) * ‖a₂‖ ^ 2 - 2 / (α + 2) ≤ ‖a₃ - a₂ ^ 2 / 2‖ := by
      have halg : (1 / (2 * (α + 2))) * ‖a₂‖ ^ 2 -
          (2 / (α + 2) - (α + 1) ^ 2 / (2 * (α + 2)) * ‖a₂‖ ^ 2) =
          R ^ 2 / (2 * (α + 2)) * ‖a₂‖ ^ 2 - 2 / (α + 2) := by
        rw [hR_sq]
        field_simp [hα2]
        ring
      linarith
    have hfac : R ^ 2 / (2 * (α + 2)) * ‖a₂‖ ^ 2 - 2 / (α + 2) - (‖a₂‖ - 2 / R) =
        (‖a₂‖ - 2 / R) * (R ^ 2 / (2 * (α + 2)) * (‖a₂‖ + 2 / R) - 1) := by
      field_simp [hR_pos.ne', hα2]
      ring
    have hR_gt : α + 1 < R := by
      nlinarith [hR_sq, hR_pos]
    have hfac2_pos : 0 < R ^ 2 / (2 * (α + 2)) * (‖a₂‖ + 2 / R) - 1 := by
      have hsum : 4 / R ≤ ‖a₂‖ + 2 / R := by
        rw [show (4 : ℝ) / R = 2 / R + 2 / R by ring]
        linarith
      have hmul : R ^ 2 / (2 * (α + 2)) * (4 / R) ≤
          R ^ 2 / (2 * (α + 2)) * (‖a₂‖ + 2 / R) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      have hsimp : R ^ 2 / (2 * (α + 2)) * (4 / R) = 2 * R / (α + 2) := by
        field_simp [hR_pos.ne', hα2]
        ring
      have hgt1 : 1 < 2 * R / (α + 2) := by
        rw [one_lt_div hα2_pos]
        linarith
      linarith
    have hprod_nonneg :
        0 ≤ (‖a₂‖ - 2 / R) * (R ^ 2 / (2 * (α + 2)) * (‖a₂‖ + 2 / R) - 1) :=
      mul_nonneg (by linarith) hfac2_pos.le
    linarith

/-- Sharp two-sided bounds on `‖logCoeff f 2‖ - ‖logCoeff f 1‖` in `IsBazilevic α` (`0 < α`). -/
theorem main_theorem {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    -1 / Real.sqrt ((α + 1) ^ 2 + 1) ≤ ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ∧
      ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ≤ 1 / (α + 2) :=
  ⟨main_theorem_lower hα hf, main_theorem_upper hα hf⟩

end MainBounds

/-! ### Sharpness for all `α > 0` and root characterizations -/

section SharpnessAndRoots

/-- Sharpness of the upper bound `1 / (α + 2)` in `IsBazilevic α` for every `α > 0`. -/
theorem main_theorem_upper_sharp {α : ℝ} (hα : 0 < α) :
    ∃ f : ℂ → ℂ, IsBazilevic α f ∧ ‖logCoeff f 2‖ - ‖logCoeff f 1‖ = 1 / (α + 2) := by
  refine ⟨upperExtremalF α, isBazilevic_upperExtremalF hα, ?_⟩
  rw [logCoeff_upperExtremalF_one hα, logCoeff_upperExtremalF_two hα, norm_zero, sub_zero,
    norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Sharpness of the lower bound `-1 / Real.sqrt ((α + 1) ^ 2 + 1)` in `IsBazilevic α` for every
`α > 0`, realized via the rational Carathéodory extremal `lowerExtremalF α 0`. -/
theorem main_theorem_lower_sharp {α : ℝ} (hα : 0 < α) :
    ∃ f : ℂ → ℂ, IsBazilevic α f ∧
      ‖logCoeff f 2‖ - ‖logCoeff f 1‖ = -1 / Real.sqrt ((α + 1) ^ 2 + 1) := by
  refine ⟨lowerExtremalF α 0, isBazilevic_lowerExtremalF hα 0, ?_⟩
  rw [logCoeff_lowerExtremalF_two hα 0, norm_logCoeff_lowerExtremalF_one hα 0, norm_zero]
  ring

/-- Smaller positive root `α₁ = (√6 - 2) / 2` of `2 α⁴ + 8 α³ + 5 α² - 6 α + 1 = 0`. -/
noncomputable def alphaOne : ℝ := (Real.sqrt 6 - 2) / 2

/-- Definitional formula for `alphaOne`. -/
theorem alphaOne_def : alphaOne = (Real.sqrt 6 - 2) / 2 := by rw [alphaOne]

/-- Evaluation formula for `alphaOne`. -/
@[simp, grind =]
theorem alphaOne_apply : alphaOne = (Real.sqrt 6 - 2) / 2 := by rw [alphaOne]

/-- Larger positive root `α₂ = √2 - 1` of `2 α⁴ + 8 α³ + 5 α² - 6 α + 1 = 0`. -/
noncomputable def alphaTwo : ℝ := Real.sqrt 2 - 1

/-- Definitional formula for `alphaTwo`. -/
theorem alphaTwo_def : alphaTwo = Real.sqrt 2 - 1 := by rw [alphaTwo]

/-- Evaluation formula for `alphaTwo`. -/
@[simp, grind =]
theorem alphaTwo_apply : alphaTwo = Real.sqrt 2 - 1 := by rw [alphaTwo]

/-- Positive root `α₃ = √((√129 + 33) / 30) - 1` of `15 α⁴ + 60 α³ + 57 α² - 6 α - 2 = 0`. -/
noncomputable def alphaThree : ℝ := Real.sqrt ((Real.sqrt 129 + 33) / 30) - 1

/-- Definitional formula for `alphaThree`. -/
theorem alphaThree_def : alphaThree = Real.sqrt ((Real.sqrt 129 + 33) / 30) - 1 := by
  rw [alphaThree]

/-- Evaluation formula for `alphaThree`. -/
@[simp, grind =]
theorem alphaThree_apply : alphaThree = Real.sqrt ((Real.sqrt 129 + 33) / 30) - 1 := by
  rw [alphaThree]

/-- Strict positivity of `alphaOne`. -/
theorem alphaOne_pos : 0 < alphaOne := by
  rw [alphaOne_apply]
  have hlt : 2 < Real.sqrt 6 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 6) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  linarith

/-- Strict positivity of `alphaTwo`. -/
theorem alphaTwo_pos : 0 < alphaTwo := by
  rw [alphaTwo_apply]
  have hlt : 1 < Real.sqrt 2 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  linarith

/-- Strict positivity of `alphaThree`. -/
theorem alphaThree_pos : 0 < alphaThree := by
  rw [alphaThree_apply]
  have hge : 0 ≤ Real.sqrt 129 := Real.sqrt_nonneg 129
  have hlt : 1 < Real.sqrt ((Real.sqrt 129 + 33) / 30) :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by positivity)]; linarith)
  linarith

/-- Strict ordering `alphaThree < alphaOne`. -/
theorem alphaThree_lt_alphaOne : alphaThree < alphaOne := by
  rw [alphaThree_apply, alphaOne_apply]
  have h129 : Real.sqrt 129 < 12 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hlt : Real.sqrt ((Real.sqrt 129 + 33) / 30) < Real.sqrt 6 / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
      rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by norm_num)]; linarith)
  linarith

/-- Strict ordering `alphaOne < alphaTwo`. -/
theorem alphaOne_lt_alphaTwo : alphaOne < alphaTwo := by
  rw [alphaOne_apply, alphaTwo_apply]
  have hlt : Real.sqrt 6 / 2 < Real.sqrt 2 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
  linarith

private lemma quartic_one_two_eq (α : ℝ) :
    2 * α ^ 4 + 8 * α ^ 3 + 5 * α ^ 2 - 6 * α + 1 =
      2 * (α + alphaOne + 2) * (α + alphaTwo + 2) * ((α - alphaOne) * (α - alphaTwo)) := by
  have hfac : 2 * α ^ 4 + 8 * α ^ 3 + 5 * α ^ 2 - 6 * α + 1 =
      (2 * α ^ 2 + 4 * α - 1) * (α ^ 2 + 2 * α - 1) := by ring
  have hfac1 : 2 * α ^ 2 + 4 * α - 1 = 2 * (α - alphaOne) * (α + alphaOne + 2) := by
    rw [alphaOne_apply]; linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6) / 2
  have hfac2 : α ^ 2 + 2 * α - 1 = (α - alphaTwo) * (α + alphaTwo + 2) := by
    rw [alphaTwo_apply]; linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hfac, hfac1, hfac2]; ring

private lemma alphaThree_add_one_sq : (alphaThree + 1) ^ 2 = (Real.sqrt 129 + 33) / 30 := by
  rw [alphaThree_apply, sub_add_cancel]; exact Real.sq_sqrt (by positivity)

private lemma quartic_three_eq (α : ℝ) :
    15 * (α + 1) ^ 4 - 33 * (α + 1) ^ 2 + 16 =
      15 * ((α + 1) ^ 2 - (alphaThree + 1) ^ 2) *
        ((α + 1) ^ 2 - (33 - Real.sqrt 129) / 30) := by
  rw [alphaThree_add_one_sq]
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 129) / 60

private lemma three_lt_sqrt_129 : (3 : ℝ) < Real.sqrt 129 :=
  lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 129) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Characterization of `alphaOne` and `alphaTwo` as the positive real roots of the quartic
`2 * α ^ 4 + 8 * α ^ 3 + 5 * α ^ 2 - 6 * α + 1 = 0`. -/
theorem alphaOne_alphaTwo_eq_iff {α : ℝ} :
    0 < α ∧ 2 * α ^ 4 + 8 * α ^ 3 + 5 * α ^ 2 - 6 * α + 1 = 0 ↔
      α = alphaOne ∨ α = alphaTwo := by
  rw [quartic_one_two_eq]
  constructor
  · rintro ⟨hα, hzero⟩
    have hpos : 0 < 2 * (α + alphaOne + 2) * (α + alphaTwo + 2) := by
      have := alphaOne_pos; have := alphaTwo_pos; positivity
    rcases mul_eq_zero.mp hzero with hleft | hprod
    · linarith
    · exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (rfl | rfl)
    · exact ⟨alphaOne_pos, by ring⟩
    · exact ⟨alphaTwo_pos, by ring⟩

/-- Characterization of `alphaThree` as the unique positive real root of the quartic
`15 * α ^ 4 + 60 * α ^ 3 + 57 * α ^ 2 - 6 * α - 2 = 0`. -/
theorem alphaThree_eq_iff {α : ℝ} :
    0 < α ∧ 15 * α ^ 4 + 60 * α ^ 3 + 57 * α ^ 2 - 6 * α - 2 = 0 ↔
      α = alphaThree := by
  rw [show 15 * α ^ 4 + 60 * α ^ 3 + 57 * α ^ 2 - 6 * α - 2 =
    15 * (α + 1) ^ 4 - 33 * (α + 1) ^ 2 + 16 by ring, quartic_three_eq]
  constructor
  · rintro ⟨hα, hzero⟩
    have hsec : 0 < (α + 1) ^ 2 - (33 - Real.sqrt 129) / 30 := by
      have hu1 : 1 < (α + 1) ^ 2 := by nlinarith
      linarith [three_lt_sqrt_129]
    have hfirst : (α + 1) ^ 2 - (alphaThree + 1) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hzero with h15 | hs
      · exact (mul_eq_zero.mp h15).resolve_left (by norm_num)
      · linarith
    rcases mul_eq_zero.mp (show (α - alphaThree) * (α + alphaThree + 2) = 0 by
      linear_combination hfirst) with hsub | hsum
    · exact sub_eq_zero.mp hsub
    · exfalso; linarith [alphaThree_pos]
  · rintro rfl
    exact ⟨alphaThree_pos, by ring⟩

/-- The quadratic function `ψ(α, t)` introduced in the lower-bound analysis for `t ∈ [-1, 1]`,
with `b₂ = 2 / √((α + 1)² + 1)` and constant term `1 - α(α + 2)/2`. -/
noncomputable def paperPsi (α t : ℝ) : ℝ :=
  α * (α + 2) * (2 / Real.sqrt ((α + 1) ^ 2 + 1)) ^ 2 * t ^ 2 +
    (α + 1) * (2 / Real.sqrt ((α + 1) ^ 2 + 1)) * t + 1 - α * (α + 2) / 2

/-- Definitional formula for `paperPsi` as a function `ℝ → ℝ → ℝ`. -/
theorem paperPsi_def :
    paperPsi = fun α t : ℝ ↦
      α * (α + 2) * (2 / Real.sqrt ((α + 1) ^ 2 + 1)) ^ 2 * t ^ 2 +
        (α + 1) * (2 / Real.sqrt ((α + 1) ^ 2 + 1)) * t + 1 - α * (α + 2) / 2 := by
  funext α t; rw [paperPsi]

/-- Pointwise evaluation formula for `paperPsi`. -/
@[simp, grind =]
theorem paperPsi_apply (α t : ℝ) :
    paperPsi α t =
      α * (α + 2) * (2 / Real.sqrt ((α + 1) ^ 2 + 1)) ^ 2 * t ^ 2 +
        (α + 1) * (2 / Real.sqrt ((α + 1) ^ 2 + 1)) * t + 1 - α * (α + 2) / 2 := by
  rw [paperPsi]

/-- Vertex `t₁(α) = -(((α + 1)² + 1)(α + 1)) / (4 α (α + 2) √((α + 1)² + 1))` of
`t ↦ paperPsi α t`. -/
noncomputable def paperPsiVertex (α : ℝ) : ℝ :=
  -((((α + 1) ^ 2 + 1) * (α + 1)) /
    (4 * α * (α + 2) * Real.sqrt ((α + 1) ^ 2 + 1)))

/-- Definitional formula for `paperPsiVertex` as a function `ℝ → ℝ`. -/
theorem paperPsiVertex_def :
    paperPsiVertex = fun α : ℝ ↦
      -((((α + 1) ^ 2 + 1) * (α + 1)) /
        (4 * α * (α + 2) * Real.sqrt ((α + 1) ^ 2 + 1))) := by
  funext α; rw [paperPsiVertex]

/-- Pointwise evaluation formula for `paperPsiVertex`. -/
@[simp, grind =]
theorem paperPsiVertex_apply (α : ℝ) :
    paperPsiVertex α =
      -((((α + 1) ^ 2 + 1) * (α + 1)) /
        (4 * α * (α + 2) * Real.sqrt ((α + 1) ^ 2 + 1))) := by
  rw [paperPsiVertex]

private lemma paperPsi_eq_vertex_form {α : ℝ} (hα : 0 < α) (t : ℝ) :
    paperPsi α t =
      α * (α + 2) * (4 / ((α + 1) ^ 2 + 1)) * (t - paperPsiVertex α) ^ 2 +
        (-((α + 1) ^ 2 / (4 * α * (α + 2))) - α * (α + 2) / 2 + 1) := by
  set S : ℝ := (α + 1) ^ 2 + 1
  set R : ℝ := Real.sqrt S
  have hS : 0 < S := by positivity
  have hR : 0 < R := Real.sqrt_pos.mpr hS
  have hR2 : R ^ 2 = S := Real.sq_sqrt hS.le
  have hα2 : α + 2 ≠ 0 := by linarith
  rw [paperPsi_apply, paperPsiVertex_apply]
  change α * (α + 2) * (2 / R) ^ 2 * t ^ 2 + (α + 1) * (2 / R) * t + 1 - α * (α + 2) / 2 =
    α * (α + 2) * (4 / S) * (t - -(S * (α + 1) / (4 * α * (α + 2) * R))) ^ 2 +
      (-((α + 1) ^ 2 / (4 * α * (α + 2))) - α * (α + 2) / 2 + 1)
  have h1 : (2 / R) ^ 2 = 4 / S := by rw [div_pow, hR2]; norm_num
  have h2 : (t - -(S * (α + 1) / (4 * α * (α + 2) * R))) ^ 2 =
      t ^ 2 + 2 * t * (S * (α + 1) / (4 * α * (α + 2) * R)) +
        S ^ 2 * (α + 1) ^ 2 / (16 * α ^ 2 * (α + 2) ^ 2 * S) := by
    rw [show t - -(S * (α + 1) / (4 * α * (α + 2) * R)) =
      t + S * (α + 1) / (4 * α * (α + 2) * R) by ring, add_sq, div_pow,
      show (4 * α * (α + 2) * R) ^ 2 = 16 * α ^ 2 * (α + 2) ^ 2 * R ^ 2 by ring, hR2]
    ring
  rw [h1, h2]
  field_simp [hα.ne', hα2, hR.ne', hS.ne']
  ring

/-- For `0 < α`, the vertex `paperPsiVertex α` satisfies `-1 ≤ paperPsiVertex α` if and only if
`alphaThree ≤ α`. -/
theorem paperPsiVertex_ge_neg_one_iff {α : ℝ} (hα : 0 < α) :
    -1 ≤ paperPsiVertex α ↔ alphaThree ≤ α := by
  set S : ℝ := (α + 1) ^ 2 + 1
  set R : ℝ := Real.sqrt S
  have hS : 0 < S := by positivity
  have hR : 0 < R := Real.sqrt_pos.mpr hS
  have hR2 : R ^ 2 = S := Real.sq_sqrt hS.le
  have hden : 0 < 4 * α * (α + 2) * R := by positivity
  have hpoly : 16 * α ^ 2 * (α + 2) ^ 2 - S * (α + 1) ^ 2 =
      15 * ((α + 1) ^ 2 - (alphaThree + 1) ^ 2) *
        ((α + 1) ^ 2 - (33 - Real.sqrt 129) / 30) := by
    rw [← quartic_three_eq]; dsimp only [S]; ring
  have hsec_pos : 0 < 15 * ((α + 1) ^ 2 - (33 - Real.sqrt 129) / 30) := by
    have hu1 : 1 < (α + 1) ^ 2 := by nlinarith
    linarith [three_lt_sqrt_129]
  rw [paperPsiVertex_apply]
  change -1 ≤ -(S * (α + 1) / (4 * α * (α + 2) * R)) ↔ alphaThree ≤ α
  rw [neg_le_neg_iff, div_le_one hden,
    show (S * (α + 1) ≤ 4 * α * (α + 2) * R) ↔
      (S * (α + 1)) ^ 2 ≤ (4 * α * (α + 2) * R) ^ 2 from
      ⟨fun h ↦ pow_le_pow_left₀ (by positivity) h 2,
        fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h⟩]
  have hsq_sub : (4 * α * (α + 2) * R) ^ 2 - (S * (α + 1)) ^ 2 =
      S * (16 * α ^ 2 * (α + 2) ^ 2 - S * (α + 1) ^ 2) := by rw [mul_pow, hR2]; ring
  constructor
  · intro hle
    have h1 : 0 ≤ 16 * α ^ 2 * (α + 2) ^ 2 - S * (α + 1) ^ 2 := by
      by_contra! hneg; nlinarith [mul_neg_of_pos_of_neg hS hneg, hsq_sub]
    have h2 : (alphaThree + 1) ^ 2 ≤ (α + 1) ^ 2 := by
      by_contra! hneg
      have hfac_neg : 15 * ((α + 1) ^ 2 - (alphaThree + 1) ^ 2) *
          ((α + 1) ^ 2 - (33 - Real.sqrt 129) / 30) < 0 := by nlinarith
      linarith [hpoly]
    linarith [le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2]
  · intro hge
    have h1 : (alphaThree + 1) ^ 2 ≤ (α + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith [alphaThree_pos]) (by linarith) 2
    have h2 : 0 ≤ 16 * α ^ 2 * (α + 2) ^ 2 - S * (α + 1) ^ 2 := by rw [hpoly]; nlinarith
    nlinarith [mul_nonneg hS.le h2, hsq_sub]

/-- Value of `paperPsi α` at its vertex `paperPsiVertex α` for `0 < α`. -/
theorem paperPsi_paperPsiVertex {α : ℝ} (hα : 0 < α) :
    paperPsi α (paperPsiVertex α) =
      -((α + 1) ^ 2 / (4 * α * (α + 2))) - α * (α + 2) / 2 + 1 := by
  rw [paperPsi_eq_vertex_form hα (paperPsiVertex α)]; ring

/-- For `0 < α ≤ alphaThree`, `paperPsi α (-1)` is strictly negative. -/
theorem paperPsi_neg_one_neg_of_le_alphaThree {α : ℝ} (hα : 0 < α) (hle : α ≤ alphaThree) :
    paperPsi α (-1) < 0 := by
  set u : ℝ := α * (α + 2)
  set S : ℝ := (α + 1) ^ 2 + 1
  set R : ℝ := Real.sqrt S
  have hu_pos : 0 < u := by positivity
  have hS_pos : 0 < S := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hS_pos
  have hR_sq : R ^ 2 = u + 2 := (Real.sq_sqrt hS_pos.le).trans (by dsimp [S, u]; ring)
  have h129_le : Real.sqrt 129 ≤ 57 / 5 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hu_le : u ≤ 12 / 25 := by
    have h1 : (α + 1) ^ 2 ≤ (alphaThree + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hux : u = (α + 1) ^ 2 - 1 := by dsimp [u]; ring
    linarith [alphaThree_add_one_sq, h129_le]
  set A : ℝ := (-u ^ 2 + 8 * u + 4) / (2 * (u + 2))
  set B : ℝ := 2 * (α + 1) / R
  have hB_pos : 0 < B := by positivity
  have hpsi_eq : paperPsi α (-1) = A - B := by
    rw [paperPsi_apply]
    change u * (2 / R) ^ 2 * (-1) ^ 2 + (α + 1) * (2 / R) * (-1) + 1 - u / 2 = A - B
    rw [show (2 / R) ^ 2 = 4 / (u + 2) by rw [div_pow, hR_sq]; norm_num]
    dsimp [A, B]
    have hu2 : u + 2 ≠ 0 := by positivity
    field_simp [hu2, hR_pos.ne']; ring
  have hdiff_sq : B ^ 2 - A ^ 2 =
      (-u ^ 4 + 16 * u ^ 3 - 40 * u ^ 2 - 16 * u + 16) / (4 * (u + 2) ^ 2) := by
    dsimp [A, B]
    rw [div_pow, mul_pow, hR_sq, show (α + 1) ^ 2 = u + 1 by dsimp [u]; ring, div_pow]
    have hu2 : u + 2 ≠ 0 := by positivity
    field_simp [hu2]; ring
  have hnum_pos : 0 < -u ^ 4 + 16 * u ^ 3 - 40 * u ^ 2 - 16 * u + 16 := by
    rw [show -u ^ 4 + 16 * u ^ 3 - 40 * u ^ 2 - 16 * u + 16 =
      (12 / 25 - u) * (u ^ 3 + (20344 / 625 - 388 / 25 * u) * u + 494128 / 15625) +
        320464 / 390625 by ring]
    have hq : 0 ≤ u ^ 3 + (20344 / 625 - 388 / 25 * u) * u + 494128 / 15625 :=
      add_nonneg (add_nonneg (by positivity) (mul_nonneg (by linarith) hu_pos.le)) (by norm_num)
    linarith [mul_nonneg (show 0 ≤ 12 / 25 - u by linarith) hq]
  have hsq_lt : A ^ 2 < B ^ 2 := by
    linarith [show 0 < B ^ 2 - A ^ 2 from hdiff_sq ▸ div_pos hnum_pos (by positivity)]
  rw [hpsi_eq]; nlinarith

/-- For `0 < α`, `paperPsi α t` is nonnegative for all `t ∈ [-1, 1]` if and only if
`alphaOne ≤ α ∧ α ≤ alphaTwo`. -/
theorem paperPsi_nonneg_on_Icc_iff {α : ℝ} (hα : 0 < α) :
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ paperPsi α t) ↔ alphaOne ≤ α ∧ α ≤ alphaTwo := by
  have hden_pos : 0 < 4 * α * (α + 2) := by positivity
  have hpos_fac : 0 < 2 * (α + alphaOne + 2) * (α + alphaTwo + 2) := by
    have := alphaOne_pos; have := alphaTwo_pos; positivity
  have hval_fac : paperPsi α (paperPsiVertex α) =
      -(2 * (α + alphaOne + 2) * (α + alphaTwo + 2) *
        ((α - alphaOne) * (α - alphaTwo))) / (4 * α * (α + 2)) := by
    rw [paperPsi_paperPsiVertex hα,
      show -((α + 1) ^ 2 / (4 * α * (α + 2))) - α * (α + 2) / 2 + 1 =
        -(2 * α ^ 4 + 8 * α ^ 3 + 5 * α ^ 2 - 6 * α + 1) / (4 * α * (α + 2)) by
        have hα2 : α + 2 ≠ 0 := by linarith
        field_simp [hα.ne', hα2]; ring,
      quartic_one_two_eq]
  have hv_iff : 0 ≤ paperPsi α (paperPsiVertex α) ↔ alphaOne ≤ α ∧ α ≤ alphaTwo := by
    rw [hval_fac, div_nonneg_iff]
    constructor
    · rintro (⟨hnum, _⟩ | ⟨_, hden⟩)
      · have hprod_le : (α - alphaOne) * (α - alphaTwo) ≤ 0 := by
          by_contra! hgt; nlinarith [mul_pos hpos_fac hgt]
        have hlt12 := alphaOne_lt_alphaTwo
        constructor
        · by_contra! h1
          nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr (h1.trans hlt12))]
        · by_contra! h2
          nlinarith [mul_pos (sub_pos.mpr (hlt12.trans h2)) (sub_pos.mpr h2)]
      · linarith
    · rintro ⟨h1, h2⟩
      refine Or.inl ⟨?_, hden_pos.le⟩
      have hle := mul_nonpos_of_nonneg_of_nonpos hpos_fac.le
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2))
      linarith
  constructor
  · intro h
    rcases le_or_gt alphaThree α with hge | hlt
    · have hlt0 : paperPsiVertex α < 0 := by
        rw [paperPsiVertex_apply]; exact neg_neg_of_pos (div_pos (by positivity) (by positivity))
      exact hv_iff.mp (h (paperPsiVertex α) ⟨(paperPsiVertex_ge_neg_one_iff hα).mpr hge,
        by linarith⟩)
    · linarith [paperPsi_neg_one_neg_of_le_alphaThree hα hlt.le,
        h (-1) ⟨le_rfl, by norm_num⟩]
  · rintro hIcc t -
    have hv : 0 ≤ paperPsi α (paperPsiVertex α) := hv_iff.mpr hIcc
    have hform := paperPsi_eq_vertex_form hα t
    rw [← paperPsi_paperPsiVertex hα] at hform
    have hsq : 0 ≤ α * (α + 2) * (4 / ((α + 1) ^ 2 + 1)) * (t - paperPsiVertex α) ^ 2 := by
      positivity
    linarith

end SharpnessAndRoots

/-! ### Counterexamples to the cubic polynomial ansatz and truncated quadratic -/

section Counterexamples

/-- The cubic polynomial ansatz `f(z) = z + b₂ e^{iθ} z² + (1/2) b₂² e^{2iθ} z³` with
`b₂ = 2 / √((α + 1)² + 1)`. -/
noncomputable def paperLowerPoly (α θ : ℝ) (z : ℂ) : ℂ :=
  z + (2 / Real.sqrt ((α + 1) ^ 2 + 1) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * z ^ 2 +
    (1 / 2 : ℂ) *
      ((2 / Real.sqrt ((α + 1) ^ 2 + 1) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 * z ^ 3

/-- Definitional formula for `paperLowerPoly α θ` as a function `ℂ → ℂ`. -/
theorem paperLowerPoly_def (α θ : ℝ) :
    paperLowerPoly α θ = fun z ↦
      z + (2 / Real.sqrt ((α + 1) ^ 2 + 1) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * z ^ 2 +
        (1 / 2 : ℂ) *
          ((2 / Real.sqrt ((α + 1) ^ 2 + 1) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 *
            z ^ 3 := by
  funext z; rw [paperLowerPoly]

/-- Pointwise evaluation formula for `paperLowerPoly`. -/
@[simp, grind =]
theorem paperLowerPoly_apply (α θ : ℝ) (z : ℂ) :
    paperLowerPoly α θ z =
      z + (2 / Real.sqrt ((α + 1) ^ 2 + 1) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * z ^ 2 +
        (1 / 2 : ℂ) *
          ((2 / Real.sqrt ((α + 1) ^ 2 + 1) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 *
            z ^ 3 := by
  rw [paperLowerPoly]

private lemma hasDerivAt_paperLowerPoly (α θ : ℝ) (z : ℂ) :
    let c : ℂ := (2 / Real.sqrt ((α + 1) ^ 2 + 1) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    HasDerivAt (paperLowerPoly α θ) (1 + 2 * c * z + (3 / 2 : ℂ) * c ^ 2 * z ^ 2) z := by
  intro c
  rw [show paperLowerPoly α θ = fun w ↦ w + c * w ^ 2 + (1 / 2 : ℂ) * c ^ 2 * w ^ 3 by
    funext w; rw [paperLowerPoly_apply]]
  exact (((hasDerivAt_id' z).fun_add ((hasDerivAt_pow 2 z).const_mul c)).fun_add
    ((hasDerivAt_pow 3 z).const_mul ((1 / 2 : ℂ) * c ^ 2))).congr_deriv (by ring)

/-- For `0 < α < √5 - 1` and every `θ : ℝ`, `paperLowerPoly α θ` has a critical point inside
`Metric.ball (0 : ℂ) 1` and therefore does not belong to `IsBazilevic α`. -/
theorem not_isBazilevic_paperLowerPoly {α : ℝ} (hα : 0 < α) (hα_lt : α < Real.sqrt 5 - 1)
    (θ : ℝ) : ¬ IsBazilevic α (paperLowerPoly α θ) := by
  intro hf
  let R : ℝ := Real.sqrt ((α + 1) ^ 2 + 1)
  let c : ℂ := (2 / R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let w₀ : ℂ := ((-2 : ℂ) + Complex.I * (Real.sqrt 2 : ℂ)) / 3
  let z₀ : ℂ := w₀ * c⁻¹
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = (α + 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hc_norm : ‖c‖ = 2 / R := by
    dsimp [c]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    linarith [show ‖c‖ = 0 by rw [hc0, norm_zero], hc_norm, div_pos (zero_lt_two' ℝ) hR_pos]
  have hw₀_sq : ‖w₀‖ ^ 2 = 2 / 3 := by
    rw [← Complex.normSq_eq_norm_sq]; dsimp only [w₀]
    simp only [map_div₀, Complex.normSq_apply]; norm_num
  have hα_sq : (α + 1) ^ 2 + 1 < 6 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hc_sq_gt : ‖w₀‖ ^ 2 < ‖c‖ ^ 2 := by
    rw [hw₀_sq, hc_norm, div_pow, hR_sq, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; dsimp [z₀]
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg c) hc_sq_gt
  have hcz₀ : c * z₀ = w₀ := by
    dsimp [z₀]; rw [mul_comm w₀ c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  have hderiv_zero : deriv (paperLowerPoly α θ) z₀ = 0 := by
    have hd := (hasDerivAt_paperLowerPoly α θ z₀).deriv
    change deriv (paperLowerPoly α θ) z₀ =
      1 + 2 * c * z₀ + (3 / 2 : ℂ) * c ^ 2 * z₀ ^ 2 at hd
    rw [hd, show 1 + 2 * c * z₀ + (3 / 2 : ℂ) * c ^ 2 * z₀ ^ 2 =
      1 + 2 * (c * z₀) + (3 / 2 : ℂ) * (c * z₀) ^ 2 by ring, hcz₀]
    dsimp [w₀]
    have h2C : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    linear_combination (h2C * Complex.I ^ 2 + 2 * Complex.I_sq) / 6
  obtain ⟨_, L, _, _, _, hre⟩ := isBazilevic_iff.mp hf
  have hpos := hre z₀ hz₀_mem
  rw [hderiv_zero, mul_zero, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For every `α ∈ [alphaOne, alphaTwo]` and every `θ : ℝ`, `paperLowerPoly α θ` does not belong
to `IsBazilevic α`. -/
theorem not_isBazilevic_paperLowerPoly_of_mem_Icc {α : ℝ} (h1 : alphaOne ≤ α)
    (h2 : α ≤ alphaTwo) (θ : ℝ) : ¬ IsBazilevic α (paperLowerPoly α θ) := by
  have h2_lt_5 : Real.sqrt 2 < Real.sqrt 5 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) (by
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
  exact not_isBazilevic_paperLowerPoly (alphaOne_pos.trans_le h1)
    (by rw [alphaTwo_apply] at h2; linarith) θ

/-- The truncated quadratic polynomial `h₂(z) = 1 + (α + 1) b₂ e^{iθ} z +
(α(α + 2)/2) b₂² e^{2iθ} z²` with `b₂ = 2 / √((α + 1)² + 1)`. -/
noncomputable def paperLowerH2 (α θ : ℝ) (z : ℂ) : ℂ :=
  1 + (((α + 1) * (2 / Real.sqrt ((α + 1) ^ 2 + 1)) : ℝ) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I) * z +
    (((α * (α + 2) / 2) * (2 / Real.sqrt ((α + 1) ^ 2 + 1)) ^ 2 : ℝ) : ℂ) *
      Complex.exp (2 * (θ : ℂ) * Complex.I) * z ^ 2

/-- Definitional formula for `paperLowerH2 α θ` as a function `ℂ → ℂ`. -/
theorem paperLowerH2_def (α θ : ℝ) :
    paperLowerH2 α θ = fun z ↦
      1 + (((α + 1) * (2 / Real.sqrt ((α + 1) ^ 2 + 1)) : ℝ) : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) * z +
        (((α * (α + 2) / 2) * (2 / Real.sqrt ((α + 1) ^ 2 + 1)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * (θ : ℂ) * Complex.I) * z ^ 2 := by
  funext z; rw [paperLowerH2]

/-- Pointwise evaluation formula for `paperLowerH2`. -/
@[simp, grind =]
theorem paperLowerH2_apply (α θ : ℝ) (z : ℂ) :
    paperLowerH2 α θ z =
      1 + (((α + 1) * (2 / Real.sqrt ((α + 1) ^ 2 + 1)) : ℝ) : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) * z +
        (((α * (α + 2) / 2) * (2 / Real.sqrt ((α + 1) ^ 2 + 1)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * (θ : ℂ) * Complex.I) * z ^ 2 := by
  rw [paperLowerH2]

/-- Even for integer parameter `α = 2` (and `θ = 0`), `(f(z)/z)^(α - 1) * f'(z)` for
`f = paperLowerPoly 2 0` has nonvanishing cubic and quartic terms and therefore differs from
`paperLowerH2 2 0` inside `Metric.ball (0 : ℂ) 1`. -/
theorem bazilevicTransform_paperLowerPoly_two_ne_paperLowerH2 :
    ∃ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope (paperLowerPoly 2 0) 0 z) ^ (2 - 1 : ℕ) * deriv (paperLowerPoly 2 0) z ≠
        paperLowerH2 2 0 z := by
  refine ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num, ?_⟩
  let b : ℝ := 2 / Real.sqrt (((2 : ℝ) + 1) ^ 2 + 1)
  have hb_pos : 0 < b := div_pos zero_lt_two (Real.sqrt_pos.mpr (by norm_num))
  have hdslope : dslope (paperLowerPoly 2 0) 0 (1 / 2 : ℂ) =
      1 + (b : ℂ) / 2 + (b : ℂ) ^ 2 / 8 := by
    rw [dslope_of_ne _ (by norm_num), slope_def_field, paperLowerPoly_apply, paperLowerPoly_apply]
    simp only [ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one, zero_pow two_ne_zero,
      zero_pow (by norm_num : 3 ≠ 0), add_zero, sub_zero]
    dsimp [b]; push_cast; ring
  have hderiv : deriv (paperLowerPoly 2 0) (1 / 2 : ℂ) =
      1 + (b : ℂ) + (3 / 8 : ℂ) * (b : ℂ) ^ 2 := by
    rw [(hasDerivAt_paperLowerPoly 2 0 (1 / 2 : ℂ)).deriv]
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    dsimp [b]; push_cast; ring
  have hh2 : paperLowerH2 2 0 (1 / 2 : ℂ) = 1 + (3 / 2 : ℂ) * (b : ℂ) + (b : ℂ) ^ 2 := by
    rw [paperLowerH2_apply]
    simp only [ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
    dsimp [b]; push_cast; ring
  intro heq
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, hdslope, hderiv, hh2] at heq
  have hreal : 5 / 16 * b ^ 3 + 3 / 64 * b ^ 4 = 0 :=
    ofReal_eq_zero.mp (by push_cast; linear_combination heq)
  linarith [show 0 < 5 / 16 * b ^ 3 + 3 / 64 * b ^ 4 by positivity]

/-- The rational test point `α = 1 / 3` lies in the interval `[alphaOne, alphaTwo]`. -/
theorem one_third_mem_Icc : alphaOne ≤ 1 / 3 ∧ 1 / 3 ≤ alphaTwo := by
  rw [alphaOne_apply, alphaTwo_apply]
  refine ⟨?_, ?_⟩
  · linarith [le_of_pow_le_pow_left₀ two_ne_zero (by norm_num : (0 : ℝ) ≤ 8 / 3)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num : (Real.sqrt 6) ^ 2 ≤ (8 / 3 : ℝ) ^ 2)]
  · linarith [le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg 2)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num : (4 / 3 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2)]

/-- At `α = 1 / 3 ∈ [alphaOne, alphaTwo]` and `θ = 0`, the truncated quadratic `paperLowerH2`
takes a strictly negative real part at `z₀ = -3 / 4 + (3 / 5) * I ∈ Metric.ball (0 : ℂ) 1` and
hence is not a normalized Carathéodory function. -/
theorem not_isNormalizedCaratheodory_paperLowerH2_one_third :
    ¬ IsNormalizedCaratheodory (paperLowerH2 (1 / 3) 0) := by
  intro hh
  let z₀ : ℂ := (-3 / 4 : ℂ) + (3 / 5 : ℂ) * Complex.I
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_def,
      show Complex.normSq z₀ = 369 / 400 by dsimp only [z₀]; norm_num [Complex.normSq_apply]]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hsqrt : Real.sqrt (((1 / 3 : ℝ) + 1) ^ 2 + 1) = 5 / 3 := by
    rw [show ((1 / 3 : ℝ) + 1) ^ 2 + 1 = (5 / 3 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hre : (paperLowerH2 (1 / 3) 0 z₀).re = -866 / 10000 := by
    rw [paperLowerH2_apply, hsqrt]; dsimp only [z₀]; norm_num [sq]
  linarith [hh.re_pos hz₀_mem]

end Counterexamples

end Papers.arxiv_2504_09928
