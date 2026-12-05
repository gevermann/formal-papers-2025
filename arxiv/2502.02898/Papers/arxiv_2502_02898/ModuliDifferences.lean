module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Results
   on Logarithmic Coefficients for the Class of Bounded Turning Functions", arXiv:2502.02898v1,
   https://arxiv.org/abs/2502.02898v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff
public import Papers.arxiv_2502_02898.Defs
public import Papers.arxiv_2502_02898.LogarithmicFormulas

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryInequalities

/-!
# Sharp Bounds on Moduli Differences of Logarithmic and Inverse Logarithmic Coefficients

This module establishes sharp lower and upper bounds for the moduli differences
$|\gamma_2| - |\gamma_1|$ of logarithmic coefficients and $|\Gamma_2| - |\Gamma_1|$ of inverse
logarithmic coefficients in the class $\mathcal{BT}_{\mathfrak{B}}$ of bounded turning functions
associated with the bean-shaped domain, together with explicit sharpness witnesses for all four
extremal inequalities. All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to Section 6 (Theorems 6.1 and 6.2, labels `Th-7.1` and `Th-7.2`) of
`arXiv:2502.02898v1`:

- `logCoeff_moduli_diff_bounds`, `logCoeff_moduli_diff_upper_sharp`,
  `moduliDiffLogLowerExtremal`, `caratheodoryExtremalTwo_four_div_sqrt_23_eq`,
  `logCoeff_moduli_diff_lower_sharp`: Theorem 6.1 (`Th-7.1`).
- `invLogCoeff_moduli_diff_bounds`, `invLogCoeff_moduli_diff_upper_sharp`,
  `moduliDiffInvLogLowerExtremal`, `caratheodoryExtremalTwo_four_div_sqrt_29_eq`,
  `invLogCoeff_moduli_diff_lower_sharp`: Theorem 6.2 (`Th-7.2`).
-/

public section

namespace Papers.arxiv_2502_02898

open Complex

/-! ### Private algebraic and Carathéodory extremal helpers -/

private lemma taylorCoeffZero_two_eq (p : ℂ → ℂ) :
    taylorCoeffZero p 2 = iteratedDeriv 2 p 0 / 2 := by
  rw [taylorCoeffZero_def]
  norm_num [Nat.factorial]

private lemma caratheodoryExtremalTwo_ofReal_one (r : ℝ) (z : ℂ) :
    caratheodoryExtremalTwo (r : ℂ) 1 z =
      (1 + ((2 * r : ℝ) : ℂ) * z + z ^ 2) / (1 - z ^ 2) := by
  rw [caratheodoryExtremalTwo_apply, Complex.conj_ofReal]
  push_cast
  ring

private lemma isNormalizedCaratheodory_extremal_four_div_sqrt {k : ℝ} (hk : 16 < k) :
    IsNormalizedCaratheodory (caratheodoryExtremalTwo ((4 / Real.sqrt k : ℝ) : ℂ) 1) := by
  have hk_pos : 0 < k := by linarith
  have hsq_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hnorm : ‖((4 / Real.sqrt k : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hsq_pos),
      div_lt_one hsq_pos]
    have h4 : (4 : ℝ) = Real.sqrt 16 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) hk
  exact isNormalizedCaratheodory_caratheodoryExtremalTwo hnorm (by simp)

private lemma taylorCoeffZero_extremal_ofReal_one (r : ℝ) :
    taylorCoeffZero (caratheodoryExtremalTwo (r : ℂ) 1) 1 = 2 * (r : ℂ) ∧
      taylorCoeffZero (caratheodoryExtremalTwo (r : ℂ) 1) 2 = 2 := by
  refine ⟨?_, ?_⟩
  · rw [taylorCoeffZero_one, deriv_caratheodoryExtremalTwo_zero]
  · rw [taylorCoeffZero_two_eq, iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast
    ring

private lemma moduli_diff_caratheodory_bounds {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {k : ℝ} (hk_lo : 16 < k) (hk_hi : k < 56) :
    -(1 / (2 * Real.sqrt k)) ≤
        ‖((-k / 768 : ℝ) : ℂ) * (deriv p 0) ^ 2 + ((1 / 24 : ℝ) : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ -
          ‖((1 / 16 : ℝ) : ℂ) * deriv p 0‖ ∧
      ‖((-k / 768 : ℝ) : ℂ) * (deriv p 0) ^ 2 + ((1 / 24 : ℝ) : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ -
        ‖((1 / 16 : ℝ) : ℂ) * deriv p 0‖ ≤ 1 / 12 := by
  have hB1 : (0 : ℝ) < 1 / 16 := by norm_num
  have hk_pos : 0 < k := by linarith
  have hsq_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hnorm2 : ‖2 * ((-k / 768 : ℝ) : ℂ) + ((1 / 24 : ℝ) : ℂ)‖ = (k - 16) / 384 := by
    have hval : 2 * ((-k / 768 : ℝ) : ℂ) + ((1 / 24 : ℝ) : ℂ) = (((16 - k) / 384 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hnorm4 : ‖4 * ((-k / 768 : ℝ) : ℂ) + 2 * ((1 / 24 : ℝ) : ℂ)‖ = (k - 16) / 192 := by
    have hval : 4 * ((-k / 768 : ℝ) : ℂ) + 2 * ((1 / 24 : ℝ) : ℂ) =
        (((16 - k) / 192 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  refine ⟨?_, ?_⟩
  · have hlow := hp.norm_linear_sub_norm_quad_le hB1 ((-k / 768 : ℝ) : ℂ) (1 / 24 : ℝ)
    dsimp only at hlow
    rw [hnorm4, show |(1 / 24 : ℝ)| = 1 / 24 by norm_num] at hlow
    split_ifs at hlow with hcond1 hcond2
    · linarith
    · have hsimp :
          2 * (1 / 16 : ℝ) * Real.sqrt (2 * (1 / 24) / ((k - 16) / 192 + 2 * (1 / 24))) =
            1 / (2 * Real.sqrt k) := by
        have harg : 2 * (1 / 24 : ℝ) / ((k - 16) / 192 + 2 * (1 / 24)) = 16 / k := by
          field_simp [hk_pos.ne']
          ring
        rw [harg, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16),
          show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        field_simp [hsq_pos.ne']
        ring
      rw [hsimp] at hlow
      linarith
    · exfalso
      apply hcond2
      linarith
  · have hupp := hp.norm_quad_sub_norm_linear_le hB1 ((-k / 768 : ℝ) : ℂ) (1 / 24 : ℝ)
    rw [hnorm2, show |(1 / 24 : ℝ)| = 1 / 24 by norm_num] at hupp
    split_ifs at hupp with hcond
    · linarith
    · linarith

/-! ### Moduli differences of logarithmic coefficients -/

/-- Sharp lower and upper bounds for the moduli difference $|\gamma_2| - |\gamma_1|$ of
logarithmic coefficients in the class $\mathcal{BT}_{\mathfrak{B}}$. -/
theorem logCoeff_moduli_diff_bounds {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    -(1 / (2 * Real.sqrt 23)) ≤ ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ∧
      ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ≤ 1 / 12 := by
  obtain ⟨p, hp, ha2, ha3, -, -⟩ := hf.exists_isNormalizedCaratheodory_coeffs
  have hfA := hf.isNormalizedAnalytic
  have h1 : logCoeff f 1 = ((1 / 16 : ℝ) : ℂ) * deriv p 0 := by
    rw [logCoeff_one_eq hfA, ha2, taylorCoeffZero_one]
    push_cast; ring
  have h2 : logCoeff f 2 =
      ((-23 / 768 : ℝ) : ℂ) * (deriv p 0) ^ 2 +
        ((1 / 24 : ℝ) : ℂ) * (iteratedDeriv 2 p 0 / 2) := by
    rw [logCoeff_two_eq hfA, ha2, ha3, taylorCoeffZero_one, taylorCoeffZero_two_eq]
    push_cast; ring
  rw [h1, h2]
  exact moduli_diff_caratheodory_bounds hp (by norm_num) (by norm_num)

/-- Sharpness of the upper bound $|\gamma_2| - |\gamma_1| \le 1/12$ attained by the extremal
function `beanExtremal 2`. -/
theorem logCoeff_moduli_diff_upper_sharp :
    IsBeanBoundedTurning (beanExtremal 2) ∧
      ‖logCoeff (beanExtremal 2) 2‖ - ‖logCoeff (beanExtremal 2) 1‖ = 1 / 12 := by
  have hmem : IsBeanBoundedTurning (beanExtremal 2) :=
    isBeanBoundedTurning_beanExtremal (by omega)
  have hfA := hmem.isNormalizedAnalytic
  obtain ⟨ha2, ha3, -, -⟩ := taylorCoeffZero_beanExtremal_two
  refine ⟨hmem, ?_⟩
  rw [logCoeff_one_eq hfA, logCoeff_two_eq hfA, ha2, ha3]
  norm_num

/-- Extremal function in $\mathcal{BT}_{\mathfrak{B}}$ attaining the lower bound
$|\gamma_2| - |\gamma_1| = -1/(2\sqrt{23})$, generated from the Carathéodory function
$p(z) = (1 + (8/\sqrt{23}) z + z^2)/(1 - z^2)$. -/
noncomputable def moduliDiffLogLowerExtremal : ℂ → ℂ :=
  beanFromCaratheodory (caratheodoryExtremalTwo ((4 / Real.sqrt 23 : ℝ) : ℂ) 1)

/-- Unapplied definitional equation for `moduliDiffLogLowerExtremal`. -/
theorem moduliDiffLogLowerExtremal_def :
    moduliDiffLogLowerExtremal =
      beanFromCaratheodory (caratheodoryExtremalTwo ((4 / Real.sqrt 23 : ℝ) : ℂ) 1) := by
  rfl

/-- Pointwise evaluation formula for `moduliDiffLogLowerExtremal`. -/
@[simp]
theorem moduliDiffLogLowerExtremal_apply (z : ℂ) :
    moduliDiffLogLowerExtremal z =
      beanFromCaratheodory (caratheodoryExtremalTwo ((4 / Real.sqrt 23 : ℝ) : ℂ) 1) z := by
  rfl

/-- Explicit rational formula for the extremal Carathéodory function
`caratheodoryExtremalTwo ((4 / Real.sqrt 23 : ℝ) : ℂ) 1`. -/
theorem caratheodoryExtremalTwo_four_div_sqrt_23_eq (z : ℂ) :
    caratheodoryExtremalTwo ((4 / Real.sqrt 23 : ℝ) : ℂ) 1 z =
      (1 + ((8 / Real.sqrt 23 : ℝ) : ℂ) * z + z ^ 2) / (1 - z ^ 2) := by
  rw [caratheodoryExtremalTwo_ofReal_one]
  congr 3
  push_cast
  ring

/-- Sharpness of the lower bound $|\gamma_2| - |\gamma_1| \ge -1/(2\sqrt{23})$ attained by
`moduliDiffLogLowerExtremal`. -/
theorem logCoeff_moduli_diff_lower_sharp :
    IsBeanBoundedTurning moduliDiffLogLowerExtremal ∧
      ‖logCoeff moduliDiffLogLowerExtremal 2‖ - ‖logCoeff moduliDiffLogLowerExtremal 1‖ =
        -(1 / (2 * Real.sqrt 23)) := by
  have hp : IsNormalizedCaratheodory (caratheodoryExtremalTwo ((4 / Real.sqrt 23 : ℝ) : ℂ) 1) :=
    isNormalizedCaratheodory_extremal_four_div_sqrt (by norm_num)
  have hmem : IsBeanBoundedTurning moduliDiffLogLowerExtremal := by
    rw [moduliDiffLogLowerExtremal_def]
    exact isBeanBoundedTurning_beanFromCaratheodory hp
  have hfA := hmem.isNormalizedAnalytic
  obtain ⟨ha2, ha3, -, -⟩ := taylorCoeffZero_beanFromCaratheodory hp
  obtain ⟨hc1, hc2⟩ := taylorCoeffZero_extremal_ofReal_one (4 / Real.sqrt 23)
  have hsq_pos : 0 < Real.sqrt 23 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : ((Real.sqrt 23 : ℝ) : ℂ) ^ 2 = 23 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 23)
  have h1 : logCoeff moduliDiffLogLowerExtremal 1 = ((1 / (2 * Real.sqrt 23) : ℝ) : ℂ) := by
    rw [logCoeff_one_eq hfA, moduliDiffLogLowerExtremal_def, ha2, hc1]
    push_cast
    ring
  have h2 : logCoeff moduliDiffLogLowerExtremal 2 = 0 := by
    rw [logCoeff_two_eq hfA, moduliDiffLogLowerExtremal_def, ha2, ha3, hc1, hc2]
    have hsq_ne : ((Real.sqrt 23 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    push_cast
    field_simp [hsq_ne]
    rw [hsq2]
    norm_num
  refine ⟨hmem, ?_⟩
  rw [h1, h2, norm_zero, zero_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos one_pos (by positivity))]

/-! ### Moduli differences of inverse logarithmic coefficients -/

/-- Sharp lower and upper bounds for the moduli difference $|\Gamma_2| - |\Gamma_1|$ of inverse
logarithmic coefficients in the class $\mathcal{BT}_{\mathfrak{B}}$. -/
theorem invLogCoeff_moduli_diff_bounds {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    -(1 / (2 * Real.sqrt 29)) ≤ ‖invLogCoeff f 2‖ - ‖invLogCoeff f 1‖ ∧
      ‖invLogCoeff f 2‖ - ‖invLogCoeff f 1‖ ≤ 1 / 12 := by
  obtain ⟨p, hp, ha2, ha3, -, -⟩ := hf.exists_isNormalizedCaratheodory_coeffs
  have hfA := hf.isNormalizedAnalytic
  have h1 : invLogCoeff f 1 = -(((1 / 16 : ℝ) : ℂ) * deriv p 0) := by
    rw [invLogCoeff_one_eq hfA, ha2, taylorCoeffZero_one]
    push_cast; ring
  have h2 : invLogCoeff f 2 =
      -((-29 / 768 : ℝ) : ℂ) * (deriv p 0) ^ 2 -
        ((1 / 24 : ℝ) : ℂ) * (iteratedDeriv 2 p 0 / 2) := by
    rw [invLogCoeff_two_eq hfA, ha2, ha3, taylorCoeffZero_one, taylorCoeffZero_two_eq]
    push_cast; ring
  have h2_norm :
      ‖invLogCoeff f 2‖ =
        ‖((-29 / 768 : ℝ) : ℂ) * (deriv p 0) ^ 2 +
          ((1 / 24 : ℝ) : ℂ) * (iteratedDeriv 2 p 0 / 2)‖ := by
    rw [h2, ← norm_neg]
    congr 1
    ring
  rw [h1, norm_neg, h2_norm]
  exact moduli_diff_caratheodory_bounds hp (by norm_num) (by norm_num)

/-- Sharpness of the upper bound $|\Gamma_2| - |\Gamma_1| \le 1/12$ attained by the extremal
function `beanExtremal 2`. -/
theorem invLogCoeff_moduli_diff_upper_sharp :
    IsBeanBoundedTurning (beanExtremal 2) ∧
      ‖invLogCoeff (beanExtremal 2) 2‖ - ‖invLogCoeff (beanExtremal 2) 1‖ = 1 / 12 := by
  have hmem : IsBeanBoundedTurning (beanExtremal 2) :=
    isBeanBoundedTurning_beanExtremal (by omega)
  have hfA := hmem.isNormalizedAnalytic
  obtain ⟨ha2, ha3, -, -⟩ := taylorCoeffZero_beanExtremal_two
  refine ⟨hmem, ?_⟩
  rw [invLogCoeff_one_eq hfA, invLogCoeff_two_eq hfA, ha2, ha3]
  norm_num

/-- Extremal function in $\mathcal{BT}_{\mathfrak{B}}$ attaining the lower bound
$|\Gamma_2| - |\Gamma_1| = -1/(2\sqrt{29})$, generated from the Carathéodory function
$p(z) = (1 + (8/\sqrt{29}) z + z^2)/(1 - z^2)$. -/
noncomputable def moduliDiffInvLogLowerExtremal : ℂ → ℂ :=
  beanFromCaratheodory (caratheodoryExtremalTwo ((4 / Real.sqrt 29 : ℝ) : ℂ) 1)

/-- Unapplied definitional equation for `moduliDiffInvLogLowerExtremal`. -/
theorem moduliDiffInvLogLowerExtremal_def :
    moduliDiffInvLogLowerExtremal =
      beanFromCaratheodory (caratheodoryExtremalTwo ((4 / Real.sqrt 29 : ℝ) : ℂ) 1) := by
  rfl

/-- Pointwise evaluation formula for `moduliDiffInvLogLowerExtremal`. -/
@[simp]
theorem moduliDiffInvLogLowerExtremal_apply (z : ℂ) :
    moduliDiffInvLogLowerExtremal z =
      beanFromCaratheodory (caratheodoryExtremalTwo ((4 / Real.sqrt 29 : ℝ) : ℂ) 1) z := by
  rfl

/-- Explicit rational formula for the extremal Carathéodory function
`caratheodoryExtremalTwo ((4 / Real.sqrt 29 : ℝ) : ℂ) 1`. -/
theorem caratheodoryExtremalTwo_four_div_sqrt_29_eq (z : ℂ) :
    caratheodoryExtremalTwo ((4 / Real.sqrt 29 : ℝ) : ℂ) 1 z =
      (1 + ((8 / Real.sqrt 29 : ℝ) : ℂ) * z + z ^ 2) / (1 - z ^ 2) := by
  rw [caratheodoryExtremalTwo_ofReal_one]
  congr 3
  push_cast
  ring

/-- Sharpness of the lower bound $|\Gamma_2| - |\Gamma_1| \ge -1/(2\sqrt{29})$ attained by
`moduliDiffInvLogLowerExtremal`. -/
theorem invLogCoeff_moduli_diff_lower_sharp :
    IsBeanBoundedTurning moduliDiffInvLogLowerExtremal ∧
      ‖invLogCoeff moduliDiffInvLogLowerExtremal 2‖ -
        ‖invLogCoeff moduliDiffInvLogLowerExtremal 1‖ = -(1 / (2 * Real.sqrt 29)) := by
  have hp : IsNormalizedCaratheodory (caratheodoryExtremalTwo ((4 / Real.sqrt 29 : ℝ) : ℂ) 1) :=
    isNormalizedCaratheodory_extremal_four_div_sqrt (by norm_num)
  have hmem : IsBeanBoundedTurning moduliDiffInvLogLowerExtremal := by
    rw [moduliDiffInvLogLowerExtremal_def]
    exact isBeanBoundedTurning_beanFromCaratheodory hp
  have hfA := hmem.isNormalizedAnalytic
  obtain ⟨ha2, ha3, -, -⟩ := taylorCoeffZero_beanFromCaratheodory hp
  obtain ⟨hc1, hc2⟩ := taylorCoeffZero_extremal_ofReal_one (4 / Real.sqrt 29)
  have hsq_pos : 0 < Real.sqrt 29 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : ((Real.sqrt 29 : ℝ) : ℂ) ^ 2 = 29 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29)
  have h1 : invLogCoeff moduliDiffInvLogLowerExtremal 1 = -((1 / (2 * Real.sqrt 29) : ℝ) : ℂ) := by
    rw [invLogCoeff_one_eq hfA, moduliDiffInvLogLowerExtremal_def, ha2, hc1]
    push_cast
    ring
  have h2 : invLogCoeff moduliDiffInvLogLowerExtremal 2 = 0 := by
    rw [invLogCoeff_two_eq hfA, moduliDiffInvLogLowerExtremal_def, ha2, ha3, hc1, hc2]
    have hsq_ne : ((Real.sqrt 29 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    push_cast
    field_simp [hsq_ne]
    rw [hsq2]
    norm_num
  refine ⟨hmem, ?_⟩
  rw [h1, h2, norm_zero, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos one_pos (by positivity))]

end Papers.arxiv_2502_02898
