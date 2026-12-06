module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Manuel Kauers, Doron
   Zeilberger, "The Challenge of Computing Geode Numbers", arXiv:2508.10245,
   https://arxiv.org/abs/2508.10245. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10245.ThreeDimM1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2 (Part II): Coordinate-$m_2$ (Degree 14), Coordinate-$m_3$ (Degree 17), and Theorem 2

This module completes the formalization of **Theorem 2** of Amdeberhan, Kauers, and Zeilberger,
*"The Challenge of Computing Geode Numbers"* (`arXiv:2508.10245`, `Cgeode.tex:146-163`):

1. **Second recurrence (coordinate $m_2$, exact total degree 14)** (`geode3Inhom2`,
   `geode3_inhom_step_m2`, `geode3Inhom2_shift`, `thm2DenM2`, `thm2Num1M2`, `thm2Num2M2`,
   `totalDegree_thm2DenM2`, `totalDegree_thm2Num1M2`, `totalDegree_thm2Num2M2`,
   `aeval_thm2DenM2_pos`, `theorem2_recurrence_m2`).
2. **Third recurrence (coordinate $m_3$, exact total degree 17)** (`geode3Inhom3`,
   `geode3_inhom_step_m3`, `geode3Inhom3_shift`, `thm2DenM3`, `thm2Num1M3`, `thm2Num2M3`,
   `totalDegree_thm2DenM3`, `totalDegree_thm2Num1M3`, `totalDegree_thm2Num2M3`,
   `aeval_thm2DenM3_pos`, `theorem2_recurrence_m3`).
3. **Combined headline theorem (`theorem2`)**:
   Packages the explicit trivariate numerator and denominator polynomials of exact total degrees
   `11`, `14`, and `17` together with denominator positivity and the three pure second-order
   linear recurrences for $G(m_1, m_2, m_3)$ (`Cgeode.tex:146-163`).
-/

public section

namespace Papers.arxiv_2508_10245

open scoped BigOperators
open Finset MvPolynomial

/-!
## Second Recurrence (Coordinate $m_2$, Exact Degree 14)
-/

/-- Scalar evaluation of $W_2(m_1, m_2, m_3) =
(n + 1)(B + m_3 - C) N_{\text{step}}(m) + (B + m_3 - 1) U_{\text{step}}(m)$ at
$(x_1, x_2, x_3) \in \mathbb{Q}^3$. -/
def stepW2Val (x₁ x₂ x₃ : ℚ) : ℚ :=
  (x₁ + x₂ + x₃ + 1) * (x₁ + 2 * x₂ + 3 * x₃ + 2) * stepNVal x₁ x₂ x₃ +
    (2 * x₁ + 3 * x₂ + 4 * x₃ + 2) * stepUVal x₁ x₂ x₃

theorem stepW2Val_def (x₁ x₂ x₃ : ℚ) :
    stepW2Val x₁ x₂ x₃ =
      (x₁ + x₂ + x₃ + 1) * (x₁ + 2 * x₂ + 3 * x₃ + 2) * stepNVal x₁ x₂ x₃ +
        (2 * x₁ + 3 * x₂ + 4 * x₃ + 2) * stepUVal x₁ x₂ x₃ := by rfl

theorem stepW2Val_pos {x₁ x₂ x₃ : ℚ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) :
    0 < stepW2Val x₁ x₂ x₃ := by
  have hdecomp :
      stepW2Val x₁ x₂ x₃ =
        ((2 * x₁ + 3 * x₂ + 4 * x₃ + 3) * (6 * x₁ + 3 * x₂ + 6) +
          6 * x₃ * (x₁ + 2 * x₂ + 3 * x₃ + 2)) *
          (2 * x₁ + 3 * x₂ + 4 * x₃ + 2) * (2 * x₁ + 2 * x₂ + 3 * x₃ + 2) *
          (3 * x₁ + 3 * x₂ + 3 * x₃ + 2) +
        2 * (2 * x₁ + 3 * x₂ + 3 * x₃ + 3) * (x₁ + 2 * x₂ + 3 * x₃ + 2) *
          (x₃ * (2 * x₁ + 2 * x₂ + 3 * x₃ + 2) * (3 * x₁ + 3 * x₂ + 3 * x₃ + 2) +
            (2 * x₁ + 3 * x₂ + 3 * x₃ + 2) *
              ((2 * x₁ + 2 * x₂ + 2 * x₃ + 1) ^ 2 +
                (x₃ + 1) * (3 * x₁ + 3 * x₂ + 3 * x₃ + 2))) +
        (2 * x₁ + 3 * x₂ + 4 * x₃ + 2) * 2 * (2 * x₁ + 3 * x₂ + 3 * x₃ + 3) *
          (x₁ + 2 * x₂ + 3 * x₃ + 2) *
          (4 * x₁ ^ 2 + 7 * x₁ * x₂ + 10 * x₁ * x₃ + 6 * x₁ + 3 * x₂ ^ 2 + 9 * x₂ * x₃ +
            5 * x₂ + 6 * x₃ ^ 2 + 7 * x₃ + 2) := by
    rw [stepW2Val, stepNVal_def, stepUVal_def]
    ring
  rw [hdecomp]
  positivity

/-- Shifted degree-5 polynomial $W_2(X_0 + \delta_1, X_1 + \delta_2, X_2 + \delta_3)$ in
`MvPolynomial (Fin 3) ℚ`. -/
noncomputable def stepW2Poly (δ₁ δ₂ δ₃ : ℚ) : MvPolynomial (Fin 3) ℚ :=
  lin3Shift 1 1 1 1 δ₁ δ₂ δ₃ * lin3Shift 1 2 3 2 δ₁ δ₂ δ₃ * stepNPoly δ₁ δ₂ δ₃ +
    lin3Shift 2 3 4 2 δ₁ δ₂ δ₃ * stepUPoly δ₁ δ₂ δ₃

theorem aeval_stepW2Poly (δ₁ δ₂ δ₃ x₁ x₂ x₃ : ℚ) :
    aeval ![x₁, x₂, x₃] (stepW2Poly δ₁ δ₂ δ₃) = stepW2Val (x₁ + δ₁) (x₂ + δ₂) (x₃ + δ₃) := by
  unfold stepW2Poly stepW2Val
  simp only [map_add, map_mul, aeval_lin3Shift, aeval_stepNPoly, aeval_stepUPoly]
  ring

theorem hasDegDiagLead_stepW2Poly (δ₁ δ₂ δ₃ : ℚ) :
    HasDegDiagLead (stepW2Poly δ₁ δ₂ δ₃) 5 140643 := by
  unfold stepW2Poly
  have h1 :=
    ((hasDegDiagLead_lin3Shift 1 1 1 1 δ₁ δ₂ δ₃).mul
      (hasDegDiagLead_lin3Shift 1 2 3 2 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_stepNPoly δ₁ δ₂ δ₃)
  have h2 :=
    (hasDegDiagLead_lin3Shift 2 3 4 2 δ₁ δ₂ δ₃).mul (hasDegDiagLead_stepUPoly δ₁ δ₂ δ₃)
  have h := h1.add h2
  convert h using 1; norm_num

/-- Second inhomogeneous hypergeometric term:
$$I_2(m_1, m_2, m_3) :=
  \frac{m_2\, (2m_1 + 3m_2 + 4m_3 + 1)!}{(m_1 + 2m_2 + 3m_3 + 2)!\, m_1!\, m_2!\, m_3!}
  = \frac{m_2}{2m_1 + 3m_2 + 4m_3 + 2}\, I_1(m_1, m_2, m_3).$$ -/
def geode3Inhom2 (m₁ m₂ m₃ : ℕ) : ℚ :=
  (((m₂ : ℕ) : ℚ) / ((2 * m₁ + 3 * m₂ + 4 * m₃ + 2 : ℕ) : ℚ)) * geode3Inhom1 m₁ m₂ m₃

theorem geode3Inhom2_def (m₁ m₂ m₃ : ℕ) :
    geode3Inhom2 m₁ m₂ m₃ =
      (((m₂ : ℕ) : ℚ) / ((2 * m₁ + 3 * m₂ + 4 * m₃ + 2 : ℕ) : ℚ)) * geode3Inhom1 m₁ m₂ m₃ := by
  rfl

private theorem choose_B_m3_sub_one_eq_geode3Inhom1 (m₁ m₂ m₃ : ℕ) :
    ((2 * m₁ + 3 * m₂ + 4 * m₃ + 2 : ℕ) : ℚ) *
      ((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
      ((((2 * m₁ + 3 * m₂ + 4 * m₃ + 1).choose (m₁ + m₂ + m₃) : ℕ) : ℚ)) =
    ((m₁ + 2 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) * geode3Inhom1 m₁ m₂ m₃ := by
  have habs :=
    Nat.add_one_mul_choose_eq (2 * m₁ + 3 * m₂ + 4 * m₃ + 1) (m₁ + m₂ + m₃)
  have habsQ :
      ((2 * m₁ + 3 * m₂ + 4 * m₃ + 1 + 1 : ℕ) : ℚ) *
        ((((2 * m₁ + 3 * m₂ + 4 * m₃ + 1).choose (m₁ + m₂ + m₃) : ℕ) : ℚ)) =
      ((((2 * m₁ + 3 * m₂ + 4 * m₃ + 1 + 1).choose (m₁ + m₂ + m₃ + 1) : ℕ) : ℚ)) *
        ((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ) := by
    exact_mod_cast habs
  have h1 := choose_B_m3_eq_geode3Inhom1 m₁ m₂ m₃
  push_cast at habsQ h1 ⊢
  linear_combination
    ((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
      (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
      habsQ + h1

/-- **First-order inhomogeneous shift recurrence in $m_2$**:
For $m_2 \ge 1$,
$$m_2 (m_1 + m_2 + m_3 + 1) D_{\text{step}}(m) G(m_1, m_2, m_3) =
  -(2m_1 + 3m_2 + 3m_3 + 1)(m_1 + m_2 + m_3 + 1)(m_1 + m_2 + m_3) N_{\text{step}}(m)
    G(m_1, m_2 - 1, m_3) +
  W_2(m) I_2(m_1, m_2, m_3).$$ -/
theorem geode3_inhom_step_m2 (m₁ m₂ m₃ : ℕ) (hm₂ : 1 ≤ m₂) :
    (((m₂ : ℕ) : ℚ) * ((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ) * stepDVal m₁ m₂ m₃) *
        geode3 m₁ m₂ m₃ =
      (-(((2 * m₁ + 3 * m₂ + 3 * m₃ + 1 : ℕ) : ℚ) *
        ((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ) * ((m₁ + m₂ + m₃ : ℕ) : ℚ) * stepNVal m₁ m₂ m₃)) *
        geode3 m₁ (m₂ - 1) m₃ +
      stepW2Val m₁ m₂ m₃ * geode3Inhom2 m₁ m₂ m₃ := by
  have hraw := geode3_step_2210_raw m₁ m₂ m₃
  have hBstep :=
    geode3AuxSum_step_B (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃ + 1)
      (m₁ + m₂ + m₃) m₃ (by omega) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hBstep
  have hBadd : 2 * m₁ + 3 * m₂ + 3 * m₃ + 1 + m₃ = 2 * m₁ + 3 * m₂ + 4 * m₃ + 1 := by omega
  have hm1_coeff : ((2 * (m₁ + m₂ + m₃) + 1 + (m₁ + m₂ + m₃) : ℕ) : ℚ) -
      ((2 * m₁ + 3 * m₂ + 3 * m₃ + 1 : ℕ) : ℚ) = ((m₁ : ℕ) : ℚ) := by push_cast; ring
  rw [hBadd, hm1_coeff] at hBstep
  have hshift2 :
      (((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
        (((m₂ : ℕ) : ℚ) * geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃)
          (m₁ + m₂ + m₃) m₃)) =
      ((m₁ + m₂ + m₃ : ℕ) : ℚ) * geode3 m₁ (m₂ - 1) m₃ := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0) with ⟨k, rfl⟩
    rw [Nat.succ_sub_one, geode3_eq_closedForm, geode3ClosedForm_def,
      show 2 * (m₁ + k + m₃) + 3 = 2 * (m₁ + (k + 1) + m₃) + 1 by omega,
      show 2 * m₁ + 3 * k + 3 * m₃ + 3 = 2 * m₁ + 3 * (k + 1) + 3 * m₃ by omega,
      show m₁ + (k + 1) + m₃ = m₁ + k + m₃ + 1 by omega,
      Nat.factorial_succ (m₁ + k + m₃), Nat.factorial_succ k]
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast; field_simp
  have hch1 := choose_B_m3_sub_one_eq_geode3Inhom1 m₁ m₂ m₃
  have hI2 : ((2 * m₁ + 3 * m₂ + 4 * m₃ + 2 : ℕ) : ℚ) * geode3Inhom2 m₁ m₂ m₃ =
      ((m₂ : ℕ) : ℚ) * geode3Inhom1 m₁ m₂ m₃ := by
    rw [geode3Inhom2_def, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have hpos : ((2 * m₁ + 3 * m₂ + 4 * m₃ + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  unfold stepW2Val
  push_cast at hraw hBstep hshift2 hch1 hI2 ⊢
  linear_combination
    (((2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 2) * (m₂ : ℚ))) * hraw +
    (((2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 2) * (m₂ : ℚ) *
      ((m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) + 1) * stepNVal m₁ m₂ m₃) *
      ((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ)))) *
      hBstep -
    (((2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 2) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1) *
      ((m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) + 1) * stepNVal m₁ m₂ m₃)) * hshift2 +
    (((m₂ : ℚ) * ((m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) + 1) * stepNVal m₁ m₂ m₃)) * hch1 -
    (((m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) + 1) *
      ((m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 2) * stepNVal m₁ m₂ m₃ +
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 2) * stepUVal m₁ m₂ m₃) * hI2

/-- Hypergeometric shift ratio for `geode3Inhom2` under $m_2 \to m_2 - 1$:
$$(m_1 + 2m_2 + 3m_3 + 2)(m_1 + 2m_2 + 3m_3 + 1)(m_2 - 1)\, I_2(m_1, m_2, m_3) =
  (2m_1 + 3m_2 + 4m_3 + 1)(2m_1 + 3m_2 + 4m_3)(2m_1 + 3m_2 + 4m_3 - 1)\,
    I_2(m_1, m_2 - 1, m_3).$$ -/
theorem geode3Inhom2_shift (m₁ m₂ m₃ : ℕ) (hm₂ : 1 ≤ m₂) :
    (((m₁ + 2 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) *
      ((m₁ + 2 * m₂ + 3 * m₃ + 1 : ℕ) : ℚ) * (((m₂ : ℕ) : ℚ) - 1)) *
      geode3Inhom2 m₁ m₂ m₃ =
    (((2 * m₁ + 3 * m₂ + 4 * m₃ + 1 : ℕ) : ℚ) *
      ((2 * m₁ + 3 * m₂ + 4 * m₃ : ℕ) : ℚ) *
      (((2 * m₁ + 3 * m₂ + 4 * m₃ : ℕ) : ℚ) - 1)) *
      geode3Inhom2 m₁ (m₂ - 1) m₃ := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0) with ⟨k, rfl⟩
  rw [Nat.succ_sub_one, geode3Inhom2_def, geode3Inhom2_def, geode3Inhom1_def, geode3Inhom1_def,
    show 2 * m₁ + 3 * (k + 1) + 4 * m₃ + 2 = (2 * m₁ + 3 * k + 4 * m₃ + 2) + 1 + 1 + 1 by omega,
    show m₁ + 2 * (k + 1) + 3 * m₃ + 2 = (m₁ + 2 * k + 3 * m₃ + 2) + 1 + 1 by omega,
    Nat.factorial_succ ((2 * m₁ + 3 * k + 4 * m₃ + 2) + 1 + 1),
    Nat.factorial_succ ((2 * m₁ + 3 * k + 4 * m₃ + 2) + 1),
    Nat.factorial_succ (2 * m₁ + 3 * k + 4 * m₃ + 2),
    Nat.factorial_succ ((m₁ + 2 * k + 3 * m₃ + 2) + 1),
    Nat.factorial_succ (m₁ + 2 * k + 3 * m₃ + 2),
    Nat.factorial_succ k]
  have hmf : ((((m₁ + 2 * k + 3 * m₃ + 2).factorial : ℕ) : ℚ) * ((m₁.factorial : ℕ) : ℚ) *
      ((k.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ)) ≠ 0 := by positivity
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hd1 : ((m₁ + 2 * k + 3 * m₃ + 2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hd2 : ((m₁ + 2 * k + 3 * m₃ + 2 + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hn1 : ((2 * m₁ + 3 * k + 4 * m₃ + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hn3 : ((2 * m₁ + 3 * k + 4 * m₃ + 2 + 1 + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast; field_simp; ring

/-- Shifted degree-6 polynomial $D_2(X_0 + \delta_1, X_1 + \delta_2, X_2 + \delta_3)$ for the
$m_2$-recurrence. -/
noncomputable def thm2D2Poly (δ₁ δ₂ δ₃ : ℚ) : MvPolynomial (Fin 3) ℚ :=
  lin3Shift 0 1 0 0 δ₁ δ₂ δ₃ * lin3Shift 1 1 1 1 δ₁ δ₂ δ₃ * stepDPoly δ₁ δ₂ δ₃

/-- Shifted degree-6 polynomial $N_2(X_0 + \delta_1, X_1 + \delta_2, X_2 + \delta_3)$ for the
$m_2$-recurrence. -/
noncomputable def thm2N2Poly (δ₁ δ₂ δ₃ : ℚ) : MvPolynomial (Fin 3) ℚ :=
  -(lin3Shift 2 3 3 1 δ₁ δ₂ δ₃ * lin3Shift 1 1 1 1 δ₁ δ₂ δ₃ *
    lin3Shift 1 1 1 0 δ₁ δ₂ δ₃ * stepNPoly δ₁ δ₂ δ₃)

/-- Degree-3 numerator polynomial $P_2(X_0, X_1, X_2)$ of the $I_2$ shift ratio. -/
noncomputable def thm2P2Poly : MvPolynomial (Fin 3) ℚ :=
  lin3 2 3 4 1 * lin3 2 3 4 0 * lin3 2 3 4 (-1)

/-- Degree-3 denominator polynomial $Q_2(X_0, X_1, X_2)$ of the $I_2$ shift ratio. -/
noncomputable def thm2Q2Poly : MvPolynomial (Fin 3) ℚ :=
  lin3 1 2 3 2 * lin3 1 2 3 1 * lin3 0 1 0 (-1)

/-- Common denominator polynomial of $S_1(m_1, m_2, m_3)$ and $S_2(m_1, m_2, m_3)$ of total
degree `14` (`Cgeode.tex:146, 150, 159`). -/
noncomputable def thm2DenM2 : MvPolynomial (Fin 3) ℚ :=
  thm2D2Poly 0 0 0 * stepW2Poly 0 (-1) 0 * thm2Q2Poly

/-- Numerator polynomial of $S_1(m_1, m_2, m_3)$ of total degree `14`
(`Cgeode.tex:146, 150, 159`). -/
noncomputable def thm2Num1M2 : MvPolynomial (Fin 3) ℚ :=
  thm2N2Poly 0 0 0 * stepW2Poly 0 (-1) 0 * thm2Q2Poly +
    stepW2Poly 0 0 0 * thm2D2Poly 0 (-1) 0 * thm2P2Poly

/-- Numerator polynomial of $S_2(m_1, m_2, m_3)$ of total degree `14`
(`Cgeode.tex:146, 150, 159`). -/
noncomputable def thm2Num2M2 : MvPolynomial (Fin 3) ℚ :=
  -(stepW2Poly 0 0 0 * thm2N2Poly 0 (-1) 0 * thm2P2Poly)

theorem hasDegDiagLead_thm2D2Poly (δ₁ δ₂ δ₃ : ℚ) :
    HasDegDiagLead (thm2D2Poly δ₁ δ₂ δ₃) 6 35721 := by
  unfold thm2D2Poly
  have h :=
    ((hasDegDiagLead_lin3Shift 0 1 0 0 δ₁ δ₂ δ₃).mul
      (hasDegDiagLead_lin3Shift 1 1 1 1 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_stepDPoly δ₁ δ₂ δ₃)
  convert h using 1; norm_num

theorem hasDegDiagLead_thm2N2Poly (δ₁ δ₂ δ₃ : ℚ) :
    HasDegDiagLead (thm2N2Poly δ₁ δ₂ δ₃) 6 55296 := by
  unfold thm2N2Poly
  have h :=
    ((((hasDegDiagLead_lin3Shift 2 3 3 1 δ₁ δ₂ δ₃).mul
      (hasDegDiagLead_lin3Shift 1 1 1 1 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_lin3Shift 1 1 1 0 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_stepNPoly δ₁ δ₂ δ₃)).neg
  convert h using 1; norm_num

theorem hasDegDiagLead_thm2P2Poly : HasDegDiagLead thm2P2Poly 3 729 := by
  unfold thm2P2Poly
  have h :=
    ((hasDegDiagLead_lin3 2 3 4 1).mul (hasDegDiagLead_lin3 2 3 4 0)).mul
      (hasDegDiagLead_lin3 2 3 4 (-1))
  convert h using 1; norm_num

theorem hasDegDiagLead_thm2Q2Poly : HasDegDiagLead thm2Q2Poly 3 36 := by
  unfold thm2Q2Poly
  have h :=
    ((hasDegDiagLead_lin3 1 2 3 2).mul (hasDegDiagLead_lin3 1 2 3 1)).mul
      (hasDegDiagLead_lin3 0 1 0 (-1))
  convert h using 1; norm_num

/-- The denominator polynomial `thm2DenM2` of $S_1, S_2$ has exact total degree `14`
(`Cgeode.tex:150`). -/
theorem totalDegree_thm2DenM2 : thm2DenM2.totalDegree = 14 :=
  (((hasDegDiagLead_thm2D2Poly 0 0 0).mul (hasDegDiagLead_stepW2Poly 0 (-1) 0)).mul
    hasDegDiagLead_thm2Q2Poly).totalDegree_eq (by norm_num)

/-- The numerator polynomial `thm2Num1M2` of $S_1$ has exact total degree `14`
(`Cgeode.tex:150`). -/
theorem totalDegree_thm2Num1M2 : thm2Num1M2.totalDegree = 14 :=
  ((((hasDegDiagLead_thm2N2Poly 0 0 0).mul (hasDegDiagLead_stepW2Poly 0 (-1) 0)).mul
    hasDegDiagLead_thm2Q2Poly).add
    (((hasDegDiagLead_stepW2Poly 0 0 0).mul (hasDegDiagLead_thm2D2Poly 0 (-1) 0)).mul
      hasDegDiagLead_thm2P2Poly)).totalDegree_eq (by norm_num)

/-- The numerator polynomial `thm2Num2M2` of $S_2$ has exact total degree `14`
(`Cgeode.tex:150`). -/
theorem totalDegree_thm2Num2M2 : thm2Num2M2.totalDegree = 14 :=
  ((((hasDegDiagLead_stepW2Poly 0 0 0).mul (hasDegDiagLead_thm2N2Poly 0 (-1) 0)).mul
    hasDegDiagLead_thm2P2Poly).neg).totalDegree_eq (by norm_num)

/-- Strict positivity of the denominator `thm2DenM2` for all $m_2 \ge 2$ and $m_1, m_3 \ge 0$. -/
theorem aeval_thm2DenM2_pos (m₁ m₂ m₃ : ℕ) (hm₂ : 2 ≤ m₂) :
    0 < aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2DenM2 := by
  unfold thm2DenM2 thm2D2Poly thm2Q2Poly
  simp only [map_mul, aeval_lin3Shift, aeval_lin3, aeval_stepDPoly, aeval_stepW2Poly, add_zero]
  have hD : 0 < stepDVal m₁ m₂ m₃ := stepDVal_pos (by positivity) (by positivity) (by positivity)
  have hm2_2 : (2 : ℚ) ≤ (m₂ : ℚ) := by exact_mod_cast hm₂
  have hm2_1 : (0 : ℚ) ≤ (m₂ : ℚ) + -1 := by linarith
  have hW2 : 0 < stepW2Val m₁ ((m₂ : ℚ) + -1) m₃ :=
    stepW2Val_pos (by positivity) hm2_1 (by positivity)
  have hm2_pos : (0 : ℚ) < 0 * (m₁ : ℚ) + 1 * (m₂ : ℚ) + 0 * (m₃ : ℚ) + 0 := by linarith
  have hm2_sub_pos : (0 : ℚ) < 0 * (m₁ : ℚ) + 1 * (m₂ : ℚ) + 0 * (m₃ : ℚ) + -1 := by linarith
  positivity

/-- Pure second-order recurrence for $G(m_1, m_2, m_3)$ in $m_2$ (`Cgeode.tex:146, 150, 159`):
for all $m_2 \ge 2$ and $m_1, m_3 \in \mathbb{N}$,
$$G(m_1, m_2, m_3) = S_1(m_1, m_2, m_3) G(m_1, m_2 - 1, m_3) +
  S_2(m_1, m_2, m_3) G(m_1, m_2 - 2, m_3),$$
where $S_1 = \text{thm2Num1M2} / \text{thm2DenM2}$ and
$S_2 = \text{thm2Num2M2} / \text{thm2DenM2}$ have degree `14`. -/
theorem theorem2_recurrence_m2 (m₁ m₂ m₃ : ℕ) (hm₂ : 2 ≤ m₂) :
    geode3 m₁ m₂ m₃ =
      (aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2Num1M2 /
        aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2DenM2) * geode3 m₁ (m₂ - 1) m₃ +
      (aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2Num2M2 /
        aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2DenM2) * geode3 m₁ (m₂ - 2) m₃ := by
  have hden_ne : aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2DenM2 ≠ 0 :=
    ne_of_gt (aeval_thm2DenM2_pos m₁ m₂ m₃ hm₂)
  have hstep1 := geode3_inhom_step_m2 m₁ m₂ m₃ (by omega)
  have hstep2 := geode3_inhom_step_m2 m₁ (m₂ - 1) m₃ (by omega)
  have hsub2 : m₂ - 1 - 1 = m₂ - 2 := by omega
  rw [hsub2] at hstep2
  have hshift := geode3Inhom2_shift m₁ m₂ m₃ (by omega)
  have hm2_cast : (((m₂ - 1 : ℕ) : ℚ)) = (m₂ : ℚ) + -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m₂)]; push_cast; ring
  have hsum1 : (((m₁ + (m₂ - 1) + m₃ + 1 : ℕ) : ℚ)) = (m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) := by
    rw [show m₁ + (m₂ - 1) + m₃ + 1 = m₁ + m₂ + m₃ by omega]; push_cast; ring
  have hsum2 : (((m₁ + (m₂ - 1) + m₃ : ℕ) : ℚ)) = (m₁ : ℚ) + ((m₂ : ℚ) + -1) + (m₃ : ℚ) := by
    rw [show m₁ + (m₂ - 1) + m₃ = m₁ + m₂ + m₃ - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ m₁ + m₂ + m₃)]; push_cast; ring
  have hB2_cast : (((2 * m₁ + 3 * (m₂ - 1) + 3 * m₃ + 1 : ℕ) : ℚ)) =
      2 * (m₁ : ℚ) + 3 * ((m₂ : ℚ) + -1) + 3 * (m₃ : ℚ) + 1 := by
    rw [show 2 * m₁ + 3 * (m₂ - 1) + 3 * m₃ + 1 = 2 * m₁ + 3 * m₂ + 3 * m₃ - 2 by omega,
      Nat.cast_sub (by omega : 2 ≤ 2 * m₁ + 3 * m₂ + 3 * m₃)]; push_cast; ring
  rw [hm2_cast, hsum1, hsum2, hB2_cast] at hstep2
  push_cast at hstep1 hshift
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden_ne]
  unfold thm2DenM2 thm2Num1M2 thm2Num2M2 thm2D2Poly thm2N2Poly thm2P2Poly thm2Q2Poly
  simp only [map_add, map_neg, map_mul, aeval_lin3Shift, aeval_lin3, aeval_stepDPoly,
    aeval_stepNPoly, aeval_stepW2Poly, add_zero]
  linear_combination
    (stepW2Val (m₁ : ℚ) ((m₂ : ℚ) + -1) (m₃ : ℚ) * ((m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 2) *
      ((m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1) * ((m₂ : ℚ) - 1)) * hstep1 -
    (stepW2Val (m₁ : ℚ) (m₂ : ℚ) (m₃ : ℚ) * (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 1) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ)) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) - 1)) * hstep2 +
    (stepW2Val (m₁ : ℚ) (m₂ : ℚ) (m₃ : ℚ) * stepW2Val (m₁ : ℚ) ((m₂ : ℚ) + -1) (m₃ : ℚ)) * hshift

/-!
## Third Recurrence (Coordinate $m_3$, Exact Degree 17)
-/

/-- Scalar evaluation of $W_3(m_1, m_2, m_3)$ at $(x_1, x_2, x_3) \in \mathbb{Q}^3$. -/
def stepW3Val (x₁ x₂ x₃ : ℚ) : ℚ :=
  (x₁ + x₂ + x₃ + 1) * stepNVal x₁ x₂ x₃ *
    ((2 * x₁ + 2 * x₂ + 3 * x₃ + 1) * (2 * x₁ + 3 * x₂ + 4 * x₃ + 1) -
      (2 * x₁ + 3 * x₂ + 3 * x₃ + 1) * (x₁ + 2 * x₂ + 3 * x₃ + 1)) *
    (x₁ + 2 * x₂ + 3 * x₃ + 2) +
  (2 * x₁ + 2 * x₂ + 3 * x₃ + 1) * (2 * x₁ + 3 * x₂ + 4 * x₃ + 2) *
    (2 * x₁ + 3 * x₂ + 4 * x₃ + 1) * stepUVal x₁ x₂ x₃

theorem stepW3Val_def (x₁ x₂ x₃ : ℚ) :
    stepW3Val x₁ x₂ x₃ =
      (x₁ + x₂ + x₃ + 1) * stepNVal x₁ x₂ x₃ *
        ((2 * x₁ + 2 * x₂ + 3 * x₃ + 1) * (2 * x₁ + 3 * x₂ + 4 * x₃ + 1) -
          (2 * x₁ + 3 * x₂ + 3 * x₃ + 1) * (x₁ + 2 * x₂ + 3 * x₃ + 1)) *
        (x₁ + 2 * x₂ + 3 * x₃ + 2) +
      (2 * x₁ + 2 * x₂ + 3 * x₃ + 1) * (2 * x₁ + 3 * x₂ + 4 * x₃ + 2) *
        (2 * x₁ + 3 * x₂ + 4 * x₃ + 1) * stepUVal x₁ x₂ x₃ := by rfl

theorem stepW3Val_pos {x₁ x₂ x₃ : ℚ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) :
    0 < stepW3Val x₁ x₂ x₃ := by
  have hW2 : 0 < stepW2Val x₁ x₂ x₃ := stepW2Val_pos hx₁ hx₂ hx₃
  have hdecomp :
      stepW3Val x₁ x₂ x₃ =
        (2 * x₁ + 2 * x₂ + 3 * x₃ + 1) * (2 * x₁ + 3 * x₂ + 4 * x₃ + 1) *
          stepW2Val x₁ x₂ x₃ +
        2 * (x₁ + x₂ + x₃ + 1) * (2 * x₁ + 3 * x₂ + 3 * x₃ + 3) *
          (2 * x₁ + 3 * x₂ + 3 * x₃ + 2) * (2 * x₁ + 2 * x₂ + 2 * x₃ + 1) *
          (2 * x₁ + 3 * x₂ + 3 * x₃ + 1) * (x₁ + 2 * x₂ + 3 * x₃ + 1) *
          (x₁ + 2 * x₂ + 3 * x₃ + 2) := by
    rw [stepW3Val, stepW2Val, stepNVal_def]
    ring
  rw [hdecomp]
  positivity

/-- Shifted degree-7 polynomial $W_3(X_0 + \delta_1, X_1 + \delta_2, X_2 + \delta_3)$ in
`MvPolynomial (Fin 3) ℚ`. -/
noncomputable def stepW3Poly (δ₁ δ₂ δ₃ : ℚ) : MvPolynomial (Fin 3) ℚ :=
  lin3Shift 1 1 1 1 δ₁ δ₂ δ₃ * stepNPoly δ₁ δ₂ δ₃ *
    (lin3Shift 2 2 3 1 δ₁ δ₂ δ₃ * lin3Shift 2 3 4 1 δ₁ δ₂ δ₃ -
      lin3Shift 2 3 3 1 δ₁ δ₂ δ₃ * lin3Shift 1 2 3 1 δ₁ δ₂ δ₃) *
    lin3Shift 1 2 3 2 δ₁ δ₂ δ₃ +
  lin3Shift 2 2 3 1 δ₁ δ₂ δ₃ * lin3Shift 2 3 4 2 δ₁ δ₂ δ₃ *
    lin3Shift 2 3 4 1 δ₁ δ₂ δ₃ * stepUPoly δ₁ δ₂ δ₃

theorem aeval_stepW3Poly (δ₁ δ₂ δ₃ x₁ x₂ x₃ : ℚ) :
    aeval ![x₁, x₂, x₃] (stepW3Poly δ₁ δ₂ δ₃) = stepW3Val (x₁ + δ₁) (x₂ + δ₂) (x₃ + δ₃) := by
  unfold stepW3Poly stepW3Val
  simp only [map_add, map_sub, map_mul, aeval_lin3Shift, aeval_stepNPoly, aeval_stepUPoly]
  ring

theorem hasDegDiagLead_stepW3Poly (δ₁ δ₂ δ₃ : ℚ) :
    HasDegDiagLead (stepW3Poly δ₁ δ₂ δ₃) 7 9524061 := by
  unfold stepW3Poly
  have h1a :=
    (hasDegDiagLead_lin3Shift 2 2 3 1 δ₁ δ₂ δ₃).mul
      (hasDegDiagLead_lin3Shift 2 3 4 1 δ₁ δ₂ δ₃)
  have h1b :=
    (hasDegDiagLead_lin3Shift 2 3 3 1 δ₁ δ₂ δ₃).mul
      (hasDegDiagLead_lin3Shift 1 2 3 1 δ₁ δ₂ δ₃)
  have h1 :=
    (((hasDegDiagLead_lin3Shift 1 1 1 1 δ₁ δ₂ δ₃).mul
      (hasDegDiagLead_stepNPoly δ₁ δ₂ δ₃)).mul (h1a.sub h1b)).mul
      (hasDegDiagLead_lin3Shift 1 2 3 2 δ₁ δ₂ δ₃)
  have h2 :=
    (((hasDegDiagLead_lin3Shift 2 2 3 1 δ₁ δ₂ δ₃).mul
      (hasDegDiagLead_lin3Shift 2 3 4 2 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_lin3Shift 2 3 4 1 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_stepUPoly δ₁ δ₂ δ₃)
  have h := h1.add h2
  convert h using 1; norm_num

/-- Third inhomogeneous hypergeometric term:
$$I_3(m_1, m_2, m_3) :=
  \frac{(2m_1 + 3m_2 + 4m_3)!}{(m_1 + 2m_2 + 3m_3 + 2)!\, m_1!\, m_2!\, m_3!}
  = \frac{1}{(2m_1 + 3m_2 + 4m_3 + 2)(2m_1 + 3m_2 + 4m_3 + 1)}\, I_1(m_1, m_2, m_3).$$ -/
def geode3Inhom3 (m₁ m₂ m₃ : ℕ) : ℚ :=
  (1 / (((2 * m₁ + 3 * m₂ + 4 * m₃ + 2 : ℕ) : ℚ) * ((2 * m₁ + 3 * m₂ + 4 * m₃ + 1 : ℕ) : ℚ))) *
    geode3Inhom1 m₁ m₂ m₃

theorem geode3Inhom3_def (m₁ m₂ m₃ : ℕ) :
    geode3Inhom3 m₁ m₂ m₃ =
      (1 / (((2 * m₁ + 3 * m₂ + 4 * m₃ + 2 : ℕ) : ℚ) *
        ((2 * m₁ + 3 * m₂ + 4 * m₃ + 1 : ℕ) : ℚ))) * geode3Inhom1 m₁ m₂ m₃ := by
  rfl

private theorem choose_B_m3_sub_two_eq_geode3Inhom1 (m₁ m₂ m₃ : ℕ) :
    ((2 * m₁ + 3 * m₂ + 4 * m₃ + 2 : ℕ) : ℚ) * ((2 * m₁ + 3 * m₂ + 4 * m₃ + 1 : ℕ) : ℚ) *
      ((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
      ((((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃) : ℕ) : ℚ)) =
    ((m₁ + 2 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) * ((m₁ + 2 * m₂ + 3 * m₃ + 1 : ℕ) : ℚ) *
      geode3Inhom1 m₁ m₂ m₃ := by
  have hch :=
    Nat.add_choose_mul_factorial_mul_factorial (m₁ + 2 * m₂ + 3 * m₃) (m₁ + m₂ + m₃)
  have hsum :
      m₁ + 2 * m₂ + 3 * m₃ + (m₁ + m₂ + m₃) = 2 * m₁ + 3 * m₂ + 4 * m₃ := by omega
  rw [hsum] at hch
  have hchQ :
      ((((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃) : ℕ) : ℚ)) *
        (((m₁ + 2 * m₂ + 3 * m₃).factorial : ℕ) : ℚ) *
        (((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) =
      (((2 * m₁ + 3 * m₂ + 4 * m₃).factorial : ℕ) : ℚ) := by
    exact_mod_cast hch
  have h1 : 2 * m₁ + 3 * m₂ + 4 * m₃ + 2 = (2 * m₁ + 3 * m₂ + 4 * m₃) + 1 + 1 := by omega
  have h2 : m₁ + 2 * m₂ + 3 * m₃ + 2 = (m₁ + 2 * m₂ + 3 * m₃) + 1 + 1 := by omega
  rw [geode3Inhom1_def, h1, h2,
    Nat.factorial_succ ((2 * m₁ + 3 * m₂ + 4 * m₃) + 1),
    Nat.factorial_succ (2 * m₁ + 3 * m₂ + 4 * m₃),
    Nat.factorial_succ ((m₁ + 2 * m₂ + 3 * m₃) + 1),
    Nat.factorial_succ (m₁ + 2 * m₂ + 3 * m₃)]
  push_cast
  rw [← hchQ]
  have hf1 : (((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hf2 : ((m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1 + 1) ≠ 0 := by positivity
  have hf3 : ((m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1) ≠ 0 := by positivity
  have hf4 : (((m₁ + 2 * m₂ + 3 * m₃).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hmf :
      (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ)) ≠ 0 := by
    positivity
  field_simp

/-- **First-order inhomogeneous shift recurrence in $m_3$**:
For $m_3 \ge 1$,
$$(2m_1 + 2m_2 + 3m_3 + 1)(m_1 + m_2 + m_3 + 1) D_{\text{step}}(m) G(m_1, m_2, m_3) =
  -(2m_1 + 3m_2 + 3m_3 + 1)(m_1 + m_2 + m_3 + 1)(m_1 + m_2 + m_3) N_{\text{step}}(m)
    G(m_1, m_2, m_3 - 1) +
  W_3(m) I_3(m_1, m_2, m_3).$$ -/
theorem geode3_inhom_step_m3 (m₁ m₂ m₃ : ℕ) (hm₃ : 1 ≤ m₃) :
    (((2 * m₁ + 2 * m₂ + 3 * m₃ + 1 : ℕ) : ℚ) *
      ((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ) * stepDVal m₁ m₂ m₃) * geode3 m₁ m₂ m₃ =
      (-(((2 * m₁ + 3 * m₂ + 3 * m₃ + 1 : ℕ) : ℚ) *
        ((m₁ + m₂ + m₃ + 1 : ℕ) : ℚ) * ((m₁ + m₂ + m₃ : ℕ) : ℚ) * stepNVal m₁ m₂ m₃)) *
        geode3 m₁ m₂ (m₃ - 1) +
      stepW3Val m₁ m₂ m₃ * geode3Inhom3 m₁ m₂ m₃ := by
  have hraw := geode3_step_2210_raw m₁ m₂ m₃
  have hBstep :=
    geode3AuxSum_step_B (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃ + 1)
      (m₁ + m₂ + m₃) m₃ (by omega) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hBstep
  have hBadd : 2 * m₁ + 3 * m₂ + 3 * m₃ + 1 + m₃ = 2 * m₁ + 3 * m₂ + 4 * m₃ + 1 := by omega
  have hm1_coeff : ((2 * (m₁ + m₂ + m₃) + 1 + (m₁ + m₂ + m₃) : ℕ) : ℚ) -
      ((2 * m₁ + 3 * m₂ + 3 * m₃ + 1 : ℕ) : ℚ) = ((m₁ : ℕ) : ℚ) := by push_cast; ring
  rw [hBadd, hm1_coeff] at hBstep
  have hm3_step :=
    geode3AuxSum_step_m3 (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃)
      (m₁ + m₂ + m₃) m₃ (by omega) hm₃ (by omega)
  have hBadd2 : 2 * m₁ + 3 * m₂ + 3 * m₃ + m₃ = 2 * m₁ + 3 * m₂ + 4 * m₃ := by omega
  have hAm3 : 2 * (m₁ + m₂ + m₃) + 1 + m₃ = 2 * m₁ + 2 * m₂ + 3 * m₃ + 1 := by omega
  rw [hBadd2, hAm3] at hm3_step
  have hshift3 :
      (((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
        (((m₃ : ℕ) : ℚ) * geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃)
          (m₁ + m₂ + m₃) (m₃ - 1))) =
      ((m₁ + m₂ + m₃ : ℕ) : ℚ) * geode3 m₁ m₂ (m₃ - 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₃ ≠ 0) with ⟨k, rfl⟩
    rw [Nat.succ_sub_one, geode3_eq_closedForm, geode3ClosedForm_def,
      show 2 * (m₁ + m₂ + k) + 3 = 2 * (m₁ + m₂ + (k + 1)) + 1 by omega,
      show 2 * m₁ + 3 * m₂ + 3 * k + 3 = 2 * m₁ + 3 * m₂ + 3 * (k + 1) by omega,
      show m₁ + m₂ + (k + 1) = m₁ + m₂ + k + 1 by omega,
      Nat.factorial_succ (m₁ + m₂ + k), Nat.factorial_succ k]
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast; field_simp
  have hch1 := choose_B_m3_sub_one_eq_geode3Inhom1 m₁ m₂ m₃
  have hch2 := choose_B_m3_sub_two_eq_geode3Inhom1 m₁ m₂ m₃
  have hI3 : ((2 * m₁ + 3 * m₂ + 4 * m₃ + 2 : ℕ) : ℚ) *
      ((2 * m₁ + 3 * m₂ + 4 * m₃ + 1 : ℕ) : ℚ) * geode3Inhom3 m₁ m₂ m₃ =
      geode3Inhom1 m₁ m₂ m₃ := by
    rw [geode3Inhom3_def, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  have hpos : ((2 * m₁ + 3 * m₂ + 4 * m₃ + 2 : ℕ) : ℚ) *
      ((2 * m₁ + 3 * m₂ + 4 * m₃ + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  unfold stepW3Val
  push_cast at hraw hBstep hm3_step hshift3 hch1 hch2 hI3 ⊢
  linear_combination
    (((2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 2) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 1) *
      (2 * (m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1))) * hraw +
    (((2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 2) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 1) *
      (2 * (m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1) *
      ((m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) + 1) * stepNVal m₁ m₂ m₃) *
      ((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ)))) *
      hBstep -
    (((2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 2) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 1) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1) *
      ((m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) + 1) * stepNVal m₁ m₂ m₃) *
      ((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ)))) *
      hm3_step -
    (((2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 2) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 1) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1) *
      ((m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) + 1) * stepNVal m₁ m₂ m₃)) * hshift3 +
    (((2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 1) *
      (2 * (m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1) *
      ((m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) + 1) * stepNVal m₁ m₂ m₃)) * hch1 -
    (((2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1) *
      ((m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) + 1) * stepNVal m₁ m₂ m₃)) * hch2 -
    (((m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) + 1) * stepNVal m₁ m₂ m₃ *
      ((2 * (m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1) *
        (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 1) -
        (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1) *
          ((m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1)) *
      ((m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 2) +
      (2 * (m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1) *
        (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 2) *
        (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) + 1) * stepUVal m₁ m₂ m₃) * hI3

/-- Hypergeometric shift ratio for `geode3Inhom3` under $m_3 \to m_3 - 1$:
$$(m_1 + 2m_2 + 3m_3 + 2)(m_1 + 2m_2 + 3m_3 + 1)(m_1 + 2m_2 + 3m_3)\, m_3\,
  I_3(m_1, m_2, m_3) =
  (2m_1 + 3m_2 + 4m_3)(2m_1 + 3m_2 + 4m_3 - 1)(2m_1 + 3m_2 + 4m_3 - 2)
  (2m_1 + 3m_2 + 4m_3 - 3)\, I_3(m_1, m_2, m_3 - 1).$$ -/
theorem geode3Inhom3_shift (m₁ m₂ m₃ : ℕ) (hm₃ : 1 ≤ m₃) :
    (((m₁ + 2 * m₂ + 3 * m₃ + 2 : ℕ) : ℚ) *
      ((m₁ + 2 * m₂ + 3 * m₃ + 1 : ℕ) : ℚ) *
      ((m₁ + 2 * m₂ + 3 * m₃ : ℕ) : ℚ) * ((m₃ : ℕ) : ℚ)) *
      geode3Inhom3 m₁ m₂ m₃ =
    (((2 * m₁ + 3 * m₂ + 4 * m₃ : ℕ) : ℚ) *
      (((2 * m₁ + 3 * m₂ + 4 * m₃ : ℕ) : ℚ) - 1) *
      (((2 * m₁ + 3 * m₂ + 4 * m₃ : ℕ) : ℚ) - 2) *
      (((2 * m₁ + 3 * m₂ + 4 * m₃ : ℕ) : ℚ) - 3)) *
      geode3Inhom3 m₁ m₂ (m₃ - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₃ ≠ 0) with ⟨k, rfl⟩
  rw [Nat.succ_sub_one, geode3Inhom3_def, geode3Inhom3_def, geode3Inhom1_def, geode3Inhom1_def,
    show 2 * m₁ + 3 * m₂ + 4 * (k + 1) + 2 = (2 * m₁ + 3 * m₂ + 4 * k + 2) + 1 + 1 + 1 + 1
      by omega,
    show m₁ + 2 * m₂ + 3 * (k + 1) + 2 = (m₁ + 2 * m₂ + 3 * k + 2) + 1 + 1 + 1 by omega,
    Nat.factorial_succ ((2 * m₁ + 3 * m₂ + 4 * k + 2) + 1 + 1 + 1),
    Nat.factorial_succ ((2 * m₁ + 3 * m₂ + 4 * k + 2) + 1 + 1),
    Nat.factorial_succ ((2 * m₁ + 3 * m₂ + 4 * k + 2) + 1),
    Nat.factorial_succ (2 * m₁ + 3 * m₂ + 4 * k + 2),
    Nat.factorial_succ ((m₁ + 2 * m₂ + 3 * k + 2) + 1 + 1),
    Nat.factorial_succ ((m₁ + 2 * m₂ + 3 * k + 2) + 1),
    Nat.factorial_succ (m₁ + 2 * m₂ + 3 * k + 2),
    Nat.factorial_succ k]
  have hmf : ((((m₁ + 2 * m₂ + 3 * k + 2).factorial : ℕ) : ℚ) * ((m₁.factorial : ℕ) : ℚ) *
      ((m₂.factorial : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ)) ≠ 0 := by positivity
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hd1 : ((m₁ + 2 * m₂ + 3 * k + 2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hd2 : ((m₁ + 2 * m₂ + 3 * k + 2 + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hd3 : ((m₁ + 2 * m₂ + 3 * k + 2 + 1 + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hn1 : ((2 * m₁ + 3 * m₂ + 4 * k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hn2 : ((2 * m₁ + 3 * m₂ + 4 * (k + 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hn3 : ((2 * m₁ + 3 * m₂ + 4 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hn4 : ((2 * m₁ + 3 * m₂ + 4 * k + 2 + 1 + 1 + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast; field_simp; ring

/-- Shifted degree-6 polynomial $D_3(X_0 + \delta_1, X_1 + \delta_2, X_2 + \delta_3)$ for the
$m_3$-recurrence. -/
noncomputable def thm2D3Poly (δ₁ δ₂ δ₃ : ℚ) : MvPolynomial (Fin 3) ℚ :=
  lin3Shift 2 2 3 1 δ₁ δ₂ δ₃ * lin3Shift 1 1 1 1 δ₁ δ₂ δ₃ * stepDPoly δ₁ δ₂ δ₃

/-- Shifted degree-6 polynomial $N_3(X_0 + \delta_1, X_1 + \delta_2, X_2 + \delta_3)$ for the
$m_3$-recurrence. -/
noncomputable def thm2N3Poly (δ₁ δ₂ δ₃ : ℚ) : MvPolynomial (Fin 3) ℚ :=
  thm2N2Poly δ₁ δ₂ δ₃

/-- Degree-4 numerator polynomial $P_3(X_0, X_1, X_2)$ of the $I_3$ shift ratio. -/
noncomputable def thm2P3Poly : MvPolynomial (Fin 3) ℚ :=
  lin3 2 3 4 0 * lin3 2 3 4 (-1) * lin3 2 3 4 (-2) * lin3 2 3 4 (-3)

/-- Degree-4 denominator polynomial $Q_3(X_0, X_1, X_2)$ of the $I_3$ shift ratio. -/
noncomputable def thm2Q3Poly : MvPolynomial (Fin 3) ℚ :=
  lin3 1 2 3 2 * lin3 1 2 3 1 * lin3 1 2 3 0 * lin3 0 0 1 0

/-- Common denominator polynomial of $T_1(m_1, m_2, m_3)$ and $T_2(m_1, m_2, m_3)$ of total
degree `17` (`Cgeode.tex:146, 152, 162`). -/
noncomputable def thm2DenM3 : MvPolynomial (Fin 3) ℚ :=
  thm2D3Poly 0 0 0 * stepW3Poly 0 0 (-1) * thm2Q3Poly

/-- Numerator polynomial of $T_1(m_1, m_2, m_3)$ of total degree `17`
(`Cgeode.tex:146, 152, 162`). -/
noncomputable def thm2Num1M3 : MvPolynomial (Fin 3) ℚ :=
  thm2N3Poly 0 0 0 * stepW3Poly 0 0 (-1) * thm2Q3Poly +
    stepW3Poly 0 0 0 * thm2D3Poly 0 0 (-1) * thm2P3Poly

/-- Numerator polynomial of $T_2(m_1, m_2, m_3)$ of total degree `17`
(`Cgeode.tex:146, 152, 162`). -/
noncomputable def thm2Num2M3 : MvPolynomial (Fin 3) ℚ :=
  -(stepW3Poly 0 0 0 * thm2N3Poly 0 0 (-1) * thm2P3Poly)

theorem hasDegDiagLead_thm2D3Poly (δ₁ δ₂ δ₃ : ℚ) :
    HasDegDiagLead (thm2D3Poly δ₁ δ₂ δ₃) 6 250047 := by
  unfold thm2D3Poly
  have h :=
    ((hasDegDiagLead_lin3Shift 2 2 3 1 δ₁ δ₂ δ₃).mul
      (hasDegDiagLead_lin3Shift 1 1 1 1 δ₁ δ₂ δ₃)).mul
      (hasDegDiagLead_stepDPoly δ₁ δ₂ δ₃)
  convert h using 1; norm_num

theorem hasDegDiagLead_thm2N3Poly (δ₁ δ₂ δ₃ : ℚ) :
    HasDegDiagLead (thm2N3Poly δ₁ δ₂ δ₃) 6 55296 :=
  hasDegDiagLead_thm2N2Poly δ₁ δ₂ δ₃

theorem hasDegDiagLead_thm2P3Poly : HasDegDiagLead thm2P3Poly 4 6561 := by
  unfold thm2P3Poly
  have h :=
    (((hasDegDiagLead_lin3 2 3 4 0).mul (hasDegDiagLead_lin3 2 3 4 (-1))).mul
      (hasDegDiagLead_lin3 2 3 4 (-2))).mul (hasDegDiagLead_lin3 2 3 4 (-3))
  convert h using 1; norm_num

theorem hasDegDiagLead_thm2Q3Poly : HasDegDiagLead thm2Q3Poly 4 216 := by
  unfold thm2Q3Poly
  have h :=
    (((hasDegDiagLead_lin3 1 2 3 2).mul (hasDegDiagLead_lin3 1 2 3 1)).mul
      (hasDegDiagLead_lin3 1 2 3 0)).mul (hasDegDiagLead_lin3 0 0 1 0)
  convert h using 1; norm_num

/-- The denominator polynomial `thm2DenM3` of $T_1, T_2$ has exact total degree `17`
(`Cgeode.tex:152`). -/
theorem totalDegree_thm2DenM3 : thm2DenM3.totalDegree = 17 :=
  (((hasDegDiagLead_thm2D3Poly 0 0 0).mul (hasDegDiagLead_stepW3Poly 0 0 (-1))).mul
    hasDegDiagLead_thm2Q3Poly).totalDegree_eq (by norm_num)

/-- The numerator polynomial `thm2Num1M3` of $T_1$ has exact total degree `17`
(`Cgeode.tex:152`). -/
theorem totalDegree_thm2Num1M3 : thm2Num1M3.totalDegree = 17 :=
  ((((hasDegDiagLead_thm2N3Poly 0 0 0).mul (hasDegDiagLead_stepW3Poly 0 0 (-1))).mul
    hasDegDiagLead_thm2Q3Poly).add
    (((hasDegDiagLead_stepW3Poly 0 0 0).mul (hasDegDiagLead_thm2D3Poly 0 0 (-1))).mul
      hasDegDiagLead_thm2P3Poly)).totalDegree_eq (by norm_num)

/-- The numerator polynomial `thm2Num2M3` of $T_2$ has exact total degree `17`
(`Cgeode.tex:152`). -/
theorem totalDegree_thm2Num2M3 : thm2Num2M3.totalDegree = 17 :=
  ((((hasDegDiagLead_stepW3Poly 0 0 0).mul (hasDegDiagLead_thm2N3Poly 0 0 (-1))).mul
    hasDegDiagLead_thm2P3Poly).neg).totalDegree_eq (by norm_num)

/-- Strict positivity of the denominator `thm2DenM3` for all $m_3 \ge 2$ and $m_1, m_2 \ge 0$. -/
theorem aeval_thm2DenM3_pos (m₁ m₂ m₃ : ℕ) (hm₃ : 2 ≤ m₃) :
    0 < aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2DenM3 := by
  unfold thm2DenM3 thm2D3Poly thm2Q3Poly
  simp only [map_mul, aeval_lin3Shift, aeval_lin3, aeval_stepDPoly, aeval_stepW3Poly, add_zero]
  have hD : 0 < stepDVal m₁ m₂ m₃ := stepDVal_pos (by positivity) (by positivity) (by positivity)
  have hm3_2 : (2 : ℚ) ≤ (m₃ : ℚ) := by exact_mod_cast hm₃
  have hm3_1 : (0 : ℚ) ≤ (m₃ : ℚ) + -1 := by linarith
  have hW3 : 0 < stepW3Val m₁ m₂ ((m₃ : ℚ) + -1) :=
    stepW3Val_pos (by positivity) (by positivity) hm3_1
  have hm3_pos : (0 : ℚ) < 0 * (m₁ : ℚ) + 0 * (m₂ : ℚ) + 1 * (m₃ : ℚ) + 0 := by linarith
  have hq3_pos : (0 : ℚ) < 1 * (m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 0 := by linarith
  positivity

/-- Pure second-order recurrence for $G(m_1, m_2, m_3)$ in $m_3$ (`Cgeode.tex:146, 152, 162`):
for all $m_3 \ge 2$ and $m_1, m_2 \in \mathbb{N}$,
$$G(m_1, m_2, m_3) = T_1(m_1, m_2, m_3) G(m_1, m_2, m_3 - 1) +
  T_2(m_1, m_2, m_3) G(m_1, m_2, m_3 - 2),$$
where $T_1 = \text{thm2Num1M3} / \text{thm2DenM3}$ and
$T_2 = \text{thm2Num2M3} / \text{thm2DenM3}$ have degree `17`. -/
theorem theorem2_recurrence_m3 (m₁ m₂ m₃ : ℕ) (hm₃ : 2 ≤ m₃) :
    geode3 m₁ m₂ m₃ =
      (aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2Num1M3 /
        aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2DenM3) * geode3 m₁ m₂ (m₃ - 1) +
      (aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2Num2M3 /
        aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2DenM3) * geode3 m₁ m₂ (m₃ - 2) := by
  have hden_ne : aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] thm2DenM3 ≠ 0 :=
    ne_of_gt (aeval_thm2DenM3_pos m₁ m₂ m₃ hm₃)
  have hstep1 := geode3_inhom_step_m3 m₁ m₂ m₃ (by omega)
  have hstep2 := geode3_inhom_step_m3 m₁ m₂ (m₃ - 1) (by omega)
  have hsub2 : m₃ - 1 - 1 = m₃ - 2 := by omega
  rw [hsub2] at hstep2
  have hshift := geode3Inhom3_shift m₁ m₂ m₃ (by omega)
  have hm3_cast : (((m₃ - 1 : ℕ) : ℚ)) = (m₃ : ℚ) + -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m₃)]; push_cast; ring
  have hsum1 : (((m₁ + m₂ + (m₃ - 1) + 1 : ℕ) : ℚ)) = (m₁ : ℚ) + (m₂ : ℚ) + (m₃ : ℚ) := by
    rw [show m₁ + m₂ + (m₃ - 1) + 1 = m₁ + m₂ + m₃ by omega]; push_cast; ring
  have hsum2 : (((m₁ + m₂ + (m₃ - 1) : ℕ) : ℚ)) = (m₁ : ℚ) + (m₂ : ℚ) + ((m₃ : ℚ) + -1) := by
    rw [show m₁ + m₂ + (m₃ - 1) = m₁ + m₂ + m₃ - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ m₁ + m₂ + m₃)]; push_cast; ring
  have hA3_cast : (((2 * m₁ + 2 * m₂ + 3 * (m₃ - 1) + 1 : ℕ) : ℚ)) =
      2 * (m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * ((m₃ : ℚ) + -1) + 1 := by
    rw [show 2 * m₁ + 2 * m₂ + 3 * (m₃ - 1) + 1 = 2 * m₁ + 2 * m₂ + 3 * m₃ - 2 by omega,
      Nat.cast_sub (by omega : 2 ≤ 2 * m₁ + 2 * m₂ + 3 * m₃)]; push_cast; ring
  have hB3_cast : (((2 * m₁ + 3 * m₂ + 3 * (m₃ - 1) + 1 : ℕ) : ℚ)) =
      2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 3 * ((m₃ : ℚ) + -1) + 1 := by
    rw [show 2 * m₁ + 3 * m₂ + 3 * (m₃ - 1) + 1 = 2 * m₁ + 3 * m₂ + 3 * m₃ - 2 by omega,
      Nat.cast_sub (by omega : 2 ≤ 2 * m₁ + 3 * m₂ + 3 * m₃)]; push_cast; ring
  rw [hm3_cast, hsum1, hsum2, hA3_cast, hB3_cast] at hstep2
  push_cast at hstep1 hshift
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden_ne]
  unfold thm2DenM3 thm2Num1M3 thm2Num2M3 thm2D3Poly thm2N3Poly thm2N2Poly thm2P3Poly thm2Q3Poly
  simp only [map_add, map_neg, map_mul, aeval_lin3Shift, aeval_lin3, aeval_stepDPoly,
    aeval_stepNPoly, aeval_stepW3Poly, add_zero]
  linear_combination
    (stepW3Val (m₁ : ℚ) (m₂ : ℚ) ((m₃ : ℚ) + -1) * ((m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 2) *
      ((m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ) + 1) *
      ((m₁ : ℚ) + 2 * (m₂ : ℚ) + 3 * (m₃ : ℚ)) * (m₃ : ℚ)) * hstep1 -
    (stepW3Val (m₁ : ℚ) (m₂ : ℚ) (m₃ : ℚ) * (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ)) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) - 1) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) - 2) *
      (2 * (m₁ : ℚ) + 3 * (m₂ : ℚ) + 4 * (m₃ : ℚ) - 3)) * hstep2 +
    (stepW3Val (m₁ : ℚ) (m₂ : ℚ) (m₃ : ℚ) * stepW3Val (m₁ : ℚ) (m₂ : ℚ) ((m₃ : ℚ) + -1)) * hshift

/-- Combined pure second-order linear recurrences for $G(m_1, m_2, m_3)$ (`Cgeode.tex:146-163`):
there exist trivariate numerator and denominator polynomials
$P_{R,1}, P_{R,2}, Q_R, P_{S,1}, P_{S,2}, Q_S, P_{T,1}, P_{T,2}, Q_T \in \mathbb{Q}[m_1, m_2, m_3]$
(`MvPolynomial (Fin 3) ℚ`) such that:
1. $P_{R,1}, P_{R,2}, Q_R$ each have exact total degree `11`,
2. $P_{S,1}, P_{S,2}, Q_S$ each have exact total degree `14`,
3. $P_{T,1}, P_{T,2}, Q_T$ each have exact total degree `17`,
and the rational functions $R_i = P_{R,i}/Q_R$, $S_i = P_{S,i}/Q_S$, $T_i = P_{T,i}/Q_T$ have
strictly positive denominators and satisfy the pure second-order linear recurrences for
$G(m_1, m_2, m_3)$ in $m_1$, $m_2$, and $m_3$ respectively. -/
theorem theorem2 :
    ∃ (PR₁ PR₂ QR PS₁ PS₂ QS PT₁ PT₂ QT : MvPolynomial (Fin 3) ℚ),
      PR₁.totalDegree = 11 ∧ PR₂.totalDegree = 11 ∧ QR.totalDegree = 11 ∧
      PS₁.totalDegree = 14 ∧ PS₂.totalDegree = 14 ∧ QS.totalDegree = 14 ∧
      PT₁.totalDegree = 17 ∧ PT₂.totalDegree = 17 ∧ QT.totalDegree = 17 ∧
      (∀ m₁ m₂ m₃ : ℕ, 2 ≤ m₁ →
        0 < aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] QR ∧
        geode3 m₁ m₂ m₃ =
          (aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] PR₁ /
            aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] QR) * geode3 (m₁ - 1) m₂ m₃ +
          (aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] PR₂ /
            aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] QR) * geode3 (m₁ - 2) m₂ m₃) ∧
      (∀ m₁ m₂ m₃ : ℕ, 2 ≤ m₂ →
        0 < aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] QS ∧
        geode3 m₁ m₂ m₃ =
          (aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] PS₁ /
            aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] QS) * geode3 m₁ (m₂ - 1) m₃ +
          (aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] PS₂ /
            aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] QS) * geode3 m₁ (m₂ - 2) m₃) ∧
      (∀ m₁ m₂ m₃ : ℕ, 2 ≤ m₃ →
        0 < aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] QT ∧
        geode3 m₁ m₂ m₃ =
          (aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] PT₁ /
            aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] QT) * geode3 m₁ m₂ (m₃ - 1) +
          (aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] PT₂ /
            aeval ![(m₁ : ℚ), (m₂ : ℚ), (m₃ : ℚ)] QT) * geode3 m₁ m₂ (m₃ - 2)) :=
  ⟨thm2Num1M1, thm2Num2M1, thm2DenM1,
    thm2Num1M2, thm2Num2M2, thm2DenM2,
    thm2Num1M3, thm2Num2M3, thm2DenM3,
    totalDegree_thm2Num1M1, totalDegree_thm2Num2M1, totalDegree_thm2DenM1,
    totalDegree_thm2Num1M2, totalDegree_thm2Num2M2, totalDegree_thm2DenM2,
    totalDegree_thm2Num1M3, totalDegree_thm2Num2M3, totalDegree_thm2DenM3,
    fun m₁ m₂ m₃ hm₁ => ⟨aeval_thm2DenM1_pos m₁ m₂ m₃ hm₁, theorem2_recurrence_m1 m₁ m₂ m₃ hm₁⟩,
    fun m₁ m₂ m₃ hm₂ => ⟨aeval_thm2DenM2_pos m₁ m₂ m₃ hm₂, theorem2_recurrence_m2 m₁ m₂ m₃ hm₂⟩,
    fun m₁ m₂ m₃ hm₃ => ⟨aeval_thm2DenM3_pos m₁ m₂ m₃ hm₃, theorem2_recurrence_m3 m₁ m₂ m₃ hm₃⟩⟩

end Papers.arxiv_2508_10245
