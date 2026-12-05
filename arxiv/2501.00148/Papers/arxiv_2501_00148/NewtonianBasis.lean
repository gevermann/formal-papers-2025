module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natig Atakishiyev, "On the eigenvectors of
   the 5D discrete Fourier transform number operator in Newtonian basis", arXiv:2501.00148 (v1),
   https://arxiv.org/abs/2501.00148v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00148.CompanionBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Newtonian Basis Matrix Polynomials for the 5D Number Operator (`arXiv:2501.00148v1`)

This module formalizes Section 4, Step $3^\circ$ of `arXiv:2501.00148v1`: the Newtonian basis
matrix polynomials $\mathcal{P}_n(X_5)$ with interpolation nodes
$M_0 = -M_2 = -\mathcal{B}^{(s)}$ and $M_1 = -M_3 = s_2^{-1}\mathcal{B}^{(a)}$, the polynomial
representations $f_n = d_n^{-1} \mathcal{P}_n(X_5) f_0$, and their orthogonality relations
$(\mathcal{P}_k(X_5) f_0, \mathcal{P}_l(X_5) f_0) = d_k^2 \delta_{kl}$.

## Main declarations

* `Papers.arxiv_2501_00148.newtonNode`, `Papers.arxiv_2501_00148.newtonPoly`,
  `Papers.arxiv_2501_00148.newtonScale`: the Newtonian interpolation nodes, matrix polynomials
  $\mathcal{P}_n(X_5)$, and normalization constants $d_n$.
* `Papers.arxiv_2501_00148.eigenvec_eq_newtonPoly_mulVec_f₀`,
  `Papers.arxiv_2501_00148.newtonPoly_mulVec_f₀_orthogonal`: Newtonian basis representation
  and orthogonality relations.

## Source correspondence

* Section 4, Step $3^\circ$ (`\label{f1P1}`--`\label{PnOrt}`): `newtonNode`, `newtonPoly`,
  `newtonScale`, `newtonScale_two_eq`, `newtonScale_three_eq`, `newtonScale_four_eq`,
  `eigenvec_eq_newtonPoly_mulVec_f₀`, `newtonPoly_mulVec_f₀_orthogonal`.

## Formalization Notes

* Section 4, Step $3^\circ$ (Eqs. `(\ref{fng})` and `(\ref{PnOrt})`): writing
  $d_k = \eta \prod_{j=1}^k (2\lambda_j)^{1/2}$ yields $d_0^2 = \eta^2 \ne 1$ at $k = l = 0$,
  whereas $(\mathcal{P}_0(X_5) f_0, \mathcal{P}_0(X_5) f_0) = (f_0, f_0) = 1$
  (`errata_newton_zero_scale`).
-/

@[expose] public section

namespace Papers.arxiv_2501_00148

open Complex Matrix
open scoped Matrix


/-! ### Step $3^\circ$ (Section 4): Newtonian basis matrix polynomials $\mathcal{P}_n(X_5)$ -/

/-- Interpolation node matrices $M_0, M_1, M_2, M_3$. -/
noncomputable def newtonNode : Fin 4 → Matrix (Fin 5) (Fin 5) ℂ
  | 0 => -ℬ_sym
  | 1 => (s 2 : ℂ)⁻¹ • ℬ_anti
  | 2 => ℬ_sym
  | 3 => -((s 2 : ℂ)⁻¹ • ℬ_anti)

@[simp] lemma newtonNode_zero : newtonNode 0 = -ℬ_sym := rfl
@[simp] lemma newtonNode_one : newtonNode 1 = (s 2 : ℂ)⁻¹ • ℬ_anti := rfl
@[simp] lemma newtonNode_two : newtonNode 2 = ℬ_sym := rfl
@[simp] lemma newtonNode_three : newtonNode 3 = -((s 2 : ℂ)⁻¹ • ℬ_anti) := rfl

lemma newtonNode_two_eq_neg : newtonNode 2 = -newtonNode 0 := by simp
lemma newtonNode_three_eq_neg : newtonNode 3 = -newtonNode 1 := by simp

/-- Newtonian basis matrix polynomials $\mathcal{P}_n(X_5)$ for $n = 0, 1, 2, 3, 4$
(`\label{f1P1}`--`\label{P4}`). -/
noncomputable def newtonPoly : Fin 5 → Matrix (Fin 5) (Fin 5) ℂ
  | 0 => 1
  | 1 => X₅ - newtonNode 0
  | 2 => (X₅ - newtonNode 1) * (X₅ - newtonNode 0)
  | 3 => (X₅ - newtonNode 2) * (X₅ - newtonNode 1) * (X₅ - newtonNode 0)
  | 4 => (X₅ - newtonNode 3) * (X₅ - newtonNode 2) * (X₅ - newtonNode 1) * (X₅ - newtonNode 0)

@[simp] lemma newtonPoly_zero : newtonPoly 0 = 1 := rfl
@[simp] lemma newtonPoly_one : newtonPoly 1 = X₅ + ℬ_sym := by
  simp [newtonPoly, sub_neg_eq_add]
@[simp] lemma newtonPoly_two : newtonPoly 2 = (X₅ - (s 2 : ℂ)⁻¹ • ℬ_anti) * (X₅ + ℬ_sym) := by
  simp [newtonPoly, sub_neg_eq_add]
@[simp] lemma newtonPoly_three :
    newtonPoly 3 = (X₅ - ℬ_sym) * (X₅ - (s 2 : ℂ)⁻¹ • ℬ_anti) * (X₅ + ℬ_sym) := by
  simp [newtonPoly, sub_neg_eq_add]
@[simp] lemma newtonPoly_four :
    newtonPoly 4 =
      (X₅ + (s 2 : ℂ)⁻¹ • ℬ_anti) * (X₅ - ℬ_sym) * (X₅ - (s 2 : ℂ)⁻¹ • ℬ_anti) *
        (X₅ + ℬ_sym) := by
  simp [newtonPoly, sub_neg_eq_add]

/-- Normalization constants $d_0 = 1$ and $d_n = \eta \prod_{k=1}^n \sqrt{2\lambda_k}$
for $n = 1, 2, 3, 4$ (`\label{f1P1}`--`\label{fng}`). -/
noncomputable def newtonScale : Fin 5 → ℝ
  | 0 => 1
  | 1 => η * Real.sqrt (2 * eigval 1)
  | 2 => η * Real.sqrt (2 * eigval 1) * Real.sqrt (2 * eigval 2)
  | 3 => η * Real.sqrt (2 * eigval 1) * Real.sqrt (2 * eigval 2) * Real.sqrt (2 * eigval 3)
  | 4 => η * Real.sqrt (2 * eigval 1) * Real.sqrt (2 * eigval 2) * Real.sqrt (2 * eigval 3) *
      Real.sqrt (2 * eigval 4)

@[simp] lemma newtonScale_zero : newtonScale 0 = 1 := rfl
@[simp] lemma newtonScale_one : newtonScale 1 = η * Real.sqrt (2 * eigval 1) := rfl
@[simp] lemma newtonScale_two :
    newtonScale 2 = η * Real.sqrt (2 * eigval 1) * Real.sqrt (2 * eigval 2) := rfl
@[simp] lemma newtonScale_three :
    newtonScale 3 =
      η * Real.sqrt (2 * eigval 1) * Real.sqrt (2 * eigval 2) * Real.sqrt (2 * eigval 3) := rfl
@[simp] lemma newtonScale_four :
    newtonScale 4 =
      η * Real.sqrt (2 * eigval 1) * Real.sqrt (2 * eigval 2) * Real.sqrt (2 * eigval 3) *
        Real.sqrt (2 * eigval 4) := rfl

lemma newtonScale_two_eq : newtonScale 2 = 2 * η * Real.sqrt (eigval 1 * eigval 2) := by
  rw [newtonScale_two]
  have h1 : Real.sqrt (2 * eigval 1) = Real.sqrt 2 * Real.sqrt (eigval 1) :=
    Real.sqrt_mul two_pos.le _
  have h2 : Real.sqrt (2 * eigval 2) = Real.sqrt 2 * Real.sqrt (eigval 2) :=
    Real.sqrt_mul two_pos.le _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have h12 : Real.sqrt (eigval 1) * Real.sqrt (eigval 2) = Real.sqrt (eigval 1 * eigval 2) :=
    (Real.sqrt_mul eigval_one_pos.le _).symm
  rw [h1, h2]
  calc
    η * (Real.sqrt 2 * Real.sqrt (eigval 1)) * (Real.sqrt 2 * Real.sqrt (eigval 2))
        = (Real.sqrt 2 * Real.sqrt 2) * η * (Real.sqrt (eigval 1) * Real.sqrt (eigval 2)) := by
          ring
    _ = 2 * η * Real.sqrt (eigval 1 * eigval 2) := by rw [hsq, h12]

lemma newtonScale_three_eq :
    newtonScale 3 = η * Real.sqrt (2 ^ 3 * eigval 1 * eigval 2 * eigval 3) := by
  rw [newtonScale_three]
  have hp1 : 0 < 2 * eigval 1 := mul_pos two_pos eigval_one_pos
  have hp2 : 0 < 2 * eigval 2 := mul_pos two_pos eigval_two_pos
  have h12 : Real.sqrt (2 * eigval 1) * Real.sqrt (2 * eigval 2) =
      Real.sqrt ((2 * eigval 1) * (2 * eigval 2)) :=
    (Real.sqrt_mul hp1.le _).symm
  have h123 : Real.sqrt ((2 * eigval 1) * (2 * eigval 2)) * Real.sqrt (2 * eigval 3) =
      Real.sqrt (((2 * eigval 1) * (2 * eigval 2)) * (2 * eigval 3)) :=
    (Real.sqrt_mul (mul_pos hp1 hp2).le _).symm
  calc
    η * Real.sqrt (2 * eigval 1) * Real.sqrt (2 * eigval 2) * Real.sqrt (2 * eigval 3)
        = η * ((Real.sqrt (2 * eigval 1) * Real.sqrt (2 * eigval 2)) *
            Real.sqrt (2 * eigval 3)) := by ring
    _ = η * Real.sqrt (((2 * eigval 1) * (2 * eigval 2)) * (2 * eigval 3)) := by rw [h12, h123]
    _ = η * Real.sqrt (2 ^ 3 * eigval 1 * eigval 2 * eigval 3) := by congr 2; ring

lemma newtonScale_four_eq :
    newtonScale 4 = 4 * η * Real.sqrt (eigval 1 * eigval 2 * eigval 3 * eigval 4) := by
  rw [newtonScale_four]
  have h1 : Real.sqrt (2 * eigval 1) = Real.sqrt 2 * Real.sqrt (eigval 1) :=
    Real.sqrt_mul two_pos.le _
  have h2 : Real.sqrt (2 * eigval 2) = Real.sqrt 2 * Real.sqrt (eigval 2) :=
    Real.sqrt_mul two_pos.le _
  have h3 : Real.sqrt (2 * eigval 3) = Real.sqrt 2 * Real.sqrt (eigval 3) :=
    Real.sqrt_mul two_pos.le _
  have h4 : Real.sqrt (2 * eigval 4) = Real.sqrt 2 * Real.sqrt (eigval 4) :=
    Real.sqrt_mul two_pos.le _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have h12 : Real.sqrt (eigval 1) * Real.sqrt (eigval 2) = Real.sqrt (eigval 1 * eigval 2) :=
    (Real.sqrt_mul eigval_one_pos.le _).symm
  have h123 : Real.sqrt (eigval 1 * eigval 2) * Real.sqrt (eigval 3) =
      Real.sqrt (eigval 1 * eigval 2 * eigval 3) :=
    (Real.sqrt_mul (mul_pos eigval_one_pos eigval_two_pos).le _).symm
  have h1234 : Real.sqrt (eigval 1 * eigval 2 * eigval 3) * Real.sqrt (eigval 4) =
      Real.sqrt (eigval 1 * eigval 2 * eigval 3 * eigval 4) :=
    (Real.sqrt_mul (mul_pos (mul_pos eigval_one_pos eigval_two_pos) eigval_three_pos).le _).symm
  rw [h1, h2, h3, h4]
  calc
    η * (Real.sqrt 2 * Real.sqrt (eigval 1)) * (Real.sqrt 2 * Real.sqrt (eigval 2)) *
        (Real.sqrt 2 * Real.sqrt (eigval 3)) * (Real.sqrt 2 * Real.sqrt (eigval 4))
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2) * η *
            (((Real.sqrt (eigval 1) * Real.sqrt (eigval 2)) * Real.sqrt (eigval 3)) *
              Real.sqrt (eigval 4)) := by ring
    _ = 4 * η * Real.sqrt (eigval 1 * eigval 2 * eigval 3 * eigval 4) := by
          rw [hsq, h12, h123, h1234]; ring

private lemma newtonScale_pos (m : Fin 5) : 0 < newtonScale m := by
  have hp1 : 0 < Real.sqrt (2 * eigval 1) := Real.sqrt_pos.mpr (mul_pos two_pos eigval_one_pos)
  have hp2 : 0 < Real.sqrt (2 * eigval 2) := Real.sqrt_pos.mpr (mul_pos two_pos eigval_two_pos)
  have hp3 : 0 < Real.sqrt (2 * eigval 3) := Real.sqrt_pos.mpr (mul_pos two_pos eigval_three_pos)
  have hp4 : 0 < Real.sqrt (2 * eigval 4) := Real.sqrt_pos.mpr (mul_pos two_pos eigval_four_pos)
  fin_cases m
  · exact zero_lt_one
  · exact mul_pos η_pos hp1
  · exact mul_pos (mul_pos η_pos hp1) hp2
  · exact mul_pos (mul_pos (mul_pos η_pos hp1) hp2) hp3
  · exact mul_pos (mul_pos (mul_pos (mul_pos η_pos hp1) hp2) hp3) hp4

/-- Newtonian basis polynomial representation $f_n = d_n^{-1} \mathcal{P}_n(X_5) f_0$
(`\label{f1P1}`--`\label{P4}`). -/
theorem eigenvec_eq_newtonPoly_mulVec_f₀ (n : Fin 5) :
    eigenvec n = ((newtonScale n : ℝ) : ℂ)⁻¹ • (newtonPoly n).mulVec f₀ := by
  have hP0 : (newtonPoly 0).mulVec f₀ = ((newtonScale 0 : ℝ) : ℂ) • f₀ := by
    simp
  have hP1 : (newtonPoly 1).mulVec f₀ = ((newtonScale 1 : ℝ) : ℂ) • f₁ := by
    have h0 : A₅ᵀ.mulVec f₀ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (newtonPoly 1).mulVec f₀ := by
      rw [f₀_eq_f₀Unnorm, A₅_transpose_mulVec_of_isPdSymmetric_of_Φ₅_fix
        (isPdSymmetric_f₀Unnorm _) (Φ₅_mulVec_f₀Unnorm _), newtonPoly_one]
    rw [A₅_transpose_mulVec_f₀] at h0
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 1) : ℂ) =
        (Real.sqrt (2 * eigval 1) : ℂ) := by
      exact_mod_cast (Real.sqrt_mul two_pos.le (eigval 1)).symm
    rw [newtonScale_one, Complex.ofReal_mul, ← hsq2]
    ext k
    have hk := congrFun h0 k
    simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
    have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
    calc
      (newtonPoly 1).mulVec f₀ k
          = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (newtonPoly 1).mulVec f₀ k) := by
            rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
      _ = ((Real.sqrt 2 : ℝ) : ℂ) * ((η : ℂ) * (Real.sqrt (eigval 1) : ℂ) * f₁ k) := by
            rw [← hk]
      _ = (η : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 1) : ℂ)) * f₁ k := by ring
  have hP2 : (newtonPoly 2).mulVec f₀ = ((newtonScale 2 : ℝ) : ℂ) • f₂ := by
    have h1 : A₅ᵀ.mulVec f₁ =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X₅ - (s 2 : ℂ)⁻¹ • ℬ_anti).mulVec f₁ := by
      rw [A₅_transpose_mulVec_of_isPdAntisymmetric_of_Φ₅_I isPdAntisymmetric_f₁ Φ₅_mulVec_f₁]
    rw [A₅_transpose_mulVec_f₁] at h1
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 2) : ℂ) =
        (Real.sqrt (2 * eigval 2) : ℂ) := by
      exact_mod_cast (Real.sqrt_mul two_pos.le (eigval 2)).symm
    have hstep : (X₅ - (s 2 : ℂ)⁻¹ • ℬ_anti).mulVec f₁ =
        ((Real.sqrt (2 * eigval 2) : ℝ) : ℂ) • f₂ := by
      rw [← hsq2]
      ext k
      have hk := congrFun h1 k
      simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
      have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
      calc
        (X₅ - (s 2 : ℂ)⁻¹ • ℬ_anti).mulVec f₁ k
            = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                (X₅ - (s 2 : ℂ)⁻¹ • ℬ_anti).mulVec f₁ k) := by
              rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
        _ = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (eigval 2) : ℂ) * f₂ k) := by rw [← hk]
        _ = ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 2) : ℂ) * f₂ k := by ring
    rw [newtonPoly_two, ← Matrix.mulVec_mulVec, ← newtonPoly_one, hP1, Matrix.mulVec_smul,
      hstep, smul_smul, newtonScale_one, newtonScale_two]
    push_cast
    rfl
  have hP3 : (newtonPoly 3).mulVec f₀ = ((newtonScale 3 : ℝ) : ℂ) • f₃ := by
    have h2 : A₅ᵀ.mulVec f₂ =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X₅ - ℬ_sym).mulVec f₂ := by
      rw [A₅_transpose_mulVec_of_isPdSymmetric_of_Φ₅_neg isPdSymmetric_f₂ Φ₅_mulVec_f₂]
    rw [A₅_transpose_mulVec_f₂] at h2
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 3) : ℂ) =
        (Real.sqrt (2 * eigval 3) : ℂ) := by
      exact_mod_cast (Real.sqrt_mul two_pos.le (eigval 3)).symm
    have hstep : (X₅ - ℬ_sym).mulVec f₂ = ((Real.sqrt (2 * eigval 3) : ℝ) : ℂ) • f₃ := by
      rw [← hsq2]
      ext k
      have hk := congrFun h2 k
      simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
      have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
      calc
        (X₅ - ℬ_sym).mulVec f₂ k
            = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                (X₅ - ℬ_sym).mulVec f₂ k) := by
              rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
        _ = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (eigval 3) : ℂ) * f₃ k) := by rw [← hk]
        _ = ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 3) : ℂ) * f₃ k := by ring
    have hp3 : newtonPoly 3 = (X₅ - ℬ_sym) * newtonPoly 2 := by
      simp [newtonPoly_three, newtonPoly_two, mul_assoc]
    rw [hp3, ← Matrix.mulVec_mulVec, hP2, Matrix.mulVec_smul,
      hstep, smul_smul, newtonScale_three, ← newtonScale_two, Complex.ofReal_mul]
  have hP4 : (newtonPoly 4).mulVec f₀ = ((newtonScale 4 : ℝ) : ℂ) • f₄ := by
    have h3 : A₅ᵀ.mulVec f₃ =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (X₅ + (s 2 : ℂ)⁻¹ • ℬ_anti).mulVec f₃ := by
      rw [A₅_transpose_mulVec_of_isPdAntisymmetric_of_Φ₅_neg_I
        isPdAntisymmetric_f₃ Φ₅_mulVec_f₃]
    rw [A₅_transpose_mulVec_f₃_eq] at h3
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 4) : ℂ) =
        (Real.sqrt (2 * eigval 4) : ℂ) := by
      exact_mod_cast (Real.sqrt_mul two_pos.le (eigval 4)).symm
    have hstep : (X₅ + (s 2 : ℂ)⁻¹ • ℬ_anti).mulVec f₃ =
        ((Real.sqrt (2 * eigval 4) : ℝ) : ℂ) • f₄ := by
      rw [← hsq2]
      ext k
      have hk := congrFun h3 k
      simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
      have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
      calc
        (X₅ + (s 2 : ℂ)⁻¹ • ℬ_anti).mulVec f₃ k
            = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                (X₅ + (s 2 : ℂ)⁻¹ • ℬ_anti).mulVec f₃ k) := by
              rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
        _ = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (eigval 4) : ℂ) * f₄ k) := by rw [← hk]
        _ = ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt (eigval 4) : ℂ) * f₄ k := by ring
    have hp4 : newtonPoly 4 = (X₅ + (s 2 : ℂ)⁻¹ • ℬ_anti) * newtonPoly 3 := by
      simp [newtonPoly_four, newtonPoly_three, mul_assoc]
    rw [hp4, ← Matrix.mulVec_mulVec, hP3, Matrix.mulVec_smul,
      hstep, smul_smul, newtonScale_four, ← newtonScale_three, Complex.ofReal_mul]
  have hne : ∀ m : Fin 5, ((newtonScale m : ℝ) : ℂ) ≠ 0 := fun m ↦
    by exact_mod_cast (newtonScale_pos m).ne'
  fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [eigenvec_zero, hP0, inv_smul_smul₀ (hne 0)]
  · rw [eigenvec_one, hP1, inv_smul_smul₀ (hne 1)]
  · rw [eigenvec_two, hP2, inv_smul_smul₀ (hne 2)]
  · rw [eigenvec_three, hP3, inv_smul_smul₀ (hne 3)]
  · rw [eigenvec_four, hP4, inv_smul_smul₀ (hne 4)]

/-- Orthogonality $(\mathcal{P}_k(X_5) f_0, \mathcal{P}_l(X_5) f_0) = d_k^2 \delta_{k,l}$
of the Newtonian basis matrix polynomials. -/
theorem newtonPoly_mulVec_f₀_orthogonal (k l : Fin 5) :
    star ((newtonPoly k).mulVec f₀) ⬝ᵥ ((newtonPoly l).mulVec f₀) =
      if k = l then ((newtonScale k : ℝ) : ℂ) ^ 2 else 0 := by
  have hne : ∀ m : Fin 5, ((newtonScale m : ℝ) : ℂ) ≠ 0 := fun m ↦
    by exact_mod_cast (newtonScale_pos m).ne'
  have hPk : (newtonPoly k).mulVec f₀ = ((newtonScale k : ℝ) : ℂ) • eigenvec k := by
    rw [eigenvec_eq_newtonPoly_mulVec_f₀ k, smul_inv_smul₀ (hne k)]
  have hPl : (newtonPoly l).mulVec f₀ = ((newtonScale l : ℝ) : ℂ) • eigenvec l := by
    rw [eigenvec_eq_newtonPoly_mulVec_f₀ l, smul_inv_smul₀ (hne l)]
  rw [hPk, hPl]
  have hor := eigenvec_orthonormal k l
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, RCLike.star_def,
    Complex.conj_ofReal] at hor ⊢
  calc
    ∑ i : Fin 5, (starRingEnd ℂ) (eigenvec k i) * ((newtonScale k : ℝ) : ℂ) *
        (((newtonScale l : ℝ) : ℂ) * eigenvec l i)
        = ((newtonScale k : ℝ) : ℂ) * ((newtonScale l : ℝ) : ℂ) *
            ∑ i : Fin 5, (starRingEnd ℂ) (eigenvec k i) * eigenvec l i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ((newtonScale k : ℝ) : ℂ) * ((newtonScale l : ℝ) : ℂ) * (if k = l then 1 else 0) := by
          rw [hor]
    _ = if k = l then ((newtonScale k : ℝ) : ℂ) ^ 2 else 0 := by
          split_ifs with hkl
          · subst hkl; ring
          · ring

/-! ### Compiled-source discrepancy counterexamples (Section 4, `arXiv:2501.00148v1`) -/

/-- Counterexample to extending $d_k = \eta \prod_{j=1}^k (2\lambda_j)^{1/2}$ to $k = 0$ in
Eqs. `(\ref{fng})` and `(\ref{PnOrt})` of `arXiv:2501.00148v1`: for $k = 0$, the empty-product
formula gives $d_0 = \eta$ with $d_0^2 = \eta^2 = 16 / (21 - 5 c_2) \ne 1$, whereas
$(\mathcal{P}_0(X_5) f_0, \mathcal{P}_0(X_5) f_0) = (f_0, f_0) = 1$ (so $d_0 = 1$). -/
theorem errata_newton_zero_scale :
    η ^ 2 ≠ 1 ∧
      star ((newtonPoly 0).mulVec f₀) ⬝ᵥ ((newtonPoly 0).mulVec f₀) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [η_def]
    have hpos := twenty_one_sub_five_c_two_pos
    have hsq : (4 / Real.sqrt (21 - 5 * c 2)) ^ 2 = 16 / (21 - 5 * c 2) := by
      rw [div_pow, Real.sq_sqrt hpos.le]
      norm_num
    rw [hsq]
    intro h1
    have h2 : (16 : ℝ) = 21 - 5 * c 2 := (div_eq_one_iff_eq hpos.ne').mp h1
    have hc2 : c 2 = 1 := by linarith
    linarith [c_two_neg]
  · simpa using newtonPoly_mulVec_f₀_orthogonal 0 0

/-- Recursive Newtonian product relation $\mathcal{P}_{n+1}(X_5) = (X_5 - M_n)\mathcal{P}_n(X_5)$
for $n = 0, 1, 2, 3$. -/
theorem newtonPoly_succ (n : Fin 4) :
    newtonPoly n.succ = (X₅ - newtonNode n) * newtonPoly n.castSucc := by
  fin_cases n <;> simp [newtonPoly, Matrix.mul_assoc]

/-- Uniform product representation $d_n = \eta \prod_{k=1}^n (2\lambda_k)^{1/2}$ for
$n \in \{1, 2, 3, 4\}$. -/
theorem newtonScale_eq_prod {n : Fin 5} (hn : n ≠ 0) :
    newtonScale n =
      η * ∏ k ∈ Finset.univ.filter (fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ n.val),
        Real.sqrt (2 * eigval k) := by
  fin_cases n
  · exact absurd rfl hn
  · have hS : (Finset.univ.filter fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 1) = {1} := by decide
    simp [hS]
  · have hS : (Finset.univ.filter fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 2) = {1, 2} := by decide
    change newtonScale 2 = η * ∏ k ∈ Finset.univ.filter (fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 2),
      Real.sqrt (2 * eigval k)
    rw [newtonScale_two, hS, Finset.prod_insert (by decide), Finset.prod_singleton, mul_assoc]
  · have hS : (Finset.univ.filter fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 3) = {1, 2, 3} := by decide
    change newtonScale 3 = η * ∏ k ∈ Finset.univ.filter (fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 3),
      Real.sqrt (2 * eigval k)
    rw [newtonScale_three, hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
    ring
  · have hS : (Finset.univ.filter fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 4) = {1, 2, 3, 4} := by
      decide
    change newtonScale 4 = η * ∏ k ∈ Finset.univ.filter (fun k : Fin 5 ↦ 1 ≤ k.val ∧ k.val ≤ 4),
      Real.sqrt (2 * eigval k)
    rw [newtonScale_four, hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring

/-- The action $X_5 f_1$ has a nonzero component along $f_4$
(`(f_4, X_5 f_1) = \frac{1}{8}\sqrt{2\lambda_1}\,\eta\sqrt{5}\,c_2 \ne 0`), witnessing that the
Newtonian basis polynomials $\mathcal{P}_n(X_5)$ do not satisfy a standard three-term recurrence at
$n = 1$. -/
theorem inner_f₄_X₅_mulVec_f₁_ne_zero : star f₄ ⬝ᵥ (X₅.mulVec f₁) ≠ 0 := by
  have hrec := congrArg (star f₄ ⬝ᵥ ·) four_term_recurrence_one
  have h42 : star f₄ ⬝ᵥ f₂ = 0 := by
    simpa [eigenvec_four, eigenvec_two] using eigenvec_orthonormal 4 2
  have h40 : star f₄ ⬝ᵥ f₀ = 0 := by
    simpa [eigenvec_four, eigenvec_zero] using eigenvec_orthonormal 4 0
  have h44 : star f₄ ⬝ᵥ f₄ = 1 := inner_f₄_f₄
  simp only [dotProduct_add, dotProduct_smul, h42, h40, h44, smul_eq_mul] at hrec
  intro hzero
  rw [hzero] at hrec
  have hrec0 : (((Real.sqrt (2 * eigval 1) * η) * (Real.sqrt 5 * c 2 / 4) : ℝ) : ℂ) = 0 := by
    push_cast at hrec ⊢
    linear_combination hrec
  have hreal : (Real.sqrt (2 * eigval 1) * η) * (Real.sqrt 5 * c 2 / 4) = 0 := by
    exact_mod_cast hrec0
  have h1 : Real.sqrt (2 * eigval 1) * η ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (mul_pos two_pos eigval_one_pos)).ne' η_pos.ne'
  have h2 : Real.sqrt 5 * c 2 / 4 ≠ 0 := by
    refine div_ne_zero ?_ (by norm_num)
    exact mul_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne' c_two_neg.ne
  exact mul_ne_zero h1 h2 hreal

end Papers.arxiv_2501_00148

