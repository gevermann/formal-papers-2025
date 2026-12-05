module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Riemann Sphere Mobius Action and Stieltjes Resolvent Matrices

This module develops the Riemann-sphere (`OnePoint ℂ`) fractional-linear action, elementary
Stieltjes step matrices $M_j(w), L_j(w)$, alternating resolvent products $W_k(w)$, and the
Stieltjes polynomials $P_k^+, Q_k^+$ of the first and second kinds used in `arXiv:2501.05853v1`.

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `onePointInv`, `onePointAdd`, `mobiusAct`: reciprocal, translation, and fractional-linear
  `2 × 2` matrix action on `OnePoint ℂ`, with composition `mobiusAct_mul` and bijectivity
  `mobiusAct_bijective`.
* `stepMatrixM`, `stepMatrixL`, `resolventMatrix`: elementary step matrices $M_j(w), L_j(w)$ and
  alternating resolvent products $W_k(w)$.
* `stieltjesPPlus`, `stieltjesQPlus`, `stieltjesPPlusInt`, `stieltjesQPlusInt`: Stieltjes
  polynomials $P_k^+, Q_k^+$ over `Polynomial ℝ`, their resolvent matrix representations
  (`resolventMatrix_odd`, `resolventMatrix_even`), Wronskian identities, and evaluations at `0`.

## Source correspondence

* `\label{20p. def3.4}`, `\label{20.3.14xz1}`, `\label{20.3.14xz2}`, `\label{20p. def4.4}`,
  `\label{20.4.14xz1}`, `\label{20.4.14xz2}` — `stieltjesPPlus`, `stieltjesQPlus`,
  `stieltjesPPlusInt`, `stieltjesQPlusInt`
* `\label{20.3.prp3.5.1}`, `\label{20.3.prp3.5.2}`, `\label{20.3.prp3.5.3}` —
  `stepMatrixM`, `stepMatrixL`, `resolventMatrix`, `resolventMatrix_odd`
* `\label{20.3.prp3.8.1}`, `\label{20.3.prp3.8.2}` — `resolventMatrix_even`
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open scoped OnePoint
open Polynomial Matrix

/-! ### 1. Riemann-Sphere (`OnePoint ℂ`) Reciprocal, Translation, and Möbius Action -/

/-- Reciprocal involution $w \mapsto 1/w$ on `OnePoint ℂ`, exchanging `0` and `∞`. -/
def onePointInv (w : OnePoint ℂ) : OnePoint ℂ :=
  w.elim ((0 : ℂ) : OnePoint ℂ) fun z : ℂ ↦
    @ite _ (z = 0) (Classical.propDecidable _) ∞ ((z⁻¹ : ℂ) : OnePoint ℂ)

/-- Defining formula for `onePointInv`. -/
theorem onePointInv_def (w : OnePoint ℂ) :
    onePointInv w =
      w.elim ((0 : ℂ) : OnePoint ℂ) fun z : ℂ ↦
        @ite _ (z = 0) (Classical.propDecidable _) ∞ ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  simp only [onePointInv]

@[simp, grind =]
theorem onePointInv_infty : onePointInv ∞ = ((0 : ℂ) : OnePoint ℂ) := by simp [onePointInv]

@[simp, grind =]
theorem onePointInv_zero : onePointInv ((0 : ℂ) : OnePoint ℂ) = ∞ := by simp [onePointInv]

/-- On a nonzero finite complex number, `onePointInv` agrees with the algebraic inverse. -/
@[grind =]
theorem onePointInv_coe_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    onePointInv (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by simp [onePointInv, hz]

/-- Conditional evaluation of `onePointInv` at a finite complex point. -/
theorem onePointInv_coe (z : ℂ) :
    onePointInv (z : OnePoint ℂ) =
      @ite _ (z = 0) (Classical.propDecidable _) ∞ ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [onePointInv]

/-- Reciprocal on `OnePoint ℂ` is an involution. -/
@[simp, grind =]
theorem onePointInv_onePointInv (w : OnePoint ℂ) : onePointInv (onePointInv w) = w := by
  cases w using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp
    · rw [onePointInv_coe_of_ne_zero hz, onePointInv_coe_of_ne_zero (inv_ne_zero hz), inv_inv]

/-- Reciprocal on `OnePoint ℂ` is involutive. -/
theorem onePointInv_involutive : Function.Involutive onePointInv := onePointInv_onePointInv

/-- Reciprocal on `OnePoint ℂ` is bijective. -/
theorem onePointInv_bijective : Function.Bijective onePointInv := onePointInv_involutive.bijective

@[simp]
theorem onePointInv_eq_infty_iff {w : OnePoint ℂ} :
    onePointInv w = ∞ ↔ w = ((0 : ℂ) : OnePoint ℂ) :=
  ⟨fun h ↦ by simpa [h] using (onePointInv_onePointInv w).symm, fun h ↦ h ▸ onePointInv_zero⟩

@[simp]
theorem onePointInv_eq_zero_iff {w : OnePoint ℂ} :
    onePointInv w = ((0 : ℂ) : OnePoint ℂ) ↔ w = ∞ :=
  ⟨fun h ↦ by simpa [h] using (onePointInv_onePointInv w).symm, fun h ↦ h ▸ onePointInv_infty⟩

/-- Translation $w \mapsto c + w$ on `OnePoint ℂ`, fixing `∞`. -/
def onePointAdd (c : ℂ) (w : OnePoint ℂ) : OnePoint ℂ :=
  w.elim ∞ fun z : ℂ ↦ ((c + z : ℂ) : OnePoint ℂ)

/-- Defining formula for `onePointAdd`. -/
theorem onePointAdd_def (c : ℂ) (w : OnePoint ℂ) :
    onePointAdd c w = w.elim ∞ fun z : ℂ ↦ ((c + z : ℂ) : OnePoint ℂ) := by
  simp only [onePointAdd]

@[simp, grind =]
theorem onePointAdd_infty (c : ℂ) : onePointAdd c ∞ = ∞ := by simp [onePointAdd]

@[simp, grind =]
theorem onePointAdd_coe (c z : ℂ) :
    onePointAdd c (z : OnePoint ℂ) = ((c + z : ℂ) : OnePoint ℂ) := by simp [onePointAdd]

@[simp, grind =]
theorem onePointAdd_zero (w : OnePoint ℂ) : onePointAdd 0 w = w := by
  cases w using OnePoint.rec <;> simp

/-- Translations on `OnePoint ℂ` compose additively. -/
@[simp, grind =]
theorem onePointAdd_add (c₁ c₂ : ℂ) (w : OnePoint ℂ) :
    onePointAdd c₁ (onePointAdd c₂ w) = onePointAdd (c₁ + c₂) w := by
  cases w using OnePoint.rec <;> simp [add_assoc]

@[simp]
theorem onePointAdd_eq_infty_iff {c : ℂ} {w : OnePoint ℂ} :
    onePointAdd c w = ∞ ↔ w = ∞ := by cases w using OnePoint.rec <;> simp

/-- Fractional-linear (Möbius) action of a `2 × 2` complex matrix on `OnePoint ℂ`. -/
def mobiusAct (A : Matrix (Fin 2) (Fin 2) ℂ) (w : OnePoint ℂ) : OnePoint ℂ :=
  w.elim
    (@ite _ (A 1 0 = 0) (Classical.propDecidable _) ∞ ((A 0 0 / A 1 0 : ℂ) : OnePoint ℂ))
    fun z : ℂ ↦
      @ite _ (A 1 0 * z + A 1 1 = 0) (Classical.propDecidable _)
        ∞ (((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) : ℂ) : OnePoint ℂ)

/-- Defining formula for `mobiusAct`. -/
theorem mobiusAct_def (A : Matrix (Fin 2) (Fin 2) ℂ) (w : OnePoint ℂ) :
    mobiusAct A w =
      w.elim
        (@ite _ (A 1 0 = 0) (Classical.propDecidable _) ∞ ((A 0 0 / A 1 0 : ℂ) : OnePoint ℂ))
        fun z : ℂ ↦
          @ite _ (A 1 0 * z + A 1 1 = 0) (Classical.propDecidable _)
            ∞ (((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) : ℂ) : OnePoint ℂ) := by
  simp only [mobiusAct]

/-- Evaluation of `mobiusAct` at `∞` when `A 1 0 = 0`. -/
@[grind =]
theorem mobiusAct_infty_of_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A 1 0 = 0) :
    mobiusAct A ∞ = ∞ := by simp [mobiusAct, h]

/-- Evaluation of `mobiusAct` at `∞` when `A 1 0 ≠ 0`. -/
@[grind =]
theorem mobiusAct_infty_eq_div {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A 1 0 ≠ 0) :
    mobiusAct A ∞ = ((A 0 0 / A 1 0 : ℂ) : OnePoint ℂ) := by simp [mobiusAct, h]

/-- Evaluation of `mobiusAct` at `↑z` when `A 1 0 * z + A 1 1 = 0`. -/
@[grind =]
theorem mobiusAct_coe_of_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (h : A 1 0 * z + A 1 1 = 0) :
    mobiusAct A (z : OnePoint ℂ) = ∞ := by simp [mobiusAct, h]

/-- Evaluation of `mobiusAct` at `↑z` when `A 1 0 * z + A 1 1 ≠ 0`. -/
@[grind =]
theorem mobiusAct_coe_eq_div {A : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (h : A 1 0 * z + A 1 1 ≠ 0) :
    mobiusAct A (z : OnePoint ℂ) =
      (((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) : ℂ) : OnePoint ℂ) := by simp [mobiusAct, h]

private def toHomog (w : OnePoint ℂ) : Fin 2 → ℂ := w.elim ![1, 0] fun z : ℂ ↦ ![z, 1]

private def fromHomog (v : Fin 2 → ℂ) : OnePoint ℂ :=
  @ite _ (v 1 = 0) (Classical.propDecidable _) ∞ ((v 0 / v 1 : ℂ) : OnePoint ℂ)

private lemma toHomog_ne_zero (w : OnePoint ℂ) : toHomog w ≠ 0 := by
  cases w using OnePoint.rec with
  | infty => exact fun h ↦ one_ne_zero (congr_fun h 0)
  | coe z => exact fun h ↦ one_ne_zero (congr_fun h 1)

private lemma fromHomog_smul {c : ℂ} (hc : c ≠ 0) (v : Fin 2 → ℂ) :
    fromHomog (c • v) = fromHomog v := by
  classical
  dsimp [fromHomog]
  by_cases hv : v 1 = 0
  · simp [hv]
  · simp [hv, mul_ne_zero hc hv, mul_div_mul_left _ _ hc]

private lemma mobiusAct_eq_fromHomog (A : Matrix (Fin 2) (Fin 2) ℂ) (w : OnePoint ℂ) :
    mobiusAct A w = fromHomog (A *ᵥ toHomog w) := by
  cases w using OnePoint.rec <;>
    simp [mobiusAct, toHomog, fromHomog, mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_ne_zero_of_det_ne_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0)
    {v : Fin 2 → ℂ} (hv : v ≠ 0) : A *ᵥ v ≠ 0 := by
  classical
  intro hAv
  refine hv ?_
  calc
    v = (A⁻¹ * A) *ᵥ v := by rw [nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), one_mulVec]
    _ = A⁻¹ *ᵥ (A *ᵥ v) := (mulVec_mulVec v A⁻¹ A).symm
    _ = 0 := by rw [hAv, mulVec_zero]

private lemma exists_smul_toHomog_fromHomog {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ v = c • toHomog (fromHomog v) := by
  classical
  by_cases hv1 : v 1 = 0
  · refine ⟨v 0, fun hv0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption), ?_⟩
    ext i; fin_cases i <;> simp [fromHomog, toHomog, hv1]
  · refine ⟨v 1, hv1, ?_⟩
    ext i; fin_cases i <;> simp [fromHomog, toHomog, hv1, mul_div_cancel₀ _ hv1]

/-- The identity matrix acts trivially on `OnePoint ℂ`. -/
@[simp, grind =]
theorem mobiusAct_one (w : OnePoint ℂ) :
    mobiusAct (1 : Matrix (Fin 2) (Fin 2) ℂ) w = w := by
  cases w using OnePoint.rec <;> simp [mobiusAct]

/-- Nonzero scalar matrices act trivially on `OnePoint ℂ`. -/
theorem mobiusAct_smul {c : ℂ} (hc : c ≠ 0) (A : Matrix (Fin 2) (Fin 2) ℂ) (w : OnePoint ℂ) :
    mobiusAct (c • A) w = mobiusAct A w := by
  rw [mobiusAct_eq_fromHomog, mobiusAct_eq_fromHomog, smul_mulVec, fromHomog_smul hc]

/-- Multiplicative composition law `(A * B) • w = A • (B • w)` for nonsingular `2 × 2` complex
matrices acting on `OnePoint ℂ`. -/
theorem mobiusAct_mul {A B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det ≠ 0) (w : OnePoint ℂ) :
    mobiusAct (A * B) w = mobiusAct A (mobiusAct B w) := by
  set v : Fin 2 → ℂ := B *ᵥ toHomog w with hv_def
  obtain ⟨c, hc, hEq⟩ :=
    exists_smul_toHomog_fromHomog (mulVec_ne_zero_of_det_ne_zero hB (toHomog_ne_zero w))
  set u : OnePoint ℂ := fromHomog v with hu_def
  have hEq' : v = c • toHomog u := hEq
  calc
    mobiusAct (A * B) w = fromHomog (A *ᵥ v) := by rw [mobiusAct_eq_fromHomog, ← mulVec_mulVec]
    _ = fromHomog (A *ᵥ toHomog u) := by rw [hEq', mulVec_smul, fromHomog_smul hc]
    _ = mobiusAct A (mobiusAct B w) := by
      rw [← mobiusAct_eq_fromHomog A u, mobiusAct_eq_fromHomog B w, ← hv_def, ← hu_def]

/-- Explicit `2 × 2` adjugate matrix inverting `mobiusAct A` when `A.det ≠ 0`. -/
def adjugateFinTwo (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]]

/-- Defining formula for `adjugateFinTwo`. -/
theorem adjugateFinTwo_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    adjugateFinTwo A = Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]] := by
  simp only [adjugateFinTwo]

private lemma adjugateFinTwo_mul (A : Matrix (Fin 2) (Fin 2) ℂ) :
    adjugateFinTwo A * A = A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjugateFinTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

private lemma mul_adjugateFinTwo (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A * adjugateFinTwo A = A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjugateFinTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

@[simp]
theorem det_adjugateFinTwo (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (adjugateFinTwo A).det = A.det := by simp [adjugateFinTwo, Matrix.det_fin_two]; ring

/-- Left-inversion of `mobiusAct A` via `adjugateFinTwo A` when `A.det ≠ 0`. -/
theorem mobiusAct_inv_left {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0) (w : OnePoint ℂ) :
    mobiusAct (adjugateFinTwo A) (mobiusAct A w) = w := by
  rw [← mobiusAct_mul hA, adjugateFinTwo_mul, mobiusAct_smul hA, mobiusAct_one]

/-- Right-inversion of `mobiusAct A` via `adjugateFinTwo A` when `A.det ≠ 0`. -/
theorem mobiusAct_inv_right {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0) (w : OnePoint ℂ) :
    mobiusAct A (mobiusAct (adjugateFinTwo A) w) = w := by
  have hadj : (adjugateFinTwo A).det ≠ 0 := by simpa using hA
  rw [← mobiusAct_mul hadj, mul_adjugateFinTwo, mobiusAct_smul hA, mobiusAct_one]

/-- Every nonsingular `2 × 2` complex matrix acts bijectively on `OnePoint ℂ`. -/
theorem mobiusAct_bijective {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0) :
    Function.Bijective (mobiusAct A) :=
  ⟨Function.LeftInverse.injective (mobiusAct_inv_left hA),
   Function.RightInverse.surjective (mobiusAct_inv_right hA)⟩

/-! ### 2. Step Matrices, Stieltjes Polynomials, and Resolvent Matrices -/

/-- Elementary lower-triangular Stieltjes step matrix
$M_j(w) = \begin{pmatrix} 1 & 0 \\ -w\, p(w) & 1 \end{pmatrix}$. -/
def stepMatrixM (p : Polynomial ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![-w * Polynomial.aeval w p, 1]]

/-- Defining formula for `stepMatrixM`. -/
theorem stepMatrixM_def (p : Polynomial ℝ) (w : ℂ) :
    stepMatrixM p w = Matrix.of ![![1, 0], ![-w * Polynomial.aeval w p, 1]] := by
  simp only [stepMatrixM]

@[simp, grind =]
theorem stepMatrixM_apply_zero_zero (p : Polynomial ℝ) (w : ℂ) : stepMatrixM p w 0 0 = 1 := by
  simp [stepMatrixM]

@[simp, grind =]
theorem stepMatrixM_apply_zero_one (p : Polynomial ℝ) (w : ℂ) : stepMatrixM p w 0 1 = 0 := by
  simp [stepMatrixM]

@[simp, grind =]
theorem stepMatrixM_apply_one_zero (p : Polynomial ℝ) (w : ℂ) :
    stepMatrixM p w 1 0 = -w * Polynomial.aeval w p := by simp [stepMatrixM]

@[simp, grind =]
theorem stepMatrixM_apply_one_one (p : Polynomial ℝ) (w : ℂ) : stepMatrixM p w 1 1 = 1 := by
  simp [stepMatrixM]

@[simp, grind =]
theorem det_stepMatrixM (p : Polynomial ℝ) (w : ℂ) : (stepMatrixM p w).det = 1 := by
  simp [stepMatrixM, Matrix.det_fin_two]

/-- The Möbius action of `stepMatrixM p w` computes `u ↦ 1 / (-w * p(w) + 1 / u)`. -/
theorem mobiusAct_stepMatrixM (p : Polynomial ℝ) (w : ℂ) (u : OnePoint ℂ) :
    mobiusAct (stepMatrixM p w) u =
      onePointInv (onePointAdd (-w * Polynomial.aeval w p) (onePointInv u)) := by
  cases u using OnePoint.rec with
  | infty =>
    rw [onePointInv_infty, onePointAdd_coe, add_zero]
    by_cases h0 : -w * Polynomial.aeval w p = 0
    · rw [mobiusAct_infty_of_eq_zero (by simpa using h0), h0, onePointInv_zero]
    · rw [mobiusAct_infty_eq_div (by simpa using h0), onePointInv_coe_of_ne_zero h0,
        stepMatrixM_apply_zero_zero, stepMatrixM_apply_one_zero, one_div]
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      rw [mobiusAct_coe_eq_div (by simp), onePointInv_zero, onePointAdd_infty, onePointInv_infty]
      simp
    · rw [onePointInv_coe_of_ne_zero hz, onePointAdd_coe]
      set c : ℂ := -w * Polynomial.aeval w p
      have hden : c * z + 1 = z * (c + z⁻¹) := by rw [mul_add, mul_inv_cancel₀ hz, mul_comm c z]
      by_cases hcz : c + z⁻¹ = 0
      · have hd : stepMatrixM p w 1 0 * z + stepMatrixM p w 1 1 = 0 := by
          rw [stepMatrixM_apply_one_zero, stepMatrixM_apply_one_one]
          change c * z + 1 = 0; rw [hden, hcz, mul_zero]
        rw [mobiusAct_coe_of_eq_zero hd, hcz, onePointInv_zero]
      · have hd : stepMatrixM p w 1 0 * z + stepMatrixM p w 1 1 ≠ 0 := by
          rw [stepMatrixM_apply_one_zero, stepMatrixM_apply_one_one]
          change c * z + 1 ≠ 0; rw [hden]; exact mul_ne_zero hz hcz
        rw [mobiusAct_coe_eq_div hd, onePointInv_coe_of_ne_zero hcz]
        simp only [stepMatrixM_apply_zero_zero, stepMatrixM_apply_zero_one,
          stepMatrixM_apply_one_zero, stepMatrixM_apply_one_one, one_mul, add_zero,
          OnePoint.coe_eq_coe]
        change z / (c * z + 1) = (c + z⁻¹)⁻¹
        rw [hden, div_mul_eq_div_div, div_self hz, one_div]

/-- Elementary upper-triangular Stieltjes step matrix
$L_j(w) = \begin{pmatrix} 1 & q(w) \\ 0 & 1 \end{pmatrix}$. -/
def stepMatrixL (q : Polynomial ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, Polynomial.aeval w q], ![0, 1]]

/-- Defining formula for `stepMatrixL`. -/
theorem stepMatrixL_def (q : Polynomial ℝ) (w : ℂ) :
    stepMatrixL q w = Matrix.of ![![1, Polynomial.aeval w q], ![0, 1]] := by
  simp only [stepMatrixL]

@[simp, grind =]
theorem stepMatrixL_apply_zero_zero (q : Polynomial ℝ) (w : ℂ) : stepMatrixL q w 0 0 = 1 := by
  simp [stepMatrixL]

@[simp, grind =]
theorem stepMatrixL_apply_zero_one (q : Polynomial ℝ) (w : ℂ) :
    stepMatrixL q w 0 1 = Polynomial.aeval w q := by simp [stepMatrixL]

@[simp, grind =]
theorem stepMatrixL_apply_one_zero (q : Polynomial ℝ) (w : ℂ) : stepMatrixL q w 1 0 = 0 := by
  simp [stepMatrixL]

@[simp, grind =]
theorem stepMatrixL_apply_one_one (q : Polynomial ℝ) (w : ℂ) : stepMatrixL q w 1 1 = 1 := by
  simp [stepMatrixL]

@[simp, grind =]
theorem det_stepMatrixL (q : Polynomial ℝ) (w : ℂ) : (stepMatrixL q w).det = 1 := by
  simp [stepMatrixL, Matrix.det_fin_two]

/-- The Möbius action of `stepMatrixL q w` translates by `q(w)` on `OnePoint ℂ`. -/
theorem mobiusAct_stepMatrixL (q : Polynomial ℝ) (w : ℂ) (u : OnePoint ℂ) :
    mobiusAct (stepMatrixL q w) u = onePointAdd (Polynomial.aeval w q) u := by
  cases u using OnePoint.rec with
  | infty => rw [mobiusAct_infty_of_eq_zero (stepMatrixL_apply_one_zero q w), onePointAdd_infty]
  | coe z => rw [mobiusAct_coe_eq_div (by simp), onePointAdd_coe]; simp [add_comm]

private def stieltjesPair (yNegOne yZero : Polynomial ℝ) (m l : ℕ → Polynomial ℝ) :
    ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (yNegOne, yZero)
  | k + 1 =>
    let prev := stieltjesPair yNegOne yZero m l k
    if k % 2 = 0 then (prev.2, prev.1 - Polynomial.X * m (k / 2 + 1) * prev.2)
    else (prev.2, prev.1 + l (k / 2 + 1) * prev.2)

private lemma stieltjesPair_fst_succ (yNegOne yZero : Polynomial ℝ) (m l : ℕ → Polynomial ℝ)
    (k : ℕ) :
    (stieltjesPair yNegOne yZero m l (k + 1)).1 = (stieltjesPair yNegOne yZero m l k).2 := by
  simp only [stieltjesPair]; split_ifs <;> rfl

private lemma stieltjesPair_snd_succ_succ (yNegOne yZero : Polynomial ℝ) (m l : ℕ → Polynomial ℝ)
    (n : ℕ) :
    (stieltjesPair yNegOne yZero m l (n + 2)).2 =
      if n % 2 = 1 then
        (stieltjesPair yNegOne yZero m l n).2 -
          Polynomial.X * m ((n + 1) / 2 + 1) * (stieltjesPair yNegOne yZero m l (n + 1)).2
      else
        (stieltjesPair yNegOne yZero m l n).2 +
          l ((n + 1) / 2 + 1) * (stieltjesPair yNegOne yZero m l (n + 1)).2 := by
  change (if (n + 1) % 2 = 0 then
      ((stieltjesPair yNegOne yZero m l (n + 1)).2,
        (stieltjesPair yNegOne yZero m l (n + 1)).1 -
          Polynomial.X * m ((n + 1) / 2 + 1) * (stieltjesPair yNegOne yZero m l (n + 1)).2)
    else
      ((stieltjesPair yNegOne yZero m l (n + 1)).2,
        (stieltjesPair yNegOne yZero m l (n + 1)).1 +
          l ((n + 1) / 2 + 1) * (stieltjesPair yNegOne yZero m l (n + 1)).2)).2 = _
  rw [stieltjesPair_fst_succ]
  have hmod : (n + 1) % 2 = 0 ↔ n % 2 = 1 := by omega
  by_cases hn : n % 2 = 1
  · rw [ite_eq_left (hmod.mpr hn), ite_eq_left hn]
  · rw [ite_eq_right (fun h ↦ hn (hmod.mp h)), ite_eq_right hn]

/-- Stieltjes polynomials $P_k^+$ of the first kind (`k : ℕ`) associated to 1-indexed polynomial
atom sequences `m, l : ℕ → Polynomial ℝ`. -/
def stieltjesPPlus (m l : ℕ → Polynomial ℝ) (k : ℕ) : Polynomial ℝ :=
  (stieltjesPair 0 1 m l k).2

/-- Defining formula for `stieltjesPPlus` at `0`, `1`, and `n + 2`. -/
theorem stieltjesPPlus_def (m l : ℕ → Polynomial ℝ) (k : ℕ) :
    stieltjesPPlus m l k =
      match k with
      | 0 => 1
      | 1 => -Polynomial.X * m 1
      | n + 2 =>
        if n % 2 = 1 then
          stieltjesPPlus m l n - Polynomial.X * m ((n + 1) / 2 + 1) * stieltjesPPlus m l (n + 1)
        else
          stieltjesPPlus m l n + l ((n + 1) / 2 + 1) * stieltjesPPlus m l (n + 1) := by
  rcases k with _ | _ | n
  · simp [stieltjesPPlus, stieltjesPair]
  · simp [stieltjesPPlus, stieltjesPair]
  · exact stieltjesPair_snd_succ_succ 0 1 m l n

/-- Stieltjes polynomials $Q_k^+$ of the second kind (`k : ℕ`) associated to 1-indexed polynomial
atom sequences `m, l : ℕ → Polynomial ℝ`. -/
def stieltjesQPlus (m l : ℕ → Polynomial ℝ) (k : ℕ) : Polynomial ℝ :=
  (stieltjesPair 1 0 m l k).2

/-- Defining formula for `stieltjesQPlus` at `0`, `1`, and `n + 2`. -/
theorem stieltjesQPlus_def (m l : ℕ → Polynomial ℝ) (k : ℕ) :
    stieltjesQPlus m l k =
      match k with
      | 0 => 0
      | 1 => 1
      | n + 2 =>
        if n % 2 = 1 then
          stieltjesQPlus m l n - Polynomial.X * m ((n + 1) / 2 + 1) * stieltjesQPlus m l (n + 1)
        else
          stieltjesQPlus m l n + l ((n + 1) / 2 + 1) * stieltjesQPlus m l (n + 1) := by
  rcases k with _ | _ | n
  · simp [stieltjesQPlus, stieltjesPair]
  · simp [stieltjesQPlus, stieltjesPair]
  · exact stieltjesPair_snd_succ_succ 1 0 m l n

@[simp, grind =]
theorem stieltjesPPlus_zero (m l : ℕ → Polynomial ℝ) : stieltjesPPlus m l 0 = 1 := by
  simp [stieltjesPPlus, stieltjesPair]

@[simp, grind =]
theorem stieltjesPPlus_one (m l : ℕ → Polynomial ℝ) :
    stieltjesPPlus m l 1 = -Polynomial.X * m 1 := by simp [stieltjesPPlus_def]

@[simp, grind =]
theorem stieltjesQPlus_zero (m l : ℕ → Polynomial ℝ) : stieltjesQPlus m l 0 = 0 := by
  simp [stieltjesQPlus, stieltjesPair]

@[simp, grind =]
theorem stieltjesQPlus_one (m l : ℕ → Polynomial ℝ) : stieltjesQPlus m l 1 = 1 := by
  simp [stieltjesQPlus_def]

/-- Even-step recurrence $P_{2j+2}^+ = P_{2j}^+ + l_{j+1} P_{2j+1}^+$. -/
theorem stieltjesPPlus_even_succ (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    stieltjesPPlus m l (2 * j + 2) =
      stieltjesPPlus m l (2 * j) + l (j + 1) * stieltjesPPlus m l (2 * j + 1) := by
  rw [stieltjesPPlus_def]; simp [show (2 * j + 1) / 2 = j by omega]

/-- Odd-step recurrence $P_{2j+3}^+ = P_{2j+1}^+ - X m_{j+2} P_{2j+2}^+$. -/
theorem stieltjesPPlus_odd_succ (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    stieltjesPPlus m l (2 * j + 3) =
      stieltjesPPlus m l (2 * j + 1) -
        Polynomial.X * m (j + 2) * stieltjesPPlus m l (2 * j + 2) := by
  rw [show 2 * j + 3 = (2 * j + 1) + 2 by omega, stieltjesPPlus_def]
  simp [show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 2) / 2 = j + 1 by omega]

/-- Even-step recurrence $Q_{2j+2}^+ = Q_{2j}^+ + l_{j+1} Q_{2j+1}^+$. -/
theorem stieltjesQPlus_even_succ (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    stieltjesQPlus m l (2 * j + 2) =
      stieltjesQPlus m l (2 * j) + l (j + 1) * stieltjesQPlus m l (2 * j + 1) := by
  rw [stieltjesQPlus_def]; simp [show (2 * j + 1) / 2 = j by omega]

/-- Odd-step recurrence $Q_{2j+3}^+ = Q_{2j+1}^+ - X m_{j+2} Q_{2j+2}^+$. -/
theorem stieltjesQPlus_odd_succ (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    stieltjesQPlus m l (2 * j + 3) =
      stieltjesQPlus m l (2 * j + 1) -
        Polynomial.X * m (j + 2) * stieltjesQPlus m l (2 * j + 2) := by
  rw [show 2 * j + 3 = (2 * j + 1) + 2 by omega, stieltjesQPlus_def]
  simp [show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 2) / 2 = j + 1 by omega]

/-- `ℤ`-indexed Stieltjes polynomials $P_k^+$ of the first kind, extending `stieltjesPPlus` by the
initial condition $P_{-1}^+ = 0$ (and `0` for `k < -1`). -/
def stieltjesPPlusInt (m l : ℕ → Polynomial ℝ) (k : ℤ) : Polynomial ℝ :=
  if 0 ≤ k then stieltjesPPlus m l k.toNat else 0

/-- Defining formula for `stieltjesPPlusInt`. -/
theorem stieltjesPPlusInt_def (m l : ℕ → Polynomial ℝ) (k : ℤ) :
    stieltjesPPlusInt m l k = if 0 ≤ k then stieltjesPPlus m l k.toNat else 0 := by
  simp only [stieltjesPPlusInt]

@[simp, grind =]
theorem stieltjesPPlusInt_neg_one (m l : ℕ → Polynomial ℝ) :
    stieltjesPPlusInt m l (-1) = 0 := by simp [stieltjesPPlusInt]

@[simp, grind =]
theorem stieltjesPPlusInt_natCast (m l : ℕ → Polynomial ℝ) (k : ℕ) :
    stieltjesPPlusInt m l k = stieltjesPPlus m l k := by simp [stieltjesPPlusInt]

@[simp, grind =]
theorem stieltjesPPlusInt_zero (m l : ℕ → Polynomial ℝ) :
    stieltjesPPlusInt m l 0 = 1 := by simp [stieltjesPPlusInt]

/-- `ℤ`-indexed Stieltjes polynomials $Q_k^+$ of the second kind, extending `stieltjesQPlus` by the
initial condition $Q_{-1}^+ = 1$ (and `0` for `k < -1`). -/
def stieltjesQPlusInt (m l : ℕ → Polynomial ℝ) (k : ℤ) : Polynomial ℝ :=
  if 0 ≤ k then stieltjesQPlus m l k.toNat else if k = -1 then 1 else 0

/-- Defining formula for `stieltjesQPlusInt`. -/
theorem stieltjesQPlusInt_def (m l : ℕ → Polynomial ℝ) (k : ℤ) :
    stieltjesQPlusInt m l k =
      if 0 ≤ k then stieltjesQPlus m l k.toNat else if k = -1 then 1 else 0 := by
  simp only [stieltjesQPlusInt]

@[simp, grind =]
theorem stieltjesQPlusInt_neg_one (m l : ℕ → Polynomial ℝ) :
    stieltjesQPlusInt m l (-1) = 1 := by simp [stieltjesQPlusInt]

@[simp, grind =]
theorem stieltjesQPlusInt_natCast (m l : ℕ → Polynomial ℝ) (k : ℕ) :
    stieltjesQPlusInt m l k = stieltjesQPlus m l k := by simp [stieltjesQPlusInt]

@[simp, grind =]
theorem stieltjesQPlusInt_zero (m l : ℕ → Polynomial ℝ) :
    stieltjesQPlusInt m l 0 = 0 := by simp [stieltjesQPlusInt]

/-- Exact even-index difference equation $P_{2j}^+ - P_{2j-2}^+ = l_j P_{2j-1}^+$ for all
`j ≥ 1`. -/
theorem stieltjesPPlusInt_even_sub (m l : ℕ → Polynomial ℝ) {j : ℕ} (hj : 1 ≤ j) :
    stieltjesPPlusInt m l (2 * (j : ℤ)) - stieltjesPPlusInt m l (2 * (j : ℤ) - 2) =
      l j * stieltjesPPlusInt m l (2 * (j : ℤ) - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show (2 * ((r + 1 : ℕ) : ℤ) - 2) = ((2 * r : ℕ) : ℤ) by push_cast; ring,
    show (2 * ((r + 1 : ℕ) : ℤ) - 1) = ((2 * r + 1 : ℕ) : ℤ) by push_cast; ring,
    show (2 * ((r + 1 : ℕ) : ℤ)) = ((2 * r + 2 : ℕ) : ℤ) by push_cast; ring,
    stieltjesPPlusInt_natCast, stieltjesPPlusInt_natCast, stieltjesPPlusInt_natCast,
    stieltjesPPlus_even_succ]; ring

/-- Exact odd-index difference equation $P_{2j+1}^+ - P_{2j-1}^+ = -X m_{j+1} P_{2j}^+$ for all
`j : ℕ` (including `j = 0` via $P_{-1}^+ = 0$). -/
theorem stieltjesPPlusInt_odd_sub (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    stieltjesPPlusInt m l (2 * (j : ℤ) + 1) - stieltjesPPlusInt m l (2 * (j : ℤ) - 1) =
      -Polynomial.X * m (j + 1) * stieltjesPPlusInt m l (2 * (j : ℤ)) := by
  cases j with
  | zero =>
    change stieltjesPPlusInt m l ((1 : ℕ) : ℤ) - stieltjesPPlusInt m l (-1) =
      -Polynomial.X * m 1 * stieltjesPPlusInt m l 0
    rw [stieltjesPPlusInt_natCast, stieltjesPPlusInt_neg_one, stieltjesPPlusInt_zero]; simp
  | succ r =>
    rw [show (2 * ((r + 1 : ℕ) : ℤ) + 1) = ((2 * r + 3 : ℕ) : ℤ) by push_cast; ring,
      show (2 * ((r + 1 : ℕ) : ℤ) - 1) = ((2 * r + 1 : ℕ) : ℤ) by push_cast; ring,
      show (2 * ((r + 1 : ℕ) : ℤ)) = ((2 * r + 2 : ℕ) : ℤ) by push_cast; ring,
      stieltjesPPlusInt_natCast, stieltjesPPlusInt_natCast, stieltjesPPlusInt_natCast,
      stieltjesPPlus_odd_succ]; ring

/-- Exact even-index difference equation $Q_{2j}^+ - Q_{2j-2}^+ = l_j Q_{2j-1}^+$ for all
`j ≥ 1`. -/
theorem stieltjesQPlusInt_even_sub (m l : ℕ → Polynomial ℝ) {j : ℕ} (hj : 1 ≤ j) :
    stieltjesQPlusInt m l (2 * (j : ℤ)) - stieltjesQPlusInt m l (2 * (j : ℤ) - 2) =
      l j * stieltjesQPlusInt m l (2 * (j : ℤ) - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show (2 * ((r + 1 : ℕ) : ℤ) - 2) = ((2 * r : ℕ) : ℤ) by push_cast; ring,
    show (2 * ((r + 1 : ℕ) : ℤ) - 1) = ((2 * r + 1 : ℕ) : ℤ) by push_cast; ring,
    show (2 * ((r + 1 : ℕ) : ℤ)) = ((2 * r + 2 : ℕ) : ℤ) by push_cast; ring,
    stieltjesQPlusInt_natCast, stieltjesQPlusInt_natCast, stieltjesQPlusInt_natCast,
    stieltjesQPlus_even_succ]; ring

/-- Exact odd-index difference equation $Q_{2j+1}^+ - Q_{2j-1}^+ = -X m_{j+1} Q_{2j}^+$ for all
`j : ℕ` (including `j = 0` via $Q_{-1}^+ = 1$). -/
theorem stieltjesQPlusInt_odd_sub (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    stieltjesQPlusInt m l (2 * (j : ℤ) + 1) - stieltjesQPlusInt m l (2 * (j : ℤ) - 1) =
      -Polynomial.X * m (j + 1) * stieltjesQPlusInt m l (2 * (j : ℤ)) := by
  cases j with
  | zero =>
    change stieltjesQPlusInt m l ((1 : ℕ) : ℤ) - stieltjesQPlusInt m l (-1) =
      -Polynomial.X * m 1 * stieltjesQPlusInt m l 0
    rw [stieltjesQPlusInt_natCast, stieltjesQPlusInt_neg_one, stieltjesQPlusInt_zero]; simp
  | succ r =>
    rw [show (2 * ((r + 1 : ℕ) : ℤ) + 1) = ((2 * r + 3 : ℕ) : ℤ) by push_cast; ring,
      show (2 * ((r + 1 : ℕ) : ℤ) - 1) = ((2 * r + 1 : ℕ) : ℤ) by push_cast; ring,
      show (2 * ((r + 1 : ℕ) : ℤ)) = ((2 * r + 2 : ℕ) : ℤ) by push_cast; ring,
      stieltjesQPlusInt_natCast, stieltjesQPlusInt_natCast, stieltjesQPlusInt_natCast,
      stieltjesQPlus_odd_succ]; ring

/-- Alternating resolvent matrix product $W_k(w) = M_1(w) L_1(w) \cdots$ of `k` elementary step
matrices associated to 1-indexed atom sequences `m, l : ℕ → Polynomial ℝ`. -/
def resolventMatrix (m l : ℕ → Polynomial ℝ) : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | k + 1, w =>
    if k % 2 = 0 then resolventMatrix m l k w * stepMatrixM (m (k / 2 + 1)) w
    else resolventMatrix m l k w * stepMatrixL (l (k / 2 + 1)) w

/-- Defining formula for `resolventMatrix`. -/
theorem resolventMatrix_def (m l : ℕ → Polynomial ℝ) (k : ℕ) (w : ℂ) :
    resolventMatrix m l k w =
      match k with
      | 0 => 1
      | n + 1 =>
        if n % 2 = 0 then resolventMatrix m l n w * stepMatrixM (m (n / 2 + 1)) w
        else resolventMatrix m l n w * stepMatrixL (l (n / 2 + 1)) w := by cases k <;> rfl

@[simp, grind =]
theorem resolventMatrix_zero (m l : ℕ → Polynomial ℝ) (w : ℂ) :
    resolventMatrix m l 0 w = 1 := by simp [resolventMatrix]

/-- Odd-step factorization $W_{2j+1}(w) = W_{2j}(w) M_{j+1}(w)$. -/
@[simp, grind =]
theorem resolventMatrix_two_mul_add_one (m l : ℕ → Polynomial ℝ) (j : ℕ) (w : ℂ) :
    resolventMatrix m l (2 * j + 1) w =
      resolventMatrix m l (2 * j) w * stepMatrixM (m (j + 1)) w := by
  rw [resolventMatrix_def]; simp [show (2 * j) / 2 = j by omega]

/-- Even-step factorization $W_{2j+2}(w) = W_{2j+1}(w) L_{j+1}(w)$. -/
@[simp, grind =]
theorem resolventMatrix_two_mul_add_two (m l : ℕ → Polynomial ℝ) (j : ℕ) (w : ℂ) :
    resolventMatrix m l (2 * j + 2) w =
      resolventMatrix m l (2 * j + 1) w * stepMatrixL (l (j + 1)) w := by
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, resolventMatrix_def]
  simp [show (2 * j + 1) / 2 = j by omega]

/-- Every resolvent matrix $W_k(w)$ has determinant `1`. -/
@[simp, grind =]
theorem det_resolventMatrix (m l : ℕ → Polynomial ℝ) (k : ℕ) (w : ℂ) :
    (resolventMatrix m l k w).det = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (if k % 2 = 0 then resolventMatrix m l k w * stepMatrixM (m (k / 2 + 1)) w
      else resolventMatrix m l k w * stepMatrixL (l (k / 2 + 1)) w).det = 1
    split_ifs <;> simp [Matrix.det_mul, ih]

private lemma resolventMatrix_pair (m l : ℕ → Polynomial ℝ) (j : ℕ) (w : ℂ) :
    resolventMatrix m l (2 * j + 1) w =
      Matrix.of ![![Polynomial.aeval w (stieltjesQPlus m l (2 * j + 1)),
                    Polynomial.aeval w (stieltjesQPlus m l (2 * j))],
                  ![Polynomial.aeval w (stieltjesPPlus m l (2 * j + 1)),
                    Polynomial.aeval w (stieltjesPPlus m l (2 * j))]] ∧
    resolventMatrix m l (2 * j + 2) w =
      Matrix.of ![![Polynomial.aeval w (stieltjesQPlus m l (2 * j + 1)),
                    Polynomial.aeval w (stieltjesQPlus m l (2 * j + 2))],
                  ![Polynomial.aeval w (stieltjesPPlus m l (2 * j + 1)),
                    Polynomial.aeval w (stieltjesPPlus m l (2 * j + 2))]] := by
  induction j with
  | zero =>
    have hM1 : resolventMatrix m l 1 w = stepMatrixM (m 1) w := by
      simpa using resolventMatrix_two_mul_add_one m l 0 w
    have h1 : resolventMatrix m l 1 w =
        Matrix.of ![![Polynomial.aeval w (stieltjesQPlus m l 1),
                      Polynomial.aeval w (stieltjesQPlus m l 0)],
                    ![Polynomial.aeval w (stieltjesPPlus m l 1),
                      Polynomial.aeval w (stieltjesPPlus m l 0)]] := by
      rw [hM1, stepMatrixM_def]; ext r c; fin_cases r <;> fin_cases c <;> simp
    refine ⟨h1, ?_⟩
    rw [show (2 * 0 + 2 : ℕ) = 2 by rfl,
      show resolventMatrix m l 2 w = resolventMatrix m l 1 w * stepMatrixL (l 1) w from
        resolventMatrix_two_mul_add_two m l 0 w, h1]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, stepMatrixL_def,
        stieltjesQPlus_even_succ m l 0, stieltjesPPlus_even_succ m l 0, mul_comm, add_comm]
  | succ j ih =>
    have hOdd : resolventMatrix m l (2 * (j + 1) + 1) w =
        Matrix.of ![![Polynomial.aeval w (stieltjesQPlus m l (2 * (j + 1) + 1)),
                      Polynomial.aeval w (stieltjesQPlus m l (2 * (j + 1)))],
                    ![Polynomial.aeval w (stieltjesPPlus m l (2 * (j + 1) + 1)),
                      Polynomial.aeval w (stieltjesPPlus m l (2 * (j + 1)))]] := by
      rw [resolventMatrix_two_mul_add_one, show 2 * (j + 1) = 2 * j + 2 by omega, ih.2]
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, stepMatrixM_def,
          show 2 * j + 2 + 1 = 2 * j + 3 by omega,
          stieltjesQPlus_odd_succ m l j, stieltjesPPlus_odd_succ m l j, sub_eq_add_neg] <;> ring
    refine ⟨hOdd, ?_⟩
    rw [resolventMatrix_two_mul_add_two, hOdd]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, stepMatrixL_def,
        stieltjesQPlus_even_succ m l (j + 1), stieltjesPPlus_even_succ m l (j + 1)] <;> ring

/-- Representation of the odd resolvent matrix $W_{2N-1}(w)$ (`N ≥ 1`) in terms of Stieltjes
polynomials $P^+, Q^+$. -/
theorem resolventMatrix_odd (m l : ℕ → Polynomial ℝ) {N : ℕ} (hN : 1 ≤ N) (w : ℂ) :
    resolventMatrix m l (2 * N - 1) w =
      Matrix.of ![![Polynomial.aeval w (stieltjesQPlus m l (2 * N - 1)),
                    Polynomial.aeval w (stieltjesQPlus m l (2 * N - 2))],
                  ![Polynomial.aeval w (stieltjesPPlus m l (2 * N - 1)),
                    Polynomial.aeval w (stieltjesPPlus m l (2 * N - 2))]] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) - 2 = 2 * j by omega]
  exact (resolventMatrix_pair m l j w).1

/-- Representation of the even resolvent matrix $W_{2N}(w)$ (`N ≥ 1`) in terms of Stieltjes
polynomials $P^+, Q^+$. -/
theorem resolventMatrix_even (m l : ℕ → Polynomial ℝ) {N : ℕ} (hN : 1 ≤ N) (w : ℂ) :
    resolventMatrix m l (2 * N) w =
      Matrix.of ![![Polynomial.aeval w (stieltjesQPlus m l (2 * N - 1)),
                    Polynomial.aeval w (stieltjesQPlus m l (2 * N))],
                  ![Polynomial.aeval w (stieltjesPPlus m l (2 * N - 1)),
                    Polynomial.aeval w (stieltjesPPlus m l (2 * N))]] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 2 by omega]
  exact (resolventMatrix_pair m l j w).2

private lemma stieltjes_wronskian_even_poly_aux (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    stieltjesQPlus m l (2 * j + 1) * stieltjesPPlus m l (2 * j + 2) -
      stieltjesQPlus m l (2 * j + 2) * stieltjesPPlus m l (2 * j + 1) = 1 := by
  induction j with
  | zero => rw [stieltjesPPlus_even_succ, stieltjesQPlus_even_succ]; simp
  | succ j ih =>
    rw [stieltjesPPlus_even_succ m l (j + 1), stieltjesQPlus_even_succ m l (j + 1),
      show 2 * (j + 1) + 1 = 2 * j + 3 by omega, show 2 * (j + 1) = 2 * j + 2 by omega,
      stieltjesPPlus_odd_succ m l j, stieltjesQPlus_odd_succ m l j]
    linear_combination ih

/-- Polynomial Wronskian identity $Q_{2N-1}^+ P_{2N}^+ - Q_{2N}^+ P_{2N-1}^+ = 1$ in `Polynomial ℝ`
for all `N ≥ 1`. -/
theorem stieltjes_wronskian_even_poly (m l : ℕ → Polynomial ℝ) {N : ℕ} (hN : 1 ≤ N) :
    stieltjesQPlus m l (2 * N - 1) * stieltjesPPlus m l (2 * N) -
      stieltjesQPlus m l (2 * N) * stieltjesPPlus m l (2 * N - 1) = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 2 by omega]
  exact stieltjes_wronskian_even_poly_aux m l j

/-- Evaluated Wronskian identity $Q_{2N-1}^+(w) P_{2N}^+(w) - Q_{2N}^+(w) P_{2N-1}^+(w) = 1$ for
all `N ≥ 1` and `w : ℂ`. -/
theorem stieltjes_wronskian_even (m l : ℕ → Polynomial ℝ) {N : ℕ} (hN : 1 ≤ N) (w : ℂ) :
    Polynomial.aeval w (stieltjesQPlus m l (2 * N - 1)) *
        Polynomial.aeval w (stieltjesPPlus m l (2 * N)) -
      Polynomial.aeval w (stieltjesQPlus m l (2 * N)) *
        Polynomial.aeval w (stieltjesPPlus m l (2 * N - 1)) = 1 := by
  simpa using congr_arg (Polynomial.aeval w) (stieltjes_wronskian_even_poly m l hN)

/-- Odd Wronskian identity $Q_{2N-1}^+ P_{2N-2}^+ - Q_{2N-2}^+ P_{2N-1}^+ = 1$ in `Polynomial ℝ`
for all `N ≥ 1`. -/
theorem stieltjes_wronskian_odd_poly (m l : ℕ → Polynomial ℝ) {N : ℕ} (hN : 1 ≤ N) :
    stieltjesQPlus m l (2 * N - 1) * stieltjesPPlus m l (2 * N - 2) -
      stieltjesQPlus m l (2 * N - 2) * stieltjesPPlus m l (2 * N - 1) = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hN
  cases j with
  | zero => simp
  | succ j =>
    rw [show 2 * (j + 1 + 1) - 1 = 2 * j + 3 by omega,
      show 2 * (j + 1 + 1) - 2 = 2 * j + 2 by omega,
      stieltjesPPlus_odd_succ m l j, stieltjesQPlus_odd_succ m l j]
    linear_combination stieltjes_wronskian_even_poly_aux m l j

private lemma stieltjesPPlus_eval_zero_pair (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    (stieltjesPPlus m l (2 * j)).eval 0 = 1 ∧ (stieltjesPPlus m l (2 * j + 1)).eval 0 = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine ⟨?_, ?_⟩
    · rw [show 2 * (j + 1) = 2 * j + 2 by omega, stieltjesPPlus_even_succ]; simp [ih.1, ih.2]
    · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega, stieltjesPPlus_odd_succ]; simp [ih.2]

/-- At `0`, every even-index Stieltjes polynomial of the first kind evaluates to `1`. -/
@[simp, grind =]
theorem stieltjesPPlus_even_eval_zero (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    (stieltjesPPlus m l (2 * j)).eval 0 = 1 := (stieltjesPPlus_eval_zero_pair m l j).1

/-- At `0`, every odd-index Stieltjes polynomial of the first kind evaluates to `0`. -/
@[simp, grind =]
theorem stieltjesPPlus_odd_eval_zero (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    (stieltjesPPlus m l (2 * j + 1)).eval 0 = 0 := (stieltjesPPlus_eval_zero_pair m l j).2

private lemma stieltjesQPlus_eval_zero_pair (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    (stieltjesQPlus m l (2 * j)).eval 0 = ∑ r ∈ Finset.Icc 1 j, (l r).eval 0 ∧
      (stieltjesQPlus m l (2 * j + 1)).eval 0 = 1 := by
  classical
  induction j with
  | zero => simp
  | succ j ih =>
    refine ⟨?_, ?_⟩
    · rw [show 2 * (j + 1) = 2 * j + 2 by omega, stieltjesQPlus_even_succ]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, ih.1, ih.2, mul_one]
      have hIcc : Finset.Icc 1 (j + 1) = Insert.insert (j + 1) (Finset.Icc 1 j) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]; ring
    · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega, stieltjesQPlus_odd_succ]; simp [ih.2]

/-- At `0`, every odd-index Stieltjes polynomial of the second kind evaluates to `1`. -/
@[simp, grind =]
theorem stieltjesQPlus_odd_eval_zero (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    (stieltjesQPlus m l (2 * j + 1)).eval 0 = 1 := (stieltjesQPlus_eval_zero_pair m l j).2

/-- At `0`, the even-index Stieltjes polynomial $Q_{2j}^+(0)$ equals $\sum_{r=1}^j l_r(0)$. -/
theorem stieltjesQPlus_even_eval_zero (m l : ℕ → Polynomial ℝ) (j : ℕ) :
    (stieltjesQPlus m l (2 * j)).eval 0 = ∑ r ∈ Finset.Icc 1 j, (l r).eval 0 :=
  (stieltjesQPlus_eval_zero_pair m l j).1

end Papers.arxiv_2501_05853

end

end
