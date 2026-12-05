module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asmaa Eldesoukey, Mahmoud Abdelgalil,
   Tryphon T. Georgiou, "Collective steering: Tracer-informed dynamics", arXiv:2505.01975,
   https://arxiv.org/abs/2505.01975. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01975.RunningDistribution
public import Papers.arxiv_2505_01975.TracerTrajectories

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Collective Steering Examples

This module formalizes Section IV ("Examples", Example I `\label{sec:example-1}` and Example II)
of Eldesoukey, Abdelgalil, and Georgiou, *Collective steering: Tracer-informed dynamics*
(`arXiv:2505.01975`). For each two-dimensional example we construct the exact covariance matrices,
principal matrix square roots, special orthogonal rotations, terminal state-transition matrices,
initial null-space basis, and explicit smooth admissible feedback/state-transition pairs, proving
joint non-vacuity of `exists_isOptimalProblem1` and `exists_isOptimalProblem3`.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.01975».rot2D`, `Papers.«arxiv-2505.01975».rot2D_mul_transpose`,
  `Papers.«arxiv-2505.01975».rot2D_det`:
  planar clockwise rotation matrices in $\mathrm{SO}(2)$ and their orthogonality properties.
* `Papers.«arxiv-2505.01975».ex1Y₀`, `Papers.«arxiv-2505.01975».ex1Y₁`,
  `Papers.«arxiv-2505.01975».ex1S₀`, `Papers.«arxiv-2505.01975».ex1S₁`,
  `Papers.«arxiv-2505.01975».ex1S₁Sqrt`, `Papers.«arxiv-2505.01975».ex1CovCurve`,
  `Papers.«arxiv-2505.01975».ex1U₁`, `Papers.«arxiv-2505.01975».ex1Φ₁`,
  `Papers.«arxiv-2505.01975».ex1Φ₁_mem_terminalSurface`,
  `Papers.«arxiv-2505.01975».ex1_isAdmissibleProblem1`,
  `Papers.«arxiv-2505.01975».ex1_exists_optimal`:
  Example I data (McCann displacement interpolation between $\Sigma_0 = I$ and $\Sigma_1$ with
  endpoint tracer displacement), exact terminal transition matrix
  $\Phi_1^\star = \Sigma_1^{1/2} U_1$, and existence of an absolute minimizer for Problem 1.
* `Papers.«arxiv-2505.01975».ex2Y₀`, `Papers.«arxiv-2505.01975».ex2Y₁`,
  `Papers.«arxiv-2505.01975».ex2S₀`, `Papers.«arxiv-2505.01975».ex2S₁`,
  `Papers.«arxiv-2505.01975».ex2O₁`, `Papers.«arxiv-2505.01975».ex2Φ₁`,
  `Papers.«arxiv-2505.01975».ex2N₀`, `Papers.«arxiv-2505.01975».ex2Φ₁_mem_terminalSurface`,
  `Papers.«arxiv-2505.01975».ex2N₀_isInitialNullBasis`,
  `Papers.«arxiv-2505.01975».ex2_isAdmissibleProblem3`,
  `Papers.«arxiv-2505.01975».ex2_exists_optimal`:
  Example II data ($\Sigma_0 = I$, $\Sigma_1 = 3I$, full-column-rank $C^1$ tracer trajectory,
  initial null-space complement $N_0$), exact terminal transition matrix
  $\Phi_1^\star = \sqrt{3} O_1$, and existence of an absolute minimizer for Problem 3 with
  $\varepsilon = 1$.

## Source correspondence

* Section IV.A, Example I (`\label{sec:example-1}`, lines 579–632 of `main.tex`):
  * Endpoint tracers `\eqref{eq:tracer0,1}`: `ex1Y₀`, `ex1Y₁`.
  * Endpoint covariances and McCann flow `\eqref{eq:sigmas_ex1}`, `\eqref{eq:McCannflow}`:
    `ex1S₀`, `ex1S₁`, `ex1S₁Sqrt`, `ex1CovCurve`.
  * Special orthogonal factor $U_1 \in \mathrm{SO}(2)$ (rotation by $67.5^\circ$) and terminal
    transition matrix `\eqref{eq:phiex1}`: `ex1U₁`, `ex1Φ₁`, `ex1Φ₁_eq_sqrt_mul_U₁`,
    `ex1Φ₁_mem_terminalSurface`.
  * Admissible pair and existence of an optimal steering law: `ex1AdmissibleΦ`, `ex1AdmissibleK`,
    `ex1_isAdmissibleProblem1`, `ex1_exists_optimal`.
* Section IV.B, Example II (lines 634–662 of `main.tex`):
  * Endpoint tracers `\eqref{eq:tracer0-1}` and covariances $\Sigma_0 = I$, $\Sigma_1 = 3I$:
    `ex2Y₀`, `ex2Y₁`, `ex2S₀`, `ex2S₁`.
  * Special orthogonal factor $O_1 \in \mathrm{SO}(2)$ (rotation by $-120^\circ$), terminal
    transition matrix $\Phi_1^\star = \Sigma_1^{1/2} O_1$, and initial null-space basis $N_0$:
    `ex2O₁`, `ex2Φ₁`, `ex2N₀`, `ex2Φ₁_mem_terminalSurface`, `ex2N₀_isInitialNullBasis`.
  * Full-column-rank $C^1$ tracer trajectory, admissible pair, and existence of an optimal steering
    law for $\varepsilon = 1$: `ex2AdmissibleΦ`, `ex2TracerCurve`, `ex2AdmissibleK`,
    `isC1Curve_ex2TracerCurve`, `isFullColumnRankCurve_ex2TracerCurve`,
    `ex2_isAdmissibleProblem3`, `ex2_exists_optimal`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder NNReal
  Papers.arxiv_2505_01975.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2505_01975

/-! ### Planar Rotations and Smooth State-Transition Constructors -/

section PlanarRotationsAndHelpers

/-- Planar clockwise rotation matrix by angle `θ` in $\mathrm{SO}(2)$. -/
noncomputable def rot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

/-- Definitional unfolding of `rot2D`. -/
theorem rot2D_def (θ : ℝ) :
    rot2D θ = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl

@[simp, grind =]
theorem rot2D_apply (θ : ℝ) :
    rot2D θ = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl

theorem rot2D_zero : rot2D 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2D]

theorem rot2D_mul_transpose (θ : ℝ) : rot2D θ * (rot2D θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2D, Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.cos_sq_add_sin_sq,
      Real.sin_sq_add_cos_sq]
  all_goals ring

theorem rot2D_transpose_mul (θ : ℝ) : (rot2D θ)ᵀ * rot2D θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2D, Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.cos_sq_add_sin_sq,
      Real.sin_sq_add_cos_sq]
  all_goals ring

theorem rot2D_det (θ : ℝ) : (rot2D θ).det = 1 := by
  simp only [rot2D, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, ← sq]
  linear_combination Real.cos_sq_add_sin_sq θ

theorem rot2D_isUnit (θ : ℝ) : IsUnit (rot2D θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, rot2D_det]
  exact isUnit_one

private lemma contDiff_of_fin2x2 {f : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : ContDiff ℝ ∞ (fun t ↦ f t 0 0)) (h01 : ContDiff ℝ ∞ (fun t ↦ f t 0 1))
    (h10 : ContDiff ℝ ∞ (fun t ↦ f t 1 0)) (h11 : ContDiff ℝ ∞ (fun t ↦ f t 1 1)) :
    ContDiff ℝ ∞ f := by
  have heq : f = fun t ↦
      f t 0 0 • Matrix.single 0 0 (1 : ℝ) + f t 0 1 • Matrix.single 0 1 (1 : ℝ) +
      f t 1 0 • Matrix.single 1 0 (1 : ℝ) + f t 1 1 • Matrix.single 1 1 (1 : ℝ) := by
    ext t i j
    fin_cases i <;> fin_cases j <;> simp
  rw [heq]
  exact (((h00.smul contDiff_const).add (h01.smul contDiff_const)).add
    (h10.smul contDiff_const)).add (h11.smul contDiff_const)

private lemma contDiff_rot2D : ContDiff ℝ ∞ rot2D := by
  refine contDiff_of_fin2x2 ?_ ?_ ?_ ?_
  · simpa [rot2D] using Real.contDiff_cos
  · simpa [rot2D] using Real.contDiff_sin
  · simpa [rot2D] using Real.contDiff_sin.neg
  · simpa [rot2D] using Real.contDiff_cos

private lemma isSquareIntegrableOn_and_isStateTransitionPair_of_isC1Curve {n : ℕ}
    {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΦ_c1 : IsC1Curve Φ) (hΦ0 : Φ 0 = 1)
    (hΦ_unit : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (Φ t)) :
    IsSquareIntegrableOn (fun t ↦ timeDeriv Φ t * (Φ t)⁻¹) ∧
      IsStateTransitionPair (fun t ↦ timeDeriv Φ t * (Φ t)⁻¹) Φ := by
  let K : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ timeDeriv Φ t * (Φ t)⁻¹
  have hK_cont : ContinuousOn K (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_mul hΦ_c1.continuousOn_timeDeriv
      (continuousOn_matrix_inv hΦ_c1.continuousOn hΦ_unit)
  refine ⟨isSquareIntegrableOn_of_continuousOn hK_cont,
    hΦ_c1.absolutelyContinuousOnInterval, hΦ0, hΦ_unit, fun t ht _ ↦ ?_⟩
  have hdet : IsUnit (Φ t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hΦ_unit t ht)
  have hKΦ : K t * Φ t = timeDeriv Φ t := by
    dsimp only [K]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, mul_one]
  rw [hKΦ]
  exact hΦ_c1.hasDerivWithinAt_timeDeriv ht

private lemma cos_three_pi_div_eight :
    Real.cos (3 * Real.pi / 8) = (1 / 2) * Real.sqrt (2 - Real.sqrt 2) := by
  have hpi : 3 * Real.pi / 8 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hcos_nn : 0 ≤ Real.cos (3 * Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩
  have hsub_nn : 0 ≤ 2 - Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hrhs_nn : 0 ≤ (1 / 2) * Real.sqrt (2 - Real.sqrt 2) := by positivity
  have h2x : 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 := by ring
  have hcos2 : Real.cos (2 * (3 * Real.pi / 8)) = -(Real.sqrt 2 / 2) := by
    rw [h2x, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsq_eq : (Real.cos (3 * Real.pi / 8)) ^ 2 =
      ((1 / 2) * Real.sqrt (2 - Real.sqrt 2)) ^ 2 := by
    have hdbl := Real.cos_two_mul (3 * Real.pi / 8)
    rw [hcos2] at hdbl
    rw [mul_pow, Real.sq_sqrt hsub_nn]
    linarith
  nlinarith

private lemma sin_three_pi_div_eight :
    Real.sin (3 * Real.pi / 8) = (1 / 2) * Real.sqrt (Real.sqrt 2 + 2) := by
  have h0 : 0 ≤ 3 * Real.pi / 8 := by positivity
  have hpi : 3 * Real.pi / 8 ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (3 * Real.pi / 8) := Real.sin_nonneg_of_mem_Icc ⟨h0, hpi⟩
  have hadd_nn : 0 ≤ Real.sqrt 2 + 2 := by positivity
  have hrhs_nn : 0 ≤ (1 / 2) * Real.sqrt (Real.sqrt 2 + 2) := by positivity
  have h2x : 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 := by ring
  have hcos2 : Real.cos (2 * (3 * Real.pi / 8)) = -(Real.sqrt 2 / 2) := by
    rw [h2x, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsq_eq : (Real.sin (3 * Real.pi / 8)) ^ 2 =
      ((1 / 2) * Real.sqrt (Real.sqrt 2 + 2)) ^ 2 := by
    have hdbl := Real.cos_two_mul (3 * Real.pi / 8)
    have hpyth := Real.sin_sq_add_cos_sq (3 * Real.pi / 8)
    rw [hcos2] at hdbl
    rw [mul_pow, Real.sq_sqrt hadd_nn]
    linarith
  nlinarith

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

end PlanarRotationsAndHelpers

/-! ### Example I: McCann Covariance Interpolation with Tracer Displacement -/

section Example1

/-- Initial single-tracer position $Y_0 = \begin{bmatrix} -1 \\ 0 \end{bmatrix}$ in Example I. -/
def ex1Y₀ : Matrix (Fin 2) (Fin 1) ℝ := !![-1; 0]

/-- Definitional unfolding of `ex1Y₀`. -/
@[simp, grind =]
theorem ex1Y₀_def : ex1Y₀ = !![-1; 0] := rfl

/-- Terminal single-tracer position $Y_1 = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$ in Example I. -/
def ex1Y₁ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Definitional unfolding of `ex1Y₁`. -/
@[simp, grind =]
theorem ex1Y₁_def : ex1Y₁ = !![0; 1] := rfl

/-- Initial ensemble covariance $\Sigma_0 = I_2$ in Example I. -/
def ex1S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional unfolding of `ex1S₀`. -/
@[simp, grind =]
theorem ex1S₀_def : ex1S₀ = 1 := rfl

/-- Terminal ensemble covariance
$\Sigma_1 = \begin{bmatrix} 2 & \sqrt{2} \\ \sqrt{2} & 2 \end{bmatrix}$ in Example I. -/
noncomputable def ex1S₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2, Real.sqrt 2; Real.sqrt 2, 2]

/-- Definitional unfolding of `ex1S₁`. -/
@[simp, grind =]
theorem ex1S₁_def : ex1S₁ = !![2, Real.sqrt 2; Real.sqrt 2, 2] := rfl

theorem ex1S₀_mem_symPosDefSet : ex1S₀ ∈ symPosDefSet 2 := by
  rw [mem_symPosDefSet_iff_isSymm_and_dotProduct_pos]
  refine ⟨Matrix.isSymm_one, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    exact hx (funext (Fin.forall_fin_two.mpr h))
  simp only [ex1S₀, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
  rcases hne with h0 | h1
  · have hp : 0 < x 0 * x 0 := mul_self_pos.mpr h0
    nlinarith [mul_self_nonneg (x 1)]
  · have hp : 0 < x 1 * x 1 := mul_self_pos.mpr h1
    nlinarith [mul_self_nonneg (x 0)]

theorem ex1S₁_mem_symPosDefSet : ex1S₁ ∈ symPosDefSet 2 := by
  rw [mem_symPosDefSet_iff_isSymm_and_dotProduct_pos]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ex1S₁]
  · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (funext (Fin.forall_fin_two.mpr h))
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hquad : x ⬝ᵥ ex1S₁ *ᵥ x =
        2 * (x 0 + (Real.sqrt 2 / 2) * x 1) ^ 2 + (x 1) ^ 2 := by
      simp only [ex1S₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
      linear_combination -(1 / 2 : ℝ) * (x 1) ^ 2 * hsq2
    rw [hquad]
    rcases hne with h0 | h1
    · by_cases hx1 : x 1 = 0
      · rw [hx1]
        have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        linarith
      · have hp : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
        nlinarith [sq_nonneg (x 0 + (Real.sqrt 2 / 2) * x 1)]
    · have hp : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 + (Real.sqrt 2 / 2) * x 1)]

/-- Principal symmetric positive-definite square root $\Sigma_1^{1/2}$ of $\Sigma_1$ in Example I.
-/
noncomputable def ex1S₁Sqrt : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2) * (Real.sqrt (Real.sqrt 2 + 2) + Real.sqrt (2 - Real.sqrt 2)),
     (1 / 2) * (Real.sqrt (Real.sqrt 2 + 2) - Real.sqrt (2 - Real.sqrt 2));
     (1 / 2) * (Real.sqrt (Real.sqrt 2 + 2) - Real.sqrt (2 - Real.sqrt 2)),
     (1 / 2) * (Real.sqrt (Real.sqrt 2 + 2) + Real.sqrt (2 - Real.sqrt 2))]

/-- Definitional unfolding of `ex1S₁Sqrt`. -/
@[simp, grind =]
theorem ex1S₁Sqrt_def :
    ex1S₁Sqrt =
      !![(1 / 2) * (Real.sqrt (Real.sqrt 2 + 2) + Real.sqrt (2 - Real.sqrt 2)),
         (1 / 2) * (Real.sqrt (Real.sqrt 2 + 2) - Real.sqrt (2 - Real.sqrt 2));
         (1 / 2) * (Real.sqrt (Real.sqrt 2 + 2) - Real.sqrt (2 - Real.sqrt 2)),
         (1 / 2) * (Real.sqrt (Real.sqrt 2 + 2) + Real.sqrt (2 - Real.sqrt 2))] := rfl

theorem ex1S₁Sqrt_isSymm : ex1S₁Sqrt.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1S₁Sqrt]

private lemma ex1_sqrt_identities :
    Real.sqrt (Real.sqrt 2 + 2) ^ 2 = Real.sqrt 2 + 2 ∧
      Real.sqrt (2 - Real.sqrt 2) ^ 2 = 2 - Real.sqrt 2 ∧
      Real.sqrt (Real.sqrt 2 + 2) * Real.sqrt (2 - Real.sqrt 2) = Real.sqrt 2 := by
  have hadd_nn : 0 ≤ Real.sqrt 2 + 2 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsub_nn : 0 ≤ 2 - Real.sqrt 2 := by
    have hle : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  refine ⟨Real.sq_sqrt hadd_nn, Real.sq_sqrt hsub_nn, ?_⟩
  rw [← Real.sqrt_mul hadd_nn]
  have hprod : (Real.sqrt 2 + 2) * (2 - Real.sqrt 2) = 2 := by
    linear_combination -hsq2
  rw [hprod]

theorem ex1S₁Sqrt_mul_self : ex1S₁Sqrt * ex1S₁Sqrt = ex1S₁ := by
  obtain ⟨ha2, hb2, _⟩ := ex1_sqrt_identities
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1S₁Sqrt, ex1S₁, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (1 / 2 : ℝ) * ha2 + (1 / 2 : ℝ) * hb2
  · linear_combination (1 / 2 : ℝ) * ha2 - (1 / 2 : ℝ) * hb2
  · linear_combination (1 / 2 : ℝ) * ha2 - (1 / 2 : ℝ) * hb2
  · linear_combination (1 / 2 : ℝ) * ha2 + (1 / 2 : ℝ) * hb2

theorem ex1S₁Sqrt_mem_symPosDefSet : ex1S₁Sqrt ∈ symPosDefSet 2 := by
  rw [mem_symPosDefSet_iff_isSymm_and_dotProduct_pos]
  refine ⟨ex1S₁Sqrt_isSymm, fun x hx ↦ ?_⟩
  have ha_pos : 0 < Real.sqrt (Real.sqrt 2 + 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < Real.sqrt (2 - Real.sqrt 2) := by
    refine Real.sqrt_pos.mpr ?_
    have hlt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hquad : x ⬝ᵥ ex1S₁Sqrt *ᵥ x =
      (Real.sqrt (Real.sqrt 2 + 2) / 2) * (x 0 + x 1) ^ 2 +
        (Real.sqrt (2 - Real.sqrt 2) / 2) * (x 0 - x 1) ^ 2 := by
    simp only [ex1S₁Sqrt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    ring
  rw [hquad]
  have hne : x 0 + x 1 ≠ 0 ∨ x 0 - x 1 ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;> linarith [h.1, h.2]
  rcases hne with hsum | hdiff
  · have hp : 0 < (x 0 + x 1) ^ 2 := sq_pos_of_ne_zero hsum
    nlinarith [sq_nonneg (x 0 - x 1)]
  · have hp : 0 < (x 0 - x 1) ^ 2 := sq_pos_of_ne_zero hdiff
    nlinarith [sq_nonneg (x 0 + x 1)]

private noncomputable def ex1InterpFactor (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • ex1S₁Sqrt

private lemma isC1Curve_ex1InterpFactor : IsC1Curve ex1InterpFactor := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    (contDiff_const.sub contDiff_id).smul contDiff_const
  have h2 : ContDiff ℝ ∞ (fun t : ℝ ↦ t • ex1S₁Sqrt) :=
    contDiff_id.smul contDiff_const
  exact (h1.add h2).contDiffOn.of_le (by simp)

private lemma ex1InterpFactor_mem_symPosDefSet {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ex1InterpFactor t ∈ symPosDefSet 2 := by
  rw [mem_symPosDefSet_iff_isSymm_and_dotProduct_pos]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · dsimp only [ex1InterpFactor]
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_smul, ex1S₁Sqrt_isSymm.eq]
  · have h1 := (mem_symPosDefSet_iff_isSymm_and_dotProduct_pos.mp ex1S₀_mem_symPosDefSet).2 x hx
    have h2 := (mem_symPosDefSet_iff_isSymm_and_dotProduct_pos.mp ex1S₁Sqrt_mem_symPosDefSet).2 x hx
    rw [ex1S₀_def] at h1
    have hdot : x ⬝ᵥ ex1InterpFactor t *ᵥ x =
        (1 - t) * (x ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) +
          t * (x ⬝ᵥ ex1S₁Sqrt *ᵥ x) := by
      simp only [ex1InterpFactor, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    rw [hdot]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    by_cases htz : t = 0
    · rw [htz]; linarith
    · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
      nlinarith

/-- McCann displacement-interpolation covariance curve
$\Sigma_t = ((1 - t) I + t \Sigma_1^{1/2})((1 - t) I + t \Sigma_1^{1/2})^\top$ in Example I. -/
noncomputable def ex1CovCurve (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • ex1S₁Sqrt) *
    ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • ex1S₁Sqrt)ᵀ

/-- Definitional unfolding of `ex1CovCurve`. -/
theorem ex1CovCurve_def (t : ℝ) :
    ex1CovCurve t =
      ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • ex1S₁Sqrt) *
        ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • ex1S₁Sqrt)ᵀ := rfl

@[simp, grind =]
theorem ex1CovCurve_apply (t : ℝ) :
    ex1CovCurve t =
      ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • ex1S₁Sqrt) *
        ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • ex1S₁Sqrt)ᵀ := rfl

theorem ex1CovCurve_zero : ex1CovCurve 0 = ex1S₀ := by
  simp [ex1CovCurve, ex1S₀]

theorem ex1CovCurve_one : ex1CovCurve 1 = ex1S₁ := by
  rw [ex1CovCurve_def, sub_self, zero_smul, zero_add, one_smul, ex1S₁Sqrt_isSymm.eq,
    ex1S₁Sqrt_mul_self]

theorem isC1Curve_ex1CovCurve : IsC1Curve ex1CovCurve :=
  isC1Curve_ex1InterpFactor.mul isC1Curve_ex1InterpFactor.transpose

theorem ex1CovCurve_mem_symPosDefSet : ∀ t ∈ Icc (0 : ℝ) 1, ex1CovCurve t ∈ symPosDefSet 2 := by
  intro t ht
  have hL := ex1InterpFactor_mem_symPosDefSet ht
  have hL_symm : (ex1InterpFactor t).IsSymm := isSymm_of_mem_symPosDefSet hL
  have hL_unit : IsUnit (ex1InterpFactor t) := isUnit_of_mem_symPosDefSet hL
  rw [mem_symPosDefSet_iff_isSymm_and_dotProduct_pos]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · change (ex1InterpFactor t * (ex1InterpFactor t)ᵀ).IsSymm
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  · change 0 < x ⬝ᵥ (ex1InterpFactor t * (ex1InterpFactor t)ᵀ) *ᵥ x
    have hLt_unit : IsUnit (ex1InterpFactor t)ᵀ := by
      rwa [hL_symm.eq]
    have hinj : Function.Injective ((ex1InterpFactor t)ᵀ *ᵥ ·) :=
      Matrix.mulVec_injective_iff_isUnit.mpr hLt_unit
    have hne : (ex1InterpFactor t)ᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by simpa using h0))
    have hdot : x ⬝ᵥ (ex1InterpFactor t * (ex1InterpFactor t)ᵀ) *ᵥ x =
        ((ex1InterpFactor t)ᵀ *ᵥ x) ⬝ᵥ ((ex1InterpFactor t)ᵀ *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hdot]
    have hnn : 0 ≤ ((ex1InterpFactor t)ᵀ *ᵥ x) ⬝ᵥ ((ex1InterpFactor t)ᵀ *ᵥ x) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    exact lt_of_le_of_ne hnn (Ne.symm (dotProduct_self_eq_zero.not.mpr hne))

/-- Special orthogonal rotation factor $U_1 \in \mathrm{SO}(2)$ (rotation by $67.5^\circ$) in
Example I. -/
noncomputable def ex1U₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2) * Real.sqrt (2 - Real.sqrt 2), (1 / 2) * Real.sqrt (Real.sqrt 2 + 2);
     -(1 / 2) * Real.sqrt (Real.sqrt 2 + 2), (1 / 2) * Real.sqrt (2 - Real.sqrt 2)]

/-- Definitional unfolding of `ex1U₁`. -/
@[simp, grind =]
theorem ex1U₁_def :
    ex1U₁ =
      !![(1 / 2) * Real.sqrt (2 - Real.sqrt 2), (1 / 2) * Real.sqrt (Real.sqrt 2 + 2);
         -(1 / 2) * Real.sqrt (Real.sqrt 2 + 2), (1 / 2) * Real.sqrt (2 - Real.sqrt 2)] := rfl

theorem rot2D_three_pi_div_eight : rot2D (3 * Real.pi / 8) = ex1U₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2D, ex1U₁, cos_three_pi_div_eight, sin_three_pi_div_eight]

theorem ex1U₁_orth : ex1U₁ * ex1U₁ᵀ = 1 := by
  rw [← rot2D_three_pi_div_eight]
  exact rot2D_mul_transpose _

theorem ex1U₁_det : ex1U₁.det = 1 := by
  rw [← rot2D_three_pi_div_eight]
  exact rot2D_det _

/-- Terminal state-transition matrix $\Phi_1^\star = \begin{bmatrix} 0 & \sqrt{2} \\ -1 & 1
\end{bmatrix}$ in Example I. -/
noncomputable def ex1Φ₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, Real.sqrt 2; -1, 1]

/-- Definitional unfolding of `ex1Φ₁`. -/
@[simp, grind =]
theorem ex1Φ₁_def : ex1Φ₁ = !![0, Real.sqrt 2; -1, 1] := rfl

theorem ex1Φ₁_eq_sqrt_mul_U₁ : ex1Φ₁ = ex1S₁Sqrt * ex1U₁ := by
  obtain ⟨ha2, hb2, hab⟩ := ex1_sqrt_identities
  symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1S₁Sqrt, ex1U₁, ex1Φ₁, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (1 / 2 : ℝ) * hab - (1 / 4 : ℝ) * ha2 + (1 / 4 : ℝ) * hb2
  · linear_combination (1 / 2 : ℝ) * hab + (1 / 4 : ℝ) * ha2 - (1 / 4 : ℝ) * hb2
  · linear_combination -(1 / 4 : ℝ) * ha2 - (1 / 4 : ℝ) * hb2
  · linear_combination (1 / 4 : ℝ) * ha2 + (1 / 4 : ℝ) * hb2

theorem ex1Φ₁_cov : ex1Φ₁ * ex1S₀ * ex1Φ₁ᵀ = ex1S₁ := by
  rw [ex1Φ₁_eq_sqrt_mul_U₁, ex1S₀, mul_one, Matrix.transpose_mul, ex1S₁Sqrt_isSymm.eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc ex1U₁, ex1U₁_orth, one_mul, ex1S₁Sqrt_mul_self]

theorem ex1Φ₁_tracer : ex1Φ₁ * ex1Y₀ = ex1Y₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1Φ₁, ex1Y₀, ex1Y₁, Matrix.mul_apply, Fin.sum_univ_two]

theorem ex1Φ₁_mem_terminalSurface : ex1Φ₁ ∈ terminalSurface ex1S₀ ex1S₁ ex1Y₀ ex1Y₁ := by
  refine ⟨?_, ex1Φ₁_cov, ex1Φ₁_tracer⟩
  rw [ex1Φ₁_eq_sqrt_mul_U₁]
  exact (isUnit_of_mem_symPosDefSet ex1S₁Sqrt_mem_symPosDefSet).mul
    (rot2D_three_pi_div_eight ▸ rot2D_isUnit _)

/-- Explicit smooth state-transition curve steering `ex1S₀` to `ex1S₁` along `ex1CovCurve` while
transporting `ex1Y₀` to `ex1Y₁`. -/
noncomputable def ex1AdmissibleΦ (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • ex1S₁Sqrt) * rot2D (t * (3 * Real.pi / 8))

/-- Definitional unfolding of `ex1AdmissibleΦ`. -/
theorem ex1AdmissibleΦ_def (t : ℝ) :
    ex1AdmissibleΦ t =
      ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • ex1S₁Sqrt) *
        rot2D (t * (3 * Real.pi / 8)) := rfl

@[simp, grind =]
theorem ex1AdmissibleΦ_apply (t : ℝ) :
    ex1AdmissibleΦ t =
      ((1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • ex1S₁Sqrt) *
        rot2D (t * (3 * Real.pi / 8)) := rfl

/-- Explicit continuous feedback gain generating `ex1AdmissibleΦ`. -/
noncomputable def ex1AdmissibleK (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  timeDeriv ex1AdmissibleΦ t * (ex1AdmissibleΦ t)⁻¹

/-- Definitional unfolding of `ex1AdmissibleK`. -/
theorem ex1AdmissibleK_def (t : ℝ) :
    ex1AdmissibleK t = timeDeriv ex1AdmissibleΦ t * (ex1AdmissibleΦ t)⁻¹ := rfl

@[simp, grind =]
theorem ex1AdmissibleK_apply (t : ℝ) :
    ex1AdmissibleK t = timeDeriv ex1AdmissibleΦ t * (ex1AdmissibleΦ t)⁻¹ := rfl

private lemma isC1Curve_ex1AdmissibleΦ : IsC1Curve ex1AdmissibleΦ := by
  have hrot : IsC1Curve (fun t : ℝ ↦ rot2D (t * (3 * Real.pi / 8))) :=
    (contDiff_rot2D.comp (contDiff_id.mul contDiff_const)).contDiffOn.of_le (by simp)
  exact isC1Curve_ex1InterpFactor.mul hrot

private lemma ex1AdmissibleΦ_zero : ex1AdmissibleΦ 0 = 1 := by
  rw [ex1AdmissibleΦ_def, sub_zero, one_smul, zero_smul, add_zero, zero_mul, rot2D_zero,
    Matrix.mul_one]

private lemma ex1AdmissibleΦ_one : ex1AdmissibleΦ 1 = ex1Φ₁ := by
  rw [ex1AdmissibleΦ_def, sub_self, zero_smul, zero_add, one_smul, one_mul,
    rot2D_three_pi_div_eight, ex1Φ₁_eq_sqrt_mul_U₁]

private lemma ex1AdmissibleΦ_isUnit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (ex1AdmissibleΦ t) :=
  (isUnit_of_mem_symPosDefSet (ex1InterpFactor_mem_symPosDefSet ht)).mul (rot2D_isUnit _)

/-- Joint admissibility of `(ex1AdmissibleK, ex1AdmissibleΦ)` for Problem 1 in Example I. -/
theorem ex1_isAdmissibleProblem1 :
    IsAdmissibleProblem1 ex1CovCurve ex1Y₀ ex1Y₁ ex1AdmissibleK ex1AdmissibleΦ := by
  obtain ⟨hK_sq, hPair⟩ :=
    isSquareIntegrableOn_and_isStateTransitionPair_of_isC1Curve
      isC1Curve_ex1AdmissibleΦ ex1AdmissibleΦ_zero (fun _ ht ↦ ex1AdmissibleΦ_isUnit ht)
  refine ⟨hK_sq, hPair, ?_, ?_,
    intervalIntegrable_kineticEnergy_integrand (ex1CovCurve 0) hK_sq
      isC1Curve_ex1AdmissibleΦ.continuousOn⟩
  · intro t _
    rw [ex1CovCurve_zero, ex1S₀_def, Matrix.mul_one]
    dsimp only [ex1AdmissibleΦ]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rot2D _),
      rot2D_mul_transpose, Matrix.one_mul, ex1CovCurve_apply]
  · refine ⟨?_, ?_⟩
    · rw [ex1AdmissibleΦ_zero, Matrix.one_mul]
    · rw [ex1AdmissibleΦ_one, ex1Φ₁_tracer]

/-- Existence of an absolute minimizer `(Kstar, Φstar)` for Problem 1 in Example I. -/
theorem ex1_exists_optimal :
    ∃ Kstar Φstar, IsOptimalProblem1 ex1CovCurve ex1Y₀ ex1Y₁ Kstar Φstar :=
  exists_isOptimalProblem1 isC1Curve_ex1CovCurve ex1CovCurve_mem_symPosDefSet
    ⟨ex1AdmissibleK, ex1AdmissibleΦ, ex1_isAdmissibleProblem1⟩

end Example1

/-! ### Example II: Full Tracer Trajectory with Attention Regularization -/

section Example2

/-- Initial single-tracer position $Y_0 = \begin{bmatrix} -\sqrt{3}/2 \\ 1/2 \end{bmatrix}$ in
Example II. -/
noncomputable def ex2Y₀ : Matrix (Fin 2) (Fin 1) ℝ := !![-(Real.sqrt 3 / 2); 1 / 2]

/-- Definitional unfolding of `ex2Y₀`. -/
@[simp, grind =]
theorem ex2Y₀_def : ex2Y₀ = !![-(Real.sqrt 3 / 2); 1 / 2] := rfl

/-- Terminal single-tracer position $Y_1 = \begin{bmatrix} 0 \\ -\sqrt{3} \end{bmatrix}$ in
Example II. -/
noncomputable def ex2Y₁ : Matrix (Fin 2) (Fin 1) ℝ := !![0; -Real.sqrt 3]

/-- Definitional unfolding of `ex2Y₁`. -/
@[simp, grind =]
theorem ex2Y₁_def : ex2Y₁ = !![0; -Real.sqrt 3] := rfl

/-- Initial ensemble covariance $\Sigma_0 = I_2$ in Example II. -/
def ex2S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional unfolding of `ex2S₀`. -/
@[simp, grind =]
theorem ex2S₀_def : ex2S₀ = 1 := rfl

/-- Terminal ensemble covariance $\Sigma_1 = 3 I_2$ in Example II. -/
def ex2S₁ : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1

/-- Definitional unfolding of `ex2S₁`. -/
@[simp, grind =]
theorem ex2S₁_def : ex2S₁ = (3 : ℝ) • 1 := rfl

theorem ex2S₀_mem_symPosDefSet : ex2S₀ ∈ symPosDefSet 2 :=
  ex1S₀_mem_symPosDefSet

theorem ex2S₁_mem_symPosDefSet : ex2S₁ ∈ symPosDefSet 2 := by
  rw [mem_symPosDefSet_iff_isSymm_and_dotProduct_pos]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · dsimp only [ex2S₁]
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  · have h1 := (mem_symPosDefSet_iff_isSymm_and_dotProduct_pos.mp ex2S₀_mem_symPosDefSet).2 x hx
    have hdot : x ⬝ᵥ ex2S₁ *ᵥ x = 3 * (x ⬝ᵥ ex2S₀ *ᵥ x) := by
      simp [ex2S₁, ex2S₀, Matrix.smul_mulVec, dotProduct_smul]
    rw [hdot]
    linarith

/-- Special orthogonal rotation factor $O_1 \in \mathrm{SO}(2)$ (rotation by $-120^\circ$) in
Example II. -/
noncomputable def ex2O₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(1 / 2), -(Real.sqrt 3 / 2); Real.sqrt 3 / 2, -(1 / 2)]

/-- Definitional unfolding of `ex2O₁`. -/
@[simp, grind =]
theorem ex2O₁_def :
    ex2O₁ = !![-(1 / 2), -(Real.sqrt 3 / 2); Real.sqrt 3 / 2, -(1 / 2)] := rfl

theorem rot2D_neg_two_pi_div_three : rot2D (-(2 * Real.pi / 3)) = ex2O₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2D, ex2O₁, Real.cos_neg, Real.sin_neg, cos_two_pi_div_three, sin_two_pi_div_three]

theorem ex2O₁_orth : ex2O₁ * ex2O₁ᵀ = 1 := by
  rw [← rot2D_neg_two_pi_div_three]
  exact rot2D_mul_transpose _

theorem ex2O₁_det : ex2O₁.det = 1 := by
  rw [← rot2D_neg_two_pi_div_three]
  exact rot2D_det _

/-- Terminal state-transition matrix $\Phi_1^\star = \sqrt{3} O_1$ in Example II. -/
noncomputable def ex2Φ₁ : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 3 • ex2O₁

/-- Definitional unfolding of `ex2Φ₁`. -/
@[simp, grind =]
theorem ex2Φ₁_def : ex2Φ₁ = Real.sqrt 3 • ex2O₁ := rfl

theorem ex2Φ₁_cov : ex2Φ₁ * ex2S₀ * ex2Φ₁ᵀ = ex2S₁ := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [ex2Φ₁_def, ex2S₀_def, Matrix.mul_one, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hsq3, ex2O₁_orth, ex2S₁_def]

theorem ex2Φ₁_tracer : ex2Φ₁ * ex2Y₀ = ex2Y₁ := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [ex2Φ₁_def, Matrix.smul_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex2O₁, ex2Y₀, ex2Y₁]
  · ring
  · linear_combination (-(1 / 4 : ℝ) * Real.sqrt 3) * hsq3

theorem ex2Φ₁_mem_terminalSurface : ex2Φ₁ ∈ terminalSurface ex2S₀ ex2S₁ ex2Y₀ ex2Y₁ := by
  refine ⟨?_, ex2Φ₁_cov, ex2Φ₁_tracer⟩
  have hsq_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hO₁_unit : IsUnit ex2O₁ := rot2D_neg_two_pi_div_three ▸ rot2D_isUnit _
  exact IsUnit.smul (IsUnit.mk0 (Real.sqrt 3) hsq_ne).unit hO₁_unit

/-- Full-row-rank initial null-space basis $N_0 = \begin{bmatrix} 1/2 & \sqrt{3}/2 \end{bmatrix}$
orthogonal to $Y_0$ in Example II. -/
noncomputable def ex2N₀ : Matrix (Fin 1) (Fin 2) ℝ := !![1 / 2, Real.sqrt 3 / 2]

/-- Definitional unfolding of `ex2N₀`. -/
@[simp, grind =]
theorem ex2N₀_def : ex2N₀ = !![1 / 2, Real.sqrt 3 / 2] := rfl

theorem ex2N₀_isInitialNullBasis : IsInitialNullBasis ex2Y₀ ex2N₀ := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [ex2N₀, ex2Y₀, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · set M : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromCols ex2Y₀ ex2N₀ᵀ
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hMMt : M * Mᵀ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fintype.sum_sum_type, ex2Y₀, ex2N₀]
      · linear_combination (1 / 4 : ℝ) * hsq3
      · ring
      · ring
      · linear_combination (1 / 4 : ℝ) * hsq3
    have hsurj : Function.Surjective M.mulVec := by
      intro x
      refine ⟨Mᵀ *ᵥ x, ?_⟩
      rw [Matrix.mulVec_mulVec, hMMt, Matrix.one_mulVec]
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj

/-- Explicit smooth state-transition curve steering `ex2S₀` to `ex2S₁` and `ex2Y₀` to `ex2Y₁`. -/
noncomputable def ex2AdmissibleΦ (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 - t) + t * Real.sqrt 3) • rot2D (t * (-(2 * Real.pi / 3)))

/-- Definitional unfolding of `ex2AdmissibleΦ`. -/
theorem ex2AdmissibleΦ_def (t : ℝ) :
    ex2AdmissibleΦ t = ((1 - t) + t * Real.sqrt 3) • rot2D (t * (-(2 * Real.pi / 3))) := rfl

@[simp, grind =]
theorem ex2AdmissibleΦ_apply (t : ℝ) :
    ex2AdmissibleΦ t = ((1 - t) + t * Real.sqrt 3) • rot2D (t * (-(2 * Real.pi / 3))) := rfl

/-- Smooth full-column-rank tracer trajectory $Y_t = \Phi_t Y_0$ connecting `ex2Y₀` to `ex2Y₁` in
Example II. -/
noncomputable def ex2TracerCurve (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  ex2AdmissibleΦ t * ex2Y₀

/-- Definitional unfolding of `ex2TracerCurve`. -/
theorem ex2TracerCurve_def (t : ℝ) :
    ex2TracerCurve t = ex2AdmissibleΦ t * ex2Y₀ := rfl

@[simp, grind =]
theorem ex2TracerCurve_apply (t : ℝ) :
    ex2TracerCurve t = ex2AdmissibleΦ t * ex2Y₀ := rfl

/-- Explicit continuous feedback gain generating `ex2AdmissibleΦ`. -/
noncomputable def ex2AdmissibleK (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  timeDeriv ex2AdmissibleΦ t * (ex2AdmissibleΦ t)⁻¹

/-- Definitional unfolding of `ex2AdmissibleK`. -/
theorem ex2AdmissibleK_def (t : ℝ) :
    ex2AdmissibleK t = timeDeriv ex2AdmissibleΦ t * (ex2AdmissibleΦ t)⁻¹ := rfl

@[simp, grind =]
theorem ex2AdmissibleK_apply (t : ℝ) :
    ex2AdmissibleK t = timeDeriv ex2AdmissibleΦ t * (ex2AdmissibleΦ t)⁻¹ := rfl

private lemma isC1Curve_ex2AdmissibleΦ : IsC1Curve ex2AdmissibleΦ := by
  have hscale : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 - t) + t * Real.sqrt 3) :=
    (contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const)
  have hrot : ContDiff ℝ ∞ (fun t : ℝ ↦ rot2D (t * (-(2 * Real.pi / 3)))) :=
    contDiff_rot2D.comp (contDiff_id.mul contDiff_const)
  have hsmul : ContDiff ℝ ∞ ex2AdmissibleΦ := hscale.smul hrot
  exact hsmul.contDiffOn.of_le (by simp)

private lemma ex2AdmissibleΦ_zero : ex2AdmissibleΦ 0 = 1 := by
  rw [ex2AdmissibleΦ_def, sub_zero, zero_mul, add_zero, zero_mul, rot2D_zero, one_smul]

private lemma ex2AdmissibleΦ_one : ex2AdmissibleΦ 1 = ex2Φ₁ := by
  rw [ex2AdmissibleΦ_def, sub_self, zero_add, one_mul, one_mul, rot2D_neg_two_pi_div_three,
    ex2Φ₁_def]

private lemma ex2AdmissibleΦ_isUnit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (ex2AdmissibleΦ t) := by
  have hsq_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hscale_pos : 0 < (1 - t) + t * Real.sqrt 3 := by
    nlinarith [ht.1, hsq_gt]
  exact IsUnit.smul (IsUnit.mk0 _ hscale_pos.ne').unit (rot2D_isUnit _)

theorem isC1Curve_ex2TracerCurve : IsC1Curve ex2TracerCurve :=
  isC1Curve_ex2AdmissibleΦ.mul contDiff_const.contDiffOn

theorem isFullColumnRankCurve_ex2TracerCurve : IsFullColumnRankCurve ex2TracerCurve := by
  intro t ht
  rw [rank_eq_iff_mulVec_injective]
  intro u v huv
  have hΦ_inj : Function.Injective (ex2AdmissibleΦ t).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (ex2AdmissibleΦ_isUnit ht)
  have hY₀_eq : ex2Y₀ *ᵥ u = ex2Y₀ *ᵥ v := by
    apply hΦ_inj
    simpa only [ex2TracerCurve_apply, Matrix.mulVec_mulVec] using huv
  have h1 : (ex2Y₀ *ᵥ u) 1 = (ex2Y₀ *ᵥ v) 1 := congrFun hY₀_eq 1
  simp only [ex2Y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  ext i
  fin_cases i
  simp only [Fin.zero_eta] at h1 ⊢
  linarith

/-- Joint admissibility of `(ex2AdmissibleK, ex2AdmissibleΦ)` for Problem 3 with $\varepsilon = 1$
in Example II. -/
theorem ex2_isAdmissibleProblem3 :
    IsAdmissibleProblem3 ex2S₀ ex2S₁ ex2TracerCurve 1 ex2AdmissibleK ex2AdmissibleΦ := by
  obtain ⟨hK_sq, hPair⟩ :=
    isSquareIntegrableOn_and_isStateTransitionPair_of_isC1Curve
      isC1Curve_ex2AdmissibleΦ ex2AdmissibleΦ_zero (fun _ ht ↦ ex2AdmissibleΦ_isUnit ht)
  have hi_ke : IntervalIntegrable
      (fun t ↦ (ex2AdmissibleK t * ex2AdmissibleΦ t * ex2S₀ * (ex2AdmissibleΦ t)ᵀ *
        (ex2AdmissibleK t)ᵀ).trace) volume 0 1 :=
    intervalIntegrable_kineticEnergy_integrand ex2S₀ hK_sq isC1Curve_ex2AdmissibleΦ.continuousOn
  have hi_att : IntervalIntegrable
      (fun t ↦ (ex2AdmissibleK t * (ex2AdmissibleK t)ᵀ).trace) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      hK_sq.integrableOn_trace_mul_transpose
  refine ⟨hK_sq, hPair, ⟨?_, ?_⟩, ?_, hi_ke.add (hi_att.const_mul 1)⟩
  · rw [ex2AdmissibleΦ_zero, ex2S₀_def, Matrix.mul_one, Matrix.transpose_one, Matrix.mul_one]
  · rw [ex2AdmissibleΦ_one, ex2Φ₁_cov]
  · intro t _
    rw [ex2TracerCurve_apply, ex2TracerCurve_apply, ex2AdmissibleΦ_zero, Matrix.one_mul]

/-- Existence of an absolute minimizer `(Kstar, Φstar)` for Problem 3 with $\varepsilon = 1$ in
Example II. -/
theorem ex2_exists_optimal :
    ∃ Kstar Φstar, IsOptimalProblem3 ex2S₀ ex2S₁ ex2TracerCurve 1 Kstar Φstar :=
  exists_isOptimalProblem3 ex2S₀_mem_symPosDefSet isC1Curve_ex2TracerCurve
    isFullColumnRankCurve_ex2TracerCurve zero_lt_one
    ⟨ex2AdmissibleK, ex2AdmissibleΦ, ex2_isAdmissibleProblem3⟩

end Example2

end Papers.arxiv_2505_01975
