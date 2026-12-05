module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Werner, Ning Wan, Agnieszka Miedlar,
   "nlKrylov: A Unified Framework for Nonlinear GCR-type Krylov Subspace Methods",
   arXiv:2511.14713, https://arxiv.org/abs/2511.14713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14713.Framework

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Connections of `nlKrylov` to Existing Nonlinear Methods

Formalizes Section 4 and the subspace-projection algebraic reformulation in Section 5.1 of
`arXiv:2511.14713`:

1. **Quasi-Newton / Multi-secant Representation** (`eq:nlKrylov_update`): `quasiNewtonInverseApprox`
   $G_j = P_j V_j^T \in \mathbb{R}^{n \times n}$, showing every `nlKrylov` iterate performs
   $x_{j+1} = x_j - G_j f(x_j)$ and satisfies the multi-secant inverse equation $G_j V_j = P_j$
   whenever $V_j^T V_j = I_{n_j}$.
2. **Normal-Equation Gauss--Newton Optimality** (`eq:gcrnormal`, `eq:nlmin`): `gcrNormalCoeff`
   $y_j = V_j^T (-f(x_j))$, establishing orthogonality $f(x_j) + V_j y_j \perp \mathcal{R}(V_j)$,
   the Pythagorean identity, and least-squares optimality over $\mathbb{R}^{n_j}$.
3. **Nonlinear Orthomin($k$)** (`alg:nlorthomin`, `eq:errormatrix`): `cgsOrthominBeta`,
   `cgsOrthominDirection`, `NlOrthominState`, `nlOrthominInit`, `nlOrthominStep`, and
   `nlOrthominRun`, proving $J$-orthogonality of the classical Gram--Schmidt Orthomin direction
   against the active window and relating the `nlGCR` linearized residual to the first-order
   Taylor expansion via `jacobianErrorMatrix`.
4. **Preconditioned Projection Methods (`PPNM` & `PAA`)** (`alg:ppnm`, `eq:paa`, `eq:errormatrix2`):
   `ppnmStep`, `ppnmRun`, `SatisfiesAngleCriterion`, exact-Jacobian equivalence with the normal
   equations, and the perturbed sketch identity $Y_j = P_j - J_f(x_j)^{-1} W_j$ yielding
   $J_f(x_j) Y_j = V_j$.

## Main declarations

- `Papers.arxiv_2511_14713.quasiNewtonInverseApprox`,
  `Papers.arxiv_2511_14713.nlKrylovStep_x_eq_quasiNewton`,
  `Papers.arxiv_2511_14713.quasiNewtonInverseApprox_mul_right_of_orthonormal`
- `Papers.arxiv_2511_14713.gcrNormalCoeff`,
  `Papers.arxiv_2511_14713.gcrNormal_orth`,
  `Papers.arxiv_2511_14713.gcrNormal_pythagoras`,
  `Papers.arxiv_2511_14713.gcrNormal_isLeast`
- `Papers.arxiv_2511_14713.cgsOrthominBeta`,
  `Papers.arxiv_2511_14713.cgsOrthominDirection`,
  `Papers.arxiv_2511_14713.NlOrthominState`,
  `Papers.arxiv_2511_14713.nlOrthominInit`,
  `Papers.arxiv_2511_14713.nlOrthominStep`,
  `Papers.arxiv_2511_14713.nlOrthominRun`,
  `Papers.arxiv_2511_14713.cgsOrthominDirection_J_orth`,
  `Papers.arxiv_2511_14713.nlGCR_orthomin_model_residual_diff`
- `Papers.arxiv_2511_14713.ppnmStep`,
  `Papers.arxiv_2511_14713.ppnmRun`,
  `Papers.arxiv_2511_14713.SatisfiesAngleCriterion`,
  `Papers.arxiv_2511_14713.nlKrylov_eq_ppnm_of_exact_jacobian`,
  `Papers.arxiv_2511_14713.nlKrylov_eq_ppnm_perturbed_sketch`

## Source correspondence

Read against `nlKrylov_arxiv.tex` (`arXiv:2511.14713`), Section 4
and Section 5.1:

- `\eqref{eq:nlKrylov_update}`: `quasiNewtonInverseApprox`, `nlKrylovStep_x_eq_quasiNewton`,
  `quasiNewtonInverseApprox_mul_right_of_orthonormal`.
- `\eqref{eq:gcrnormal}`, `\eqref{eq:nlmin}`: `gcrNormalCoeff`, `gcrNormal_orth`,
  `gcrNormal_pythagoras`, `gcrNormal_isLeast`.
- `\label{alg:nlorthomin}`, `\eqref{eq:errormatrix}`: `cgsOrthominBeta`, `cgsOrthominDirection`,
  `NlOrthominState`, `nlOrthominInit`, `nlOrthominStep`, `nlOrthominRun`,
  `cgsOrthominDirection_J_orth`, `nlGCR_orthomin_model_residual_diff`.
- `\label{alg:ppnm}`, `\eqref{eq:paa}`, `\eqref{eq:errormatrix2}`: `ppnmStep`, `ppnmRun`,
  `SatisfiesAngleCriterion`, `nlKrylov_eq_ppnm_of_exact_jacobian`,
  `nlKrylov_eq_ppnm_perturbed_sketch`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_14713

open scoped InnerProductSpace Matrix

section QuasiNewton

/-- Rank-$n_j$ quasi-Newton inverse Jacobian approximation
$G_j = P_j V_j^T \in \mathbb{R}^{n \times n}$ associated with `nlKrylov(k)`
(`eq:nlKrylov_update`). -/
def quasiNewtonInverseApprox {n s : ℕ} (P V : Matrix (Fin n) (Fin s) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  P * Vᵀ

/-- Definitional expansion of `quasiNewtonInverseApprox`. -/
theorem quasiNewtonInverseApprox_def {n s : ℕ} (P V : Matrix (Fin n) (Fin s) ℝ) :
    quasiNewtonInverseApprox P V = P * Vᵀ := rfl

/-- Coordinatewise identity linking the matrix transpose-multiplication action
`(P * Vᵀ).toEuclideanLin v` with `P.toEuclideanLin (Vᵀ.toEuclideanLin v)`. -/
@[simp] theorem quasiNewtonInverseApprox_toEuclideanLin {n s : ℕ}
    (P V : Matrix (Fin n) (Fin s) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (quasiNewtonInverseApprox P V).toEuclideanLin v = P.toEuclideanLin (Vᵀ.toEuclideanLin v) := by
  rw [quasiNewtonInverseApprox_def, toEuclideanLin_mul_apply]

/-- Every `nlKrylov` outer step executes the quasi-Newton update
$x_{j+1} = x_j - G_j f(x_j)$ with $G_j = P_j V_j^T$ (`eq:nlKrylov_update`),
assuming the residual invariant `st.r = -f st.x`. -/
theorem nlKrylovStep_x_eq_quasiNewton {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (sr : InnerSubroutine n) (st : NlKrylovState n) (hr : st.r = -f st.x) :
    (nlKrylovStep f Jf sr k st).x =
      st.x - (quasiNewtonInverseApprox
        (windowMatrix st.pHist st.step k)
        (windowMatrix st.vHist st.step k)).toEuclideanLin (f st.x) := by
  change st.x + (windowMatrix st.pHist st.step k).toEuclideanLin
      ((windowMatrix st.vHist st.step k)ᵀ.toEuclideanLin st.r) = _
  rw [hr, quasiNewtonInverseApprox_toEuclideanLin, map_neg, map_neg, sub_eq_add_neg]

/-- Specialization of `nlKrylovStep_x_eq_quasiNewton` along a run `nlKrylovRun`, where
`st.r = -f st.x` holds automatically at every iteration `j`. -/
theorem nlKrylovRun_x_succ_eq_quasiNewton {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    let st := nlKrylovRun f Jf sr k x₀ j
    (nlKrylovRun f Jf sr k x₀ (j + 1)).x =
      st.x - (quasiNewtonInverseApprox
        (windowMatrix st.pHist j k)
        (windowMatrix st.vHist j k)).toEuclideanLin (f st.x) := by
  dsimp only
  rw [nlKrylovRun_succ,
    nlKrylovStep_x_eq_quasiNewton f Jf k sr _ (nlKrylovRun_r f Jf sr k x₀ j),
    nlKrylovRun_step]

/-- Multi-secant inverse condition $G_j V_j = P_j$ whenever $V_j$ has orthonormal columns
($V_j^T V_j = I_s$). -/
theorem quasiNewtonInverseApprox_mul_right_of_orthonormal {n s : ℕ}
    (P V : Matrix (Fin n) (Fin s) ℝ) (hV : Vᵀ * V = 1) :
    quasiNewtonInverseApprox P V * V = P := by
  rw [quasiNewtonInverseApprox_def, Matrix.mul_assoc, hV, Matrix.mul_one]

/-- Windowed multi-secant inverse equation $G_j V_j = P_j$ for any state satisfying
`IsOrthonormalWindow`. -/
theorem quasiNewtonInverseApprox_window_mul_right {n : ℕ}
    {pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)} {j k : ℕ}
    (horth : IsOrthonormalWindow vHist j k) :
    quasiNewtonInverseApprox (windowMatrix pHist j k) (windowMatrix vHist j k) *
        windowMatrix vHist j k =
      windowMatrix pHist j k :=
  quasiNewtonInverseApprox_mul_right_of_orthonormal _ _ horth.transpose_mul_self

end QuasiNewton

section NormalEquations

/-- Normal-equation coefficient $y_j = V_j^T r \in \mathbb{R}^s$ (`eq:gcrnormal`). -/
noncomputable def gcrNormalCoeff {n s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin s) :=
  Vᵀ.toEuclideanLin r

/-- Definitional expansion of `gcrNormalCoeff`. -/
theorem gcrNormalCoeff_def {n s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    gcrNormalCoeff V r = Vᵀ.toEuclideanLin r := rfl

private lemma inner_toEuclideanLin_left {n s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (z : EuclideanSpace ℝ (Fin s)) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪V.toEuclideanLin z, w⟫_ℝ = ⟪z, Vᵀ.toEuclideanLin w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_coord,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma toEuclideanLin_transpose_mul_self {n s : ℕ} {V : Matrix (Fin n) (Fin s) ℝ}
    (hV : Vᵀ * V = 1) (y : EuclideanSpace ℝ (Fin s)) :
    Vᵀ.toEuclideanLin (V.toEuclideanLin y) = y := by
  rw [← toEuclideanLin_mul_apply, hV]
  ext c
  rw [toEuclideanLin_coord]
  simp [Matrix.one_apply]

private lemma inner_toEuclideanLin_of_orthonormal {n s : ℕ} {V : Matrix (Fin n) (Fin s) ℝ}
    (hV : Vᵀ * V = 1) (z w : EuclideanSpace ℝ (Fin s)) :
    ⟪V.toEuclideanLin z, V.toEuclideanLin w⟫_ℝ = ⟪z, w⟫_ℝ := by
  rw [inner_toEuclideanLin_left, toEuclideanLin_transpose_mul_self hV]

private lemma norm_toEuclideanLin_of_orthonormal {n s : ℕ} {V : Matrix (Fin n) (Fin s) ℝ}
    (hV : Vᵀ * V = 1) (y : EuclideanSpace ℝ (Fin s)) :
    ‖V.toEuclideanLin y‖ = ‖y‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_toEuclideanLin_of_orthonormal hV]

/-- Normal-equation orthogonality: when $V^T V = I_s$, the linearized residual
$f_x + V y_j$ with $y_j = V^T (-f_x)$ is orthogonal to $\mathcal{R}(V)$ (`eq:gcrnormal`). -/
theorem gcrNormal_orth {n s : ℕ} {V : Matrix (Fin n) (Fin s) ℝ}
    (hV : Vᵀ * V = 1) (f_x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin s)) :
    ⟪V.toEuclideanLin z, f_x + V.toEuclideanLin (gcrNormalCoeff V (-f_x))⟫_ℝ = 0 := by
  rw [inner_add_right, inner_toEuclideanLin_left, inner_toEuclideanLin_of_orthonormal hV,
    gcrNormalCoeff_def, map_neg, inner_neg_right, add_neg_cancel]

/-- Pythagorean identity for the normal-equation residual decomposition:
$\|f_x + V y_j\|^2 + \|V y_j\|^2 = \|f_x\|^2$ when $V^T V = I_s$. -/
theorem gcrNormal_pythagoras {n s : ℕ} {V : Matrix (Fin n) (Fin s) ℝ}
    (hV : Vᵀ * V = 1) (f_x : EuclideanSpace ℝ (Fin n)) :
    ‖f_x + V.toEuclideanLin (gcrNormalCoeff V (-f_x))‖ ^ 2 +
        ‖V.toEuclideanLin (gcrNormalCoeff V (-f_x))‖ ^ 2 =
      ‖f_x‖ ^ 2 := by
  have horth : ⟪V.toEuclideanLin (gcrNormalCoeff V (-f_x)),
      f_x + V.toEuclideanLin (gcrNormalCoeff V (-f_x))⟫_ℝ = 0 :=
    gcrNormal_orth hV f_x _
  have hsum : (f_x + V.toEuclideanLin (gcrNormalCoeff V (-f_x))) -
      V.toEuclideanLin (gcrNormalCoeff V (-f_x)) = f_x := add_sub_cancel_right _ _
  have hnorm := norm_sub_sq_real (f_x + V.toEuclideanLin (gcrNormalCoeff V (-f_x)))
    (V.toEuclideanLin (gcrNormalCoeff V (-f_x)))
  rw [hsum, real_inner_comm, horth, mul_zero, sub_zero] at hnorm
  exact hnorm.symm

/-- Linearized least-squares optimality (`eq:gcrnormal`): when $V^T V = I_s$,
$y_j = V^T (-f_x)$ minimizes $\|f_x + V y\|$ over all $y \in \mathbb{R}^s$. -/
theorem gcrNormal_isLeast {n s : ℕ} {V : Matrix (Fin n) (Fin s) ℝ}
    (hV : Vᵀ * V = 1) (f_x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin s)) :
    ‖f_x + V.toEuclideanLin (gcrNormalCoeff V (-f_x))‖ ≤ ‖f_x + V.toEuclideanLin y‖ := by
  set y₀ := gcrNormalCoeff V (-f_x)
  have hdecomp : f_x + V.toEuclideanLin y =
      (f_x + V.toEuclideanLin y₀) + V.toEuclideanLin (y - y₀) := by
    rw [map_sub]; abel
  have horth : ⟪f_x + V.toEuclideanLin y₀, V.toEuclideanLin (y - y₀)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact gcrNormal_orth hV f_x (y - y₀)
  have hsq : ‖f_x + V.toEuclideanLin y‖ ^ 2 =
      ‖f_x + V.toEuclideanLin y₀‖ ^ 2 + ‖V.toEuclideanLin (y - y₀)‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero]
  have hle_sq : ‖f_x + V.toEuclideanLin y₀‖ ^ 2 ≤ ‖f_x + V.toEuclideanLin y‖ ^ 2 := by
    rw [hsq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq

/-- Windowed least-squares optimality for any state satisfying `IsOrthonormalWindow`. -/
theorem gcrNormal_window_isLeast {n : ℕ}
    {vHist : ℕ → EuclideanSpace ℝ (Fin n)} {j k : ℕ}
    (horth : IsOrthonormalWindow vHist j k)
    (f_x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin (windowWidth j k))) :
    ‖f_x + (windowMatrix vHist j k).toEuclideanLin
        (gcrNormalCoeff (windowMatrix vHist j k) (-f_x))‖ ≤
      ‖f_x + (windowMatrix vHist j k).toEuclideanLin y‖ :=
  gcrNormal_isLeast horth.transpose_mul_self f_x y

/-- Explicit squared residual norm formula for the optimal Gauss--Newton update:
$\|f_x + V y_j\|^2 = \|f_x\|^2 - \|V^T f_x\|^2$ when $V^T V = I_s$. -/
theorem gcrNormal_norm_sq_eq {n s : ℕ} {V : Matrix (Fin n) (Fin s) ℝ}
    (hV : Vᵀ * V = 1) (f_x : EuclideanSpace ℝ (Fin n)) :
    ‖f_x + V.toEuclideanLin (gcrNormalCoeff V (-f_x))‖ ^ 2 =
      ‖f_x‖ ^ 2 - ‖Vᵀ.toEuclideanLin f_x‖ ^ 2 := by
  have hpy := gcrNormal_pythagoras hV f_x
  have hnorm : ‖V.toEuclideanLin (gcrNormalCoeff V (-f_x))‖ = ‖Vᵀ.toEuclideanLin f_x‖ := by
    rw [norm_toEuclideanLin_of_orthonormal hV, gcrNormalCoeff_def, map_neg, norm_neg]
  rw [hnorm] at hpy
  linarith

end NormalEquations

section NonlinearOrthomin

/-- Classical Gram--Schmidt Orthomin($k$) orthogonalization coefficient
$\beta_i^{(j)} = \frac{\langle J v, J p_i \rangle}{\|J p_i\|^2}$ (returning `0` if $J p_i = 0$)
(`alg:nlorthomin`, line 7). -/
noncomputable def cgsOrthominBeta {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (v p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if J.toEuclideanLin p = 0 then 0
  else ⟪J.toEuclideanLin v, J.toEuclideanLin p⟫_ℝ / ‖J.toEuclideanLin p‖ ^ 2

/-- Definitional expansion of `cgsOrthominBeta`. -/
theorem cgsOrthominBeta_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (v p : EuclideanSpace ℝ (Fin n)) :
    cgsOrthominBeta J v p =
      if J.toEuclideanLin p = 0 then 0
      else ⟪J.toEuclideanLin v, J.toEuclideanLin p⟫_ℝ / ‖J.toEuclideanLin p‖ ^ 2 := rfl

/-- When $J p \ne 0$, multiplying $\beta$ by $\|J p\|^2$ recovers $\langle J v, J p \rangle$. -/
theorem cgsOrthominBeta_mul_norm_sq {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (v p : EuclideanSpace ℝ (Fin n)) (hp : J.toEuclideanLin p ≠ 0) :
    cgsOrthominBeta J v p * ‖J.toEuclideanLin p‖ ^ 2 =
      ⟪J.toEuclideanLin v, J.toEuclideanLin p⟫_ℝ := by
  rw [cgsOrthominBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
  have hsq : ‖J.toEuclideanLin p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  exact div_mul_cancel₀ _ hsq

/-- Nonlinear Orthomin($k$) search direction update (`alg:nlorthomin`, line 7):
$p_{j+1} = r_{j+1} - \sum_{i = j_k}^{j} \beta_i^{(j)} p_i$. -/
noncomputable def cgsOrthominDirection {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (pHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ)
    (rNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  rNext - ∑ i ∈ Finset.Icc (truncStart j k) j, cgsOrthominBeta J rNext (pHist i) • pHist i

/-- Definitional expansion of `cgsOrthominDirection`. -/
theorem cgsOrthominDirection_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (pHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ)
    (rNext : EuclideanSpace ℝ (Fin n)) :
    cgsOrthominDirection J pHist j k rNext =
      rNext -
        ∑ i ∈ Finset.Icc (truncStart j k) j,
          cgsOrthominBeta J rNext (pHist i) • pHist i := rfl

/-- When $k = 0$, the Orthomin sum is empty, so $p_{j+1} = r_{j+1}$. -/
@[simp] theorem cgsOrthominDirection_zero_window {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (pHist : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ)
    (rNext : EuclideanSpace ℝ (Fin n)) :
    cgsOrthominDirection J pHist j 0 rNext = rNext := by
  rw [cgsOrthominDirection_def, truncStart_zero, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self j),
    Finset.sum_empty, sub_zero]

/-- State of the nonlinear Orthomin($k$) iteration (`alg:nlorthomin`). -/
structure NlOrthominState (n : ℕ) where
  /-- Outer iteration index $j$. -/
  step : ℕ
  /-- Current iterate $x_j \in \mathbb{R}^n$. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current residual $r_j = -f(x_j) \in \mathbb{R}^n$. -/
  r : EuclideanSpace ℝ (Fin n)
  /-- History of unnormalized search directions $p_0, \dots, p_j$. -/
  pHist : ℕ → EuclideanSpace ℝ (Fin n)

/-- Initialization ($j = 0$) of nonlinear Orthomin($k$) (`alg:nlorthomin`, lines 1–2):
$p_0 = r_0 = -f(x_0)$. -/
def nlOrthominInit {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : NlOrthominState n :=
  let r₀ := -f x₀
  { step := 0
    x := x₀
    r := r₀
    pHist := fun _ ↦ r₀ }

/-- Single step $j \mapsto j + 1$ of nonlinear Orthomin($k$) (`alg:nlorthomin`, lines 4–8),
parameterized by a line-search step oracle returning the subspace coefficient
$y_j \in \mathbb{R}^{n_j}$ for minimizing $\|f(x_j + P_j y)\|$. -/
noncomputable def nlOrthominStep {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ)
    (lineSearch : ∀ j : ℕ, EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin (windowWidth j k)) ℝ → EuclideanSpace ℝ (Fin (windowWidth j k)))
    (st : NlOrthominState n) : NlOrthominState n :=
  let j := st.step
  let Pj := windowMatrix st.pHist j k
  let yj := lineSearch j st.x Pj
  let xNext := st.x + Pj.toEuclideanLin yj
  let rNext := -f xNext
  let pNext := cgsOrthominDirection (Jf xNext) st.pHist j k rNext
  { step := j + 1
    x := xNext
    r := rNext
    pHist := Function.update st.pHist (j + 1) pNext }

/-- Sequence of nonlinear Orthomin($k$) states generated from $x_0$. -/
noncomputable def nlOrthominRun {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ)
    (lineSearch : ∀ j : ℕ, EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin (windowWidth j k)) ℝ → EuclideanSpace ℝ (Fin (windowWidth j k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → NlOrthominState n
  | 0 => nlOrthominInit f x₀
  | j + 1 => nlOrthominStep f Jf k lineSearch (nlOrthominRun f Jf k lineSearch x₀ j)

/-- Step counter invariant for `nlOrthominRun`. -/
@[simp, grind =] theorem nlOrthominRun_step {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ)
    (lineSearch : ∀ j : ℕ, EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin (windowWidth j k)) ℝ → EuclideanSpace ℝ (Fin (windowWidth j k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    (nlOrthominRun f Jf k lineSearch x₀ j).step = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [nlOrthominRun, nlOrthominStep, ih]

/-- Residual invariant `(nlOrthominRun ... j).r = -f (nlOrthominRun ... j).x`. -/
@[simp, grind =] theorem nlOrthominRun_r {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ)
    (lineSearch : ∀ j : ℕ, EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin (windowWidth j k)) ℝ → EuclideanSpace ℝ (Fin (windowWidth j k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    (nlOrthominRun f Jf k lineSearch x₀ j).r =
      -f (nlOrthominRun f Jf k lineSearch x₀ j).x := by
  induction j with
  | zero => rfl
  | succ j _ => rfl

/-- A subspace coefficient $y_j$ satisfies exact Orthomin($k$) line-search optimality
(`alg:nlorthomin`, line 4) when it minimizes $\|f(x_j + P_j y)\|$ over $y \in \mathbb{R}^{n_j}$. -/
def IsExactLineSearchMinimizer {n s : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin s) ℝ)
    (yStar : EuclideanSpace ℝ (Fin s)) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin s), ‖f (x + P.toEuclideanLin yStar)‖ ≤ ‖f (x + P.toEuclideanLin y)‖

/-- Under exact line-search optimality in `nlOrthominStep`, the residual norm decreases
monotonically: $\|r_{j+1}\| \le \|r_j\|$. -/
theorem nlOrthominStep_residual_monotone {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ)
    (lineSearch : ∀ j : ℕ, EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin (windowWidth j k)) ℝ → EuclideanSpace ℝ (Fin (windowWidth j k)))
    (st : NlOrthominState n) (hr : st.r = -f st.x)
    (hmin : IsExactLineSearchMinimizer f st.x (windowMatrix st.pHist st.step k)
      (lineSearch st.step st.x (windowMatrix st.pHist st.step k))) :
    ‖(nlOrthominStep f Jf k lineSearch st).r‖ ≤ ‖st.r‖ := by
  dsimp only [nlOrthominStep]
  rw [norm_neg, hr, norm_neg]
  simpa using hmin 0

/-- Implicit $J$-orthogonality of the nonlinear Orthomin($k$) classical Gram--Schmidt direction
(`alg:nlorthomin`, line 7): whenever $\{J p_m \mid m \in [j_k, j]\}$ are nonzero and mutually
orthogonal, $J p_{j+1}$ is orthogonal to every $J p_i$ for $i \in [j_k, j]$. -/
theorem cgsOrthominDirection_J_orth {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ)
    (pHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ)
    (rNext : EuclideanSpace ℝ (Fin n))
    (hnz : ∀ i ∈ Finset.Icc (truncStart j k) j, J.toEuclideanLin (pHist i) ≠ 0)
    (horth : ∀ i₁ ∈ Finset.Icc (truncStart j k) j,
      ∀ i₂ ∈ Finset.Icc (truncStart j k) j,
      i₁ ≠ i₂ → ⟪J.toEuclideanLin (pHist i₁), J.toEuclideanLin (pHist i₂)⟫_ℝ = 0)
    {i : ℕ} (hi : i ∈ Finset.Icc (truncStart j k) j) :
    ⟪J.toEuclideanLin (cgsOrthominDirection J pHist j k rNext),
      J.toEuclideanLin (pHist i)⟫_ℝ = 0 := by
  rw [cgsOrthominDirection_def, map_sub, map_sum]
  have hsum : (∑ m ∈ Finset.Icc (truncStart j k) j,
      J.toEuclideanLin (cgsOrthominBeta J rNext (pHist m) • pHist m)) =
      ∑ m ∈ Finset.Icc (truncStart j k) j,
        cgsOrthominBeta J rNext (pHist m) • J.toEuclideanLin (pHist m) :=
    Finset.sum_congr rfl fun m _ ↦ map_smul _ _ _
  rw [hsum, inner_sub_left, sum_inner]
  have hterm : ∑ m ∈ Finset.Icc (truncStart j k) j,
      ⟪cgsOrthominBeta J rNext (pHist m) • J.toEuclideanLin (pHist m),
        J.toEuclideanLin (pHist i)⟫_ℝ =
      ⟪J.toEuclideanLin rNext, J.toEuclideanLin (pHist i)⟫_ℝ := by
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        cgsOrthominBeta_mul_norm_sq J rNext (pHist i) (hnz i hi)]
    · intro m hm hne
      rw [inner_smul_left, RCLike.conj_to_real, horth m hm i hi hne, mul_zero]
    · intro hnot
      exact absurd hi hnot
  rw [hterm, sub_self]

/-- Algebraic difference between the first-order Taylor expansion $f(x_j) + J_f(x_j) P_j y$
and the `nlGCR` / `nlKrylov` linearized residual $f(x_j) + V_j y$ in terms of the Jacobian
error matrix $W_j = J_f(x_j) P_j - V_j$ (`eq:errormatrix`, `eq:nlmin`). -/
theorem nlGCR_orthomin_model_residual_diff {n : ℕ}
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x f_x : EuclideanSpace ℝ (Fin n))
    (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ)
    (y : EuclideanSpace ℝ (Fin (windowWidth j k))) :
    (f_x + (Jf x * windowMatrix pHist j k).toEuclideanLin y) -
        (f_x + (windowMatrix vHist j k).toEuclideanLin y) =
      (jacobianErrorMatrix Jf x pHist vHist j k).toEuclideanLin y := by
  rw [jacobianErrorMatrix_def, map_sub, LinearMap.sub_apply]
  abel

/-- Norm bound between the first-order Taylor model and the `nlGCR` linearized residual:
`‖(f_x + J_f(x) P_j y) - (f_x + V_j y)‖ = ‖W_j y‖`. -/
theorem nlGCR_orthomin_model_residual_dist {n : ℕ}
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x f_x : EuclideanSpace ℝ (Fin n))
    (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ)
    (y : EuclideanSpace ℝ (Fin (windowWidth j k))) :
    ‖(f_x + (Jf x * windowMatrix pHist j k).toEuclideanLin y) -
        (f_x + (windowMatrix vHist j k).toEuclideanLin y)‖ =
      ‖(jacobianErrorMatrix Jf x pHist vHist j k).toEuclideanLin y‖ := by
  rw [nlGCR_orthomin_model_residual_diff]

end NonlinearOrthomin

section SubspaceProjection

/-- Single step of the Preconditioned Projection Newton Method (`alg:ppnm`):
given a subspace preconditioner $Y_j \in \mathbb{R}^{n \times s}$ and coefficient
$y_j \in \mathbb{R}^s$, update $x_{j+1} = x_j + Y_j y_j$. -/
noncomputable def ppnmStep {n s : ℕ} (Y : Matrix (Fin n) (Fin s) ℝ)
    (y : EuclideanSpace ℝ (Fin s)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x + Y.toEuclideanLin y

/-- Definitional expansion of `ppnmStep`. -/
theorem ppnmStep_def {n s : ℕ} (Y : Matrix (Fin n) (Fin s) ℝ)
    (y : EuclideanSpace ℝ (Fin s)) (x : EuclideanSpace ℝ (Fin n)) :
    ppnmStep Y y x = x + Y.toEuclideanLin y := rfl

/-- Sequence of iterates produced by `PPNM` (`alg:ppnm`) from $x_0$, given preconditioner
matrices $Y_j \in \mathbb{R}^{n \times s}$ and solver oracle returning $y_j \in \mathbb{R}^s$
from $(j, x_j, J_f(x_j) Y_j, -f(x_j))$. -/
noncomputable def ppnmRun {n s : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (YSeq : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin s) ℝ)
    (solveSub : ℕ → Matrix (Fin n) (Fin s) ℝ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin s))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | j + 1 =>
    let x := ppnmRun f Jf YSeq solveSub x₀ j
    let Y := YSeq j x
    let J := Jf x * Y
    ppnmStep Y (solveSub j J (-f x)) x

/-- Preconditioned Angle Algorithm (`PAA`) angle criterion (`eq:paa`):
there exists a tolerance $\tau \in (0, 1)$ and column $c$ of $J_j = J_f(x_j) Y_j$ such that
$\tau \|r_j\|^2 \|z\|^2 < \langle r_j, z \rangle^2$ for $z = (J_j)_{\cdot, c}$. -/
def SatisfiesAngleCriterion {n s : ℕ} (J_j : Matrix (Fin n) (Fin s) ℝ)
    (r_j : EuclideanSpace ℝ (Fin n)) (τ : ℝ) : Prop :=
  0 < τ ∧ τ < 1 ∧ ∃ c : Fin s,
    let z := J_j.toEuclideanLin (EuclideanSpace.single c 1)
    τ * (‖r_j‖ ^ 2 * ‖z‖ ^ 2) < ⟪r_j, z⟫_ℝ ^ 2

/-- Definitional expansion of `SatisfiesAngleCriterion`. -/
theorem SatisfiesAngleCriterion_iff {n s : ℕ} (J_j : Matrix (Fin n) (Fin s) ℝ)
    (r_j : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    SatisfiesAngleCriterion J_j r_j τ ↔
      0 < τ ∧ τ < 1 ∧ ∃ c : Fin s,
        let z := J_j.toEuclideanLin (EuclideanSpace.single c 1)
        τ * (‖r_j‖ ^ 2 * ‖z‖ ^ 2) < ⟪r_j, z⟫_ℝ ^ 2 := Iff.rfl

/-- Under `SatisfiesAngleCriterion`, both the residual $r_j$ and the witnessing column
$z = (J_j)_{\cdot, c}$ are nonzero. -/
theorem SatisfiesAngleCriterion.ne_zero {n s : ℕ} {J_j : Matrix (Fin n) (Fin s) ℝ}
    {r_j : EuclideanSpace ℝ (Fin n)} {τ : ℝ}
    (h : SatisfiesAngleCriterion J_j r_j τ) :
    r_j ≠ 0 ∧ ∃ c : Fin s, J_j.toEuclideanLin (EuclideanSpace.single c 1) ≠ 0 := by
  obtain ⟨_, _, c, hc⟩ := h
  dsimp only at hc
  refine ⟨?_, c, ?_⟩
  · intro hr
    rw [hr, norm_zero, sq, zero_mul, zero_mul, mul_zero, inner_zero_left, sq, mul_zero] at hc
    exact lt_irrefl 0 hc
  · intro hz
    rw [hz, norm_zero, inner_zero_right] at hc
    norm_num at hc

/-- When $J_j^T J_j = I_s$ (which holds in `nlKrylov` when $J_f(x_j) P_j = V_j$ and
$V_j^T V_j = I_s$), any column $z = (J_j)_{\cdot, c}$ has unit norm, and the `PAA` angle
criterion reduces to $\tau \|r_j\|^2 < \langle r_j, z \rangle^2$, which is automatically
implied whenever $\max_c |\langle r_j, (J_j)_{\cdot, c} \rangle| > \sqrt{\tau} \|r_j\|$. -/
theorem SatisfiesAngleCriterion_of_orthonormal {n s : ℕ}
    {J_j : Matrix (Fin n) (Fin s) ℝ} (hJ : J_jᵀ * J_j = 1)
    {r_j : EuclideanSpace ℝ (Fin n)} {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (c : Fin s) (hc : τ * ‖r_j‖ ^ 2 < ⟪r_j, J_j.toEuclideanLin (EuclideanSpace.single c 1)⟫_ℝ ^ 2) :
    SatisfiesAngleCriterion J_j r_j τ := by
  refine ⟨hτ₀, hτ₁, c, ?_⟩
  dsimp only
  have hnorm : ‖J_j.toEuclideanLin (EuclideanSpace.single c 1)‖ = 1 := by
    rw [norm_toEuclideanLin_of_orthonormal hJ]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin s)).1 c
  rwa [hnorm, one_pow, mul_one]

private lemma toEuclideanLin_one {s : ℕ} (y : EuclideanSpace ℝ (Fin s)) :
    (1 : Matrix (Fin s) (Fin s) ℝ).toEuclideanLin y = y := by
  ext c
  rw [toEuclideanLin_coord]
  simp [Matrix.one_apply]

/-- When $J_f(x_j) P_j = V_j$ and $V_j^T V_j = I_s$, setting $Y_j = P_j$ and $J_j = J_f(x_j) P_j$
gives $J_j^T J_j = I_s$, so $y_j = V_j^T (-f_x)$ solves the `PPNM` normal equations
$(J_j^T J_j) y_j = -J_j^T f_x$ (`alg:ppnm`, line 4) and `ppnmStep P_j y_j x_j` matches the
`nlKrylov` outer update (`eq:nlKrylov_update`). -/
theorem nlKrylov_eq_ppnm_of_exact_jacobian {n s : ℕ}
    (J_f : Matrix (Fin n) (Fin n) ℝ) (P V : Matrix (Fin n) (Fin s) ℝ)
    (x f_x : EuclideanSpace ℝ (Fin n))
    (hJV : J_f * P = V) (hV : Vᵀ * V = 1) :
    let J_j := J_f * P
    let y_j := Vᵀ.toEuclideanLin (-f_x)
    (J_jᵀ * J_j).toEuclideanLin y_j = J_jᵀ.toEuclideanLin (-f_x) ∧
      ppnmStep P y_j x = x + P.toEuclideanLin (Vᵀ.toEuclideanLin (-f_x)) := by
  dsimp only
  rw [hJV]
  refine ⟨?_, rfl⟩
  rw [hV, toEuclideanLin_one]

/-- Perturbed sketch equivalence between `nlKrylov` and `PPNM` (`eq:errormatrix2`):
when $J_f(x_j)$ is invertible (`IsUnit J.det`) and $W_j = J P_j - V_j$, setting
$Y_j = P_j - J⁻¹ W_j$ produces an exact sketch $J Y_j = V_j$. When moreover $V_j^T V_j = I_s$,
the `PPNM` update $Y_j y_j$ decomposes into the `nlKrylov` step $P_j y_j$ minus the model-error
correction $J⁻¹ W_j y_j$, with $y_j = V_j^T (-f_x)$ solving the `PPNM` normal equations for
$J_j = J Y_j$. -/
theorem nlKrylov_eq_ppnm_perturbed_sketch {n s : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) (P V : Matrix (Fin n) (Fin s) ℝ)
    (f_x : EuclideanSpace ℝ (Fin n))
    (hJ : IsUnit J.det) (hV : Vᵀ * V = 1) :
    let W := J * P - V
    let Y := P - J⁻¹ * W
    let J_j := J * Y
    let y_j := Vᵀ.toEuclideanLin (-f_x)
    J_j = V ∧
      (J_jᵀ * J_j).toEuclideanLin y_j = J_jᵀ.toEuclideanLin (-f_x) ∧
      Y.toEuclideanLin y_j =
        P.toEuclideanLin y_j - J⁻¹.toEuclideanLin (W.toEuclideanLin y_j) := by
  dsimp only
  have hJY : J * (P - J⁻¹ * (J * P - V)) = V := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJ, Matrix.one_mul]
    abel
  refine ⟨hJY, ?_, ?_⟩
  · rw [hJY, hV, toEuclideanLin_one]
  · rw [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply]

/-- Windowed specialization of `nlKrylov_eq_ppnm_perturbed_sketch` using `jacobianErrorMatrix`:
when $J_f(x)$ is invertible and $V_j^T V_j = I_{n_j}$, choosing $Y_j = P_j - J_f(x)^{-1} W_j$
gives $J_f(x) Y_j = V_j$ and links the `PPNM` step to the `nlKrylov` step up to
$J_f(x)^{-1} W_j y_j$. -/
theorem nlKrylov_window_eq_ppnm_perturbed_sketch {n : ℕ}
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x f_x : EuclideanSpace ℝ (Fin n))
    (pHist vHist : ℕ → EuclideanSpace ℝ (Fin n)) (j k : ℕ)
    (hJ : IsUnit (Jf x).det) (horth : IsOrthonormalWindow vHist j k) :
    let P := windowMatrix pHist j k
    let V := windowMatrix vHist j k
    let W := jacobianErrorMatrix Jf x pHist vHist j k
    let Y := P - (Jf x)⁻¹ * W
    let y_j := Vᵀ.toEuclideanLin (-f_x)
    (Jf x * Y) = V ∧
      ppnmStep Y y_j x =
        x + P.toEuclideanLin y_j - (Jf x)⁻¹.toEuclideanLin (W.toEuclideanLin y_j) := by
  dsimp only
  have hbase := nlKrylov_eq_ppnm_perturbed_sketch (Jf x) (windowMatrix pHist j k)
    (windowMatrix vHist j k) f_x hJ horth.transpose_mul_self
  dsimp only at hbase
  refine ⟨hbase.1, ?_⟩
  rw [ppnmStep_def, jacobianErrorMatrix_def, hbase.2.2]
  abel

end SubspaceProjection

end Papers.arxiv_2511_14713
