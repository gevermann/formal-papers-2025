module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vienna B. Rossmanith, "A Modified BGK
   Collision Operator for Exact Conservation in Numerical Solutions of Boltzmann-BGK",
   arXiv:2511.20664, https://arxiv.org/abs/2511.20664v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2511_20664.CollisionTRBDF2
public import Papers.arxiv_2511_20664.PhaseSpaceMesh
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis

/-!
# Quadratic Hermite Modified BGK Collision Operator and Exact Conservation

This module formalizes the core mathematical contribution of Section 4 of Rossmanith, *A
Modified BGK Collision Operator for Exact
Conservation in Numerical Solutions of Boltzmann-BGK* (`arXiv:2511.20664`):

1. **Probabilists' Hermite basis `{1, μ, μ^2 - 1}`**: explicit evaluation and standard Gaussian
   orthogonality via `TauCeti.hermiteℝ` and
   `TauCeti.integral_hermite_mul_hermite_mul_gaussianPDFReal`.
2. **Discrete Gaussian moments and $3 \times 3$ linear system
   (`\eqref{eqn:cons_coeff_1}`–`\eqref{eqn:cons_coeff_3}`)**: discrete standardized Gaussian moments
   $A_{ki}$, the $3 \times 3$ moment matrix, and the denominator
   $$d_i = A_{2i}^3 - 2 A_{1i} A_{2i} A_{3i} + A_{0i} A_{3i}^2 + A_{1i}^2 A_{4i} -
     A_{0i} A_{2i} A_{4i}.$$
   Via a Vandermonde–Hankel triple-sum identity, we prove unconditionally that $d_i < 0$ (hence
   $d_i \ne 0$) whenever $N_v \ge 3$, $v_{\mathrm{low}} < v_{\mathrm{high}}$, and $T_i > 0$,
   together with sharpness $d_i = 0$ for $N_v \le 2$.
3. **Closed-form Hermite coefficients and continuous-limit recovery**: unique solvability of the
   $3 \times 3$ linear system by `(a_{1i}, a_{2i}, a_{3i})` in `\eqref{eqn:cons_coeff_2}`, and
   recovery of `(1, 0, 0)` at the continuous Gaussian moments `(1, 0, 1, 0, 3)`.
4. **Modified Maxwell–Boltzmann distribution $\widetilde{\mathcal{M}}_{ij}$
   (`\eqref{eqn:mod_maxwellian}`)**: exact discrete standardized moments `(1, 0, 1)`, exact
   matching of cellwise discrete mass, momentum, and energy $(\rho_i, m_i, \mathcal{E}_i)$, and
   exact cellwise and global conservation of mass, momentum, energy, fluid velocity, and
   temperature for every collision weight $\theta$.

## Main declarations

* `Papers.arxiv_2511_20664.hermiteℝ_zero_eval`, `Papers.arxiv_2511_20664.hermiteℝ_one_eval`,
  `Papers.arxiv_2511_20664.hermiteℝ_two_eval`,
  `Papers.arxiv_2511_20664.integral_hermiteℝ_mul_gaussianPDFReal`: probabilists' Hermite basis
  $\{1, \mu, \mu^2 - 1\}$ and $L^2(\mathbb{R}, e^{-\mu^2/2}\,d\mu)$ orthogonality.
* `Papers.arxiv_2511_20664.gaussianDiscreteWeight`,
  `Papers.arxiv_2511_20664.gaussianDiscreteMoment`,
  `Papers.arxiv_2511_20664.momentLinearMatrix`,
  `Papers.arxiv_2511_20664.momentDeterminant`,
  `Papers.arxiv_2511_20664.hermiteCorrectionCoeffs`: discrete Gaussian moments, $3 \times 3$
  linear system, determinant $d_i$, and closed-form solution.
* `Papers.arxiv_2511_20664.momentDeterminant_neg_of_three_le`,
  `Papers.arxiv_2511_20664.momentDeterminant_ne_zero_of_three_le`,
  `Papers.arxiv_2511_20664.momentDeterminant_eq_zero_of_le_two`: nonsingularity for $N_v \ge 3$
  and sharpness at $N_v \le 2$.
* `Papers.arxiv_2511_20664.momentLinearMatrix_mulVec_hermiteCorrectionCoeffs`,
  `Papers.arxiv_2511_20664.existsUnique_momentLinearMatrix_mulVec`,
  `Papers.arxiv_2511_20664.hermiteCorrectionCoeffs_continuous_moments`: unique solvability and
  continuous-limit recovery $(a_1, a_2, a_3) = (1, 0, 0)$.
* `Papers.arxiv_2511_20664.modifiedMaxwellian`,
  `Papers.arxiv_2511_20664.modifiedMaxwellian_discreteMass`,
  `Papers.arxiv_2511_20664.modifiedMaxwellian_discreteMomentum`,
  `Papers.arxiv_2511_20664.modifiedMaxwellian_discreteEnergy`: modified Maxwellian and exact
  discrete moment matching.
* `Papers.arxiv_2511_20664.modifiedCollisionStep`,
  `Papers.arxiv_2511_20664.modifiedCollisionStep_discreteMass`,
  `Papers.arxiv_2511_20664.modifiedCollisionStep_discreteMomentum`,
  `Papers.arxiv_2511_20664.modifiedCollisionStep_discreteEnergy`,
  `Papers.arxiv_2511_20664.modifiedCollisionStep_discreteVelocity`,
  `Papers.arxiv_2511_20664.modifiedCollisionStep_discreteTemperature`,
  `Papers.arxiv_2511_20664.modifiedCollisionStep_totalMass`,
  `Papers.arxiv_2511_20664.modifiedCollisionStep_totalMomentum`,
  `Papers.arxiv_2511_20664.modifiedCollisionStep_totalEnergy`: exact cellwise and global
  conservation laws for the modified BGK collision sub-step.

## Source correspondence

* `sec4_modified.tex`:
  * `\label{eqn:mod_maxwellian}`, `(38)–(41)`: `modifiedMaxwellian`, `hermiteℝ_zero_eval`,
    `hermiteℝ_one_eval`, `hermiteℝ_two_eval`, `hermiteCorrectionCoeffs_continuous_moments`.
  * `(71)–(98)`: `gaussianDiscreteMoment`, `momentLinearMatrix`,
    `momentLinearMatrix_mulVec_hermiteCorrectionCoeffs`.
  * `\label{eqn:cons_coeff_1}`, `\label{eqn:cons_coeff_3}`:
    `hermiteCorrectionCoeffs`, `momentDeterminant`, `momentDeterminant_neg_of_three_le`,
    `modifiedMaxwellian_discreteMass`, `modifiedMaxwellian_discreteMomentum`,
    `modifiedMaxwellian_discreteEnergy`, and `modifiedCollisionStep_*` conservation theorems.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_20664

open Finset Matrix Polynomial ProbabilityTheory Real

/-! ### Probabilists' Hermite Polynomial Basis -/

section HermiteBasis

/-- Evaluation of the zeroth probabilists' Hermite polynomial $He_0(\mu) = 1$. -/
theorem hermiteℝ_zero_eval (μ : ℝ) :
    (TauCeti.hermiteℝ 0).eval μ = 1 := by
  simp [TauCeti.eval_hermiteℝ]

/-- Evaluation of the first probabilists' Hermite polynomial $He_1(\mu) = \mu$. -/
theorem hermiteℝ_one_eval (μ : ℝ) :
    (TauCeti.hermiteℝ 1).eval μ = μ := by
  simp [TauCeti.eval_hermiteℝ]

/-- Evaluation of the second probabilists' Hermite polynomial $He_2(\mu) = \mu^2 - 1$. -/
theorem hermiteℝ_two_eval (μ : ℝ) :
    (TauCeti.hermiteℝ 2).eval μ = μ ^ 2 - 1 := by
  simp [TauCeti.eval_hermiteℝ, hermite_succ]
  ring

/-- Orthogonality of the probabilists' Hermite polynomials against the standard Gaussian weight
$\frac{1}{\sqrt{2\pi}} e^{-\mu^2/2}$ on $(-\infty, \infty)$ (`sec4_modified.tex` line 40). -/
theorem integral_hermiteℝ_mul_gaussianPDFReal (m n : ℕ) :
    (∫ μ : ℝ, (TauCeti.hermiteℝ m).eval μ * (TauCeti.hermiteℝ n).eval μ *
      gaussianPDFReal 0 1 μ) =
      if m = n then (n.factorial : ℝ) else 0 := by
  simp only [TauCeti.eval_hermiteℝ]
  exact TauCeti.integral_hermite_mul_hermite_mul_gaussianPDFReal m n

end HermiteBasis

/-! ### Discrete Gaussian Moments, Nonsingularity, and Closed-Form Coefficients -/

section MomentLinearSystem

/-- Discrete Gaussian quadrature weight
$w_j(u, T) = \frac{\Delta v}{\sqrt{2\pi T}} \exp\left(-\frac{\mu_j^2}{2}\right)$
for $\mu_j = (v_j - u) / \sqrt{T}$. -/
noncomputable def gaussianDiscreteWeight (mesh : PhaseSpaceMesh) (u T : ℝ)
    (j : Fin mesh.nv) : ℝ :=
  (mesh.dv / Real.sqrt (2 * π * T)) * Real.exp (-(standardizedVel mesh u T j ^ 2 / 2))

/-- Definitional unfolding of `gaussianDiscreteWeight`. -/
lemma gaussianDiscreteWeight_def (mesh : PhaseSpaceMesh) (u T : ℝ) (j : Fin mesh.nv) :
    gaussianDiscreteWeight mesh u T j =
      (mesh.dv / Real.sqrt (2 * π * T)) *
        Real.exp (-(standardizedVel mesh u T j ^ 2 / 2)) := rfl

/-- Positivity of `gaussianDiscreteWeight` when $0 < \Delta v$ and $0 < T$. -/
theorem gaussianDiscreteWeight_pos {mesh : PhaseSpaceMesh} (hdv : 0 < mesh.dv)
    (u : ℝ) {T : ℝ} (hT : 0 < T) (j : Fin mesh.nv) :
    0 < gaussianDiscreteWeight mesh u T j := by
  rw [gaussianDiscreteWeight_def]
  exact mul_pos (div_pos hdv (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

/-- Discrete $k$-th standardized Gaussian moment $A_k$ (`\eqref{eqn:cons_coeff_1}`):
$$A_k =
  \frac{\Delta v}{\sqrt{2\pi T}} \sum_{j=1}^{N_v} \mu_j^k \exp\left(-\frac{\mu_j^2}{2}\right).$$ -/
noncomputable def gaussianDiscreteMoment (mesh : PhaseSpaceMesh) (u T : ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin mesh.nv, standardizedVel mesh u T j ^ k * gaussianDiscreteWeight mesh u T j

/-- Definitional unfolding of `gaussianDiscreteMoment`. -/
lemma gaussianDiscreteMoment_def (mesh : PhaseSpaceMesh) (u T : ℝ) (k : ℕ) :
    gaussianDiscreteMoment mesh u T k =
      ∑ j : Fin mesh.nv, standardizedVel mesh u T j ^ k * gaussianDiscreteWeight mesh u T j := rfl

/-- The $3 \times 3$ linear system matrix for $(a_{1i}, a_{2i}, a_{3i})$
(`\eqref{eqn:cons_coeff_1}`):
$$\begin{bmatrix}
  A_0 & A_1 & A_2 - A_0 \\
  A_1 & A_2 & A_3 - A_1 \\
  A_2 & A_3 & A_4 - A_2
\end{bmatrix}.$$ -/
def momentLinearMatrix (A : ℕ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 => A 0
    | 0, 1 => A 1
    | 0, 2 => A 2 - A 0
    | 1, 0 => A 1
    | 1, 1 => A 2
    | 1, 2 => A 3 - A 1
    | 2, 0 => A 2
    | 2, 1 => A 3
    | _, _ => A 4 - A 2

/-- Definitional unfolding of `momentLinearMatrix`. -/
lemma momentLinearMatrix_def (A : ℕ → ℝ) :
    momentLinearMatrix A =
      Matrix.of fun r c ↦
        match r.1, c.1 with
        | 0, 0 => A 0
        | 0, 1 => A 1
        | 0, 2 => A 2 - A 0
        | 1, 0 => A 1
        | 1, 1 => A 2
        | 1, 2 => A 3 - A 1
        | 2, 0 => A 2
        | 2, 1 => A 3
        | _, _ => A 4 - A 2 := rfl

/-- Determinant denominator $d_i$ of the $3 \times 3$ moment linear system
(`\eqref{eqn:cons_coeff_3}`):
$$d = A_2^3 - 2 A_1 A_2 A_3 + A_0 A_3^2 + A_1^2 A_4 - A_0 A_2 A_4.$$ -/
def momentDeterminant (A : ℕ → ℝ) : ℝ :=
  A 2 ^ 3 - 2 * A 1 * A 2 * A 3 + A 0 * A 3 ^ 2 + A 1 ^ 2 * A 4 - A 0 * A 2 * A 4

/-- Definitional unfolding of `momentDeterminant`. -/
lemma momentDeterminant_def (A : ℕ → ℝ) :
    momentDeterminant A =
      A 2 ^ 3 - 2 * A 1 * A 2 * A 3 + A 0 * A 3 ^ 2 + A 1 ^ 2 * A 4 - A 0 * A 2 * A 4 := rfl

/-- Exact determinant identity $\det(M) = -d$. -/
theorem det_momentLinearMatrix_eq_neg_momentDeterminant (A : ℕ → ℝ) :
    (momentLinearMatrix A).det = -momentDeterminant A := by
  rw [Matrix.det_fin_three, momentLinearMatrix_def, momentDeterminant_def]
  simp only [Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

private lemma triple_sum_moment_prod {n : ℕ} (μ w : Fin n → ℝ) (a b c : ℕ) :
    (∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
      w j₀ * w j₁ * w j₂ * (μ j₀ ^ a * μ j₁ ^ b * μ j₂ ^ c)) =
    (∑ j : Fin n, μ j ^ a * w j) * (∑ j : Fin n, μ j ^ b * w j) *
      (∑ j : Fin n, μ j ^ c * w j) := by
  have h1 : (∑ j : Fin n, μ j ^ a * w j) * (∑ j : Fin n, μ j ^ b * w j) =
      ∑ j₀ : Fin n, ∑ j₁ : Fin n, (μ j₀ ^ a * w j₀) * (μ j₁ ^ b * w j₁) := by
    rw [sum_mul]
    exact sum_congr rfl fun j₀ _ ↦ mul_sum _ _ _
  rw [h1, sum_mul]
  refine sum_congr rfl fun j₀ _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun j₁ _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun j₂ _ ↦ by ring

private lemma six_mul_neg_momentDeterminant_eq_triple_sum {n : ℕ} (μ w : Fin n → ℝ) :
    6 * (-momentDeterminant (fun k ↦ ∑ j : Fin n, μ j ^ k * w j)) =
      ∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        w j₀ * w j₁ * w j₂ *
          ((μ j₁ - μ j₀) ^ 2 * (μ j₂ - μ j₀) ^ 2 * (μ j₂ - μ j₁) ^ 2) := by
  set P : ℝ → ℝ → ℝ → ℝ :=
    fun x y z ↦ y ^ 2 * z ^ 4 - y ^ 3 * z ^ 3 - x * y * z ^ 4 +
      2 * x * y ^ 2 * z ^ 3 - x ^ 2 * y ^ 2 * z ^ 2
  set S : (ℝ → ℝ → ℝ → ℝ) → ℝ :=
    fun Q ↦ ∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
      w j₀ * w j₁ * w j₂ * Q (μ j₀) (μ j₁) (μ j₂)
  have hS :
      -momentDeterminant (fun k ↦ ∑ j : Fin n, μ j ^ k * w j) =
        S (fun x y z ↦ P x y z) := by
    have t1 : (∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        w j₀ * w j₁ * w j₂ * (μ j₁ ^ 2 * μ j₂ ^ 4)) =
        (∑ j : Fin n, μ j ^ 0 * w j) * (∑ j : Fin n, μ j ^ 2 * w j) *
          (∑ j : Fin n, μ j ^ 4 * w j) := by
      simpa using triple_sum_moment_prod μ w 0 2 4
    have t2 : (∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        w j₀ * w j₁ * w j₂ * (μ j₁ ^ 3 * μ j₂ ^ 3)) =
        (∑ j : Fin n, μ j ^ 0 * w j) * (∑ j : Fin n, μ j ^ 3 * w j) *
          (∑ j : Fin n, μ j ^ 3 * w j) := by
      simpa using triple_sum_moment_prod μ w 0 3 3
    have t3 : (∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        w j₀ * w j₁ * w j₂ * (μ j₀ * μ j₁ * μ j₂ ^ 4)) =
        (∑ j : Fin n, μ j ^ 1 * w j) * (∑ j : Fin n, μ j ^ 1 * w j) *
          (∑ j : Fin n, μ j ^ 4 * w j) := by
      simpa using triple_sum_moment_prod μ w 1 1 4
    have t4 : (∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        w j₀ * w j₁ * w j₂ * (2 * μ j₀ * μ j₁ ^ 2 * μ j₂ ^ 3)) =
        2 * ((∑ j : Fin n, μ j ^ 1 * w j) * (∑ j : Fin n, μ j ^ 2 * w j) *
          (∑ j : Fin n, μ j ^ 3 * w j)) := by
      have hmul : (∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          w j₀ * w j₁ * w j₂ * (2 * μ j₀ * μ j₁ ^ 2 * μ j₂ ^ 3)) =
          2 * ∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            w j₀ * w j₁ * w j₂ * (μ j₀ ^ 1 * μ j₁ ^ 2 * μ j₂ ^ 3) := by
        simp_rw [mul_sum]
        exact sum_congr rfl fun j₀ _ ↦ sum_congr rfl fun j₁ _ ↦
          sum_congr rfl fun j₂ _ ↦ by ring
      rw [hmul, triple_sum_moment_prod μ w 1 2 3]
    have t5 : (∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        w j₀ * w j₁ * w j₂ * (μ j₀ ^ 2 * μ j₁ ^ 2 * μ j₂ ^ 2)) =
        (∑ j : Fin n, μ j ^ 2 * w j) * (∑ j : Fin n, μ j ^ 2 * w j) *
          (∑ j : Fin n, μ j ^ 2 * w j) :=
      triple_sum_moment_prod μ w 2 2 2
    have hsplit :
        S (fun x y z ↦ P x y z) =
          (∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            w j₀ * w j₁ * w j₂ * (μ j₁ ^ 2 * μ j₂ ^ 4)) +
          -(∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            w j₀ * w j₁ * w j₂ * (μ j₁ ^ 3 * μ j₂ ^ 3)) +
          -(∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            w j₀ * w j₁ * w j₂ * (μ j₀ * μ j₁ * μ j₂ ^ 4)) +
          (∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            w j₀ * w j₁ * w j₂ * (2 * μ j₀ * μ j₁ ^ 2 * μ j₂ ^ 3)) +
          -(∑ j₀ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            w j₀ * w j₁ * w j₂ * (μ j₀ ^ 2 * μ j₁ ^ 2 * μ j₂ ^ 2)) := by
      simp only [S, P]
      simp_rw [sub_eq_add_neg, mul_add, mul_neg, sum_add_distrib, sum_neg_distrib]
    rw [hsplit, t1, t2, t3, t4, t5, momentDeterminant_def]
    ring
  have h012 : -momentDeterminant (fun k ↦ ∑ j : Fin n, μ j ^ k * w j) =
      S (fun x y z ↦ P x y z) := hS
  have h021 : -momentDeterminant (fun k ↦ ∑ j : Fin n, μ j ^ k * w j) =
      S (fun x y z ↦ P x z y) := by
    rw [hS]
    dsimp only [S]
    refine sum_congr rfl fun j₀ _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ by ring
  have h102 : -momentDeterminant (fun k ↦ ∑ j : Fin n, μ j ^ k * w j) =
      S (fun x y z ↦ P y x z) := by
    rw [hS]
    dsimp only [S]
    rw [sum_comm]
    exact sum_congr rfl fun j₀ _ ↦ sum_congr rfl fun j₁ _ ↦
      sum_congr rfl fun j₂ _ ↦ by ring
  have h120 : -momentDeterminant (fun k ↦ ∑ j : Fin n, μ j ^ k * w j) =
      S (fun x y z ↦ P y z x) := by
    rw [h021]
    dsimp only [S]
    rw [sum_comm]
    exact sum_congr rfl fun j₀ _ ↦ sum_congr rfl fun j₁ _ ↦
      sum_congr rfl fun j₂ _ ↦ by ring
  have h201 : -momentDeterminant (fun k ↦ ∑ j : Fin n, μ j ^ k * w j) =
      S (fun x y z ↦ P z x y) := by
    rw [h102]
    dsimp only [S]
    refine sum_congr rfl fun j₀ _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ by ring
  have h210 : -momentDeterminant (fun k ↦ ∑ j : Fin n, μ j ^ k * w j) =
      S (fun x y z ↦ P z y x) := by
    rw [h201]
    dsimp only [S]
    rw [sum_comm]
    exact sum_congr rfl fun j₀ _ ↦ sum_congr rfl fun j₁ _ ↦
      sum_congr rfl fun j₂ _ ↦ by ring
  have h6 : 6 * (-momentDeterminant (fun k ↦ ∑ j : Fin n, μ j ^ k * w j)) =
      S (fun x y z ↦ P x y z) + S (fun x y z ↦ P x z y) + S (fun x y z ↦ P y x z) +
        S (fun x y z ↦ P y z x) + S (fun x y z ↦ P z x y) + S (fun x y z ↦ P z y x) := by
    linarith
  rw [h6]
  simp only [S, ← sum_add_distrib]
  exact sum_congr rfl fun j₀ _ ↦ sum_congr rfl fun j₁ _ ↦
    sum_congr rfl fun j₂ _ ↦ by
      dsimp only [P]
      ring

/-- **Vandermonde–Hankel triple-sum identity**:
$$-d_i = \frac{1}{6} \sum_{j_0=1}^{N_v} \sum_{j_1=1}^{N_v} \sum_{j_2=1}^{N_v}
  w_{j_0} w_{j_1} w_{j_2} (\mu_{j_1} - \mu_{j_0})^2 (\mu_{j_2} - \mu_{j_0})^2
  (\mu_{j_2} - \mu_{j_1})^2.$$ -/
theorem neg_momentDeterminant_eq_triple_sum (mesh : PhaseSpaceMesh) (u T : ℝ) :
    -momentDeterminant (gaussianDiscreteMoment mesh u T) =
      (1 / 6 : ℝ) * ∑ j₀ : Fin mesh.nv, ∑ j₁ : Fin mesh.nv, ∑ j₂ : Fin mesh.nv,
        gaussianDiscreteWeight mesh u T j₀ * gaussianDiscreteWeight mesh u T j₁ *
          gaussianDiscreteWeight mesh u T j₂ *
          ((standardizedVel mesh u T j₁ - standardizedVel mesh u T j₀) ^ 2 *
            (standardizedVel mesh u T j₂ - standardizedVel mesh u T j₀) ^ 2 *
            (standardizedVel mesh u T j₂ - standardizedVel mesh u T j₁) ^ 2) := by
  have hfn : gaussianDiscreteMoment mesh u T =
      fun k ↦ ∑ j : Fin mesh.nv, standardizedVel mesh u T j ^ k *
        gaussianDiscreteWeight mesh u T j := by
    ext k
    rw [gaussianDiscreteMoment_def]
  rw [hfn]
  linarith [six_mul_neg_momentDeterminant_eq_triple_sum
    (standardizedVel mesh u T) (gaussianDiscreteWeight mesh u T)]

/-- **Unconditional strict negativity of the moment denominator ($d_i < 0$)**: whenever
$N_v \ge 3$, $v_{\mathrm{low}} < v_{\mathrm{high}}$, and $T > 0$, we have $d_i < 0$ (and hence
$d_i \ne 0$). -/
theorem momentDeterminant_neg_of_three_le {mesh : PhaseSpaceMesh} (hnv : 3 ≤ mesh.nv)
    (hv : mesh.vLow < mesh.vHigh) (u : ℝ) {T : ℝ} (hT : 0 < T) :
    momentDeterminant (gaussianDiscreteMoment mesh u T) < 0 := by
  have hdv : 0 < mesh.dv := PhaseSpaceMesh.dv_pos (by omega) hv
  set μ : Fin mesh.nv → ℝ := standardizedVel mesh u T
  set w : Fin mesh.nv → ℝ := gaussianDiscreteWeight mesh u T
  set term : Fin mesh.nv → Fin mesh.nv → Fin mesh.nv → ℝ :=
    fun j₀ j₁ j₂ ↦ w j₀ * w j₁ * w j₂ *
      ((μ j₁ - μ j₀) ^ 2 * (μ j₂ - μ j₀) ^ 2 * (μ j₂ - μ j₁) ^ 2)
  have hterm_nonneg : ∀ j₀ j₁ j₂, 0 ≤ term j₀ j₁ j₂ := fun j₀ j₁ j₂ ↦ by
    have hw0 := (gaussianDiscreteWeight_pos hdv u hT j₀).le
    have hw1 := (gaussianDiscreteWeight_pos hdv u hT j₁).le
    have hw2 := (gaussianDiscreteWeight_pos hdv u hT j₂).le
    positivity
  let j₀ : Fin mesh.nv := ⟨0, by omega⟩
  let j₁ : Fin mesh.nv := ⟨1, by omega⟩
  let j₂ : Fin mesh.nv := ⟨2, by omega⟩
  have hμ_inj : Function.Injective μ := by
    intro a b hab
    have hsqrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    have hv_eq : mesh.vCenter a = mesh.vCenter b := by
      dsimp only [μ, standardizedVel_def] at hab
      have h1 : (mesh.vCenter a - u) / Real.sqrt T * Real.sqrt T =
          (mesh.vCenter b - u) / Real.sqrt T * Real.sqrt T := congrArg (· * Real.sqrt T) hab
      rw [div_mul_cancel₀ _ hsqrt, div_mul_cancel₀ _ hsqrt] at h1
      linarith
    exact PhaseSpaceMesh.vCenter_injective hv hv_eq
  have h10 : μ j₁ - μ j₀ ≠ 0 :=
    sub_ne_zero.mpr (hμ_inj.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)))
  have h20 : μ j₂ - μ j₀ ≠ 0 :=
    sub_ne_zero.mpr (hμ_inj.ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 0)))
  have h21 : μ j₂ - μ j₁ ≠ 0 :=
    sub_ne_zero.mpr (hμ_inj.ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 1)))
  have hterm_pos : 0 < term j₀ j₁ j₂ := by
    have hw0 := gaussianDiscreteWeight_pos hdv u hT j₀
    have hw1 := gaussianDiscreteWeight_pos hdv u hT j₁
    have hw2 := gaussianDiscreteWeight_pos hdv u hT j₂
    positivity
  have hle2 : term j₀ j₁ j₂ ≤ ∑ b : Fin mesh.nv, term j₀ j₁ b :=
    single_le_sum (fun b _ ↦ hterm_nonneg j₀ j₁ b) (mem_univ j₂)
  have hle1 : (∑ b : Fin mesh.nv, term j₀ j₁ b) ≤
      ∑ a : Fin mesh.nv, ∑ b : Fin mesh.nv, term j₀ a b :=
    single_le_sum (fun a _ ↦ sum_nonneg fun b _ ↦ hterm_nonneg j₀ a b) (mem_univ j₁)
  have hle0 : (∑ a : Fin mesh.nv, ∑ b : Fin mesh.nv, term j₀ a b) ≤
      ∑ c : Fin mesh.nv, ∑ a : Fin mesh.nv, ∑ b : Fin mesh.nv, term c a b :=
    single_le_sum (fun c _ ↦ sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ hterm_nonneg c a b)
      (mem_univ j₀)
  have htriple_pos :
      0 < ∑ c : Fin mesh.nv, ∑ a : Fin mesh.nv, ∑ b : Fin mesh.nv, term c a b := by
    linarith
  have hneg_eq := neg_momentDeterminant_eq_triple_sum mesh u T
  change -momentDeterminant (gaussianDiscreteMoment mesh u T) =
    (1 / 6 : ℝ) * ∑ c : Fin mesh.nv, ∑ a : Fin mesh.nv, ∑ b : Fin mesh.nv, term c a b at hneg_eq
  linarith

/-- Nonvanishing of the moment denominator ($d_i \ne 0$) whenever $N_v \ge 3$,
$v_{\mathrm{low}} < v_{\mathrm{high}}$, and $T > 0$. -/
theorem momentDeterminant_ne_zero_of_three_le {mesh : PhaseSpaceMesh} (hnv : 3 ≤ mesh.nv)
    (hv : mesh.vLow < mesh.vHigh) (u : ℝ) {T : ℝ} (hT : 0 < T) :
    momentDeterminant (gaussianDiscreteMoment mesh u T) ≠ 0 :=
  (momentDeterminant_neg_of_three_le hnv hv u hT).ne

/-- **Sharpness at $N_v \le 2$**: when $N_v \le 2$, the $3 \times 3$ moment matrix is singular
($d_i = 0$). -/
theorem momentDeterminant_eq_zero_of_le_two {mesh : PhaseSpaceMesh} (hnv : mesh.nv ≤ 2)
    (u T : ℝ) :
    momentDeterminant (gaussianDiscreteMoment mesh u T) = 0 := by
  have hzero :
      ∀ j₀ j₁ j₂ : Fin mesh.nv,
        (standardizedVel mesh u T j₁ - standardizedVel mesh u T j₀) ^ 2 *
          (standardizedVel mesh u T j₂ - standardizedVel mesh u T j₀) ^ 2 *
          (standardizedVel mesh u T j₂ - standardizedVel mesh u T j₁) ^ 2 = 0 := by
    intro j₀ j₁ j₂
    have h0 : j₀.1 < 2 := lt_of_lt_of_le j₀.isLt hnv
    have h1 : j₁.1 < 2 := lt_of_lt_of_le j₁.isLt hnv
    have h2 : j₂.1 < 2 := lt_of_lt_of_le j₂.isLt hnv
    rcases (by omega : j₀ = j₁ ∨ j₀ = j₂ ∨ j₁ = j₂) with rfl | rfl | rfl <;> simp
  have hneg := neg_momentDeterminant_eq_triple_sum mesh u T
  simp_rw [hzero, mul_zero, sum_const_zero] at hneg
  linarith

/-- Closed-form solution $(a_{1i}, a_{2i}, a_{3i})$ of the $3 \times 3$ moment-matching system
(`\eqref{eqn:cons_coeff_2}`):
$$a_1 = \frac{1}{d}\bigl(A_1^2 + A_2(2A_2 - A_0 - A_4) - A_3(2A_1 - A_3)\bigr), \quad
  a_2 = \frac{1}{d}\bigl(A_1(A_4 - A_2) + A_3(A_0 - A_2)\bigr), \quad
  a_3 = \frac{1}{d}\bigl(A_1(A_1 - A_3) + A_2(A_2 - A_0)\bigr).$$ -/
noncomputable def hermiteCorrectionCoeffs (A : ℕ → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ =>
    (A 1 ^ 2 + A 2 * (2 * A 2 - A 0 - A 4) - A 3 * (2 * A 1 - A 3)) / momentDeterminant A
  | ⟨1, _⟩ =>
    (A 1 * (A 4 - A 2) + A 3 * (A 0 - A 2)) / momentDeterminant A
  | ⟨2, _⟩ =>
    (A 1 * (A 1 - A 3) + A 2 * (A 2 - A 0)) / momentDeterminant A

/-- Definitional unfolding of `hermiteCorrectionCoeffs` at index `0`. -/
lemma hermiteCorrectionCoeffs_zero (A : ℕ → ℝ) :
    hermiteCorrectionCoeffs A 0 =
      (A 1 ^ 2 + A 2 * (2 * A 2 - A 0 - A 4) - A 3 * (2 * A 1 - A 3)) /
        momentDeterminant A := rfl

/-- Definitional unfolding of `hermiteCorrectionCoeffs` at index `1`. -/
lemma hermiteCorrectionCoeffs_one (A : ℕ → ℝ) :
    hermiteCorrectionCoeffs A 1 =
      (A 1 * (A 4 - A 2) + A 3 * (A 0 - A 2)) / momentDeterminant A := rfl

/-- Definitional unfolding of `hermiteCorrectionCoeffs` at index `2`. -/
lemma hermiteCorrectionCoeffs_two (A : ℕ → ℝ) :
    hermiteCorrectionCoeffs A 2 =
      (A 1 * (A 1 - A 3) + A 2 * (A 2 - A 0)) / momentDeterminant A := rfl

/-- **Exact closed-form linear system solution
(`\eqref{eqn:cons_coeff_1}`–`\eqref{eqn:cons_coeff_3}`)**: whenever `momentDeterminant A ≠ 0`,
`hermiteCorrectionCoeffs A` solves `momentLinearMatrix A *ᵥ a = ![1, 0, 1]`. -/
theorem momentLinearMatrix_mulVec_hermiteCorrectionCoeffs {A : ℕ → ℝ}
    (hd : momentDeterminant A ≠ 0) :
    momentLinearMatrix A *ᵥ hermiteCorrectionCoeffs A = ![1, 0, 1] := by
  ext r
  fin_cases r <;>
  · dsimp
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      momentLinearMatrix_def, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      hermiteCorrectionCoeffs_zero, hermiteCorrectionCoeffs_one, hermiteCorrectionCoeffs_two]
    field_simp
    rw [momentDeterminant_def]
    ring

/-- **Uniqueness of the closed-form solution**: whenever `momentDeterminant A ≠ 0`,
`hermiteCorrectionCoeffs A` is the unique vector `a : Fin 3 → ℝ` satisfying
`momentLinearMatrix A *ᵥ a = ![1, 0, 1]`. -/
theorem existsUnique_momentLinearMatrix_mulVec {A : ℕ → ℝ}
    (hd : momentDeterminant A ≠ 0) :
    ∃! a : Fin 3 → ℝ, momentLinearMatrix A *ᵥ a = ![1, 0, 1] := by
  refine ⟨hermiteCorrectionCoeffs A, momentLinearMatrix_mulVec_hermiteCorrectionCoeffs hd,
    fun a ha ↦ ?_⟩
  have hdet_ne : (momentLinearMatrix A).det ≠ 0 := by
    rw [det_momentLinearMatrix_eq_neg_momentDeterminant]
    exact neg_ne_zero.mpr hd
  have hdiff : momentLinearMatrix A *ᵥ (a - hermiteCorrectionCoeffs A) = 0 := by
    rw [Matrix.mulVec_sub, ha, momentLinearMatrix_mulVec_hermiteCorrectionCoeffs hd, sub_self]
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hdiff
  exact sub_eq_zero.mp hzero

/-- **Continuous Gaussian moment recovery (`sec4_modified.tex` line 41)**: when $A_k$ equals the
exact continuous standard normal moments $(A_0, A_1, A_2, A_3, A_4) = (1, 0, 1, 0, 3)$, we have
$d = -2$ and $(a_1, a_2, a_3) = (1, 0, 0)$, recovering the unmodified Maxwellian. -/
theorem hermiteCorrectionCoeffs_continuous_moments :
    let A : ℕ → ℝ := fun k ↦ match k with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | _ => 3
    momentDeterminant A = -2 ∧
      hermiteCorrectionCoeffs A 0 = 1 ∧
      hermiteCorrectionCoeffs A 1 = 0 ∧
      hermiteCorrectionCoeffs A 2 = 0 := by
  dsimp only
  rw [momentDeterminant_def, hermiteCorrectionCoeffs_zero, hermiteCorrectionCoeffs_one,
    hermiteCorrectionCoeffs_two, momentDeterminant_def]
  norm_num

end MomentLinearSystem

/-! ### Modified Maxwell–Boltzmann Distribution and Exact Conservation -/

section ModifiedMaxwellian

/-- The modified Maxwell–Boltzmann distribution $\widetilde{\mathcal{M}}_{ij}$
(`\eqref{eqn:mod_maxwellian}`):
$$\widetilde{\mathcal{M}}_{ij} =
  \frac{\rho_i}{\sqrt{2\pi T_i}} \exp\left[-\frac{\mu_{ij}^2}{2}\right]
  \Bigl(a_{1i} He_0(\mu_{ij}) + a_{2i} He_1(\mu_{ij}) + a_{3i} He_2(\mu_{ij})\Bigr),$$
where $He_0(\mu) = 1$, $He_1(\mu) = \mu$, $He_2(\mu) = \mu^2 - 1$, and
$\mu_{ij} = (v_j - u_i) / \sqrt{T_i}$. -/
noncomputable def modifiedMaxwellian (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) (j : Fin mesh.nv) : ℝ :=
  let u := discreteVelocity mesh f i
  let T := discreteTemperature mesh f i
  let μ := standardizedVel mesh u T j
  let a := hermiteCorrectionCoeffs (gaussianDiscreteMoment mesh u T)
  discreteMaxwellian mesh f i j *
    (a 0 * (TauCeti.hermiteℝ 0).eval μ +
      a 1 * (TauCeti.hermiteℝ 1).eval μ +
      a 2 * (TauCeti.hermiteℝ 2).eval μ)

/-- Definitional unfolding of `modifiedMaxwellian`. -/
lemma modifiedMaxwellian_def (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) (j : Fin mesh.nv) :
    modifiedMaxwellian mesh f i j =
      let u := discreteVelocity mesh f i
      let T := discreteTemperature mesh f i
      let μ := standardizedVel mesh u T j
      let a := hermiteCorrectionCoeffs (gaussianDiscreteMoment mesh u T)
      discreteMaxwellian mesh f i j *
        (a 0 * (TauCeti.hermiteℝ 0).eval μ +
          a 1 * (TauCeti.hermiteℝ 1).eval μ +
          a 2 * (TauCeti.hermiteℝ 2).eval μ) := rfl

/-- Explicit polynomial-multiplier form of `modifiedMaxwellian` when $0 < T_i$. -/
theorem modifiedMaxwellian_eq_of_pos (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hT : 0 < discreteTemperature mesh f i) (j : Fin mesh.nv) :
    modifiedMaxwellian mesh f i j =
      (discreteMass mesh f i / mesh.dv) *
        gaussianDiscreteWeight mesh (discreteVelocity mesh f i)
          (discreteTemperature mesh f i) j *
        (hermiteCorrectionCoeffs
            (gaussianDiscreteMoment mesh (discreteVelocity mesh f i)
              (discreteTemperature mesh f i)) 0 +
          hermiteCorrectionCoeffs
            (gaussianDiscreteMoment mesh (discreteVelocity mesh f i)
              (discreteTemperature mesh f i)) 1 *
            standardizedVel mesh (discreteVelocity mesh f i) (discreteTemperature mesh f i) j +
          hermiteCorrectionCoeffs
            (gaussianDiscreteMoment mesh (discreteVelocity mesh f i)
              (discreteTemperature mesh f i)) 2 *
            (standardizedVel mesh (discreteVelocity mesh f i)
              (discreteTemperature mesh f i) j ^ 2 - 1)) := by
  rw [modifiedMaxwellian_def]
  dsimp only
  rw [discreteMaxwellian_eq_of_pos mesh f hT j, gaussianDiscreteWeight_def,
    hermiteℝ_zero_eval, hermiteℝ_one_eval, hermiteℝ_two_eval]
  by_cases hdv : mesh.dv = 0
  · simp [discreteMass_def, hdv]
  · field_simp

/-- **Discrete standardized moments of $f$ (`(77)` right-hand side)**: whenever $\rho_i \ne 0$ and
$T_i > 0$, the discrete distribution $f_{i,\cdot}$ has standardized moments $(1, 0, 1)$:
$$\frac{\Delta v}{\rho_i} \sum_{j=1}^{N_v} \begin{pmatrix} 1 \\ \mu_{ij} \\ \mu_{ij}^2 \end{pmatrix}
  f_{ij} = \begin{pmatrix} 1 \\ 0 \\ 1 \end{pmatrix}.$$ -/
theorem discrete_standardized_moments (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) (hT : 0 < discreteTemperature mesh f i) :
    (mesh.dv / discreteMass mesh f i) * ∑ j : Fin mesh.nv, f i j = 1 ∧
      (mesh.dv / discreteMass mesh f i) *
        ∑ j : Fin mesh.nv,
          standardizedVel mesh (discreteVelocity mesh f i) (discreteTemperature mesh f i) j *
            f i j = 0 ∧
      (mesh.dv / discreteMass mesh f i) *
        ∑ j : Fin mesh.nv,
          standardizedVel mesh (discreteVelocity mesh f i) (discreteTemperature mesh f i) j ^ 2 *
            f i j = 1 := by
  set u := discreteVelocity mesh f i
  set T := discreteTemperature mesh f i
  refine ⟨?_, ?_, ?_⟩
  · calc
      (mesh.dv / discreteMass mesh f i) * ∑ j : Fin mesh.nv, f i j
          = (mesh.dv * ∑ j : Fin mesh.nv, f i j) / discreteMass mesh f i :=
            div_mul_eq_mul_div _ _ _
      _ = discreteMass mesh f i / discreteMass mesh f i := by rw [discreteMass_def]
      _ = 1 := div_self hρ
  · have h1 :
        (mesh.dv / discreteMass mesh f i) *
          ∑ j : Fin mesh.nv, standardizedVel mesh u T j * f i j =
        ((mesh.dv * ∑ j : Fin mesh.nv, mesh.vCenter j * f i j) -
          u * (mesh.dv * ∑ j : Fin mesh.nv, f i j)) /
          (discreteMass mesh f i * Real.sqrt T) := by
      have hpt : ∀ j : Fin mesh.nv,
          standardizedVel mesh u T j * f i j =
            (mesh.vCenter j * f i j - u * f i j) / Real.sqrt T := fun j ↦ by
        rw [standardizedVel_def, div_mul_eq_mul_div, sub_mul]
      simp_rw [hpt, ← sum_div, sum_sub_distrib, ← mul_sum]
      ring
    rw [h1, ← discreteMomentum_def, discreteMomentum_eq_mul hρ, ← discreteMass_def]
    have hnum : discreteMass mesh f i * u - u * discreteMass mesh f i = 0 := by ring
    rw [hnum, zero_div]
  · have hpt : ∀ j : Fin mesh.nv,
        standardizedVel mesh u T j ^ 2 * f i j =
          ((mesh.vCenter j - u) ^ 2 * f i j) / T := fun j ↦ by
      rw [standardizedVel_def, div_pow, Real.sq_sqrt hT.le, div_mul_eq_mul_div]
    simp_rw [hpt, ← sum_div]
    rw [← mul_div_assoc, ← discreteTemperature_eq_variance hρ]
    exact div_self hT.ne'

/-- **Recovery of the original discrete Maxwell–Boltzmann distribution (`sec4_modified.tex` line
41)**: when $(a_{1i}, a_{2i}, a_{3i}) = (1, 0, 0)$, the modified Maxwellian
$\widetilde{\mathcal{M}}_{ij}$ reduces identically to $\mathcal{M}_{ij}$. -/
theorem modifiedMaxwellian_eq_discreteMaxwellian_of_coeffs (mesh : PhaseSpaceMesh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) (i : Fin mesh.nx) (j : Fin mesh.nv)
    (ha : hermiteCorrectionCoeffs
      (gaussianDiscreteMoment mesh (discreteVelocity mesh f i)
        (discreteTemperature mesh f i)) = ![1, 0, 0]) :
    modifiedMaxwellian mesh f i j = discreteMaxwellian mesh f i j := by
  rw [modifiedMaxwellian_def]
  dsimp only
  rw [ha, hermiteℝ_zero_eval, hermiteℝ_one_eval, hermiteℝ_two_eval]
  simp

/-- **Exact standardized moment matching (`(76)–(77)`)**: whenever $N_v \ge 3$,
$v_{\mathrm{low}} < v_{\mathrm{high}}$, $\rho_i \ne 0$, and $T_i > 0$, the standardized discrete
moments of $\widetilde{\mathcal{M}}_{i,\cdot}$ equal $(1, 0, 1)$:
$$\frac{\Delta v}{\rho_i} \sum_{j=1}^{N_v} \begin{pmatrix} 1 \\ \mu_{ij} \\ \mu_{ij}^2 \end{pmatrix}
  \widetilde{\mathcal{M}}_{ij} = \begin{pmatrix} 1 \\ 0 \\ 1 \end{pmatrix}.$$ -/
theorem modifiedMaxwellian_standardized_moments {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) (hT : 0 < discreteTemperature mesh f i) :
    (mesh.dv / discreteMass mesh f i) *
        ∑ j : Fin mesh.nv, modifiedMaxwellian mesh f i j = 1 ∧
      (mesh.dv / discreteMass mesh f i) *
        ∑ j : Fin mesh.nv,
          standardizedVel mesh (discreteVelocity mesh f i) (discreteTemperature mesh f i) j *
            modifiedMaxwellian mesh f i j = 0 ∧
      (mesh.dv / discreteMass mesh f i) *
        ∑ j : Fin mesh.nv,
          standardizedVel mesh (discreteVelocity mesh f i) (discreteTemperature mesh f i) j ^ 2 *
            modifiedMaxwellian mesh f i j = 1 := by
  have hdv_ne : mesh.dv ≠ 0 := (PhaseSpaceMesh.dv_pos (by omega) hv).ne'
  set u := discreteVelocity mesh f i
  set T := discreteTemperature mesh f i
  set μ : Fin mesh.nv → ℝ := standardizedVel mesh u T
  set w : Fin mesh.nv → ℝ := gaussianDiscreteWeight mesh u T
  set A : ℕ → ℝ := gaussianDiscreteMoment mesh u T
  set a : Fin 3 → ℝ := hermiteCorrectionCoeffs A
  have hd : momentDeterminant A ≠ 0 :=
    momentDeterminant_ne_zero_of_three_le hnv hv u hT
  have hsol := momentLinearMatrix_mulVec_hermiteCorrectionCoeffs hd
  have hrow0 : A 0 * a 0 + A 1 * a 1 + (A 2 - A 0) * a 2 = 1 := by
    have h0 := congrFun hsol 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, momentLinearMatrix_def] using h0
  have hrow1 : A 1 * a 0 + A 2 * a 1 + (A 3 - A 1) * a 2 = 0 := by
    have h1 := congrFun hsol 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, momentLinearMatrix_def] using h1
  have hrow2 : A 2 * a 0 + A 3 * a 1 + (A 4 - A 2) * a 2 = 1 := by
    have h2 := congrFun hsol 2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, momentLinearMatrix_def] using h2
  have hM_eq : ∀ j : Fin mesh.nv,
      (mesh.dv / discreteMass mesh f i) * modifiedMaxwellian mesh f i j =
        w j * (a 0 + a 1 * μ j + a 2 * (μ j ^ 2 - 1)) := by
    intro j
    rw [modifiedMaxwellian_eq_of_pos mesh f hT j]
    change (mesh.dv / discreteMass mesh f i) *
        ((discreteMass mesh f i / mesh.dv) * w j * (a 0 + a 1 * μ j + a 2 * (μ j ^ 2 - 1))) =
      w j * (a 0 + a 1 * μ j + a 2 * (μ j ^ 2 - 1))
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_sum]
    simp_rw [hM_eq]
    have hexp :
        (∑ j : Fin mesh.nv, w j * (a 0 + a 1 * μ j + a 2 * (μ j ^ 2 - 1))) =
          a 0 * (∑ j : Fin mesh.nv, μ j ^ 0 * w j) +
            a 1 * (∑ j : Fin mesh.nv, μ j ^ 1 * w j) +
            a 2 * ((∑ j : Fin mesh.nv, μ j ^ 2 * w j) -
              (∑ j : Fin mesh.nv, μ j ^ 0 * w j)) := by
      have hpt :
          ∀ j : Fin mesh.nv,
            w j * (a 0 + a 1 * μ j + a 2 * (μ j ^ 2 - 1)) =
              a 0 * (μ j ^ 0 * w j) + a 1 * (μ j ^ 1 * w j) +
                (a 2 * (μ j ^ 2 * w j) - a 2 * (μ j ^ 0 * w j)) := fun j ↦ by ring
      simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      ring
    rw [hexp]
    change a 0 * A 0 + a 1 * A 1 + a 2 * (A 2 - A 0) = 1
    linarith [hrow0]
  · rw [mul_sum]
    have hpt :
        ∀ j : Fin mesh.nv,
          (mesh.dv / discreteMass mesh f i) * (μ j * modifiedMaxwellian mesh f i j) =
            μ j * ((mesh.dv / discreteMass mesh f i) * modifiedMaxwellian mesh f i j) := by
      intro j
      ring
    simp_rw [hpt, hM_eq]
    have hexp :
        (∑ j : Fin mesh.nv, μ j * (w j * (a 0 + a 1 * μ j + a 2 * (μ j ^ 2 - 1)))) =
          a 0 * (∑ j : Fin mesh.nv, μ j ^ 1 * w j) +
            a 1 * (∑ j : Fin mesh.nv, μ j ^ 2 * w j) +
            a 2 * ((∑ j : Fin mesh.nv, μ j ^ 3 * w j) -
              (∑ j : Fin mesh.nv, μ j ^ 1 * w j)) := by
      have hpt2 :
          ∀ j : Fin mesh.nv,
            μ j * (w j * (a 0 + a 1 * μ j + a 2 * (μ j ^ 2 - 1))) =
              a 0 * (μ j ^ 1 * w j) + a 1 * (μ j ^ 2 * w j) +
                (a 2 * (μ j ^ 3 * w j) - a 2 * (μ j ^ 1 * w j)) := fun j ↦ by ring
      simp_rw [hpt2, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      ring
    rw [hexp]
    change a 0 * A 1 + a 1 * A 2 + a 2 * (A 3 - A 1) = 0
    linarith [hrow1]
  · rw [mul_sum]
    have hpt :
        ∀ j : Fin mesh.nv,
          (mesh.dv / discreteMass mesh f i) * (μ j ^ 2 * modifiedMaxwellian mesh f i j) =
            μ j ^ 2 * ((mesh.dv / discreteMass mesh f i) * modifiedMaxwellian mesh f i j) := by
      intro j
      ring
    simp_rw [hpt, hM_eq]
    have hexp :
        (∑ j : Fin mesh.nv, μ j ^ 2 * (w j * (a 0 + a 1 * μ j + a 2 * (μ j ^ 2 - 1)))) =
          a 0 * (∑ j : Fin mesh.nv, μ j ^ 2 * w j) +
            a 1 * (∑ j : Fin mesh.nv, μ j ^ 3 * w j) +
            a 2 * ((∑ j : Fin mesh.nv, μ j ^ 4 * w j) -
              (∑ j : Fin mesh.nv, μ j ^ 2 * w j)) := by
      have hpt2 :
          ∀ j : Fin mesh.nv,
            μ j ^ 2 * (w j * (a 0 + a 1 * μ j + a 2 * (μ j ^ 2 - 1))) =
              a 0 * (μ j ^ 2 * w j) + a 1 * (μ j ^ 3 * w j) +
                (a 2 * (μ j ^ 4 * w j) - a 2 * (μ j ^ 2 * w j)) := fun j ↦ by ring
      simp_rw [hpt2, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      ring
    rw [hexp]
    change a 0 * A 2 + a 1 * A 3 + a 2 * (A 4 - A 2) = 1
    linarith [hrow2]

/-- **Exact cellwise discrete mass matching of $\widetilde{\mathcal{M}}$**:
$\Delta v \sum_{j=1}^{N_v} \widetilde{\mathcal{M}}_{ij} = \rho_i$. -/
theorem modifiedMaxwellian_discreteMass {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) (hT : 0 < discreteTemperature mesh f i) :
    discreteMass mesh (modifiedMaxwellian mesh f) i = discreteMass mesh f i := by
  have h0 := (modifiedMaxwellian_standardized_moments hnv hv f hρ hT).1
  rw [discreteMass_def]
  have hmul := congrArg (discreteMass mesh f i * ·) h0
  rw [← mul_assoc, mul_div_cancel₀ _ hρ, mul_one] at hmul
  exact hmul

/-- **Exact cellwise discrete momentum matching of $\widetilde{\mathcal{M}}$**:
$\Delta v \sum_{j=1}^{N_v} v_j \widetilde{\mathcal{M}}_{ij} = m_i$. -/
theorem modifiedMaxwellian_discreteMomentum {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) (hT : 0 < discreteTemperature mesh f i) :
    discreteMomentum mesh (modifiedMaxwellian mesh f) i = discreteMomentum mesh f i := by
  have hm := modifiedMaxwellian_standardized_moments hnv hv f hρ hT
  set u := discreteVelocity mesh f i
  set T := discreteTemperature mesh f i
  have hsqrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  have hsum0 : mesh.dv * ∑ j : Fin mesh.nv, modifiedMaxwellian mesh f i j =
      discreteMass mesh f i := by
    simpa [discreteMass_def] using modifiedMaxwellian_discreteMass hnv hv f hρ hT
  have hsum1 :
      mesh.dv * ∑ j : Fin mesh.nv, standardizedVel mesh u T j * modifiedMaxwellian mesh f i j =
        0 := by
    have h := congrArg (discreteMass mesh f i * ·) hm.2.1
    rw [← mul_assoc, mul_div_cancel₀ _ hρ, mul_zero] at h
    exact h
  have hv_eq : ∀ j : Fin mesh.nv,
      mesh.vCenter j = u + Real.sqrt T * standardizedVel mesh u T j := by
    intro j
    rw [standardizedVel_def, mul_div_cancel₀ _ hsqrt]
    ring
  rw [discreteMomentum_def]
  simp_rw [hv_eq, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, mul_add, ← mul_assoc]
  rw [mul_comm mesh.dv (Real.sqrt T), mul_assoc (Real.sqrt T) mesh.dv, hsum1, mul_zero, add_zero,
    mul_comm mesh.dv u, mul_assoc u mesh.dv, hsum0, mul_comm u, ← discreteMomentum_eq_mul hρ]

/-- **Exact cellwise discrete energy matching of $\widetilde{\mathcal{M}}$**:
$\Delta v \sum_{j=1}^{N_v} v_j^2 \widetilde{\mathcal{M}}_{ij} = \mathcal{E}_i$. -/
theorem modifiedMaxwellian_discreteEnergy {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) (hT : 0 < discreteTemperature mesh f i) :
    discreteEnergy mesh (modifiedMaxwellian mesh f) i = discreteEnergy mesh f i := by
  have hm := modifiedMaxwellian_standardized_moments hnv hv f hρ hT
  set u := discreteVelocity mesh f i
  set T := discreteTemperature mesh f i
  have hsqrt_sq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hsqrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  have hsum0 : mesh.dv * ∑ j : Fin mesh.nv, modifiedMaxwellian mesh f i j =
      discreteMass mesh f i := by
    simpa [discreteMass_def] using modifiedMaxwellian_discreteMass hnv hv f hρ hT
  have hsum1 :
      mesh.dv * ∑ j : Fin mesh.nv, standardizedVel mesh u T j * modifiedMaxwellian mesh f i j =
        0 := by
    have h := congrArg (discreteMass mesh f i * ·) hm.2.1
    rw [← mul_assoc, mul_div_cancel₀ _ hρ, mul_zero] at h
    exact h
  have hsum2 :
      mesh.dv * ∑ j : Fin mesh.nv,
        standardizedVel mesh u T j ^ 2 * modifiedMaxwellian mesh f i j =
        discreteMass mesh f i := by
    have h := congrArg (discreteMass mesh f i * ·) hm.2.2
    rw [← mul_assoc, mul_div_cancel₀ _ hρ, mul_one] at h
    exact h
  have hsum_eq :
      (∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * modifiedMaxwellian mesh f i j) =
        u ^ 2 * (∑ j : Fin mesh.nv, modifiedMaxwellian mesh f i j) +
          (2 * u * Real.sqrt T) *
            (∑ j : Fin mesh.nv, standardizedVel mesh u T j * modifiedMaxwellian mesh f i j) +
          T * (∑ j : Fin mesh.nv,
            standardizedVel mesh u T j ^ 2 * modifiedMaxwellian mesh f i j) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have hv1 : mesh.vCenter j = u + Real.sqrt T * standardizedVel mesh u T j := by
      rw [standardizedVel_def, mul_div_cancel₀ _ hsqrt]
      ring
    rw [hv1]
    calc
      (u + Real.sqrt T * standardizedVel mesh u T j) ^ 2 * modifiedMaxwellian mesh f i j
          = u ^ 2 * modifiedMaxwellian mesh f i j +
              2 * u * Real.sqrt T *
                (standardizedVel mesh u T j * modifiedMaxwellian mesh f i j) +
              Real.sqrt T ^ 2 *
                (standardizedVel mesh u T j ^ 2 * modifiedMaxwellian mesh f i j) := by ring
      _ = u ^ 2 * modifiedMaxwellian mesh f i j +
            2 * u * Real.sqrt T *
              (standardizedVel mesh u T j * modifiedMaxwellian mesh f i j) +
            T * (standardizedVel mesh u T j ^ 2 * modifiedMaxwellian mesh f i j) := by
          rw [hsqrt_sq]
  rw [discreteEnergy_def, hsum_eq]
  calc
    mesh.dv *
        (u ^ 2 * (∑ j : Fin mesh.nv, modifiedMaxwellian mesh f i j) +
          2 * u * Real.sqrt T *
            (∑ j : Fin mesh.nv, standardizedVel mesh u T j * modifiedMaxwellian mesh f i j) +
          T * (∑ j : Fin mesh.nv,
            standardizedVel mesh u T j ^ 2 * modifiedMaxwellian mesh f i j))
        = u ^ 2 * (mesh.dv * ∑ j : Fin mesh.nv, modifiedMaxwellian mesh f i j) +
            (2 * u * Real.sqrt T) *
              (mesh.dv *
                ∑ j : Fin mesh.nv, standardizedVel mesh u T j * modifiedMaxwellian mesh f i j) +
            T * (mesh.dv *
              ∑ j : Fin mesh.nv,
                standardizedVel mesh u T j ^ 2 * modifiedMaxwellian mesh f i j) := by ring
    _ = u ^ 2 * discreteMass mesh f i + (2 * u * Real.sqrt T) * 0 + T * discreteMass mesh f i := by
          rw [hsum0, hsum1, hsum2]
    _ = discreteMass mesh f i * (u ^ 2 + T) := by ring
    _ = discreteEnergy mesh f i := (discreteEnergy_eq_mul hρ).symm

/-- Modified discrete BGK collision sub-step (`sec4_modified.tex` line 72):
$$f^{\mathrm{new}}_{ij} = \theta \widetilde{\mathcal{M}}_{ij} + (1 - \theta) f_{ij}.$$ -/
noncomputable def modifiedCollisionStep (mesh : PhaseSpaceMesh) (θ : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) : Fin mesh.nx → Fin mesh.nv → ℝ :=
  fun i j ↦ θ * modifiedMaxwellian mesh f i j + (1 - θ) * f i j

/-- Definitional unfolding of `modifiedCollisionStep`. -/
lemma modifiedCollisionStep_def (mesh : PhaseSpaceMesh) (θ : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) :
    modifiedCollisionStep mesh θ f =
      fun i j ↦ θ * modifiedMaxwellian mesh f i j + (1 - θ) * f i j := rfl

/-- **Exact cellwise mass conservation of the modified collision sub-step** for every $\theta$. -/
theorem modifiedCollisionStep_discreteMass {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) (hT : 0 < discreteTemperature mesh f i) :
    discreteMass mesh (modifiedCollisionStep mesh θ f) i = discreteMass mesh f i := by
  have hlin :
      discreteMass mesh (modifiedCollisionStep mesh θ f) i =
        θ * discreteMass mesh (modifiedMaxwellian mesh f) i +
          (1 - θ) * discreteMass mesh f i := by
    simp only [discreteMass_def, modifiedCollisionStep_def, mul_add, sum_add_distrib, ← mul_sum]
    ring
  rw [hlin, modifiedMaxwellian_discreteMass hnv hv f hρ hT]
  ring

/-- **Exact cellwise momentum conservation of the modified collision sub-step** for every
$\theta$. -/
theorem modifiedCollisionStep_discreteMomentum {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) (hT : 0 < discreteTemperature mesh f i) :
    discreteMomentum mesh (modifiedCollisionStep mesh θ f) i = discreteMomentum mesh f i := by
  have hsum_eq :
      (∑ j : Fin mesh.nv, mesh.vCenter j * modifiedCollisionStep mesh θ f i j) =
        θ * (∑ j : Fin mesh.nv, mesh.vCenter j * modifiedMaxwellian mesh f i j) +
          (1 - θ) * (∑ j : Fin mesh.nv, mesh.vCenter j * f i j) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [modifiedCollisionStep_def]
    ring
  have hlin :
      discreteMomentum mesh (modifiedCollisionStep mesh θ f) i =
        θ * discreteMomentum mesh (modifiedMaxwellian mesh f) i +
          (1 - θ) * discreteMomentum mesh f i := by
    rw [discreteMomentum_def, hsum_eq, discreteMomentum_def, discreteMomentum_def]
    ring
  rw [hlin, modifiedMaxwellian_discreteMomentum hnv hv f hρ hT]
  ring

/-- **Exact cellwise energy conservation of the modified collision sub-step** for every $\theta$. -/
theorem modifiedCollisionStep_discreteEnergy {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) (hT : 0 < discreteTemperature mesh f i) :
    discreteEnergy mesh (modifiedCollisionStep mesh θ f) i = discreteEnergy mesh f i := by
  have hsum_eq :
      (∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * modifiedCollisionStep mesh θ f i j) =
        θ * (∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * modifiedMaxwellian mesh f i j) +
          (1 - θ) * (∑ j : Fin mesh.nv, mesh.vCenter j ^ 2 * f i j) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [modifiedCollisionStep_def]
    ring
  have hlin :
      discreteEnergy mesh (modifiedCollisionStep mesh θ f) i =
        θ * discreteEnergy mesh (modifiedMaxwellian mesh f) i +
          (1 - θ) * discreteEnergy mesh f i := by
    rw [discreteEnergy_def, hsum_eq, discreteEnergy_def, discreteEnergy_def]
    ring
  rw [hlin, modifiedMaxwellian_discreteEnergy hnv hv f hρ hT]
  ring

/-- **Exact cellwise fluid velocity conservation of the modified collision sub-step**. -/
theorem modifiedCollisionStep_discreteVelocity {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) (hT : 0 < discreteTemperature mesh f i) :
    discreteVelocity mesh (modifiedCollisionStep mesh θ f) i = discreteVelocity mesh f i := by
  rw [discreteVelocity_def, modifiedCollisionStep_discreteMomentum hnv hv θ f hρ hT,
    modifiedCollisionStep_discreteMass hnv hv θ f hρ hT, ← discreteVelocity_def]

/-- **Exact cellwise temperature conservation of the modified collision sub-step**. -/
theorem modifiedCollisionStep_discreteTemperature {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) (hT : 0 < discreteTemperature mesh f i) :
    discreteTemperature mesh (modifiedCollisionStep mesh θ f) i = discreteTemperature mesh f i := by
  rw [discreteTemperature_def, modifiedCollisionStep_discreteEnergy hnv hv θ f hρ hT,
    modifiedCollisionStep_discreteMass hnv hv θ f hρ hT,
    modifiedCollisionStep_discreteVelocity hnv hv θ f hρ hT, ← discreteTemperature_def]

/-- **Exact total mass conservation of the modified collision sub-step**. -/
theorem modifiedCollisionStep_totalMass {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ)
    (hρ : ∀ i, discreteMass mesh f i ≠ 0) (hT : ∀ i, 0 < discreteTemperature mesh f i) :
    totalMass mesh (modifiedCollisionStep mesh θ f) = totalMass mesh f := by
  simp only [totalMass_def]
  exact sum_congr rfl fun i _ ↦ modifiedCollisionStep_discreteMass hnv hv θ f (hρ i) (hT i)

/-- **Exact total momentum conservation of the modified collision sub-step**. -/
theorem modifiedCollisionStep_totalMomentum {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ)
    (hρ : ∀ i, discreteMass mesh f i ≠ 0) (hT : ∀ i, 0 < discreteTemperature mesh f i) :
    totalMomentum mesh (modifiedCollisionStep mesh θ f) = totalMomentum mesh f := by
  simp only [totalMomentum_def]
  exact sum_congr rfl fun i _ ↦ modifiedCollisionStep_discreteMomentum hnv hv θ f (hρ i) (hT i)

/-- **Exact total energy conservation of the modified collision sub-step**. -/
theorem modifiedCollisionStep_totalEnergy {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh) (θ : ℝ)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ)
    (hρ : ∀ i, discreteMass mesh f i ≠ 0) (hT : ∀ i, 0 < discreteTemperature mesh f i) :
    totalEnergy mesh (modifiedCollisionStep mesh θ f) = totalEnergy mesh f := by
  simp only [totalEnergy_def]
  exact sum_congr rfl fun i _ ↦ modifiedCollisionStep_discreteEnergy hnv hv θ f (hρ i) (hT i)

/-- **Equilibrium fixed-point property**: $\widetilde{\mathcal{M}}$ has the exact same macroscopic
moments $(\rho_i, u_i, T_i)$ as $f$, so $\widetilde{\mathcal{M}}[\widetilde{\mathcal{M}}] =
\widetilde{\mathcal{M}}$. -/
theorem modifiedMaxwellian_idempotent {mesh : PhaseSpaceMesh}
    (hnv : 3 ≤ mesh.nv) (hv : mesh.vLow < mesh.vHigh)
    (f : Fin mesh.nx → Fin mesh.nv → ℝ) {i : Fin mesh.nx}
    (hρ : discreteMass mesh f i ≠ 0) (hT : 0 < discreteTemperature mesh f i)
    (j : Fin mesh.nv) :
    modifiedMaxwellian mesh (modifiedMaxwellian mesh f) i j = modifiedMaxwellian mesh f i j := by
  have hM_mass := modifiedMaxwellian_discreteMass hnv hv f hρ hT
  have hM_mom := modifiedMaxwellian_discreteMomentum hnv hv f hρ hT
  have hM_eng := modifiedMaxwellian_discreteEnergy hnv hv f hρ hT
  have hM_vel :
      discreteVelocity mesh (modifiedMaxwellian mesh f) i = discreteVelocity mesh f i := by
    rw [discreteVelocity_def, hM_mom, hM_mass, ← discreteVelocity_def]
  have hM_temp :
      discreteTemperature mesh (modifiedMaxwellian mesh f) i = discreteTemperature mesh f i := by
    rw [discreteTemperature_def, hM_eng, hM_mass, hM_vel, ← discreteTemperature_def]
  rw [modifiedMaxwellian_def, modifiedMaxwellian_def]
  dsimp only
  rw [discreteMaxwellian_def, discreteMaxwellian_def, hM_mass, hM_vel, hM_temp]

end ModifiedMaxwellian

end Papers.arxiv_2511_20664
