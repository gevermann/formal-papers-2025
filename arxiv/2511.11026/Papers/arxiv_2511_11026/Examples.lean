module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Bechihi, Aristotelis Kapnopoulos,
   "Region of Attraction Estimate Learning and Verification for Nonlinear Systems using
   Neural-Network-based Lyapunov Functions", arXiv:2511.11026 (v1),
   https://arxiv.org/abs/2511.11026. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11026.LossAndRoA
public import Papers.arxiv_2511_11026.OriginAndVerification

import PaperLib.Analysis.ODE.LocalStability
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Numerical Benchmark Systems: Quadratic Baselines, Van der Pol Oscillator, and Quartic Interaction

This module formalizes Section IV (Numerical examples) of Bechihi and Kapnopoulos
(`arXiv:2511.11026v1`) under standard Lean axioms on `EuclideanSpace ℝ (Fin n)` and
`EuclideanSpace ℝ (Fin 2)`:

1. **Quadratic Lyapunov baselines**: the general quadratic candidate
   `quadraticLyapunov P x = xᵀ P x` (used for the optimized quadratic Lyapunov baseline) and the
   standard linear-Lyapunov candidate `standardQuadraticLyapunov A x = xᵀ P₁ x` where
   `P₁ = lyapunovIdentityMatrix A` solves `Aᵀ P₁ + P₁ A = -I`, together with positive definiteness,
   Rayleigh bounds, equivalence with `neuralLyapunov` when `θ.W₂ = 0`, exact Fréchet and Lie
   derivatives, and sublevel compactness.
2. **Reverse-time Van der Pol oscillator**: the smooth 2D polynomial vector field
   `vanDerPolReverse`, uniqueness of the equilibrium at the origin, exact Jacobian matrix
   `vanDerPolLinearMatrix = !![0, -1; 1, -1]` at the origin, Hurwitz stability, local asymptotic
   stability, closed-form standard Lyapunov matrix
   `vanDerPolLyapunovMatrix = !![3 / 2, -1 / 2; -1 / 2, 1]`, and end-to-end neural-Lyapunov plus
   SMT region-of-attraction certification inside the paper's training domain `[-3, 3]²`.
3. **Quartic interaction system**: the smooth 2D degree-5 polynomial vector field
   `quarticInteraction`, its asymptotically stable equilibrium at the origin with Jacobian `-I` and
   standard Lyapunov matrix `(1 / 2) • I`, its three nonzero equilibria `quarticEqZeroOne = (0, 1)`,
   `quarticEqOneZero = (1, 0)`, and `quarticEqNegOneZero = (-1, 0)`, instability of each nonzero
   equilibrium (explicit eigenvalue `2 > 0` and non-Hurwitz Jacobian), exclusion of all three
   nonzero equilibria from `regionOfAttraction`, and end-to-end neural-Lyapunov plus SMT
   region-of-attraction certification inside `[-3 / 2, 3 / 2]²` excluding the unstable equilibria.

## Main declarations

* `Papers.arxiv_2511_11026.quadraticLyapunov`,
  `Papers.arxiv_2511_11026.quadraticLyapunov_pos_of_posDef`,
  `Papers.arxiv_2511_11026.contDiff_quadraticLyapunov`,
  `Papers.arxiv_2511_11026.neuralLyapunov_eq_quadraticLyapunov_of_W₂_eq_zero`,
  `Papers.arxiv_2511_11026.fderiv_quadraticLyapunov_apply`,
  `Papers.arxiv_2511_11026.lieDeriv_quadraticLyapunov`
* `Papers.arxiv_2511_11026.standardQuadraticLyapunov`,
  `Papers.arxiv_2511_11026.standardQuadraticLyapunov_pos_of_isHurwitzStable`,
  `Papers.arxiv_2511_11026.lieDeriv_standardQuadraticLyapunov_of_isHurwitzStable`
* `Papers.arxiv_2511_11026.vanDerPolReverse`,
  `Papers.arxiv_2511_11026.contDiff_vanDerPolReverse`,
  `Papers.arxiv_2511_11026.vanDerPolReverse_eq_zero_iff`,
  `Papers.arxiv_2511_11026.vanDerPolLinearMatrix`,
  `Papers.arxiv_2511_11026.jacobianMatrix_vanDerPolReverse_zero`,
  `Papers.arxiv_2511_11026.isHurwitzStable_jacobianMatrix_vanDerPolReverse_zero`,
  `Papers.arxiv_2511_11026.isAsymptoticallyStable_vanDerPolReverse`,
  `Papers.arxiv_2511_11026.vanDerPolLyapunovMatrix`,
  `Papers.arxiv_2511_11026.lyapunovIdentityMatrix_jacobianMatrix_vanDerPolReverse_zero`,
  `Papers.arxiv_2511_11026.vanDerPolReverse_certified_roa_exists`
* `Papers.arxiv_2511_11026.quarticInteraction`,
  `Papers.arxiv_2511_11026.contDiff_quarticInteraction`,
  `Papers.arxiv_2511_11026.quarticEqZeroOne`, `Papers.arxiv_2511_11026.quarticEqOneZero`,
  `Papers.arxiv_2511_11026.quarticEqNegOneZero`,
  `Papers.arxiv_2511_11026.jacobianMatrix_quarticInteraction_zero`,
  `Papers.arxiv_2511_11026.isHurwitzStable_jacobianMatrix_quarticInteraction_zero`,
  `Papers.arxiv_2511_11026.isAsymptoticallyStable_quarticInteraction`,
  `Papers.arxiv_2511_11026.lyapunovIdentityMatrix_jacobianMatrix_quarticInteraction_zero`,
  `Papers.arxiv_2511_11026.not_isHurwitzStable_jacobianMatrix_quarticEqZeroOne`,
  `Papers.arxiv_2511_11026.not_isHurwitzStable_jacobianMatrix_quarticEqOneZero`,
  `Papers.arxiv_2511_11026.not_isHurwitzStable_jacobianMatrix_quarticEqNegOneZero`,
  `Papers.arxiv_2511_11026.quarticEqZeroOne_not_mem_regionOfAttraction`,
  `Papers.arxiv_2511_11026.quarticEqOneZero_not_mem_regionOfAttraction`,
  `Papers.arxiv_2511_11026.quarticEqNegOneZero_not_mem_regionOfAttraction`,
  `Papers.arxiv_2511_11026.quarticInteraction_certified_roa_exists`

## Source correspondence

* Source file: `root.tex` (`arXiv:2511.11026v1`), Section IV
  (lines 377–407).
* Standard and optimized quadratic Lyapunov baselines (lines 380–381): `quadraticLyapunov`,
  `standardQuadraticLyapunov`, `neuralLyapunov_eq_quadraticLyapunov_of_W₂_eq_zero`,
  `lieDeriv_standardQuadraticLyapunov_of_isHurwitzStable`.
* Reverse-time Van der Pol oscillator (lines 383–393): `vanDerPolReverse`,
  `vanDerPolReverse_eq_zero_iff`, `vanDerPolLinearMatrix`, `vanDerPolLyapunovMatrix`,
  `isAsymptoticallyStable_vanDerPolReverse`, `vanDerPolReverse_certified_roa_exists`.
* Quartic interaction system (lines 395–407): `quarticInteraction`, `quarticEqZeroOne`,
  `quarticEqOneZero`, `quarticEqNegOneZero`, `isAsymptoticallyStable_quarticInteraction`,
  unstable equilibrium eigenvalue and RoA-exclusion theorems, and
  `quarticInteraction_certified_roa_exists`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2511_11026

/-! ### 1. Standard and Optimized Quadratic Lyapunov Functions -/

/-- Quadratic Lyapunov candidate $V(x) = x^\top P x$ on `EuclideanSpace ℝ (Fin n)`. -/
def quadraticLyapunov {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct x.ofLp (P *ᵥ x.ofLp)

/-- Definitional unfolding of `quadraticLyapunov`. -/
theorem quadraticLyapunov_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadraticLyapunov P x = dotProduct x.ofLp (P *ᵥ x.ofLp) := by rfl

/-- `quadraticLyapunov P` vanishes at the origin. -/
@[simp, grind =]
theorem quadraticLyapunov_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    quadraticLyapunov P 0 = 0 := by simp [quadraticLyapunov_def]

/-- `quadraticLyapunov P` is even (`quadraticLyapunov P (-x) = quadraticLyapunov P x`). -/
@[simp]
theorem quadraticLyapunov_neg {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadraticLyapunov P (-x) = quadraticLyapunov P x := by
  simp [quadraticLyapunov_def, Matrix.mulVec_neg, dotProduct_neg]

/-- Homogeneous scaling of `quadraticLyapunov`: `quadraticLyapunov P (c • x) = c ^ 2 * V(x)`. -/
theorem quadraticLyapunov_smul {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadraticLyapunov P (c • x) = c ^ 2 * quadraticLyapunov P x := by
  simp only [quadraticLyapunov_def, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]; ring

/-- Whenever `θ.W₂ = 0`, `neuralNet θ` vanishes identically. -/
theorem neuralNet_eq_zero_of_W₂_eq_zero {n N : ℕ} {θ : NeuralLyapunovParams n N}
    (hW₂ : θ.W₂ = 0) (x : EuclideanSpace ℝ (Fin n)) :
    neuralNet θ x = 0 := by simp [neuralNet_def, hW₂]

/-- Whenever the output weight matrix vanishes (`θ.W₂ = 0`), `neuralLyapunov θ P` reduces to
`quadraticLyapunov P`. -/
theorem neuralLyapunov_eq_quadraticLyapunov_of_W₂_eq_zero {n N : ℕ}
    {θ : NeuralLyapunovParams n N} (hW₂ : θ.W₂ = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    neuralLyapunov θ P x = quadraticLyapunov P x := by
  rw [neuralLyapunov_def, quadraticLyapunov_def, neuralNet_eq_zero_of_W₂_eq_zero hW₂ x,
    neuralNet_eq_zero_of_W₂_eq_zero hW₂ 0]; ring

/-- At zero network parameters `0 : NeuralLyapunovParams n N`, `neuralLyapunov 0 P` coincides with
`quadraticLyapunov P`. -/
@[simp]
theorem neuralLyapunov_zero_params_eq_quadraticLyapunov {n N : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    neuralLyapunov (0 : NeuralLyapunovParams n N) P x = quadraticLyapunov P x :=
  neuralLyapunov_eq_quadraticLyapunov_of_W₂_eq_zero NeuralLyapunovParams.zero_W₂ P x

/-- For any parameters `θ`, `quadraticLyapunov P x ≤ neuralLyapunov θ P x`. -/
theorem quadraticLyapunov_le_neuralLyapunov {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticLyapunov P x ≤ neuralLyapunov θ P x := by
  rw [neuralLyapunov_def, quadraticLyapunov_def]; exact le_add_of_nonneg_left (sq_nonneg _)

/-- For positive semidefinite `P`, `quadraticLyapunov P` is nonnegative everywhere. -/
theorem quadraticLyapunov_nonneg_of_posSemidef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadraticLyapunov P x := by
  rw [← neuralLyapunov_zero_params_eq_quadraticLyapunov (N := 1) P x]
  exact neuralLyapunov_nonneg_of_posSemidef 0 hP x

/-- For positive definite `P`, `quadraticLyapunov P x` is strictly positive for all `x ≠ 0`. -/
theorem quadraticLyapunov_pos_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < quadraticLyapunov P x := by
  rw [← neuralLyapunov_zero_params_eq_quadraticLyapunov (N := 1) P x]
  exact neuralLyapunov_pos_of_posDef 0 hP hx

/-- For positive definite `P`, `quadraticLyapunov P x = 0` if and only if `x = 0`. -/
theorem quadraticLyapunov_eq_zero_iff_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticLyapunov P x = 0 ↔ x = 0 := by
  rw [← neuralLyapunov_zero_params_eq_quadraticLyapunov (N := 1) P x]
  exact neuralLyapunov_eq_zero_iff_of_posDef 0 hP x

/-- Lower Rayleigh bound `λ_min(P) ‖x‖² ≤ quadraticLyapunov P x` for Hermitian `P`. -/
theorem minEigenvalue_mul_norm_sq_le_quadraticLyapunov {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    minEigenvalue P hP * ‖x‖ ^ 2 ≤ quadraticLyapunov P x :=
  minEigenvalue_mul_norm_sq_le_dotProduct_mulVec hP x

/-- Upper Rayleigh bound `quadraticLyapunov P x ≤ λ_max(P) ‖x‖²` for Hermitian `P`. -/
theorem quadraticLyapunov_le_maxEigenvalue_mul_norm_sq {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticLyapunov P x ≤ maxEigenvalue P hP * ‖x‖ ^ 2 :=
  dotProduct_mulVec_le_maxEigenvalue_mul_norm_sq hP x

/-- `quadraticLyapunov P` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_quadraticLyapunov {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (quadraticLyapunov P) := by
  rw [show quadraticLyapunov P = neuralLyapunov (0 : NeuralLyapunovParams n 1) P from
    funext fun x ↦ (neuralLyapunov_zero_params_eq_quadraticLyapunov P x).symm]
  exact contDiff_neuralLyapunov 0 P

/-- `quadraticLyapunov P` is Fréchet differentiable everywhere. -/
theorem differentiable_quadraticLyapunov {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ (quadraticLyapunov P) :=
  (contDiff_quadraticLyapunov P).differentiable (by simp)

/-- Directional evaluation of the Fréchet derivative of `quadraticLyapunov P` for symmetric `P`:
`fderiv ℝ (quadraticLyapunov P) x v = 2 * (x.ofLp ⬝ᵥ P *ᵥ v.ofLp)`. -/
theorem fderiv_quadraticLyapunov_apply {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (quadraticLyapunov P) x v = 2 * (x.ofLp ⬝ᵥ P *ᵥ v.ofLp) := by
  rw [show quadraticLyapunov P = neuralLyapunov (0 : NeuralLyapunovParams n 1) P from
    funext fun y ↦ (neuralLyapunov_zero_params_eq_quadraticLyapunov P y).symm,
    fderiv_neuralLyapunov_apply 0 hP x v]; simp [neuralNet_def]

/-- Orbital (Lie) derivative of `quadraticLyapunov P` along `f` for symmetric `P`:
`lieDeriv (quadraticLyapunov P) f x = 2 * (x.ofLp ⬝ᵥ P *ᵥ (f x).ofLp)`. -/
theorem lieDeriv_quadraticLyapunov {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv (quadraticLyapunov P) f x = 2 * (x.ofLp ⬝ᵥ P *ᵥ (f x).ofLp) := by
  rw [lieDeriv_apply, fderiv_quadraticLyapunov_apply hP x (f x)]

/-- Every sublevel set `{x | quadraticLyapunov P x ≤ c}` is compact when `P` is positive definite.
-/
theorem isCompact_sublevel_quadraticLyapunov {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (c : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | quadraticLyapunov P x ≤ c} := by
  simp_rw [← neuralLyapunov_zero_params_eq_quadraticLyapunov (N := 1) P]
  exact isCompact_sublevel_neuralLyapunov 0 hP c

/-- Standard quadratic Lyapunov function $V(x) = x^\top P_1 x$ associated with a linearization
matrix `A`, where `P₁ = lyapunovIdentityMatrix A` solves `Aᵀ P₁ + P₁ A = -I`. -/
noncomputable def standardQuadraticLyapunov {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  quadraticLyapunov (lyapunovIdentityMatrix A) x

/-- Definitional unfolding of `standardQuadraticLyapunov`. -/
theorem standardQuadraticLyapunov_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    standardQuadraticLyapunov A x = quadraticLyapunov (lyapunovIdentityMatrix A) x := by rfl

/-- `standardQuadraticLyapunov A` vanishes at the origin. -/
@[simp, grind =]
theorem standardQuadraticLyapunov_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    standardQuadraticLyapunov A 0 = 0 :=
  quadraticLyapunov_zero (lyapunovIdentityMatrix A)

/-- When `A` is Hurwitz stable, `standardQuadraticLyapunov A` is nonnegative everywhere. -/
theorem standardQuadraticLyapunov_nonneg_of_isHurwitzStable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHurwitzStable) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ standardQuadraticLyapunov A x :=
  quadraticLyapunov_nonneg_of_posSemidef (lyapunovIdentityMatrix_posDef hA).posSemidef x

/-- When `A` is Hurwitz stable, `standardQuadraticLyapunov A x > 0` for all `x ≠ 0`. -/
theorem standardQuadraticLyapunov_pos_of_isHurwitzStable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHurwitzStable)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < standardQuadraticLyapunov A x :=
  quadraticLyapunov_pos_of_posDef (lyapunovIdentityMatrix_posDef hA) hx

/-- When `A` is Hurwitz stable, `standardQuadraticLyapunov A x = 0 ↔ x = 0`. -/
theorem standardQuadraticLyapunov_eq_zero_iff_of_isHurwitzStable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHurwitzStable) (x : EuclideanSpace ℝ (Fin n)) :
    standardQuadraticLyapunov A x = 0 ↔ x = 0 :=
  quadraticLyapunov_eq_zero_iff_of_posDef (lyapunovIdentityMatrix_posDef hA) x

/-- `standardQuadraticLyapunov A` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_standardQuadraticLyapunov {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (standardQuadraticLyapunov A) :=
  contDiff_quadraticLyapunov (lyapunovIdentityMatrix A)

/-- Directional evaluation of the Fréchet derivative of `standardQuadraticLyapunov A`. -/
theorem fderiv_standardQuadraticLyapunov_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (standardQuadraticLyapunov A) x v =
      2 * (x.ofLp ⬝ᵥ lyapunovIdentityMatrix A *ᵥ v.ofLp) :=
  fderiv_quadraticLyapunov_apply (lyapunovIdentityMatrix_isSymm A) x v

/-- Orbital derivative of `standardQuadraticLyapunov A` along a vector field `f`. -/
theorem lieDeriv_standardQuadraticLyapunov {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv (standardQuadraticLyapunov A) f x =
      2 * (x.ofLp ⬝ᵥ lyapunovIdentityMatrix A *ᵥ (f x).ofLp) :=
  lieDeriv_quadraticLyapunov (lyapunovIdentityMatrix_isSymm A) f x

/-- Exact decomposition of the Lie derivative of `standardQuadraticLyapunov (jacobianMatrix f 0)`
along $f(x) = A x + g(x)$ when $A = \frac{\partial f}{\partial x}(0)$ is Hurwitz stable:
$\dot{V}_1(x) = -\|x\|^2 + 2 x^\top P_1 g(x)$. -/
theorem lieDeriv_standardQuadraticLyapunov_of_isHurwitzStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hA : (jacobianMatrix f 0).IsHurwitzStable) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv (standardQuadraticLyapunov (jacobianMatrix f 0)) f x =
      -‖x‖ ^ 2 +
        2 * (x.ofLp ⬝ᵥ lyapunovIdentityMatrix (jacobianMatrix f 0) *ᵥ
          (nonlinearRemainder f x).ofLp) := by
  let A := jacobianMatrix f 0
  let P₁ := lyapunovIdentityMatrix A
  have hP₁_symm : P₁.IsSymm := lyapunovIdentityMatrix_isSymm A
  have hLyap : Aᵀ * P₁ + P₁ * A = -1 := transpose_mul_lyapunovIdentityMatrix_add hA
  have hPθ : constructedPMatrix (0 : NeuralLyapunovParams n 1) P₁ 1 = P₁ := by
    simp [constructedPMatrix_def, neuralLinearMatrix_def]
  have hV : standardQuadraticLyapunov A =
      neuralLyapunov (0 : NeuralLyapunovParams n 1)
        (constructedPMatrix (0 : NeuralLyapunovParams n 1) P₁ 1) := by
    ext y; rw [hPθ, standardQuadraticLyapunov_def,
      neuralLyapunov_zero_params_eq_quadraticLyapunov (N := 1)]
  rw [hV, lieDeriv_neuralLyapunov_constructedPMatrix_eq,
    lyapunovRemainderRho_eq 0 hP₁_symm 1 hLyap x]
  simp [P₁, A, neuralLinearMatrix_def, neuralRemainderR_def, neuralNet_def]

/-! ### 2. Two-Dimensional Calculus and Certified Sublevel Helpers -/

/-- Smoothness (`ContDiff ℝ ⊤`) of a 2D vector field defined via `WithLp.toLp 2 ![f₀ x, f₁ x]`
from smooth scalar component functions `f₀` and `f₁`. -/
private lemma contDiff_fin2_of_coords
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ x, f x = WithLp.toLp 2 ![f₀ x, f₁ x])
    (hf₀ : ContDiff ℝ ⊤ f₀) (hf₁ : ContDiff ℝ ⊤ f₁) :
    ContDiff ℝ ⊤ f := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hrepr : f = fun x ↦ f₀ x • e₀ + f₁ x • e₁ := by
    ext x i; fin_cases i
    · simp [hf, e₀, e₁]
    · simp [hf, e₀, e₁]
  rw [hrepr]; exact (hf₀.smul contDiff_const).add (hf₁.smul contDiff_const)

/-- Exact Fréchet derivative and Jacobian matrix of a 2D vector field `f` whose coordinate
functions `f₀` and `f₁` have partial derivatives `(d₀₀, d₀₁)` and `(d₁₀, d₁₁)` at `x`. -/
private lemma hasFDerivAt_and_jacobianMatrix_fin2
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {d₀₀ d₀₁ d₁₀ d₁₁ : ℝ}
    (hf : ∀ y, f y = WithLp.toLp 2 ![f₀ y, f₁ y])
    (hf₀ : HasFDerivAt f₀
      (d₀₀ • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
       d₀₁ • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x)
    (hf₁ : HasFDerivAt f₁
      (d₁₀ • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
       d₁₁ • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x) :
    HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) !![d₀₀, d₀₁; d₁₀, d₁₁]) x ∧
      jacobianMatrix f x = !![d₀₀, d₀₁; d₁₀, d₁₁] := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hrepr : f = fun y ↦ f₀ y • e₀ + f₁ y • e₁ := by
    ext y i; fin_cases i
    · simp [hf, e₀, e₁]
    · simp [hf, e₀, e₁]
  have hfd : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) !![d₀₀, d₀₁; d₁₀, d₁₁]) x := by
    rw [hrepr]; refine ((hf₀.smul_const e₀).add (hf₁.smul_const e₁)).congr_fderiv ?_
    ext v i; fin_cases i
    · simp [e₀, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [e₀, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hfd, ?_⟩
  rw [jacobianMatrix_def, hfd.fderiv]
  exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm_apply_apply _

/-- Any nonzero equilibrium point `x_e ≠ 0` (`f x_e = 0`) is excluded from
`regionOfAttraction f D t₀`, because the constant solution `fun _ ↦ x_e` stays at `x_e ≠ 0`. -/
theorem not_mem_regionOfAttraction_of_eq_zero_of_ne_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x_e : EuclideanSpace ℝ (Fin n)}
    (heq : f x_e = 0) (hne : x_e ≠ 0) (t₀ : ℝ) :
    x_e ∉ regionOfAttraction f D t₀ := fun hmem ↦
  hne (tendsto_nhds_unique tendsto_const_nhds
    (hmem.2.2 (fun _ ↦ x_e) (isSolutionFrom_const_of_eq_zero hmem.1 heq)))

/-- General 2D neural-Lyapunov plus SMT certification helper: for any smooth 2D system `f` with
`f 0 = 0` and Hurwitz linearization at the origin, the nontrivial `tanh` network
`θ = { W₁ := 1, b₁ := 0, W₂ := Matrix.of fun _ _ ↦ 1 }` and constructed matrix `P_θ` admit a
certified level `c > 0` whose sublevel set is compact, positively invariant, contained in the
coordinate box `[a, b]²` (for any `a ≤ -1 / 2` and `1 / 2 ≤ b`), and contained in
`regionOfAttraction f Set.univ 0`. -/
private lemma exists_certified_roa_in_box_fin2
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf_cd : ContDiff ℝ ⊤ f) (hf0 : f 0 = 0)
    (hHurwitz : (jacobianMatrix f 0).IsHurwitzStable)
    {a b : ℝ} (ha : a ≤ -1 / 2) (hb : (1 / 2 : ℝ) ≤ b) :
    let θ : NeuralLyapunovParams 2 2 := { W₁ := 1, b₁ := 0, W₂ := Matrix.of fun _ _ ↦ 1 }
    ∃ P_θ : Matrix (Fin 2) (Fin 2) ℝ, P_θ.PosDef ∧ ∃ c > 0,
      IsCompact (sublevelSet Set.univ (neuralLyapunov θ P_θ) c) ∧
      IsPositivelyInvariant f Set.univ (sublevelSet Set.univ (neuralLyapunov θ P_θ) c) ∧
      sublevelSet Set.univ (neuralLyapunov θ P_θ) c ⊆
        {x | ∀ i : Fin 2, x i ∈ Set.Icc a b} ∧
      sublevelSet Set.univ (neuralLyapunov θ P_θ) c ⊆
        regionOfAttraction f Set.univ 0 := by
  intro θ
  have hW₁ : θ.W₁ ≠ 0 := fun h0 ↦ by
    have h11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := congrFun (congrFun h0 0) 0
    norm_num at h11
  have hW₂ : θ.W₂ ≠ 0 := fun h0 ↦ by simpa [θ] using congrFun (congrFun h0 0) 0
  let P₁ := lyapunovIdentityMatrix (jacobianMatrix f 0)
  let hP₁ := (lyapunovIdentityMatrix_posDef hHurwitz).isHermitian
  let P_θ := constructedPMatrix θ P₁ ((2 : ℝ) * alphaUnderline θ P₁ hP₁)
  let ε := originDecayRadius θ P₁ hP₁ 2 1 (ballJacobianBound f 1) (ballHessianBound f 1)
  have hε_pos : 0 < ε :=
    (strict_decay_on_origin_ball isOpen_univ ((hf_cd.of_le le_top).contDiffOn) hf0 hHurwitz
      zero_lt_one (Set.subset_univ _) hW₁ hW₂ one_lt_two).1.1
  have hε_le_one : ε ≤ 1 := by dsimp [ε]; rw [originDecayRadius_def]; exact min_le_left 1 _
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {0}
  have h0_pruned : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      pruneGridByVerification S (neuralLyapunov θ P_θ) f ε ε := by
    rw [mem_pruneGridByVerification_iff]
    refine ⟨Finset.mem_singleton_self 0, fun x_i hx_i _ ⟨y, hy_cube, hy_viol⟩ ↦ ?_⟩
    rw [Finset.mem_singleton.mp hx_i] at hy_cube
    have hcoord := (mem_linftyHypercube_iff_forall hε_pos.le).mp hy_cube
    have hy_sq : ‖y‖ ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ‖y.ofLp 0‖ ^ 2 ≤ (ε / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hcoord 0) 2
      have h1 : ‖y.ofLp 1‖ ^ 2 ≤ (ε / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hcoord 1) 2
      linarith [sq_pos_of_pos hε_pos]
    exact not_le_of_gt (lt_of_pow_lt_pow_left₀ 2 hε_pos.le hy_sq)
      (violationFormula_iff.mp hy_viol).1
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior
      (⋃ x_i ∈ pruneGridByVerification S (neuralLyapunov θ P_θ) f ε ε, linftyHypercube x_i ε) := by
    refine mem_interior.mpr ⟨Metric.ball 0 (ε / 2), fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos hε_pos)⟩
    refine Set.mem_iUnion₂.mpr ⟨0, h0_pruned, (mem_linftyHypercube_iff_forall hε_pos.le).mpr
      fun k ↦ ?_⟩
    have hy_norm : ‖y‖ < ε / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hk : |y k| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y k
    simpa using hk.trans hy_norm.le
  obtain ⟨_, hPθ_pd, c, hc_pos, hsub_c, hcomp, hinv, hroa⟩ :=
    certified_origin_and_smt_roa_neuralLyapunov isOpen_univ ((hf_cd.of_le le_top).contDiffOn) hf0
      hHurwitz zero_lt_one (Set.subset_univ _) hW₁ hW₂ one_lt_two (Set.subset_univ _) h0_int 0
  refine ⟨P_θ, hPθ_pd, c, hc_pos, hcomp, hinv, fun x hx i ↦ ?_, hroa⟩
  obtain ⟨x_i, hx_i, hx_cube⟩ := Set.mem_iUnion₂.mp (hsub_c hx)
  have hx_i_zero : x_i = 0 :=
    Finset.mem_singleton.mp (pruneGridByVerification_subset S _ f ε ε hx_i)
  rw [hx_i_zero] at hx_cube
  have habs : |x i| ≤ ε / 2 := by
    simpa using (mem_linftyHypercube_iff_forall hε_pos.le).mp hx_cube i
  have hbounds := abs_le.mp (habs.trans (by linarith : ε / 2 ≤ 1 / 2))
  exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩

/-! ### 3. Reverse-Time Van der Pol Oscillator (Subsection IV-A.1) -/

/-- Reverse-time Van der Pol oscillator vector field on `EuclideanSpace ℝ (Fin 2)`:
$\dot{x}_1 = -x_2$, $\dot{x}_2 = x_1 + (x_1^2 - 1) x_2$. -/
def vanDerPolReverse (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 1, x 0 + ((x 0) ^ 2 - 1) * x 1]

/-- Definitional unfolding of `vanDerPolReverse`. -/
theorem vanDerPolReverse_def (x : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolReverse x = WithLp.toLp 2 ![-x 1, x 0 + ((x 0) ^ 2 - 1) * x 1] := by rfl

/-- First coordinate of `vanDerPolReverse`: `(vanDerPolReverse x) 0 = -x 1`. -/
@[simp, grind =]
theorem vanDerPolReverse_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (vanDerPolReverse x) 0 = -x 1 := by rfl

/-- Second coordinate of `vanDerPolReverse`:
`(vanDerPolReverse x) 1 = x 0 + ((x 0) ^ 2 - 1) * x 1`. -/
@[simp, grind =]
theorem vanDerPolReverse_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (vanDerPolReverse x) 1 = x 0 + ((x 0) ^ 2 - 1) * x 1 := by rfl

/-- `vanDerPolReverse` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_vanDerPolReverse : ContDiff ℝ ⊤ vanDerPolReverse := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  exact contDiff_fin2_of_coords (fun _ ↦ rfl) p₁.contDiff.neg
    (p₀.contDiff.add (((p₀.contDiff.pow 2).sub contDiff_const).mul p₁.contDiff))

/-- `vanDerPolReverse` is Fréchet differentiable everywhere. -/
theorem differentiable_vanDerPolReverse : Differentiable ℝ vanDerPolReverse :=
  contDiff_vanDerPolReverse.differentiable (by simp)

/-- `vanDerPolReverse` is locally Lipschitz on every domain `D`. -/
theorem locallyLipschitzOn_vanDerPolReverse (D : Set (EuclideanSpace ℝ (Fin 2))) :
    LocallyLipschitzOn D vanDerPolReverse :=
  ((contDiff_vanDerPolReverse.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).locallyLipschitz
    ).locallyLipschitzOn.mono (Set.subset_univ D)

/-- The origin is an equilibrium point of `vanDerPolReverse`. -/
@[simp, grind =]
theorem vanDerPolReverse_zero : vanDerPolReverse 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- The origin `(0, 0)` is the unique equilibrium point of `vanDerPolReverse`. -/
theorem vanDerPolReverse_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolReverse x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : (vanDerPolReverse x) 0 = 0 := by rw [h]; rfl
    have h1 : (vanDerPolReverse x) 1 = 0 := by rw [h]; rfl
    rw [vanDerPolReverse_apply_zero, neg_eq_zero] at h0
    rw [vanDerPolReverse_apply_one, h0, mul_zero, add_zero] at h1
    ext i; fin_cases i
    · exact h1
    · exact h0
  · rintro rfl; exact vanDerPolReverse_zero

/-- Linearized Jacobian matrix $A = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$ of
`vanDerPolReverse` at the origin. -/
def vanDerPolLinearMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, -1]

/-- Definitional unfolding of `vanDerPolLinearMatrix`. -/
theorem vanDerPolLinearMatrix_def : vanDerPolLinearMatrix = !![0, -1; 1, -1] := by rfl

/-- Exact Fréchet derivative and Jacobian matrix of `vanDerPolReverse` at any state `x`. -/
theorem hasFDerivAt_and_jacobianMatrix_vanDerPolReverse (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt vanDerPolReverse
      (Matrix.toEuclideanCLM (𝕜 := ℝ) !![0, -1; 1 + 2 * x 0 * x 1, (x 0) ^ 2 - 1]) x ∧
    jacobianMatrix vanDerPolReverse x = !![0, -1; 1 + 2 * x 0 * x 1, (x 0) ^ 2 - 1] := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp₀ : HasFDerivAt p₀ p₀ x := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt p₁ p₁ x := p₁.hasFDerivAt
  have hf₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1)
      ((0 : ℝ) • p₀ + (-1 : ℝ) • p₁) x :=
    hp₁.neg.congr_fderiv (by ext v; simp [p₀, p₁])
  have hf₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + ((y 0) ^ 2 - 1) * y 1)
      ((1 + 2 * x 0 * x 1) • p₀ + ((x 0) ^ 2 - 1) • p₁) x :=
    (hp₀.add (((hp₀.pow 2).sub (hasFDerivAt_const (1 : ℝ) x)).mul hp₁)).congr_fderiv
      (by ext v; simp [p₀, p₁]; ring)
  exact hasFDerivAt_and_jacobianMatrix_fin2 (fun _ ↦ rfl) hf₀ hf₁

/-- Exact Jacobian matrix of `vanDerPolReverse` at any state `x`:
$\frac{\partial f}{\partial x}(x) =
\begin{pmatrix} 0 & -1 \\ 1 + 2 x_1 x_2 & x_1^2 - 1 \end{pmatrix}$. -/
theorem jacobianMatrix_vanDerPolReverse (x : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix vanDerPolReverse x = !![0, -1; 1 + 2 * x 0 * x 1, (x 0) ^ 2 - 1] :=
  (hasFDerivAt_and_jacobianMatrix_vanDerPolReverse x).2

/-- At the origin, `jacobianMatrix vanDerPolReverse 0` equals `vanDerPolLinearMatrix`. -/
@[simp]
theorem jacobianMatrix_vanDerPolReverse_zero :
    jacobianMatrix vanDerPolReverse 0 = vanDerPolLinearMatrix := by
  rw [jacobianMatrix_vanDerPolReverse 0, vanDerPolLinearMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Characteristic polynomial of `vanDerPolLinearMatrix` over `ℂ`:
$\det(\mu I - A) = \mu (\mu + 1) + 1 = \mu^2 + \mu + 1$. -/
theorem charpoly_vanDerPolLinearMatrix :
    (vanDerPolLinearMatrix.map (algebraMap ℝ ℂ)).charpoly =
      Polynomial.X * (Polynomial.X + 1) + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  ext k; simp [vanDerPolLinearMatrix, Matrix.charmatrix, Matrix.diagonal]

/-- `vanDerPolLinearMatrix` is Hurwitz stable (its eigenvalues
$-\frac{1}{2} \pm i\frac{\sqrt{3}}{2}$ have real part $-\frac{1}{2} < 0$). -/
theorem isHurwitzStable_vanDerPolLinearMatrix : vanDerPolLinearMatrix.IsHurwitzStable := by
  rw [isHurwitzStable_iff_charpoly_roots_re_neg, charpoly_vanDerPolLinearMatrix]
  intro μ hμ
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one] at hμ
  have hre : μ.re * (μ.re + 1) - μ.im * μ.im + 1 = 0 := by
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hμ
  have him : μ.re * μ.im + μ.im * (μ.re + 1) = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hμ
  have hcomb : (2 * μ.re + 1) ^ 2 * ((μ.re + 1 / 2) ^ 2 + 3 / 4) = 0 := by
    linear_combination (2 * μ.re + 1) ^ 2 * hre + (μ.re * μ.im + μ.im * (μ.re + 1)) * him
  have hpos : 0 < (μ.re + 1 / 2) ^ 2 + 3 / 4 := by positivity
  have hsq_zero : (2 * μ.re + 1) ^ 2 = 0 := (mul_eq_zero.mp hcomb).resolve_right hpos.ne'
  nlinarith

/-- The Jacobian matrix `jacobianMatrix vanDerPolReverse 0` at the origin is Hurwitz stable. -/
theorem isHurwitzStable_jacobianMatrix_vanDerPolReverse_zero :
    (jacobianMatrix vanDerPolReverse 0).IsHurwitzStable := by
  rw [jacobianMatrix_vanDerPolReverse_zero]; exact isHurwitzStable_vanDerPolLinearMatrix

/-- The origin is locally asymptotically stable for `vanDerPolReverse` on `Set.univ`. -/
theorem isAsymptoticallyStable_vanDerPolReverse :
    IsAsymptoticallyStable vanDerPolReverse Set.univ 0 :=
  lyapunov_indirect_method isOpen_univ (Set.mem_univ 0)
    (locallyLipschitzOn_vanDerPolReverse Set.univ) vanDerPolReverse_zero
    (differentiable_vanDerPolReverse 0) isHurwitzStable_jacobianMatrix_vanDerPolReverse_zero

/-- Closed-form continuous Lyapunov matrix
$P_1 = \begin{pmatrix} 3/2 & -1/2 \\ -1/2 & 1 \end{pmatrix}$ solving
$A^\top P_1 + P_1 A = -I$ for `vanDerPolLinearMatrix`. -/
noncomputable def vanDerPolLyapunovMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3 / 2, -1 / 2; -1 / 2, 1]

/-- Definitional unfolding of `vanDerPolLyapunovMatrix`. -/
theorem vanDerPolLyapunovMatrix_def :
    vanDerPolLyapunovMatrix = !![3 / 2, -1 / 2; -1 / 2, 1] := by rfl

/-- `vanDerPolLyapunovMatrix` is symmetric. -/
theorem vanDerPolLyapunovMatrix_isSymm : vanDerPolLyapunovMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vanDerPolLyapunovMatrix]

/-- `vanDerPolLyapunovMatrix` solves the continuous Lyapunov equation
$A^\top P_1 + P_1 A = -I$ for $A = \mathrm{vanDerPolLinearMatrix}$. -/
theorem vanDerPolLinearMatrix_transpose_mul_add :
    vanDerPolLinearMatrixᵀ * vanDerPolLyapunovMatrix +
      vanDerPolLyapunovMatrix * vanDerPolLinearMatrix = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [vanDerPolLinearMatrix, vanDerPolLyapunovMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- `lyapunovIdentityMatrix vanDerPolLinearMatrix` equals `vanDerPolLyapunovMatrix`. -/
theorem lyapunovIdentityMatrix_vanDerPolLinearMatrix :
    lyapunovIdentityMatrix vanDerPolLinearMatrix = vanDerPolLyapunovMatrix :=
  (eq_lyapunovIdentityMatrix_of_lyapunov_eq isHurwitzStable_vanDerPolLinearMatrix
    vanDerPolLinearMatrix_transpose_mul_add).symm

/-- `lyapunovIdentityMatrix (jacobianMatrix vanDerPolReverse 0)` equals
`vanDerPolLyapunovMatrix`. -/
theorem lyapunovIdentityMatrix_jacobianMatrix_vanDerPolReverse_zero :
    lyapunovIdentityMatrix (jacobianMatrix vanDerPolReverse 0) = vanDerPolLyapunovMatrix := by
  rw [jacobianMatrix_vanDerPolReverse_zero, lyapunovIdentityMatrix_vanDerPolLinearMatrix]

/-- `vanDerPolLyapunovMatrix` is positive definite. -/
theorem vanDerPolLyapunovMatrix_posDef : vanDerPolLyapunovMatrix.PosDef := by
  rw [← lyapunovIdentityMatrix_vanDerPolLinearMatrix]
  exact lyapunovIdentityMatrix_posDef isHurwitzStable_vanDerPolLinearMatrix

/-- Explicit quadratic form of the standard quadratic Lyapunov function for `vanDerPolReverse`:
$V_1(x) = \frac{3}{2} x_1^2 - x_1 x_2 + x_2^2$. -/
theorem standardQuadraticLyapunov_vanDerPolReverse_eq (x : EuclideanSpace ℝ (Fin 2)) :
    standardQuadraticLyapunov (jacobianMatrix vanDerPolReverse 0) x =
      (3 / 2 : ℝ) * (x 0) ^ 2 - x 0 * x 1 + (x 1) ^ 2 := by
  rw [standardQuadraticLyapunov_def, lyapunovIdentityMatrix_jacobianMatrix_vanDerPolReverse_zero,
    quadraticLyapunov_def]
  simp [vanDerPolLyapunovMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Exact Lie derivative of the standard quadratic Lyapunov function along `vanDerPolReverse`:
$\dot{V}_1(x) = -\|x\|^2 + (2 x_2 - x_1) x_1^2 x_2$. -/
theorem lieDeriv_standardQuadraticLyapunov_vanDerPolReverse_eq (x : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv (standardQuadraticLyapunov (jacobianMatrix vanDerPolReverse 0)) vanDerPolReverse x =
      -‖x‖ ^ 2 + (2 * x 1 - x 0) * (x 0) ^ 2 * x 1 := by
  rw [lieDeriv_standardQuadraticLyapunov,
    lyapunovIdentityMatrix_jacobianMatrix_vanDerPolReverse_zero, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp [vanDerPolLyapunovMatrix, vanDerPolReverse, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **End-to-end neural-Lyapunov and SMT region-of-attraction certification for the reverse-time
Van der Pol oscillator**: for the nontrivial `tanh` network
`θ = { W₁ := 1, b₁ := 0, W₂ := Matrix.of fun _ _ ↦ 1 }`, there exist a positive-definite quadratic
matrix `P_θ` and level `c > 0` such that `sublevelSet Set.univ (neuralLyapunov θ P_θ) c` is compact,
positively invariant under `vanDerPolReverse`, contained in the paper's box domain
`[-3, 3] × [-3, 3]`, and certified inside `regionOfAttraction vanDerPolReverse Set.univ 0`. -/
theorem vanDerPolReverse_certified_roa_exists :
    let θ : NeuralLyapunovParams 2 2 := { W₁ := 1, b₁ := 0, W₂ := Matrix.of fun _ _ ↦ 1 }
    ∃ P_θ : Matrix (Fin 2) (Fin 2) ℝ, P_θ.PosDef ∧ ∃ c > 0,
      IsCompact (sublevelSet Set.univ (neuralLyapunov θ P_θ) c) ∧
      IsPositivelyInvariant vanDerPolReverse Set.univ
        (sublevelSet Set.univ (neuralLyapunov θ P_θ) c) ∧
      sublevelSet Set.univ (neuralLyapunov θ P_θ) c ⊆
        {x | ∀ i : Fin 2, x i ∈ Set.Icc (-3 : ℝ) 3} ∧
      sublevelSet Set.univ (neuralLyapunov θ P_θ) c ⊆
        regionOfAttraction vanDerPolReverse Set.univ 0 :=
  exists_certified_roa_in_box_fin2 contDiff_vanDerPolReverse vanDerPolReverse_zero
    isHurwitzStable_jacobianMatrix_vanDerPolReverse_zero (by norm_num) (by norm_num)

/-! ### 4. Quartic Interaction System (Subsection IV-A.2) -/

/-- Quartic interaction system vector field on `EuclideanSpace ℝ (Fin 2)`:
$\dot{x}_1 = -x_1 (1 - x_1^2 - 2 x_2 + x_2^4)$,
$\dot{x}_2 = -x_2 (1 - x_1^4 - x_2^2)$. -/
def quarticInteraction (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-x 0 * (1 - (x 0) ^ 2 - 2 * x 1 + (x 1) ^ 4), -x 1 * (1 - (x 0) ^ 4 - (x 1) ^ 2)]

/-- Definitional unfolding of `quarticInteraction`. -/
theorem quarticInteraction_def (x : EuclideanSpace ℝ (Fin 2)) :
    quarticInteraction x =
      WithLp.toLp 2
        ![-x 0 * (1 - (x 0) ^ 2 - 2 * x 1 + (x 1) ^ 4),
          -x 1 * (1 - (x 0) ^ 4 - (x 1) ^ 2)] := by rfl

/-- First coordinate of `quarticInteraction`. -/
@[simp, grind =]
theorem quarticInteraction_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (quarticInteraction x) 0 = -x 0 * (1 - (x 0) ^ 2 - 2 * x 1 + (x 1) ^ 4) := by rfl

/-- Second coordinate of `quarticInteraction`. -/
@[simp, grind =]
theorem quarticInteraction_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (quarticInteraction x) 1 = -x 1 * (1 - (x 0) ^ 4 - (x 1) ^ 2) := by rfl

/-- `quarticInteraction` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_quarticInteraction : ContDiff ℝ ⊤ quarticInteraction := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  refine contDiff_fin2_of_coords (fun _ ↦ rfl) ?_ ?_
  · exact p₀.contDiff.neg.mul (((contDiff_const.sub (p₀.contDiff.pow 2)).sub
      (contDiff_const.mul p₁.contDiff)).add (p₁.contDiff.pow 4))
  · exact p₁.contDiff.neg.mul ((contDiff_const.sub (p₀.contDiff.pow 4)).sub (p₁.contDiff.pow 2))

/-- `quarticInteraction` is Fréchet differentiable everywhere. -/
theorem differentiable_quarticInteraction : Differentiable ℝ quarticInteraction :=
  contDiff_quarticInteraction.differentiable (by simp)

/-- `quarticInteraction` is locally Lipschitz on every domain `D`. -/
theorem locallyLipschitzOn_quarticInteraction (D : Set (EuclideanSpace ℝ (Fin 2))) :
    LocallyLipschitzOn D quarticInteraction :=
  ((contDiff_quarticInteraction.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).locallyLipschitz
    ).locallyLipschitzOn.mono (Set.subset_univ D)

/-- The origin `(0, 0)` is an equilibrium point of `quarticInteraction`. -/
@[simp, grind =]
theorem quarticInteraction_zero : quarticInteraction 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Unstable equilibrium point $(0, 1)$ of `quarticInteraction`. -/
def quarticEqZeroOne : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Definitional unfolding of `quarticEqZeroOne`. -/
theorem quarticEqZeroOne_def : quarticEqZeroOne = WithLp.toLp 2 ![0, 1] := by rfl

/-- First coordinate of `quarticEqZeroOne`. -/
@[simp, grind =]
theorem quarticEqZeroOne_apply_zero : quarticEqZeroOne 0 = 0 := by rfl

/-- Second coordinate of `quarticEqZeroOne`. -/
@[simp, grind =]
theorem quarticEqZeroOne_apply_one : quarticEqZeroOne 1 = 1 := by rfl

/-- `quarticEqZeroOne` is nonzero. -/
theorem quarticEqZeroOne_ne_zero : quarticEqZeroOne ≠ 0 := fun h ↦ by
  have h1 : quarticEqZeroOne 1 = 0 := by rw [h]; rfl
  norm_num at h1

/-- `quarticEqZeroOne = (0, 1)` is an equilibrium point of `quarticInteraction`. -/
@[simp, grind =]
theorem quarticInteraction_quarticEqZeroOne : quarticInteraction quarticEqZeroOne = 0 := by
  ext i; fin_cases i <;> simp

/-- Unstable equilibrium point $(1, 0)$ of `quarticInteraction`. -/
def quarticEqOneZero : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Definitional unfolding of `quarticEqOneZero`. -/
theorem quarticEqOneZero_def : quarticEqOneZero = WithLp.toLp 2 ![1, 0] := by rfl

/-- First coordinate of `quarticEqOneZero`. -/
@[simp, grind =]
theorem quarticEqOneZero_apply_zero : quarticEqOneZero 0 = 1 := by rfl

/-- Second coordinate of `quarticEqOneZero`. -/
@[simp, grind =]
theorem quarticEqOneZero_apply_one : quarticEqOneZero 1 = 0 := by rfl

/-- `quarticEqOneZero` is nonzero. -/
theorem quarticEqOneZero_ne_zero : quarticEqOneZero ≠ 0 := fun h ↦ by
  have h0 : quarticEqOneZero 0 = 0 := by rw [h]; rfl
  norm_num at h0

/-- `quarticEqOneZero = (1, 0)` is an equilibrium point of `quarticInteraction`. -/
@[simp, grind =]
theorem quarticInteraction_quarticEqOneZero : quarticInteraction quarticEqOneZero = 0 := by
  ext i; fin_cases i <;> simp

/-- Unstable equilibrium point $(-1, 0)$ of `quarticInteraction`. -/
def quarticEqNegOneZero : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]

/-- Definitional unfolding of `quarticEqNegOneZero`. -/
theorem quarticEqNegOneZero_def : quarticEqNegOneZero = WithLp.toLp 2 ![-1, 0] := by rfl

/-- First coordinate of `quarticEqNegOneZero`. -/
@[simp, grind =]
theorem quarticEqNegOneZero_apply_zero : quarticEqNegOneZero 0 = -1 := by rfl

/-- Second coordinate of `quarticEqNegOneZero`. -/
@[simp, grind =]
theorem quarticEqNegOneZero_apply_one : quarticEqNegOneZero 1 = 0 := by rfl

/-- `quarticEqNegOneZero` is nonzero. -/
theorem quarticEqNegOneZero_ne_zero : quarticEqNegOneZero ≠ 0 := fun h ↦ by
  have h0 : quarticEqNegOneZero 0 = 0 := by rw [h]; rfl
  norm_num at h0

/-- `quarticEqNegOneZero = (-1, 0)` is an equilibrium point of `quarticInteraction`. -/
@[simp, grind =]
theorem quarticInteraction_quarticEqNegOneZero : quarticInteraction quarticEqNegOneZero = 0 := by
  ext i; fin_cases i <;> simp

/-- Exact Fréchet derivative and Jacobian matrix of `quarticInteraction` at any state `x`. -/
theorem hasFDerivAt_and_jacobianMatrix_quarticInteraction (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt quarticInteraction
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        !![-1 + 3 * (x 0) ^ 2 + 2 * x 1 - (x 1) ^ 4, 2 * x 0 * (1 - 2 * (x 1) ^ 3);
           4 * (x 0) ^ 3 * x 1, -1 + (x 0) ^ 4 + 3 * (x 1) ^ 2]) x ∧
    jacobianMatrix quarticInteraction x =
      !![-1 + 3 * (x 0) ^ 2 + 2 * x 1 - (x 1) ^ 4, 2 * x 0 * (1 - 2 * (x 1) ^ 3);
         4 * (x 0) ^ 3 * x 1, -1 + (x 0) ^ 4 + 3 * (x 1) ^ 2] := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp₀ : HasFDerivAt p₀ p₀ x := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt p₁ p₁ x := p₁.hasFDerivAt
  have hf₀ : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 0 * (1 - (y 0) ^ 2 - 2 * y 1 + (y 1) ^ 4))
      ((-1 + 3 * (x 0) ^ 2 + 2 * x 1 - (x 1) ^ 4) • p₀ +
        (2 * x 0 * (1 - 2 * (x 1) ^ 3)) • p₁) x :=
    (hp₀.neg.mul
      ((((hasFDerivAt_const (1 : ℝ) x).sub (hp₀.pow 2)).sub (hp₁.const_mul 2)).add
        (hp₁.pow 4))).congr_fderiv (by ext v; simp [p₀, p₁]; ring)
  have hf₁ : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1 * (1 - (y 0) ^ 4 - (y 1) ^ 2))
      ((4 * (x 0) ^ 3 * x 1) • p₀ + (-1 + (x 0) ^ 4 + 3 * (x 1) ^ 2) • p₁) x :=
    (hp₁.neg.mul
      (((hasFDerivAt_const (1 : ℝ) x).sub (hp₀.pow 4)).sub (hp₁.pow 2))).congr_fderiv
      (by ext v; simp [p₀, p₁]; ring)
  exact hasFDerivAt_and_jacobianMatrix_fin2 (fun _ ↦ rfl) hf₀ hf₁

/-- Exact Jacobian matrix of `quarticInteraction` at any state `x`. -/
theorem jacobianMatrix_quarticInteraction (x : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix quarticInteraction x =
      !![-1 + 3 * (x 0) ^ 2 + 2 * x 1 - (x 1) ^ 4, 2 * x 0 * (1 - 2 * (x 1) ^ 3);
         4 * (x 0) ^ 3 * x 1, -1 + (x 0) ^ 4 + 3 * (x 1) ^ 2] :=
  (hasFDerivAt_and_jacobianMatrix_quarticInteraction x).2

/-- At the origin, the Jacobian matrix of `quarticInteraction` is
`-I = -(1 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
@[simp]
theorem jacobianMatrix_quarticInteraction_zero :
    jacobianMatrix quarticInteraction 0 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [jacobianMatrix_quarticInteraction 0]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The Jacobian matrix `jacobianMatrix quarticInteraction 0 = -I` is Hurwitz stable. -/
theorem isHurwitzStable_jacobianMatrix_quarticInteraction_zero :
    (jacobianMatrix quarticInteraction 0).IsHurwitzStable := by
  rw [jacobianMatrix_quarticInteraction_zero, ← Matrix.isHurwitzStable_toEuclideanCLM_iff, map_neg]
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by ext x i; simp
  rw [h1]; exact ContinuousLinearMap.isHurwitzStable_neg_id

/-- The origin is locally asymptotically stable for `quarticInteraction` on `Set.univ`. -/
theorem isAsymptoticallyStable_quarticInteraction :
    IsAsymptoticallyStable quarticInteraction Set.univ 0 :=
  lyapunov_indirect_method isOpen_univ (Set.mem_univ 0)
    (locallyLipschitzOn_quarticInteraction Set.univ) quarticInteraction_zero
    (differentiable_quarticInteraction 0) isHurwitzStable_jacobianMatrix_quarticInteraction_zero

/-- The canonical continuous Lyapunov matrix for `quarticInteraction` at the origin is
$P_1 = \frac{1}{2} I$. -/
theorem lyapunovIdentityMatrix_jacobianMatrix_quarticInteraction_zero :
    lyapunovIdentityMatrix (jacobianMatrix quarticInteraction 0) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  symm; refine eq_lyapunovIdentityMatrix_of_lyapunov_eq
    isHurwitzStable_jacobianMatrix_quarticInteraction_zero ?_
  rw [jacobianMatrix_quarticInteraction_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- For `quarticInteraction`, the standard quadratic Lyapunov function is
$V_1(x) = \frac{1}{2} \|x\|^2$. -/
theorem standardQuadraticLyapunov_quarticInteraction_eq (x : EuclideanSpace ℝ (Fin 2)) :
    standardQuadraticLyapunov (jacobianMatrix quarticInteraction 0) x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [standardQuadraticLyapunov_def, lyapunovIdentityMatrix_jacobianMatrix_quarticInteraction_zero,
    quadraticLyapunov_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [dotProduct, sq]

/-- Exact Lie derivative of the standard quadratic Lyapunov function along `quarticInteraction`:
$\dot{V}_1(x) = -\|x\|^2 + x_1^4 + 2 x_1^2 x_2 - x_1^2 x_2^4 + x_1^4 x_2^2 + x_2^4$. -/
theorem lieDeriv_standardQuadraticLyapunov_quarticInteraction_eq
    (x : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv (standardQuadraticLyapunov (jacobianMatrix quarticInteraction 0))
      quarticInteraction x =
      -‖x‖ ^ 2 + ((x 0) ^ 4 + 2 * (x 0) ^ 2 * x 1 - (x 0) ^ 2 * (x 1) ^ 4 +
        (x 0) ^ 4 * (x 1) ^ 2 + (x 1) ^ 4) := by
  rw [lieDeriv_standardQuadraticLyapunov,
    lyapunovIdentityMatrix_jacobianMatrix_quarticInteraction_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp [quarticInteraction, dotProduct, Fin.sum_univ_two]; ring

/-- Exact Jacobian matrix of `quarticInteraction` at `quarticEqZeroOne = (0, 1)`. -/
theorem jacobianMatrix_quarticInteraction_quarticEqZeroOne :
    jacobianMatrix quarticInteraction quarticEqZeroOne = !![0, 0; 0, 2] := by
  rw [jacobianMatrix_quarticInteraction quarticEqZeroOne]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Exact Jacobian matrix of `quarticInteraction` at `quarticEqOneZero = (1, 0)`. -/
theorem jacobianMatrix_quarticInteraction_quarticEqOneZero :
    jacobianMatrix quarticInteraction quarticEqOneZero = !![2, 2; 0, 0] := by
  rw [jacobianMatrix_quarticInteraction quarticEqOneZero]
  ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num

/-- Exact Jacobian matrix of `quarticInteraction` at `quarticEqNegOneZero = (-1, 0)`. -/
theorem jacobianMatrix_quarticInteraction_quarticEqNegOneZero :
    jacobianMatrix quarticInteraction quarticEqNegOneZero = !![2, -2; 0, 0] := by
  rw [jacobianMatrix_quarticInteraction quarticEqNegOneZero]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- At `quarticEqZeroOne = (0, 1)`, the nonzero vector `![0, 1]` is an eigenvector of the Jacobian
matrix with unstable eigenvalue `2 > 0`. -/
theorem mulVec_jacobianMatrix_quarticEqZeroOne :
    jacobianMatrix quarticInteraction quarticEqZeroOne *ᵥ ![0, 1] =
      (2 : ℝ) • (![0, 1] : Fin 2 → ℝ) := by
  rw [jacobianMatrix_quarticInteraction_quarticEqZeroOne]; ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- At `quarticEqOneZero = (1, 0)`, the nonzero vector `![1, 0]` is an eigenvector of the Jacobian
matrix with unstable eigenvalue `2 > 0`. -/
theorem mulVec_jacobianMatrix_quarticEqOneZero :
    jacobianMatrix quarticInteraction quarticEqOneZero *ᵥ ![1, 0] =
      (2 : ℝ) • (![1, 0] : Fin 2 → ℝ) := by
  rw [jacobianMatrix_quarticInteraction_quarticEqOneZero]; ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- At `quarticEqNegOneZero = (-1, 0)`, the nonzero vector `![1, 0]` is an eigenvector of the
Jacobian matrix with unstable eigenvalue `2 > 0`. -/
theorem mulVec_jacobianMatrix_quarticEqNegOneZero :
    jacobianMatrix quarticInteraction quarticEqNegOneZero *ᵥ ![1, 0] =
      (2 : ℝ) • (![1, 0] : Fin 2 → ℝ) := by
  rw [jacobianMatrix_quarticInteraction_quarticEqNegOneZero]; ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The Jacobian matrix at `quarticEqZeroOne = (0, 1)` is not Hurwitz stable. -/
theorem not_isHurwitzStable_jacobianMatrix_quarticEqZeroOne :
    ¬ (jacobianMatrix quarticInteraction quarticEqZeroOne).IsHurwitzStable := by
  rw [isHurwitzStable_iff_charpoly_roots_re_neg,
    jacobianMatrix_quarticInteraction_quarticEqZeroOne]; intro h
  have hroot : ((!![(0 : ℝ), 0; 0, 2].map (algebraMap ℝ ℂ)).charpoly).eval (2 : ℂ) = 0 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]; simp [Matrix.charmatrix, Matrix.diagonal]
  have hneg := h (2 : ℂ) hroot; norm_num at hneg

/-- The Jacobian matrix at `quarticEqOneZero = (1, 0)` is not Hurwitz stable. -/
theorem not_isHurwitzStable_jacobianMatrix_quarticEqOneZero :
    ¬ (jacobianMatrix quarticInteraction quarticEqOneZero).IsHurwitzStable := by
  rw [isHurwitzStable_iff_charpoly_roots_re_neg,
    jacobianMatrix_quarticInteraction_quarticEqOneZero]; intro h
  have hroot : ((!![(2 : ℝ), 2; 0, 0].map (algebraMap ℝ ℂ)).charpoly).eval (2 : ℂ) = 0 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]; simp [Matrix.charmatrix, Matrix.diagonal]
  have hneg := h (2 : ℂ) hroot; norm_num at hneg

/-- The Jacobian matrix at `quarticEqNegOneZero = (-1, 0)` is not Hurwitz stable. -/
theorem not_isHurwitzStable_jacobianMatrix_quarticEqNegOneZero :
    ¬ (jacobianMatrix quarticInteraction quarticEqNegOneZero).IsHurwitzStable := by
  rw [isHurwitzStable_iff_charpoly_roots_re_neg,
    jacobianMatrix_quarticInteraction_quarticEqNegOneZero]; intro h
  have hroot : ((!![(2 : ℝ), -2; 0, 0].map (algebraMap ℝ ℂ)).charpoly).eval (2 : ℂ) = 0 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]; simp [Matrix.charmatrix, Matrix.diagonal]
  have hneg := h (2 : ℂ) hroot; norm_num at hneg

/-- `quarticEqZeroOne = (0, 1)` is excluded from `regionOfAttraction quarticInteraction D t₀`. -/
theorem quarticEqZeroOne_not_mem_regionOfAttraction
    (D : Set (EuclideanSpace ℝ (Fin 2))) (t₀ : ℝ) :
    quarticEqZeroOne ∉ regionOfAttraction quarticInteraction D t₀ :=
  not_mem_regionOfAttraction_of_eq_zero_of_ne_zero
    quarticInteraction_quarticEqZeroOne quarticEqZeroOne_ne_zero t₀

/-- `quarticEqOneZero = (1, 0)` is excluded from `regionOfAttraction quarticInteraction D t₀`. -/
theorem quarticEqOneZero_not_mem_regionOfAttraction
    (D : Set (EuclideanSpace ℝ (Fin 2))) (t₀ : ℝ) :
    quarticEqOneZero ∉ regionOfAttraction quarticInteraction D t₀ :=
  not_mem_regionOfAttraction_of_eq_zero_of_ne_zero
    quarticInteraction_quarticEqOneZero quarticEqOneZero_ne_zero t₀

/-- `quarticEqNegOneZero = (-1, 0)` is excluded from `regionOfAttraction quarticInteraction D t₀`.
-/
theorem quarticEqNegOneZero_not_mem_regionOfAttraction
    (D : Set (EuclideanSpace ℝ (Fin 2))) (t₀ : ℝ) :
    quarticEqNegOneZero ∉ regionOfAttraction quarticInteraction D t₀ :=
  not_mem_regionOfAttraction_of_eq_zero_of_ne_zero
    quarticInteraction_quarticEqNegOneZero quarticEqNegOneZero_ne_zero t₀

/-- **End-to-end neural-Lyapunov and SMT region-of-attraction certification for the quartic
interaction system**: for the nontrivial `tanh` network
`θ = { W₁ := 1, b₁ := 0, W₂ := Matrix.of fun _ _ ↦ 1 }`, there exist a positive-definite quadratic
matrix `P_θ` and level `c > 0` such that `sublevelSet Set.univ (neuralLyapunov θ P_θ) c` is compact,
positively invariant under `quarticInteraction`, contained in the paper's box domain
`[-3 / 2, 3 / 2] × [-3 / 2, 3 / 2]`, certified inside
`regionOfAttraction quarticInteraction Set.univ 0`, and excludes all three unstable equilibria
`quarticEqZeroOne`, `quarticEqOneZero`, and `quarticEqNegOneZero`. -/
theorem quarticInteraction_certified_roa_exists :
    let θ : NeuralLyapunovParams 2 2 := { W₁ := 1, b₁ := 0, W₂ := Matrix.of fun _ _ ↦ 1 }
    ∃ P_θ : Matrix (Fin 2) (Fin 2) ℝ, P_θ.PosDef ∧ ∃ c > 0,
      IsCompact (sublevelSet Set.univ (neuralLyapunov θ P_θ) c) ∧
      IsPositivelyInvariant quarticInteraction Set.univ
        (sublevelSet Set.univ (neuralLyapunov θ P_θ) c) ∧
      sublevelSet Set.univ (neuralLyapunov θ P_θ) c ⊆
        {x | ∀ i : Fin 2, x i ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2)} ∧
      sublevelSet Set.univ (neuralLyapunov θ P_θ) c ⊆
        regionOfAttraction quarticInteraction Set.univ 0 ∧
      quarticEqZeroOne ∉ sublevelSet Set.univ (neuralLyapunov θ P_θ) c ∧
      quarticEqOneZero ∉ sublevelSet Set.univ (neuralLyapunov θ P_θ) c ∧
      quarticEqNegOneZero ∉ sublevelSet Set.univ (neuralLyapunov θ P_θ) c := by
  intro θ
  obtain ⟨P_θ, hPθ, c, hc, hcomp, hinv, hbox, hroa⟩ :=
    exists_certified_roa_in_box_fin2 contDiff_quarticInteraction quarticInteraction_zero
      isHurwitzStable_jacobianMatrix_quarticInteraction_zero
      (by norm_num : (-3 / 2 : ℝ) ≤ -1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
  exact ⟨P_θ, hPθ, c, hc, hcomp, hinv, hbox, hroa,
    fun h ↦ quarticEqZeroOne_not_mem_regionOfAttraction Set.univ 0 (hroa h),
    fun h ↦ quarticEqOneZero_not_mem_regionOfAttraction Set.univ 0 (hroa h),
    fun h ↦ quarticEqNegOneZero_not_mem_regionOfAttraction Set.univ 0 (hroa h)⟩

end Papers.arxiv_2511_11026
