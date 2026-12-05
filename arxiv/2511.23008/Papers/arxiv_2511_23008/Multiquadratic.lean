module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Caponera, Vinicius Ferreira, Emilio
   Porcu, "Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures",
   arXiv:2511.23008, https://arxiv.org/abs/2511.23008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_23008.SphericalField
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Bivariate Multiquadratic Random Fields on Hyperspheres

This module formalizes Section 3.3 of Caponera, Ferreira, and Porcu, *Functional Gaussian Fields on
Hyperspheres with their Equivalent Gaussian Measures*, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.23008».multiquadraticSchoenbergOp` and
  `Papers.«arxiv-2511.23008».IsValidMultiquadraticParams`: the $2 \times 2$ multiquadratic
  Schoenberg coefficient operators $b_n$ on $\mathbb{R}^2$ and the parameter validity predicate.
* `Papers.«arxiv-2511.23008».isStrictlyPositiveSchoenbergOperatorSeq_multiquadratic`,
  `Papers.«arxiv-2511.23008».hasSum_multiquadraticSchoenbergEntry_gegenbauer`, and
  `Papers.«arxiv-2511.23008».multiquadratic_d2_ne_literal_counterexample`: Proposition 3.3,
  establishing self-adjointness, strict positivity, trace-class summability, the general-$d$
  Gegenbauer generating-function expansion, agreement with literal Eq. (11) at $d = 3$, and a
  counterexample at $d = 2$ where literal Eq. (11) disagrees with the Schoenberg kernel.
* `Papers.«arxiv-2511.23008».summable_hilbertSchmidtNorm_sq_multiquadratic_iff`: Proposition 3.4,
  characterizing the spectral Hilbert–Schmidt condition for two bivariate multiquadratic fields.
-/

public section

noncomputable section

open Filter Finset Metric Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2511_23008

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
private abbrev Op2 := Vec2 →L[ℝ] Vec2

/-! ### Section 1: Bivariate multiquadratic Schoenberg matrices and parameters -/

section MultiquadraticDefinitions

/-- Correlation entry $\rho_{i,j}$ for $i, j \in \mathrm{Fin}\,2$, with
$\rho_{0,0} = \rho_{1,1} = 1$ and $\rho_{0,1} = \rho_{1,0} = \rho_{1,2}$. -/
def multiquadraticRho (ρ₁₂ : ℝ) (i j : Fin 2) : ℝ := if i = j then 1 else ρ₁₂

/-- Definitional unfolding of `multiquadraticRho`. -/
theorem multiquadraticRho_def (ρ₁₂ : ℝ) (i j : Fin 2) :
    multiquadraticRho ρ₁₂ i j = if i = j then 1 else ρ₁₂ := by unfold multiquadraticRho; rfl

@[simp] theorem multiquadraticRho_zero_zero (ρ₁₂ : ℝ) : multiquadraticRho ρ₁₂ 0 0 = 1 := by
  rw [multiquadraticRho_def]; rfl
@[simp] theorem multiquadraticRho_one_one (ρ₁₂ : ℝ) : multiquadraticRho ρ₁₂ 1 1 = 1 := by
  rw [multiquadraticRho_def]; rfl
@[simp] theorem multiquadraticRho_zero_one (ρ₁₂ : ℝ) : multiquadraticRho ρ₁₂ 0 1 = ρ₁₂ := by
  rw [multiquadraticRho_def]; rfl
@[simp] theorem multiquadraticRho_one_zero (ρ₁₂ : ℝ) : multiquadraticRho ρ₁₂ 1 0 = ρ₁₂ := by
  rw [multiquadraticRho_def]; rfl

theorem multiquadraticRho_symm (ρ₁₂ : ℝ) (i j : Fin 2) :
    multiquadraticRho ρ₁₂ i j = multiquadraticRho ρ₁₂ j i := by fin_cases i <;> fin_cases j <;> simp

/-- Scale parameter $\alpha_{i,j}$ for $i, j \in \mathrm{Fin}\,2$, with
$\alpha_{0,0} = \alpha_{11}$, $\alpha_{1,1} = \alpha_{22}$, and
$\alpha_{0,1} = \alpha_{1,0} = \alpha_{12}$. -/
def multiquadraticAlpha (α₁₁ α₂₂ α₁₂ : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 0 then α₁₁ else if i = 1 ∧ j = 1 then α₂₂ else α₁₂

/-- Definitional unfolding of `multiquadraticAlpha`. -/
theorem multiquadraticAlpha_def (α₁₁ α₂₂ α₁₂ : ℝ) (i j : Fin 2) :
    multiquadraticAlpha α₁₁ α₂₂ α₁₂ i j =
      if i = 0 ∧ j = 0 then α₁₁ else if i = 1 ∧ j = 1 then α₂₂ else α₁₂ := by
  unfold multiquadraticAlpha; rfl

@[simp] theorem multiquadraticAlpha_zero_zero (α₁₁ α₂₂ α₁₂ : ℝ) :
    multiquadraticAlpha α₁₁ α₂₂ α₁₂ 0 0 = α₁₁ := by rw [multiquadraticAlpha_def]; rfl
@[simp] theorem multiquadraticAlpha_one_one (α₁₁ α₂₂ α₁₂ : ℝ) :
    multiquadraticAlpha α₁₁ α₂₂ α₁₂ 1 1 = α₂₂ := by rw [multiquadraticAlpha_def]; rfl
@[simp] theorem multiquadraticAlpha_zero_one (α₁₁ α₂₂ α₁₂ : ℝ) :
    multiquadraticAlpha α₁₁ α₂₂ α₁₂ 0 1 = α₁₂ := by rw [multiquadraticAlpha_def]; rfl
@[simp] theorem multiquadraticAlpha_one_zero (α₁₁ α₂₂ α₁₂ : ℝ) :
    multiquadraticAlpha α₁₁ α₂₂ α₁₂ 1 0 = α₁₂ := by rw [multiquadraticAlpha_def]; rfl

theorem multiquadraticAlpha_symm (α₁₁ α₂₂ α₁₂ : ℝ) (i j : Fin 2) :
    multiquadraticAlpha α₁₁ α₂₂ α₁₂ i j = multiquadraticAlpha α₁₁ α₂₂ α₁₂ j i := by
  fin_cases i <;> fin_cases j <;> simp

/-- Marginal standard deviation $\sigma_i$ for $i \in \mathrm{Fin}\,2$, with $\sigma_0 = \sigma_1$
and $\sigma_1 = \sigma_2$. -/
def multiquadraticSigma (σ₁ σ₂ : ℝ) (i : Fin 2) : ℝ := if i = 0 then σ₁ else σ₂

/-- Definitional unfolding of `multiquadraticSigma`. -/
theorem multiquadraticSigma_def (σ₁ σ₂ : ℝ) (i : Fin 2) :
    multiquadraticSigma σ₁ σ₂ i = if i = 0 then σ₁ else σ₂ := by unfold multiquadraticSigma; rfl

@[simp] theorem multiquadraticSigma_zero (σ₁ σ₂ : ℝ) : multiquadraticSigma σ₁ σ₂ 0 = σ₁ := by
  rw [multiquadraticSigma_def]; rfl
@[simp] theorem multiquadraticSigma_one (σ₁ σ₂ : ℝ) : multiquadraticSigma σ₁ σ₂ 1 = σ₂ := by
  rw [multiquadraticSigma_def]; rfl

/-- Matrix entry $b_n(i, j) = \rho_{i,j}\,\sigma_i\,\sigma_j\,\binom{d + n - 2}{n}\,\alpha_{i,j}^n\,
(1 - \alpha_{i,j})^{d - 1}$ of the bivariate multiquadratic $d$-Schoenberg coefficient. -/
def multiquadraticSchoenbergEntry (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) (i j : Fin 2) : ℝ :=
  multiquadraticRho ρ₁₂ i j * multiquadraticSigma σ₁ σ₂ i * multiquadraticSigma σ₁ σ₂ j *
    ((d + n - 2).choose n : ℝ) * (multiquadraticAlpha α₁₁ α₂₂ α₁₂ i j) ^ n *
    (1 - multiquadraticAlpha α₁₁ α₂₂ α₁₂ i j) ^ (d - 1)

/-- Definitional unfolding of `multiquadraticSchoenbergEntry`. -/
theorem multiquadraticSchoenbergEntry_def (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) (i j : Fin 2) :
    multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j =
      multiquadraticRho ρ₁₂ i j * multiquadraticSigma σ₁ σ₂ i * multiquadraticSigma σ₁ σ₂ j *
        ((d + n - 2).choose n : ℝ) * (multiquadraticAlpha α₁₁ α₂₂ α₁₂ i j) ^ n *
        (1 - multiquadraticAlpha α₁₁ α₂₂ α₁₂ i j) ^ (d - 1) := by
  unfold multiquadraticSchoenbergEntry; rfl

theorem multiquadraticSchoenbergEntry_symm (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) (i j : Fin 2) :
    multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j =
      multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ j i := by
  simp only [multiquadraticSchoenbergEntry_def, multiquadraticRho_symm ρ₁₂ i j,
    multiquadraticAlpha_symm α₁₁ α₂₂ α₁₂ i j]; ring

/-- The $2 \times 2$ real matrix $b_n$ of multiquadratic $d$-Schoenberg coefficients. -/
def multiquadraticSchoenbergMatrix (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j

/-- Definitional unfolding of `multiquadraticSchoenbergMatrix`. -/
theorem multiquadraticSchoenbergMatrix_def (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    multiquadraticSchoenbergMatrix d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ =
      Matrix.of fun i j ↦ multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j := by
  unfold multiquadraticSchoenbergMatrix; rfl

@[simp] theorem multiquadraticSchoenbergMatrix_apply (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (i j : Fin 2) :
    multiquadraticSchoenbergMatrix d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j =
      multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j := by
  rw [multiquadraticSchoenbergMatrix_def]; rfl

/-- The $2 \times 2$ multiquadratic Schoenberg operator $b_n : \mathbb{R}^2 \to \mathbb{R}^2$
acting in the standard basis of `EuclideanSpace ℝ (Fin 2)`. -/
def multiquadraticSchoenbergOp (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin
    (multiquadraticSchoenbergMatrix d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)).toContinuousLinearMap

/-- Definitional unfolding of `multiquadraticSchoenbergOp`. -/
theorem multiquadraticSchoenbergOp_def (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ =
      (Matrix.toEuclideanLin
        (multiquadraticSchoenbergMatrix d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)).toContinuousLinearMap := by
  unfold multiquadraticSchoenbergOp; rfl

/-- Parameter validity predicate for the bivariate multiquadratic model on $\mathbb{S}^d$
(Proposition 3.3, Eq. (12)). -/
def IsValidMultiquadraticParams (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) : Prop :=
  2 ≤ d ∧ (0 < α₁₁ ∧ α₁₁ < 1) ∧ (0 < α₂₂ ∧ α₂₂ < 1) ∧ (0 < α₁₂ ∧ α₁₂ < 1) ∧
  (0 < ρ₁₂ ∧ ρ₁₂ < 1) ∧ 0 < σ₁ ∧ 0 < σ₂ ∧ α₁₂ ≤ √(α₁₁ * α₂₂) ∧
  ρ₁₂ < (((1 - α₁₁) * (1 - α₂₂)) / (1 - α₁₂) ^ 2) ^ (((d : ℝ) - 1) / 2)

/-- Definitional unfolding of `IsValidMultiquadraticParams`. -/
theorem IsValidMultiquadraticParams_def (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ↔
      2 ≤ d ∧ (0 < α₁₁ ∧ α₁₁ < 1) ∧ (0 < α₂₂ ∧ α₂₂ < 1) ∧ (0 < α₁₂ ∧ α₁₂ < 1) ∧
      (0 < ρ₁₂ ∧ ρ₁₂ < 1) ∧ 0 < σ₁ ∧ 0 < σ₂ ∧ α₁₂ ≤ √(α₁₁ * α₂₂) ∧
      ρ₁₂ < (((1 - α₁₁) * (1 - α₂₂)) / (1 - α₁₂) ^ 2) ^ (((d : ℝ) - 1) / 2) := Iff.rfl

/-- Literal Eq. (11) kernel expression
$\rho_{i,j}\,\sigma_i\,\sigma_j\,\frac{(1 - \alpha_{i,j})^2}
{1 + \alpha_{i,j}^2 - 2\alpha_{i,j}\cos\theta}$. -/
def multiquadraticLiteralKernel (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) (i j : Fin 2) (θ : ℝ) : ℝ :=
  let α := multiquadraticAlpha α₁₁ α₂₂ α₁₂ i j
  multiquadraticRho ρ₁₂ i j * multiquadraticSigma σ₁ σ₂ i * multiquadraticSigma σ₁ σ₂ j *
    ((1 - α) ^ 2 / (1 + α ^ 2 - 2 * α * Real.cos θ))

/-- Exact $d$-dimensional multiquadratic covariance kernel
$\rho_{i,j}\,\sigma_i\,\sigma_j\,\frac{(1 - \alpha_{i,j})^{d - 1}}
{(1 + \alpha_{i,j}^2 - 2\alpha_{i,j}\cos\theta)^{(d - 1)/2}}$
associated with the Schoenberg sequence $\{b_n\}_{n \ge 0}$. -/
def multiquadraticExactKernel (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) (i j : Fin 2) (θ : ℝ) : ℝ :=
  let α := multiquadraticAlpha α₁₁ α₂₂ α₁₂ i j
  multiquadraticRho ρ₁₂ i j * multiquadraticSigma σ₁ σ₂ i * multiquadraticSigma σ₁ σ₂ j *
    ((1 - α) ^ (d - 1) / (1 + α ^ 2 - 2 * α * Real.cos θ) ^ (((d : ℝ) - 1) / 2))

end MultiquadraticDefinitions

/-! ### Section 2: Proposition 3.3 (Schoenberg property and Gegenbauer expansion) -/

section Proposition33

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    (x ^ (((d : ℝ) - 1) / 2)) ^ 2 = x ^ (d - 1) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx,
    show (((d : ℝ) - 1) / 2) * (2 : ℕ) = ((d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hd]; push_cast; ring, Real.rpow_natCast]

private lemma toEuclideanLin_toCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Vec2) (i : Fin 2) :
    ((Matrix.toEuclideanLin M).toContinuousLinearMap v) i = ∑ j : Fin 2, M i j * v j := by
  change ((Matrix.toLpLin 2 2 M) v) i = _
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_toCLM_mem_traceClass (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.toEuclideanLin M).toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge Vec2 Vec2).finiteSubmodule := by
  let T := (Matrix.toEuclideanLin M).toContinuousLinearMap
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  have hT : T = ∑ i : Fin 2, ∑ j : Fin 2, M i j • rankOne ℝ (e i) (e j) := by
    refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_; rw [toEuclideanLin_toCLM_apply]
    fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply, Fin.sum_univ_two,
      EuclideanSpace.single, EuclideanSpace.inner_single_left, rankOne_apply]
  change T ∈ _; rw [hT]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass (e i) (e j))

private lemma toEuclideanLin_toCLM_operatorTrace (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.toEuclideanLin M).toContinuousLinearMap.operatorTrace = M 0 0 + M 1 1 := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (toEuclideanLin_toCLM_mem_traceClass M) e, tsum_fintype, Fin.sum_univ_two]
  simp [e, EuclideanSpace.basisFun_apply, PiLp.inner_apply, EuclideanSpace.single,
    PiLp.single_apply]

private lemma isSelfAdjoint_toEuclideanLin_of_symm {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M 0 1 = M 1 0) :
    IsSelfAdjoint (Matrix.toEuclideanLin M).toContinuousLinearMap := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪(Matrix.toEuclideanLin M).toContinuousLinearMap u, v⟫ =
    ⟪u, (Matrix.toEuclideanLin M).toContinuousLinearMap v⟫
  rw [real_inner_comm ((Matrix.toEuclideanLin M).toContinuousLinearMap v) u,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [toEuclideanLin_toCLM_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  rw [hM]; ring

/-- Coordinate action of `multiquadraticSchoenbergOp`. -/
theorem multiquadraticSchoenbergOp_apply_coord (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v) i =
      ∑ j : Fin 2, multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j * v j := by
  rw [multiquadraticSchoenbergOp_def, toEuclideanLin_toCLM_apply]; simp

/-- Quadratic form of `multiquadraticSchoenbergOp`. -/
theorem inner_multiquadraticSchoenbergOp_apply (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ u, v⟫ =
      ∑ i : Fin 2, ∑ j : Fin 2,
        multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j * u j * v i := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multiquadraticSchoenbergOp_apply_coord, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Matrix entry recovery via inner product with standard basis vectors. -/
@[simp] theorem inner_multiquadraticSchoenbergOp_single (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (i j : Fin 2) :
    ⟪multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ (EuclideanSpace.single j 1),
      EuclideanSpace.single i 1⟫ =
      multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j := by
  rw [inner_multiquadraticSchoenbergOp_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Every multiquadratic Schoenberg operator $b_n$ is self-adjoint on $\mathbb{R}^2$. -/
theorem isSelfAdjoint_multiquadraticSchoenbergOp (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    IsSelfAdjoint (multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) := by
  rw [multiquadraticSchoenbergOp_def]
  exact isSelfAdjoint_toEuclideanLin_of_symm
    (multiquadraticSchoenbergEntry_symm d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 1)

private lemma multiquadraticSchoenbergEntry_diag_pos {d : ℕ} {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ}
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (n : ℕ) (i : Fin 2) :
    0 < multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i i := by
  rcases h with ⟨_, ⟨_, hα₁₁_1⟩, ⟨_, hα₂₂_1⟩, -, -, hσ₁, hσ₂, -⟩
  have hcho : 0 < ((d + n - 2).choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  fin_cases i
  · simp only [multiquadraticSchoenbergEntry_def, Fin.zero_eta, multiquadraticRho_zero_zero,
      multiquadraticSigma_zero, multiquadraticAlpha_zero_zero]
    have : 0 < 1 - α₁₁ := sub_pos.mpr hα₁₁_1; positivity
  · simp only [multiquadraticSchoenbergEntry_def, Fin.mk_one, multiquadraticRho_one_one,
      multiquadraticSigma_one, multiquadraticAlpha_one_one]
    have : 0 < 1 - α₂₂ := sub_pos.mpr hα₂₂_1; positivity

/-- Positivity of the $(0, 0)$ entry $b_n(0, 0)$ under valid multiquadratic parameters. -/
theorem multiquadraticSchoenbergEntry_zero_zero_pos {d : ℕ} {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ}
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (n : ℕ) :
    0 < multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 0 :=
  multiquadraticSchoenbergEntry_diag_pos h n 0

/-- Positivity of the $(1, 1)$ entry $b_n(1, 1)$ under valid multiquadratic parameters. -/
theorem multiquadraticSchoenbergEntry_one_one_pos {d : ℕ} {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ}
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (n : ℕ) :
    0 < multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 1 1 :=
  multiquadraticSchoenbergEntry_diag_pos h n 1

/-- Strict positivity of the $2 \times 2$ determinant $\det(b_n) = b_n(0,0)b_n(1,1) - b_n(0,1)^2$
under valid multiquadratic parameters (Proposition 3.3, Eq. (12)). -/
theorem multiquadraticSchoenbergEntry_det_pos {d : ℕ} {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ}
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (n : ℕ) :
    0 < multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 0 *
        multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 1 1 -
        (multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 1) ^ 2 := by
  rcases h with ⟨hd, ⟨hα₁₁_0, hα₁₁_1⟩, ⟨hα₂₂_0, hα₂₂_1⟩, ⟨hα₁₂_0, hα₁₂_1⟩,
    ⟨hρ_0, _⟩, hσ₁, hσ₂, hα_le, hρ_lt⟩
  rw [multiquadraticSchoenbergEntry_def, multiquadraticSchoenbergEntry_def,
    multiquadraticSchoenbergEntry_def]
  simp only [multiquadraticRho_zero_zero, multiquadraticRho_one_one, multiquadraticRho_zero_one,
    multiquadraticSigma_zero, multiquadraticSigma_one, multiquadraticAlpha_zero_zero,
    multiquadraticAlpha_one_one, multiquadraticAlpha_zero_one]
  have hcho : 0 < ((d + n - 2).choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h1α₁₁ : 0 < 1 - α₁₁ := sub_pos.mpr hα₁₁_1
  have h1α₂₂ : 0 < 1 - α₂₂ := sub_pos.mpr hα₂₂_1
  have h1α₁₂ : 0 < 1 - α₁₂ := sub_pos.mpr hα₁₂_1
  have hα_sq : α₁₂ ^ 2 ≤ α₁₁ * α₂₂ := by
    have hsq := (sq_le_sq₀ hα₁₂_0.le (Real.sqrt_nonneg _)).mpr hα_le
    rwa [Real.sq_sqrt (mul_nonneg hα₁₁_0.le hα₂₂_0.le)] at hsq
  have hρ_sq : ρ₁₂ ^ 2 < ((1 - α₁₁) * (1 - α₂₂) / (1 - α₁₂) ^ 2) ^ (d - 1) := by
    have hsq := (sq_lt_sq₀ hρ_0.le (by positivity)).mpr hρ_lt
    rwa [rpow_half_sq (by positivity) (by omega)] at hsq
  have h1m_lt :
      ρ₁₂ ^ 2 * ((1 - α₁₂) ^ (d - 1)) ^ 2 < (1 - α₁₁) ^ (d - 1) * (1 - α₂₂) ^ (d - 1) := by
    have hden : 0 < ((1 - α₁₂) ^ 2) ^ (d - 1) := pow_pos (sq_pos_of_pos h1α₁₂) _
    rw [div_pow, mul_pow, lt_div_iff₀ hden, ← pow_mul, mul_comm 2 (d - 1), pow_mul] at hρ_sq
    exact hρ_sq
  have hcore : ρ₁₂ ^ 2 * α₁₂ ^ (2 * n) * ((1 - α₁₂) ^ (d - 1)) ^ 2 <
      α₁₁ ^ n * α₂₂ ^ n * ((1 - α₁₁) ^ (d - 1) * (1 - α₂₂) ^ (d - 1)) := by
    calc ρ₁₂ ^ 2 * α₁₂ ^ (2 * n) * ((1 - α₁₂) ^ (d - 1)) ^ 2
      _ = (α₁₂ ^ 2) ^ n * (ρ₁₂ ^ 2 * ((1 - α₁₂) ^ (d - 1)) ^ 2) := by rw [pow_mul]; ring
      _ < (α₁₂ ^ 2) ^ n * ((1 - α₁₁) ^ (d - 1) * (1 - α₂₂) ^ (d - 1)) :=
          mul_lt_mul_of_pos_left h1m_lt (pow_pos (sq_pos_of_pos hα₁₂_0) n)
      _ ≤ (α₁₁ * α₂₂) ^ n * ((1 - α₁₁) ^ (d - 1) * (1 - α₂₂) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hα_sq n) (by positivity)
      _ = α₁₁ ^ n * α₂₂ ^ n * ((1 - α₁₁) ^ (d - 1) * (1 - α₂₂) ^ (d - 1)) := by rw [mul_pow]
  have hdiff : 0 < (((d + n - 2).choose n : ℝ) * σ₁ * σ₂) ^ 2 *
      (α₁₁ ^ n * α₂₂ ^ n * ((1 - α₁₁) ^ (d - 1) * (1 - α₂₂) ^ (d - 1)) -
        ρ₁₂ ^ 2 * α₁₂ ^ (2 * n) * ((1 - α₁₂) ^ (d - 1)) ^ 2) :=
    mul_pos (by positivity) (sub_pos.mpr hcore)
  convert hdiff using 1; rw [pow_mul]; ring

/-- Strict positivity $\langle b_n v, v \rangle > 0$ for every nonzero $v \in \mathbb{R}^2$. -/
theorem inner_multiquadraticSchoenbergOp_pos {d : ℕ} {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ}
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (n : ℕ)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    0 < ⟪multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, v⟫ := by
  let b00 := multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 0
  let b11 := multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 1 1
  let b01 := multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 1
  have hb00 : 0 < b00 := multiquadraticSchoenbergEntry_zero_zero_pos h n
  have hdet : 0 < b00 * b11 - b01 ^ 2 := multiquadraticSchoenbergEntry_det_pos h n
  have hquad : b00 * ⟪multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, v⟫ =
      (b00 * v 0 + b01 * v 1) ^ 2 + (b00 * b11 - b01 ^ 2) * v 1 ^ 2 := by
    rw [inner_multiquadraticSchoenbergOp_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, multiquadraticSchoenbergEntry_symm d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 1 0]
    dsimp only [b00, b11, b01]; ring
  have hpos_prod : 0 < b00 * ⟪multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, v⟫ := by
    rw [hquad]; by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (by ext i; fin_cases i <;> assumption)
      rw [hv1]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]; exact sq_pos_of_ne_zero (mul_ne_zero hb00.ne' hv0)
    · have : 0 ≤ (b00 * v 0 + b01 * v 1) ^ 2 := sq_nonneg _
      have : 0 < (b00 * b11 - b01 ^ 2) * v 1 ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hv1); linarith
  exact pos_of_mul_pos_right hpos_prod hb00.le

/-- Every multiquadratic Schoenberg operator $b_n$ is a positive operator on $\mathbb{R}^2$. -/
theorem isPositive_multiquadraticSchoenbergOp {d : ℕ} {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ}
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (n : ℕ) :
    (multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
      (isSelfAdjoint_multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂), fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · exact (inner_multiquadraticSchoenbergOp_pos h n hv).le

/-- Every multiquadratic Schoenberg operator $b_n$ has trivial kernel $\ker b_n = \{0\}$. -/
theorem ker_multiquadraticSchoenbergOp_eq_bot {d : ℕ} {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ}
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (n : ℕ) :
    LinearMap.ker (multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv; by_contra hv0
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
  have hpos := inner_multiquadraticSchoenbergOp_pos h n hv0
  rw [hv, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

/-- Every multiquadratic Schoenberg operator $b_n$ is trace-class on $\mathbb{R}^2$. -/
theorem multiquadraticSchoenbergOp_mem_traceClass (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).finiteSubmodule := by
  rw [multiquadraticSchoenbergOp_def]; exact toEuclideanLin_toCLM_mem_traceClass _

/-- Exact operator trace $\mathrm{tr}(b_n) = b_n(0, 0) + b_n(1, 1)$. -/
theorem operatorTrace_multiquadraticSchoenbergOp (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    (multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂).operatorTrace =
      multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 0 +
      multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 1 1 := by
  rw [multiquadraticSchoenbergOp_def, toEuclideanLin_toCLM_operatorTrace]; simp

private lemma choose_succ_ratio {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (((n + 1 + d - 2).choose (n + 1) : ℝ)) / (((n + d - 2).choose n : ℝ)) =
      ((n : ℝ) + (d : ℝ) - 1) / ((n : ℝ) + 1) := by
  have hcho0 : ((n + d - 2).choose n : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  rw [div_eq_div_iff hcho0 (by positivity), mul_comm ((n : ℝ) + (d : ℝ) - 1)]
  have hnat : (n + 1 + d - 2).choose (n + 1) * (n + 1) =
      (n + d - 2).choose n * (n + d - 1) := by
    have h1 := Nat.choose_succ_right_eq (n + d - 2) n
    rw [show n + d - 2 - n = d - 2 by omega] at h1
    have h2 : (n + 1 + d - 2).choose (n + 1) =
        (n + d - 2).choose n + (n + d - 2).choose (n + 1) := by
      rw [show n + 1 + d - 2 = (n + d - 2) + 1 by omega]; exact Nat.choose_succ_succ _ n
    calc (n + 1 + d - 2).choose (n + 1) * (n + 1)
      _ = (n + d - 2).choose n * (n + 1) + (n + d - 2).choose (n + 1) * (n + 1) := by
          rw [h2]; ring
      _ = (n + d - 2).choose n * ((n + 1) + (d - 2)) := by rw [h1]; ring
      _ = (n + d - 2).choose n * (n + d - 1) := by congr 1; omega
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n + d),
    Nat.cast_add] at hcast; push_cast at hcast; exact hcast

private lemma tendsto_linear_ratio_one (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + a) / ((n : ℝ) + b)) atTop (𝓝 1) := by
  have hrew : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + a) / ((n : ℝ) + b) = 1 + (a - b) / ((n : ℝ) + b) := by
    filter_upwards [eventually_gt_atTop (Nat.ceil |b|)] with n hn
    have hnb : ((n : ℝ) + b) ≠ 0 := by
      have : |b| ≤ (Nat.ceil |b| : ℝ) := Nat.le_ceil |b|
      have : ((Nat.ceil |b| : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn; linarith [neg_abs_le b]
    field_simp [hnb]; ring
  have ht0 : Tendsto (fun n : ℕ ↦ (a - b) / ((n : ℝ) + b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact Tendsto.congr' (EventuallyEq.symm hrew)
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht0)

private lemma summable_pos_mul_pow_of_ratio {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hratio : Tendsto (fun k : ℕ ↦ c (k + 1) / c k) atTop (𝓝 1)) :
    Summable fun k : ℕ ↦ c k * r ^ k := by
  by_cases hr_eq0 : r = 0
  · subst hr_eq0; exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [zero_pow (Finset.notMem_singleton.mp hk)]
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_eq0)
  have hb_pos (k : ℕ) : 0 < c k * r ^ k := mul_pos (hc k) (pow_pos hr_pos k)
  refine summable_of_ratio_test_tendsto_lt_one hr1
    (Eventually.of_forall fun k ↦ (hb_pos k).ne') ?_
  have hform : (fun k : ℕ ↦ ‖c (k + 1) * r ^ (k + 1)‖ / ‖c k * r ^ k‖) =
      fun k : ℕ ↦ (c (k + 1) / c k) * r := by
    ext k; rw [Real.norm_of_nonneg (hb_pos _).le, Real.norm_of_nonneg (hb_pos _).le, pow_succ r k]
    field_simp [(hc k).ne', (pow_pos hr_pos k).ne']
  rw [hform]; simpa using hratio.mul_const r

private lemma summable_sphericalHarmonicDim_mul_choose_mul_pow {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable fun n : ℕ ↦ (sphericalHarmonicDim d n : ℝ) * ((d + n - 2).choose n : ℝ) * α ^ n := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
  let c (n : ℕ) : ℝ :=
    ((2 * (n : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) * (((n + d - 2).choose n : ℝ) ^ 2)
  have heq (n : ℕ) : (sphericalHarmonicDim d n : ℝ) * ((d + n - 2).choose n : ℝ) * α ^ n =
      c n * α ^ n := by
    have hcast := congrArg (Nat.cast (R := ℝ)) (mul_sphericalHarmonicDim_eq hd n)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 1 ≤ 2 * n + d), Nat.cast_add, Nat.cast_mul] at hcast
    push_cast at hcast
    have hdim_eq : (sphericalHarmonicDim d n : ℝ) =
        ((2 * (n : ℝ) + (d : ℝ) - 1) * ((n + d - 2).choose n : ℝ)) / ((d : ℝ) - 1) :=
      (eq_div_iff hd1_pos.ne').mpr (by linarith)
    rw [hdim_eq, show d + n - 2 = n + d - 2 by omega]; dsimp only [c]; ring
  simp_rw [heq]
  refine summable_pos_mul_pow_of_ratio (fun n ↦ ?_) hα0 hα1 ?_
  · dsimp only [c]; have : 0 < 2 * (n : ℝ) + (d : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have : 0 < ((n + d - 2).choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  · have hform : (fun n : ℕ ↦ c (n + 1) / c n) =
        fun n : ℕ ↦ (((n : ℝ) + ((d : ℝ) + 1) / 2) / ((n : ℝ) + ((d : ℝ) - 1) / 2)) *
          (((n : ℝ) + (d : ℝ) - 1) / ((n : ℝ) + 1)) ^ 2 := by
      ext n
      have hcho0 : ((n + d - 2).choose n : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
      have hlin0 : 2 * (n : ℝ) + (d : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp only [c]; rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
        ← choose_succ_ratio hd n, div_pow]; field_simp [hd1_pos.ne', hcho0, hlin0]; ring
    rw [hform]
    simpa [sub_eq_add_neg, add_assoc] using
      (tendsto_linear_ratio_one (((d : ℝ) + 1) / 2) (((d : ℝ) - 1) / 2)).mul
        ((tendsto_linear_ratio_one ((d : ℝ) - 1) 1).pow 2)

private lemma summable_sphericalHarmonicDim_mul_pow {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun l : ℕ ↦ (sphericalHarmonicDim d l : ℝ) * r ^ l := by
  refine (summable_sphericalHarmonicDim_mul_choose_mul_pow hd hr0 hr1).of_nonneg_of_le
    (fun l ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 l)) fun l ↦ ?_
  have hcho1 : (1 : ℝ) ≤ ((d + l - 2).choose l : ℝ) :=
    Nat.one_le_cast.mpr (Nat.choose_pos (by omega))
  calc (sphericalHarmonicDim d l : ℝ) * r ^ l
    _ = (sphericalHarmonicDim d l : ℝ) * 1 * r ^ l := by ring
    _ ≤ (sphericalHarmonicDim d l : ℝ) * ((d + l - 2).choose l : ℝ) * r ^ l := by gcongr

/-- **Proposition 3.3 (Schoenberg operator sequence property)**: Under valid multiquadratic
parameters, $\{b_n\}_{n \ge 0}$ is a strictly positive $d$-functional Schoenberg operator sequence
on $\mathbb{R}^2$. -/
theorem isStrictlyPositiveSchoenbergOperatorSeq_multiquadratic {d : ℕ}
    {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ} (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) :
    IsStrictlyPositiveSchoenbergOperatorSeq d
      (fun n ↦ multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) where
  isPositive := isPositive_multiquadraticSchoenbergOp h
  mem_traceClass n := multiquadraticSchoenbergOp_mem_traceClass d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
  summable_dim_mul_trace := by
    rcases h with ⟨hd, ⟨hα₁₁_0, hα₁₁_1⟩, ⟨hα₂₂_0, hα₂₂_1⟩, -⟩
    have hs1 := (summable_sphericalHarmonicDim_mul_choose_mul_pow hd hα₁₁_0.le hα₁₁_1).mul_left
      (σ₁ * σ₁ * (1 - α₁₁) ^ (d - 1))
    have hs2 := (summable_sphericalHarmonicDim_mul_choose_mul_pow hd hα₂₂_0.le hα₂₂_1).mul_left
      (σ₂ * σ₂ * (1 - α₂₂) ^ (d - 1))
    refine (hs1.add hs2).congr fun n ↦ ?_
    rw [operatorTrace_multiquadraticSchoenbergOp, multiquadraticSchoenbergEntry_def,
      multiquadraticSchoenbergEntry_def]
    simp only [multiquadraticRho_zero_zero, multiquadraticRho_one_one, multiquadraticSigma_zero,
      multiquadraticSigma_one, multiquadraticAlpha_zero_zero, multiquadraticAlpha_one_one]; ring
  ker_eq_bot := ker_multiquadraticSchoenbergOp_eq_bot h

private lemma succ_mul_ring_choose {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose a (k + 1) = a * Ring.choose (a - 1) k := by
  have h := Ring.choose_smul_choose a (show 1 ≤ k + 1 by omega)
  simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one,
    Nat.add_sub_cancel] at h; push_cast at h; exact h

private lemma ofReal_ring_choose (x : ℝ) (k : ℕ) :
    ((Ring.choose x k : ℝ) : ℂ) = Ring.choose (x : ℂ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply mul_left_cancel₀ (Nat.cast_add_one_ne_zero k)
    calc ((k : ℂ) + 1) * ((Ring.choose x (k + 1) : ℝ) : ℂ)
      _ = ((((k : ℝ) + 1) * Ring.choose x (k + 1) : ℝ) : ℂ) := by push_cast; ring
      _ = ((x * Ring.choose (x - 1) k : ℝ) : ℂ) := by rw [succ_mul_ring_choose]
      _ = (x : ℂ) * Ring.choose ((x : ℂ) - 1) k := by push_cast; ring
      _ = ((k : ℂ) + 1) * Ring.choose (x : ℂ) (k + 1) := (succ_mul_ring_choose (x : ℂ) k).symm

private lemma ring_choose_lam_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 < Ring.choose ((k : ℝ) + lam - 1) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < ((k : ℝ) + 1) * Ring.choose (((k + 1 : ℕ) : ℝ) + lam - 1) (k + 1) := by
      rw [show ((k + 1 : ℕ) : ℝ) + lam - 1 = (k : ℝ) + lam by push_cast; ring,
        succ_mul_ring_choose]; exact mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) ih
    exact pos_of_mul_pos_right hpos (by positivity)

private lemma summable_ring_choose_mul_pow {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : Summable fun k : ℕ ↦ Ring.choose ((k : ℝ) + lam - 1) k * r ^ k := by
  refine summable_pos_mul_pow_of_ratio (ring_choose_lam_pos hlam) hr0 hr1 ?_
  have hform : (fun k : ℕ ↦
      Ring.choose (((k + 1 : ℕ) : ℝ) + lam - 1) (k + 1) / Ring.choose ((k : ℝ) + lam - 1) k) =
      fun k : ℕ ↦ ((k : ℝ) + lam) / ((k : ℝ) + 1) := by
    ext k; have h1 := succ_mul_ring_choose ((k : ℝ) + lam) k
    rw [show ((k + 1 : ℕ) : ℝ) + lam - 1 = (k : ℝ) + lam by push_cast; ring,
      div_eq_div_iff (ring_choose_lam_pos hlam k).ne' (by positivity)]; linarith
  rw [hform]; exact tendsto_linear_ratio_one lam 1

private lemma hasSum_ring_choose_mul_cexp {lam α psi : ℝ} (hlam : 0 < lam) (hα : |α| < 1) :
    let z : ℂ := (α : ℂ) * Complex.exp ((psi : ℂ) * Complex.I)
    HasSum (fun k : ℕ ↦ ((Ring.choose ((k : ℝ) + lam - 1) k : ℝ) : ℂ) * z ^ k)
      (1 / (1 - z) ^ (lam : ℂ)) ∧
    Summable fun k : ℕ ↦ ‖((Ring.choose ((k : ℝ) + lam - 1) k : ℝ) : ℂ) * z ^ k‖ := by
  intro z
  have hz_norm : ‖z‖ = |α| := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_ball : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, hz_norm]; exact ENNReal.ofReal_lt_one.mpr hα
  have hchoose_eq (k : ℕ) :
      Ring.choose ((lam : ℂ) + (k : ℂ) - 1) k =
        ((Ring.choose ((k : ℝ) + lam - 1) k : ℝ) : ℂ) := by
    rw [show (lam : ℂ) + (k : ℂ) - 1 = (((k : ℝ) + lam - 1 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_ring_choose]
  refine ⟨?_, ?_⟩
  · have h1 := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (lam : ℂ)).hasSum hz_ball
    simp only [zero_add, hchoose_eq, one_div] at h1 ⊢
    exact h1.congr_fun fun k ↦ by
      simp [FormalMultilinearSeries.ofScalars, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
        mul_comm]
  · simp_rw [show ∀ k : ℕ, ‖((Ring.choose ((k : ℝ) + lam - 1) k : ℝ) : ℂ) * z ^ k‖ =
        Ring.choose ((k : ℝ) + lam - 1) k * |α| ^ k by
      intro k; rw [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (ring_choose_lam_pos hlam k).le, hz_norm]]
    exact summable_ring_choose_mul_pow hlam (abs_nonneg α) hα

/-- **Gegenbauer polynomial generating function** for $0 < \lambda$, $|\alpha| < 1$, and
$\theta \in \mathbb{R}$:
$$\sum_{n=0}^\infty \alpha^n\,C_n^\lambda(\cos\theta)
  = (1 + \alpha^2 - 2\alpha\cos\theta)^{-\lambda}.$$ -/
theorem hasSum_pow_mul_gegenbauerPoly_cos {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα : |α| < 1)
    (θ : ℝ) :
    HasSum (fun n : ℕ ↦ α ^ n * (Polynomial.gegenbauerPoly ℝ lam n).eval (Real.cos θ))
      (1 / (1 + α ^ 2 - 2 * α * Real.cos θ) ^ lam) := by
  let a : ℕ → ℝ := fun k ↦ Ring.choose ((k : ℝ) + lam - 1) k
  let z₁ : ℂ := (α : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
  let z₂ : ℂ := (α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  obtain ⟨hs₁, hnorm₁⟩ := hasSum_ring_choose_mul_cexp (psi := -θ) hlam hα
  obtain ⟨hs₂, hnorm₂⟩ := hasSum_ring_choose_mul_cexp (psi := θ) hlam hα
  have hprod := hasSum_sum_range_mul_of_summable_norm hnorm₁ hnorm₂
  rw [hs₁.tsum_eq, hs₂.tsum_eq] at hprod
  have hre := Complex.reCLM.hasSum hprod
  have hlhs (n : ℕ) :
      Complex.reCLM (∑ k ∈ range (n + 1), (((a k : ℝ) : ℂ) * z₁ ^ k) *
        (((a (n - k) : ℝ) : ℂ) * z₂ ^ (n - k))) =
      α ^ n * (Polynomial.gegenbauerPoly ℝ lam n).eval (Real.cos θ) := by
    rw [map_sum, Polynomial.gegenbauerPoly_eval_cos_eq_sum, mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpow_z : z₁ ^ k * z₂ ^ (n - k) =
        ((α ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℤ) - 2 * (k : ℤ)) * θ : ℝ) * Complex.I) := by
      dsimp only [z₁, z₂]; rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      calc ((α : ℂ) ^ k * Complex.exp ((k : ℂ) * (((-θ : ℝ) : ℂ) * Complex.I))) *
              ((α : ℂ) ^ (n - k) * Complex.exp (((n - k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)))
        _ = ((α : ℂ) ^ k * (α : ℂ) ^ (n - k)) *
              Complex.exp ((k : ℂ) * (((-θ : ℝ) : ℂ) * Complex.I) +
                ((n - k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) := by rw [Complex.exp_add]; ring
        _ = ((α ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℤ) - 2 * (k : ℤ)) * θ : ℝ) * Complex.I) := by
            rw [← pow_add, Nat.add_sub_of_le hkn, Complex.ofReal_pow]
            congr 2; rw [Nat.cast_sub hkn]; push_cast; ring
    have hterm : (((a k : ℝ) : ℂ) * z₁ ^ k) * (((a (n - k) : ℝ) : ℂ) * z₂ ^ (n - k)) =
        (((a k * a (n - k) * α ^ n : ℝ) : ℂ)) *
          Complex.exp ((((n : ℤ) - 2 * (k : ℤ)) * θ : ℝ) * Complex.I) := by
      calc (((a k : ℝ) : ℂ) * z₁ ^ k) * (((a (n - k) : ℝ) : ℂ) * z₂ ^ (n - k))
        _ = (((a k : ℝ) : ℂ) * ((a (n - k) : ℝ) : ℂ)) * (z₁ ^ k * z₂ ^ (n - k)) := by ring
        _ = (((a k * a (n - k) * α ^ n : ℝ) : ℂ)) *
              Complex.exp ((((n : ℤ) - 2 * (k : ℤ)) * θ : ℝ) * Complex.I) := by
            rw [hpow_z]; push_cast; ring
    rw [hterm]; change ((((a k * a (n - k) * α ^ n : ℝ) : ℂ)) *
      Complex.exp ((((n : ℤ) - 2 * (k : ℤ)) * θ : ℝ) * Complex.I)).re = _
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; dsimp only [a]; ring
  have hrhs : Complex.reCLM ((1 / (1 - z₁) ^ (lam : ℂ)) * (1 / (1 - z₂) ^ (lam : ℂ))) =
      1 / (1 + α ^ 2 - 2 * α * Real.cos θ) ^ lam := by
    let w : ℂ := 1 - z₂
    have hw_re : 0 < w.re := by
      dsimp only [w, z₂]; rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
      have : α * Real.cos θ ≤ |α| := (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg α) (Real.abs_cos_le_one θ))
      linarith
    have hconj_w : 1 - z₁ = starRingEnd ℂ w := by
      apply Complex.ext
      · dsimp only [w, z₁, z₂]; simp only [Complex.sub_re, Complex.one_re, Complex.conj_re,
          Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      · dsimp only [w, z₁, z₂]; simp only [Complex.sub_im, Complex.one_im, Complex.conj_im,
          Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
    have hprod_cpow : (1 - z₁) ^ (lam : ℂ) * w ^ (lam : ℂ) =
        (((1 + α ^ 2 - 2 * α * Real.cos θ) ^ lam : ℝ) : ℂ) := by
      rw [hconj_w, Complex.conj_cpow w (lam : ℂ)
          (fun hpi ↦ by linarith [(Complex.arg_eq_pi_iff.mp hpi).1]),
        Complex.conj_ofReal, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_cpow_real, ← Real.rpow_natCast (‖w‖ ^ lam) 2, ← Real.rpow_mul (norm_nonneg w),
        mul_comm lam, Real.rpow_mul (norm_nonneg w), Real.rpow_natCast, ← Complex.normSq_eq_norm_sq]
      congr 2; dsimp only [w, z₂]
      rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]; linear_combination α ^ 2 * Real.sin_sq_add_cos_sq θ
    have hdiv_eq : (1 / (1 - z₁) ^ (lam : ℂ)) * (1 / (1 - z₂) ^ (lam : ℂ)) =
        (((1 / (1 + α ^ 2 - 2 * α * Real.cos θ) ^ lam : ℝ) : ℂ)) := by
      change (1 / (1 - z₁) ^ (lam : ℂ)) * (1 / w ^ (lam : ℂ)) = _
      rw [one_div_mul_one_div, hprod_cpow, Complex.ofReal_div, Complex.ofReal_one]
    rw [hdiv_eq]; exact Complex.ofReal_re _
  exact hrhs ▸ hre.congr_fun fun n ↦ (hlhs n).symm

/-- **Gegenbauer generating-function expansion** for the multiquadratic $d$-Schoenberg
coefficients ($d \ge 2$, $\theta \in \mathbb{R}$):
$$\sum_{n=0}^\infty b_n(i, j)\,\frac{C_n^{(d-1)/2}(\cos\theta)}{C_n^{(d-1)/2}(1)}
  = \rho_{i,j}\,\sigma_i\,\sigma_j\,
    \frac{(1 - \alpha_{i,j})^{d - 1}}
      {(1 + \alpha_{i,j}^2 - 2\alpha_{i,j}\cos\theta)^{(d - 1)/2}}.$$ -/
theorem hasSum_multiquadraticSchoenbergEntry_gegenbauer {d : ℕ} (hd : 2 ≤ d)
    (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) (hα₁₁ : |α₁₁| < 1) (hα₂₂ : |α₂₂| < 1) (hα₁₂ : |α₁₂| < 1)
    (i j : Fin 2) (θ : ℝ) :
    HasSum
      (fun n : ℕ ↦
        multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j *
          ((Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval (Real.cos θ) /
            (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval 1))
      (multiquadraticExactKernel d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j θ) := by
  let α := multiquadraticAlpha α₁₁ α₂₂ α₁₂ i j
  have hα : |α| < 1 := by fin_cases i <;> fin_cases j <;> simp [α, hα₁₁, hα₂₂, hα₁₂]
  have hlam : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
  have hgen := (hasSum_pow_mul_gegenbauerPoly_cos hlam hα θ).mul_left
    (multiquadraticRho ρ₁₂ i j * multiquadraticSigma σ₁ σ₂ i * multiquadraticSigma σ₁ σ₂ j *
      (1 - α) ^ (d - 1))
  rw [show multiquadraticRho ρ₁₂ i j * multiquadraticSigma σ₁ σ₂ i * multiquadraticSigma σ₁ σ₂ j *
      (1 - α) ^ (d - 1) * (1 / (1 + α ^ 2 - 2 * α * Real.cos θ) ^ (((d : ℝ) - 1) / 2)) =
    multiquadraticExactKernel d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j θ by
      dsimp only [multiquadraticExactKernel, α]; ring] at hgen
  refine hgen.congr_fun fun n ↦ ?_
  have heval1 : (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval 1 =
      ((d + n - 2).choose n : ℝ) := by
    rw [Polynomial.eval_one_gegenbauerPoly,
      show (n : ℝ) + 2 * (((d : ℝ) - 1) / 2) - 1 = ((d + n - 2 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 2 ≤ d + n)]; push_cast; ring, Ring.choose_natCast]
  rw [multiquadraticSchoenbergEntry_def, heval1]; dsimp only [α]
  field_simp [(Nat.cast_pos.mpr (Nat.choose_pos (by omega : n ≤ d + n - 2))).ne']

/-- At $d = 3$, the exact multiquadratic kernel coincides with literal Eq. (11). -/
theorem multiquadraticExactKernel_three_eq_literal (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (i j : Fin 2) (θ : ℝ) :
    multiquadraticExactKernel 3 α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j θ =
      multiquadraticLiteralKernel α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j θ := by
  dsimp only [multiquadraticExactKernel, multiquadraticLiteralKernel]
  rw [show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num, Real.rpow_one]

/-- **Counterexample at $d = 2$**: For valid multiquadratic parameters on $\mathbb{S}^2$,
literal Eq. (11) disagrees with the true multiquadratic Schoenberg kernel
(e.g., at $d = 2, i = j = 0, \theta = \pi$ with $\alpha_{11} = \alpha_{22} = 1/2$,
$\alpha_{12} = 1/4$, $\rho_{12} = 1/2$, $\sigma_1 = \sigma_2 = 1$, the Schoenberg kernel
evaluates to $1/3$ whereas literal Eq. (11) evaluates to $1/9$). -/
theorem multiquadratic_d2_ne_literal_counterexample :
    IsValidMultiquadraticParams 2 (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 1 ∧
    multiquadraticExactKernel 2 (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 1 0 0 Real.pi = 1 / 3 ∧
    multiquadraticLiteralKernel (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 1 0 0 Real.pi = 1 / 9 ∧
    multiquadraticExactKernel 2 (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 1 0 0 Real.pi ≠
      multiquadraticLiteralKernel (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 1 0 0 Real.pi := by
  have h1 :
      multiquadraticExactKernel 2 (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 1 0 0 Real.pi = 1 / 3 := by
    dsimp only [multiquadraticExactKernel]
    simp only [multiquadraticAlpha_zero_zero, multiquadraticRho_zero_zero,
      multiquadraticSigma_zero, Real.cos_pi]
    rw [show (1 : ℝ) + (1 / 2) ^ 2 - 2 * (1 / 2) * (-1) = (3 / 2) ^ 2 by norm_num,
      show (((2 : ℕ) : ℝ) - 1) / 2 = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num)]; norm_num
  have h2 :
      multiquadraticLiteralKernel (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 1 0 0 Real.pi = 1 / 9 := by
    dsimp only [multiquadraticLiteralKernel]
    simp only [multiquadraticAlpha_zero_zero, multiquadraticRho_zero_zero,
      multiquadraticSigma_zero, Real.cos_pi]; norm_num
  refine ⟨?_, h1, h2, by rw [h1, h2]; norm_num⟩
  rw [IsValidMultiquadraticParams_def]
  refine ⟨le_rfl, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, zero_lt_one, zero_lt_one,
    by rw [← sq, Real.sqrt_sq (by norm_num)]; norm_num, by norm_num⟩

end Proposition33

/-! ### Section 3: Proposition 3.4 (Equivalence criterion for bivariate multiquadratic fields) -/

section Proposition34

/-- Inverse square root $B^{-1/2}$ of a strictly positive self-adjoint operator $B$ on
$\mathbb{R}^2$. -/
def posOpInvSqrt (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Ring.inverse (CFC.sqrt B)

/-- Definitional unfolding of `posOpInvSqrt`. -/
theorem posOpInvSqrt_def (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    posOpInvSqrt B = Ring.inverse (CFC.sqrt B) := by unfold posOpInvSqrt; rfl

private lemma isUnit_cfc_sqrt_of_pos {B : Op2} (hB_pos : B.IsPositive)
    (hB_ker : LinearMap.ker B.toLinearMap = ⊥) : IsUnit (CFC.sqrt B) := by
  have hsq : CFC.sqrt B * CFC.sqrt B = B :=
    CFC.sqrt_mul_sqrt_self B (ContinuousLinearMap.nonneg_iff_isPositive.mpr hB_pos)
  have hinj : Function.Injective (CFC.sqrt B : Op2) := by
    intro u v huv
    have hsub : (CFC.sqrt B) (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hzero : (CFC.sqrt B) 0 = 0 := map_zero (CFC.sqrt B)
    have hBsub : B (u - v) = 0 := by
      calc B (u - v) = (CFC.sqrt B * CFC.sqrt B : Op2) (u - v) :=
            congrArg (fun A : Op2 ↦ A (u - v)) hsq.symm
        _ = (CFC.sqrt B : Op2) ((CFC.sqrt B : Op2) (u - v)) := rfl
        _ = 0 := (congrArg (CFC.sqrt B : Op2) hsub).trans hzero
    have hmem : u - v ∈ LinearMap.ker B.toLinearMap := hBsub
    rwa [hB_ker, Submodule.mem_bot, sub_eq_zero] at hmem
  let e := (LinearEquiv.ofBijective (CFC.sqrt B).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  exact ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap,
    ContinuousLinearMap.ext fun v ↦ e.apply_symm_apply v,
    ContinuousLinearMap.ext fun v ↦ e.symm_apply_apply v⟩, rfl⟩

private lemma cfc_sqrt_comp_posOpInvSqrt {B : Op2} (hB_pos : B.IsPositive)
    (hB_ker : LinearMap.ker B.toLinearMap = ⊥) :
    CFC.sqrt B ∘L posOpInvSqrt B = ContinuousLinearMap.id ℝ _ :=
  Ring.mul_inverse_cancel (CFC.sqrt B) (isUnit_cfc_sqrt_of_pos hB_pos hB_ker)

private lemma posOpInvSqrt_comp_cfc_sqrt {B : Op2} (hB_pos : B.IsPositive)
    (hB_ker : LinearMap.ker B.toLinearMap = ⊥) :
    posOpInvSqrt B ∘L CFC.sqrt B = ContinuousLinearMap.id ℝ _ :=
  Ring.inverse_mul_cancel (CFC.sqrt B) (isUnit_cfc_sqrt_of_pos hB_pos hB_ker)

private lemma isSelfAdjoint_cfc_sqrt (B : Op2) : IsSelfAdjoint (CFC.sqrt B) := by
  change star (CFC.sqrt B) = CFC.sqrt B; rw [CFC.sqrt_eq_cfc, ← cfc_star]; rfl

private lemma isSelfAdjoint_posOpInvSqrt {B : Op2} (hB_pos : B.IsPositive)
    (hB_ker : LinearMap.ker B.toLinearMap = ⊥) : IsSelfAdjoint (posOpInvSqrt B) := by
  have hu := isUnit_cfc_sqrt_of_pos hB_pos hB_ker
  have hmul : CFC.sqrt B * posOpInvSqrt B = 1 := Ring.mul_inverse_cancel _ hu
  have hsa : star (CFC.sqrt B) = CFC.sqrt B := (isSelfAdjoint_cfc_sqrt B).star_eq
  change star (posOpInvSqrt B) = posOpInvSqrt B
  calc star (posOpInvSqrt B)
    _ = star (posOpInvSqrt B) * (CFC.sqrt B * posOpInvSqrt B) := by rw [hmul, mul_one]
    _ = (star (posOpInvSqrt B) * star (CFC.sqrt B)) * posOpInvSqrt B := by rw [hsa, mul_assoc]
    _ = star (CFC.sqrt B * posOpInvSqrt B) * posOpInvSqrt B := by rw [star_mul]
    _ = posOpInvSqrt B := by rw [hmul, star_one, one_mul]

private lemma isSelfAdjoint_inner {T : Op2} (hT : IsSelfAdjoint T) (x y : Vec2) :
    ⟪T x, y⟫ = ⟪x, T y⟫ := by
  calc ⟪T x, y⟫ = ⟪x, ContinuousLinearMap.adjoint T y⟫ :=
        (ContinuousLinearMap.adjoint_inner_right T x y).symm
    _ = ⟪x, star T y⟫ := by rw [← ContinuousLinearMap.star_eq_adjoint]
    _ = ⟪x, T y⟫ := by rw [hT.star_eq]

private lemma posOpInvSqrt_comp_self_eq_invMatrix {d : ℕ} {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ}
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (l : ℕ) :
    let B := multiquadraticSchoenbergOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
    let b00 := multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 0
    let b11 := multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 1 1
    let b01 := multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 1
    let detB := b00 * b11 - b01 ^ 2
    posOpInvSqrt B ∘L posOpInvSqrt B =
      (Matrix.toEuclideanLin
        !![b11 / detB, -b01 / detB; -b01 / detB, b00 / detB]).toContinuousLinearMap := by
  intro B b00 b11 b01 detB
  let B_inv := (Matrix.toEuclideanLin
    !![b11 / detB, -b01 / detB; -b01 / detB, b00 / detB]).toContinuousLinearMap
  have hdet : detB ≠ 0 := (multiquadraticSchoenbergEntry_det_pos h l).ne'
  have hBB : B ∘L B_inv = ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
    have hsym := multiquadraticSchoenbergEntry_symm d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 1 0
    fin_cases i <;>
      simp [B, B_inv, multiquadraticSchoenbergOp_apply_coord, Matrix.vecHead, Matrix.vecTail,
        Fin.sum_univ_two, hsym, b00, b11, b01] <;> field_simp [hdet] <;> ring
  have hpos := isPositive_multiquadraticSchoenbergOp h l
  have hker := ker_multiquadraticSchoenbergOp_eq_bot h l
  have hsq : CFC.sqrt B ∘L CFC.sqrt B = B :=
    CFC.sqrt_mul_sqrt_self B (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)
  have hinv := posOpInvSqrt_comp_cfc_sqrt hpos hker
  have hstep : (posOpInvSqrt B ∘L posOpInvSqrt B) ∘L B = ContinuousLinearMap.id ℝ _ := by
    ext v; have h1 : B v = (CFC.sqrt B) ((CFC.sqrt B) v) := congrArg (fun A ↦ A v) hsq.symm
    have h2 (w : Vec2) : posOpInvSqrt B ((CFC.sqrt B) w) = w := congrArg (fun A ↦ A w) hinv
    rw [comp_apply, comp_apply, h1, h2 (CFC.sqrt B v), h2 v, id_apply]
  calc posOpInvSqrt B ∘L posOpInvSqrt B
    _ = (posOpInvSqrt B ∘L posOpInvSqrt B) ∘L (B ∘L B_inv) := by rw [hBB, comp_id]
    _ = ((posOpInvSqrt B ∘L posOpInvSqrt B) ∘L B) ∘L B_inv := by simp only [comp_assoc]
    _ = B_inv := by rw [hstep, id_comp]

private lemma clm_fin2_mem_traceClass (A : Op2) :
    A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge Vec2 Vec2).finiteSubmodule := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  have hA :
      A = (Matrix.toEuclideanLin (Matrix.of fun i j ↦ ⟪e i, A (e j)⟫)).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext j; fin_cases j <;> simp [EuclideanSpace.single]
    rw [toEuclideanLin_toCLM_apply]; conv_lhs => rw [hv]
    fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply, Fin.sum_univ_two,
      PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply] <;> ring
  rw [hA]; exact toEuclideanLin_toCLM_mem_traceClass _

private lemma sq_hilbertSchmidtNorm_eq_trace_sq {T : Op2} (hT : IsSelfAdjoint T) :
    T.hilbertSchmidtNorm ^ 2 = (T ∘L T).operatorTrace := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  have hlhs : T.hilbertSchmidtNorm ^ 2 =
      ⟪e 0, T (e 0)⟫ ^ 2 + ⟪e 1, T (e 0)⟫ ^ 2 + (⟪e 0, T (e 1)⟫ ^ 2 + ⟪e 1, T (e 1)⟫ ^ 2) := by
    rw [T.sq_hilbertSchmidtNorm e, T.hilbertSchmidtEnergy_eq_tsum_tsum e e, tsum_fintype,
      Fin.sum_univ_two, tsum_fintype, tsum_fintype, Fin.sum_univ_two, Fin.sum_univ_two,
      ENNReal.toReal_add (by simp [ENNReal.add_eq_top, ENNReal.pow_eq_top_iff])
        (by simp [ENNReal.add_eq_top, ENNReal.pow_eq_top_iff]),
      ENNReal.toReal_add (by simp [ENNReal.pow_eq_top_iff]) (by simp [ENNReal.pow_eq_top_iff]),
      ENNReal.toReal_add (by simp [ENNReal.pow_eq_top_iff]) (by simp [ENNReal.pow_eq_top_iff])]
    simp [ENNReal.toReal_pow, Real.norm_eq_abs, sq_abs]
  have hrhs : (T ∘L T).operatorTrace =
      ⟪e 0, T (e 0)⟫ ^ 2 + ⟪e 1, T (e 0)⟫ ^ 2 + (⟪e 0, T (e 1)⟫ ^ 2 + ⟪e 1, T (e 1)⟫ ^ 2) := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (clm_fin2_mem_traceClass _) e, tsum_fintype, Fin.sum_univ_two, comp_apply, comp_apply]
    have hdecomp (i : Fin 2) : T (e i) = ⟪e 0, T (e i)⟫ • e 0 + ⟪e 1, T (e i)⟫ • e 1 := by
      refine PiLp.ext fun k ↦ ?_; fin_cases k <;> fin_cases i <;>
        simp [e, EuclideanSpace.basisFun_apply, PiLp.inner_apply, EuclideanSpace.single,
          PiLp.single_apply]
    have h01 : ⟪e 1, T (e 0)⟫ = ⟪e 0, T (e 1)⟫ :=
      (real_inner_comm (T (e 0)) (e 1)).trans (isSelfAdjoint_inner hT (e 0) (e 1))
    conv_lhs => rw [hdecomp 0, hdecomp 1]
    simp only [map_add, map_smul, inner_add_right, inner_smul_right, h01]; ring
  rw [hlhs, hrhs]

private lemma abs_inner_diag_le_hilbertSchmidtNorm_mul_entry {d : ℕ}
    {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ} (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    (l : ℕ) (D : Op2) (i : Fin 2) :
    let B := multiquadraticSchoenbergOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
    let u := (CFC.sqrt B) (EuclideanSpace.single i 1)
    |⟪D u, u⟫| ≤
      D.hilbertSchmidtNorm * multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i i := by
  intro B u
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_multiquadraticSchoenbergOp h l))
  have hunorm : ‖u‖ ^ 2 = multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i i := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [u]
    calc ⟪(CFC.sqrt B) (EuclideanSpace.single i 1), (CFC.sqrt B) (EuclideanSpace.single i 1)⟫
      _ = ⟪(CFC.sqrt B) ((CFC.sqrt B) (EuclideanSpace.single i 1)), EuclideanSpace.single i 1⟫ :=
          (isSelfAdjoint_inner (isSelfAdjoint_cfc_sqrt B) _ _).symm
      _ = ⟪(CFC.sqrt B * CFC.sqrt B) (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ := rfl
      _ = multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i i := by
          rw [hsq, inner_multiquadraticSchoenbergOp_single]
  have hfin : D.hilbertSchmidtEnergy e ≠ ∞ := by
    rw [D.hilbertSchmidtEnergy_eq_tsum_tsum e e, tsum_fintype, Fin.sum_univ_two]
    simp [tsum_fintype, Fin.sum_univ_two, ENNReal.add_eq_top, ENNReal.pow_eq_top_iff]
  calc |⟪D u, u⟫|
    _ ≤ ‖D u‖ * ‖u‖ := abs_real_inner_le_norm (D u) u
    _ ≤ (‖D‖ * ‖u‖) * ‖u‖ := by gcongr; exact D.le_opNorm u
    _ = ‖D‖ * ‖u‖ ^ 2 := by ring
    _ ≤ D.hilbertSchmidtNorm * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (D.norm_le_hilbertSchmidtNorm e hfin) (sq_nonneg _)
    _ = D.hilbertSchmidtNorm * multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i i := by
        rw [hunorm]

private lemma tendsto_zero_of_sq_le_summable {f g : ℕ → ℝ} (hg : Summable g)
    (hfg : ∀ l, f l ^ 2 ≤ g l) : Tendsto f atTop (𝓝 0) := by
  have ht := tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hg.tendsto_atTop_zero (fun _ ↦ norm_nonneg _)
    fun l ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hfg l)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp ht; rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun l ↦ by simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma marginal_params_eq_of_summable {d : ℕ}
    {α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ : ℝ}
    (h₁ : IsValidMultiquadraticParams d α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁)
    (h₂ : IsValidMultiquadraticParams d α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂)
    (hsumm : Summable (fun l : ℕ ↦
      (sphericalHarmonicDim d l : ℝ) *
        (posOpInvSqrt (multiquadraticSchoenbergOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂) ∘L
          multiquadraticSchoenbergOp d l α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ ∘L
          posOpInvSqrt (multiquadraticSchoenbergOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂) -
          ContinuousLinearMap.id ℝ Vec2).hilbertSchmidtNorm ^ 2)) :
    σ₁₁ = σ₁₂ ∧ σ₂₁ = σ₂₂ ∧ α₁₁₁ = α₁₁₂ ∧ α₂₂₁ = α₂₂₂ := by
  have hd : 2 ≤ d := h₁.1
  have hdiag (i : Fin 2) :
      multiquadraticSigma σ₁₁ σ₂₁ i = multiquadraticSigma σ₁₂ σ₂₂ i ∧
      multiquadraticAlpha α₁₁₁ α₂₂₁ α₁₂₁ i i = multiquadraticAlpha α₁₁₂ α₂₂₂ α₁₂₂ i i := by
    let b₁ (l : ℕ) := multiquadraticSchoenbergEntry d l α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ i i
    let b₂ (l : ℕ) := multiquadraticSchoenbergEntry d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ i i
    have hb₂_pos (l : ℕ) : 0 < b₂ l := multiquadraticSchoenbergEntry_diag_pos h₂ l i
    have hsq_le (l : ℕ) :
        (b₁ l / b₂ l - 1) ^ 2 ≤
          (sphericalHarmonicDim d l : ℝ) *
            (posOpInvSqrt (multiquadraticSchoenbergOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂) ∘L
              multiquadraticSchoenbergOp d l α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ ∘L
              posOpInvSqrt (multiquadraticSchoenbergOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂) -
              ContinuousLinearMap.id ℝ Vec2).hilbertSchmidtNorm ^ 2 := by
      let B₂ := multiquadraticSchoenbergOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂
      let B₁ := multiquadraticSchoenbergOp d l α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁
      let R := posOpInvSqrt B₂
      let D := R ∘L B₁ ∘L R - ContinuousLinearMap.id ℝ Vec2
      let ei := EuclideanSpace.single i (1 : ℝ)
      let u := (CFC.sqrt B₂) ei
      have hpos₂ := isPositive_multiquadraticSchoenbergOp h₂ l
      have hker₂ := ker_multiquadraticSchoenbergOp_eq_bot h₂ l
      have hRu : R u = ei := congrArg (fun A ↦ A ei) (posOpInvSqrt_comp_cfc_sqrt hpos₂ hker₂)
      have hsq₂ : CFC.sqrt B₂ * CFC.sqrt B₂ = B₂ := CFC.sqrt_mul_sqrt_self B₂
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos₂)
      have hinner : ⟪D u, u⟫ = b₁ l - b₂ l := by
        have h1 : ⟪R (B₁ (R u)), u⟫ = b₁ l := by
          rw [hRu, isSelfAdjoint_inner (isSelfAdjoint_posOpInvSqrt hpos₂ hker₂) (B₁ ei) u,
            hRu, inner_multiquadraticSchoenbergOp_single]
        have h2 : ⟪u, u⟫ = b₂ l := by
          calc ⟪(CFC.sqrt B₂) ei, (CFC.sqrt B₂) ei⟫
            _ = ⟪(CFC.sqrt B₂) ((CFC.sqrt B₂) ei), ei⟫ :=
                (isSelfAdjoint_inner (isSelfAdjoint_cfc_sqrt B₂) _ _).symm
            _ = ⟪(CFC.sqrt B₂ * CFC.sqrt B₂) ei, ei⟫ := rfl
            _ = b₂ l := by rw [hsq₂, inner_multiquadraticSchoenbergOp_single]
        change ⟪R (B₁ (R u)) - u, u⟫ = b₁ l - b₂ l; rw [inner_sub_left, h1, h2]
      have habs : |⟪D u, u⟫| ≤ D.hilbertSchmidtNorm * b₂ l :=
        abs_inner_diag_le_hilbertSchmidtNorm_mul_entry h₂ l D i
      rw [hinner] at habs
      have hdiv_le : |b₁ l / b₂ l - 1| ≤ D.hilbertSchmidtNorm := by
        rw [show b₁ l / b₂ l - 1 = (b₁ l - b₂ l) / b₂ l by field_simp [(hb₂_pos l).ne'],
          abs_div, abs_of_pos (hb₂_pos l)]; exact (div_le_iff₀ (hb₂_pos l)).mpr habs
      have hdim1 : (1 : ℝ) ≤ (sphericalHarmonicDim d l : ℝ) := by
        exact_mod_cast one_le_sphericalHarmonicDim (by omega : 1 ≤ d) l
      calc (b₁ l / b₂ l - 1) ^ 2
        _ = |b₁ l / b₂ l - 1| ^ 2 := (sq_abs _).symm
        _ ≤ D.hilbertSchmidtNorm ^ 2 := by gcongr
        _ ≤ (sphericalHarmonicDim d l : ℝ) * D.hilbertSchmidtNorm ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) hdim1
    have hlim0 := tendsto_zero_of_sq_le_summable hsumm hsq_le
    have hlim1 : Tendsto (fun l : ℕ ↦ b₁ l / b₂ l) atTop (𝓝 1) := by
      simpa using hlim0.add (tendsto_const_nhds (x := (1 : ℝ)))
    let s₁ := multiquadraticSigma σ₁₁ σ₂₁ i; let s₂ := multiquadraticSigma σ₁₂ σ₂₂ i
    let a₁ := multiquadraticAlpha α₁₁₁ α₂₂₁ α₁₂₁ i i
    let a₂ := multiquadraticAlpha α₁₁₂ α₂₂₂ α₁₂₂ i i
    have hs₁ : 0 < s₁ := by fin_cases i <;> simp [s₁, h₁.2.2.2.2.2.1, h₁.2.2.2.2.2.2.1]
    have hs₂ : 0 < s₂ := by fin_cases i <;> simp [s₂, h₂.2.2.2.2.2.1, h₂.2.2.2.2.2.2.1]
    have ha₁ : 0 < a₁ ∧ a₁ < 1 := by fin_cases i <;> simp [a₁, h₁.2.1, h₁.2.2.1]
    have ha₂ : 0 < a₂ ∧ a₂ < 1 := by fin_cases i <;> simp [a₂, h₂.2.1, h₂.2.2.1]
    let c : ℝ := (s₁ ^ 2 * (1 - a₁) ^ (d - 1)) / (s₂ ^ 2 * (1 - a₂) ^ (d - 1))
    let r : ℝ := a₁ / a₂
    have hc_pos : 0 < c := by
      have : 0 < 1 - a₁ := sub_pos.mpr ha₁.2; have : 0 < 1 - a₂ := sub_pos.mpr ha₂.2; positivity
    have hr_pos : 0 < r := div_pos ha₁.1 ha₂.1
    have hratio_eq (l : ℕ) : b₁ l / b₂ l = c * r ^ l := by
      dsimp only [b₁, b₂, c, r, s₁, s₂, a₁, a₂]
      rw [multiquadraticSchoenbergEntry_def, multiquadraticSchoenbergEntry_def,
        multiquadraticRho_def, multiquadraticRho_def]; simp only [↓reduceIte]
      have hcho : ((d + l - 2).choose l : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
      have h1a₂ : (1 - multiquadraticAlpha α₁₁₂ α₂₂₂ α₁₂₂ i i) ^ (d - 1) ≠ 0 :=
        pow_ne_zero _ (sub_pos.mpr ha₂.2).ne'
      have ha₂l : (multiquadraticAlpha α₁₁₂ α₂₂₂ α₁₂₂ i i) ^ l ≠ 0 := pow_ne_zero _ ha₂.1.ne'
      rw [div_pow]; field_simp [hcho, hs₂.ne', h1a₂, ha₂l]
    have hlim_cr : Tendsto (fun l : ℕ ↦ c * r ^ l) atTop (𝓝 1) := hlim1.congr hratio_eq
    have hlim_step : Tendsto (fun l : ℕ ↦ (c * r ^ (l + 1)) / (c * r ^ l)) atTop (𝓝 1) := by
      have hdiv := (hlim_cr.comp (tendsto_add_atTop_nat 1)).div hlim_cr one_ne_zero
      rwa [div_one] at hdiv
    have hlim_r : Tendsto (fun _ : ℕ ↦ r) atTop (𝓝 1) :=
      hlim_step.congr fun l ↦ by rw [pow_succ]; field_simp [hc_pos.ne', (pow_pos hr_pos l).ne']
    have hr1 : r = 1 := tendsto_nhds_unique tendsto_const_nhds hlim_r
    have ha_eq : a₁ = a₂ := (div_eq_one_iff_eq ha₂.1.ne').mp hr1
    have hc1 : c = 1 :=
      (tendsto_nhds_unique (hlim_cr.congr fun l ↦ by simp [hr1]) tendsto_const_nhds).symm
    have hs_sq : s₁ ^ 2 = s₂ ^ 2 := by
      dsimp only [c] at hc1; rw [ha_eq] at hc1
      have h1a : (1 - a₂) ^ (d - 1) ≠ 0 := pow_ne_zero _ (sub_pos.mpr ha₂.2).ne'
      exact mul_right_cancel₀ h1a
        ((div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero 2 hs₂.ne') h1a)).mp hc1)
    exact ⟨(sq_eq_sq₀ hs₁.le hs₂.le).mp hs_sq, ha_eq⟩
  exact ⟨by simpa using (hdiag 0).1, by simpa using (hdiag 1).1,
    by simpa using (hdiag 0).2, by simpa using (hdiag 1).2⟩

/-- Canonical correlation $\xi_l = b_l(0, 1) / \sqrt{b_l(0, 0)\,b_l(1, 1)}$ at degree $l$. -/
def multiquadraticCanonicalCorr (d l : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) : ℝ :=
  multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 1 /
    √(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 0 *
      multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 1 1)

/-- Definitional unfolding of `multiquadraticCanonicalCorr`. -/
theorem multiquadraticCanonicalCorr_def (d l : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    multiquadraticCanonicalCorr d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ =
      multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 1 /
        √(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 0 *
          multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 1 1) := by
  unfold multiquadraticCanonicalCorr; rfl

private lemma multiquadraticCanonicalCorr_eq {d : ℕ} {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ}
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (l : ℕ) :
    let γ := ρ₁₂ * (((1 - α₁₂) ^ 2 / ((1 - α₁₁) * (1 - α₂₂))) ^ (((d : ℝ) - 1) / 2))
    let q := α₁₂ / √(α₁₁ * α₂₂)
    multiquadraticCanonicalCorr d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ = γ * q ^ l ∧
    0 < γ ∧ γ < 1 ∧ 0 < q ∧ q ≤ 1 ∧ (q = 1 ↔ α₁₂ = √(α₁₁ * α₂₂)) := by
  rcases h with ⟨hd, ⟨hα₁₁_0, hα₁₁_1⟩, ⟨hα₂₂_0, hα₂₂_1⟩, ⟨hα₁₂_0, hα₁₂_1⟩,
    ⟨hρ_0, _⟩, hσ₁, hσ₂, hα_le, hρ_lt⟩
  intro γ q
  have h1α₁₁ : 0 < 1 - α₁₁ := sub_pos.mpr hα₁₁_1
  have h1α₂₂ : 0 < 1 - α₂₂ := sub_pos.mpr hα₂₂_1
  have h1α₁₂ : 0 < 1 - α₁₂ := sub_pos.mpr hα₁₂_1
  have hsqrt_a : 0 < √(α₁₁ * α₂₂) := Real.sqrt_pos.mpr (mul_pos hα₁₁_0 hα₂₂_0)
  have hγ_lt1 : γ < 1 := by
    have hmul := mul_lt_mul_of_pos_right hρ_lt
      (by positivity : 0 < (((1 - α₁₂) ^ 2 / ((1 - α₁₁) * (1 - α₂₂))) ^ (((d : ℝ) - 1) / 2)))
    have hprod1 :
        ((((1 - α₁₁) * (1 - α₂₂)) / (1 - α₁₂) ^ 2) ^ (((d : ℝ) - 1) / 2)) *
          (((1 - α₁₂) ^ 2 / ((1 - α₁₁) * (1 - α₂₂))) ^ (((d : ℝ) - 1) / 2)) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show (((1 - α₁₁) * (1 - α₂₂)) / (1 - α₁₂) ^ 2) *
          ((1 - α₁₂) ^ 2 / ((1 - α₁₁) * (1 - α₂₂))) = 1 by
            field_simp [h1α₁₁.ne', h1α₂₂.ne', h1α₁₂.ne'], Real.one_rpow]
    simpa [γ, mul_assoc, hprod1] using hmul
  refine ⟨?_, by dsimp only [γ]; positivity, hγ_lt1, div_pos hα₁₂_0 hsqrt_a,
    (div_le_one hsqrt_a).mpr hα_le, div_eq_one_iff_eq hsqrt_a.ne'⟩
  rw [multiquadraticCanonicalCorr_def, multiquadraticSchoenbergEntry_def,
    multiquadraticSchoenbergEntry_def, multiquadraticSchoenbergEntry_def]
  simp only [multiquadraticRho_zero_zero, multiquadraticRho_one_one, multiquadraticRho_zero_one,
    multiquadraticSigma_zero, multiquadraticSigma_one, multiquadraticAlpha_zero_zero,
    multiquadraticAlpha_one_one, multiquadraticAlpha_zero_one]
  have hcho : 0 < ((d + l - 2).choose l : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hprod_eq :
      (1 * σ₁ * σ₁ * ((d + l - 2).choose l : ℝ) * α₁₁ ^ l * (1 - α₁₁) ^ (d - 1)) *
        (1 * σ₂ * σ₂ * ((d + l - 2).choose l : ℝ) * α₂₂ ^ l * (1 - α₂₂) ^ (d - 1)) =
      (((d + l - 2).choose l : ℝ) * σ₁ * σ₂ * (√(α₁₁ * α₂₂)) ^ l *
        (((1 - α₁₁) * (1 - α₂₂)) ^ (((d : ℝ) - 1) / 2))) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm l 2, pow_mul,
      Real.sq_sqrt (mul_nonneg hα₁₁_0.le hα₂₂_0.le), rpow_half_sq (by positivity) (by omega),
      mul_pow, mul_pow]; ring
  rw [hprod_eq, Real.sqrt_sq (by positivity)]
  have hnum_pow : (1 - α₁₂) ^ (d - 1) = ((1 - α₁₂) ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast (1 - α₁₂) 2, ← Real.rpow_mul h1α₁₂.le,
      show (2 : ℕ) * (((d : ℝ) - 1) / 2) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring, Real.rpow_natCast]
  dsimp only [γ, q]; rw [div_pow, Real.div_rpow (by positivity) (by positivity), hnum_pow]
  field_simp [hcho.ne', hσ₁.ne', hσ₂.ne', hsqrt_a.ne', h1α₁₁.ne', h1α₂₂.ne']

/-- **Exact $2 \times 2$ Hilbert–Schmidt norm identity** (Proposition 3.4): when marginal
parameters coincide,
$$\|(b_l^{(2)})^{-1/2}\,b_l^{(1)}\,(b_l^{(2)})^{-1/2} - I\|_{\mathcal{L}_2(\mathbb{R}^2)}^2
  = 2\,(\xi_l^{(1)} - \xi_l^{(2)})^2\,\frac{1 + (\xi_l^{(2)})^2}{(1 - (\xi_l^{(2)})^2)^2}.$$ -/
theorem hilbertSchmidtNorm_sq_multiquadratic_eq {d : ℕ}
    {α₁₁ α₂₂ α₁₂₁ ρ₁₂₁ σ₁ σ₂ α₁₂₂ ρ₁₂₂ : ℝ}
    (_h₁ : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂₁ ρ₁₂₁ σ₁ σ₂)
    (h₂ : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂₂ ρ₁₂₂ σ₁ σ₂) (l : ℕ) :
    (posOpInvSqrt (multiquadraticSchoenbergOp d l α₁₁ α₂₂ α₁₂₂ ρ₁₂₂ σ₁ σ₂) ∘L
      multiquadraticSchoenbergOp d l α₁₁ α₂₂ α₁₂₁ ρ₁₂₁ σ₁ σ₂ ∘L
      posOpInvSqrt (multiquadraticSchoenbergOp d l α₁₁ α₂₂ α₁₂₂ ρ₁₂₂ σ₁ σ₂) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hilbertSchmidtNorm ^ 2 =
    2 * (multiquadraticCanonicalCorr d l α₁₁ α₂₂ α₁₂₁ ρ₁₂₁ σ₁ σ₂ -
          multiquadraticCanonicalCorr d l α₁₁ α₂₂ α₁₂₂ ρ₁₂₂ σ₁ σ₂) ^ 2 *
      ((1 + multiquadraticCanonicalCorr d l α₁₁ α₂₂ α₁₂₂ ρ₁₂₂ σ₁ σ₂ ^ 2) /
        (1 - multiquadraticCanonicalCorr d l α₁₁ α₂₂ α₁₂₂ ρ₁₂₂ σ₁ σ₂ ^ 2) ^ 2) := by
  let B₁ := multiquadraticSchoenbergOp d l α₁₁ α₂₂ α₁₂₁ ρ₁₂₁ σ₁ σ₂
  let B₂ := multiquadraticSchoenbergOp d l α₁₁ α₂₂ α₁₂₂ ρ₁₂₂ σ₁ σ₂
  let R := posOpInvSqrt B₂
  let J := (Matrix.toEuclideanLin !![(0 : ℝ), 1; 1, 0]).toContinuousLinearMap
  let Δ := multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂₁ ρ₁₂₁ σ₁ σ₂ 0 1 -
    multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂₂ ρ₁₂₂ σ₁ σ₂ 0 1
  have hpos₂ := isPositive_multiquadraticSchoenbergOp h₂ l
  have hker₂ := ker_multiquadraticSchoenbergOp_eq_bot h₂ l
  have hRsa := isSelfAdjoint_posOpInvSqrt hpos₂ hker₂
  have hB₁_sub : B₁ - B₂ = Δ • J := by
    refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_; fin_cases i <;>
      simp [B₁, B₂, J, multiquadraticSchoenbergOp_apply_coord, Fin.sum_univ_two,
        multiquadraticSchoenbergEntry_def, Matrix.vecHead, Matrix.vecTail, Δ] <;> ring
  have hD_eq : R ∘L B₁ ∘L R - ContinuousLinearMap.id ℝ _ = Δ • (R ∘L J ∘L R) := by
    have hid : R ∘L B₂ ∘L R = ContinuousLinearMap.id ℝ _ := by
      have hsq : CFC.sqrt B₂ ∘L CFC.sqrt B₂ = B₂ :=
        CFC.sqrt_mul_sqrt_self B₂ (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos₂)
      have h1 : R ∘L B₂ = CFC.sqrt B₂ := by
        conv_lhs => rw [← hsq]
        simp only [← comp_assoc]; dsimp only [R]
        rw [posOpInvSqrt_comp_cfc_sqrt hpos₂ hker₂, id_comp]
      rw [← comp_assoc, h1, cfc_sqrt_comp_posOpInvSqrt hpos₂ hker₂]
    calc R ∘L B₁ ∘L R - ContinuousLinearMap.id ℝ _
      _ = R ∘L (B₁ - B₂) ∘L R := by ext v; simp [sub_comp, comp_sub, hid]
      _ = Δ • (R ∘L J ∘L R) := by rw [hB₁_sub]; ext v; simp
  have hJsa : IsSelfAdjoint J := isSelfAdjoint_toEuclideanLin_of_symm (by simp)
  have hKsa : IsSelfAdjoint (R ∘L J ∘L R) := by
    have hRstar : star R = R := hRsa.star_eq
    change star (R * J * R) = R * J * R; simp only [star_mul, mul_assoc, hRstar, hJsa.star_eq]
  have hcyc : ((R ∘L J ∘L R) ∘L (R ∘L J ∘L R)).operatorTrace =
      ((R ∘L R ∘L J) ∘L (R ∘L R ∘L J)).operatorTrace := by
    have h1 : (R ∘L J ∘L R) ∘L (R ∘L J ∘L R) = (R ∘L J ∘L R ∘L R ∘L J) ∘L R := by
      simp only [comp_assoc]
    have h2 : R ∘L (R ∘L J ∘L R ∘L R ∘L J) = (R ∘L R ∘L J) ∘L (R ∘L R ∘L J) := by
      simp only [comp_assoc]
    rw [h1, ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass
      (clm_fin2_mem_traceClass R) (R ∘L J ∘L R ∘L R ∘L J), h2]
  let b00 := multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂₂ ρ₁₂₂ σ₁ σ₂ 0 0
  let b11 := multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂₂ ρ₁₂₂ σ₁ σ₂ 1 1
  let b01 := multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂₂ ρ₁₂₂ σ₁ σ₂ 0 1
  let a01 := multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂₁ ρ₁₂₁ σ₁ σ₂ 0 1
  let detB := b00 * b11 - b01 ^ 2
  have htr : ((R ∘L R ∘L J) ∘L (R ∘L R ∘L J)).operatorTrace =
      2 * (b00 * b11 + b01 ^ 2) / detB ^ 2 := by
    have hRRv (x : Vec2) : R (R x) =
        ((Matrix.toEuclideanLin
          !![b11 / detB, -b01 / detB; -b01 / detB, b00 / detB]).toContinuousLinearMap) x :=
      congrArg (fun A ↦ A x) (posOpInvSqrt_comp_self_eq_invMatrix h₂ l)
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (clm_fin2_mem_traceClass _) e, tsum_fintype, Fin.sum_univ_two]
    simp only [comp_apply, hRRv]
    have hdet : detB ≠ 0 := (multiquadraticSchoenbergEntry_det_pos h₂ l).ne'
    simp [e, J, EuclideanSpace.basisFun_apply, Matrix.vecHead, Matrix.vecTail,
      PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]; field_simp [hdet]; ring
  have hnorm_sq : (R ∘L B₁ ∘L R - ContinuousLinearMap.id ℝ Vec2).hilbertSchmidtNorm ^ 2 =
      Δ ^ 2 * (2 * (b00 * b11 + b01 ^ 2) / detB ^ 2) := by
    change (R ∘L B₁ ∘L R - ContinuousLinearMap.id ℝ _).hilbertSchmidtNorm ^ 2 = _
    rw [hD_eq, ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      sq_hilbertSchmidtNorm_eq_trace_sq hKsa, hcyc, htr]
  rw [hnorm_sq]
  have ha00 : multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂₁ ρ₁₂₁ σ₁ σ₂ 0 0 = b00 := by
    dsimp only [b00]; simp only [multiquadraticSchoenbergEntry_def, multiquadraticRho_zero_zero,
      multiquadraticSigma_zero, multiquadraticAlpha_zero_zero]
  have ha11 : multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂₁ ρ₁₂₁ σ₁ σ₂ 1 1 = b11 := by
    dsimp only [b11]; simp only [multiquadraticSchoenbergEntry_def, multiquadraticRho_one_one,
      multiquadraticSigma_one, multiquadraticAlpha_one_one]
  have hb00_pos : 0 < b00 := multiquadraticSchoenbergEntry_zero_zero_pos h₂ l
  have hb11_pos : 0 < b11 := multiquadraticSchoenbergEntry_one_one_pos h₂ l
  have hdet_pos : 0 < detB := multiquadraticSchoenbergEntry_det_pos h₂ l
  have hsq_rt : √(b00 * b11) ^ 2 = b00 * b11 := Real.sq_sqrt (mul_nonneg hb00_pos.le hb11_pos.le)
  rw [multiquadraticCanonicalCorr_def, multiquadraticCanonicalCorr_def, ha00, ha11]
  change Δ ^ 2 * (2 * (b00 * b11 + b01 ^ 2) / detB ^ 2) =
    2 * (a01 / √(b00 * b11) - b01 / √(b00 * b11)) ^ 2 *
      ((1 + (b01 / √(b00 * b11)) ^ 2) / (1 - (b01 / √(b00 * b11)) ^ 2) ^ 2)
  have h1sub : 1 - (b01 / √(b00 * b11)) ^ 2 = detB / (b00 * b11) := by
    rw [div_pow, hsq_rt]; dsimp only [detB]; field_simp [hb00_pos.ne', hb11_pos.ne']
  have h1add : 1 + (b01 / √(b00 * b11)) ^ 2 = (b00 * b11 + b01 ^ 2) / (b00 * b11) := by
    rw [div_pow, hsq_rt]; field_simp [hb00_pos.ne', hb11_pos.ne']
  rw [h1sub, h1add, ← sub_div, div_pow, hsq_rt]
  dsimp only [Δ]; field_simp [hb00_pos.ne', hb11_pos.ne', hdet_pos.ne']; ring

/-- **Proposition 3.4 (Equivalence criterion for bivariate multiquadratic fields)**:
For two valid bivariate multiquadratic models on $\mathbb{S}^d$ ($d \ge 2$), the spectral
Hilbert–Schmidt condition
$$\sum_{l=0}^\infty h(l)\,
  \|(b_l^{(2)})^{-1/2}\,b_l^{(1)}\,(b_l^{(2)})^{-1/2} - I\|_{\mathcal{L}_2}^2 < \infty$$
holds if and only if either:
1. $\sigma_1^{(1)} = \sigma_1^{(2)}$, $\sigma_2^{(1)} = \sigma_2^{(2)}$,
   $\alpha_{11}^{(1)} = \alpha_{11}^{(2)}$, $\alpha_{22}^{(1)} = \alpha_{22}^{(2)}$, and
   $\alpha_{12}^{(j)} < \sqrt{\alpha_{11}^{(j)}\alpha_{22}^{(j)}}$ for $j = 1, 2$; or
2. all six parameters coincide and $\alpha_{12}^{(j)} = \sqrt{\alpha_{11}^{(j)}\alpha_{22}^{(j)}}$
   for at least one $j \in \{1, 2\}$. -/
theorem summable_hilbertSchmidtNorm_sq_multiquadratic_iff {d : ℕ}
    {α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂ : ℝ}
    (h₁ : IsValidMultiquadraticParams d α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁)
    (h₂ : IsValidMultiquadraticParams d α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂) :
    Summable (fun l : ℕ ↦
      (sphericalHarmonicDim d l : ℝ) *
        (posOpInvSqrt (multiquadraticSchoenbergOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂) ∘L
          multiquadraticSchoenbergOp d l α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ ∘L
          posOpInvSqrt (multiquadraticSchoenbergOp d l α₁₁₂ α₂₂₂ α₁₂₂ ρ₁₂₂ σ₁₂ σ₂₂) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hilbertSchmidtNorm ^ 2) ↔
    (σ₁₁ = σ₁₂ ∧ σ₂₁ = σ₂₂ ∧ α₁₁₁ = α₁₁₂ ∧ α₂₂₁ = α₂₂₂ ∧
      α₁₂₁ < √(α₁₁₁ * α₂₂₁) ∧ α₁₂₂ < √(α₁₁₂ * α₂₂₂)) ∨
    ((α₁₁₁ = α₁₁₂ ∧ α₂₂₁ = α₂₂₂ ∧ α₁₂₁ = α₁₂₂ ∧ ρ₁₂₁ = ρ₁₂₂ ∧ σ₁₁ = σ₁₂ ∧ σ₂₁ = σ₂₂) ∧
      (α₁₂₁ = √(α₁₁₁ * α₂₂₁) ∨ α₁₂₂ = √(α₁₁₂ * α₂₂₂))) := by
  constructor
  · intro hsumm
    obtain ⟨hσ₁, hσ₂, hα₁₁, hα₂₂⟩ := marginal_params_eq_of_summable h₁ h₂ hsumm
    subst hσ₁ hσ₂ hα₁₁ hα₂₂; have hd : 2 ≤ d := h₁.1
    let γ₁ := ρ₁₂₁ * (((1 - α₁₂₁) ^ 2 / ((1 - α₁₁₁) * (1 - α₂₂₁))) ^ (((d : ℝ) - 1) / 2))
    let q₁ := α₁₂₁ / √(α₁₁₁ * α₂₂₁)
    let γ₂ := ρ₁₂₂ * (((1 - α₁₂₂) ^ 2 / ((1 - α₁₁₁) * (1 - α₂₂₁))) ^ (((d : ℝ) - 1) / 2))
    let q₂ := α₁₂₂ / √(α₁₁₁ * α₂₂₁)
    have hp₁ (l : ℕ) := multiquadraticCanonicalCorr_eq h₁ l
    have hp₂ (l : ℕ) := multiquadraticCanonicalCorr_eq h₂ l
    by_cases hbd : α₁₂₁ = √(α₁₁₁ * α₂₂₁) ∨ α₁₂₂ = √(α₁₁₁ * α₂₂₁)
    · refine Or.inr ⟨?_, hbd⟩
      have hsq_le (l : ℕ) :
          (γ₁ * q₁ ^ l - γ₂ * q₂ ^ l) ^ 2 ≤
            (sphericalHarmonicDim d l : ℝ) *
              (posOpInvSqrt (multiquadraticSchoenbergOp d l α₁₁₁ α₂₂₁ α₁₂₂ ρ₁₂₂ σ₁₁ σ₂₁) ∘L
                multiquadraticSchoenbergOp d l α₁₁₁ α₂₂₁ α₁₂₁ ρ₁₂₁ σ₁₁ σ₂₁ ∘L
                posOpInvSqrt (multiquadraticSchoenbergOp d l α₁₁₁ α₂₂₁ α₁₂₂ ρ₁₂₂ σ₁₁ σ₂₁) -
                ContinuousLinearMap.id ℝ Vec2).hilbertSchmidtNorm ^ 2 := by
        rw [hilbertSchmidtNorm_sq_multiquadratic_eq h₁ h₂ l, (hp₁ l).1, (hp₂ l).1]
        let x := (γ₂ * q₂ ^ l) ^ 2
        have hx1 : x < 1 := by
          have hle : γ₂ * q₂ ^ l < 1 := (mul_le_of_le_one_right (hp₂ 0).2.1.le
            (pow_le_one₀ (hp₂ 0).2.2.2.1.le (hp₂ 0).2.2.2.2.1)).trans_lt (hp₂ 0).2.2.1
          exact (sq_lt_one_iff₀
            (mul_nonneg (hp₂ 0).2.1.le (pow_nonneg (hp₂ 0).2.2.2.1.le l))).mpr hle
        have hfac1 : 1 ≤ (1 + x) / (1 - x) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hx1))]; have : 0 ≤ x := sq_nonneg _; nlinarith
        have hdim1 : (1 : ℝ) ≤ (sphericalHarmonicDim d l : ℝ) := by
          exact_mod_cast one_le_sphericalHarmonicDim (by omega : 1 ≤ d) l
        have hnonneg : 0 ≤ (γ₁ * q₁ ^ l - γ₂ * q₂ ^ l) ^ 2 := sq_nonneg _
        calc (γ₁ * q₁ ^ l - γ₂ * q₂ ^ l) ^ 2
          _ = 1 * (1 * (γ₁ * q₁ ^ l - γ₂ * q₂ ^ l) ^ 2 * 1) := by ring
          _ ≤ (sphericalHarmonicDim d l : ℝ) *
                (2 * (γ₁ * q₁ ^ l - γ₂ * q₂ ^ l) ^ 2 * ((1 + x) / (1 - x) ^ 2)) := by
              gcongr; norm_num
      have hlim0 := tendsto_zero_of_sq_le_summable hsumm hsq_le
      have hq12 : q₁ = 1 ∧ q₂ = 1 := by
        rcases hbd.imp (hp₁ 0).2.2.2.2.2.mpr (hp₂ 0).2.2.2.2.2.mpr with hq1 | hq2
        · refine ⟨hq1, ?_⟩; by_contra hq2_ne
          have hq2_lt : q₂ < 1 := lt_of_le_of_ne (hp₂ 0).2.2.2.2.1 hq2_ne
          have ht : Tendsto (fun l : ℕ ↦ γ₁ * q₁ ^ l - γ₂ * q₂ ^ l) atTop (𝓝 γ₁) := by
            have h0 :=
              (tendsto_pow_atTop_nhds_zero_of_lt_one (hp₂ 0).2.2.2.1.le hq2_lt).const_mul γ₂
            have h1 : Tendsto (fun l : ℕ ↦ γ₁ - γ₂ * q₂ ^ l) atTop (𝓝 γ₁) := by
              simpa using (tendsto_const_nhds (x := γ₁)).sub h0
            exact h1.congr fun l ↦ by dsimp only [q₁]; simp [hq1]
          exact (hp₁ 0).2.1.ne' (tendsto_nhds_unique ht hlim0)
        · refine ⟨?_, hq2⟩; by_contra hq1_ne
          have hq1_lt : q₁ < 1 := lt_of_le_of_ne (hp₁ 0).2.2.2.2.1 hq1_ne
          have ht : Tendsto (fun l : ℕ ↦ γ₁ * q₁ ^ l - γ₂ * q₂ ^ l) atTop (𝓝 (-γ₂)) := by
            have h0 :=
              (tendsto_pow_atTop_nhds_zero_of_lt_one (hp₁ 0).2.2.2.1.le hq1_lt).const_mul γ₁
            have h1 : Tendsto (fun l : ℕ ↦ γ₁ * q₁ ^ l - γ₂) atTop (𝓝 (-γ₂)) := by
              simpa using h0.sub (tendsto_const_nhds (x := γ₂))
            exact h1.congr fun l ↦ by dsimp only [q₂]; simp [hq2]
          have hγ2_0 : -γ₂ = 0 := tendsto_nhds_unique ht hlim0; linarith [(hp₂ 0).2.1]
      have hα12_eq : α₁₂₁ = α₁₂₂ :=
        ((hp₁ 0).2.2.2.2.2.mp hq12.1).trans ((hp₂ 0).2.2.2.2.2.mp hq12.2).symm
      have hγ_eq : γ₁ = γ₂ := sub_eq_zero.mp (tendsto_nhds_unique
        (by simp [hq12.1, hq12.2]) hlim0)
      have hfac_ne : (((1 - α₁₂₂) ^ 2 / ((1 - α₁₁₁) * (1 - α₂₂₁))) ^ (((d : ℝ) - 1) / 2)) ≠ 0 := by
        have : 0 < 1 - α₁₁₁ := sub_pos.mpr h₁.2.1.2
        have : 0 < 1 - α₂₂₁ := sub_pos.mpr h₁.2.2.1.2
        have : 0 < 1 - α₁₂₂ := sub_pos.mpr h₂.2.2.2.1.2; positivity
      have hρ_eq : ρ₁₂₁ = ρ₁₂₂ := by
        dsimp only [γ₁, γ₂] at hγ_eq; rw [hα12_eq] at hγ_eq; exact mul_right_cancel₀ hfac_ne hγ_eq
      exact ⟨rfl, rfl, hα12_eq, hρ_eq, rfl, rfl⟩
    · push Not at hbd
      exact Or.inl ⟨rfl, rfl, rfl, rfl,
        lt_of_le_of_ne h₁.2.2.2.2.2.2.2.1 hbd.1, lt_of_le_of_ne h₂.2.2.2.2.2.2.2.1 hbd.2⟩
  · rintro (⟨hσ₁, hσ₂, hα₁₁, hα₂₂, hlt₁, hlt₂⟩ | ⟨⟨hα₁₁, hα₂₂, hα₁₂, hρ₁₂, hσ₁, hσ₂⟩, _⟩)
    · subst hσ₁ hσ₂ hα₁₁ hα₂₂; have hd : 2 ≤ d := h₁.1
      let γ₁ := ρ₁₂₁ * (((1 - α₁₂₁) ^ 2 / ((1 - α₁₁₁) * (1 - α₂₂₁))) ^ (((d : ℝ) - 1) / 2))
      let q₁ := α₁₂₁ / √(α₁₁₁ * α₂₂₁)
      let γ₂ := ρ₁₂₂ * (((1 - α₁₂₂) ^ 2 / ((1 - α₁₁₁) * (1 - α₂₂₁))) ^ (((d : ℝ) - 1) / 2))
      let q₂ := α₁₂₂ / √(α₁₁₁ * α₂₂₁)
      have hp₁ (l : ℕ) := multiquadraticCanonicalCorr_eq h₁ l
      have hp₂ (l : ℕ) := multiquadraticCanonicalCorr_eq h₂ l
      have hq₁_lt : q₁ < 1 := lt_of_le_of_ne (hp₁ 0).2.2.2.2.1 fun h ↦
        hlt₁.ne ((hp₁ 0).2.2.2.2.2.mp h)
      have hq₂_lt : q₂ < 1 := lt_of_le_of_ne (hp₂ 0).2.2.2.2.1 fun h ↦
        hlt₂.ne ((hp₂ 0).2.2.2.2.2.mp h)
      have hγ₂_0 := (hp₂ 0).2.1; have hγ₂_1 := (hp₂ 0).2.2.1
      let C₂ : ℝ := 2 * ((1 + γ₂ ^ 2) / (1 - γ₂ ^ 2) ^ 2)
      have hC₂_pos : 0 < C₂ := by
        have : 0 < 1 - γ₂ ^ 2 := sub_pos.mpr (sq_lt_one_iff₀ hγ₂_0.le |>.mpr hγ₂_1)
        dsimp only [C₂]; positivity
      have hs₁ := (summable_sphericalHarmonicDim_mul_pow hd (sq_nonneg q₁)
        ((sq_lt_one_iff₀ (hp₁ 0).2.2.2.1.le).mpr hq₁_lt)).mul_left (C₂ * (2 * γ₁ ^ 2))
      have hs₂ := (summable_sphericalHarmonicDim_mul_pow hd (sq_nonneg q₂)
        ((sq_lt_one_iff₀ (hp₂ 0).2.2.2.1.le).mpr hq₂_lt)).mul_left (C₂ * (2 * γ₂ ^ 2))
      refine (hs₁.add hs₂).of_nonneg_of_le
        (fun l ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) fun l ↦ ?_
      rw [hilbertSchmidtNorm_sq_multiquadratic_eq h₁ h₂ l, (hp₁ l).1, (hp₂ l).1]
      have hξ₂_le : γ₂ * q₂ ^ l ≤ γ₂ :=
        mul_le_of_le_one_right hγ₂_0.le (pow_le_one₀ (hp₂ 0).2.2.2.1.le (hp₂ 0).2.2.2.2.1)
      have hξ₂_nn : 0 ≤ γ₂ * q₂ ^ l := mul_nonneg hγ₂_0.le (pow_nonneg (hp₂ 0).2.2.2.1.le l)
      have hsq_le_γ : (γ₂ * q₂ ^ l) ^ 2 ≤ γ₂ ^ 2 := by gcongr
      have hγ_sq_lt : γ₂ ^ 2 < 1 := (sq_lt_one_iff₀ hγ₂_0.le).mpr hγ₂_1
      have hfrac_le :
          (1 + (γ₂ * q₂ ^ l) ^ 2) / (1 - (γ₂ * q₂ ^ l) ^ 2) ^ 2 ≤
            (1 + γ₂ ^ 2) / (1 - γ₂ ^ 2) ^ 2 :=
        div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos (sub_pos.mpr hγ_sq_lt))
          (by gcongr)
      have hdiff_sq : (γ₁ * q₁ ^ l - γ₂ * q₂ ^ l) ^ 2 ≤
          2 * γ₁ ^ 2 * (q₁ ^ 2) ^ l + 2 * γ₂ ^ 2 * (q₂ ^ 2) ^ l := by
        have h1 : (γ₁ * q₁ ^ l - γ₂ * q₂ ^ l) ^ 2 ≤
            2 * (γ₁ * q₁ ^ l) ^ 2 + 2 * (γ₂ * q₂ ^ l) ^ 2 := by
          nlinarith [sq_nonneg (γ₁ * q₁ ^ l + γ₂ * q₂ ^ l)]
        calc (γ₁ * q₁ ^ l - γ₂ * q₂ ^ l) ^ 2
          _ ≤ 2 * (γ₁ * q₁ ^ l) ^ 2 + 2 * (γ₂ * q₂ ^ l) ^ 2 := h1
          _ = 2 * γ₁ ^ 2 * (q₁ ^ 2) ^ l + 2 * γ₂ ^ 2 * (q₂ ^ 2) ^ l := by
              simp only [mul_pow, ← pow_mul, mul_comm l 2]; ring
      have hdim_nn : (0 : ℝ) ≤ (sphericalHarmonicDim d l : ℝ) := Nat.cast_nonneg _
      calc (sphericalHarmonicDim d l : ℝ) *
            (2 * (γ₁ * q₁ ^ l - γ₂ * q₂ ^ l) ^ 2 *
              ((1 + (γ₂ * q₂ ^ l) ^ 2) / (1 - (γ₂ * q₂ ^ l) ^ 2) ^ 2))
        _ ≤ (sphericalHarmonicDim d l : ℝ) *
              (2 * (2 * γ₁ ^ 2 * (q₁ ^ 2) ^ l + 2 * γ₂ ^ 2 * (q₂ ^ 2) ^ l) *
                ((1 + γ₂ ^ 2) / (1 - γ₂ ^ 2) ^ 2)) := by gcongr
        _ = C₂ * (2 * γ₁ ^ 2) * ((sphericalHarmonicDim d l : ℝ) * (q₁ ^ 2) ^ l) +
              C₂ * (2 * γ₂ ^ 2) * ((sphericalHarmonicDim d l : ℝ) * (q₂ ^ 2) ^ l) := by
            dsimp only [C₂]; ring
    · subst hα₁₁ hα₂₂ hα₁₂ hρ₁₂ hσ₁ hσ₂
      refine summable_zero.congr fun l ↦ ?_
      rw [hilbertSchmidtNorm_sq_multiquadratic_eq h₁ h₂ l]; simp

end Proposition34

end Papers.arxiv_2511_23008
