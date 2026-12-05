module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# General OLS Bias Reduction and Bandwidth Weights

This module formalizes the general ordinary least squares (OLS) bias-reduction method, its
orthogonality and expectation-cancellation identities, asymptotic bias reduction along an arbitrary
filter, column-scaling invariance of the OLS intercept weights, and the one- and two-parameter
bandwidth weight families in Lean with standard axioms.

Given regularized pilot estimators $\hat m_{\mathbf{h}_i}$ ($i = 1, \dots, B$) with expectations
$\mathbb{E}[\hat m_{\mathbf{h}_i}] = m + \sum_{k=1}^p \ell_k(h_{ik}) \beta_k + o(\max_{i,k}
|\ell_k(h_{ik})|)$, the first row $g = e_1^\top (H^\top H)^{-1} H^\top$ of the OLS projection for
$H_{i,0} = 1$, $H_{i, k+1} = \ell_k(h_{ik})$ satisfies $\sum_{i=1}^B g_i = 1$ and
$\sum_{i=1}^B g_i \ell_k(h_{ik}) = 0$, annihilating all leading bias terms simultaneously.

## Main declarations

* `Papers.«arxiv-2511.16389».biasDesignMatrix`, `Papers.«arxiv-2511.16389».olsBiasWeight`,
  `Papers.«arxiv-2511.16389».biasReducedEstimator`, and `biasReducedEstimator_eq_matrix_mul`.
* `Papers.«arxiv-2511.16389».sum_olsBiasWeight_eq_one_of_col_zero`,
  `Papers.«arxiv-2511.16389».sum_olsBiasWeight_mul_col_succ_eq_zero`, and
  `Papers.«arxiv-2511.16389».integral_biasReducedEstimator_sub`: OLS orthogonality and expectation
  cancellation.
* `Papers.«arxiv-2511.16389».olsBiasWeight_eq_of_col_scale`,
  `Papers.«arxiv-2511.16389».bias_biasReducedEstimator_isLittleO`, and
  `Papers.«arxiv-2511.16389».bias_biasReducedEstimator_proportional_isLittleO`: column-scaling
  invariance and asymptotic bias reduction.
* `Papers.«arxiv-2511.16389».oneParamDesignMatrix`, `Papers.«arxiv-2511.16389».oneParamWeight`,
  `olsBiasWeight_oneParamDesignMatrix_eq`, `sum_oneParamWeight_mul_sq_eq`, and
  `sum_oneParamWeight_mul_sq_neg`: one-parameter closed-form weights and quadratic moment sign.
* `Papers.«arxiv-2511.16389».equispacedScale` and
  `Papers.«arxiv-2511.16389».tendsto_sum_oneParamWeight_equispacedScale_sq`: equispaced bandwidth
  multipliers on $(h_0, h^u]$ and their exact $B \to \infty$ limit.
* `Papers.«arxiv-2511.16389».twoParamSqDesignMatrix` and
  `Papers.«arxiv-2511.16389».twoParamWeight`: two-parameter quadratic-$b$ design matrix and weights.

## Source correspondence

* Section 2.1, equations `(2.1)`–`(2.2)` (`\label{eq:biasredest}`, `\label{properties}`) and
  Theorem 2.1 (`\label{th:biasred_general}`): `biasDesignMatrix`, `olsBiasWeight`,
  `biasReducedEstimator`, `biasReducedEstimator_eq_matrix_mul`,
  `sum_olsBiasWeight_eq_one_of_col_zero`, `sum_olsBiasWeight_mul_col_succ_eq_zero`,
  `integral_biasReducedEstimator_sub`, `bias_biasReducedEstimator_isLittleO`,
  `bias_biasReducedEstimator_proportional_isLittleO`. Section 2.2 gives qualitative experimental
  design motivation without formal statements.
* Section 3 (lines 366–396, 749–753, 783–786): `oneParamDesignMatrix`, `oneParamWeight`,
  `olsBiasWeight_oneParamDesignMatrix_eq`, `oneParamWeight_mul_const`,
  `sum_oneParamWeight_mul_sq_eq`, `sum_oneParamWeight_mul_sq_neg`, `twoParamSqDesignMatrix`,
  `twoParamWeight`, `twoParamWeight_mul_const`.
* Section 3.1, Remark 3.5 (`rem:Bchoice`, lines 431–436): `equispacedScale`,
  `sum_oneParamWeight_equispacedScale_sq_eq`, `tendsto_sum_oneParamWeight_equispacedScale_sq`.
-/

public section

open scoped Matrix Topology Asymptotics
open Filter MeasureTheory

namespace Papers.arxiv_2511_16389

/-! ### General OLS Bias-Reduction Design Matrix, Weights, and Estimator -/

/-- The $B \times (p + 1)$ ordinary least squares bias-reduction design matrix whose column `0` is
identically `1` and whose column `k.succ` evaluates the bias basis function `ℓ k` at `h i k`. -/
def biasDesignMatrix {B p : ℕ} (ℓ : Fin p → ℝ → ℝ) (h : Fin B → Fin p → ℝ) :
    Matrix (Fin B) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases 1 (fun k ↦ ℓ k (h i k)) j

theorem biasDesignMatrix_def {B p : ℕ} (ℓ : Fin p → ℝ → ℝ) (h : Fin B → Fin p → ℝ) :
    biasDesignMatrix ℓ h = Matrix.of fun i j ↦ Fin.cases 1 (fun k ↦ ℓ k (h i k)) j := by rfl

/-- The intercept column of `biasDesignMatrix` is identically `1`. -/
@[simp, grind =]
theorem biasDesignMatrix_zero {B p : ℕ} (ℓ : Fin p → ℝ → ℝ) (h : Fin B → Fin p → ℝ) (i : Fin B) :
    biasDesignMatrix ℓ h i 0 = 1 := by rfl

/-- Each non-intercept column `k.succ` of `biasDesignMatrix` equals `ℓ k (h i k)`. -/
@[simp, grind =]
theorem biasDesignMatrix_succ {B p : ℕ} (ℓ : Fin p → ℝ → ℝ) (h : Fin B → Fin p → ℝ)
    (i : Fin B) (k : Fin p) :
    biasDesignMatrix ℓ h i k.succ = ℓ k (h i k) := by rfl

/-- The ordinary least squares intercept weight vector $g = e_1^\top (H^\top H)^{-1} H^\top$
associated with a $B \times (p + 1)$ design matrix $H$. -/
noncomputable def olsBiasWeight {B p : ℕ} (H : Matrix (Fin B) (Fin (p + 1)) ℝ) : Fin B → ℝ :=
  fun i ↦ ((Hᵀ * H)⁻¹ * Hᵀ) 0 i

theorem olsBiasWeight_def {B p : ℕ} (H : Matrix (Fin B) (Fin (p + 1)) ℝ) :
    olsBiasWeight H = fun i ↦ ((Hᵀ * H)⁻¹ * Hᵀ) 0 i := by rfl

/-- Pointwise evaluation of `olsBiasWeight` as row `0` of `(Hᵀ * H)⁻¹ * Hᵀ`. -/
@[simp, grind =]
theorem olsBiasWeight_apply {B p : ℕ} (H : Matrix (Fin B) (Fin (p + 1)) ℝ) (i : Fin B) :
    olsBiasWeight H i = ((Hᵀ * H)⁻¹ * Hᵀ) 0 i := by rfl

/-- The bias-reduced estimator formed as the OLS-weighted linear combination
$\sum_{i=1}^B g_i \hat m_i(\omega)$ of $B$ pilot estimators. -/
noncomputable def biasReducedEstimator {B p : ℕ} {Ω : Type*}
    (H : Matrix (Fin B) (Fin (p + 1)) ℝ) (mHat : Fin B → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin B, olsBiasWeight H i * mHat i ω

theorem biasReducedEstimator_def {B p : ℕ} {Ω : Type*}
    (H : Matrix (Fin B) (Fin (p + 1)) ℝ) (mHat : Fin B → Ω → ℝ) :
    biasReducedEstimator H mHat = fun ω ↦ ∑ i : Fin B, olsBiasWeight H i * mHat i ω := by rfl

/-- Pointwise evaluation of `biasReducedEstimator`. -/
@[simp, grind =]
theorem biasReducedEstimator_apply {B p : ℕ} {Ω : Type*}
    (H : Matrix (Fin B) (Fin (p + 1)) ℝ) (mHat : Fin B → Ω → ℝ) (ω : Ω) :
    biasReducedEstimator H mHat ω = ∑ i : Fin B, olsBiasWeight H i * mHat i ω := by rfl

/-- Matrix-product representation $\hat m_B(\omega) = (e_1^\top (H^\top H)^{-1} H^\top V)_{(), ()}$
where $e_1$ is the first standard basis column vector and $V$ stacks the $B$ pilot estimators. -/
theorem biasReducedEstimator_eq_matrix_mul {B p : ℕ} {Ω : Type*}
    (H : Matrix (Fin B) (Fin (p + 1)) ℝ) (mHat : Fin B → Ω → ℝ) (ω : Ω) :
    biasReducedEstimator H mHat ω =
      ((Matrix.of fun (j : Fin (p + 1)) (_ : Unit) ↦ if j = 0 then (1 : ℝ) else 0)ᵀ *
        (Hᵀ * H)⁻¹ * Hᵀ * Matrix.of fun i (_ : Unit) ↦ mHat i ω) () () := by
  let Ginv : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := (Hᵀ * H)⁻¹
  change (∑ i : Fin B, (Ginv * Hᵀ) 0 i * mHat i ω) =
    ((Matrix.of fun (j : Fin (p + 1)) (_ : Unit) ↦ if j = 0 then (1 : ℝ) else 0)ᵀ *
      Ginv * Hᵀ * Matrix.of fun i (_ : Unit) ↦ mHat i ω) () ()
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· * mHat i ω)
    (Finset.sum_congr rfl fun k _ ↦ congrArg (· * H i k) ?_)
  have hite : ∀ j : Fin (p + 1),
      (if j = 0 then (1 : ℝ) else 0) * Ginv j k = if j = 0 then Ginv 0 k else 0 :=
    fun j ↦ by split_ifs with hj <;> simp [hj]
  simp [hite]

/-! ### Exact OLS Orthogonality Identities -/

/-- Private helper: multiplying row `0` of `(Hᵀ * H)⁻¹ * Hᵀ` against column `j` of `H` yields entry
`(0, j)` of the identity matrix whenever `Hᵀ * H` is invertible. -/
private theorem sum_olsBiasWeight_mul_col {B p : ℕ} {H : Matrix (Fin B) (Fin (p + 1)) ℝ}
    (hH : IsUnit (Hᵀ * H)) (j : Fin (p + 1)) :
    ∑ i : Fin B, olsBiasWeight H i * H i j =
      (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) 0 j := by
  have hmul : ((Hᵀ * H)⁻¹ * Hᵀ) * H = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH)]
  simpa only [olsBiasWeight_apply, Matrix.mul_apply] using congr_fun (congr_fun hmul 0) j

/-- When `Hᵀ * H` is invertible and column `0` of `H` is identically `1`, the OLS intercept weights
sum to `1`. -/
theorem sum_olsBiasWeight_eq_one_of_col_zero {B p : ℕ} {H : Matrix (Fin B) (Fin (p + 1)) ℝ}
    (hH : IsUnit (Hᵀ * H)) (h0 : ∀ i : Fin B, H i 0 = 1) :
    ∑ i : Fin B, olsBiasWeight H i = 1 := by
  simpa [h0] using sum_olsBiasWeight_mul_col hH 0

/-- When `Hᵀ * H` is invertible, the OLS intercept weights are orthogonal to every non-intercept
column `k.succ` of `H`. -/
theorem sum_olsBiasWeight_mul_col_succ_eq_zero {B p : ℕ} {H : Matrix (Fin B) (Fin (p + 1)) ℝ}
    (hH : IsUnit (Hᵀ * H)) (k : Fin p) :
    ∑ i : Fin B, olsBiasWeight H i * H i k.succ = 0 := by
  simpa [Matrix.one_apply, (Fin.succ_ne_zero k).symm] using sum_olsBiasWeight_mul_col hH k.succ

/-- The OLS weights associated with `biasDesignMatrix ℓ h` sum to `1` whenever the Gram matrix is
invertible. -/
theorem sum_olsBiasWeight_biasDesignMatrix_eq_one {B p : ℕ}
    {ℓ : Fin p → ℝ → ℝ} {h : Fin B → Fin p → ℝ}
    (hH : IsUnit ((biasDesignMatrix ℓ h)ᵀ * biasDesignMatrix ℓ h)) :
    ∑ i : Fin B, olsBiasWeight (biasDesignMatrix ℓ h) i = 1 :=
  sum_olsBiasWeight_eq_one_of_col_zero hH (biasDesignMatrix_zero ℓ h)

/-- The OLS weights associated with `biasDesignMatrix ℓ h` annihilate each basis column
`i ↦ ℓ k (h i k)` whenever the Gram matrix is invertible. -/
theorem sum_olsBiasWeight_biasDesignMatrix_mul_eq_zero {B p : ℕ}
    {ℓ : Fin p → ℝ → ℝ} {h : Fin B → Fin p → ℝ}
    (hH : IsUnit ((biasDesignMatrix ℓ h)ᵀ * biasDesignMatrix ℓ h)) (k : Fin p) :
    ∑ i : Fin B, olsBiasWeight (biasDesignMatrix ℓ h) i * ℓ k (h i k) = 0 :=
  sum_olsBiasWeight_mul_col_succ_eq_zero hH k

/-! ### Expectation Cancellation, Column-Scaling Invariance, and Asymptotic Bias Reduction -/

/-- Pointwise decomposition of `biasReducedEstimator (biasDesignMatrix ℓ h) ω - m`
annihilating both `m` and any linear combination `∑ k, ℓ k (h i k) * β k`. -/
theorem biasReducedEstimator_sub {B p : ℕ} {Ω : Type*}
    {ℓ : Fin p → ℝ → ℝ} {h : Fin B → Fin p → ℝ}
    (hH : IsUnit ((biasDesignMatrix ℓ h)ᵀ * biasDesignMatrix ℓ h))
    (mHat : Fin B → Ω → ℝ) (m : ℝ) (β : Fin p → ℝ) (ω : Ω) :
    biasReducedEstimator (biasDesignMatrix ℓ h) mHat ω - m =
      ∑ i : Fin B, olsBiasWeight (biasDesignMatrix ℓ h) i *
        (mHat i ω - m - ∑ k : Fin p, ℓ k (h i k) * β k) := by
  let g := olsBiasWeight (biasDesignMatrix ℓ h)
  have h1 : ∑ i : Fin B, g i = 1 := sum_olsBiasWeight_biasDesignMatrix_eq_one hH
  have h0 : ∀ k : Fin p, ∑ i : Fin B, g i * ℓ k (h i k) = 0 :=
    sum_olsBiasWeight_biasDesignMatrix_mul_eq_zero hH
  have hβ : ∑ i : Fin B, g i * (∑ k : Fin p, ℓ k (h i k) * β k) = 0 := by
    calc
      ∑ i : Fin B, g i * (∑ k : Fin p, ℓ k (h i k) * β k)
        = ∑ i : Fin B, ∑ k : Fin p, (g i * ℓ k (h i k)) * β k :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin p, (∑ i : Fin B, g i * ℓ k (h i k)) * β k := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun k _ ↦ by rw [h0 k, zero_mul]
  change (∑ i : Fin B, g i * mHat i ω) - m =
    ∑ i : Fin B, g i * (mHat i ω - m - ∑ k : Fin p, ℓ k (h i k) * β k)
  calc
    (∑ i : Fin B, g i * mHat i ω) - m
      = (∑ i : Fin B, g i * mHat i ω) - (∑ i : Fin B, g i) * m -
          ∑ i : Fin B, g i * (∑ k : Fin p, ℓ k (h i k) * β k) := by rw [h1, one_mul, hβ, sub_zero]
    _ = ∑ i : Fin B, g i * (mHat i ω - m - ∑ k : Fin p, ℓ k (h i k) * β k) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Integrability of `biasReducedEstimator H mHat` from integrability of the pilot estimators. -/
theorem integrable_biasReducedEstimator {B p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (H : Matrix (Fin B) (Fin (p + 1)) ℝ) {mHat : Fin B → Ω → ℝ}
    (hInt : ∀ i : Fin B, Integrable (mHat i) P) :
    Integrable (biasReducedEstimator H mHat) P :=
  integrable_finsetSum Finset.univ fun i _ ↦ (hInt i).const_mul (olsBiasWeight H i)

/-- Linearity of expectation for `biasReducedEstimator H mHat`. -/
theorem integral_biasReducedEstimator {B p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H : Matrix (Fin B) (Fin (p + 1)) ℝ) {mHat : Fin B → Ω → ℝ}
    (hInt : ∀ i : Fin B, Integrable (mHat i) P) :
    (∫ ω, biasReducedEstimator H mHat ω ∂P) =
      ∑ i : Fin B, olsBiasWeight H i * ∫ ω, mHat i ω ∂P := by
  simp only [biasReducedEstimator_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hInt i).const_mul _]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- Expectation-cancellation identity on a probability space: the bias of the OLS bias-reduced
estimator equals the OLS-weighted combination of the pilot estimators' higher-order bias remainders
after subtracting both `m` and `∑ k, ℓ k (h i k) * β k`. -/
theorem integral_biasReducedEstimator_sub {B p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ℓ : Fin p → ℝ → ℝ} {h : Fin B → Fin p → ℝ} {mHat : Fin B → Ω → ℝ}
    (m : ℝ) (β : Fin p → ℝ)
    (hH : IsUnit ((biasDesignMatrix ℓ h)ᵀ * biasDesignMatrix ℓ h))
    (hInt : ∀ i : Fin B, Integrable (mHat i) P) :
    (∫ ω, biasReducedEstimator (biasDesignMatrix ℓ h) mHat ω ∂P) - m =
      ∑ i : Fin B, olsBiasWeight (biasDesignMatrix ℓ h) i *
        ((∫ ω, mHat i ω ∂P) - m - ∑ k : Fin p, ℓ k (h i k) * β k) := by
  calc
    (∫ ω, biasReducedEstimator (biasDesignMatrix ℓ h) mHat ω ∂P) - m
      = ∫ ω, (biasReducedEstimator (biasDesignMatrix ℓ h) mHat ω - m) ∂P := by
          rw [integral_sub (integrable_biasReducedEstimator _ hInt) (integrable_const m)]
          simp [integral_const]
    _ = ∫ ω, (∑ i : Fin B, olsBiasWeight (biasDesignMatrix ℓ h) i *
          (mHat i ω - m - ∑ k : Fin p, ℓ k (h i k) * β k)) ∂P :=
          integral_congr_ae (Eventually.of_forall (biasReducedEstimator_sub hH mHat m β))
    _ = ∑ i : Fin B, olsBiasWeight (biasDesignMatrix ℓ h) i *
          ((∫ ω, mHat i ω ∂P) - m - ∑ k : Fin p, ℓ k (h i k) * β k) := by
          have hSub : ∀ i : Fin B,
              Integrable (fun ω ↦ mHat i ω - (m + ∑ k : Fin p, ℓ k (h i k) * β k)) P :=
            fun i ↦ (hInt i).sub (integrable_const _)
          simp_rw [sub_sub]
          rw [integral_finsetSum Finset.univ fun i _ ↦ (hSub i).const_mul _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_const_mul, integral_sub (hInt i) (integrable_const _)]
          simp [integral_const]

/-- Private helper expressing column-scaled design matrices as right multiplication by a diagonal
matrix whose `(0, 0)` entry is `1`. -/
private theorem eq_mul_diagonal_of_col_scale {B p : ℕ}
    {H H' : Matrix (Fin B) (Fin (p + 1)) ℝ} {d : Fin p → ℝ}
    (h0 : ∀ i : Fin B, H' i 0 = H i 0)
    (hsucc : ∀ (i : Fin B) (k : Fin p), H' i k.succ = d k * H i k.succ) :
    H' = H * Matrix.diagonal (Fin.cases 1 d) := by
  ext i j; rw [Matrix.mul_diagonal]
  exact Fin.cases (by simp [h0 i]) (fun k ↦ by simp [hsucc i k, mul_comm]) j

/-- Private helper establishing invertibility of `Matrix.diagonal (Fin.cases 1 d)` when all `d k`
are nonzero. -/
private theorem isUnit_diagonal_finCases_one {p : ℕ} {d : Fin p → ℝ} (hd : ∀ k : Fin p, d k ≠ 0) :
    IsUnit (Matrix.diagonal (Fin.cases 1 d)) := by
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  exact fun j ↦ Fin.cases isUnit_one (fun k ↦ IsUnit.mk0 (d k) (hd k)) j

/-- Scaling the non-intercept columns `k.succ` of `H` by nonzero scalars `d k` preserves
invertibility of the Gram matrix `Hᵀ * H`. -/
theorem isUnit_transpose_mul_iff_of_col_scale {B p : ℕ}
    {H H' : Matrix (Fin B) (Fin (p + 1)) ℝ} {d : Fin p → ℝ}
    (hd : ∀ k : Fin p, d k ≠ 0)
    (h0 : ∀ i : Fin B, H' i 0 = H i 0)
    (hsucc : ∀ (i : Fin B) (k : Fin p), H' i k.succ = d k * H i k.succ) :
    IsUnit (H'ᵀ * H') ↔ IsUnit (Hᵀ * H) := by
  let δ : Fin (p + 1) → ℝ := Fin.cases 1 d
  let D : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.diagonal δ
  have hDT : Dᵀ = D := Matrix.diagonal_transpose δ
  have hH' : H' = H * D := eq_mul_diagonal_of_col_scale h0 hsucc
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp (isUnit_diagonal_finCases_one hd)
  have hGram : H'ᵀ * H' = D * (Hᵀ * H) * D := by
    rw [hH', Matrix.transpose_mul, hDT]; simp only [Matrix.mul_assoc]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hGram, Matrix.det_mul,
    Matrix.det_mul]
  exact ⟨fun h ↦ isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h),
    fun h ↦ (hDdet.mul h).mul hDdet⟩

/-- Column-scaling invariance of the OLS intercept weights: scaling each non-intercept column
`k.succ` of `H` by a nonzero scalar `d k` leaves `olsBiasWeight` unchanged. -/
theorem olsBiasWeight_eq_of_col_scale {B p : ℕ}
    {H H' : Matrix (Fin B) (Fin (p + 1)) ℝ} {d : Fin p → ℝ}
    (hd : ∀ k : Fin p, d k ≠ 0)
    (h0 : ∀ i : Fin B, H' i 0 = H i 0)
    (hsucc : ∀ (i : Fin B) (k : Fin p), H' i k.succ = d k * H i k.succ) :
    olsBiasWeight H' = olsBiasWeight H := by
  let δ : Fin (p + 1) → ℝ := Fin.cases 1 d
  let δinv : Fin (p + 1) → ℝ := Fin.cases 1 fun k ↦ (d k)⁻¹
  let D : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.diagonal δ
  have hDT : Dᵀ = D := Matrix.diagonal_transpose δ
  have hH' : H' = H * D := eq_mul_diagonal_of_col_scale h0 hsucc
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp (isUnit_diagonal_finCases_one hd)
  have hProj : (H'ᵀ * H')⁻¹ * H'ᵀ = D⁻¹ * ((Hᵀ * H)⁻¹ * Hᵀ) := by
    have hGram : H'ᵀ * H' = D * (Hᵀ * H) * D := by
      rw [hH', Matrix.transpose_mul, hDT]; simp only [Matrix.mul_assoc]
    rw [hGram, hH', Matrix.transpose_mul, hDT, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc
      D⁻¹ * ((Hᵀ * H)⁻¹ * D⁻¹) * (D * Hᵀ)
        = D⁻¹ * ((Hᵀ * H)⁻¹ * ((D⁻¹ * D) * Hᵀ)) := by simp only [Matrix.mul_assoc]
      _ = D⁻¹ * ((Hᵀ * H)⁻¹ * Hᵀ) := by rw [Matrix.nonsing_inv_mul D hDdet, Matrix.one_mul]
  have hDinv : D⁻¹ = Matrix.diagonal δinv := Matrix.inv_eq_left_inv <| by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext j
    exact Fin.cases (by simp [δinv, δ]) (fun k ↦ by simp [δinv, δ, inv_mul_cancel₀ (hd k)]) j
  ext i
  simp [olsBiasWeight_apply, hProj, hDinv, Matrix.diagonal_mul, δinv]

/-- General asymptotic bias reduction: along any filter `l`, if the Gram matrices are eventually
invertible, the pilot estimators are eventually integrable, the OLS weights are $O(1)$ along `l`,
and each pilot estimator's remainder after subtracting $m + \sum_k \ell_k(h_{ik}(n)) \beta_k$ is
$o(\max_{i,k} |\ell_k(h_{ik}(n))|)$, then the bias of `biasReducedEstimator` is also
$o(\max_{i,k} |\ell_k(h_{ik}(n))|)$. -/
theorem bias_biasReducedEstimator_isLittleO {B p : ℕ} [NeZero B] [NeZero p]
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (ℓ : Fin p → ℝ → ℝ) (h : ι → Fin B → Fin p → ℝ)
    (mHat : ∀ n, Fin B → Ω n → ℝ) (m : ℝ) (β : Fin p → ℝ)
    (hUnit : ∀ᶠ n in l, IsUnit ((biasDesignMatrix ℓ (h n))ᵀ * biasDesignMatrix ℓ (h n)))
    (hInt : ∀ᶠ n in l, ∀ i : Fin B, Integrable (mHat n i) (P n))
    (hWeight : (fun n ↦ olsBiasWeight (biasDesignMatrix ℓ (h n))) =O[l] (fun _ ↦ (1 : ℝ)))
    (hBias : ∀ i : Fin B,
      (fun n ↦ (∫ ω, mHat n i ω ∂P n) - m - ∑ k : Fin p, ℓ k (h n i k) * β k) =o[l]
        (fun n ↦ Finset.univ.sup' Finset.univ_nonempty
          fun ik : Fin B × Fin p ↦ |ℓ ik.2 (h n ik.1 ik.2)|)) :
    (fun n ↦ (∫ ω, biasReducedEstimator (biasDesignMatrix ℓ (h n)) (mHat n) ω ∂P n) - m) =o[l]
      (fun n ↦ Finset.univ.sup' Finset.univ_nonempty
        fun ik : Fin B × Fin p ↦ |ℓ ik.2 (h n ik.1 ik.2)|) := by
  have hw := Asymptotics.isBigO_pi.mp hWeight
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin B)),
      (fun n ↦ olsBiasWeight (biasDesignMatrix ℓ (h n)) i *
        ((∫ ω, mHat n i ω ∂P n) - m - ∑ k : Fin p, ℓ k (h n i k) * β k)) =o[l] _ :=
    fun i _ ↦ by simpa only [one_mul] using (hw i).mul_isLittleO (hBias i)
  refine (Asymptotics.IsLittleO.fun_sum hterm).congr' ?_ EventuallyEq.rfl
  filter_upwards [hUnit, hInt] with n hnUnit hnInt
  exact (integral_biasReducedEstimator_sub (P n) m β hnUnit hnInt).symm

/-- Asymptotic bias reduction under proportional regularization scaling: when
$\ell_k(h_{ik}(n)) = C_{ik} \ell_{0,k}(n)$ with invertible baseline Gram matrix $C$ and eventually
nonzero baseline scales $\ell_{0,k}(n)$, the OLS weights are eventually constant and boundedness
holds automatically without an explicit weight-growth hypothesis. -/
theorem bias_biasReducedEstimator_proportional_isLittleO {B p : ℕ} [NeZero B] [NeZero p]
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (ℓ : Fin p → ℝ → ℝ) (h : ι → Fin B → Fin p → ℝ)
    (C : Fin B → Fin p → ℝ) (ℓ₀ : Fin p → ι → ℝ)
    (mHat : ∀ n, Fin B → Ω n → ℝ) (m : ℝ) (β : Fin p → ℝ)
    (hC : IsUnit ((biasDesignMatrix (fun _ x ↦ x) C)ᵀ * biasDesignMatrix (fun _ x ↦ x) C))
    (hℓ₀ : ∀ᶠ n in l, ∀ k : Fin p, ℓ₀ k n ≠ 0)
    (hProp : ∀ᶠ n in l, ∀ (i : Fin B) (k : Fin p), ℓ k (h n i k) = C i k * ℓ₀ k n)
    (hInt : ∀ᶠ n in l, ∀ i : Fin B, Integrable (mHat n i) (P n))
    (hBias : ∀ i : Fin B,
      (fun n ↦ (∫ ω, mHat n i ω ∂P n) - m - ∑ k : Fin p, ℓ k (h n i k) * β k) =o[l]
        (fun n ↦ Finset.univ.sup' Finset.univ_nonempty
          fun ik : Fin B × Fin p ↦ |ℓ ik.2 (h n ik.1 ik.2)|)) :
    (fun n ↦ (∫ ω, biasReducedEstimator (biasDesignMatrix ℓ (h n)) (mHat n) ω ∂P n) - m) =o[l]
      (fun n ↦ Finset.univ.sup' Finset.univ_nonempty
        fun ik : Fin B × Fin p ↦ |ℓ ik.2 (h n ik.1 ik.2)|) := by
  let H₀ := biasDesignMatrix (fun _ x ↦ x) C
  have hUnit : ∀ᶠ n in l, IsUnit ((biasDesignMatrix ℓ (h n))ᵀ * biasDesignMatrix ℓ (h n)) := by
    filter_upwards [hℓ₀, hProp] with n hn0 hnP
    exact (isUnit_transpose_mul_iff_of_col_scale (H := H₀) (H' := biasDesignMatrix ℓ (h n))
      (d := fun k ↦ ℓ₀ k n) hn0 (fun _ ↦ rfl)
      (fun i k ↦ by simp only [H₀, biasDesignMatrix_succ, hnP i k, mul_comm])).mpr hC
  have hConst : (fun n ↦ olsBiasWeight (biasDesignMatrix ℓ (h n))) =ᶠ[l]
      fun _ ↦ olsBiasWeight H₀ := by
    filter_upwards [hℓ₀, hProp] with n hn0 hnP
    exact olsBiasWeight_eq_of_col_scale (H := H₀) (H' := biasDesignMatrix ℓ (h n))
      (d := fun k ↦ ℓ₀ k n) hn0 (fun _ ↦ rfl)
      (fun i k ↦ by simp only [H₀, biasDesignMatrix_succ, hnP i k, mul_comm])
  have hConstBigO : (fun _ : ι ↦ olsBiasWeight H₀) =O[l] (fun _ ↦ (1 : ℝ)) :=
    Asymptotics.IsBigO.of_bound ‖olsBiasWeight H₀‖ (Eventually.of_forall fun _ ↦ by simp)
  exact bias_biasReducedEstimator_isLittleO P ℓ h mHat m β hUnit hInt
    (hConst.isBigO.trans hConstBigO) hBias

/-! ### One-Parameter Bandwidth Design Matrix and Closed-Form Weights -/

/-- The $B \times 2$ design matrix $H_1$ with rows $(1, h_i)$ for one-parameter bandwidth bias
reduction. -/
def oneParamDesignMatrix {B : ℕ} (h : Fin B → ℝ) : Matrix (Fin B) (Fin 2) ℝ :=
  biasDesignMatrix (fun _ x ↦ x) (fun i _ ↦ h i)

theorem oneParamDesignMatrix_def {B : ℕ} (h : Fin B → ℝ) :
    oneParamDesignMatrix h = biasDesignMatrix (fun _ x ↦ x) (fun i _ ↦ h i) := by rfl

/-- Column `0` of `oneParamDesignMatrix h` is identically `1`. -/
@[simp, grind =]
theorem oneParamDesignMatrix_zero {B : ℕ} (h : Fin B → ℝ) (i : Fin B) :
    oneParamDesignMatrix h i 0 = 1 := by rfl

/-- Column `1` of `oneParamDesignMatrix h` equals `h i`. -/
@[simp, grind =]
theorem oneParamDesignMatrix_one {B : ℕ} (h : Fin B → ℝ) (i : Fin B) :
    oneParamDesignMatrix h i 1 = h i := by rfl

/-- Explicit closed-form one-parameter OLS bias-reduction weights
$g_{i,1} = (\sum_k h_k^2 - h_i \sum_k h_k) / (B \sum_k h_k^2 - (\sum_k h_k)^2)$. -/
noncomputable def oneParamWeight {B : ℕ} (h : Fin B → ℝ) (i : Fin B) : ℝ :=
  ((∑ k : Fin B, h k ^ 2) - h i * ∑ k : Fin B, h k) /
    ((B : ℝ) * (∑ k : Fin B, h k ^ 2) - (∑ k : Fin B, h k) ^ 2)

theorem oneParamWeight_def {B : ℕ} (h : Fin B → ℝ) (i : Fin B) :
    oneParamWeight h i = ((∑ k : Fin B, h k ^ 2) - h i * ∑ k : Fin B, h k) /
      ((B : ℝ) * (∑ k : Fin B, h k ^ 2) - (∑ k : Fin B, h k) ^ 2) := by rfl

/-- Pairwise squared-difference identity for the denominator of `oneParamWeight`. -/
theorem sum_sq_sub_eq_two_mul_oneParamDenom {B : ℕ} (h : Fin B → ℝ) :
    (∑ i : Fin B, ∑ j : Fin B, (h i - h j) ^ 2) =
      2 * ((B : ℝ) * (∑ k : Fin B, h k ^ 2) - (∑ k : Fin B, h k) ^ 2) := by
  have inner : ∀ i : Fin B, (∑ j : Fin B, (h i - h j) ^ 2) =
      (B : ℝ) * h i ^ 2 - (2 * ∑ j : Fin B, h j) * h i + ∑ j : Fin B, h j ^ 2 := fun i ↦ by
    have hsplit : ∀ j : Fin B, (h i - h j) ^ 2 = h i ^ 2 - (2 * h i) * h j + h j ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  simp_rw [inner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Strict positivity of $B \sum_k h_k^2 - (\sum_k h_k)^2$ whenever two entries of `h` differ. -/
theorem oneParamDenom_pos_of_exists_ne {B : ℕ} {h : Fin B → ℝ}
    (hne : ∃ i j : Fin B, h i ≠ h j) :
    0 < (B : ℝ) * (∑ k : Fin B, h k ^ 2) - (∑ k : Fin B, h k) ^ 2 := by
  rcases hne with ⟨i₀, j₀, hij⟩
  have hj₀ : 0 < ∑ j : Fin B, (h i₀ - h j) ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hij)⟩
  have hsum : 0 < ∑ i : Fin B, ∑ j : Fin B, (h i - h j) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, hj₀⟩
  rw [sum_sq_sub_eq_two_mul_oneParamDenom] at hsum; linarith

/-- Any strictly monotone bandwidth vector of length `B ≥ 2` has at least two distinct entries. -/
theorem exists_ne_of_strictMono {B : ℕ} (hB : 2 ≤ B) {h : Fin B → ℝ} (hmono : StrictMono h) :
    ∃ i j : Fin B, h i ≠ h j :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, (hmono (show (⟨0, by omega⟩ : Fin B) < ⟨1, by omega⟩ by simp)).ne⟩

/-- Strict positivity of $B \sum_k h_k^2 - (\sum_k h_k)^2$ for strictly monotone `h` (`2 ≤ B`). -/
theorem oneParamDenom_pos_of_strictMono {B : ℕ} (hB : 2 ≤ B) {h : Fin B → ℝ}
    (hmono : StrictMono h) :
    0 < (B : ℝ) * (∑ k : Fin B, h k ^ 2) - (∑ k : Fin B, h k) ^ 2 :=
  oneParamDenom_pos_of_exists_ne (exists_ne_of_strictMono hB hmono)

/-- Private helper computing `((oneParamDesignMatrix h)ᵀ * oneParamDesignMatrix h).det`. -/
private theorem det_oneParamDesignMatrix_transpose_mul {B : ℕ} (h : Fin B → ℝ) :
    ((oneParamDesignMatrix h)ᵀ * oneParamDesignMatrix h).det =
      (B : ℝ) * (∑ k : Fin B, h k ^ 2) - (∑ k : Fin B, h k) ^ 2 := by
  rw [Matrix.det_fin_two]; simp [Matrix.mul_apply, sq]

/-- The Gram matrix `(oneParamDesignMatrix h)ᵀ * oneParamDesignMatrix h` is invertible whenever
`h` takes at least two distinct values. -/
theorem isUnit_oneParamDesignMatrix_transpose_mul {B : ℕ} {h : Fin B → ℝ}
    (hne : ∃ i j : Fin B, h i ≠ h j) :
    IsUnit ((oneParamDesignMatrix h)ᵀ * oneParamDesignMatrix h) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_oneParamDesignMatrix_transpose_mul]
  exact IsUnit.mk0 _ (oneParamDenom_pos_of_exists_ne hne).ne'

/-- The Gram matrix `(oneParamDesignMatrix h)ᵀ * oneParamDesignMatrix h` is invertible whenever
`2 ≤ B` and `h` is strictly monotone. -/
theorem isUnit_oneParamDesignMatrix_transpose_mul_of_strictMono {B : ℕ} (hB : 2 ≤ B)
    {h : Fin B → ℝ} (hmono : StrictMono h) :
    IsUnit ((oneParamDesignMatrix h)ᵀ * oneParamDesignMatrix h) :=
  isUnit_oneParamDesignMatrix_transpose_mul (exists_ne_of_strictMono hB hmono)

/-- Exact closed-form agreement between `olsBiasWeight (oneParamDesignMatrix h)` and
`oneParamWeight h`. -/
theorem olsBiasWeight_oneParamDesignMatrix_eq {B : ℕ} (h : Fin B → ℝ) (i : Fin B) :
    olsBiasWeight (oneParamDesignMatrix h) i = oneParamWeight h i := by
  let H₁ := oneParamDesignMatrix h
  let G := H₁ᵀ * H₁
  have hH0 : H₁ i 0 = 1 := oneParamDesignMatrix_zero h i
  have hH1 : H₁ i 1 = h i := oneParamDesignMatrix_one h i
  have hG01 : G 0 1 = ∑ k : Fin B, h k := by simp [G, H₁, Matrix.mul_apply]
  have hG11 : G 1 1 = ∑ k : Fin B, h k ^ 2 := by simp [G, H₁, Matrix.mul_apply, sq]
  rw [olsBiasWeight_apply, oneParamWeight_def, ← det_oneParamDesignMatrix_transpose_mul h]
  change (G⁻¹ * H₁ᵀ) 0 i = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.inv_def, Matrix.adjugate_fin_two]
  simp only [Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.transpose_apply, hH0, hH1, hG01, hG11]
  ring

/-- The explicit weights `oneParamWeight h` sum to `1` whenever `h` has two distinct entries. -/
theorem sum_oneParamWeight_eq_one {B : ℕ} {h : Fin B → ℝ} (hne : ∃ i j : Fin B, h i ≠ h j) :
    ∑ i : Fin B, oneParamWeight h i = 1 := by
  simp_rw [← olsBiasWeight_oneParamDesignMatrix_eq]
  exact sum_olsBiasWeight_biasDesignMatrix_eq_one (isUnit_oneParamDesignMatrix_transpose_mul hne)

/-- The explicit weights `oneParamWeight h` annihilate `h` when `h` has two distinct entries. -/
theorem sum_oneParamWeight_mul_eq_zero {B : ℕ} {h : Fin B → ℝ} (hne : ∃ i j : Fin B, h i ≠ h j) :
    ∑ i : Fin B, oneParamWeight h i * h i = 0 := by
  simp_rw [← olsBiasWeight_oneParamDesignMatrix_eq]
  exact sum_olsBiasWeight_biasDesignMatrix_mul_eq_zero
    (isUnit_oneParamDesignMatrix_transpose_mul hne) 0

/-- Scale-invariance of `oneParamWeight` under multiplication by a nonzero bandwidth `h₀`. -/
theorem oneParamWeight_mul_const {B : ℕ} (C : Fin B → ℝ) {h₀ : ℝ} (hh₀ : h₀ ≠ 0) (i : Fin B) :
    oneParamWeight (fun k ↦ C k * h₀) i = oneParamWeight C i := by
  simp_rw [← olsBiasWeight_oneParamDesignMatrix_eq]
  refine congr_fun (olsBiasWeight_eq_of_col_scale
    (H := oneParamDesignMatrix C) (H' := oneParamDesignMatrix fun k ↦ C k * h₀)
    (d := fun _ ↦ h₀) (fun _ ↦ hh₀) (fun _ ↦ rfl) ?_) i
  intro k idx; fin_cases idx; change C k * h₀ = h₀ * C k; ring

/-- Quadratic bandwidth moment scaling under proportional bandwidths `h_i = C_i h₀`. -/
theorem sum_oneParamWeight_mul_const_sq {B : ℕ} (C : Fin B → ℝ) {h₀ : ℝ} (hh₀ : h₀ ≠ 0) :
    (∑ i : Fin B, oneParamWeight (fun k ↦ C k * h₀) i * (C i * h₀) ^ 2) =
      h₀ ^ 2 * ∑ i : Fin B, oneParamWeight C i * C i ^ 2 := by
  simp_rw [oneParamWeight_mul_const C hh₀]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Closed-form expression for the second-order bandwidth moment $\sum_{i=1}^B g_{i,1} C_i^2$. -/
theorem sum_oneParamWeight_mul_sq_eq {B : ℕ} (C : Fin B → ℝ) :
    (∑ i : Fin B, oneParamWeight C i * C i ^ 2) =
      ((∑ k : Fin B, C k ^ 2) ^ 2 - (∑ k : Fin B, C k ^ 3) * (∑ k : Fin B, C k)) /
        ((B : ℝ) * (∑ k : Fin B, C k ^ 2) - (∑ k : Fin B, C k) ^ 2) := by
  set D := (B : ℝ) * (∑ k : Fin B, C k ^ 2) - (∑ k : Fin B, C k) ^ 2
  have hterm : ∀ i : Fin B, oneParamWeight C i * C i ^ 2 =
      ((∑ k : Fin B, C k ^ 2) * C i ^ 2 - C i ^ 3 * (∑ k : Fin B, C k)) / D := fun i ↦ by
    rw [oneParamWeight_def, div_mul_eq_mul_div]; congr 1; ring
  simp_rw [hterm, ← Finset.sum_div]; congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- Private pairwise identity for $(\sum_k C_k^3)(\sum_k C_k) - (\sum_k C_k^2)^2$. -/
private theorem sum_mul_sq_sub_eq_two_mul_cubic {B : ℕ} (C : Fin B → ℝ) :
    (∑ i : Fin B, ∑ j : Fin B, C i * C j * (C i - C j) ^ 2) =
      2 * ((∑ k : Fin B, C k ^ 3) * (∑ k : Fin B, C k) - (∑ k : Fin B, C k ^ 2) ^ 2) := by
  have inner : ∀ i : Fin B, (∑ j : Fin B, C i * C j * (C i - C j) ^ 2) =
      C i ^ 3 * (∑ j : Fin B, C j) - (2 * ∑ j : Fin B, C j ^ 2) * C i ^ 2 +
        C i * (∑ j : Fin B, C j ^ 3) := fun i ↦ by
    have hsplit : ∀ j : Fin B, C i * C j * (C i - C j) ^ 2 =
        C i ^ 3 * C j - (2 * C i ^ 2) * C j ^ 2 + C i * C j ^ 3 := fun _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  simp_rw [inner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]; ring

/-- For positive bandwidth multipliers `C` taking at least two distinct values, the quadratic moment
$\sum_{i=1}^B g_{i,1} C_i^2$ is strictly negative. -/
theorem sum_oneParamWeight_mul_sq_neg {B : ℕ} {C : Fin B → ℝ}
    (hne : ∃ i j : Fin B, C i ≠ C j) (hpos : ∀ k : Fin B, 0 < C k) :
    ∑ i : Fin B, oneParamWeight C i * C i ^ 2 < 0 := by
  rw [sum_oneParamWeight_mul_sq_eq]
  have hD := oneParamDenom_pos_of_exists_ne hne
  rcases hne with ⟨i₀, j₀, hij⟩
  have hj₀ : 0 < ∑ j : Fin B, C i₀ * C j * (C i₀ - C j) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (mul_nonneg (hpos i₀).le (hpos j).le) (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀,
        mul_pos (mul_pos (hpos i₀) (hpos j₀)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hij))⟩
  have hsum : 0 < ∑ i : Fin B, ∑ j : Fin B, C i * C j * (C i - C j) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hpos i).le (hpos j).le) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, hj₀⟩
  rw [sum_mul_sq_sub_eq_two_mul_cubic] at hsum
  exact div_neg_of_neg_of_pos (by linarith) hD

/-- Strict negativity of $\sum_{i=1}^B g_{i,1} C_i^2$ for positive strictly monotone multipliers
with `2 ≤ B`. -/
theorem sum_oneParamWeight_mul_sq_neg_of_strictMono {B : ℕ} (hB : 2 ≤ B) {C : Fin B → ℝ}
    (hmono : StrictMono C) (hpos : ∀ k : Fin B, 0 < C k) :
    ∑ i : Fin B, oneParamWeight C i * C i ^ 2 < 0 :=
  sum_oneParamWeight_mul_sq_neg (exists_ne_of_strictMono hB hmono) hpos

/-! ### Equispaced Bandwidth Multipliers and Asymptotic Limit as $B \to \infty$ -/

/-- Equispaced bandwidth multipliers $C_i = 1 + (i + 1) \frac{h^u - h_0}{h_0 B}$ for
$i \in \mathrm{Fin}\,B$ spanning the bandwidth interval $(h_0, h^u]$. -/
noncomputable def equispacedScale (h₀ hu : ℝ) (B : ℕ) (i : Fin B) : ℝ :=
  1 + (((i : ℕ) + 1 : ℝ) * (hu - h₀)) / (h₀ * (B : ℝ))

theorem equispacedScale_def (h₀ hu : ℝ) (B : ℕ) :
    equispacedScale h₀ hu B =
      fun i : Fin B ↦ 1 + (((i : ℕ) + 1 : ℝ) * (hu - h₀)) / (h₀ * (B : ℝ)) := by rfl

/-- Pointwise evaluation of `equispacedScale`. -/
@[simp, grind =]
theorem equispacedScale_apply (h₀ hu : ℝ) (B : ℕ) (i : Fin B) :
    equispacedScale h₀ hu B i = 1 + (((i : ℕ) + 1 : ℝ) * (hu - h₀)) / (h₀ * (B : ℝ)) := by rfl

/-- Private Faulhaber formula for $\sum_{k=0}^{B-1} (k + 1)$. -/
private theorem sum_fin_succ (B : ℕ) :
    (∑ k : Fin B, ((k : ℕ) + 1 : ℝ)) = (B : ℝ) * ((B : ℝ) + 1) / 2 := by
  induction B with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add]; ring

/-- Private Faulhaber formula for $\sum_{k=0}^{B-1} (k + 1)^2$. -/
private theorem sum_fin_succ_sq (B : ℕ) :
    (∑ k : Fin B, ((k : ℕ) + 1 : ℝ) ^ 2) =
      (B : ℝ) * ((B : ℝ) + 1) * (2 * (B : ℝ) + 1) / 6 := by
  induction B with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add]; ring

/-- Private Faulhaber formula for $\sum_{k=0}^{B-1} (k + 1)^3$. -/
private theorem sum_fin_succ_cube (B : ℕ) :
    (∑ k : Fin B, ((k : ℕ) + 1 : ℝ) ^ 3) = (B : ℝ) ^ 2 * ((B : ℝ) + 1) ^ 2 / 4 := by
  induction B with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add]; ring

/-- Exact finite-`B` closed form for the quadratic bias factor of `equispacedScale` whenever
`2 ≤ B`, `0 < h₀`, and `h₀ < hu`. -/
theorem sum_oneParamWeight_equispacedScale_sq_eq {h₀ hu : ℝ} {B : ℕ}
    (hh₀ : 0 < h₀) (hhu : h₀ < hu) (hB : 2 ≤ B) :
    (∑ i : Fin B, oneParamWeight (equispacedScale h₀ hu B) i *
        (equispacedScale h₀ hu B i) ^ 2) =
      -(1 + ((hu - h₀) / h₀) * (((B : ℝ) + 1) / (B : ℝ)) +
        ((hu - h₀) / h₀) ^ 2 * (((B : ℝ) + 1) / (B : ℝ)) *
          (((B : ℝ) + 2) / (B : ℝ)) / 6) := by
  set C := equispacedScale h₀ hu B
  set a : ℝ := (hu - h₀) / (h₀ * (B : ℝ))
  have hb_ge : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hb_ne : (B : ℝ) ≠ 0 := by linarith
  have ha_ne : a ≠ 0 := div_ne_zero (sub_pos.mpr hhu).ne' (mul_ne_zero hh₀.ne' hb_ne)
  have hC : ∀ k : Fin B, C k = 1 + a * ((k : ℕ) + 1 : ℝ) := fun k ↦ by
    simp only [C, equispacedScale_apply, a]; ring
  have hS1 : (∑ k : Fin B, C k) = (B : ℝ) + a * ((B : ℝ) * ((B : ℝ) + 1) / 2) := by
    simp_rw [hC, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_succ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hS2 : (∑ k : Fin B, C k ^ 2) = (B : ℝ) + 2 * a * ((B : ℝ) * ((B : ℝ) + 1) / 2) +
      a ^ 2 * ((B : ℝ) * ((B : ℝ) + 1) * (2 * (B : ℝ) + 1) / 6) := by
    have hexp : ∀ k : Fin B, C k ^ 2 =
        1 + (2 * a) * ((k : ℕ) + 1 : ℝ) + a ^ 2 * ((k : ℕ) + 1 : ℝ) ^ 2 :=
      fun k ↦ by rw [hC k]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_succ, sum_fin_succ_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hS3 : (∑ k : Fin B, C k ^ 3) = (B : ℝ) + 3 * a * ((B : ℝ) * ((B : ℝ) + 1) / 2) +
      3 * a ^ 2 * ((B : ℝ) * ((B : ℝ) + 1) * (2 * (B : ℝ) + 1) / 6) +
      a ^ 3 * ((B : ℝ) ^ 2 * ((B : ℝ) + 1) ^ 2 / 4) := by
    have hexp : ∀ k : Fin B, C k ^ 3 = 1 + (3 * a) * ((k : ℕ) + 1 : ℝ) +
        (3 * a ^ 2) * ((k : ℕ) + 1 : ℝ) ^ 2 + a ^ 3 * ((k : ℕ) + 1 : ℝ) ^ 3 :=
      fun k ↦ by rw [hC k]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_succ, sum_fin_succ_sq,
      sum_fin_succ_cube, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  set D₀ : ℝ := a ^ 2 * (B : ℝ) ^ 2 * ((B : ℝ) ^ 2 - 1) / 12
  have hD₀_ne : D₀ ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha_ne) (pow_ne_zero 2 hb_ne)) (by nlinarith))
    (by norm_num)
  have hDenom : (B : ℝ) * (∑ k : Fin B, C k ^ 2) - (∑ k : Fin B, C k) ^ 2 = D₀ := by
    rw [hS1, hS2]; dsimp [D₀]; ring
  have hNumer : (∑ k : Fin B, C k ^ 2) ^ 2 - (∑ k : Fin B, C k ^ 3) * (∑ k : Fin B, C k) =
      D₀ * (-(1 + a * ((B : ℝ) + 1) + a ^ 2 * ((B : ℝ) + 1) * ((B : ℝ) + 2) / 6)) := by
    rw [hS1, hS2, hS3]; dsimp [D₀]; ring
  rw [sum_oneParamWeight_mul_sq_eq, hDenom, hNumer, mul_div_cancel_left₀ _ hD₀_ne]
  have ha_eq : a = ((hu - h₀) / h₀) / (B : ℝ) := by dsimp [a]; rw [div_div]
  rw [ha_eq]; field_simp [hb_ne]

/-- As the number `B` of equispaced bandwidths in $(h_0, h^u]$ tends to infinity, the quadratic
bias multiplier $\sum_{i=1}^B g_{i,1} C_i^2$ converges to
$-\bigl(1 + \frac{h^u - h_0}{h_0} + \frac{1}{6}\bigl(\frac{h^u - h_0}{h_0}\bigr)^2\bigr)$. -/
theorem tendsto_sum_oneParamWeight_equispacedScale_sq {h₀ hu : ℝ}
    (hh₀ : 0 < h₀) (hhu : h₀ < hu) :
    Tendsto (fun B : ℕ ↦ ∑ i : Fin B,
        oneParamWeight (equispacedScale h₀ hu B) i * (equispacedScale h₀ hu B i) ^ 2)
      atTop (𝓝 (-(1 + (hu - h₀) / h₀ + ((hu - h₀) / h₀) ^ 2 / 6))) := by
  set δ : ℝ := (hu - h₀) / h₀
  have hratio : ∀ c : ℝ, Tendsto (fun B : ℕ ↦ ((B : ℝ) + c) / (B : ℝ)) atTop (𝓝 1) := fun c ↦ by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat c)
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with B hB
    rw [add_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hlim : Tendsto
      (fun B : ℕ ↦ -(1 + δ * (((B : ℝ) + 1) / (B : ℝ)) +
        δ ^ 2 * (((B : ℝ) + 1) / (B : ℝ)) * (((B : ℝ) + 2) / (B : ℝ)) / 6))
      atTop (𝓝 (-(1 + δ + δ ^ 2 / 6))) := by
    have h1 := tendsto_const_nhds (x := δ).mul (hratio 1)
    have h2 := ((tendsto_const_nhds (x := δ ^ 2).mul (hratio 1)).mul (hratio 2)).div_const 6
    simpa [mul_one] using (tendsto_const_nhds.add h1 |>.add h2).neg
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with B hB
  exact (sum_oneParamWeight_equispacedScale_sq_eq hh₀ hhu hB).symm

/-! ### Two-Parameter Quadratic-$b$ Design Matrix and Weights -/

/-- The $B \times 3$ design matrix with rows $(1, h_i, b_i^2)$ for simultaneous bias reduction in
both a first-order bandwidth $h_i$ and a symmetric-kernel second-order bandwidth $b_i$. -/
def twoParamSqDesignMatrix {B : ℕ} (h b : Fin B → ℝ) : Matrix (Fin B) (Fin 3) ℝ :=
  biasDesignMatrix (Fin.cases (fun x ↦ x) (fun _ x ↦ x ^ 2))
    (fun i j ↦ Fin.cases (h i) (fun _ ↦ b i) j)

theorem twoParamSqDesignMatrix_def {B : ℕ} (h b : Fin B → ℝ) :
    twoParamSqDesignMatrix h b = biasDesignMatrix (Fin.cases (fun x ↦ x) (fun _ x ↦ x ^ 2))
      (fun i j ↦ Fin.cases (h i) (fun _ ↦ b i) j) := by rfl

/-- Column `0` of `twoParamSqDesignMatrix h b` is identically `1`. -/
@[simp, grind =]
theorem twoParamSqDesignMatrix_zero {B : ℕ} (h b : Fin B → ℝ) (i : Fin B) :
    twoParamSqDesignMatrix h b i 0 = 1 := by rfl

/-- Column `1` of `twoParamSqDesignMatrix h b` equals `h i`. -/
@[simp, grind =]
theorem twoParamSqDesignMatrix_one {B : ℕ} (h b : Fin B → ℝ) (i : Fin B) :
    twoParamSqDesignMatrix h b i 1 = h i := by rfl

/-- Column `2` of `twoParamSqDesignMatrix h b` equals `b i ^ 2`. -/
@[simp, grind =]
theorem twoParamSqDesignMatrix_two {B : ℕ} (h b : Fin B → ℝ) (i : Fin B) :
    twoParamSqDesignMatrix h b i 2 = b i ^ 2 := by rfl

/-- The two-parameter OLS bias-reduction weight vector $g_{\cdot, 2}$ associated with
`twoParamSqDesignMatrix h b`. -/
noncomputable def twoParamWeight {B : ℕ} (h b : Fin B → ℝ) : Fin B → ℝ :=
  olsBiasWeight (twoParamSqDesignMatrix h b)

theorem twoParamWeight_def {B : ℕ} (h b : Fin B → ℝ) :
    twoParamWeight h b = olsBiasWeight (twoParamSqDesignMatrix h b) := by rfl

/-- Pointwise evaluation of `twoParamWeight` as row `0` of the OLS projection matrix of
`twoParamSqDesignMatrix h b`. -/
@[simp, grind =]
theorem twoParamWeight_apply {B : ℕ} (h b : Fin B → ℝ) (i : Fin B) :
    twoParamWeight h b i = (((twoParamSqDesignMatrix h b)ᵀ * twoParamSqDesignMatrix h b)⁻¹ *
      (twoParamSqDesignMatrix h b)ᵀ) 0 i := by rfl

/-- The weights `twoParamWeight h b` sum to `1` whenever the Gram matrix is invertible. -/
theorem sum_twoParamWeight_eq_one {B : ℕ} {h b : Fin B → ℝ}
    (hUnit : IsUnit ((twoParamSqDesignMatrix h b)ᵀ * twoParamSqDesignMatrix h b)) :
    ∑ i : Fin B, twoParamWeight h b i = 1 :=
  sum_olsBiasWeight_biasDesignMatrix_eq_one hUnit

/-- The weights `twoParamWeight h b` annihilate the first-order bandwidth column `h` whenever the
Gram matrix is invertible. -/
theorem sum_twoParamWeight_mul_fst_eq_zero {B : ℕ} {h b : Fin B → ℝ}
    (hUnit : IsUnit ((twoParamSqDesignMatrix h b)ᵀ * twoParamSqDesignMatrix h b)) :
    ∑ i : Fin B, twoParamWeight h b i * h i = 0 :=
  sum_olsBiasWeight_biasDesignMatrix_mul_eq_zero hUnit 0

/-- The weights `twoParamWeight h b` annihilate the quadratic second-bandwidth column `i ↦ b i ^ 2`
whenever the Gram matrix is invertible. -/
theorem sum_twoParamWeight_mul_snd_sq_eq_zero {B : ℕ} {h b : Fin B → ℝ}
    (hUnit : IsUnit ((twoParamSqDesignMatrix h b)ᵀ * twoParamSqDesignMatrix h b)) :
    ∑ i : Fin B, twoParamWeight h b i * b i ^ 2 = 0 :=
  sum_olsBiasWeight_biasDesignMatrix_mul_eq_zero hUnit 1

/-- Private helper for column-scaling of `twoParamSqDesignMatrix`. -/
private theorem twoParamSqDesignMatrix_col_scale {B : ℕ} (C C' : Fin B → ℝ) (h₀ b₀ : ℝ)
    (i : Fin B) (k : Fin 2) :
    twoParamSqDesignMatrix (fun m ↦ C m * h₀) (fun m ↦ C' m * b₀) i k.succ =
      Fin.cases h₀ (fun _ ↦ b₀ ^ 2) k * twoParamSqDesignMatrix C C' i k.succ := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · change C i * h₀ = h₀ * C i; ring
  · fin_cases j; change (C' i * b₀) ^ 2 = b₀ ^ 2 * C' i ^ 2; ring

/-- Scaling `h` by a nonzero `h₀` and `b` by a nonzero `b₀` preserves invertibility of the Gram
matrix of `twoParamSqDesignMatrix`. -/
theorem isUnit_twoParamSqDesignMatrix_mul_const_iff {B : ℕ} (C C' : Fin B → ℝ)
    {h₀ b₀ : ℝ} (hh₀ : h₀ ≠ 0) (hb₀ : b₀ ≠ 0) :
    IsUnit ((twoParamSqDesignMatrix (fun i ↦ C i * h₀) (fun i ↦ C' i * b₀))ᵀ *
        twoParamSqDesignMatrix (fun i ↦ C i * h₀) (fun i ↦ C' i * b₀)) ↔
      IsUnit ((twoParamSqDesignMatrix C C')ᵀ * twoParamSqDesignMatrix C C') :=
  isUnit_transpose_mul_iff_of_col_scale (d := Fin.cases h₀ (fun _ ↦ b₀ ^ 2))
    (fun k ↦ Fin.cases hh₀ (fun _ ↦ pow_ne_zero 2 hb₀) k) (fun _ ↦ rfl)
    (twoParamSqDesignMatrix_col_scale C C' h₀ b₀)

/-- Scale-invariance of `twoParamWeight` under proportional bandwidths `h_i = C_i h₀` and
`b_i = C'_i b₀` with `h₀ ≠ 0` and `b₀ ≠ 0`. -/
theorem twoParamWeight_mul_const {B : ℕ} (C C' : Fin B → ℝ)
    {h₀ b₀ : ℝ} (hh₀ : h₀ ≠ 0) (hb₀ : b₀ ≠ 0) :
    twoParamWeight (fun i ↦ C i * h₀) (fun i ↦ C' i * b₀) = twoParamWeight C C' := by
  rw [twoParamWeight_def, twoParamWeight_def]
  exact olsBiasWeight_eq_of_col_scale (d := Fin.cases h₀ (fun _ ↦ b₀ ^ 2))
    (fun k ↦ Fin.cases hh₀ (fun _ ↦ pow_ne_zero 2 hb₀) k) (fun _ ↦ rfl)
    (twoParamSqDesignMatrix_col_scale C C' h₀ b₀)

/-- Pointwise scale-invariance of `twoParamWeight`. -/
theorem twoParamWeight_mul_const_apply {B : ℕ} (C C' : Fin B → ℝ)
    {h₀ b₀ : ℝ} (hh₀ : h₀ ≠ 0) (hb₀ : b₀ ≠ 0) (i : Fin B) :
    twoParamWeight (fun k ↦ C k * h₀) (fun k ↦ C' k * b₀) i = twoParamWeight C C' i :=
  congr_fun (twoParamWeight_mul_const C C' hh₀ hb₀) i

/-- Second-order $h$-moment scaling identity for `twoParamWeight` under proportional bandwidths. -/
theorem sum_twoParamWeight_mul_fst_sq {B : ℕ} (C C' : Fin B → ℝ)
    {h₀ b₀ : ℝ} (hh₀ : h₀ ≠ 0) (hb₀ : b₀ ≠ 0) :
    (∑ i : Fin B, twoParamWeight (fun k ↦ C k * h₀) (fun k ↦ C' k * b₀) i * (C i * h₀) ^ 2) =
      h₀ ^ 2 * ∑ i : Fin B, twoParamWeight C C' i * C i ^ 2 := by
  simp_rw [twoParamWeight_mul_const_apply C C' hh₀ hb₀]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Fourth-order $b$-moment scaling identity for `twoParamWeight` under proportional bandwidths. -/
theorem sum_twoParamWeight_mul_snd_pow_four {B : ℕ} (C C' : Fin B → ℝ)
    {h₀ b₀ : ℝ} (hh₀ : h₀ ≠ 0) (hb₀ : b₀ ≠ 0) :
    (∑ i : Fin B, twoParamWeight (fun k ↦ C k * h₀) (fun k ↦ C' k * b₀) i * (C' i * b₀) ^ 4) =
      b₀ ^ 4 * ∑ i : Fin B, twoParamWeight C C' i * C' i ^ 4 := by
  simp_rw [twoParamWeight_mul_const_apply C C' hh₀ hb₀]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Non-vacuity witness: for `B = 3` strictly increasing positive multiplier vectors
`![2, 3, 4]` and `![2, 3, 5]`, the Gram matrix of `twoParamSqDesignMatrix` is invertible. -/
theorem isUnit_twoParamSqDesignMatrix_example :
    IsUnit ((twoParamSqDesignMatrix ![2, 3, 4] ![2, 3, 5])ᵀ *
      twoParamSqDesignMatrix ![2, 3, 4] ![2, 3, 5]) := by
  let H := twoParamSqDesignMatrix (![2, 3, 4] : Fin 3 → ℝ) (![2, 3, 5] : Fin 3 → ℝ)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_transpose]
  have hdet : H.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [H, twoParamSqDesignMatrix_zero, twoParamSqDesignMatrix_one,
      twoParamSqDesignMatrix_two]
  exact IsUnit.mk0 _ (mul_ne_zero hdet hdet)

end Papers.arxiv_2511_16389
