module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2504_05819.MultiIndexTaylor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Local Polynomial Least-Squares Estimator, Tikhonov Regularization, and Conditional Operators

This module formalizes:

* The local least-squares contrast functional $\tilde{\mathcal{P}}_{J, K} \mapsto \sum_{j=1}^n
  |Y_j - \tilde{\mathcal{P}}_{J, K}(\ldots)|^2 \mathbf{1}_{\mathcal{N}}(X_j)$, the empirical
  design matrix $\mathcal{M}$, the response vector $\mathcal{Y}$, and the normal-equation
  characterization $\mathcal{M}\hat{\alpha} = \mathcal{Y}$.
* The diagonal Tikhonov regularization matrix $\mathcal{S}$ with diagonal entries
  $1 / \binom{|k|}{k_0, \ldots, k_{J-1}}$, positive definiteness of $\mathcal{M} + \mathcal{S}$,
  and the local polynomial regression estimator $\hat{g}(x) = \mathbf{e}_0^\dagger
  (\mathcal{M} + \mathcal{S})^{-1}\mathcal{Y}$.
* The multinomial square-norm bound $\sum_{k \in \mathcal{K}} \xi_{y; k}^2 \binom{|k|}{k_0,
  \ldots, k_{J-1}} \le (1 - \delta^2)^{-1}$ on $\mathcal{N}(x, \delta)$ for $\delta \in [0, 1)$.
* The projected coordinate vector $X_{1,[J]}^*$, normalized direction $X_{1,[J]}^{*,1}$,
  conditional small-ball probability $\Phi_J^*$, conditional radial Lebesgue density condition
  (3.4), and conditional outer-product covariance operator $\Gamma_{\mathcal{N}}$.

## Main declarations

* `Papers.arxiv_2504_05819.localContrast`: local polynomial least-squares objective.
* `Papers.arxiv_2504_05819.designMatrix`: empirical design Gram matrix $\mathcal{M}$.
* `Papers.arxiv_2504_05819.responseVec`: empirical response moment vector $\mathcal{Y}$.
* `Papers.arxiv_2504_05819.isMinOn_localContrast_iff_designMatrix_mulVec_eq`: normal
  equations characterizing minimizers of `localContrast`.
* `Papers.arxiv_2504_05819.tikhonovMatrix`: diagonal Tikhonov matrix $\mathcal{S}$.
* `Papers.arxiv_2504_05819.designMatrix_add_tikhonovMatrix_posDef`: positive definiteness of
  $\mathcal{M} + \mathcal{S}$.
* `Papers.arxiv_2504_05819.localPolyEstimator`: local polynomial regression estimator
  $\hat{g}(x)$.
* `Papers.arxiv_2504_05819.sum_monomialVal_sq_mul_multinomial_le`: multinomial square-norm bound.
* `Papers.arxiv_2504_05819.HasCondRadialDensityBound`: conditional radial density bound (3.4).
* `Papers.arxiv_2504_05819.condCovOp`: conditional outer-product operator $\Gamma_{\mathcal{N}}$.
* `Papers.arxiv_2504_05819.integrableOn_outerProdOp_localBall`: Bochner integrability of
  $(X_1 - x) \otimes (X_1 - x)$ on $\{X_1 \in \mathcal{N}(x, \delta)\}$.
* `Papers.arxiv_2504_05819.summable_inner_condCovOp_basis_tail`: summability of diagonal entries
  $\langle \varphi_{J+m}, \Gamma_{\mathcal{N}} \varphi_{J+m} \rangle$.

## Source correspondence

* Section 2 (`main.tex`, lines 140–156): `localPolyEval`, `localContrast`, `designMatrix`,
  `responseVec`, `isMinOn_localContrast_iff_designMatrix_mulVec_eq`, `tikhonovMatrix`,
  `zeroIndexVec`, `designMatrix_add_tikhonovMatrix_posDef`, `localPolyEstimator`.
* Section 3 (`main.tex`, lines 177–185, 265–267): `coordProj`, `weightedCoordNorm`,
  `normedCoordProj`, `dirSigmaAlgebra`, `condSmallBallProb`, `HasCondRadialDensityBound`,
  `outerProdOp`, `condCovOp`, `inner_condCovOp_basis`.
* Section 5 (`main.tex`, lines 457–461): `sum_monomialVal_sq_mul_multinomial_le`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Matrix Finset
  ProbabilityTheory ENNReal

namespace Papers.arxiv_2504_05819

/-! ### Section 2: Least-Squares Contrast Functional and Normal Equations -/

section LeastSquaresEstimator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Evaluation of a $J$-variate polynomial with coefficient vector `α : multiIndexSet J K → ℝ` at
the projected basis coordinates of `y - x`. -/
def localPolyEval (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ)
    (α : multiIndexSet J K → ℝ) (y : H) : ℝ :=
  ∑ k : multiIndexSet J K, α k * monomialVal x φ J y k.1

/-- Definitional unfolding of `localPolyEval`. -/
theorem localPolyEval_def (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ)
    (α : multiIndexSet J K → ℝ) (y : H) :
    localPolyEval x φ J K α y = ∑ k : multiIndexSet J K, α k * monomialVal x φ J y k.1 := by
  rfl

/-- Local least-squares contrast functional
$\sum_{j=1}^n |Y_j - \tilde{\mathcal{P}}_{J,K}(\ldots)|^2 \mathbf{1}_{\mathcal{N}}(X_j)$. -/
def localContrast (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ} (δ : ℝ)
    (X : Fin n → H) (Y : Fin n → ℝ) (α : multiIndexSet J K → ℝ) : ℝ :=
  ∑ j : Fin n,
    (localBall x δ).indicator (fun _ ↦ (Y j - localPolyEval x φ J K α (X j)) ^ 2) (X j)

/-- Empirical design Gram matrix
$\mathcal{M}_{k, k'} = \sum_{j=1}^n \mathbf{1}_{\mathcal{N}}(X_j) \xi_{j; k} \xi_{j; k'}$. -/
def designMatrix (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ} (δ : ℝ)
    (X : Fin n → H) : Matrix (multiIndexSet J K) (multiIndexSet J K) ℝ :=
  fun k k' ↦
    ∑ j : Fin n,
      (localBall x δ).indicator
        (fun _ ↦ monomialVal x φ J (X j) k.1 * monomialVal x φ J (X j) k'.1) (X j)

/-- Definitional unfolding of `designMatrix`. -/
theorem designMatrix_def (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ} (δ : ℝ)
    (X : Fin n → H) :
    designMatrix x φ J K δ X = fun k k' ↦
      ∑ j : Fin n,
        (localBall x δ).indicator
          (fun _ ↦ monomialVal x φ J (X j) k.1 * monomialVal x φ J (X j) k'.1) (X j) := by
  rfl

/-- Empirical response moment vector
$\mathcal{Y}_k = \sum_{j=1}^n \mathbf{1}_{\mathcal{N}}(X_j) \xi_{j; k} Y_j$. -/
def responseVec (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ} (δ : ℝ)
    (X : Fin n → H) (Y : Fin n → ℝ) : multiIndexSet J K → ℝ :=
  fun k ↦
    ∑ j : Fin n,
      (localBall x δ).indicator (fun _ ↦ monomialVal x φ J (X j) k.1 * Y j) (X j)

/-- Definitional unfolding of `responseVec`. -/
theorem responseVec_def (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ} (δ : ℝ)
    (X : Fin n → H) (Y : Fin n → ℝ) :
    responseVec x φ J K δ X Y = fun k ↦
      ∑ j : Fin n,
        (localBall x δ).indicator (fun _ ↦ monomialVal x φ J (X j) k.1 * Y j) (X j) := by
  rfl

private theorem localPolyEval_add (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ)
    (α h : multiIndexSet J K → ℝ) (y : H) :
    localPolyEval x φ J K (α + h) y =
      localPolyEval x φ J K α y + localPolyEval x φ J K h y := by
  simp only [localPolyEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem dotProduct_designMatrix_mulVec (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ)
    {n : ℕ} (δ : ℝ) (X : Fin n → H) (u v : multiIndexSet J K → ℝ) :
    dotProduct u (designMatrix x φ J K δ X *ᵥ v) =
      ∑ j : Fin n,
        (localBall x δ).indicator
          (fun _ ↦ localPolyEval x φ J K u (X j) * localPolyEval x φ J K v (X j)) (X j) := by
  simp only [dotProduct, Matrix.mulVec, designMatrix, localPolyEval, Finset.mul_sum,
    Finset.sum_mul]
  conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (j : Fin n) _ ↦ ?_
  by_cases hj : X j ∈ localBall x δ
  · simp only [hj, indicator_of_mem]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (k : multiIndexSet J K) _ ↦
      Finset.sum_congr rfl fun (k' : multiIndexSet J K) _ ↦ ?_
    ring
  · simp [hj]

private theorem dotProduct_responseVec (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ}
    (δ : ℝ) (X : Fin n → H) (Y : Fin n → ℝ) (h : multiIndexSet J K → ℝ) :
    dotProduct h (responseVec x φ J K δ X Y) =
      ∑ j : Fin n,
        (localBall x δ).indicator (fun _ ↦ localPolyEval x φ J K h (X j) * Y j) (X j) := by
  simp only [dotProduct, responseVec, localPolyEval, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (j : Fin n) _ ↦ ?_
  by_cases hj : X j ∈ localBall x δ
  · simp only [hj, indicator_of_mem]
    refine Finset.sum_congr rfl fun (k : multiIndexSet J K) _ ↦ ?_
    ring
  · simp [hj]

private theorem localContrast_add (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ} (δ : ℝ)
    (X : Fin n → H) (Y : Fin n → ℝ) (α h : multiIndexSet J K → ℝ) :
    localContrast x φ J K δ X Y (α + h) =
      localContrast x φ J K δ X Y α +
        2 * dotProduct h (designMatrix x φ J K δ X *ᵥ α - responseVec x φ J K δ X Y) +
        dotProduct h (designMatrix x φ J K δ X *ᵥ h) := by
  rw [dotProduct_sub, dotProduct_designMatrix_mulVec, dotProduct_responseVec,
    dotProduct_designMatrix_mulVec]
  dsimp only [localContrast]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun (j : Fin n) _ ↦ ?_
  by_cases hj : X j ∈ localBall x δ
  · simp only [hj, indicator_of_mem, localPolyEval_add]
    ring
  · simp [hj]

/-- Normal equation characterization: `α` globally minimizes `localContrast` if and only if
`designMatrix *ᵥ α = responseVec`. -/
theorem isMinOn_localContrast_iff_designMatrix_mulVec_eq (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) {n : ℕ} (δ : ℝ) (X : Fin n → H) (Y : Fin n → ℝ) (α : multiIndexSet J K → ℝ) :
    IsMinOn (localContrast x φ J K δ X Y) Set.univ α ↔
      designMatrix x φ J K δ X *ᵥ α = responseVec x φ J K δ X Y := by
  constructor
  · intro hmin
    have hlin : ∀ h : multiIndexSet J K → ℝ,
        dotProduct h (designMatrix x φ J K δ X *ᵥ α - responseVec x φ J K δ X Y) = 0 := by
      intro h
      set L := dotProduct h (designMatrix x φ J K δ X *ᵥ α - responseVec x φ J K δ X Y)
      set Q := dotProduct h (designMatrix x φ J K δ X *ᵥ h)
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * L + t ^ 2 * Q := by
        intro t
        have hle : localContrast x φ J K δ X Y α ≤
            localContrast x φ J K δ X Y (α + t • h) := hmin (Set.mem_univ _)
        rw [localContrast_add] at hle
        have hL : dotProduct (t • h)
            (designMatrix x φ J K δ X *ᵥ α - responseVec x φ J K δ X Y) = t * L := by
          simp [L]
          ring
        have hQ : dotProduct (t • h) (designMatrix x φ J K δ X *ᵥ (t • h)) = t ^ 2 * Q := by
          simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Q]
          ring
        linarith
      by_contra hL_ne
      rcases lt_or_gt_of_ne hL_ne with hL_neg | hL_pos
      · rcases le_or_gt Q 0 with hQ_le | hQ_pos
        · have := hquad 1
          nlinarith
        · have := hquad ((-L) / Q)
          have hcalc : 2 * ((-L) / Q) * L + ((-L) / Q) ^ 2 * Q = -(L ^ 2) / Q := by
            field_simp [hQ_pos.ne']
            ring
          rw [hcalc] at this
          have hneg : -(L ^ 2) / Q < 0 :=
            div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hL_ne)) hQ_pos
          linarith
      · rcases le_or_gt Q 0 with hQ_le | hQ_pos
        · have := hquad (-1)
          nlinarith
        · have := hquad ((-L) / Q)
          have hcalc : 2 * ((-L) / Q) * L + ((-L) / Q) ^ 2 * Q = -(L ^ 2) / Q := by
            field_simp [hQ_pos.ne']
            ring
          rw [hcalc] at this
          have hneg : -(L ^ 2) / Q < 0 :=
            div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hL_ne)) hQ_pos
          linarith
    ext k
    have hk := hlin (Pi.single k 1)
    simp only [single_dotProduct, one_mul, Pi.sub_apply, sub_eq_zero] at hk
    exact hk
  · intro heq β _
    rw [Set.mem_ofPred_eq]
    have hdiff : β = α + (β - α) := (add_sub_cancel α β).symm
    rw [hdiff, localContrast_add, heq, sub_self, dotProduct_zero, mul_zero, add_zero,
      dotProduct_designMatrix_mulVec]
    have hnonneg : 0 ≤ ∑ j : Fin n,
        (localBall x δ).indicator
          (fun _ ↦ localPolyEval x φ J K (β - α) (X j) * localPolyEval x φ J K (β - α) (X j))
          (X j) := by
      refine Finset.sum_nonneg fun (j : Fin n) _ ↦ ?_
      by_cases hj : X j ∈ localBall x δ
      · simp [hj, mul_self_nonneg]
      · simp [hj]
    linarith

/-! ### Tikhonov Regularization Matrix and Local Polynomial Estimator -/

/-- Diagonal Tikhonov regularization matrix $\mathcal{S}$ whose $(k, k)$ entry equals
$1 / \binom{|k|}{k_0, \ldots, k_{J-1}}$. -/
def tikhonovMatrix (J K : ℕ) : Matrix (multiIndexSet J K) (multiIndexSet J K) ℝ :=
  Matrix.diagonal fun k ↦ ((Nat.multinomial Finset.univ k.1 : ℝ)⁻¹)

/-- Definitional unfolding of `tikhonovMatrix`. -/
theorem tikhonovMatrix_def (J K : ℕ) :
    tikhonovMatrix J K =
      Matrix.diagonal fun k ↦ ((Nat.multinomial Finset.univ k.1 : ℝ)⁻¹) := by
  rfl

/-- Diagonal entry of `tikhonovMatrix J K` at `k`. -/
@[simp, grind =]
theorem tikhonovMatrix_apply_same (J K : ℕ) (k : multiIndexSet J K) :
    tikhonovMatrix J K k k = ((Nat.multinomial Finset.univ k.1 : ℝ)⁻¹) := by
  simp [tikhonovMatrix]

/-- Off-diagonal entries of `tikhonovMatrix J K` vanish. -/
@[simp]
theorem tikhonovMatrix_apply_of_ne {J K : ℕ} {k k' : multiIndexSet J K} (hne : k ≠ k') :
    tikhonovMatrix J K k k' = 0 := by
  simp [tikhonovMatrix, hne]

/-- Every diagonal entry of `tikhonovMatrix J K` is strictly positive. -/
theorem tikhonovMatrix_diag_pos (J K : ℕ) (k : multiIndexSet J K) :
    0 < tikhonovMatrix J K k k := by
  rw [tikhonovMatrix_apply_same, inv_pos, Nat.cast_pos]
  have hspec := Nat.multinomial_spec Finset.univ k.1
  have hfact_pos : 0 < (∑ i : Fin J, k.1 i).factorial := Nat.factorial_pos _
  rw [← hspec] at hfact_pos
  exact Nat.pos_of_mul_pos_left hfact_pos

/-- The empirical design Gram matrix `designMatrix` is symmetric and positive semidefinite. -/
theorem designMatrix_posSemidef (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ} (δ : ℝ)
    (X : Fin n → H) :
    (designMatrix x φ J K δ X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext k k'
    simp only [Matrix.conjTranspose_apply, star_trivial, designMatrix]
    refine Finset.sum_congr rfl fun (j : Fin n) _ ↦ ?_
    by_cases hj : X j ∈ localBall x δ
    · simp [hj, mul_comm]
    · simp [hj]
  · simp only [star_trivial]
    rw [dotProduct_designMatrix_mulVec]
    refine Finset.sum_nonneg fun (j : Fin n) _ ↦ ?_
    by_cases hj : X j ∈ localBall x δ
    · simp [hj, mul_self_nonneg]
    · simp [hj]

/-- The diagonal Tikhonov matrix `tikhonovMatrix J K` is positive definite. -/
theorem tikhonovMatrix_posDef (J K : ℕ) :
    (tikhonovMatrix J K).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext k k'
    by_cases hkk' : k = k'
    · subst hkk'; simp
    · simp [hkk', Ne.symm hkk']
  · simp only [star_trivial, dotProduct, tikhonovMatrix, Matrix.mulVec_diagonal]
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · have hpos : 0 < (Nat.multinomial Finset.univ k.1 : ℝ)⁻¹ := by
        simpa [tikhonovMatrix] using tikhonovMatrix_diag_pos J K k
      nlinarith [sq_nonneg (v k)]
    · have hpos : 0 < (Nat.multinomial Finset.univ k₀.1 : ℝ)⁻¹ := by
        simpa [tikhonovMatrix] using tikhonovMatrix_diag_pos J K k₀
      have hsq : 0 < v k₀ * v k₀ := mul_self_pos.mpr hk₀
      nlinarith

/-- The Tikhonov-regularized design matrix $\mathcal{M} + \mathcal{S}$ is positive definite. -/
theorem designMatrix_add_tikhonovMatrix_posDef (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) {n : ℕ} (δ : ℝ) (X : Fin n → H) :
    (designMatrix x φ J K δ X + tikhonovMatrix J K).PosDef :=
  Matrix.PosDef.posSemidef_add (designMatrix_posSemidef x φ J K δ X) (tikhonovMatrix_posDef J K)

/-- The Tikhonov-regularized design matrix $\mathcal{M} + \mathcal{S}$ is invertible. -/
theorem isUnit_designMatrix_add_tikhonovMatrix (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) {n : ℕ} (δ : ℝ) (X : Fin n → H) :
    IsUnit (designMatrix x φ J K δ X + tikhonovMatrix J K) :=
  (designMatrix_add_tikhonovMatrix_posDef x φ J K δ X).isUnit

/-- Standard unit basis vector $\mathbf{e}_0 \in \mathbb{R}^{\mathcal{K}}$ selecting the
constant-term coefficient (`k = 0`) when `1 ≤ K`. -/
def zeroIndexVec (J K : ℕ) (hK : 1 ≤ K) : multiIndexSet J K → ℝ :=
  Pi.single ⟨0, zero_mem_multiIndexSet hK⟩ 1

/-- Definitional unfolding of `zeroIndexVec`. -/
theorem zeroIndexVec_def (J K : ℕ) (hK : 1 ≤ K) :
    zeroIndexVec J K hK = Pi.single ⟨0, zero_mem_multiIndexSet hK⟩ 1 := by
  rfl

/-- Evaluation of `zeroIndexVec` at the zero multi-index equals `1`. -/
@[simp, grind =]
theorem zeroIndexVec_zero (J K : ℕ) (hK : 1 ≤ K) :
    zeroIndexVec J K hK ⟨0, zero_mem_multiIndexSet hK⟩ = 1 := by
  simp [zeroIndexVec]

/-- Evaluation of `zeroIndexVec` at any nonzero multi-index equals `0`. -/
@[simp]
theorem zeroIndexVec_apply_of_ne (J K : ℕ) (hK : 1 ≤ K) {k : multiIndexSet J K}
    (hk : k ≠ ⟨0, zero_mem_multiIndexSet hK⟩) :
    zeroIndexVec J K hK k = 0 := by
  simp [zeroIndexVec, hk]

/-- Functional local polynomial regression estimator
$\hat{g}(x) = \mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathcal{Y}$. -/
def localPolyEstimator (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ} (hK : 1 ≤ K)
    (δ : ℝ) (X : Fin n → H) (Y : Fin n → ℝ) : ℝ :=
  dotProduct (zeroIndexVec J K hK)
    ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ responseVec x φ J K δ X Y)

/-- Definitional unfolding of `localPolyEstimator`. -/
theorem localPolyEstimator_def (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ} (hK : 1 ≤ K)
    (δ : ℝ) (X : Fin n → H) (Y : Fin n → ℝ) :
    localPolyEstimator x φ J K hK δ X Y =
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ responseVec x φ J K δ X Y) := by
  rfl

/-- Multinomial square-norm bound (Section 5, eq. (5.10)): for `y ∈ localBall x δ` with
`0 ≤ δ < 1`, $\sum_{k \in \mathcal{K}} \xi_{y; k}^2 \binom{|k|}{k_0, \ldots, k_{J-1}}
\le (1 - \delta^2)^{-1}$. -/
theorem sum_monomialVal_sq_mul_multinomial_le (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ)
    {y : H} {δ : ℝ} (hδ1 : δ < 1) (hy : y ∈ localBall x δ) :
    (∑ k : multiIndexSet J K,
      (monomialVal x φ J y k.1) ^ 2 * (Nat.multinomial Finset.univ k.1 : ℝ)) ≤
      (1 - δ ^ 2)⁻¹ := by
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (mem_localBall_iff.mp hy)
  have hsum_attach :
      (∑ k : multiIndexSet J K,
        (monomialVal x φ J y k.1) ^ 2 * (Nat.multinomial Finset.univ k.1 : ℝ)) =
      ∑ k ∈ multiIndexSet J K,
        (monomialVal x φ J y k) ^ 2 * (Nat.multinomial Finset.univ k : ℝ) := by
    exact Finset.sum_attach (multiIndexSet J K) fun k ↦
      (monomialVal x φ J y k) ^ 2 * (Nat.multinomial Finset.univ k : ℝ)
  rw [hsum_attach, multiIndexSet_eq_biUnion_piAntidiag, Finset.sum_biUnion]
  · have hdeg_bound : ∀ d ∈ Finset.range K,
        (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin J)) d,
          (monomialVal x φ J y k) ^ 2 * (Nat.multinomial Finset.univ k : ℝ)) ≤
          (δ ^ 2) ^ d := by
      intro d _
      have hmult :
          (∑ l : Fin J, ⟪y - x, φ l.val⟫_ℝ ^ 2) ^ d =
            ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin J)) d,
              (Nat.multinomial Finset.univ k : ℝ) *
                ∏ l : Fin J, (⟪y - x, φ l.val⟫_ℝ ^ 2) ^ k l :=
        Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin J))
          (fun l : Fin J ↦ ⟪y - x, φ l.val⟫_ℝ ^ 2) d
      have hterm_eq :
          (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin J)) d,
            (monomialVal x φ J y k) ^ 2 * (Nat.multinomial Finset.univ k : ℝ)) =
          (∑ l : Fin J, ⟪y - x, φ l.val⟫_ℝ ^ 2) ^ d := by
        rw [hmult]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [monomialVal_def, ← Finset.prod_pow, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        ring
      rw [hterm_eq]
      have hcoord_le : ∑ l : Fin J, ⟪y - x, φ l.val⟫_ℝ ^ 2 ≤ δ ^ 2 := by
        have hproj : ∑ l : Fin J, ⟪y - x, φ l.val⟫_ℝ ^ 2 = ‖basisProj φ J (y - x)‖ ^ 2 := by
          rw [basisProj_def, ← real_inner_self_eq_norm_sq, sum_inner]
          have hortho : ∀ i j : Fin J, ⟪φ i.val, φ j.val⟫_ℝ = if i = j then 1 else 0 := by
            intro i j
            rcases eq_or_ne i j with rfl | hij
            · simp [φ.orthonormal.1 i.val]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
              exact φ.orthonormal.2 (Fin.val_injective.ne hij)
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum]
          simp_rw [real_inner_smul_left, real_inner_smul_right, hortho i, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
        rw [hproj]
        have h1 : ‖basisProj φ J (y - x)‖ ≤ δ :=
          (norm_basisProj_le φ J (y - x)).trans (mem_localBall_iff.mp hy)
        nlinarith [norm_nonneg (basisProj φ J (y - x))]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcoord_le d
    calc
      ∑ d ∈ Finset.range K,
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin J)) d,
            (monomialVal x φ J y k) ^ 2 * (Nat.multinomial Finset.univ k : ℝ) ≤
        ∑ d ∈ Finset.range K, (δ ^ 2) ^ d := Finset.sum_le_sum hdeg_bound
      _ ≤ ∑' d : ℕ, (δ ^ 2) ^ d := by
        have hsumm : Summable fun d : ℕ ↦ (δ ^ 2) ^ d :=
          summable_geometric_of_lt_one (sq_nonneg δ) (by nlinarith)
        exact hsumm.sum_le_tsum (Finset.range K) (fun _ _ ↦ pow_nonneg (sq_nonneg δ) _)
      _ = (1 - δ ^ 2)⁻¹ := tsum_geometric_of_lt_one (sq_nonneg δ) (by nlinarith)
  · intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_piAntidiag] at hk1 hk2
    exact hne (hk1.1.symm.trans hk2.1)

end LeastSquaresEstimator

/-! ### Section 3: Conditional Radial Density Condition and Conditional Covariance Operator -/

section ConditionalStructures

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite-dimensional basis coordinate vector
$y_{[J]}^* = (\langle y - x, \varphi_0 \rangle, \ldots, \langle y - x, \varphi_{J-1} \rangle)
\in \mathbb{R}^J$. -/
def coordProj (x : H) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (y : H) : EuclideanSpace ℝ (Fin J) :=
  (WithLp.equiv 2 (Fin J → ℝ)).symm fun l ↦ ⟪y - x, φ l.val⟫_ℝ

/-- Coordinate evaluation of `coordProj`. -/
@[simp, grind =]
theorem coordProj_apply (x : H) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (y : H) (l : Fin J) :
    coordProj x φ J y l = ⟪y - x, φ l.val⟫_ℝ := by
  rfl

/-- Weighted Euclidean norm $\|v\|_\lambda = \sqrt{\sum_{l < J} (w_l v_l)^2}$ on $\mathbb{R}^J$
(instantiated in Proposition 3.1 with $w_l = \lambda_l^{-1/2}$). -/
def weightedCoordNorm {J : ℕ} (w : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) : ℝ :=
  Real.sqrt (∑ l : Fin J, (w l * v l) ^ 2)

/-- Definitional unfolding of `weightedCoordNorm`. -/
theorem weightedCoordNorm_def {J : ℕ} (w : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    weightedCoordNorm w v = Real.sqrt (∑ l : Fin J, (w l * v l) ^ 2) := by
  rfl

/-- Normalized directional projection $y_{[J]}^{*,1} = y_{[J]}^* / \|y_{[J]}^*\|_\lambda$. -/
def normedCoordProj {J : ℕ} (normLam : EuclideanSpace ℝ (Fin J) → ℝ)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (y : H) : EuclideanSpace ℝ (Fin J) :=
  (normLam (coordProj x φ J y))⁻¹ • coordProj x φ J y

/-- Definitional unfolding of `normedCoordProj`. -/
theorem normedCoordProj_def {J : ℕ} (normLam : EuclideanSpace ℝ (Fin J) → ℝ)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (y : H) :
    normedCoordProj normLam x φ y =
      (normLam (coordProj x φ J y))⁻¹ • coordProj x φ J y := by
  rfl

/-- Sub-$\sigma$-algebra $\sigma(X_{1,[J]}^{*,1})$ generated by the normalized projected
covariate. -/
@[instance_reducible]
def dirSigmaAlgebra {Ω : Type*} {J : ℕ}
    (normLam : EuclideanSpace ℝ (Fin J) → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (X₁ : Ω → H) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ normedCoordProj normLam x φ (X₁ ω))
    (borel (EuclideanSpace ℝ (Fin J)))

/-- Definitional unfolding of `dirSigmaAlgebra`. -/
theorem dirSigmaAlgebra_def {Ω : Type*} {J : ℕ}
    (normLam : EuclideanSpace ℝ (Fin J) → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H)
    (X₁ : Ω → H) :
    dirSigmaAlgebra normLam x φ X₁ =
      MeasurableSpace.comap (fun ω ↦ normedCoordProj normLam x φ (X₁ ω))
        (borel (EuclideanSpace ℝ (Fin J))) := by
  rfl

/-- Conditional small-ball probability
$\Phi_J^* = P[X_1 \in \mathcal{N} \mid X_{1,[J]}^{*,1}]$. -/
def condSmallBallProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {J : ℕ}
    (normLam : EuclideanSpace ℝ (Fin J) → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) (δ : ℝ)
    (X₁ : Ω → H) : Ω → ℝ :=
  P[(localBall x δ).indicator (fun _ ↦ (1 : ℝ)) ∘ X₁ | dirSigmaAlgebra normLam x φ X₁]

/-- Definitional unfolding of `condSmallBallProb`. -/
theorem condSmallBallProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {J : ℕ}
    (normLam : EuclideanSpace ℝ (Fin J) → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) (δ : ℝ)
    (X₁ : Ω → H) :
    condSmallBallProb P normLam x φ δ X₁ =
      P[(localBall x δ).indicator (fun _ ↦ (1 : ℝ)) ∘ X₁ | dirSigmaAlgebra normLam x φ X₁] := by
  rfl

/-- Condition (3.4): conditional radial Lebesgue density regularity of
$\|X_{1,[J]}^*\|_\lambda$ given $X_{1,[J]}^{*,1}$ on $\{X_1 \in \mathcal{N}\}$, with uniform upper
bound $t \cdot p_{J,\delta}(t; X_{1,[J]}^{*,1}) \le c_1 J$ on an event of conditional probability
at least $P[X_1 \in \mathcal{N}] / c_2$. -/
def HasCondRadialDensityBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {J : ℕ}
    (normLam : EuclideanSpace ℝ (Fin J) → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) (δ : ℝ)
    (X₁ : Ω → H) (c₁ c₂ : ℝ) : Prop :=
  ∃ p : Ω → ℝ → ℝ,
    Measurable[dirSigmaAlgebra normLam x φ X₁] (fun ω ↦ ∀ t > 0, t * p ω t ≤ c₁ * (J : ℝ)) ∧
    (∀ ω t, 0 ≤ p ω t) ∧
    (∀ ω t, t ≤ 0 → p ω t = 0) ∧
    (∀ ω, 0 < condSmallBallProb P normLam x φ δ X₁ ω → ∫ t in Ioi (0 : ℝ), p ω t = 1) ∧
    (∀ A : Set ℝ, MeasurableSet A →
      (fun ω ↦ condSmallBallProb P normLam x φ δ X₁ ω * ∫ t in A, p ω t) =ᵐ[P]
        P[(fun ω ↦ (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X₁ ω) *
            A.indicator (fun _ ↦ (1 : ℝ)) (normLam (coordProj x φ J (X₁ ω)))) |
          dirSigmaAlgebra normLam x φ X₁]) ∧
    P.real (X₁ ⁻¹' localBall x δ) / c₂ ≤
      P.real ((X₁ ⁻¹' localBall x δ) ∩ {ω | ∀ t > 0, t * p ω t ≤ c₁ * (J : ℝ)})

/-- Definitional unfolding of `HasCondRadialDensityBound`. -/
theorem HasCondRadialDensityBound_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {J : ℕ}
    (normLam : EuclideanSpace ℝ (Fin J) → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) (δ : ℝ)
    (X₁ : Ω → H) (c₁ c₂ : ℝ) :
    HasCondRadialDensityBound P normLam x φ δ X₁ c₁ c₂ ↔
      ∃ p : Ω → ℝ → ℝ,
        Measurable[dirSigmaAlgebra normLam x φ X₁] (fun ω ↦ ∀ t > 0, t * p ω t ≤ c₁ * (J : ℝ)) ∧
        (∀ ω t, 0 ≤ p ω t) ∧
        (∀ ω t, t ≤ 0 → p ω t = 0) ∧
        (∀ ω, 0 < condSmallBallProb P normLam x φ δ X₁ ω → ∫ t in Ioi (0 : ℝ), p ω t = 1) ∧
        (∀ A : Set ℝ, MeasurableSet A →
          (fun ω ↦ condSmallBallProb P normLam x φ δ X₁ ω * ∫ t in A, p ω t) =ᵐ[P]
            P[(fun ω ↦ (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X₁ ω) *
                A.indicator (fun _ ↦ (1 : ℝ)) (normLam (coordProj x φ J (X₁ ω)))) |
              dirSigmaAlgebra normLam x φ X₁]) ∧
        P.real (X₁ ⁻¹' localBall x δ) / c₂ ≤
          P.real ((X₁ ⁻¹' localBall x δ) ∩ {ω | ∀ t > 0, t * p ω t ≤ c₁ * (J : ℝ)}) := by
  rfl

/-- Rank-one outer product operator $(u \otimes v)(w) = \langle u, w \rangle v$ on a real
Hilbert space. -/
def outerProdOp (u v : H) : H →L[ℝ] H :=
  ContinuousLinearMap.smulRight (innerSL ℝ u) v

/-- Application of `outerProdOp u v` to `w`. -/
@[simp, grind =]
theorem outerProdOp_apply (u v w : H) :
    outerProdOp u v w = ⟪u, w⟫_ℝ • v := by
  rfl

/-- Quadratic form
$\langle \varphi, (u \otimes u)\varphi \rangle = \langle u, \varphi \rangle^2$. -/
theorem inner_outerProdOp_self (u w : H) :
    ⟪w, outerProdOp u u w⟫_ℝ = ⟪u, w⟫_ℝ ^ 2 := by
  rw [outerProdOp_apply, real_inner_smul_right, real_inner_comm w u, sq]

/-- Conditional covariance operator
$\Gamma_{\mathcal{N}} = \mathbb{E}(X_1^* \otimes X_1^* \mid X_1 \in \mathcal{N})$ (eq. (3.12)). -/
def condCovOp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : H) (δ : ℝ) (X₁ : Ω → H) : H →L[ℝ] H :=
  (P.real (X₁ ⁻¹' localBall x δ))⁻¹ •
    ∫ ω in X₁ ⁻¹' localBall x δ, outerProdOp (X₁ ω - x) (X₁ ω - x) ∂P

/-- Definitional unfolding of `condCovOp`. -/
theorem condCovOp_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : H) (δ : ℝ) (X₁ : Ω → H) :
    condCovOp P x δ X₁ =
      (P.real (X₁ ⁻¹' localBall x δ))⁻¹ •
        ∫ ω in X₁ ⁻¹' localBall x δ, outerProdOp (X₁ ω - x) (X₁ ω - x) ∂P := by
  rfl

private theorem continuous_outerProdOp_self :
    Continuous (fun u : H ↦ outerProdOp u u) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set M : ℝ := 2 * ‖u₀‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun {u} hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu_le1 : ‖u - u₀‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have hu_leε : ‖u - u₀‖ < ε / M := lt_of_lt_of_le hu (min_le_right _ _)
  have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 := by
    calc
      ‖u‖ = ‖(u - u₀) + u₀‖ := by congr 1; abel
      _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖u₀‖ := by linarith
      _ = ‖u₀‖ + 1 := add_comm _ _
  have hop : ‖outerProdOp u u - outerProdOp u₀ u₀‖ ≤ ‖u - u₀‖ * (‖u‖ + ‖u₀‖) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    calc
      ‖(outerProdOp u u - outerProdOp u₀ u₀) w‖
        = ‖⟪u - u₀, w⟫_ℝ • u + ⟪u₀, w⟫_ℝ • (u - u₀)‖ := by
            congr 1
            simp only [FunLike.coe_sub, Pi.sub_apply, outerProdOp_apply,
              inner_sub_left, sub_smul, smul_sub]
            abel
      _ ≤ ‖⟪u - u₀, w⟫_ℝ • u‖ + ‖⟪u₀, w⟫_ℝ • (u - u₀)‖ := norm_add_le _ _
      _ = |⟪u - u₀, w⟫_ℝ| * ‖u‖ + |⟪u₀, w⟫_ℝ| * ‖u - u₀‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖u - u₀‖ * ‖w‖) * ‖u‖ + (‖u₀‖ * ‖w‖) * ‖u - u₀‖ := by
            gcongr <;> exact abs_real_inner_le_norm _ _
      _ = ‖u - u₀‖ * (‖u‖ + ‖u₀‖) * ‖w‖ := by ring
  calc
    ‖outerProdOp u u - outerProdOp u₀ u₀‖ ≤ ‖u - u₀‖ * (‖u‖ + ‖u₀‖) := hop
    _ ≤ ‖u - u₀‖ * M := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hu_leε hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

private theorem stronglyMeasurable_outerProdOp_sub [MeasurableSpace H]
    [OpensMeasurableSpace H] (φ : HilbertBasis ℕ ℝ H) (x : H) :
    StronglyMeasurable (fun z : H ↦ outerProdOp (z - x) (z - x)) := by
  have hterm : ∀ N : ℕ,
      StronglyMeasurable
        (fun z : H ↦ outerProdOp (basisProj φ N (z - x)) (basisProj φ N (z - x))) := by
    intro N
    have heq : (fun z : H ↦ outerProdOp (basisProj φ N (z - x)) (basisProj φ N (z - x))) =
        ∑ i : Fin N, ∑ j : Fin N,
          fun z : H ↦ (⟪z - x, φ i.val⟫_ℝ * ⟪z - x, φ j.val⟫_ℝ) •
            outerProdOp (φ i.val) (φ j.val) := by
      ext z w
      simp only [Finset.sum_apply, FunLike.coe_sum, FunLike.coe_smul, Pi.smul_apply,
        outerProdOp_apply, basisProj_def, sum_inner, real_inner_smul_left, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ring
    rw [heq]
    refine Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
      Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦ ?_
    have hm : Measurable fun z : H ↦ ⟪z - x, φ i.val⟫_ℝ * ⟪z - x, φ j.val⟫_ℝ :=
      (((continuous_id.sub continuous_const).inner continuous_const).mul
        ((continuous_id.sub continuous_const).inner continuous_const)).measurable
    exact hm.stronglyMeasurable.smul_const _
  refine stronglyMeasurable_of_tendsto atTop hterm (tendsto_pi_nhds.mpr fun z ↦ ?_)
  have hhas : Tendsto (fun N ↦ basisProj φ N (z - x)) atTop (𝓝 (z - x)) := by
    have hsum : (fun N ↦ basisProj φ N (z - x)) =
        fun N ↦ ∑ n ∈ Finset.range N, (φ.repr (z - x)) n • φ n := by
      funext N
      rw [basisProj_def, Fin.sum_univ_eq_sum_range (fun n ↦ ⟪z - x, φ n⟫_ℝ • φ n)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [φ.repr_apply_apply, real_inner_comm]
    rw [hsum]
    exact (φ.hasSum_repr (z - x)).tendsto_sum_nat
  exact (continuous_outerProdOp_self.continuousAt.tendsto).comp hhas

/-- Bochner integrability of `(X₁ ω - x) ⊗ (X₁ ω - x)` on `X₁ ⁻¹' localBall x δ` for any
finite measure and measurable `X₁` on a Hilbert space admitting a countable Hilbert basis. -/
theorem integrableOn_outerProdOp_localBall [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (x : H) (δ : ℝ) {X₁ : Ω → H} (hX₁ : Measurable X₁) (φ : HilbertBasis ℕ ℝ H) :
    IntegrableOn (fun ω ↦ outerProdOp (X₁ ω - x) (X₁ ω - x))
      (X₁ ⁻¹' localBall x δ) P := by
  have hsm_comp :
      StronglyMeasurable (fun ω ↦ outerProdOp (X₁ ω - x) (X₁ ω - x)) :=
    (stronglyMeasurable_outerProdOp_sub φ x).comp_measurable hX₁
  have hball_meas : MeasurableSet (X₁ ⁻¹' localBall x δ) := hX₁ (measurableSet_localBall x δ)
  refine (integrable_indicator_iff hball_meas).mp ?_
  refine Integrable.of_bound (hsm_comp.indicator hball_meas).aestronglyMeasurable
    ((max 0 δ) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : X₁ ω ∈ localBall x δ
  · simp only [mem_preimage, hω, indicator_of_mem]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [outerProdOp_apply, norm_smul, Real.norm_eq_abs]
    have hnorm_u : ‖X₁ ω - x‖ ≤ max 0 δ :=
      (mem_localBall_iff.mp hω).trans (le_max_right 0 δ)
    calc
      |⟪X₁ ω - x, w⟫_ℝ| * ‖X₁ ω - x‖
        ≤ (‖X₁ ω - x‖ * ‖w‖) * ‖X₁ ω - x‖ := by
            gcongr; exact abs_real_inner_le_norm _ _
      _ = ‖X₁ ω - x‖ ^ 2 * ‖w‖ := by ring
      _ ≤ (max 0 δ) ^ 2 * ‖w‖ := by gcongr
  · simp only [mem_preimage, hω, indicator_of_notMem, not_false_eq_true, norm_zero]
    positivity

/-- Diagonal matrix element $\langle \varphi_j, \Gamma_{\mathcal{N}} \varphi_j \rangle$ in terms of
the conditional second moment of $\langle X_1 - x, \varphi_j \rangle^2$ given
$X_1 \in \mathcal{N}$. -/
theorem inner_condCovOp_basis [CompleteSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (x : H) (δ : ℝ) {X₁ : Ω → H} (hX₁ : Measurable X₁) (φ : HilbertBasis ℕ ℝ H) (j : ℕ) :
    ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ =
      (P.real (X₁ ⁻¹' localBall x δ))⁻¹ *
        ∫ ω in X₁ ⁻¹' localBall x δ, ⟪X₁ ω - x, φ j⟫_ℝ ^ 2 ∂P := by
  have hint : IntegrableOn (fun ω ↦ outerProdOp (X₁ ω - x) (X₁ ω - x))
      (X₁ ⁻¹' localBall x δ) P :=
    integrableOn_outerProdOp_localBall P x δ hX₁ φ
  rw [condCovOp, smul_apply, real_inner_smul_right]
  congr 1
  have happ : (∫ ω in X₁ ⁻¹' localBall x δ, outerProdOp (X₁ ω - x) (X₁ ω - x) ∂P) (φ j) =
      ∫ ω in X₁ ⁻¹' localBall x δ, outerProdOp (X₁ ω - x) (X₁ ω - x) (φ j) ∂P :=
    ContinuousLinearMap.integral_apply hint (φ j)
  rw [happ]
  have hinner :
      ⟪φ j, ∫ ω in X₁ ⁻¹' localBall x δ, outerProdOp (X₁ ω - x) (X₁ ω - x) (φ j) ∂P⟫_ℝ =
        ∫ ω in X₁ ⁻¹' localBall x δ, ⟪φ j, outerProdOp (X₁ ω - x) (X₁ ω - x) (φ j)⟫_ℝ ∂P :=
    (integral_inner (hint.apply_continuousLinearMap (φ j)) (φ j)).symm
  rw [hinner]
  refine setIntegral_congr_fun (hX₁ (measurableSet_localBall x δ)) fun ω _ ↦ ?_
  exact inner_outerProdOp_self (X₁ ω - x) (φ j)

/-- Unconditional summability of the conditional covariance operator tail
$\sum_{m=0}^\infty \langle \varphi_{J+m}, \Gamma_{\mathcal{N}} \varphi_{J+m} \rangle$ via
Bessel's inequality on `localBall x δ`. -/
theorem summable_inner_condCovOp_basis_tail [CompleteSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (x : H) (δ : ℝ) {X₁ : Ω → H} (hX₁ : Measurable X₁) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) :
    Summable fun m : ℕ ↦ ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ := by
  have hball_meas : MeasurableSet (X₁ ⁻¹' localBall x δ) := hX₁ (measurableSet_localBall x δ)
  have hnonneg : ∀ m : ℕ, 0 ≤ ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ := by
    intro m
    rw [inner_condCovOp_basis P x δ hX₁ φ (J + m)]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg hball_meas fun _ _ ↦ sq_nonneg _)
  refine summable_of_sum_range_le (c := (max 0 δ) ^ 2) hnonneg fun N ↦ ?_
  by_cases hp0 : P.real (X₁ ⁻¹' localBall x δ) = 0
  · have hzero : ∀ m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ = 0 := by
      intro m
      rw [inner_condCovOp_basis P x δ hX₁ φ (J + m), hp0, inv_zero, zero_mul]
    simp only [hzero, Finset.sum_const_zero]
    positivity
  · have hp_pos : 0 < P.real (X₁ ⁻¹' localBall x δ) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
    have hterm_int : ∀ m : ℕ,
        IntegrableOn (fun ω ↦ ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) (X₁ ⁻¹' localBall x δ) P := by
      intro m
      have hmeas : Measurable (fun ω ↦ ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) :=
        (((continuous_id.sub continuous_const).inner continuous_const).pow 2).measurable.comp hX₁
      refine (integrable_indicator_iff hball_meas).mp ?_
      refine Integrable.of_bound (hmeas.indicator hball_meas).aestronglyMeasurable
        ((max 0 δ) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : X₁ ω ∈ localBall x δ
      · simp only [mem_preimage, hω, indicator_of_mem, Real.norm_eq_abs, abs_sq]
        have h1 : |⟪X₁ ω - x, φ (J + m)⟫_ℝ| ≤ max 0 δ := by
          calc
            |⟪X₁ ω - x, φ (J + m)⟫_ℝ| ≤ ‖X₁ ω - x‖ * ‖φ (J + m)‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖X₁ ω - x‖ := by rw [φ.orthonormal.1 (J + m), mul_one]
            _ ≤ δ := mem_localBall_iff.mp hω
            _ ≤ max 0 δ := le_max_right 0 δ
        nlinarith [abs_nonneg ⟪X₁ ω - x, φ (J + m)⟫_ℝ, sq_abs ⟪X₁ ω - x, φ (J + m)⟫_ℝ]
      · simp only [mem_preimage, hω, indicator_of_notMem, not_false_eq_true, norm_zero]
        positivity
    have hsum_eq :
        ∑ m ∈ Finset.range N, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ =
          (P.real (X₁ ⁻¹' localBall x δ))⁻¹ *
            ∫ ω in X₁ ⁻¹' localBall x δ, ∑ m ∈ Finset.range N, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2 ∂P := by
      simp_rw [inner_condCovOp_basis P x δ hX₁ φ]
      rw [← Finset.mul_sum, ← MeasureTheory.integral_finsetSum _ fun m _ ↦ hterm_int m]
    rw [hsum_eq]
    have hint_le :
        (∫ ω in X₁ ⁻¹' localBall x δ,
            ∑ m ∈ Finset.range N, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2 ∂P) ≤
          P.real (X₁ ⁻¹' localBall x δ) * (max 0 δ) ^ 2 := by
      have hconst_int : IntegrableOn (fun _ : Ω ↦ (max 0 δ) ^ 2) (X₁ ⁻¹' localBall x δ) P :=
        integrableOn_const (hs := measure_ne_top P _)
      have hmono := setIntegral_mono_on
        (MeasureTheory.integrable_finsetSum (Finset.range N) fun m _ ↦ hterm_int m)
        hconst_int hball_meas fun ω hω ↦ ?_
      · rw [setIntegral_const, smul_eq_mul] at hmono
        exact hmono
      · have hsum_img :
            ∑ m ∈ Finset.range N, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2 =
              ∑ n ∈ (Finset.range N).image (J + ·), ‖⟪φ n, X₁ ω - x⟫_ℝ‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ add_left_cancel hab)]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
        have hbessel := (φ.orthonormal.sum_inner_products_le (X₁ ω - x)
          (s := (Finset.range N).image (J + ·)))
        have hnorm_u : ‖X₁ ω - x‖ ≤ max 0 δ :=
          (mem_localBall_iff.mp hω).trans (le_max_right 0 δ)
        have hsq_u : ‖X₁ ω - x‖ ^ 2 ≤ (max 0 δ) ^ 2 := by
          nlinarith [norm_nonneg (X₁ ω - x), le_max_left (0 : ℝ) δ]
        exact hsum_img ▸ hbessel.trans hsq_u
    calc
      (P.real (X₁ ⁻¹' localBall x δ))⁻¹ *
          ∫ ω in X₁ ⁻¹' localBall x δ, ∑ m ∈ Finset.range N, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2 ∂P
        ≤ (P.real (X₁ ⁻¹' localBall x δ))⁻¹ * (P.real (X₁ ⁻¹' localBall x δ) * (max 0 δ) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr measureReal_nonneg)
      _ = (max 0 δ) ^ 2 := by field_simp [hp_pos.ne']

end ConditionalStructures

end Papers.arxiv_2504_05819
