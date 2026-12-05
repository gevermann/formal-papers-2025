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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Neural-Network-Based Lyapunov Candidate and Spectral Bounds

This module formalizes the neural-network-based Lyapunov candidate architecture and the underlying
Hermitian eigenvalue, Rayleigh-quotient, Euclidean operator-norm, smoothness, and Fréchet-derivative
foundations for `arXiv:2511.11026v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_11026.minEigenvalue`, `Papers.arxiv_2511_11026.maxEigenvalue`:
  minimum and maximum real eigenvalues of a Hermitian matrix on `Fin n` (`[NeZero n]`), together
  with spectrum membership, positivity/nonnegativity under positive (semi)definiteness, Rayleigh
  bounds `minEigenvalue_mul_norm_sq_le_dotProduct_mulVec` and
  `dotProduct_mulVec_le_maxEigenvalue_mul_norm_sq`, and the Euclidean operator-norm identity
  `l2_opNorm_eq_maxEigenvalue_of_posSemidef`.
* `Papers.arxiv_2511_11026.feedForwardNet`, `Papers.arxiv_2511_11026.compositeLyapunov`:
  general one-hidden-layer feed-forward network `φ_θ : ℝⁿ → ℝᵐ` and composite Lyapunov candidate
  `V_θ(x) = ‖φ_θ(x) - φ_θ(x_e)‖² + (x - x_e)ᵀ P (x - x_e)`, with output-bias invariance
  `compositeLyapunov_indep_b₂`, positive definiteness by design `compositeLyapunov_pos_of_posDef`,
  quadratic/eigenvalue lower bounds, and sublevel-set compactness
  `isCompact_sublevel_compositeLyapunov`.
* `Papers.arxiv_2511_11026.NeuralLyapunovParams`, `Papers.arxiv_2511_11026.neuralNet`,
  `Papers.arxiv_2511_11026.neuralLyapunov`: scalar-output `tanh` specialization centered at the
  origin (`m = 1`, `b₂ = 0`, `x_e = 0`) and its equivalence `neuralLyapunov_eq_compositeLyapunov`.
* `Papers.arxiv_2511_11026.tanhActivationDiag`, `Papers.arxiv_2511_11026.neuralGradRow`,
  `Papers.arxiv_2511_11026.neuralLinearMatrix`: diagonal `tanh`-derivative matrix `D(z)`,
  Jacobian row `W₂ D(W₁ x + b₁) W₁`, linearization `W₂ D(b₁) W₁` at the origin, operator-norm
  bounds, real-analytic smoothness (`contDiff_neuralNet`, `contDiff_neuralLyapunov`), and exact
  Fréchet derivatives (`hasFDerivAt_neuralNet`, `fderiv_neuralNet_apply`,
  `fderiv_neuralLyapunov_apply`).

## Source correspondence

* `root.tex` (`arXiv:2511.11026v1`), Section III-A.1 and Equation (5): one-hidden-layer
  feed-forward architecture `φ_θ`, composite Lyapunov candidate `V_θ`, cancellation of the output
  bias `b₂`, positive definiteness by design, compactness of sublevel sets, and scalar `tanh`
  specialization at `x_e = 0`.
* `root.tex` (`arXiv:2511.11026v1`), Section III-C.1:
  spectral bounds for positive (semi)definite matrices (`λ_min`, `λ_max`, `ℓ²` operator norm) and
  exact Fréchet derivatives of `φ_θ` and `V_θ` with `D = \mathrm{diag}(1 - \tanh^2(b_1))`.
-/

public section

namespace Papers.arxiv_2511_11026

open scoped Matrix

/-! ### Hermitian extreme eigenvalues, Rayleigh quotients, and `ℓ²` operator norm -/

section SpectralBounds

open scoped RealInnerProductSpace

/-- The minimum eigenvalue `λ_min(P)` of a real Hermitian `n × n` matrix `P` (`n ≠ 0`). -/
noncomputable def minEigenvalue {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hP.eigenvalues

/-- The maximum eigenvalue `λ_max(P)` of a real Hermitian `n × n` matrix `P` (`n ≠ 0`). -/
noncomputable def maxEigenvalue {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hP.eigenvalues

/-- Definitional unfolding of `minEigenvalue` as the `Finset.inf'` of `hP.eigenvalues`. -/
theorem minEigenvalue_def {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.IsHermitian) :
    minEigenvalue P hP = Finset.univ.inf' Finset.univ_nonempty hP.eigenvalues := by
  rfl

/-- Definitional unfolding of `maxEigenvalue` as the `Finset.sup'` of `hP.eigenvalues`. -/
theorem maxEigenvalue_def {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.IsHermitian) :
    maxEigenvalue P hP = Finset.univ.sup' Finset.univ_nonempty hP.eigenvalues := by
  rfl

/-- Every indexed eigenvalue of a Hermitian matrix is bounded below by `minEigenvalue`. -/
theorem minEigenvalue_le_eigenvalues {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (i : Fin n) :
    minEigenvalue P hP ≤ hP.eigenvalues i := by
  exact Finset.inf'_le hP.eigenvalues (Finset.mem_univ i)

/-- Every indexed eigenvalue of a Hermitian matrix is bounded above by `maxEigenvalue`. -/
theorem eigenvalues_le_maxEigenvalue {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (i : Fin n) :
    hP.eigenvalues i ≤ maxEigenvalue P hP := by
  exact Finset.le_sup' hP.eigenvalues (Finset.mem_univ i)

/-- The minimum eigenvalue does not exceed the maximum eigenvalue. -/
theorem minEigenvalue_le_maxEigenvalue {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) :
    minEigenvalue P hP ≤ maxEigenvalue P hP := by
  exact (minEigenvalue_le_eigenvalues hP 0).trans (eigenvalues_le_maxEigenvalue hP 0)

/-- The minimum eigenvalue of a real Hermitian matrix belongs to its real spectrum. -/
theorem minEigenvalue_mem_spectrum {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) :
    minEigenvalue P hP ∈ spectrum ℝ P := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hP.eigenvalues
  rw [minEigenvalue, hi]
  exact hP.eigenvalues_mem_spectrum_real i

/-- The maximum eigenvalue of a real Hermitian matrix belongs to its real spectrum. -/
theorem maxEigenvalue_mem_spectrum {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) :
    maxEigenvalue P hP ∈ spectrum ℝ P := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hP.eigenvalues
  rw [maxEigenvalue, hi]
  exact hP.eigenvalues_mem_spectrum_real i

/-- For a positive definite matrix `P`, `minEigenvalue P hP.isHermitian` is strictly positive. -/
theorem minEigenvalue_pos_of_posDef {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    0 < minEigenvalue P hP.isHermitian := by
  rw [minEigenvalue, Finset.lt_inf'_iff]
  intro i _
  exact hP.eigenvalues_pos i

/-- For a positive definite matrix `P`, `maxEigenvalue P hP.isHermitian` is strictly positive. -/
theorem maxEigenvalue_pos_of_posDef {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    0 < maxEigenvalue P hP.isHermitian := by
  exact (minEigenvalue_pos_of_posDef hP).trans_le (minEigenvalue_le_maxEigenvalue hP.isHermitian)

/-- For a positive semidefinite matrix `P`, `minEigenvalue P hP.isHermitian` is nonnegative. -/
theorem minEigenvalue_nonneg_of_posSemidef {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) :
    0 ≤ minEigenvalue P hP.isHermitian := by
  rw [minEigenvalue, Finset.le_inf'_iff]
  intro i _
  exact hP.eigenvalues_nonneg i

/-- For a positive semidefinite matrix `P`, `maxEigenvalue P hP.isHermitian` is nonnegative. -/
theorem maxEigenvalue_nonneg_of_posSemidef {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) :
    0 ≤ maxEigenvalue P hP.isHermitian := by
  exact (minEigenvalue_nonneg_of_posSemidef hP).trans
    (minEigenvalue_le_maxEigenvalue hP.isHermitian)

private lemma toEuclideanCLM_eigenvectorBasis {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (i : Fin n) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) P (hP.eigenvectorBasis i) =
      hP.eigenvalues i • hP.eigenvectorBasis i := by
  apply WithLp.ofLp_injective 2
  rw [Matrix.ofLp_toEuclideanCLM, hP.mulVec_eigenvectorBasis i, WithLp.ofLp_smul]

private lemma toEuclideanCLM_eq_sum_eigenvectorBasis {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) P x =
      ∑ i : Fin n, (hP.eigenvalues i * ⟪hP.eigenvectorBasis i, x⟫) • hP.eigenvectorBasis i := by
  conv_lhs => rw [← hP.eigenvectorBasis.sum_repr' x, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, toEuclideanCLM_eigenvectorBasis hP i, smul_smul, mul_comm]

private lemma dotProduct_mulVec_eq_sum_eigenvalues {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ P *ᵥ x.ofLp =
      ∑ i : Fin n, hP.eigenvalues i * ⟪hP.eigenvectorBasis i, x⟫ ^ 2 := by
  rw [← Matrix.inner_toEuclideanCLM P x x, toEuclideanCLM_eq_sum_eigenvectorBasis hP x, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, real_inner_comm x, sq, mul_assoc]

private lemma norm_sq_toEuclideanCLM_eq_sum_eigenvalues {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P x‖ ^ 2 =
      ∑ i : Fin n, hP.eigenvalues i ^ 2 * ⟪hP.eigenvectorBasis i, x⟫ ^ 2 := by
  rw [← hP.eigenvectorBasis.sum_sq_inner_right (Matrix.toEuclideanCLM (𝕜 := ℝ) P x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanCLM_eq_sum_eigenvectorBasis hP x, inner_sum]
  have hterm :
      ∑ j : Fin n, ⟪hP.eigenvectorBasis i,
        (hP.eigenvalues j * ⟪hP.eigenvectorBasis j, x⟫) • hP.eigenvectorBasis j⟫ =
      hP.eigenvalues i * ⟪hP.eigenvectorBasis i, x⟫ := by
    simp only [inner_smul_right, hP.eigenvectorBasis.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hterm, mul_pow]

/-- Lower Rayleigh-quotient bound: `λ_min(P) ‖x‖² ≤ xᵀ P x` for every Hermitian matrix `P`. -/
theorem minEigenvalue_mul_norm_sq_le_dotProduct_mulVec {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    minEigenvalue P hP * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ P *ᵥ x.ofLp := by
  rw [← hP.eigenvectorBasis.sum_sq_inner_right x, Finset.mul_sum,
    dotProduct_mulVec_eq_sum_eigenvalues hP x]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (minEigenvalue_le_eigenvalues hP i) (sq_nonneg _)

/-- Upper Rayleigh-quotient bound: `xᵀ P x ≤ λ_max(P) ‖x‖²` for every Hermitian matrix `P`. -/
theorem dotProduct_mulVec_le_maxEigenvalue_mul_norm_sq {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ P *ᵥ x.ofLp ≤ maxEigenvalue P hP * ‖x‖ ^ 2 := by
  rw [← hP.eigenvectorBasis.sum_sq_inner_right x, Finset.mul_sum,
    dotProduct_mulVec_eq_sum_eigenvalues hP x]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (eigenvalues_le_maxEigenvalue hP i) (sq_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- For a positive semidefinite matrix `P`, its Euclidean operator norm is at most `λ_max(P)`. -/
theorem l2_opNorm_le_maxEigenvalue_of_posSemidef {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    ‖P‖ ≤ maxEigenvalue P hP.isHermitian := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (maxEigenvalue_nonneg_of_posSemidef hP) fun x ↦ ?_
  have hmax : 0 ≤ maxEigenvalue P hP.isHermitian := maxEigenvalue_nonneg_of_posSemidef hP
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hmax (norm_nonneg x))).mp ?_
  rw [norm_sq_toEuclideanCLM_eq_sum_eigenvalues hP.isHermitian x, mul_pow,
    ← hP.isHermitian.eigenvectorBasis.sum_sq_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ (hP.eigenvalues_nonneg i)
    (eigenvalues_le_maxEigenvalue hP.isHermitian i) 2

open scoped Matrix.Norms.L2Operator in
/-- For a positive semidefinite matrix `P`, its Euclidean operator norm equals `λ_max(P)`. -/
theorem l2_opNorm_eq_maxEigenvalue_of_posSemidef {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    ‖P‖ = maxEigenvalue P hP.isHermitian := by
  refine le_antisymm (l2_opNorm_le_maxEigenvalue_of_posSemidef hP) ?_
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hP.isHermitian.eigenvalues
  let v := hP.isHermitian.eigenvectorBasis i₀
  have hv_norm : ‖v‖ = 1 := hP.isHermitian.eigenvectorBasis.norm_eq_one i₀
  have hPv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P v‖ = maxEigenvalue P hP.isHermitian := by
    rw [toEuclideanCLM_eigenvectorBasis hP.isHermitian i₀, norm_smul, hv_norm, mul_one,
      Real.norm_of_nonneg (hP.eigenvalues_nonneg i₀), ← hi₀, maxEigenvalue]
  calc maxEigenvalue P hP.isHermitian
      = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P v‖ := hPv.symm
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
    _ = ‖P‖ := by rw [hv_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM]

/-- Bilinear Cauchy-Schwarz bound `|xᵀ P y| ≤ λ_max(P) ‖x‖ ‖y‖` for positive semidefinite `P`. -/
theorem abs_dotProduct_mulVec_le_maxEigenvalue_of_posSemidef {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    |x.ofLp ⬝ᵥ P *ᵥ y.ofLp| ≤ maxEigenvalue P hP.isHermitian * ‖x‖ * ‖y‖ := by
  open scoped Matrix.Norms.L2Operator in
  calc |x.ofLp ⬝ᵥ P *ᵥ y.ofLp|
      = |⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) P y⟫| := by rw [Matrix.inner_toEuclideanCLM]
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P y‖ := abs_real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ * ‖y‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ y
    _ = ‖P‖ * ‖x‖ * ‖y‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        ring
    _ = maxEigenvalue P hP.isHermitian * ‖x‖ * ‖y‖ := by
        rw [l2_opNorm_eq_maxEigenvalue_of_posSemidef hP]

end SpectralBounds

/-! ### General one-hidden-layer feed-forward network and composite Lyapunov candidate -/

section CompositeLyapunov

/-- General one-hidden-layer feed-forward neural network `φ_θ : ℝⁿ → ℝᵐ` given by
`φ_θ(x) = W₂ σ(W₁ x + b₁) + b₂`, with `σ` applied entrywise on the hidden layer of width `h₁`. -/
noncomputable def feedForwardNet {n h₁ m : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin h₁) (Fin n) ℝ)
    (b₁ : Fin h₁ → ℝ) (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (W₂ *ᵥ (fun i ↦ σ ((W₁ *ᵥ x.ofLp + b₁) i)) + b₂)

/-- Definitional unfolding of `feedForwardNet`. -/
theorem feedForwardNet_def {n h₁ m : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin h₁) (Fin n) ℝ)
    (b₁ : Fin h₁ → ℝ) (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    feedForwardNet σ W₁ b₁ W₂ b₂ x =
      WithLp.toLp 2 (W₂ *ᵥ (fun i ↦ σ ((W₁ *ᵥ x.ofLp + b₁) i)) + b₂) := by
  rfl

/-- Coordinate evaluation of `feedForwardNet` after `WithLp.ofLp`. -/
@[simp, grind =]
theorem ofLp_feedForwardNet {n h₁ m : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin h₁) (Fin n) ℝ)
    (b₁ : Fin h₁ → ℝ) (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (feedForwardNet σ W₁ b₁ W₂ b₂ x).ofLp =
      W₂ *ᵥ (fun i ↦ σ ((W₁ *ᵥ x.ofLp + b₁) i)) + b₂ := by
  rfl

/-- Composite neural-quadratic Lyapunov candidate around an equilibrium `x_e`:
`V_θ(x) = ‖φ_θ(x) - φ_θ(x_e)‖² + (x - x_e)ᵀ P (x - x_e)`. -/
noncomputable def compositeLyapunov {n h₁ m : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin h₁) (Fin n) ℝ)
    (b₁ : Fin h₁ → ℝ) (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x_e x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖feedForwardNet σ W₁ b₁ W₂ b₂ x - feedForwardNet σ W₁ b₁ W₂ b₂ x_e‖ ^ 2 +
    (x - x_e).ofLp ⬝ᵥ P *ᵥ (x - x_e).ofLp

/-- Function-level definitional unfolding of `compositeLyapunov`. -/
theorem compositeLyapunov_def {n h₁ m : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin h₁) (Fin n) ℝ)
    (b₁ : Fin h₁ → ℝ) (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x_e : EuclideanSpace ℝ (Fin n)) :
    compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e = fun x ↦
      ‖feedForwardNet σ W₁ b₁ W₂ b₂ x - feedForwardNet σ W₁ b₁ W₂ b₂ x_e‖ ^ 2 +
        (x - x_e).ofLp ⬝ᵥ P *ᵥ (x - x_e).ofLp := by
  rfl

/-- Pointwise evaluation of `compositeLyapunov`. -/
@[grind =]
theorem compositeLyapunov_apply {n h₁ m : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin h₁) (Fin n) ℝ)
    (b₁ : Fin h₁ → ℝ) (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x_e x : EuclideanSpace ℝ (Fin n)) :
    compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e x =
      ‖feedForwardNet σ W₁ b₁ W₂ b₂ x - feedForwardNet σ W₁ b₁ W₂ b₂ x_e‖ ^ 2 +
        (x - x_e).ofLp ⬝ᵥ P *ᵥ (x - x_e).ofLp := by
  rfl

/-- Differences of `feedForwardNet` values are independent of the output-layer bias `b₂`. -/
theorem feedForwardNet_sub_indep_b₂ {n h₁ m : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin h₁) (Fin n) ℝ)
    (b₁ : Fin h₁ → ℝ) (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    feedForwardNet σ W₁ b₁ W₂ b₂ x - feedForwardNet σ W₁ b₁ W₂ b₂ y =
      feedForwardNet σ W₁ b₁ W₂ 0 x - feedForwardNet σ W₁ b₁ W₂ 0 y := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [ofLp_feedForwardNet]

/-- The composite Lyapunov candidate `compositeLyapunov` is independent of the output bias `b₂`. -/
theorem compositeLyapunov_indep_b₂ {n h₁ m : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin h₁) (Fin n) ℝ)
    (b₁ : Fin h₁ → ℝ) (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x_e x : EuclideanSpace ℝ (Fin n)) :
    compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e x =
      compositeLyapunov σ W₁ b₁ W₂ 0 P x_e x := by
  simp only [compositeLyapunov_apply, feedForwardNet_sub_indep_b₂]

/-- The composite Lyapunov candidate vanishes at the equilibrium `x_e`. -/
@[simp, grind =]
theorem compositeLyapunov_self {n h₁ m : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin h₁) (Fin n) ℝ)
    (b₁ : Fin h₁ → ℝ) (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x_e : EuclideanSpace ℝ (Fin n)) :
    compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e x_e = 0 := by
  simp [compositeLyapunov_apply]

/-- If `P` is positive semidefinite, `compositeLyapunov` is nonnegative everywhere for arbitrary
activation `σ` and network parameters `(W₁, b₁, W₂, b₂)`. -/
theorem compositeLyapunov_nonneg_of_posSemidef {n h₁ m : ℕ} (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin h₁) (Fin n) ℝ) (b₁ : Fin h₁ → ℝ)
    (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (x_e x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e x := by
  rw [compositeLyapunov_apply]
  exact add_nonneg (sq_nonneg _) (by simpa using hP.dotProduct_mulVec_nonneg (x - x_e).ofLp)

/-- Positive definiteness by design: if `P` is positive definite, `compositeLyapunov` is strictly
positive at every `x ≠ x_e` for any activation `σ` and parameters `(W₁, b₁, W₂, b₂)`. -/
theorem compositeLyapunov_pos_of_posDef {n h₁ m : ℕ} (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin h₁) (Fin n) ℝ) (b₁ : Fin h₁ → ℝ)
    (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {x_e x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ x_e) :
    0 < compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e x := by
  rw [compositeLyapunov_apply]
  have hsub : (x - x_e).ofLp ≠ 0 :=
    (WithLp.ofLp_injective 2).ne (sub_ne_zero.mpr hx)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by simpa using hP.dotProduct_mulVec_pos hsub)

/-- For positive definite `P`, `compositeLyapunov` vanishes at `x` if and only if `x = x_e`. -/
theorem compositeLyapunov_eq_zero_iff_of_posDef {n h₁ m : ℕ} (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin h₁) (Fin n) ℝ) (b₁ : Fin h₁ → ℝ)
    (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (x_e x : EuclideanSpace ℝ (Fin n)) :
    compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e x = 0 ↔ x = x_e := by
  exact ⟨fun h ↦ by_contra fun hx ↦ (compositeLyapunov_pos_of_posDef σ W₁ b₁ W₂ b₂ hP hx).ne' h,
    fun h ↦ h ▸ compositeLyapunov_self σ W₁ b₁ W₂ b₂ P x_e⟩

/-- The quadratic term `(x - x_e)ᵀ P (x - x_e)` is a global lower bound for `compositeLyapunov`. -/
theorem quadratic_le_compositeLyapunov {n h₁ m : ℕ} (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin h₁) (Fin n) ℝ) (b₁ : Fin h₁ → ℝ)
    (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x_e x : EuclideanSpace ℝ (Fin n)) :
    (x - x_e).ofLp ⬝ᵥ P *ᵥ (x - x_e).ofLp ≤ compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e x := by
  rw [compositeLyapunov_apply]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Radial coercivity lower bound `λ_min(P) ‖x - x_e‖² ≤ V_θ(x)` for positive definite `P`. -/
theorem minEigenvalue_mul_norm_sub_sq_le_compositeLyapunov {n h₁ m : ℕ} [NeZero n] (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin h₁) (Fin n) ℝ) (b₁ : Fin h₁ → ℝ)
    (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (x_e x : EuclideanSpace ℝ (Fin n)) :
    minEigenvalue P hP.isHermitian * ‖x - x_e‖ ^ 2 ≤
      compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e x := by
  exact (minEigenvalue_mul_norm_sq_le_dotProduct_mulVec hP.isHermitian (x - x_e)).trans
    (quadratic_le_compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e x)

/-- Continuity of `feedForwardNet` whenever the scalar activation `σ` is continuous. -/
theorem continuous_feedForwardNet {n h₁ m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (W₁ : Matrix (Fin h₁) (Fin n) ℝ) (b₁ : Fin h₁ → ℝ)
    (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ) :
    Continuous (feedForwardNet σ W₁ b₁ W₂ b₂) := by
  change Continuous ((EuclideanSpace.equiv (Fin m) ℝ).symm ∘
    fun x : EuclideanSpace ℝ (Fin n) ↦ W₂ *ᵥ (fun i ↦ σ ((W₁ *ᵥ x.ofLp + b₁) i)) + b₂)
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun k ↦ ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  have hx (j : Fin n) : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp j) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
  fun_prop

/-- Continuity of `compositeLyapunov` whenever the scalar activation `σ` is continuous. -/
theorem continuous_compositeLyapunov {n h₁ m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (W₁ : Matrix (Fin h₁) (Fin n) ℝ) (b₁ : Fin h₁ → ℝ)
    (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x_e : EuclideanSpace ℝ (Fin n)) :
    Continuous (compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e) := by
  open scoped RealInnerProductSpace in
  rw [compositeLyapunov_def]
  have hquad : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      (x - x_e).ofLp ⬝ᵥ P *ᵥ (x - x_e).ofLp) := by
    simp_rw [← Matrix.inner_toEuclideanCLM P]
    have hsub : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x - x_e) :=
      continuous_id.sub continuous_const
    exact hsub.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) P).continuous.comp hsub)
  exact (((continuous_feedForwardNet hσ W₁ b₁ W₂ b₂).sub continuous_const).norm.pow 2).add hquad

/-- Every sublevel set `{x | compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e x ≤ c}` is compact when `σ` is
continuous and `P` is positive definite. -/
theorem isCompact_sublevel_compositeLyapunov {n h₁ m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (W₁ : Matrix (Fin h₁) (Fin n) ℝ) (b₁ : Fin h₁ → ℝ)
    (W₂ : Matrix (Fin m) (Fin h₁) ℝ) (b₂ : Fin m → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (x_e : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e x ≤ c} := by
  rcases eq_zero_or_neZero n with rfl | hn
  · exact (Set.toFinite _).isCompact
  · let r := Real.sqrt (max c 0 / minEigenvalue P hP.isHermitian)
    have hclosed : IsClosed
        {x : EuclideanSpace ℝ (Fin n) | compositeLyapunov σ W₁ b₁ W₂ b₂ P x_e x ≤ c} :=
      isClosed_le (continuous_compositeLyapunov hσ W₁ b₁ W₂ b₂ P x_e) continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall x_e r) hclosed fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hpos : 0 < minEigenvalue P hP.isHermitian := minEigenvalue_pos_of_posDef hP
    have hbound : minEigenvalue P hP.isHermitian * ‖x - x_e‖ ^ 2 ≤ max c 0 :=
      (minEigenvalue_mul_norm_sub_sq_le_compositeLyapunov σ W₁ b₁ W₂ b₂ hP x_e x).trans
        (hx.trans (le_max_left c 0))
    have hsq : ‖x - x_e‖ ^ 2 ≤ max c 0 / minEigenvalue P hP.isHermitian :=
      (le_div_iff₀' hpos).mpr hbound
    exact Real.le_sqrt_of_sq_le hsq

end CompositeLyapunov

/-! ### Scalar-output `tanh` neural Lyapunov candidate and exact Fréchet derivatives -/

section ScalarTanhCandidate

/-- Trainable parameters `θ = (W₁, b₁, W₂)` of a scalar-output one-hidden-layer neural network
with state dimension `n` and hidden-layer width `N`. -/
@[ext]
structure NeuralLyapunovParams (n N : ℕ) where
  /-- Hidden-layer weight matrix mapping `ℝⁿ` to `ℝᴺ`. -/
  W₁ : Matrix (Fin N) (Fin n) ℝ
  /-- Hidden-layer bias vector in `ℝᴺ`. -/
  b₁ : Fin N → ℝ
  /-- Output-layer row weight matrix mapping `ℝᴺ` to `ℝ¹`. -/
  W₂ : Matrix (Fin 1) (Fin N) ℝ

/-- Zero parameter configuration for `NeuralLyapunovParams n N`. -/
noncomputable instance {n N : ℕ} : Zero (NeuralLyapunovParams n N) where
  zero := ⟨0, 0, 0⟩

/-- Default `Inhabited` instance for `NeuralLyapunovParams n N`. -/
noncomputable instance {n N : ℕ} : Inhabited (NeuralLyapunovParams n N) where
  default := 0

/-- Hidden-layer weights of `0 : NeuralLyapunovParams n N` vanish. -/
@[simp]
theorem NeuralLyapunovParams.zero_W₁ {n N : ℕ} : (0 : NeuralLyapunovParams n N).W₁ = 0 := by rfl

/-- Hidden-layer bias of `0 : NeuralLyapunovParams n N` vanishes. -/
@[simp]
theorem NeuralLyapunovParams.zero_b₁ {n N : ℕ} : (0 : NeuralLyapunovParams n N).b₁ = 0 := by rfl

/-- Output-layer weights of `0 : NeuralLyapunovParams n N` vanish. -/
@[simp]
theorem NeuralLyapunovParams.zero_W₂ {n N : ℕ} : (0 : NeuralLyapunovParams n N).W₂ = 0 := by rfl

/-- Scalar-output one-hidden-layer `tanh` network `φ_θ(x) = (W₂ tanh(W₁ x + b₁))₀`. -/
noncomputable def neuralNet {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (θ.W₂ *ᵥ fun i ↦ Real.tanh ((θ.W₁ *ᵥ x.ofLp + θ.b₁) i)) 0

/-- Definitional unfolding of `neuralNet`. -/
theorem neuralNet_def {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    neuralNet θ x = (θ.W₂ *ᵥ fun i ↦ Real.tanh ((θ.W₁ *ᵥ x.ofLp + θ.b₁) i)) 0 := by
  rfl

/-- Expansion of `neuralNet θ x` as a finite sum over the `N` hidden `tanh` units. -/
theorem neuralNet_eq_sum {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    neuralNet θ x = ∑ i : Fin N, θ.W₂ 0 i * Real.tanh ((θ.W₁ *ᵥ x.ofLp) i + θ.b₁ i) := by
  simp [neuralNet, Matrix.mulVec, dotProduct]

/-- Scalar-output `tanh` neural Lyapunov candidate centered at the origin:
`V_θ(x) = (φ_θ(x) - φ_θ(0))² + xᵀ P x`. -/
noncomputable def neuralLyapunov {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (neuralNet θ x - neuralNet θ 0) ^ 2 + x.ofLp ⬝ᵥ P *ᵥ x.ofLp

/-- Definitional unfolding of `neuralLyapunov`. -/
theorem neuralLyapunov_def {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    neuralLyapunov θ P x = (neuralNet θ x - neuralNet θ 0) ^ 2 + x.ofLp ⬝ᵥ P *ᵥ x.ofLp := by
  rfl

/-- `neuralLyapunov θ P` coincides with `compositeLyapunov` for `σ = Real.tanh`, `m = 1`, `b₂ = 0`,
and `x_e = 0`. -/
theorem neuralLyapunov_eq_compositeLyapunov {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    neuralLyapunov θ P x = compositeLyapunov Real.tanh θ.W₁ θ.b₁ θ.W₂ 0 P 0 x := by
  rw [neuralLyapunov_def, compositeLyapunov_apply, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_one]
  simp [neuralNet_def]

/-- The scalar `tanh` Lyapunov candidate vanishes at the origin. -/
@[simp, grind =]
theorem neuralLyapunov_zero {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    neuralLyapunov θ P 0 = 0 := by
  rw [neuralLyapunov_eq_compositeLyapunov, compositeLyapunov_self]

/-- For positive semidefinite `P`, `neuralLyapunov θ P` is nonnegative everywhere. -/
theorem neuralLyapunov_nonneg_of_posSemidef {n N : ℕ} (θ : NeuralLyapunovParams n N)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ neuralLyapunov θ P x := by
  rw [neuralLyapunov_eq_compositeLyapunov]
  exact compositeLyapunov_nonneg_of_posSemidef Real.tanh θ.W₁ θ.b₁ θ.W₂ 0 hP 0 x

/-- For positive definite `P`, `neuralLyapunov θ P x` is strictly positive for all `x ≠ 0`. -/
theorem neuralLyapunov_pos_of_posDef {n N : ℕ} (θ : NeuralLyapunovParams n N)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < neuralLyapunov θ P x := by
  rw [neuralLyapunov_eq_compositeLyapunov]
  exact compositeLyapunov_pos_of_posDef Real.tanh θ.W₁ θ.b₁ θ.W₂ 0 hP hx

/-- For positive definite `P`, `neuralLyapunov θ P x = 0` if and only if `x = 0`. -/
theorem neuralLyapunov_eq_zero_iff_of_posDef {n N : ℕ} (θ : NeuralLyapunovParams n N)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    neuralLyapunov θ P x = 0 ↔ x = 0 := by
  rw [neuralLyapunov_eq_compositeLyapunov]
  exact compositeLyapunov_eq_zero_iff_of_posDef Real.tanh θ.W₁ θ.b₁ θ.W₂ 0 hP 0 x

/-- Every sublevel set `{x | neuralLyapunov θ P x ≤ c}` is compact when `P` is positive definite. -/
theorem isCompact_sublevel_neuralLyapunov {n N : ℕ} (θ : NeuralLyapunovParams n N)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (c : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | neuralLyapunov θ P x ≤ c} := by
  simp_rw [neuralLyapunov_eq_compositeLyapunov]
  exact isCompact_sublevel_compositeLyapunov Real.continuous_tanh θ.W₁ θ.b₁ θ.W₂ 0 hP 0 c

/-- Diagonal matrix `D(b) = \mathrm{diag}(1 - \tanh^2(b_i))` of hidden-layer `tanh` derivatives. -/
noncomputable def tanhActivationDiag {N : ℕ} (b : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ 1 - Real.tanh (b i) ^ 2

/-- Definitional unfolding of `tanhActivationDiag`. -/
theorem tanhActivationDiag_def {N : ℕ} (b : Fin N → ℝ) :
    tanhActivationDiag b = Matrix.diagonal fun i ↦ 1 - Real.tanh (b i) ^ 2 := by
  rfl

/-- The diagonal matrix `tanhActivationDiag b` is symmetric. -/
theorem tanhActivationDiag_isSymm {N : ℕ} (b : Fin N → ℝ) :
    (tanhActivationDiag b).IsSymm := by
  exact Matrix.isSymm_diagonal _

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of `tanhActivationDiag b` is at most `1`. -/
theorem l2_opNorm_tanhActivationDiag_le_one {N : ℕ} (b : Fin N → ℝ) :
    ‖tanhActivationDiag b‖ ≤ 1 := by
  rw [tanhActivationDiag, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  have h0 : 0 ≤ 1 - Real.tanh (b i) ^ 2 := by
    rw [Real.one_sub_tanh_sq]
    positivity
  rw [Real.norm_of_nonneg h0]
  exact sub_le_self 1 (sq_nonneg _)

/-- Exact row Jacobian `∂φ_θ/∂x (x) = W₂ D(W₁ x + b₁) W₁ ∈ ℝ^{1 × n}` of `neuralNet θ` at `x`. -/
noncomputable def neuralGradRow {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin 1) (Fin n) ℝ :=
  θ.W₂ * tanhActivationDiag (θ.W₁ *ᵥ x.ofLp + θ.b₁) * θ.W₁

/-- Definitional unfolding of `neuralGradRow`. -/
theorem neuralGradRow_def {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    neuralGradRow θ x = θ.W₂ * tanhActivationDiag (θ.W₁ *ᵥ x.ofLp + θ.b₁) * θ.W₁ := by
  rfl

/-- Linearized Jacobian row `W₂ D(b₁) W₁ ∈ ℝ^{1 × n}` of `neuralNet θ` at the origin. -/
noncomputable def neuralLinearMatrix {n N : ℕ} (θ : NeuralLyapunovParams n N) :
    Matrix (Fin 1) (Fin n) ℝ :=
  θ.W₂ * tanhActivationDiag θ.b₁ * θ.W₁

/-- Definitional unfolding of `neuralLinearMatrix`. -/
theorem neuralLinearMatrix_def {n N : ℕ} (θ : NeuralLyapunovParams n N) :
    neuralLinearMatrix θ = θ.W₂ * tanhActivationDiag θ.b₁ * θ.W₁ := by
  rfl

/-- At `x = 0`, `neuralGradRow θ 0` reduces to `neuralLinearMatrix θ`. -/
@[simp, grind =]
theorem neuralGradRow_zero {n N : ℕ} (θ : NeuralLyapunovParams n N) :
    neuralGradRow θ 0 = neuralLinearMatrix θ := by
  simp [neuralGradRow, neuralLinearMatrix]

open scoped Matrix.Norms.L2Operator in
/-- Uniform Euclidean operator-norm bound `‖neuralGradRow θ x‖ ≤ ‖W₂‖ ‖W₁‖`. -/
theorem l2_opNorm_neuralGradRow_le {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖neuralGradRow θ x‖ ≤ ‖θ.W₂‖ * ‖θ.W₁‖ := by
  rw [neuralGradRow]
  calc ‖θ.W₂ * tanhActivationDiag (θ.W₁ *ᵥ x.ofLp + θ.b₁) * θ.W₁‖
      ≤ ‖θ.W₂ * tanhActivationDiag (θ.W₁ *ᵥ x.ofLp + θ.b₁)‖ * ‖θ.W₁‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖θ.W₂‖ * ‖tanhActivationDiag (θ.W₁ *ᵥ x.ofLp + θ.b₁)‖) * ‖θ.W₁‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ (‖θ.W₂‖ * 1) * ‖θ.W₁‖ := by
        gcongr
        exact l2_opNorm_tanhActivationDiag_le_one _
    _ = ‖θ.W₂‖ * ‖θ.W₁‖ := by ring

open scoped Matrix.Norms.L2Operator in
/-- Euclidean operator-norm bound `‖W₂ D(b₁) W₁‖ ≤ ‖W₂‖ ‖W₁‖` for the origin linearization. -/
theorem l2_opNorm_neuralLinearMatrix_le {n N : ℕ} (θ : NeuralLyapunovParams n N) :
    ‖neuralLinearMatrix θ‖ ≤ ‖θ.W₂‖ * ‖θ.W₁‖ := by
  rw [← neuralGradRow_zero θ]
  exact l2_opNorm_neuralGradRow_le θ 0

/-- The scalar `tanh` network `neuralNet θ` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_neuralNet {n N : ℕ} (θ : NeuralLyapunovParams n N) :
    ContDiff ℝ ⊤ (neuralNet θ) := by
  rw [funext (neuralNet_eq_sum θ)]
  refine ContDiff.sum fun i _ ↦ contDiff_const.mul (Real.contDiff_tanh.comp ?_)
  simp only [Matrix.mulVec, dotProduct]
  refine (ContDiff.sum fun j _ ↦ ?_).add contDiff_const
  exact contDiff_const.mul (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

/-- The scalar `tanh` Lyapunov candidate `neuralLyapunov θ P` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_neuralLyapunov {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (neuralLyapunov θ P) := by
  open scoped RealInnerProductSpace in
  have hquad : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⬝ᵥ P *ᵥ x.ofLp) := by
    simp_rw [← Matrix.inner_toEuclideanCLM P]
    exact contDiff_id.inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) P).contDiff
  exact (((contDiff_neuralNet θ).sub contDiff_const).pow 2).add hquad

/-- `neuralNet θ` is Fréchet differentiable everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable_neuralNet {n N : ℕ} (θ : NeuralLyapunovParams n N) :
    Differentiable ℝ (neuralNet θ) := by
  exact (contDiff_neuralNet θ).differentiable (by simp)

/-- `neuralLyapunov θ P` is Fréchet differentiable everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable_neuralLyapunov {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ (neuralLyapunov θ P) := by
  exact (contDiff_neuralLyapunov θ P).differentiable (by simp)

/-- Exact Fréchet derivative of `neuralNet θ` at `x`, represented as the continuous linear
functional `v ↦ (neuralGradRow θ x *ᵥ v.ofLp) 0`. -/
theorem hasFDerivAt_neuralNet {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (neuralNet θ)
      ((EuclideanSpace.proj (0 : Fin 1)).comp
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (neuralGradRow θ x)))) x := by
  rw [funext (neuralNet_eq_sum θ)]
  let rowCLM (i : Fin N) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ j : Fin n, θ.W₁ i j • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hrow_apply (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) :
      rowCLM i y = (θ.W₁ *ᵥ y.ofLp) i := by
    simp [rowCLM, Matrix.mulVec, dotProduct]
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin N, θ.W₂ 0 i * Real.tanh ((θ.W₁ *ᵥ y.ofLp) i + θ.b₁ i))
      (∑ i : Fin N, θ.W₂ 0 i •
        ((1 - Real.tanh ((θ.W₁ *ᵥ x.ofLp + θ.b₁) i) ^ 2) • rowCLM i)) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have haff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (θ.W₁ *ᵥ y.ofLp) i + θ.b₁ i)
        (rowCLM i) x := by
      simp_rw [← hrow_apply i]
      exact (rowCLM i).hasFDerivAt.add_const (θ.b₁ i)
    have htanh : HasDerivAt Real.tanh (1 - Real.tanh ((θ.W₁ *ᵥ x.ofLp + θ.b₁) i) ^ 2)
        ((θ.W₁ *ᵥ x.ofLp) i + θ.b₁ i) := by
      simpa only [Pi.add_apply, Real.one_sub_tanh_sq] using
        Real.hasDerivAt_tanh ((θ.W₁ *ᵥ x.ofLp) i + θ.b₁ i)
    exact (htanh.comp_hasFDerivAt x haff).const_mul (θ.W₂ 0 i)
  convert hsum using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    sum_apply, smul_apply, smul_eq_mul, hrow_apply]
  have hdiag : tanhActivationDiag (θ.W₁ *ᵥ x.ofLp + θ.b₁) *ᵥ (θ.W₁ *ᵥ v.ofLp) =
      fun i ↦ (1 - Real.tanh ((θ.W₁ *ᵥ x.ofLp + θ.b₁) i) ^ 2) * (θ.W₁ *ᵥ v.ofLp) i := by
    ext i
    rw [tanhActivationDiag_def, Matrix.mulVec_diagonal]
  change (neuralGradRow θ x *ᵥ v.ofLp) 0 = _
  rw [neuralGradRow_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag]
  simp [Matrix.mulVec, dotProduct]

/-- Directional evaluation of the Fréchet derivative of `neuralNet θ`:
`fderiv ℝ (neuralNet θ) x v = (neuralGradRow θ x *ᵥ v.ofLp) 0`. -/
theorem fderiv_neuralNet_apply {n N : ℕ} (θ : NeuralLyapunovParams n N)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (neuralNet θ) x v = (neuralGradRow θ x *ᵥ v.ofLp) 0 := by
  rw [(hasFDerivAt_neuralNet θ x).fderiv]
  rfl

/-- Directional evaluation of the Fréchet derivative of `neuralLyapunov θ P` for symmetric `P`:
`fderiv ℝ (neuralLyapunov θ P) x v = 2 * ((φ_θ(x) - φ_θ(0)) (∂φ_θ/∂x(x) v)₀ + xᵀ P v)`. -/
theorem fderiv_neuralLyapunov_apply {n N : ℕ} (θ : NeuralLyapunovParams n N)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (neuralLyapunov θ P) x v =
      2 * ((neuralNet θ x - neuralNet θ 0) * (neuralGradRow θ x *ᵥ v.ofLp) 0 +
        x.ofLp ⬝ᵥ P *ᵥ v.ofLp) := by
  open scoped RealInnerProductSpace in
  have hnet : HasFDerivAt (fun y ↦ (neuralNet θ y - neuralNet θ 0) ^ 2)
      ((2 * (neuralNet θ x - neuralNet θ 0)) • fderiv ℝ (neuralNet θ) x) x := by
    have hu : HasFDerivAt (fun y ↦ neuralNet θ y - neuralNet θ 0) (fderiv ℝ (neuralNet θ) x) x :=
      ((differentiable_neuralNet θ x).hasFDerivAt).sub_const (neuralNet θ 0)
    have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * (neuralNet θ x - neuralNet θ 0))
        (neuralNet θ x - neuralNet θ 0) := by
      simpa using hasDerivAt_pow 2 (neuralNet θ x - neuralNet θ 0)
    exact hsq.comp_hasFDerivAt x hu
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ P *ᵥ y.ofLp)
      ((fderivInnerCLM ℝ (x, Matrix.toEuclideanCLM (𝕜 := ℝ) P x)).comp
        ((ContinuousLinearMap.id ℝ _).prod (Matrix.toEuclideanCLM (𝕜 := ℝ) P))) x := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ P *ᵥ y.ofLp) =
        fun y ↦ ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) P y⟫ :=
      funext fun y ↦ (Matrix.inner_toEuclideanCLM P y y).symm
    rw [hfn]
    exact (hasFDerivAt_id x).inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) P).hasFDerivAt
  have htotal := hnet.add hquad
  change HasFDerivAt (neuralLyapunov θ P) _ x at htotal
  rw [htotal.fderiv, add_apply, smul_apply, smul_eq_mul, fderiv_neuralNet_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, Matrix.inner_toEuclideanCLM]
  have hsymm : v.ofLp ⬝ᵥ P *ᵥ x.ofLp = x.ofLp ⬝ᵥ P *ᵥ v.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
  linarith

end ScalarTanhCandidate

end Papers.arxiv_2511_11026
