module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Baek, "Chebyshev Moment
   Regularization (CMR): Condition-Number Control with Moment Shaping", arXiv:2510.21772 (v1),
   https://arxiv.org/abs/2510.21772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.PseudoinverseConditioning
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Chebyshev Moment Regularization: Method, Low-Order Moments, and Orthogonal Invariance

This module formalizes Section 2, Appendix A,
Proposition 4 (`\label{prop:invariance_main}` and Appendix B.4), and Appendix C of Jinwoo Baek,
*Chebyshev Moment Regularization (CMR): Condition-Number Control with Moment Shaping*
(`arXiv:2510.21772v1`):

1. **Gram matrix, canonical singular values, and condition proxy (Section 2, Eq. (1))**:
   `gramMatrix`, `gramMaxEigenvalue`, `gramMinEigenvalue`, bridges to canonical
   `Matrix.spectralNorm`, `Matrix.minSingularValue`, `Matrix.pinvL2CondNumber`, and
   `Matrix.l2CondNumber`, `shiftedGramMatrix`, `shiftedGramMinEigenvalue`, `condProxy`,
   `condProxyGram`, and their equivalence `condProxyGram_eq_condProxy`.
2. **Normalized Gram operator, Chebyshev moments, and CMR objective (Section 2, Eq. (2))**:
   `gramCenter`, `gramHalfSpread`, `normalizedGram`, spectral enclosure
   $\sigma(\widehat{G}) \subseteq [-1, 1]$ (`eigenvalues_normalizedGram_mem_Icc`,
   `spectralNorm_normalizedGram_le_one`), `chebyshevMoment`, `momentWeight`, `momentProxy`,
   `cmrLayerPenalty`, heterogeneous-dimension `cmrTotalObjective`, and `cmrANNObjective` on
   `NeuralNetwork.ANN`.
3. **Decoupled, capped spectral gradient mixing and Algorithm 1**:
   `cappedSpectralScale`, `cappedSpectralGrad`, `cmrMixedGrad`, `warmupSchedule`,
   `stabilizedSpectralScale`, `stabilizedSpectralGrad`, `cmrSgdUpdateGrad`, bounded spectral
   intervention, and task-gradient alignment preservation (`inner_cmrMixedGrad_task_ge` and
   `inner_cmrSgdUpdateGrad_task_ge`).
4. **Why moments start at $k = 3$ (Appendix A)**:
   exact identities for $s_0 \equiv 1$, $s_1 = (\overline{\lambda} - c) / d$,
   $s_2 = \frac{2}{n} \sum_i \widehat{\lambda}_i^2 - 1$, and
   $\mathrm{Var}(\widehat{\lambda}) = \frac{s_2 + 1}{2} - s_1^2$.
5. **Orthogonal invariance (Proposition 4, and Appendix B.4)**
   and **Gram condition squaring (Appendix C)**:
   invariance of `Matrix.spectralNorm`, `Matrix.minSingularValue`, `Matrix.pinvL2CondNumber`,
   `Matrix.l2CondNumber`, $\rho_{\mathrm{cond}}$, $s_k$, $\rho_{\mathrm{moment}}$, and the full
   CMR penalty under $W \mapsto Q W R$ (including `Matrix.orthogonalGroup`), plus
   $\kappa(W^{\mathsf{T}} W) = \kappa(W)^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21772

open Matrix Polynomial
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

variable {m m' n : Type*} [Fintype m] [Fintype m'] [Fintype n] [DecidableEq n]

/-! ### Section 2: Gram Matrix, Extremal Singular Values, and Condition Numbers -/

omit [Fintype n] [DecidableEq n] in
/-- The source Gram matrix $G = W^{\mathsf{T}} W \in \mathbb{R}^{n \times n}$ of a layer weight
matrix $W \in \mathbb{R}^{m \times n}$ (Section 2). -/
def gramMatrix (W : Matrix m n ℝ) : Matrix n n ℝ := Wᵀ * W

omit [Fintype n] [DecidableEq n] in
@[simp] theorem gramMatrix_def (W : Matrix m n ℝ) : gramMatrix W = Wᵀ * W := by rfl

omit [Fintype n] [DecidableEq n] in
/-- The Gram matrix $G = W^{\mathsf{T}} W$ is symmetric (`IsHermitian` over $\mathbb{R}$). -/
theorem isHermitian_gramMatrix (W : Matrix m n ℝ) : (gramMatrix W).IsHermitian := by
  simpa only [gramMatrix_def, conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self W

omit [Fintype n] [DecidableEq n] in
/-- The Gram matrix $G = W^{\mathsf{T}} W$ is positive semidefinite. -/
theorem posSemidef_gramMatrix (W : Matrix m n ℝ) : (gramMatrix W).PosSemidef := by
  simpa only [gramMatrix_def, conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self W

/-- The largest eigenvalue $\lambda_{\max}(W^{\mathsf{T}} W)$ of $G = W^{\mathsf{T}} W$. -/
def gramMaxEigenvalue [Nonempty n] (W : Matrix m n ℝ) : ℝ :=
  (isHermitian_gramMatrix W).maxEigenvalue

/-- The smallest eigenvalue $\lambda_{\min}(W^{\mathsf{T}} W)$ of $G = W^{\mathsf{T}} W$. -/
def gramMinEigenvalue [Nonempty n] (W : Matrix m n ℝ) : ℝ :=
  (isHermitian_gramMatrix W).minEigenvalue

theorem gramMaxEigenvalue_def [Nonempty n] (W : Matrix m n ℝ) :
    gramMaxEigenvalue W = (isHermitian_gramMatrix W).maxEigenvalue := by rfl

theorem gramMinEigenvalue_def [Nonempty n] (W : Matrix m n ℝ) :
    gramMinEigenvalue W = (isHermitian_gramMatrix W).minEigenvalue := by rfl

theorem gramMinEigenvalue_nonneg [Nonempty n] (W : Matrix m n ℝ) : 0 ≤ gramMinEigenvalue W :=
  (isHermitian_gramMatrix W).posSemidef_iff_minEigenvalue_nonneg.mp (posSemidef_gramMatrix W)

theorem gramMinEigenvalue_le_gramMaxEigenvalue [Nonempty n] (W : Matrix m n ℝ) :
    gramMinEigenvalue W ≤ gramMaxEigenvalue W :=
  (isHermitian_gramMatrix W).minEigenvalue_le_maxEigenvalue

theorem gramMaxEigenvalue_nonneg [Nonempty n] (W : Matrix m n ℝ) : 0 ≤ gramMaxEigenvalue W :=
  (gramMinEigenvalue_nonneg W).trans (gramMinEigenvalue_le_gramMaxEigenvalue W)

/-- The squared Euclidean operator norm $\|W\|_2^2$ equals $\lambda_{\max}(W^{\mathsf{T}} W)$. -/
theorem spectralNorm_sq_eq_gramMaxEigenvalue [Nonempty n] (W : Matrix m n ℝ) :
    W.spectralNorm ^ 2 = gramMaxEigenvalue W := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.spectralNorm_eq_l2OpNorm, gramMaxEigenvalue_def,
    IsHermitian.maxEigenvalue_def, gramMatrix_def, conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self W

/-- The largest singular value equals $\sqrt{\lambda_{\max}(W^{\mathsf{T}} W)}$. -/
theorem spectralNorm_eq_sqrt_gramMaxEigenvalue [Nonempty n] (W : Matrix m n ℝ) :
    W.spectralNorm = Real.sqrt (gramMaxEigenvalue W) := by
  rw [← spectralNorm_sq_eq_gramMaxEigenvalue, Real.sqrt_sq (Matrix.spectralNorm_nonneg W)]

/-- The squared smallest singular value $\sigma_{\min}(W)^2$ equals
$\lambda_{\min}(W^{\mathsf{T}} W)$. -/
theorem minSingularValue_sq_eq_gramMinEigenvalue [Nonempty n] (W : Matrix m n ℝ) :
    W.minSingularValue ^ 2 = gramMinEigenvalue W := by
  classical
  set hG := isHermitian_gramMatrix W
  have hnorm : ∀ x : EuclideanSpace ℝ n,
      ‖W.toEuclideanLin x‖ ^ 2 = ⟪x, (gramMatrix W).toEuclideanLin x⟫_ℝ := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [gramMatrix_def, conjTranspose_eq_transpose_of_trivial, toEuclideanLin,
      toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
      W.inner_toEuclideanLin_toEuclideanLin 1 x
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hG.isLeast_range_eigenvalues_minEigenvalue.1
    set v := hG.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hG.eigenvectorBasis.norm_eq_one i
    have hv_eig : (gramMatrix W).toEuclideanLin v = hG.eigenvalues i • v := by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_smul] using hG.mulVec_eigenvectorBasis i
    have hle := Matrix.sq_minSingularValue_mul_norm_sq_le W v
    rw [hv_norm, one_pow, mul_one, hnorm v, hv_eig, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, hi, ← gramMinEigenvalue_def] at hle
    exact hle
  · have hlt : Fintype.card n - 1 < Module.finrank ℝ (EuclideanSpace ℝ n) := by
      rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    set i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) := ⟨Fintype.card n - 1, hlt⟩
    set u := W.toEuclideanLin.rightSingularBasis i₀
    have hu_norm : ‖u‖ = 1 := W.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one i₀
    have hu_apply : ‖W.toEuclideanLin u‖ = W.minSingularValue :=
      (W.toEuclideanLin.norm_apply_rightSingularBasis i₀).trans W.minSingularValue_def.symm
    have hle := hG.minEigenvalue_mul_norm_sq_le_re_inner u
    rw [RCLike.re_to_real, ← gramMinEigenvalue_def, hu_norm, one_pow, mul_one,
      ← hnorm u, hu_apply] at hle
    exact hle

/-- The smallest singular value $\sigma_{\min}(W)$ equals
$\sqrt{\lambda_{\min}(W^{\mathsf{T}} W)}$. -/
theorem minSingularValue_eq_sqrt_gramMinEigenvalue [Nonempty n] (W : Matrix m n ℝ) :
    W.minSingularValue = Real.sqrt (gramMinEigenvalue W) := by
  rw [← minSingularValue_sq_eq_gramMinEigenvalue, Real.sqrt_sq (Matrix.minSingularValue_nonneg W)]

/-- For a positive-semidefinite symmetric matrix $G$, its largest eigenvalue equals its spectral
norm $\|G\|_2$. -/
theorem maxEigenvalue_eq_spectralNorm_of_posSemidef [Nonempty n] {G : Matrix n n ℝ}
    (hG : G.PosSemidef) : hG.isHermitian.maxEigenvalue = G.spectralNorm := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.spectralNorm_eq_l2OpNorm] using hG.l2_opNorm_eq_maxEigenvalue.symm

/-- `W.minSingularValue ≤ W.spectralNorm`. -/
theorem minSingularValue_le_spectralNorm (W : Matrix m n ℝ) :
    W.minSingularValue ≤ W.spectralNorm := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.spectralNorm_eq_l2OpNorm] using W.minSingularValue_le_opNorm

/-- When `0 < W.minSingularValue`, `W.mulVec` is injective. -/
theorem mulVec_injective_of_minSingularValue_pos {W : Matrix m n ℝ}
    (hmin : 0 < W.minSingularValue) : Function.Injective W.mulVec := by
  have hinj := (W.minSingularValue_pos_iff.mp hmin).2
  intro x y hxy
  exact congrArg WithLp.ofLp
    (hinj (WithLp.ofLp_injective 2 (by change W *ᵥ x = W *ᵥ y; exact hxy)))

/-- For any full-column-rank rectangular matrix (`0 < W.minSingularValue`), the Moore–Penrose
pseudoinverse spectral norm equals $\sigma_{\min}(W)^{-1}$. -/
theorem pinv_spectralNorm_eq_inv_minSingularValue [DecidableEq m] {W : Matrix m n ℝ}
    (hmin : 0 < W.minSingularValue) :
    W.pinv.spectralNorm = W.minSingularValue⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_pinv,
    Matrix.minPosSingularValue_eq_minSingularValue_of_injective
      (W.minSingularValue_pos_iff.mp hmin).2]

/-- For any full-column-rank rectangular matrix (`0 < W.minSingularValue`),
`W.pinvL2CondNumber = W.spectralNorm / W.minSingularValue`. -/
theorem pinvL2CondNumber_eq_spectralNorm_div_minSingularValue [DecidableEq m] {W : Matrix m n ℝ}
    (hmin : 0 < W.minSingularValue) :
    W.pinvL2CondNumber = W.spectralNorm / W.minSingularValue := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.pinvL2CondNumber_eq_div_minPosSingularValue, Matrix.spectralNorm_eq_l2OpNorm,
    Matrix.minPosSingularValue_eq_minSingularValue_of_injective
      (W.minSingularValue_pos_iff.mp hmin).2]

/-- Every full-column-rank square real matrix (`0 < W.minSingularValue`) is invertible
(`IsUnit`), so its canonical `l2CondNumber` equals `Matrix.pinvL2CondNumber` and
`W.spectralNorm / W.minSingularValue`. -/
theorem isUnit_of_minSingularValue_pos {W : Matrix n n ℝ} (hmin : 0 < W.minSingularValue) :
    IsUnit W := by
  have hunit : IsUnit (Wᵀ * W) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective W).mpr
        (mulVec_injective_of_minSingularValue_pos hmin)
  have hdet : IsUnit (Wᵀ * W).det := (Matrix.isUnit_iff_isUnit_det (Wᵀ * W)).mp hunit
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet
  exact (Matrix.isUnit_iff_isUnit_det W).mpr (isUnit_of_mul_isUnit_left hdet)

theorem l2CondNumber_eq_spectralNorm_div_minSingularValue {W : Matrix n n ℝ}
    (hmin : 0 < W.minSingularValue) :
    W.l2CondNumber = W.spectralNorm / W.minSingularValue := by
  rw [← Matrix.pinvL2CondNumber_eq_l2CondNumber_of_isUnit (isUnit_of_minSingularValue_pos hmin),
    pinvL2CondNumber_eq_spectralNorm_div_minSingularValue hmin]

theorem one_le_pinvL2CondNumber_of_minSingularValue_pos [DecidableEq m] {W : Matrix m n ℝ}
    (hmin : 0 < W.minSingularValue) : 1 ≤ W.pinvL2CondNumber := by
  rw [pinvL2CondNumber_eq_spectralNorm_div_minSingularValue hmin, one_le_div hmin]
  exact minSingularValue_le_spectralNorm W

theorem pinvL2CondNumber_pos_of_minSingularValue_pos [DecidableEq m] {W : Matrix m n ℝ}
    (hmin : 0 < W.minSingularValue) : 0 < W.pinvL2CondNumber :=
  lt_of_lt_of_le zero_lt_one (one_le_pinvL2CondNumber_of_minSingularValue_pos hmin)

/-! ### Shifted Gram Matrix $W^{\mathsf{T}} W + \epsilon I$ and Condition Proxy -/

omit [Fintype n] in
/-- The regularized Gram matrix $W^{\mathsf{T}} W + \epsilon I$ from
Eq.. -/
def shiftedGramMatrix (ε : ℝ) (W : Matrix m n ℝ) : Matrix n n ℝ :=
  gramMatrix W + ε • (1 : Matrix n n ℝ)

omit [Fintype n] in
theorem shiftedGramMatrix_def (ε : ℝ) (W : Matrix m n ℝ) :
    shiftedGramMatrix ε W = gramMatrix W + ε • (1 : Matrix n n ℝ) := by rfl

omit [Fintype n] in
theorem isHermitian_shiftedGramMatrix (ε : ℝ) (W : Matrix m n ℝ) :
    (shiftedGramMatrix ε W).IsHermitian :=
  (isHermitian_gramMatrix W).add (isHermitian_one.smul (star_trivial ε))

/-- The smallest eigenvalue $\lambda_{\min}(W^{\mathsf{T}} W + \epsilon I)$ of the regularized
Gram matrix. -/
def shiftedGramMinEigenvalue [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) : ℝ :=
  (isHermitian_shiftedGramMatrix ε W).minEigenvalue

theorem shiftedGramMinEigenvalue_def [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    shiftedGramMinEigenvalue ε W = (isHermitian_shiftedGramMatrix ε W).minEigenvalue := by rfl

/-- Shifting a real symmetric matrix $A$ by $c I$ shifts its quadratic form by $c \|x\|^2$, hence
shifts its minimum eigenvalue by $c$: $\lambda_{\min}(A + c I) = \lambda_{\min}(A) + c$. -/
theorem minEigenvalue_add_smul_one [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (c : ℝ) :
    (hA.add (isHermitian_one.smul (star_trivial c))).minEigenvalue =
      hA.minEigenvalue + c := by
  set hAc := hA.add (isHermitian_one.smul (star_trivial c))
  have hquad : ∀ x : EuclideanSpace ℝ n,
      ⟪x, (A + c • (1 : Matrix n n ℝ)).toEuclideanLin x⟫_ℝ =
        ⟪x, A.toEuclideanLin x⟫_ℝ + c * ‖x‖ ^ 2 := fun x ↦ by
    have h1 : (1 : Matrix n n ℝ).toEuclideanLin x = x := by
      ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    set v := hA.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
    have hv_eig : A.toEuclideanLin v = hA.eigenvalues i • v := by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_smul] using hA.mulVec_eigenvectorBasis i
    have hle := hAc.minEigenvalue_mul_norm_sq_le_re_inner v
    rw [RCLike.re_to_real, hquad v, hv_eig, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, mul_one, hi] at hle
    linarith
  · obtain ⟨i, hi⟩ := hAc.isLeast_range_eigenvalues_minEigenvalue.1
    set v := hAc.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hAc.eigenvectorBasis.norm_eq_one i
    have hv_eig : (A + c • (1 : Matrix n n ℝ)).toEuclideanLin v = hAc.eigenvalues i • v := by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_smul] using hAc.mulVec_eigenvectorBasis i
    have hle := hA.minEigenvalue_mul_norm_sq_le_re_inner v
    have hinner : ⟪v, (A + c • (1 : Matrix n n ℝ)).toEuclideanLin v⟫_ℝ = hAc.minEigenvalue := by
      rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow,
        mul_one, hi]
    rw [RCLike.re_to_real, hv_norm, one_pow, mul_one] at hle
    rw [hquad v, hv_norm, one_pow, mul_one] at hinner
    linarith

/-- Similarly, shifting a real symmetric matrix $A$ by $c I$ shifts its maximum eigenvalue by $c$:
$\lambda_{\max}(A + c I) = \lambda_{\max}(A) + c$. -/
theorem maxEigenvalue_add_smul_one [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (c : ℝ) :
    (hA.add (isHermitian_one.smul (star_trivial c))).maxEigenvalue =
      hA.maxEigenvalue + c := by
  have hneg : (-(A + c • (1 : Matrix n n ℝ))).IsHermitian :=
    (hA.add (isHermitian_one.smul (star_trivial c))).neg
  have hneg' : (-A + (-c) • (1 : Matrix n n ℝ)).IsHermitian :=
    hA.neg.add (isHermitian_one.smul (star_trivial (-c)))
  have h1 := minEigenvalue_add_smul_one hA.neg (-c)
  rw [IsHermitian.minEigenvalue_congr (by ext i j; simp [add_comm]) hneg' hneg,
    (hA.add (isHermitian_one.smul (star_trivial c))).minEigenvalue_neg,
    hA.minEigenvalue_neg] at h1
  linarith

/-- $\lambda_{\min}(W^{\mathsf{T}} W + \epsilon I) = \lambda_{\min}(W^{\mathsf{T}} W) + \epsilon
= \sigma_{\min}^2(W) + \epsilon$. -/
theorem shiftedGramMinEigenvalue_eq [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    shiftedGramMinEigenvalue ε W = W.minSingularValue ^ 2 + ε := by
  rw [shiftedGramMinEigenvalue_def, minSingularValue_sq_eq_gramMinEigenvalue, gramMinEigenvalue_def]
  exact minEigenvalue_add_smul_one (isHermitian_gramMatrix W) ε

/-- For $\epsilon > 0$, $\lambda_{\min}(W^{\mathsf{T}} W + \epsilon I) > 0$ (Section 3, line 99). -/
theorem shiftedGramMinEigenvalue_pos [Nonempty n] {ε : ℝ} (hε : 0 < ε) (W : Matrix m n ℝ) :
    0 < shiftedGramMinEigenvalue ε W := by rw [shiftedGramMinEigenvalue_eq]; positivity

omit [Fintype n] in
/-- For $\epsilon > 0$, $W^{\mathsf{T}} W + \epsilon I$ is positive definite. -/
theorem posDef_shiftedGramMatrix [Finite n] [Nonempty n] {ε : ℝ} (hε : 0 < ε)
    (W : Matrix m n ℝ) : (shiftedGramMatrix ε W).PosDef := by
  cases nonempty_fintype n
  exact (isHermitian_shiftedGramMatrix ε W).posDef_iff_minEigenvalue_pos.mpr
    (shiftedGramMinEigenvalue_pos hε W)

/-- The condition proxy $\rho_{\mathrm{cond}}(W) = \log \|W\|_2 -
\frac{1}{2} \log(\sigma_{\min}(W)^2 + \epsilon)$ (Section 2, Eq.). -/
def condProxy (ε : ℝ) (W : Matrix m n ℝ) : ℝ :=
  Real.log W.spectralNorm - (1 / 2 : ℝ) * Real.log (W.minSingularValue ^ 2 + ε)

/-- The Gram-eigenvalue form of the condition proxy
$\frac{1}{2}\big(\log \|W\|_2^2 - \log \lambda_{\min}(W^{\mathsf{T}} W + \epsilon I)\big)$
(Section 2, Eq.). -/
def condProxyGram [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.log (W.spectralNorm ^ 2) - Real.log (shiftedGramMinEigenvalue ε W))

theorem condProxy_def (ε : ℝ) (W : Matrix m n ℝ) :
    condProxy ε W =
      Real.log W.spectralNorm - (1 / 2 : ℝ) * Real.log (W.minSingularValue ^ 2 + ε) := by rfl

theorem condProxyGram_def [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    condProxyGram ε W =
      (1 / 2 : ℝ) * (Real.log (W.spectralNorm ^ 2) - Real.log (shiftedGramMinEigenvalue ε W)) := by
  rfl

/-- Equivalence of the two expressions defining $\rho_{\mathrm{cond}}(W)$ in
Eq.:
$\frac{1}{2}\big(\log \|W\|_2^2 - \log \lambda_{\min}(W^{\mathsf{T}} W + \epsilon I)\big) =
\log \sigma_{\max}(W) - \frac{1}{2} \log(\sigma_{\min}^2(W) + \epsilon)$. -/
theorem condProxyGram_eq_condProxy [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    condProxyGram ε W = condProxy ε W := by
  rw [condProxyGram_def, condProxy_def, shiftedGramMinEigenvalue_eq, Real.log_pow,
    Nat.cast_ofNat]; ring

/-! ### Section 2: Normalized Gram Operator $\widehat{G}$, Chebyshev Moments, and CMR Penalty -/

/-- The spectral center $c = (\lambda_{\max}(G) + \lambda_{\min}(G)) / 2$ of $G = W^{\mathsf{T}} W$
(Section 2, Eq.). -/
def gramCenter [Nonempty n] (W : Matrix m n ℝ) : ℝ :=
  (gramMaxEigenvalue W + gramMinEigenvalue W) / 2

/-- The regularized spectral half-spread
$d = \max\!\big\{(\lambda_{\max}(G) - \lambda_{\min}(G)) / 2, \epsilon\big\}$
(Section 2, Eq.). -/
def gramHalfSpread [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) : ℝ :=
  max ((gramMaxEigenvalue W - gramMinEigenvalue W) / 2) ε

theorem gramCenter_def [Nonempty n] (W : Matrix m n ℝ) :
    gramCenter W = (gramMaxEigenvalue W + gramMinEigenvalue W) / 2 := by rfl

theorem gramHalfSpread_def [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    gramHalfSpread ε W = max ((gramMaxEigenvalue W - gramMinEigenvalue W) / 2) ε := by rfl

theorem le_gramHalfSpread_left [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    (gramMaxEigenvalue W - gramMinEigenvalue W) / 2 ≤ gramHalfSpread ε W := by
  rw [gramHalfSpread_def]; exact le_max_left _ _

theorem le_gramHalfSpread_right [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    ε ≤ gramHalfSpread ε W := by
  rw [gramHalfSpread_def]; exact le_max_right _ _

theorem gramHalfSpread_pos [Nonempty n] {ε : ℝ} (hε : 0 < ε) (W : Matrix m n ℝ) :
    0 < gramHalfSpread ε W := hε.trans_le (le_gramHalfSpread_right ε W)

theorem gramHalfSpread_ne_zero [Nonempty n] {ε : ℝ} (hε : 0 < ε) (W : Matrix m n ℝ) :
    gramHalfSpread ε W ≠ 0 := (gramHalfSpread_pos hε W).ne'

/-- The affine-normalized Gram operator $\widehat{G} = (G - c I) / d$
(Section 2, Eq.). -/
def normalizedGram [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) : Matrix n n ℝ :=
  (gramHalfSpread ε W)⁻¹ • (gramMatrix W - gramCenter W • (1 : Matrix n n ℝ))

theorem normalizedGram_def [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    normalizedGram ε W =
      (gramHalfSpread ε W)⁻¹ • (gramMatrix W - gramCenter W • (1 : Matrix n n ℝ)) := by rfl

theorem isHermitian_normalizedGram [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    (normalizedGram ε W).IsHermitian :=
  ((isHermitian_gramMatrix W).sub
    (isHermitian_one.smul (star_trivial (gramCenter W)))).smul
    (star_trivial (gramHalfSpread ε W)⁻¹)

/-- The quadratic form of $\widehat{G}$ satisfies
$- \|x\|_2^2 \le \langle x, \widehat{G} x \rangle \le \|x\|_2^2$ for every $x \in \mathbb{R}^n$
when $\epsilon > 0$. -/
theorem abs_inner_normalizedGram_le_norm_sq [Nonempty n] {ε : ℝ} (hε : 0 < ε)
    (W : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    |⟪x, (normalizedGram ε W).toEuclideanLin x⟫_ℝ| ≤ ‖x‖ ^ 2 := by
  have hd : 0 < gramHalfSpread ε W := gramHalfSpread_pos hε W
  have h1 : (1 : Matrix n n ℝ).toEuclideanLin x = x := by
    ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
  have hquad : ⟪x, (normalizedGram ε W).toEuclideanLin x⟫_ℝ =
      (⟪x, (gramMatrix W).toEuclideanLin x⟫_ℝ - gramCenter W * ‖x‖ ^ 2) / gramHalfSpread ε W := by
    rw [normalizedGram_def, map_smul, map_sub, map_smul, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, h1, real_inner_smul_right,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
  have hlow := (isHermitian_gramMatrix W).minEigenvalue_mul_norm_sq_le_re_inner x
  have hhigh := (isHermitian_gramMatrix W).re_inner_le_maxEigenvalue_mul_norm_sq x
  rw [RCLike.re_to_real, ← gramMinEigenvalue_def] at hlow
  rw [RCLike.re_to_real, ← gramMaxEigenvalue_def] at hhigh
  have hspread : (gramMaxEigenvalue W - gramMinEigenvalue W) / 2 * ‖x‖ ^ 2 ≤
      gramHalfSpread ε W * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_gramHalfSpread_left ε W) (sq_nonneg _)
  rw [hquad, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le, gramCenter_def]
  constructor <;> linarith

/-- Every eigenvalue $\widehat{\lambda}_i$ of $\widehat{G}$ lies in $[-1, 1]$:
$\sigma(\widehat{G}) \subseteq [-1, 1]$ (Section 2, line 64; Appendix A, line 356). -/
theorem eigenvalues_normalizedGram_mem_Icc [Nonempty n] {ε : ℝ} (hε : 0 < ε)
    (W : Matrix m n ℝ) (i : n) :
    (isHermitian_normalizedGram ε W).eigenvalues i ∈ Set.Icc (-1 : ℝ) 1 := by
  set hGhat := isHermitian_normalizedGram ε W
  set v := hGhat.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hGhat.eigenvectorBasis.norm_eq_one i
  have hv_eig : (normalizedGram ε W).toEuclideanLin v = hGhat.eigenvalues i • v := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_smul] using hGhat.mulVec_eigenvectorBasis i
  have habs := abs_inner_normalizedGram_le_norm_sq hε W v
  rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one] at habs
  exact abs_le.mp habs

/-- The Euclidean spectral norm of $\widehat{G}$ satisfies $\|\widehat{G}\|_2 \le 1$. -/
theorem spectralNorm_normalizedGram_le_one [Nonempty n] {ε : ℝ} (hε : 0 < ε)
    (W : Matrix m n ℝ) : (normalizedGram ε W).spectralNorm ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm,
    Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues (isHermitian_normalizedGram ε W)]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_le]; exact eigenvalues_normalizedGram_mem_Icc hε W i

/-- The $k$-th Chebyshev moment $s_k(W) = \frac{1}{n} \mathrm{Tr}(T_k(\widehat{G}))$
(Section 2, Eq.). -/
def chebyshevMoment [Nonempty n] (ε : ℝ) (k : ℕ) (W : Matrix m n ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ *
    (Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k)).trace

theorem chebyshevMoment_def [Nonempty n] (ε : ℝ) (k : ℕ) (W : Matrix m n ℝ) :
    chebyshevMoment ε k W = (Fintype.card n : ℝ)⁻¹ *
      (Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k)).trace := by rfl

/-- The exponential moment weight $w_k = \exp(\beta(k - 3))$
(Section 2, Eq.). -/
def momentWeight (β : ℝ) (k : ℕ) : ℝ := Real.exp (β * ((k : ℝ) - 3))

theorem momentWeight_def (β : ℝ) (k : ℕ) :
    momentWeight β k = Real.exp (β * ((k : ℝ) - 3)) := by rfl

theorem momentWeight_pos (β : ℝ) (k : ℕ) : 0 < momentWeight β k := Real.exp_pos _

/-- The Chebyshev moment penalty $\rho_{\mathrm{moment}}(W) = \sum_{k=3}^K w_k s_k(W)^2$
(Section 2, Eq.). -/
def momentProxy [Nonempty n] (ε β : ℝ) (K : ℕ) (W : Matrix m n ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 3 K, momentWeight β k * chebyshevMoment ε k W ^ 2

theorem momentProxy_def [Nonempty n] (ε β : ℝ) (K : ℕ) (W : Matrix m n ℝ) :
    momentProxy ε β K W =
      ∑ k ∈ Finset.Icc 3 K, momentWeight β k * chebyshevMoment ε k W ^ 2 := by rfl

theorem momentProxy_nonneg [Nonempty n] (ε β : ℝ) (K : ℕ) (W : Matrix m n ℝ) :
    0 ≤ momentProxy ε β K W :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (momentWeight_pos β k).le (sq_nonneg _)

/-- The combined single-layer CMR penalty $\alpha_1 \rho_{\mathrm{cond}}(W) +
\alpha_2 \rho_{\mathrm{moment}}(W)$ (Section 2). -/
def cmrLayerPenalty [Nonempty n] (ε β α₁ α₂ : ℝ) (K : ℕ) (W : Matrix m n ℝ) : ℝ :=
  α₁ * condProxy ε W + α₂ * momentProxy ε β K W

theorem cmrLayerPenalty_def [Nonempty n] (ε β α₁ α₂ : ℝ) (K : ℕ) (W : Matrix m n ℝ) :
    cmrLayerPenalty ε β α₁ α₂ K W = α₁ * condProxy ε W + α₂ * momentProxy ε β K W := by rfl

/-- The full multi-layer training objective with heterogeneous layer dimensions
$W^{(\ell)} \in \mathbb{R}^{m_\ell \times n_\ell}$ and task objective functional
$\mathcal{L}_{\mathrm{task}}(W)$:
$$\mathcal{L}(W) = \mathcal{L}_{\mathrm{task}}(W) +
\lambda \sum_{\ell} \big(\alpha_1 \rho_{\mathrm{cond}}(W^{(\ell)}) +
\alpha_2 \rho_{\mathrm{moment}}(W^{(\ell)})\big)$$
(Section 2, line 67). -/
def cmrTotalObjective {ι : Type*} [Fintype ι] {m n : ι → Type*}
    [∀ ℓ, Fintype (m ℓ)] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)] [∀ ℓ, Nonempty (n ℓ)]
    (L_task : ((ℓ : ι) → Matrix (m ℓ) (n ℓ) ℝ) → ℝ)
    (lam_reg ε β α₁ α₂ : ℝ) (K : ℕ)
    (W : (ℓ : ι) → Matrix (m ℓ) (n ℓ) ℝ) : ℝ :=
  L_task W + lam_reg * ∑ ℓ : ι, cmrLayerPenalty ε β α₁ α₂ K (W ℓ)

theorem cmrTotalObjective_def {ι : Type*} [Fintype ι] {m n : ι → Type*}
    [∀ ℓ, Fintype (m ℓ)] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)] [∀ ℓ, Nonempty (n ℓ)]
    (L_task : ((ℓ : ι) → Matrix (m ℓ) (n ℓ) ℝ) → ℝ)
    (lam_reg ε β α₁ α₂ : ℝ) (K : ℕ)
    (W : (ℓ : ι) → Matrix (m ℓ) (n ℓ) ℝ) :
    cmrTotalObjective L_task lam_reg ε β α₁ α₂ K W =
      L_task W + lam_reg * ∑ ℓ : ι, cmrLayerPenalty ε β α₁ α₂ K (W ℓ) := by rfl

@[simp] theorem cmrTotalObjective_zero_lambda {ι : Type*} [Fintype ι] {m n : ι → Type*}
    [∀ ℓ, Fintype (m ℓ)] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)] [∀ ℓ, Nonempty (n ℓ)]
    (L_task : ((ℓ : ι) → Matrix (m ℓ) (n ℓ) ℝ) → ℝ)
    (ε β α₁ α₂ : ℝ) (K : ℕ) (W : (ℓ : ι) → Matrix (m ℓ) (n ℓ) ℝ) :
    cmrTotalObjective L_task 0 ε β α₁ α₂ K W = L_task W := by simp [cmrTotalObjective_def]

/-- The CMR regularized objective directly on a canonical `NeuralNetwork.ANN` architecture
with positive layer widths (`Φ.HasPosDims`). -/
def cmrANNObjective (Φ : NeuralNetwork.ANN) (hpos : Φ.HasPosDims)
    (L_task : NeuralNetwork.ANN → ℝ) (lam_reg ε β α₁ α₂ : ℝ) (K : ℕ) : ℝ :=
  L_task Φ + lam_reg * ∑ ℓ : Fin Φ.length,
    let : Nonempty (Fin (Φ.dimAt ℓ.1)) :=
      Fin.pos_iff_nonempty.mp (Φ.hasPosDims_iff.mp hpos ℓ.1 ℓ.2.le)
    cmrLayerPenalty ε β α₁ α₂ K (Φ.layerAt ℓ.1).weight

theorem cmrANNObjective_def (Φ : NeuralNetwork.ANN) (hpos : Φ.HasPosDims)
    (L_task : NeuralNetwork.ANN → ℝ) (lam_reg ε β α₁ α₂ : ℝ) (K : ℕ) :
    cmrANNObjective Φ hpos L_task lam_reg ε β α₁ α₂ K =
      L_task Φ + lam_reg * ∑ ℓ : Fin Φ.length,
        let : Nonempty (Fin (Φ.dimAt ℓ.1)) :=
          Fin.pos_iff_nonempty.mp (Φ.hasPosDims_iff.mp hpos ℓ.1 ℓ.2.le)
        cmrLayerPenalty ε β α₁ α₂ K (Φ.layerAt ℓ.1).weight := by rfl

theorem cmrANNObjective_eq_cmrTotalObjective (Φ : NeuralNetwork.ANN) (hpos : Φ.HasPosDims)
    (L_task_ann : NeuralNetwork.ANN → ℝ)
    (L_task_weights : ((ℓ : Fin Φ.length) →
      Matrix (Fin (Φ.dimAt (ℓ.1 + 1))) (Fin (Φ.dimAt ℓ.1)) ℝ) → ℝ)
    (hL : L_task_ann Φ = L_task_weights (fun ℓ ↦ (Φ.layerAt ℓ.1).weight))
    (lam_reg ε β α₁ α₂ : ℝ) (K : ℕ) :
    cmrANNObjective Φ hpos L_task_ann lam_reg ε β α₁ α₂ K =
      (let : ∀ ℓ : Fin Φ.length, Nonempty (Fin (Φ.dimAt ℓ.1)) :=
        fun ℓ ↦ Fin.pos_iff_nonempty.mp (Φ.hasPosDims_iff.mp hpos ℓ.1 ℓ.2.le)
      cmrTotalObjective L_task_weights lam_reg ε β α₁ α₂ K
        (fun ℓ ↦ (Φ.layerAt ℓ.1).weight)) := by
  have : ∀ ℓ : Fin Φ.length, Nonempty (Fin (Φ.dimAt ℓ.1)) :=
    fun ℓ ↦ Fin.pos_iff_nonempty.mp (Φ.hasPosDims_iff.mp hpos ℓ.1 ℓ.2.le)
  rw [cmrANNObjective_def, hL, cmrTotalObjective_def]

/-! ### Section 2: Decoupled, Capped Spectral Gradient Mixing and Algorithm 1 -/

section CappedMixing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Capped spectral gradient scale $\min\{1, \rho_{\mathrm{spec}} \|g_{\mathrm{task}}\| /
\|g_{\mathrm{spec}}\|\}$ (Section 2, line 77). -/
def cappedSpectralScale (ρ_spec : ℝ) (g_task g_spec : E) : ℝ :=
  min 1 (ρ_spec * ‖g_task‖ / ‖g_spec‖)

omit [InnerProductSpace ℝ E] in
theorem cappedSpectralScale_def (ρ_spec : ℝ) (g_task g_spec : E) :
    cappedSpectralScale ρ_spec g_task g_spec = min 1 (ρ_spec * ‖g_task‖ / ‖g_spec‖) := by rfl

/-- Capped spectral gradient $\widetilde{g}_{\mathrm{spec}} =
\min\{1, \rho_{\mathrm{spec}} \|g_{\mathrm{task}}\| / \|g_{\mathrm{spec}}\|\} g_{\mathrm{spec}}$
(Section 2, line 77). -/
def cappedSpectralGrad (ρ_spec : ℝ) (g_task g_spec : E) : E :=
  cappedSpectralScale ρ_spec g_task g_spec • g_spec

theorem cappedSpectralGrad_def (ρ_spec : ℝ) (g_task g_spec : E) :
    cappedSpectralGrad ρ_spec g_task g_spec =
      cappedSpectralScale ρ_spec g_task g_spec • g_spec := by rfl

/-- Combined parameter update direction $g = \widetilde{g}_{\mathrm{spec}} + g_{\mathrm{task}}$
(Section 2, line 79). -/
def cmrMixedGrad (ρ_spec : ℝ) (g_task g_spec : E) : E :=
  cappedSpectralGrad ρ_spec g_task g_spec + g_task

theorem cmrMixedGrad_def (ρ_spec : ℝ) (g_task g_spec : E) :
    cmrMixedGrad ρ_spec g_task g_spec =
      cappedSpectralGrad ρ_spec g_task g_spec + g_task := by rfl

/-- Linear warmup schedule $\lambda_t = \lambda \cdot \min\{1, t / T_{\mathrm{w}}\}$
(Algorithm 1, line 87). -/
def warmupSchedule (lam_reg T_w t : ℝ) : ℝ := lam_reg * min 1 (t / T_w)

theorem warmupSchedule_def (lam_reg T_w t : ℝ) :
    warmupSchedule lam_reg T_w t = lam_reg * min 1 (t / T_w) := by rfl

/-- Stabilized spectral scaling factor
$\gamma = \min\{1, \rho_{\mathrm{spec}} \|g_{\mathrm{task}}\| / (\|g_{\mathrm{spec}}\| + \delta)\}$
with stabilizer $\delta > 0$ (Algorithm 1, line 89). -/
def stabilizedSpectralScale (ρ_spec δ : ℝ) (g_task g_spec : E) : ℝ :=
  min 1 (ρ_spec * ‖g_task‖ / (‖g_spec‖ + δ))

omit [InnerProductSpace ℝ E] in
theorem stabilizedSpectralScale_def (ρ_spec δ : ℝ) (g_task g_spec : E) :
    stabilizedSpectralScale ρ_spec δ g_task g_spec =
      min 1 (ρ_spec * ‖g_task‖ / (‖g_spec‖ + δ)) := by rfl

/-- Algorithm 1 scaled spectral gradient
$\widetilde{g}_{\mathrm{spec}} = \lambda_t \gamma g_{\mathrm{spec}}$ (Algorithm 1, line 89). -/
def stabilizedSpectralGrad (lam_reg T_w t ρ_spec δ : ℝ) (g_task g_spec : E) : E :=
  (warmupSchedule lam_reg T_w t * stabilizedSpectralScale ρ_spec δ g_task g_spec) • g_spec

theorem stabilizedSpectralGrad_def (lam_reg T_w t ρ_spec δ : ℝ) (g_task g_spec : E) :
    stabilizedSpectralGrad lam_reg T_w t ρ_spec δ g_task g_spec =
      (warmupSchedule lam_reg T_w t * stabilizedSpectralScale ρ_spec δ g_task g_spec) • g_spec := by
  rfl

/-- Algorithm 1 combined update gradient $g = \widetilde{g}_{\mathrm{spec}} + g_{\mathrm{task}}$
(Algorithm 1, line 90). -/
def cmrSgdUpdateGrad (lam_reg T_w t ρ_spec δ : ℝ) (g_task g_spec : E) : E :=
  stabilizedSpectralGrad lam_reg T_w t ρ_spec δ g_task g_spec + g_task

theorem cmrSgdUpdateGrad_def (lam_reg T_w t ρ_spec δ : ℝ) (g_task g_spec : E) :
    cmrSgdUpdateGrad lam_reg T_w t ρ_spec δ g_task g_spec =
      stabilizedSpectralGrad lam_reg T_w t ρ_spec δ g_task g_spec + g_task := by rfl

/-- Bounded spectral intervention: $\|\widetilde{g}_{\mathrm{spec}}\| \le \rho_{\mathrm{spec}}
\|g_{\mathrm{task}}\|$ for $\rho_{\mathrm{spec}} \ge 0$ (Section 2, line 80). -/
theorem norm_cappedSpectralGrad_le {ρ_spec : ℝ} (hρ : 0 ≤ ρ_spec) (g_task g_spec : E) :
    ‖cappedSpectralGrad ρ_spec g_task g_spec‖ ≤ ρ_spec * ‖g_task‖ := by
  rcases eq_or_ne g_spec 0 with rfl | hne
  · rw [cappedSpectralGrad_def, smul_zero, norm_zero]; positivity
  · have hpos : 0 < ‖g_spec‖ := norm_pos_iff.mpr hne
    have hscale_nonneg : 0 ≤ cappedSpectralScale ρ_spec g_task g_spec := by
      rw [cappedSpectralScale_def]
      exact le_min zero_le_one (div_nonneg (mul_nonneg hρ (norm_nonneg _)) hpos.le)
    rw [cappedSpectralGrad_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale_nonneg]
    calc cappedSpectralScale ρ_spec g_task g_spec * ‖g_spec‖
        ≤ (ρ_spec * ‖g_task‖ / ‖g_spec‖) * ‖g_spec‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = ρ_spec * ‖g_task‖ := div_mul_cancel₀ _ hpos.ne'

/-- Stabilized bounded spectral intervention in Algorithm 1: for $\delta > 0$, $T_{\mathrm{w}} > 0$,
$t \ge 0$, $\lambda \ge 0$, and $\rho_{\mathrm{spec}} \ge 0$,
$\|\widetilde{g}_{\mathrm{spec}}\| \le \lambda \rho_{\mathrm{spec}} \|g_{\mathrm{task}}\|$. -/
theorem norm_stabilizedSpectralGrad_le {lam_reg T_w t ρ_spec δ : ℝ}
    (hlam : 0 ≤ lam_reg) (hTw : 0 < T_w) (ht : 0 ≤ t) (hρ : 0 ≤ ρ_spec) (hδ : 0 < δ)
    (g_task g_spec : E) :
    ‖stabilizedSpectralGrad lam_reg T_w t ρ_spec δ g_task g_spec‖ ≤
      lam_reg * ρ_spec * ‖g_task‖ := by
  have hden : 0 < ‖g_spec‖ + δ := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ
  have hw_nonneg : 0 ≤ warmupSchedule lam_reg T_w t := by
    rw [warmupSchedule_def]; exact mul_nonneg hlam (le_min zero_le_one (div_nonneg ht hTw.le))
  have hw_le : warmupSchedule lam_reg T_w t ≤ lam_reg := by
    rw [warmupSchedule_def]
    exact (mul_le_mul_of_nonneg_left (min_le_left 1 (t / T_w)) hlam).trans_eq (mul_one lam_reg)
  have hγ_nonneg : 0 ≤ stabilizedSpectralScale ρ_spec δ g_task g_spec := by
    rw [stabilizedSpectralScale_def]
    exact le_min zero_le_one (div_nonneg (mul_nonneg hρ (norm_nonneg _)) hden.le)
  rw [stabilizedSpectralGrad_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hw_nonneg hγ_nonneg), mul_assoc]
  have hγ_mul : stabilizedSpectralScale ρ_spec δ g_task g_spec * ‖g_spec‖ ≤ ρ_spec * ‖g_task‖ := by
    rw [stabilizedSpectralScale_def]
    calc min 1 (ρ_spec * ‖g_task‖ / (‖g_spec‖ + δ)) * ‖g_spec‖
        ≤ (ρ_spec * ‖g_task‖ / (‖g_spec‖ + δ)) * (‖g_spec‖ + δ) :=
          mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right hδ.le)
            (norm_nonneg _) (div_nonneg (mul_nonneg hρ (norm_nonneg _)) hden.le)
      _ = ρ_spec * ‖g_task‖ := div_mul_cancel₀ _ hden.ne'
  calc warmupSchedule lam_reg T_w t * (stabilizedSpectralScale ρ_spec δ g_task g_spec * ‖g_spec‖)
      ≤ lam_reg * (ρ_spec * ‖g_task‖) :=
        mul_le_mul hw_le hγ_mul (mul_nonneg hγ_nonneg (norm_nonneg _)) hlam
    _ = lam_reg * ρ_spec * ‖g_task‖ := (mul_assoc _ _ _).symm

/-- Task-signal preservation: for $\rho_{\mathrm{spec}} \ge 0$, the mixed gradient
$g = \widetilde{g}_{\mathrm{spec}} + g_{\mathrm{task}}$ has inner product at least
$(1 - \rho_{\mathrm{spec}}) \|g_{\mathrm{task}}\|^2$ with $g_{\mathrm{task}}$. -/
theorem inner_cmrMixedGrad_task_ge {ρ_spec : ℝ} (hρ : 0 ≤ ρ_spec) (g_task g_spec : E) :
    (1 - ρ_spec) * ‖g_task‖ ^ 2 ≤ ⟪cmrMixedGrad ρ_spec g_task g_spec, g_task⟫_ℝ := by
  rw [cmrMixedGrad_def, inner_add_left, real_inner_self_eq_norm_sq]
  have hcs :=
    (abs_le.mp (abs_real_inner_le_norm (cappedSpectralGrad ρ_spec g_task g_spec) g_task)).1
  nlinarith [norm_cappedSpectralGrad_le hρ g_task g_spec, norm_nonneg g_task]

/-- Algorithm 1 task-signal preservation: for $\lambda \ge 0$, $T_{\mathrm{w}} > 0$, $t \ge 0$,
$\rho_{\mathrm{spec}} \ge 0$, and $\delta > 0$, the stabilized update gradient satisfies
$(1 - \lambda \rho_{\mathrm{spec}}) \|g_{\mathrm{task}}\|^2 \le
\langle g_{\mathrm{SGD}}, g_{\mathrm{task}} \rangle$. -/
theorem inner_cmrSgdUpdateGrad_task_ge {lam_reg T_w t ρ_spec δ : ℝ}
    (hlam : 0 ≤ lam_reg) (hTw : 0 < T_w) (ht : 0 ≤ t) (hρ : 0 ≤ ρ_spec) (hδ : 0 < δ)
    (g_task g_spec : E) :
    (1 - lam_reg * ρ_spec) * ‖g_task‖ ^ 2 ≤
      ⟪cmrSgdUpdateGrad lam_reg T_w t ρ_spec δ g_task g_spec, g_task⟫_ℝ := by
  rw [cmrSgdUpdateGrad_def, inner_add_left, real_inner_self_eq_norm_sq]
  have hcs := (abs_le.mp (abs_real_inner_le_norm
    (stabilizedSpectralGrad lam_reg T_w t ρ_spec δ g_task g_spec) g_task)).1
  nlinarith [norm_stabilizedSpectralGrad_le hlam hTw ht hρ hδ g_task g_spec, norm_nonneg g_task]

end CappedMixing

/-! ### Appendix A: Why Moments Start at $k = 3$ -/

/-- Orthogonal conjugation $A \mapsto R^{\mathsf{T}} A R$ (with $R R^{\mathsf{T}} = I_n$) commutes
with polynomial evaluation: $p(R^{\mathsf{T}} A R) = R^{\mathsf{T}} p(A) R$ (Appendix B.4). -/
theorem aeval_orthogonal_conj {R : Matrix n n ℝ} (hR : R * Rᵀ = 1) (A : Matrix n n ℝ) (p : ℝ[X]) :
    Polynomial.aeval (Rᵀ * A * R) p = Rᵀ * Polynomial.aeval A p * R := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]; simp only [Matrix.mul_add, Matrix.add_mul]
  | monomial k a =>
    have hpow : ∀ m : ℕ, (Rᵀ * A * R) ^ m = Rᵀ * A ^ m * R := fun m ↦ by
      induction m with
      | zero => simp [mul_eq_one_comm.mpr hR]
      | succ m ih =>
        calc (Rᵀ * A * R) ^ (m + 1) = (Rᵀ * A ^ m * R) * (Rᵀ * A * R) := by rw [pow_succ, ih]
          _ = Rᵀ * A ^ m * (R * Rᵀ) * A * R := by simp only [Matrix.mul_assoc]
          _ = Rᵀ * A ^ (m + 1) * R := by
            rw [hR, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]
    simp only [aeval_monomial, ← Algebra.smul_def, hpow k, Matrix.mul_smul, Matrix.smul_mul]

/-- The zeroth Chebyshev moment is identically $1$: $s_0(W) = 1$ (Appendix A, line 360). -/
@[simp] theorem chebyshevMoment_zero [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    chebyshevMoment ε 0 W = 1 := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [chebyshevMoment_def, Nat.cast_zero, Polynomial.Chebyshev.T_zero, map_one,
    Matrix.trace_one, inv_mul_cancel₀ hcard]

/-- The empirical mean eigenvalue $\overline{\lambda}(W) = \frac{1}{n} \mathrm{Tr}(W^{\mathsf{T}} W)
= \frac{1}{n} \sum_i \lambda_i(W^{\mathsf{T}} W)$ (Appendix A, line 361). -/
def gramMeanEigenvalue (W : Matrix m n ℝ) : ℝ := (Fintype.card n : ℝ)⁻¹ * (gramMatrix W).trace

omit [DecidableEq n] in
theorem gramMeanEigenvalue_def (W : Matrix m n ℝ) :
    gramMeanEigenvalue W = (Fintype.card n : ℝ)⁻¹ * (gramMatrix W).trace := by rfl

/-- The first Chebyshev moment satisfies
$s_1(W) = \frac{1}{n} \mathrm{Tr}(\widehat{G}) = (\overline{\lambda}(W) - c) / d$
(Appendix A, line 361). -/
theorem chebyshevMoment_one [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    chebyshevMoment ε 1 W = (gramMeanEigenvalue W - gramCenter W) / gramHalfSpread ε W := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [chebyshevMoment_def, Nat.cast_one, Polynomial.Chebyshev.T_one, aeval_X, normalizedGram_def,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    smul_eq_mul, gramMeanEigenvalue_def, div_eq_inv_mul]
  field_simp [hcard]

/-- The first Chebyshev moment is the empirical mean of the eigenvalues of $\widehat{G}$. -/
theorem chebyshevMoment_one_eq_mean_normalizedGram [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    chebyshevMoment ε 1 W =
      (Fintype.card n : ℝ)⁻¹ * ∑ i : n, (isHermitian_normalizedGram ε W).eigenvalues i := by
  rw [chebyshevMoment_def, Nat.cast_one, Polynomial.Chebyshev.T_one, aeval_X,
    (isHermitian_normalizedGram ε W).trace_eq_sum_eigenvalues]
  simp

/-- For a real symmetric matrix $A$ and any polynomial $p \in \mathbb{R}[X]$,
$\mathrm{Tr}(p(A)) = \sum_i p(\lambda_i(A))$. -/
theorem trace_aeval_eq_sum_eval_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (p : ℝ[X]) : (Polynomial.aeval A p).trace = ∑ i : n, p.eval (hA.eigenvalues i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.trace_add, hp, hq, Polynomial.eval_add, Finset.sum_add_distrib]
  | monomial k a =>
    set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    have hU : Uᵀ * U = 1 := by
      simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
    have hspec : A = U * diagonal hA.eigenvalues * Uᵀ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hA.spectral_theorem
    have hpow : (A ^ k).trace = ∑ i : n, hA.eigenvalues i ^ k := by
      have hAk : A ^ k = U * (diagonal hA.eigenvalues) ^ k * Uᵀ := by
        have := aeval_orthogonal_conj (R := Uᵀ) (by rwa [transpose_transpose])
          (diagonal hA.eigenvalues) (X ^ k : ℝ[X])
        simpa only [transpose_transpose, ← hspec, map_pow, aeval_X] using this
      rw [hAk, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.diagonal_pow,
        Matrix.trace, Matrix.diag_diagonal]; rfl
    simp only [aeval_monomial, ← Algebra.smul_def, Matrix.trace_smul, smul_eq_mul, hpow,
      Polynomial.eval_monomial, Finset.mul_sum]

/-- The second Chebyshev moment satisfies
$s_2(W) = \frac{1}{n} \mathrm{Tr}(2 \widehat{G}^2 - I) =
2 \cdot \frac{1}{n} \sum_i \widehat{\lambda}_i^2 - 1$ (Appendix A, line 362). -/
theorem chebyshevMoment_two [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    chebyshevMoment ε 2 W =
      2 * ((Fintype.card n : ℝ)⁻¹ *
        ∑ i : n, (isHermitian_normalizedGram ε W).eigenvalues i ^ 2) - 1 := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [chebyshevMoment_def, trace_aeval_eq_sum_eval_eigenvalues (isHermitian_normalizedGram ε W),
    Nat.cast_ofNat, Polynomial.Chebyshev.T_two]
  have hsum : (∑ i : n, (2 * X ^ 2 - 1 : ℝ[X]).eval
      ((isHermitian_normalizedGram ε W).eigenvalues i)) =
      2 * (∑ i : n, (isHermitian_normalizedGram ε W).eigenvalues i ^ 2) - (Fintype.card n : ℝ) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsum]; field_simp [hcard]

/-- The empirical variance of the normalized eigenvalues $\{\widehat{\lambda}_i\}_{i=1}^n$
(Appendix A, line 364). -/
def normalizedSpectrumVariance [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ *
    ∑ i : n, ((isHermitian_normalizedGram ε W).eigenvalues i - chebyshevMoment ε 1 W) ^ 2

theorem normalizedSpectrumVariance_def [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    normalizedSpectrumVariance ε W = (Fintype.card n : ℝ)⁻¹ *
      ∑ i : n, ((isHermitian_normalizedGram ε W).eigenvalues i - chebyshevMoment ε 1 W) ^ 2 := by
  rfl

/-- Appendix A variance identity (`\label{app:k3-moments}`, line 364):
$\mathrm{Var}(\widehat{\lambda}) = (s_2(W) + 1) / 2 - s_1(W)^2$. -/
theorem normalizedSpectrumVariance_eq [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    normalizedSpectrumVariance ε W =
      (chebyshevMoment ε 2 W + 1) / 2 - chebyshevMoment ε 1 W ^ 2 := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set μ := chebyshevMoment ε 1 W
  set lamHat := (isHermitian_normalizedGram ε W).eigenvalues
  have hmean : (Fintype.card n : ℝ)⁻¹ * (∑ i : n, lamHat i) = μ :=
    (chebyshevMoment_one_eq_mean_normalizedGram ε W).symm
  have hexpand : (∑ i : n, (lamHat i - μ) ^ 2) =
      (∑ i : n, lamHat i ^ 2) - 2 * μ * (∑ i : n, lamHat i) + (Fintype.card n : ℝ) * μ ^ 2 := by
    have : ∀ i : n, (lamHat i - μ) ^ 2 = lamHat i ^ 2 - 2 * μ * lamHat i + μ ^ 2 := fun _ ↦ by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [normalizedSpectrumVariance_def, chebyshevMoment_two, hexpand]
  have hsum_eq : (∑ i : n, lamHat i) = (Fintype.card n : ℝ) * μ := by
    rw [← hmean, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
  rw [hsum_eq]; field_simp [hcard]; ring

/-- Nonnegativity of empirical variance implies $s_1(W)^2 \le (s_2(W) + 1) / 2$. -/
theorem sq_chebyshevMoment_one_le_normalizedSpectrum [Nonempty n] (ε : ℝ) (W : Matrix m n ℝ) :
    chebyshevMoment ε 1 W ^ 2 ≤ (chebyshevMoment ε 2 W + 1) / 2 := by
  have hnn : 0 ≤ normalizedSpectrumVariance ε W := by
    rw [normalizedSpectrumVariance_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [normalizedSpectrumVariance_eq] at hnn; linarith

/-! ### Proposition 4 (`\label{prop:invariance_main}` & Appendix B.4): Orthogonal Invariance -/

omit [DecidableEq n] in
/-- Under a left transformation $Q$ with orthonormal columns ($Q^{\mathsf{T}} Q = I_m$) and right
transformation $R$, the Gram matrix transforms as $G_{Q W R} = R^{\mathsf{T}} G_W R$
(Appendix B.4, line 447). -/
theorem gramMatrix_mul_of_transpose_mul_self [DecidableEq m]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) (W : Matrix m n ℝ) (R : Matrix n n ℝ) :
    gramMatrix (Q * W * R) = Rᵀ * gramMatrix W * R := by
  calc (Q * W * R)ᵀ * (Q * W * R)
      = Rᵀ * (Wᵀ * ((Qᵀ * Q) * (W * R))) := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = Rᵀ * gramMatrix W * R := by
      rw [hQ, Matrix.one_mul, gramMatrix_def]; simp only [Matrix.mul_assoc]

/-- Orthogonal transformation $W \mapsto Q W R$ preserves every ascending eigenvalue of the Gram
matrix $W^{\mathsf{T}} W$. -/
theorem gramEigenvaluesInc_orthogonal_invariance [DecidableEq m]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (W : Matrix m n ℝ) (i : Fin (Fintype.card n)) :
    (isHermitian_gramMatrix (Q * W * R)).eigenvaluesInc i =
      (isHermitian_gramMatrix W).eigenvaluesInc i := by
  have hG : gramMatrix (Q * W * R) = Rᴴ * gramMatrix W * R := by
    rw [conjTranspose_eq_transpose_of_trivial]; exact gramMatrix_mul_of_transpose_mul_self hQ W R
  have hR' : Rᴴ * R = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
  rw [IsHermitian.eigenvaluesInc_congr hG (isHermitian_gramMatrix (Q * W * R))
    (isHermitian_conjTranspose_mul_mul R (isHermitian_gramMatrix W))]
  exact (isHermitian_gramMatrix W).eigenvaluesInc_conjTranspose_mul_mul_of_unitary hR' i

/-- Orthogonal transformation $W \mapsto Q W R$ preserves $\lambda_{\max}(W^{\mathsf{T}} W)$. -/
theorem gramMaxEigenvalue_orthogonal_invariance [DecidableEq m] [Nonempty n]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (W : Matrix m n ℝ) : gramMaxEigenvalue (Q * W * R) = gramMaxEigenvalue W := by
  rw [gramMaxEigenvalue_def, gramMaxEigenvalue_def,
    IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last,
    IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last]
  exact gramEigenvaluesInc_orthogonal_invariance hQ hR W _

/-- Orthogonal transformation $W \mapsto Q W R$ preserves $\lambda_{\min}(W^{\mathsf{T}} W)$. -/
theorem gramMinEigenvalue_orthogonal_invariance [DecidableEq m] [Nonempty n]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (W : Matrix m n ℝ) : gramMinEigenvalue (Q * W * R) = gramMinEigenvalue W := by
  rw [gramMinEigenvalue_def, gramMinEigenvalue_def,
    IsHermitian.minEigenvalue_def, IsHermitian.minEigenvalue_def]
  exact gramEigenvaluesInc_orthogonal_invariance hQ hR W _

/-- Orthogonal transformation $W \mapsto Q W R$ preserves `W.spectralNorm` ($\sigma_{\max}(W)$). -/
theorem spectralNorm_orthogonal_invariance [DecidableEq m] [Nonempty n]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (W : Matrix m n ℝ) : (Q * W * R).spectralNorm = W.spectralNorm := by
  rw [spectralNorm_eq_sqrt_gramMaxEigenvalue, spectralNorm_eq_sqrt_gramMaxEigenvalue,
    gramMaxEigenvalue_orthogonal_invariance hQ hR W]

/-- Orthogonal transformation $W \mapsto Q W R$ preserves `W.minSingularValue`
($\sigma_{\min}(W)$). -/
theorem minSingularValue_orthogonal_invariance [DecidableEq m] [Nonempty n]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (W : Matrix m n ℝ) : (Q * W * R).minSingularValue = W.minSingularValue := by
  rw [minSingularValue_eq_sqrt_gramMinEigenvalue, minSingularValue_eq_sqrt_gramMinEigenvalue,
    gramMinEigenvalue_orthogonal_invariance hQ hR W]

private theorem pinv_orthogonal_mul [DecidableEq m]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (W : Matrix m n ℝ) : (Q * W * R).pinv = Rᵀ * W.pinv * Qᵀ := by
  classical
  have hRR : R * Rᵀ = 1 := mul_eq_one_comm.mpr hR
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Q * W * R) * (Rᵀ * W.pinv * Qᵀ) * (Q * W * R)
        = Q * (W * (R * Rᵀ) * W.pinv * (Qᵀ * Q) * W) * R := by
          simp only [← Matrix.mul_assoc]
      _ = Q * (W * W.pinv * W) * R := by rw [hRR, Matrix.mul_one, hQ, Matrix.mul_one]
      _ = Q * W * R := by rw [Matrix.mul_pinv_mul_self]
  · calc (Rᵀ * W.pinv * Qᵀ) * (Q * W * R) * (Rᵀ * W.pinv * Qᵀ)
        = Rᵀ * (W.pinv * (Qᵀ * Q) * W * (R * Rᵀ) * W.pinv) * Qᵀ := by
          simp only [← Matrix.mul_assoc]
      _ = Rᵀ * (W.pinv * W * W.pinv) * Qᵀ := by rw [hQ, Matrix.mul_one, hRR, Matrix.mul_one]
      _ = Rᵀ * W.pinv * Qᵀ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · have h1 : (Q * W * R) * (Rᵀ * W.pinv * Qᵀ) = Q * (W * W.pinv) * Qᵀ := by
      calc (Q * W * R) * (Rᵀ * W.pinv * Qᵀ)
          = Q * (W * (R * Rᵀ) * W.pinv) * Qᵀ := by simp only [← Matrix.mul_assoc]
        _ = Q * (W * W.pinv) * Qᵀ := by rw [hRR, Matrix.mul_one]
    rw [h1]
    have hW : (W * W.pinv)ᵀ = W * W.pinv := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv W).eq
    change (Q * (W * W.pinv) * Qᵀ)ᴴ = Q * (W * W.pinv) * Qᵀ
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_transpose,
      hW]
    simp only [Matrix.mul_assoc]
  · have h1 : (Rᵀ * W.pinv * Qᵀ) * (Q * W * R) = Rᵀ * (W.pinv * W) * R := by
      calc (Rᵀ * W.pinv * Qᵀ) * (Q * W * R)
          = Rᵀ * (W.pinv * (Qᵀ * Q) * W) * R := by simp only [← Matrix.mul_assoc]
        _ = Rᵀ * (W.pinv * W) * R := by rw [hQ, Matrix.mul_one]
    rw [h1]
    have hW : (W.pinv * W)ᵀ = W.pinv * W := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul W).eq
    change (Rᵀ * (W.pinv * W) * R)ᴴ = Rᵀ * (W.pinv * W) * R
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_transpose,
      hW]
    simp only [Matrix.mul_assoc]

/-- Orthogonal transformation $W \mapsto Q W R$ preserves `W.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_orthogonal_invariance [DecidableEq m] [DecidableEq m']
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (W : Matrix m n ℝ) : (Q * W * R).pinvL2CondNumber = W.pinvL2CondNumber := by
  have hQ_orth : Q.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hQ
  have hRR : R * Rᵀ = 1 := mul_eq_one_comm.mpr hR
  have hR_orth : Rᵀ.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr (by rwa [transpose_transpose])
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.pinvL2CondNumber_def, Matrix.pinvL2CondNumber_def, pinv_orthogonal_mul hQ hR W,
    ← Matrix.spectralNorm_eq_l2OpNorm, ← Matrix.spectralNorm_eq_l2OpNorm,
    ← Matrix.spectralNorm_eq_l2OpNorm, ← Matrix.spectralNorm_eq_l2OpNorm]
  have hnormW : (Q * W * R).spectralNorm = W.spectralNorm := by
    rw [Matrix.mul_assoc, hQ_orth.spectralNorm_mul_left,
      show W * R = W * (Rᵀ)ᵀ by rw [transpose_transpose],
      hR_orth.spectralNorm_mul_transpose_right]
  have hnormPinv : (Rᵀ * W.pinv * Qᵀ).spectralNorm = W.pinv.spectralNorm := by
    rw [Matrix.mul_assoc, hR_orth.spectralNorm_mul_left, hQ_orth.spectralNorm_mul_transpose_right]
  rw [hnormW, hnormPinv]

/-- **Proposition 4, Part 1 (`\label{prop:invariance_main}` & Appendix B.4)**:
The condition proxy is orthogonally invariant:
$\rho_{\mathrm{cond}}(Q W R) = \rho_{\mathrm{cond}}(W)$. -/
theorem condProxy_orthogonal_invariance [DecidableEq m] [Nonempty n]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (ε : ℝ) (W : Matrix m n ℝ) : condProxy ε (Q * W * R) = condProxy ε W := by
  rw [condProxy_def, condProxy_def, spectralNorm_orthogonal_invariance hQ hR W,
    minSingularValue_orthogonal_invariance hQ hR W]

theorem gramCenter_orthogonal_invariance [DecidableEq m] [Nonempty n]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (W : Matrix m n ℝ) : gramCenter (Q * W * R) = gramCenter W := by
  rw [gramCenter_def, gramCenter_def, gramMaxEigenvalue_orthogonal_invariance hQ hR W,
    gramMinEigenvalue_orthogonal_invariance hQ hR W]

theorem gramHalfSpread_orthogonal_invariance [DecidableEq m] [Nonempty n]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (ε : ℝ) (W : Matrix m n ℝ) : gramHalfSpread ε (Q * W * R) = gramHalfSpread ε W := by
  rw [gramHalfSpread_def, gramHalfSpread_def, gramMaxEigenvalue_orthogonal_invariance hQ hR W,
    gramMinEigenvalue_orthogonal_invariance hQ hR W]

/-- Under $W \mapsto Q W R$ with $Q^{\mathsf{T}} Q = I_m$ and $R^{\mathsf{T}} R = I_n$, the
normalized Gram matrix transforms by orthogonal similarity:
$\widehat{G}_{Q W R} = R^{\mathsf{T}} \widehat{G}_W R$ (Appendix B.4, line 450). -/
theorem normalizedGram_orthogonal_conj [DecidableEq m] [Nonempty n]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (ε : ℝ) (W : Matrix m n ℝ) :
    normalizedGram ε (Q * W * R) = Rᵀ * normalizedGram ε W * R := by
  rw [normalizedGram_def, normalizedGram_def, gramHalfSpread_orthogonal_invariance hQ hR ε W,
    gramCenter_orthogonal_invariance hQ hR W, gramMatrix_mul_of_transpose_mul_self hQ W R]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR]

/-- Orthogonal invariance of every Chebyshev moment:
$s_k(Q W R) = s_k(W)$ (Appendix B.4, Eq. on line 454). -/
theorem chebyshevMoment_orthogonal_invariance [DecidableEq m] [Nonempty n]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (ε : ℝ) (k : ℕ) (W : Matrix m n ℝ) :
    chebyshevMoment ε k (Q * W * R) = chebyshevMoment ε k W := by
  have hRR : R * Rᵀ = 1 := mul_eq_one_comm.mpr hR
  rw [chebyshevMoment_def, chebyshevMoment_def, normalizedGram_orthogonal_conj hQ hR ε W,
    aeval_orthogonal_conj hRR (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ k),
    Matrix.trace_mul_cycle, hRR, Matrix.one_mul]

/-- **Proposition 4, Part 2 (`\label{prop:invariance_main}` & Appendix B.4)**:
The Chebyshev moment proxy is orthogonally invariant:
$\rho_{\mathrm{moment}}(Q W R) = \rho_{\mathrm{moment}}(W)$. -/
theorem momentProxy_orthogonal_invariance [DecidableEq m] [Nonempty n]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (ε β : ℝ) (K : ℕ) (W : Matrix m n ℝ) :
    momentProxy ε β K (Q * W * R) = momentProxy ε β K W := by
  simp only [momentProxy_def, chebyshevMoment_orthogonal_invariance hQ hR ε _ W]

/-- **Proposition 4**:
The full single-layer CMR penalty is invariant under orthogonal transformations
$W \mapsto Q W R$. -/
theorem cmrLayerPenalty_orthogonal_invariance [DecidableEq m] [Nonempty n]
    {Q : Matrix m' m ℝ} (hQ : Qᵀ * Q = 1) {R : Matrix n n ℝ} (hR : Rᵀ * R = 1)
    (ε β α₁ α₂ : ℝ) (K : ℕ) (W : Matrix m n ℝ) :
    cmrLayerPenalty ε β α₁ α₂ K (Q * W * R) = cmrLayerPenalty ε β α₁ α₂ K W := by
  rw [cmrLayerPenalty_def, cmrLayerPenalty_def, condProxy_orthogonal_invariance hQ hR ε W,
    momentProxy_orthogonal_invariance hQ hR ε β K W]

/-- `Matrix.orthogonalGroup` formulation of **Proposition 4**:
for square orthogonal matrices $Q \in O(m)$ and $R \in O(n)$, every CMR quantity is invariant under
$W \mapsto Q W R$. -/
theorem cmr_orthogonalGroup_invariance [DecidableEq m] [Nonempty n]
    (Q : Matrix.orthogonalGroup m ℝ) (R : Matrix.orthogonalGroup n ℝ)
    (ε β α₁ α₂ : ℝ) (K : ℕ) (W : Matrix m n ℝ) :
    ((Q : Matrix m m ℝ) * W * (R : Matrix n n ℝ)).spectralNorm = W.spectralNorm ∧
    ((Q : Matrix m m ℝ) * W * (R : Matrix n n ℝ)).minSingularValue = W.minSingularValue ∧
    ((Q : Matrix m m ℝ) * W * (R : Matrix n n ℝ)).pinvL2CondNumber = W.pinvL2CondNumber ∧
    condProxy ε ((Q : Matrix m m ℝ) * W * (R : Matrix n n ℝ)) = condProxy ε W ∧
    (∀ k, chebyshevMoment ε k ((Q : Matrix m m ℝ) * W * (R : Matrix n n ℝ)) =
      chebyshevMoment ε k W) ∧
    momentProxy ε β K ((Q : Matrix m m ℝ) * W * (R : Matrix n n ℝ)) = momentProxy ε β K W ∧
    cmrLayerPenalty ε β α₁ α₂ K ((Q : Matrix m m ℝ) * W * (R : Matrix n n ℝ)) =
      cmrLayerPenalty ε β α₁ α₂ K W := by
  have hQ : (Q : Matrix m m ℝ)ᵀ * (Q : Matrix m m ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' m ℝ).mp Q.2
  have hR : (R : Matrix n n ℝ)ᵀ * (R : Matrix n n ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp R.2
  exact ⟨spectralNorm_orthogonal_invariance hQ hR W,
    minSingularValue_orthogonal_invariance hQ hR W,
    pinvL2CondNumber_orthogonal_invariance hQ hR W,
    condProxy_orthogonal_invariance hQ hR ε W,
    fun k ↦ chebyshevMoment_orthogonal_invariance hQ hR ε k W,
    momentProxy_orthogonal_invariance hQ hR ε β K W,
    cmrLayerPenalty_orthogonal_invariance hQ hR ε β α₁ α₂ K W⟩

/-! ### Appendix C: Gram-Matrix Condition Number Squaring -/

/-- When $W$ has full column rank (`0 < W.minSingularValue`), the eigenvalue ratio condition number
$\lambda_{\max}(G) / \lambda_{\min}(G)$ of $G = W^{\mathsf{T}} W$ equals $\kappa(W)^2$
(Appendix C, line 463). -/
theorem gramEigenvalueRatio_eq_pinvL2CondNumber_sq [DecidableEq m] {W : Matrix m n ℝ}
    (hmin : 0 < W.minSingularValue) :
    have : Nonempty n := (W.minSingularValue_pos_iff.mp hmin).1
    gramMaxEigenvalue W / gramMinEigenvalue W = W.pinvL2CondNumber ^ 2 := by
  have : Nonempty n := (W.minSingularValue_pos_iff.mp hmin).1
  rw [pinvL2CondNumber_eq_spectralNorm_div_minSingularValue hmin, div_pow,
    spectralNorm_sq_eq_gramMaxEigenvalue, minSingularValue_sq_eq_gramMinEigenvalue]

/-- For a symmetric positive-semidefinite matrix $G$, $\lambda_{\max}(G^2) = \lambda_{\max}(G)^2$
and $\lambda_{\min}(G^2) = \lambda_{\min}(G)^2$. -/
theorem gramMaxEigenvalue_eq_sq_of_posSemidef [Nonempty n] {G : Matrix n n ℝ}
    (hG : G.PosSemidef) : gramMaxEigenvalue G = hG.isHermitian.maxEigenvalue ^ 2 := by
  rw [← spectralNorm_sq_eq_gramMaxEigenvalue, maxEigenvalue_eq_spectralNorm_of_posSemidef hG]

theorem gramMinEigenvalue_eq_sq_of_posSemidef [Nonempty n] {G : Matrix n n ℝ}
    (hG : G.PosSemidef) : gramMinEigenvalue G = hG.isHermitian.minEigenvalue ^ 2 := by
  have hsym : Gᵀ = G := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hG.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    set v := hG.isHermitian.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hG.isHermitian.eigenvectorBasis.norm_eq_one i
    have hv_eig : G.toEuclideanLin v = hG.isHermitian.eigenvalues i • v := by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_smul] using hG.isHermitian.mulVec_eigenvectorBasis i
    have hle := (isHermitian_gramMatrix G).minEigenvalue_mul_norm_sq_le_re_inner v
    have hGv : (gramMatrix G).toEuclideanLin v = (hG.isHermitian.eigenvalues i ^ 2) • v := by
      change (Gᵀ * G).toEuclideanLin v = _
      rw [hsym, show (G * G).toEuclideanLin v = G.toEuclideanLin (G.toEuclideanLin v) by
        ext j; exact (congrFun (Matrix.mulVec_mulVec v.ofLp G G) j).symm,
        hv_eig, map_smul, hv_eig, smul_smul, sq]
    rw [RCLike.re_to_real, hGv, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hv_norm, one_pow, mul_one, mul_one, ← gramMinEigenvalue_def, hi] at hle
    exact hle
  · obtain ⟨i, hi⟩ := (isHermitian_gramMatrix G).isLeast_range_eigenvalues_minEigenvalue.1
    set v := (isHermitian_gramMatrix G).eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := (isHermitian_gramMatrix G).eigenvectorBasis.norm_eq_one i
    have hv_eig : (gramMatrix G).toEuclideanLin v =
        (isHermitian_gramMatrix G).eigenvalues i • v := by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_smul] using
        (isHermitian_gramMatrix G).mulVec_eigenvectorBasis i
    have hinner : ⟪v, (gramMatrix G).toEuclideanLin v⟫_ℝ = ‖G.toEuclideanLin v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simpa only [gramMatrix_def, conjTranspose_eq_transpose_of_trivial, toEuclideanLin,
        toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
        (G.inner_toEuclideanLin_toEuclideanLin 1 v).symm
    have hlow : hG.isHermitian.minEigenvalue * ‖v‖ ^ 2 ≤ ‖G.toEuclideanLin v‖ * ‖v‖ := by
      have := hG.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
      rw [RCLike.re_to_real] at this
      exact this.trans ((real_inner_le_norm v (G.toEuclideanLin v)).trans_eq (mul_comm _ _))
    rw [hv_norm, one_pow, mul_one, mul_one] at hlow
    have hmin_nonneg := hG.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hG
    have hsq_le : hG.isHermitian.minEigenvalue ^ 2 ≤ ‖G.toEuclideanLin v‖ ^ 2 :=
      pow_le_pow_left₀ hmin_nonneg hlow 2
    rw [← hinner, hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hv_norm, one_pow, mul_one, hi] at hsq_le
    exact hsq_le

omit [DecidableEq n] in
private theorem pinv_gramMatrix (W : Matrix m n ℝ) :
    (gramMatrix W).pinv = W.pinv * W.pinvᵀ := by
  classical
  rw [gramMatrix_def, Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hWWp : (W * W.pinv)ᵀ = W * W.pinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv W).eq
  have hWpW : (W.pinv * W)ᵀ = W.pinv * W := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul W).eq
  have hWpWT : W.pinvᵀ * Wᵀ = W * W.pinv := by rw [← transpose_mul, hWWp]
  have hWTWpT : Wᵀ * W.pinvᵀ = W.pinv * W := by rw [← transpose_mul, hWpW]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Wᵀ * W) * (W.pinv * W.pinvᵀ) * (Wᵀ * W)
        = Wᵀ * (W * W.pinv * (W.pinvᵀ * Wᵀ) * W) := by
          simp only [Matrix.mul_assoc]
      _ = Wᵀ * (W * W.pinv * W * W.pinv * W) := by
          rw [hWpWT]; simp only [← Matrix.mul_assoc]
      _ = Wᵀ * W := by
          rw [Matrix.mul_pinv_mul_self, Matrix.mul_pinv_mul_self]
  · calc (W.pinv * W.pinvᵀ) * (Wᵀ * W) * (W.pinv * W.pinvᵀ)
        = W.pinv * (W.pinvᵀ * Wᵀ) * W * W.pinv * W.pinvᵀ := by
          simp only [← Matrix.mul_assoc]
      _ = W.pinv * (W * W.pinv * W) * W.pinv * W.pinvᵀ := by
          rw [hWpWT]; simp only [← Matrix.mul_assoc]
      _ = W.pinv * W * W.pinv * W.pinvᵀ := by rw [Matrix.mul_pinv_mul_self]
      _ = W.pinv * W.pinvᵀ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · have h1 : (Wᵀ * W) * (W.pinv * W.pinvᵀ) = W.pinv * W := by
      calc (Wᵀ * W) * (W.pinv * W.pinvᵀ)
          = Wᵀ * (W * W.pinv) * W.pinvᵀ := by simp only [← Matrix.mul_assoc]
        _ = Wᵀ * (W.pinvᵀ * Wᵀ) * W.pinvᵀ := by rw [← hWpWT]
        _ = (Wᵀ * W.pinvᵀ) * (Wᵀ * W.pinvᵀ) := by simp only [← Matrix.mul_assoc]
        _ = (W.pinv * W) * (W.pinv * W) := by rw [hWTWpT]
        _ = W.pinv * (W * W.pinv * W) := by simp only [← Matrix.mul_assoc]
        _ = W.pinv * W := by rw [Matrix.mul_pinv_mul_self]
    rw [h1]; exact Matrix.isHermitian_pinv_mul W
  · have h2 : (W.pinv * W.pinvᵀ) * (Wᵀ * W) = W.pinv * W := by
      calc (W.pinv * W.pinvᵀ) * (Wᵀ * W)
          = W.pinv * (W.pinvᵀ * Wᵀ) * W := by simp only [← Matrix.mul_assoc]
        _ = W.pinv * (W * W.pinv * W) := by rw [hWpWT, Matrix.mul_assoc]
        _ = W.pinv * W := by rw [Matrix.mul_pinv_mul_self]
    rw [h2]; exact Matrix.isHermitian_pinv_mul W

/-- Appendix C identity (`\label{app:standard_baselines}`, line 463):
for $G = W^{\mathsf{T}} W$, the rectangular Euclidean condition number satisfies
$\kappa(G) = \kappa(W)^2$. -/
theorem pinvL2CondNumber_gramMatrix_eq_sq [DecidableEq m] (W : Matrix m n ℝ) :
    (gramMatrix W).pinvL2CondNumber = W.pinvL2CondNumber ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.pinvL2CondNumber_def, Matrix.pinvL2CondNumber_def, pinv_gramMatrix, gramMatrix_def,
    ← Matrix.spectralNorm_eq_l2OpNorm, ← Matrix.spectralNorm_eq_l2OpNorm,
    ← Matrix.spectralNorm_eq_l2OpNorm, ← Matrix.spectralNorm_eq_l2OpNorm,
    Matrix.spectralNorm_transpose_mul_self, Matrix.spectralNorm_mul_transpose_self, mul_pow]

/-- Appendix C identity for square matrices: $\kappa_2(W^{\mathsf{T}} W) = \kappa_2(W)^2$. -/
theorem l2CondNumber_gramMatrix_eq_sq (W : Matrix n n ℝ) :
    (gramMatrix W).l2CondNumber = W.l2CondNumber ^ 2 := by
  rw [gramMatrix_def, Matrix.l2CondNumber_transpose_mul_self W]

end Papers.arxiv_2510_21772
