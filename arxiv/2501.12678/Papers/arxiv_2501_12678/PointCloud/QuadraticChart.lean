module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan A. Robinett, Lorenzo Orecchia,
   Samantha J. Riesenfeld, "Manifold learning and optimization using tangent space proxies",
   arXiv:2501.12678 (v1), https://arxiv.org/abs/2501.12678. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Geometry.Metric.MengerEmbedding.Quadratic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.Topology.Grassmannian.Orthonormal
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Matrix.Order

/-!
# Point-Cloud Quadratic Charts, Stiefel Frames, and Transition Injectivity

This module formalizes §5.1 (`sec:smoothlyembedded`, `eqn:quad_form_general_body`), §5.2.4
(`sec:vector_transport`), Appendix G.1 (`sec:quad_approx_pt_cloud`, `eqn:local_cov`,
`eqn:quad_form_standard`, `eqn:quad_form_general`), and Appendix G.2 (`app:injectivity`,
`clm:lipschitz`) of Robinett, Orecchia, and Riesenfeld (`arXiv:2501.12678v1`).

## Main declarations

* `Papers.«arxiv-2501.12678».localCovMatrix`,
  `Papers.«arxiv-2501.12678».localCovMatrix_posSemidef`: Local sample covariance matrix
  $\Sigma_{\vec{c}, r} = \frac{1}{N} \tilde{X}^\top \tilde{X}$ and positive semidefiniteness.
* `Papers.«arxiv-2501.12678».kroneckerVec`, `Papers.«arxiv-2501.12678».IsOrthogonalFrame`,
  `Papers.«arxiv-2501.12678».isOrthogonalFrame_iff_orthonormal_sumElim`: Kronecker products,
  orthogonal Stiefel tangential/normal frames $(L, M)$, and exact bridges to `TauCeti.stiefel` and
  `TauCeti.finiteOrthonormalFrame`.
* `Papers.«arxiv-2501.12678».quadChartApprox`, `Papers.«arxiv-2501.12678».normalQuadApprox`,
  `Papers.«arxiv-2501.12678».hasFDerivAt_quadChartApprox`,
  `Papers.«arxiv-2501.12678».approxTransitionMap`,
  `Papers.«arxiv-2501.12678».approxCrossChartVectorTransport`: Local quadratic parameterizations,
  tangential/normal projections, exact Fréchet derivative, approximate transition maps, and
  cross-chart Jacobian vector transport (§5.2.4).
* `Papers.«arxiv-2501.12678».cos_maxPrincipalAngle_mul_norm_le_starProjection`,
  `Papers.«arxiv-2501.12678».norm_starProjection_le_sin_maxPrincipalAngle`,
  `Papers.«arxiv-2501.12678».finrank_range_toEuclideanLin`,
  `Papers.«arxiv-2501.12678».toEuclideanLin_mem_orthogonal`,
  `Papers.«arxiv-2501.12678».cos_maxPrincipalAngle_mul_norm_le_transpose_mul`,
  `Papers.«arxiv-2501.12678».norm_transpose_mul_le_sin_maxPrincipalAngle`: Derived principal-angle
  projection inequalities via `Submodule.maxPrincipalAngle` and orthonormal-frame column-subspace
  bridges on `LinearMap.range Matrix.toEuclideanLin` and `Matrix.IsOrthonormalCols`.
* `Papers.«arxiv-2501.12678».graphMap`,
  `Papers.«arxiv-2501.12678».injOn_affineProj_comp_graphMap`,
  `Papers.«arxiv-2501.12678».injective_affineProj_comp_graphMap_of_lt_tan`,
  `Papers.«arxiv-2501.12678».injOn_approxTransitionMap`,
  `Papers.«arxiv-2501.12678».injOn_approxTransitionMap_of_lt_tan`,
  `Papers.«arxiv-2501.12678».injOn_approxTransitionMap_euclidean`,
  `Papers.«arxiv-2501.12678».injOn_approxTransitionMap_euclidean_of_lt_tan`,
  `Papers.«arxiv-2501.12678».approxTransitionMap_injOn_witness`: Claim 6 (`clm:lipschitz`)
  using `affineOrthProj` to prove injectivity of naïve transition maps under derived
  principal-angle bounds ($K \sin\theta < \cos\theta$ and $K < \tan(\pi/2 - \theta)$) plus a
  non-degenerate witness.

## Source correspondence

* §5.1 (`sec:smoothlyembedded`, `eqn:quad_form_general_body`, `ex_article.tex` lines 493–532) and
  App. G.1 (`sec:quad_approx_pt_cloud`, `eqn:local_cov`, `eqn:quad_form_standard`,
  `eqn:quad_form_general`, `ex_supplement.tex` lines 817–845):
  `localCovMatrix`, `kroneckerVec`, `IsOrthogonalFrame`,
  `isOrthogonalFrame_iff_orthonormal_sumElim`, `quadChartApprox`, `normalQuadApprox`,
  `tangentialProj_quadChartApprox`, `normalProj_quadChartApprox`, `approxTransitionMap`.
* §5.2.4 (`sec:vector_transport`, `ex_article.tex` lines 642–650):
  `hasFDerivAt_quadChartApprox`, `approxCrossChartVectorTransport`,
  `approxCrossChartVectorTransport_self`.
* App. G.2 (`app:injectivity`, `clm:lipschitz`, `ex_supplement.tex` lines 846–860):
  `cos_maxPrincipalAngle_mul_norm_le_starProjection`,
  `norm_starProjection_le_sin_maxPrincipalAngle`, `finrank_range_toEuclideanLin`,
  `toEuclideanLin_mem_orthogonal`, `cos_maxPrincipalAngle_mul_norm_le_transpose_mul`,
  `norm_transpose_mul_le_sin_maxPrincipalAngle`, `graphMap`, `injOn_affineProj_comp_graphMap`,
  `injective_affineProj_comp_graphMap_of_lt_tan`, `injOn_approxTransitionMap`,
  `injOn_approxTransitionMap_of_lt_tan`, `injOn_approxTransitionMap_euclidean`,
  `injOn_approxTransitionMap_euclidean_of_lt_tan`, `approxTransitionMap_injOn_witness`.
-/

public section

namespace Papers.arxiv_2501_12678

open Matrix BigOperators

/-! ### 1. Local Covariance Matrix, Kronecker Products, and Orthogonal Stiefel Frames -/

/-- The local sample covariance matrix $\Sigma_{\vec{c},r} = \frac{1}{N} \tilde{X}^\top \tilde{X}$
of a centered local point-cloud matrix (`\label{eqn:local_cov}`, `ex_supplement.tex` line 823). -/
@[expose]
noncomputable def localCovMatrix {N D : ℕ} (X_tilde : Matrix (Fin N) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  (1 / (N : ℝ)) • (X_tildeᵀ * X_tilde)

lemma localCovMatrix_def {N D : ℕ} (X_tilde : Matrix (Fin N) (Fin D) ℝ) :
    localCovMatrix X_tilde = (1 / (N : ℝ)) • (X_tildeᵀ * X_tilde) := rfl

@[simp, grind =]
lemma localCovMatrix_apply {N D : ℕ} (X_tilde : Matrix (Fin N) (Fin D) ℝ) (i j : Fin D) :
    localCovMatrix X_tilde i j = (1 / (N : ℝ)) * ∑ k : Fin N, X_tilde k i * X_tilde k j := by
  simp [localCovMatrix, Matrix.mul_apply]

/-- The local covariance matrix $\Sigma_{\vec{c},r}$ is symmetric. -/
@[simp]
lemma localCovMatrix_transpose {N D : ℕ} (X_tilde : Matrix (Fin N) (Fin D) ℝ) :
    (localCovMatrix X_tilde)ᵀ = localCovMatrix X_tilde := by
  simp [localCovMatrix, Matrix.transpose_smul, Matrix.transpose_mul]

/-- The local covariance matrix $\Sigma_{\vec{c},r}$ is Hermitian (symmetric over $\mathbb{R}$). -/
lemma localCovMatrix_isHermitian {N D : ℕ} (X_tilde : Matrix (Fin N) (Fin D) ℝ) :
    (localCovMatrix X_tilde).IsHermitian := by
  simp [Matrix.IsHermitian]

/-- The local covariance matrix $\Sigma_{\vec{c},r}$ is positive semidefinite (Appendix G.1). -/
theorem localCovMatrix_posSemidef {N D : ℕ} (X_tilde : Matrix (Fin N) (Fin D) ℝ) :
    (localCovMatrix X_tilde).PosSemidef := by
  rw [localCovMatrix_def]
  have h1 : (X_tildeᵀ * X_tilde).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self X_tilde
  exact h1.smul (by positivity)

/-- The Kronecker product $\vec{\xi} \otimes \vec{\eta} \in \mathbb{R}^{d \times d}$ of two
vectors $\vec{\xi}, \vec{\eta} \in \mathbb{R}^d$. -/
@[expose]
def kroneckerVec {d : ℕ} (ξ η : Fin d → ℝ) : Fin d × Fin d → ℝ :=
  fun p ↦ ξ p.1 * η p.2

lemma kroneckerVec_def {d : ℕ} (ξ η : Fin d → ℝ) :
    kroneckerVec ξ η = fun p ↦ ξ p.1 * η p.2 := rfl

@[simp, grind =]
lemma kroneckerVec_apply {d : ℕ} (ξ η : Fin d → ℝ) (p : Fin d × Fin d) :
    kroneckerVec ξ η p = ξ p.1 * η p.2 := rfl

@[simp, grind =]
lemma kroneckerVec_zero_left {d : ℕ} (η : Fin d → ℝ) :
    kroneckerVec (0 : Fin d → ℝ) η = 0 := by ext p; simp [kroneckerVec]

@[simp, grind =]
lemma kroneckerVec_zero_right {d : ℕ} (ξ : Fin d → ℝ) :
    kroneckerVec ξ (0 : Fin d → ℝ) = 0 := by ext p; simp [kroneckerVec]

@[simp]
lemma kroneckerVec_smul_left {d : ℕ} (c : ℝ) (ξ η : Fin d → ℝ) :
    kroneckerVec (c • ξ) η = c • kroneckerVec ξ η := by ext p; simp [kroneckerVec, mul_assoc]

@[simp]
lemma kroneckerVec_smul_right {d : ℕ} (c : ℝ) (ξ η : Fin d → ℝ) :
    kroneckerVec ξ (c • η) = c • kroneckerVec ξ η := by ext p; simp [kroneckerVec]; ring

/-- Dot product of two Kronecker products:
$(\vec{x}_1 \otimes \vec{x}_2) \cdot (\vec{y}_1 \otimes \vec{y}_2) =
(\vec{x}_1 \cdot \vec{y}_1)(\vec{x}_2 \cdot \vec{y}_2)$. -/
theorem kroneckerVec_dotProduct {d : ℕ} (x₁ x₂ y₁ y₂ : Fin d → ℝ) :
    kroneckerVec x₁ x₂ ⬝ᵥ kroneckerVec y₁ y₂ = (x₁ ⬝ᵥ y₁) * (x₂ ⬝ᵥ y₂) := by
  simp only [dotProduct, kroneckerVec_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- An orthogonal tangential/normal Stiefel frame $(L, M)$ in $\mathbb{R}^D$ (§5.1, line 497;
Appendix G.1, lines 825–827). -/
@[expose]
def IsOrthogonalFrame {D d m : ℕ} (L : Matrix (Fin D) (Fin d) ℝ)
    (M : Matrix (Fin D) (Fin m) ℝ) : Prop :=
  Lᵀ * L = 1 ∧ Mᵀ * M = 1 ∧ Lᵀ * M = 0 ∧ Mᵀ * L = 0

lemma isOrthogonalFrame_iff {D d m : ℕ} (L : Matrix (Fin D) (Fin d) ℝ)
    (M : Matrix (Fin D) (Fin m) ℝ) :
    IsOrthogonalFrame L M ↔ Lᵀ * L = 1 ∧ Mᵀ * M = 1 ∧ Lᵀ * M = 0 ∧ Mᵀ * L = 0 := Iff.rfl

/-- Canonical block embedding of the first $d$ and last $m$ coordinate axes in $\mathbb{R}^{d+m}$
forms an orthogonal tangential/normal Stiefel frame. -/
theorem isOrthogonalFrame_castAdd_natAdd (d m : ℕ) :
    IsOrthogonalFrame
      (Matrix.of fun (i : Fin (d + m)) (j : Fin d) ↦
        if i = Fin.castAdd m j then (1 : ℝ) else 0)
      (Matrix.of fun (i : Fin (d + m)) (k : Fin m) ↦
        if i = Fin.natAdd d k then (1 : ℝ) else 0) := by
  have hne : ∀ (j : Fin d) (k : Fin m), Fin.castAdd m j ≠ Fin.natAdd d k := fun j k h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext j₁ j₂; simp [Matrix.mul_apply, Matrix.one_apply, Function.swap, eq_comm]
  · ext k₁ k₂; simp [Matrix.mul_apply, Matrix.one_apply, Function.swap, eq_comm]
  · ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h : i = Fin.castAdd m j <;> simp [h, hne]
  · ext k j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h : i = Fin.natAdd d k <;> simp [h, Ne.symm (hne j k)]

/-- Euclidean column family of a matrix $A \in \mathbb{R}^{D \times d}$ in
`EuclideanSpace ℝ (Fin D)`. -/
@[expose]
def colFamilyEuclidean {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ) :
    Fin d → EuclideanSpace ℝ (Fin D) :=
  fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)

lemma colFamilyEuclidean_def {D d : ℕ} (A : Matrix (Fin D) (Fin d) ℝ) :
    colFamilyEuclidean A = fun j ↦ WithLp.toLp 2 (fun i ↦ A i j) := rfl

lemma inner_colFamilyEuclidean {D d₁ d₂ : ℕ} (A : Matrix (Fin D) (Fin d₁) ℝ)
    (B : Matrix (Fin D) (Fin d₂) ℝ) (j₁ : Fin d₁) (j₂ : Fin d₂) :
    @inner ℝ _ _ (colFamilyEuclidean A j₁) (colFamilyEuclidean B j₂) = (Aᵀ * B) j₁ j₂ := by
  simp only [colFamilyEuclidean, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Canonical bridge to `TauCeti.stiefel`: a matrix $L \in \mathbb{R}^{D \times d}$ satisfies
$L^\top L = I_d$ iff its column family lies in the Stiefel manifold
`TauCeti.stiefel (EuclideanSpace ℝ (Fin D)) d`. -/
theorem mem_stiefel_colFamilyEuclidean_iff {D d : ℕ} (L : Matrix (Fin D) (Fin d) ℝ) :
    colFamilyEuclidean L ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin D)) d ↔ Lᵀ * L = 1 := by
  rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite]
  constructor
  · intro h
    ext j₁ j₂
    rw [← inner_colFamilyEuclidean, h j₁ j₂, Matrix.one_apply]
  · intro h j₁ j₂
    rw [inner_colFamilyEuclidean, h, Matrix.one_apply]

/-- Canonical bridge identifying an orthogonal frame `(L, M)` with a joint orthonormal frame in
`TauCeti.stiefel (EuclideanSpace ℝ (Fin D)) (d + m)` (and `TauCeti.finiteOrthonormalFrame`). -/
theorem isOrthogonalFrame_iff_orthonormal_sumElim {D d m : ℕ}
    (L : Matrix (Fin D) (Fin d) ℝ) (M : Matrix (Fin D) (Fin m) ℝ) :
    IsOrthogonalFrame L M ↔
      (fun j : Fin (d + m) ↦
        Sum.elim (colFamilyEuclidean L) (colFamilyEuclidean M) (finSumFinEquiv.symm j)) ∈
        TauCeti.stiefel (EuclideanSpace ℝ (Fin D)) (d + m) := by
  rw [isOrthogonalFrame_iff, TauCeti.mem_stiefel_iff, orthonormal_iff_ite]
  have hne : ∀ (a : Fin d) (b : Fin m), Fin.castAdd m a ≠ Fin.natAdd d b := fun a b h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  constructor
  · rintro ⟨hLL, hMM, hLM, hML⟩ i j
    have heq : (if i = j then (1 : ℝ) else 0) =
        if finSumFinEquiv.symm i = finSumFinEquiv.symm j then (1 : ℝ) else 0 := by
      simp [finSumFinEquiv.symm.injective.eq_iff]
    rw [heq]
    rcases hi : finSumFinEquiv.symm i with a | a <;>
      rcases hj : finSumFinEquiv.symm j with b | b
    · simp only [Sum.elim_inl, inner_colFamilyEuclidean, hLL, Matrix.one_apply, Sum.inl.injEq]
    · simp only [Sum.elim_inl, Sum.elim_inr, inner_colFamilyEuclidean, hLM, Matrix.zero_apply,
        reduceCtorEq, ↓reduceIte]
    · simp only [Sum.elim_inr, Sum.elim_inl, inner_colFamilyEuclidean, hML, Matrix.zero_apply,
        reduceCtorEq, ↓reduceIte]
    · simp only [Sum.elim_inr, inner_colFamilyEuclidean, hMM, Matrix.one_apply, Sum.inr.injEq]
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext a b
      have hab := h (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))
      simpa [inner_colFamilyEuclidean, Matrix.one_apply, finSumFinEquiv.injective.eq_iff] using hab
    · ext a b
      have hab := h (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b))
      simpa [inner_colFamilyEuclidean, Matrix.one_apply, finSumFinEquiv.injective.eq_iff] using hab
    · ext a b
      have hab := h (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b))
      have hne' := hne a b
      simpa [inner_colFamilyEuclidean, hne'] using hab
    · ext a b
      have hab := h (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl b))
      have hne' := (hne b a).symm
      simpa [inner_colFamilyEuclidean, hne'] using hab

/-- Converting an `IsOrthogonalFrame` into `TauCeti.finiteOrthonormalFrame ℝ (d + m) D`. -/
@[expose]
def toFiniteOrthonormalFrame {D d m : ℕ} {L : Matrix (Fin D) (Fin d) ℝ}
    {M : Matrix (Fin D) (Fin m) ℝ} (hLM : IsOrthogonalFrame L M) :
    TauCeti.finiteOrthonormalFrame ℝ (d + m) D :=
  ⟨fun j i ↦ (Sum.elim (colFamilyEuclidean L) (colFamilyEuclidean M)
      (finSumFinEquiv.symm j)).ofLp i,
    by
      have hmem := (isOrthogonalFrame_iff_orthonormal_sumElim L M).mp hLM
      rw [TauCeti.mem_stiefel_iff] at hmem
      convert hmem using 2⟩

lemma coe_toFiniteOrthonormalFrame {D d m : ℕ} {L : Matrix (Fin D) (Fin d) ℝ}
    {M : Matrix (Fin D) (Fin m) ℝ} (hLM : IsOrthogonalFrame L M) :
    (toFiniteOrthonormalFrame hLM).1 =
      fun j i ↦ (Sum.elim (colFamilyEuclidean L) (colFamilyEuclidean M)
        (finSumFinEquiv.symm j)).ofLp i := rfl

/-! ### 2. Local Quadratic Approximations, Transition Maps, and Cross-Chart Transport -/

/-- Local quadratic parameterization
$f(\vec{\xi}) = \frac{1}{2} M K (\vec{\xi} \otimes \vec{\xi}) + L\vec{\xi} + \vec{c}$
(`eqn:quad_form_general_body`, `ex_article.tex` line 495; `eqn:quad_form_general`). -/
@[expose]
noncomputable def quadChartApprox {D d m : ℕ} (M : Matrix (Fin D) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin d × Fin d) ℝ) (L : Matrix (Fin D) (Fin d) ℝ)
    (c : Fin D → ℝ) (ξ : Fin d → ℝ) : Fin D → ℝ :=
  (1 / 2 : ℝ) • (M * K).mulVec (kroneckerVec ξ ξ) + L.mulVec ξ + c

lemma quadChartApprox_def {D d m : ℕ} (M : Matrix (Fin D) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin d × Fin d) ℝ) (L : Matrix (Fin D) (Fin d) ℝ)
    (c : Fin D → ℝ) (ξ : Fin d → ℝ) :
    quadChartApprox M K L c ξ =
      (1 / 2 : ℝ) • (M * K).mulVec (kroneckerVec ξ ξ) + L.mulVec ξ + c := rfl

@[simp, grind =]
lemma quadChartApprox_zero {D d m : ℕ} (M : Matrix (Fin D) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin d × Fin d) ℝ) (L : Matrix (Fin D) (Fin d) ℝ) (c : Fin D → ℝ) :
    quadChartApprox M K L c 0 = c := by simp [quadChartApprox]

/-- Normal-coordinate quadratic parameterization
$\vec{n}(\vec{\xi}) = \frac{1}{2} K_{\vec{c},r}(\vec{\xi} \otimes \vec{\xi}) +
\vec{a}_{\vec{c},r}$ (`eqn:quad_form_standard`, `ex_supplement.tex` line 837). -/
@[expose]
noncomputable def normalQuadApprox {d m : ℕ} (K : Matrix (Fin m) (Fin d × Fin d) ℝ)
    (a : Fin m → ℝ) (ξ : Fin d → ℝ) : Fin m → ℝ :=
  (1 / 2 : ℝ) • K.mulVec (kroneckerVec ξ ξ) + a

lemma normalQuadApprox_def {d m : ℕ} (K : Matrix (Fin m) (Fin d × Fin d) ℝ)
    (a : Fin m → ℝ) (ξ : Fin d → ℝ) :
    normalQuadApprox K a ξ = (1 / 2 : ℝ) • K.mulVec (kroneckerVec ξ ξ) + a := rfl

/-- Tangential projection recovers $\vec{\xi}$ from `quadChartApprox M K L c ξ` (§5.1). -/
@[simp]
theorem tangentialProj_quadChartApprox {D d m : ℕ} {L : Matrix (Fin D) (Fin d) ℝ}
    {M : Matrix (Fin D) (Fin m) ℝ} (hLM : IsOrthogonalFrame L M)
    (K : Matrix (Fin m) (Fin d × Fin d) ℝ) (c : Fin D → ℝ) (ξ : Fin d → ℝ) :
    Lᵀ.mulVec (quadChartApprox M K L c ξ - c) = ξ := by
  rcases hLM with ⟨hLL, _, hLM0, _⟩
  simp only [quadChartApprox, add_sub_cancel_right, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec]
  have h1 : Lᵀ * (M * K) = 0 := by rw [← Matrix.mul_assoc, hLM0, Matrix.zero_mul]
  rw [h1, hLL, Matrix.zero_mulVec, smul_zero, zero_add, Matrix.one_mulVec]

/-- Left-inverse property of tangential coordinate projection for `quadChartApprox`. -/
lemma leftInverse_tangentialProj_quadChartApprox {D d m : ℕ} {L : Matrix (Fin D) (Fin d) ℝ}
    {M : Matrix (Fin D) (Fin m) ℝ} (hLM : IsOrthogonalFrame L M)
    (K : Matrix (Fin m) (Fin d × Fin d) ℝ) (c : Fin D → ℝ) :
    Function.LeftInverse (fun x ↦ Lᵀ.mulVec (x - c)) (quadChartApprox M K L c) :=
  tangentialProj_quadChartApprox hLM K c

/-- Injectivity of the local quadratic parameterization `quadChartApprox M K L c`. -/
theorem quadChartApprox_injective {D d m : ℕ} {L : Matrix (Fin D) (Fin d) ℝ}
    {M : Matrix (Fin D) (Fin m) ℝ} (hLM : IsOrthogonalFrame L M)
    (K : Matrix (Fin m) (Fin d × Fin d) ℝ) (c : Fin D → ℝ) :
    Function.Injective (quadChartApprox M K L c) :=
  (leftInverse_tangentialProj_quadChartApprox hLM K c).injective

/-- Bijection of `quadChartApprox M K L c` onto its ambient image $\tilde{\mathcal{U}}$ (§5.1). -/
theorem quadChartApprox_bijective_range {D d m : ℕ} {L : Matrix (Fin D) (Fin d) ℝ}
    {M : Matrix (Fin D) (Fin m) ℝ} (hLM : IsOrthogonalFrame L M)
    (K : Matrix (Fin m) (Fin d × Fin d) ℝ) (c : Fin D → ℝ) :
    Function.Bijective (Set.rangeFactorization (quadChartApprox M K L c)) :=
  Set.rangeFactorization_bijective.mpr (quadChartApprox_injective hLM K c)

/-- Normal projection recovers $\frac{1}{2} K(\vec{\xi} \otimes \vec{\xi})$
(`eqn:quad_form_standard`). -/
@[simp]
theorem normalProj_quadChartApprox {D d m : ℕ} {L : Matrix (Fin D) (Fin d) ℝ}
    {M : Matrix (Fin D) (Fin m) ℝ} (hLM : IsOrthogonalFrame L M)
    (K : Matrix (Fin m) (Fin d × Fin d) ℝ) (c : Fin D → ℝ) (ξ : Fin d → ℝ) :
    Mᵀ.mulVec (quadChartApprox M K L c ξ - c) =
      (1 / 2 : ℝ) • K.mulVec (kroneckerVec ξ ξ) := by
  rcases hLM with ⟨_, hMM, _, hML0⟩
  simp only [quadChartApprox, add_sub_cancel_right, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec]
  have h1 : Mᵀ * (M * K) = K := by rw [← Matrix.mul_assoc, hMM, Matrix.one_mul]
  rw [h1, hML0, Matrix.zero_mulVec, add_zero]

private lemma kroneckerVec_add_left {d : ℕ} (ξ₁ ξ₂ η : Fin d → ℝ) :
    kroneckerVec (ξ₁ + ξ₂) η = kroneckerVec ξ₁ η + kroneckerVec ξ₂ η := by
  ext p; simp [kroneckerVec, add_mul]

private lemma kroneckerVec_add_right {d : ℕ} (ξ η₁ η₂ : Fin d → ℝ) :
    kroneckerVec ξ (η₁ + η₂) = kroneckerVec ξ η₁ + kroneckerVec ξ η₂ := by
  ext p; simp [kroneckerVec, mul_add]

/-- Explicit continuous linear differential $[D\tilde{\varphi}^{-1}]_{\vec{\xi}}$ of
`quadChartApprox M K L c` at $\vec{\xi} \in \mathbb{R}^d$, sending $\vec{\tau}$ to
$\frac{1}{2} M K(\vec{\xi} \otimes \vec{\tau} + \vec{\tau} \otimes \vec{\xi}) + L\vec{\tau}$
(§5.2.4, `ex_article.tex` lines 644–650). -/
@[expose]
noncomputable def quadChartApproxFDeriv {D d m : ℕ} (M : Matrix (Fin D) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin d × Fin d) ℝ) (L : Matrix (Fin D) (Fin d) ℝ)
    (ξ : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin D → ℝ) :=
  let dlin : (Fin d → ℝ) →ₗ[ℝ] (Fin D → ℝ) :=
    { toFun := fun τ ↦
        (1 / 2 : ℝ) • (M * K).mulVec (kroneckerVec ξ τ + kroneckerVec τ ξ) + L.mulVec τ
      map_add' := fun τ₁ τ₂ ↦ by
        simp only [kroneckerVec_add_left, kroneckerVec_add_right, Matrix.mulVec_add, smul_add]
        abel
      map_smul' := fun r τ ↦ by
        simp only [kroneckerVec_smul_left, kroneckerVec_smul_right, Matrix.mulVec_smul,
          Matrix.mulVec_add, smul_add, RingHom.id_apply, smul_comm (1 / 2 : ℝ) r] }
  dlin.toContinuousLinearMap

lemma quadChartApproxFDeriv_apply {D d m : ℕ} (M : Matrix (Fin D) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin d × Fin d) ℝ) (L : Matrix (Fin D) (Fin d) ℝ)
    (ξ τ : Fin d → ℝ) :
    quadChartApproxFDeriv M K L ξ τ =
      (1 / 2 : ℝ) • (M * K).mulVec (kroneckerVec ξ τ + kroneckerVec τ ξ) + L.mulVec τ := rfl

/-- Exact Fréchet derivative of `quadChartApprox M K L c` at every point $\vec{\xi} \in
\mathbb{R}^d$. -/
theorem hasFDerivAt_quadChartApprox {D d m : ℕ} (M : Matrix (Fin D) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin d × Fin d) ℝ) (L : Matrix (Fin D) (Fin d) ℝ)
    (ξ : Fin d → ℝ) (c_pt : Fin D → ℝ) :
    HasFDerivAt (quadChartApprox M K L c_pt) (quadChartApproxFDeriv M K L ξ) ξ := by
  let bilin : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] (Fin D → ℝ) :=
    ({ toFun := fun u ↦
        ({ toFun := fun v ↦ (1 / 2 : ℝ) • (M * K).mulVec (kroneckerVec u v)
           map_add' := fun v₁ v₂ ↦ by
             simp only [kroneckerVec_add_right, Matrix.mulVec_add, smul_add]
           map_smul' := fun r v ↦ by
             simp only [kroneckerVec_smul_right, Matrix.mulVec_smul, RingHom.id_apply,
               smul_comm (1 / 2 : ℝ) r] } :
          (Fin d → ℝ) →ₗ[ℝ] (Fin D → ℝ)).toContinuousLinearMap
       map_add' := fun u₁ u₂ ↦ by
         ext v
         simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
           AddHom.coe_mk, kroneckerVec_add_left, Matrix.mulVec_add, smul_add]
       map_smul' := fun r u ↦ by
         ext v
         simp only [smul_apply,
           LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
           kroneckerVec_smul_left, Matrix.mulVec_smul, RingHom.id_apply,
           smul_comm (1 / 2 : ℝ) r] } :
      (Fin d → ℝ) →ₗ[ℝ] ((Fin d → ℝ) →L[ℝ] (Fin D → ℝ))).toContinuousLinearMap
  have hq : HasFDerivAt (fun x ↦ bilin x x)
      (bilin.precompR (Fin d → ℝ) ξ (ContinuousLinearMap.id ℝ (Fin d → ℝ)) +
        bilin.precompL (Fin d → ℝ) (ContinuousLinearMap.id ℝ (Fin d → ℝ)) ξ) ξ :=
    bilin.hasFDerivAt_of_bilinear (hasFDerivAt_id ξ) (hasFDerivAt_id ξ)
  have hL : HasFDerivAt (fun x ↦ L.mulVec x + c_pt)
      L.mulVecLin.toContinuousLinearMap ξ :=
    L.mulVecLin.toContinuousLinearMap.hasFDerivAt.add_const c_pt
  have hsum := hq.add hL
  have hfun : ((fun x ↦ bilin x x) + fun x ↦ L.mulVec x + c_pt) =
      quadChartApprox M K L c_pt := by
    ext x i
    simp [bilin, quadChartApprox, add_assoc]
  have hfderiv :
      bilin.precompR (Fin d → ℝ) ξ (ContinuousLinearMap.id ℝ (Fin d → ℝ)) +
          bilin.precompL (Fin d → ℝ) (ContinuousLinearMap.id ℝ (Fin d → ℝ)) ξ +
          L.mulVecLin.toContinuousLinearMap =
        quadChartApproxFDeriv M K L ξ := by
    ext τ
    simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mulVecLin_apply, bilin, quadChartApproxFDeriv_apply,
      Matrix.mulVec_add, smul_add]
    abel
  rw [hfun, hfderiv] at hsum
  exact hsum

/-- Cross-chart approximate vector transport (§5.2.4, `ex_article.tex` line 644):
$\vec{\tau} \mapsto [D\tilde{\varphi}_\beta^{-1}(\vec{\xi}')]^{-1}
[D\tilde{\varphi}_\alpha^{-1}(\vec{\xi})](\vec{\tau})$, where the inverse differential
on $\mathbb{R}^D$ is represented by a left inverse `Dφβ_inv`. -/
@[expose]
noncomputable def approxCrossChartVectorTransport {D d m : ℕ}
    (M_α : Matrix (Fin D) (Fin m) ℝ) (K_α : Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L_α : Matrix (Fin D) (Fin d) ℝ) (ξ : Fin d → ℝ)
    (Dφβ_inv : (Fin D → ℝ) →L[ℝ] (Fin d → ℝ)) (τ : Fin d → ℝ) : Fin d → ℝ :=
  Dφβ_inv (quadChartApproxFDeriv M_α K_α L_α ξ τ)

lemma approxCrossChartVectorTransport_def {D d m : ℕ}
    (M_α : Matrix (Fin D) (Fin m) ℝ) (K_α : Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L_α : Matrix (Fin D) (Fin d) ℝ) (ξ : Fin d → ℝ)
    (Dφβ_inv : (Fin D → ℝ) →L[ℝ] (Fin d → ℝ)) (τ : Fin d → ℝ) :
    approxCrossChartVectorTransport M_α K_α L_α ξ Dφβ_inv τ =
      Dφβ_inv (quadChartApproxFDeriv M_α K_α L_α ξ τ) := rfl

/-- When transporting within the same chart with exact left inverse $L_\alpha^\top$ (or inverse
differential), cross-chart transport reduces to the identity when $\vec{\xi} = \vec{0}$ or
whenever `Dφβ_inv` is left-inverse to `quadChartApproxFDeriv`. -/
lemma approxCrossChartVectorTransport_self {D d m : ℕ}
    (M : Matrix (Fin D) (Fin m) ℝ) (K : Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L : Matrix (Fin D) (Fin d) ℝ) (ξ : Fin d → ℝ)
    (Dφ_inv : (Fin D → ℝ) →L[ℝ] (Fin d → ℝ))
    (hinv : ∀ v : Fin d → ℝ, Dφ_inv (quadChartApproxFDeriv M K L ξ v) = v)
    (τ : Fin d → ℝ) :
    approxCrossChartVectorTransport M K L ξ Dφ_inv τ = τ :=
  hinv τ

/-- The approximate transition map $\tilde{\psi}_{\alpha\beta} : \mathcal{V}_\alpha \to
\mathcal{V}_\beta$ between two approximate charts (§5.1, lines 526–531). -/
@[expose]
noncomputable def approxTransitionMap {D d m : ℕ} (M_α : Matrix (Fin D) (Fin m) ℝ)
    (K_α : Matrix (Fin m) (Fin d × Fin d) ℝ) (L_α : Matrix (Fin D) (Fin d) ℝ)
    (c_α : Fin D → ℝ) (L_β : Matrix (Fin D) (Fin d) ℝ) (c_β : Fin D → ℝ)
    (ξ : Fin d → ℝ) : Fin d → ℝ :=
  L_βᵀ.mulVec (quadChartApprox M_α K_α L_α c_α ξ - c_β)

lemma approxTransitionMap_def {D d m : ℕ} (M_α : Matrix (Fin D) (Fin m) ℝ)
    (K_α : Matrix (Fin m) (Fin d × Fin d) ℝ) (L_α : Matrix (Fin D) (Fin d) ℝ)
    (c_α : Fin D → ℝ) (L_β : Matrix (Fin D) (Fin d) ℝ) (c_β : Fin D → ℝ)
    (ξ : Fin d → ℝ) :
    approxTransitionMap M_α K_α L_α c_α L_β c_β ξ =
      L_βᵀ.mulVec (quadChartApprox M_α K_α L_α c_α ξ - c_β) := rfl

/-- Explicit expansion of `approxTransitionMap` matching line 529 of `ex_article.tex`. -/
theorem approxTransitionMap_eq {D d m : ℕ} (M_α : Matrix (Fin D) (Fin m) ℝ)
    (K_α : Matrix (Fin m) (Fin d × Fin d) ℝ) (L_α : Matrix (Fin D) (Fin d) ℝ)
    (c_α : Fin D → ℝ) (L_β : Matrix (Fin D) (Fin d) ℝ) (c_β : Fin D → ℝ)
    (ξ : Fin d → ℝ) :
    approxTransitionMap M_α K_α L_α c_α L_β c_β ξ =
      L_βᵀ.mulVec
        ((1 / 2 : ℝ) • (M_α * K_α).mulVec (kroneckerVec ξ ξ) + L_α.mulVec ξ + c_α - c_β) := rfl

/-- The self-transition map $\tilde{\psi}_{\alpha\alpha}$ on an orthogonal frame is the identity. -/
@[simp]
theorem approxTransitionMap_self {D d m : ℕ} {L_α : Matrix (Fin D) (Fin d) ℝ}
    {M_α : Matrix (Fin D) (Fin m) ℝ} (hLM : IsOrthogonalFrame L_α M_α)
    (K_α : Matrix (Fin m) (Fin d × Fin d) ℝ) (c_α : Fin D → ℝ) (ξ : Fin d → ℝ) :
    approxTransitionMap M_α K_α L_α c_α L_α c_α ξ = ξ :=
  tangentialProj_quadChartApprox hLM K_α c_α ξ

/-! ### 3. Injectivity of Naïve Transition Maps — Claim 6 -/

/-- The graph map $\overline{F} : X \to X \times Y$ defined by $\overline{F}(x) = (x, F(x))$
(Appendix G.2, `ex_supplement.tex` line 846). -/
@[expose]
def graphMap {X Y : Type*} (F : X → Y) (x : X) : X × Y := (x, F x)

lemma graphMap_def {X Y : Type*} (F : X → Y) (x : X) : graphMap F x = (x, F x) := rfl

@[simp, grind =]
lemma graphMap_fst {X Y : Type*} (F : X → Y) (x : X) : (graphMap F x).1 = x := rfl

@[simp, grind =]
lemma graphMap_snd {X Y : Type*} (F : X → Y) (x : X) : (graphMap F x).2 = F x := rfl

/-- The graph map $\overline{F} : x \mapsto (x, F(x))$ is always injective. -/
theorem graphMap_injective {X Y : Type*} (F : X → Y) : Function.Injective (graphMap F) := by
  intro a b h; exact congrArg Prod.fst h

section AffineProjectionAndAngles

open scoped InnerProductSpace

/-- Orthogonal projection of `x : H` onto a nonempty affine subspace `𝒱 : AffineSubspace ℝ H`. -/
@[expose]
noncomputable def affineOrthProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (𝒱 : AffineSubspace ℝ H)
    (h𝒱 : (𝒱 : Set H).Nonempty) (x : H) : H :=
  h𝒱.some + 𝒱.direction.starProjection (x - h𝒱.some)

private lemma coe_orthProj_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (𝒱 : AffineSubspace ℝ H)
    {h𝒱 : (𝒱 : Set H).Nonempty} (x y : H) :
    affineOrthProj 𝒱 h𝒱 x - affineOrthProj 𝒱 h𝒱 y =
      𝒱.direction.starProjection (x - y) := by
  simp only [affineOrthProj, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]

private lemma coe_orthProj_eq_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {𝒱 : AffineSubspace ℝ H}
    {h𝒱 : (𝒱 : Set H).Nonempty} {c : H} (hc : c ∈ 𝒱) (x : H) :
    affineOrthProj 𝒱 h𝒱 x = c + 𝒱.direction.starProjection (x - c) := by
  have hmem : c - h𝒱.some ∈ 𝒱.direction :=
    AffineSubspace.vsub_mem_direction hc h𝒱.some_mem
  have hproj : 𝒱.direction.starProjection (c - h𝒱.some) = c - h𝒱.some :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have hsplit : x - h𝒱.some = (c - h𝒱.some) + (x - c) := by abel
  simp only [affineOrthProj, hsplit, map_add, hproj]
  abel

/-- Principal-angle lower bound on orthogonal projection between equal-dimension subspaces:
$\cos(\theta_{\max}(U, V)) \|v\| \le \|P_V v\|$ for all $v \in U$. -/
theorem cos_maxPrincipalAngle_mul_norm_le_starProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (U V : Submodule ℝ H) (hdim : Module.finrank ℝ U = Module.finrank ℝ V)
    {v : H} (hv : v ∈ U) :
    Real.cos (U.maxPrincipalAngle V) * ‖v‖ ≤ ‖V.starProjection v‖ := by
  set θ := U.maxPrincipalAngle V
  have hθ_nonneg : 0 ≤ θ := U.maxPrincipalAngle_nonneg V
  have hθ_le : θ ≤ Real.pi / 2 := U.maxPrincipalAngle_le_pi_div_two V
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
  have hgap_eq : U.directedProjectionGap V = Real.sin θ := by
    dsimp only [θ]
    rw [U.sin_maxPrincipalAngle V,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq U V hdim]
  have hperp : ‖Vᗮ.starProjection v‖ ≤ Real.sin θ * ‖v‖ := by
    rw [← hgap_eq]
    exact (U.directedProjectionGap_le_iff V (U.directedProjectionGap_nonneg V)).1 le_rfl v hv
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection v V
  have hperp_sq : ‖Vᗮ.starProjection v‖ ^ 2 ≤ (Real.sin θ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hperp 2
  have hsq : (Real.cos θ * ‖v‖) ^ 2 ≤ ‖V.starProjection v‖ ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg ‖v‖]
  exact (sq_le_sq₀ (mul_nonneg hcos_nonneg (norm_nonneg _)) (norm_nonneg _)).mp hsq

/-- Principal-angle upper bound on orthogonal projection from the orthogonal complement between
equal-dimension subspaces:
$\|P_V w\| \le \sin(\theta_{\max}(U, V)) \|w\|$ for all $w \in U^\perp$. -/
theorem norm_starProjection_le_sin_maxPrincipalAngle {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (U V : Submodule ℝ H) (hdim : Module.finrank ℝ U = Module.finrank ℝ V)
    {w : H} (hw : w ∈ Uᗮ) :
    ‖V.starProjection w‖ ≤ Real.sin (U.maxPrincipalAngle V) * ‖w‖ := by
  have hgap : Uᗮ.directedProjectionGap Vᗮ = Real.sin (U.maxPrincipalAngle V) := by
    rw [Submodule.directedProjectionGap_orthogonal,
      Submodule.directedProjectionGap_comm_of_finrank_eq V U hdim.symm,
      ← Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq U V hdim,
      ← U.sin_maxPrincipalAngle V]
  have hle := (Uᗮ.directedProjectionGap_le_iff Vᗮ
    (Uᗮ.directedProjectionGap_nonneg Vᗮ)).1 le_rfl w hw
  have hproj : Vᗮᗮ.starProjection w = V.starProjection w := by simp
  rwa [hproj, hgap] at hle

/-- The column subspace `LinearMap.range L.toEuclideanLin` of an orthonormal $D \times r$ matrix
$L$ ($L^\top L = I_r$) has dimension $r$. -/
theorem finrank_range_toEuclideanLin {D r : ℕ} (L : Matrix (Fin D) (Fin r) ℝ) (hL : Lᵀ * L = 1) :
    Module.finrank ℝ (LinearMap.range L.toEuclideanLin) = r := by
  have hL_orth : L.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hL
  have hinj : Function.Injective L.toEuclideanLin := hL_orth.toLinearIsometry.injective
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]

/-- Columns of the normal frame $M_\alpha$ map into `(LinearMap.range L_α.toEuclideanLin)ᗮ`. -/
theorem toEuclideanLin_mem_orthogonal {D d m : ℕ} {L_α : Matrix (Fin D) (Fin d) ℝ}
    {M_α : Matrix (Fin D) (Fin m) ℝ} (hLM : IsOrthogonalFrame L_α M_α)
    (w : EuclideanSpace ℝ (Fin m)) :
    M_α.toEuclideanLin w ∈ (LinearMap.range L_α.toEuclideanLin)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨u, rfl⟩
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul 2 2 2, hLM.2.2.1, map_zero, LinearMap.zero_apply, inner_zero_right]

private lemma starProjection_range_toEuclideanLin_eq {D r : ℕ} {L : Matrix (Fin D) (Fin r) ℝ}
    (hL : L.IsOrthonormalCols) (x : EuclideanSpace ℝ (Fin D)) :
    (LinearMap.range L.toEuclideanLin).starProjection x =
      L.toEuclideanLin (Lᵀ.toEuclideanLin x) := by
  have hp := ContinuousLinearMap.ext_iff.mp hL.toEuclideanLin_mul_transpose_eq_starProjection x
  change (L * Lᵀ).toEuclideanLin x = _ at hp
  rw [← hp, show (L * Lᵀ).toEuclideanLin =
      L.toEuclideanLin ∘ₗ Lᵀ.toEuclideanLin from Matrix.toLpLin_mul 2 2 2 L Lᵀ,
    LinearMap.comp_apply]

/-- Matrix principal-angle lower bound:
$\cos\theta_{\max}(L_\alpha, L_\beta)\,\|v\|_2 \le \|L_\beta^\top L_\alpha v\|_2$. -/
theorem cos_maxPrincipalAngle_mul_norm_le_transpose_mul {D d : ℕ}
    {L_α L_β : Matrix (Fin D) (Fin d) ℝ} (hLα : L_αᵀ * L_α = 1) (hLβ : L_βᵀ * L_β = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    Real.cos ((LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range L_β.toEuclideanLin)) * ‖v‖ ≤
      ‖WithLp.toLp 2 ((L_βᵀ * L_α).mulVec v.ofLp)‖ := by
  have hLα_orth : L_α.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hLα
  have hLβ_orth : L_β.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hLβ
  have hdim : Module.finrank ℝ (LinearMap.range L_α.toEuclideanLin) =
      Module.finrank ℝ (LinearMap.range L_β.toEuclideanLin) := by
    rw [finrank_range_toEuclideanLin L_α hLα, finrank_range_toEuclideanLin L_β hLβ]
  have hle := cos_maxPrincipalAngle_mul_norm_le_starProjection
    (LinearMap.range L_α.toEuclideanLin) (LinearMap.range L_β.toEuclideanLin) hdim
    (LinearMap.mem_range_self L_α.toEuclideanLin v)
  rw [hLα_orth.norm_toEuclideanLin, starProjection_range_toEuclideanLin_eq hLβ_orth,
    hLβ_orth.norm_toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2,
    Matrix.toLpLin_apply] at hle
  exact hle

/-- Matrix principal-angle upper bound:
$\|L_\beta^\top M_\alpha w\|_2 \le \sin\theta_{\max}(L_\alpha, L_\beta)\,\|w\|_2$. -/
theorem norm_transpose_mul_le_sin_maxPrincipalAngle {D d m : ℕ}
    {L_α : Matrix (Fin D) (Fin d) ℝ} {M_α : Matrix (Fin D) (Fin m) ℝ}
    {L_β : Matrix (Fin D) (Fin d) ℝ} (hLM : IsOrthogonalFrame L_α M_α) (hLβ : L_βᵀ * L_β = 1)
    (w : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 ((L_βᵀ * M_α).mulVec w.ofLp)‖ ≤
      Real.sin ((LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range L_β.toEuclideanLin)) * ‖w‖ := by
  have hMα_orth : M_α.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hLM.2.1
  have hLβ_orth : L_β.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hLβ
  have hdim : Module.finrank ℝ (LinearMap.range L_α.toEuclideanLin) =
      Module.finrank ℝ (LinearMap.range L_β.toEuclideanLin) := by
    rw [finrank_range_toEuclideanLin L_α hLM.1, finrank_range_toEuclideanLin L_β hLβ]
  have hle := norm_starProjection_le_sin_maxPrincipalAngle
    (LinearMap.range L_α.toEuclideanLin) (LinearMap.range L_β.toEuclideanLin) hdim
    (toEuclideanLin_mem_orthogonal hLM w)
  rw [hMα_orth.norm_toEuclideanLin, starProjection_range_toEuclideanLin_eq hLβ_orth,
    hLβ_orth.norm_toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2,
    Matrix.toLpLin_apply] at hle
  exact hle

/-- **Claim 6 (`\label{clm:lipschitz}`, `ex_supplement.tex` lines 847–860, general affine
principal-angle form)**: if $F : \mathcal{V} \to \mathcal{V}^\perp$ is $K$-Lipschitz on
$S \subseteq \mathcal{V}$ and $K\sin\theta_{\max}(\mathcal{V}, \mathcal{V}') <
\cos\theta_{\max}(\mathcal{V}, \mathcal{V}')$, then $\psi' \circ \overline{F}$ is injective on
$S$, where $\psi'$ is `affineOrthProj 𝒱'`. -/
theorem injOn_affineProj_comp_graphMap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (𝒱 𝒱' : AffineSubspace ℝ H) [Nonempty ↥𝒱] [Nonempty ↥𝒱']
    (hdim : Module.finrank ℝ 𝒱.direction = Module.finrank ℝ 𝒱'.direction)
    (F : ↥𝒱 → ↥𝒱.directionᗮ) {S : Set ↥𝒱} {K : ℝ}
    (hF : ∀ a ∈ S, ∀ b ∈ S, ‖F a - F b‖ ≤ K * ‖a -ᵥ b‖)
    (hK : K * Real.sin (𝒱.direction.maxPrincipalAngle 𝒱'.direction) <
      Real.cos (𝒱.direction.maxPrincipalAngle 𝒱'.direction)) :
    Set.InjOn
      (fun a : ↥𝒱 ↦
        affineOrthProj 𝒱' (Set.nonempty_coe_sort.mp inferInstance)
          ((fun p : ↥𝒱 × ↥𝒱.directionᗮ ↦ (p.1 : H) + (p.2 : H)) (graphMap F a)))
      S := by
  intro a ha b hb hab
  dsimp only [graphMap] at hab
  have hsub :
      affineOrthProj 𝒱' (Set.nonempty_coe_sort.mp inferInstance) ((a : H) + (F a : H)) -
        affineOrthProj 𝒱' (Set.nonempty_coe_sort.mp inferInstance) ((b : H) + (F b : H)) = 0 :=
    sub_eq_zero.mpr hab
  rw [coe_orthProj_sub] at hsub
  have hlin : 𝒱'.direction.starProjection ((a : H) - (b : H)) =
      𝒱'.direction.starProjection ((F b : H) - (F a : H)) := by
    have hsplit : ((a : H) + (F a : H)) - ((b : H) + (F b : H)) =
        ((a : H) - (b : H)) - ((F b : H) - (F a : H)) := by abel
    rw [hsplit, map_sub, sub_eq_zero] at hsub
    exact hsub
  set θ := 𝒱.direction.maxPrincipalAngle 𝒱'.direction
  have hθ_nonneg : 0 ≤ θ := 𝒱.direction.maxPrincipalAngle_nonneg 𝒱'.direction
  have hθ_le : θ ≤ Real.pi / 2 := 𝒱.direction.maxPrincipalAngle_le_pi_div_two 𝒱'.direction
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg (by linarith [Real.pi_pos])
  have hab_mem : (a : H) - (b : H) ∈ 𝒱.direction := (a -ᵥ b).2
  have hF_mem : (F b : H) - (F a : H) ∈ 𝒱.directionᗮ :=
    𝒱.directionᗮ.sub_mem (F b).2 (F a).2
  have hcos_le := cos_maxPrincipalAngle_mul_norm_le_starProjection
    𝒱.direction 𝒱'.direction hdim hab_mem
  have hsin_le := norm_starProjection_le_sin_maxPrincipalAngle
    𝒱.direction 𝒱'.direction hdim hF_mem
  have hnorm_vsub : ‖a -ᵥ b‖ = ‖(a : H) - (b : H)‖ := rfl
  have h_norm : Real.cos θ * ‖(a : H) - (b : H)‖ ≤ (K * Real.sin θ) * ‖(a : H) - (b : H)‖ := by
    calc Real.cos θ * ‖(a : H) - (b : H)‖
      _ ≤ ‖𝒱'.direction.starProjection ((a : H) - (b : H))‖ := hcos_le
      _ = ‖𝒱'.direction.starProjection ((F b : H) - (F a : H))‖ := by rw [hlin]
      _ ≤ Real.sin θ * ‖(F b : H) - (F a : H)‖ := hsin_le
      _ = Real.sin θ * ‖F a - F b‖ := by
          rw [← Submodule.coe_sub]
          exact congrArg (Real.sin θ * ·) (norm_sub_rev (F b) (F a))
      _ ≤ Real.sin θ * (K * ‖a -ᵥ b‖) := mul_le_mul_of_nonneg_left (hF a ha b hb) hsin
      _ = (K * Real.sin θ) * ‖(a : H) - (b : H)‖ := by rw [hnorm_vsub]; ring
  by_contra hne
  have hcoe_ne : (a : H) ≠ (b : H) := fun h ↦ hne (Subtype.ext h)
  have hpos : 0 < ‖(a : H) - (b : H)‖ := norm_sub_pos_iff.mpr hcoe_ne
  exact not_lt_of_ge h_norm (mul_lt_mul_of_pos_right hK hpos)

private lemma sin_pos_and_mul_sin_lt_cos_of_lt_tan {θ K : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) (hK : K < Real.tan (Real.pi / 2 - θ)) :
    0 < Real.sin θ ∧ K * Real.sin θ < Real.cos θ := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have htan : Real.tan (Real.pi / 2 - θ) = Real.cos θ / Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [htan, lt_div_iff₀ hsin_pos] at hK
  exact ⟨hsin_pos, hK⟩

/-- **Claim 6 (`\label{clm:lipschitz}`, global affine form with $K < \tan(\pi / 2 - \theta)$ for
$\theta = \theta_{\max}(\mathcal{V}, \mathcal{V}') \in (0, \pi / 2)$)**. -/
theorem injective_affineProj_comp_graphMap_of_lt_tan {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (𝒱 𝒱' : AffineSubspace ℝ H) [Nonempty ↥𝒱] [Nonempty ↥𝒱']
    (hdim : Module.finrank ℝ 𝒱.direction = Module.finrank ℝ 𝒱'.direction)
    (F : ↥𝒱 → ↥𝒱.directionᗮ) {K : ℝ}
    (hθ : 𝒱.direction.maxPrincipalAngle 𝒱'.direction ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hF : ∀ a b : ↥𝒱, ‖F a - F b‖ ≤ K * ‖a -ᵥ b‖)
    (hK : K < Real.tan (Real.pi / 2 - 𝒱.direction.maxPrincipalAngle 𝒱'.direction)) :
    Function.Injective
      (fun a : ↥𝒱 ↦
        affineOrthProj 𝒱' (Set.nonempty_coe_sort.mp inferInstance)
          ((fun p : ↥𝒱 × ↥𝒱.directionᗮ ↦ (p.1 : H) + (p.2 : H)) (graphMap F a))) := by
  obtain ⟨_, hK'⟩ := sin_pos_and_mul_sin_lt_cos_of_lt_tan hθ hK
  have hinj :=
    injOn_affineProj_comp_graphMap 𝒱 𝒱' hdim F (S := Set.univ) (fun a _ b _ ↦ hF a b) hK'
  exact fun a b hab ↦ hinj (Set.mem_univ a) (Set.mem_univ b) hab

/-- Specialization of **Claim 6 (`\label{clm:lipschitz}`)** to `approxTransitionMap` on
$S \subseteq \mathbb{R}^d$ in Euclidean $\ell^2$ norm under
$K\sin\theta_{\max}(L_\alpha, L_\beta) < \cos\theta_{\max}(L_\alpha, L_\beta)$, proved directly
by reducing to `injOn_affineProj_comp_graphMap`. -/
theorem injOn_approxTransitionMap {D d m : ℕ}
    (M_α : Matrix (Fin D) (Fin m) ℝ) (K_α : Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L_α : Matrix (Fin D) (Fin d) ℝ) (c_α : Fin D → ℝ)
    (L_β : Matrix (Fin D) (Fin d) ℝ) (c_β : Fin D → ℝ)
    (hLM : IsOrthogonalFrame L_α M_α) (hLβ : L_βᵀ * L_β = 1)
    {S : Set (Fin d → ℝ)} {K : ℝ}
    (hLip : ∀ a ∈ S, ∀ b ∈ S,
      ‖WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec a a)) -
        WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec b b))‖ ≤
        K * ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖)
    (hK : K * Real.sin
        ((LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
          (LinearMap.range L_β.toEuclideanLin)) <
      Real.cos
        ((LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
          (LinearMap.range L_β.toEuclideanLin))) :
    Set.InjOn (approxTransitionMap M_α K_α L_α c_α L_β c_β) S := by
  have hLα_orth : L_α.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hLM.1
  have hMα_orth : M_α.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hLM.2.1
  have hLβ_orth : L_β.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hLβ
  let cα₂ : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 c_α
  let cβ₂ : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 c_β
  let 𝒱 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D)) :=
    AffineSubspace.mk' cα₂ (LinearMap.range L_α.toEuclideanLin)
  let 𝒱' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D)) :=
    AffineSubspace.mk' cβ₂ (LinearMap.range L_β.toEuclideanLin)
  have hdim : Module.finrank ℝ 𝒱.direction = Module.finrank ℝ 𝒱'.direction := by
    dsimp only [𝒱, 𝒱']
    rw [AffineSubspace.direction_mk', AffineSubspace.direction_mk',
      finrank_range_toEuclideanLin L_α hLM.1, finrank_range_toEuclideanLin L_β hLβ]
  let coord : (Fin d → ℝ) → ↥𝒱 := fun ξ ↦
    ⟨cα₂ + L_α.toEuclideanLin (WithLp.toLp 2 ξ), by
      refine AffineSubspace.mem_mk'.mpr ?_
      rw [vsub_eq_sub, add_sub_cancel_left]
      exact ⟨WithLp.toLp 2 ξ, rfl⟩⟩
  have hcoord_inj : Function.Injective coord := by
    intro a b hab
    have h1 : L_α.toEuclideanLin (WithLp.toLp 2 a) = L_α.toEuclideanLin (WithLp.toLp 2 b) :=
      add_left_cancel (congrArg Subtype.val hab)
    exact congrArg WithLp.ofLp (hLα_orth.toLinearIsometry.injective h1)
  have hcoord_norm : ∀ a b : Fin d → ℝ,
      ‖coord a -ᵥ coord b‖ = ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ := fun a b ↦ by
    have hsub : ((coord a -ᵥ coord b : ↥𝒱.direction) : EuclideanSpace ℝ (Fin D)) =
        L_α.toEuclideanLin (WithLp.toLp 2 a - WithLp.toLp 2 b) := by
      change (coord a : EuclideanSpace ℝ (Fin D)) - (coord b : EuclideanSpace ℝ (Fin D)) = _
      rw [map_sub]
      simp only [coord]
      abel
    change ‖((coord a -ᵥ coord b : ↥𝒱.direction) : EuclideanSpace ℝ (Fin D))‖ = _
    rw [hsub, hLα_orth.norm_toEuclideanLin]
  let tang : ↥𝒱 → Fin d → ℝ := fun x ↦ L_αᵀ.mulVec (x.1 - cα₂).ofLp
  have htang_coord : ∀ ξ : Fin d → ℝ, tang (coord ξ) = ξ := fun ξ ↦ by
    simp only [tang, coord, add_sub_cancel_left, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, hLM.1, Matrix.one_mulVec]
  let F : ↥𝒱 → ↥𝒱.directionᗮ := fun x ↦
    ⟨M_α.toEuclideanLin
        (WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec (tang x) (tang x)))), by
      rw [AffineSubspace.direction_mk']
      exact toEuclideanLin_mem_orthogonal hLM _⟩
  let S_𝒱 : Set ↥𝒱 := coord '' S
  have hF_lip : ∀ x ∈ S_𝒱, ∀ y ∈ S_𝒱, ‖F x - F y‖ ≤ K * ‖x -ᵥ y‖ := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hF_norm : ‖F (coord a) - F (coord b)‖ =
        ‖WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec a a)) -
          WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec b b))‖ := by
      have hval : ((F (coord a) - F (coord b) : ↥𝒱.directionᗮ) : EuclideanSpace ℝ (Fin D)) =
          M_α.toEuclideanLin
            (WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec a a)) -
              WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec b b))) := by
        change (F (coord a) : EuclideanSpace ℝ (Fin D)) -
            (F (coord b) : EuclideanSpace ℝ (Fin D)) = _
        rw [map_sub]
        simp only [F, htang_coord]
      change ‖((F (coord a) - F (coord b) : ↥𝒱.directionᗮ) : EuclideanSpace ℝ (Fin D))‖ = _
      rw [hval, hMα_orth.norm_toEuclideanLin]
    rw [hF_norm, hcoord_norm a b]
    exact hLip a ha b hb
  have hK' : K * Real.sin (𝒱.direction.maxPrincipalAngle 𝒱'.direction) <
      Real.cos (𝒱.direction.maxPrincipalAngle 𝒱'.direction) := by
    simpa only [𝒱, 𝒱', AffineSubspace.direction_mk'] using hK
  have hinj := injOn_affineProj_comp_graphMap 𝒱 𝒱' hdim F hF_lip hK'
  have hproj_eq : ∀ ξ : Fin d → ℝ,
      affineOrthProj 𝒱' (Set.nonempty_coe_sort.mp (inferInstance : Nonempty ↥𝒱'))
          ((fun p : ↥𝒱 × ↥𝒱.directionᗮ ↦ (p.1 : EuclideanSpace ℝ (Fin D)) + (p.2 : _))
            (graphMap F (coord ξ))) =
        cβ₂ + L_β.toEuclideanLin
          (WithLp.toLp 2 (approxTransitionMap M_α K_α L_α c_α L_β c_β ξ)) := fun ξ ↦ by
    have hcβ : cβ₂ ∈ 𝒱' := AffineSubspace.self_mem_mk' _ _
    rw [coe_orthProj_eq_of_mem hcβ]
    have hsum :
        ((fun p : ↥𝒱 × ↥𝒱.directionᗮ ↦ (p.1 : EuclideanSpace ℝ (Fin D)) + (p.2 : _))
          (graphMap F (coord ξ))) =
          WithLp.toLp 2 (quadChartApprox M_α K_α L_α c_α ξ) := by
      have htang : tang (coord ξ) = ξ := htang_coord ξ
      dsimp only [graphMap, coord, F]
      rw [htang]
      ext i
      simp only [Matrix.toLpLin_apply, quadChartApprox, cα₂, PiLp.add_apply,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum]
    dsimp only [𝒱']
    rw [AffineSubspace.direction_mk', starProjection_range_toEuclideanLin_eq hLβ_orth]
    refine congrArg (cβ₂ + L_β.toEuclideanLin ·) ?_
    ext i
    simp [approxTransitionMap, Matrix.toLpLin_apply, cβ₂]
  intro a ha b hb hab
  have hab_proj :
      affineOrthProj 𝒱' (Set.nonempty_coe_sort.mp (inferInstance : Nonempty ↥𝒱'))
          ((fun p : ↥𝒱 × ↥𝒱.directionᗮ ↦ (p.1 : EuclideanSpace ℝ (Fin D)) + (p.2 : _))
            (graphMap F (coord a))) =
        affineOrthProj 𝒱' (Set.nonempty_coe_sort.mp (inferInstance : Nonempty ↥𝒱'))
          ((fun p : ↥𝒱 × ↥𝒱.directionᗮ ↦ (p.1 : EuclideanSpace ℝ (Fin D)) + (p.2 : _))
            (graphMap F (coord b))) := by
    rw [hproj_eq a, hproj_eq b, hab]
  exact hcoord_inj (hinj ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab_proj)

/-- Specialization of **Claim 6 (`\label{clm:lipschitz}`)** to `approxTransitionMap` on
$S \subseteq \mathbb{R}^d$ in Euclidean $\ell^2$ norm when
$\theta_{\max}(L_\alpha, L_\beta) \in (0, \pi / 2)$ and
$K < \tan(\pi / 2 - \theta_{\max}(L_\alpha, L_\beta))$. -/
theorem injOn_approxTransitionMap_of_lt_tan {D d m : ℕ}
    (M_α : Matrix (Fin D) (Fin m) ℝ) (K_α : Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L_α : Matrix (Fin D) (Fin d) ℝ) (c_α : Fin D → ℝ)
    (L_β : Matrix (Fin D) (Fin d) ℝ) (c_β : Fin D → ℝ)
    (hLM : IsOrthogonalFrame L_α M_α) (hLβ : L_βᵀ * L_β = 1)
    {S : Set (Fin d → ℝ)} {K : ℝ}
    (hθ : (LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range L_β.toEuclideanLin) ∈
      Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hLip : ∀ a ∈ S, ∀ b ∈ S,
      ‖WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec a a)) -
        WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec b b))‖ ≤
        K * ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖)
    (hK : K < Real.tan (Real.pi / 2 -
      (LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range L_β.toEuclideanLin))) :
    Set.InjOn (approxTransitionMap M_α K_α L_α c_α L_β c_β) S := by
  obtain ⟨_, hK'⟩ := sin_pos_and_mul_sin_lt_cos_of_lt_tan hθ hK
  exact injOn_approxTransitionMap M_α K_α L_α c_α L_β c_β hLM hLβ hLip hK'

/-- Euclidean $\ell^2$-norm specialization of **Claim 6 (`\label{clm:lipschitz}`)** to
`approxTransitionMap` on $S \subseteq \mathbb{R}^d$ under an angle upper bound
$\theta_{\max}(L_\alpha, L_\beta) \le \theta \in [0, \pi / 2)$ and $K \sin\theta < \cos\theta$. -/
theorem injOn_approxTransitionMap_euclidean {D d m : ℕ}
    (M_α : Matrix (Fin D) (Fin m) ℝ) (K_α : Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L_α : Matrix (Fin D) (Fin d) ℝ) (c_α : Fin D → ℝ)
    (L_β : Matrix (Fin D) (Fin d) ℝ) (c_β : Fin D → ℝ)
    (hLM : IsOrthogonalFrame L_α M_α) (hLβ : L_βᵀ * L_β = 1)
    {S : Set (Fin d → ℝ)} {θ K : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) (Real.pi / 2))
    (hθ_le : (LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range L_β.toEuclideanLin) ≤ θ)
    (hLip : ∀ a ∈ S, ∀ b ∈ S,
      ‖WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec a a)) -
        WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec b b))‖ ≤
        K * ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖)
    (hK : K * Real.sin θ < Real.cos θ) :
    Set.InjOn (approxTransitionMap M_α K_α L_α c_α L_β c_β) S := by
  set φ := (LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
    (LinearMap.range L_β.toEuclideanLin)
  have hφ_nonneg : 0 ≤ φ :=
    (LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle_nonneg
      (LinearMap.range L_β.toEuclideanLin)
  have hφ_lt : φ < Real.pi / 2 := lt_of_le_of_lt hθ_le hθ.2
  have hsin_nonneg : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ_nonneg (by linarith [Real.pi_pos])
  have hsin_le : Real.sin φ ≤ Real.sin θ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ.2.le hθ_le
  have hcos_le : Real.cos θ ≤ Real.cos φ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hφ_nonneg (by linarith [Real.pi_pos, hθ.2]) hθ_le
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_lt⟩
  have hK' : K * Real.sin φ < Real.cos φ := by
    rcases le_or_gt 0 K with hK0 | hK0
    · calc K * Real.sin φ
        _ ≤ K * Real.sin θ := mul_le_mul_of_nonneg_left hsin_le hK0
        _ < Real.cos θ := hK
        _ ≤ Real.cos φ := hcos_le
    · have hmul : K * Real.sin φ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK0.le hsin_nonneg
      exact lt_of_le_of_lt hmul hcos_pos
  exact injOn_approxTransitionMap M_α K_α L_α c_α L_β c_β hLM hLβ hLip hK'

/-- Euclidean $\ell^2$-norm specialization of **Claim 6 (`\label{clm:lipschitz}`)** to
`approxTransitionMap` under an angle upper bound
$\theta_{\max}(L_\alpha, L_\beta) \le \theta \in (0, \pi / 2)$ and
$K < \tan(\pi / 2 - \theta)$. -/
theorem injOn_approxTransitionMap_euclidean_of_lt_tan {D d m : ℕ}
    (M_α : Matrix (Fin D) (Fin m) ℝ) (K_α : Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L_α : Matrix (Fin D) (Fin d) ℝ) (c_α : Fin D → ℝ)
    (L_β : Matrix (Fin D) (Fin d) ℝ) (c_β : Fin D → ℝ)
    (hLM : IsOrthogonalFrame L_α M_α) (hLβ : L_βᵀ * L_β = 1)
    {S : Set (Fin d → ℝ)} {θ K : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hθ_le : (LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range L_β.toEuclideanLin) ≤ θ)
    (hLip : ∀ a ∈ S, ∀ b ∈ S,
      ‖WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec a a)) -
        WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec b b))‖ ≤
        K * ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖)
    (hK : K < Real.tan (Real.pi / 2 - θ)) :
    Set.InjOn (approxTransitionMap M_α K_α L_α c_α L_β c_β) S := by
  obtain ⟨_, hK'⟩ := sin_pos_and_mul_sin_lt_cos_of_lt_tan hθ hK
  exact injOn_approxTransitionMap_euclidean M_α K_α L_α c_α L_β c_β
    hLM hLβ ⟨hθ.1.le, hθ.2⟩ hθ_le hLip hK'

/-- Concrete non-degenerate joint-hypothesis witness for Claim 6 (`clm:lipschitz`) in
$\mathbb{R}^2$ ($d = 1$, $m = 1$) at principal angle $\pi / 4$ with nonzero quadratic curvature
$K_\alpha \neq 0$, nonzero Lipschitz bound $K = 1 / 4 < \tan(\pi / 4) = 1$, and distinct chart
centers on $S = \{\xi \in \mathbb{R}^1 \mid \|\xi\|_2 < 1 / 4\}$. -/
theorem approxTransitionMap_injOn_witness :
    ∃ (M_α : Matrix (Fin 2) (Fin 1) ℝ) (K_α : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ)
      (L_α : Matrix (Fin 2) (Fin 1) ℝ) (c_α : Fin 2 → ℝ)
      (L_β : Matrix (Fin 2) (Fin 1) ℝ) (c_β : Fin 2 → ℝ)
      (S : Set (Fin 1 → ℝ)) (K : ℝ),
      K_α ≠ 0 ∧ 0 < K ∧ S.Nontrivial ∧
      IsOrthogonalFrame L_α M_α ∧ L_βᵀ * L_β = 1 ∧
      (LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
          (LinearMap.range L_β.toEuclideanLin) ∈
        Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
      (∀ a ∈ S, ∀ b ∈ S,
        ‖WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec a a)) -
          WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec b b))‖ ≤
          K * ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖) ∧
      K < Real.tan (Real.pi / 2 -
        (LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
          (LinearMap.range L_β.toEuclideanLin)) ∧
      Set.InjOn (approxTransitionMap M_α K_α L_α c_α L_β c_β) S := by
  let L_α : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let M_α : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let K_α : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let c_α : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let L_β : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt 2
  let c_β : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  let S : Set (Fin 1 → ℝ) := {ξ : Fin 1 → ℝ | ‖WithLp.toLp 2 ξ‖ < 1 / 4}
  let K : ℝ := 1 / 4
  have hKα_ne : K_α ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) (0, 0)
    simp [K_α] at h0
  have hK_pos : 0 < K := by norm_num [K]
  have hS_nontriv : S.Nontrivial := by
    refine ⟨0, ?_, fun _ ↦ (1 / 8 : ℝ), ?_, ?_⟩
    · simp [S]
    · change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 8 : ℝ))‖ < 1 / 4
      exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by
        simp [PiLp.norm_sq_eq_of_L2]; norm_num)
    · intro h
      have h0 := congrFun h 0
      norm_num at h0
  have hLM : IsOrthogonalFrame L_α M_α := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [L_α, M_α, Matrix.mul_apply, Function.swap]
  have hLβ : L_βᵀ * L_β = 1 := by
    ext i j
    have hfin : i = 0 ∧ j = 0 := ⟨Fin.eq_zero i, Fin.eq_zero j⟩
    rcases hfin with ⟨rfl, rfl⟩
    simp only [L_β, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte, Fin.sum_univ_two]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith
  have hcol_α : LinearMap.range L_α.toEuclideanLin =
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x.ofLp 0, ?_⟩
      ext i
      fin_cases i <;>
        simp [Matrix.toLpLin_apply, L_α, EuclideanSpace.single, Matrix.mulVec, dotProduct]
    · rintro ⟨r, rfl⟩
      refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ r), ?_⟩
      ext i
      fin_cases i <;>
        simp [Matrix.toLpLin_apply, L_α, EuclideanSpace.single, Matrix.mulVec, dotProduct]
  have hcol_β : LinearMap.range L_β.toEuclideanLin =
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(1 / Real.sqrt 2) * x.ofLp 0, ?_⟩
      ext i
      fin_cases i <;>
        simp [Matrix.toLpLin_apply, L_β, EuclideanSpace.single, Matrix.mulVec, dotProduct, mul_comm]
    · rintro ⟨r, rfl⟩
      refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sqrt 2 * r), ?_⟩
      ext i
      fin_cases i <;>
        simp [Matrix.toLpLin_apply, L_β, EuclideanSpace.single, Matrix.mulVec, dotProduct]
  have hangle : (LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
      (LinearMap.range L_β.toEuclideanLin) = Real.pi / 4 := by
    have hcongr : ∀ {U₁ U₂ V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))},
        U₁ = U₂ → V₁ = V₂ → U₁.maxPrincipalAngle V₁ = U₂.maxPrincipalAngle V₂ := by
      rintro _ _ _ _ rfl rfl; rfl
    rw [hcongr hcol_α hcol_β]
    exact (Submodule.maxPrincipalAngle_finTwo_pi_div_four_witness ℝ).1
  have hθ_mem : (LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
      (LinearMap.range L_β.toEuclideanLin) ∈
      Set.Ioo (0 : ℝ) (Real.pi / 2) := by
    rw [hangle]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnorm_fin1 : ∀ x : Fin 1 → ℝ, ‖WithLp.toLp 2 x‖ = |x 0| := fun x ↦ by
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = |x 0| ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq
  have hLip : ∀ a ∈ S, ∀ b ∈ S,
      ‖WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec a a)) -
        WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec b b))‖ ≤
        K * ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ := by
    intro a ha b hb
    have ha_lt : |a 0| < 1 / 4 := by simpa [S, hnorm_fin1] using ha
    have hb_lt : |b 0| < 1 / 4 := by simpa [S, hnorm_fin1] using hb
    have hsub_a_b : WithLp.toLp 2 a - WithLp.toLp 2 b = WithLp.toLp 2 (a - b) := by
      ext i; simp
    have hF_sub : WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec a a)) -
        WithLp.toLp 2 ((1 / 2 : ℝ) • K_α.mulVec (kroneckerVec b b)) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ) * (a 0 ^ 2 - b 0 ^ 2)) := by
      ext i
      simp [K_α, Matrix.mulVec, dotProduct, kroneckerVec, sq, Fintype.sum_prod_type]
      ring
    rw [hF_sub, hsub_a_b, hnorm_fin1, hnorm_fin1]
    have hfac : |(1 / 2 : ℝ) * (a 0 ^ 2 - b 0 ^ 2)| =
        (1 / 2 : ℝ) * |a 0 + b 0| * |a 0 - b 0| := by
      rw [show (1 / 2 : ℝ) * (a 0 ^ 2 - b 0 ^ 2) =
          (1 / 2 : ℝ) * (a 0 + b 0) * (a 0 - b 0) by ring, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum_le : |a 0 + b 0| ≤ 1 / 2 := by
      calc |a 0 + b 0|
        _ ≤ |a 0| + |b 0| := abs_add_le _ _
        _ ≤ 1 / 4 + 1 / 4 := by linarith
        _ = 1 / 2 := by norm_num
    rw [hfac]
    calc (1 / 2 : ℝ) * |a 0 + b 0| * |a 0 - b 0|
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) * |a 0 - b 0| := by
          gcongr
      _ = K * |(a - b) 0| := by rw [Pi.sub_apply]; norm_num [K]
  have hK_lt : K < Real.tan (Real.pi / 2 -
      (LinearMap.range L_α.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range L_β.toEuclideanLin)) := by
    rw [hangle, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, Real.tan_pi_div_four]
    norm_num [K]
  exact ⟨M_α, K_α, L_α, c_α, L_β, c_β, S, K, hKα_ne, hK_pos, hS_nontriv, hLM, hLβ,
    hθ_mem, hLip, hK_lt,
    injOn_approxTransitionMap_of_lt_tan M_α K_α L_α c_α L_β c_β hLM hLβ hθ_mem hLip hK_lt⟩

end AffineProjectionAndAngles

end Papers.arxiv_2501_12678
