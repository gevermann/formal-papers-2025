module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.Whitening.Basic
public import Papers.arxiv_2508_02412.AsymptoticLinearization
public import Papers.arxiv_2508_02412.MixtureMoments
public import Papers.arxiv_2508_02412.RankOneKronecker

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Affine Equivariance, Limiting Covariance Structure, and Whitening

This module formalizes the affine equivariance framework of Section 3 and the population and
equivariance properties of the affine equivariant method-of-moments estimator in Section 4 of
Una Radojičić, Klaus Nordhausen, and Joni Virta, *Unsupervised linear discrimination using
skewness*, `arXiv:2508.02412v1`.

## Main declarations

* `Papers.arxiv_2508_02412.IsPopAffineEquivariant`,
  `Papers.arxiv_2508_02412.IsSampleAffineEquivariant`,
  `Papers.arxiv_2508_02412.IsSampleOrthEquivariant`,
  `Papers.arxiv_2508_02412.popAffineEquivariant_inner_proj`: affine and orthogonal equivariance
  definitions and coordinate-system invariance of linear projections up to additive location shift.
* `Papers.arxiv_2508_02412.ae_standardized_reduction`: standardized reduction from
  $\boldsymbol{\Sigma}^{1/2}\mathbf{z}_i$ to $\mathbf{z}_i$.
* `Papers.arxiv_2508_02412.ae_limiting_covariance_form`: universal asymptotic covariance
  structure $C (\tau / \|\boldsymbol{\theta}\|^2) \mathbf{Q}_{\boldsymbol{\theta}}
  \boldsymbol{\Sigma}^{-1} \mathbf{Q}_{\boldsymbol{\theta}}$ of affine equivariant discriminant
  estimators.
* `Papers.arxiv_2508_02412.whiteningEstimator`,
  `Papers.arxiv_2508_02412.ae_whitening_shortcut`: asymptotic linearization shortcut for
  whitening-based affine equivariant estimators.
* `Papers.arxiv_2508_02412.whitening_gaussianLocationMixture`,
  `Papers.arxiv_2508_02412.whitening_mahalanobis_eq`: canonical form and Mahalanobis-distance
  invariance of the standardized Gaussian location mixture.
* `Papers.arxiv_2508_02412.aeMomPopEstimator`,
  `Papers.arxiv_2508_02412.aeMomSampleEstimator`,
  `Papers.arxiv_2508_02412.aeMomPopEstimator_affineEquivariant`,
  `Papers.arxiv_2508_02412.aeMomSampleEstimator_affineEquivariant`,
  `Papers.arxiv_2508_02412.aeMomPopEstimator_fisherConsistent`,
  `Papers.arxiv_2508_02412.integral_mulVec_posDefInvSqrt_sq_mulVec`: affine equivariance,
  Fisher consistency, and whitened moment identity for $\boldsymbol{\theta}_{\mathrm{R}}$.

## Source correspondence

Formalizes Section 3, Appendix A, Section 4, and Appendix A of `main.tex` (`arXiv:2508.02412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Matrix MeasureTheory ProbabilityTheory Filter Real WithLp
open scoped BigOperators ENNReal Kronecker Matrix.Norms.Elementwise Matrix.Norms.Frobenius
  MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Matrix Action Helpers, Affine Equivariance, and Projection Invariance -/

section AffineEquivarianceDefs

private lemma toEuclideanLin_ofLp_eq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) :
    (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma toEuclideanLin_mul_apply {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  have h := congr_fun (Matrix.mulVec_mulVec v.ofLp A B) i
  simpa only [toEuclideanLin_ofLp_eq] using h.symm

private lemma toEuclideanLin_one_apply {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin]

private lemma inner_eq_dotProduct_ofLp {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma inner_toEuclideanLin_left {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (u : EuclideanSpace ℝ (Fin q)) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪A.toEuclideanLin u, v⟫ = ⟪u, Aᵀ.toEuclideanLin v⟫ := by
  rw [inner_eq_dotProduct_ofLp, inner_eq_dotProduct_ofLp, toEuclideanLin_ofLp_eq,
    toEuclideanLin_ofLp_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_transpose]

private lemma isUnit_transpose_of_isUnit {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsUnit A) : IsUnit Aᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det A).mp hA

private lemma mul_inv_of_isUnit {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma inv_mul_of_isUnit {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma posDef_transpose_mul_mul_of_isUnit {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.PosDef)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) :
    (Aᵀ * C * A).PosDef := by
  have hAt : IsUnit (star A) := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      isUnit_transpose_of_isUnit hA
  have hconj := (Matrix.IsUnit.posDef_star_right_conjugate_iff hAt).mpr hC
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using hconj

private lemma norm_orthogonal_toEuclideanLin_eq {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖O.toEuclideanLin v‖ = ‖v‖ := by
  have hOtO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hO
  have hsq : ‖O.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, hOtO, toEuclideanLin_one_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A population functional $g$ on probability measures with finite second moments on
`EuclideanSpace ℝ (Fin p)` is affine equivariant if
$g(\mathbf{A}^\top \mathbf{x} + \mathbf{b}) = \mathbf{A}^{-1} g(\mathbf{x})$ for every invertible
$p \times p$ matrix $\mathbf{A}$ and every $\mathbf{b} \in \mathbb{R}^p$. -/
@[expose] def IsPopAffineEquivariant {p : ℕ}
    (g : Measure (EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ {μ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μ],
    MemLp id 2 μ →
    ∀ (A : Matrix (Fin p) (Fin p) ℝ), IsUnit A →
      ∀ (b : EuclideanSpace ℝ (Fin p)),
        g (μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b)) = A⁻¹.toEuclideanLin (g μ)

/-- Definitional unfolding of `IsPopAffineEquivariant`. -/
theorem isPopAffineEquivariant_def {p : ℕ}
    (g : Measure (EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) :
    IsPopAffineEquivariant g ↔
      ∀ {μ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μ], MemLp id 2 μ →
        ∀ (A : Matrix (Fin p) (Fin p) ℝ), IsUnit A → ∀ (b : EuclideanSpace ℝ (Fin p)),
          g (μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b)) = A⁻¹.toEuclideanLin (g μ) := Iff.rfl

@[simp, grind =]
theorem isPopAffineEquivariant_iff {p : ℕ}
    (g : Measure (EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) :
    IsPopAffineEquivariant g ↔
      ∀ {μ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μ], MemLp id 2 μ →
        ∀ (A : Matrix (Fin p) (Fin p) ℝ), IsUnit A → ∀ (b : EuclideanSpace ℝ (Fin p)),
          g (μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b)) = A⁻¹.toEuclideanLin (g μ) := Iff.rfl

/-- An $n$-sample statistic $\hat{\boldsymbol{\theta}}$ on `EuclideanSpace ℝ (Fin p)` is affine
equivariant if
$\hat{\boldsymbol{\theta}}(\mathbf{A}^\top \mathbf{x}_i + \mathbf{b}) =
  \mathbf{A}^{-1} \hat{\boldsymbol{\theta}}(\mathbf{x}_i)$
for every invertible $p \times p$ matrix $\mathbf{A}$ and every $\mathbf{b} \in \mathbb{R}^p$. -/
@[expose] def IsSampleAffineEquivariant {p n : ℕ}
    (θhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ (x : Fin n → EuclideanSpace ℝ (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ), IsUnit A →
    ∀ (b : EuclideanSpace ℝ (Fin p)),
      θhat (fun i ↦ Aᵀ.toEuclideanLin (x i) + b) = A⁻¹.toEuclideanLin (θhat x)

/-- Definitional unfolding of `IsSampleAffineEquivariant`. -/
theorem isSampleAffineEquivariant_def {p n : ℕ}
    (θhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) :
    IsSampleAffineEquivariant θhat ↔
      ∀ (x : Fin n → EuclideanSpace ℝ (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ), IsUnit A →
        ∀ (b : EuclideanSpace ℝ (Fin p)),
          θhat (fun i ↦ Aᵀ.toEuclideanLin (x i) + b) = A⁻¹.toEuclideanLin (θhat x) := Iff.rfl

@[simp, grind =]
theorem isSampleAffineEquivariant_iff {p n : ℕ}
    (θhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) :
    IsSampleAffineEquivariant θhat ↔
      ∀ (x : Fin n → EuclideanSpace ℝ (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ), IsUnit A →
        ∀ (b : EuclideanSpace ℝ (Fin p)),
          θhat (fun i ↦ Aᵀ.toEuclideanLin (x i) + b) = A⁻¹.toEuclideanLin (θhat x) := Iff.rfl

/-- An $n$-sample statistic $\hat{\mathbf{u}}$ on `EuclideanSpace ℝ (Fin p)` is orthogonally
equivariant if $\hat{\mathbf{u}}(\mathbf{O}\mathbf{x}_i) = \mathbf{O}\hat{\mathbf{u}}(\mathbf{x}_i)$
for every orthogonal $p \times p$ matrix $\mathbf{O}$. -/
@[expose] def IsSampleOrthEquivariant {p n : ℕ}
    (uhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ (x : Fin n → EuclideanSpace ℝ (Fin p)) {O : Matrix (Fin p) (Fin p) ℝ},
    O ∈ Matrix.orthogonalGroup (Fin p) ℝ →
      uhat (fun i ↦ O.toEuclideanLin (x i)) = O.toEuclideanLin (uhat x)

/-- Definitional unfolding of `IsSampleOrthEquivariant`. -/
theorem isSampleOrthEquivariant_def {p n : ℕ}
    (uhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) :
    IsSampleOrthEquivariant uhat ↔
      ∀ (x : Fin n → EuclideanSpace ℝ (Fin p)) {O : Matrix (Fin p) (Fin p) ℝ},
        O ∈ Matrix.orthogonalGroup (Fin p) ℝ →
          uhat (fun i ↦ O.toEuclideanLin (x i)) = O.toEuclideanLin (uhat x) := Iff.rfl

@[simp, grind =]
theorem isSampleOrthEquivariant_iff {p n : ℕ}
    (uhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) :
    IsSampleOrthEquivariant uhat ↔
      ∀ (x : Fin n → EuclideanSpace ℝ (Fin p)) {O : Matrix (Fin p) (Fin p) ℝ},
        O ∈ Matrix.orthogonalGroup (Fin p) ℝ →
          uhat (fun i ↦ O.toEuclideanLin (x i)) = O.toEuclideanLin (uhat x) := Iff.rfl

/-- Linear projection identity under affine coordinate transformations (`main.tex` line 152):
$(\mathbf{A}^{-1} \mathbf{v})^\top (\mathbf{A}^\top \mathbf{x}_0 + \mathbf{b}) =
  \mathbf{v}^\top \mathbf{x}_0 + \mathbf{v}^\top (\mathbf{A}^{-1})^\top \mathbf{b}$. -/
theorem inner_inv_toEuclideanLin_transpose_add {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A)
    (v x₀ b : EuclideanSpace ℝ (Fin p)) :
    ⟪A⁻¹.toEuclideanLin v, Aᵀ.toEuclideanLin x₀ + b⟫ =
      ⟪v, x₀⟫ + ⟪v, (A⁻¹)ᵀ.toEuclideanLin b⟫ := by
  rw [inner_add_right, inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply,
    ← Matrix.transpose_mul, mul_inv_of_isUnit hA, Matrix.transpose_one,
    toEuclideanLin_one_apply, inner_toEuclideanLin_left]

/-- Coordinate-system invariance up to additive location shift for any affine equivariant
functional $g$ (`main.tex` line 152):
$g(\mathbf{A}^\top \mathbf{x} + \mathbf{b})^\top (\mathbf{A}^\top \mathbf{x}_0 + \mathbf{b}) =
  g(\mathbf{x})^\top \mathbf{x}_0 + g(\mathbf{x})^\top (\mathbf{A}^{-1})^\top \mathbf{b}$. -/
theorem popAffineEquivariant_inner_proj {p : ℕ}
    {g : Measure (EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (hg : IsPopAffineEquivariant g)
    {μ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℝ (Fin p)) :
    ⟪g (μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b)), Aᵀ.toEuclideanLin x₀ + b⟫ =
      ⟪g μ, x₀⟫ + ⟪g μ, (A⁻¹)ᵀ.toEuclideanLin b⟫ := by
  rw [hg hμ A hA b]
  exact inner_inv_toEuclideanLin_transpose_add hA (g μ) x₀ b

/-- Polar-factorization identity for the symmetric inverse square root of a congruence
$\mathbf{A}^\top \mathbf{C} \mathbf{A}$ (`main.tex` lines 1258 and 1519–1520):
for positive-definite $\mathbf{C}$ and invertible $\mathbf{A}$, there exists an orthogonal matrix
$\mathbf{U}$ such that
$(\mathbf{A}^\top \mathbf{C} \mathbf{A})^{-1/2} \mathbf{A}^\top = \mathbf{U} \mathbf{C}^{-1/2}$
and
$(\mathbf{A}^\top \mathbf{C} \mathbf{A})^{-1/2} =
  \mathbf{A}^{-1} \mathbf{C}^{-1/2} \mathbf{U}^\top$. -/
theorem exists_orthogonal_posDefInvSqrt_conj {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.PosDef)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin p) ℝ,
      posDefInvSqrt (Aᵀ * C * A) * Aᵀ = U * posDefInvSqrt C ∧
        posDefInvSqrt (Aᵀ * C * A) = A⁻¹ * posDefInvSqrt C * Uᵀ := by
  have hACA : (Aᵀ * C * A).PosDef := posDef_transpose_mul_mul_of_isUnit hC hA
  set B : Matrix (Fin p) (Fin p) ℝ := posDefInvSqrt (Aᵀ * C * A)
  set S : Matrix (Fin p) (Fin p) ℝ := covSqrt C
  set D : Matrix (Fin p) (Fin p) ℝ := posDefInvSqrt C
  set U : Matrix (Fin p) (Fin p) ℝ := B * Aᵀ * S
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hUT : Uᵀ = S * A * B := by
      dsimp only [U, S, B]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (isSymm_covSqrt C).eq, hACA.isSymm_posDefInvSqrt.eq]
      simp only [Matrix.mul_assoc]
    calc
      U * Uᵀ = (B * Aᵀ * S) * (S * A * B) := by rw [hUT]
      _ = B * (Aᵀ * (S * S) * A) * B := by simp only [Matrix.mul_assoc]
      _ = B * ((Aᵀ * C * A) * B) := by
          rw [hC.posSemidef.covSqrt_mul_self]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [← Matrix.mul_assoc, ← hACA.posSemidef.covSqrt_mul_self,
            ← Matrix.mul_assoc B (covSqrt (Aᵀ * C * A)), hACA.posDefInvSqrt_mul_covSqrt,
            Matrix.one_mul, hACA.covSqrt_mul_posDefInvSqrt]
  have h1 : B * Aᵀ = U * D := by
    calc
      B * Aᵀ = B * Aᵀ * (S * D) := by rw [hC.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
      _ = U * D := by dsimp only [U]; simp only [Matrix.mul_assoc]
  have h2 : B = A⁻¹ * D * Uᵀ := by
    have h1T := congr_arg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hACA.isSymm_posDefInvSqrt.eq,
      Matrix.transpose_mul, hC.isSymm_posDefInvSqrt.eq] at h1T
    calc
      B = A⁻¹ * (A * B) := by rw [← Matrix.mul_assoc, inv_mul_of_isUnit hA, Matrix.one_mul]
      _ = A⁻¹ * (D * Uᵀ) := by rw [h1T]
      _ = A⁻¹ * D * Uᵀ := by rw [Matrix.mul_assoc]
  exact ⟨U, hU_orth, h1, h2⟩

/-- Whitening-based estimator
$\hat{\boldsymbol{\theta}}(\mathbf{x}_i) :=
  \hat{\mathbf{C}}_2^{-1/2}(\mathbf{x}_i)
    \hat{\mathbf{u}}(\hat{\mathbf{C}}_2^{-1/2}(\mathbf{x}_i)(\mathbf{x}_i - \bar{\mathbf{x}}))$
(`main.tex` equation `\eqref{eq:particular_estimator_form}`). -/
@[expose] noncomputable def whiteningEstimator {p n : ℕ}
    (uhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin
    (uhat (fun i ↦ (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin (x i - sampleMeanVec x)))

/-- Definitional unfolding of `whiteningEstimator`. -/
theorem whiteningEstimator_def {p n : ℕ}
    (uhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    whiteningEstimator uhat x =
      (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin
        (uhat (fun i ↦
          (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin (x i - sampleMeanVec x))) :=
  rfl

/-- Any `whiteningEstimator` built from an orthogonally equivariant functional $\hat{\mathbf{u}}$
is affine equivariant on samples with positive-definite sample covariance (`main.tex` line 173). -/
theorem whiteningEstimator_affineEquivariant {p n : ℕ}
    {uhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (huhat : IsSampleOrthEquivariant uhat)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (hC : (sampleCovMatrix x).PosDef)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin p)) :
    whiteningEstimator uhat (fun i ↦ Aᵀ.toEuclideanLin (x i) + b) =
      A⁻¹.toEuclideanLin (whiteningEstimator uhat x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rcases eq_or_ne p 0 with rfl | hp
    · exact Subsingleton.elim _ _
    · have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hp)
      have hx₀ : x = fun _ : Fin 0 ↦ 0 := Subsingleton.elim _ _
      have hcov0 : sampleCovMatrix (fun _ : Fin 0 ↦ (0 : EuclideanSpace ℝ (Fin p))) = 0 := by
        simp [sampleCovMatrix_def]
      rw [hx₀, hcov0] at hC
      have h0 := hC.det_pos
      rw [Matrix.det_zero] at h0
      exact False.elim (lt_irrefl _ h0)
  · obtain ⟨U, hU_orth, hU1, hU2⟩ := exists_orthogonal_posDefInvSqrt_conj hC hA
    have hmean := sampleMeanVec_affine (Nat.pos_of_ne_zero hn) x Aᵀ b
    have hcov := sampleCovMatrix_affine x A b
    have harg :
        (fun i ↦
          (posDefInvSqrt (sampleCovMatrix (fun j ↦ Aᵀ.toEuclideanLin (x j) + b))).toEuclideanLin
            ((Aᵀ.toEuclideanLin (x i) + b) -
              sampleMeanVec (fun j ↦ Aᵀ.toEuclideanLin (x j) + b))) =
        fun i ↦ U.toEuclideanLin
          ((posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin (x i - sampleMeanVec x)) := by
      ext i k
      rw [hcov, hmean, add_sub_add_right_eq_sub, ← map_sub, ← toEuclideanLin_mul_apply, hU1,
        toEuclideanLin_mul_apply]
    rw [whiteningEstimator_def, harg, huhat _ hU_orth, hcov, hU2, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply Uᵀ U,
      (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hU_orth, toEuclideanLin_one_apply,
      whiteningEstimator_def]

end AffineEquivarianceDefs

/-! ### 2. Standardized Reduction -/

section StandardizedReduction

private lemma posDefInvSqrt_toEuclideanLin_ne_zero {p : ℕ}
    {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    (posDefInvSqrt S).toEuclideanLin h ≠ 0 := by
  intro h0
  have hmul : posDefInvSqrt S *ᵥ h.ofLp = 0 := by
    rw [← toEuclideanLin_ofLp_eq, h0]; rfl
  have hcov : h.ofLp = 0 := by
    calc
      h.ofLp = (covSqrt S * posDefInvSqrt S) *ᵥ h.ofLp := by
        rw [hS.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
      _ = covSqrt S *ᵥ (posDefInvSqrt S *ᵥ h.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact hh (WithLp.ofLp_injective 2 hcov)

private lemma norm_sq_posDefInvSqrt_toEuclideanLin_eq_mahalanobisTau {p : ℕ}
    (h : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    ‖(posDefInvSqrt S).toEuclideanLin h‖ ^ 2 = mahalanobisTau h S := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, hS.isSymm_posDefInvSqrt.eq,
    ← toEuclideanLin_mul_apply, hS.posDefInvSqrt_mul_self, mahalanobisTau_eq_inner_discriminantDir,
    discriminantDir_def]

private lemma posDefInvSqrt_toEuclideanLin_posDefInvSqrt_eq_discriminantDir {p : ℕ}
    (h : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    (posDefInvSqrt S).toEuclideanLin ((posDefInvSqrt S).toEuclideanLin h) =
      discriminantDir h S := by
  rw [← toEuclideanLin_mul_apply, hS.posDefInvSqrt_mul_self, discriminantDir_def]

private lemma covSqrt_toEuclideanLin_posDefInvSqrt_eq_self {p : ℕ}
    (h : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    (covSqrt S).toEuclideanLin ((posDefInvSqrt S).toEuclideanLin h) = h := by
  rw [← toEuclideanLin_mul_apply, hS.covSqrt_mul_posDefInvSqrt, toEuclideanLin_one_apply]

private lemma orthComplProj_mul_posDefInvSqrt_mul_orthComplProj_eq {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (h : EuclideanSpace ℝ (Fin p)) :
    orthComplProjMatrix (discriminantDir h S) * posDefInvSqrt S *
        orthComplProjMatrix ((posDefInvSqrt S).toEuclideanLin h) =
      orthComplProjMatrix (discriminantDir h S) * posDefInvSqrt S := by
  rw [orthComplProjMatrix_def ((posDefInvSqrt S).toEuclideanLin h), Matrix.mul_sub, Matrix.mul_one,
    discriminantDir_def, posDef_orthComplProj_mul_posDefInvSqrt_mul_lineProj_eq_zero hS h,
    sub_zero]

/-- **Standardized reduction (`\label{lem:auxiliary_1}`, `main.tex` lines 1108–1117)**:
for any sample affine equivariant estimator $\hat{\boldsymbol{\theta}}$ with
$\sqrt{n}(\hat{\boldsymbol{\theta}}(\mathbf{z}_i) - H \mathbf{m}) = O_P(1)$ ($H > 0$,
$\mathbf{m} := \boldsymbol{\Sigma}^{-1/2}\mathbf{h}$),
$$\sqrt{n} \left( \frac{\hat{\boldsymbol{\theta}}(\boldsymbol{\Sigma}^{1/2}\mathbf{z}_i)}
  {\|\hat{\boldsymbol{\theta}}(\boldsymbol{\Sigma}^{1/2}\mathbf{z}_i)\|} -
  \frac{\boldsymbol{\theta}}{\|\boldsymbol{\theta}\|} \right) =
  \frac{\|\mathbf{m}\|}{\|\boldsymbol{\theta}\|} \mathbf{Q}_{\boldsymbol{\theta}}
  \boldsymbol{\Sigma}^{-1/2} \sqrt{n}
  \left( \frac{\hat{\boldsymbol{\theta}}(\mathbf{z}_i)}
    {\|\hat{\boldsymbol{\theta}}(\mathbf{z}_i)\|} - \frac{\mathbf{m}}{\|\mathbf{m}\|} \right)
  + o_P(1).$$ -/
theorem ae_standardized_reduction {p : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)]
    {θhat : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (hae : ∀ n, IsSampleAffineEquivariant (θhat n))
    {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {z : (n : ℕ) → Ω n → Fin n → EuclideanSpace ℝ (Fin p)}
    {H : ℝ} (hH : 0 < H)
    (hz : IsBigOInProb P
      (fun n ω ↦ Real.sqrt n • (θhat n (z n ω) - H • (posDefInvSqrt S).toEuclideanLin h))) :
    let m : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S).toEuclideanLin h
    let θ : EuclideanSpace ℝ (Fin p) := discriminantDir h S
    IsLittleOInProb P (fun n ω ↦
      Real.sqrt n •
          (‖θhat n (fun i ↦ (covSqrt S).toEuclideanLin (z n ω i))‖⁻¹ •
            θhat n (fun i ↦ (covSqrt S).toEuclideanLin (z n ω i)) - ‖θ‖⁻¹ • θ) -
        (‖m‖ / ‖θ‖) •
          ((orthComplProjMatrix θ * posDefInvSqrt S).toEuclideanLin
            (Real.sqrt n • (‖θhat n (z n ω)‖⁻¹ • θhat n (z n ω) - ‖m‖⁻¹ • m)))) := by
  dsimp only
  set m : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S).toEuclideanLin h
  set θ : EuclideanSpace ℝ (Fin p) := discriminantDir h S
  have hm : m ≠ 0 := posDefInvSqrt_toEuclideanLin_ne_zero hh hS
  have hθ : θ ≠ 0 := discriminantDir_ne_zero hh hS
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hθ_norm : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  have hS_sqrt_symm : (covSqrt S)ᵀ = covSqrt S := isSymm_covSqrt S
  have hS_sqrt_inv : (covSqrt S)⁻¹ = posDefInvSqrt S := by rw [posDefInvSqrt_def]
  have hS_sqrt_unit : IsUnit (covSqrt S) := hS.posDef_covSqrt.isUnit
  have hae_x : ∀ (n : ℕ) (ω : Ω n),
      θhat n (fun i ↦ (covSqrt S).toEuclideanLin (z n ω i)) =
        (posDefInvSqrt S).toEuclideanLin (θhat n (z n ω)) := by
    intro n ω
    have h0 := hae n (z n ω) (covSqrt S) hS_sqrt_unit 0
    simpa only [hS_sqrt_symm, hS_sqrt_inv, add_zero] using h0
  have hSm_eq_θ : (posDefInvSqrt S).toEuclideanLin m = θ :=
    posDefInvSqrt_toEuclideanLin_posDefInvSqrt_eq_discriminantDir h hS
  let L_inv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (posDefInvSqrt S).toEuclideanLin.toContinuousLinearMap
  have hx_diff : ∀ (n : ℕ) (ω : Ω n),
      Real.sqrt n • (θhat n (fun i ↦ (covSqrt S).toEuclideanLin (z n ω i)) - H • θ) =
        L_inv (Real.sqrt n • (θhat n (z n ω) - H • m)) := by
    intro n ω
    rw [hae_x n ω, ← hSm_eq_θ, ← map_smul, ← map_sub, ← map_smul]; rfl
  have hx_bigO : IsBigOInProb P
      (fun n ω ↦ Real.sqrt n •
        (θhat n (fun i ↦ (covSqrt S).toEuclideanLin (z n ω i)) - H • θ)) := by
    simpa only [hx_diff] using hz.continuousLinearMap_comp L_inv
  have hlin_x := isLittleOInProb_sqrt_norm_inv_smul_sub hθ hH hx_bigO
  have hlin_z := isLittleOInProb_sqrt_norm_inv_smul_sub hm hH hz
  let L_proj : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    ((‖m‖ / ‖θ‖) • (orthComplProjMatrix θ * posDefInvSqrt S)).toEuclideanLin.toContinuousLinearMap
  have hdiff_o := hlin_x.sub (hlin_z.continuousLinearMap_comp L_proj)
  refine hdiff_o.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
  dsimp only
  have hQθ_eq :
      ((1 : Matrix (Fin p) (Fin p) ℝ) - (‖θ‖ ^ 2)⁻¹ • Matrix.vecMulVec θ.ofLp θ.ofLp) =
        orthComplProjMatrix θ := rfl
  have hQm_eq :
      ((1 : Matrix (Fin p) (Fin p) ℝ) - (‖m‖ ^ 2)⁻¹ • Matrix.vecMulVec m.ofLp m.ofLp) =
        orthComplProjMatrix m := rfl
  rw [hQθ_eq, hQm_eq]
  have hL_proj_eq : ∀ v : EuclideanSpace ℝ (Fin p),
      L_proj v = (‖m‖ / ‖θ‖) • ((orthComplProjMatrix θ * posDefInvSqrt S).toEuclideanLin v) := by
    intro v; simp [L_proj, Matrix.toEuclideanLin]
  have h_cancel :
      (H * ‖θ‖)⁻¹ •
          (orthComplProjMatrix θ).toEuclideanLin
            (Real.sqrt n • (θhat n (fun i ↦ (covSqrt S).toEuclideanLin (z n ω i)) - H • θ)) =
        L_proj
          ((H * ‖m‖)⁻¹ •
            (orthComplProjMatrix m).toEuclideanLin (Real.sqrt n • (θhat n (z n ω) - H • m))) := by
    rw [hx_diff n ω]
    have hL_inv_eq :
        L_inv (Real.sqrt n • (θhat n (z n ω) - H • m)) =
          (posDefInvSqrt S).toEuclideanLin (Real.sqrt n • (θhat n (z n ω) - H • m)) := rfl
    ext i
    simp only [hL_inv_eq, hL_proj_eq, PiLp.smul_apply, smul_eq_mul]
    change (H * ‖θ‖)⁻¹ * ((orthComplProjMatrix θ *ᵥ
          (posDefInvSqrt S *ᵥ (Real.sqrt n • (θhat n (z n ω) - H • m)).ofLp)) i) =
      (‖m‖ / ‖θ‖) * (((orthComplProjMatrix θ * posDefInvSqrt S) *ᵥ
          ((H * ‖m‖)⁻¹ • (orthComplProjMatrix m *ᵥ
            (Real.sqrt n • (θhat n (z n ω) - H • m)).ofLp))) i)
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      orthComplProj_mul_posDefInvSqrt_mul_orthComplProj_eq hS h, Pi.smul_apply, smul_eq_mul]
    dsimp only [θ]
    field_simp [hH.ne', hm_norm, hθ_norm]
  rw [h_cancel, map_sub, hL_proj_eq, hL_proj_eq]
  abel

end StandardizedReduction

/-! ### 3. Whitening Transformation of the Gaussian Mixture -/

section WhiteningTheorem

/-- **Whitening canonical form (`\label{theo:whitening}`, `main.tex` lines 192–198)**:
for $\mathbf{x} \sim \alpha_1 \mathcal{N}_p(\boldsymbol{\mu}_1, \boldsymbol{\Sigma}) +
  \alpha_2 \mathcal{N}_p(\boldsymbol{\mu}_2, \boldsymbol{\Sigma})$
with $\mathbf{h} = \boldsymbol{\mu}_2 - \boldsymbol{\mu}_1 \ne \mathbf{0}$ and
$\boldsymbol{\Sigma} > \mathbf{0}$, the whitened vector
$\mathbf{C}_2(\mathbf{x})^{-1/2}\{\mathbf{x} - \mathrm{E}[\mathbf{x}]\}$ has the distribution of
$\mathbf{O}\mathbf{z}$ for an orthogonal matrix $\mathbf{O}$ and
$$\mathbf{z} \sim \alpha_1 \mathcal{N}_p\left(-\alpha_2 \sqrt{\frac{\tau}{1 + \beta\tau}}
    \mathbf{w},\, \mathbf{I}_p - \frac{\beta\tau}{1 + \beta\tau}\mathbf{w}\mathbf{w}^\top\right)
  + \alpha_2 \mathcal{N}_p\left(\alpha_1 \sqrt{\frac{\tau}{1 + \beta\tau}}
    \mathbf{w},\, \mathbf{I}_p - \frac{\beta\tau}{1 + \beta\tau}\mathbf{w}\mathbf{w}^\top\right),$$
where $\mathbf{w} := \boldsymbol{\Sigma}^{-1/2}\mathbf{h} /
  \|\boldsymbol{\Sigma}^{-1/2}\mathbf{h}\|$. -/
theorem whitening_gaussianLocationMixture {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    let h : EuclideanSpace ℝ (Fin p) := μ₂ - μ₁
    let μ := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S
    let C₂ := popCovMatrix μ
    let β := mixtureBeta α₁ α₂
    let τ := mahalanobisTau h S
    let m := (posDefInvSqrt S).toEuclideanLin h
    let w := ‖m‖⁻¹ • m
    ∃ O ∈ Matrix.orthogonalGroup (Fin p) ℝ,
      μ.map (fun x ↦ (posDefInvSqrt C₂).toEuclideanLin (x - popMeanVec μ)) =
        (gaussianLocationMixture α₁ α₂
          ((-α₂ * Real.sqrt (τ / (1 + β * τ))) • w)
          ((α₁ * Real.sqrt (τ / (1 + β * τ))) • w)
          ((1 : Matrix (Fin p) (Fin p) ℝ) -
            (β * τ / (1 + β * τ)) • Matrix.vecMulVec w.ofLp w.ofLp)).map
          O.toEuclideanLin := by
  dsimp only
  set h : EuclideanSpace ℝ (Fin p) := μ₂ - μ₁
  set μ := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S
  set C₂ := popCovMatrix μ
  set β := mixtureBeta α₁ α₂
  set τ := mahalanobisTau h S
  set m := (posDefInvSqrt S).toEuclideanLin h
  set w := ‖m‖⁻¹ • m
  have hh : h ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hm : m ≠ 0 := posDefInvSqrt_toEuclideanLin_ne_zero hh hS
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)), inv_mul_cancel₀ hm_norm]
  have hβ : 0 ≤ β := mul_nonneg hα₁ hα₂
  have hτ : 0 < τ := mahalanobisTau_pos hh hS
  have h1βτ : 0 < 1 + β * τ := by nlinarith
  have hm_sq : ‖m‖ ^ 2 = τ := norm_sq_posDefInvSqrt_toEuclideanLin_eq_mahalanobisTau h hS
  have hC₂_eq : C₂ = S + β • Matrix.vecMulVec h.ofLp h.ofLp :=
    popCovMatrix_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ hS.posSemidef
  have hC₂ : C₂.PosDef := hC₂_eq ▸ posDef_add_smul_vecMulVec_self hS h hβ
  set R : Matrix (Fin p) (Fin p) ℝ := posDefInvSqrt C₂ * covSqrt S
  have hRtR : Rᵀ * R = (1 : Matrix (Fin p) (Fin p) ℝ) -
      (β * τ / (1 + β * τ)) • Matrix.vecMulVec w.ofLp w.ofLp := by
    have hRT : Rᵀ = covSqrt S * posDefInvSqrt C₂ := by
      dsimp only [R]; rw [Matrix.transpose_mul, (isSymm_covSqrt S).eq, hC₂.isSymm_posDefInvSqrt.eq]
    have hC₂_inv : C₂⁻¹ = S⁻¹ - (β / (1 + β * τ)) •
        Matrix.vecMulVec (S⁻¹ *ᵥ h.ofLp) (S⁻¹ *ᵥ h.ofLp) := by
      rw [hC₂_eq]; exact posDef_inv_add_smul_vecMulVec_self hS h hβ
    have hS_conj : covSqrt S * S⁻¹ * covSqrt S = 1 := by
      rw [← hS.posDefInvSqrt_mul_self, ← Matrix.mul_assoc, hS.covSqrt_mul_posDefInvSqrt,
        Matrix.one_mul, hS.posDefInvSqrt_mul_covSqrt]
    have hSm_vec : covSqrt S *ᵥ (S⁻¹ *ᵥ h.ofLp) = m.ofLp := by
      rw [← hS.posDefInvSqrt_mul_self, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hS.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec, toEuclideanLin_ofLp_eq]
    have hvec_w : Matrix.vecMulVec m.ofLp m.ofLp = τ • Matrix.vecMulVec w.ofLp w.ofLp := by
      rw [← hm_sq]; ext i j
      simp only [w, PiLp.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.smul_apply]
      field_simp [hm_norm]
    have hconj_vec :
        covSqrt S * Matrix.vecMulVec (S⁻¹ *ᵥ h.ofLp) (S⁻¹ *ᵥ h.ofLp) * covSqrt S =
          Matrix.vecMulVec m.ofLp m.ofLp := by
      have h1 := vecMulVec_mulVec
        (covSqrt S) (covSqrt S) (S⁻¹ *ᵥ h.ofLp) (S⁻¹ *ᵥ h.ofLp)
      rw [hSm_vec, (isSymm_covSqrt S).eq] at h1; exact h1.symm
    calc
      Rᵀ * R = (covSqrt S * posDefInvSqrt C₂) * (posDefInvSqrt C₂ * covSqrt S) := by rw [hRT]
      _ = covSqrt S * C₂⁻¹ * covSqrt S := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (posDefInvSqrt C₂),
            hC₂.posDefInvSqrt_mul_self]
      _ = covSqrt S * S⁻¹ * covSqrt S -
            (β / (1 + β * τ)) •
              (covSqrt S * Matrix.vecMulVec (S⁻¹ *ᵥ h.ofLp) (S⁻¹ *ᵥ h.ofLp) * covSqrt S) := by
          rw [hC₂_inv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 - (β / (1 + β * τ)) • Matrix.vecMulVec m.ofLp m.ofLp := by rw [hS_conj, hconj_vec]
      _ = 1 - (β * τ / (1 + β * τ)) • Matrix.vecMulVec w.ofLp w.ofLp := by
          rw [hvec_w, smul_smul]; congr 2; ring
  set αw : ℝ := -(β * τ / (1 + β * τ))
  have hαw : -1 < αw := by
    dsimp only [αw]
    have hdiv_lt : β * τ / (1 + β * τ) < 1 := by rw [div_lt_one h1βτ]; linarith
    linarith
  have h1αw : 1 + αw = (1 + β * τ)⁻¹ := by dsimp only [αw]; field_simp [h1βτ.ne']; ring
  set P : Matrix (Fin p) (Fin p) ℝ :=
    (1 : Matrix (Fin p) (Fin p) ℝ) + (Real.sqrt (1 + αw) - 1) • Matrix.vecMulVec w.ofLp w.ofLp
  have hRtR' : Rᵀ * R = (1 : Matrix (Fin p) (Fin p) ℝ) + αw • Matrix.vecMulVec w.ofLp w.ofLp := by
    rw [hRtR, sub_eq_add_neg, ← neg_smul]
  have hP_eq : P = covSqrt (Rᵀ * R) := by
    rw [hRtR', covSqrt_one_add_smul_vecMulVec_unit hw_norm hαw]
  have hRtR_pd : (Rᵀ * R).PosDef := hRtR' ▸ posDef_one_add_smul_vecMulVec_unit hw_norm hαw
  have hP_pd : P.PosDef := hP_eq ▸ hRtR_pd.posDef_covSqrt
  have hP_symm : P.IsSymm := hP_eq ▸ isSymm_covSqrt (Rᵀ * R)
  have hPP : P * P = Rᵀ * R := by rw [hP_eq, hRtR_pd.posSemidef.covSqrt_mul_self]
  set O : Matrix (Fin p) (Fin p) ℝ := R * P⁻¹
  have hO_orth : O ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    have hP_inv_symm : (P⁻¹)ᵀ = P⁻¹ := by rw [Matrix.transpose_nonsing_inv, hP_symm.eq]
    calc
      Oᵀ * O = (P⁻¹)ᵀ * Rᵀ * R * P⁻¹ := by
          dsimp only [O]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (Rᵀ * R) * P⁻¹ := by rw [hP_inv_symm]; simp only [Matrix.mul_assoc]
      _ = (P⁻¹ * P) * (P * P⁻¹) := by rw [← hPP]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [inv_mul_of_isUnit hP_pd.isUnit, mul_inv_of_isUnit hP_pd.isUnit, Matrix.mul_one]
  refine ⟨O, hO_orth, ?_⟩
  have hR_eq : R = O * P := by
    dsimp only [O]; rw [Matrix.mul_assoc, inv_mul_of_isUnit hP_pd.isUnit, Matrix.mul_one]
  have hC₂_invSqrt_fac : posDefInvSqrt C₂ = O * (P * posDefInvSqrt S) := by
    calc
      posDefInvSqrt C₂ = posDefInvSqrt C₂ * (covSqrt S * posDefInvSqrt S) := by
          rw [hS.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
      _ = R * posDefInvSqrt S := (Matrix.mul_assoc _ _ _).symm
      _ = (O * P) * posDefInvSqrt S := by rw [hR_eq]
      _ = O * (P * posDefInvSqrt S) := Matrix.mul_assoc _ _ _
  have hP_w : P.toEuclideanLin w = Real.sqrt (1 + αw) • w := by
    ext i; rw [toEuclideanLin_ofLp_eq]
    change (((1 : Matrix (Fin p) (Fin p) ℝ) +
      (Real.sqrt (1 + αw) - 1) • Matrix.vecMulVec w.ofLp w.ofLp) *ᵥ w.ofLp) i = _
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hvw : Matrix.vecMulVec w.ofLp w.ofLp *ᵥ w.ofLp = w.ofLp := by
      ext j
      simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
      have h1 : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
      have hsum_w : ∑ k : Fin p, w.ofLp k * w.ofLp k = 1 := by
        simpa only [inner_eq_dotProduct_ofLp, dotProduct] using h1
      rw [hsum_w, mul_one]
    rw [hvw]; change w.ofLp i + (Real.sqrt (1 + αw) - 1) * w.ofLp i = Real.sqrt (1 + αw) * w.ofLp i
    ring
  have hPS_h : (P * posDefInvSqrt S).toEuclideanLin h = Real.sqrt (τ / (1 + β * τ)) • w := by
    have hm_w : m = ‖m‖ • w := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hm_norm, one_smul]
    rw [toEuclideanLin_mul_apply]; change P.toEuclideanLin m = _
    rw [hm_w, map_smul, hP_w, smul_smul]; congr 1
    have hnorm_m : ‖m‖ = Real.sqrt τ := by rw [← hm_sq, Real.sqrt_sq (norm_nonneg m)]
    have hsqrt_1αw : Real.sqrt (1 + αw) = (Real.sqrt (1 + β * τ))⁻¹ := by rw [h1αw, Real.sqrt_inv]
    have hs_pos : 0 < Real.sqrt (1 + β * τ) := Real.sqrt_pos.mpr h1βτ
    rw [hnorm_m, hsqrt_1αw, Real.sqrt_div hτ.le]; field_simp [hs_pos.ne']
  have hPS_S_PS : (P * posDefInvSqrt S) * S * (P * posDefInvSqrt S)ᵀ =
      (1 : Matrix (Fin p) (Fin p) ℝ) -
        (β * τ / (1 + β * τ)) • Matrix.vecMulVec w.ofLp w.ofLp := by
    have hS_eq : S = covSqrt S * covSqrt S := hS.posSemidef.covSqrt_mul_self.symm
    calc
      (P * posDefInvSqrt S) * S * (P * posDefInvSqrt S)ᵀ
          = P * ((posDefInvSqrt S * covSqrt S) * (covSqrt S * posDefInvSqrt S)) * P := by
              nth_rw 2 [hS_eq]; rw [Matrix.transpose_mul, hP_symm.eq, hS.isSymm_posDefInvSqrt.eq]
              simp only [Matrix.mul_assoc]
      _ = P * P := by
          rw [hS.posDefInvSqrt_mul_covSqrt, hS.covSqrt_mul_posDefInvSqrt,
            Matrix.mul_one, Matrix.mul_one]
      _ = Rᵀ * R := hPP
      _ = 1 - (β * τ / (1 + β * τ)) • Matrix.vecMulVec w.ofLp w.ofLp := hRtR
  rw [show μ.map (fun x ↦ (posDefInvSqrt C₂).toEuclideanLin (x - popMeanVec μ)) =
      (μ.map (fun x ↦ x - popMeanVec μ)).map (fun y ↦ (posDefInvSqrt C₂).toEuclideanLin y) from
      (Measure.map_map (by fun_prop) (by fun_prop)).symm,
    map_sub_popMeanVec_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ hS.posSemidef,
    show (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S).map
        (fun y ↦ (posDefInvSqrt C₂).toEuclideanLin y) =
      ((gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S).map
        (fun y ↦ (P * posDefInvSqrt S).toEuclideanLin y)).map O.toEuclideanLin from by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; ext y
      dsimp only [Function.comp_def]; rw [hC₂_invSqrt_fac, toEuclideanLin_mul_apply]]
  congr 1
  have h0 := map_affine_gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) hS.posSemidef
    (P * posDefInvSqrt S) 0
  simpa only [add_zero, map_smul, hPS_h, smul_smul, hPS_S_PS] using h0

/-- Invariance of the standardized Mahalanobis separation under whitening (`main.tex` line 219):
$\frac{\tau}{1 + \beta\tau} \mathbf{w}^\top
  \left(\mathbf{I}_p - \frac{\beta\tau}{1 + \beta\tau}\mathbf{w}\mathbf{w}^\top\right)^{-1}
  \mathbf{w} = \mathbf{h}^\top \boldsymbol{\Sigma}^{-1} \mathbf{h} = \tau$. -/
theorem whitening_mahalanobis_eq {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    let β := mixtureBeta α₁ α₂
    let τ := mahalanobisTau h S
    let m := (posDefInvSqrt S).toEuclideanLin h
    let w := ‖m‖⁻¹ • m
    mahalanobisTau
      ((α₁ * Real.sqrt (τ / (1 + β * τ))) • w - (-α₂ * Real.sqrt (τ / (1 + β * τ))) • w)
      ((1 : Matrix (Fin p) (Fin p) ℝ) -
        (β * τ / (1 + β * τ)) • Matrix.vecMulVec w.ofLp w.ofLp) = τ := by
  dsimp only
  set β := mixtureBeta α₁ α₂; set τ := mahalanobisTau h S
  set m := (posDefInvSqrt S).toEuclideanLin h; set w := ‖m‖⁻¹ • m
  have hm : m ≠ 0 := posDefInvSqrt_toEuclideanLin_ne_zero hh hS
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
  have hβ : 0 ≤ β := mul_nonneg hα₁ hα₂
  have hτ : 0 < τ := mahalanobisTau_pos hh hS
  have h1βτ : 0 < 1 + β * τ := by nlinarith
  have hdiff_w :
      (α₁ * Real.sqrt (τ / (1 + β * τ))) • w - (-α₂ * Real.sqrt (τ / (1 + β * τ))) • w =
        Real.sqrt (τ / (1 + β * τ)) • w := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination Real.sqrt (τ / (1 + β * τ)) * w i * hsum
  set αw : ℝ := -(β * τ / (1 + β * τ))
  have hαw : -1 < αw := by
    dsimp only [αw]; have hdiv_lt : β * τ / (1 + β * τ) < 1 := by rw [div_lt_one h1βτ]; linarith
    linarith
  have hSw_inv :
      ((1 : Matrix (Fin p) (Fin p) ℝ) -
        (β * τ / (1 + β * τ)) • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹ =
        (1 : Matrix (Fin p) (Fin p) ℝ) + (β * τ) • Matrix.vecMulVec w.ofLp w.ofLp := by
    have hrew : (1 : Matrix (Fin p) (Fin p) ℝ) -
        (β * τ / (1 + β * τ)) • Matrix.vecMulVec w.ofLp w.ofLp =
        1 + αw • Matrix.vecMulVec w.ofLp w.ofLp := by dsimp only [αw]; rw [sub_eq_add_neg, neg_smul]
    rw [hrew, inv_one_add_smul_vecMulVec_unit hw_norm hαw, sub_eq_add_neg, ← neg_smul]
    congr 2; dsimp only [αw]; field_simp [h1βτ.ne']; ring
  rw [hdiff_w, mahalanobisTau_smul, Real.sq_sqrt (div_nonneg hτ.le h1βτ.le), mahalanobisTau_def,
    hSw_inv, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have hww : w.ofLp ⬝ᵥ w.ofLp = 1 := by
    rw [← inner_eq_dotProduct_ofLp, real_inner_self_eq_norm_sq, hw_norm, one_pow]
  have hvw : Matrix.vecMulVec w.ofLp w.ofLp *ᵥ w.ofLp = w.ofLp := by
    ext j
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
    have hsum_w : ∑ k : Fin p, w.ofLp k * w.ofLp k = 1 := hww
    rw [hsum_w, mul_one]
  rw [hvw, hww, mul_one]; field_simp [h1βτ.ne']

end WhiteningTheorem

/-! ### 4. Affine Equivariant Method of Moments -/

section AEMethodOfMoments

/-- Population affine equivariant method-of-moments functional
$\boldsymbol{\theta}_{\mathrm{R}}(\mu) :=
  \mathbf{C}_2(\mu)^{-1/2}
    \mathbf{c}_3(\mathbf{C}_2(\mu)^{-1/2}\{\mathbf{x} - \mathrm{E}[\mathbf{x}]\})$
(`main.tex` line 254). -/
@[expose] noncomputable def aeMomPopEstimator {p : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin p))) : EuclideanSpace ℝ (Fin p) :=
  (posDefInvSqrt (popCovMatrix μ)).toEuclideanLin
    (popThirdMomentVec
      (μ.map (fun x ↦ (posDefInvSqrt (popCovMatrix μ)).toEuclideanLin (x - popMeanVec μ))))

/-- Definitional unfolding of `aeMomPopEstimator`. -/
theorem aeMomPopEstimator_def {p : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    aeMomPopEstimator μ =
      (posDefInvSqrt (popCovMatrix μ)).toEuclideanLin
        (popThirdMomentVec
          (μ.map (fun x ↦ (posDefInvSqrt (popCovMatrix μ)).toEuclideanLin (x - popMeanVec μ)))) :=
  rfl

/-- Sample affine equivariant method-of-moments estimator
$\hat{\boldsymbol{\theta}}_{\mathrm{R}}(\mathbf{x}_i) :=
  \hat{\mathbf{C}}_2(\mathbf{x}_i)^{-1/2}
    \hat{\mathbf{c}}_3(\hat{\mathbf{C}}_2(\mathbf{x}_i)^{-1/2}(\mathbf{x}_i - \bar{\mathbf{x}}))$
(`main.tex` line 288). -/
@[expose] noncomputable def aeMomSampleEstimator {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  whiteningEstimator sampleThirdMomentVec x

/-- Definitional unfolding of `aeMomSampleEstimator`. -/
theorem aeMomSampleEstimator_def {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    aeMomSampleEstimator x =
      (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin
        (sampleThirdMomentVec
          (fun i ↦ (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin (x i - sampleMeanVec x))) :=
  rfl

/-- **Affine equivariance of $\boldsymbol{\theta}_{\mathrm{R}}$ (`\label{lem:ae_method_of_moments}`,
`main.tex` lines 267–269)**: for any distribution $\mu$ with finite second moments and
positive-definite covariance $\mathbf{C}_2(\mu)$,
$\boldsymbol{\theta}_{\mathrm{R}}(\mathbf{A}^\top \mathbf{x} + \mathbf{b}) =
  \mathbf{A}^{-1}\boldsymbol{\theta}_{\mathrm{R}}(\mathbf{x})$. -/
theorem aeMomPopEstimator_affineEquivariant {p : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hC : (popCovMatrix μ).PosDef)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin p)) :
    aeMomPopEstimator (μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b)) =
      A⁻¹.toEuclideanLin (aeMomPopEstimator μ) := by
  obtain ⟨U, hU_orth, hU1, hU2⟩ := exists_orthogonal_posDefInvSqrt_conj hC hA
  have hint : Integrable id μ := hμ.integrable one_le_two
  have hmean := popMeanVec_map_affine μ hint Aᵀ b
  have hcov := popCovMatrix_map_affine μ hμ A b
  let μ_w : Measure (EuclideanSpace ℝ (Fin p)) :=
    μ.map (fun x ↦ (posDefInvSqrt (popCovMatrix μ)).toEuclideanLin (x - popMeanVec μ))
  have hmap_inner :
      (μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b)).map
          (fun y ↦
            (posDefInvSqrt (popCovMatrix (μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b)))).toEuclideanLin
              (y - popMeanVec (μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b)))) =
        μ_w.map U.toEuclideanLin := by
    rw [hcov, hmean, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext x; dsimp only [Function.comp_def]
    rw [add_sub_add_right_eq_sub, ← map_sub, ← toEuclideanLin_mul_apply, hU1,
      toEuclideanLin_mul_apply]
  rw [aeMomPopEstimator_def, hmap_inner, popThirdMomentVec_map_orthogonal μ_w hU_orth, hcov, hU2,
    toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply Uᵀ U,
    (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hU_orth, toEuclideanLin_one_apply,
    aeMomPopEstimator_def]

/-- **Affine equivariance of $\hat{\boldsymbol{\theta}}_{\mathrm{R}}$
(`main.tex` line 288)**: for any sample with positive-definite sample covariance,
$\hat{\boldsymbol{\theta}}_{\mathrm{R}}(\mathbf{A}^\top \mathbf{x}_i + \mathbf{b}) =
  \mathbf{A}^{-1}\hat{\boldsymbol{\theta}}_{\mathrm{R}}(\mathbf{x}_i)$. -/
theorem aeMomSampleEstimator_affineEquivariant {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (hC : (sampleCovMatrix x).PosDef)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin p)) :
    aeMomSampleEstimator (fun i ↦ Aᵀ.toEuclideanLin (x i) + b) =
      A⁻¹.toEuclideanLin (aeMomSampleEstimator x) :=
  whiteningEstimator_affineEquivariant
    (fun y _ hO ↦ sampleThirdMomentVec_orthogonal y hO) x hC hA b

/-- **Fisher consistency of $\boldsymbol{\theta}_{\mathrm{R}}$ (`\label{lem:fc_method_of_moments}`,
`main.tex` lines 273–278)**: for the two-component Gaussian location mixture
$\alpha_1 \mathcal{N}_p(\boldsymbol{\mu}_1, \boldsymbol{\Sigma}) +
  \alpha_2 \mathcal{N}_p(\boldsymbol{\mu}_2, \boldsymbol{\Sigma})$
with $\boldsymbol{\mu}_1 \ne \boldsymbol{\mu}_2$ and $\boldsymbol{\Sigma} > \mathbf{0}$,
$$\boldsymbol{\theta}_{\mathrm{R}}(\mathbf{x}) =
  \frac{\beta \gamma \tau}{(1 + \beta \tau)^2} \boldsymbol{\theta}.$$ -/
theorem aeMomPopEstimator_fisherConsistent {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    let h : EuclideanSpace ℝ (Fin p) := μ₂ - μ₁
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := mahalanobisTau h S
    aeMomPopEstimator (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) =
      (β * γ * τ / (1 + β * τ) ^ 2) • discriminantDir h S := by
  dsimp only
  set h : EuclideanSpace ℝ (Fin p) := μ₂ - μ₁
  set μ := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S
  set β := mixtureBeta α₁ α₂; set γ := mixtureGamma α₁ α₂; set τ := mahalanobisTau h S
  set m : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S).toEuclideanLin h
  have hh : h ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hm : m ≠ 0 := posDefInvSqrt_toEuclideanLin_ne_zero hh hS
  have hβ : 0 ≤ β := mul_nonneg hα₁ hα₂
  have hτ : 0 < τ := mahalanobisTau_pos hh hS
  have h1βτ : 0 < 1 + β * τ := by nlinarith
  have hm_sq : ‖m‖ ^ 2 = τ := norm_sq_posDefInvSqrt_toEuclideanLin_eq_mahalanobisTau h hS
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  have hprob_z : IsProbabilityMeasure μ_z :=
    isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m) (α₁ • m) 1
  have hmemLp_z : MemLp id 2 μ_z := memLp_id_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1 2
  have hcov_z_eq : popCovMatrix μ_z =
      (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp :=
    cov_x hα₁ hα₂ hsum m Matrix.PosSemidef.one
  have hcov_z_pd : (popCovMatrix μ_z).PosDef := hcov_z_eq ▸ posDef_one_add_smul_vecMulVec m hβ
  have hS_sqrt_symm : (covSqrt S)ᵀ = covSqrt S := isSymm_covSqrt S
  have hS_sqrt_inv : (covSqrt S)⁻¹ = posDefInvSqrt S := by rw [posDefInvSqrt_def]
  have hμ_from_z : μ = μ_z.map (fun z ↦ (covSqrt S).toEuclideanLin z + popMeanVec μ) := by
    have hS_sqrt_mul : covSqrt S * 1 * (covSqrt S)ᵀ = S := by
      rw [Matrix.mul_one, hS_sqrt_symm, hS.posSemidef.covSqrt_mul_self]
    have hmean_μ : popMeanVec μ = α₁ • μ₁ + α₂ • μ₂ :=
      popMeanVec_gaussianLocationMixture hα₁ hα₂ μ₁ μ₂ S
    have hm1 : (covSqrt S).toEuclideanLin (-α₂ • m) + popMeanVec μ = μ₁ := by
      rw [map_smul, covSqrt_toEuclideanLin_posDefInvSqrt_eq_self h hS, hmean_μ]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h]
      linear_combination μ₁ i * hsum
    have hm2 : (covSqrt S).toEuclideanLin (α₁ • m) + popMeanVec μ = μ₂ := by
      rw [map_smul, covSqrt_toEuclideanLin_posDefInvSqrt_eq_self h hS, hmean_μ]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h]
      linear_combination μ₂ i * hsum
    rw [map_affine_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) Matrix.PosSemidef.one
      (covSqrt S) (popMeanVec μ), hm1, hm2, hS_sqrt_mul]
  have hae_step :
      aeMomPopEstimator μ = (posDefInvSqrt S).toEuclideanLin (aeMomPopEstimator μ_z) := by
    rw [hμ_from_z]
    have h0 := aeMomPopEstimator_affineEquivariant hmemLp_z hcov_z_pd hS.posDef_covSqrt.isUnit
      (popMeanVec μ)
    simpa only [hS_sqrt_symm, hS_sqrt_inv] using h0
  set A_z : Matrix (Fin p) (Fin p) ℝ := posDefInvSqrt (popCovMatrix μ_z)
  have hAz_eq : A_z = posDefInvSqrt
      ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp) := by
    rw [show A_z = posDefInvSqrt (popCovMatrix μ_z) from rfl, hcov_z_eq]
  have hAz_m : A_z.toEuclideanLin m = (Real.sqrt (1 + β * τ))⁻¹ • m := by
    rw [hAz_eq, toEuclideanLin_posDefInvSqrt_one_add_smul_vecMulVec_self m hβ, hm_sq]
  have hAz_sq_posDef : (A_z * 1 * A_zᵀ).PosDef := by
    rw [Matrix.mul_one, (hcov_z_pd.isSymm_posDefInvSqrt).eq, hcov_z_pd.posDefInvSqrt_mul_self]
    exact hcov_z_pd.inv
  have hmap_zw :
      μ_z.map (fun z ↦ A_z.toEuclideanLin (z - popMeanVec μ_z)) =
        gaussianLocationMixture α₁ α₂
          (-α₂ • ((Real.sqrt (1 + β * τ))⁻¹ • m))
          (α₁ • ((Real.sqrt (1 + β * τ))⁻¹ • m))
          (A_z * 1 * A_zᵀ) := by
    have hmean_z : popMeanVec μ_z = 0 := popMeanVec_gaussianLocationMixture_centered hα₁ hα₂ m 1
    rw [hmean_z]
    have h0 := map_affine_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) Matrix.PosSemidef.one
      A_z 0
    simpa only [sub_zero, add_zero, map_smul, hAz_m] using h0
  have hs_pos : 0 < Real.sqrt (1 + β * τ) := Real.sqrt_pos.mpr h1βτ
  have hpow3 : (1 + β * τ) ^ ((3 : ℝ) / 2) = (1 + β * τ) * Real.sqrt (1 + β * τ) := by
    have h32 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add h1βτ, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq_s : Real.sqrt (1 + β * τ) ^ 2 = 1 + β * τ := Real.sq_sqrt h1βτ.le
  have hc₃_zw :
      popThirdMomentVec (μ_z.map (fun z ↦ A_z.toEuclideanLin (z - popMeanVec μ_z))) =
        (β * γ * (τ / (1 + β * τ) ^ ((3 : ℝ) / 2))) • m := by
    rw [hmap_zw, popThirdMomentVec_gaussianLocationMixture_centered hα₁ hα₂ hsum
      ((Real.sqrt (1 + β * τ))⁻¹ • m) hAz_sq_posDef.posSemidef, smul_smul]
    congr 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, hm_sq, hpow3]
    field_simp [hs_pos.ne', h1βτ.ne']; linear_combination -β * γ * hsq_s
  have hae_z : aeMomPopEstimator μ_z = (β * γ * τ / (1 + β * τ) ^ 2) • m := by
    rw [aeMomPopEstimator_def]
    change A_z.toEuclideanLin (popThirdMomentVec
      (μ_z.map (fun z ↦ A_z.toEuclideanLin (z - popMeanVec μ_z)))) = _
    rw [hc₃_zw, map_smul, hAz_m, smul_smul, hpow3]; congr 1
    field_simp [hs_pos.ne', h1βτ.ne']; linear_combination -β * γ * hsq_s
  rw [hae_step, hae_z, map_smul, posDefInvSqrt_toEuclideanLin_posDefInvSqrt_eq_discriminantDir h hS]

/-- Centered specialization of `aeMomPopEstimator_fisherConsistent` for
$\boldsymbol{\mu}_1 = -\alpha_2 \mathbf{h}$ and $\boldsymbol{\mu}_2 = \alpha_1 \mathbf{h}$. -/
theorem aeMomPopEstimator_fisherConsistent_centered {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := mahalanobisTau h S
    aeMomPopEstimator (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) =
      (β * γ * τ / (1 + β * τ) ^ 2) • discriminantDir h S := by
  have hdiff : α₁ • h - (-α₂ • h) = h := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linear_combination h i * hsum
  have hne : -α₂ • h ≠ α₁ • h := fun hEq ↦ hh (by rw [← hdiff, hEq, sub_self])
  simpa only [hdiff] using aeMomPopEstimator_fisherConsistent hα₁ hα₂ hsum hne hS

/-- **Whitened third-moment identity (`\label{lemma:lemma2}`, `main.tex` lines 1289–1294)**:
for $\mathbf{x} \sim \alpha_1 \mathcal{N}_p(-\alpha_2 \mathbf{m}, \mathbf{I}_p) +
  \alpha_2 \mathcal{N}_p(\alpha_1 \mathbf{m}, \mathbf{I}_p)$ with
$\mathbf{A} := \mathbf{C}_2(\mathbf{x})^{-1/2}$, $\tau := \|\mathbf{m}\|^2$, and
$\Delta^2 := (1 + \beta \tau)^{-1}$,
$$\mathrm{E}[\mathbf{x}\mathbf{x}^\top \mathbf{A}^2 \mathbf{x}] =
  \beta \gamma \Delta^2 \tau \mathbf{m}.$$ -/
theorem integral_mulVec_posDefInvSqrt_sq_mulVec {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    (m : EuclideanSpace ℝ (Fin p)) :
    let μ := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let A := posDefInvSqrt (popCovMatrix μ)
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    ∫ x, (x.ofLp ⬝ᵥ ((A ^ 2) *ᵥ x.ofLp)) • x ∂μ =
      (β * γ * ((1 + β * τ)⁻¹ * τ)) • m := by
  dsimp only
  set μ := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set A := posDefInvSqrt (popCovMatrix μ)
  set β := mixtureBeta α₁ α₂; set γ := mixtureGamma α₁ α₂; set τ := ‖m‖ ^ 2
  have hβ : 0 ≤ β := mul_nonneg hα₁ hα₂
  have h1βτ : 0 < 1 + β * τ := by nlinarith [sq_nonneg ‖m‖]
  have hcov : popCovMatrix μ =
      (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp :=
    cov_x hα₁ hα₂ hsum m Matrix.PosSemidef.one
  have hcov_pd : (popCovMatrix μ).PosDef := hcov ▸ posDef_one_add_smul_vecMulVec m hβ
  have hA_sq : A ^ 2 = (popCovMatrix μ)⁻¹ := by rw [sq]; exact hcov_pd.posDefInvSqrt_mul_self
  have hA2_symm : (A ^ 2).IsSymm := by
    rw [hA_sq]; exact Matrix.isHermitian_iff_isSymm.mp hcov_pd.inv.isHermitian
  have hA2_m : (A ^ 2) *ᵥ m.ofLp = (1 + β * τ)⁻¹ • m.ofLp := by
    rw [hA_sq, hcov, inv_one_add_smul_vecMulVec m hβ, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
    have hvm : Matrix.vecMulVec m.ofLp m.ofLp *ᵥ m.ofLp = τ • m.ofLp := by
      ext j; simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, mul_assoc,
        ← Finset.mul_sum, τ]
      have hm_sq : ∑ k : Fin p, m.ofLp k * m.ofLp k = ‖m‖ ^ 2 := by
        change m.ofLp ⬝ᵥ m.ofLp = ‖m‖ ^ 2
        rw [← inner_eq_dotProduct_ofLp, real_inner_self_eq_norm_sq]
      rw [hm_sq]; change m.ofLp j * ‖m‖ ^ 2 = (‖m‖ ^ 2 • m.ofLp) j
      simp [smul_eq_mul, mul_comm]
    rw [hvm, smul_smul]; ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hcoef : 1 - β / (1 + β * τ) * τ = (1 + β * τ)⁻¹ := by field_simp [h1βτ.ne']; ring
    rw [← hcoef]; ring
  let T_A2 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (A ^ 2)
  have hint_x3 : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      (x.ofLp ⬝ᵥ ((A ^ 2) *ᵥ x.ofLp)) • x) μ := by
    refine memLp_one_iff_integrable.mp
      (memLp_of_norm_le_pow_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1 1
        (by fun_prop) (C := ‖T_A2‖ + 1) (d := 3) fun x ↦ ?_)
    have hquad : |x.ofLp ⬝ᵥ ((A ^ 2) *ᵥ x.ofLp)| ≤ ‖T_A2‖ * ‖x‖ ^ 2 := by
      have h1 : x.ofLp ⬝ᵥ ((A ^ 2) *ᵥ x.ofLp) = ⟪x, T_A2 x⟫ := by
        rw [inner_eq_dotProduct_ofLp, Matrix.toEuclideanCLM_apply, toEuclideanLin_ofLp_eq]
      rw [h1]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (T_A2.le_opNorm x) (norm_nonneg x)).trans_eq (by ring))
    rw [norm_smul, Real.norm_eq_abs]; have hx0 := norm_nonneg x; have hA0 := norm_nonneg T_A2
    nlinarith [sq_nonneg ‖x‖]
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin p) (Fin p × Fin p) ℝ) :=
    TopologicalSpace.pseudoMetrizableSpace_pi
  have hint_kron : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      Matrix.vecMulVec x.ofLp (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2)) μ := by
    rw [integrable_matrix_iff]; intro i kl
    refine integrable_gaussianLocationMixture α₁ α₂ ?_ ?_ <;>
      exact integrable_of_eval_mvPolynomial_eq _ 1
        (MvPolynomial.X i * (MvPolynomial.X kl.1 * MvPolynomial.X kl.2))
        fun x ↦ by simp [Matrix.vecMulVec_apply]
  ext i
  have hproj : (∫ x, (x.ofLp ⬝ᵥ ((A ^ 2) *ᵥ x.ofLp)) • x ∂μ).ofLp i =
      ∫ x, ((x.ofLp ⬝ᵥ ((A ^ 2) *ᵥ x.ofLp)) • x).ofLp i ∂μ := by
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_x3).symm
  have hcoord_eq :
      (fun x : EuclideanSpace ℝ (Fin p) ↦ ((x.ofLp ⬝ᵥ ((A ^ 2) *ᵥ x.ofLp)) • x).ofLp i) =
      fun x ↦ ∑ kl : Fin p × Fin p, (A ^ 2) kl.1 kl.2 *
        (Matrix.vecMulVec x.ofLp (fun rs : Fin p × Fin p ↦ x rs.1 * x rs.2) i kl) := by
    ext x; simp only [PiLp.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
      Matrix.vecMulVec_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hA2_symm.apply l k]; ring
  rw [hproj, hcoord_eq, integral_finsetSum _ fun kl _ ↦
    ((integrable_matrix_iff.mp hint_kron) i kl).const_mul ((A ^ 2) kl.1 kl.2)]
  simp_rw [integral_const_mul, ← integral_matrix_apply hint_kron i]
  rw [cov_x_kronecker hα₁ hα₂ hsum m Matrix.PosSemidef.one]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, PiLp.smul_apply,
    Fintype.sum_prod_type]
  have h1 : m.ofLp ⬝ᵥ ((A ^ 2) *ᵥ m.ofLp) = (1 + β * τ)⁻¹ * τ := by
    rw [hA2_m, dotProduct_smul, smul_eq_mul, ← inner_eq_dotProduct_ofLp, real_inner_self_eq_norm_sq]
  calc
    ∑ k : Fin p, ∑ l : Fin p, (A ^ 2) k l * (β * γ * (m.ofLp i * (m.ofLp k * m.ofLp l)))
        = (β * γ) * ((m.ofLp ⬝ᵥ ((A ^ 2) *ᵥ m.ofLp)) * m.ofLp i) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = (β * γ * ((1 + β * τ)⁻¹ * τ)) * m.ofLp i := by rw [h1]; ring

end AEMethodOfMoments

/-! ### 5. Limiting Covariance Form and
Whitening Linearization Shortcut -/

section LimitingCovarianceAndShortcut

/-- Linear image of a sequence converging in distribution to a centered multivariate Gaussian
converges in distribution to `multivariateGaussian 0 (M * Λ * Mᵀ)`. -/
theorem tendstoInDistribution_toEuclideanLin_multivariateGaussian {p q : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin p)}
    {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosSemidef)
    (hX : TendstoInDistribution X atTop id P (multivariateGaussian 0 Λ))
    (M : Matrix (Fin q) (Fin p) ℝ) :
    TendstoInDistribution (fun n ω ↦ M.toEuclideanLin (X n ω)) atTop id P
      (multivariateGaussian 0 (M * Λ * Mᵀ)) := by
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    M.toEuclideanLin.toContinuousLinearMap
  have h1 := hX.continuous_comp (g := fun v ↦ L v) L.continuous
  have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) Λ).map
      (fun v : EuclideanSpace ℝ (Fin p) ↦ M.toEuclideanLin v) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) (M * Λ * Mᵀ) := by
    have h0 := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin p)) hΛ M 0
    simpa only [add_zero, map_zero] using h0
  refine ⟨h1.forall_aemeasurable, aemeasurable_id, ?_⟩
  have ht := h1.tendsto
  have h_rhs : (⟨Measure.map id (multivariateGaussian 0 (M * Λ * Mᵀ)),
      inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin q))) =
      ⟨Measure.map ((fun v ↦ L v) ∘ id) (multivariateGaussian 0 Λ),
        inferInstance⟩ := by
    ext : 1
    simp only [Measure.map_id, Function.comp_id]
    exact hmap.symm
  rw [h_rhs]
  exact ht

/-- Delta-method asymptotic normality for unit-normalized estimators:
if $\sqrt{n}(Y_n - B\boldsymbol{\theta}) \rightsquigarrow
\mathcal{N}_p(\mathbf{0}, \boldsymbol{\Lambda})$
with $B > 0$ and $\boldsymbol{\theta} \ne \mathbf{0}$, then
$\sqrt{n}(\|Y_n\|^{-1} Y_n - \|\boldsymbol{\theta}\|^{-1} \boldsymbol{\theta}) \rightsquigarrow
\mathcal{N}_p(\mathbf{0}, \mathbf{D} \boldsymbol{\Lambda} \mathbf{D}^\top)$
with $\mathbf{D} = (B \|\boldsymbol{\theta}\|)^{-1} \mathbf{Q}_{\boldsymbol{\theta}}$. -/
theorem norm_inv_smul_tendstoInDistribution_of_smul_sub {p : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {Y : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin p)}
    (hY_meas : ∀ n, AEMeasurable (Y n) (P n))
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ≠ 0) {B : ℝ} (hB : 0 < B)
    {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosSemidef)
    (hY : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n • (Y n ω - B • θ)) atTop id P
      (multivariateGaussian 0 Λ)) :
    let D : Matrix (Fin p) (Fin p) ℝ := (B * ‖θ‖)⁻¹ • orthComplProjMatrix θ
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n • (‖Y n ω‖⁻¹ • Y n ω - ‖θ‖⁻¹ • θ)) atTop id P
      (multivariateGaussian 0 (D * Λ * Dᵀ)) := by
  dsimp only
  set D : Matrix (Fin p) (Fin p) ℝ := (B * ‖θ‖)⁻¹ • orthComplProjMatrix θ
  have hY_bigO : IsBigOInProb P (fun (n : ℕ) ω ↦ Real.sqrt n • (Y n ω - B • θ)) :=
    IsBigOInProb.of_tendstoInDistribution hY
  have hlin0 := isLittleOInProb_sqrt_norm_inv_smul_sub hθ hB hY_bigO
  have hlin : IsLittleOInProb P (fun (n : ℕ) ω ↦
      Real.sqrt n • (‖Y n ω‖⁻¹ • Y n ω - ‖θ‖⁻¹ • θ) -
        D.toEuclideanLin (Real.sqrt n • (Y n ω - B • θ))) := by
    refine hlin0.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    dsimp only [D]
    rw [orthComplProjMatrix_def, lineProjMatrix_def, Matrix.toEuclideanLin]
    simp only [Matrix.toLpLin_apply]
    rw [Matrix.smul_mulVec]
    ext i; rfl
  have hgauss := tendstoInDistribution_toEuclideanLin_multivariateGaussian hΛ hY D
  have hnorm_meas : Measurable (fun v : EuclideanSpace ℝ (Fin p) ↦ ‖v‖⁻¹ • v) :=
    (continuous_norm.measurable.inv).smul measurable_id
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ Real.sqrt n • (‖Y n ω‖⁻¹ • Y n ω - ‖θ‖⁻¹ • θ)) (P n) := fun n ↦
    AEMeasurable.const_smul
      ((hnorm_meas.comp_aemeasurable (hY_meas n)).sub aemeasurable_const) (Real.sqrt n)
  exact TendstoInDistribution.of_isLittleOInProb_sub hgauss hmeas hlin

end LimitingCovarianceAndShortcut

end Papers.arxiv_2508_02412
