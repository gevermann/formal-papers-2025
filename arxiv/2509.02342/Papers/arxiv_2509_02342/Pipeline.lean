module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ksenia Slepova, Ivan Etoku Oiye, Martin B.
   van Gijzen, "Multi-stage PDE-based image processing techniques for noisy MRI scans",
   arXiv:2509.02342, https://arxiv.org/abs/2509.02342v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02342.Smoothing
public import Papers.arxiv_2509_02342.Variational

/-!
# Basic and Modified Multi-Stage PDE-Based MRI Processing Pipelines

This module formalizes under standard Lean axioms the complete end-to-end basic and modified
multi-stage PDE-based image processing pipelines for reconstructing, denoising, enhancing, and
segmenting noisy two-dimensional MRI scans on `PixelGrid2D H W`.

1. **Spatial MRI Reconstruction Bridge and Coupled Single-Step ADMM + Picard Update**:
   We embed real spatial pixel arrays `PixelGrid2D H W → ℝ` into the complex Euclidean frequency
   carrier `EuclideanSpace ℂ (PixelGrid2D H W)` via `realImageToComplex` and extract real spatial
   intensities from the inverse unitary two-dimensional discrete Fourier transform via
   `mriSpatialReconstruct`. We prove squared-norm preservation, exact spatial recovery for noiseless
   k-space data, the orthogonal real/imaginary Parseval residual identity, and the spatial
   squared-error bound for noisy complex k-space measurements. We then formalize the coupled
   single-step reconstruction-denoising update (`coupledAdmmVStep` followed by
   `coupledAdmmPicardStep`), proving unique global optimality of the closed-form `v`-update on the
   complex k-space ADMM `v`-subproblem, unique solvability of the elastic-net lagged-diffusivity
   Picard substep, and exact reduction to `basicElasticNetStep` at zero initial multiplier.
2. **Basic Multi-Stage Pipeline**:
   We formalize `basicElasticNetFilter`, `basicElasticNetStep`, `basicPipelineClusters`, the
   background-removed and histogram-equalized Stage-2 enhancement pipeline (`basicEnhancedImage`,
   `basicEnhancedClusters`), and the morphologically closed binary foreground segmentation
   `basicForegroundMask`. Under `IsAdmissiblePipelineParams`, we prove symmetric positive
   definiteness (`Matrix.PosDef`) and unique solvability at every step, `[0, 1]` intensity-scaling
   invariance, monotone and strict Vogel–Oman decrease of `discreteElasticNetEnergy`, cluster
   partition validity, and morphological closure and extensivity of `basicForegroundMask`.
3. **Modified Multi-Stage Pipeline (Iterative Presegmentation + Gaussian Smoothing + Diffusion)**:
   We formalize the smoothed presegmented conductance operator `modifiedConductanceMatrix`, the
   single-step presegmented-diffusion operator `modifiedElasticNetStep`, the `m`-step iterative
   presegmentation-diffusion filter `modifiedElasticNetFilter`, `modifiedPipelineClusters`, and
   `modifiedForegroundMask`. Under `IsAdmissiblePipelineParams` and `Monotone bPre`, we prove
   symmetric positive definiteness and unique solvability at every iteration, `[0, 1]` bounds for
   both the smoothed presegmented guide image and all filtered iterates `m : ℕ`, final cluster
   partition validity, and morphological closure.
4. **Analytical Edge-Jump Contrast Amplification**:
   We prove `elasticNetRegDiffusivity_edge_jump_strict_lt` and its two-dimensional pixel-grid
   conductance specialization `gridConductanceMatrix_presegmented_edge_jump_gt`, establishing that
   eliminating intra-region gradient noise (`δ > 0 → 0`) while preserving or restoring boundary
   step contrast (`g_edge_noisy ≤ Δ`) strictly amplifies the diffusivity and conductance transition
   jump between object interiors and object boundaries independently of `K`.
5. **Experimental Parameter Admissibility and Joint `PixelGrid2D 4 4` Non-Vacuity**:
   We verify `IsAdmissiblePipelineParams` across all distinct experimental parameter settings
   (`isAdmissiblePipelineParams_appendixA`) and construct a non-degenerate `4 × 4` synthetic 2D MRI
   phantom (`syntheticGrid4x4GT`, `syntheticCleanImage4x4`, `syntheticKSpace4x4`), proving in
   `exists_nondegenerate_mri_pipeline_witness` simultaneous k-space reconstruction, non-constant
   variance (`0 < sdam`), SPD Picard operators, `[0, 1]` invariance, nontrivial strict energy
   descent, well-guarded segmentation metrics, and exact ground-truth recovery
   (`jaccardScore = 1`, `diceCoeff = 1`, `segAccuracy = 1`) for both pipelines.

## Main declarations

* `Papers.arxiv_2509_02342.IsAdmissiblePipelineParams`,
  `Papers.arxiv_2509_02342.isAdmissiblePipelineParams_appendixA`: admissibility predicate for
  pipeline parameters `(K, dp, ε, η, h, σ)` and verification of the experimental parameter table.
* `Papers.arxiv_2509_02342.realImageToComplex`,
  `Papers.arxiv_2509_02342.mriSpatialReconstruct`,
  `Papers.arxiv_2509_02342.mriSpatialReconstruct_dft2D_realImageToComplex`,
  `Papers.arxiv_2509_02342.sum_sq_mriSpatialReconstruct_sub_le`,
  `Papers.arxiv_2509_02342.coupledAdmmVStep`,
  `Papers.arxiv_2509_02342.coupledAdmmPicardStep`: k-space embedding, inverse 2D DFT spatial
  reconstruction, Parseval error bound, and coupled single-step ADMM + Picard update.
* `Papers.arxiv_2509_02342.basicElasticNetFilter`,
  `Papers.arxiv_2509_02342.basicElasticNetStep`,
  `Papers.arxiv_2509_02342.basicPipelineClusters`,
  `Papers.arxiv_2509_02342.basicEnhancedImage`,
  `Papers.arxiv_2509_02342.basicEnhancedClusters`,
  `Papers.arxiv_2509_02342.basicForegroundMask`: basic multi-stage filtering, enhancement, and
  segmentation operators with SPD, `[0, 1]`, energy-descent, partition, and closure theorems.
* `Papers.arxiv_2509_02342.modifiedConductanceMatrix`,
  `Papers.arxiv_2509_02342.modifiedElasticNetStep`,
  `Papers.arxiv_2509_02342.modifiedElasticNetFilter`,
  `Papers.arxiv_2509_02342.modifiedPipelineClusters`,
  `Papers.arxiv_2509_02342.modifiedForegroundMask`: modified iterative presegmentation-diffusion
  pipeline and its SPD, guide/iterate `[0, 1]`, partition, and closure guarantees.
* `Papers.arxiv_2509_02342.elasticNetRegDiffusivity_edge_jump_strict_lt`,
  `Papers.arxiv_2509_02342.gridConductanceMatrix_presegmented_edge_jump_gt`: analytical
  diffusivity and grid-conductance edge-jump amplification under presegmentation.
* `Papers.arxiv_2509_02342.syntheticGrid4x4GT`,
  `Papers.arxiv_2509_02342.syntheticCleanImage4x4`,
  `Papers.arxiv_2509_02342.syntheticKSpace4x4`,
  `Papers.arxiv_2509_02342.exists_nondegenerate_mri_pipeline_witness`: non-degenerate `4 × 4`
  synthetic MRI phantom and joint end-to-end non-vacuity witness.

## Source correspondence

* `slepova_jcam.tex`:
  - Section 2.1.1 (lines 333–339): `[0, 1]` image scaling convention, `ε = 10⁻⁴`, and `0 < K`.
  - Section 3.1 (lines 380–386) and Section 3.3 (, ,
    lines 420–440): `realImageToComplex`, `mriSpatialReconstruct`,
    `mriSpatialReconstruct_dft2D_realImageToComplex`, `sum_sq_mriSpatialReconstruct_sub_le`,
    `coupledAdmmVStep`, `existsUnique_coupledAdmmVStep_kspace_min`.
  - Section 3.5 (, lines 459–473): `coupledAdmmPicardStep`,
    `basicElasticNetFilter`, `basicElasticNetStep`, `basicPipelineClusters`, `basicEnhancedImage`,
    `basicEnhancedClusters`, `basicForegroundMask`, and associated SPD, `[0, 1]`, energy-descent,
    partition, and morphological-closing theorems.
  - Section 4 (, lines 771–784) and Section 5 (, line 1017):
    `modifiedConductanceMatrix`, `modifiedElasticNetStep`, `modifiedElasticNetFilter`,
    `modifiedPipelineClusters`, `modifiedForegroundMask`,
    `elasticNetRegDiffusivity_edge_jump_strict_lt`, and
    `gridConductanceMatrix_presegmented_edge_jump_gt`.
  - Appendix A (, lines 1025–1057, Table ):
    `IsAdmissiblePipelineParams`, `isAdmissiblePipelineParams_appendixA`, and
    `exists_nondegenerate_mri_pipeline_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2509_02342

/-! ### Admissible pipeline parameter regime -/

section PipelineParameters

/-- Admissibility predicate for the PDE-based MRI processing pipeline parameters: positive
diffusion asymptote `0 < K`, generalized elastic-net power `0 < dp < 2`, positive diffusivity
regularization `0 < ε`, positive fidelity weight `0 < η`, positive finite-difference grid spacing
`0 < h`, and positive Gaussian smoothing standard deviation `0 < σ`. -/
def IsAdmissiblePipelineParams (K dp ε η h σ : ℝ) : Prop :=
  0 < K ∧ 0 < dp ∧ dp < 2 ∧ 0 < ε ∧ 0 < η ∧ 0 < h ∧ 0 < σ
/-- Definitional unfolding of `IsAdmissiblePipelineParams`. -/
theorem isAdmissiblePipelineParams_def (K dp ε η h σ : ℝ) :
    IsAdmissiblePipelineParams K dp ε η h σ =
      (0 < K ∧ 0 < dp ∧ dp < 2 ∧ 0 < ε ∧ 0 < η ∧ 0 < h ∧ 0 < σ) := rfl
@[simp, grind =]
theorem isAdmissiblePipelineParams_iff {K dp ε η h σ : ℝ} :
    IsAdmissiblePipelineParams K dp ε η h σ ↔
      0 < K ∧ 0 < dp ∧ dp < 2 ∧ 0 < ε ∧ 0 < η ∧ 0 < h ∧ 0 < σ := Iff.rfl
/-- Strict positivity `0 < K` from `IsAdmissiblePipelineParams`. -/
theorem IsAdmissiblePipelineParams.K_pos {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) : 0 < K := hp.1
/-- Nonnegativity `0 ≤ K` from `IsAdmissiblePipelineParams`. -/
theorem IsAdmissiblePipelineParams.K_nonneg {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) : 0 ≤ K := hp.1.le
/-- Strict positivity `0 < dp` from `IsAdmissiblePipelineParams`. -/
theorem IsAdmissiblePipelineParams.dp_pos {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) : 0 < dp := hp.2.1
/-- Nonnegativity `0 ≤ dp` from `IsAdmissiblePipelineParams`. -/
theorem IsAdmissiblePipelineParams.dp_nonneg {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) : 0 ≤ dp := hp.2.1.le
/-- Upper bound `dp < 2` from `IsAdmissiblePipelineParams`. -/
theorem IsAdmissiblePipelineParams.dp_lt_two {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) : dp < 2 := hp.2.2.1
/-- Strict positivity `0 < ε` from `IsAdmissiblePipelineParams`. -/
theorem IsAdmissiblePipelineParams.eps_pos {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) : 0 < ε := hp.2.2.2.1
/-- Strict positivity `0 < η` from `IsAdmissiblePipelineParams`. -/
theorem IsAdmissiblePipelineParams.eta_pos {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) : 0 < η := hp.2.2.2.2.1
/-- Strict positivity `0 < h` from `IsAdmissiblePipelineParams`. -/
theorem IsAdmissiblePipelineParams.h_pos {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) : 0 < h := hp.2.2.2.2.2.1
/-- Strict positivity `0 < σ` from `IsAdmissiblePipelineParams`. -/
theorem IsAdmissiblePipelineParams.sigma_pos {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) : 0 < σ := hp.2.2.2.2.2.2

end PipelineParameters

/-! ### Stage 1a: Spatial MRI reconstruction bridge and coupled ADMM + Picard update -/

section SpatialReconstructionAndADMM

/-- Embed a real two-dimensional spatial image `u : PixelGrid2D H W → ℝ` into the complex Euclidean
carrier `EuclideanSpace ℂ (PixelGrid2D H W)` for unitary 2D Fourier transform operations. -/
noncomputable def realImageToComplex {H W : ℕ} (u : PixelGrid2D H W → ℝ) :
    EuclideanSpace ℂ (PixelGrid2D H W) :=
  WithLp.toLp 2 fun p ↦ (u p : ℂ)
/-- Definitional unfolding of `realImageToComplex`. -/
theorem realImageToComplex_def {H W : ℕ} (u : PixelGrid2D H W → ℝ) :
    realImageToComplex u = WithLp.toLp 2 fun p ↦ (u p : ℂ) := rfl
@[simp, grind =]
theorem realImageToComplex_apply {H W : ℕ} (u : PixelGrid2D H W → ℝ) (p : PixelGrid2D H W) :
    (realImageToComplex u).ofLp p = (u p : ℂ) := rfl
/-- Zero-preservation of `realImageToComplex`. -/
@[simp]
theorem realImageToComplex_zero {H W : ℕ} :
    realImageToComplex (0 : PixelGrid2D H W → ℝ) = 0 := by ext p; simp
/-- Additivity of `realImageToComplex`. -/
theorem realImageToComplex_add {H W : ℕ} (u v : PixelGrid2D H W → ℝ) :
    realImageToComplex (u + v) = realImageToComplex u + realImageToComplex v := by ext p; simp
/-- Subtraction compatibility of `realImageToComplex`. -/
theorem realImageToComplex_sub {H W : ℕ} (u v : PixelGrid2D H W → ℝ) :
    realImageToComplex (u - v) = realImageToComplex u - realImageToComplex v := by ext p; simp
/-- Real scalar-multiplication compatibility of `realImageToComplex`. -/
theorem realImageToComplex_smul {H W : ℕ} (c : ℝ) (u : PixelGrid2D H W → ℝ) :
    realImageToComplex (c • u) = (c : ℂ) • realImageToComplex u := by ext p; simp
/-- Injectivity of `realImageToComplex`. -/
theorem realImageToComplex_injective {H W : ℕ} :
    Function.Injective (@realImageToComplex H W) := fun _ _ huv ↦
  funext fun p ↦ Complex.ofReal_injective (congr_fun (congr_arg WithLp.ofLp huv) p)

/-- Squared Euclidean norm preservation `‖realImageToComplex u‖ ^ 2 = ∑ p, (u p) ^ 2`. -/
theorem norm_realImageToComplex_sq {H W : ℕ} (u : PixelGrid2D H W → ℝ) :
    ‖realImageToComplex u‖ ^ 2 = ∑ p : PixelGrid2D H W, (u p) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change ‖((realImageToComplex u).ofLp p)‖ ^ 2 = (u p) ^ 2
  rw [realImageToComplex_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Squared Parseval energy identity for the 2D unitary DFT of a real image. -/
theorem norm_dft2D_realImageToComplex_sq {H W : ℕ} [NeZero H] [NeZero W]
    (u : PixelGrid2D H W → ℝ) :
    ‖dft2DLinearIsometryEquiv H W (realImageToComplex u)‖ ^ 2 =
      ∑ p : PixelGrid2D H W, (u p) ^ 2 := by
  rw [LinearIsometryEquiv.norm_map, norm_realImageToComplex_sq]

/-- Reconstruct a real two-dimensional spatial MRI image from frequency-domain k-space measurements
`f : EuclideanSpace ℂ (PixelGrid2D H W)` by taking the real part of `(dft2DLinearIsometryEquiv H
W).symm f`. -/
noncomputable def mriSpatialReconstruct {H W : ℕ} [NeZero H] [NeZero W]
    (f : EuclideanSpace ℂ (PixelGrid2D H W)) : PixelGrid2D H W → ℝ :=
  fun p ↦ (((dft2DLinearIsometryEquiv H W).symm f).ofLp p).re
/-- Function-level unfolding of `mriSpatialReconstruct`. -/
theorem mriSpatialReconstruct_def {H W : ℕ} [NeZero H] [NeZero W]
    (f : EuclideanSpace ℂ (PixelGrid2D H W)) :
    mriSpatialReconstruct f = fun p ↦ (((dft2DLinearIsometryEquiv H W).symm f).ofLp p).re := rfl
@[simp, grind =]
theorem mriSpatialReconstruct_apply {H W : ℕ} [NeZero H] [NeZero W]
    (f : EuclideanSpace ℂ (PixelGrid2D H W)) (p : PixelGrid2D H W) :
    mriSpatialReconstruct f p = (((dft2DLinearIsometryEquiv H W).symm f).ofLp p).re := rfl
/-- Zero k-space measurements reconstruct to the zero spatial image. -/
@[simp]
theorem mriSpatialReconstruct_zero {H W : ℕ} [NeZero H] [NeZero W] :
    mriSpatialReconstruct (0 : EuclideanSpace ℂ (PixelGrid2D H W)) = 0 := by ext p; simp
/-- Additivity of `mriSpatialReconstruct` with respect to k-space superposition. -/
theorem mriSpatialReconstruct_add {H W : ℕ} [NeZero H] [NeZero W]
    (f₁ f₂ : EuclideanSpace ℂ (PixelGrid2D H W)) :
    mriSpatialReconstruct (f₁ + f₂) = mriSpatialReconstruct f₁ + mriSpatialReconstruct f₂ := by
  ext p; simp [map_add]
/-- Subtraction compatibility of `mriSpatialReconstruct`. -/
theorem mriSpatialReconstruct_sub {H W : ℕ} [NeZero H] [NeZero W]
    (f₁ f₂ : EuclideanSpace ℂ (PixelGrid2D H W)) :
    mriSpatialReconstruct (f₁ - f₂) = mriSpatialReconstruct f₁ - mriSpatialReconstruct f₂ := by
  ext p; simp [map_sub]
/-- Real scalar homogeneity of `mriSpatialReconstruct`. -/
theorem mriSpatialReconstruct_smul {H W : ℕ} [NeZero H] [NeZero W]
    (c : ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W)) :
    mriSpatialReconstruct ((c : ℂ) • f) = c • mriSpatialReconstruct f := by
  ext p
  rw [mriSpatialReconstruct_apply, Pi.smul_apply, smul_eq_mul, mriSpatialReconstruct_apply,
    LinearIsometryEquiv.map_smul]
  simp [Complex.mul_re]

/-- **Exact spatial MRI recovery**: applying `mriSpatialReconstruct` to noiseless 2D DFT k-space
measurements `dft2DLinearIsometryEquiv H W (realImageToComplex u₀)` recovers `u₀` identically. -/
@[simp]
theorem mriSpatialReconstruct_dft2D_realImageToComplex {H W : ℕ} [NeZero H] [NeZero W]
    (u₀ : PixelGrid2D H W → ℝ) :
    mriSpatialReconstruct (dft2DLinearIsometryEquiv H W (realImageToComplex u₀)) = u₀ := by
  ext p
  rw [mriSpatialReconstruct_apply, LinearIsometryEquiv.symm_apply_apply,
    realImageToComplex_apply, Complex.ofReal_re]

/-- Recovery of `u₀` from `dft2DLinearIsometryEquiv H W (realImageToComplex u₀) = f`. -/
theorem mriSpatialReconstruct_eq_of_dft2D_eq {H W : ℕ} [NeZero H] [NeZero W]
    {u₀ : PixelGrid2D H W → ℝ} {f : EuclideanSpace ℂ (PixelGrid2D H W)}
    (hf : dft2DLinearIsometryEquiv H W (realImageToComplex u₀) = f) :
    mriSpatialReconstruct f = u₀ := by
  rw [← hf, mriSpatialReconstruct_dft2D_realImageToComplex]

/-- Orthogonal real/imaginary Parseval decomposition of the complex k-space residual
`‖dft2DLinearIsometryEquiv H W (realImageToComplex v) - f‖ ^ 2` for any real spatial image `v` and
any complex k-space signal `f`. -/
theorem norm_dft2D_realImageToComplex_sub_sq {H W : ℕ} [NeZero H] [NeZero W]
    (v : PixelGrid2D H W → ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W)) :
    ‖dft2DLinearIsometryEquiv H W (realImageToComplex v) - f‖ ^ 2 =
      (∑ p : PixelGrid2D H W, (v p - mriSpatialReconstruct f p) ^ 2) +
        ∑ p : PixelGrid2D H W, (((dft2DLinearIsometryEquiv H W).symm f).ofLp p).im ^ 2 := by
  let z : EuclideanSpace ℂ (PixelGrid2D H W) :=
    realImageToComplex v - (dft2DLinearIsometryEquiv H W).symm f
  have hz_map : dft2DLinearIsometryEquiv H W z =
      dft2DLinearIsometryEquiv H W (realImageToComplex v) - f := by simp [z, map_sub]
  rw [← hz_map, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change ‖z.ofLp p‖ ^ 2 =
    (v p - mriSpatialReconstruct f p) ^ 2 +
      (((dft2DLinearIsometryEquiv H W).symm f).ofLp p).im ^ 2
  have hre : (z.ofLp p).re = v p - mriSpatialReconstruct f p := by simp [z]
  have him : (z.ofLp p).im = -(((dft2DLinearIsometryEquiv H W).symm f).ofLp p).im := by simp [z]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring

/-- **Parseval reconstruction error bound**: for any noisy complex k-space measurement `f` and
ground-truth real spatial image `u₀`, the spatial squared reconstruction error of
`mriSpatialReconstruct f` never exceeds `‖f - dft2DLinearIsometryEquiv H W (realImageToComplex
u₀)‖ ^ 2`. -/
theorem sum_sq_mriSpatialReconstruct_sub_le {H W : ℕ} [NeZero H] [NeZero W]
    (f : EuclideanSpace ℂ (PixelGrid2D H W)) (u₀ : PixelGrid2D H W → ℝ) :
    ∑ p : PixelGrid2D H W, (mriSpatialReconstruct f p - u₀ p) ^ 2 ≤
      ‖f - dft2DLinearIsometryEquiv H W (realImageToComplex u₀)‖ ^ 2 := by
  rw [norm_sub_rev, norm_dft2D_realImageToComplex_sub_sq u₀ f]
  have hrev : (∑ p : PixelGrid2D H W, (mriSpatialReconstruct f p - u₀ p) ^ 2) =
      ∑ p : PixelGrid2D H W, (u₀ p - mriSpatialReconstruct f p) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have him : 0 ≤ ∑ p : PixelGrid2D H W,
      (((dft2DLinearIsometryEquiv H W).symm f).ofLp p).im ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Closed-form `v`-subproblem update `(1 / (η + ρ)) • (η • mriSpatialReconstruct f + ρ • uInit +
lamInit)` of the coupled single-step MRI reconstruction-denoising ADMM splitting scheme. -/
noncomputable def coupledAdmmVStep {H W : ℕ} [NeZero H] [NeZero W]
    (η ρ : ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit : PixelGrid2D H W → ℝ) : PixelGrid2D H W → ℝ :=
  (1 / (η + ρ)) • (η • mriSpatialReconstruct f + ρ • uInit + lamInit)
/-- Vector-level unfolding of `coupledAdmmVStep`. -/
theorem coupledAdmmVStep_def {H W : ℕ} [NeZero H] [NeZero W]
    (η ρ : ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit : PixelGrid2D H W → ℝ) :
    coupledAdmmVStep η ρ f uInit lamInit =
      (1 / (η + ρ)) • (η • mriSpatialReconstruct f + ρ • uInit + lamInit) := rfl
@[simp, grind =]
theorem coupledAdmmVStep_apply {H W : ℕ} [NeZero H] [NeZero W]
    (η ρ : ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit : PixelGrid2D H W → ℝ) (p : PixelGrid2D H W) :
    coupledAdmmVStep η ρ f uInit lamInit p =
      (1 / (η + ρ)) * (η * mriSpatialReconstruct f p + ρ * uInit p + lamInit p) := by
  simp [coupledAdmmVStep_def]

/-- Exact bridge between `coupledAdmmVStep` and `mriAdmmVUpdate` on `EuclideanSpace ℝ (PixelGrid2D
H W)`. -/
theorem toLp_coupledAdmmVStep_eq_mriAdmmVUpdate {H W : ℕ} [NeZero H] [NeZero W]
    (η ρ : ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit : PixelGrid2D H W → ℝ) :
    WithLp.toLp 2 (coupledAdmmVStep η ρ f uInit lamInit) =
      mriAdmmVUpdate η ρ (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (PixelGrid2D H W)))
        (WithLp.toLp 2 (mriSpatialReconstruct f))
        (WithLp.toLp 2 uInit) (WithLp.toLp 2 lamInit) := by
  rw [mriAdmmVUpdate_def, coupledAdmmVStep_def]
  have hrefl : (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (PixelGrid2D H W))).symm
      (WithLp.toLp 2 (mriSpatialReconstruct f)) = WithLp.toLp 2 (mriSpatialReconstruct f) := rfl
  rw [hrefl]; ext p; simp; ring

/-- When initialized at `uInit = mriSpatialReconstruct f` and `lamInit = 0` with `η + ρ ≠ 0`,
`coupledAdmmVStep` equals `mriSpatialReconstruct f`. -/
theorem coupledAdmmVStep_self_zero {H W : ℕ} [NeZero H] [NeZero W]
    {η ρ : ℝ} (hηρ : η + ρ ≠ 0) (f : EuclideanSpace ℂ (PixelGrid2D H W)) :
    coupledAdmmVStep η ρ f (mriSpatialReconstruct f) 0 = mriSpatialReconstruct f := by
  ext p
  rw [coupledAdmmVStep_apply, Pi.zero_apply, add_zero, ← add_mul, one_div, inv_mul_cancel_left₀ hηρ]

/-- Unique solvability of the normal equations `(η + ρ) • v = η • mriSpatialReconstruct f +
ρ • uInit + lamInit` for `coupledAdmmVStep` whenever `η + ρ ≠ 0`. -/
theorem existsUnique_coupledAdmmVStep_normalEq {H W : ℕ} [NeZero H] [NeZero W]
    {η ρ : ℝ} (hηρ : η + ρ ≠ 0) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit : PixelGrid2D H W → ℝ) :
    ∃! v : PixelGrid2D H W → ℝ,
      (η + ρ) • v = η • mriSpatialReconstruct f + ρ • uInit + lamInit := by
  refine ⟨coupledAdmmVStep η ρ f uInit lamInit, ?_, fun v hv ↦ ?_⟩
  · ext p
    rw [Pi.smul_apply, smul_eq_mul, coupledAdmmVStep_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel hηρ, one_mul]
  · ext p
    have hp := congr_fun hv p
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hp
    rw [coupledAdmmVStep_apply, ← hp, ← mul_assoc, one_div_mul_cancel hηρ, one_mul]

/-- Complex k-space ADMM `v`-subproblem objective over real spatial images `v : PixelGrid2D H W → ℝ`
combining frequency-domain data fidelity `(η / 2) ‖𝒜(v) - f‖₂²`, dual pairing, and quadratic
splitting penalty `(ρ / 2) ‖uInit - v‖₂²`. -/
noncomputable def coupledKSpaceVObjective {H W : ℕ} [NeZero H] [NeZero W]
    (η ρ : ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit v : PixelGrid2D H W → ℝ) : ℝ :=
  mriReconObjective η (dft2DLinearIsometryEquiv H W) f (realImageToComplex v) -
    dotProduct lamInit v + (ρ / 2) * dotProduct (uInit - v) (uInit - v)
/-- Unfolding of `coupledKSpaceVObjective`. -/
theorem coupledKSpaceVObjective_def {H W : ℕ} [NeZero H] [NeZero W]
    (η ρ : ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit v : PixelGrid2D H W → ℝ) :
    coupledKSpaceVObjective η ρ f uInit lamInit v =
      mriReconObjective η (dft2DLinearIsometryEquiv H W) f (realImageToComplex v) -
        dotProduct lamInit v + (ρ / 2) * dotProduct (uInit - v) (uInit - v) := rfl
@[simp, grind =]
theorem coupledKSpaceVObjective_apply {H W : ℕ} [NeZero H] [NeZero W]
    (η ρ : ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit v : PixelGrid2D H W → ℝ) :
    coupledKSpaceVObjective η ρ f uInit lamInit v =
      mriReconObjective η (dft2DLinearIsometryEquiv H W) f (realImageToComplex v) -
        dotProduct lamInit v + (ρ / 2) * dotProduct (uInit - v) (uInit - v) := rfl

/-- Exact quadratic completion of the square for `coupledKSpaceVObjective` around
`v₁ = coupledAdmmVStep η ρ f uInit lamInit` for any complex k-space signal `f` when `η + ρ ≠ 0`. -/
theorem coupledKSpaceVObjective_sub_eq {H W : ℕ} [NeZero H] [NeZero W]
    {η ρ : ℝ} (hηρ : η + ρ ≠ 0) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit v : PixelGrid2D H W → ℝ) :
    let v₁ := coupledAdmmVStep η ρ f uInit lamInit
    coupledKSpaceVObjective η ρ f uInit lamInit v -
        coupledKSpaceVObjective η ρ f uInit lamInit v₁ =
      ((η + ρ) / 2) * ∑ p : PixelGrid2D H W, (v p - v₁ p) ^ 2 := by
  intro v₁
  rw [coupledKSpaceVObjective_apply, coupledKSpaceVObjective_apply,
    mriReconObjective_apply, mriReconObjective_apply,
    norm_dft2D_realImageToComplex_sub_sq v f, norm_dft2D_realImageToComplex_sub_sq v₁ f]
  have hpoint : ∀ p : PixelGrid2D H W,
      ((η / 2) * (v p - mriSpatialReconstruct f p) ^ 2 - lamInit p * v p +
          (ρ / 2) * ((uInit p - v p) * (uInit p - v p))) -
        ((η / 2) * (v₁ p - mriSpatialReconstruct f p) ^ 2 - lamInit p * v₁ p +
          (ρ / 2) * ((uInit p - v₁ p) * (uInit p - v₁ p))) =
      ((η + ρ) / 2) * (v p - v₁ p) ^ 2 := fun p ↦ by
    have hv₁ : (η + ρ) * v₁ p = η * mriSpatialReconstruct f p + ρ * uInit p + lamInit p := by
      dsimp only [v₁]
      rw [coupledAdmmVStep_apply, ← mul_assoc, mul_one_div_cancel hηρ, one_mul]
    calc ((η / 2) * (v p - mriSpatialReconstruct f p) ^ 2 - lamInit p * v p +
            (ρ / 2) * ((uInit p - v p) * (uInit p - v p))) -
          ((η / 2) * (v₁ p - mriSpatialReconstruct f p) ^ 2 - lamInit p * v₁ p +
            (ρ / 2) * ((uInit p - v₁ p) * (uInit p - v₁ p)))
        = ((η + ρ) / 2) * (v p - v₁ p) ^ 2 +
            ((η + ρ) * v₁ p - (η * mriSpatialReconstruct f p + ρ * uInit p + lamInit p)) *
              (v p - v₁ p) := by ring
      _ = ((η + ρ) / 2) * (v p - v₁ p) ^ 2 := by rw [hv₁, sub_self, zero_mul, add_zero]
  simp only [dotProduct, Pi.sub_apply]
  have hsum : ∑ p : PixelGrid2D H W,
      (((η / 2) * (v p - mriSpatialReconstruct f p) ^ 2 - lamInit p * v p +
          (ρ / 2) * ((uInit p - v p) * (uInit p - v p))) -
        ((η / 2) * (v₁ p - mriSpatialReconstruct f p) ^ 2 - lamInit p * v₁ p +
          (ρ / 2) * ((uInit p - v₁ p) * (uInit p - v₁ p)))) =
      ∑ p : PixelGrid2D H W, ((η + ρ) / 2) * (v p - v₁ p) ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ hpoint p
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

/-- **Unique global optimality of `coupledAdmmVStep`** for the complex k-space ADMM `v`-subproblem
over real spatial images `PixelGrid2D H W → ℝ` whenever `0 < η` and `0 < ρ`. -/
theorem existsUnique_coupledAdmmVStep_kspace_min {H W : ℕ} [NeZero H] [NeZero W]
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit : PixelGrid2D H W → ℝ) :
    ∃! vStar : PixelGrid2D H W → ℝ,
      ∀ v : PixelGrid2D H W → ℝ,
        coupledKSpaceVObjective η ρ f uInit lamInit vStar ≤
          coupledKSpaceVObjective η ρ f uInit lamInit v := by
  have hηρ : 0 < η + ρ := add_pos hη hρ
  let v₁ := coupledAdmmVStep η ρ f uInit lamInit
  refine ⟨v₁, fun v ↦ ?_, fun vStar hmin ↦ ?_⟩
  · have hdiff := coupledKSpaceVObjective_sub_eq hηρ.ne' f uInit lamInit v
    dsimp only at hdiff
    have hnn : 0 ≤ ((η + ρ) / 2) * ∑ p : PixelGrid2D H W, (v p - v₁ p) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  · have hle := hmin v₁
    have hdiff := coupledKSpaceVObjective_sub_eq hηρ.ne' f uInit lamInit vStar
    dsimp only at hdiff
    have hsum_zero : ∑ p : PixelGrid2D H W, (vStar p - v₁ p) ^ 2 = 0 := by
      have hmul_zero : ((η + ρ) / 2) * ∑ p : PixelGrid2D H W, (vStar p - v₁ p) ^ 2 = 0 :=
        le_antisymm (by linarith)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      exact (mul_eq_zero.mp hmul_zero).resolve_left (half_pos hηρ).ne'
    ext p
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sq_nonneg (vStar q - v₁ q)).mp
      hsum_zero p (Finset.mem_univ p)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp0)

/-- Single-step coupled MRI reconstruction-denoising ADMM + Picard update: compute the closed-form
k-space reconstruction `v₁ = coupledAdmmVStep η ρ f uInit lamInit`, then perform one elastic-net
lagged-diffusivity Picard denoising step solving
`picardMatrix ρ (W uInit) *ᵥ u₁ = v₁ - (1 / ρ) • lamInit`. -/
noncomputable def coupledAdmmPicardStep {H W : ℕ} [NeZero H] [NeZero W]
    (η ρ dp K ε h : ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit : PixelGrid2D H W → ℝ) : PixelGrid2D H W → ℝ :=
  picardStep ρ (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h)
    (coupledAdmmVStep η ρ f uInit lamInit - (1 / ρ) • lamInit) uInit
/-- Unfolding of `coupledAdmmPicardStep`. -/
theorem coupledAdmmPicardStep_def {H W : ℕ} [NeZero H] [NeZero W]
    (η ρ dp K ε h : ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit : PixelGrid2D H W → ℝ) :
    coupledAdmmPicardStep η ρ dp K ε h f uInit lamInit =
      picardStep ρ (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h)
        (coupledAdmmVStep η ρ f uInit lamInit - (1 / ρ) • lamInit) uInit := rfl
@[simp, grind =]
theorem coupledAdmmPicardStep_apply {H W : ℕ} [NeZero H] [NeZero W]
    (η ρ dp K ε h : ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W))
    (uInit lamInit : PixelGrid2D H W → ℝ) (p : PixelGrid2D H W) :
    coupledAdmmPicardStep η ρ dp K ε h f uInit lamInit p =
      picardStep ρ (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h)
        (coupledAdmmVStep η ρ f uInit lamInit - (1 / ρ) • lamInit) uInit p := rfl

/-- **Unique solvability of both substeps** of the single-step coupled reconstruction-denoising
ADMM + Picard update for `0 < η`, `0 < ρ`, `0 < h`, `0 ≤ dp`, `0 ≤ K`, and `0 < ε`. -/
theorem existsUnique_coupledAdmmPicard_substeps {H W : ℕ} [NeZero H] [NeZero W]
    {η ρ dp K ε h : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hh : 0 < h)
    (hdp : 0 ≤ dp) (hK : 0 ≤ K) (hε : 0 < ε)
    (f : EuclideanSpace ℂ (PixelGrid2D H W)) (uInit lamInit : PixelGrid2D H W → ℝ) :
    (∃! v₁ : PixelGrid2D H W → ℝ,
        ∀ v : PixelGrid2D H W → ℝ,
          coupledKSpaceVObjective η ρ f uInit lamInit v₁ ≤
            coupledKSpaceVObjective η ρ f uInit lamInit v) ∧
      (∃! u₁ : PixelGrid2D H W → ℝ,
        picardMatrix ρ (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h uInit) *ᵥ u₁ =
          coupledAdmmVStep η ρ f uInit lamInit - (1 / ρ) • lamInit) ∧
      picardMatrix ρ (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h uInit) *ᵥ
          coupledAdmmPicardStep η ρ dp K ε h f uInit lamInit =
        coupledAdmmVStep η ρ f uInit lamInit - (1 / ρ) • lamInit := by
  have hWu := isConductanceMatrix_gridConductanceMatrix_elasticNetReg hh hdp hK hε uInit
  refine ⟨existsUnique_coupledAdmmVStep_kspace_min hη hρ f uInit lamInit,
    existsUnique_picardMatrix_mulVec_eq hρ hWu _, ?_⟩
  rw [coupledAdmmPicardStep_def]
  exact picardMatrix_mulVec_picardStep hρ hWu _

end SpatialReconstructionAndADMM

/-! ### Basic multi-stage PDE-based MRI pipeline -/

section BasicMultiStagePipeline

/-- Stage-1 basic multi-stage elastic-net anisotropic diffusion filter executing `nSteps` lagged
Picard iterations initialized at the reconstructed spatial image `u₀`. -/
noncomputable def basicElasticNetFilter {H W : ℕ} (η dp K ε h : ℝ)
    (u₀ : PixelGrid2D H W → ℝ) (nSteps : ℕ) : PixelGrid2D H W → ℝ :=
  picardIter η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) u₀ u₀ nSteps
/-- Unfolding of `basicElasticNetFilter`. -/
theorem basicElasticNetFilter_def {H W : ℕ} (η dp K ε h : ℝ)
    (u₀ : PixelGrid2D H W → ℝ) (nSteps : ℕ) :
    basicElasticNetFilter η dp K ε h u₀ nSteps =
      picardIter η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) u₀ u₀ nSteps := rfl
@[simp, grind =]
theorem basicElasticNetFilter_zero {H W : ℕ} (η dp K ε h : ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    basicElasticNetFilter η dp K ε h u₀ 0 = u₀ := by
  rw [basicElasticNetFilter_def, picardIter_zero]
@[simp, grind =]
theorem basicElasticNetFilter_succ {H W : ℕ} (η dp K ε h : ℝ) (u₀ : PixelGrid2D H W → ℝ)
    (n : ℕ) :
    basicElasticNetFilter η dp K ε h u₀ (n + 1) =
      picardStep η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) u₀
        (basicElasticNetFilter η dp K ε h u₀ n) := by
  rw [basicElasticNetFilter_def, basicElasticNetFilter_def, picardIter_succ]

/-- One-step specialization of `basicElasticNetFilter` (`nSteps = 1`). -/
noncomputable def basicElasticNetStep {H W : ℕ} (η dp K ε h : ℝ)
    (u₀ : PixelGrid2D H W → ℝ) : PixelGrid2D H W → ℝ :=
  basicElasticNetFilter η dp K ε h u₀ 1
/-- Definitional unfolding of `basicElasticNetStep`. -/
theorem basicElasticNetStep_def {H W : ℕ} (η dp K ε h : ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    basicElasticNetStep η dp K ε h u₀ = basicElasticNetFilter η dp K ε h u₀ 1 := rfl
/-- `basicElasticNetStep` equals a single elastic-net `picardStep` from `u₀` with data `u₀`. -/
theorem basicElasticNetStep_eq_picardStep {H W : ℕ} (η dp K ε h : ℝ)
    (u₀ : PixelGrid2D H W → ℝ) :
    basicElasticNetStep η dp K ε h u₀ =
      picardStep η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) u₀ u₀ := by
  rw [basicElasticNetStep_def, basicElasticNetFilter_succ, basicElasticNetFilter_zero]
@[simp, grind =]
theorem basicElasticNetStep_apply {H W : ℕ} (η dp K ε h : ℝ) (u₀ : PixelGrid2D H W → ℝ)
    (p : PixelGrid2D H W) :
    basicElasticNetStep η dp K ε h u₀ p =
      picardStep η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) u₀ u₀ p := by
  rw [basicElasticNetStep_eq_picardStep]

/-- Exact coincidence of `coupledAdmmPicardStep` (with `ρ = η`, `uInit = mriSpatialReconstruct f`,
and `lamInit = 0`) and `basicElasticNetStep` applied to `mriSpatialReconstruct f`. -/
theorem coupledAdmmPicardStep_eq_basicElasticNetStep {H W : ℕ} [NeZero H] [NeZero W]
    {η : ℝ} (hη : 0 < η) (dp K ε h : ℝ) (f : EuclideanSpace ℂ (PixelGrid2D H W)) :
    coupledAdmmPicardStep η η dp K ε h f (mriSpatialReconstruct f) 0 =
      basicElasticNetStep η dp K ε h (mriSpatialReconstruct f) := by
  rw [coupledAdmmPicardStep_def, coupledAdmmVStep_self_zero (add_pos hη hη).ne' f, smul_zero,
    sub_zero, basicElasticNetStep_eq_picardStep]

/-- Stage-2 multi-cluster threshold segmentation of the basic filtered MRI image into `k + 1`
intensity classes. -/
noncomputable def basicPipelineClusters {H W k : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (b : Fin k → ℝ) (u₀ : PixelGrid2D H W → ℝ) : Fin (k + 1) → Finset (PixelGrid2D H W) :=
  thresholdCluster Finset.univ b (basicElasticNetFilter η dp K ε h u₀ nSteps)
/-- Unfolding of `basicPipelineClusters`. -/
theorem basicPipelineClusters_def {H W k : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (b : Fin k → ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    basicPipelineClusters η dp K ε h nSteps b u₀ =
      thresholdCluster Finset.univ b (basicElasticNetFilter η dp K ε h u₀ nSteps) := rfl
@[simp, grind =]
theorem basicPipelineClusters_apply {H W k : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (b : Fin k → ℝ) (u₀ : PixelGrid2D H W → ℝ) (j : Fin (k + 1)) :
    basicPipelineClusters η dp K ε h nSteps b u₀ j =
      thresholdCluster Finset.univ b (basicElasticNetFilter η dp K ε h u₀ nSteps) j := rfl

/-- Stage-2 enhanced MRI image obtained by applying seeded region-growing background removal
followed by global empirical-CDF histogram equalization to `basicElasticNetFilter`. -/
noncomputable def basicEnhancedImage {H W : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (seeds : Finset (PixelGrid2D H W)) (bgVal δ bgFill : ℝ)
    (u₀ : PixelGrid2D H W → ℝ) : PixelGrid2D H W → ℝ :=
  histEqualize Finset.univ
    (removeBackground seeds (basicElasticNetFilter η dp K ε h u₀ nSteps) bgVal δ bgFill)
/-- Unfolding of `basicEnhancedImage`. -/
theorem basicEnhancedImage_def {H W : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (seeds : Finset (PixelGrid2D H W)) (bgVal δ bgFill : ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    basicEnhancedImage η dp K ε h nSteps seeds bgVal δ bgFill u₀ =
      histEqualize Finset.univ
        (removeBackground seeds (basicElasticNetFilter η dp K ε h u₀ nSteps) bgVal δ bgFill) :=
  rfl
@[simp, grind =]
theorem basicEnhancedImage_apply {H W : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (seeds : Finset (PixelGrid2D H W)) (bgVal δ bgFill : ℝ)
    (u₀ : PixelGrid2D H W → ℝ) (p : PixelGrid2D H W) :
    basicEnhancedImage η dp K ε h nSteps seeds bgVal δ bgFill u₀ p =
      histEqualize Finset.univ
        (removeBackground seeds (basicElasticNetFilter η dp K ε h u₀ nSteps) bgVal δ bgFill) p :=
  rfl

/-- Stage-2 multi-cluster threshold segmentation applied to `basicEnhancedImage`. -/
noncomputable def basicEnhancedClusters {H W k : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (seeds : Finset (PixelGrid2D H W)) (bgVal δ bgFill : ℝ) (b : Fin k → ℝ)
    (u₀ : PixelGrid2D H W → ℝ) : Fin (k + 1) → Finset (PixelGrid2D H W) :=
  thresholdCluster Finset.univ b (basicEnhancedImage η dp K ε h nSteps seeds bgVal δ bgFill u₀)
/-- Unfolding of `basicEnhancedClusters`. -/
theorem basicEnhancedClusters_def {H W k : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (seeds : Finset (PixelGrid2D H W)) (bgVal δ bgFill : ℝ) (b : Fin k → ℝ)
    (u₀ : PixelGrid2D H W → ℝ) :
    basicEnhancedClusters η dp K ε h nSteps seeds bgVal δ bgFill b u₀ =
      thresholdCluster Finset.univ b
        (basicEnhancedImage η dp K ε h nSteps seeds bgVal δ bgFill u₀) := rfl
@[simp, grind =]
theorem basicEnhancedClusters_apply {H W k : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (seeds : Finset (PixelGrid2D H W)) (bgVal δ bgFill : ℝ) (b : Fin k → ℝ)
    (u₀ : PixelGrid2D H W → ℝ) (j : Fin (k + 1)) :
    basicEnhancedClusters η dp K ε h nSteps seeds bgVal δ bgFill b u₀ j =
      thresholdCluster Finset.univ b
        (basicEnhancedImage η dp K ε h nSteps seeds bgVal δ bgFill u₀) j := rfl

/-- `basicEnhancedImage` always takes values in `[0, 1]`. -/
theorem basicEnhancedImage_mem_unitInterval {H W : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (seeds : Finset (PixelGrid2D H W)) (bgVal δ bgFill : ℝ)
    (u₀ : PixelGrid2D H W → ℝ) (p : PixelGrid2D H W) :
    basicEnhancedImage η dp K ε h nSteps seeds bgVal δ bgFill u₀ p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [basicEnhancedImage_apply]; exact histEqualize_mem_unitInterval Finset.univ _ p

/-- For `Monotone b`, `basicEnhancedClusters` forms a valid `IsClusterPartition` of the pixel grid.
-/
theorem isClusterPartition_basicEnhancedClusters {H W k : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (seeds : Finset (PixelGrid2D H W)) (bgVal δ bgFill : ℝ) {b : Fin k → ℝ} (hb : Monotone b)
    (u₀ : PixelGrid2D H W → ℝ) :
    ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ
      (basicEnhancedClusters η dp K ε h nSteps seeds bgVal δ bgFill b u₀) := by
  rw [basicEnhancedClusters_def]; exact isClusterPartition_thresholdCluster Finset.univ hb _

/-- With empty background seed set (`seeds = ∅`) and pixel-sampled breakpoints, histogram-equalized
segmentation in `basicEnhancedClusters` produces the exact same clusters as `basicPipelineClusters`.
-/
theorem basicEnhancedClusters_empty_seeds_eq {H W k : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (bgVal δ bgFill : ℝ) (u₀ : PixelGrid2D H W → ℝ) (idx : Fin k → PixelGrid2D H W)
    (j : Fin (k + 1)) :
    let uFilt := basicElasticNetFilter η dp K ε h u₀ nSteps
    basicEnhancedClusters η dp K ε h nSteps ∅ bgVal δ bgFill
        (histEqualize Finset.univ uFilt ∘ idx) u₀ j =
      basicPipelineClusters η dp K ε h nSteps (uFilt ∘ idx) u₀ j := by
  intro uFilt
  have hbg : removeBackground ∅ uFilt bgVal δ bgFill = uFilt := by
    ext p; rw [removeBackground_apply, ite_eq_right_iff]; intro hp
    obtain ⟨s, hs, _⟩ := (mem_seededRegionGrow_iff ∅ uFilt bgVal δ p).mp hp
    exact False.elim (Finset.notMem_empty s (Finset.mem_inter.mp hs).1)
  rw [basicEnhancedClusters_apply, basicEnhancedImage_def, hbg, basicPipelineClusters_apply]
  exact thresholdCluster_histEqualize Finset.univ uFilt (fun m ↦ Finset.mem_univ (idx m)) j

/-- Stage-2 binary foreground mask of the basic multi-stage pipeline obtained by thresholding
`basicElasticNetFilter` at `thresh` and applying binary morphological closing with Chebyshev patch
radius `nb`. -/
noncomputable def basicForegroundMask {H W : ℕ} (η dp K ε h : ℝ) (nSteps nb : ℕ)
    (thresh : ℝ) (u₀ : PixelGrid2D H W → ℝ) : Finset (PixelGrid2D H W) :=
  morphClosing (chebyshevPatch nb)
    (thresholdCluster Finset.univ (fun _ : Fin 1 ↦ thresh)
      (basicElasticNetFilter η dp K ε h u₀ nSteps) 1)
/-- Unfolding of `basicForegroundMask`. -/
theorem basicForegroundMask_def {H W : ℕ} (η dp K ε h : ℝ) (nSteps nb : ℕ)
    (thresh : ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    basicForegroundMask η dp K ε h nSteps nb thresh u₀ =
      morphClosing (chebyshevPatch nb)
        (thresholdCluster Finset.univ (fun _ : Fin 1 ↦ thresh)
          (basicElasticNetFilter η dp K ε h u₀ nSteps) 1) := rfl
/-- At patch radius `nb = 0`, `basicForegroundMask` equals the raw above-threshold foreground. -/
@[simp]
theorem basicForegroundMask_zero_radius {H W : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    (thresh : ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    basicForegroundMask η dp K ε h nSteps 0 thresh u₀ =
      thresholdCluster Finset.univ (fun _ : Fin 1 ↦ thresh)
        (basicElasticNetFilter η dp K ε h u₀ nSteps) 1 := by
  rw [basicForegroundMask_def, morphClosing_chebyshevPatch_zero]

/-- Conductance-matrix validity at every iteration `n` of `basicElasticNetFilter` under
`IsAdmissiblePipelineParams`. -/
theorem isConductanceMatrix_basicElasticNetFilter {H W : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) (u₀ : PixelGrid2D H W → ℝ) (n : ℕ) :
    IsConductanceMatrix (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h
      (basicElasticNetFilter η dp K ε h u₀ n)) :=
  isConductanceMatrix_gridConductanceMatrix_elasticNetReg hp.h_pos hp.dp_nonneg hp.K_nonneg
    hp.eps_pos _

/-- **Symmetric positive definiteness** of the basic Picard system matrix at every step `n` under
`IsAdmissiblePipelineParams`. -/
theorem posDef_picardMatrix_basicElasticNetFilter {H W : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) (u₀ : PixelGrid2D H W → ℝ) (n : ℕ) :
    (picardMatrix η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h
      (basicElasticNetFilter η dp K ε h u₀ n))).PosDef :=
  posDef_picardMatrix hp.eta_pos (isConductanceMatrix_basicElasticNetFilter hp u₀ n)

/-- **Unique solvability** of the basic Picard linear system at every step `n` under
`IsAdmissiblePipelineParams`, with `basicElasticNetFilter η dp K ε h u₀ (n + 1)` solving `u₀`. -/
theorem existsUnique_picardMatrix_basicElasticNetFilter {H W : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) (u₀ rhs : PixelGrid2D H W → ℝ) (n : ℕ) :
    (∃! u : PixelGrid2D H W → ℝ,
        picardMatrix η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h
          (basicElasticNetFilter η dp K ε h u₀ n)) *ᵥ u = rhs) ∧
      picardMatrix η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h
          (basicElasticNetFilter η dp K ε h u₀ n)) *ᵥ
        basicElasticNetFilter η dp K ε h u₀ (n + 1) = u₀ := by
  have hW := isConductanceMatrix_basicElasticNetFilter hp u₀ n
  refine ⟨existsUnique_picardMatrix_mulVec_eq hp.eta_pos hW rhs, ?_⟩
  rw [basicElasticNetFilter_succ]; exact picardMatrix_mulVec_picardStep hp.eta_pos hW u₀

/-- Interval `[a, b]` preservation of `basicElasticNetFilter` for all `nSteps : ℕ`. -/
theorem basicElasticNetFilter_mem_Icc {H W : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) {u₀ : PixelGrid2D H W → ℝ} {a b : ℝ}
    (hu₀ : ∀ p, u₀ p ∈ Set.Icc a b) (nSteps : ℕ) (p : PixelGrid2D H W) :
    basicElasticNetFilter η dp K ε h u₀ nSteps p ∈ Set.Icc a b := by
  rw [basicElasticNetFilter_def]
  exact picardIter_mem_Icc hp.eta_pos
    (fun v ↦ isConductanceMatrix_gridConductanceMatrix_elasticNetReg hp.h_pos hp.dp_nonneg
      hp.K_nonneg hp.eps_pos v) hu₀ hu₀ nSteps p

/-- **`[0, 1]` scaling invariant for `basicElasticNetFilter`** under `IsAdmissiblePipelineParams`.
-/
theorem basicElasticNetFilter_mem_unitInterval {H W : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) {u₀ : PixelGrid2D H W → ℝ}
    (hu₀ : ∀ p, u₀ p ∈ Set.Icc (0 : ℝ) 1) (nSteps : ℕ) (p : PixelGrid2D H W) :
    basicElasticNetFilter η dp K ε h u₀ nSteps p ∈ Set.Icc (0 : ℝ) 1 :=
  basicElasticNetFilter_mem_Icc hp hu₀ nSteps p

/-- Monotone nonincreasing `Antitone` property of `discreteElasticNetEnergy` along
`basicElasticNetFilter` under `IsAdmissiblePipelineParams`. -/
theorem antitone_discreteElasticNetEnergy_basicElasticNetFilter {H W : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) (u₀ : PixelGrid2D H W → ℝ) :
    Antitone (fun n ↦ discreteElasticNetEnergy η dp K ε h u₀
      (basicElasticNetFilter η dp K ε h u₀ n)) := by
  simpa only [basicElasticNetFilter_def] using
    antitone_discreteElasticNetEnergy_picardIter hp.eta_pos hp.h_pos hp.eps_pos hp.dp_pos
      hp.dp_lt_two hp.K_nonneg u₀ u₀

/-- **Monotone variational energy decrease** of `basicElasticNetFilter` relative to `u₀`. -/
theorem discreteElasticNetEnergy_basicElasticNetFilter_le {H W : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) (u₀ : PixelGrid2D H W → ℝ) (nSteps : ℕ) :
    discreteElasticNetEnergy η dp K ε h u₀ (basicElasticNetFilter η dp K ε h u₀ nSteps) ≤
      discreteElasticNetEnergy η dp K ε h u₀ u₀ := by
  simpa only [basicElasticNetFilter_zero] using
    antitone_discreteElasticNetEnergy_basicElasticNetFilter hp u₀ (Nat.zero_le nSteps)

/-- **Strict variational energy decrease** of `basicElasticNetStep` whenever `u₀` is non-stationary.
-/
theorem discreteElasticNetEnergy_basicElasticNetStep_lt_of_ne {H W : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) (u₀ : PixelGrid2D H W → ℝ)
    (hne : basicElasticNetStep η dp K ε h u₀ ≠ u₀) :
    discreteElasticNetEnergy η dp K ε h u₀ (basicElasticNetStep η dp K ε h u₀) <
      discreteElasticNetEnergy η dp K ε h u₀ u₀ := by
  rw [basicElasticNetStep_eq_picardStep] at hne ⊢
  exact discreteElasticNetEnergy_picardStep_lt_of_ne hp.eta_pos hp.h_pos hp.eps_pos hp.dp_pos
    hp.dp_lt_two hp.K_nonneg u₀ u₀ hne

/-- **Strict multi-step variational energy decrease** for `1 ≤ nSteps` and non-stationary `u₀`. -/
theorem discreteElasticNetEnergy_basicElasticNetFilter_lt_of_ne {H W : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) (u₀ : PixelGrid2D H W → ℝ)
    {nSteps : ℕ} (hn : 1 ≤ nSteps) (hne : basicElasticNetStep η dp K ε h u₀ ≠ u₀) :
    discreteElasticNetEnergy η dp K ε h u₀ (basicElasticNetFilter η dp K ε h u₀ nSteps) <
      discreteElasticNetEnergy η dp K ε h u₀ u₀ :=
  (antitone_discreteElasticNetEnergy_basicElasticNetFilter hp u₀ hn).trans_lt
    (by simpa only [basicElasticNetStep_def] using
      discreteElasticNetEnergy_basicElasticNetStep_lt_of_ne hp u₀ hne)

/-- **Cluster partition guarantee for `basicPipelineClusters`** whenever `Monotone b`. -/
theorem isClusterPartition_basicPipelineClusters {H W k : ℕ} (η dp K ε h : ℝ) (nSteps : ℕ)
    {b : Fin k → ℝ} (hb : Monotone b) (u₀ : PixelGrid2D H W → ℝ) :
    ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ
      (basicPipelineClusters η dp K ε h nSteps b u₀) := by
  rw [basicPipelineClusters_def]; exact isClusterPartition_thresholdCluster Finset.univ hb _

/-- **Morphological closure idempotence of `basicForegroundMask`**. -/
@[simp]
theorem morphClosing_basicForegroundMask {H W : ℕ} (η dp K ε h : ℝ) (nSteps nb : ℕ)
    (thresh : ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    morphClosing (chebyshevPatch nb) (basicForegroundMask η dp K ε h nSteps nb thresh u₀) =
      basicForegroundMask η dp K ε h nSteps nb thresh u₀ := by
  rw [basicForegroundMask_def]
  exact morphClosing_idem (isStructuringNeighborhood_chebyshevPatch nb) _

/-- **Extensivity of `basicForegroundMask`**: contains the raw above-threshold foreground cluster.
-/
theorem thresholdCluster_subset_basicForegroundMask {H W : ℕ} (η dp K ε h : ℝ)
    (nSteps nb : ℕ) (thresh : ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    thresholdCluster Finset.univ (fun _ : Fin 1 ↦ thresh)
      (basicElasticNetFilter η dp K ε h u₀ nSteps) 1 ⊆
        basicForegroundMask η dp K ε h nSteps nb thresh u₀ := by
  rw [basicForegroundMask_def]
  exact subset_morphClosing (isStructuringNeighborhood_chebyshevPatch nb) _

end BasicMultiStagePipeline

/-! ### Modified multi-stage PDE-based MRI pipeline (presegmentation + Gaussian smoothing) -/

section ModifiedMultiStagePipeline

/-- Smoothed presegmented finite-difference conductance matrix on `PixelGrid2D H W`: presegment `u`
via `thresholdCluster Finset.univ bPre u`, replace each cluster by its mean intensity, smooth via
`discreteGaussianSmooth σ`, and evaluate the finite-difference elastic-net conductance weights. -/
noncomputable def modifiedConductanceMatrix {H W kPre : ℕ} (dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (u : PixelGrid2D H W → ℝ) :
    Matrix (PixelGrid2D H W) (PixelGrid2D H W) ℝ :=
  presegmentedConductanceMatrix (elasticNetRegDiffusivity dp K ε) h σ Finset.univ
    (thresholdCluster Finset.univ bPre u) u
/-- Unfolding of `modifiedConductanceMatrix`. -/
theorem modifiedConductanceMatrix_def {H W kPre : ℕ} (dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (u : PixelGrid2D H W → ℝ) :
    modifiedConductanceMatrix dp K ε h σ bPre u =
      presegmentedConductanceMatrix (elasticNetRegDiffusivity dp K ε) h σ Finset.univ
        (thresholdCluster Finset.univ bPre u) u := rfl
@[simp, grind =]
theorem modifiedConductanceMatrix_apply {H W kPre : ℕ} (dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (u : PixelGrid2D H W → ℝ) (p q : PixelGrid2D H W) :
    modifiedConductanceMatrix dp K ε h σ bPre u p q =
      presegmentedConductanceMatrix (elasticNetRegDiffusivity dp K ε) h σ Finset.univ
        (thresholdCluster Finset.univ bPre u) u p q := rfl

/-- Single presegmented-diffusion iteration of the modified multi-stage pipeline: given initial
reconstructed image `u₀` and current iterate `u`, compute `W_mod = modifiedConductanceMatrix ... u`
and solve `(picardMatrix η W_mod) *ᵥ u_next = u₀`. -/
noncomputable def modifiedElasticNetStep {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (u₀ u : PixelGrid2D H W → ℝ) : PixelGrid2D H W → ℝ :=
  (picardMatrix η (modifiedConductanceMatrix dp K ε h σ bPre u))⁻¹ *ᵥ u₀
/-- Vector-level unfolding of `modifiedElasticNetStep`. -/
theorem modifiedElasticNetStep_def {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (u₀ u : PixelGrid2D H W → ℝ) :
    modifiedElasticNetStep η dp K ε h σ bPre u₀ u =
      (picardMatrix η (modifiedConductanceMatrix dp K ε h σ bPre u))⁻¹ *ᵥ u₀ := rfl
@[simp, grind =]
theorem modifiedElasticNetStep_apply {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (u₀ u : PixelGrid2D H W → ℝ) (p : PixelGrid2D H W) :
    modifiedElasticNetStep η dp K ε h σ bPre u₀ u p =
      ((picardMatrix η (modifiedConductanceMatrix dp K ε h σ bPre u))⁻¹ *ᵥ u₀) p := rfl
/-- Identification of `modifiedElasticNetStep` with `picardStep` for `modifiedConductanceMatrix`. -/
theorem modifiedElasticNetStep_eq_picardStep {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (u₀ u : PixelGrid2D H W → ℝ) :
    modifiedElasticNetStep η dp K ε h σ bPre u₀ u =
      picardStep η (modifiedConductanceMatrix dp K ε h σ bPre) u₀ u := by
  rw [modifiedElasticNetStep_def, picardStep_def]

/-- Iterative `m`-step presegmentation-diffusion filtering operator of the modified multi-stage
pipeline initialized at `u₀`. -/
noncomputable def modifiedElasticNetFilter {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (u₀ : PixelGrid2D H W → ℝ) (m : ℕ) : PixelGrid2D H W → ℝ :=
  (modifiedElasticNetStep η dp K ε h σ bPre u₀)^[m] u₀
/-- Unfolding of `modifiedElasticNetFilter`. -/
theorem modifiedElasticNetFilter_def {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (u₀ : PixelGrid2D H W → ℝ) (m : ℕ) :
    modifiedElasticNetFilter η dp K ε h σ bPre u₀ m =
      (modifiedElasticNetStep η dp K ε h σ bPre u₀)^[m] u₀ := rfl
@[simp, grind =]
theorem modifiedElasticNetFilter_zero {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    modifiedElasticNetFilter η dp K ε h σ bPre u₀ 0 = u₀ := rfl
@[simp, grind =]
theorem modifiedElasticNetFilter_succ {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (u₀ : PixelGrid2D H W → ℝ) (m : ℕ) :
    modifiedElasticNetFilter η dp K ε h σ bPre u₀ (m + 1) =
      modifiedElasticNetStep η dp K ε h σ bPre u₀
        (modifiedElasticNetFilter η dp K ε h σ bPre u₀ m) :=
  Function.iterate_succ_apply' (modifiedElasticNetStep η dp K ε h σ bPre u₀) m u₀
/-- Bridge identifying `modifiedElasticNetFilter` with `picardIter` for `modifiedConductanceMatrix`.
-/
theorem modifiedElasticNetFilter_eq_picardIter {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (u₀ : PixelGrid2D H W → ℝ) (m : ℕ) :
    modifiedElasticNetFilter η dp K ε h σ bPre u₀ m =
      picardIter η (modifiedConductanceMatrix dp K ε h σ bPre) u₀ u₀ m := by
  have hstep : modifiedElasticNetStep η dp K ε h σ bPre u₀ =
      picardStep η (modifiedConductanceMatrix dp K ε h σ bPre) u₀ :=
    funext (modifiedElasticNetStep_eq_picardStep η dp K ε h σ bPre u₀)
  rw [modifiedElasticNetFilter_def, picardIter_def, hstep]

/-- Stage-2 multi-cluster segmentation of the `m`-step modified filtered MRI image. -/
noncomputable def modifiedPipelineClusters {H W kPre kFinal : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (m : ℕ) (bFinal : Fin kFinal → ℝ)
    (u₀ : PixelGrid2D H W → ℝ) : Fin (kFinal + 1) → Finset (PixelGrid2D H W) :=
  thresholdCluster Finset.univ bFinal (modifiedElasticNetFilter η dp K ε h σ bPre u₀ m)
/-- Unfolding of `modifiedPipelineClusters`. -/
theorem modifiedPipelineClusters_def {H W kPre kFinal : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (m : ℕ) (bFinal : Fin kFinal → ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    modifiedPipelineClusters η dp K ε h σ bPre m bFinal u₀ =
      thresholdCluster Finset.univ bFinal (modifiedElasticNetFilter η dp K ε h σ bPre u₀ m) := rfl
@[simp, grind =]
theorem modifiedPipelineClusters_apply {H W kPre kFinal : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (m : ℕ) (bFinal : Fin kFinal → ℝ)
    (u₀ : PixelGrid2D H W → ℝ) (j : Fin (kFinal + 1)) :
    modifiedPipelineClusters η dp K ε h σ bPre m bFinal u₀ j =
      thresholdCluster Finset.univ bFinal (modifiedElasticNetFilter η dp K ε h σ bPre u₀ m) j :=
  rfl

/-- Stage-2 binary foreground mask of the modified multi-stage pipeline with Chebyshev
morphological closing of radius `nb`. -/
noncomputable def modifiedForegroundMask {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (m nb : ℕ) (thresh : ℝ)
    (u₀ : PixelGrid2D H W → ℝ) : Finset (PixelGrid2D H W) :=
  morphClosing (chebyshevPatch nb)
    (thresholdCluster Finset.univ (fun _ : Fin 1 ↦ thresh)
      (modifiedElasticNetFilter η dp K ε h σ bPre u₀ m) 1)
/-- Unfolding of `modifiedForegroundMask`. -/
theorem modifiedForegroundMask_def {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (m nb : ℕ) (thresh : ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    modifiedForegroundMask η dp K ε h σ bPre m nb thresh u₀ =
      morphClosing (chebyshevPatch nb)
        (thresholdCluster Finset.univ (fun _ : Fin 1 ↦ thresh)
          (modifiedElasticNetFilter η dp K ε h σ bPre u₀ m) 1) := rfl
/-- At patch radius `nb = 0`, `modifiedForegroundMask` equals the raw thresholded foreground. -/
@[simp]
theorem modifiedForegroundMask_zero_radius {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (m : ℕ) (thresh : ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    modifiedForegroundMask η dp K ε h σ bPre m 0 thresh u₀ =
      thresholdCluster Finset.univ (fun _ : Fin 1 ↦ thresh)
        (modifiedElasticNetFilter η dp K ε h σ bPre u₀ m) 1 := by
  rw [modifiedForegroundMask_def, morphClosing_chebyshevPatch_zero]

/-- Conductance validity of `modifiedConductanceMatrix` under `IsAdmissiblePipelineParams`. -/
theorem isConductanceMatrix_modifiedConductanceMatrix {H W kPre : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) (bPre : Fin kPre → ℝ)
    (u : PixelGrid2D H W → ℝ) :
    IsConductanceMatrix (modifiedConductanceMatrix dp K ε h σ bPre u) := by
  rw [modifiedConductanceMatrix_def]
  exact isConductanceMatrix_presegmentedConductanceMatrix hp.h_pos
    (fun g _ ↦ elasticNetRegDiffusivity_nonneg hp.eps_pos hp.dp_nonneg hp.K_nonneg g) σ _ _ u

/-- **Symmetric positive definiteness** of the modified Picard matrix at every iterate `m` under
`IsAdmissiblePipelineParams`. -/
theorem posDef_picardMatrix_modifiedElasticNetFilter {H W kPre : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) (bPre : Fin kPre → ℝ)
    (u₀ : PixelGrid2D H W → ℝ) (m : ℕ) :
    (picardMatrix η (modifiedConductanceMatrix dp K ε h σ bPre
      (modifiedElasticNetFilter η dp K ε h σ bPre u₀ m))).PosDef :=
  posDef_picardMatrix hp.eta_pos (isConductanceMatrix_modifiedConductanceMatrix hp bPre _)

/-- **Unique solvability** of the modified Picard system at every iteration `m`, with
`modifiedElasticNetFilter η dp K ε h σ bPre u₀ (m + 1)` solving `u₀`. -/
theorem existsUnique_picardMatrix_modifiedElasticNetFilter {H W kPre : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) (bPre : Fin kPre → ℝ)
    (u₀ rhs : PixelGrid2D H W → ℝ) (m : ℕ) :
    (∃! v : PixelGrid2D H W → ℝ,
        picardMatrix η (modifiedConductanceMatrix dp K ε h σ bPre
          (modifiedElasticNetFilter η dp K ε h σ bPre u₀ m)) *ᵥ v = rhs) ∧
      picardMatrix η (modifiedConductanceMatrix dp K ε h σ bPre
          (modifiedElasticNetFilter η dp K ε h σ bPre u₀ m)) *ᵥ
        modifiedElasticNetFilter η dp K ε h σ bPre u₀ (m + 1) = u₀ := by
  have hW := isConductanceMatrix_modifiedConductanceMatrix hp bPre
    (modifiedElasticNetFilter η dp K ε h σ bPre u₀ m)
  refine ⟨existsUnique_picardMatrix_mulVec_eq hp.eta_pos hW rhs, ?_⟩
  rw [modifiedElasticNetFilter_succ, modifiedElasticNetStep_eq_picardStep]
  exact picardMatrix_mulVec_picardStep hp.eta_pos hW u₀

/-- Under `Monotone bPre`, the Gaussian-smoothed presegmented guide image preserves `Set.Icc a b`.
-/
theorem discreteGaussianSmooth_presegmented_mem_Icc {H W kPre : ℕ} (σ : ℝ)
    {bPre : Fin kPre → ℝ} (hbPre : Monotone bPre) {u : PixelGrid2D H W → ℝ} {a b : ℝ}
    (hu : ∀ q, u q ∈ Set.Icc a b) (p : PixelGrid2D H W) :
    discreteGaussianSmooth σ
      (clusterSegmentedImage Finset.univ (thresholdCluster Finset.univ bPre u) u) p ∈
      Set.Icc a b :=
  discreteGaussianSmooth_clusterSegmentedImage_mem_Icc σ
    (isClusterPartition_thresholdCluster Finset.univ hbPre u).pairwiseDisjoint hu p

/-- Interval `[a, b]` preservation of `modifiedElasticNetFilter` for all `m : ℕ`. -/
theorem modifiedElasticNetFilter_mem_Icc {H W kPre : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) (bPre : Fin kPre → ℝ)
    {u₀ : PixelGrid2D H W → ℝ} {a b : ℝ} (hu₀ : ∀ q, u₀ q ∈ Set.Icc a b)
    (m : ℕ) (p : PixelGrid2D H W) :
    modifiedElasticNetFilter η dp K ε h σ bPre u₀ m p ∈ Set.Icc a b := by
  rw [modifiedElasticNetFilter_eq_picardIter]
  exact picardIter_mem_Icc hp.eta_pos (isConductanceMatrix_modifiedConductanceMatrix hp bPre)
    hu₀ hu₀ m p

/-- **Joint `[0, 1]` scaling preservation for the modified multi-stage pipeline**: under
`IsAdmissiblePipelineParams` and `Monotone bPre`, if `u₀` takes values in `[0, 1]`, then at every
iteration `m : ℕ` and pixel `p` both `modifiedElasticNetFilter η dp K ε h σ bPre u₀ m p` and its
Gaussian-smoothed presegmented guide image lie in `Set.Icc 0 1`. -/
theorem modifiedElasticNetFilter_and_guide_mem_unitInterval {H W kPre : ℕ} {K dp ε η h σ : ℝ}
    (hp : IsAdmissiblePipelineParams K dp ε η h σ) {bPre : Fin kPre → ℝ} (hbPre : Monotone bPre)
    {u₀ : PixelGrid2D H W → ℝ} (hu₀ : ∀ q, u₀ q ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (p : PixelGrid2D H W) :
    let u_m := modifiedElasticNetFilter η dp K ε h σ bPre u₀ m
    u_m p ∈ Set.Icc (0 : ℝ) 1 ∧
      discreteGaussianSmooth σ
        (clusterSegmentedImage Finset.univ (thresholdCluster Finset.univ bPre u_m) u_m) p ∈
        Set.Icc (0 : ℝ) 1 := by
  intro u_m
  have hu_m : ∀ q, u_m q ∈ Set.Icc (0 : ℝ) 1 := modifiedElasticNetFilter_mem_Icc hp bPre hu₀ m
  exact ⟨hu_m p, discreteGaussianSmooth_presegmented_mem_Icc σ hbPre hu_m p⟩

/-- **Cluster partition guarantee for `modifiedPipelineClusters`** whenever `Monotone bFinal`. -/
theorem isClusterPartition_modifiedPipelineClusters {H W kPre kFinal : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (m : ℕ) {bFinal : Fin kFinal → ℝ} (hbFinal : Monotone bFinal)
    (u₀ : PixelGrid2D H W → ℝ) :
    ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ
      (modifiedPipelineClusters η dp K ε h σ bPre m bFinal u₀) := by
  rw [modifiedPipelineClusters_def]; exact isClusterPartition_thresholdCluster Finset.univ hbFinal _

/-- **Morphological closure idempotence of `modifiedForegroundMask`**. -/
@[simp]
theorem morphClosing_modifiedForegroundMask {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (m nb : ℕ) (thresh : ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    morphClosing (chebyshevPatch nb)
        (modifiedForegroundMask η dp K ε h σ bPre m nb thresh u₀) =
      modifiedForegroundMask η dp K ε h σ bPre m nb thresh u₀ := by
  rw [modifiedForegroundMask_def]
  exact morphClosing_idem (isStructuringNeighborhood_chebyshevPatch nb) _

/-- **Extensivity of `modifiedForegroundMask`**: contains the raw above-threshold foreground. -/
theorem thresholdCluster_subset_modifiedForegroundMask {H W kPre : ℕ} (η dp K ε h σ : ℝ)
    (bPre : Fin kPre → ℝ) (m nb : ℕ) (thresh : ℝ) (u₀ : PixelGrid2D H W → ℝ) :
    thresholdCluster Finset.univ (fun _ : Fin 1 ↦ thresh)
      (modifiedElasticNetFilter η dp K ε h σ bPre u₀ m) 1 ⊆
        modifiedForegroundMask η dp K ε h σ bPre m nb thresh u₀ := by
  rw [modifiedForegroundMask_def]
  exact subset_morphClosing (isStructuringNeighborhood_chebyshevPatch nb) _

end ModifiedMultiStagePipeline

/-! ### Analytical edge-jump contrast amplification theorem -/

section EdgeJumpContrast

/-- Strict positivity of the presegmented elastic-net diffusivity jump `c(0) - c(Δ)` across an
object boundary of gradient contrast `0 < Δ` when `0 < dp < 2` and `0 < ε`. -/
theorem elasticNetRegDiffusivity_edge_jump_pos {dp : ℝ} (K : ℝ) {ε Δ : ℝ}
    (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hε : 0 < ε) (hΔ : 0 < Δ) :
    0 < elasticNetRegDiffusivity dp K ε 0 - elasticNetRegDiffusivity dp K ε Δ := by
  have hanti := (strictAntiOn_elasticNetRegDiffusivity_iff (K := K) hε).mpr ⟨hdp₀, hdp₂⟩
  exact sub_pos.mpr (hanti (le_refl 0) hΔ.le hΔ)

/-- **Analytical edge-jump contrast amplification theorem**: for `0 < dp < 2` and `0 < ε`, whenever
intra-region gradient noise has positive magnitude `0 < δ` and the noisy boundary gradient
satisfies `0 ≤ g_edge_noisy ≤ Δ`, eliminating intra-region noise (`δ → 0`) and restoring clean
boundary contrast `Δ` strictly amplifies the diffusivity jump between interior and boundary
regions (independently of `K`): `c(δ) - c(g_edge_noisy) < c(0) - c(Δ)`. -/
theorem elasticNetRegDiffusivity_edge_jump_strict_lt {dp : ℝ} (K : ℝ)
    {ε δ g_edge_noisy Δ : ℝ} (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hε : 0 < ε)
    (hδ : 0 < δ) (hg₀ : 0 ≤ g_edge_noisy) (hgΔ : g_edge_noisy ≤ Δ) :
    elasticNetRegDiffusivity dp K ε δ - elasticNetRegDiffusivity dp K ε g_edge_noisy <
      elasticNetRegDiffusivity dp K ε 0 - elasticNetRegDiffusivity dp K ε Δ := by
  have hanti := (strictAntiOn_elasticNetRegDiffusivity_iff (K := K) hε).mpr ⟨hdp₀, hdp₂⟩
  have hflat : elasticNetRegDiffusivity dp K ε δ < elasticNetRegDiffusivity dp K ε 0 :=
    hanti (le_refl 0) hδ.le hδ
  have hedge : elasticNetRegDiffusivity dp K ε Δ ≤ elasticNetRegDiffusivity dp K ε g_edge_noisy :=
    hanti.antitoneOn hg₀ (hg₀.trans hgΔ) hgΔ
  linarith

/-- Symmetric perturbation corollary: when intra-region gradient noise is `0 < δ` and boundary
gradient magnitude is attenuated to `Δ - δ` with `δ ≤ Δ` (in particular when `2 * δ < Δ`),
`c(δ) - c(Δ - δ) < c(0) - c(Δ)`. -/
theorem elasticNetRegDiffusivity_edge_jump_sub_delta_lt {dp : ℝ} (K : ℝ) {ε δ Δ : ℝ}
    (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hε : 0 < ε) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) :
    elasticNetRegDiffusivity dp K ε δ - elasticNetRegDiffusivity dp K ε (Δ - δ) <
      elasticNetRegDiffusivity dp K ε 0 - elasticNetRegDiffusivity dp K ε Δ :=
  elasticNetRegDiffusivity_edge_jump_strict_lt K hdp₀ hdp₂ hε hδ (sub_nonneg.mpr hδΔ)
    (sub_le_self Δ hδ.le)

/-- Within any cluster `K_part c` (`c ∈ C`) of a pairwise disjoint family, `clusterSegmentedImage`
has zero intensity difference between pixels in the same cluster. -/
theorem clusterSegmentedImage_sub_eq_zero_of_same_cluster {ι α : Type*} [DecidableEq ι]
    {C : Finset α} {K_part : α → Finset ι} (hdisj : (C : Set α).PairwiseDisjoint K_part)
    (u : ι → ℝ) {c : α} (hc : c ∈ C) {p q : ι} (hp : p ∈ K_part c) (hq : q ∈ K_part c) :
    clusterSegmentedImage C K_part u p - clusterSegmentedImage C K_part u q = 0 := by
  rw [clusterSegmentedImage_eq_centroid hdisj u hc hp,
    clusterSegmentedImage_eq_centroid hdisj u hc hq, sub_self]

/-- **Grid-conductance edge-jump amplification under presegmentation**: on `PixelGrid2D H W`, let
`(p_flat, q_flat)` be adjacent pixels belonging to the same presegmented cluster `K_part c` with
nonzero noisy difference `u p_flat ≠ u q_flat`, and let `(p_edge, q_edge)` be adjacent boundary
pixels where presegmentation preserves or increases intensity contrast
(`|u p_edge - u q_edge| ≤ |u_seg p_edge - u_seg q_edge|`). Then for `0 < dp < 2`, `0 < ε`, and
`0 < h`, the conductance jump from flat interior to object boundary is strictly larger on
`u_seg = clusterSegmentedImage C K_part u` than on `u`. -/
theorem gridConductanceMatrix_presegmented_edge_jump_gt {H W : ℕ} {α : Type*}
    {dp : ℝ} (K : ℝ) {ε h : ℝ} (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hε : 0 < ε) (hh : 0 < h)
    {C : Finset α} {K_part : α → Finset (PixelGrid2D H W)}
    (hdisj : (C : Set α).PairwiseDisjoint K_part) (u : PixelGrid2D H W → ℝ)
    {c : α} (hc : c ∈ C) {p_flat q_flat p_edge q_edge : PixelGrid2D H W}
    (hflat_nb : AreGridNeighbors p_flat q_flat) (hedge_nb : AreGridNeighbors p_edge q_edge)
    (hp_flat : p_flat ∈ K_part c) (hq_flat : q_flat ∈ K_part c)
    (hnoisy : u p_flat ≠ u q_flat)
    (hcontrast : |u p_edge - u q_edge| ≤
      |clusterSegmentedImage C K_part u p_edge - clusterSegmentedImage C K_part u q_edge|) :
    let u_seg := clusterSegmentedImage C K_part u
    let W_raw := gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h u
    let W_seg := gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h u_seg
    W_raw p_flat q_flat - W_raw p_edge q_edge < W_seg p_flat q_flat - W_seg p_edge q_edge := by
  intro u_seg W_raw W_seg
  dsimp only [W_raw, W_seg]
  rw [gridConductanceMatrix_apply, gridConductanceMatrix_apply,
    gridConductanceMatrix_apply, gridConductanceMatrix_apply,
    ite_eq_left_iff.mpr fun h0 ↦ absurd hflat_nb h0,
    ite_eq_left_iff.mpr fun h0 ↦ absurd hedge_nb h0,
    ite_eq_left_iff.mpr fun h0 ↦ absurd hflat_nb h0,
    ite_eq_left_iff.mpr fun h0 ↦ absurd hedge_nb h0]
  have hzero : |u_seg p_flat - u_seg q_flat| / h = 0 := by
    dsimp only [u_seg]
    rw [clusterSegmentedImage_sub_eq_zero_of_same_cluster hdisj u hc hp_flat hq_flat,
      abs_zero, zero_div]
  rw [hzero, ← mul_sub, ← mul_sub]
  have hδ : 0 < |u p_flat - u q_flat| / h :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hnoisy)) hh
  have hg₀ : 0 ≤ |u p_edge - u q_edge| / h := div_nonneg (abs_nonneg _) hh.le
  have hgΔ : |u p_edge - u q_edge| / h ≤ |u_seg p_edge - u_seg q_edge| / h :=
    div_le_div_of_nonneg_right hcontrast hh.le
  exact mul_lt_mul_of_pos_left
    (elasticNetRegDiffusivity_edge_jump_strict_lt K hdp₀ hdp₂ hε hδ hg₀ hgΔ)
    (by positivity : 0 < 1 / h ^ 2)

end EdgeJumpContrast

/-! ### Experimental parameter admissibility and joint 4 × 4 synthetic MRI non-vacuity -/

section ExperimentalParametersAndNonVacuity

/-- Verification of `IsAdmissiblePipelineParams` across all eight distinct experimental `(K, dp, ε,
η, h, σ)` parameter tuples used for the synthetic noise, synthetic blur, and low-field papaya MRI
benchmarks (`ε = 10⁻⁴`, `h = 1`, `σ = 1`). -/
theorem isAdmissiblePipelineParams_appendixA :
    IsAdmissiblePipelineParams (1 / 10) (6 / 5) (1 / 10000) (10 ^ 4) 1 1 ∧
      IsAdmissiblePipelineParams (1 / 10) (19 / 10) (1 / 10000) (10 ^ 5) 1 1 ∧
      IsAdmissiblePipelineParams (1 / 10) (9 / 5) (1 / 10000) (10 ^ 4) 1 1 ∧
      IsAdmissiblePipelineParams (1 / 10) 1 (1 / 10000) (10 ^ 4) 1 1 ∧
      IsAdmissiblePipelineParams (1 / 10) (9 / 5) (1 / 10000) (10 ^ 6) 1 1 ∧
      IsAdmissiblePipelineParams (1 / 10) (3 / 2) (1 / 10000) (10 ^ 6) 1 1 ∧
      IsAdmissiblePipelineParams (1 / 10) 1 (1 / 10000) (10 ^ 5) 1 1 ∧
      IsAdmissiblePipelineParams (1 / 10) (19 / 10) (1 / 10000) (10 ^ 3) 1 1 := by
  simp only [isAdmissiblePipelineParams_iff]; norm_num

/-- Non-degenerate ground-truth foreground region on `PixelGrid2D 4 4`: the central `2 × 2` square
`{(1, 1), (1, 2), (2, 1), (2, 2)}` surrounded by a 12-pixel background frame. -/
def syntheticGrid4x4GT : Finset (PixelGrid2D 4 4) := {(1, 1), (1, 2), (2, 1), (2, 2)}
/-- Definitional unfolding of `syntheticGrid4x4GT`. -/
theorem syntheticGrid4x4GT_def :
    syntheticGrid4x4GT = ({(1, 1), (1, 2), (2, 1), (2, 2)} : Finset (PixelGrid2D 4 4)) := rfl

/-- Clean two-intensity `[0, 1]`-scaled synthetic 2D MRI phantom on `PixelGrid2D 4 4` assigning
foreground intensity `4 / 5` on `syntheticGrid4x4GT` and background intensity `1 / 5` outside. -/
noncomputable def syntheticCleanImage4x4 (p : PixelGrid2D 4 4) : ℝ :=
  if p ∈ syntheticGrid4x4GT then 4 / 5 else 1 / 5
/-- Unfolding of `syntheticCleanImage4x4`. -/
theorem syntheticCleanImage4x4_def :
    syntheticCleanImage4x4 = fun p ↦ if p ∈ syntheticGrid4x4GT then 4 / 5 else 1 / 5 := rfl
@[simp, grind =]
theorem syntheticCleanImage4x4_apply (p : PixelGrid2D 4 4) :
    syntheticCleanImage4x4 p = if p ∈ syntheticGrid4x4GT then 4 / 5 else 1 / 5 := rfl

/-- Exact complex 2D unitary DFT k-space frequency signal of `syntheticCleanImage4x4`. -/
noncomputable def syntheticKSpace4x4 : EuclideanSpace ℂ (PixelGrid2D 4 4) :=
  dft2DLinearIsometryEquiv 4 4 (realImageToComplex syntheticCleanImage4x4)
/-- Unfolding of `syntheticKSpace4x4`. -/
theorem syntheticKSpace4x4_def :
    syntheticKSpace4x4 =
      dft2DLinearIsometryEquiv 4 4 (realImageToComplex syntheticCleanImage4x4) := rfl

private lemma elasticNetRegDiffusivity_three_halves_le_eight (g : ℝ) :
    elasticNetRegDiffusivity (3 / 2) (1 / 10) (1 / 10000) g ≤ 8 := by
  have hε : (0 : ℝ) < 1 / 10000 := by norm_num
  have hanti : AntitoneOn (elasticNetRegDiffusivity (3 / 2) (1 / 10) (1 / 10000)) (Set.Ici 0) :=
    (antitoneOn_elasticNetRegDiffusivity_iff hε).mpr (by norm_num)
  have hle0 : elasticNetRegDiffusivity (3 / 2) (1 / 10) (1 / 10000) g ≤
      elasticNetRegDiffusivity (3 / 2) (1 / 10) (1 / 10000) 0 := by
    rw [← elasticNetRegDiffusivity_abs]
    exact hanti (le_refl 0) (abs_nonneg g) (abs_nonneg g)
  have hval0 : elasticNetRegDiffusivity (3 / 2) (1 / 10) (1 / 10000) 0 = 38 / 5 := by
    rw [elasticNetRegDiffusivity_apply]
    have hbase : (1 / ((0 : ℝ) ^ 2 + 1 / 10000)) = (10 : ℝ) ^ (4 : ℝ) := by norm_num
    have hexp : (1 : ℝ) - (3 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
    rw [hbase, hexp, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  linarith

private lemma gridConductance_three_halves_le_eight (w : PixelGrid2D 4 4 → ℝ)
    (p q : PixelGrid2D 4 4) :
    gridConductanceMatrix (elasticNetRegDiffusivity (3 / 2) (1 / 10) (1 / 10000)) 1 w p q ≤ 8 := by
  rw [gridConductanceMatrix_apply]
  split_ifs
  · simpa using elasticNetRegDiffusivity_three_halves_le_eight (|w p - w q| / 1)
  · norm_num

private lemma picardStep_high_fidelity_sub_lt_tenth
    {W : Matrix (PixelGrid2D 4 4) (PixelGrid2D 4 4) ℝ}
    (hW : IsConductanceMatrix W) (hW_bdd : ∀ p q, W p q ≤ 8) (p : PixelGrid2D 4 4) :
    |((picardMatrix (10 ^ 4) W)⁻¹ *ᵥ syntheticCleanImage4x4) p - syntheticCleanImage4x4 p| <
      1 / 10 := by
  let v : PixelGrid2D 4 4 → ℝ := picardStep (10 ^ 4) (fun _ ↦ W) syntheticCleanImage4x4 0
  have hv_eq : ((picardMatrix (10 ^ 4) W)⁻¹ *ᵥ syntheticCleanImage4x4) = v := rfl
  rw [hv_eq]
  have hη : (0 : ℝ) < 10 ^ 4 := by norm_num
  have hclean_Icc : ∀ q, syntheticCleanImage4x4 q ∈ Set.Icc (0 : ℝ) 1 := fun q ↦ by
    rw [syntheticCleanImage4x4_apply]; split_ifs <;> constructor <;> norm_num
  have hv_Icc : ∀ q, v q ∈ Set.Icc (0 : ℝ) 1 := picardStep_mem_Icc hη hW hclean_Icc
  have hsys := congr_fun (picardMatrix_mulVec_picardStep (u := (0 : PixelGrid2D 4 4 → ℝ))
    (W := fun _ ↦ W) hη hW syntheticCleanImage4x4) p
  rw [picardMatrix_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hW.discreteDivMatrix_mulVec_apply] at hsys
  change v p - (1 / (10 : ℝ) ^ 4) * ∑ q : PixelGrid2D 4 4, W p q * (v q - v p) =
    syntheticCleanImage4x4 p at hsys
  have hdiff : v p - syntheticCleanImage4x4 p =
      (1 / (10 : ℝ) ^ 4) * ∑ q : PixelGrid2D 4 4, W p q * (v q - v p) := by linarith
  have hterm_le : ∀ q : PixelGrid2D 4 4, |W p q * (v q - v p)| ≤ 8 := fun q ↦ by
    rw [abs_mul, abs_of_nonneg (hW.nonneg p q)]
    have hv_diff : |v q - v p| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hv_Icc q).1, (hv_Icc p).2],
        by linarith [(hv_Icc q).2, (hv_Icc p).1]⟩
    nlinarith [hW_bdd p q, hW.nonneg p q]
  have hsum_le : |∑ q : PixelGrid2D 4 4, W p q * (v q - v p)| ≤ 128 := by
    calc |∑ q : PixelGrid2D 4 4, W p q * (v q - v p)|
        ≤ ∑ q : PixelGrid2D 4 4, |W p q * (v q - v p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : PixelGrid2D 4 4, (8 : ℝ) := Finset.sum_le_sum fun q _ ↦ hterm_le q
      _ = 128 := by simp [Fintype.card_prod, Fintype.card_fin]; norm_num
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 4)]
  linarith

private lemma thresholdCluster_half_eq_syntheticGrid4x4GT {v : PixelGrid2D 4 4 → ℝ}
    (hv : ∀ p, |v p - syntheticCleanImage4x4 p| < 1 / 10) :
    thresholdCluster Finset.univ (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) v 1 = syntheticGrid4x4GT := by
  ext p
  rw [mem_thresholdCluster_iff]
  simp only [Finset.mem_univ, true_and, Fin.val_one, lt_self_iff_false, IsEmpty.forall_iff,
    and_true, Nat.lt_one_iff, forall_const]
  have hp := abs_lt.mp (hv p)
  rw [syntheticCleanImage4x4_apply] at hp
  by_cases hmem : p ∈ syntheticGrid4x4GT
  · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hmem h0] at hp
    exact ⟨fun _ ↦ hmem, fun _ ↦ by linarith⟩
  · rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hmem] at hp
    exact ⟨fun hgt ↦ absurd hgt (by linarith), fun h ↦ absurd h hmem⟩

private lemma basicElasticNetStep_syntheticCleanImage4x4_ne :
    basicElasticNetStep (10 ^ 4) (3 / 2) (1 / 10) (1 / 10000) 1 syntheticCleanImage4x4 ≠
      syntheticCleanImage4x4 := by
  intro heq
  rw [basicElasticNetStep_eq_picardStep] at heq
  let W := gridConductanceMatrix (elasticNetRegDiffusivity (3 / 2) (1 / 10) (1 / 10000)) 1
    syntheticCleanImage4x4
  have hW : IsConductanceMatrix W :=
    isConductanceMatrix_gridConductanceMatrix_elasticNetReg (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) syntheticCleanImage4x4
  have hstat := (picardStep_eq_self_iff (W := gridConductanceMatrix
    (elasticNetRegDiffusivity (3 / 2) (1 / 10) (1 / 10000)) 1)
    (by norm_num : (0 : ℝ) < 10 ^ 4) hW syntheticCleanImage4x4).mp heq
  have hp11 := congr_fun hstat (1, 1)
  simp only [sub_self, smul_zero, add_zero, Pi.zero_apply] at hp11
  rw [hW.discreteDivMatrix_mulVec_apply] at hp11
  have h11_mem : ((1 : Fin 4), (1 : Fin 4)) ∈ syntheticGrid4x4GT := by decide
  have h01_notMem : ((0 : Fin 4), (1 : Fin 4)) ∉ syntheticGrid4x4GT := by decide
  have hnb : AreGridNeighbors ((1 : Fin 4), (1 : Fin 4)) (0, 1) := by
    rw [areGridNeighbors_iff]; decide
  have hnonpos : ∀ q : PixelGrid2D 4 4,
      W (1, 1) q * (syntheticCleanImage4x4 q - syntheticCleanImage4x4 (1, 1)) ≤ 0 := fun q ↦ by
    refine mul_nonpos_of_nonneg_of_nonpos (hW.nonneg (1, 1) q) (sub_nonpos.mpr ?_)
    rw [syntheticCleanImage4x4_apply, syntheticCleanImage4x4_apply,
      ite_eq_left_iff.mpr fun h0 ↦ absurd h11_mem h0]
    split_ifs <;> norm_num
  have hneg01 : W (1, 1) (0, 1) *
      (syntheticCleanImage4x4 (0, 1) - syntheticCleanImage4x4 (1, 1)) < 0 := by
    have hWpos : 0 < W (1, 1) (0, 1) := by
      dsimp only [W]
      rw [gridConductanceMatrix_apply, ite_eq_left_iff.mpr fun h0 ↦ absurd hnb h0]
      exact mul_pos (by norm_num)
        (elasticNetRegDiffusivity_pos (by norm_num) (by norm_num) (by norm_num) _)
    have hsub_neg : syntheticCleanImage4x4 (0, 1) - syntheticCleanImage4x4 (1, 1) < 0 := by
      rw [syntheticCleanImage4x4_apply, syntheticCleanImage4x4_apply,
        ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h01_notMem,
        ite_eq_left_iff.mpr fun h0 ↦ absurd h11_mem h0]
      norm_num
    exact mul_neg_of_pos_of_neg hWpos hsub_neg
  have hsum_neg : ∑ q : PixelGrid2D 4 4,
      W (1, 1) q * (syntheticCleanImage4x4 q - syntheticCleanImage4x4 (1, 1)) < 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))]
    have herase : ∑ q ∈ Finset.univ.erase ((0 : Fin 4), (1 : Fin 4)),
        W (1, 1) q * (syntheticCleanImage4x4 q - syntheticCleanImage4x4 (1, 1)) ≤ 0 :=
      Finset.sum_nonpos fun q _ ↦ hnonpos q
    linarith
  linarith

/-- **Joint intended-domain non-vacuity theorem on `PixelGrid2D 4 4`**: simultaneously certifies
(i) parameter admissibility `(K, dp, ε, η, h, σ) = (1 / 10, 3 / 2, 10⁻⁴, 10⁴, 1, 1)`,
(ii) nontrivial foreground `syntheticGrid4x4GT.Nonempty` and background
`syntheticGrid4x4GTᶜ.Nonempty`,
(iii) exact 2D DFT k-space spatial reconstruction, `[0, 1]` scaling, and non-constant variance
`0 < sdam Finset.univ syntheticCleanImage4x4`,
(iv) symmetric positive definiteness of both the basic and modified Picard matrices, `[0, 1]`
invariance of both `basicElasticNetFilter` and `modifiedElasticNetFilter` at all step counts
`m : ℕ`, and strict Vogel–Oman energy descent for `m = 1`, and
(v) well-guardedness of `jaccardScore`, `diceCoeff`, and `segAccuracy` against `syntheticGrid4x4GT`
together with exact `1`-score ground-truth recovery (`JS = 1`, `DSC = 1`, `SA = 1`) across all
iterates `m : ℕ` of both the basic and modified pipelines. -/
theorem exists_nondegenerate_mri_pipeline_witness :
    let bPre : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let u_rec := mriSpatialReconstruct syntheticKSpace4x4
    IsAdmissiblePipelineParams (1 / 10) (3 / 2) (1 / 10000) (10 ^ 4) 1 1 ∧
      syntheticGrid4x4GT.Nonempty ∧
      syntheticGrid4x4GTᶜ.Nonempty ∧
      u_rec = syntheticCleanImage4x4 ∧
      (∀ p, syntheticCleanImage4x4 p ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < sdam Finset.univ syntheticCleanImage4x4 ∧
      (∀ m : ℕ,
        (picardMatrix (10 ^ 4)
          (gridConductanceMatrix (elasticNetRegDiffusivity (3 / 2) (1 / 10) (1 / 10000)) 1
            (basicElasticNetFilter (10 ^ 4) (3 / 2) (1 / 10) (1 / 10000) 1 u_rec m))).PosDef ∧
        (picardMatrix (10 ^ 4)
          (modifiedConductanceMatrix (3 / 2) (1 / 10) (1 / 10000) 1 1 bPre
            (modifiedElasticNetFilter (10 ^ 4) (3 / 2) (1 / 10) (1 / 10000) 1 1 bPre
              u_rec m))).PosDef ∧
        (∀ p, basicElasticNetFilter (10 ^ 4) (3 / 2) (1 / 10) (1 / 10000) 1 u_rec m p ∈
          Set.Icc (0 : ℝ) 1) ∧
        (∀ p, modifiedElasticNetFilter (10 ^ 4) (3 / 2) (1 / 10) (1 / 10000) 1 1 bPre u_rec m p ∈
          Set.Icc (0 : ℝ) 1)) ∧
      discreteElasticNetEnergy (10 ^ 4) (3 / 2) (1 / 10) (1 / 10000) 1 u_rec
          (basicElasticNetStep (10 ^ 4) (3 / 2) (1 / 10) (1 / 10000) 1 u_rec) <
        discreteElasticNetEnergy (10 ^ 4) (3 / 2) (1 / 10) (1 / 10000) 1 u_rec u_rec ∧
      Nonempty (PixelGrid2D 4 4) ∧
      (∀ A : Finset (PixelGrid2D 4 4), (A ∪ syntheticGrid4x4GT).Nonempty) ∧
      (∀ m : ℕ,
        let A_basic := basicForegroundMask (10 ^ 4) (3 / 2) (1 / 10) (1 / 10000) 1 m 0 (1 / 2)
          u_rec
        let A_mod := modifiedForegroundMask (10 ^ 4) (3 / 2) (1 / 10) (1 / 10000) 1 1 bPre m 0
          (1 / 2) u_rec
        jaccardScore A_basic syntheticGrid4x4GT = 1 ∧
          diceCoeff A_basic syntheticGrid4x4GT = 1 ∧
          segAccuracy A_basic syntheticGrid4x4GT = 1 ∧
          jaccardScore A_mod syntheticGrid4x4GT = 1 ∧
          diceCoeff A_mod syntheticGrid4x4GT = 1 ∧
          segAccuracy A_mod syntheticGrid4x4GT = 1) := by
  intro bPre u_rec
  have hp : IsAdmissiblePipelineParams (1 / 10) (3 / 2) (1 / 10000) (10 ^ 4) 1 1 := by
    rw [isAdmissiblePipelineParams_iff]; norm_num
  have hgt_ne : syntheticGrid4x4GT.Nonempty := ⟨(1, 1), by decide⟩
  have hgt_compl_ne : syntheticGrid4x4GTᶜ.Nonempty := ⟨(0, 0), by decide⟩
  have hu_rec : u_rec = syntheticCleanImage4x4 := by
    dsimp only [u_rec]
    rw [syntheticKSpace4x4_def, mriSpatialReconstruct_dft2D_realImageToComplex]
  have hclean_Icc : ∀ p, syntheticCleanImage4x4 p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ by
    rw [syntheticCleanImage4x4_apply]; split_ifs <;> constructor <;> norm_num
  have hsdam : 0 < sdam Finset.univ syntheticCleanImage4x4 := by
    rw [sdam_pos_iff]
    refine ⟨⟨(0, 0), Finset.mem_univ _⟩, (1, 1), Finset.mem_univ _, (0, 0), Finset.mem_univ _, ?_⟩
    have h11 : ((1 : Fin 4), (1 : Fin 4)) ∈ syntheticGrid4x4GT := by decide
    have h00 : ((0 : Fin 4), (0 : Fin 4)) ∉ syntheticGrid4x4GT := by decide
    rw [syntheticCleanImage4x4_apply, syntheticCleanImage4x4_apply,
      ite_eq_left_iff.mpr fun h0 ↦ absurd h11 h0,
      ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h00]
    norm_num
  have hu_rec_Icc : ∀ p, u_rec p ∈ Set.Icc (0 : ℝ) 1 := hu_rec ▸ hclean_Icc
  have hguard : ∀ A : Finset (PixelGrid2D 4 4), (A ∪ syntheticGrid4x4GT).Nonempty :=
    fun A ↦ hgt_ne.mono Finset.subset_union_right
  refine ⟨hp, hgt_ne, hgt_compl_ne, hu_rec, hclean_Icc, hsdam, fun m ↦ ?_, ?_, ⟨(0, 0)⟩, hguard,
    fun m ↦ ?_⟩
  · exact ⟨posDef_picardMatrix_basicElasticNetFilter hp u_rec m,
      posDef_picardMatrix_modifiedElasticNetFilter hp bPre u_rec m,
      basicElasticNetFilter_mem_unitInterval hp hu_rec_Icc m,
      modifiedElasticNetFilter_mem_Icc hp bPre hu_rec_Icc m⟩
  · rw [hu_rec]
    exact discreteElasticNetEnergy_basicElasticNetStep_lt_of_ne hp syntheticCleanImage4x4
      basicElasticNetStep_syntheticCleanImage4x4_ne
  · dsimp only
    rw [hu_rec, basicForegroundMask_zero_radius, modifiedForegroundMask_zero_radius]
    have hA_basic : thresholdCluster Finset.univ (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
        (basicElasticNetFilter (10 ^ 4) (3 / 2) (1 / 10) (1 / 10000) 1
          syntheticCleanImage4x4 m) 1 = syntheticGrid4x4GT := by
      refine thresholdCluster_half_eq_syntheticGrid4x4GT fun p ↦ ?_
      cases m with
      | zero => rw [basicElasticNetFilter_zero, sub_self, abs_zero]; norm_num
      | succ k =>
        rw [basicElasticNetFilter_succ, picardStep_def]
        exact picardStep_high_fidelity_sub_lt_tenth
          (isConductanceMatrix_basicElasticNetFilter hp syntheticCleanImage4x4 k)
          (gridConductance_three_halves_le_eight _) p
    have hA_mod : thresholdCluster Finset.univ (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
        (modifiedElasticNetFilter (10 ^ 4) (3 / 2) (1 / 10) (1 / 10000) 1 1 bPre
          syntheticCleanImage4x4 m) 1 = syntheticGrid4x4GT := by
      refine thresholdCluster_half_eq_syntheticGrid4x4GT fun p ↦ ?_
      cases m with
      | zero => rw [modifiedElasticNetFilter_zero, sub_self, abs_zero]; norm_num
      | succ k =>
        rw [modifiedElasticNetFilter_succ, modifiedElasticNetStep_def]
        exact picardStep_high_fidelity_sub_lt_tenth
          (isConductanceMatrix_modifiedConductanceMatrix hp bPre _)
          (fun p' q' ↦ by
            rw [modifiedConductanceMatrix_apply, presegmentedConductanceMatrix_apply]
            exact gridConductance_three_halves_le_eight _ p' q') p
    rw [hA_basic, hA_mod]
    have hjs : jaccardScore syntheticGrid4x4GT syntheticGrid4x4GT = 1 :=
      (jaccardScore_eq_one_iff (hguard syntheticGrid4x4GT)).mpr rfl
    have hdsc : diceCoeff syntheticGrid4x4GT syntheticGrid4x4GT = 1 :=
      (diceCoeff_eq_one_iff (hguard syntheticGrid4x4GT)).mpr rfl
    have hsa : segAccuracy syntheticGrid4x4GT syntheticGrid4x4GT = 1 :=
      (segAccuracy_eq_one_iff syntheticGrid4x4GT syntheticGrid4x4GT).mpr rfl
    exact ⟨hjs, hdsc, hsa, hjs, hdsc, hsa⟩

end ExperimentalParametersAndNonVacuity

end Papers.arxiv_2509_02342
