module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "New
   duality in choices of feature spaces via kernel analysis", arXiv:2501.11206,
   https://arxiv.org/abs/2501.11206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.KernelOperations
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2501_11206.Preliminaries

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.Gram.PosSemidef

/-!
# Feature Space Realizations, Duality, and Kernel Operations

Feature maps and feature space realizations for positive-definite kernels, orthonormal-basis and
Gaussian random-field realizations, Bergman and real-restricted Szegő examples, mutual RKHS
feature duality, and closure of feature realizations under Hilbert tensor products, infinite `ℓ²`
direct sums, and Aronszajn sums from `arXiv:2501.11206`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_11206.IsFeatureMap`, `Papers.arxiv_2501_11206.IsFeatureSpace`,
  `Papers.arxiv_2501_11206.isFeatureMap_scalarKerFun`,
  `Papers.arxiv_2501_11206.isFeatureMap_reproducingVec`,
  `Papers.arxiv_2501_11206.isFeatureMap_kolmogorovFeature`,
  `Papers.arxiv_2501_11206.l2CovarianceKernel`,
  `Papers.arxiv_2501_11206.realFieldToComplexLp`: feature maps, feature spaces, and canonical
  reproducing, Kolmogorov, and `L²(Ω, P)` covariance realizations.
* `Papers.arxiv_2501_11206.hilbertBasisEquiv`,
  `Papers.arxiv_2501_11206.exists_isFeatureMap_scalarKernel_of_isometryEquiv`,
  `Papers.arxiv_2501_11206.onbFeatureMap`, `Papers.arxiv_2501_11206.rawOnbFeatureMap`,
  `Papers.arxiv_2501_11206.not_isFeatureMap_szegoKernel_rawOnbFeatureMap`: equal-dimension
  Hilbert feature realizations, explicit orthonormal-basis series, and un-conjugated comparison.
* `Papers.arxiv_2501_11206.lpFeatureMap`, `Papers.arxiv_2501_11206.gaussianSeqMeasure`,
  `Papers.arxiv_2501_11206.coordGaussianLp`, `Papers.arxiv_2501_11206.gaussianFeatureMap`,
  `Papers.arxiv_2501_11206.bergmanMonomialBasis`,
  `Papers.arxiv_2501_11206.bergmanGaussianFeatureMap`: `L²(M, μ)` orthonormal feature maps,
  infinite-product Gaussian sequence space `ℕ → ℝ`, and the Bergman kernel realization on the disk.
* `Papers.arxiv_2501_11206.dualFeatureLeft`, `Papers.arxiv_2501_11206.dualFeatureRight`,
  `Papers.arxiv_2501_11206.rawDualFeatureLeft`, `Papers.arxiv_2501_11206.openUnitInterval`,
  `Papers.arxiv_2501_11206.realSzegoKernel`, `Papers.arxiv_2501_11206.realSzegoMonomialBasis`,
  `Papers.arxiv_2501_11206.realSzegoToHardyFeatureMap`: mutual RKHS feature duality and the
  restricted Szegő kernel on `(-1, 1)` realized inside the Hardy–Szegő space on `unitDisk`.
* `Papers.arxiv_2501_11206.tensorFeatureMap`, `Papers.arxiv_2501_11206.tsumKernel`,
  `Papers.arxiv_2501_11206.directSumFeatureMap`, `Papers.arxiv_2501_11206.prodFeatureMap`,
  `Papers.arxiv_2501_11206.norm_sq_sumSpace_eq_sInf`,
  `Papers.arxiv_2501_11206.antiDiagIntersectionSubmodule`,
  `Papers.arxiv_2501_11206.sumSpaceEquivAntiDiagOrthogonal`: completed tensor-product, `ℓ²`
  direct-sum, and binary sum feature maps, plus the Aronszajn sum RKHS norm and quotient structure.

## Source correspondence

* `\label{sec:3}`:
  - `\label{def:C1}` and remark: `IsFeatureMap`, `IsFeatureSpace`, `isFeatureMap_scalarKerFun`,
    `isFeatureMap_reproducingVec`, `isFeatureMap_kolmogorovFeature`, `l2CovarianceKernel`,
    `isFeatureMap_l2CovarianceKernel`, `realFieldToComplexLp`, `isFeatureMap_realFieldToComplexLp`.
  - `\label{prop:c3}`: `hilbertBasisEquiv`,
    `exists_isFeatureMap_scalarKernel_of_isometryEquiv`, `onbFeatureMap`,
    `isFeatureMap_onbFeatureMap`, `rawOnbFeatureMap`,
    `not_isFeatureMap_szegoKernel_rawOnbFeatureMap`.
  - `\label{exa:c4}` (1–3): `gaussianSeqMeasure`, `coordGaussianLp`, `orthonormal_coordGaussianLp`,
    `gaussianFeatureMap`, `isFeatureMap_gaussianFeatureMap`, `hasSum_bergmanKernel`,
    `bergmanMonomialBasis`, `bergmanGaussianFeatureMap`, `isFeatureMap_bergmanGaussianFeatureMap`,
    `lpFeatureMap`, `isFeatureMap_lpFeatureMap`, `scalarKernel_eq_integral_lpFeatureMap`.
  - `\label{subsec:3-1}`: `dualFeatureLeft`,
    `dualFeatureRight`, `isFeatureMap_dualFeature_pair`, `rawDualFeatureLeft`,
    `not_isFeatureMap_szegoKernel_rawDualFeatureLeft`, `openUnitInterval`, `realSzegoKernel`,
    `realSzegoMonomialBasis`, `realSzegoToHardyFeatureMap`,
    `isFeatureMap_realSzegoToHardyFeatureMap`.
  - Subsection 3.2 (`\label{prop:3-7}`, `\label{eq:c2}`–`\label{eq:c4}`, direct sums, and Aronszajn
    sums): `tensorFeatureMap`, `isFeatureMap_tensorFeatureMap`, `tsumKernel`,
    `directSumFeatureMap`, `isFeatureMap_directSumFeatureMap`, `isPosDefKernel_tsumKernel`,
    `prodFeatureMap`, `IsFeatureMap.add`, `scalarKernel_sumSpace`, `norm_sq_sumSpace_eq_sInf`,
    `antiDiagIntersectionSubmodule`, `sumSpaceEquivAntiDiagOrthogonal`.

## Formalization Notes

* Under the inner-product convention of `\label{def:b1}` and `\label{def:C1}` (conjugate-linear in
  the first slot, `K(x, y) = ⟪φ(x), φ(y)⟫`), the un-conjugated series `φ_raw(x) = ∑_n f_n(x) ζ_n`
  in `\label{eq:s3}`, and `\label{prop:3-5}` satisfies
  `⟪φ_raw(x), φ_raw(y)⟫ = ∑_n conj(f_n(x)) f_n(y) = conj(K(x, y)) = K(y, x)`, which equals
  `K(x, y)` when `K` is real-valued (as in `\label{exa:c6}`) but fails for non-real kernels
  (`not_isFeatureMap_szegoKernel_rawOnbFeatureMap`,
  `not_isFeatureMap_szegoKernel_rawDualFeatureLeft`); conjugating the scalar coefficients
  `φ(x) = ∑_n conj(f_n(x)) ζ_n` yields `⟪φ(x), φ(y)⟫ = K(x, y)` for all complex kernels.
* In the displayed Aronszajn sum-norm formula in Subsection 3.2, the second summand has a
  typographical subscript `‖F₁‖_{H_{K₂}}²` in place of `‖F₂‖_{H_{K₂}}²`; `norm_sq_sumSpace_eq_sInf`
  formalizes the Aronszajn sum norm `inf { ‖f₁‖² + ‖f₂‖² | f₁ + f₂ = F }`.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal TensorProduct lp

namespace Papers.arxiv_2501_11206

/-! ### 1. Feature maps, feature spaces, and canonical realizations -/

section FeatureMap

/-- A map `φ : X → L` into a complex inner product space `L` is a feature map for a kernel
`K : X → X → ℂ` if `K x y = ⟪φ x, φ y⟫_ℂ` for all `x, y : X`. -/
def IsFeatureMap {X L : Type*} [SeminormedAddCommGroup L] [InnerProductSpace ℂ L]
    (K : X → X → ℂ) (φ : X → L) : Prop := ∀ x y : X, K x y = ⟪φ x, φ y⟫_ℂ

/-- Definitional unfolding of `IsFeatureMap`. -/
theorem isFeatureMap_def {X L : Type*} [SeminormedAddCommGroup L] [InnerProductSpace ℂ L]
    (K : X → X → ℂ) (φ : X → L) : IsFeatureMap K φ = ∀ x y : X, K x y = ⟪φ x, φ y⟫_ℂ := by rfl

/-- Unfolding equivalence for `IsFeatureMap`. -/
@[simp, grind =]
theorem isFeatureMap_iff {X L : Type*} [SeminormedAddCommGroup L] [InnerProductSpace ℂ L]
    {K : X → X → ℂ} {φ : X → L} : IsFeatureMap K φ ↔ ∀ x y : X, K x y = ⟪φ x, φ y⟫_ℂ := by rfl

/-- A complex inner product space `L` is a feature space for `K : X → X → ℂ` if it admits a
feature map `φ : X → L` realizing `K`. -/
def IsFeatureSpace {X : Type*} (K : X → X → ℂ) (L : Type*)
    [SeminormedAddCommGroup L] [InnerProductSpace ℂ L] : Prop := ∃ φ : X → L, IsFeatureMap K φ

/-- Definitional unfolding of `IsFeatureSpace`. -/
theorem isFeatureSpace_def {X : Type*} (K : X → X → ℂ) (L : Type*)
    [SeminormedAddCommGroup L] [InnerProductSpace ℂ L] :
    IsFeatureSpace K L = ∃ φ : X → L, IsFeatureMap K φ := by rfl

/-- Unfolding equivalence for `IsFeatureSpace`. -/
@[simp, grind =]
theorem isFeatureSpace_iff {X : Type*} {K : X → X → ℂ} {L : Type*}
    [SeminormedAddCommGroup L] [InnerProductSpace ℂ L] :
    IsFeatureSpace K L ↔ ∃ φ : X → L, IsFeatureMap K φ := by rfl

section BasicAPI

variable {X L L' : Type*} [SeminormedAddCommGroup L] [InnerProductSpace ℂ L]
  [SeminormedAddCommGroup L'] [InnerProductSpace ℂ L'] {K : X → X → ℂ} {φ : X → L}

/-- Every feature map witnesses that its codomain is a feature space for `K`. -/
theorem IsFeatureMap.isFeatureSpace (hφ : IsFeatureMap K φ) : IsFeatureSpace K L := ⟨φ, hφ⟩

/-- Every kernel admitting a feature map into a complex inner product space is positive definite. -/
theorem IsFeatureMap.isPosDefKernel (hφ : IsFeatureMap K φ) : IsPosDefKernel K := by
  let ψ : X → SeparationQuotient L := fun x ↦ SeparationQuotient.mk (φ x)
  rw [isPosDefKernel_iff, show K = Matrix.gram ℂ ψ from
    Matrix.ext fun x y ↦ (hφ x y).trans (SeparationQuotient.inner_mk_mk (φ x) (φ y)).symm]
  exact TauCeti.posSemidef_gram ℂ ψ

/-- Squared norm of a feature vector equals the real part of the diagonal kernel entry. -/
theorem IsFeatureMap.norm_sq_eq_re_diag (hφ : IsFeatureMap K φ) (x : X) :
    ‖φ x‖ ^ 2 = (K x x).re := by
  rw [hφ x x, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]

/-- Postcomposition of a feature map with a complex linear isometry remains a feature map. -/
theorem IsFeatureMap.comp_isometry (hφ : IsFeatureMap K φ) (U : L →ₗᵢ[ℂ] L') :
    IsFeatureMap K (U ∘ φ) := fun x y ↦ by
  rw [Function.comp_apply, Function.comp_apply, U.inner_map_map, hφ x y]

/-- Finite quadratic-form identity for any feature map `φ : X → L`. -/
theorem IsFeatureMap.norm_sum_smul_sq {ι : Type*} (hφ : IsFeatureMap K φ)
    (s : Finset ι) (c : ι → ℂ) (x : ι → X) :
    ((‖∑ i ∈ s, c i • φ (x i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * K (x i) (x j) := by
  have hinner : ⟪∑ i ∈ s, c i • φ (x i), ∑ j ∈ s, c j • φ (x j)⟫_ℂ =
      ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * K (x i) (x j) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, inner_smul_right, ← hφ (x i) (x j), mul_assoc]
  rw [← hinner, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

end BasicAPI

/-- Canonical reproducing-vector feature realization in any scalar complex RKHS `H`. -/
theorem isFeatureMap_scalarKerFun (H : Type*) {X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] :
    IsFeatureMap (scalarKernel H) (scalarKerFun H) :=
  fun x y ↦ (inner_scalarKerFun_scalarKerFun x y).symm

/-- Canonical reproducing-vector feature realization in `KernelRKHS K hK`. -/
theorem isFeatureMap_reproducingVec {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) :
    IsFeatureMap K (reproducingVec K hK) := fun x y ↦ (inner_reproducingVec_self K hK x y).symm

/-- Canonical Kolmogorov completion feature realization for a positive-definite kernel `K`. -/
theorem isFeatureMap_kolmogorovFeature {X : Type*} {K : X → X → ℂ} (hK : IsPosDefKernel K) :
    IsFeatureMap K (isPosDefKernel_iff.mp hK).kolmogorovFeature :=
  fun x y ↦ ((isPosDefKernel_iff.mp hK).inner_kolmogorovFeature x y).symm

/-- Finite linear-combination squared-norm formula in the Kolmogorov completion. -/
theorem norm_sum_smul_kolmogorovFeature_sq {X : Type*} {K : X → X → ℂ} (hK : IsPosDefKernel K)
    (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ) :
    ((‖∑ i : Fin n, c i • (isPosDefKernel_iff.mp hK).kolmogorovFeature (x i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin n, ∑ j : Fin n, conj (c i) * c j * K (x i) (x j) :=
  (isFeatureMap_kolmogorovFeature hK).norm_sum_smul_sq Finset.univ c x

/-- Covariance kernel `(x, y) ↦ ∫ ω, conj (W x ω) * W y ω ∂P` of `W : X → Lp ℂ 2 P`. -/
def l2CovarianceKernel {X Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : X → Lp ℂ 2 P) (x y : X) : ℂ := ∫ ω, conj (W x ω) * W y ω ∂P

/-- Definitional unfolding of `l2CovarianceKernel`. -/
theorem l2CovarianceKernel_def {X Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : X → Lp ℂ 2 P) (x y : X) :
    l2CovarianceKernel P W x y = ∫ ω, conj (W x ω) * W y ω ∂P := by rfl

/-- Evaluation formula for `l2CovarianceKernel`. -/
@[simp, grind =]
theorem l2CovarianceKernel_apply {X Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : X → Lp ℂ 2 P) (x y : X) :
    l2CovarianceKernel P W x y = ∫ ω, conj (W x ω) * W y ω ∂P := by rfl

/-- Any square-integrable random field `W : X → Lp ℂ 2 P` realizes `l2CovarianceKernel P W`. -/
theorem isFeatureMap_l2CovarianceKernel {X Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : X → Lp ℂ 2 P) : IsFeatureMap (l2CovarianceKernel P W) W := fun x y ↦ by
  rw [l2CovarianceKernel_apply, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, mul_comm]

/-- Embedding a square-integrable real-valued random field `W : X → Ω → ℝ` into `Lp ℂ 2 P`. -/
def realFieldToComplexLp {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : X → Ω → ℝ) (hW : ∀ x : X, MemLp (W x) 2 P) (x : X) : Lp ℂ 2 P :=
  Complex.ofRealCLM.compLp ((hW x).toLp (W x))

/-- Almost-everywhere evaluation of `realFieldToComplexLp`. -/
theorem realFieldToComplexLp_coeFn_ae {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : X → Ω → ℝ) (hW : ∀ x : X, MemLp (W x) 2 P) (x : X) :
    ∀ᵐ ω ∂P, realFieldToComplexLp W hW x ω = (W x ω : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp ((hW x).toLp (W x)),
    (hW x).coeFn_toLp] with ω h1 h2
  exact h1.trans (congrArg Complex.ofRealCLM h2)

/-- Covariance feature-map realization in `Lp ℂ 2 P` for a square-integrable mean-zero real random
field `W : X → Ω → ℝ`: `realFieldToComplexLp W hW` realizes `K` and `Var[W x; P] = (K x x).re`. -/
theorem isFeatureMap_realFieldToComplexLp {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : X → X → ℂ} {W : X → Ω → ℝ}
    (hW : ∀ x : X, MemLp (W x) 2 P) (hmean : ∀ x : X, ∫ ω, W x ω ∂P = 0)
    (hcov : ∀ x y : X, K x y = ((∫ ω, W x ω * W y ω ∂P : ℝ) : ℂ)) :
    IsFeatureMap K (realFieldToComplexLp W hW) ∧ ∀ x : X, variance (W x) P = (K x x).re := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [hcov x y, L2.inner_def]
    have hcongr : (fun ω ↦ ⟪realFieldToComplexLp W hW x ω, realFieldToComplexLp W hW y ω⟫_ℂ) =ᵐ[P]
        fun ω ↦ Complex.ofRealLI (W x ω * W y ω) := by
      filter_upwards [realFieldToComplexLp_coeFn_ae W hW x,
        realFieldToComplexLp_coeFn_ae W hW y] with ω hx hy
      rw [hx, hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, ← Complex.ofReal_mul]; rfl
    rw [integral_congr_ae hcongr, Complex.ofRealLI.integral_comp_comm]; rfl
  · rw [variance_eq_integral (hW x).aestronglyMeasurable.aemeasurable, hmean x, hcov x x,
      Complex.ofReal_re]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)

end FeatureMap

/-! ### 2. Equal-dimension Hilbert feature spaces and explicit orthonormal-basis series -/

section HilbertBasisFeatureMap

private theorem memℓp_comp_equiv {ι ι' : Type*} (e : ι' ≃ ι) (c : lp (fun _ : ι ↦ ℂ) 2) :
    Memℓp (fun j : ι' ↦ c (e j)) 2 :=
  memℓp_gen (e.summable_iff (f := fun i : ι ↦ ‖c i‖ ^ (2 : ℝ≥0∞).toReal).mpr
    ((lp.memℓp c).summable (by norm_num)))

private def lpCongrLeftEquiv {ι ι' : Type*} (e : ι ≃ ι') :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι' ↦ ℂ) 2 where
  toFun c := ⟨fun j ↦ c (e.symm j), memℓp_comp_equiv e.symm c⟩
  invFun d := ⟨fun i ↦ d (e i), memℓp_comp_equiv e d⟩
  left_inv c := lp.ext (funext fun i ↦ by simp)
  right_inv d := lp.ext (funext fun j ↦ by simp)
  map_add' _ _ := lp.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := lp.ext (funext fun _ ↦ rfl)
  norm_map' c := by
    let d : lp (fun _ : ι' ↦ ℂ) 2 := ⟨fun j ↦ c (e.symm j), memℓp_comp_equiv e.symm c⟩
    change ‖d‖ = ‖c‖
    have hd := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) d
    have hc := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) c
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hd hc
    exact (sq_eq_sq₀ (norm_nonneg d) (norm_nonneg c)).mp
      (hd.trans ((e.symm.tsum_eq fun i ↦ ‖c i‖ ^ 2).trans hc.symm))

section DimensionBridge

variable {X H L ι ι' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- Linear isometric equivalence `H ≃ₗᵢ[ℂ] L` from Hilbert bases over bijective index types. -/
def hilbertBasisEquiv (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι' ℂ L) (e : ι ≃ ι') :
    H ≃ₗᵢ[ℂ] L := bH.repr.trans ((lpCongrLeftEquiv e).trans bL.repr.symm)

/-- Hilbert spaces admitting Hilbert bases over bijective index types are linearly isometric. -/
theorem nonempty_linearIsometryEquiv_of_hilbertBasis
    (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι' ℂ L) (he : Nonempty (ι ≃ ι')) :
    Nonempty (H ≃ₗᵢ[ℂ] L) := let ⟨e⟩ := he; ⟨hilbertBasisEquiv bH bL e⟩

/-- Every complex Hilbert space `L` linearly isometric to `H` is a feature space for
`scalarKernel H`. -/
theorem exists_isFeatureMap_scalarKernel_of_isometryEquiv [CompleteSpace H] [RKHS ℂ H X ℂ]
    (hHL : Nonempty (H ≃ₗᵢ[ℂ] L)) : ∃ φ : X → L, IsFeatureMap (scalarKernel H) φ :=
  let ⟨U⟩ := hHL
  ⟨U ∘ scalarKerFun H, (isFeatureMap_scalarKerFun H).comp_isometry U.toLinearIsometry⟩

/-- Existence of a feature map into `L` whenever `H` and `L` have equinumerous Hilbert bases. -/
theorem exists_isFeatureMap_scalarKernel_of_hilbertBasis_equiv [CompleteSpace H] [RKHS ℂ H X ℂ]
    (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι' ℂ L) (he : Nonempty (ι ≃ ι')) :
    ∃ φ : X → L, IsFeatureMap (scalarKernel H) φ :=
  exists_isFeatureMap_scalarKernel_of_isometryEquiv
    (nonempty_linearIsometryEquiv_of_hilbertBasis bH bL he)

/-- Every complex Hilbert space `L` linearly isometric to `KernelRKHS K hK` admits a feature map
realizing `K`. -/
theorem exists_isFeatureMap_of_isometryEquiv_kernelRKHS {K : X → X → ℂ} (hK : IsPosDefKernel K)
    (hKL : Nonempty (KernelRKHS K hK ≃ₗᵢ[ℂ] L)) : ∃ φ : X → L, IsFeatureMap K φ :=
  let ⟨U⟩ := hKL
  ⟨U ∘ reproducingVec K hK, (isFeatureMap_reproducingVec K hK).comp_isometry U.toLinearIsometry⟩

/-- Existence of a feature map `φ : X → L` for `K` from equinumerous Hilbert bases of
`KernelRKHS K hK` and `L`. -/
theorem exists_isFeatureMap_of_hilbertBasis_kernelRKHS {K : X → X → ℂ} (hK : IsPosDefKernel K)
    (bK : HilbertBasis ι ℂ (KernelRKHS K hK)) (bL : HilbertBasis ι' ℂ L)
    (he : Nonempty (ι ≃ ι')) : ∃ φ : X → L, IsFeatureMap K φ :=
  exists_isFeatureMap_of_isometryEquiv_kernelRKHS hK
    (nonempty_linearIsometryEquiv_of_hilbertBasis bK bL he)

end DimensionBridge

section ExplicitONBSeries

variable {X H L ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- Explicit orthonormal-basis feature map `x ↦ ∑' i, conj (bH i x) • bL i` from `X` into `L`. -/
def onbFeatureMap (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι ℂ L) (x : X) : L :=
  bL.repr.symm (bH.repr (scalarKerFun H x))

/-- Definitional unfolding of `onbFeatureMap`. -/
theorem onbFeatureMap_def (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι ℂ L) (x : X) :
    onbFeatureMap bH bL x = bL.repr.symm (bH.repr (scalarKerFun H x)) := by rfl

/-- Unconditional series expansion of `onbFeatureMap bH bL x`. -/
theorem hasSum_onbFeatureMap (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι ℂ L) (x : X) :
    HasSum (fun i : ι ↦ conj (bH i x) • bL i) (onbFeatureMap bH bL x) :=
  (bL.hasSum_repr_symm (bH.repr (scalarKerFun H x))).congr_fun fun i ↦ by
    rw [bH.repr_apply_apply, inner_scalarKerFun_right]

/-- `tsum` formula `onbFeatureMap bH bL x = ∑' i, conj (bH i x) • bL i`. -/
theorem onbFeatureMap_eq_tsum (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι ℂ L) (x : X) :
    onbFeatureMap bH bL x = ∑' i : ι, conj (bH i x) • bL i :=
  (hasSum_onbFeatureMap bH bL x).tsum_eq.symm

/-- `onbFeatureMap bH bL` is a feature map for `scalarKernel H`. -/
theorem isFeatureMap_onbFeatureMap (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι ℂ L) :
    IsFeatureMap (scalarKernel H) (onbFeatureMap bH bL) := fun x y ↦ by
  rw [onbFeatureMap_def, onbFeatureMap_def, bL.repr.symm.inner_map_map, bH.repr.inner_map_map,
    inner_scalarKerFun_scalarKerFun]

private def rawEvalLp (bH : HilbertBasis ι ℂ H) (x : X) : lp (fun _ : ι ↦ ℂ) 2 :=
  ⟨fun i ↦ bH i x, (HilbertBasis.isParsevalFrame bH).memℓp_eval x⟩

private theorem inner_rawEvalLp (bH : HilbertBasis ι ℂ H) (x y : X) :
    ⟪rawEvalLp bH x, rawEvalLp bH y⟫_ℂ = conj (scalarKernel H x y) :=
  (lp.hasSum_inner (𝕜 := ℂ) (rawEvalLp bH x) (rawEvalLp bH y)).unique
    (((HilbertBasis.isParsevalFrame bH).hasSum_conj_mul_scalarKernel_symm x y).1.congr_fun fun _ ↦
      by simp only [rawEvalLp, RCLike.inner_apply, mul_comm])

/-- Raw un-conjugated orthonormal-basis series `x ↦ ∑' i, bH i x • bL i` into `L`. -/
def rawOnbFeatureMap (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι ℂ L) (x : X) : L :=
  bL.repr.symm (rawEvalLp bH x)

/-- Unconditional series expansion of `rawOnbFeatureMap bH bL x`. -/
theorem hasSum_rawOnbFeatureMap (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι ℂ L) (x : X) :
    HasSum (fun i : ι ↦ bH i x • bL i) (rawOnbFeatureMap bH bL x) :=
  bL.hasSum_repr_symm (rawEvalLp bH x)

/-- `tsum` formula `rawOnbFeatureMap bH bL x = ∑' i, bH i x • bL i`. -/
theorem rawOnbFeatureMap_eq_tsum (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι ℂ L) (x : X) :
    rawOnbFeatureMap bH bL x = ∑' i : ι, bH i x • bL i :=
  (hasSum_rawOnbFeatureMap bH bL x).tsum_eq.symm

/-- Inner product of two `rawOnbFeatureMap` vectors equals `conj (scalarKernel H x y)`. -/
theorem inner_rawOnbFeatureMap (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι ℂ L) (x y : X) :
    ⟪rawOnbFeatureMap bH bL x, rawOnbFeatureMap bH bL y⟫_ℂ = conj (scalarKernel H x y) := by
  rw [rawOnbFeatureMap, rawOnbFeatureMap, bL.repr.symm.inner_map_map, inner_rawEvalLp]

/-- `rawOnbFeatureMap bH bL` realizes `(x, y) ↦ conj (scalarKernel H x y)`. -/
theorem isFeatureMap_conj_rawOnbFeatureMap (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι ℂ L) :
    IsFeatureMap (fun x y ↦ conj (scalarKernel H x y)) (rawOnbFeatureMap bH bL) :=
  fun x y ↦ (inner_rawOnbFeatureMap bH bL x y).symm

/-- Whenever `scalarKernel H` is real-valued, `rawOnbFeatureMap bH bL` realizes `scalarKernel H`. -/
theorem isFeatureMap_rawOnbFeatureMap_of_im_eq_zero
    (bH : HilbertBasis ι ℂ H) (bL : HilbertBasis ι ℂ L)
    (hreal : ∀ x y : X, (scalarKernel H x y).im = 0) :
    IsFeatureMap (scalarKernel H) (rawOnbFeatureMap bH bL) := fun x y ↦ by
  rw [inner_rawOnbFeatureMap, Complex.conj_eq_iff_im.mpr (hreal x y)]

end ExplicitONBSeries

/-- Counterexample on the Szegő space: `rawOnbFeatureMap szegoMonomialBasis szegoMonomialBasis` is
*not* a feature map for `szegoKernel`. -/
theorem not_isFeatureMap_szegoKernel_rawOnbFeatureMap :
    ¬ IsFeatureMap szegoKernel (rawOnbFeatureMap szegoMonomialBasis szegoMonomialBasis) := by
  intro hbad
  let z₀ : unitDisk := ⟨Complex.I / 2, by rw [mem_unitDisk_iff]; simp; norm_num⟩
  let w₀ : unitDisk := ⟨1 / 2, by rw [mem_unitDisk_iff]; norm_num⟩
  have heq : szegoKernel z₀ w₀ = conj (szegoKernel z₀ w₀) :=
    (hbad z₀ w₀).trans ((inner_rawOnbFeatureMap szegoMonomialBasis szegoMonomialBasis z₀ w₀).trans
      (congrArg conj (scalarKernel_kernelRKHS szegoKernel isPosDefKernel_szegoKernel z₀ w₀)))
  have hgood :=
    ((HilbertBasis.isParsevalFrame szegoMonomialBasis).hasSum_conj_mul_scalarKernel_symm z₀ w₀).1
  rw [scalarKernel_kernelRKHS, ← heq] at hgood
  exact not_hasSum_conj_mul_szegoKernel hgood

end HilbertBasisFeatureMap

/-! ### 3. General `L²(M, μ)` realizations, infinite-product Gaussian space, and Bergman space -/

section PowerSeriesUniqueness

private theorem eq_zero_of_tsum_pow_eq_zero_on_Ioo {a : ℕ → ℂ}
    (hsum : Summable fun n : ℕ ↦ ‖a n‖ * (1 / 2 : ℝ) ^ n)
    (hzero : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∑' n : ℕ, a n * (x : ℂ) ^ n = 0) :
    a = 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℂ :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)
  have hp_norm : ∀ n : ℕ, ‖p n‖ = ‖a n‖ := fun n ↦ ContinuousMultilinearMap.norm_mkPiRing (a n)
  have hrad : ENNReal.ofReal (1 / 2 : ℝ) ≤ p.radius := by
    rw [show ENNReal.ofReal (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) from by
      rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]; rfl]
    exact p.le_radius_of_summable_norm (hsum.congr fun n ↦ by rw [hp_norm]; rfl)
  have hat : HasFPowerSeriesAt p.sum p 0 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by simp) hrad)).hasFPowerSeriesAt
  have hev : p.sum =ᶠ[nhds (0 : ℝ)] (0 : ℝ → ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
    change ∑' n : ℕ, p n (fun _ ↦ x) = 0
    simp_rw [show ∀ n : ℕ, p n (fun _ ↦ x) = a n * (x : ℂ) ^ n from fun n ↦ by
      simp [p, ContinuousMultilinearMap.mkPiRing_apply, Complex.real_smul, mul_comm]]
    exact hzero x ⟨by linarith, by linarith⟩
  have hp0 : p = 0 := (hat.congr hev).eq_zero
  funext n
  simpa [p, ContinuousMultilinearMap.mkPiRing_apply] using
    congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℂ ↦ q n (fun _ ↦ (1 : ℝ))) hp0

private theorem lp_eq_of_tsum_weighted_pow_eq_on_Ioo {w : ℕ → ℂ}
    (hw_ne : ∀ n : ℕ, w n ≠ 0) (hw_le : ∀ n : ℕ, ‖w n‖ ≤ (n + 1 : ℕ))
    {c₁ c₂ : lp (fun _ : ℕ ↦ ℂ) 2}
    (heq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      (∑' n : ℕ, c₁ n * (w n * (x : ℂ) ^ n)) = ∑' n : ℕ, c₂ n * (w n * (x : ℂ) ^ n)) :
    c₁ = c₂ := by
  let a : ℕ → ℂ := fun n ↦ (c₁ n - c₂ n) * w n
  have hnorm_bound : ∀ d : lp (fun _ : ℕ ↦ ℂ) 2, ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable fun n : ℕ ↦ ‖d n * w n‖ * r ^ n := by
    intro d r hr0 hr1
    have hgeom : Summable fun n : ℕ ↦ ‖d‖ * (((n + 1 : ℕ) : ℝ) * r ^ n) :=
      (((hasSum_choose_mul_geometric_of_norm_lt_one 1
        (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr0])).summable).congr
        fun n ↦ by rw [Nat.choose_one_right]).mul_left ‖d‖
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
    have hd_le : ‖d n‖ ≤ ‖d‖ := lp.norm_apply_le_norm (by norm_num) d n
    have hwn := hw_le n
    rw [norm_mul]
    calc ‖d n‖ * ‖w n‖ * r ^ n ≤ ‖d‖ * (n + 1 : ℕ) * r ^ n := by gcongr
      _ = ‖d‖ * (((n + 1 : ℕ) : ℝ) * r ^ n) := by ring
  have ha_sum : Summable fun n : ℕ ↦ ‖a n‖ * (1 / 2 : ℝ) ^ n := by
    simpa only [a, lp.coeFn_sub, Pi.sub_apply] using
      hnorm_bound (c₁ - c₂) (1 / 2) (by norm_num) (by norm_num)
  have ha_zero : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∑' n : ℕ, a n * (x : ℂ) ^ n = 0 := by
    intro x hx
    have hx_abs : |x| < 1 := abs_lt.mpr hx
    have hs₁ : Summable fun n : ℕ ↦ c₁ n * (w n * (x : ℂ) ^ n) :=
      Summable.of_norm ((hnorm_bound c₁ |x| (abs_nonneg x) hx_abs).congr fun n ↦ by
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring)
    have hs₂ : Summable fun n : ℕ ↦ c₂ n * (w n * (x : ℂ) ^ n) :=
      Summable.of_norm ((hnorm_bound c₂ |x| (abs_nonneg x) hx_abs).congr fun n ↦ by
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring)
    have hsub : (∑' n : ℕ, a n * (x : ℂ) ^ n) =
        (∑' n : ℕ, c₁ n * (w n * (x : ℂ) ^ n)) - ∑' n : ℕ, c₂ n * (w n * (x : ℂ) ^ n) := by
      rw [← hs₁.tsum_sub hs₂]
      exact tsum_congr fun n ↦ by simp only [a]; ring
    rw [hsub]
    exact sub_eq_zero.mpr (heq x hx)
  have ha0 := eq_zero_of_tsum_pow_eq_zero_on_Ioo ha_sum ha_zero
  exact lp.ext (funext fun n ↦
    sub_eq_zero.mp ((mul_eq_zero.mp (congrFun ha0 n)).resolve_right (hw_ne n)))

end PowerSeriesUniqueness

section LpAndGaussianRealization

section GeneralLp

variable {X H M ι : Type*} [MeasurableSpace M] {μ : Measure M}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [RKHS ℂ H X ℂ]

/-- General `L²(M, μ)` feature map `x ↦ ∑' i, conj (bH i x) • ζ i`. -/
def lpFeatureMap (bH : HilbertBasis ι ℂ H) (ζ : ι → Lp ℂ 2 μ) (x : X) : Lp ℂ 2 μ :=
  ∑' i : ι, conj (bH i x) • ζ i

/-- Definitional unfolding of `lpFeatureMap`. -/
theorem lpFeatureMap_def (bH : HilbertBasis ι ℂ H) (ζ : ι → Lp ℂ 2 μ) (x : X) :
    lpFeatureMap bH ζ x = ∑' i : ι, conj (bH i x) • ζ i := by rfl

private theorem lpFeatureMap_eq_linearIsometry [CompleteSpace H] (bH : HilbertBasis ι ℂ H)
    {ζ : ι → Lp ℂ 2 μ} (hζ : Orthonormal ℂ ζ) (x : X) :
    lpFeatureMap bH ζ x = hζ.orthogonalFamily.linearIsometry (bH.repr (scalarKerFun H x)) := by
  rw [lpFeatureMap_def, OrthogonalFamily.linearIsometry_apply]
  exact tsum_congr fun i ↦ by
    rw [LinearIsometry.toSpanSingleton_apply, bH.repr_apply_apply, inner_scalarKerFun_right]

/-- Unconditional `L²(M, μ)` convergence of `lpFeatureMap bH ζ x` for orthonormal `ζ`. -/
theorem hasSum_lpFeatureMap [CompleteSpace H] (bH : HilbertBasis ι ℂ H) {ζ : ι → Lp ℂ 2 μ}
    (hζ : Orthonormal ℂ ζ) (x : X) :
    HasSum (fun i : ι ↦ conj (bH i x) • ζ i) (lpFeatureMap bH ζ x) := by
  rw [lpFeatureMap_eq_linearIsometry bH hζ x]
  exact (hζ.orthogonalFamily.hasSum_linearIsometry (bH.repr (scalarKerFun H x))).congr_fun fun i ↦
    by rw [LinearIsometry.toSpanSingleton_apply, bH.repr_apply_apply, inner_scalarKerFun_right]

/-- For any orthonormal family `ζ : ι → Lp ℂ 2 μ`, `lpFeatureMap bH ζ` realizes `scalarKernel H`. -/
theorem isFeatureMap_lpFeatureMap [CompleteSpace H] (bH : HilbertBasis ι ℂ H) {ζ : ι → Lp ℂ 2 μ}
    (hζ : Orthonormal ℂ ζ) : IsFeatureMap (scalarKernel H) (lpFeatureMap bH ζ) := fun x y ↦ by
  rw [lpFeatureMap_eq_linearIsometry bH hζ x, lpFeatureMap_eq_linearIsometry bH hζ y,
    hζ.orthogonalFamily.linearIsometry.inner_map_map, bH.repr.inner_map_map,
    inner_scalarKerFun_scalarKerFun]

/-- Integral formula `scalarKernel H x y = ∫ m, conj (lpFeatureMap bH ζ x m) * ... ∂μ`. -/
theorem scalarKernel_eq_integral_lpFeatureMap [CompleteSpace H] (bH : HilbertBasis ι ℂ H)
    {ζ : ι → Lp ℂ 2 μ} (hζ : Orthonormal ℂ ζ) (x y : X) :
    scalarKernel H x y = ∫ m, conj (lpFeatureMap bH ζ x m) * lpFeatureMap bH ζ y m ∂μ := by
  rw [isFeatureMap_lpFeatureMap bH hζ x y, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, mul_comm]

end GeneralLp

/-- Infinite-product standard normal probability measure `⨂_{n ∈ ℕ} N(0, 1)` on `ℕ → ℝ`. -/
def gaussianSeqMeasure : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- Definitional unfolding of `gaussianSeqMeasure`. -/
theorem gaussianSeqMeasure_def :
    gaussianSeqMeasure = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by rfl

/-- `gaussianSeqMeasure` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureGaussianSeqMeasure : IsProbabilityMeasure gaussianSeqMeasure := by
  rw [gaussianSeqMeasure_def]; infer_instance

private theorem memLp_coordGaussianReal (n : ℕ) :
    MemLp (fun ω : ℕ → ℝ ↦ ω n) 2 gaussianSeqMeasure :=
  (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving (by
    rw [gaussianSeqMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) n)

/-- Standard coordinate Gaussian random variable `ω ↦ (ω n : ℂ)` in `Lp ℂ 2 gaussianSeqMeasure`. -/
def coordGaussianLp (n : ℕ) : Lp ℂ 2 gaussianSeqMeasure :=
  Complex.ofRealCLM.compLp ((memLp_coordGaussianReal n).toLp (fun ω : ℕ → ℝ ↦ ω n))

/-- Almost-everywhere evaluation of `coordGaussianLp n`. -/
theorem coordGaussianLp_coeFn_ae (n : ℕ) :
    ∀ᵐ ω ∂gaussianSeqMeasure, coordGaussianLp n ω = (ω n : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp
    ((memLp_coordGaussianReal n).toLp (fun ω : ℕ → ℝ ↦ ω n)),
    (memLp_coordGaussianReal n).coeFn_toLp] with ω h1 h2
  exact h1.trans (congrArg Complex.ofRealCLM h2)

private theorem integral_comp_coord_gaussianSeqMeasure (n : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (ω n) ∂gaussianSeqMeasure = ∫ x, g x ∂gaussianReal 0 1 := by
  have hmap : gaussianSeqMeasure.map (fun ω : ℕ → ℝ ↦ ω n) = gaussianReal 0 1 := by
    rw [gaussianSeqMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) n
  have hint := integral_map (μ := gaussianSeqMeasure) (φ := fun ω : ℕ → ℝ ↦ ω n) (f := g)
    (measurable_pi_apply n).aemeasurable (by rw [hmap]; exact hg.aestronglyMeasurable)
  rw [hmap] at hint; exact hint.symm

private theorem integral_coordReal_eq_zero (n : ℕ) : ∫ ω, ω n ∂gaussianSeqMeasure = 0 :=
  (integral_comp_coord_gaussianSeqMeasure n measurable_id').trans integral_id_gaussianReal

private theorem integral_coordReal_sq_eq_one (n : ℕ) : ∫ ω, (ω n) ^ 2 ∂gaussianSeqMeasure = 1 := by
  rw [integral_comp_coord_gaussianSeqMeasure n (measurable_id'.pow_const 2)]
  have hvar : Var[fun x : ℝ ↦ x; gaussianReal 0 1] = 1 := by simp
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa only [sub_zero] using hvar

private theorem integral_ofReal_gaussianSeqMeasure (g : (ℕ → ℝ) → ℝ) :
    ∫ ω, (g ω : ℂ) ∂gaussianSeqMeasure = ((∫ ω, g ω ∂gaussianSeqMeasure : ℝ) : ℂ) :=
  Complex.ofRealLI.integral_comp_comm g

/-- Every coordinate Gaussian `coordGaussianLp n` has mean zero under `gaussianSeqMeasure`. -/
theorem integral_coordGaussianLp_eq_zero (n : ℕ) :
    ∫ ω, coordGaussianLp n ω ∂gaussianSeqMeasure = 0 := by
  rw [integral_congr_ae (coordGaussianLp_coeFn_ae n),
    integral_ofReal_gaussianSeqMeasure (fun ω ↦ ω n),
    integral_coordReal_eq_zero n, Complex.ofReal_zero]

/-- `coordGaussianLp : ℕ → Lp ℂ 2 gaussianSeqMeasure` is an orthonormal sequence. -/
theorem orthonormal_coordGaussianLp : Orthonormal ℂ coordGaussianLp := by
  rw [orthonormal_iff_ite]
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ (ω i : ℂ)) gaussianSeqMeasure := by
    rw [gaussianSeqMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1)
      (X := fun _ (x : ℝ) ↦ (x : ℂ)) (fun _ ↦ Complex.continuous_ofReal.measurable)
  intro m n
  rw [L2.inner_def, integral_congr_ae (by
    filter_upwards [coordGaussianLp_coeFn_ae m, coordGaussianLp_coeFn_ae n] with ω hm hn
    rw [hm, hn, RCLike.inner_apply, Complex.conj_ofReal, mul_comm])]
  split_ifs with hmn
  · subst hmn
    rw [show (fun ω : ℕ → ℝ ↦ (ω m : ℂ) * (ω m : ℂ)) = fun ω ↦ (((ω m) ^ 2 : ℝ) : ℂ) from
      funext fun _ ↦ by push_cast; ring, integral_ofReal_gaussianSeqMeasure (fun ω ↦ (ω m) ^ 2),
      integral_coordReal_sq_eq_one m, Complex.ofReal_one]
  · have hmul := (hind.indepFun hmn).integral_mul_eq_mul_integral
      (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply m)).aestronglyMeasurable
      (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply n)).aestronglyMeasurable
    change ∫ ω, ((fun u : ℕ → ℝ ↦ (u m : ℂ)) * (fun u : ℕ → ℝ ↦ (u n : ℂ))) ω
      ∂gaussianSeqMeasure = 0
    rw [hmul, integral_ofReal_gaussianSeqMeasure (fun ω ↦ ω m),
      integral_coordReal_eq_zero m, Complex.ofReal_zero, zero_mul]

/-- Gaussian random-field feature map `x ↦ ∑' n, conj (bH n x) • coordGaussianLp n`. -/
def gaussianFeatureMap {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [RKHS ℂ H X ℂ] (bH : HilbertBasis ℕ ℂ H) (x : X) : Lp ℂ 2 gaussianSeqMeasure :=
  lpFeatureMap bH coordGaussianLp x

/-- Definitional unfolding of `gaussianFeatureMap`. -/
theorem gaussianFeatureMap_def {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [RKHS ℂ H X ℂ] (bH : HilbertBasis ℕ ℂ H) (x : X) :
    gaussianFeatureMap bH x = ∑' n : ℕ, conj (bH n x) • coordGaussianLp n := by rfl

/-- Unconditional `L²` series expansion of `gaussianFeatureMap bH x`. -/
theorem hasSum_gaussianFeatureMap {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] (bH : HilbertBasis ℕ ℂ H) (x : X) :
    HasSum (fun n : ℕ ↦ conj (bH n x) • coordGaussianLp n) (gaussianFeatureMap bH x) :=
  hasSum_lpFeatureMap bH orthonormal_coordGaussianLp x

/-- `gaussianFeatureMap bH` is a feature map for `scalarKernel H`. -/
theorem isFeatureMap_gaussianFeatureMap {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] (bH : HilbertBasis ℕ ℂ H) :
    IsFeatureMap (scalarKernel H) (gaussianFeatureMap bH) :=
  isFeatureMap_lpFeatureMap bH orthonormal_coordGaussianLp

/-- Power-series expansion of the Bergman kernel on `unitDisk`. -/
theorem hasSum_bergmanKernel (z w : unitDisk) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (z : ℂ) ^ n * (conj (w : ℂ)) ^ n)
      (bergmanKernel z w) := by
  have hchoose := hasSum_choose_mul_geometric_of_norm_lt_one 1 (norm_conj_mul_lt_one_unitDisk z w)
  rw [one_div, ← bergmanKernel_apply] at hchoose
  exact hchoose.congr_fun fun n ↦ by rw [Nat.choose_one_right, mul_pow]; ring

private theorem hasSum_weightedMonomial_bergmanKernel (z w : unitDisk) :
    HasSum (fun n : ℕ ↦ ((Real.sqrt (n + 1) : ℂ) * (z : ℂ) ^ n) *
      conj ((Real.sqrt (n + 1) : ℂ) * (w : ℂ) ^ n)) (bergmanKernel z w) := by
  refine (hasSum_bergmanKernel z w).congr_fun fun n ↦ ?_
  have hsq : (Real.sqrt (n + 1) : ℂ) * (Real.sqrt (n + 1) : ℂ) = ((n + 1 : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  rw [map_mul, Complex.conj_ofReal, map_pow]; symm
  calc ((n + 1 : ℕ) : ℂ) * (z : ℂ) ^ n * conj (w : ℂ) ^ n
      = ((Real.sqrt (n + 1) : ℂ) * (Real.sqrt (n + 1) : ℂ)) * (z : ℂ) ^ n * conj (w : ℂ) ^ n := by
        rw [hsq]
    _ = (Real.sqrt (n + 1) : ℂ) * (z : ℂ) ^ n * ((Real.sqrt (n + 1) : ℂ) * conj (w : ℂ) ^ n) := by
        ring

private theorem injective_l2SynthesisMap_bergman :
    Function.Injective
      (l2SynthesisMap (fun (n : ℕ) (z : unitDisk) ↦ (Real.sqrt (n + 1) : ℂ) * (z : ℂ) ^ n)) :=
  fun _ _ hc ↦ lp_eq_of_tsum_weighted_pow_eq_on_Ioo (w := fun n ↦ (Real.sqrt (n + 1) : ℂ))
    (fun n ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    (fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      exact (Real.sqrt_le_sqrt (by push_cast; nlinarith : (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2)
        ).trans_eq (Real.sqrt_sq (by positivity)))
    fun x hx ↦ by
      have hz : ‖(x : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hx
      simpa only [l2SynthesisMap_apply] using congrFun hc ⟨(x : ℂ), mem_unitDisk_iff.mpr hz⟩

/-- Weighted monomial orthonormal basis `{√(n + 1) z^n}_{n ∈ ℕ}` of the Bergman RKHS. -/
def bergmanMonomialBasis :
    HilbertBasis ℕ ℂ (KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel) :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum hasSum_weightedMonomial_bergmanKernel
    isPosDefKernel_bergmanKernel).2.mpr injective_l2SynthesisMap_bergman).choose

/-- Pointwise evaluation `bergmanMonomialBasis n z = √(n + 1) * z ^ n`. -/
@[simp, grind =]
theorem bergmanMonomialBasis_apply (n : ℕ) (z : unitDisk) :
    bergmanMonomialBasis n z = (Real.sqrt (n + 1) : ℂ) * (z : ℂ) ^ n :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum hasSum_weightedMonomial_bergmanKernel
    isPosDefKernel_bergmanKernel).2.mpr injective_l2SynthesisMap_bergman).choose_spec n z

/-- Explicit Gaussian random-field feature map for `bergmanKernel` on `unitDisk`. -/
def bergmanGaussianFeatureMap : unitDisk → Lp ℂ 2 gaussianSeqMeasure :=
  gaussianFeatureMap bergmanMonomialBasis

/-- Definitional unfolding of `bergmanGaussianFeatureMap`. -/
theorem bergmanGaussianFeatureMap_def :
    bergmanGaussianFeatureMap = gaussianFeatureMap bergmanMonomialBasis := by rfl

/-- Unconditional `L²` series expansion of `bergmanGaussianFeatureMap`. -/
theorem hasSum_bergmanGaussianFeatureMap (z : unitDisk) :
    HasSum (fun n : ℕ ↦ ((Real.sqrt (n + 1) : ℂ) * (conj (z : ℂ)) ^ n) • coordGaussianLp n)
      (bergmanGaussianFeatureMap z) :=
  (hasSum_gaussianFeatureMap bergmanMonomialBasis z).congr_fun fun n ↦ by
    rw [bergmanMonomialBasis_apply, map_mul, Complex.conj_ofReal, map_pow]

/-- `bergmanGaussianFeatureMap` is a feature map for `bergmanKernel` on `unitDisk`. -/
theorem isFeatureMap_bergmanGaussianFeatureMap :
    IsFeatureMap bergmanKernel bergmanGaussianFeatureMap := fun z w ↦ by
  have h := isFeatureMap_gaussianFeatureMap bergmanMonomialBasis z w
  rwa [scalarKernel_kernelRKHS] at h

end LpAndGaussianRealization

/-! ### 4. Feature-selection duality between RKHS pairs and the restricted Szegő example -/

section FeatureDuality

section GeneralPair

variable {X Y H_K H_L ι : Type*}
  [NormedAddCommGroup H_K] [InnerProductSpace ℂ H_K] [RKHS ℂ H_K X ℂ]
  [NormedAddCommGroup H_L] [InnerProductSpace ℂ H_L] [RKHS ℂ H_L Y ℂ]

/-- Left dual feature map `x ↦ ∑' i, conj (f i x) • g i` from `X` into `H_L`. -/
def dualFeatureLeft [CompleteSpace H_K] (f : HilbertBasis ι ℂ H_K) (g : HilbertBasis ι ℂ H_L)
    (x : X) : H_L := onbFeatureMap f g x

/-- Definitional unfolding of `dualFeatureLeft`. -/
theorem dualFeatureLeft_def [CompleteSpace H_K] (f : HilbertBasis ι ℂ H_K)
    (g : HilbertBasis ι ℂ H_L) (x : X) : dualFeatureLeft f g x = onbFeatureMap f g x := by rfl

/-- Right dual feature map `y ↦ ∑' i, conj (g i y) • f i` from `Y` into `H_K`. -/
def dualFeatureRight [CompleteSpace H_L] (f : HilbertBasis ι ℂ H_K) (g : HilbertBasis ι ℂ H_L)
    (y : Y) : H_K := onbFeatureMap g f y

/-- Definitional unfolding of `dualFeatureRight`. -/
theorem dualFeatureRight_def [CompleteSpace H_L] (f : HilbertBasis ι ℂ H_K)
    (g : HilbertBasis ι ℂ H_L) (y : Y) : dualFeatureRight f g y = onbFeatureMap g f y := by rfl

omit [RKHS ℂ H_L Y ℂ] in
/-- Unconditional vector expansion `HasSum (fun i ↦ conj (f i x) • g i) (dualFeatureLeft f g x)`. -/
theorem hasSum_dualFeatureLeft [CompleteSpace H_K] (f : HilbertBasis ι ℂ H_K)
    (g : HilbertBasis ι ℂ H_L) (x : X) :
    HasSum (fun i : ι ↦ conj (f i x) • g i) (dualFeatureLeft f g x) := hasSum_onbFeatureMap f g x

omit [RKHS ℂ H_K X ℂ] in
/-- Unconditional vector expansion of `dualFeatureRight f g y`. -/
theorem hasSum_dualFeatureRight [CompleteSpace H_L] (f : HilbertBasis ι ℂ H_K)
    (g : HilbertBasis ι ℂ H_L) (y : Y) :
    HasSum (fun i : ι ↦ conj (g i y) • f i) (dualFeatureRight f g y) := hasSum_onbFeatureMap g f y

omit [RKHS ℂ H_L Y ℂ] in
/-- `tsum` formula `dualFeatureLeft f g x = ∑' i, conj (f i x) • g i`. -/
theorem dualFeatureLeft_eq_tsum [CompleteSpace H_K] (f : HilbertBasis ι ℂ H_K)
    (g : HilbertBasis ι ℂ H_L) (x : X) :
    dualFeatureLeft f g x = ∑' i : ι, conj (f i x) • g i := onbFeatureMap_eq_tsum f g x

omit [RKHS ℂ H_K X ℂ] in
/-- `tsum` formula `dualFeatureRight f g y = ∑' i, conj (g i y) • f i`. -/
theorem dualFeatureRight_eq_tsum [CompleteSpace H_L] (f : HilbertBasis ι ℂ H_K)
    (g : HilbertBasis ι ℂ H_L) (y : Y) :
    dualFeatureRight f g y = ∑' i : ι, conj (g i y) • f i := onbFeatureMap_eq_tsum g f y

/-- Pointwise evaluation expansion of `dualFeatureLeft f g x` at `y : Y`. -/
theorem hasSum_dualFeatureLeft_eval [CompleteSpace H_K] (f : HilbertBasis ι ℂ H_K)
    (g : HilbertBasis ι ℂ H_L) (x : X) (y : Y) :
    HasSum (fun i : ι ↦ conj (f i x) * g i y) (dualFeatureLeft f g x y) := by
  simpa only [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul] using
    (RKHS.eval H_L y).hasSum (hasSum_dualFeatureLeft f g x)

/-- Pointwise evaluation expansion of `dualFeatureRight f g y` at `x : X` and conjugate symmetry. -/
theorem hasSum_dualFeatureRight_eval [CompleteSpace H_K] [CompleteSpace H_L]
    (f : HilbertBasis ι ℂ H_K) (g : HilbertBasis ι ℂ H_L) (x : X) (y : Y) :
    HasSum (fun i : ι ↦ conj (g i y) * f i x) (dualFeatureRight f g y x) ∧
      dualFeatureRight f g y x = conj (dualFeatureLeft f g x y) := by
  have hr : HasSum (fun i : ι ↦ conj (g i y) * f i x) (dualFeatureRight f g y x) := by
    simpa only [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul] using
      (RKHS.eval H_K x).hasSum (hasSum_dualFeatureRight f g y)
  refine ⟨hr, hr.unique ((Complex.conjCLE.toContinuousLinearMap.hasSum
    (hasSum_dualFeatureLeft_eval f g x y)).congr_fun fun i ↦ ?_)⟩
  change conj (g i y) * f i x = conj (conj (f i x) * g i y)
  rw [map_mul, Complex.conj_conj, mul_comm]

omit [RKHS ℂ H_L Y ℂ] in
/-- `dualFeatureLeft f g : X → H_L` is a feature map for `scalarKernel H_K`. -/
theorem isFeatureMap_dualFeatureLeft [CompleteSpace H_K] (f : HilbertBasis ι ℂ H_K)
    (g : HilbertBasis ι ℂ H_L) : IsFeatureMap (scalarKernel H_K) (dualFeatureLeft f g) :=
  isFeatureMap_onbFeatureMap f g

omit [RKHS ℂ H_K X ℂ] in
/-- `dualFeatureRight f g : Y → H_K` is a feature map for `scalarKernel H_L`. -/
theorem isFeatureMap_dualFeatureRight [CompleteSpace H_L] (f : HilbertBasis ι ℂ H_K)
    (g : HilbertBasis ι ℂ H_L) : IsFeatureMap (scalarKernel H_L) (dualFeatureRight f g) :=
  isFeatureMap_onbFeatureMap g f

/-- Mutual feature-selection duality between `H_K` and `H_L` over a shared index type `ι`. -/
theorem isFeatureMap_dualFeature_pair [CompleteSpace H_K] [CompleteSpace H_L]
    (f : HilbertBasis ι ℂ H_K) (g : HilbertBasis ι ℂ H_L) :
    IsFeatureMap (scalarKernel H_K) (dualFeatureLeft f g) ∧
      IsFeatureMap (scalarKernel H_L) (dualFeatureRight f g) :=
  ⟨isFeatureMap_dualFeatureLeft f g, isFeatureMap_dualFeatureRight f g⟩

/-- Raw un-conjugated left dual map `x ↦ ∑' i, f i x • g i` from `X` into `H_L`. -/
def rawDualFeatureLeft [CompleteSpace H_K] (f : HilbertBasis ι ℂ H_K) (g : HilbertBasis ι ℂ H_L)
    (x : X) : H_L := rawOnbFeatureMap f g x

omit [RKHS ℂ H_L Y ℂ] in
/-- Unconditional series expansion of `rawDualFeatureLeft`. -/
theorem hasSum_rawDualFeatureLeft [CompleteSpace H_K] (f : HilbertBasis ι ℂ H_K)
    (g : HilbertBasis ι ℂ H_L) (x : X) :
    HasSum (fun i : ι ↦ f i x • g i) (rawDualFeatureLeft f g x) := hasSum_rawOnbFeatureMap f g x

omit [RKHS ℂ H_L Y ℂ] in
/-- Inner product of `rawDualFeatureLeft f g` equals `conj (scalarKernel H_K x x')`. -/
theorem inner_rawDualFeatureLeft [CompleteSpace H_K] (f : HilbertBasis ι ℂ H_K)
    (g : HilbertBasis ι ℂ H_L) (x x' : X) :
    ⟪rawDualFeatureLeft f g x, rawDualFeatureLeft f g x'⟫_ℂ = conj (scalarKernel H_K x x') :=
  inner_rawOnbFeatureMap f g x x'

omit [RKHS ℂ H_L Y ℂ] in
/-- When `scalarKernel H_K` is real-valued, `rawDualFeatureLeft f g` realizes `scalarKernel H_K`. -/
theorem isFeatureMap_rawDualFeatureLeft_of_im_eq_zero [CompleteSpace H_K]
    (f : HilbertBasis ι ℂ H_K) (g : HilbertBasis ι ℂ H_L)
    (hreal : ∀ x x' : X, (scalarKernel H_K x x').im = 0) :
    IsFeatureMap (scalarKernel H_K) (rawDualFeatureLeft f g) :=
  isFeatureMap_rawOnbFeatureMap_of_im_eq_zero f g hreal

end GeneralPair

/-- Mutual feature-selection duality for two positive-definite kernels `K, L` on `X`. -/
theorem isFeatureMap_dualFeature_kernelRKHS {X ι : Type*} {K L : X → X → ℂ}
    (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (f : HilbertBasis ι ℂ (KernelRKHS K hK)) (g : HilbertBasis ι ℂ (KernelRKHS L hL)) :
    IsFeatureMap K (dualFeatureLeft f g) ∧ IsFeatureMap L (dualFeatureRight f g) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have h := isFeatureMap_dualFeatureLeft f g x y; rwa [scalarKernel_kernelRKHS] at h
  · have h := isFeatureMap_dualFeatureRight f g x y; rwa [scalarKernel_kernelRKHS] at h

/-- Counterexample: `rawDualFeatureLeft szegoMonomialBasis szegoMonomialBasis` is not a feature map
for `szegoKernel`. -/
theorem not_isFeatureMap_szegoKernel_rawDualFeatureLeft :
    ¬ IsFeatureMap szegoKernel (rawDualFeatureLeft szegoMonomialBasis szegoMonomialBasis) :=
  not_isFeatureMap_szegoKernel_rawOnbFeatureMap

end FeatureDuality

section RealSzegoExample

/-- Open real interval `J = (-1, 1) ⊂ ℝ`. -/
def openUnitInterval : Set ℝ := Set.Ioo (-1 : ℝ) 1

/-- Definitional unfolding of `openUnitInterval`. -/
theorem openUnitInterval_def : openUnitInterval = Set.Ioo (-1 : ℝ) 1 := by rfl

/-- Membership in `openUnitInterval`. -/
@[simp, grind =]
theorem mem_openUnitInterval_iff {x : ℝ} : x ∈ openUnitInterval ↔ -1 < x ∧ x < 1 := by rfl

/-- Canonical inclusion of `openUnitInterval = (-1, 1)` into `unitDisk`. -/
def openUnitIntervalToUnitDisk (x : openUnitInterval) : unitDisk :=
  ⟨(x : ℂ), by rw [mem_unitDisk_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr x.2⟩

/-- Restriction `K(x, y) = (1 - x y)⁻¹` of the Szegő kernel to `(-1, 1) × (-1, 1)`. -/
def realSzegoKernel (x y : openUnitInterval) : ℂ := (1 - (x : ℂ) * (y : ℂ))⁻¹

/-- Definitional unfolding of `realSzegoKernel`. -/
theorem realSzegoKernel_def (x y : openUnitInterval) :
    realSzegoKernel x y = (1 - (x : ℂ) * (y : ℂ))⁻¹ := by rfl

/-- Evaluation formula for `realSzegoKernel`. -/
@[simp, grind =]
theorem realSzegoKernel_apply (x y : openUnitInterval) :
    realSzegoKernel x y = (1 - (x : ℂ) * (y : ℂ))⁻¹ := by rfl

/-- `realSzegoKernel` coincides with the restriction of `szegoKernel` to `(-1, 1)`. -/
theorem realSzegoKernel_eq_szegoKernel (x y : openUnitInterval) :
    realSzegoKernel x y =
      szegoKernel (openUnitIntervalToUnitDisk x) (openUnitIntervalToUnitDisk y) := by
  simp only [realSzegoKernel_apply, szegoKernel_apply, openUnitIntervalToUnitDisk,
    Complex.conj_ofReal, mul_comm]

/-- `realSzegoKernel` has vanishing imaginary part everywhere. -/
theorem im_realSzegoKernel_eq_zero (x y : openUnitInterval) : (realSzegoKernel x y).im = 0 := by
  rw [show realSzegoKernel x y = (((1 - (x : ℝ) * (y : ℝ))⁻¹ : ℝ) : ℂ) from by
    rw [realSzegoKernel_apply]; push_cast; rfl, Complex.ofReal_im]

/-- Geometric-series expansion `HasSum (fun n ↦ x^n * y^n) (realSzegoKernel x y)` on `(-1, 1)`. -/
theorem hasSum_realSzegoKernel (x y : openUnitInterval) :
    HasSum (fun n : ℕ ↦ (x : ℂ) ^ n * (y : ℂ) ^ n) (realSzegoKernel x y) := by
  rw [realSzegoKernel_eq_szegoKernel]
  exact (hasSum_szegoKernel (openUnitIntervalToUnitDisk x)
    (openUnitIntervalToUnitDisk y)).congr_fun fun n ↦ by simp [openUnitIntervalToUnitDisk]

private theorem hasSum_monomial_realSzegoKernel (x y : openUnitInterval) :
    HasSum (fun n : ℕ ↦ (x : ℂ) ^ n * conj ((y : ℂ) ^ n)) (realSzegoKernel x y) :=
  (hasSum_realSzegoKernel x y).congr_fun fun _ ↦ by rw [map_pow, Complex.conj_ofReal]

/-- `realSzegoKernel` is positive definite on `openUnitInterval`. -/
theorem isPosDefKernel_realSzegoKernel : IsPosDefKernel realSzegoKernel :=
  isPosDefKernel_of_hasSum_mul_conj hasSum_monomial_realSzegoKernel

private theorem injective_l2SynthesisMap_realSzego :
    Function.Injective (l2SynthesisMap (fun (n : ℕ) (x : openUnitInterval) ↦ (x : ℂ) ^ n)) :=
  fun _ _ hc ↦ lp_eq_of_tsum_weighted_pow_eq_on_Ioo (w := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (fun n ↦ by rw [norm_one]; exact_mod_cast Nat.succ_pos n) fun x hx ↦ by
      simpa only [l2SynthesisMap_apply, one_mul] using congrFun hc ⟨x, hx⟩

/-- Monomial orthonormal basis `{x^n}_{n ∈ ℕ}` of the restricted Szegő RKHS on `(-1, 1)`. -/
def realSzegoMonomialBasis :
    HilbertBasis ℕ ℂ (KernelRKHS realSzegoKernel isPosDefKernel_realSzegoKernel) :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum hasSum_monomial_realSzegoKernel
    isPosDefKernel_realSzegoKernel).2.mpr injective_l2SynthesisMap_realSzego).choose

/-- Pointwise evaluation `realSzegoMonomialBasis n x = (x : ℂ) ^ n`. -/
@[simp, grind =]
theorem realSzegoMonomialBasis_apply (n : ℕ) (x : openUnitInterval) :
    realSzegoMonomialBasis n x = (x : ℂ) ^ n :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum hasSum_monomial_realSzegoKernel
    isPosDefKernel_realSzegoKernel).2.mpr injective_l2SynthesisMap_realSzego).choose_spec n x

/-- Un-conjugated power-series feature map `x ↦ ∑' n : ℕ, (x : ℂ) ^ n • szegoMonomialBasis n`. -/
def realSzegoToHardyFeatureMap (x : openUnitInterval) :
    KernelRKHS szegoKernel isPosDefKernel_szegoKernel :=
  ∑' n : ℕ, (x : ℂ) ^ n • szegoMonomialBasis n

/-- Definitional unfolding of `realSzegoToHardyFeatureMap`. -/
theorem realSzegoToHardyFeatureMap_def (x : openUnitInterval) :
    realSzegoToHardyFeatureMap x = ∑' n : ℕ, (x : ℂ) ^ n • szegoMonomialBasis n := by rfl

/-- `realSzegoToHardyFeatureMap` coincides with both `dualFeatureLeft` and `rawDualFeatureLeft`. -/
theorem realSzegoToHardyFeatureMap_eq_dualFeatureLeft :
    realSzegoToHardyFeatureMap = dualFeatureLeft realSzegoMonomialBasis szegoMonomialBasis ∧
      realSzegoToHardyFeatureMap =
        rawDualFeatureLeft realSzegoMonomialBasis szegoMonomialBasis := by
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · rw [realSzegoToHardyFeatureMap_def, dualFeatureLeft_eq_tsum]
    exact tsum_congr fun n ↦ by rw [realSzegoMonomialBasis_apply, map_pow, Complex.conj_ofReal]
  · rw [realSzegoToHardyFeatureMap_def, rawDualFeatureLeft, rawOnbFeatureMap_eq_tsum]
    exact tsum_congr fun n ↦ by rw [realSzegoMonomialBasis_apply]

/-- Unconditional convergence of `realSzegoToHardyFeatureMap x` in the Szegő RKHS on `unitDisk`. -/
theorem hasSum_realSzegoToHardyFeatureMap (x : openUnitInterval) :
    HasSum (fun n : ℕ ↦ (x : ℂ) ^ n • szegoMonomialBasis n) (realSzegoToHardyFeatureMap x) := by
  rw [congrFun realSzegoToHardyFeatureMap_eq_dualFeatureLeft.2 x]
  exact (hasSum_rawDualFeatureLeft realSzegoMonomialBasis szegoMonomialBasis x).congr_fun
    fun n ↦ by rw [realSzegoMonomialBasis_apply]

/-- Pointwise evaluation `realSzegoToHardyFeatureMap x z = (1 - x * z)⁻¹` on `unitDisk`. -/
theorem realSzegoToHardyFeatureMap_eval (x : openUnitInterval) (z : unitDisk) :
    realSzegoToHardyFeatureMap x z = (1 - (x : ℂ) * (z : ℂ))⁻¹ := by
  have heval : HasSum (fun n : ℕ ↦ (x : ℂ) ^ n * (z : ℂ) ^ n) (realSzegoToHardyFeatureMap x z) := by
    simpa only [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      szegoMonomialBasis_apply] using (RKHS.eval _ z).hasSum (hasSum_realSzegoToHardyFeatureMap x)
  have hlt : ‖(x : ℂ) * (z : ℂ)‖ < 1 := by
    have hx : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr x.2
    rw [norm_mul]; nlinarith [norm_coe_unitDisk_lt_one z, norm_nonneg (x : ℂ), norm_nonneg (z : ℂ)]
  exact heval.unique ((hasSum_geometric_of_norm_lt_one hlt).congr_fun fun _ ↦ (mul_pow _ _ _).symm)

/-- The un-conjugated monomial series into the Szegő RKHS on `unitDisk` realizes `realSzegoKernel`.
-/
theorem isFeatureMap_realSzegoToHardyFeatureMap :
    IsFeatureMap realSzegoKernel
      (fun x : openUnitInterval ↦ ∑' n : ℕ, (x : ℂ) ^ n • szegoMonomialBasis n) := by
  change IsFeatureMap realSzegoKernel realSzegoToHardyFeatureMap
  rw [realSzegoToHardyFeatureMap_eq_dualFeatureLeft.1]
  intro x y
  have h := isFeatureMap_dualFeatureLeft realSzegoMonomialBasis szegoMonomialBasis x y
  rwa [scalarKernel_kernelRKHS] at h

end RealSzegoExample

/-! ### 5. Hilbert tensor products, infinite `ℓ²` direct sums, and Aronszajn sum RKHSs -/

section TensorProductFeatureMap

variable {X H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Completed Hilbert tensor-product feature map `x ↦ (φ₁ x ⊗ₜ[ℂ] φ₂ x : Completion (H₁ ⊗[ℂ] H₂))`.
-/
def tensorFeatureMap (φ₁ : X → H₁) (φ₂ : X → H₂) (x : X) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂) :=
  ((φ₁ x ⊗ₜ[ℂ] φ₂ x : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))

/-- Definitional unfolding of `tensorFeatureMap`. -/
theorem tensorFeatureMap_def (φ₁ : X → H₁) (φ₂ : X → H₂) (x : X) :
    tensorFeatureMap φ₁ φ₂ x =
      ((φ₁ x ⊗ₜ[ℂ] φ₂ x : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) := by rfl

/-- Inner product of two completed tensor-product feature vectors factors as a product. -/
@[simp, grind =]
theorem inner_tensorFeatureMap (φ₁ : X → H₁) (φ₂ : X → H₂) (x y : X) :
    ⟪tensorFeatureMap φ₁ φ₂ x, tensorFeatureMap φ₁ φ₂ y⟫_ℂ = ⟪φ₁ x, φ₁ y⟫_ℂ * ⟪φ₂ x, φ₂ y⟫_ℂ := by
  rw [tensorFeatureMap_def, tensorFeatureMap_def, UniformSpace.Completion.inner_coe,
    TensorProduct.inner_tmul]

/-- `tensorFeatureMap φ₁ φ₂` is a feature map for `hadamardProd K₁ K₂`. -/
theorem isFeatureMap_tensorFeatureMap {K₁ K₂ : X → X → ℂ} {φ₁ : X → H₁} {φ₂ : X → H₂}
    (hφ₁ : IsFeatureMap K₁ φ₁) (hφ₂ : IsFeatureMap K₂ φ₂) :
    IsFeatureMap (hadamardProd K₁ K₂) (tensorFeatureMap φ₁ φ₂) := fun x y ↦ by
  rw [hadamardProd_apply, inner_tensorFeatureMap, hφ₁ x y, hφ₂ x y]

end TensorProductFeatureMap

section DirectSumFeatureMap

/-- Pointwise infinite sum `(tsumKernel K) x y = ∑' i : I, K i x y` of an indexed kernel family. -/
def tsumKernel {I X : Type*} (K : I → X → X → ℂ) (x y : X) : ℂ := ∑' i : I, K i x y

/-- Definitional unfolding of `tsumKernel`. -/
theorem tsumKernel_def {I X : Type*} (K : I → X → X → ℂ) (x y : X) :
    tsumKernel K x y = ∑' i : I, K i x y := by rfl

/-- Evaluation formula for `tsumKernel`. -/
@[simp, grind =]
theorem tsumKernel_apply {I X : Type*} (K : I → X → X → ℂ) (x y : X) :
    tsumKernel K x y = ∑' i : I, K i x y := by rfl

section IndexedFamily

variable {I X : Type*} {K : I → X → X → ℂ} {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- Pointwise `ℓ²` membership of `i ↦ φ i x` from diagonal summability `Summable (K · x x)`. -/
theorem memℓp_of_isFeatureMap_summable_diag {φ : ∀ i, X → H i}
    (hφ : ∀ i, IsFeatureMap (K i) (φ i)) (hsum : ∀ x : X, Summable (fun i : I ↦ K i x x))
    (x : X) : Memℓp (fun i : I ↦ φ i x) 2 :=
  memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Complex.reCLM.summable (hsum x)).congr fun i ↦ ((hφ i).norm_sq_eq_re_diag x).symm)

/-- Off-diagonal summability `Summable (fun i ↦ K i x y)` from diagonal summability. -/
theorem summable_kernel_of_isFeatureMap_summable_diag {φ : ∀ i, X → H i}
    (hφ : ∀ i, IsFeatureMap (K i) (φ i)) (hsum : ∀ x : X, Summable (fun i : I ↦ K i x x))
    (x y : X) : Summable (fun i : I ↦ K i x y) := by
  let u : lp H 2 := ⟨fun i ↦ φ i x, memℓp_of_isFeatureMap_summable_diag hφ hsum x⟩
  let v : lp H 2 := ⟨fun i ↦ φ i y, memℓp_of_isFeatureMap_summable_diag hφ hsum y⟩
  exact (lp.summable_inner (𝕜 := ℂ) u v).congr fun i ↦ ((hφ i) x y).symm

/-- Equivalence between off-diagonal and diagonal summability for feature-realized kernels. -/
theorem summable_kernel_iff_summable_diag_of_isFeatureMap {φ : ∀ i, X → H i}
    (hφ : ∀ i, IsFeatureMap (K i) (φ i)) :
    (∀ x y : X, Summable (fun i : I ↦ K i x y)) ↔ (∀ x : X, Summable (fun i : I ↦ K i x x)) :=
  ⟨fun h x ↦ h x x, summable_kernel_of_isFeatureMap_summable_diag hφ⟩

/-- Hilbert direct-sum feature map `x ↦ ⊕_{i ∈ I} φ i x` in `lp H 2`. -/
def directSumFeatureMap (φ : ∀ i, X → H i) (hφ : ∀ i, IsFeatureMap (K i) (φ i))
    (hsum : ∀ x : X, Summable (fun i : I ↦ K i x x)) (x : X) : lp H 2 :=
  ⟨fun i ↦ φ i x, memℓp_of_isFeatureMap_summable_diag hφ hsum x⟩

/-- Coordinate evaluation of `directSumFeatureMap`. -/
@[simp, grind =]
theorem directSumFeatureMap_apply (φ : ∀ i, X → H i) (hφ : ∀ i, IsFeatureMap (K i) (φ i))
    (hsum : ∀ x : X, Summable (fun i : I ↦ K i x x)) (x : X) (i : I) :
    directSumFeatureMap φ hφ hsum x i = φ i x := by rfl

/-- `directSumFeatureMap φ hφ hsum : X → lp H 2` is a feature map for `tsumKernel K`. -/
theorem isFeatureMap_directSumFeatureMap
    (φ : ∀ i, X → H i) (hφ : ∀ i, IsFeatureMap (K i) (φ i))
    (hsum : ∀ x : X, Summable (fun i : I ↦ K i x x)) :
    IsFeatureMap (tsumKernel K) (directSumFeatureMap φ hφ hsum) := fun x y ↦ by
  rw [tsumKernel_apply, lp.inner_eq_tsum]; exact tsum_congr fun i ↦ (hφ i) x y

/-- Any family of feature-realized kernels with summable diagonals has positive-definite sum. -/
theorem isPosDefKernel_tsumKernel_of_isFeatureMap {φ : ∀ i, X → H i}
    (hφ : ∀ i, IsFeatureMap (K i) (φ i)) (hsum : ∀ x : X, Summable (fun i : I ↦ K i x x)) :
    IsPosDefKernel (tsumKernel K) :=
  IsFeatureMap.isPosDefKernel (φ := directSumFeatureMap φ hφ hsum) fun x y ↦ by
    rw [tsumKernel_apply, lp.inner_eq_tsum]; exact tsum_congr fun i ↦ (hφ i) x y

end IndexedFamily

/-- Any indexed family `K : I → X → X → ℂ` of positive-definite kernels with summable diagonals has
positive-definite pointwise sum `tsumKernel K`. -/
theorem isPosDefKernel_tsumKernel {I X : Type*} {K : I → X → X → ℂ}
    (hK : ∀ i : I, IsPosDefKernel (K i)) (hsum : ∀ x : X, Summable (fun i : I ↦ K i x x)) :
    IsPosDefKernel (tsumKernel K) :=
  isPosDefKernel_tsumKernel_of_isFeatureMap
    (H := fun i ↦ (isPosDefKernel_iff.mp (hK i)).KolmogorovSpace)
    (φ := fun i ↦ (isPosDefKernel_iff.mp (hK i)).kolmogorovFeature)
    (fun i ↦ isFeatureMap_kolmogorovFeature (hK i)) hsum

end DirectSumFeatureMap

section SumFeatureMapAndAronszajnSum

/-- Binary Hilbert direct-sum feature map `x ↦ WithLp.toLp 2 (φ₁ x, φ₂ x)` in
`WithLp 2 (L₁ × L₂)`. -/
def prodFeatureMap {X L₁ L₂ : Type*} (φ₁ : X → L₁) (φ₂ : X → L₂) (x : X) : WithLp 2 (L₁ × L₂) :=
  WithLp.toLp 2 (φ₁ x, φ₂ x)

/-- Definitional unfolding of `prodFeatureMap`. -/
theorem prodFeatureMap_def {X L₁ L₂ : Type*} (φ₁ : X → L₁) (φ₂ : X → L₂) (x : X) :
    prodFeatureMap φ₁ φ₂ x = WithLp.toLp 2 (φ₁ x, φ₂ x) := by rfl

/-- Inner product of two `prodFeatureMap` vectors in `WithLp 2 (L₁ × L₂)`. -/
@[grind =]
theorem inner_prodFeatureMap {X L₁ L₂ : Type*}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (φ₁ : X → L₁) (φ₂ : X → L₂) (x y : X) :
    ⟪prodFeatureMap φ₁ φ₂ x, prodFeatureMap φ₁ φ₂ y⟫_ℂ = ⟪φ₁ x, φ₁ y⟫_ℂ + ⟪φ₂ x, φ₂ y⟫_ℂ := by
  rw [prodFeatureMap_def, prodFeatureMap_def, WithLp.prod_inner_apply]

/-- `prodFeatureMap φ₁ φ₂ : X → WithLp 2 (L₁ × L₂)` realizes `K₁ + K₂`. -/
theorem IsFeatureMap.add {X L₁ L₂ : Type*}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    {K₁ K₂ : X → X → ℂ} {φ₁ : X → L₁} {φ₂ : X → L₂}
    (hφ₁ : IsFeatureMap K₁ φ₁) (hφ₂ : IsFeatureMap K₂ φ₂) :
    IsFeatureMap (K₁ + K₂) (prodFeatureMap φ₁ φ₂) := fun x y ↦ by
  rw [Pi.add_apply, Pi.add_apply, inner_prodFeatureMap, hφ₁ x y, hφ₂ x y]

/-- Positive definiteness of `K₁ + K₂` deduced directly from `prodFeatureMap`. -/
theorem isPosDefKernel_add_of_isFeatureMap {X L₁ L₂ : Type*}
    [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    {K₁ K₂ : X → X → ℂ} {φ₁ : X → L₁} {φ₂ : X → L₂}
    (hφ₁ : IsFeatureMap K₁ φ₁) (hφ₂ : IsFeatureMap K₂ φ₂) : IsPosDefKernel (K₁ + K₂) :=
  (hφ₁.add hφ₂).isPosDefKernel

/-- The scalar reproducing kernel of `RKHS.Add'.sumSpace H₁ H₂` equals
`scalarKernel H₁ + scalarKernel H₂`. -/
theorem scalarKernel_sumSpace (H₁ H₂ : Type*) {X : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [RKHS ℂ H₁ X ℂ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [RKHS ℂ H₂ X ℂ] :
    scalarKernel (RKHS.Add'.sumSpace H₁ H₂) = scalarKernel H₁ + scalarKernel H₂ := by
  ext x y
  rw [scalarKernel_def, Pi.add_apply, Pi.add_apply, scalarKernel_def, scalarKernel_def,
    RKHS.Add'.kernel_sum_eq_sum_of_kernel, Matrix.add_apply, add_apply]

/-- Anti-diagonal intersection closed subspace
`N = { (f₁, f₂) ∈ H₁ ⊕ H₂ | ⇑f₁ + ⇑f₂ = 0 } = { (f, -f) | f ∈ H₁ ∩ H₂ }` inside
`WithLp 2 (H₁ × H₂)`. -/
abbrev antiDiagIntersectionSubmodule (H₁ H₂ : Type*) {X : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [RKHS ℂ H₁ X ℂ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [RKHS ℂ H₂ X ℂ] :
    Submodule ℂ (WithLp 2 (H₁ × H₂)) :=
  (RKHS.Add'.generator H₁ H₂).ker

/-- Canonical Aronszajn linear isometric equivalence
`RKHS.Add'.sumSpace H₁ H₂ ≃ₗᵢ[ℂ] (antiDiagIntersectionSubmodule H₁ H₂)ᗮ`. -/
def sumSpaceEquivAntiDiagOrthogonal (H₁ H₂ : Type*) {X : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [RKHS ℂ H₁ X ℂ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [RKHS ℂ H₂ X ℂ] :
    RKHS.Add'.sumSpace H₁ H₂ ≃ₗᵢ[ℂ] (antiDiagIntersectionSubmodule H₁ H₂)ᗮ :=
  (RKHS.Add'.generator H₁ H₂).ker.quotientEquivOrthogonal

section AronszajnSum

variable {X H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [RKHS ℂ H₁ X ℂ]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [RKHS ℂ H₂ X ℂ]

/-- Aronszajn variational squared-norm formula for `F : RKHS.Add'.sumSpace H₁ H₂`:
`‖F‖ ^ 2 = sInf { ‖f₁‖ ^ 2 + ‖f₂‖ ^ 2 | ⇑f₁ + ⇑f₂ = ⇑F }`. -/
theorem norm_sq_sumSpace_eq_sInf [CompleteSpace H₁] [CompleteSpace H₂]
    (F : RKHS.Add'.sumSpace H₁ H₂) :
    ‖F‖ ^ 2 = sInf {r : ℝ | ∃ (f₁ : H₁) (f₂ : H₂), ⇑f₁ + ⇑f₂ = ⇑F ∧ r = ‖f₁‖ ^ 2 + ‖f₂‖ ^ 2} := by
  rw [RKHS.Add'.norm_sq_sumSpace_eq_sInf F]
  congr 1; ext r
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_left fun _ ↦ by
    simp only [funext_iff, Pi.add_apply, eq_comm]

/-- Membership in `antiDiagIntersectionSubmodule H₁ H₂` is equivalent to `⇑p.fst + ⇑p.snd = 0`. -/
@[grind =]
theorem mem_antiDiagIntersectionSubmodule_iff {p : WithLp 2 (H₁ × H₂)} :
    p ∈ antiDiagIntersectionSubmodule H₁ H₂ ↔ (⇑p.fst + ⇑p.snd : X → ℂ) = 0 := by
  rcases p with ⟨⟨f₁, f₂⟩⟩
  rw [antiDiagIntersectionSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, funext_iff,
    funext_iff]
  exact forall_congr' fun x ↦ by rw [RKHS.Add'.generator_apply]; rfl

/-- Anti-diagonal characterization `p ∈ N ↔ ⇑p.snd = -⇑p.fst`. -/
theorem mem_antiDiagIntersectionSubmodule_iff_neg {p : WithLp 2 (H₁ × H₂)} :
    p ∈ antiDiagIntersectionSubmodule H₁ H₂ ↔ (⇑p.snd : X → ℂ) = -⇑p.fst := by
  rw [mem_antiDiagIntersectionSubmodule_iff, add_comm, add_eq_zero_iff_eq_neg]

/-- Explicit intersection description of `antiDiagIntersectionSubmodule H₁ H₂`: `p ∈ N` iff there
exists `f : X → ℂ` belonging to both `H₁` and `H₂` with `⇑p.fst = f` and `⇑p.snd = -f`. -/
theorem mem_antiDiagIntersectionSubmodule_iff_exists_inter {p : WithLp 2 (H₁ × H₂)} :
    p ∈ antiDiagIntersectionSubmodule H₁ H₂ ↔
      ∃ f : X → ℂ, (∃ f₁ : H₁, ⇑f₁ = f) ∧ (∃ f₂ : H₂, ⇑f₂ = f) ∧ ⇑p.fst = f ∧ ⇑p.snd = -f := by
  rw [mem_antiDiagIntersectionSubmodule_iff_neg]
  exact ⟨fun h ↦ ⟨⇑p.fst, ⟨p.fst, rfl⟩, ⟨-p.snd, by ext x; simp [h]⟩, rfl, h⟩,
    by rintro ⟨_, _, _, h1, h2⟩; rw [h1, h2]⟩

/-- `sumSpaceEquivAntiDiagOrthogonal` agrees with `RKHS.Add'.projection H₁ H₂`. -/
theorem coe_sumSpaceEquivAntiDiagOrthogonal [CompleteSpace H₁] [CompleteSpace H₂]
    (F : RKHS.Add'.sumSpace H₁ H₂) :
    (sumSpaceEquivAntiDiagOrthogonal H₁ H₂ F : WithLp 2 (H₁ × H₂)) =
      RKHS.Add'.projection H₁ H₂ F :=
  (RKHS.Add'.projection_apply H₁ H₂ F).symm

/-- The inverse of `sumSpaceEquivAntiDiagOrthogonal` evaluates pointwise as the component sum. -/
@[simp, grind =]
theorem sumSpaceEquivAntiDiagOrthogonal_symm_apply [CompleteSpace H₁] [CompleteSpace H₂]
    (q : (antiDiagIntersectionSubmodule H₁ H₂)ᗮ) (x : X) :
    (sumSpaceEquivAntiDiagOrthogonal H₁ H₂).symm q x =
      (q : WithLp 2 (H₁ × H₂)).fst x + (q : WithLp 2 (H₁ × H₂)).snd x := by
  rcases q with ⟨⟨⟨f₁, f₂⟩⟩, hp⟩
  have hmk : (sumSpaceEquivAntiDiagOrthogonal H₁ H₂).symm ⟨WithLp.toLp 2 (f₁, f₂), hp⟩ =
      Submodule.Quotient.mk (p := (RKHS.Add'.generator H₁ H₂).ker) (WithLp.toLp 2 (f₁, f₂)) :=
    Submodule.quotientEquivOrthogonal_symm_eq_mk _ _ hp
  rw [hmk, RKHS.Add'.mk_eq, RKHS.Add'.generator_apply]; rfl

end AronszajnSum

/-- Linear isometric identification of `KernelRKHS (K₁ + K₂) (hK₁.add hK₂)` with
`(antiDiagIntersectionSubmodule (KernelRKHS K₁ hK₁) (KernelRKHS K₂ hK₂))ᗮ`. -/
def kernelRKHSAddEquivAntiDiagOrthogonal {X : Type*} {K₁ K₂ : X → X → ℂ}
    (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂) :
    KernelRKHS (K₁ + K₂) (hK₁.add hK₂) ≃ₗᵢ[ℂ]
      (antiDiagIntersectionSubmodule (KernelRKHS K₁ hK₁) (KernelRKHS K₂ hK₂))ᗮ :=
  (rkhsEquivKernelRKHS (K₁ + K₂) (hK₁.add hK₂) (fun x y ↦ by
    rw [scalarKernel_sumSpace, Pi.add_apply, Pi.add_apply, scalarKernel_kernelRKHS,
      scalarKernel_kernelRKHS, Pi.add_apply, Pi.add_apply])).symm.trans
    (sumSpaceEquivAntiDiagOrthogonal (KernelRKHS K₁ hK₁) (KernelRKHS K₂ hK₂))

/-- Concrete witness that `antiDiagIntersectionSubmodule` is nontrivial when two RKHSs overlap
nontrivially (here for two copies of the Szegő RKHS on `unitDisk`). -/
theorem antiDiagIntersectionSubmodule_szego_ne_bot :
    antiDiagIntersectionSubmodule
        (KernelRKHS szegoKernel isPosDefKernel_szegoKernel)
        (KernelRKHS szegoKernel isPosDefKernel_szegoKernel) ≠ ⊥ := by
  intro hbot
  let e₀ := szegoMonomialBasis 0
  let p := WithLp.toLp 2 (e₀, -e₀)
  have hp_mem : p ∈ antiDiagIntersectionSubmodule
      (KernelRKHS szegoKernel isPosDefKernel_szegoKernel)
      (KernelRKHS szegoKernel isPosDefKernel_szegoKernel) := by
    rw [mem_antiDiagIntersectionSubmodule_iff]; ext z; simp [p]
  rw [hbot, Submodule.mem_bot] at hp_mem
  have he₀ : e₀ = 0 := congrArg (fun q ↦ q.fst) hp_mem
  have hnorm : ‖e₀‖ = 1 := szegoMonomialBasis.orthonormal.1 0
  rw [he₀, norm_zero] at hnorm; norm_num at hnorm

end SumFeatureMapAndAronszajnSum

end Papers.arxiv_2501_11206

end
