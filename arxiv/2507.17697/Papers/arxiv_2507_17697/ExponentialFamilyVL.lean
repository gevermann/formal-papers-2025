module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17697.ExponentialFamilyCalculus

import PaperLib.Statistics.Asymptotic.MEstimator
import TauCeti.Analysis.Matrix.PosDef

/-!
# KL Geometry, Fisher Information, and Block Structure in Exponential Families

This module formalizes the Kullback–Leibler divergence identities, Bregman convexity, score
moments, identifiability–positive-definiteness bridge, Condition 5 interchange, compact
well-separatedness, and block-partition definitions for Section `sec:expfam`
(`thesis.tex`, L2030–2045) of Janis Keck, *Frequentist Asymptotics
of Variational Laplace* (`arXiv:2507.17697`).

Proposition `prop4` and Theorem `varlaptheorem` in natural exponential families are formalized in
the companion modules `Papers.arxiv_2507_17697.ExponentialFamilyProp4` and
`Papers.arxiv_2507_17697.ExponentialFamilyAsymptotics`.

## Main declarations

* `Papers.arxiv_2507_17697.absolutelyContinuous_expFamMeasure`,
  `Papers.arxiv_2507_17697.klDiv_expFamMeasure_ne_top`,
  `Papers.arxiv_2507_17697.toReal_klDiv_expFamMeasure`,
  `Papers.arxiv_2507_17697.toReal_klDiv_expFamMeasure_eq_cumulant`,
  `Papers.arxiv_2507_17697.toReal_klDiv_expFamMeasure_add_symm`,
  `Papers.arxiv_2507_17697.hasGradientAt_toReal_klDiv_expFamMeasure`,
  `Papers.arxiv_2507_17697.hasFDerivAt_gradient_toReal_klDiv_expFamMeasure`,
  `Papers.arxiv_2507_17697.convexOn_expFamCumulant_interior`,
  `Papers.arxiv_2507_17697.convexOn_toReal_klDiv_expFamMeasure`,
  `Papers.arxiv_2507_17697.strictConvexOn_expFamCumulant_interior`,
  `Papers.arxiv_2507_17697.strictConvexOn_toReal_klDiv_expFamMeasure`: KL identity (Eq. L2033),
  Bregman symmetrization, KL gradient/Hessian (Eq. L2039), and (strict) convexity (L2042).
* `Papers.arxiv_2507_17697.hasGradientAt_expFamLogLik`,
  `Papers.arxiv_2507_17697.gradient_expFamLogLik_eq`,
  `Papers.arxiv_2507_17697.integral_gradient_expFamLogLik_eq_zero`,
  `Papers.arxiv_2507_17697.covMatrix_gradient_expFamLogLik_eq`,
  `Papers.arxiv_2507_17697.posDef_expFamCovMatrix_of_identifiable`,
  `Papers.arxiv_2507_17697.posDef_expFamCovMatrix_of_posDef`,
  `Papers.arxiv_2507_17697.hasGradientAt_integral_expFamLogLik`,
  `Papers.arxiv_2507_17697.wellSeparated_gradient_klDiv_expFamMeasure_of_compact`: score moments,
  Fisher information, identifiability–posDef bridge, Condition 5 interchange, and compact
  well-separatedness (Eq. L2154).
* `Papers.arxiv_2507_17697.blockSplit`, `Papers.arxiv_2507_17697.blockJoin`,
  `Papers.arxiv_2507_17697.blockSet`, `Papers.arxiv_2507_17697.expFamBlockCovMatrix`,
  `Papers.arxiv_2507_17697.expFamBlockJointHess`: block coordinate partition and block-diagonal
  covariance and joint-Hessian definitions (L2044, L2060).

## Source correspondence

From `thesis.tex` (`arXiv:2507.17697`), Section `sec:expfam`:

* L2030–2043: KL divergence, Bregman symmetrization, KL Hessian, convexity, score moments.
* L2044, L2060: block-diagonal covariance `Cov^k_θ[T]` and joint Hessian block definitions.

## Formalization Notes

None (in L2097 `thesis.tex` writes `+` instead of `-` before `n⁻¹ H_π`, whereas L2058–2061 and
`GeneralVariationalLaplace.lean` use `S_k = -H_k⁻¹` with `H_k = -n Cov^k + H_π^k`; both give
the identical limiting behavior).
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2507_17697

/-! ### 1. KL Divergence, Convexity, Score Moments, and Identifiability (L2030–2043, L2154) -/

section KLAndFisher

variable {ι 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]

private lemma expFamMeasure_eq_tilted_diff {ν : Measure 𝓨} {T : 𝓨 → EuclideanSpace ℝ ι}
    {θ₀ θ : EuclideanSpace ℝ ι} (hθ₀ : θ₀ ∈ expFamNatDomain ν T)
    (hθ : θ ∈ expFamNatDomain ν T) :
    expFamMeasure ν T θ =
      (expFamMeasure ν T θ₀).tilted (fun y ↦ ⟪θ - θ₀, T y⟫_ℝ) := by
  rw [expFamMeasure_eq_tilted hθ, expFamMeasure_eq_tilted hθ₀,
    tilted_tilted (integrable_exp_inner_of_mem_expFamNatDomain hθ₀)]
  congr 1; ext y; simp only [Pi.add_apply, ← inner_add_left, add_sub_cancel]

private lemma integrable_exp_inner_sub_expFamMeasure {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} {θ₀ θ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ expFamNatDomain ν T) (hθ : θ ∈ expFamNatDomain ν T) :
    Integrable (fun y ↦ Real.exp ⟪θ - θ₀, T y⟫_ℝ) (expFamMeasure ν T θ₀) := by
  rw [integrable_expFamMeasure_iff hθ₀]
  refine (integrable_exp_inner_of_mem_expFamNatDomain hθ).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [smul_eq_mul, ← Real.exp_add, ← inner_add_left, add_sub_cancel]

private lemma integral_exp_inner_sub_expFamMeasure {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ θ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ expFamNatDomain ν T) :
    ∫ y, Real.exp ⟪θ - θ₀, T y⟫_ℝ ∂(expFamMeasure ν T θ₀) =
      expFamNorm ν T θ₀ / expFamNorm ν T θ := by
  rw [integral_expFamMeasure hT]
  have h1 : (fun y ↦ expFamDensity ν T θ₀ y • Real.exp ⟪θ - θ₀, T y⟫_ℝ) =
      fun y ↦ expFamNorm ν T θ₀ * Real.exp ⟪θ, T y⟫_ℝ := by
    ext y
    rw [expFamDensity_eq_norm_mul_exp hθ₀, smul_eq_mul, mul_assoc, ← Real.exp_add,
      ← inner_add_left, add_sub_cancel]
  rw [h1, integral_const_mul, expFamNorm_def, expFamNorm_def, div_eq_mul_inv, inv_inv]

private lemma llr_expFamMeasure_ae {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ θ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ expFamNatDomain ν T) (hθ : θ ∈ expFamNatDomain ν T) :
    llr (expFamMeasure ν T θ₀) (expFamMeasure ν T θ) =ᵐ[expFamMeasure ν T θ₀]
      fun y ↦ Real.log (expFamNorm ν T θ₀ / expFamNorm ν T θ) + ⟪θ₀ - θ, T y⟫_ℝ := by
  have _ := isProbabilityMeasure_expFamMeasure hθ₀
  have h_eq := expFamMeasure_eq_tilted_diff (T := T) (θ := θ) hθ₀ hθ
  have hint := integrable_exp_inner_sub_expFamMeasure hθ₀ hθ
  have hrn := rnDeriv_tilted_right (expFamMeasure ν T θ₀) (expFamMeasure ν T θ₀) hint
  filter_upwards [hrn, Measure.rnDeriv_self (expFamMeasure ν T θ₀)] with y hy hy1
  rw [h_eq, llr_def]
  dsimp only
  rw [hy, hy1, mul_one, ENNReal.toReal_ofReal (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hint).ne', Real.log_exp,
    integral_exp_inner_sub_expFamMeasure hT hθ₀, ← neg_sub θ θ₀, inner_neg_left, add_comm]

omit [MeasurableSpace 𝓨] in
private lemma isOpen_coordImage {S : Set (EuclideanSpace ℝ ι)} (hS : IsOpen S) :
    IsOpen ((expFamCoordEquiv ι) '' S) := by
  have heq : (expFamCoordEquiv ι) '' S = (expFamCoordEquiv ι).symm ⁻¹' S := by
    ext η
    refine ⟨?_, fun h ↦
      ⟨(expFamCoordEquiv ι).symm η, h, (expFamCoordEquiv ι).apply_symm_apply η⟩⟩
    rintro ⟨θ, hθ, rfl⟩
    simpa using hθ
  rw [heq]
  exact hS.preimage (expFamCoordEquiv ι).symm.continuous

private lemma coordImage_subset_natDomain {ν : Measure 𝓨} {T : 𝓨 → EuclideanSpace ℝ ι}
    {S : Set (EuclideanSpace ℝ ι)} (hS : S ⊆ interior (expFamNatDomain ν T)) :
    (expFamCoordEquiv ι) '' S ⊆
      naturalParamDomain ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) := by
  rintro η ⟨θ, hθ, rfl⟩
  have hmem : θ ∈ expFamNatDomain ν T := interior_subset (hS hθ)
  rwa [expFamNatDomain_def] at hmem

private lemma dotProduct_mulVec_expFamCovMatrix_eq {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (θ : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    star x ⬝ᵥ (expFamCovMatrix ν T θ).mulVec x =
      ∑ p : Fin (Fintype.card ι), ∑ q : Fin (Fintype.card ι),
        x ((Fintype.equivFin ι).symm p) *
          expFamilyCovMatrix ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T)
            (expFamCoordEquiv ι θ) p q *
          x ((Fintype.equivFin ι).symm q) := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  rw [← (Fintype.equivFin ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← (Fintype.equivFin ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [expFamCovMatrix_apply, mul_assoc]

/-- Mutual absolute continuity of `expFamMeasure ν T θ₀` and `expFamMeasure ν T θ` for
`θ₀, θ ∈ expFamNatDomain ν T`. -/
theorem absolutelyContinuous_expFamMeasure {ν : Measure 𝓨} {T : 𝓨 → EuclideanSpace ℝ ι}
    {θ₀ θ : EuclideanSpace ℝ ι} (hθ₀ : θ₀ ∈ expFamNatDomain ν T)
    (hθ : θ ∈ expFamNatDomain ν T) :
    expFamMeasure ν T θ₀ ≪ expFamMeasure ν T θ := by
  rw [expFamMeasure_eq_tilted hθ₀, expFamMeasure_eq_tilted hθ]
  exact (tilted_absolutelyContinuous ν _).trans
    (absolutelyContinuous_tilted (integrable_exp_inner_of_mem_expFamNatDomain hθ))

/-- Finiteness of `klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ)` for
`θ₀ ∈ interior (expFamNatDomain ν T)` and `θ ∈ expFamNatDomain ν T`. -/
theorem klDiv_expFamMeasure_ne_top {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ θ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) (hθ : θ ∈ expFamNatDomain ν T) :
    klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ) ≠ ⊤ := by
  have _ := isProbabilityMeasure_expFamMeasure (interior_subset hθ₀)
  have _ := isProbabilityMeasure_expFamMeasure hθ
  refine klDiv_ne_top (absolutelyContinuous_expFamMeasure (interior_subset hθ₀) hθ) ?_
  refine Integrable.congr ?_ (llr_expFamMeasure_ae hT (interior_subset hθ₀) hθ).symm
  have h_in : Integrable (fun y ↦ ⟪θ₀ - θ, T y⟫_ℝ) (expFamMeasure ν T θ₀) :=
    (innerSL ℝ (θ₀ - θ)).integrable_comp (integrable_stat_expFamMeasure hT hθ₀)
  exact (integrable_const _).add h_in

/-- **KL divergence identity** in a natural exponential family (Eq. L2033):
`D_KL(P_{θ₀} ‖ P_θ) = log (g(θ₀) / g(θ)) + ⟪θ₀, E_{θ₀}[T]⟫ - ⟪θ, E_{θ₀}[T]⟫`. -/
theorem toReal_klDiv_expFamMeasure {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ θ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) (hθ : θ ∈ expFamNatDomain ν T) :
    (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ)).toReal =
      Real.log (expFamNorm ν T θ₀ / expFamNorm ν T θ) +
        ⟪θ₀, expFamMean ν T θ₀⟫_ℝ - ⟪θ, expFamMean ν T θ₀⟫_ℝ := by
  have _ := isProbabilityMeasure_expFamMeasure (interior_subset hθ₀)
  have _ := isProbabilityMeasure_expFamMeasure hθ
  have hac := absolutelyContinuous_expFamMeasure (interior_subset hθ₀) hθ
  have hmeas_eq : (expFamMeasure ν T θ₀) univ = (expFamMeasure ν T θ) univ := by simp
  rw [toReal_klDiv_of_measure_eq hac hmeas_eq,
    integral_congr_ae (llr_expFamMeasure_ae hT (interior_subset hθ₀) hθ)]
  have hint_T := integrable_stat_expFamMeasure hT hθ₀
  have h_in : Integrable (fun y ↦ ⟪θ₀ - θ, T y⟫_ℝ) (expFamMeasure ν T θ₀) :=
    (innerSL ℝ (θ₀ - θ)).integrable_comp hint_T
  rw [integral_add (integrable_const _) h_in, integral_const, probReal_univ, one_smul,
    integral_inner hint_T, ← expFamMean_eq_integral hT hθ₀, inner_sub_left]
  ring

/-- Cumulant (Bregman divergence) form of `toReal_klDiv_expFamMeasure`:
`D_KL(P_{θ₀} ‖ P_θ) = A(θ) - A(θ₀) - ⟪θ - θ₀, E_{θ₀}[T]⟫`. -/
theorem toReal_klDiv_expFamMeasure_eq_cumulant {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ θ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) (hθ : θ ∈ expFamNatDomain ν T) :
    (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ)).toReal =
      expFamCumulant ν T θ - expFamCumulant ν T θ₀ - ⟪θ - θ₀, expFamMean ν T θ₀⟫_ℝ := by
  rw [toReal_klDiv_expFamMeasure hT hθ₀ hθ,
    Real.log_div (expFamNorm_pos (interior_subset hθ₀)).ne' (expFamNorm_pos hθ).ne',
    log_expFamNorm, log_expFamNorm, inner_sub_left]
  ring

/-- **Bregman symmetrization** of KL divergence in natural exponential families:
`D_KL(P_{θ₀} ‖ P_θ) + D_KL(P_θ ‖ P_{θ₀}) = ⟪θ - θ₀, E_θ[T] - E_{θ₀}[T]⟫`. -/
theorem toReal_klDiv_expFamMeasure_add_symm {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ θ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ)).toReal +
        (klDiv (expFamMeasure ν T θ) (expFamMeasure ν T θ₀)).toReal =
      ⟪θ - θ₀, expFamMean ν T θ - expFamMean ν T θ₀⟫_ℝ := by
  rw [toReal_klDiv_expFamMeasure_eq_cumulant hT hθ₀ (interior_subset hθ),
    toReal_klDiv_expFamMeasure_eq_cumulant hT hθ (interior_subset hθ₀),
    ← neg_sub θ θ₀, inner_neg_left, inner_sub_right]
  ring

/-- Gradient of `θ' ↦ D_KL(P_{θ₀} ‖ P_{θ'})` at an interior parameter `θ` equals
`expFamMean ν T θ - expFamMean ν T θ₀`. -/
theorem hasGradientAt_toReal_klDiv_expFamMeasure {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ θ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    HasGradientAt (fun θ' ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ')).toReal)
      (expFamMean ν T θ - expFamMean ν T θ₀) θ := by
  have hev : (fun θ' ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ')).toReal) =ᶠ[𝓝 θ]
      fun θ' ↦ expFamCumulant ν T θ' - expFamCumulant ν T θ₀ -
        ⟪θ' - θ₀, expFamMean ν T θ₀⟫_ℝ := by
    filter_upwards [isOpen_interior.mem_nhds hθ] with θ' hθ'
    exact toReal_klDiv_expFamMeasure_eq_cumulant hT hθ₀ (interior_subset hθ')
  have hlin : HasFDerivAt (fun θ' ↦ ⟪θ' - θ₀, expFamMean ν T θ₀⟫_ℝ)
      (innerSL ℝ (expFamMean ν T θ₀)) θ := by
    have heq : (fun θ' ↦ ⟪θ' - θ₀, expFamMean ν T θ₀⟫_ℝ) =
        fun θ' ↦ innerSL ℝ (expFamMean ν T θ₀) (θ' - θ₀) := by
      ext θ'; rw [innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact (innerSL ℝ (expFamMean ν T θ₀)).hasFDerivAt.comp θ ((hasFDerivAt_id θ).sub_const θ₀)
  have hcum := (hasGradientAt_expFamCumulant hT hθ).hasFDerivAt.sub_const (expFamCumulant ν T θ₀)
  refine (hasGradientAt_iff_hasFDerivAt.mpr
    ((hcum.sub hlin).congr_fderiv ?_)).congr_of_eventuallyEq hev
  ext v; simp

/-- Second-order KL identity (Eq. L2039): Fréchet derivative of
`θ' ↦ ∇ D_KL(P_{θ₀} ‖ P_{θ'})` at interior `θ` is
`Matrix.toEuclideanCLM (expFamCovMatrix ν T θ)`. -/
theorem hasFDerivAt_gradient_toReal_klDiv_expFamMeasure [DecidableEq ι] {ν : Measure 𝓨}
    [NeZero ν] {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ θ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    HasFDerivAt
      (fun θ' ↦ gradient (fun τ ↦
        (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal) θ')
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (expFamCovMatrix ν T θ)) θ := by
  have hev : (fun θ' ↦ gradient (fun τ ↦
      (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal) θ') =ᶠ[𝓝 θ]
      fun θ' ↦ expFamMean ν T θ' - expFamMean ν T θ₀ := by
    filter_upwards [isOpen_interior.mem_nhds hθ] with θ' hθ'
    exact (hasGradientAt_toReal_klDiv_expFamMeasure hT hθ₀ hθ').gradient
  exact ((hasFDerivAt_expFamMean hT hθ).sub_const _).congr_of_eventuallyEq hev

/-- Convexity of `expFamCumulant ν T` on `interior (expFamNatDomain ν T)` derived from
`ProbabilityTheory.convexOn_logPartition` (L2042). -/
theorem convexOn_expFamCumulant_interior {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) :
    ConvexOn ℝ (interior (expFamNatDomain ν T)) (expFamCumulant ν T) := by
  have hS_conv : Convex ℝ (interior (expFamNatDomain ν T)) :=
    (convex_expFamNatDomain ν T hT).interior
  have hconv := ProbabilityTheory.convexOn_logPartition (μ := ν) (a := fun _ ↦ (1 : ℝ))
    measurable_const (fun _ ↦ zero_le_one) (measurable_expFamFinStat hT)
    (isOpen_coordImage isOpen_interior)
    (hS_conv.linear_image (expFamCoordEquiv ι).toLinearMap)
    (coordImage_subset_natDomain Subset.rfl)
  have hcomp := hconv.comp_linearMap (expFamCoordEquiv ι).toLinearMap
  have hpre : ((expFamCoordEquiv ι).toLinearMap ⁻¹'
      ((expFamCoordEquiv ι) '' interior (expFamNatDomain ν T))) =
      interior (expFamNatDomain ν T) := by
    ext θ
    refine ⟨?_, fun hθ ↦ ⟨θ, hθ, rfl⟩⟩
    rintro ⟨τ, hτ, heq⟩
    exact (expFamCoordEquiv ι).injective heq ▸ hτ
  have hfun : logPartition ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) ∘
      (expFamCoordEquiv ι).toLinearMap = expFamCumulant ν T :=
    funext fun θ ↦ (expFamCumulant_eq_logPartition ν T θ).symm
  rwa [hpre, hfun] at hcomp

/-- **Convexity of KL divergence** on `interior (expFamNatDomain ν T)` (Eq. L2042). -/
theorem convexOn_toReal_klDiv_expFamMeasure {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) :
    ConvexOn ℝ (interior (expFamNatDomain ν T))
      (fun θ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ)).toReal) := by
  have hS_conv : Convex ℝ (interior (expFamNatDomain ν T)) :=
    (convex_expFamNatDomain ν T hT).interior
  have hcum := convexOn_expFamCumulant_interior (ν := ν) hT
  refine ⟨hS_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ interior (expFamNatDomain ν T) := hS_conv hx hy ha hb hab
  dsimp only
  rw [toReal_klDiv_expFamMeasure_eq_cumulant hT hθ₀ (interior_subset hx),
    toReal_klDiv_expFamMeasure_eq_cumulant hT hθ₀ (interior_subset hy),
    toReal_klDiv_expFamMeasure_eq_cumulant hT hθ₀ (interior_subset hxy)]
  have hcum_le := hcum.2 hx hy ha hb hab
  have hlin : ⟪a • x + b • y - θ₀, expFamMean ν T θ₀⟫_ℝ =
      a * ⟪x - θ₀, expFamMean ν T θ₀⟫_ℝ + b * ⟪y - θ₀, expFamMean ν T θ₀⟫_ℝ := by
    rw [show a • x + b • y - θ₀ = a • (x - θ₀) + b • (y - θ₀) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hconst : a * expFamCumulant ν T θ₀ + b * expFamCumulant ν T θ₀ =
      expFamCumulant ν T θ₀ := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at hcum_le ⊢
  linarith

/-- Gradient of `expFamLogLik ν T y` at `θ ∈ interior (expFamNatDomain ν T)` is
`T y - expFamMean ν T θ`. -/
theorem hasGradientAt_expFamLogLik {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (y : 𝓨) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    HasGradientAt (expFamLogLik ν T y) (T y - expFamMean ν T θ) θ := by
  have hev : expFamLogLik ν T y =ᶠ[𝓝 θ] fun θ' ↦ ⟪θ', T y⟫_ℝ - expFamCumulant ν T θ' := by
    filter_upwards [isOpen_interior.mem_nhds hθ] with θ' hθ'
    exact expFamLogLik_eq_inner_sub_cumulant (interior_subset hθ') y
  have hin : HasFDerivAt (fun θ' ↦ ⟪θ', T y⟫_ℝ) (innerSL ℝ (T y)) θ := by
    rw [show (fun θ' : EuclideanSpace ℝ ι ↦ ⟪θ', T y⟫_ℝ) = innerSL ℝ (T y) by
      ext θ'; rw [innerSL_apply_apply, real_inner_comm]]
    exact (innerSL ℝ (T y)).hasFDerivAt
  refine (hasGradientAt_iff_hasFDerivAt.mpr
    ((hin.sub (hasGradientAt_expFamCumulant hT hθ).hasFDerivAt).congr_fderiv
      ?_)).congr_of_eventuallyEq hev
  ext v; simp

/-- Exact formula for `gradient (expFamLogLik ν T y) θ` at interior parameters. -/
theorem gradient_expFamLogLik_eq {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (y : 𝓨) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    gradient (expFamLogLik ν T y) θ = T y - expFamMean ν T θ :=
  (hasGradientAt_expFamLogLik hT y hθ).gradient

/-- Mean-zero property of the exponential-family score at `θ₀`:
`∫ y, ∇ log p(y | θ₀) dP_{θ₀} = 0`. -/
theorem integral_gradient_expFamLogLik_eq_zero {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) :
    ∫ y, gradient (expFamLogLik ν T y) θ₀ ∂(expFamMeasure ν T θ₀) = 0 := by
  have _ := isProbabilityMeasure_expFamMeasure (interior_subset hθ₀)
  simp_rw [gradient_expFamLogLik_eq hT _ hθ₀]
  rw [integral_sub (integrable_stat_expFamMeasure hT hθ₀) (integrable_const _), integral_const,
    probReal_univ, one_smul, ← expFamMean_eq_integral hT hθ₀, sub_self]

/-- **Fisher information identity**: the covariance matrix of the score `∇ log p(y | θ₀)` under
`expFamMeasure ν T θ₀` equals `expFamCovMatrix ν T θ₀`. -/
theorem covMatrix_gradient_expFamLogLik_eq {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) :
    TauCeti.covMatrix ((expFamMeasure ν T θ₀).map (fun y ↦ gradient (expFamLogLik ν T y) θ₀)) =
      expFamCovMatrix ν T θ₀ := by
  have _ := isProbabilityMeasure_expFamMeasure (interior_subset hθ₀)
  set P₀ := expFamMeasure ν T θ₀
  set m₀ := expFamMean ν T θ₀
  have hscore_eq : (fun y ↦ gradient (expFamLogLik ν T y) θ₀) = fun y ↦ T y - m₀ :=
    funext fun y ↦ gradient_expFamLogLik_eq hT y hθ₀
  have hmeas_s : Measurable (fun y ↦ T y - m₀) := hT.sub measurable_const
  have hint_coord (k : ι) : Integrable (fun y ↦ T y k) P₀ := by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (integrable_stat_expFamMeasure hT hθ₀)
  ext i j
  rw [hscore_eq, TauCeti.covMatrix_apply, expFamCovMatrix_eq_tauCeti_covMatrix hT hθ₀,
    TauCeti.covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hmeas_s.aemeasurable,
    covariance_map_fun (by fun_prop) (by fun_prop) hT.aemeasurable]
  simpa only [PiLp.sub_apply] using
    (covariance_sub_const_left (hint_coord i) (m₀ i)).trans
      (covariance_sub_const_right (hint_coord j) (m₀ j))

/-- **Identifiability–Positive-Definiteness bridge**: if `expFamMeasure ν T` is identifiable around
`θ₀` on an open set `S ⊆ interior (expFamNatDomain ν T)`, then `(expFamCovMatrix ν T θ₀).PosDef`.
-/
theorem posDef_expFamCovMatrix_of_identifiable {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {S : Set (EuclideanSpace ℝ ι)}
    {θ₀ : EuclideanSpace ℝ ι} (hS_open : IsOpen S) (hθ₀ : θ₀ ∈ S)
    (hS_sub : S ⊆ interior (expFamNatDomain ν T))
    (hident : ∀ θ ∈ S, θ ≠ θ₀ → expFamMeasure ν T θ ≠ expFamMeasure ν T θ₀) :
    (expFamCovMatrix ν T θ₀).PosDef := by
  classical
  have hmin : IsMinimalExpFamily ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T)
      ((expFamCoordEquiv ι) '' S) := by
    rw [isMinimalExpFamily_iff]
    rintro η ⟨θ, hθ, rfl⟩ y ⟨c, hae⟩
    by_contra hy
    let v : EuclideanSpace ℝ ι := (expFamCoordEquiv ι).symm y
    have hv_ne : v ≠ 0 := fun hv ↦ hy (by
      simpa [v, hv] using ((expFamCoordEquiv ι).apply_symm_apply y).symm)
    have hae_P : ∀ᵐ x ∂expFamMeasure ν T θ, ⟪v, T x⟫_ℝ = c := by
      have hae' : ∀ᵐ x ∂expFamMeasure ν T θ,
          ∑ j : Fin (Fintype.card ι), y j * expFamFinStat T x j = c := by
        simpa only [← expFamMeasure_def] using hae
      filter_upwards [hae'] with x hx
      rw [inner_eq_sum_expFamFinStat]
      simpa only [v, ContinuousLinearEquiv.apply_symm_apply] using hx
    have hν_ac : ν ≪ expFamMeasure ν T θ := by
      rw [expFamMeasure_eq_tilted (interior_subset (hS_sub hθ))]
      exact absolutelyContinuous_tilted
        (integrable_exp_inner_of_mem_expFamNatDomain (interior_subset (hS_sub hθ)))
    have hae_ν : ∀ᵐ x ∂ν, ⟪v, T x⟫_ℝ = c := hν_ac hae_P
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (hS_open.mem_nhds hθ₀)
    let t : ℝ := r / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hr_pos (by positivity)
    have hθ1_mem : θ₀ + t • v ∈ S := hr_ball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le,
        show t * ‖v‖ = r / 2 by dsimp [t]; field_simp [(norm_ne_zero_iff.mpr hv_ne)]]
      exact half_lt_self hr_pos
    have hθ1_ne : θ₀ + t • v ≠ θ₀ := by
      intro h; exact ht_pos.ne' (smul_eq_zero.mp (add_eq_left.mp h) |>.resolve_right hv_ne)
    have _ := isProbabilityMeasure_expFamMeasure (interior_subset (hS_sub hθ₀))
    have hP_eq : expFamMeasure ν T (θ₀ + t • v) = expFamMeasure ν T θ₀ := by
      have hcongr : (fun x ↦ ⟪θ₀ + t • v, T x⟫_ℝ) =ᵐ[ν] fun x ↦ ⟪θ₀, T x⟫_ℝ + t * c := by
        filter_upwards [hae_ν] with x hx
        rw [inner_add_left, real_inner_smul_left, hx]
      rw [expFamMeasure_eq_tilted (interior_subset (hS_sub hθ1_mem)),
        tilted_congr hcongr,
        show (fun x ↦ ⟪θ₀, T x⟫_ℝ + t * c) = (fun x ↦ ⟪θ₀, T x⟫_ℝ) + fun _ ↦ t * c from rfl,
        ← tilted_tilted
          (integrable_exp_inner_of_mem_expFamNatDomain (interior_subset (hS_sub hθ₀)))
          (fun _ ↦ t * c),
        ← expFamMeasure_eq_tilted (interior_subset (hS_sub hθ₀)), tilted_const]
    exact hident (θ₀ + t • v) hθ1_mem hθ1_ne hP_eq
  have hpsd := posSemidef_expFamCovMatrix hT (hS_sub hθ₀)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
  let y : Fin (Fintype.card ι) → ℝ := fun j ↦ x ((Fintype.equivFin ι).symm j)
  have hy : y ≠ 0 := fun h ↦ hx (funext fun i ↦ by
    simpa [y] using congrFun h (Fintype.equivFin ι i))
  rw [dotProduct_mulVec_expFamCovMatrix_eq]
  exact ProbabilityTheory.posDef_expFamilyCovMatrix_of_minimal measurable_const
    (fun _ ↦ zero_le_one) (measurable_expFamFinStat hT) (isOpen_coordImage hS_open)
    (coordImage_subset_natDomain hS_sub) hmin (Set.mem_image_of_mem _ hθ₀) hy

private lemma isMinimalExpFamily_of_posDef {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) (hI₀ : (expFamCovMatrix ν T θ₀).PosDef) :
    IsMinimalExpFamily ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T)
      ((expFamCoordEquiv ι) '' interior (expFamNatDomain ν T)) := by
  rw [isMinimalExpFamily_iff]
  rintro η ⟨θ, hθ, rfl⟩ y ⟨c, hae⟩
  by_contra hy
  have _ := isProbabilityMeasure_expFamMeasure (interior_subset hθ₀)
  have hac : expFamMeasure ν T θ₀ ≪ expFamMeasure ν T θ :=
    absolutelyContinuous_expFamMeasure (interior_subset hθ₀) (interior_subset hθ)
  have hae' : ∀ᵐ x ∂expFamMeasure ν T θ,
      ∑ j : Fin (Fintype.card ι), y j * expFamFinStat T x j = c := by
    rw [expFamMeasure_def]
    exact hae
  have hae₀ : ∀ᵐ x ∂expFamMeasure ν T θ₀,
      ∑ j : Fin (Fintype.card ι), y j * expFamFinStat T x j = c := hac hae'
  have hcoord : ∀ j : Fin (Fintype.card ι),
      Integrable (fun x ↦ expFamFinStat T x j) (expFamMeasure ν T θ₀) := fun j ↦ by
    simpa only [← expFamMeasure_def] using
      ProbabilityTheory.integrable_coord_expFamilyMeasure (μ := ν) (a := fun _ ↦ (1 : ℝ))
        measurable_const (fun _ ↦ zero_le_one) (measurable_expFamFinStat hT)
        (isOpen_coordImage isOpen_interior) (coordImage_subset_natDomain Subset.rfl)
        (Set.mem_image_of_mem _ hθ₀) j
  have hc_eq : c = ∑ j : Fin (Fintype.card ι), y j *
      expFamilyMeanParam ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ₀) j := by
    have hint_sum := integral_finsetSum Finset.univ fun j _ ↦ (hcoord j).const_mul (y j)
    have hint_c := integral_congr_ae hae₀
    rw [integral_const, probReal_univ, one_smul] at hint_c
    rw [← hint_c, hint_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, expFamilyMeanParam_apply, ← expFamMeasure_def]
  have hdot0 : ∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
      y i * expFamilyCovMatrix ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T)
        (expFamCoordEquiv ι θ₀) i j * y j = 0 := by
    rw [ProbabilityTheory.dotProduct_mulVec_expFamilyCovMatrix measurable_const
      (fun _ ↦ zero_le_one) (measurable_expFamFinStat hT)
      (isOpen_coordImage isOpen_interior) (coordImage_subset_natDomain Subset.rfl)
      (Set.mem_image_of_mem _ hθ₀) y, ← expFamMeasure_def]
    refine integral_eq_zero_of_ae (hae₀.mono fun x hx ↦ ?_)
    have hsub : ∑ j : Fin (Fintype.card ι), y j * (expFamFinStat T x j -
        expFamilyMeanParam ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T)
          (expFamCoordEquiv ι θ₀) j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hx, ← hc_eq, sub_self]
    dsimp only [Pi.zero_apply]
    rw [hsub, zero_pow two_ne_zero]
  let x₀ : ι → ℝ := fun i ↦ y (Fintype.equivFin ι i)
  have hx₀ : x₀ ≠ 0 := fun h ↦ hy (funext fun j ↦ by
    simpa [x₀] using congrFun h ((Fintype.equivFin ι).symm j))
  have hpos := hI₀.dotProduct_mulVec_pos hx₀
  rw [dotProduct_mulVec_expFamCovMatrix_eq] at hpos
  have heq : ∑ p : Fin (Fintype.card ι), ∑ q : Fin (Fintype.card ι),
      x₀ ((Fintype.equivFin ι).symm p) *
        expFamilyCovMatrix ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T)
          (expFamCoordEquiv ι θ₀) p q *
        x₀ ((Fintype.equivFin ι).symm q) =
      ∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
        y i * expFamilyCovMatrix ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T)
          (expFamCoordEquiv ι θ₀) i j * y j := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp [x₀]
  linarith

/-- In a natural exponential family, positive definiteness of `expFamCovMatrix ν T` at one
interior point `θ₀` propagates to **every** interior point `θ ∈ interior (expFamNatDomain ν T)`.
-/
theorem posDef_expFamCovMatrix_of_posDef {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ θ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) (hθ : θ ∈ interior (expFamNatDomain ν T))
    (hI₀ : (expFamCovMatrix ν T θ₀).PosDef) :
    (expFamCovMatrix ν T θ).PosDef := by
  classical
  have hmin := isMinimalExpFamily_of_posDef hT hθ₀ hI₀
  have hpsd := posSemidef_expFamCovMatrix hT hθ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
  let y : Fin (Fintype.card ι) → ℝ := fun j ↦ x ((Fintype.equivFin ι).symm j)
  have hy : y ≠ 0 := fun h ↦ hx (funext fun i ↦ by
    simpa [y] using congrFun h (Fintype.equivFin ι i))
  rw [dotProduct_mulVec_expFamCovMatrix_eq]
  exact ProbabilityTheory.posDef_expFamilyCovMatrix_of_minimal measurable_const
    (fun _ ↦ zero_le_one) (measurable_expFamFinStat hT) (isOpen_coordImage isOpen_interior)
    (coordImage_subset_natDomain Subset.rfl) hmin (Set.mem_image_of_mem _ hθ) hy

/-- **Condition 5 interchange** in natural exponential families: differentiation and integration
of `expFamLogLik ν T y θ'` commute under `expFamMeasure ν T θ₀`. -/
theorem hasGradientAt_integral_expFamLogLik {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ θ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    HasGradientAt (fun θ' ↦ ∫ y, expFamLogLik ν T y θ' ∂(expFamMeasure ν T θ₀))
      (∫ y, gradient (expFamLogLik ν T y) θ ∂(expFamMeasure ν T θ₀)) θ := by
  have _ := isProbabilityMeasure_expFamMeasure (interior_subset hθ₀)
  have hint_T := integrable_stat_expFamMeasure hT hθ₀
  have hev : (fun θ' ↦ ∫ y, expFamLogLik ν T y θ' ∂(expFamMeasure ν T θ₀)) =ᶠ[𝓝 θ]
      fun θ' ↦ ⟪θ', expFamMean ν T θ₀⟫_ℝ - expFamCumulant ν T θ' := by
    filter_upwards [isOpen_interior.mem_nhds hθ] with θ' hθ'
    have h_eq : (fun y ↦ expFamLogLik ν T y θ') =
        fun y ↦ ⟪θ', T y⟫_ℝ - expFamCumulant ν T θ' :=
      funext (expFamLogLik_eq_inner_sub_cumulant (interior_subset hθ'))
    have h_in : Integrable (fun y ↦ ⟪θ', T y⟫_ℝ) (expFamMeasure ν T θ₀) :=
      (innerSL ℝ θ').integrable_comp hint_T
    rw [h_eq, integral_sub h_in (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_inner hint_T, ← expFamMean_eq_integral hT hθ₀]
  have hgrad_int : ∫ y, gradient (expFamLogLik ν T y) θ ∂(expFamMeasure ν T θ₀) =
      expFamMean ν T θ₀ - expFamMean ν T θ := by
    simp_rw [gradient_expFamLogLik_eq hT _ hθ]
    rw [integral_sub hint_T (integrable_const _), integral_const, probReal_univ, one_smul,
      ← expFamMean_eq_integral hT hθ₀]
  rw [hgrad_int]
  have hin : HasFDerivAt (fun θ' ↦ ⟪θ', expFamMean ν T θ₀⟫_ℝ)
      (innerSL ℝ (expFamMean ν T θ₀)) θ := by
    rw [show (fun θ' : EuclideanSpace ℝ ι ↦ ⟪θ', expFamMean ν T θ₀⟫_ℝ) =
        innerSL ℝ (expFamMean ν T θ₀) by ext θ'; rw [innerSL_apply_apply, real_inner_comm]]
    exact (innerSL ℝ (expFamMean ν T θ₀)).hasFDerivAt
  refine (hasGradientAt_iff_hasFDerivAt.mpr
    ((hin.sub (hasGradientAt_expFamCumulant hT hθ).hasFDerivAt).congr_fderiv
      ?_)).congr_of_eventuallyEq hev
  ext v; simp

/-- **Compact well-separatedness** of `-∇ D_KL(P_{θ₀} ‖ P_θ)` on identifiable compact
subsets `Θ₀ ⊆ interior (expFamNatDomain ν T)` (Eq. L2154). -/
theorem wellSeparated_gradient_klDiv_expFamMeasure_of_compact {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {Θ₀ : Set (EuclideanSpace ℝ ι)}
    {θ₀ : EuclideanSpace ℝ ι} (hΘ₀_compact : IsCompact Θ₀) (hθ₀ : θ₀ ∈ Θ₀)
    (hΘ₀_sub : Θ₀ ⊆ interior (expFamNatDomain ν T))
    (hident : ∀ θ ∈ Θ₀, θ ≠ θ₀ → expFamMeasure ν T θ ≠ expFamMeasure ν T θ₀) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Θ₀, ε ≤ ‖θ - θ₀‖ →
      δ ≤ ‖-gradient (fun τ ↦
        (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal) θ‖ := by
  have _ : CompactSpace Θ₀ := isCompact_iff_compactSpace.mp hΘ₀_compact
  let Ψ : Θ₀ → EuclideanSpace ℝ ι := fun θ ↦ expFamMean ν T θ₀ - expFamMean ν T θ.1
  have hΨ_cont : Continuous Ψ :=
    continuous_const.sub
      ((continuousOn_expFamMean hT).comp_continuous continuous_subtype_val fun θ ↦ hΘ₀_sub θ.2)
  have hΨ_zero : Ψ ⟨θ₀, hθ₀⟩ = 0 := sub_self _
  have hΨ_uniq : ∀ θ : Θ₀, θ ≠ ⟨θ₀, hθ₀⟩ → Ψ θ ≠ 0 := by
    intro θ hne h0
    have hθ_ne : θ.1 ≠ θ₀ := fun h ↦ hne (Subtype.ext h)
    have hm : expFamMean ν T θ.1 = expFamMean ν T θ₀ := (sub_eq_zero.mp h0).symm
    have hsymm := toReal_klDiv_expFamMeasure_add_symm hT (hΘ₀_sub hθ₀) (hΘ₀_sub θ.2)
    rw [hm, sub_self, inner_zero_right] at hsymm
    have hkl0 : (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ.1)).toReal = 0 := by
      linarith [ENNReal.toReal_nonneg
          (a := klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ.1)),
        ENNReal.toReal_nonneg
          (a := klDiv (expFamMeasure ν T θ.1) (expFamMeasure ν T θ₀))]
    have hne_top := klDiv_expFamMeasure_ne_top hT (hΘ₀_sub hθ₀) (interior_subset (hΘ₀_sub θ.2))
    have hkl : klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ.1) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hkl0 |>.resolve_right hne_top
    have _ := isProbabilityMeasure_expFamMeasure (interior_subset (hΘ₀_sub hθ₀))
    have _ := isProbabilityMeasure_expFamMeasure (interior_subset (hΘ₀_sub θ.2))
    exact hident θ.1 θ.2 hθ_ne (klDiv_eq_zero_iff.mp hkl).symm
  have hid := hasIdentifiableZero_of_compact hΨ_cont hΨ_zero hΨ_uniq
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := (hasIdentifiableZero_iff.mp hid).2 ε hε
  refine ⟨δ, hδ_pos, fun θ hθ hdist ↦ ?_⟩
  have hgrad := (hasGradientAt_toReal_klDiv_expFamMeasure hT (hΘ₀_sub hθ₀) (hΘ₀_sub hθ)).gradient
  rw [hgrad, neg_sub]
  exact hδ ⟨θ, hθ⟩ (by simpa [Subtype.dist_eq, dist_eq_norm] using hdist)

/-- Strict convexity of `expFamCumulant ν T` on `interior (expFamNatDomain ν T)` whenever
`expFamCovMatrix ν T` is positive definite at an interior point, derived from
`ProbabilityTheory.strictConvexOn_logPartition`. -/
theorem strictConvexOn_expFamCumulant_interior {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) (hI₀ : (expFamCovMatrix ν T θ₀).PosDef) :
    StrictConvexOn ℝ (interior (expFamNatDomain ν T)) (expFamCumulant ν T) := by
  have hS_conv : Convex ℝ (interior (expFamNatDomain ν T)) :=
    (convex_expFamNatDomain ν T hT).interior
  have hsc := ProbabilityTheory.strictConvexOn_logPartition (μ := ν) (a := fun _ ↦ (1 : ℝ))
    measurable_const (fun _ ↦ zero_le_one) (measurable_expFamFinStat hT)
    (isOpen_coordImage isOpen_interior)
    (hS_conv.linear_image (expFamCoordEquiv ι).toLinearMap)
    (coordImage_subset_natDomain Subset.rfl) (isMinimalExpFamily_of_posDef hT hθ₀ hI₀)
  refine ⟨hS_conv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hsc.2 (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
    ((expFamCoordEquiv ι).injective.ne hxy) ha hb hab
  simpa only [expFamCumulant_eq_logPartition, map_add, map_smul] using hlt

/-- Strict convexity of `θ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ)).toReal` on
`interior (expFamNatDomain ν T)` under positive definiteness of `expFamCovMatrix ν T θ₀`. -/
theorem strictConvexOn_toReal_klDiv_expFamMeasure {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) (hI₀ : (expFamCovMatrix ν T θ₀).PosDef) :
    StrictConvexOn ℝ (interior (expFamNatDomain ν T))
      (fun θ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ)).toReal) := by
  have hS_conv : Convex ℝ (interior (expFamNatDomain ν T)) :=
    (convex_expFamNatDomain ν T hT).interior
  have hcum := strictConvexOn_expFamCumulant_interior hT hθ₀ hI₀
  refine ⟨hS_conv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hxy_mem : a • x + b • y ∈ interior (expFamNatDomain ν T) := hS_conv hx hy ha.le hb.le hab
  dsimp only
  rw [toReal_klDiv_expFamMeasure_eq_cumulant hT hθ₀ (interior_subset hx),
    toReal_klDiv_expFamMeasure_eq_cumulant hT hθ₀ (interior_subset hy),
    toReal_klDiv_expFamMeasure_eq_cumulant hT hθ₀ (interior_subset hxy_mem)]
  have hcum_lt := hcum.2 hx hy hxy ha hb hab
  have hlin : ⟪a • x + b • y - θ₀, expFamMean ν T θ₀⟫_ℝ =
      a * ⟪x - θ₀, expFamMean ν T θ₀⟫_ℝ + b * ⟪y - θ₀, expFamMean ν T θ₀⟫_ℝ := by
    rw [show a • x + b • y - θ₀ = a • (x - θ₀) + b • (y - θ₀) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul],
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hconst : a * expFamCumulant ν T θ₀ + b * expFamCumulant ν T θ₀ =
      expFamCumulant ν T θ₀ := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at hcum_lt ⊢; linarith

end KLAndFisher

/-! ### 2. Proposition `prop4` in Natural Exponential Families (L2044–2136) -/

section BlockDefinitions

/-- Extracts the `k`-th block coordinates of `θ : EuclideanSpace ℝ ι` indexed by
`{a : ι // block a = k}`. -/
def blockSplit {ι J : Type*} (block : ι → J) (θ : EuclideanSpace ℝ ι) (k : J) :
    EuclideanSpace ℝ {a : ι // block a = k} :=
  WithLp.toLp 2 fun a ↦ θ a.1

/-- Unfolding lemma for `blockSplit`. -/
theorem blockSplit_def {ι J : Type*} (block : ι → J) (θ : EuclideanSpace ℝ ι) (k : J) :
    blockSplit block θ k = WithLp.toLp 2 fun a ↦ θ a.1 := by rfl

/-- Coordinate evaluation of `blockSplit`. -/
@[simp]
theorem blockSplit_apply {ι J : Type*} (block : ι → J) (θ : EuclideanSpace ℝ ι) (k : J)
    (a : {x : ι // block x = k}) : blockSplit block θ k a = θ a.1 := by rfl

/-- Reassembles block components `(k : J) → EuclideanSpace ℝ {a : ι // block a = k}` into
`EuclideanSpace ℝ ι`. -/
def blockJoin {ι J : Type*} (block : ι → J)
    (θ : (k : J) → EuclideanSpace ℝ {a : ι // block a = k}) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun a ↦ θ (block a) ⟨a, rfl⟩

/-- Unfolding lemma for `blockJoin`. -/
theorem blockJoin_def {ι J : Type*} (block : ι → J)
    (θ : (k : J) → EuclideanSpace ℝ {a : ι // block a = k}) :
    blockJoin block θ = WithLp.toLp 2 fun a ↦ θ (block a) ⟨a, rfl⟩ := by rfl

/-- Coordinate evaluation of `blockJoin`. -/
@[simp]
theorem blockJoin_apply {ι J : Type*} (block : ι → J)
    (θ : (k : J) → EuclideanSpace ℝ {a : ι // block a = k}) (a : ι) :
    blockJoin block θ a = θ (block a) ⟨a, rfl⟩ := by rfl

/-- `blockJoin` is left inverse to `blockSplit`. -/
@[simp]
theorem blockJoin_blockSplit {ι J : Type*} (block : ι → J) (θ : EuclideanSpace ℝ ι) :
    blockJoin block (blockSplit block θ) = θ := by ext a; rfl

/-- `blockSplit` is left inverse to `blockJoin`. -/
@[simp]
theorem blockSplit_blockJoin {ι J : Type*} (block : ι → J)
    (θ : (k : J) → EuclideanSpace ℝ {a : ι // block a = k}) :
    blockSplit block (blockJoin block θ) = θ := by
  funext k; ext ⟨a, ha⟩; subst ha; rfl

/-- Coordinate set of block `k : J`. -/
def blockSet {ι J : Type*} (block : ι → J) (k : J) : Set ι := {a | block a = k}

/-- Membership characterization of `blockSet`. -/
@[simp]
theorem mem_blockSet_iff {ι J : Type*} (block : ι → J) (k : J) (a : ι) :
    a ∈ blockSet block k ↔ block a = k := Iff.rfl

/-- Diagonal block submatrix `Cov^k_θ[T]` of `expFamCovMatrix ν T θ` on `{a : ι // block a = k}`
(L2044). -/
noncomputable def expFamBlockCovMatrix {ι J 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]
    (block : ι → J) (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι) (k : J)
    (θ : EuclideanSpace ℝ ι) : Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ :=
  (expFamCovMatrix ν T θ).submatrix Subtype.val Subtype.val

/-- Unfolding lemma for `expFamBlockCovMatrix`. -/
theorem expFamBlockCovMatrix_def {ι J 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]
    (block : ι → J) (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι) (k : J)
    (θ : EuclideanSpace ℝ ι) :
    expFamBlockCovMatrix block ν T k θ =
      (expFamCovMatrix ν T θ).submatrix Subtype.val Subtype.val := by rfl

/-- Entrywise evaluation of `expFamBlockCovMatrix`. -/
@[simp]
theorem expFamBlockCovMatrix_apply {ι J 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]
    (block : ι → J) (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι) (k : J)
    (θ : EuclideanSpace ℝ ι) (a b : {x : ι // block x = k}) :
    expFamBlockCovMatrix block ν T k θ a b = expFamCovMatrix ν T θ a.1 b.1 := by rfl

/-- Log-joint Hessian block `H_{L_y}^{θ_k}(θ) = -n Cov^k_θ[T] + H_π^{θ_k}(θ)` (L2060). -/
noncomputable def expFamBlockJointHess {ι J 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]
    (block : ι → J) (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (n : ℕ) (k : J) (θ : EuclideanSpace ℝ ι) :
    Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ :=
  -(n : ℝ) • expFamBlockCovMatrix block ν T k θ + priorHess k θ

/-- Unfolding lemma for `expFamBlockJointHess`. -/
theorem expFamBlockJointHess_def {ι J 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]
    (block : ι → J) (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (n : ℕ) (k : J) (θ : EuclideanSpace ℝ ι) :
    expFamBlockJointHess block ν T priorHess n k θ =
      -(n : ℝ) • expFamBlockCovMatrix block ν T k θ + priorHess k θ := by rfl

/-- Entrywise evaluation of `expFamBlockJointHess`. -/
@[simp]
theorem expFamBlockJointHess_apply {ι J 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]
    (block : ι → J) (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (n : ℕ) (k : J) (θ : EuclideanSpace ℝ ι) (a b : {x : ι // block x = k}) :
    expFamBlockJointHess block ν T priorHess n k θ a b =
      -(n : ℝ) * expFamBlockCovMatrix block ν T k θ a b + priorHess k θ a b := by rfl

end BlockDefinitions

end Papers.arxiv_2507_17697
