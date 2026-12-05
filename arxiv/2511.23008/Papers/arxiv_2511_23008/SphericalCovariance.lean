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

public import Papers.arxiv_2511_23008.SphericalIsotropic
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Theorem 2.1 Mean-Square Convergence and Covariance Expansions

This module completes the formalization of Section 2.2 of Caponera, Ferreira, and Porcu,
*Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures*:
$L^2(\Omega; L^2(\mathbb{S}^d; \mathcal{H}))$ convergence and uniform pointwise mean-square
convergence of spherical harmonic partial sums (Theorem 2.1, Eq. (3)), the spherical harmonic and
Gegenbauer series expansions of the isotropic covariance kernel $R(x, y)$ (Eqs. (5) and (6)),
and the operator representation $\mathcal{B} = \sum_{l=0}^\infty b_l P_l$ on
$L^2(\mathbb{S}^d; \mathcal{H})$ (Eq. (8)).

## Main declarations

* `Papers.«arxiv-2511.23008».hasSum_isotropicSchoenbergOp_trace`: Parseval trace identity
  $\sum_{l=0}^\infty h(l)\,\mathrm{tr}(b_l)
    = \mathbb{E}\|Z\|_{L^2(\mathbb{S}^d; \mathcal{H})}^2$.
* `Papers.«arxiv-2511.23008».tendsto_integral_norm_sub_harmonicPartialSum_sq`: Theorem 2.1
  $L^2(\Omega; L^2(\mathbb{S}^d; \mathcal{H}))$ convergence.
* `Papers.«arxiv-2511.23008».tendsto_iSup_integral_norm_sub_harmonicPartialSum_sq`: Theorem 2.1
  (Eq. (3)) uniform pointwise mean-square convergence.
* `Papers.«arxiv-2511.23008».crossCovOp_eq_tsum_sphericalHarmonic`: Eq. (5) spherical harmonic
  covariance expansion.
* `Papers.«arxiv-2511.23008».crossCovOp_eq_tsum_gegenbauer`: Eq. (6) Gegenbauer covariance
  expansion.
* `Papers.«arxiv-2511.23008».centeredCovarianceOperator_map_fieldPathLp_eq_schoenbergCovOp`:
  Eq. (8) covariance operator representation $\mathcal{B} = \sum_{l=0}^\infty b_l P_l$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Metric Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2511_23008

local notation "𝕊" d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "σₛ" d:arg =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

section IsotropicCovarianceExpansions

local instance instIsFiniteMeasureUniformSphereCov (d : ℕ) : IsFiniteMeasure (σₛ d) :=
  TauCeti.Probability.isFiniteMeasure_uniformSphereMeasure

local instance instSFiniteUniformSphereCov (d : ℕ) : SFinite (σₛ d) :=
  inferInstanceAs (SFinite (TauCeti.Probability.uniformSphereMeasure _))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma countable_of_hilbertBasis {ι : Type*} [TopologicalSpace.SeparableSpace H]
    (b : HilbertBasis ι ℝ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (b i) (2⁻¹ : ℝ)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have hsq : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℝ, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    norm_num
  nlinarith [dist_nonneg (x := b i) (y := b j)]

private lemma norm_sub_sum_sphereProj_sq (d L : ℕ) (f : Lp H 2 (σₛ d)) :
    ‖f - ∑ l ∈ Finset.range L, sphereProj d l f‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ l ∈ Finset.range L, ‖sphereProj d l f‖ ^ 2 := by
  let S : Lp H 2 (σₛ d) := ∑ l ∈ Finset.range L, sphereProj d l f
  change ‖f - S‖ ^ 2 = ‖f‖ ^ 2 - ∑ l ∈ Finset.range L, ‖sphereProj d l f‖ ^ 2
  have horth : ∀ l ∈ Finset.range L, ⟪sphereProj d l f, f - S⟫ = 0 := by
    intro l hl
    dsimp only [S]
    rw [inner_sub_right, inner_sphereProj_self_eq_norm_sq, inner_sum,
      Finset.sum_eq_single l (fun k _ hkl ↦ inner_sphereProj_eq_zero_of_ne d hkl.symm _ _)
        (fun h ↦ (h hl).elim),
      real_inner_self_eq_norm_sq, sub_self]
  have hsum_sq : ‖S‖ ^ 2 = ∑ l ∈ Finset.range L, ‖sphereProj d l f‖ ^ 2 := by
    dsimp only [S]
    exact TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
      (fun _ _ _ _ hne ↦ inner_sphereProj_eq_zero_of_ne d hne f f)
  have horth_sum : ⟪S, f - S⟫ = 0 := by
    dsimp only [S]
    rw [sum_inner]; exact Finset.sum_eq_zero horth
  have hpyth := norm_add_sq_real S (f - S)
  rw [add_sub_cancel S f, horth_sum, hsum_sq, mul_zero, add_zero] at hpyth
  exact eq_sub_of_add_eq' hpyth.symm

/-- Parseval trace identity:
$\sum_{l=0}^\infty h(l)\,\mathrm{tr}(b_l)
  = \mathbb{E}\|Z\|_{L^2(\mathbb{S}^d; \mathcal{H})}^2$. -/
theorem hasSum_isotropicSchoenbergOp_trace [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) :
    HasSum (fun l : ℕ ↦
        (sphericalHarmonicDim d l : ℝ) * (isotropicSchoenbergOp P hd Z l).operatorTrace)
      (∫ ω, ‖fieldPathLp d Z ω‖ ^ 2 ∂P) := by
  have hb := isSchoenbergOperatorSeq_isotropicSchoenbergOp hd hZ
  have hmeas_sp (l : ℕ) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (‖sphereProj d l (fieldPathLp d Z ω)‖ ^ 2)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (integrable_norm_sq_sphereProj_fieldPathLp hZ l).aestronglyMeasurable.aemeasurable
  have hpt (ω : Ω) :
      (∑' l : ℕ, ENNReal.ofReal (‖sphereProj d l (fieldPathLp d Z ω)‖ ^ 2)) =
        ENNReal.ofReal (‖fieldPathLp d Z ω‖ ^ 2) := by
    have hp := hasSum_norm_sphereProj_sq d (fieldPathLp d Z ω)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hp.summable, hp.tsum_eq]
  have henn :
      (∑' l : ℕ, ENNReal.ofReal ((sphericalHarmonicDim d l : ℝ) *
        (isotropicSchoenbergOp P hd Z l).operatorTrace)) =
        ENNReal.ofReal (∫ ω, ‖fieldPathLp d Z ω‖ ^ 2 ∂P) := by
    have h1 (l : ℕ) :
        ENNReal.ofReal ((sphericalHarmonicDim d l : ℝ) *
          (isotropicSchoenbergOp P hd Z l).operatorTrace) =
          ∫⁻ ω, ENNReal.ofReal (‖sphereProj d l (fieldPathLp d Z ω)‖ ^ 2) ∂P := by
      rw [← integral_norm_sq_sphereProj_fieldPathLp hd hZ l,
        ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_sphereProj_fieldPathLp hZ l)
          (ae_of_all _ fun _ ↦ sq_nonneg _)]
    rw [tsum_congr h1, ← lintegral_tsum hmeas_sp]
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((memLp_fieldPathLp hZ).integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun l ↦ mul_nonneg (Nat.cast_nonneg _) (operatorTrace_nonneg_of_isPositive (hb.isPositive l)))
    hb.summable_dim_mul_trace] at henn
  have htsum_eq := (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun l ↦ mul_nonneg (Nat.cast_nonneg _)
      (operatorTrace_nonneg_of_isPositive (hb.isPositive l)))
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp henn
  exact htsum_eq ▸ hb.summable_dim_mul_trace.hasSum

/-- **Theorem 2.1 ($L^2(\Omega; L^2(\mathbb{S}^d; \mathcal{H}))$ convergence)**:
$\mathbb{E}\left\|Z - \sum_{l=0}^L \sum_{m=1}^{h(l)} a_{l,m} \mathcal{Y}_{l,m}
  \right\|_{L^2(\mathbb{S}^d; \mathcal{H})}^2 \to 0$ as $L \to \infty$. -/
theorem tendsto_integral_norm_sub_harmonicPartialSum_sq [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) :
    Tendsto (fun L : ℕ ↦ ∫ ω, ‖fieldPathLp d Z ω - ∑ l ∈ Finset.range L, ∑ m,
        pureTensorLp d (sphericalHarmonicBasisFun d l m) (harmonicCoeff d Z l m ω)‖ ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hsplit := (hasSum_isotropicSchoenbergOp_trace hd hZ).tendsto_sum_nat
  have hsub (L : ℕ) :
      (∫ ω, ‖fieldPathLp d Z ω - ∑ l ∈ Finset.range L, ∑ m,
          pureTensorLp d (sphericalHarmonicBasisFun d l m) (harmonicCoeff d Z l m ω)‖ ^ 2 ∂P) =
        (∫ ω, ‖fieldPathLp d Z ω‖ ^ 2 ∂P) -
          ∑ l ∈ Finset.range L, (sphericalHarmonicDim d l : ℝ) *
            (isotropicSchoenbergOp P hd Z l).operatorTrace := by
    have hae : (fun ω ↦ ‖fieldPathLp d Z ω - ∑ l ∈ Finset.range L, ∑ m,
          pureTensorLp d (sphericalHarmonicBasisFun d l m) (harmonicCoeff d Z l m ω)‖ ^ 2) =ᵐ[P]
        fun ω ↦ ‖fieldPathLp d Z ω‖ ^ 2 -
          ∑ l ∈ Finset.range L, ‖sphereProj d l (fieldPathLp d Z ω)‖ ^ 2 := by
      filter_upwards [ae_memLp_Z hZ] with ω hω
      have hP (l : ℕ) : sphereProj d l (fieldPathLp d Z ω) =
          ∑ m, pureTensorLp d (sphericalHarmonicBasisFun d l m) (harmonicCoeff d Z l m ω) := by
        rw [sphereProj_def (H := H) d l]
        simp only [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr (M := Lp H 2 (σₛ d)) rfl fun m _ ↦ ?_
        rw [modeProj_def, comp_apply, fieldPathLp_of_memLp d Z hω,
          harmonicEvalFunctional_apply, harmonicCoeff_apply]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [hω.coeFn_toLp] with x hx; rw [hx]
      simp_rw [← hP]
      exact norm_sub_sum_sphereProj_sq d L (fieldPathLp d Z ω)
    rw [integral_congr_ae hae,
      integral_sub ((memLp_fieldPathLp hZ).integrable_norm_pow two_ne_zero)
        (integrable_finsetSum _ fun l _ ↦ integrable_norm_sq_sphereProj_fieldPathLp hZ l),
      integral_finsetSum _ fun l _ ↦ integrable_norm_sq_sphereProj_fieldPathLp hZ l]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ integral_norm_sq_sphereProj_fieldPathLp hd hZ l
  simp_rw [hsub]
  have h0 := (tendsto_const_nhds (x := ∫ ω, ‖fieldPathLp d Z ω‖ ^ 2 ∂P)).sub hsplit
  rwa [sub_self] at h0

private lemma integral_inner_harmonicCoeff_tsum
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → H} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hT_tc : crossCovOp P X Y ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    (∫ ω, ⟪X ω, Y ω⟫ ∂P) = (crossCovOp P X Y).operatorTrace := by
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℝ H
  have : Countable ι := countable_of_hilbertBasis e
  have hpars (ω : Ω) : HasSum (fun k ↦ ⟪X ω, e k⟫ * ⟪Y ω, e k⟫) ⟪X ω, Y ω⟫ := by
    refine ((e.hasSum_repr (Y ω)).mapL (innerSL ℝ (X ω))).congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [innerSL_apply_apply, HilbertBasis.repr_apply_apply, inner_smul_right,
      real_inner_comm (e k) (Y ω), mul_comm]
  have hsumm_norm : Summable (fun k ↦ ∫ ω, ‖⟪X ω, e k⟫ * ⟪Y ω, e k⟫‖ ∂P) := by
    refine summable_of_sum_le (c := ∫ ω, ‖X ω‖ ^ 2 ∂P + ∫ ω, ‖Y ω‖ ^ 2 ∂P)
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun F ↦ ?_
    rw [← integral_finsetSum F fun k _ ↦
      ((hX.inner_const (e k)).integrable_mul (hY.inner_const (e k))).norm]
    refine (integral_mono
      (integrable_finsetSum F fun k _ ↦
        ((hX.inner_const (e k)).integrable_mul (hY.inner_const (e k))).norm)
      ((hX.integrable_norm_pow two_ne_zero).add (hY.integrable_norm_pow two_ne_zero))
      fun ω ↦ ?_).trans_eq
        (integral_add (hX.integrable_norm_pow two_ne_zero) (hY.integrable_norm_pow two_ne_zero))
    dsimp only [Pi.add_apply]
    have hsum_le {v : H} : ∑ k ∈ F, ⟪e k, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hp : HasSum (fun k ↦ ⟪e k, v⟫ ^ 2) (‖v‖ ^ 2) := by
        rw [← real_inner_self_eq_norm_sq]
        refine ((e.hasSum_repr v).mapL (innerSL ℝ v)).congr_fun fun k ↦ ?_
        dsimp only [Function.comp_apply]
        rw [innerSL_apply_apply, HilbertBasis.repr_apply_apply, inner_smul_right,
          real_inner_comm v (e k), ← sq]
      exact sum_le_hasSum F (fun _ _ ↦ sq_nonneg _) hp
    have hcs : ∑ k ∈ F, ‖⟪X ω, e k⟫ * ⟪Y ω, e k⟫‖ ≤
        (∑ k ∈ F, ⟪e k, X ω⟫ ^ 2) + ∑ k ∈ F, ⟪e k, Y ω⟫ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, real_inner_comm (e k) (X ω), real_inner_comm (e k) (Y ω)]
      nlinarith [sq_nonneg (|⟪e k, X ω⟫| - |⟪e k, Y ω⟫|), sq_abs ⟪e k, X ω⟫, sq_abs ⟪e k, Y ω⟫,
        mul_nonneg (abs_nonneg ⟪e k, X ω⟫) (abs_nonneg ⟪e k, Y ω⟫)]
    exact hcs.trans (add_le_add hsum_le hsum_le)
  have hint_tsum := integral_tsum_of_summable_integral_norm
    (fun k ↦ (hX.inner_const (e k)).integrable_mul (hY.inner_const (e k))) hsumm_norm
  have hpt_tsum : (fun ω ↦ ∑' k, ⟪X ω, e k⟫ * ⟪Y ω, e k⟫) = fun ω ↦ ⟪X ω, Y ω⟫ :=
    funext fun ω ↦ (hpars ω).tsum_eq
  rw [← hpt_tsum, ← hint_tsum]
  have hterm_k (k : ι) : ∫ ω, ⟪X ω, e k⟫ * ⟪Y ω, e k⟫ ∂P = ⟪e k, crossCovOp P X Y (e k)⟫ := by
    rw [real_inner_comm, inner_crossCovOp hX hY (e k) (e k)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  simp_rw [hterm_k]
  exact ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT_tc e

private lemma integral_inner_eval_harmonicCoeff [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (x : 𝕊 d) (l : ℕ)
    (m : Fin (sphericalHarmonicDim d l)) :
    (∫ ω, ⟪Z ω x, harmonicCoeff d Z l m ω⟫ ∂P) =
      sphericalHarmonicBasisFun d l m x * (isotropicSchoenbergOp P hd Z l).operatorTrace := by
  have hb := isSchoenbergOperatorSeq_isotropicSchoenbergOp hd hZ
  have hcov_yx : crossCovOp P (fun ω ↦ Z ω x) (harmonicCoeff d Z l m) =
      sphericalHarmonicBasisFun d l m x • isotropicSchoenbergOp P hd Z l := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
    obtain ⟨lam, hlam⟩ := inner_crossCovOp_eval_harmonicCoeff hd hZ l v u
    have hlam_eq : lam = ⟪isotropicSchoenbergOp P hd Z l v, u⟫ := by
      let m0 : Fin (sphericalHarmonicDim d l) := ⟨0, one_le_sphericalHarmonicDim hd l⟩
      have h0 := crossCovOp_harmonicCoeff hd hZ l l m0 m0
      simp only [↓reduceIte] at h0
      have h0_inner : ⟪crossCovOp P (harmonicCoeff d Z l m0) (harmonicCoeff d Z l m0) v, u⟫ =
          ⟪isotropicSchoenbergOp P hd Z l v, u⟫ := by rw [h0]
      rw [← h0_inner, inner_harmonicCoeff_eq_integral_eval hZ l l m0 m0 v u]
      simp_rw [hlam _ m0]
      rw [show (fun z : 𝕊 d ↦ sphericalHarmonicBasisFun d l m0 z *
          (lam * sphericalHarmonicBasisFun d l m0 z)) =
          fun z ↦ lam * (sphericalHarmonicBasisFun d l m0 z *
            sphericalHarmonicBasisFun d l m0 z) by ext z; ring,
        integral_const_mul, integral_sphericalHarmonicBasisFun_mul]
      simp
    rw [hlam x m, hlam_eq]; simp [smul_apply, inner_smul_left, mul_comm]
  rw [integral_inner_harmonicCoeff_tsum (hZ.memLp_eval x) (memLp_harmonicCoeff hZ l m)
    (hcov_yx ▸ Submodule.smul_mem _ _ (hb.mem_traceClass l)), hcov_yx,
    ContinuousLinearMap.operatorTrace_smul]

private lemma integral_bilinear_harmonicSum [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (L : ℕ)
    (c₁ c₂ : (l : ℕ) → Fin (sphericalHarmonicDim d l) → H) :
    (∫ ω, (∑ l ∈ Finset.range L, ∑ m, ⟪harmonicCoeff d Z l m ω, c₂ l m⟫) *
        (∑ l ∈ Finset.range L, ∑ m, ⟪harmonicCoeff d Z l m ω, c₁ l m⟫) ∂P) =
      ∑ l ∈ Finset.range L, ∑ m, ⟪isotropicSchoenbergOp P hd Z l (c₂ l m), c₁ l m⟫ := by
  let S := (Finset.range L).sigma fun l ↦ (Finset.univ : Finset (Fin (sphericalHarmonicDim d l)))
  have hrew (c : (l : ℕ) → Fin (sphericalHarmonicDim d l) → H) (ω : Ω) :
      (∑ l ∈ Finset.range L, ∑ m, ⟪harmonicCoeff d Z l m ω, c l m⟫) =
        ∑ p ∈ S, ⟪harmonicCoeff d Z p.1 p.2 ω, c p.1 p.2⟫ :=
    (Finset.sum_sigma (Finset.range L)
      (fun l ↦ (Finset.univ : Finset (Fin (sphericalHarmonicDim d l))))
      (fun p ↦ ⟪harmonicCoeff d Z p.1 p.2 ω, c p.1 p.2⟫)).symm
  simp_rw [hrew c₂, hrew c₁, Finset.sum_mul_sum]
  have hint_pq (p q : Σ l, Fin (sphericalHarmonicDim d l)) :
      Integrable (fun ω ↦
        ⟪harmonicCoeff d Z p.1 p.2 ω, c₂ p.1 p.2⟫ * ⟪harmonicCoeff d Z q.1 q.2 ω, c₁ q.1 q.2⟫) P :=
    ((memLp_harmonicCoeff hZ p.1 p.2).inner_const _).integrable_mul
      ((memLp_harmonicCoeff hZ q.1 q.2).inner_const _)
  rw [integral_finsetSum S fun p _ ↦ integrable_finsetSum S fun q _ ↦ hint_pq p q]
  have hdiag (p : Σ l, Fin (sphericalHarmonicDim d l)) (hp : p ∈ S) :
      (∫ ω, ∑ q ∈ S, ⟪harmonicCoeff d Z p.1 p.2 ω, c₂ p.1 p.2⟫ *
          ⟪harmonicCoeff d Z q.1 q.2 ω, c₁ q.1 q.2⟫ ∂P) =
        ⟪isotropicSchoenbergOp P hd Z p.1 (c₂ p.1 p.2), c₁ p.1 p.2⟫ := by
    rw [integral_finsetSum S fun q _ ↦ hint_pq p q,
      Finset.sum_eq_single p
        (fun q _ hne ↦ by
          rw [← inner_crossCovOp (memLp_harmonicCoeff hZ q.1 q.2)
              (memLp_harmonicCoeff hZ p.1 p.2) (c₂ p.1 p.2) (c₁ q.1 q.2),
            crossCovOp_harmonicCoeff hd hZ q.1 p.1 q.2 p.2]
          have hne' : (⟨q.1, q.2⟩ : Σ k, Fin (sphericalHarmonicDim d k)) ≠ ⟨p.1, p.2⟩ := hne
          simp [hne'])
        (fun h ↦ (h hp).elim),
      ← inner_crossCovOp (memLp_harmonicCoeff hZ p.1 p.2) (memLp_harmonicCoeff hZ p.1 p.2)
        (c₂ p.1 p.2) (c₁ p.1 p.2),
      crossCovOp_harmonicCoeff hd hZ p.1 p.1 p.2 p.2, ite_eq_left rfl]
  rw [Finset.sum_congr rfl fun p hp ↦ hdiag p hp]
  exact Finset.sum_sigma (Finset.range L)
    (fun l ↦ (Finset.univ : Finset (Fin (sphericalHarmonicDim d l))))
    (fun p ↦ ⟪isotropicSchoenbergOp P hd Z p.1 (c₂ p.1 p.2), c₁ p.1 p.2⟫)

private def harmonicPartialSum {Ω : Type*} (d L : ℕ) (Z : Ω → 𝕊 d → H) (z : 𝕊 d) (ω : Ω) : H :=
  ∑ l ∈ Finset.range L, ∑ m : Fin (sphericalHarmonicDim d l),
    sphericalHarmonicBasisFun d l m z • harmonicCoeff d Z l m ω

private lemma memLp_harmonicPartialSum [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (L : ℕ) (z : 𝕊 d) :
    MemLp (harmonicPartialSum d L Z z) 2 P := by
  unfold harmonicPartialSum
  exact memLp_finsetSum (Finset.range L) fun l _ ↦
    memLp_finsetSum Finset.univ fun m _ ↦
      (memLp_harmonicCoeff hZ l m).const_smul (sphericalHarmonicBasisFun d l m z)

private lemma crossCovOp_harmonicPartialSum [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (L : ℕ) (x y : 𝕊 d) :
    crossCovOp P (harmonicPartialSum d L Z x) (harmonicPartialSum d L Z y) =
      ∑ l ∈ Finset.range L, ∑ m : Fin (sphericalHarmonicDim d l),
        (sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y) •
          isotropicSchoenbergOp P hd Z l := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [inner_crossCovOp (memLp_harmonicPartialSum hZ L x) (memLp_harmonicPartialSum hZ L y) v u]
  have hpt (ω : Ω) : ⟪harmonicPartialSum d L Z y ω, v⟫ * ⟪harmonicPartialSum d L Z x ω, u⟫ =
      (∑ l ∈ Finset.range L, ∑ m,
        ⟪harmonicCoeff d Z l m ω, sphericalHarmonicBasisFun d l m y • v⟫) *
      (∑ l ∈ Finset.range L, ∑ m,
        ⟪harmonicCoeff d Z l m ω, sphericalHarmonicBasisFun d l m x • u⟫) := by
    unfold harmonicPartialSum
    simp_rw [sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  simp_rw [hpt]
  rw [integral_bilinear_harmonicSum hd hZ L
    (fun l m ↦ sphericalHarmonicBasisFun d l m x • u)
    (fun l m ↦ sphericalHarmonicBasisFun d l m y • v)]
  simp only [sum_inner, FunLike.coe_sum, Finset.sum_apply, smul_apply, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, inner_smul_left, RCLike.conj_to_real]; ring

private lemma integral_norm_sq_harmonicPartialSum [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (L : ℕ) (x : 𝕊 d) :
    (∫ ω, ‖harmonicPartialSum d L Z x ω‖ ^ 2 ∂P) =
      ∑ l ∈ Finset.range L,
        (sphericalHarmonicDim d l : ℝ) * (isotropicSchoenbergOp P hd Z l).operatorTrace := by
  have hmean : ∫ ω, harmonicPartialSum d L Z x ω ∂P = 0 := by
    unfold harmonicPartialSum
    have hint_m (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
        Integrable (fun ω ↦ sphericalHarmonicBasisFun d l m x • harmonicCoeff d Z l m ω) P :=
      ((memLp_harmonicCoeff hZ l m).integrable one_le_two).smul
        (sphericalHarmonicBasisFun d l m x)
    have hint_l (l : ℕ) :
        Integrable (fun ω ↦ ∑ m : Fin (sphericalHarmonicDim d l),
          sphericalHarmonicBasisFun d l m x • harmonicCoeff d Z l m ω) P :=
      integrable_finsetSum Finset.univ fun m _ ↦ hint_m l m
    rw [integral_finsetSum (Finset.range L) fun l _ ↦ hint_l l]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun m _ ↦ hint_m l m]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_smul, integral_harmonicCoeff_eq_zero hZ l m, smul_zero]
  rw [← operatorTrace_crossCovOp_self_eq_integral (memLp_harmonicPartialSum hZ L x) hmean,
    crossCovOp_harmonicPartialSum hd hZ L x x]
  have hb := isSchoenbergOperatorSeq_isotropicSchoenbergOp hd hZ
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℝ H
  let S := ∑ l ∈ Finset.range L, ∑ m : Fin (sphericalHarmonicDim d l),
    (sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m x) •
      isotropicSchoenbergOp P hd Z l
  have hS_tc : S ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    Submodule.sum_mem _ fun l _ ↦ Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (hb.mem_traceClass l)
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hS_tc e]
  simp_rw [S, FunLike.coe_sum, Finset.sum_apply, smul_apply, inner_sum, inner_smul_right]
  have hsumm_term (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
      Summable fun k ↦
        (sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m x) *
          ⟪e k, isotropicSchoenbergOp P hd Z l (e k)⟫ :=
    ((summable_norm_inner_apply_of_mem_traceClass (hb.mem_traceClass l) e).of_norm).mul_left _
  rw [Summable.tsum_finsetSum (fun l _ ↦ summable_sum fun m _ ↦ hsumm_term l m)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Summable.tsum_finsetSum (fun m _ ↦ hsumm_term l m)]
  simp_rw [tsum_mul_left,
    ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass (hb.mem_traceClass l) e,
    ← sq, ← Finset.sum_mul, sum_sphericalHarmonicBasisFun_sq hd l x]

/-- **Theorem 2.1 (Uniform pointwise mean-square convergence, Eq. (3))**:
$\sup_{x \in \mathbb{S}^d} \mathbb{E}\left\| Z(x) - \sum_{l=0}^L \sum_{m=1}^{h(l)}
  a_{l,m} \mathcal{Y}_{l,m}(x) \right\|_{\mathcal{H}}^2 \to 0$ as $L \to \infty$. -/
theorem tendsto_iSup_integral_norm_sub_harmonicPartialSum_sq [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) :
    Tendsto (fun L : ℕ ↦ ⨆ x : 𝕊 d, ∫ ω, ‖Z ω x - ∑ l ∈ Finset.range L,
        ∑ m : Fin (sphericalHarmonicDim d l),
          sphericalHarmonicBasisFun d l m x • harmonicCoeff d Z l m ω‖ ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hhas := hasSum_isotropicSchoenbergOp_trace hd hZ
  rw [integral_fieldPathLp_norm_sq hZ] at hhas
  let x₀ : 𝕊 d := ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm]; simp⟩
  have hconst_eval (x : 𝕊 d) (L : ℕ) :
      (∫ ω, ‖Z ω x - harmonicPartialSum d L Z x ω‖ ^ 2 ∂P) =
        (∫ ω, ‖Z ω x₀‖ ^ 2 ∂P) - ∑ l ∈ Finset.range L,
          (sphericalHarmonicDim d l : ℝ) * (isotropicSchoenbergOp P hd Z l).operatorTrace := by
    have hS_lp := memLp_harmonicPartialSum hZ L x
    have hx_lp := hZ.memLp_eval x
    have hexp (ω : Ω) :
        ‖Z ω x - harmonicPartialSum d L Z x ω‖ ^ 2 =
          ‖Z ω x‖ ^ 2 - 2 * ⟪Z ω x, harmonicPartialSum d L Z x ω⟫ +
            ‖harmonicPartialSum d L Z x ω‖ ^ 2 := by
      rw [norm_sub_sq_real]
    have hint_in : Integrable (fun ω ↦ ⟪Z ω x, harmonicPartialSum d L Z x ω⟫) P :=
      hx_lp.integrable_inner hS_lp
    have hint_sub :
        Integrable (fun ω ↦ ‖Z ω x‖ ^ 2 - 2 * ⟪Z ω x, harmonicPartialSum d L Z x ω⟫) P :=
      (hx_lp.integrable_norm_pow two_ne_zero).sub (hint_in.const_mul 2)
    rw [integral_congr_ae (ae_of_all _ hexp),
      integral_add hint_sub (hS_lp.integrable_norm_pow two_ne_zero),
      integral_sub (hx_lp.integrable_norm_pow two_ne_zero) (hint_in.const_mul 2),
      integral_const_mul]
    have hcross :
        (∫ ω, ⟪Z ω x, harmonicPartialSum d L Z x ω⟫ ∂P) =
          ∑ l ∈ Finset.range L, (sphericalHarmonicDim d l : ℝ) *
            (isotropicSchoenbergOp P hd Z l).operatorTrace := by
      have hpt (ω : Ω) : ⟪Z ω x, harmonicPartialSum d L Z x ω⟫ =
          ∑ l ∈ Finset.range L, ∑ m : Fin (sphericalHarmonicDim d l),
            sphericalHarmonicBasisFun d l m x * ⟪Z ω x, harmonicCoeff d Z l m ω⟫ := by
        unfold harmonicPartialSum; simp_rw [inner_sum, inner_smul_right]
      simp_rw [hpt]
      rw [integral_finsetSum (Finset.range L) fun l _ ↦
        integrable_finsetSum Finset.univ fun m _ ↦
          ((hx_lp.integrable_inner (memLp_harmonicCoeff hZ l m)).const_mul _)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun m _ ↦
        (hx_lp.integrable_inner (memLp_harmonicCoeff hZ l m)).const_mul _]
      simp_rw [integral_const_mul, integral_inner_eval_harmonicCoeff hd hZ x l,
        ← mul_assoc, ← sq, ← Finset.sum_mul, sum_sphericalHarmonicBasisFun_sq hd l x]
    obtain ⟨σ₀, -, hσ₀⟩ := norm_sq_integral_eq_const hZ
    have hnorm_x : (∫ ω, ‖Z ω x‖ ^ 2 ∂P) = ∫ ω, ‖Z ω x₀‖ ^ 2 ∂P := by
      rw [(hσ₀ x).1, (hσ₀ x₀).1]
    rw [hnorm_x, hcross, integral_norm_sq_harmonicPartialSum hd hZ L x]; ring
  have : Nonempty (𝕊 d) := ⟨x₀⟩
  change Tendsto (fun L : ℕ ↦ ⨆ x : 𝕊 d, ∫ ω, ‖Z ω x - harmonicPartialSum d L Z x ω‖ ^ 2 ∂P)
    atTop (𝓝 0)
  simp_rw [hconst_eval _ _, ciSup_const]
  change HasSum _ (crossCovOp P (fun ω ↦ Z ω x₀) (fun ω ↦ Z ω x₀)).operatorTrace at hhas
  rw [← integral_norm_sq_eval_eq_const hZ x₀] at hhas
  have h0 := (tendsto_const_nhds (x := ∫ ω, ‖Z ω x₀‖ ^ 2 ∂P)).sub hhas.tendsto_sum_nat
  rwa [sub_self] at h0

/-- **Eq. (5) (Spherical harmonic expansion of the isotropic covariance kernel)**:
$$R(x, y) = \sum_{l=0}^\infty \sum_{m=1}^{h(l)} \mathcal{Y}_{l,m}(x)\,\mathcal{Y}_{l,m}(y)\,b_l$$
in the operator norm of $\mathcal{B}(\mathcal{H})$. -/
theorem crossCovOp_eq_tsum_sphericalHarmonic [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (x y : 𝕊 d) :
    HasSum (fun l : ℕ ↦ ∑ m : Fin (sphericalHarmonicDim d l),
        (sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y) •
          isotropicSchoenbergOp P hd Z l)
      (crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y)) := by
  have hb := isSchoenbergOperatorSeq_isotropicSchoenbergOp hd hZ
  have hsumm : Summable fun l : ℕ ↦ ∑ m : Fin (sphericalHarmonicDim d l),
      (sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y) •
        isotropicSchoenbergOp P hd Z l := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      hb.summable_dim_mul_trace)
    have h1 : ‖∑ m : Fin (sphericalHarmonicDim d l),
        (sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y) •
          isotropicSchoenbergOp P hd Z l‖ ≤
        (∑ m : Fin (sphericalHarmonicDim d l),
          |sphericalHarmonicBasisFun d l m x| * |sphericalHarmonicBasisFun d l m y|) *
            ‖isotropicSchoenbergOp P hd Z l‖ := by
      refine (norm_sum_le _ _).trans ?_
      simp_rw [norm_smul, Real.norm_eq_abs, abs_mul, ← Finset.sum_mul, le_refl]
    have hcs : (∑ m : Fin (sphericalHarmonicDim d l),
        |sphericalHarmonicBasisFun d l m x| * |sphericalHarmonicBasisFun d l m y|) ≤
        (sphericalHarmonicDim d l : ℝ) := by
      have hsq : ∑ m : Fin (sphericalHarmonicDim d l),
          |sphericalHarmonicBasisFun d l m x| * |sphericalHarmonicBasisFun d l m y| ≤
          (1 / 2 : ℝ) * (∑ m : Fin (sphericalHarmonicDim d l),
            (sphericalHarmonicBasisFun d l m x ^ 2 + sphericalHarmonicBasisFun d l m y ^ 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        nlinarith [sq_nonneg
            (|sphericalHarmonicBasisFun d l m x| - |sphericalHarmonicBasisFun d l m y|),
          sq_abs (sphericalHarmonicBasisFun d l m x), sq_abs (sphericalHarmonicBasisFun d l m y)]
      rw [Finset.sum_add_distrib, sum_sphericalHarmonicBasisFun_sq hd l x,
        sum_sphericalHarmonicBasisFun_sq hd l y] at hsq
      linarith
    exact h1.trans (mul_le_mul hcs
      (norm_le_operatorTrace_of_isPositive (hb.isPositive l) (hb.mem_traceClass l))
      (norm_nonneg _) (Nat.cast_nonneg _))
  refine hsumm.hasSum_iff_tendsto_nat.mpr ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  have htend_uni := tendsto_iSup_integral_norm_sub_harmonicPartialSum_sq hd hZ
  change Tendsto (fun L : ℕ ↦ ⨆ w : 𝕊 d, ∫ ω, ‖Z ω w - harmonicPartialSum d L Z w ω‖ ^ 2 ∂P)
    atTop (𝓝 0) at htend_uni
  obtain ⟨σ₀, hσ₀_nn, hσ₀⟩ := norm_sq_integral_eq_const hZ
  let M : ℝ := √(σ₀ + 1)
  have hM : 0 < M := Real.sqrt_pos.mpr (by linarith)
  have hx_norm : ∫ ω, ‖Z ω x‖ ^ 2 ∂P ≤ M ^ 2 := by
    rw [(hσ₀ x).1, Real.sq_sqrt (by linarith)]; linarith
  have hsy_norm (L : ℕ) : ∫ ω, ‖harmonicPartialSum d L Z y ω‖ ^ 2 ∂P ≤ M ^ 2 := by
    rw [integral_norm_sq_harmonicPartialSum hd hZ L y]
    have hhas2 := hasSum_isotropicSchoenbergOp_trace hd hZ
    rw [integral_fieldPathLp_norm_sq hZ] at hhas2
    have h1s := sum_le_hasSum (Finset.range L)
      (fun l _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (operatorTrace_nonneg_of_isPositive (hb.isPositive l))) hhas2
    let x₀ : 𝕊 d := ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm]; simp⟩
    rw [← integral_norm_sq_eval_eq_const hZ x₀, (hσ₀ x₀).1] at h1s
    rw [Real.sq_sqrt (by linarith)]; linarith
  have hbdd_sup (L : ℕ) : BddAbove (Set.range fun w : 𝕊 d ↦
      ∫ ω, ‖Z ω w - harmonicPartialSum d L Z w ω‖ ^ 2 ∂P) := by
    refine ⟨2 * (σ₀ + σ₀), ?_⟩
    rintro _ ⟨w, rfl⟩
    have hw_sq (ω : Ω) :
        ‖Z ω w - harmonicPartialSum d L Z w ω‖ ^ 2 ≤
          2 * ‖Z ω w‖ ^ 2 + 2 * ‖harmonicPartialSum d L Z w ω‖ ^ 2 := by
      have htr : ‖Z ω w - harmonicPartialSum d L Z w ω‖ ≤
          ‖Z ω w‖ + ‖harmonicPartialSum d L Z w ω‖ := norm_sub_le _ _
      have hnn := norm_nonneg (Z ω w - harmonicPartialSum d L Z w ω)
      nlinarith [sq_nonneg (‖Z ω w‖ - ‖harmonicPartialSum d L Z w ω‖)]
    have h1 := integral_mono
      (((hZ.memLp_eval w).sub (memLp_harmonicPartialSum hZ L w)).integrable_norm_pow two_ne_zero)
      ((((hZ.memLp_eval w).integrable_norm_pow two_ne_zero).const_mul 2).add
        (((memLp_harmonicPartialSum hZ L w).integrable_norm_pow two_ne_zero).const_mul 2)) hw_sq
    change ∫ ω, ‖Z ω w - harmonicPartialSum d L Z w ω‖ ^ 2 ∂P ≤
        ∫ ω, 2 * ‖Z ω w‖ ^ 2 + 2 * ‖harmonicPartialSum d L Z w ω‖ ^ 2 ∂P at h1
    rw [integral_add (((hZ.memLp_eval w).integrable_norm_pow two_ne_zero).const_mul 2)
      (((memLp_harmonicPartialSum hZ L w).integrable_norm_pow two_ne_zero).const_mul 2),
      integral_const_mul, integral_const_mul, (hσ₀ w).1,
      integral_norm_sq_harmonicPartialSum hd hZ L w] at h1
    have hhas2 := hasSum_isotropicSchoenbergOp_trace hd hZ
    rw [integral_fieldPathLp_norm_sq hZ] at hhas2
    have h1s := sum_le_hasSum (Finset.range L)
      (fun l _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (operatorTrace_nonneg_of_isPositive (hb.isPositive l))) hhas2
    let x₀ : 𝕊 d := ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm]; simp⟩
    rw [← integral_norm_sq_eval_eq_const hZ x₀, (hσ₀ x₀).1] at h1s
    linarith
  rw [Metric.tendsto_atTop] at htend_uni
  let δ₀ : ℝ := (ε / (4 * M)) ^ 2
  have hδ₀ : 0 < δ₀ := sq_pos_of_pos (div_pos hε (by positivity))
  obtain ⟨N, hN⟩ := htend_uni δ₀ hδ₀
  refine ⟨N, fun L hL ↦ ?_⟩
  have hNL : ⨆ w : 𝕊 d, ∫ ω, ‖Z ω w - harmonicPartialSum d L Z w ω‖ ^ 2 ∂P < δ₀ := by
    have := hN L hL
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (le_ciSup_of_le (hbdd_sup L) x (integral_nonneg fun _ ↦ sq_nonneg _))]
      at this
  have hdiff_x : ∫ ω, ‖Z ω x - harmonicPartialSum d L Z x ω‖ ^ 2 ∂P < δ₀ :=
    (le_ciSup (hbdd_sup L) x).trans_lt hNL
  have hdiff_y : ∫ ω, ‖Z ω y - harmonicPartialSum d L Z y ω‖ ^ 2 ∂P < δ₀ :=
    (le_ciSup (hbdd_sup L) y).trans_lt hNL
  rw [dist_eq_norm, norm_sub_rev, ← crossCovOp_harmonicPartialSum hd hZ L x y]
  have hbd_op :
      ‖crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y) -
          crossCovOp P (harmonicPartialSum d L Z x) (harmonicPartialSum d L Z y)‖ ≤
        2 * M * √δ₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let T := crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y) -
      crossCovOp P (harmonicPartialSum d L Z x) (harmonicPartialSum d L Z y)
    have hinner_le (u : H) : ⟪T v, u⟫ ≤ (2 * M * √δ₀) * ‖v‖ * ‖u‖ := by
      dsimp only [T]
      rw [sub_apply, inner_sub_left, inner_crossCovOp (hZ.memLp_eval x) (hZ.memLp_eval y) v u,
        inner_crossCovOp (memLp_harmonicPartialSum hZ L x) (memLp_harmonicPartialSum hZ L y) v u]
      have hdecomp :
          (∫ ω, ⟪Z ω y, v⟫ * ⟪Z ω x, u⟫ ∂P) -
              ∫ ω, ⟪harmonicPartialSum d L Z y ω, v⟫ * ⟪harmonicPartialSum d L Z x ω, u⟫ ∂P =
            (∫ ω, ⟪Z ω y - harmonicPartialSum d L Z y ω, v⟫ * ⟪Z ω x, u⟫ ∂P) +
              (∫ ω, ⟪harmonicPartialSum d L Z y ω, v⟫ *
                ⟪Z ω x - harmonicPartialSum d L Z x ω, u⟫ ∂P) := by
        have hi1 : Integrable (fun ω ↦
            ⟪Z ω y - harmonicPartialSum d L Z y ω, v⟫ * ⟪Z ω x, u⟫) P :=
          (((hZ.memLp_eval y).sub (memLp_harmonicPartialSum hZ L y)).inner_const v).integrable_mul
            ((hZ.memLp_eval x).inner_const u)
        have hi2 : Integrable (fun ω ↦
            ⟪harmonicPartialSum d L Z y ω, v⟫ *
              ⟪Z ω x - harmonicPartialSum d L Z x ω, u⟫) P :=
          ((memLp_harmonicPartialSum hZ L y).inner_const v).integrable_mul
            (((hZ.memLp_eval x).sub (memLp_harmonicPartialSum hZ L x)).inner_const u)
        rw [← integral_add hi1 hi2,
          ← integral_sub (((hZ.memLp_eval y).inner_const v).integrable_mul
            ((hZ.memLp_eval x).inner_const u))
            (((memLp_harmonicPartialSum hZ L y).inner_const v).integrable_mul
              ((memLp_harmonicPartialSum hZ L x).inner_const u))]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only [inner_sub_left]; ring
      have hpair_cs {A B : Ω → H} (hA : MemLp A 2 P) (hB : MemLp B 2 P) {CA CB : ℝ}
          (hCA_nn : 0 ≤ CA) (hCB_nn : 0 ≤ CB)
          (hCA : ∫ ω, ‖A ω‖ ^ 2 ∂P ≤ CA) (hCB : ∫ ω, ‖B ω‖ ^ 2 ∂P ≤ CB) :
          |∫ ω, ⟪A ω, v⟫ * ⟪B ω, u⟫ ∂P| ≤ √(CA * CB) * (‖v‖ * ‖u‖) := by
        have h1 : |∫ ω, ⟪A ω, v⟫ * ⟪B ω, u⟫ ∂P| ≤
            (∫ ω, ‖A ω‖ * ‖B ω‖ ∂P) * (‖v‖ * ‖u‖) := by
          have hi : Integrable (fun ω ↦ ‖A ω‖ * ‖B ω‖) P := hA.norm.integrable_mul hB.norm
          refine abs_integral_le_integral_abs.trans ?_
          rw [← integral_mul_const]
          refine integral_mono
            ((hA.inner_const v).integrable_mul (hB.inner_const u)).abs (hi.mul_const _)
            fun ω ↦ ?_
          rw [abs_mul]
          calc |⟪A ω, v⟫| * |⟪B ω, u⟫|
            _ ≤ (‖A ω‖ * ‖v‖) * (‖B ω‖ * ‖u‖) :=
                mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
                  (abs_nonneg _) (by positivity)
            _ = (‖A ω‖ * ‖B ω‖) * (‖v‖ * ‖u‖) := by ring
        have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hA.norm hB.norm
        have hprod_le : ∫ ω, ‖A ω‖ * ‖B ω‖ ∂P ≤ √(CA * CB) := by
          refine Real.le_sqrt_of_sq_le ?_
          exact hcs.trans (mul_le_mul hCA hCB (integral_nonneg fun _ ↦ sq_nonneg _) hCA_nn)
        exact h1.trans (mul_le_mul_of_nonneg_right hprod_le (by positivity))
      have hcs1 : |∫ ω, ⟪Z ω y - harmonicPartialSum d L Z y ω, v⟫ * ⟪Z ω x, u⟫ ∂P| ≤
          M * √δ₀ * (‖v‖ * ‖u‖) := by
        refine (hpair_cs ((hZ.memLp_eval y).sub (memLp_harmonicPartialSum hZ L y))
          (hZ.memLp_eval x) hδ₀.le (sq_nonneg M) hdiff_y.le hx_norm).trans_eq ?_
        rw [mul_comm δ₀ (M ^ 2), Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
      have hcs2 : |∫ ω, ⟪harmonicPartialSum d L Z y ω, v⟫ *
            ⟪Z ω x - harmonicPartialSum d L Z x ω, u⟫ ∂P| ≤
          M * √δ₀ * (‖v‖ * ‖u‖) := by
        refine (hpair_cs (memLp_harmonicPartialSum hZ L y)
          ((hZ.memLp_eval x).sub (memLp_harmonicPartialSum hZ L x))
          (sq_nonneg M) hδ₀.le (hsy_norm L) hdiff_x.le).trans_eq ?_
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
      rw [hdecomp]
      calc (∫ ω, ⟪Z ω y - harmonicPartialSum d L Z y ω, v⟫ * ⟪Z ω x, u⟫ ∂P) +
            (∫ ω, ⟪harmonicPartialSum d L Z y ω, v⟫ *
              ⟪Z ω x - harmonicPartialSum d L Z x ω, u⟫ ∂P)
        _ ≤ |∫ ω, ⟪Z ω y - harmonicPartialSum d L Z y ω, v⟫ * ⟪Z ω x, u⟫ ∂P| +
            |∫ ω, ⟪harmonicPartialSum d L Z y ω, v⟫ *
              ⟪Z ω x - harmonicPartialSum d L Z x ω, u⟫ ∂P| :=
            add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ M * √δ₀ * (‖v‖ * ‖u‖) + M * √δ₀ * (‖v‖ * ‖u‖) := add_le_add hcs1 hcs2
        _ = (2 * M * √δ₀) * ‖v‖ * ‖u‖ := by ring
    have hself := hinner_le (T v)
    rw [real_inner_self_eq_norm_sq] at hself
    by_cases hTv : ‖T v‖ = 0
    · change ‖T v‖ ≤ 2 * M * √δ₀ * ‖v‖
      simp only [hTv]; positivity
    · have hTv_pos : 0 < ‖T v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTv)
      nlinarith
  refine hbd_op.trans_lt ?_
  have hsqrt : √δ₀ = ε / (4 * M) := Real.sqrt_sq (by positivity)
  rw [hsqrt]
  have heq_half : 2 * M * (ε / (4 * M)) = ε / 2 := by field_simp [hM.ne']; ring
  rw [heq_half]; linarith

/-- **Eq. (6) (Gegenbauer expansion of the isotropic covariance kernel for $d \ge 2$)**:
$$R(x, y) = \sum_{l=0}^\infty \frac{2l + d - 1}{d - 1}\,C_l^{(d-1)/2}(\langle x, y \rangle)\,b_l$$
in the operator norm of $\mathcal{B}(\mathcal{H})$. -/
theorem crossCovOp_eq_tsum_gegenbauer [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (x y : 𝕊 d) :
    HasSum (fun l : ℕ ↦
        (((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
          (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) l).eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫) •
          isotropicSchoenbergOp P (by omega) Z l)
      (crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y)) := by
  have h5 := crossCovOp_eq_tsum_sphericalHarmonic (by omega : 1 ≤ d) hZ x y
  refine h5.congr_fun fun l ↦ ?_
  rw [← Finset.sum_smul, sum_sphericalHarmonicBasisFun_mul_eq_gegenbauer hd l x y]

omit [CompleteSpace H] in
private lemma postcompLp_pureTensorLp (d : ℕ) (Y : C(𝕊 d, ℝ)) (T : H →L[ℝ] H) (u : H) :
    postcompLp d T (pureTensorLp d Y u) = pureTensorLp d Y (T u) := by
  ext1
  filter_upwards [ae_postcompLp_apply d T (pureTensorLp d Y u),
    ae_pureTensorLp_apply d Y u, ae_pureTensorLp_apply d Y (T u)] with z hz1 hz2 hz3
  rw [hz1, hz2, hz3, map_smul]

omit [CompleteSpace H] in
private lemma norm_pureTensorLp_basisFun (d l : ℕ) (m : Fin (sphericalHarmonicDim d l)) (v : H) :
    ‖pureTensorLp d (sphericalHarmonicBasisFun d l m) v‖ = ‖v‖ := by
  have hsq : ‖pureTensorLp d (sphericalHarmonicBasisFun d l m) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_pureTensorLp_pureTensorLp,
      integral_sphericalHarmonicBasisFun_mul]
    simp
  nlinarith [norm_nonneg (pureTensorLp d (sphericalHarmonicBasisFun d l m) v), norm_nonneg v]

omit [CompleteSpace H] in
private lemma pureTensorLp_sub (d : ℕ) (Y : C(𝕊 d, ℝ)) (u v : H) :
    pureTensorLp d Y u - pureTensorLp d Y v = pureTensorLp d Y (u - v) := by
  ext1
  filter_upwards [Lp.coeFn_sub (pureTensorLp d Y u) (pureTensorLp d Y v),
    ae_pureTensorLp_apply d Y u, ae_pureTensorLp_apply d Y v,
    ae_pureTensorLp_apply d Y (u - v)] with z hz_sub h1 h2 h3
  rw [hz_sub, Pi.sub_apply, h1, h2, h3, smul_sub]

private lemma separableSpace_lp_sphere [SecondCountableTopology H] (d : ℕ) :
    TopologicalSpace.SeparableSpace (Lp H 2 (σₛ d)) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hD_count.to_subtype
  let atom (p : Σ l : ℕ, Fin (sphericalHarmonicDim d l) × D) : Lp H 2 (σₛ d) :=
    pureTensorLp d (sphericalHarmonicBasisFun d p.1 p.2.1) (p.2.2 : H)
  let evalList (xs : List (Σ l : ℕ, Fin (sphericalHarmonicDim d l) × D)) : Lp H 2 (σₛ d) :=
    xs.foldr (fun p acc ↦ atom p + acc) 0
  let S : Set (Lp H 2 (σₛ d)) := Set.range evalList
  have hS_zero : (0 : Lp H 2 (σₛ d)) ∈ S := ⟨[], rfl⟩
  have hS_add : ∀ {x y : Lp H 2 (σₛ d)}, x ∈ S → y ∈ S → x + y ∈ S := by
    rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
    refine ⟨l₁ ++ l₂, ?_⟩
    induction l₁ with
    | nil => simp [evalList]
    | cons p t ih => simp [evalList, ih, add_assoc]
  have hS_atom (p : Σ l : ℕ, Fin (sphericalHarmonicDim d l) × D) : atom p ∈ S :=
    ⟨[p], by simp [evalList]⟩
  refine ⟨⟨S, Set.countable_range _, fun f ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩⟩
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp (hasSum_sphereProj d f).tendsto_sum_nat
    (ε / 2) (half_pos hε)
  have hL0 : dist (∑ l ∈ Finset.range L, sphereProj d l f) f < ε / 2 := hL L le_rfl
  let N : ℕ := ∑ l ∈ Finset.range L, sphericalHarmonicDim d l
  let δ : ℝ := (ε / 2) / ((N : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hex (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
      ∃ w : D, dist (w : H) (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f) < δ := by
    obtain ⟨w, hwD, hw⟩ := Metric.mem_closure_iff.mp (hD_dense _) δ hδ
    exact ⟨⟨w, hwD⟩,
      dist_comm (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f) w ▸ hw⟩
  choose w hw using hex
  let g : Lp H 2 (σₛ d) := ∑ l ∈ Finset.range L, ∑ m : Fin (sphericalHarmonicDim d l),
    atom ⟨l, m, w l m⟩
  refine ⟨g, ?_, ?_⟩
  · refine Finset.sum_induction _ (fun x ↦ x ∈ S) (fun _ _ ha hb ↦ hS_add ha hb) hS_zero ?_
    intro l _
    refine Finset.sum_induction _ (fun x ↦ x ∈ S) (fun _ _ ha hb ↦ hS_add ha hb) hS_zero ?_
    intro m _
    exact hS_atom ⟨l, m, w l m⟩
  · have hg_dist : dist g (∑ l ∈ Finset.range L, sphereProj d l f) ≤ (N : ℝ) * δ := by
      rw [dist_eq_norm, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hl_le (l : ℕ) :
          ‖∑ m : Fin (sphericalHarmonicDim d l), atom ⟨l, m, w l m⟩ - sphereProj d l f‖ ≤
            (sphericalHarmonicDim d l : ℝ) * δ := by
        rw [sphereProj_def (H := H) d l, FunLike.coe_sum, Finset.sum_apply,
          ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hm_le (m : Fin (sphericalHarmonicDim d l)) :
            ‖atom ⟨l, m, w l m⟩ - modeProj d l m f‖ ≤ δ := by
          dsimp only [atom]
          rw [modeProj_def, comp_apply, pureTensorLp_sub, norm_pureTensorLp_basisFun,
            ← dist_eq_norm]
          exact (hw l m).le
        exact (Finset.sum_le_sum fun m _ ↦ hm_le m).trans_eq (by simp)
      exact (Finset.sum_le_sum fun l _ ↦ hl_le l).trans_eq (by simp [N, Finset.sum_mul])
    have hNδ : (N : ℝ) * δ < ε / 2 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    rw [dist_comm]
    exact (dist_triangle g (∑ l ∈ Finset.range L, sphereProj d l f) f).trans_lt (by linarith)

private lemma integral_inner_sum_sphereProj_eq [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (L : ℕ) (f g : Lp H 2 (σₛ d)) :
    (∫ ω, ⟪∑ l ∈ Finset.range L, sphereProj d l (fieldPathLp d Z ω), f⟫ *
        ⟪∑ l ∈ Finset.range L, sphereProj d l (fieldPathLp d Z ω), g⟫ ∂P) =
      ∑ l ∈ Finset.range L,
        ⟪postcompLp d (isotropicSchoenbergOp P hd Z l) (sphereProj d l f), g⟫ := by
  have hpt_ae :
      (fun ω ↦ ⟪∑ l ∈ Finset.range L, sphereProj d l (fieldPathLp d Z ω), f⟫ *
        ⟪∑ l ∈ Finset.range L, sphereProj d l (fieldPathLp d Z ω), g⟫) =ᵐ[P]
      fun ω ↦
        (∑ l ∈ Finset.range L, ∑ m, ⟪harmonicCoeff d Z l m ω,
          harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) g⟫) *
        (∑ l ∈ Finset.range L, ∑ m, ⟪harmonicCoeff d Z l m ω,
          harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f⟫) := by
    filter_upwards [ae_memLp_Z hZ] with ω hω
    have h_inner (h : Lp H 2 (σₛ d)) :
        ⟪∑ l ∈ Finset.range L, sphereProj d l (fieldPathLp d Z ω), h⟫ =
          ∑ l ∈ Finset.range L, ∑ m, ⟪harmonicCoeff d Z l m ω,
            harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) h⟫ := by
      simp_rw [sum_inner, sphereProj_def (H := H) d, FunLike.coe_sum,
        Finset.sum_apply, sum_inner, modeProj_def, comp_apply, inner_pureTensorLp_eq]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      rw [fieldPathLp_of_memLp d Z hω, harmonicEvalFunctional_apply, harmonicCoeff_apply]
      refine integral_congr_ae ?_; filter_upwards [hω.coeFn_toLp] with u hu; rw [hu]
    rw [h_inner f, h_inner g, mul_comm]
  have hbil := integral_bilinear_harmonicSum hd hZ L
    (fun l m ↦ harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f)
    (fun l m ↦ harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) g)
  rw [integral_congr_ae hpt_ae, hbil]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsp_eq : postcompLp d (isotropicSchoenbergOp P hd Z l) (sphereProj d l f) =
      ∑ m : Fin (sphericalHarmonicDim d l),
        pureTensorLp d (sphericalHarmonicBasisFun d l m)
          (isotropicSchoenbergOp P hd Z l
            (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f)) := by
    rw [sphereProj_def (H := H) d l, FunLike.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [modeProj_def, comp_apply]
    exact postcompLp_pureTensorLp d (sphericalHarmonicBasisFun d l m)
      (isotropicSchoenbergOp P hd Z l) _
  rw [hsp_eq, sum_inner]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_pureTensorLp_eq, real_inner_comm,
    ← ContinuousLinearMap.adjoint_inner_right (isotropicSchoenbergOp P hd Z l),
    ((isSchoenbergOperatorSeq_isotropicSchoenbergOp hd hZ).isPositive l).isSelfAdjoint.adjoint_eq]

/-- **Eq. (8) (Covariance operator representation)**:
$\mathcal{B} = \mathbb{E}[Z \otimes_{L^2(\mathbb{S}^d; \mathcal{H})} Z]
  = \sum_{l=0}^\infty b_l P_l$ on $L^2(\mathbb{S}^d; \mathcal{H})$. -/
theorem centeredCovarianceOperator_map_fieldPathLp_eq_schoenbergCovOp
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [MeasurableSpace (Lp H 2 (σₛ d))] [BorelSpace (Lp H 2 (σₛ d))]
    (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H} (hZ : IsIsotropicSphericalField P d Z) :
    centeredCovarianceOperator (P.map (fieldPathLp d Z)) =
      schoenbergCovOp d (isotropicSchoenbergOp P hd Z) := by
  have : TopologicalSpace.SeparableSpace (Lp H 2 (σₛ d)) := separableSpace_lp_sphere d
  have : SecondCountableTopology (Lp H 2 (σₛ d)) :=
    UniformSpace.secondCountable_of_separable (Lp H 2 (σₛ d))
  have hpath_lp := memLp_fieldPathLp hZ
  have hpath_mean := integral_fieldPathLp_eq_zero hZ
  have hb := isSchoenbergOperatorSeq_isotropicSchoenbergOp hd hZ
  have hsumm := summable_schoenbergCovOp_term (H := H) hd hb
  have hmap_lp : MemLp id 2 (P.map (fieldPathLp d Z)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hpath_lp.aestronglyMeasurable.aemeasurable).mpr
      hpath_lp
  have hmap_mean : (P.map (fieldPathLp d Z))[id] = 0 := by
    rw [integral_map hpath_lp.aestronglyMeasurable.aemeasurable aestronglyMeasurable_id]
    exact hpath_mean
  generalize hB_def : schoenbergCovOp d (isotropicSchoenbergOp P hd Z) = B
  generalize hX_def : fieldPathLp d Z = X
  rw [hX_def] at hpath_lp hmap_lp hmap_mean
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  rw [inner_centeredCovarianceOperator_eq_integral hmap_lp f g, hmap_mean]
  simp only [sub_zero]
  have hf_meas : AEStronglyMeasurable (fun z : Lp H 2 (σₛ d) ↦ ⟪z, f⟫ * ⟪z, g⟫)
      (P.map X) :=
    ((continuous_id.inner continuous_const).mul
      (continuous_id.inner continuous_const)).aestronglyMeasurable
  rw [integral_map hpath_lp.aestronglyMeasurable.aemeasurable hf_meas]
  have hB_exp :
      Tendsto (fun L : ℕ ↦ ∑ l ∈ Finset.range L,
          ⟪postcompLp d (isotropicSchoenbergOp P hd Z l) (sphereProj d l f), g⟫)
        atTop (𝓝 ⟪B f, g⟫) := by
    rw [← hB_def, schoenbergCovOp_apply d hsumm f]
    have hsf : Summable fun l : ℕ ↦
        postcompLp d (isotropicSchoenbergOp P hd Z l) (sphereProj d l f) := by
      simpa using ((ContinuousLinearMap.apply ℝ (Lp H 2 _) f).hasSum hsumm.hasSum).summable
    have htsum :
        (∑' l : ℕ, ⟪postcompLp d (isotropicSchoenbergOp P hd Z l) (sphereProj d l f), g⟫) =
          ⟪∑' l : ℕ, postcompLp d (isotropicSchoenbergOp P hd Z l) (sphereProj d l f), g⟫ := by
      rw [real_inner_comm]
      change _ = (innerSL ℝ g)
        (∑' l : ℕ, postcompLp d (isotropicSchoenbergOp P hd Z l) (sphereProj d l f))
      rw [(innerSL ℝ g).map_tsum hsf]
      exact tsum_congr fun l ↦ by rw [innerSL_apply_apply, real_inner_comm]
    rw [← htsum]
    have hs_inner : Summable fun l : ℕ ↦
        ⟪postcompLp d (isotropicSchoenbergOp P hd Z l) (sphereProj d l f), g⟫ := by
      simpa [innerSL_apply_apply, real_inner_comm] using ((innerSL ℝ g).hasSum hsf.hasSum).summable
    exact hs_inner.hasSum.tendsto_sum_nat
  let Z_L (L : ℕ) (ω : Ω) : Lp H 2 (σₛ d) :=
    ∑ l ∈ Finset.range L, sphereProj d l (X ω)
  have hZL_tend : ∀ ω : Ω, Tendsto (fun L : ℕ ↦ ⟪Z_L L ω, f⟫ * ⟪Z_L L ω, g⟫)
      atTop (𝓝 (⟪X ω, f⟫ * ⟪X ω, g⟫)) := fun ω ↦ by
    have hsp := (hasSum_sphereProj d (X ω)).tendsto_sum_nat
    exact ((hsp.inner tendsto_const_nhds).mul (hsp.inner tendsto_const_nhds))
  have hZL_dom : ∀ L : ℕ, ∀ ω : Ω,
      ‖⟪Z_L L ω, f⟫ * ⟪Z_L L ω, g⟫‖ ≤ ‖X ω‖ ^ 2 * (‖f‖ * ‖g‖) := fun L ω ↦ by
    have hnorm_le : ‖Z_L L ω‖ ^ 2 ≤ ‖X ω‖ ^ 2 := by
      have hsq : ‖Z_L L ω‖ ^ 2 = ∑ l ∈ Finset.range L, ‖sphereProj d l (X ω)‖ ^ 2 := by
        dsimp only [Z_L]
        exact TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
          (fun _ _ _ _ hne ↦ inner_sphereProj_eq_zero_of_ne d hne (X ω) (X ω))
      rw [hsq]
      exact sum_le_hasSum (Finset.range L) (fun _ _ ↦ sq_nonneg _)
        (hasSum_norm_sphereProj_sq d (X ω))
    have hnorm_ZL : ‖Z_L L ω‖ ≤ ‖X ω‖ := by
      nlinarith [norm_nonneg (Z_L L ω), norm_nonneg (X ω)]
    rw [Real.norm_eq_abs, abs_mul]
    calc |⟪Z_L L ω, f⟫| * |⟪Z_L L ω, g⟫|
      _ ≤ (‖Z_L L ω‖ * ‖f‖) * (‖Z_L L ω‖ * ‖g‖) :=
          mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (by positivity)
      _ ≤ (‖X ω‖ * ‖f‖) * (‖X ω‖ * ‖g‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hnorm_ZL (norm_nonneg f))
            (mul_le_mul_of_nonneg_right hnorm_ZL (norm_nonneg g)) (by positivity) (by positivity)
      _ = ‖X ω‖ ^ 2 * (‖f‖ * ‖g‖) := by ring
  have hZL_meas (L : ℕ) : AEStronglyMeasurable (fun ω ↦ ⟪Z_L L ω, f⟫ * ⟪Z_L L ω, g⟫) P := by
    have hZm : AEStronglyMeasurable (Z_L L) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦
        (sphereProj d l).continuous.comp_aestronglyMeasurable hpath_lp.aestronglyMeasurable
    exact (hZm.inner aestronglyMeasurable_const).mul (hZm.inner aestronglyMeasurable_const)
  have hLHS_tend := tendsto_integral_of_dominated_convergence
    (bound := fun ω ↦ ‖X ω‖ ^ 2 * (‖f‖ * ‖g‖)) hZL_meas
    ((hpath_lp.integrable_norm_pow two_ne_zero).mul_const _)
    (fun L ↦ ae_of_all _ (hZL_dom L)) (ae_of_all _ hZL_tend)
  have hZL_eval (L : ℕ) :
      (∫ ω, ⟪Z_L L ω, f⟫ * ⟪Z_L L ω, g⟫ ∂P) =
        ∑ l ∈ Finset.range L,
          ⟪postcompLp d (isotropicSchoenbergOp P hd Z l) (sphereProj d l f), g⟫ := by
    dsimp only [Z_L]
    rw [← hX_def]
    exact integral_inner_sum_sphereProj_eq hd hZ L f g
  simp_rw [hZL_eval] at hLHS_tend
  exact tendsto_nhds_unique hLHS_tend hB_exp

end IsotropicCovarianceExpansions

end Papers.arxiv_2511_23008
