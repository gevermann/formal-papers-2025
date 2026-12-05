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

public import Papers.arxiv_2511_23008.SphericalField
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.MvPolynomial.CircleZonal
import PaperLib.Analysis.MvPolynomial.FunkHeckeGeneral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Geodesically Isotropic Spherical Random Fields and Spectral Covariance Operators

This module formalizes geodesically isotropic $\mathcal{H}$-valued spherical random fields on
$\mathbb{S}^d$, Bochner spherical harmonic coefficients $a_{l,m}$, and the first half of
Theorem 2.1 of Caponera, Ferreira, and Porcu, *Functional Gaussian Fields on Hyperspheres with
their Equivalent Gaussian Measures*: uncorrelatedness of distinct spherical harmonic modes,
spectral covariance operators $b_l$, and trace-class summability of
$\sum_{l=0}^\infty h(l)\,\mathrm{tr}(b_l)$.

## Main declarations

* `Papers.«arxiv-2511.23008».crossCovOp`: cross-covariance operator
  $\mathbb{E}[X \otimes_{\mathcal{H}} Y]$.
* `Papers.«arxiv-2511.23008».IsIsotropicSphericalField`,
  `Papers.«arxiv-2511.23008».harmonicCoeff`, `Papers.«arxiv-2511.23008».fieldPathLp`,
  `Papers.«arxiv-2511.23008».isotropicSchoenbergOp`.
* `Papers.«arxiv-2511.23008».crossCovOp_harmonicCoeff`: Theorem 2.1 (Eq. (4)), orthogonality and
  spectral covariance of spherical harmonic coefficients.
* `Papers.«arxiv-2511.23008».isSchoenbergOperatorSeq_isotropicSchoenbergOp`: positivity,
  trace-class membership, and dimension-weighted trace summability of $\{b_l\}_{l \ge 0}$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Metric Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology Interval

namespace Papers.arxiv_2511_23008

local notation "𝕊" d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "σₛ" d:arg =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

section IsotropicSphericalFields

local instance instIsFiniteMeasureUniformSphere (d : ℕ) : IsFiniteMeasure (σₛ d) :=
  TauCeti.Probability.isFiniteMeasure_uniformSphereMeasure

local instance instSFiniteUniformSphere (d : ℕ) : SFinite (σₛ d) :=
  inferInstanceAs (SFinite (TauCeti.Probability.uniformSphereMeasure _))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def innerCoordLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp H 2 μ) :
    H →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (innerSL ℝ v).compLp f
      map_add' := fun v₁ v₂ ↦ Lp.ext_iff.mpr (by
        filter_upwards [(innerSL ℝ (v₁ + v₂)).coeFn_compLp f, (innerSL ℝ v₁).coeFn_compLp f,
          (innerSL ℝ v₂).coeFn_compLp f,
          Lp.coeFn_add ((innerSL ℝ v₁).compLp f) ((innerSL ℝ v₂).compLp f)] with ω h0 h1 h2 h3
        change ((innerSL ℝ (v₁ + v₂)).compLp f) ω =
          ((innerSL ℝ v₁).compLp f + (innerSL ℝ v₂).compLp f) ω
        rw [h0, h3, Pi.add_apply, h1, h2, innerSL_apply_apply, innerSL_apply_apply,
          innerSL_apply_apply, inner_add_left])
      map_smul' := fun r v ↦ Lp.ext_iff.mpr (by
        filter_upwards [(innerSL ℝ (r • v)).coeFn_compLp f, (innerSL ℝ v).coeFn_compLp f,
          Lp.coeFn_smul r ((innerSL ℝ v).compLp f)] with ω h0 h1 h2
        change ((innerSL ℝ (r • v)).compLp f) ω = (r • (innerSL ℝ v).compLp f) ω
        rw [h0, h2, Pi.smul_apply, h1, innerSL_apply_apply, innerSL_apply_apply,
          inner_smul_left, RCLike.conj_to_real, smul_eq_mul]) }
    ‖f‖ fun v ↦ ((innerSL ℝ v).norm_compLp_le f).trans <| by
      have hv : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
        (ContinuousLinearMap.le_opNorm (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ) v).trans
          (mul_le_of_le_one_left (norm_nonneg v) (norm_innerSL_le (E := H) (𝕜 := ℝ)))
      calc ‖innerSL ℝ v‖ * ‖f‖ ≤ ‖v‖ * ‖f‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg f)
        _ = ‖f‖ * ‖v‖ := mul_comm _ _

/-- Cross-covariance operator $\mathbb{E}[X \otimes_{\mathcal{H}} Y] \in \mathcal{B}(\mathcal{H})$
of two square-integrable $\mathcal{H}$-valued random variables $X, Y$, characterized by
$\langle \mathbb{E}[X \otimes_{\mathcal{H}} Y] v, u \rangle_{\mathcal{H}}
  = \mathbb{E}[\langle Y, v \rangle_{\mathcal{H}} \langle X, u \rangle_{\mathcal{H}}]$. -/
def crossCovOp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → H) : H →L[ℝ] H :=
  @dite _ (MemLp X 2 P ∧ MemLp Y 2 P) (Classical.propDecidable _)
    (fun h ↦ (innerCoordLp (h.1.toLp X)).adjoint ∘L innerCoordLp (h.2.toLp Y))
    (fun _ ↦ 0)

/-- Bilinear expectation characterization of `crossCovOp`. -/
theorem inner_crossCovOp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → H}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (v u : H) :
    ⟪crossCovOp P X Y v, u⟫ = ∫ ω, ⟪Y ω, v⟫ * ⟪X ω, u⟫ ∂P := by
  have h : MemLp X 2 P ∧ MemLp Y 2 P := ⟨hX, hY⟩
  rw [crossCovOp, dite_eq_left h, comp_apply, adjoint_inner_left, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(innerSL ℝ v).coeFn_compLp (h.2.toLp Y), h.2.coeFn_toLp,
    (innerSL ℝ u).coeFn_compLp (h.1.toLp X), h.1.coeFn_toLp] with ω h1 h2 h3 h4
  change ⟪((innerSL ℝ v).compLp (h.2.toLp Y)) ω, ((innerSL ℝ u).compLp (h.1.toLp X)) ω⟫ =
    ⟪Y ω, v⟫ * ⟪X ω, u⟫
  rw [h1, h2, h3, h4, innerSL_apply_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
    real_inner_comm v (Y ω), real_inner_comm u (X ω), mul_comm]

/-- Self-cross-covariance of a centered square-integrable random variable equals
`centeredCovarianceOperator (P.map X)`. -/
theorem crossCovOp_self_eq_centeredCovarianceOperator [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → H} (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) :
    crossCovOp P X X = centeredCovarianceOperator (P.map X) := by
  have hmap_mem : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aestronglyMeasurable.aemeasurable).mpr hX
  have hmap_mean : (P.map X)[id] = 0 := by
    rw [integral_map hX.aestronglyMeasurable.aemeasurable aestronglyMeasurable_id]; exact hmean
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [inner_crossCovOp hX hX v u, inner_centeredCovarianceOperator_eq_integral hmap_mem v u,
    hmap_mean]
  simp only [sub_zero]
  have hf_meas : AEStronglyMeasurable (fun z : H ↦ ⟪z, v⟫ * ⟪z, u⟫) (P.map X) :=
    ((continuous_id.inner continuous_const).mul
      (continuous_id.inner continuous_const)).aestronglyMeasurable
  exact (integral_map hX.aestronglyMeasurable.aemeasurable hf_meas).symm

/-- Trace of the self-cross-covariance operator equals the second moment $\mathbb{E}\|X\|^2$. -/
theorem operatorTrace_crossCovOp_self_eq_integral [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → H} (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) :
    (crossCovOp P X X).operatorTrace = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  rw [crossCovOp_self_eq_centeredCovarianceOperator hX hmean]
  have hmap_mem : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aestronglyMeasurable.aemeasurable).mpr hX
  rw [operatorTrace_centeredCovarianceOperator hmap_mem]
  have hmap_mean : (P.map X)[id] = 0 := by
    rw [integral_map hX.aestronglyMeasurable.aemeasurable aestronglyMeasurable_id]; exact hmean
  rw [hmap_mean]
  simp only [sub_zero]
  have hn_meas : AEStronglyMeasurable (fun z : H ↦ ‖z‖ ^ 2) (P.map X) :=
    (continuous_norm.aestronglyMeasurable).pow 2
  exact integral_map hX.aestronglyMeasurable.aemeasurable hn_meas

/-- Geodesically isotropic centered square-integrable $\mathcal{H}$-valued spherical random field
$\{Z(x),\, x \in \mathbb{S}^d\}$ on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$
(Section 2.2). -/
structure IsIsotropicSphericalField [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : ℕ) (Z : Ω → 𝕊 d → H) : Prop where
  measurable_uncurry : Measurable (Function.uncurry Z)
  memLp_eval : ∀ x : 𝕊 d, MemLp (fun ω ↦ Z ω x) 2 P
  integral_eval_eq_zero : ∀ x : 𝕊 d, ∫ ω, Z ω x ∂P = 0
  exists_isotropic_cov : ∃ R_iso : ℝ → (H →L[ℝ] H),
    ∀ x y : 𝕊 d, crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y) =
      R_iso ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫

/-- Spherical harmonic Bochner coefficient
$a_{l,m}(\omega) = \int_{\mathbb{S}^d} \mathcal{Y}_{l,m}(x)\,Z(\omega, x)\,d\sigma(x)$
(Theorem 2.1). -/
def harmonicCoeff {Ω : Type*} (d : ℕ) (Z : Ω → 𝕊 d → H) (l : ℕ)
    (m : Fin (sphericalHarmonicDim d l)) (ω : Ω) : H :=
  ∫ x : 𝕊 d, sphericalHarmonicBasisFun d l m x • Z ω x ∂σₛ d

omit [CompleteSpace H] in
/-- Pointwise integral formula for `harmonicCoeff d Z l m ω`. -/
theorem harmonicCoeff_apply {Ω : Type*} (d : ℕ) (Z : Ω → 𝕊 d → H) (l : ℕ)
    (m : Fin (sphericalHarmonicDim d l)) (ω : Ω) :
    harmonicCoeff d Z l m ω =
      ∫ x : 𝕊 d, sphericalHarmonicBasisFun d l m x • Z ω x ∂σₛ d := by
  unfold harmonicCoeff; rfl

/-- Sample-path embedding of $Z(\omega, \cdot)$ into $L^2(\mathbb{S}^d; \mathcal{H})$. -/
def fieldPathLp {Ω : Type*} (d : ℕ) (Z : Ω → 𝕊 d → H) (ω : Ω) : Lp H 2 (σₛ d) :=
  @dite _ (MemLp (Z ω) 2 (σₛ d)) (Classical.propDecidable _)
    (fun h ↦ h.toLp (Z ω)) (fun _ ↦ 0)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- When $Z(\omega, \cdot) \in L^2(\mathbb{S}^d; \mathcal{H})$, `fieldPathLp d Z ω` equals
`hω.toLp (Z ω)`. -/
theorem fieldPathLp_of_memLp {Ω : Type*} (d : ℕ) (Z : Ω → 𝕊 d → H) {ω : Ω}
    (hω : MemLp (Z ω) 2 (σₛ d)) : fieldPathLp d Z ω = hω.toLp (Z ω) :=
  dite_eq_left hω

/-- Spectral covariance operator $b_l = \mathbb{E}[a_{l,0} \otimes_{\mathcal{H}} a_{l,0}]$
associated with degree $l \ge 0$ of an isotropic spherical field ($d \ge 1$). -/
def isotropicSchoenbergOp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (hd : 1 ≤ d) (Z : Ω → 𝕊 d → H) (l : ℕ) : H →L[ℝ] H :=
  crossCovOp P (harmonicCoeff d Z l ⟨0, one_le_sphericalHarmonicDim hd l⟩)
    (harmonicCoeff d Z l ⟨0, one_le_sphericalHarmonicDim hd l⟩)

private lemma funkHecke_sphericalHarmonicBasisFun {d : ℕ} (hd : 1 ≤ d) (l : ℕ)
    {K : ℝ → ℝ} (hK_meas : Measurable K) {C : ℝ} (hK_bdd : ∀ t ∈ Icc (-1 : ℝ) 1, |K t| ≤ C) :
    ∃ lam : ℝ, ∀ (x : 𝕊 d) (m : Fin (sphericalHarmonicDim d l)),
      ∫ y : 𝕊 d, K ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ * sphericalHarmonicBasisFun d l m y ∂σₛ d =
        lam * sphericalHarmonicBasisFun d l m x := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨(2 * Real.pi)⁻¹ *
      (∫ t in (-Real.pi)..Real.pi, K (Real.cos t) * Real.cos ((l : ℝ) * t)), ?_⟩
    intro x m
    obtain ⟨a, b, hab⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_fin_two_iff.mp
      (sphericalHarmonicBasisFun_mem 1 l m)
    obtain ⟨α₀, hα₀⟩ := TauCeti.circleSphereHomeomorph.surjective x
    obtain ⟨α, rfl⟩ := Quotient.exists_rep α₀
    rw [MvPolynomial.integral_uniformSphereMeasure_fin_two_eq]
    let g (t : ℝ) : ℝ :=
      K (Real.cos t) * (a * Real.cos ((l : ℝ) * (t + α)) + b * Real.sin ((l : ℝ) * (t + α)))
    have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by
      dsimp only [g]
      have h1 : (l : ℝ) * (t + 2 * Real.pi + α) =
          (l : ℝ) * (t + α) + (l : ℕ) * (2 * Real.pi) := by ring
      rw [Real.cos_add_two_pi, h1, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    have hrew_θ : (fun θ : ℝ ↦
        K ⟪(x : EuclideanSpace ℝ (Fin 2)),
          (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) :
            EuclideanSpace ℝ (Fin 2))⟫ *
          sphericalHarmonicBasisFun 1 l m
            (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)))) =
        fun θ ↦ g (θ - α) := by
      funext θ; dsimp only [g]
      have hinner : ⟪(x : EuclideanSpace ℝ (Fin 2)),
          (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) :
            EuclideanSpace ℝ (Fin 2))⟫ = Real.cos (θ - α) := by
        rw [← hα₀, TauCeti.circleSphereHomeomorph_coe, TauCeti.circleSphereHomeomorph_coe,
          PiLp.inner_apply, Fin.sum_univ_two]; simp [Real.cos_sub, mul_comm]
      have hY : sphericalHarmonicBasisFun 1 l m
          (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) =
          a * Real.cos ((l : ℝ) * ((θ - α) + α)) + b * Real.sin ((l : ℝ) * ((θ - α) + α)) := by
        rw [hab]
        change a * MvPolynomial.circularCosHarmonic l (TauCeti.circleSphereHomeomorph θ) +
            b * MvPolynomial.circularSinHarmonic l (TauCeti.circleSphereHomeomorph θ) = _
        rw [MvPolynomial.circularCosHarmonic_circleSphereHomeomorph,
          MvPolynomial.circularSinHarmonic_circleSphereHomeomorph]
        simp
      rw [hinner, hY]
    rw [hrew_θ, intervalIntegral.integral_comp_sub_right g α,
      show (0 : ℝ) - α = -α by ring, show 2 * Real.pi - α = -α + 2 * Real.pi by ring,
      Function.Periodic.intervalIntegral_add_eq hg_per (-α) 0, zero_add,
      show (0 : ℝ) = -Real.pi + Real.pi by ring,
      show 2 * Real.pi = -Real.pi + 3 * Real.pi by ring]
    have hshift : ∫ t in (-Real.pi + Real.pi)..(-Real.pi + 3 * Real.pi), g t =
        ∫ t in (-Real.pi)..Real.pi, g t := by
      have h2 := Function.Periodic.intervalIntegral_add_eq hg_per 0 (-Real.pi)
      rw [show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring,
        show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring] at h2
      rw [show (-Real.pi : ℝ) + Real.pi = 0 by ring,
        show (-Real.pi : ℝ) + 3 * Real.pi = 2 * Real.pi by ring, h2]
    rw [hshift]
    let cα := a * Real.cos ((l : ℝ) * α) + b * Real.sin ((l : ℝ) * α)
    let sα := b * Real.cos ((l : ℝ) * α) - a * Real.sin ((l : ℝ) * α)
    have hsplit_g : g = fun t ↦
        cα * (K (Real.cos t) * Real.cos ((l : ℝ) * t)) +
        sα * (K (Real.cos t) * Real.sin ((l : ℝ) * t)) := by
      funext t; dsimp only [g, cα, sα]
      rw [show (l : ℝ) * (t + α) = (l : ℝ) * t + (l : ℝ) * α by ring, Real.cos_add, Real.sin_add]
      ring
    have hcos_int : IntervalIntegrable (fun t ↦ K (Real.cos t) * Real.cos ((l : ℝ) * t))
        volume (-Real.pi) Real.pi := by
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := |C|))
        ((hK_meas.comp Real.continuous_cos.measurable).mul (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      change |K (Real.cos t) * Real.cos ((l : ℝ) * t)| ≤ |C|; rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        ((hK_bdd _ ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩).trans (le_abs_self C))
    have hsin_int : IntervalIntegrable (fun t ↦ K (Real.cos t) * Real.sin ((l : ℝ) * t))
        volume (-Real.pi) Real.pi := by
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := |C|))
        ((hK_meas.comp Real.continuous_cos.measurable).mul (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      change |K (Real.cos t) * Real.sin ((l : ℝ) * t)| ≤ |C|; rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        ((hK_bdd _ ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩).trans (le_abs_self C))
    have hsin_zero : ∫ t in (-Real.pi)..Real.pi, K (Real.cos t) * Real.sin ((l : ℝ) * t) = 0 := by
      have hneg := intervalIntegral.integral_comp_neg
        (f := fun t ↦ K (Real.cos t) * Real.sin ((l : ℝ) * t)) (a := -Real.pi) (b := Real.pi)
      have hodd : (fun t : ℝ ↦ K (Real.cos (-t)) * Real.sin ((l : ℝ) * (-t))) =
          fun t ↦ -(K (Real.cos t) * Real.sin ((l : ℝ) * t)) := by
        funext t; simp [Real.cos_neg, mul_neg, Real.sin_neg]
      rw [hodd, intervalIntegral.integral_neg, neg_neg] at hneg
      linarith
    have hYx : sphericalHarmonicBasisFun 1 l m x = cα := by
      rw [← hα₀, hab]; dsimp only [cα]
      change a * MvPolynomial.circularCosHarmonic l
          (TauCeti.circleSphereHomeomorph (α : AddCircle _)) +
        b * MvPolynomial.circularSinHarmonic l
          (TauCeti.circleSphereHomeomorph (α : AddCircle _)) = _
      rw [MvPolynomial.circularCosHarmonic_circleSphereHomeomorph,
        MvPolynomial.circularSinHarmonic_circleSphereHomeomorph]
    rw [hsplit_g, intervalIntegral.integral_add (hcos_int.const_mul cα) (hsin_int.const_mul sα),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsin_zero,
      mul_zero, add_zero, hYx]; ring
  · refine ⟨(TauCeti.roundSphereVolume d)⁻¹ * MvPolynomial.funkHeckeEigenvalueGeneral d l K, ?_⟩
    intro x m
    have hK_w : IntervalIntegrable (fun t : ℝ ↦ K t * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2))
        volume (-1) 1 := by
      have hw1 : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2))
          volume (-1) 1 :=
        (MvPolynomial.integrable_toSphere_comp_inner_iff (by omega) x
          aestronglyMeasurable_const).mp (integrable_const 1)
      refine hw1.norm.const_mul |C| |>.mono_fun'
        ((hK_meas.mul (by fun_prop)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      rw [Real.norm_eq_abs, abs_mul, one_mul]
      exact mul_le_mul_of_nonneg_right
        ((hK_bdd t ⟨ht.1.le, ht.2⟩).trans (le_abs_self C)) (abs_nonneg _)
    have hvol_ne : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
    have hto := MvPolynomial.integral_toSphere_funkHecke_of_two_le (by omega : 2 ≤ d) x hK_w
      ⟨sphericalHarmonicBasisFun d l m, sphericalHarmonicBasisFun_mem d l m⟩
    rw [MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure,
      integral_smul_measure, ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos d).le,
      smul_eq_mul] at hto
    have hmul := congrArg ((TauCeti.roundSphereVolume d)⁻¹ * ·) hto
    dsimp only at hmul
    rwa [← mul_assoc, inv_mul_cancel₀ hvol_ne, one_mul, ← mul_assoc] at hmul

/-- Pointwise mean-square norm $\mathbb{E}\|Z(x)\|^2$ equals the trace of the marginal
covariance operator at $x$. -/
theorem integral_norm_sq_eval_eq_const [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (x : 𝕊 d) :
    (∫ ω, ‖Z ω x‖ ^ 2 ∂P) = (crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω x)).operatorTrace :=
  (operatorTrace_crossCovOp_self_eq_integral (hZ.memLp_eval x)
    (hZ.integral_eval_eq_zero x)).symm

/-- Constant pointwise variance $\mathbb{E}\|Z(x)\|^2 = \sigma_0$ and uniform Cauchy–Schwarz
bound on bilinear cross-covariances for an isotropic spherical field. -/
theorem norm_sq_integral_eq_const [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) :
    ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ x : 𝕊 d,
      (∫ ω, ‖Z ω x‖ ^ 2 ∂P) = σ₀ ∧
      (∀ y : 𝕊 d, ∀ v u : H,
        |∫ ω, ⟪Z ω y, v⟫ * ⟪Z ω x, u⟫ ∂P| ≤ σ₀ * ‖v‖ * ‖u‖) := by
  obtain ⟨R_iso, hR_iso⟩ := hZ.exists_isotropic_cov
  have hconst_diag (x : 𝕊 d) : crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω x) = R_iso 1 := by
    have h1 : ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (x : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]
    rw [hR_iso x x, h1]
  have hx0 : 𝕊 d := ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm]; simp⟩
  have hσ_nn : 0 ≤ (R_iso 1).operatorTrace := by
    rw [← hconst_diag hx0, ← integral_norm_sq_eval_eq_const hZ hx0]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨(R_iso 1).operatorTrace, hσ_nn, fun x ↦ ?_⟩
  have hnorm_sq : (∫ ω, ‖Z ω x‖ ^ 2 ∂P) = (R_iso 1).operatorTrace := by
    rw [integral_norm_sq_eval_eq_const hZ x, hconst_diag x]
  refine ⟨hnorm_sq, fun y v u ↦ ?_⟩
  have hxy_bd :
      |∫ ω, ⟪Z ω y, v⟫ * ⟪Z ω x, u⟫ ∂P| ≤
        ∫ ω, (‖Z ω y‖ * ‖Z ω x‖) * (‖v‖ * ‖u‖) ∂P := by
    refine abs_integral_le_integral_abs.trans (integral_mono
      (((hZ.memLp_eval y).inner_const v).integrable_mul
        ((hZ.memLp_eval x).inner_const u)).abs
      ((((hZ.memLp_eval y).norm).integrable_mul ((hZ.memLp_eval x).norm)).mul_const _)
      fun ω ↦ ?_)
    rw [abs_mul]
    calc |⟪Z ω y, v⟫| * |⟪Z ω x, u⟫|
      _ ≤ (‖Z ω y‖ * ‖v‖) * (‖Z ω x‖ * ‖u‖) :=
          mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (by positivity)
      _ = (‖Z ω y‖ * ‖Z ω x‖) * (‖v‖ * ‖u‖) := by ring
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    ((hZ.memLp_eval y).norm) ((hZ.memLp_eval x).norm)
  have hy_sq : (∫ ω, ‖Z ω y‖ ^ 2 ∂P) = (R_iso 1).operatorTrace := by
    rw [integral_norm_sq_eval_eq_const hZ y, hconst_diag y]
  rw [hy_sq, hnorm_sq, ← sq] at hcs
  have hprod_le : ∫ ω, ‖Z ω y‖ * ‖Z ω x‖ ∂P ≤ (R_iso 1).operatorTrace := by
    nlinarith [integral_nonneg (μ := P) fun ω ↦
      mul_nonneg (norm_nonneg (Z ω y)) (norm_nonneg (Z ω x))]
  rw [integral_mul_const] at hxy_bd
  calc |∫ ω, ⟪Z ω y, v⟫ * ⟪Z ω x, u⟫ ∂P|
    _ ≤ (∫ ω, ‖Z ω y‖ * ‖Z ω x‖ ∂P) * (‖v‖ * ‖u‖) := hxy_bd
    _ ≤ (R_iso 1).operatorTrace * (‖v‖ * ‖u‖) := mul_le_mul_of_nonneg_right hprod_le (by positivity)
    _ = (R_iso 1).operatorTrace * ‖v‖ * ‖u‖ := by ring

private lemma integrable_prod_Z_norm_sq [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) :
    Integrable (fun p : Ω × 𝕊 d ↦ ‖Z p.1 p.2‖ ^ 2) (P.prod (σₛ d)) := by
  have hm : StronglyMeasurable (fun p : Ω × 𝕊 d ↦ ‖Z p.1 p.2‖ ^ 2) :=
    ((continuous_norm.pow 2).measurable.comp hZ.measurable_uncurry).stronglyMeasurable
  have hswap : Integrable ((fun p : Ω × 𝕊 d ↦ ‖Z p.1 p.2‖ ^ 2) ∘ Prod.swap) ((σₛ d).prod P) := by
    rw [integrable_prod_iff (hm.comp_measurable measurable_swap).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ (hZ.memLp_eval x).integrable_norm_pow two_ne_zero, ?_⟩
    obtain ⟨σ₀, -, hσ₀⟩ := norm_sq_integral_eq_const hZ
    have hconst : (fun x : 𝕊 d ↦ ∫ ω, ‖‖Z ω x‖ ^ 2‖ ∂P) = fun _ ↦ σ₀ := by
      ext x; simp_rw [Real.norm_of_nonneg (sq_nonneg _), (hσ₀ x).1]
    dsimp only [Function.comp_apply, Prod.swap_prod_mk]
    rw [hconst]; exact integrable_const σ₀
  exact (integrable_swap_iff (μ := P) (ν := σₛ d)).mp hswap

/-- Almost every sample path $Z(\omega, \cdot)$ belongs to $L^2(\mathbb{S}^d; \mathcal{H})$. -/
theorem ae_memLp_Z [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) :
    ∀ᵐ ω ∂P, MemLp (Z ω) 2 (σₛ d) := by
  have hint := integrable_prod_Z_norm_sq hZ
  filter_upwards [(integrable_prod_iff hint.aestronglyMeasurable).mp hint |>.1] with ω hω
  have hm : AEStronglyMeasurable (Z ω) (σₛ d) :=
    (hZ.measurable_uncurry.comp measurable_prodMk_left).stronglyMeasurable.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hm).mpr (hω.congr (ae_of_all _ fun _ ↦ rfl))

private lemma integrable_prod_Z [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) :
    Integrable (Function.uncurry Z) (P.prod (σₛ d)) := by
  have hsq := integrable_prod_Z_norm_sq hZ
  refine (hsq.add (integrable_const (1 : ℝ))).mono'
    hZ.measurable_uncurry.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  dsimp only [Function.uncurry, Pi.add_apply]
  nlinarith [sq_nonneg (‖Z p.1 p.2‖ - 1)]

/-- Each spherical harmonic coefficient $a_{l,m}$ belongs to $L^2(\Omega; \mathcal{H})$. -/
theorem memLp_harmonicCoeff [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
    MemLp (harmonicCoeff d Z l m) 2 P := by
  let Y := sphericalHarmonicBasisFun d l m
  have hm_prod : StronglyMeasurable (fun p : Ω × 𝕊 d ↦ Y p.2 • Z p.1 p.2) :=
    ((Y.continuous.measurable.comp measurable_snd).smul
      hZ.measurable_uncurry).stronglyMeasurable
  have hm_coeff : StronglyMeasurable (harmonicCoeff d Z l m) :=
    hm_prod.integral_prod_right'
  have hsq : Integrable (fun ω ↦ ‖harmonicCoeff d Z l m ω‖ ^ 2) P := by
    have hbd : ∀ᵐ ω ∂P, ‖harmonicCoeff d Z l m ω‖ ^ 2 ≤
        ‖ContinuousMap.toLp 2 (σₛ d) ℝ Y‖ ^ 2 * ∫ x, ‖Z ω x‖ ^ 2 ∂σₛ d := by
      filter_upwards [ae_memLp_Z hZ] with ω hω
      have h1 := norm_integral_continuousMap_smul_lp_le d Y (hω.toLp (Z ω))
      have heq_int : (∫ x, Y x • (hω.toLp (Z ω)) x ∂σₛ d) = harmonicCoeff d Z l m ω := by
        refine integral_congr_ae ?_
        filter_upwards [hω.coeFn_toLp] with x hx; rw [hx]
      have hnorm_lp : ‖hω.toLp (Z ω)‖ ^ 2 = ∫ x, ‖Z ω x‖ ^ 2 ∂σₛ d := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [hω.coeFn_toLp] with x hx; rw [hx]
      rw [heq_int] at h1
      have hsq1 : ‖harmonicCoeff d Z l m ω‖ ^ 2 ≤
          (‖ContinuousMap.toLp 2 (σₛ d) ℝ Y‖ * ‖hω.toLp (Z ω)‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
      rw [mul_pow, hnorm_lp] at hsq1; exact hsq1
    refine ((integrable_prod_Z_norm_sq hZ).integral_prod_left.const_mul
      (‖ContinuousMap.toLp 2 (σₛ d) ℝ Y‖ ^ 2)).mono'
      (hm_coeff.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hbd] with ω hω
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hω
  exact (memLp_two_iff_integrable_sq_norm hm_coeff.aestronglyMeasurable).mpr hsq

/-- Each spherical harmonic coefficient $a_{l,m}$ is centered: $\mathbb{E}[a_{l,m}] = 0$. -/
theorem integral_harmonicCoeff_eq_zero [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
    ∫ ω, harmonicCoeff d Z l m ω ∂P = 0 := by
  let Y := sphericalHarmonicBasisFun d l m
  have hint_prod : Integrable (fun p : Ω × 𝕊 d ↦ Y p.2 • Z p.1 p.2) (P.prod (σₛ d)) :=
    (integrable_prod_Z hZ).bdd_smul ‖Y‖
      (Y.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p ↦ Y.norm_coe_le_norm p.2)
  change ∫ ω, ∫ x, Y x • Z ω x ∂σₛ d ∂P = 0
  rw [integral_integral_swap hint_prod]
  simp_rw [integral_smul, hZ.integral_eval_eq_zero, smul_zero, integral_zero]

/-- Almost surely, `harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m)` applied to
`fieldPathLp d Z ω` equals `harmonicCoeff d Z l m ω`. -/
theorem harmonicEvalFunctional_fieldPathLp_ae [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
    ∀ᵐ ω ∂P, harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) (fieldPathLp d Z ω) =
      harmonicCoeff d Z l m ω := by
  filter_upwards [ae_memLp_Z hZ] with ω hω
  rw [fieldPathLp_of_memLp d Z hω, harmonicEvalFunctional_apply, harmonicCoeff]
  refine integral_congr_ae ?_
  filter_upwards [hω.coeFn_toLp] with x hx; rw [hx]

private lemma aestronglyMeasurable_fieldPathLp [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) :
    AEStronglyMeasurable (fieldPathLp d Z) P := by
  let S (L : ℕ) (ω : Ω) : Lp H 2 (σₛ d) :=
    ∑ l ∈ Finset.range L, ∑ m : Fin (sphericalHarmonicDim d l),
      pureTensorLp d (sphericalHarmonicBasisFun d l m) (harmonicCoeff d Z l m ω)
  have hS_meas (L : ℕ) : AEStronglyMeasurable (S L) P := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦ ?_
    exact (pureTensorLp d (sphericalHarmonicBasisFun d l m)).continuous.comp_aestronglyMeasurable
      (memLp_harmonicCoeff hZ l m).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hS_meas ?_
  filter_upwards [ae_memLp_Z hZ] with ω hω
  rw [fieldPathLp_of_memLp d Z hω]
  have heval (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
      harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) (hω.toLp (Z ω)) =
        harmonicCoeff d Z l m ω := by
    rw [harmonicEvalFunctional_apply, harmonicCoeff]
    refine integral_congr_ae ?_
    filter_upwards [hω.coeFn_toLp] with x hx; rw [hx]
  have hSL : (fun L : ℕ ↦ S L ω) =
      fun L : ℕ ↦ ∑ l ∈ Finset.range L, sphereProj d l (hω.toLp (Z ω)) := by
    funext L; dsimp only [S]
    refine Finset.sum_congr (M := Lp H 2 (σₛ d)) rfl fun l _ ↦ ?_
    rw [sphereProj_def (H := H) d l]
    simp [modeProj_def, heval]
  rw [hSL]
  exact (hasSum_sphereProj d (hω.toLp (Z ω))).tendsto_sum_nat

/-- The sample-path embedding `fieldPathLp d Z` belongs to
$L^2(\Omega; L^2(\mathbb{S}^d; \mathcal{H}))$. -/
theorem memLp_fieldPathLp [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) :
    MemLp (fieldPathLp d Z) 2 P := by
  have hm := aestronglyMeasurable_fieldPathLp hZ
  have hnorm_sq : Integrable (fun ω ↦ ‖fieldPathLp d Z ω‖ ^ 2) P := by
    refine (integrable_prod_Z_norm_sq hZ).integral_prod_left.congr ?_
    filter_upwards [ae_memLp_Z hZ] with ω hω
    rw [fieldPathLp_of_memLp d Z hω, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hω.coeFn_toLp] with x hx; rw [hx]
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hnorm_sq

/-- Integrability of $\omega \mapsto \|P_l(Z(\omega))\|_{L^2(\mathbb{S}^d; \mathcal{H})}^2$. -/
theorem integrable_norm_sq_sphereProj_fieldPathLp [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (l : ℕ) :
    Integrable (fun ω ↦ ‖sphereProj d l (fieldPathLp d Z ω)‖ ^ 2) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ ‖sphereProj d l (fieldPathLp d Z ω)‖ ^ 2) P :=
    (((sphereProj d l).continuous.comp_aestronglyMeasurable
      (memLp_fieldPathLp hZ).aestronglyMeasurable).norm.pow 2)
  refine ((memLp_fieldPathLp hZ).integrable_norm_pow two_ne_zero).mono' hm
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖sphereProj d l (fieldPathLp d Z ω)‖ ≤ ‖fieldPathLp d Z ω‖ :=
    ((sphereProj (H := H) d l).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_sphereProj_le d l))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1

/-- Total expected $L^2(\mathbb{S}^d; \mathcal{H})$ energy $\mathbb{E}\|Z\|_{L^2}^2$ equals
$\mathrm{tr}(R(x_0, x_0))$. -/
theorem integral_fieldPathLp_norm_sq [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) :
    (∫ ω, ‖fieldPathLp d Z ω‖ ^ 2 ∂P) =
      (crossCovOp P (fun ω ↦ Z ω ⟨EuclideanSpace.single 0 1, by
        rw [mem_sphere_zero_iff_norm]; simp⟩)
        (fun ω ↦ Z ω ⟨EuclideanSpace.single 0 1, by
          rw [mem_sphere_zero_iff_norm]; simp⟩)).operatorTrace := by
  obtain ⟨σ₀, -, hσ₀⟩ := norm_sq_integral_eq_const hZ
  let x₀ : 𝕊 d := ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm]; simp⟩
  have htr : (crossCovOp P (fun ω ↦ Z ω x₀) (fun ω ↦ Z ω x₀)).operatorTrace = σ₀ := by
    rw [← integral_norm_sq_eval_eq_const hZ x₀, (hσ₀ x₀).1]
  rw [htr]
  have h1 : (∫ ω, ‖fieldPathLp d Z ω‖ ^ 2 ∂P) = ∫ ω, ∫ x, ‖Z ω x‖ ^ 2 ∂σₛ d ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_memLp_Z hZ] with ω hω
    rw [fieldPathLp_of_memLp d Z hω, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hω.coeFn_toLp] with x hx; rw [hx]
  rw [h1, integral_integral_swap (integrable_prod_Z_norm_sq hZ)]
  simp_rw [(hσ₀ _).1]
  rw [integral_const, probReal_univ, one_smul]

/-- The $L^2(\mathbb{S}^d; \mathcal{H})$-valued sample path `fieldPathLp d Z` is centered:
$\mathbb{E}[Z] = 0$. -/
theorem integral_fieldPathLp_eq_zero [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) :
    ∫ ω, fieldPathLp d Z ω ∂P = 0 := by
  refine ext_inner_left ℝ fun f ↦ ?_
  have hhint := (memLp_fieldPathLp hZ).integrable one_le_two
  rw [← integral_inner hhint f, inner_zero_right]
  have hint_prod : Integrable (fun p : Ω × 𝕊 d ↦ ⟪f p.2, Z p.1 p.2⟫) (P.prod (σₛ d)) := by
    have hm : AEStronglyMeasurable (fun p : Ω × 𝕊 d ↦ ⟪f p.2, Z p.1 p.2⟫) (P.prod (σₛ d)) :=
      (continuous_inner.aestronglyMeasurable.comp_measurable
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd |>.prodMk
          hZ.measurable_uncurry)).congr (ae_of_all _ fun _ ↦ rfl)
    refine (((Lp.memLp f).integrable_norm_pow two_ne_zero).comp_snd P |>.add
      (integrable_prod_Z_norm_sq hZ)).mono' hm (ae_of_all _ fun p ↦ ?_)
    dsimp only [Pi.add_apply]
    have hcs : |⟪f p.2, Z p.1 p.2⟫| ≤ ‖f p.2‖ * ‖Z p.1 p.2‖ := abs_real_inner_le_norm _ _
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (‖f p.2‖ - ‖Z p.1 p.2‖)]
  have hlin : (fun ω : Ω ↦ ⟪f, fieldPathLp d Z ω⟫) =ᵐ[P]
      fun ω ↦ ∫ x, ⟪f x, Z ω x⟫ ∂σₛ d := by
    filter_upwards [ae_memLp_Z hZ] with ω hω
    rw [fieldPathLp_of_memLp d Z hω, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hω.coeFn_toLp] with x hx; rw [hx]
  rw [integral_congr_ae hlin, integral_integral_swap hint_prod]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [integral_inner ((hZ.memLp_eval x).integrable one_le_two) (f x),
    hZ.integral_eval_eq_zero x, inner_zero_right]

private lemma exists_measurable_covKernel [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (v u : H) :
    ∃ (K : ℝ → ℝ) (C : ℝ), Measurable K ∧ (∀ t ∈ Icc (-1 : ℝ) 1, |K t| ≤ C) ∧
      ∀ x y : 𝕊 d, ⟪crossCovOp P (fun ω ↦ Z ω x) (fun ω ↦ Z ω y) v, u⟫ =
        K ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  obtain ⟨R_iso, hR_iso⟩ := hZ.exists_isotropic_cov
  obtain ⟨σ₀, -, hσ₀⟩ := norm_sq_integral_eq_const hZ
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he_orth : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  let x₀ : 𝕊 d := ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩
  let γvec (t : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
    if _ : t ∈ Icc (-1 : ℝ) 1 then t • e₀ + √(1 - t ^ 2) • e₁ else e₀
  have hγ_norm (t : ℝ) : ‖γvec t‖ = 1 := by
    dsimp only [γvec]; split_ifs with ht
    · have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hsq : ‖t • e₀ + √(1 - t ^ 2) • e₁‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, he₀_norm, he₁_norm, mul_one, mul_one,
          inner_smul_left, inner_smul_right, he_orth, mul_zero, mul_zero,
          Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hnn]; ring
      exact (sq_eq_one_iff.mp hsq).resolve_right
        (by linarith [norm_nonneg (t • e₀ + √(1 - t ^ 2) • e₁)])
    · exact he₀_norm
  let γ (t : ℝ) : 𝕊 d := ⟨γvec t, mem_sphere_zero_iff_norm.mpr (hγ_norm t)⟩
  have hγ_meas : Measurable γ := by
    dsimp only [γ]
    refine Measurable.codRestrict ?_ fun t ↦ mem_sphere_zero_iff_norm.mpr (hγ_norm t)
    refine Measurable.ite measurableSet_Icc ?_ measurable_const
    exact (measurable_id.smul_const e₀).add
      (((measurable_const.sub (measurable_id.pow_const 2)).sqrt).smul_const e₁)
  have hγ_inner {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
      ⟪(x₀ : EuclideanSpace ℝ (Fin (d + 1))), (γ t : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t := by
    change ⟪e₀, γvec t⟫ = t
    dsimp only [γvec]
    rw [dite_eq_left ht, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he₀_norm, he_orth]
    ring
  let K (t : ℝ) : ℝ := ∫ ω, ⟪Z ω (γ t), v⟫ * ⟪Z ω x₀, u⟫ ∂P
  have hK_meas : Measurable K := by
    have hm_prod : StronglyMeasurable (fun p : ℝ × Ω ↦ ⟪Z p.2 (γ p.1), v⟫ * ⟪Z p.2 x₀, u⟫) := by
      have hm1 : Measurable fun p : ℝ × Ω ↦ Z p.2 (γ p.1) :=
        hZ.measurable_uncurry.comp (measurable_snd.prodMk (hγ_meas.comp measurable_fst))
      have hm2 : Measurable fun p : ℝ × Ω ↦ Z p.2 x₀ :=
        hZ.measurable_uncurry.comp (measurable_snd.prodMk measurable_const)
      exact ((continuous_inner.measurable.comp (hm1.prodMk measurable_const)).mul
        (continuous_inner.measurable.comp (hm2.prodMk measurable_const))).stronglyMeasurable
    exact hm_prod.integral_prod_right'.measurable
  refine ⟨K, σ₀ * ‖v‖ * ‖u‖, hK_meas, fun t _ ↦ (hσ₀ x₀).2 (γ t) v u, fun x y ↦ ?_⟩
  let t := ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫
  have ht : t ∈ Icc (-1 : ℝ) 1 :=
    ⟨neg_one_le_real_inner_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.2)
        (mem_sphere_zero_iff_norm.mp y.2),
      real_inner_le_one_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.2)
        (mem_sphere_zero_iff_norm.mp y.2)⟩
  rw [hR_iso x y]
  change ⟪(R_iso t) v, u⟫ = K t
  rw [← hγ_inner ht, ← hR_iso x₀ (γ t),
    inner_crossCovOp (hZ.memLp_eval x₀) (hZ.memLp_eval (γ t)) v u]
  simp only [K, hγ_inner ht]

private lemma integrable_triple_harmonicCoeff [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (Y₁ Y₂ : C(𝕊 d, ℝ)) (v u : H) :
    Integrable
      (fun q : Ω × 𝕊 d × 𝕊 d ↦ (Y₂ q.2.2 * ⟪Z q.1 q.2.2, v⟫) * (Y₁ q.2.1 * ⟪Z q.1 q.2.1, u⟫))
      (P.prod ((σₛ d).prod (σₛ d))) := by
  have hm : AEStronglyMeasurable (fun q : Ω × 𝕊 d × 𝕊 d ↦
      (Y₂ q.2.2 * ⟪Z q.1 q.2.2, v⟫) * (Y₁ q.2.1 * ⟪Z q.1 q.2.1, u⟫))
      (P.prod ((σₛ d).prod (σₛ d))) := by
    refine ((Y₂.continuous.measurable.comp (measurable_snd.comp measurable_snd)).mul ?_).mul
      ((Y₁.continuous.measurable.comp (measurable_fst.comp measurable_snd)).mul ?_)
      |>.aestronglyMeasurable
    · exact continuous_inner.measurable.comp
        ((hZ.measurable_uncurry.comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk measurable_const)
    · exact continuous_inner.measurable.comp
        ((hZ.measurable_uncurry.comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk measurable_const)
  have hint_sq1 : Integrable (fun q : Ω × 𝕊 d × 𝕊 d ↦ ‖Z q.1 q.2.1‖ ^ 2)
      (P.prod ((σₛ d).prod (σₛ d))) := by
    have h1 : Integrable (fun p : (Ω × 𝕊 d) × 𝕊 d ↦ ‖Z p.1.1 p.1.2‖ ^ 2)
        ((P.prod (σₛ d)).prod (σₛ d)) :=
      (integrable_prod_Z_norm_sq hZ).comp_fst (σₛ d)
    have hmp := (MeasureTheory.measurePreserving_prodAssoc P (σₛ d) (σₛ d)).symm
    exact (hmp.integrable_comp_emb
      (MeasurableEquiv.prodAssoc (α := Ω) (β := 𝕊 d) (γ := 𝕊 d)).symm.measurableEmbedding).mpr h1
      |>.congr (ae_of_all _ fun _ ↦ rfl)
  have hint_sq2 : Integrable (fun q : Ω × 𝕊 d × 𝕊 d ↦ ‖Z q.1 q.2.2‖ ^ 2)
      (P.prod ((σₛ d).prod (σₛ d))) := by
    have hmp : MeasurePreserving (fun q : Ω × 𝕊 d × 𝕊 d ↦ (q.1, q.2.2, q.2.1))
        (P.prod ((σₛ d).prod (σₛ d))) (P.prod ((σₛ d).prod (σₛ d))) :=
      MeasurePreserving.prod (.id P) Measure.measurePreserving_swap
    let e := MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ω)
      (MeasurableEquiv.prodComm (α := 𝕊 d) (β := 𝕊 d))
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hint_sq1
  let C₁ := ‖Y₂‖ * ‖v‖
  let C₂ := ‖Y₁‖ * ‖u‖
  refine ((hint_sq2.add hint_sq1).const_mul (C₁ * C₂)).mono' hm (ae_of_all _ fun q ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have hmul1 : |Y₂ q.2.2| * |⟪Z q.1 q.2.2, v⟫| ≤ C₁ * ‖Z q.1 q.2.2‖ := by
    calc |Y₂ q.2.2| * |⟪Z q.1 q.2.2, v⟫|
      _ ≤ ‖Y₂‖ * (‖Z q.1 q.2.2‖ * ‖v‖) :=
          mul_le_mul (Y₂.norm_coe_le_norm _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (norm_nonneg _)
      _ = C₁ * ‖Z q.1 q.2.2‖ := by dsimp only [C₁]; ring
  have hmul2 : |Y₁ q.2.1| * |⟪Z q.1 q.2.1, u⟫| ≤ C₂ * ‖Z q.1 q.2.1‖ := by
    calc |Y₁ q.2.1| * |⟪Z q.1 q.2.1, u⟫|
      _ ≤ ‖Y₁‖ * (‖Z q.1 q.2.1‖ * ‖u‖) :=
          mul_le_mul (Y₁.norm_coe_le_norm _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (norm_nonneg _)
      _ = C₂ * ‖Z q.1 q.2.1‖ := by dsimp only [C₂]; ring
  have hprod_le : (|Y₂ q.2.2| * |⟪Z q.1 q.2.2, v⟫|) * (|Y₁ q.2.1| * |⟪Z q.1 q.2.1, u⟫|) ≤
      (C₁ * C₂) * (‖Z q.1 q.2.2‖ * ‖Z q.1 q.2.1‖) := by
    calc (|Y₂ q.2.2| * |⟪Z q.1 q.2.2, v⟫|) * (|Y₁ q.2.1| * |⟪Z q.1 q.2.1, u⟫|)
      _ ≤ (C₁ * ‖Z q.1 q.2.2‖) * (C₂ * ‖Z q.1 q.2.1‖) :=
          mul_le_mul hmul1 hmul2 (by positivity) (by positivity)
      _ = (C₁ * C₂) * (‖Z q.1 q.2.2‖ * ‖Z q.1 q.2.1‖) := by ring
  have hsq_le : ‖Z q.1 q.2.2‖ * ‖Z q.1 q.2.1‖ ≤ ‖Z q.1 q.2.2‖ ^ 2 + ‖Z q.1 q.2.1‖ ^ 2 := by
    nlinarith [sq_nonneg (‖Z q.1 q.2.2‖ - ‖Z q.1 q.2.1‖)]
  exact hprod_le.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))

private lemma inner_harmonicCoeff_ae [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (r : ℕ) (k : Fin (sphericalHarmonicDim d r)) (w : H) :
    ∀ᵐ ω ∂P, ⟪harmonicCoeff d Z r k ω, w⟫ =
      ∫ x, sphericalHarmonicBasisFun d r k x * ⟪Z ω x, w⟫ ∂σₛ d := by
  filter_upwards [ae_memLp_Z hZ] with ω hω
  have hsm : Integrable (fun x ↦ sphericalHarmonicBasisFun d r k x • Z ω x) (σₛ d) :=
    (hω.integrable one_le_two).bdd_smul ‖sphericalHarmonicBasisFun d r k‖
      (sphericalHarmonicBasisFun d r k).continuous.aestronglyMeasurable
      (ae_of_all _ (sphericalHarmonicBasisFun d r k).norm_coe_le_norm)
  rw [harmonicCoeff, real_inner_comm]
  change (innerSL ℝ w) (∫ x, sphericalHarmonicBasisFun d r k x • Z ω x ∂σₛ d) = _
  rw [← (innerSL ℝ w).integral_comp_comm hsm]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [innerSL_apply_apply, inner_smul_right, real_inner_comm w (Z ω x)]

/-- Funk–Hecke eigen-action of the isotropic covariance on spherical harmonic coefficients:
$\langle \mathbb{E}[Z(x) \otimes_{\mathcal{H}} a_{l,m}] v, u \rangle
  = \lambda\,\mathcal{Y}_{l,m}(x)$. -/
theorem inner_crossCovOp_eval_harmonicCoeff [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (l : ℕ) (v u : H) :
    ∃ lam : ℝ, ∀ (x : 𝕊 d) (m : Fin (sphericalHarmonicDim d l)),
      ⟪crossCovOp P (fun ω ↦ Z ω x) (harmonicCoeff d Z l m) v, u⟫ =
        lam * sphericalHarmonicBasisFun d l m x := by
  obtain ⟨K, C, hK_meas, hK_bdd, hK_eq⟩ := exists_measurable_covKernel hd hZ v u
  obtain ⟨lam, hlam⟩ := funkHecke_sphericalHarmonicBasisFun hd l hK_meas hK_bdd
  refine ⟨lam, fun x m ↦ ?_⟩
  rw [inner_crossCovOp (hZ.memLp_eval x) (memLp_harmonicCoeff hZ l m) v u]
  have hLHS :
      (∫ ω, ⟪harmonicCoeff d Z l m ω, v⟫ * ⟪Z ω x, u⟫ ∂P) =
        ∫ ω, ∫ y, (sphericalHarmonicBasisFun d l m y * ⟪Z ω y, v⟫) * ⟪Z ω x, u⟫ ∂σₛ d ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [inner_harmonicCoeff_ae hZ l m v] with ω hω; rw [hω, ← integral_mul_const]
  have hint_prod : Integrable (Function.uncurry fun (ω : Ω) (y : 𝕊 d) ↦
      (sphericalHarmonicBasisFun d l m y * ⟪Z ω y, v⟫) * ⟪Z ω x, u⟫) (P.prod (σₛ d)) := by
    have hm : AEStronglyMeasurable (fun p : Ω × 𝕊 d ↦
        (sphericalHarmonicBasisFun d l m p.2 * ⟪Z p.1 p.2, v⟫) * ⟪Z p.1 x, u⟫)
        (P.prod (σₛ d)) :=
      (((sphericalHarmonicBasisFun d l m).continuous.measurable.comp measurable_snd).mul
        (continuous_inner.measurable.comp
          (hZ.measurable_uncurry.prodMk measurable_const))).mul
        (continuous_inner.measurable.comp
          ((hZ.measurable_uncurry.comp (measurable_fst.prodMk measurable_const)).prodMk
            measurable_const)) |>.aestronglyMeasurable
    have hx_sq : Integrable (fun p : Ω × 𝕊 d ↦ ‖Z p.1 x‖ ^ 2) (P.prod (σₛ d)) :=
      ((hZ.memLp_eval x).integrable_norm_pow two_ne_zero).comp_fst (σₛ d)
    let C₀ := ‖sphericalHarmonicBasisFun d l m‖ * (‖v‖ * ‖u‖)
    refine ((integrable_prod_Z_norm_sq hZ).add hx_sq |>.const_mul C₀).mono' hm
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hmul : (|sphericalHarmonicBasisFun d l m p.2| * |⟪Z p.1 p.2, v⟫|) * |⟪Z p.1 x, u⟫| ≤
        C₀ * (‖Z p.1 p.2‖ * ‖Z p.1 x‖) := by
      calc (|sphericalHarmonicBasisFun d l m p.2| * |⟪Z p.1 p.2, v⟫|) * |⟪Z p.1 x, u⟫|
        _ ≤ (‖sphericalHarmonicBasisFun d l m‖ * (‖Z p.1 p.2‖ * ‖v‖)) *
              (‖Z p.1 x‖ * ‖u‖) :=
            mul_le_mul (mul_le_mul ((sphericalHarmonicBasisFun d l m).norm_coe_le_norm p.2)
              (abs_real_inner_le_norm _ _) (abs_nonneg _) (norm_nonneg _))
              (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
        _ = C₀ * (‖Z p.1 p.2‖ * ‖Z p.1 x‖) := by dsimp only [C₀]; ring
    exact hmul.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (‖Z p.1 p.2‖ - ‖Z p.1 x‖)]) (by positivity))
  rw [hLHS, integral_integral_swap hint_prod]
  have hpt_y (y : 𝕊 d) :
      (∫ ω, (sphericalHarmonicBasisFun d l m y * ⟪Z ω y, v⟫) * ⟪Z ω x, u⟫ ∂P) =
        K ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
          sphericalHarmonicBasisFun d l m y := by
    have hrew : (fun ω ↦ (sphericalHarmonicBasisFun d l m y * ⟪Z ω y, v⟫) * ⟪Z ω x, u⟫) =
        fun ω ↦ sphericalHarmonicBasisFun d l m y * (⟪Z ω y, v⟫ * ⟪Z ω x, u⟫) := by ext ω; ring
    rw [hrew, integral_const_mul,
      ← inner_crossCovOp (hZ.memLp_eval x) (hZ.memLp_eval y) v u, hK_eq x y, mul_comm]
  simp_rw [hpt_y]; exact hlam x m

/-- Integral representation of
$\langle \mathbb{E}[a_{l,n} \otimes_{\mathcal{H}} a_{l',n'}] v, u \rangle$ against
$\mathcal{Y}_{l,n}(x)$. -/
theorem inner_harmonicCoeff_eq_integral_eval [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (l l' : ℕ)
    (n : Fin (sphericalHarmonicDim d l)) (n' : Fin (sphericalHarmonicDim d l')) (v u : H) :
    ⟪crossCovOp P (harmonicCoeff d Z l n) (harmonicCoeff d Z l' n') v, u⟫ =
      ∫ x : 𝕊 d, sphericalHarmonicBasisFun d l n x *
        ⟪crossCovOp P (fun ω ↦ Z ω x) (harmonicCoeff d Z l' n') v, u⟫ ∂σₛ d := by
  rw [inner_crossCovOp (memLp_harmonicCoeff hZ l n) (memLp_harmonicCoeff hZ l' n') v u]
  let Y := sphericalHarmonicBasisFun d l n
  let Y' := sphericalHarmonicBasisFun d l' n'
  have hLHS_eq : ∫ ω, ⟪harmonicCoeff d Z l' n' ω, v⟫ * ⟪harmonicCoeff d Z l n ω, u⟫ ∂P =
      ∫ ω, ∫ p : 𝕊 d × 𝕊 d, (Y' p.2 * ⟪Z ω p.2, v⟫) * (Y p.1 * ⟪Z ω p.1, u⟫)
        ∂((σₛ d).prod (σₛ d)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [inner_harmonicCoeff_ae hZ l' n' v, inner_harmonicCoeff_ae hZ l n u] with ω hv hu
    rw [hv, hu, ← integral_prod_mul (fun y ↦ Y' y * ⟪Z ω y, v⟫) (fun x ↦ Y x * ⟪Z ω x, u⟫)]
    exact (MeasureTheory.integral_prod_swap (μ := σₛ d) (ν := σₛ d)
      (fun p : 𝕊 d × 𝕊 d ↦ (Y' p.1 * ⟪Z ω p.1, v⟫) * (Y p.2 * ⟪Z ω p.2, u⟫))).symm
  have hint_P_prod := integrable_triple_harmonicCoeff hZ Y Y' v u
  have hint_prod_P : Integrable (Function.uncurry fun (x y : 𝕊 d) ↦
      ∫ ω, (Y' y * ⟪Z ω y, v⟫) * (Y x * ⟪Z ω x, u⟫) ∂P) ((σₛ d).prod (σₛ d)) :=
    hint_P_prod.swap.integral_prod_left
  calc ∫ ω, ⟪harmonicCoeff d Z l' n' ω, v⟫ * ⟪harmonicCoeff d Z l n ω, u⟫ ∂P
    _ = ∫ ω, ∫ p : 𝕊 d × 𝕊 d, (Y' p.2 * ⟪Z ω p.2, v⟫) * (Y p.1 * ⟪Z ω p.1, u⟫)
          ∂((σₛ d).prod (σₛ d)) ∂P := hLHS_eq
    _ = ∫ p : 𝕊 d × 𝕊 d, ∫ ω, (Y' p.2 * ⟪Z ω p.2, v⟫) * (Y p.1 * ⟪Z ω p.1, u⟫) ∂P
          ∂((σₛ d).prod (σₛ d)) := integral_integral_swap hint_P_prod
    _ = ∫ x : 𝕊 d, ∫ y : 𝕊 d,
          ∫ ω, (Y' y * ⟪Z ω y, v⟫) * (Y x * ⟪Z ω x, u⟫) ∂P ∂σₛ d ∂σₛ d :=
        integral_prod _ hint_prod_P
    _ = ∫ x : 𝕊 d, Y x * ⟪crossCovOp P (fun ω ↦ Z ω x) (harmonicCoeff d Z l' n') v, u⟫ ∂σₛ d := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [inner_crossCovOp (hZ.memLp_eval x) (memLp_harmonicCoeff hZ l' n') v u]
        have hinner : (∫ ω, ⟪harmonicCoeff d Z l' n' ω, v⟫ * ⟪Z ω x, u⟫ ∂P) =
            ∫ ω, ∫ y, (Y' y * ⟪Z ω y, v⟫) * ⟪Z ω x, u⟫ ∂σₛ d ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [inner_harmonicCoeff_ae hZ l' n' v] with ω hv
          rw [hv, ← integral_mul_const]
        have hint_xy : Integrable (Function.uncurry fun (ω : Ω) (y : 𝕊 d) ↦
            (Y' y * ⟪Z ω y, v⟫) * ⟪Z ω x, u⟫) (P.prod (σₛ d)) := by
          have hm : AEStronglyMeasurable (fun p : Ω × 𝕊 d ↦
              (Y' p.2 * ⟪Z p.1 p.2, v⟫) * ⟪Z p.1 x, u⟫) (P.prod (σₛ d)) :=
            ((Y'.continuous.measurable.comp measurable_snd).mul
              (continuous_inner.measurable.comp
                (hZ.measurable_uncurry.prodMk measurable_const))).mul
              (continuous_inner.measurable.comp
                ((hZ.measurable_uncurry.comp (measurable_fst.prodMk measurable_const)).prodMk
                  measurable_const)) |>.aestronglyMeasurable
          have hx_sq : Integrable (fun p : Ω × 𝕊 d ↦ ‖Z p.1 x‖ ^ 2) (P.prod (σₛ d)) :=
            ((hZ.memLp_eval x).integrable_norm_pow two_ne_zero).comp_fst (σₛ d)
          let C₀ := ‖Y'‖ * (‖v‖ * ‖u‖)
          refine ((integrable_prod_Z_norm_sq hZ).add hx_sq |>.const_mul C₀).mono' hm
            (ae_of_all _ fun p ↦ ?_)
          dsimp only [Function.uncurry, Pi.add_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hmul : (|Y' p.2| * |⟪Z p.1 p.2, v⟫|) * |⟪Z p.1 x, u⟫| ≤
              C₀ * (‖Z p.1 p.2‖ * ‖Z p.1 x‖) := by
            calc (|Y' p.2| * |⟪Z p.1 p.2, v⟫|) * |⟪Z p.1 x, u⟫|
              _ ≤ (‖Y'‖ * (‖Z p.1 p.2‖ * ‖v‖)) * (‖Z p.1 x‖ * ‖u‖) :=
                  mul_le_mul (mul_le_mul (Y'.norm_coe_le_norm p.2)
                    (abs_real_inner_le_norm _ _) (abs_nonneg _) (norm_nonneg _))
                    (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
              _ = C₀ * (‖Z p.1 p.2‖ * ‖Z p.1 x‖) := by dsimp only [C₀]; ring
          exact hmul.trans (mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (‖Z p.1 p.2‖ - ‖Z p.1 x‖)]) (by positivity))
        rw [hinner, integral_integral_swap hint_xy, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)

private lemma crossCovOp_harmonicCoeff_aux [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (l l' : ℕ)
    (m : Fin (sphericalHarmonicDim d l)) (m' : Fin (sphericalHarmonicDim d l')) (v u : H) :
    ⟪crossCovOp P (harmonicCoeff d Z l m) (harmonicCoeff d Z l' m') v, u⟫ =
      if (⟨l, m⟩ : Σ k, Fin (sphericalHarmonicDim d k)) = ⟨l', m'⟩ then
        ⟪isotropicSchoenbergOp P hd Z l v, u⟫
      else 0 := by
  obtain ⟨lam, hlam⟩ := inner_crossCovOp_eval_harmonicCoeff hd hZ l' v u
  have heval (n : Fin (sphericalHarmonicDim d l)) (n' : Fin (sphericalHarmonicDim d l')) :
      ⟪crossCovOp P (harmonicCoeff d Z l n) (harmonicCoeff d Z l' n') v, u⟫ =
        if (⟨l, n⟩ : Σ k, Fin (sphericalHarmonicDim d k)) = ⟨l', n'⟩ then lam else 0 := by
    rw [inner_harmonicCoeff_eq_integral_eval hZ l l' n n' v u]
    simp_rw [hlam _ n']
    rw [show (fun x : 𝕊 d ↦ sphericalHarmonicBasisFun d l n x *
        (lam * sphericalHarmonicBasisFun d l' n' x)) =
        fun x ↦ lam * (sphericalHarmonicBasisFun d l n x * sphericalHarmonicBasisFun d l' n' x) by
          ext x; ring,
      integral_const_mul, integral_sphericalHarmonicBasisFun_mul]
    split_ifs <;> ring
  have hmain := heval m m'
  by_cases hlm : (⟨l, m⟩ : Σ k, Fin (sphericalHarmonicDim d k)) = ⟨l', m'⟩
  · cases hlm
    let m0 : Fin (sphericalHarmonicDim d l) := ⟨0, one_le_sphericalHarmonicDim hd l⟩
    have h0 := heval m0 m0
    simp only [↓reduceIte] at hmain h0
    rw [ite_eq_left rfl, hmain, ← h0]; rfl
  · rw [ite_eq_right hlm] at hmain ⊢; exact hmain

/-- **Theorem 2.1 (Orthogonality and spectral covariance of spherical harmonic coefficients,
Eq. (4))**: for an isotropic $\mathcal{H}$-valued spherical random field on $\mathbb{S}^d$
($d \ge 1$), the coefficients $a_{l,m}$ satisfy
$\mathbb{E}[a_{l,m} \otimes_{\mathcal{H}} a_{l',m'}] = b_l\,\delta_{l,l'}\,\delta_{m,m'}$, where
$b_l = \text{isotropicSchoenbergOp}\,P\,hd\,Z\,l$. -/
theorem crossCovOp_harmonicCoeff [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H} (hZ : IsIsotropicSphericalField P d Z)
    (l l' : ℕ) (m : Fin (sphericalHarmonicDim d l)) (m' : Fin (sphericalHarmonicDim d l')) :
    crossCovOp P (harmonicCoeff d Z l m) (harmonicCoeff d Z l' m') =
      if (⟨l, m⟩ : Σ k, Fin (sphericalHarmonicDim d k)) = ⟨l', m'⟩ then
        isotropicSchoenbergOp P hd Z l
      else 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [crossCovOp_harmonicCoeff_aux hd hZ l l' m m' v u]
  split_ifs <;> simp

/-- Expected squared norm of each spherical harmonic coefficient:
$\mathbb{E}\|a_{l,m}\|^2 = \mathrm{tr}(b_l)$. -/
theorem integral_norm_sq_harmonicCoeff [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
    ∫ ω, ‖harmonicCoeff d Z l m ω‖ ^ 2 ∂P = (isotropicSchoenbergOp P hd Z l).operatorTrace := by
  have hcc := crossCovOp_harmonicCoeff hd hZ l l m m
  simp only [↓reduceIte] at hcc
  rw [← hcc, operatorTrace_crossCovOp_self_eq_integral (memLp_harmonicCoeff hZ l m)
    (integral_harmonicCoeff_eq_zero hZ l m)]

/-- Expected squared norm of the degree-$l$ spherical projection:
$\mathbb{E}\|P_l(Z)\|_{L^2}^2 = h(l)\,\mathrm{tr}(b_l)$. -/
theorem integral_norm_sq_sphereProj_fieldPathLp [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) (l : ℕ) :
    ∫ ω, ‖sphereProj d l (fieldPathLp d Z ω)‖ ^ 2 ∂P =
      (sphericalHarmonicDim d l : ℝ) * (isotropicSchoenbergOp P hd Z l).operatorTrace := by
  have hnorm_l : (fun ω ↦ ‖sphereProj d l (fieldPathLp d Z ω)‖ ^ 2) =ᵐ[P]
      fun ω ↦ ∑ m : Fin (sphericalHarmonicDim d l), ‖harmonicCoeff d Z l m ω‖ ^ 2 := by
    filter_upwards [ae_memLp_Z hZ,
      ae_all_iff.mpr (harmonicEvalFunctional_fieldPathLp_ae hZ l)] with ω _ hev
    rw [norm_sphereProj_sq_eq_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [hev m]
  rw [integral_congr_ae hnorm_l,
    integral_finsetSum _ fun m _ ↦ (memLp_harmonicCoeff hZ l m).integrable_norm_pow two_ne_zero]
  simp_rw [integral_norm_sq_harmonicCoeff hd hZ l]; simp

/-- Trace-class and positivity properties of `isotropicSchoenbergOp P hd Z l`, proving that
$\{b_l\}_{l \ge 0}$ is a $d$-functional Schoenberg operator sequence. -/
theorem isSchoenbergOperatorSeq_isotropicSchoenbergOp [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {Z : Ω → 𝕊 d → H}
    (hZ : IsIsotropicSphericalField P d Z) :
    IsSchoenbergOperatorSeq d (isotropicSchoenbergOp P hd Z) := by
  have hpos (l : ℕ) : (isotropicSchoenbergOp P hd Z l).IsPositive := by
    rw [isotropicSchoenbergOp, crossCovOp_self_eq_centeredCovarianceOperator
      (memLp_harmonicCoeff hZ l _) (integral_harmonicCoeff_eq_zero hZ l _)]
    exact isPositive_centeredCovarianceOperator _
  have htc (l : ℕ) :
      isotropicSchoenbergOp P hd Z l ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
    let a0 := harmonicCoeff d Z l ⟨0, one_le_sphericalHarmonicDim hd l⟩
    have ha0 := memLp_harmonicCoeff hZ l ⟨0, one_le_sphericalHarmonicDim hd l⟩
    rw [isotropicSchoenbergOp, crossCovOp_self_eq_centeredCovarianceOperator ha0
      (integral_harmonicCoeff_eq_zero hZ l _)]
    have hmap : MemLp id 2 (P.map a0) :=
      (memLp_map_measure_iff aestronglyMeasurable_id ha0.aestronglyMeasurable.aemeasurable).mpr ha0
    exact centeredCovarianceOperator_mem_traceClass hmap
  have hsumm : Summable fun l : ℕ ↦
      (sphericalHarmonicDim d l : ℝ) * (isotropicSchoenbergOp P hd Z l).operatorTrace := by
    refine summable_of_sum_le (c := ∫ ω, ‖fieldPathLp d Z ω‖ ^ 2 ∂P)
      (fun l ↦ mul_nonneg (Nat.cast_nonneg _) (operatorTrace_nonneg_of_isPositive (hpos l)))
      fun F ↦ ?_
    have hsum_F : ∑ l ∈ F, (sphericalHarmonicDim d l : ℝ) *
        (isotropicSchoenbergOp P hd Z l).operatorTrace =
        ∫ ω, ∑ l ∈ F, ‖sphereProj d l (fieldPathLp d Z ω)‖ ^ 2 ∂P := by
      rw [integral_finsetSum F fun l _ ↦ integrable_norm_sq_sphereProj_fieldPathLp hZ l]
      exact Finset.sum_congr rfl fun l _ ↦ (integral_norm_sq_sphereProj_fieldPathLp hd hZ l).symm
    rw [hsum_F]
    refine integral_mono
      (integrable_finsetSum F fun l _ ↦ integrable_norm_sq_sphereProj_fieldPathLp hZ l)
      ((memLp_fieldPathLp hZ).integrable_norm_pow two_ne_zero) fun ω ↦ ?_
    exact sum_le_hasSum F (fun _ _ ↦ sq_nonneg _) (hasSum_norm_sphereProj_sq d (fieldPathLp d Z ω))
  exact ⟨hpos, htc, hsumm⟩

end IsotropicSphericalFields

end Papers.arxiv_2511_23008
