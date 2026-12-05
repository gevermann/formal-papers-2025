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

public import Papers.arxiv_2501_11206.DistributionRKHS
public import Papers.arxiv_2501_11206.OneDimPowerSeriesDist

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Distributional Realization of Smooth Bochner-Fourier Kernels

Formalization of Theorem 4.1, together with the Fourier-analytic `L¹` Bochner
kernel realization on `EuclideanSpace ℝ (Fin d)` and a concrete Gaussian witness, in Lean with
standard axioms:

1. **Smooth RKHS Distributional Feature Theorem**: for any smooth
   positive-definite kernel `K : Ω × Ω → ℂ` on `Ω : Opens (EuclideanSpace ℝ (Fin d))`, any
   orthonormal basis `{f_n}` of `KernelRKHS K hK`, and any orthonormal basis `{D_n}` of
   `DistKernelHilbert K hK hKsmooth`, every `f_n` is `C^∞` on `Ω`, the feature series
   `φ(x) = ∑' n, conj (f_n x) • D_n` (and `∑' n, f_n x • D_n` when `K` is real-valued) converges
   unconditionally in `DistKernelHilbert K hK hKsmooth`, and realizes `K`.
2. **Smooth Bochner–Fourier Kernels**: for a nonnegative density
   `f : EuclideanSpace ℝ (Fin d) → ℝ` with polynomial moments `‖ξ‖^k f(ξ)` integrable for every
   `k : ℕ`, `fourierKernel f x y = ∫ ξ, exp (I * ⟪x - y, ξ⟫) * f ξ` is positive definite and
   `C^∞` (`IsSmoothKernel`), its reproducing vectors map isometrically onto the plane waves
   `ξ ↦ e^{-i ⟪x, ξ⟫}` in `Lp ℂ 2 (fourierDensityMeasure f)`, and its distributional Hilbert
   space `DistKernelHilbert (fourierKernel f) _ _` realizes `fourierKernel f` via any ONB
   `{D_n}`.
3. **Concrete Non-Degenerate Gaussian Witness**: on `Ω = openInterval1D 1` in `d = 1`, the
   Gaussian density `ξ ↦ exp (-ξ² / 2)` satisfies all hypotheses (`0 ≤ f`, all polynomial moments
   integrable), yielding `fourierKernel_gaussian1D`, `isPosDefKernel_fourierKernel_gaussian1D`,
   `isSmoothKernel_fourierKernel_gaussian1D`, and a concrete distributional feature map realization.

## Main declarations

* `Papers.arxiv_2501_11206.smoothRKHSBasis_contDiff`: every ONB element of `KernelRKHS K hK`
  is `C^∞` when `K` is smooth.
* `Papers.arxiv_2501_11206.thm_d1_distributional_feature_realization` and
  `Papers.arxiv_2501_11206.thm_d1_real_distributional_feature_realization`: full statements of
  Theorem 4.1.
* `Papers.arxiv_2501_11206.fourierDensityMeasure`, `Papers.arxiv_2501_11206.fourierKernel`,
  `Papers.arxiv_2501_11206.isPosDefKernel_fourierKernel`,
  `Papers.arxiv_2501_11206.isSmoothKernel_fourierKernel`,
  `Papers.arxiv_2501_11206.fourierPlanewave`,
  `Papers.arxiv_2501_11206.fourierRKHSIsometryToL2`,
  `Papers.arxiv_2501_11206.isFeatureMap_fourierDistFeatureMap`.
* `Papers.arxiv_2501_11206.gaussian1DDensity`,
  `Papers.arxiv_2501_11206.fourierKernel_gaussian1D`.

## Source correspondence

* `\label{sec:4}`, `\label{thm:d1}`:
  * Smoothness of ONB elements and realization `φ(x) = ∑_n f_n(x) D_n`:
    `smoothRKHSBasis_contDiff`, `thm_d1_distributional_feature_realization`,
    `thm_d1_real_distributional_feature_realization`,
    `thm_d1_exists_onb_distributional_realization`.
  * Fourier-transform Bochner kernels & `L²(f(ξ) dξ)` realization:
    `fourierDensityMeasure`, `fourierKernel`, `isPosDefKernel_fourierKernel`,
    `isSmoothKernel_fourierKernel`, `fourierRKHSIsometryToL2`,
    `isFeatureMap_fourierDistFeatureMap`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ComplexOrder ContDiff Distributions ENNReal InnerProductSpace
  NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11206

/-! ### 1. Full statement of Theorem 4.1 -/

section TheoremD1

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ι : Type*}

/-- Every element `f n` of an orthonormal basis `f` of `KernelRKHS K hK` is `C^∞` on `Ω` when `K`
is smooth. -/
theorem smoothRKHSBasis_contDiff {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K)
    (hKsmooth : IsSmoothKernel K) (f : HilbertBasis ι ℂ (KernelRKHS K hK)) (n : ι) :
    (∃ φ : SmoothMap Ω ℂ, ∀ x : Ω, φ x = f n x) ∧
      ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦
        (kernelRKHSToSmoothMapCLM hK hKsmooth (f n)).extend x) (Ω : Set _) := by
  let ψ := kernelRKHSToSmoothMapCLM hK hKsmooth (f n)
  exact ⟨⟨ψ, fun x ↦ kernelRKHSToSmoothMapCLM_apply hK hKsmooth (f n) x⟩, ψ.contDiffOn_extend⟩

/-- **Theorem 4.1**: Given a smooth positive-definite kernel `K` on `Ω × Ω`,
an orthonormal basis `{f_n}` of `KernelRKHS K hK`, and an orthonormal basis `{D_n}` of
`DistKernelHilbert K hK hKsmooth`, each `f_n` is smooth on `Ω`, the vector
`φ(x) = ∑' n, conj (f_n x) • D_n` converges in `DistKernelHilbert K hK hKsmooth`, and
`(φ, DistKernelHilbert K hK hKsmooth)` is a feature space realizing `K`. -/
theorem thm_d1_distributional_feature_realization {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K)
    (hKsmooth : IsSmoothKernel K) (f : HilbertBasis ι ℂ (KernelRKHS K hK))
    (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth)) :
    (∀ n : ι, ∃ ψ : SmoothMap Ω ℂ, ∀ x : Ω, ψ x = f n x) ∧
      (∀ x : Ω, HasSum (fun n : ι ↦ conj (f n x) • D n) (distFeatureMap f D x)) ∧
      IsFeatureMap K (distFeatureMap f D) := by
  refine ⟨fun n ↦ (smoothRKHSBasis_contDiff hK hKsmooth f n).1,
    fun x ↦ hasSum_distFeatureMap f D x, ?_⟩
  exact isFeatureMap_distFeatureMap
    (funext fun x ↦ funext fun y ↦ scalarKernel_kernelRKHS K hK x y) f D

/-- **Theorem 4.1, real-kernel un-conjugated form**: when `K` is real-valued
(`∀ x y, (K x y).im = 0`), the un-conjugated series `φ(x) = ∑' n, f_n(x) • D_n` converges in
`DistKernelHilbert K hK hKsmooth` and realizes `K`. -/
theorem thm_d1_real_distributional_feature_realization {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K)
    (hKsmooth : IsSmoothKernel K) (hreal : ∀ x y : Ω, (K x y).im = 0)
    (f : HilbertBasis ι ℂ (KernelRKHS K hK))
    (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth)) :
    (∀ n : ι, ∃ ψ : SmoothMap Ω ℂ, ∀ x : Ω, ψ x = f n x) ∧
      (∀ x : Ω, HasSum (fun n : ι ↦ f n x • D n) (rawDistFeatureMap f D x)) ∧
      IsFeatureMap K (rawDistFeatureMap f D) := by
  refine ⟨fun n ↦ (smoothRKHSBasis_contDiff hK hKsmooth f n).1,
    fun x ↦ hasSum_rawDistFeatureMap f D x, ?_⟩
  exact isFeatureMap_rawDistFeatureMap_of_im_eq_zero
    (funext fun x ↦ funext fun y ↦ scalarKernel_kernelRKHS K hK x y) f D hreal

/-- Transferring any orthonormal basis `f` of `KernelRKHS K hK` along the canonical unitary
isomorphism `distKernelHilbertEquivKernelRKHS` yields an orthonormal basis `D` of
`DistKernelHilbert K hK hKsmooth` such that `distFeatureMap f D` realizes `K`. -/
theorem thm_d1_exists_onb_distributional_realization {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K)
    (hKsmooth : IsSmoothKernel K) (f : HilbertBasis ι ℂ (KernelRKHS K hK)) :
    ∃ D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth),
      IsFeatureMap K (distFeatureMap f D) ∧
      ∀ x : Ω, HasSum (fun n : ι ↦ conj (f n x) • D n) (distFeatureMap f D x) := by
  let D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth) :=
    HilbertBasis.ofRepr ((distKernelHilbertEquivKernelRKHS K hK hKsmooth).trans f.repr)
  exact ⟨D,
    (thm_d1_distributional_feature_realization hK hKsmooth f D).2.2,
    (thm_d1_distributional_feature_realization hK hKsmooth f D).2.1⟩

end TheoremD1

/-! ### 2. Smooth Bochner–Fourier Kernels `K_f(x, y) = ∫ exp (i ⟪x - y, ξ⟫) f(ξ) dξ` -/

section FourierBochnerKernel

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Weighted measure `μ_f(dξ) = f(ξ) dξ` on `EuclideanSpace ℝ (Fin d)` associated with a
nonnegative density `f : EuclideanSpace ℝ (Fin d) → ℝ`. -/
@[expose]
def fourierDensityMeasure (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun ξ ↦ ENNReal.ofReal (f ξ)

/-- Definitional unfolding of `fourierDensityMeasure`. -/
theorem fourierDensityMeasure_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    fourierDensityMeasure f = volume.withDensity fun ξ ↦ ENNReal.ofReal (f ξ) := rfl

/-- Fourier transform kernel `K_f(x, y) = ∫_ξ e^{i ⟪x - y, ξ⟫} f(ξ) dξ` on `Ω`. -/
@[expose]
def fourierKernel (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : Ω) : ℂ :=
  ∫ ξ : EuclideanSpace ℝ (Fin d),
    Complex.exp (Complex.I * (⟪x.1 - y.1, ξ⟫_ℝ : ℂ)) * (f ξ : ℂ)

/-- Definitional unfolding of `fourierKernel`. -/
theorem fourierKernel_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : Ω) :
    fourierKernel f x y =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (⟪x.1 - y.1, ξ⟫_ℝ : ℂ)) * (f ξ : ℂ) := rfl

@[simp, grind =]
theorem fourierKernel_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : Ω) :
    fourierKernel f x y =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (⟪x.1 - y.1, ξ⟫_ℝ : ℂ)) * (f ξ : ℂ) := rfl

/-- Plane-wave character `ξ ↦ e^{-i ⟪x, ξ⟫}` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def fourierPlanewaveFun (x : EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ))

/-- Definitional unfolding of `fourierPlanewaveFun`. -/
theorem fourierPlanewaveFun_def (x ξ : EuclideanSpace ℝ (Fin d)) :
    fourierPlanewaveFun x ξ = Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := rfl

/-- Evaluation formula for `fourierPlanewaveFun`. -/
@[simp, grind =]
theorem fourierPlanewaveFun_apply (x ξ : EuclideanSpace ℝ (Fin d)) :
    fourierPlanewaveFun x ξ = Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := rfl

private lemma norm_fourierPlanewaveFun (x ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fourierPlanewaveFun x ξ‖ = 1 := by
  rw [fourierPlanewaveFun, Complex.norm_exp]
  have hre : (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero]

private lemma fourierPlanewaveFun_mul_conj (x y ξ : EuclideanSpace ℝ (Fin d)) :
    conj (fourierPlanewaveFun x ξ) * fourierPlanewaveFun y ξ =
      Complex.exp (Complex.I * (⟪x - y, ξ⟫_ℝ : ℂ)) := by
  simp only [fourierPlanewaveFun, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, neg_neg, ← Complex.exp_add]
  congr 1
  rw [inner_sub_left, Complex.ofReal_sub]
  ring

private lemma aestronglyMeasurable_fourierPlanewaveFun (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fourierPlanewaveFun x) (fourierDensityMeasure f) := by
  have hcont : Continuous (fourierPlanewaveFun x) := by
    refine Complex.continuous_exp.comp (continuous_const.mul ?_)
    exact Complex.continuous_ofReal.comp ((innerSL ℝ x).continuous)
  exact hcont.aestronglyMeasurable

/-- Membership of the plane wave `fourierPlanewaveFun x` in `L²(μ_f)`. -/
theorem memLp_fourierPlanewaveFun {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : Integrable f) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fourierPlanewaveFun x) 2 (fourierDensityMeasure f) := by
  have : IsFiniteMeasure (fourierDensityMeasure f) := by
    refine ⟨?_⟩
    rw [fourierDensityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hf_int.lintegral_lt_top
  exact MemLp.mono' (memLp_const (1 : ℝ)) (aestronglyMeasurable_fourierPlanewaveFun f x)
    (ae_of_all _ fun ξ ↦ (norm_fourierPlanewaveFun x ξ).le)

/-- Bundled plane-wave vector `ξ ↦ e^{-i ⟪x, ξ⟫}` in `Lp ℂ 2 (fourierDensityMeasure f)`. -/
@[expose]
def fourierPlanewave {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hf_nn : ∀ ξ, 0 ≤ f ξ) (hf_int : Integrable f) (x : Ω) :
    Lp ℂ 2 (fourierDensityMeasure f) :=
  (memLp_fourierPlanewaveFun hf_int x.1).toLp (fourierPlanewaveFun x.1)

/-- Inner product of two plane waves in `Lp ℂ 2 (fourierDensityMeasure f)` equals
`fourierKernel f x y`. -/
theorem inner_fourierPlanewave {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ ξ, 0 ≤ f ξ) (hf_int : Integrable f) (x y : Ω) :
    ⟪fourierPlanewave hf_nn hf_int x, fourierPlanewave hf_nn hf_int y⟫_ℂ =
      fourierKernel f x y := by
  rw [L2.inner_def]
  have hcongr : (fun ξ ↦ ⟪(fourierPlanewave hf_nn hf_int x : _ → ℂ) ξ,
      (fourierPlanewave hf_nn hf_int y : _ → ℂ) ξ⟫_ℂ) =ᵐ[fourierDensityMeasure f]
      fun ξ ↦ Complex.exp (Complex.I * (⟪x.1 - y.1, ξ⟫_ℝ : ℂ)) := by
    have hx := (memLp_fourierPlanewaveFun hf_int x.1).coeFn_toLp
    have hy := (memLp_fourierPlanewaveFun hf_int y.1).coeFn_toLp
    filter_upwards [hx, hy] with ξ hxξ hyξ
    rw [RCLike.inner_apply]
    change (fourierPlanewave hf_nn hf_int y : _ → ℂ) ξ *
      conj ((fourierPlanewave hf_nn hf_int x : _ → ℂ) ξ) = _
    have hx' : (fourierPlanewave hf_nn hf_int x : _ → ℂ) ξ = fourierPlanewaveFun x.1 ξ := hxξ
    have hy' : (fourierPlanewave hf_nn hf_int y : _ → ℂ) ξ = fourierPlanewaveFun y.1 ξ := hyξ
    rw [hx', hy', mul_comm]
    exact fourierPlanewaveFun_mul_conj x.1 y.1 ξ
  rw [integral_congr_ae hcongr, fourierDensityMeasure_def]
  have hmeas_dens : AEMeasurable (fun ξ ↦ ENNReal.ofReal (f ξ)) volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      hf_int.aestronglyMeasurable.aemeasurable
  let g := hmeas_dens.mk (fun ξ ↦ ENNReal.ofReal (f ξ))
  have hg_ae : (fun ξ ↦ ENNReal.ofReal (f ξ)) =ᵐ[volume] g := hmeas_dens.ae_eq_mk
  have hg_meas : Measurable g := hmeas_dens.measurable_mk
  have hwd : volume.withDensity (fun ξ ↦ ENNReal.ofReal (f ξ)) = volume.withDensity g :=
    withDensity_congr_ae hg_ae
  rw [hwd, integral_withDensity_eq_integral_toReal_smul hg_meas]
  · have hae_eq :
        (fun ξ ↦ (g ξ).toReal • Complex.exp (Complex.I * (⟪x.1 - y.1, ξ⟫_ℝ : ℂ))) =ᵐ[volume]
          fun ξ ↦ Complex.exp (Complex.I * (⟪x.1 - y.1, ξ⟫_ℝ : ℂ)) * (f ξ : ℂ) := by
      filter_upwards [hg_ae] with ξ hξ
      rw [← hξ, ENNReal.toReal_ofReal (hf_nn ξ), Complex.real_smul, mul_comm]
    exact integral_congr_ae hae_eq
  · filter_upwards [hg_ae] with ξ hξ
    rw [← hξ]
    exact ENNReal.ofReal_lt_top

/-- Positive definiteness of `fourierKernel f` for any nonnegative `f ∈ L¹(ℝ^d)`. -/
theorem isPosDefKernel_fourierKernel {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ ξ, 0 ≤ f ξ) (hf_int : Integrable f) :
    IsPosDefKernel (fourierKernel (Ω := Ω) f) := by
  have hfm : IsFeatureMap (fourierKernel (Ω := Ω) f) (fourierPlanewave hf_nn hf_int) :=
    isFeatureMap_iff.mpr fun x y ↦ (inner_fourierPlanewave hf_nn hf_int x y).symm
  exact hfm.isPosDefKernel

/-- When `f` is even (`∀ ξ, f (-ξ) = f ξ`), `fourierKernel f` is real-valued. -/
theorem im_fourierKernel_of_even {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_even : ∀ ξ, f (-ξ) = f ξ) (x y : Ω) :
    (fourierKernel f x y).im = 0 := by
  rw [fourierKernel_def]
  have hconj : conj (∫ ξ, Complex.exp (Complex.I * (⟪x.1 - y.1, ξ⟫_ℝ : ℂ)) * (f ξ : ℂ)) =
      ∫ ξ, Complex.exp (Complex.I * (⟪x.1 - y.1, ξ⟫_ℝ : ℂ)) * (f ξ : ℂ) := by
    rw [← integral_conj]
    have hfun : (fun ξ ↦ conj (Complex.exp (Complex.I * (⟪x.1 - y.1, ξ⟫_ℝ : ℂ)) * (f ξ : ℂ))) =
        fun ξ ↦ Complex.exp (Complex.I * (⟪x.1 - y.1, -ξ⟫_ℝ : ℂ)) * (f (-ξ) : ℂ) := by
      ext ξ
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal, hf_even ξ, inner_neg_right, Complex.ofReal_neg]
      ring_nf
    rw [hfun]
    have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        volume volume := Measure.measurePreserving_neg volume
    exact hmp.integral_comp (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
      (fun ξ ↦ Complex.exp (Complex.I * (⟪x.1 - y.1, ξ⟫_ℝ : ℂ)) * (f ξ : ℂ))
  exact Complex.conj_eq_iff_im.mp hconj

/-- Smoothness (`IsSmoothKernel`) of `fourierKernel f` when `f : EuclideanSpace ℝ (Fin d) → ℝ` has
integrable polynomial moments `‖ξ‖^n * ‖f ξ‖` for every `n : ℕ`. -/
theorem isSmoothKernel_fourierKernel {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_mom : ∀ n : ℕ, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ n * ‖f ξ‖)) :
    IsSmoothKernel (fourierKernel (Ω := Ω) f) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    -(1 / (2 * Real.pi)) • (innerSL ℝ)
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ (f ξ : ℂ)
  let Φ : EuclideanSpace ℝ (Fin d) → ℂ :=
    VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ g
  have hΦ_eq : ∀ w : EuclideanSpace ℝ (Fin d),
      Φ w = ∫ ξ : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (⟪w, ξ⟫_ℝ : ℂ)) * (f ξ : ℂ) := fun w ↦ by
    change ∫ ξ : EuclideanSpace ℝ (Fin d), Real.fourierChar (-L.toLinearMap₁₂ ξ w) • g ξ = _
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have harg : (2 * Real.pi * -(L.toLinearMap₁₂ ξ w) : ℝ) = ⟪w, ξ⟫_ℝ := by
      change 2 * Real.pi * -((-(1 / (2 * Real.pi)) * ⟪ξ, w⟫_ℝ)) = ⟪w, ξ⟫_ℝ
      rw [real_inner_comm]
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [harg, mul_comm (⟪w, ξ⟫_ℝ : ℂ) Complex.I]
  have hΦ_smooth : ContDiff ℝ ∞ Φ := by
    refine VectorFourier.contDiff_fourierIntegral L fun n _ ↦ ?_
    simpa [g] using hf_mom n
  let subMap : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _
  have hcomp : ContDiff ℝ ∞ (Φ ∘ subMap) := hΦ_smooth.comp subMap.contDiff
  refine isSmoothKernel_of_contDiffOn hcomp.contDiffOn fun x y ↦ ?_
  rw [fourierKernel_def, Function.comp_apply, sub_apply]
  exact (hΦ_eq (x.1 - y.1)).symm

/-- Isometric linear embedding
`KernelRKHS (fourierKernel f) _ →ₗᵢ[ℂ] Lp ℂ 2 (fourierDensityMeasure f)`
sending `reproducingVec (fourierKernel f) _ x` to `fourierPlanewave hf_nn hf_int x`. -/
def fourierRKHSIsometryToL2 {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ ξ, 0 ≤ f ξ) (hf_int : Integrable f) :
    KernelRKHS (fourierKernel (Ω := Ω) f) (isPosDefKernel_fourierKernel hf_nn hf_int) →ₗᵢ[ℂ]
      Lp ℂ 2 (fourierDensityMeasure f) := by
  let canonical : (Ω →₀ ℂ) →ₗ[ℂ]
      KernelRKHS (fourierKernel (Ω := Ω) f) (isPosDefKernel_fourierKernel hf_nn hf_int) :=
    Finsupp.linearCombination ℂ
      (reproducingVec (fourierKernel (Ω := Ω) f) (isPosDefKernel_fourierKernel hf_nn hf_int))
  let target : (Ω →₀ ℂ) →ₗ[ℂ] Lp ℂ 2 (fourierDensityMeasure f) :=
    Finsupp.linearCombination ℂ (fourierPlanewave (Ω := Ω) hf_nn hf_int)
  have hdense : DenseRange canonical := by
    rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top,
      Finsupp.range_linearCombination]
    exact dense_span_reproducingVec _ _
  have hnorm : ∀ c : Ω →₀ ℂ, ‖target c‖ = ‖canonical c‖ := fun c ↦
    c.norm_linearCombination_eq_of_inner_eq fun x y ↦
      (inner_fourierPlanewave hf_nn hf_int x y).trans
        (inner_reproducingVec_self (fourierKernel (Ω := Ω) f)
          (isPosDefKernel_fourierKernel hf_nn hf_int) x y).symm
  have hbound : ∃ C : ℝ, ∀ c : Ω →₀ ℂ, ‖target c‖ ≤ C * ‖canonical c‖ :=
    ⟨1, fun c ↦ by simp [hnorm c]⟩
  exact LinearIsometry.mk (target.extendOfNorm canonical).toLinearMap fun g ↦ by
    refine hdense.induction_on g (isClosed_eq (target.extendOfNorm canonical).continuous.norm
      continuous_norm) fun c ↦ ?_
    exact calc ‖target.extendOfNorm canonical (canonical c)‖ = ‖target c‖ :=
        congrArg norm (LinearMap.extendOfNorm_eq hdense hbound c)
      _ = ‖canonical c‖ := hnorm c

@[simp, grind =]
theorem fourierRKHSIsometryToL2_reproducingVec {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ ξ, 0 ≤ f ξ) (hf_int : Integrable f) (x : Ω) :
    fourierRKHSIsometryToL2 hf_nn hf_int
        (reproducingVec (fourierKernel (Ω := Ω) f) (isPosDefKernel_fourierKernel hf_nn hf_int) x) =
      fourierPlanewave hf_nn hf_int x := by
  let canonical : (Ω →₀ ℂ) →ₗ[ℂ]
      KernelRKHS (fourierKernel (Ω := Ω) f) (isPosDefKernel_fourierKernel hf_nn hf_int) :=
    Finsupp.linearCombination ℂ
      (reproducingVec (fourierKernel (Ω := Ω) f) (isPosDefKernel_fourierKernel hf_nn hf_int))
  let target : (Ω →₀ ℂ) →ₗ[ℂ] Lp ℂ 2 (fourierDensityMeasure f) :=
    Finsupp.linearCombination ℂ (fourierPlanewave (Ω := Ω) hf_nn hf_int)
  have hdense : DenseRange canonical := by
    rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top,
      Finsupp.range_linearCombination]
    exact dense_span_reproducingVec _ _
  have hnorm : ∀ c : Ω →₀ ℂ, ‖target c‖ = ‖canonical c‖ := fun c ↦
    c.norm_linearCombination_eq_of_inner_eq fun a b ↦
      (inner_fourierPlanewave hf_nn hf_int a b).trans
        (inner_reproducingVec_self (fourierKernel (Ω := Ω) f)
          (isPosDefKernel_fourierKernel hf_nn hf_int) a b).symm
  have hbound : ∃ C : ℝ, ∀ c : Ω →₀ ℂ, ‖target c‖ ≤ C * ‖canonical c‖ :=
    ⟨1, fun c ↦ by simp [hnorm c]⟩
  have happ := LinearMap.extendOfNorm_eq hdense hbound (Finsupp.single x 1)
  simpa only [fourierRKHSIsometryToL2, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe,
    canonical, target, Finsupp.linearCombination_single, one_smul] using happ

/-- When the plane waves `{e^{-i ⟪x, ·⟫} | x ∈ Ω}` have dense span in
`Lp ℂ 2 (fourierDensityMeasure f)`, `fourierRKHSIsometryToL2` promotes to a unitary equivalence
`KernelRKHS (fourierKernel f) _ ≃ₗᵢ[ℂ] Lp ℂ 2 (fourierDensityMeasure f)`. -/
def fourierRKHSEquivL2 {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ ξ, 0 ≤ f ξ) (hf_int : Integrable f)
    (hdense : (Submodule.span ℂ
      (Set.range (fourierPlanewave (Ω := Ω) hf_nn hf_int))).topologicalClosure = ⊤) :
    KernelRKHS (fourierKernel (Ω := Ω) f) (isPosDefKernel_fourierKernel hf_nn hf_int) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (fourierDensityMeasure f) :=
  LinearIsometryEquiv.ofSurjective (fourierRKHSIsometryToL2 hf_nn hf_int) <| by
    let I := fourierRKHSIsometryToL2 (Ω := Ω) hf_nn hf_int
    have hclosed : IsClosed (Set.range I) :=
      I.isometry.isClosedEmbedding.isClosed_range
    have hsub : (Submodule.span ℂ (Set.range (fourierPlanewave (Ω := Ω) hf_nn hf_int)) :
        Set (Lp ℂ 2 (fourierDensityMeasure f))) ⊆ Set.range I := by
      change Submodule.span ℂ (Set.range (fourierPlanewave (Ω := Ω) hf_nn hf_int)) ≤
        LinearMap.range I.toLinearMap
      refine Submodule.span_le.mpr ?_; rintro _ ⟨x, rfl⟩
      exact ⟨reproducingVec _ _ x, fourierRKHSIsometryToL2_reproducingVec hf_nn hf_int x⟩
    intro g
    have hg_mem : g ∈ closure (Submodule.span ℂ
        (Set.range (fourierPlanewave (Ω := Ω) hf_nn hf_int)) :
        Set (Lp ℂ 2 (fourierDensityMeasure f))) := by
      change g ∈ (Submodule.span ℂ
        (Set.range (fourierPlanewave (Ω := Ω) hf_nn hf_int))).topologicalClosure
      rw [hdense]; trivial
    exact hclosed.closure_subset_iff.mpr hsub hg_mem

/-- Canonical distributional realization of a smooth Bochner-Fourier kernel `fourierKernel f`
(`hmom : ∀ n, Integrable (fun ξ ↦ ‖ξ‖^n * ‖f ξ‖)`): any ONB `{b_n}` of
`KernelRKHS (fourierKernel f) _` and ONB `{D_n}` of `DistKernelHilbert (fourierKernel f) _ _`
yield a `DistKernelHilbert` feature map realizing `fourierKernel f`. -/
theorem isFeatureMap_fourierDistFeatureMap {ι : Type*} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ ξ, 0 ≤ f ξ) (hf_mom : ∀ n : ℕ, Integrable (fun ξ ↦ ‖ξ‖ ^ n * ‖f ξ‖))
    (hf_int : Integrable f := by
      have h0 := hf_mom 0
      simpa only [pow_zero, one_mul] using h0.congr (ae_of_all _ fun ξ ↦
        Real.norm_of_nonneg (hf_nn ξ)))
    (b : HilbertBasis ι ℂ (KernelRKHS (fourierKernel (Ω := Ω) f)
      (isPosDefKernel_fourierKernel hf_nn hf_int)))
    (D : HilbertBasis ι ℂ (DistKernelHilbert (fourierKernel (Ω := Ω) f)
      (isPosDefKernel_fourierKernel hf_nn hf_int)
      (isSmoothKernel_fourierKernel hf_mom))) :
    IsFeatureMap (fourierKernel (Ω := Ω) f) (distFeatureMap b D) :=
  (thm_d1_distributional_feature_realization
    (isPosDefKernel_fourierKernel hf_nn hf_int)
    (isSmoothKernel_fourierKernel hf_mom) b D).2.2

end FourierBochnerKernel

/-! ### 3. Concrete Non-Degenerate Gaussian Witness (`d = 1`, `Ω = openInterval1D 1`) -/

section GaussianFourierWitness

/-- Gaussian spectral density `ξ ↦ exp (-(‖ξ‖^2) / 2)` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
def gaussian1DDensity (ξ : EuclideanSpace ℝ (Fin 1)) : ℝ := Real.exp (-((ξ 0) ^ 2) / 2)

/-- Nonnegativity of `gaussian1DDensity`. -/
theorem gaussian1DDensity_nonneg (ξ : EuclideanSpace ℝ (Fin 1)) : 0 ≤ gaussian1DDensity ξ :=
  (Real.exp_pos _).le

/-- Evenness of `gaussian1DDensity`. -/
theorem gaussian1DDensity_even (ξ : EuclideanSpace ℝ (Fin 1)) :
    gaussian1DDensity (-ξ) = gaussian1DDensity ξ := by
  simp [gaussian1DDensity]

/-- Every polynomial moment `ξ ↦ ‖ξ‖^n * ‖gaussian1DDensity ξ‖` is integrable on `ℝ¹`. -/
theorem integrable_norm_pow_mul_gaussian1DDensity (n : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ‖ξ‖ ^ n * ‖gaussian1DDensity ξ‖) := by
  let E := EuclideanSpace.finOneEquivReal
  have hcomp : (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ‖ξ‖ ^ n * ‖gaussian1DDensity ξ‖) =
      (fun t : ℝ ↦ |t| ^ n * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) ∘ E := by
    ext ξ
    have hnorm : ‖ξ‖ = |E ξ| := by
      rw [← E.norm_map]; rfl
    rw [Function.comp_apply, hnorm, Real.norm_of_nonneg (gaussian1DDensity_nonneg ξ)]
    change |E ξ| ^ n * Real.exp (-((ξ 0) ^ 2) / 2) =
      |E ξ| ^ n * Real.exp (-(1 / 2 : ℝ) * (E ξ) ^ 2)
    congr 2; change -((ξ 0) ^ 2) / 2 = -(1 / 2 : ℝ) * (ξ 0) ^ 2; ring
  have hmem : Integrable (fun t : ℝ ↦ |t| ^ n * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    let g : ℝ → ℝ := fun t ↦ t ^ (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
    have hg : Integrable g :=
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith : (-1 : ℝ) < n)
    refine hg.norm.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    congr 1
    simp [Real.rpow_natCast]
  rw [hcomp]
  exact (E.measurePreserving.integrable_comp_emb E.toHomeomorph.measurableEmbedding).mpr hmem

/-- Integrability of `gaussian1DDensity` on `ℝ¹`. -/
theorem integrable_gaussian1DDensity : Integrable gaussian1DDensity := by
  have h0 := integrable_norm_pow_mul_gaussian1DDensity 0
  refine h0.congr (ae_of_all _ fun ξ ↦ ?_)
  simp [Real.norm_of_nonneg (gaussian1DDensity_nonneg ξ)]

/-- Concrete smooth, positive-definite Gaussian Bochner kernel on `openInterval1D 1`. -/
@[expose]
def fourierKernel_gaussian1D (x y : openInterval1D 1) : ℂ :=
  fourierKernel gaussian1DDensity x y

/-- Definitional unfolding of `fourierKernel_gaussian1D`. -/
theorem fourierKernel_gaussian1D_def (x y : openInterval1D 1) :
    fourierKernel_gaussian1D x y = fourierKernel gaussian1DDensity x y := rfl

/-- `fourierKernel_gaussian1D` is positive definite on `openInterval1D 1`. -/
theorem isPosDefKernel_fourierKernel_gaussian1D :
    IsPosDefKernel fourierKernel_gaussian1D :=
  isPosDefKernel_fourierKernel gaussian1DDensity_nonneg integrable_gaussian1DDensity

/-- `fourierKernel_gaussian1D` is jointly `C^∞` on `openInterval1D 1`. -/
theorem isSmoothKernel_fourierKernel_gaussian1D :
    IsSmoothKernel fourierKernel_gaussian1D :=
  isSmoothKernel_fourierKernel integrable_norm_pow_mul_gaussian1DDensity

/-- `fourierKernel_gaussian1D` is real-valued on `openInterval1D 1`. -/
theorem im_fourierKernel_gaussian1D (x y : openInterval1D 1) :
    (fourierKernel_gaussian1D x y).im = 0 :=
  im_fourierKernel_of_even gaussian1DDensity_even x y

/-- Distributional ONB realization of `fourierKernel_gaussian1D` in `DistKernelHilbert`. -/
theorem isFeatureMap_fourierKernel_gaussian1D
    (b : HilbertBasis ℕ ℂ (KernelRKHS fourierKernel_gaussian1D
      isPosDefKernel_fourierKernel_gaussian1D))
    (D : HilbertBasis ℕ ℂ (DistKernelHilbert fourierKernel_gaussian1D
      isPosDefKernel_fourierKernel_gaussian1D isSmoothKernel_fourierKernel_gaussian1D)) :
    IsFeatureMap fourierKernel_gaussian1D (distFeatureMap b D) :=
  isFeatureMap_fourierDistFeatureMap gaussian1DDensity_nonneg
    integrable_norm_pow_mul_gaussian1DDensity integrable_gaussian1DDensity b D

end GaussianFourierWitness

end Papers.arxiv_2501_11206

end
