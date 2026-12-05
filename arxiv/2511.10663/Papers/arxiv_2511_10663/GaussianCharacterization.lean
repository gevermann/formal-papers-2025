module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Puzio, Sam McCrosson, "Convolutions
   and Gaussians in Renormalization", arXiv:2511.10663 (v1), https://arxiv.org/abs/2511.10663.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Papers.arxiv_2511_10663.SymmetricTensors
public import Papers.arxiv_2511_10663.SymmetricPosDef
public import Papers.arxiv_2511_10663.OscillatorGroup
public import Papers.arxiv_2511_10663.OscillatorSubgroups
public import Papers.arxiv_2511_10663.AnnihilationSubgroups
public import Papers.arxiv_2511_10663.OscillatorAction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Group-Theoretic Characterization and Equivariance of Centered Gaussians

This module formalizes Section 2.3 (`arXiv:2511.10663v1`, lines 666–819) of Puzio and McCrosson,
*Convolutions and Gaussians in Renormalization*: Gaussian densities `𝒩[C]` (`gaussianDensity`),
bridge to `TauCeti.Probability.multivariateGaussianPDFReal`, `anOsc` characterization
(`thm:GaussChar`), Gaussian convolution (`thm:GaussConv`), `GL(V)` equivariance (`lem:ActGaus`,
`eq:ActCom`), and `Sym2PosDef` convenience API.

## Main declarations

* `gaussianUnnorm`, `gaussianNormConst`, `gaussianDensity`, `gaussianDensityPosDef`
* `integrable_gaussianUnnorm`, `gaussianNormConst_pos`, `integral_gaussianDensity`
* `gaussian_characterization_iff` (`thm:GaussChar`), `conv_gaussianDensity` (`thm:GaussConv`)
* `actFun_gaussianDensity`, `actFunPaper_gaussianDensity_of_pos`, `actFunPush_gaussianDensity`,
  `gaussianNormConst_actSym`, `gaussianDensityPosDef_semidirect_compat` (`lem:ActGaus`)

## Formalization notes

* `lem:ActGaus` omits absolute values around `det(M)` (`actFunPaper_gaussianDensity_of_pos` for
  `0 < det M`; repaired unconditionally via `actFun_gaussianDensity`).
* `eq:ActCom` pairs left `ActSym(M, -)` with right `ActFun(M, -)` whereas `lem:ActGaus` yields
  `M⁻¹`; left pushforward `actFunPush M = actFun M⁻¹` yields `actFunPush_gaussianDensity`.
-/

public section

namespace Papers.arxiv_2511_10663

section Algebraic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Unnormalized centered Gaussian `v ↦ exp(-(1/2) * v C⁻¹ v)`. -/
noncomputable def gaussianUnnorm (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) : ℝ :=
  Real.exp (-((1 / 2 : ℝ) * C.invBilin hC v v))

theorem gaussianUnnorm_def :
    (gaussianUnnorm (V := V)) = fun C hC v ↦ Real.exp (-((1 / 2 : ℝ) * C.invBilin hC v v)) :=
  (rfl)
@[simp] theorem gaussianUnnorm_apply (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) :
    gaussianUnnorm C hC v = Real.exp (-((1 / 2 : ℝ) * C.invBilin hC v v)) := (rfl)
/-- `gaussianUnnorm C hC v` is strictly positive everywhere. -/
theorem gaussianUnnorm_pos (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) :
    0 < gaussianUnnorm C hC v := Real.exp_pos _
/-- `gaussianUnnorm C hC v` is nonnegative everywhere. -/
theorem gaussianUnnorm_nonneg (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) :
    0 ≤ gaussianUnnorm C hC v := (gaussianUnnorm_pos C hC v).le
/-- `gaussianUnnorm C hC v` is nonzero everywhere. -/
theorem gaussianUnnorm_ne_zero (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) :
    gaussianUnnorm C hC v ≠ 0 := (gaussianUnnorm_pos C hC v).ne'
theorem gaussianUnnorm_zero (C : Sym2Tensor V) (hC : C.IsPosDef) :
    gaussianUnnorm C hC 0 = 1 := by simp
theorem gaussianUnnorm_neg (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) :
    gaussianUnnorm C hC (-v) = gaussianUnnorm C hC v := by simp [gaussianUnnorm_apply]

/-- The unnormalized Gaussian is fixed by the annihilation subgroup `anOsc C` under `oscAct`. -/
theorem oscAct_gaussianUnnorm_anOsc (C : Sym2Tensor V) (hC : C.IsPosDef)
    (k : Module.Dual ℝ V) :
    oscAct (gaussianUnnorm C hC) (anOsc C (Multiplicative.ofAdd k)) = gaussianUnnorm C hC := by
  ext x
  simp only [oscAct_apply, anOsc_apply, toAdd_ofAdd, Units.val_one, one_apply_eq_self,
    gaussianUnnorm_apply]
  rw [← Real.exp_add]; congr 1; rw [C.invBilin_add_toLin hC x k]; ring

end Algebraic

section MeasureDefs

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]

/-- Normalization constant `∫ v, exp(-(1/2) * v C⁻¹ v) ∂μ` of a centered Gaussian on `V`. -/
noncomputable def gaussianNormConst (μ : MeasureTheory.Measure V) (C : Sym2Tensor V)
    (hC : C.IsPosDef) : ℝ := ∫ v, gaussianUnnorm C hC v ∂μ

theorem gaussianNormConst_def (μ : MeasureTheory.Measure V) (C : Sym2Tensor V) (hC : C.IsPosDef) :
    gaussianNormConst μ C hC = ∫ v, gaussianUnnorm C hC v ∂μ := (rfl)

/-- Normalized centered Gaussian density `𝒩[C]` with respect to a measure `μ` on `V`. -/
noncomputable def gaussianDensity (μ : MeasureTheory.Measure V) (C : Sym2Tensor V)
    (hC : C.IsPosDef) (v : V) : ℝ := gaussianUnnorm C hC v / gaussianNormConst μ C hC

theorem gaussianDensity_def (μ : MeasureTheory.Measure V) (C : Sym2Tensor V) (hC : C.IsPosDef) :
    gaussianDensity μ C hC = fun v ↦ gaussianUnnorm C hC v / gaussianNormConst μ C hC := (rfl)
@[simp] theorem gaussianDensity_apply (μ : MeasureTheory.Measure V) (C : Sym2Tensor V)
    (hC : C.IsPosDef) (v : V) :
    gaussianDensity μ C hC v = gaussianUnnorm C hC v / gaussianNormConst μ C hC := (rfl)
theorem gaussianDensity_zero (μ : MeasureTheory.Measure V) (C : Sym2Tensor V)
    (hC : C.IsPosDef) :
    gaussianDensity μ C hC 0 = (gaussianNormConst μ C hC)⁻¹ := by simp [div_eq_mul_inv]
theorem gaussianDensity_neg (μ : MeasureTheory.Measure V) (C : Sym2Tensor V)
    (hC : C.IsPosDef) (v : V) :
    gaussianDensity μ C hC (-v) = gaussianDensity μ C hC v := by simp [gaussianDensity_apply]

/-- Express `gaussianDensity μ C hC` as its value at `0` times `gaussianUnnorm C hC`. -/
theorem gaussianDensity_eq_zero_mul (μ : MeasureTheory.Measure V) (C : Sym2Tensor V)
    (hC : C.IsPosDef) (v : V) :
    gaussianDensity μ C hC v = gaussianDensity μ C hC 0 * gaussianUnnorm C hC v := by
  simp [div_eq_mul_inv, mul_comm]

/-- `gaussianDensity μ C hC` is fixed by the annihilation subgroup `anOsc C` under `oscAct`. -/
theorem oscAct_gaussianDensity_anOsc (μ : MeasureTheory.Measure V)
    (C : Sym2Tensor V) (hC : C.IsPosDef) (k : Module.Dual ℝ V) :
    oscAct (gaussianDensity μ C hC) (anOsc C (Multiplicative.ofAdd k)) =
      gaussianDensity μ C hC := by
  ext x
  rw [gaussianDensity_eq_zero_mul, oscAct_apply, gaussianDensity_eq_zero_mul]
  have h := congrFun (oscAct_gaussianUnnorm_anOsc C hC k) x
  simp only [oscAct_apply] at h; rw [mul_left_comm, h]

end MeasureDefs

section CoordinateBridge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Continuous linear equivalence `V ≃L[ℝ] EuclideanSpace ℝ ι` induced by a finite basis `b`. -/
noncomputable def basisEuclideanEquiv {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) : V ≃L[ℝ] EuclideanSpace ℝ ι :=
  (b.equivFun.trans (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

theorem basisEuclideanEquiv_def {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V) :
    basisEuclideanEquiv b =
      (b.equivFun.trans (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv).toContinuousLinearEquiv :=
  (rfl)
@[simp] theorem basisEuclideanEquiv_apply {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (v : V) (i : ι) : basisEuclideanEquiv b v i = b.repr v i := by
  simp [basisEuclideanEquiv, Module.Basis.equivFun_apply]
@[simp] theorem basisEuclideanEquiv_symm_apply {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (x : EuclideanSpace ℝ ι) :
    (basisEuclideanEquiv b).symm x = b.equivFun.symm (EuclideanSpace.equiv ι ℝ x) := (rfl)

/-- Coordinate bridge expressing `C.invBilin hC v v` as the Euclidean inner product with
`Matrix.toEuclideanLin (C.toMatrix b)⁻¹`. -/
theorem invBilin_eq_inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) :
    C.invBilin hC v v = inner ℝ (basisEuclideanEquiv b v)
      (Matrix.toEuclideanLin (C.toMatrix b)⁻¹ (basisEuclideanEquiv b v)) := by
  rw [C.invBilin_eq_dotProduct_mulVec b hC v v, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]
  congr 1

/-- Smoothness (`ContDiff ℝ n`) of `gaussianUnnorm C hC` on finite-dimensional real spaces. -/
theorem ContDiff.gaussianUnnorm {n : WithTop ℕ∞} (C : Sym2Tensor V) (hC : C.IsPosDef) :
    ContDiff ℝ n (Papers.arxiv_2511_10663.gaussianUnnorm C hC) := by
  let b := Module.finBasis ℝ V; let e := basisEuclideanEquiv b
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (C.toMatrix b)⁻¹
  have hquad : ContDiff ℝ n (fun v : V ↦ C.invBilin hC v v) := by
    have hEq : (fun v : V ↦ C.invBilin hC v v) = fun v ↦ inner ℝ (e v) (L (e v)) := by
      ext v; exact invBilin_eq_inner_toEuclideanLin b C hC v
    rw [hEq]
    exact (@isBoundedBilinearMap_inner ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))
      _ _ _ _ _).contDiff.comp (e.contDiff.prodMk (L.contDiff.comp e.contDiff))
  change ContDiff ℝ n (fun v ↦ Real.exp (-((1 / 2 : ℝ) * C.invBilin hC v v)))
  exact ((contDiff_const.mul hquad).neg).exp

/-- Smoothness (`ContDiff ℝ n`) of `gaussianDensity μ C hC` for any measure `μ`. -/
theorem ContDiff.gaussianDensity {n : WithTop ℕ∞} [MeasurableSpace V]
    (μ : MeasureTheory.Measure V) (C : Sym2Tensor V) (hC : C.IsPosDef) :
    ContDiff ℝ n (Papers.arxiv_2511_10663.gaussianDensity μ C hC) := by
  rw [gaussianDensity_def]; simp_rw [div_eq_mul_inv]
  exact (ContDiff.gaussianUnnorm C hC).mul contDiff_const

/-- Explicit scalar multiple relating `gaussianUnnorm C hC` to
`TauCeti.Probability.multivariateGaussianPDFReal 0 (C.toMatrix b)`. -/
theorem gaussianUnnorm_eq_mul_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) :
    gaussianUnnorm C hC v =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt (C.toMatrix b).det *
        TauCeti.Probability.multivariateGaussianPDFReal 0 (C.toMatrix b)
          (basisEuclideanEquiv b v) := by
  have hdet : 0 < (C.toMatrix b).det := ((C.toMatrix_isPosDef_iff b).mp hC).det_pos
  have hpow1 : (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show (Fintype.card ι : ℝ) / 2 +
      -(Fintype.card ι : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hpow2 : Real.sqrt (C.toMatrix b).det * (C.toMatrix b).det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hdet, show (1 / 2 : ℝ) + -(1 : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [sub_zero, gaussianUnnorm_apply, invBilin_eq_inner_toEuclideanLin b C hC v]
  have hmul : (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt (C.toMatrix b).det *
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (C.toMatrix b).det ^ (-(1 : ℝ) / 2)) = 1 :=
    by linear_combination Real.sqrt (C.toMatrix b).det * (C.toMatrix b).det ^ (-(1 : ℝ) / 2) *
      hpow1 + hpow2
  have hneg : -((1 / 2 : ℝ) * inner ℝ (basisEuclideanEquiv b v)
        (Matrix.toEuclideanLin (C.toMatrix b)⁻¹ (basisEuclideanEquiv b v))) =
      -inner ℝ (basisEuclideanEquiv b v)
        (Matrix.toEuclideanLin (C.toMatrix b)⁻¹ (basisEuclideanEquiv b v)) / 2 := by ring
  rw [hneg]; linear_combination Real.exp (-inner ℝ (basisEuclideanEquiv b v)
    (Matrix.toEuclideanLin (C.toMatrix b)⁻¹ (basisEuclideanEquiv b v)) / 2) * hmul.symm

private lemma gaussianUnnorm_comp_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (C : Sym2Tensor V) (hC : C.IsPosDef) (x : EuclideanSpace ℝ ι) :
    gaussianUnnorm C hC ((basisEuclideanEquiv b).symm x) =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt (C.toMatrix b).det *
        TauCeti.Probability.multivariateGaussianPDFReal 0 (C.toMatrix b) x := by
  rw [gaussianUnnorm_eq_mul_multivariateGaussianPDFReal b C hC ((basisEuclideanEquiv b).symm x),
    (basisEuclideanEquiv b).apply_symm_apply]

end CoordinateBridge

section HaarIntegrability

open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma integrable_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : MeasureTheory.Integrable
      (TauCeti.Probability.multivariateGaussianPDFReal 0 S) MeasureTheory.volume := by
  have hdens := TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0
  rw [TauCeti.Probability.multivariateGaussianPDF_def] at hdens
  exact TauCeti.Probability.integrable_of_eq_withDensity hdens
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).aemeasurable
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S))

private lemma integral_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x, TauCeti.Probability.multivariateGaussianPDFReal 0 S x ∂MeasureTheory.volume = 1 := by
  have h1 : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal 0 S x * (1 : ℝ)
      ∂MeasureTheory.volume = ∫ x, (1 : ℝ) ∂(MeasureTheory.volume.withDensity fun x ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 S x)) :=
    (TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).aemeasurable
      (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S))
      (fun _ ↦ (1 : ℝ))).symm
  simp only [mul_one] at h1
  rw [h1, ← TauCeti.Probability.multivariateGaussianPDF_def,
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
  simp

private lemma map_basisEuclideanEquiv_eq_smul {ι : Type*} [Fintype ι]
    (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ V) :
    MeasureTheory.Measure.map (basisEuclideanEquiv b) μ =
      (MeasureTheory.Measure.addHaarScalarFactor
        (MeasureTheory.Measure.map (basisEuclideanEquiv b) μ) MeasureTheory.volume : ℝ≥0∞) •
        MeasureTheory.volume := by
  have _ := (basisEuclideanEquiv b).isAddHaarMeasure_map μ
  exact MeasureTheory.Measure.isAddLeftInvariant_eq_smul _ _

/-- Integrability of `gaussianUnnorm C hC` with respect to any additive Haar measure `μ`. -/
theorem integrable_gaussianUnnorm (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) : MeasureTheory.Integrable (gaussianUnnorm C hC) μ := by
  let b := Module.finBasis ℝ V; let e := basisEuclideanEquiv b
  let me : V ≃ᵐ EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := e.toHomeomorph.toMeasurableEquiv
  have hS : (C.toMatrix b).PosDef := (C.toMatrix_isPosDef_iff b).mp hC
  have _ : (MeasureTheory.Measure.map e μ).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hc0 : (MeasureTheory.Measure.addHaarScalarFactor (MeasureTheory.Measure.map e μ)
      MeasureTheory.volume : ℝ≥0∞) ≠ 0 := by
    simpa [ne_eq, ENNReal.coe_eq_zero] using
      (MeasureTheory.Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
        (MeasureTheory.Measure.map e μ) MeasureTheory.volume).ne'
  have hint_vol : MeasureTheory.Integrable
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (C.toMatrix b))
      (MeasureTheory.Measure.map me μ) := by
    change MeasureTheory.Integrable _ (MeasureTheory.Measure.map e μ)
    rw [map_basisEuclideanEquiv_eq_smul μ b,
      MeasureTheory.integrable_smul_measure hc0 ENNReal.coe_ne_top]
    exact integrable_multivariateGaussianPDFReal hS
  rw [funext (gaussianUnnorm_eq_mul_multivariateGaussianPDFReal b C hC)]
  exact ((me.measurableEmbedding.integrable_map_iff).mp hint_vol).const_mul _

/-- Strict positivity of `gaussianNormConst μ C hC` for any additive Haar measure `μ`. -/
theorem gaussianNormConst_pos (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) : 0 < gaussianNormConst μ C hC :=
  MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
    (ContDiff.gaussianUnnorm (n := (⊤ : ℕ∞)) C hC).continuous
    (integrable_gaussianUnnorm μ C hC) (gaussianUnnorm_nonneg C hC)
    (gaussianUnnorm_ne_zero C hC 0)

/-- Nonvanishing of `gaussianNormConst μ C hC` for any additive Haar measure `μ`. -/
theorem gaussianNormConst_ne_zero (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) : gaussianNormConst μ C hC ≠ 0 :=
  (gaussianNormConst_pos μ C hC).ne'

/-- Explicit formula for `gaussianNormConst μ C hC` in terms of a finite basis `b` and the
Haar scalar factor comparing `μ.map (basisEuclideanEquiv b)` to Lebesgue measure `volume`. -/
theorem gaussianNormConst_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ V)
    (C : Sym2Tensor V) (hC : C.IsPosDef) :
    gaussianNormConst μ C hC =
      (MeasureTheory.Measure.addHaarScalarFactor
        (MeasureTheory.Measure.map (basisEuclideanEquiv b) μ) MeasureTheory.volume : ℝ) *
        (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt (C.toMatrix b).det := by
  let e := basisEuclideanEquiv b
  let me : V ≃ᵐ EuclideanSpace ℝ ι := e.toHomeomorph.toMeasurableEquiv
  have hS : (C.toMatrix b).PosDef := (C.toMatrix_isPosDef_iff b).mp hC
  have hpull : gaussianNormConst μ C hC =
      ∫ x, gaussianUnnorm C hC (e.symm x) ∂(MeasureTheory.Measure.map e μ) := by
    change ∫ v, gaussianUnnorm C hC v ∂μ = ∫ x, gaussianUnnorm C hC (e.symm x) ∂(μ.map me)
    rw [MeasureTheory.integral_map_equiv me]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by simp [me, e])
  rw [hpull]; conv_lhs => rw [map_basisEuclideanEquiv_eq_smul μ b]
  rw [MeasureTheory.integral_smul_measure, smul_eq_mul, ENNReal.coe_toReal]
  simp_rw [e, gaussianUnnorm_comp_symm b C hC]
  rw [MeasureTheory.integral_const_mul, integral_multivariateGaussianPDFReal hS,
    mul_one, mul_assoc]

/-- Bridge identifying `gaussianDensity` under the pushforward of `volume` along
`(basisEuclideanEquiv b).symm` with `TauCeti.Probability.multivariateGaussianPDFReal`. -/
theorem gaussianDensity_eq_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) :
    gaussianDensity
      (MeasureTheory.Measure.map (basisEuclideanEquiv b).symm MeasureTheory.volume) C hC v =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (C.toMatrix b)
        (basisEuclideanEquiv b v) := by
  let me : EuclideanSpace ℝ ι ≃ᵐ V := (basisEuclideanEquiv b).symm.toHomeomorph.toMeasurableEquiv
  have hS : (C.toMatrix b).PosDef := (C.toMatrix_isPosDef_iff b).mp hC
  have hnorm : gaussianNormConst
      (MeasureTheory.Measure.map (basisEuclideanEquiv b).symm MeasureTheory.volume) C hC =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt (C.toMatrix b).det := by
    change ∫ u, gaussianUnnorm C hC u ∂(MeasureTheory.Measure.map me MeasureTheory.volume) = _
    rw [MeasureTheory.integral_map_equiv me]
    simp_rw [show ∀ x, gaussianUnnorm C hC (me x) =
      gaussianUnnorm C hC ((basisEuclideanEquiv b).symm x) from fun _ ↦ rfl,
      gaussianUnnorm_comp_symm b C hC]
    rw [MeasureTheory.integral_const_mul, integral_multivariateGaussianPDFReal hS, mul_one]
  have hpos : 0 < (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt (C.toMatrix b).det := by
    have hdet : 0 < (C.toMatrix b).det := hS.det_pos; positivity
  rw [gaussianDensity_apply, gaussianUnnorm_eq_mul_multivariateGaussianPDFReal b C hC v, hnorm,
    mul_div_cancel_left₀ _ hpos.ne']

/-- On `EuclideanSpace ℝ ι` with `volume`, `gaussianDensity` equals
`TauCeti.Probability.multivariateGaussianPDFReal` in the standard orthonormal basis. -/
theorem gaussianDensity_volume_euclideanSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Sym2Tensor (EuclideanSpace ℝ ι)) (hC : C.IsPosDef) (x : EuclideanSpace ℝ ι) :
    gaussianDensity MeasureTheory.volume C hC x =
      TauCeti.Probability.multivariateGaussianPDFReal 0
        (C.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis) x := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  have heid : basisEuclideanEquiv b = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι) := by
    ext y i; simp [b, EuclideanSpace.basisFun_repr]
  have hμ : MeasureTheory.Measure.map (basisEuclideanEquiv b).symm MeasureTheory.volume =
      MeasureTheory.volume := by rw [heid]; simp
  have h := gaussianDensity_eq_multivariateGaussianPDFReal b C hC x
  rwa [hμ, heid, ContinuousLinearEquiv.refl_apply] at h

/-- `gaussianDensity μ C hC v` is strictly positive everywhere. -/
theorem gaussianDensity_pos (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) : 0 < gaussianDensity μ C hC v :=
  div_pos (gaussianUnnorm_pos C hC v) (gaussianNormConst_pos μ C hC)
/-- `gaussianDensity μ C hC v` is nonnegative everywhere. -/
theorem gaussianDensity_nonneg (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) : 0 ≤ gaussianDensity μ C hC v :=
  (gaussianDensity_pos μ C hC v).le
/-- `gaussianDensity μ C hC v` is nonzero everywhere. -/
theorem gaussianDensity_ne_zero (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) (v : V) : gaussianDensity μ C hC v ≠ 0 :=
  (gaussianDensity_pos μ C hC v).ne'
/-- `gaussianDensity μ C hC` is integrable with respect to `μ`. -/
theorem integrable_gaussianDensity (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) : MeasureTheory.Integrable (gaussianDensity μ C hC) μ :=
  (integrable_gaussianUnnorm μ C hC).div_const (gaussianNormConst μ C hC)
/-- Total integral of `gaussianDensity μ C hC` with respect to `μ` equals `1`. -/
theorem integral_gaussianDensity (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) : ∫ v, gaussianDensity μ C hC v ∂μ = 1 := by
  simp_rw [gaussianDensity_apply, MeasureTheory.integral_div]
  rw [← gaussianNormConst_def, div_self (gaussianNormConst_ne_zero μ C hC)]
/-- Convolving `gaussianDensity μ C hC` on the right with `1` yields `1`. -/
@[simp] theorem gaussianDensity_conv_one (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) :
    conv μ (gaussianDensity μ C hC) (fun _ ↦ 1) = fun _ ↦ 1 :=
  (conv_const_right_eq_one_iff μ (gaussianDensity μ C hC)).mpr (integral_gaussianDensity μ C hC)

end HaarIntegrability

section CharacterizationAndProperties

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Group-theoretic characterization of centered Gaussians (`thm:GaussChar`): `f` is fixed by
`anOsc C` and satisfies `conv μ f 1 = 1` iff `f = gaussianDensity μ C hC`. -/
theorem gaussian_characterization_iff (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) (f : V → ℝ) :
    (∀ k : Module.Dual ℝ V, oscAct f (anOsc C (Multiplicative.ofAdd k)) = f) ∧
      conv μ f (fun _ ↦ 1) = (fun _ ↦ 1) ↔ f = gaussianDensity μ C hC := by
  constructor
  · rintro ⟨hact, hconv⟩
    have hratio : ∀ (x : V) (k : Module.Dual ℝ V),
        f x / gaussianDensity μ C hC x =
          f (x + C.toLin k) / gaussianDensity μ C hC (x + C.toLin k) := by
      intro x k
      have hf := congrFun (hact k) x
      have hg := congrFun (oscAct_gaussianDensity_anOsc μ C hC k) x
      simp only [oscAct_apply, anOsc_apply, toAdd_ofAdd, Units.val_one, one_apply_eq_self]
        at hf hg
      rw [← hf, ← hg]; exact mul_div_mul_left _ _ (Real.exp_ne_zero _)
    have hprop : ∀ x : V, gaussianDensity μ C hC 0 * f x = f 0 * gaussianDensity μ C hC x := by
      intro x
      have hx := hratio x (-C.invLin hC x)
      rw [show x + C.toLin (-C.invLin hC x) = 0 by simp [map_neg]] at hx
      have hgx := gaussianDensity_ne_zero μ C hC x; have hg0 := gaussianDensity_ne_zero μ C hC 0
      field_simp [hgx, hg0] at hx; linarith
    have hsmul : gaussianDensity μ C hC 0 • f = f 0 • gaussianDensity μ C hC := funext hprop
    have hconv_eq := congrArg (fun g : V → ℝ ↦ conv μ g (fun _ ↦ 1)) hsmul
    rw [smul_conv, smul_conv, hconv, gaussianDensity_conv_one] at hconv_eq
    have hf0 : gaussianDensity μ C hC 0 = f 0 := by simpa using congrFun hconv_eq 0
    ext x; have hx := hprop x; rw [← hf0] at hx
    exact mul_left_cancel₀ (gaussianDensity_ne_zero μ C hC 0) hx
  · rintro rfl; exact ⟨oscAct_gaussianDensity_anOsc μ C hC, gaussianDensity_conv_one μ C hC⟩

/-- Convolution of two centered Gaussians is the centered Gaussian of the sum covariance
(`thm:GaussConv`). -/
theorem conv_gaussianDensity (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (A B : Sym2Tensor V) (hA : A.IsPosDef) (hB : B.IsPosDef) :
    conv μ (gaussianDensity μ A hA) (gaussianDensity μ B hB) =
      gaussianDensity μ (A + B) (hA.add hB) := by
  let gA := gaussianDensity μ A hA; let gB := gaussianDensity μ B hB
  rw [← gaussian_characterization_iff μ (A + B) (hA.add hB) (conv μ gA gB)]
  refine ⟨fun k ↦ ?_, ?_⟩
  · let a₁ : V := A.toLin k; let a₂ : ℝ := (1 / 2 : ℝ) * A.toBilin k k
    let b₁ : V := B.toLin k; let b₂ : ℝ := (1 / 2 : ℝ) * B.toBilin k k
    have hsplit_vec : oscAct (conv μ gA gB) ⟨1, 0, a₁ + b₁, a₂ + b₂⟩ =
        conv μ (oscAct gA ⟨1, 0, a₁, a₂⟩) (oscAct gB ⟨1, 0, b₁, b₂⟩) := by
      have hfac : (⟨1, 0, a₁ + b₁, a₂ + b₂⟩ : Osc V) = ⟨1, 0, a₁, a₂⟩ * ⟨1, 0, b₁, b₂⟩ := by
        ext <;> simp
      rw [hfac, ← oscAct_mul, oscAct_conv_vec_scalar_left, oscAct_conv_vec_scalar_right]
    have hAn_sum : anOsc (A + B) (Multiplicative.ofAdd k) =
        ⟨1, 0, a₁ + b₁, a₂ + b₂⟩ * ⟨1, k, 0, 0⟩ := by
      ext <;> [simp; simp; simp [a₁, b₁]; simp [a₂, b₂, mul_add]]
    have hAnA : (⟨1, 0, a₁, a₂⟩ : Osc V) * ⟨1, k, 0, 0⟩ = anOsc A (Multiplicative.ofAdd k) := by
      ext <;> simp [a₁, a₂]
    have hAnB : (⟨1, 0, b₁, b₂⟩ : Osc V) * ⟨1, k, 0, 0⟩ = anOsc B (Multiplicative.ofAdd k) := by
      ext <;> simp [b₁, b₂]
    rw [hAn_sum, ← oscAct_mul, hsplit_vec, oscAct_conv_gl_dual]
    simp only [Units.val_one, Module.End.one_eq_id, LinearMap.det_id, abs_one, one_mul]
    rw [oscAct_mul, oscAct_mul, hAnA, hAnB, oscAct_gaussianDensity_anOsc,
      oscAct_gaussianDensity_anOsc]
  · rw [conv_const_right_eq_one_iff, integral_conv μ (integrable_gaussianDensity μ A hA)
      (integrable_gaussianDensity μ B hB), integral_gaussianDensity, integral_gaussianDensity,
      mul_one]

/-- Repaired `GL(V)` equivariance (`lem:ActGaus`):
`actFun M (gaussianDensity μ C hC) = gaussianDensity μ (actSym M⁻¹ C) (hC.actSym M⁻¹)`. -/
theorem actFun_gaussianDensity (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) (M : LinearMap.GeneralLinearGroup ℝ V) :
    actFun M (gaussianDensity μ C hC) = gaussianDensity μ (actSym M⁻¹ C) (hC.actSym M⁻¹) := by
  rw [← gaussian_characterization_iff μ (actSym M⁻¹ C) (hC.actSym M⁻¹)]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hconj : ofGL M * anOsc (actSym M⁻¹ C) (Multiplicative.ofAdd k) =
        anOsc C (Multiplicative.ofAdd (dualRightAction k M⁻¹)) * ofGL M := by
      rw [anOsc_actSym_eq_conj, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one,
        one_mul]; simp only [inv_inv]
    have hofGL : oscAct (oscAct (gaussianDensity μ C hC) (ofGL M))
          (anOsc (actSym M⁻¹ C) (Multiplicative.ofAdd k)) =
        oscAct (gaussianDensity μ C hC) (ofGL M) := by
      rw [oscAct_mul, hconj, ← oscAct_mul, oscAct_gaussianDensity_anOsc]
    rw [actFun_eq_ofGL, oscAct_smul, hofGL]
  · have hconv := oscAct_conv_gl_dual μ (gaussianDensity μ C hC) (fun _ ↦ 1) M 0
    have hM : (⟨M, 0, 0, 0⟩ : Osc V) = ofGL M := (ofGL_apply M).symm
    rw [hM, gaussianDensity_conv_one] at hconv; simp_rw [oscAct_const_one_ofGL] at hconv
    have hconv' : (|LinearMap.det (M : V →ₗ[ℝ] V)| •
        conv μ (oscAct (gaussianDensity μ C hC) (ofGL M)) (fun _ ↦ 1)) = fun _ ↦ 1 := by
      ext x; simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hconv x).symm
    rwa [← smul_conv, ← actFun_eq_ofGL] at hconv'

/-- Signed-determinant form of `lem:ActGaus` matching the paper statement when `0 < det M`. -/
theorem actFunPaper_gaussianDensity_of_pos (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) {M : LinearMap.GeneralLinearGroup ℝ V}
    (hM : 0 < LinearMap.det (M : V →ₗ[ℝ] V)) :
    actFunPaper M (gaussianDensity μ C hC) =
      gaussianDensity μ (actSym M⁻¹ C) (hC.actSym M⁻¹) := by
  rw [← actFun_eq_actFunPaper_of_pos hM, actFun_gaussianDensity]

/-- Left-equivariant commuting square (`eq:ActCom`):
`actFunPush M (gaussianDensity μ C hC) = gaussianDensity μ (actSym M C) (hC.actSym M)`. -/
theorem actFunPush_gaussianDensity (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) (M : LinearMap.GeneralLinearGroup ℝ V) :
    actFunPush M (gaussianDensity μ C hC) = gaussianDensity μ (actSym M C) (hC.actSym M) := by
  ext x
  rw [actFunPush_apply, ← actFun_apply, congrFun (actFun_gaussianDensity μ C hC M⁻¹) x, inv_inv]

/-- Scaling law for `gaussianNormConst` under `actSym M`:
`gaussianNormConst μ (actSym M C) (hC.actSym M) = |det M| * gaussianNormConst μ C hC`. -/
theorem gaussianNormConst_actSym (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2Tensor V) (hC : C.IsPosDef) (M : LinearMap.GeneralLinearGroup ℝ V) :
    gaussianNormConst μ (actSym M C) (hC.actSym M) =
      |LinearMap.det (M : V →ₗ[ℝ] V)| * gaussianNormConst μ C hC := by
  have h0 := congrFun (actFunPush_gaussianDensity μ C hC M) 0
  simp only [actFunPush_apply, map_zero, gaussianDensity_zero] at h0
  have hdet_mul : LinearMap.det (M⁻¹ : LinearMap.GeneralLinearGroup ℝ V).val *
      LinearMap.det (M : V →ₗ[ℝ] V) = 1 := by
    rw [← LinearMap.det_comp, ← Module.End.mul_eq_comp, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Module.End.one_eq_id, LinearMap.det_id]
  rw [eq_inv_of_mul_eq_one_left hdet_mul, abs_inv] at h0
  exact inv_injective (by rw [mul_inv, h0])

end CharacterizationAndProperties

section Sym2PosDefAPI

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V]

private lemma gaussianDensity_congr {μ : MeasureTheory.Measure V} {C₁ C₂ : Sym2Tensor V}
    (h : C₁ = C₂) (hC₁ : C₁.IsPosDef) (hC₂ : C₂.IsPosDef) :
    gaussianDensity μ C₁ hC₁ = gaussianDensity μ C₂ hC₂ := by subst h; rfl

/-- Normalized centered Gaussian density bundled over `Sym2PosDef V`. -/
noncomputable def gaussianDensityPosDef (μ : MeasureTheory.Measure V) (C : Sym2PosDef V)
    (v : V) : ℝ := gaussianDensity μ C.val C.posDef v

theorem gaussianDensityPosDef_def (μ : MeasureTheory.Measure V) (C : Sym2PosDef V) :
    gaussianDensityPosDef μ C = gaussianDensity μ C.val C.posDef := (rfl)
@[simp] theorem gaussianDensityPosDef_apply (μ : MeasureTheory.Measure V) (C : Sym2PosDef V)
    (v : V) : gaussianDensityPosDef μ C v = gaussianDensity μ C.val C.posDef v := (rfl)
/-- Smoothness (`ContDiff ℝ n`) of `gaussianDensityPosDef μ C`. -/
theorem ContDiff.gaussianDensityPosDef {n : WithTop ℕ∞}
    (μ : MeasureTheory.Measure V) (C : Sym2PosDef V) :
    ContDiff ℝ n (Papers.arxiv_2511_10663.gaussianDensityPosDef μ C) :=
  ContDiff.gaussianDensity μ C.val C.posDef

variable [BorelSpace V]

/-- `gaussianDensityPosDef μ C v` is strictly positive everywhere. -/
theorem gaussianDensityPosDef_pos (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2PosDef V) (v : V) : 0 < gaussianDensityPosDef μ C v :=
  gaussianDensity_pos μ C.val C.posDef v
/-- `gaussianDensityPosDef μ C` is integrable with respect to `μ`. -/
theorem integrable_gaussianDensityPosDef (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2PosDef V) : MeasureTheory.Integrable (gaussianDensityPosDef μ C) μ :=
  integrable_gaussianDensity μ C.val C.posDef
/-- Total integral of `gaussianDensityPosDef μ C` with respect to `μ` equals `1`. -/
theorem integral_gaussianDensityPosDef (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (C : Sym2PosDef V) : ∫ v, gaussianDensityPosDef μ C v ∂μ = 1 :=
  integral_gaussianDensity μ C.val C.posDef
/-- Convolution homomorphism `Sym2PosDef V → (V → ℝ)` (`thm:GaussConv`). -/
theorem conv_gaussianDensityPosDef (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (A B : Sym2PosDef V) :
    conv μ (gaussianDensityPosDef μ A) (gaussianDensityPosDef μ B) =
      gaussianDensityPosDef μ (A + B) :=
  conv_gaussianDensity μ A.val B.val A.posDef B.posDef

/-- Repaired `GL(V)` right equivariance on `Sym2PosDef V` (`lem:ActGaus`). -/
theorem actFun_gaussianDensityPosDef (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2PosDef V) :
    actFun M (gaussianDensityPosDef μ C) = gaussianDensityPosDef μ (actSymPosDef M⁻¹ C) := by
  rw [gaussianDensityPosDef_def, gaussianDensityPosDef_def, actFun_gaussianDensity]
  exact gaussianDensity_congr (val_actSymPosDef M⁻¹ C).symm _ _

/-- Left-equivariant commuting square on `Sym2PosDef V` (`eq:ActCom`). -/
theorem actFunPush_gaussianDensityPosDef (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (M : LinearMap.GeneralLinearGroup ℝ V) (C : Sym2PosDef V) :
    actFunPush M (gaussianDensityPosDef μ C) = gaussianDensityPosDef μ (actSymPosDef M C) := by
  rw [gaussianDensityPosDef_def, gaussianDensityPosDef_def, actFunPush_gaussianDensity]
  exact gaussianDensity_congr (val_actSymPosDef M C).symm _ _

/-- Semidirect-product compatibility (`eq:ActCom`): `(M, C) ↦ (M, gaussianDensityPosDef μ C)`
intertwines `(M₁, A) ⋊ (M₂, B) = (M₁ * M₂, A + actSymPosDef M₁ B)` with convolution and
`actFunPush`. -/
theorem gaussianDensityPosDef_semidirect_compat (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (M₁ : LinearMap.GeneralLinearGroup ℝ V) (A B : Sym2PosDef V) :
    conv μ (gaussianDensityPosDef μ A) (actFunPush M₁ (gaussianDensityPosDef μ B)) =
      gaussianDensityPosDef μ (A + actSymPosDef M₁ B) := by
  rw [actFunPush_gaussianDensityPosDef, conv_gaussianDensityPosDef]

end Sym2PosDefAPI

end Papers.arxiv_2511_10663
