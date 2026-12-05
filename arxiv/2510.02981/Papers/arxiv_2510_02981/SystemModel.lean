module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Li, Guangyue Lu, Yinghui Ye, Zehui
   Xiong, Liqin Shi, "Symbol Timing Synchronization and Signal Detection for Ambient Backscatter
   Communication", arXiv:2510.02981 (v1), https://arxiv.org/abs/2510.02981. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Ambient Backscatter Communication System Model and STO Pilot Signal

This file formalizes the scalar circularly symmetric complex Gaussian distribution on `ℂ`, the
ambient backscatter communication (AmBC) channel and ideal on-off keying (OOK) received signal
model, the effect of symbol timing offset (STO) on adjacent symbol windows, and the three-phase
backscatter device (BD) frame and alternating pilot signal model, all in Lean with standard
axioms.

## Main declarations

* `circularComplexGaussianPDFReal`, `circularComplexGaussianPDF`, `circularComplexGaussian`:
  scalar circularly symmetric complex Gaussian density and probability measure `\mathcal{CN}(0, v)`
  on `ℂ`, together with its bridge to `TauCeti.Probability.properComplexGaussianMeasure`, complex
  density representation, complex scaling law, independent addition / convolution law, mean, second
  moment, and exponential law of the squared modulus.
* `AmBCChannel`, `compositeChannel`, `directLinkPower`, `backscatterLinkPower`, `ookBitVal`,
  `ookPower`, `idealReceivedSample`, `hasLaw_idealReceivedSample`: AmBC physical channel parameters
  and ideal OOK received signal distribution.
* `transmittedSignal`, `stoWindowSample`, `hasLaw_stoWindowSample_neg_eq`,
  `hasLaw_stoWindowSample_neg_ne`, `hasLaw_stoWindowSample_pos_eq`,
  `hasLaw_stoWindowSample_pos_ne`, `majority_mismatch_of_half_lt_abs_sto_neg`,
  `majority_mismatch_of_half_lt_abs_sto_pos`: discrete-time symbol stream under STO `τ : ℤ` and
  exact characterization of transition-induced sampling errors and majority-symbol domination.
* `bdPilotFrameBits`, `pilotWindowSampleAdv`, `pilotWindowSampleDel`, `stoTransitionIndex`,
  `pilotWindowSampleSTO`, `segmentVariance`, `pilotMatrixMeasure`, `hasLaw_pilotWindowSampleSTO`,
  `hasLaw_pilotMatrixSTO`: three-phase BD frame, alternating `(0, 1)` pilot signal segments under
  advance and delay STO, unified two-segment signal model, and marginal and joint product laws.

## Source correspondence

* Section II, Eqs. `(1)`–`(2)` and Fig. 1 (`TO_conference.tex`,
  lines 66–88; `fig1.pdf`): `AmBCChannel`, `compositeChannel`, `directLinkPower`,
  `backscatterLinkPower`, `idealReceivedSample`, `hasLaw_idealReceivedSample`.
* Section II-A, Fig. 2, and Remark 1 (`TO_conference.tex`, lines 90–100; `fig2.pdf`):
  `transmittedSignal`, `stoWindowSample`, `stoWindowSample_transmittedSignal_zero`,
  `stoWindowSample_transmittedSignal_neg`, `stoWindowSample_transmittedSignal_pos`,
  `hasLaw_stoWindowSample_neg_eq`, `hasLaw_stoWindowSample_neg_ne`,
  `hasLaw_stoWindowSample_pos_eq`, `hasLaw_stoWindowSample_pos_ne`,
  `majority_mismatch_of_half_lt_abs_sto_neg`, `majority_mismatch_of_half_lt_abs_sto_pos`.
* Section III-A and Section III-B, Eqs. `(3)`–`(6)` and Figs. 3–4 (`TO_conference.tex`,
  lines 101–163; `fig3.pdf`, `fig4.pdf`): `bdPilotFrameBits`, `pilotWindowSampleAdv`,
  `pilotWindowSampleDel`, `stoTransitionIndex`, `pilotWindowSampleSTO`,
  `stoWindowSample_bdPilotFrame_neg`, `stoWindowSample_bdPilotFrame_pos`, `segmentVariance`,
  `pilotMatrixMeasure`, `hasLaw_pilotWindowSampleSTO`, `hasLaw_pilotMatrixSTO`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2510_02981

/-! ### Scalar circularly symmetric complex Gaussian law on `ℂ` -/

/-- Real-valued probability density function of the scalar circularly symmetric complex Gaussian
law with zero mean and variance `v` on `ℂ`, set to `0` when `v ≤ 0`. -/
def circularComplexGaussianPDFReal (v : ℝ) (z : ℂ) : ℝ :=
  if 0 < v then (Real.pi * v)⁻¹ * Real.exp (-‖z‖ ^ 2 / v) else 0

/-- Definitional unfolding of `circularComplexGaussianPDFReal`. -/
theorem circularComplexGaussianPDFReal_def (v : ℝ) (z : ℂ) :
    circularComplexGaussianPDFReal v z =
      if 0 < v then (Real.pi * v)⁻¹ * Real.exp (-‖z‖ ^ 2 / v) else 0 := rfl

/-- Explicit formula for `circularComplexGaussianPDFReal` at positive variance `0 < v`. -/
@[simp, grind =]
theorem circularComplexGaussianPDFReal_of_pos {v : ℝ} (hv : 0 < v) (z : ℂ) :
    circularComplexGaussianPDFReal v z = (Real.pi * v)⁻¹ * Real.exp (-‖z‖ ^ 2 / v) :=
  ite_eq_left hv

/-- `circularComplexGaussianPDFReal` vanishes when `v ≤ 0`. -/
@[simp, grind =]
theorem circularComplexGaussianPDFReal_of_nonpos {v : ℝ} (hv : v ≤ 0) (z : ℂ) :
    circularComplexGaussianPDFReal v z = 0 :=
  ite_eq_right (not_lt_of_ge hv)

/-- `circularComplexGaussianPDFReal` is everywhere nonnegative. -/
theorem circularComplexGaussianPDFReal_nonneg (v : ℝ) (z : ℂ) :
    0 ≤ circularComplexGaussianPDFReal v z := by
  by_cases hv : 0 < v
  · rw [circularComplexGaussianPDFReal_of_pos hv]
    positivity
  · rw [circularComplexGaussianPDFReal_of_nonpos (le_of_not_gt hv)]

/-- `circularComplexGaussianPDFReal` is strictly positive whenever `0 < v`. -/
theorem circularComplexGaussianPDFReal_pos {v : ℝ} (hv : 0 < v) (z : ℂ) :
    0 < circularComplexGaussianPDFReal v z := by
  rw [circularComplexGaussianPDFReal_of_pos hv]
  positivity

/-- `circularComplexGaussianPDFReal v` is measurable for every `v : ℝ`. -/
@[fun_prop]
theorem measurable_circularComplexGaussianPDFReal (v : ℝ) :
    Measurable (circularComplexGaussianPDFReal v) := by
  by_cases hv : 0 < v
  · have heq : circularComplexGaussianPDFReal v =
        fun z ↦ (Real.pi * v)⁻¹ * Real.exp (-‖z‖ ^ 2 / v) :=
      funext fun z ↦ circularComplexGaussianPDFReal_of_pos hv z
    rw [heq]
    fun_prop
  · have heq : circularComplexGaussianPDFReal v = 0 :=
      funext fun z ↦ circularComplexGaussianPDFReal_of_nonpos (le_of_not_gt hv) z
    rw [heq]
    exact measurable_const

/-- `circularComplexGaussianPDFReal v` is strongly measurable for every `v : ℝ`. -/
@[fun_prop]
theorem stronglyMeasurable_circularComplexGaussianPDFReal (v : ℝ) :
    StronglyMeasurable (circularComplexGaussianPDFReal v) :=
  (measurable_circularComplexGaussianPDFReal v).stronglyMeasurable

/-- Extended nonnegative density of the scalar circularly symmetric complex Gaussian law with
zero mean and variance `v` on `ℂ`. -/
def circularComplexGaussianPDF (v : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (circularComplexGaussianPDFReal v z)

/-- Definitional unfolding of `circularComplexGaussianPDF`. -/
theorem circularComplexGaussianPDF_def (v : ℝ) (z : ℂ) :
    circularComplexGaussianPDF v z = ENNReal.ofReal (circularComplexGaussianPDFReal v z) := rfl

/-- Converting `circularComplexGaussianPDF` to `ℝ` recovers `circularComplexGaussianPDFReal`. -/
@[simp, grind =]
theorem toReal_circularComplexGaussianPDF (v : ℝ) (z : ℂ) :
    (circularComplexGaussianPDF v z).toReal = circularComplexGaussianPDFReal v z :=
  ENNReal.toReal_ofReal (circularComplexGaussianPDFReal_nonneg v z)

/-- `circularComplexGaussianPDF` vanishes when `v ≤ 0`. -/
@[simp, grind =]
theorem circularComplexGaussianPDF_of_nonpos {v : ℝ} (hv : v ≤ 0) (z : ℂ) :
    circularComplexGaussianPDF v z = 0 := by
  simp [circularComplexGaussianPDF_def, hv]

/-- `circularComplexGaussianPDF` is strictly positive when `0 < v`. -/
theorem circularComplexGaussianPDF_pos {v : ℝ} (hv : 0 < v) (z : ℂ) :
    0 < circularComplexGaussianPDF v z :=
  ENNReal.ofReal_pos.mpr (circularComplexGaussianPDFReal_pos hv z)

/-- `circularComplexGaussianPDF` is everywhere finite. -/
@[simp]
theorem circularComplexGaussianPDF_ne_top (v : ℝ) (z : ℂ) :
    circularComplexGaussianPDF v z ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- `circularComplexGaussianPDF` is strictly below `⊤`. -/
@[simp]
theorem circularComplexGaussianPDF_lt_top (v : ℝ) (z : ℂ) :
    circularComplexGaussianPDF v z < ⊤ :=
  ENNReal.ofReal_lt_top

/-- `circularComplexGaussianPDF v` is measurable for every `v : ℝ`. -/
@[fun_prop]
theorem measurable_circularComplexGaussianPDF (v : ℝ) :
    Measurable (circularComplexGaussianPDF v) :=
  (measurable_circularComplexGaussianPDFReal v).ennreal_ofReal

/-- Scalar circularly symmetric complex Gaussian probability measure with zero mean and variance
`v` on `ℂ`, defined as the pushforward of independent real and imaginary Gaussians of variance
`v / 2`. For `v ≤ 0`, this is the Dirac point mass at `0`. -/
def circularComplexGaussian (v : ℝ) : Measure ℂ :=
  ((gaussianReal 0 (v / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal)).map
    Complex.measurableEquivRealProd.symm

/-- Definitional unfolding of `circularComplexGaussian`. -/
theorem circularComplexGaussian_def (v : ℝ) :
    circularComplexGaussian v =
      ((gaussianReal 0 (v / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal)).map
        Complex.measurableEquivRealProd.symm := rfl

/-- `circularComplexGaussian v` is a probability measure for every `v : ℝ`. -/
theorem isProbabilityMeasure_circularComplexGaussian (v : ℝ) :
    IsProbabilityMeasure (circularComplexGaussian v) := by
  rw [circularComplexGaussian_def]
  infer_instance

/-- Probability measure instance for `circularComplexGaussian v`. -/
instance instIsProbabilityMeasureCircularComplexGaussian (v : ℝ) :
    IsProbabilityMeasure (circularComplexGaussian v) :=
  isProbabilityMeasure_circularComplexGaussian v

/-- When `v ≤ 0`, `circularComplexGaussian v` reduces to the Dirac measure at `0`. -/
@[simp, grind =]
theorem circularComplexGaussian_of_nonpos {v : ℝ} (hv : v ≤ 0) :
    circularComplexGaussian v = Measure.dirac 0 := by
  have hv2 : (v / 2).toNNReal = 0 :=
    Real.toNNReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hv (by norm_num))
  rw [circularComplexGaussian_def, hv2, gaussianReal_zero_var, Measure.dirac_prod_dirac,
    Measure.map_dirac' Complex.measurableEquivRealProd.symm.measurable]
  simp only [Complex.measurableEquivRealProd_symm_apply]
  congr 1

/-- At `v = 0`, `circularComplexGaussian 0` is the Dirac measure at `0`. -/
theorem circularComplexGaussian_zero : circularComplexGaussian 0 = Measure.dirac 0 :=
  circularComplexGaussian_of_nonpos le_rfl

private lemma unitCovariance_posSemidef_iff (v : ℝ) :
    (Matrix.of (fun (_ _ : Unit) ↦ (v : ℂ))).PosSemidef ↔ 0 ≤ v := by
  constructor
  · intro h
    have hdiag := RCLike.nonneg_iff.mp (h.diag_nonneg (i := ()))
    simpa using hdiag.1
  · intro hv
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; simp
    · have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * Matrix.of (fun (_ _ : Unit) ↦ (v : ℂ)) i j * xj) =
          (v : ℂ) * (star (x ()) * x ()) := by
        by_cases hx : x () = 0
        · have hx0 : x = 0 := Finsupp.ext fun _ ↦ hx
          simp [hx0]
        · have hsupp : x.support = {()} := by ext i; simp [hx]
          simp [Finsupp.sum, hsupp]
          ring
      rw [hsum, Complex.star_def, Complex.conj_mul']
      norm_cast
      exact mul_nonneg hv (sq_nonneg _)

/-- The scalar circularly symmetric complex Gaussian law agrees with the single-coordinate
marginal of `TauCeti.Probability.properComplexGaussianMeasure` at mean `0` and covariance `v`. -/
theorem circularComplexGaussian_eq_map_properComplexGaussianMeasure (v : ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.of fun _ _ ↦ (v : ℂ))).map (fun z ↦ z ()) =
      circularComplexGaussian v := by
  by_cases hv : 0 ≤ v
  · have hC : (Matrix.of fun (_ _ : Unit) ↦ (v : ℂ)).PosSemidef :=
      (unitCovariance_posSemidef_iff v).mpr hv
    have hreim := TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure
      (0 : Unit → ℂ) hC ()
    simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im, sub_zero, Matrix.of_apply,
      Complex.ofReal_re] at hreim
    have hmap := congrArg (Measure.map Complex.measurableEquivRealProd.symm) hreim
    rw [Measure.map_map Complex.measurableEquivRealProd.symm.measurable (by fun_prop)] at hmap
    simpa only [circularComplexGaussian_def, Function.comp_def,
      Complex.measurableEquivRealProd_symm_apply, Complex.re_add_im] using hmap
  · have hvlt : v < 0 := lt_of_not_ge hv
    have hnot : ¬ (Matrix.of fun (_ _ : Unit) ↦ (v : ℂ)).PosSemidef := by
      rwa [unitCovariance_posSemidef_iff]
    rw [TauCeti.Probability.properComplexGaussianMeasure_of_not_posSemidef _ hnot,
      Measure.map_dirac' (measurable_pi_apply ()), Pi.zero_apply,
      circularComplexGaussian_of_nonpos hvlt.le]

/-- At positive variance `0 < v`, `circularComplexGaussian v` has density
`circularComplexGaussianPDF v` with respect to planar Lebesgue measure on `ℂ`. -/
theorem circularComplexGaussian_eq_withDensity {v : ℝ} (hv : 0 < v) :
    circularComplexGaussian v = volume.withDensity (circularComplexGaussianPDF v) := by
  have hr : (v / 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    linarith
  have hrv : ((v / 2).toNNReal : ℝ) = v / 2 := Real.coe_toNNReal _ (by linarith)
  rw [circularComplexGaussian_def, gaussianReal_of_var_ne_zero _ hr,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  have hvol : (volume : Measure ℝ).prod (volume : Measure ℝ) = volume :=
    (Measure.volume_eq_prod (α := ℝ) (β := ℝ)).symm
  rw [hvol]
  let e : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    gaussianPDF 0 (v / 2).toNNReal p.1 * gaussianPDF 0 (v / 2).toNNReal p.2
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hmap : (volume.withDensity g).map e.symm =
      volume.withDensity (fun z : ℂ ↦ g (e z)) := by
    ext s hs
    rw [e.symm.measurableEmbedding.map_apply, withDensity_apply _ (e.symm.measurable hs),
      withDensity_apply _ hs,
      ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
        e.symm.measurableEmbedding (fun z ↦ g (e z)) s]
    · rfl
  rw [hmap]
  apply withDensity_congr_ae
  refine ae_of_all _ fun z ↦ ?_
  simp only [g, e, Complex.measurableEquivRealProd_apply, circularComplexGaussianPDF_def,
    circularComplexGaussianPDFReal_of_pos hv, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, hrv]
  have hsqrt : √(2 * Real.pi * (v / 2)) = √(Real.pi * v) := by congr 1; ring
  rw [hsqrt, ← mul_assoc, mul_assoc (√(Real.pi * v))⁻¹ _ (√(Real.pi * v))⁻¹,
    mul_comm (Real.exp _) (√(Real.pi * v))⁻¹, ← mul_assoc (√(Real.pi * v))⁻¹,
    ← mul_inv, Real.mul_self_sqrt (by positivity), mul_assoc, ← Real.exp_add]
  congr 1
  rw [Real.exp_eq_exp]
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  rw [hsq]
  field_simp
  ring

/-- The extended density `circularComplexGaussianPDF v` integrates to `1` for `0 < v`. -/
@[simp]
theorem lintegral_circularComplexGaussianPDF_eq_one {v : ℝ} (hv : 0 < v) :
    ∫⁻ z, circularComplexGaussianPDF v z = 1 := by
  have h : circularComplexGaussian v Set.univ = 1 := measure_univ
  rwa [circularComplexGaussian_eq_withDensity hv, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

/-- The real density `circularComplexGaussianPDFReal v` integrates to `1` for `0 < v`. -/
theorem integral_circularComplexGaussianPDFReal_eq_one {v : ℝ} (hv : 0 < v) :
    ∫ z, circularComplexGaussianPDFReal v z = 1 := by
  simp_rw [← toReal_circularComplexGaussianPDF]
  rw [integral_toReal (measurable_circularComplexGaussianPDF v).aemeasurable
      (ae_of_all _ fun z ↦ circularComplexGaussianPDF_lt_top v z),
    lintegral_circularComplexGaussianPDF_eq_one hv, ENNReal.toReal_one]

/-- `circularComplexGaussianPDFReal v` is integrable with respect to Lebesgue measure on `ℂ` for
every `v : ℝ`. -/
@[fun_prop]
theorem integrable_circularComplexGaussianPDFReal (v : ℝ) :
    Integrable (circularComplexGaussianPDFReal v) := by
  by_cases hv : 0 < v
  · refine Integrable.of_integral_ne_zero ?_
    rw [integral_circularComplexGaussianPDFReal_eq_one hv]
    exact one_ne_zero
  · have heq : circularComplexGaussianPDFReal v = 0 :=
      funext fun z ↦ circularComplexGaussianPDFReal_of_nonpos (le_of_not_gt hv) z
    rw [heq]
    exact integrable_zero _ _ _

/-- Characteristic function of `circularComplexGaussian v` for `0 ≤ v`. -/
theorem charFun_circularComplexGaussian {v : ℝ} (hv : 0 ≤ v) (t : ℂ) :
    charFun (circularComplexGaussian v) t =
      Complex.exp (-(v : ℂ) * (‖t‖ ^ 2 : ℂ) / 4) := by
  have hrv : ((v / 2).toNNReal : ℝ) = v / 2 := Real.coe_toNNReal _ (by linarith)
  rw [charFun_apply, circularComplexGaussian_def,
    integral_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable (by fun_prop)]
  have heq : (fun p : ℝ × ℝ ↦ Complex.exp
      ((⟪Complex.measurableEquivRealProd.symm p, t⟫ : ℂ) * Complex.I)) =
      fun p : ℝ × ℝ ↦
        Complex.exp ((t.re * p.1) * Complex.I) * Complex.exp ((t.im * p.2) * Complex.I) := by
    funext p
    rw [← Complex.exp_add]
    congr 1
    have hinner : ⟪Complex.measurableEquivRealProd.symm p, t⟫ = t.re * p.1 + t.im * p.2 := by
      simp [Complex.measurableEquivRealProd_symm_apply]
    rw [hinner]
    push_cast
    ring
  rw [heq, integral_prod_mul
    (f := fun x : ℝ ↦ Complex.exp ((t.re * x : ℂ) * Complex.I))
    (g := fun y : ℝ ↦ Complex.exp ((t.im * y : ℂ) * Complex.I))]
  have h1 : (∫ x : ℝ, Complex.exp ((t.re * x) * Complex.I) ∂gaussianReal 0 (v / 2).toNNReal) =
      charFun (gaussianReal 0 (v / 2).toNNReal) t.re := by rw [charFun_apply_real]
  have h2 : (∫ y : ℝ, Complex.exp ((t.im * y) * Complex.I) ∂gaussianReal 0 (v / 2).toNNReal) =
      charFun (gaussianReal 0 (v / 2).toNNReal) t.im := by rw [charFun_apply_real]
  rw [h1, h2, charFun_gaussianReal, charFun_gaussianReal, hrv, ← Complex.exp_add]
  congr 1
  have hsq : (‖t‖ : ℂ) ^ 2 = (t.re : ℂ) ^ 2 + (t.im : ℂ) ^ 2 := by
    exact_mod_cast (by rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two] :
      ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2)
  rw [hsq]
  push_cast
  ring

/-- Complex scalar multiplication scales the variance of `circularComplexGaussian` by `‖α‖ ^ 2`. -/
@[simp]
theorem circularComplexGaussian_map_const_mul (α : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (circularComplexGaussian v).map (fun z ↦ α * z) =
      circularComplexGaussian (‖α‖ ^ 2 * v) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (v : ℂ)
  let L : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ α
  have hC : C.PosSemidef := (unitCovariance_posSemidef_iff v).mpr hv
  have hmap := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Unit → ℂ) hC L 0
  have hcov : L * C * Lᴴ = Matrix.of fun _ _ ↦ ((‖α‖ ^ 2 * v : ℝ) : ℂ) := by
    ext i j
    simp only [L, C, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_unique, Complex.star_def]
    have hmul : α * (v : ℂ) * (starRingEnd ℂ) α = (v : ℂ) * (α * (starRingEnd ℂ) α) := by ring
    rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [hcov] at hmap
  have heq1 : (fun z : Unit → ℂ ↦ L *ᵥ z + 0) = fun z ↦ fun _ ↦ α * z () := by
    funext z _; simp [L, Matrix.mulVec, dotProduct]
  have heq2 : (L *ᵥ (0 : Unit → ℂ) + 0) = (0 : Unit → ℂ) := by ext _; simp
  rw [heq1, heq2] at hmap
  have hproj := congrArg (Measure.map (fun z : Unit → ℂ ↦ z ())) hmap
  rw [Measure.map_map (measurable_pi_apply ()) (by fun_prop)] at hproj
  have hleft : ((fun z : Unit → ℂ ↦ z ()) ∘ fun z : Unit → ℂ ↦ fun _ ↦ α * z ()) =
      (fun z : ℂ ↦ α * z) ∘ (fun z : Unit → ℂ ↦ z ()) := rfl
  rw [hleft, ← Measure.map_map (measurable_const_mul α) (measurable_pi_apply ()),
    circularComplexGaussian_eq_map_properComplexGaussianMeasure,
    circularComplexGaussian_eq_map_properComplexGaussianMeasure] at hproj
  exact hproj

/-- Complex scalar multiplication preserves the `circularComplexGaussian` law and scales its
variance by `‖α‖ ^ 2`. -/
theorem hasLaw_const_mul_circularComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hZ : HasLaw Z (circularComplexGaussian v) P) (α : ℂ) :
    HasLaw (fun ω ↦ α * Z ω) (circularComplexGaussian (‖α‖ ^ 2 * v)) P :=
  (HasLaw.mk (measurable_const_mul α).aemeasurable
    (circularComplexGaussian_map_const_mul α hv)).fun_comp hZ

/-- Convolution of independent `circularComplexGaussian` laws adds their variances. -/
theorem circularComplexGaussian_conv_circularComplexGaussian {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁)
    (hv₂ : 0 ≤ v₂) :
    (circularComplexGaussian v₁) ∗ (circularComplexGaussian v₂) =
      circularComplexGaussian (v₁ + v₂) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_conv, charFun_circularComplexGaussian hv₁, charFun_circularComplexGaussian hv₂,
    charFun_circularComplexGaussian (add_nonneg hv₁ hv₂), ← Complex.exp_add]
  congr 1; push_cast; ring

/-- The sum of two independent `circularComplexGaussian` random variables is
`circularComplexGaussian` with variance equal to the sum of their variances. -/
theorem hasLaw_add_circularComplexGaussian_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℂ} {v₁ v₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hXY : IndepFun X Y P)
    (hX : HasLaw X (circularComplexGaussian v₁) P)
    (hY : HasLaw Y (circularComplexGaussian v₂) P) :
    HasLaw (fun ω ↦ X ω + Y ω) (circularComplexGaussian (v₁ + v₂)) P := by
  have hadd := hXY.hasLaw_add hX hY
  rwa [circularComplexGaussian_conv_circularComplexGaussian hv₁ hv₂] at hadd

/-- For independent `X ~ CN(0, v₁)` and `Y ~ CN(0, v₂)`, the affine combination `α * X + Y` has
law `CN(0, ‖α‖ ^ 2 * v₁ + v₂)`. -/
theorem hasLaw_const_mul_add_circularComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℂ} {v₁ v₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hXY : IndepFun X Y P)
    (hX : HasLaw X (circularComplexGaussian v₁) P)
    (hY : HasLaw Y (circularComplexGaussian v₂) P) (α : ℂ) :
    HasLaw (fun ω ↦ α * X ω + Y ω) (circularComplexGaussian (‖α‖ ^ 2 * v₁ + v₂)) P :=
  hasLaw_add_circularComplexGaussian_of_indepFun (mul_nonneg (sq_nonneg _) hv₁) hv₂
    (hXY.comp (measurable_const_mul α) measurable_id)
    (hasLaw_const_mul_circularComplexGaussian hv₁ hX α) hY

/-- The Bochner mean of `circularComplexGaussian v` is `0` for every `v : ℝ`. -/
@[simp]
theorem integral_id_circularComplexGaussian (v : ℝ) :
    ∫ z, z ∂circularComplexGaussian v = 0 := by
  let r := (v / 2).toNNReal
  rw [circularComplexGaussian_def,
    integral_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable (by fun_prop)]
  have hint : Integrable (fun x : ℝ ↦ (x : ℂ)) (gaussianReal 0 r) :=
    Complex.ofRealCLM.integrable_comp ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ))
      ((gaussianReal 0 r).prod (gaussianReal 0 r)) := hint.comp_fst (gaussianReal 0 r)
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ (p.2 : ℂ) * Complex.I)
      ((gaussianReal 0 r).prod (gaussianReal 0 r)) :=
    (hint.comp_snd (gaussianReal 0 r)).mul_const Complex.I
  have hadd : (fun p : ℝ × ℝ ↦ Complex.measurableEquivRealProd.symm p) =
      fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;> simp
  have hre : ∫ x : ℝ, (x : ℂ) ∂gaussianReal 0 r = 0 := by
    have hc := Complex.ofRealCLM.integral_comp_comm
      ((memLp_id_gaussianReal (μ := 0) (v := r) 1).integrable le_rfl)
    simp only [Complex.ofRealCLM_apply, id_eq, integral_id_gaussianReal, Complex.ofReal_zero] at hc
    exact hc
  rw [hadd, integral_add hint1 hint2, integral_prod _ hint1, integral_prod _ hint2]
  simp [integral_mul_const, hre]

/-- The squared modulus `z ↦ ‖z‖ ^ 2` is integrable against `circularComplexGaussian v` for
every `v : ℝ`. -/
@[fun_prop]
theorem integrable_norm_sq_circularComplexGaussian (v : ℝ) :
    Integrable (fun z ↦ ‖z‖ ^ 2) (circularComplexGaussian v) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (v : ℂ)
  rw [← circularComplexGaussian_eq_map_properComplexGaussianMeasure v]
  refine (integrable_map_measure
    (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable
    (measurable_pi_apply ()).aemeasurable).mpr ?_
  simpa only [Function.comp_def, Pi.zero_apply, sub_zero] using
    TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ) C ()

/-- For `0 ≤ v`, the second moment `∫ z, ‖z‖ ^ 2 ∂circularComplexGaussian v` equals `v`. -/
@[simp]
theorem integral_norm_sq_circularComplexGaussian {v : ℝ} (hv : 0 ≤ v) :
    ∫ z, ‖z‖ ^ 2 ∂circularComplexGaussian v = v := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (v : ℂ)
  have hC : C.PosSemidef := (unitCovariance_posSemidef_iff v).mpr hv
  rw [← circularComplexGaussian_eq_map_properComplexGaussianMeasure v,
    integral_map (measurable_pi_apply ()).aemeasurable (by fun_prop)]
  simpa only [Function.comp_def, Pi.zero_apply, sub_zero, C, Matrix.of_apply, Complex.ofReal_re]
    using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Unit → ℂ) hC ()

/-- For nonnegative variances, two `circularComplexGaussian` laws are equal if and only if
their variances are equal. -/
theorem circularComplexGaussian_ext_iff {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    circularComplexGaussian v₁ = circularComplexGaussian v₂ ↔ v₁ = v₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hint := congrArg (fun μ : Measure ℂ ↦ ∫ z, ‖z‖ ^ 2 ∂μ) h
  simpa only [integral_norm_sq_circularComplexGaussian hv₁,
    integral_norm_sq_circularComplexGaussian hv₂] using hint

/-- For `0 < v`, the squared modulus of a `circularComplexGaussian v` random variable follows
the exponential distribution with rate `v⁻¹`. -/
@[simp]
theorem circularComplexGaussian_map_norm_sq {v : ℝ} (hv : 0 < v) :
    (circularComplexGaussian v).map (fun z ↦ ‖z‖ ^ 2) = expMeasure v⁻¹ := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (v : ℂ)
  have hC : C.PosSemidef := (unitCovariance_posSemidef_iff v).mpr hv.le
  have h := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Unit → ℂ) hC ()
  simp only [Pi.zero_apply, sub_zero, C, Matrix.of_apply, Complex.ofReal_re] at h
  rw [TauCeti.Probability.expMeasure_map_const_mul hv, one_div] at h
  rw [← circularComplexGaussian_eq_map_properComplexGaussianMeasure v,
    Measure.map_map (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2) (measurable_pi_apply ())]
  exact h

/-- If `Z` has law `circularComplexGaussian v` with `0 < v`, then `‖Z‖ ^ 2` has exponential
law with rate `v⁻¹`. -/
theorem hasLaw_norm_sq_circularComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℂ} {v : ℝ} (hv : 0 < v)
    (hZ : HasLaw Z (circularComplexGaussian v) P) :
    HasLaw (fun ω ↦ ‖Z ω‖ ^ 2) (expMeasure v⁻¹) P :=
  (HasLaw.mk (by fun_prop : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2)).aemeasurable
    (circularComplexGaussian_map_norm_sq hv)).fun_comp hZ

/-! ### AmBC channel parameters and ideal OOK synchronization model -/

/-- Physical channel parameters of the ambient backscatter communication (AmBC) link:
- `h`: direct ambient-RF-source-to-BR fading coefficient,
- `ζ`: ambient-RF-source-to-BD fading coefficient,
- `g`: BD-to-BR fading coefficient,
- `σsSq`: ambient RF source signal variance,
- `σwSq`: BR thermal noise variance. -/
@[ext]
structure AmBCChannel where
  /-- Direct channel fading coefficient from the ambient RF source to the BR. -/
  h : ℂ
  /-- Channel fading coefficient from the ambient RF source to the BD. -/
  ζ : ℂ
  /-- Backscatter channel fading coefficient from the BD to the BR. -/
  g : ℂ
  /-- Variance of the ambient RF source signal. -/
  σsSq : ℝ
  /-- Variance of the thermal noise at the BR. -/
  σwSq : ℝ

/-- Composite channel coefficient `h + ζ * g` when the BD transmits bit `1`. -/
def compositeChannel (h ζ g : ℂ) : ℂ := h + ζ * g

/-- Definitional unfolding of `compositeChannel`. -/
theorem compositeChannel_def (h ζ g : ℂ) :
    compositeChannel h ζ g = h + ζ * g := rfl

/-- Composite channel coefficient of an `AmBCChannel`. -/
def AmBCChannel.μ (ch : AmBCChannel) : ℂ := compositeChannel ch.h ch.ζ ch.g

/-- Definitional unfolding of `AmBCChannel.μ`. -/
@[simp, grind =]
theorem AmBCChannel.μ_def (ch : AmBCChannel) :
    ch.μ = compositeChannel ch.h ch.ζ ch.g := rfl

/-- Received signal variance under bit `0` (direct link only): `‖h‖ ^ 2 * σsSq + σwSq`. -/
def directLinkPower (h : ℂ) (σsSq σwSq : ℝ) : ℝ := ‖h‖ ^ 2 * σsSq + σwSq

/-- Definitional unfolding of `directLinkPower`. -/
theorem directLinkPower_def (h : ℂ) (σsSq σwSq : ℝ) :
    directLinkPower h σsSq σwSq = ‖h‖ ^ 2 * σsSq + σwSq := rfl

/-- Received signal variance under bit `0` for an `AmBCChannel`. -/
def AmBCChannel.P0 (ch : AmBCChannel) : ℝ := directLinkPower ch.h ch.σsSq ch.σwSq

/-- Definitional unfolding of `AmBCChannel.P0`. -/
@[simp, grind =]
theorem AmBCChannel.P0_def (ch : AmBCChannel) :
    ch.P0 = directLinkPower ch.h ch.σsSq ch.σwSq := rfl

/-- Received signal variance under bit `1` (direct plus backscatter link):
`‖h + ζ * g‖ ^ 2 * σsSq + σwSq`. -/
def backscatterLinkPower (h ζ g : ℂ) (σsSq σwSq : ℝ) : ℝ :=
  ‖compositeChannel h ζ g‖ ^ 2 * σsSq + σwSq

/-- Definitional unfolding of `backscatterLinkPower`. -/
theorem backscatterLinkPower_def (h ζ g : ℂ) (σsSq σwSq : ℝ) :
    backscatterLinkPower h ζ g σsSq σwSq = ‖compositeChannel h ζ g‖ ^ 2 * σsSq + σwSq := rfl

/-- Received signal variance under bit `1` for an `AmBCChannel`. -/
def AmBCChannel.P1 (ch : AmBCChannel) : ℝ :=
  backscatterLinkPower ch.h ch.ζ ch.g ch.σsSq ch.σwSq

/-- Definitional unfolding of `AmBCChannel.P1`. -/
@[simp, grind =]
theorem AmBCChannel.P1_def (ch : AmBCChannel) :
    ch.P1 = backscatterLinkPower ch.h ch.ζ ch.g ch.σsSq ch.σwSq := rfl

/-- Complex OOK symbol value corresponding to a Boolean bit (`false ↦ 0`, `true ↦ 1`). -/
def ookBitVal (b : Bool) : ℂ := if b then 1 else 0

/-- Definitional unfolding of `ookBitVal`. -/
theorem ookBitVal_def (b : Bool) : ookBitVal b = if b then 1 else 0 := rfl

/-- OOK value of bit `0` (`false`) is `0`. -/
@[simp, grind =]
theorem ookBitVal_false : ookBitVal false = 0 := rfl

/-- OOK value of bit `1` (`true`) is `1`. -/
@[simp, grind =]
theorem ookBitVal_true : ookBitVal true = 1 := rfl

/-- Received signal variance under OOK bit `b`. -/
def ookPower (h ζ g : ℂ) (σsSq σwSq : ℝ) (b : Bool) : ℝ :=
  if b then backscatterLinkPower h ζ g σsSq σwSq else directLinkPower h σsSq σwSq

/-- Definitional unfolding of `ookPower`. -/
theorem ookPower_def (h ζ g : ℂ) (σsSq σwSq : ℝ) (b : Bool) :
    ookPower h ζ g σsSq σwSq b =
      if b then backscatterLinkPower h ζ g σsSq σwSq else directLinkPower h σsSq σwSq := rfl

/-- Received power at bit `0` (`false`) equals `directLinkPower`. -/
@[simp, grind =]
theorem ookPower_false (h ζ g : ℂ) (σsSq σwSq : ℝ) :
    ookPower h ζ g σsSq σwSq false = directLinkPower h σsSq σwSq := rfl

/-- Received power at bit `1` (`true`) equals `backscatterLinkPower`. -/
@[simp, grind =]
theorem ookPower_true (h ζ g : ℂ) (σsSq σwSq : ℝ) :
    ookPower h ζ g σsSq σwSq true = backscatterLinkPower h ζ g σsSq σwSq := rfl

/-- Received signal variance under OOK bit `b` for an `AmBCChannel`. -/
def AmBCChannel.power (ch : AmBCChannel) (b : Bool) : ℝ :=
  ookPower ch.h ch.ζ ch.g ch.σsSq ch.σwSq b

/-- Definitional unfolding of `AmBCChannel.power`. -/
@[simp, grind =]
theorem AmBCChannel.power_def (ch : AmBCChannel) (b : Bool) :
    ch.power b = ookPower ch.h ch.ζ ch.g ch.σsSq ch.σwSq b := rfl

/-- `directLinkPower` is nonnegative when `0 ≤ σsSq` and `0 ≤ σwSq`. -/
theorem directLinkPower_nonneg (h : ℂ) {σsSq σwSq : ℝ} (hs : 0 ≤ σsSq) (hw : 0 ≤ σwSq) :
    0 ≤ directLinkPower h σsSq σwSq := by
  rw [directLinkPower_def]
  positivity

/-- `backscatterLinkPower` is nonnegative when `0 ≤ σsSq` and `0 ≤ σwSq`. -/
theorem backscatterLinkPower_nonneg (h ζ g : ℂ) {σsSq σwSq : ℝ} (hs : 0 ≤ σsSq) (hw : 0 ≤ σwSq) :
    0 ≤ backscatterLinkPower h ζ g σsSq σwSq := by
  rw [backscatterLinkPower_def]
  positivity

/-- `ookPower` is nonnegative when `0 ≤ σsSq` and `0 ≤ σwSq`. -/
theorem ookPower_nonneg (h ζ g : ℂ) {σsSq σwSq : ℝ} (hs : 0 ≤ σsSq) (hw : 0 ≤ σwSq) (b : Bool) :
    0 ≤ ookPower h ζ g σsSq σwSq b := by
  cases b
  · exact directLinkPower_nonneg h hs hw
  · exact backscatterLinkPower_nonneg h ζ g hs hw

/-- `directLinkPower` is strictly positive when `0 ≤ σsSq` and `0 < σwSq`. -/
theorem directLinkPower_pos (h : ℂ) {σsSq σwSq : ℝ} (hs : 0 ≤ σsSq) (hw : 0 < σwSq) :
    0 < directLinkPower h σsSq σwSq := by
  rw [directLinkPower_def]
  positivity

/-- `backscatterLinkPower` is strictly positive when `0 ≤ σsSq` and `0 < σwSq`. -/
theorem backscatterLinkPower_pos (h ζ g : ℂ) {σsSq σwSq : ℝ} (hs : 0 ≤ σsSq) (hw : 0 < σwSq) :
    0 < backscatterLinkPower h ζ g σsSq σwSq := by
  rw [backscatterLinkPower_def]
  positivity

/-- `ookPower` is strictly positive when `0 ≤ σsSq` and `0 < σwSq`. -/
theorem ookPower_pos (h ζ g : ℂ) {σsSq σwSq : ℝ} (hs : 0 ≤ σsSq) (hw : 0 < σwSq) (b : Bool) :
    0 < ookPower h ζ g σsSq σwSq b := by
  cases b
  · exact directLinkPower_pos h hs hw
  · exact backscatterLinkPower_pos h ζ g hs hw

/-- The two OOK powers coincide if and only if either the RF source variance vanishes or the
direct and composite channel magnitudes coincide. -/
theorem directLinkPower_eq_backscatterLinkPower_iff (h ζ g : ℂ) (σsSq σwSq : ℝ) :
    directLinkPower h σsSq σwSq = backscatterLinkPower h ζ g σsSq σwSq ↔
      σsSq = 0 ∨ ‖h‖ = ‖compositeChannel h ζ g‖ := by
  rw [directLinkPower_def, backscatterLinkPower_def]
  constructor
  · intro heq
    have hdiff : (‖h‖ ^ 2 - ‖compositeChannel h ζ g‖ ^ 2) * σsSq = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hnorm | hs0
    · right
      have hsq : ‖h‖ ^ 2 = ‖compositeChannel h ζ g‖ ^ 2 := sub_eq_zero.mp hnorm
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    · exact Or.inl hs0
  · rintro (rfl | hnorm)
    · simp
    · rw [hnorm]

/-- Ideal synchronized received sample at the BR for OOK bit `b`, ambient RF sample `s`, and
thermal noise sample `w`. -/
def idealReceivedSample (h ζ g : ℂ) (b : Bool) (s w : ℂ) : ℂ :=
  h * s + ζ * g * ookBitVal b * s + w

/-- Definitional unfolding of `idealReceivedSample`. -/
theorem idealReceivedSample_def (h ζ g : ℂ) (b : Bool) (s w : ℂ) :
    idealReceivedSample h ζ g b s w = h * s + ζ * g * ookBitVal b * s + w := rfl

/-- Under bit `0` (`false`), the ideal received sample equals `h * s + w`. -/
@[simp, grind =]
theorem idealReceivedSample_false (h ζ g s w : ℂ) :
    idealReceivedSample h ζ g false s w = h * s + w := by
  simp [idealReceivedSample_def]

/-- Under bit `1` (`true`), the ideal received sample equals `compositeChannel h ζ g * s + w`. -/
@[simp, grind =]
theorem idealReceivedSample_true (h ζ g s w : ℂ) :
    idealReceivedSample h ζ g true s w = compositeChannel h ζ g * s + w := by
  simp only [idealReceivedSample_def, ookBitVal_true, compositeChannel_def]
  ring

/-- `idealReceivedSample` is measurable in `(s, w)`. -/
@[fun_prop]
theorem measurable_idealReceivedSample (h ζ g : ℂ) (b : Bool) :
    Measurable (fun p : ℂ × ℂ ↦ idealReceivedSample h ζ g b p.1 p.2) := by
  unfold idealReceivedSample
  fun_prop

/-- Under ideal synchronization, when `s ~ CN(0, σsSq)` and `w ~ CN(0, σwSq)` are independent
with nonnegative variances, the received sample under bit `b` has law
`circularComplexGaussian (ookPower h ζ g σsSq σwSq b)`. -/
theorem hasLaw_idealReceivedSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s w : Ω → ℂ} (h ζ g : ℂ) (b : Bool) {σsSq σwSq : ℝ} (hs0 : 0 ≤ σsSq) (hw0 : 0 ≤ σwSq)
    (hsw : IndepFun s w P) (hs : HasLaw s (circularComplexGaussian σsSq) P)
    (hw : HasLaw w (circularComplexGaussian σwSq) P) :
    HasLaw (fun ω ↦ idealReceivedSample h ζ g b (s ω) (w ω))
      (circularComplexGaussian (ookPower h ζ g σsSq σwSq b)) P := by
  cases b
  · simpa only [idealReceivedSample_false, ookPower_false, directLinkPower_def] using
      hasLaw_const_mul_add_circularComplexGaussian hs0 hw0 hsw hs hw h
  · simpa only [idealReceivedSample_true, ookPower_true, backscatterLinkPower_def] using
      hasLaw_const_mul_add_circularComplexGaussian hs0 hw0 hsw hs hw (compositeChannel h ζ g)

/-- Specialization of `hasLaw_idealReceivedSample` to bit `0` (`false`). -/
theorem hasLaw_idealReceivedSample_false {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s w : Ω → ℂ} (h ζ g : ℂ) {σsSq σwSq : ℝ} (hs0 : 0 ≤ σsSq) (hw0 : 0 ≤ σwSq)
    (hsw : IndepFun s w P) (hs : HasLaw s (circularComplexGaussian σsSq) P)
    (hw : HasLaw w (circularComplexGaussian σwSq) P) :
    HasLaw (fun ω ↦ idealReceivedSample h ζ g false (s ω) (w ω))
      (circularComplexGaussian (directLinkPower h σsSq σwSq)) P := by
  simpa using hasLaw_idealReceivedSample h ζ g false hs0 hw0 hsw hs hw

/-- Specialization of `hasLaw_idealReceivedSample` to bit `1` (`true`). -/
theorem hasLaw_idealReceivedSample_true {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s w : Ω → ℂ} (h ζ g : ℂ) {σsSq σwSq : ℝ} (hs0 : 0 ≤ σsSq) (hw0 : 0 ≤ σwSq)
    (hsw : IndepFun s w P) (hs : HasLaw s (circularComplexGaussian σsSq) P)
    (hw : HasLaw w (circularComplexGaussian σwSq) P) :
    HasLaw (fun ω ↦ idealReceivedSample h ζ g true (s ω) (w ω))
      (circularComplexGaussian (backscatterLinkPower h ζ g σsSq σwSq)) P := by
  simpa using hasLaw_idealReceivedSample h ζ g true hs0 hw0 hsw hs hw

/-! ### Impact of STO on discrete-time symbol windows -/

/-- Discrete-time received signal at sample index `m : ℤ`, where symbol `k : ℤ` occupies
samples `k * N, ..., k * N + N - 1` (`0 < N`). -/
def transmittedSignal (h ζ g : ℂ) (N : ℕ) (B : ℤ → Bool) (s w : ℤ → ℂ) (m : ℤ) : ℂ :=
  idealReceivedSample h ζ g (B (m / (N : ℤ))) (s m) (w m)

/-- Definitional unfolding of `transmittedSignal`. -/
theorem transmittedSignal_def (h ζ g : ℂ) (N : ℕ) (B : ℤ → Bool) (s w : ℤ → ℂ) (m : ℤ) :
    transmittedSignal h ζ g N B s w m =
      idealReceivedSample h ζ g (B (m / (N : ℤ))) (s m) (w m) := rfl

/-- Sample `j : Fin N` (corresponding to 1-based offset `j.1 + 1`) in the `k`-th BR sampling
window under symbol timing offset `τ : ℤ`. -/
def stoWindowSample (y : ℤ → ℂ) (N : ℕ) (τ : ℤ) (k : ℤ) (j : Fin N) : ℂ :=
  y (k * (N : ℤ) + (j : ℤ) + τ)

/-- Definitional unfolding of `stoWindowSample`. -/
theorem stoWindowSample_def (y : ℤ → ℂ) (N : ℕ) (τ : ℤ) (k : ℤ) (j : Fin N) :
    stoWindowSample y N τ k j = y (k * (N : ℤ) + (j : ℤ) + τ) := rfl

private lemma ediv_window_eq_self {N : ℕ} {k : ℤ} {r : ℤ} (hr0 : 0 ≤ r) (hrN : r < N) :
    (k * (N : ℤ) + r) / (N : ℤ) = k := by
  have hN : (0 : ℤ) < N := lt_of_le_of_lt hr0 hrN
  rw [add_comm, Int.add_mul_ediv_right _ _ hN.ne', Int.ediv_eq_zero_of_lt hr0 hrN, zero_add]

private lemma ediv_window_neg_lt {N : ℕ} {τ k : ℤ} {j : Fin N}
    (hτ0 : -(N : ℤ) ≤ τ) (hj : (j : ℤ) < -τ) :
    (k * (N : ℤ) + (j : ℤ) + τ) / (N : ℤ) = k - 1 := by
  have hr0 : 0 ≤ (j : ℤ) + τ + (N : ℤ) := by linarith [j.isLt, Nat.cast_nonneg (α := ℤ) N]
  have hrN : (j : ℤ) + τ + (N : ℤ) < (N : ℤ) := by linarith
  have heq : k * (N : ℤ) + (j : ℤ) + τ = (k - 1) * (N : ℤ) + ((j : ℤ) + τ + (N : ℤ)) := by
    ring
  rw [heq, ediv_window_eq_self hr0 hrN]

private lemma ediv_window_neg_ge {N : ℕ} {τ k : ℤ} {j : Fin N}
    (hτ0 : τ ≤ 0) (hj : -τ ≤ (j : ℤ)) :
    (k * (N : ℤ) + (j : ℤ) + τ) / (N : ℤ) = k := by
  have hr0 : 0 ≤ (j : ℤ) + τ := by linarith
  have hrN : (j : ℤ) + τ < (N : ℤ) := by linarith [j.isLt]
  have heq : k * (N : ℤ) + (j : ℤ) + τ = k * (N : ℤ) + ((j : ℤ) + τ) := by ring
  rw [heq, ediv_window_eq_self hr0 hrN]

private lemma ediv_window_pos_lt {N : ℕ} {τ k : ℤ} {j : Fin N}
    (hτ0 : 0 ≤ τ) (hj : (j : ℤ) < (N : ℤ) - τ) :
    (k * (N : ℤ) + (j : ℤ) + τ) / (N : ℤ) = k := by
  have hr0 : 0 ≤ (j : ℤ) + τ := by linarith
  have hrN : (j : ℤ) + τ < (N : ℤ) := by linarith
  have heq : k * (N : ℤ) + (j : ℤ) + τ = k * (N : ℤ) + ((j : ℤ) + τ) := by ring
  rw [heq, ediv_window_eq_self hr0 hrN]

private lemma ediv_window_pos_ge {N : ℕ} {τ k : ℤ} {j : Fin N}
    (hτN : τ ≤ (N : ℤ)) (hj : (N : ℤ) - τ ≤ (j : ℤ)) :
    (k * (N : ℤ) + (j : ℤ) + τ) / (N : ℤ) = k + 1 := by
  have hr0 : 0 ≤ (j : ℤ) + τ - (N : ℤ) := by linarith
  have hrN : (j : ℤ) + τ - (N : ℤ) < (N : ℤ) := by linarith [j.isLt]
  have heq : k * (N : ℤ) + (j : ℤ) + τ = (k + 1) * (N : ℤ) + ((j : ℤ) + τ - (N : ℤ)) := by
    ring
  rw [heq, ediv_window_eq_self hr0 hrN]

/-- Under ideal synchronization `τ = 0`, every sample in window `k` comes from symbol `B k`. -/
theorem stoWindowSample_transmittedSignal_zero (h ζ g : ℂ) (N : ℕ) (B : ℤ → Bool)
    (s w : ℤ → ℂ) (k : ℤ) (j : Fin N) :
    stoWindowSample (transmittedSignal h ζ g N B s w) N 0 k j =
      idealReceivedSample h ζ g (B k) (s (k * (N : ℤ) + (j : ℤ)))
        (w (k * (N : ℤ) + (j : ℤ))) := by
  simp only [stoWindowSample_def, transmittedSignal_def, add_zero]
  rw [ediv_window_eq_self (Nat.cast_nonneg (j : ℕ)) (by exact_mod_cast j.isLt)]

/-- Under sampling advance `-(N : ℤ) ≤ τ < 0`, samples with `(j : ℤ) < -τ` come from the previous
symbol `B (k - 1)`, while samples with `-τ ≤ (j : ℤ)` come from the current symbol `B k`. -/
theorem stoWindowSample_transmittedSignal_neg (h ζ g : ℂ) {N : ℕ} {τ : ℤ}
    (hτ_lo : -(N : ℤ) ≤ τ) (hτ_hi : τ < 0) (B : ℤ → Bool) (s w : ℤ → ℂ) (k : ℤ) (j : Fin N) :
    stoWindowSample (transmittedSignal h ζ g N B s w) N τ k j =
      if (j : ℤ) < -τ then
        idealReceivedSample h ζ g (B (k - 1)) (s (k * (N : ℤ) + (j : ℤ) + τ))
          (w (k * (N : ℤ) + (j : ℤ) + τ))
      else
        idealReceivedSample h ζ g (B k) (s (k * (N : ℤ) + (j : ℤ) + τ))
          (w (k * (N : ℤ) + (j : ℤ) + τ)) := by
  simp only [stoWindowSample_def, transmittedSignal_def]
  split_ifs with hj
  · rw [ediv_window_neg_lt hτ_lo hj]
  · rw [ediv_window_neg_ge hτ_hi.le (not_lt.mp hj)]

/-- Under sampling delay `0 < τ ≤ (N : ℤ)`, samples with `(j : ℤ) < (N : ℤ) - τ` come from the
current symbol `B k`, while samples with `(N : ℤ) - τ ≤ (j : ℤ)` come from `B (k + 1)`. -/
theorem stoWindowSample_transmittedSignal_pos (h ζ g : ℂ) {N : ℕ} {τ : ℤ}
    (hτ_lo : 0 < τ) (hτ_hi : τ ≤ (N : ℤ)) (B : ℤ → Bool) (s w : ℤ → ℂ) (k : ℤ) (j : Fin N) :
    stoWindowSample (transmittedSignal h ζ g N B s w) N τ k j =
      if (j : ℤ) < (N : ℤ) - τ then
        idealReceivedSample h ζ g (B k) (s (k * (N : ℤ) + (j : ℤ) + τ))
          (w (k * (N : ℤ) + (j : ℤ) + τ))
      else
        idealReceivedSample h ζ g (B (k + 1)) (s (k * (N : ℤ) + (j : ℤ) + τ))
          (w (k * (N : ℤ) + (j : ℤ) + τ)) := by
  simp only [stoWindowSample_def, transmittedSignal_def]
  split_ifs with hj
  · rw [ediv_window_pos_lt hτ_lo.le hj]
  · rw [ediv_window_pos_ge hτ_hi (not_lt.mp hj)]

/-- Under sampling advance `-(N : ℤ) ≤ τ < 0`, if the previous bit matches the current bit
(`B (k - 1) = B k`), every sample in window `k` retains the exact ideal law for `B k`. -/
theorem hasLaw_stoWindowSample_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s w : Ω → ℤ → ℂ} (h ζ g : ℂ) {N : ℕ} {τ : ℤ} (hτ_lo : -(N : ℤ) ≤ τ) (hτ_hi : τ < 0)
    (B : ℤ → Bool) (k : ℤ) (hB : B (k - 1) = B k) {σsSq σwSq : ℝ}
    (hs0 : 0 ≤ σsSq) (hw0 : 0 ≤ σwSq)
    (hsw : ∀ m, IndepFun (fun ω ↦ s ω m) (fun ω ↦ w ω m) P)
    (hs : ∀ m, HasLaw (fun ω ↦ s ω m) (circularComplexGaussian σsSq) P)
    (hw : ∀ m, HasLaw (fun ω ↦ w ω m) (circularComplexGaussian σwSq) P) (j : Fin N) :
    HasLaw (fun ω ↦ stoWindowSample (transmittedSignal h ζ g N B (s ω) (w ω)) N τ k j)
      (circularComplexGaussian (ookPower h ζ g σsSq σwSq (B k))) P := by
  have heq : (fun ω ↦ stoWindowSample (transmittedSignal h ζ g N B (s ω) (w ω)) N τ k j) =
      fun ω ↦ idealReceivedSample h ζ g (B k) (s ω (k * (N : ℤ) + (j : ℤ) + τ))
        (w ω (k * (N : ℤ) + (j : ℤ) + τ)) := by
    funext ω
    rw [stoWindowSample_transmittedSignal_neg h ζ g hτ_lo hτ_hi]
    split_ifs <;> simp [hB]
  rw [heq]
  let m := k * (N : ℤ) + (j : ℤ) + τ
  exact hasLaw_idealReceivedSample h ζ g (B k) hs0 hw0 (hsw m) (hs m) (hw m)

/-- Under sampling advance `-(N : ℤ) < τ < 0`, if `B (k - 1) ≠ B k` (with `0 < σsSq` and
`‖h‖ ≠ ‖compositeChannel h ζ g‖`), the first `(-τ).toNat` samples in window `k` have the
incorrect-symbol distribution whose variance and law strictly differ from the ideal law. -/
theorem hasLaw_stoWindowSample_neg_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s w : Ω → ℤ → ℂ} (h ζ g : ℂ) {N : ℕ} {τ : ℤ} (hτ_lo : -(N : ℤ) < τ) (hτ_hi : τ < 0)
    (B : ℤ → Bool) (k : ℤ) (hB : B (k - 1) ≠ B k) {σsSq σwSq : ℝ}
    (hs0 : 0 < σsSq) (hw0 : 0 ≤ σwSq) (hnorm : ‖h‖ ≠ ‖compositeChannel h ζ g‖)
    (hsw : ∀ m, IndepFun (fun ω ↦ s ω m) (fun ω ↦ w ω m) P)
    (hs : ∀ m, HasLaw (fun ω ↦ s ω m) (circularComplexGaussian σsSq) P)
    (hw : ∀ m, HasLaw (fun ω ↦ w ω m) (circularComplexGaussian σwSq) P)
    {j : Fin N} (hj : (j : ℤ) < -τ) :
    HasLaw (fun ω ↦ stoWindowSample (transmittedSignal h ζ g N B (s ω) (w ω)) N τ k j)
      (circularComplexGaussian (ookPower h ζ g σsSq σwSq (B (k - 1)))) P ∧
    ookPower h ζ g σsSq σwSq (B (k - 1)) ≠ ookPower h ζ g σsSq σwSq (B k) ∧
    circularComplexGaussian (ookPower h ζ g σsSq σwSq (B (k - 1))) ≠
      circularComplexGaussian (ookPower h ζ g σsSq σwSq (B k)) := by
  have heq : (fun ω ↦ stoWindowSample (transmittedSignal h ζ g N B (s ω) (w ω)) N τ k j) =
      fun ω ↦ idealReceivedSample h ζ g (B (k - 1)) (s ω (k * (N : ℤ) + (j : ℤ) + τ))
        (w ω (k * (N : ℤ) + (j : ℤ) + τ)) := by
    funext ω
    rw [stoWindowSample_transmittedSignal_neg h ζ g hτ_lo.le hτ_hi, ite_eq_left hj]
  let m := k * (N : ℤ) + (j : ℤ) + τ
  have hlaw : HasLaw (fun ω ↦ stoWindowSample (transmittedSignal h ζ g N B (s ω) (w ω)) N τ k j)
      (circularComplexGaussian (ookPower h ζ g σsSq σwSq (B (k - 1)))) P := by
    rw [heq]
    exact hasLaw_idealReceivedSample h ζ g (B (k - 1)) hs0.le hw0 (hsw m) (hs m) (hw m)
  have hp : ookPower h ζ g σsSq σwSq (B (k - 1)) ≠ ookPower h ζ g σsSq σwSq (B k) := by
    have h01 : directLinkPower h σsSq σwSq ≠ backscatterLinkPower h ζ g σsSq σwSq := by
      rw [ne_eq, directLinkPower_eq_backscatterLinkPower_iff]
      rintro (hs_eq | hnorm_eq)
      · exact hs0.ne' hs_eq
      · exact hnorm hnorm_eq
    cases h1 : B (k - 1) <;> cases h2 : B k <;> simp_all [ne_comm]
  refine ⟨hlaw, hp, ?_⟩
  rw [ne_eq, circularComplexGaussian_ext_iff
    (ookPower_nonneg h ζ g hs0.le hw0 _) (ookPower_nonneg h ζ g hs0.le hw0 _)]
  exact hp

/-- Under sampling delay `0 < τ ≤ (N : ℤ)`, if the following bit matches the current bit
(`B (k + 1) = B k`), every sample in window `k` retains the exact ideal law for `B k`. -/
theorem hasLaw_stoWindowSample_pos_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s w : Ω → ℤ → ℂ} (h ζ g : ℂ) {N : ℕ} {τ : ℤ} (hτ_lo : 0 < τ) (hτ_hi : τ ≤ (N : ℤ))
    (B : ℤ → Bool) (k : ℤ) (hB : B (k + 1) = B k) {σsSq σwSq : ℝ}
    (hs0 : 0 ≤ σsSq) (hw0 : 0 ≤ σwSq)
    (hsw : ∀ m, IndepFun (fun ω ↦ s ω m) (fun ω ↦ w ω m) P)
    (hs : ∀ m, HasLaw (fun ω ↦ s ω m) (circularComplexGaussian σsSq) P)
    (hw : ∀ m, HasLaw (fun ω ↦ w ω m) (circularComplexGaussian σwSq) P) (j : Fin N) :
    HasLaw (fun ω ↦ stoWindowSample (transmittedSignal h ζ g N B (s ω) (w ω)) N τ k j)
      (circularComplexGaussian (ookPower h ζ g σsSq σwSq (B k))) P := by
  have heq : (fun ω ↦ stoWindowSample (transmittedSignal h ζ g N B (s ω) (w ω)) N τ k j) =
      fun ω ↦ idealReceivedSample h ζ g (B k) (s ω (k * (N : ℤ) + (j : ℤ) + τ))
        (w ω (k * (N : ℤ) + (j : ℤ) + τ)) := by
    funext ω
    rw [stoWindowSample_transmittedSignal_pos h ζ g hτ_lo hτ_hi]
    split_ifs <;> simp [hB]
  rw [heq]
  let m := k * (N : ℤ) + (j : ℤ) + τ
  exact hasLaw_idealReceivedSample h ζ g (B k) hs0 hw0 (hsw m) (hs m) (hw m)

/-- Under sampling delay `0 < τ < (N : ℤ)`, if `B (k + 1) ≠ B k` (with `0 < σsSq` and
`‖h‖ ≠ ‖compositeChannel h ζ g‖`), the trailing `τ.toNat` samples in window `k` have the
incorrect-symbol distribution whose variance and law strictly differ from the ideal law. -/
theorem hasLaw_stoWindowSample_pos_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s w : Ω → ℤ → ℂ} (h ζ g : ℂ) {N : ℕ} {τ : ℤ} (hτ_lo : 0 < τ) (hτ_hi : τ < (N : ℤ))
    (B : ℤ → Bool) (k : ℤ) (hB : B (k + 1) ≠ B k) {σsSq σwSq : ℝ}
    (hs0 : 0 < σsSq) (hw0 : 0 ≤ σwSq) (hnorm : ‖h‖ ≠ ‖compositeChannel h ζ g‖)
    (hsw : ∀ m, IndepFun (fun ω ↦ s ω m) (fun ω ↦ w ω m) P)
    (hs : ∀ m, HasLaw (fun ω ↦ s ω m) (circularComplexGaussian σsSq) P)
    (hw : ∀ m, HasLaw (fun ω ↦ w ω m) (circularComplexGaussian σwSq) P)
    {j : Fin N} (hj : (N : ℤ) - τ ≤ (j : ℤ)) :
    HasLaw (fun ω ↦ stoWindowSample (transmittedSignal h ζ g N B (s ω) (w ω)) N τ k j)
      (circularComplexGaussian (ookPower h ζ g σsSq σwSq (B (k + 1)))) P ∧
    ookPower h ζ g σsSq σwSq (B (k + 1)) ≠ ookPower h ζ g σsSq σwSq (B k) ∧
    circularComplexGaussian (ookPower h ζ g σsSq σwSq (B (k + 1))) ≠
      circularComplexGaussian (ookPower h ζ g σsSq σwSq (B k)) := by
  have heq : (fun ω ↦ stoWindowSample (transmittedSignal h ζ g N B (s ω) (w ω)) N τ k j) =
      fun ω ↦ idealReceivedSample h ζ g (B (k + 1)) (s ω (k * (N : ℤ) + (j : ℤ) + τ))
        (w ω (k * (N : ℤ) + (j : ℤ) + τ)) := by
    funext ω
    rw [stoWindowSample_transmittedSignal_pos h ζ g hτ_lo hτ_hi.le, ite_eq_right (not_lt_of_ge hj)]
  let m := k * (N : ℤ) + (j : ℤ) + τ
  have hlaw : HasLaw (fun ω ↦ stoWindowSample (transmittedSignal h ζ g N B (s ω) (w ω)) N τ k j)
      (circularComplexGaussian (ookPower h ζ g σsSq σwSq (B (k + 1)))) P := by
    rw [heq]
    exact hasLaw_idealReceivedSample h ζ g (B (k + 1)) hs0.le hw0 (hsw m) (hs m) (hw m)
  have hp : ookPower h ζ g σsSq σwSq (B (k + 1)) ≠ ookPower h ζ g σsSq σwSq (B k) := by
    have h01 : directLinkPower h σsSq σwSq ≠ backscatterLinkPower h ζ g σsSq σwSq := by
      rw [ne_eq, directLinkPower_eq_backscatterLinkPower_iff]
      rintro (hs_eq | hnorm_eq)
      · exact hs0.ne' hs_eq
      · exact hnorm hnorm_eq
    cases h1 : B (k + 1) <;> cases h2 : B k <;> simp_all [ne_comm]
  refine ⟨hlaw, hp, ?_⟩
  rw [ne_eq, circularComplexGaussian_ext_iff
    (ookPower_nonneg h ζ g hs0.le hw0 _) (ookPower_nonneg h ζ g hs0.le hw0 _)]
  exact hp

/-- Under sampling advance `-(N : ℤ) ≤ τ < 0`, the number of samples in window `k` belonging to
an adjacent symbol `≠ k` is `(-τ).toNat`. -/
theorem card_stoWindow_mismatch_neg {N : ℕ} {τ : ℤ} (hτ_lo : -(N : ℤ) ≤ τ) (hτ_hi : τ < 0)
    (k : ℤ) :
    (Finset.univ.filter fun j : Fin N ↦ (k * (N : ℤ) + (j : ℤ) + τ) / (N : ℤ) ≠ k).card =
      (-τ).toNat := by
  classical
  have hsub : Finset.univ.filter
      (fun j : Fin N ↦ (k * (N : ℤ) + (j : ℤ) + τ) / (N : ℤ) ≠ k) =
      Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < (-τ).toNat) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt_iff : (j : ℕ) < (-τ).toNat ↔ (j : ℤ) < -τ := by
      have hnonneg : 0 ≤ -τ := by linarith
      omega
    rw [hlt_iff]
    by_cases hj : (j : ℤ) < -τ
    · simp [hj, ediv_window_neg_lt hτ_lo hj]
    · simp [hj, ediv_window_neg_ge hτ_hi.le (not_lt.mp hj)]
  rw [hsub]
  have hm : (-τ).toNat ≤ N := by omega
  have hcard : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < (-τ).toNat).card = (-τ).toNat := by
    have hinj : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < (-τ).toNat).image Fin.val =
        Finset.range (-τ).toNat := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hmn
        exact ⟨⟨m, lt_of_lt_of_le hmn hm⟩, hmn, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
  exact hcard

/-- Under sampling delay `0 < τ ≤ (N : ℤ)`, the number of samples in window `k` belonging to
an adjacent symbol `≠ k` is `τ.toNat`. -/
theorem card_stoWindow_mismatch_pos {N : ℕ} {τ : ℤ} (hτ_lo : 0 < τ) (hτ_hi : τ ≤ (N : ℤ))
    (k : ℤ) :
    (Finset.univ.filter fun j : Fin N ↦ (k * (N : ℤ) + (j : ℤ) + τ) / (N : ℤ) ≠ k).card =
      τ.toNat := by
  classical
  have hsub : Finset.univ.filter
      (fun j : Fin N ↦ (k * (N : ℤ) + (j : ℤ) + τ) / (N : ℤ) ≠ k) =
      Finset.univ.filter (fun j : Fin N ↦ N - τ.toNat ≤ (j : ℕ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hge_iff : N - τ.toNat ≤ (j : ℕ) ↔ (N : ℤ) - τ ≤ (j : ℤ) := by
      have hτN : τ.toNat ≤ N := by omega
      omega
    rw [hge_iff]
    by_cases hj : (j : ℤ) < (N : ℤ) - τ
    · simp [not_le_of_gt hj, ediv_window_pos_lt hτ_lo.le hj]
    · simp [not_lt.mp hj, ediv_window_pos_ge hτ_hi (not_lt.mp hj)]
  rw [hsub]
  have hm : τ.toNat ≤ N := by omega
  have hinj : (Finset.univ.filter fun j : Fin N ↦ N - τ.toNat ≤ (j : ℕ)).image Fin.val =
      Finset.Ico (N - τ.toNat) N := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, j.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨m, h2⟩, h1, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Nat.card_Ico]
  omega

/-- Majority domination under sampling advance: when `(N : ℤ) / 2 < |τ|` with `-(N : ℤ) ≤ τ < 0`,
strictly more than half of the `N` samples in window `k` carry the previous symbol `k - 1`. -/
theorem majority_mismatch_of_half_lt_abs_sto_neg {N : ℕ} {τ : ℤ}
    (hτ_lo : -(N : ℤ) ≤ τ) (hτ_hi : τ < 0) (hhalf : (N : ℤ) / 2 < |τ|) (k : ℤ) :
    N < 2 * (Finset.univ.filter fun j : Fin N ↦
      (k * (N : ℤ) + (j : ℤ) + τ) / (N : ℤ) ≠ k).card := by
  rw [card_stoWindow_mismatch_neg hτ_lo hτ_hi k]
  have habs : |τ| = -τ := abs_of_neg hτ_hi
  rw [habs] at hhalf
  omega

/-- Majority domination under sampling delay: when `(N : ℤ) / 2 < |τ|` with `0 < τ ≤ (N : ℤ)`,
strictly more than half of the `N` samples in window `k` carry the next symbol `k + 1`. -/
theorem majority_mismatch_of_half_lt_abs_sto_pos {N : ℕ} {τ : ℤ}
    (hτ_lo : 0 < τ) (hτ_hi : τ ≤ (N : ℤ)) (hhalf : (N : ℤ) / 2 < |τ|) (k : ℤ) :
    N < 2 * (Finset.univ.filter fun j : Fin N ↦
      (k * (N : ℤ) + (j : ℤ) + τ) / (N : ℤ) ≠ k).card := by
  rw [card_stoWindow_mismatch_pos hτ_lo hτ_hi k]
  have habs : |τ| = τ := abs_of_pos hτ_lo
  rw [habs] at hhalf
  omega

/-! ### BD three-phase frame and alternating pilot signal model -/

/-- Bit sequence of the three-phase BD frame:
- Wake-up preamble (`k < 0`): all `1` (`true`) bits,
- Symbol timing synchronization phase (`0 ≤ k < 2 * L`): `L` alternating `(0, 1)` bit pairs,
- BD data transmission phase (`2 * L ≤ k`): `dataBits (k - 2 * L).toNat`. -/
def bdPilotFrameBits (L : ℕ) (dataBits : ℕ → Bool) (k : ℤ) : Bool :=
  if k < 0 then true
  else if k < 2 * (L : ℤ) then decide (k % 2 = 1)
  else dataBits (k - 2 * (L : ℤ)).toNat

/-- Definitional unfolding of `bdPilotFrameBits`. -/
theorem bdPilotFrameBits_def (L : ℕ) (dataBits : ℕ → Bool) (k : ℤ) :
    bdPilotFrameBits L dataBits k =
      if k < 0 then true
      else if k < 2 * (L : ℤ) then decide (k % 2 = 1)
      else dataBits (k - 2 * (L : ℤ)).toNat := rfl

/-- Wake-up preamble bits (`k < 0`) are all `1` (`true`). -/
@[simp, grind =]
theorem bdPilotFrameBits_preamble (L : ℕ) (dataBits : ℕ → Bool) {k : ℤ} (hk : k < 0) :
    bdPilotFrameBits L dataBits k = true := by
  rw [bdPilotFrameBits_def, ite_eq_left hk]

/-- Even pilot indices `2 * l` (`l < L`) carry bit `0` (`false`). -/
@[simp, grind =]
theorem bdPilotFrameBits_pilot_even {L : ℕ} (dataBits : ℕ → Bool) {l : ℕ} (hl_lt : l < L) :
    bdPilotFrameBits L dataBits (2 * (l : ℤ)) = false := by
  have hk0 : ¬ (2 * (l : ℤ) < 0) := by omega
  have hkL : 2 * (l : ℤ) < 2 * (L : ℤ) := by omega
  rw [bdPilotFrameBits_def, ite_eq_right hk0, ite_eq_left hkL]
  simp [Int.mul_emod_right]

/-- Odd pilot indices `2 * l + 1` (`l : Fin L`) carry bit `1` (`true`). -/
@[simp, grind =]
theorem bdPilotFrameBits_pilot_odd {L : ℕ} (dataBits : ℕ → Bool) (l : Fin L) :
    bdPilotFrameBits L dataBits (2 * (l : ℤ) + 1) = true := by
  have hk0 : ¬ (2 * (l : ℤ) + 1 < 0) := by omega
  have hkL : 2 * (l : ℤ) + 1 < 2 * (L : ℤ) := by omega
  rw [bdPilotFrameBits_def, ite_eq_right hk0, ite_eq_left hkL]
  simp

/-- Data transmission bits (`2 * L ≤ k`) match `dataBits (k - 2 * L).toNat`. -/
@[simp, grind =]
theorem bdPilotFrameBits_data (L : ℕ) (dataBits : ℕ → Bool) {k : ℤ} (hk : 2 * (L : ℤ) ≤ k) :
    bdPilotFrameBits L dataBits k = dataBits (k - 2 * (L : ℤ)).toNat := by
  have hk0 : ¬ (k < 0) := by omega
  have hkL : ¬ (k < 2 * (L : ℤ)) := not_lt_of_ge hk
  rw [bdPilotFrameBits_def, ite_eq_right hk0, ite_eq_right hkL]

/-- Received pilot sample matrix under sampling advance `τ < 0`, where the leading `(-τ).toNat`
samples of each window see bit `0` (coefficient `h`) and the remaining samples see bit `1`
(coefficient `compositeChannel h ζ g`). -/
def pilotWindowSampleAdv {L Np : ℕ} (h ζ g : ℂ) (τ : ℤ) (x w : Fin L → Fin Np → ℂ)
    (l : Fin L) (n : Fin Np) : ℂ :=
  if (n : ℕ) < (-τ).toNat then h * x l n + w l n
  else compositeChannel h ζ g * x l n + w l n

/-- Definitional unfolding of `pilotWindowSampleAdv`. -/
theorem pilotWindowSampleAdv_def {L Np : ℕ} (h ζ g : ℂ) (τ : ℤ) (x w : Fin L → Fin Np → ℂ)
    (l : Fin L) (n : Fin Np) :
    pilotWindowSampleAdv h ζ g τ x w l n =
      if (n : ℕ) < (-τ).toNat then h * x l n + w l n
      else compositeChannel h ζ g * x l n + w l n := rfl

/-- Received pilot sample matrix under sampling delay `0 < τ`, where the leading `Np - τ.toNat`
samples of each window see bit `1` (coefficient `compositeChannel h ζ g`) and the trailing
samples see bit `0` (coefficient `h`). -/
def pilotWindowSampleDel {L Np : ℕ} (h ζ g : ℂ) (τ : ℤ) (x w : Fin L → Fin Np → ℂ)
    (l : Fin L) (n : Fin Np) : ℂ :=
  if (n : ℕ) < Np - τ.toNat then compositeChannel h ζ g * x l n + w l n
  else h * x l n + w l n

/-- Definitional unfolding of `pilotWindowSampleDel`. -/
theorem pilotWindowSampleDel_def {L Np : ℕ} (h ζ g : ℂ) (τ : ℤ)
    (x w : Fin L → Fin Np → ℂ) (l : Fin L) (n : Fin Np) :
    pilotWindowSampleDel h ζ g τ x w l n =
      if (n : ℕ) < Np - τ.toNat then compositeChannel h ζ g * x l n + w l n
      else h * x l n + w l n := rfl

/-- Change-point index `n₀` (in 0-based count of leading samples, matching the 1-based boundary
`1, ..., n₀`) inside an `Np`-sample pilot window: `(-τ).toNat` when `τ < 0`, and `Np - τ.toNat`
when `0 ≤ τ`. -/
def stoTransitionIndex (Np : ℕ) (τ : ℤ) : ℕ :=
  if τ < 0 then (-τ).toNat else Np - τ.toNat

/-- Definitional unfolding of `stoTransitionIndex`. -/
theorem stoTransitionIndex_def (Np : ℕ) (τ : ℤ) :
    stoTransitionIndex Np τ = if τ < 0 then (-τ).toNat else Np - τ.toNat := rfl

/-- `stoTransitionIndex` under sampling advance `τ < 0`. -/
@[simp, grind =]
theorem stoTransitionIndex_neg (Np : ℕ) {τ : ℤ} (hτ : τ < 0) :
    stoTransitionIndex Np τ = (-τ).toNat :=
  ite_eq_left hτ

/-- `stoTransitionIndex` under sampling delay `0 ≤ τ`. -/
@[simp, grind =]
theorem stoTransitionIndex_nonneg (Np : ℕ) {τ : ℤ} (hτ : 0 ≤ τ) :
    stoTransitionIndex Np τ = Np - τ.toNat :=
  ite_eq_right (not_lt_of_ge hτ)

/-- Under `2 * (-τ) < Np` and `τ < 0`, the transition index satisfies `0 < n₀` and
`2 * n₀ < Np`. -/
theorem stoTransitionIndex_lt_half_of_neg {Np : ℕ} {τ : ℤ} (hτ : τ < 0)
    (hNp : 2 * (-τ) < (Np : ℤ)) :
    0 < stoTransitionIndex Np τ ∧ 2 * stoTransitionIndex Np τ < Np := by
  rw [stoTransitionIndex_neg Np hτ]
  omega

/-- Under `0 < τ` and `2 * τ < Np`, the transition index satisfies `Np < 2 * n₀` and `n₀ < Np`. -/
theorem half_lt_stoTransitionIndex_of_pos {Np : ℕ} {τ : ℤ} (hτ : 0 < τ)
    (hNp : 2 * τ < (Np : ℤ)) :
    Np < 2 * stoTransitionIndex Np τ ∧ stoTransitionIndex Np τ < Np := by
  rw [stoTransitionIndex_nonneg Np hτ.le]
  omega

/-- Unified two-segment pilot signal model over `[0, n₀)` and `[n₀, Np)`. -/
def pilotWindowSampleSTO {L Np : ℕ} (α₁ α₂ : ℂ) (n₀ : ℕ) (x w : Fin L → Fin Np → ℂ)
    (l : Fin L) (n : Fin Np) : ℂ :=
  if (n : ℕ) < n₀ then α₁ * x l n + w l n else α₂ * x l n + w l n

/-- Definitional unfolding of `pilotWindowSampleSTO`. -/
theorem pilotWindowSampleSTO_def {L Np : ℕ} (α₁ α₂ : ℂ) (n₀ : ℕ) (x w : Fin L → Fin Np → ℂ)
    (l : Fin L) (n : Fin Np) :
    pilotWindowSampleSTO α₁ α₂ n₀ x w l n =
      if (n : ℕ) < n₀ then α₁ * x l n + w l n else α₂ * x l n + w l n := rfl

/-- `pilotWindowSampleSTO` is jointly measurable in `(x, w)`. -/
@[fun_prop]
theorem measurable_pilotWindowSampleSTO {L Np : ℕ} (α₁ α₂ : ℂ) (n₀ : ℕ) :
    Measurable (fun p : (Fin L → Fin Np → ℂ) × (Fin L → Fin Np → ℂ) ↦
      pilotWindowSampleSTO α₁ α₂ n₀ p.1 p.2) := by
  refine Measurable.of_eval fun l ↦ Measurable.of_eval fun n ↦ ?_
  simp only [pilotWindowSampleSTO_def]
  split_ifs <;> fun_prop

/-- Under sampling advance `τ < 0`, `pilotWindowSampleAdv` is the unified model
`pilotWindowSampleSTO h (compositeChannel h ζ g) (stoTransitionIndex Np τ)`. -/
theorem pilotWindowSampleAdv_eq_pilotWindowSampleSTO {L Np : ℕ} (h ζ g : ℂ) {τ : ℤ}
    (hτ : τ < 0) (x w : Fin L → Fin Np → ℂ) :
    pilotWindowSampleAdv h ζ g τ x w =
      pilotWindowSampleSTO h (compositeChannel h ζ g) (stoTransitionIndex Np τ) x w := by
  funext l n
  simp [pilotWindowSampleAdv_def, pilotWindowSampleSTO_def, stoTransitionIndex_neg Np hτ]

/-- Under sampling delay `0 ≤ τ`, `pilotWindowSampleDel` is the unified model
`pilotWindowSampleSTO (compositeChannel h ζ g) h (stoTransitionIndex Np τ)`. -/
theorem pilotWindowSampleDel_eq_pilotWindowSampleSTO {L Np : ℕ} (h ζ g : ℂ) {τ : ℤ}
    (hτ : 0 ≤ τ) (x w : Fin L → Fin Np → ℂ) :
    pilotWindowSampleDel h ζ g τ x w =
      pilotWindowSampleSTO (compositeChannel h ζ g) h (stoTransitionIndex Np τ) x w := by
  funext l n
  simp [pilotWindowSampleDel_def, pilotWindowSampleSTO_def, stoTransitionIndex_nonneg Np hτ]

/-- Sliding an `Np`-sample window aligned to the `L` `"1"` pilot bits at symbol indices
`2 * l + 1` across the three-phase BD frame under advance STO `τ < 0` with `-(Np : ℤ) ≤ τ`
produces `pilotWindowSampleAdv`. -/
theorem stoWindowSample_bdPilotFrame_neg (h ζ g : ℂ) {L Np : ℕ} (dataBits : ℕ → Bool)
    {τ : ℤ} (hτ_lo : -(Np : ℤ) ≤ τ) (hτ_hi : τ < 0) (s w : ℤ → ℂ)
    (l : Fin L) (n : Fin Np) :
    stoWindowSample (transmittedSignal h ζ g Np (bdPilotFrameBits L dataBits) s w)
        Np τ (2 * (l : ℤ) + 1) n =
      pilotWindowSampleAdv h ζ g τ
        (fun l' n' ↦ s ((2 * (l' : ℤ) + 1) * (Np : ℤ) + (n' : ℤ) + τ))
        (fun l' n' ↦ w ((2 * (l' : ℤ) + 1) * (Np : ℤ) + (n' : ℤ) + τ)) l n := by
  rw [stoWindowSample_transmittedSignal_neg h ζ g hτ_lo hτ_hi]
  have hprev : bdPilotFrameBits L dataBits (2 * (l : ℤ) + 1 - 1) = false := by
    have heq : 2 * (l : ℤ) + 1 - 1 = 2 * (l : ℤ) := by ring
    rw [heq]
    exact bdPilotFrameBits_pilot_even dataBits l.isLt
  have hcurr : bdPilotFrameBits L dataBits (2 * (l : ℤ) + 1) = true :=
    bdPilotFrameBits_pilot_odd dataBits l
  have hn_iff : (n : ℤ) < -τ ↔ (n : ℕ) < (-τ).toNat := by omega
  rw [hprev, hcurr, idealReceivedSample_false, idealReceivedSample_true, pilotWindowSampleAdv_def]
  simp_rw [hn_iff]

/-- Sliding an `Np`-sample window aligned to the `L` `"1"` pilot bits at symbol indices
`2 * l + 1` across the three-phase BD frame under delay STO `0 < τ ≤ Np` (when the bit
immediately following the `L`-th `"1"` pilot bit is `"0"`, `dataBits 0 = false`) produces
`pilotWindowSampleDel`. -/
theorem stoWindowSample_bdPilotFrame_pos (h ζ g : ℂ) {L Np : ℕ} (dataBits : ℕ → Bool)
    (hdata0 : dataBits 0 = false) {τ : ℤ} (hτ_lo : 0 < τ) (hτ_hi : τ ≤ (Np : ℤ))
    (s w : ℤ → ℂ) (l : Fin L) (n : Fin Np) :
    stoWindowSample (transmittedSignal h ζ g Np (bdPilotFrameBits L dataBits) s w)
        Np τ (2 * (l : ℤ) + 1) n =
      pilotWindowSampleDel h ζ g τ
        (fun l' n' ↦ s ((2 * (l' : ℤ) + 1) * (Np : ℤ) + (n' : ℤ) + τ))
        (fun l' n' ↦ w ((2 * (l' : ℤ) + 1) * (Np : ℤ) + (n' : ℤ) + τ)) l n := by
  rw [stoWindowSample_transmittedSignal_pos h ζ g hτ_lo hτ_hi]
  have hcurr : bdPilotFrameBits L dataBits (2 * (l : ℤ) + 1) = true :=
    bdPilotFrameBits_pilot_odd dataBits l
  have hnext : bdPilotFrameBits L dataBits (2 * (l : ℤ) + 1 + 1) = false := by
    have heq : 2 * (l : ℤ) + 1 + 1 = 2 * ((l : ℕ) + 1 : ℕ) := by push_cast; ring
    by_cases hlt : (l : ℕ) + 1 < L
    · rw [heq]
      exact bdPilotFrameBits_pilot_even dataBits hlt
    · have hEqL : (l : ℕ) + 1 = L := by omega
      have hk : 2 * (l : ℤ) + 1 + 1 = 2 * (L : ℤ) := by
        rw [heq, hEqL]
      rw [hk, bdPilotFrameBits_data L dataBits le_rfl]
      simpa using hdata0
  have hn_iff : (n : ℤ) < (Np : ℤ) - τ ↔ (n : ℕ) < Np - τ.toNat := by omega
  rw [hcurr, hnext, idealReceivedSample_true, idealReceivedSample_false, pilotWindowSampleDel_def]
  simp_rw [hn_iff]

/-- Segment variance `‖α‖ ^ 2 * σsSq + σwSq` associated with channel coefficient `α`. -/
def segmentVariance (α : ℂ) (σsSq σwSq : ℝ) : ℝ := ‖α‖ ^ 2 * σsSq + σwSq

/-- Definitional unfolding of `segmentVariance`. -/
theorem segmentVariance_def (α : ℂ) (σsSq σwSq : ℝ) :
    segmentVariance α σsSq σwSq = ‖α‖ ^ 2 * σsSq + σwSq := rfl

/-- `segmentVariance` is nonnegative when `0 ≤ σsSq` and `0 ≤ σwSq`. -/
theorem segmentVariance_nonneg (α : ℂ) {σsSq σwSq : ℝ} (hs : 0 ≤ σsSq) (hw : 0 ≤ σwSq) :
    0 ≤ segmentVariance α σsSq σwSq := by
  rw [segmentVariance_def]
  positivity

/-- `segmentVariance` is strictly positive when `0 ≤ σsSq` and `0 < σwSq`. -/
theorem segmentVariance_pos (α : ℂ) {σsSq σwSq : ℝ} (hs : 0 ≤ σsSq) (hw : 0 < σwSq) :
    0 < segmentVariance α σsSq σwSq := by
  rw [segmentVariance_def]
  positivity

/-- Joint product distribution on `Fin L → Fin Np → ℂ` for the two-segment pilot matrix
with change-point `n₀` and segment variances `σ₁Sq` (for `n < n₀`) and `σ₂Sq` (for `n₀ ≤ n`). -/
def pilotMatrixMeasure (L Np n₀ : ℕ) (σ₁Sq σ₂Sq : ℝ) : Measure (Fin L → Fin Np → ℂ) :=
  Measure.pi fun _ : Fin L ↦ Measure.pi fun n : Fin Np ↦
    circularComplexGaussian (if (n : ℕ) < n₀ then σ₁Sq else σ₂Sq)

/-- Definitional unfolding of `pilotMatrixMeasure`. -/
theorem pilotMatrixMeasure_def (L Np n₀ : ℕ) (σ₁Sq σ₂Sq : ℝ) :
    pilotMatrixMeasure L Np n₀ σ₁Sq σ₂Sq =
      Measure.pi fun _ : Fin L ↦ Measure.pi fun n : Fin Np ↦
        circularComplexGaussian (if (n : ℕ) < n₀ then σ₁Sq else σ₂Sq) := rfl

/-- Probability measure instance for `pilotMatrixMeasure`. -/
instance instIsProbabilityMeasurePilotMatrixMeasure (L Np n₀ : ℕ) (σ₁Sq σ₂Sq : ℝ) :
    IsProbabilityMeasure (pilotMatrixMeasure L Np n₀ σ₁Sq σ₂Sq) := by
  rw [pilotMatrixMeasure_def]
  infer_instance

/-- Marginal law of entry `(l, n)` of `pilotWindowSampleSTO` under independent i.i.d. complex
Gaussian pilot RF and noise matrices. -/
theorem hasLaw_pilotWindowSampleSTO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L Np : ℕ} {x w : Ω → Fin L → Fin Np → ℂ} (α₁ α₂ : ℂ) (n₀ : ℕ) {σsSq σwSq : ℝ}
    (hs0 : 0 ≤ σsSq) (hw0 : 0 ≤ σwSq)
    (hx : HasLaw x (Measure.pi fun _ : Fin L ↦
      Measure.pi fun _ : Fin Np ↦ circularComplexGaussian σsSq) P)
    (hw : HasLaw w (Measure.pi fun _ : Fin L ↦
      Measure.pi fun _ : Fin Np ↦ circularComplexGaussian σwSq) P)
    (hxw : IndepFun x w P) (l : Fin L) (n : Fin Np) :
    HasLaw (fun ω ↦ pilotWindowSampleSTO α₁ α₂ n₀ (x ω) (w ω) l n)
      (circularComplexGaussian (if (n : ℕ) < n₀ then segmentVariance α₁ σsSq σwSq
        else segmentVariance α₂ σsSq σwSq)) P := by
  have hxln : HasLaw (fun ω ↦ x ω l n) (circularComplexGaussian σsSq) P := by
    have h1 := (measurePreserving_eval (fun _ : Fin L ↦
      Measure.pi fun _ : Fin Np ↦ circularComplexGaussian σsSq) l).fun_comp_hasLaw hx
    exact (measurePreserving_eval (fun _ : Fin Np ↦ circularComplexGaussian σsSq) n).fun_comp_hasLaw
      h1
  have hwln : HasLaw (fun ω ↦ w ω l n) (circularComplexGaussian σwSq) P := by
    have h1 := (measurePreserving_eval (fun _ : Fin L ↦
      Measure.pi fun _ : Fin Np ↦ circularComplexGaussian σwSq) l).fun_comp_hasLaw hw
    exact (measurePreserving_eval (fun _ : Fin Np ↦ circularComplexGaussian σwSq) n).fun_comp_hasLaw
      h1
  have hind : IndepFun (fun ω ↦ x ω l n) (fun ω ↦ w ω l n) P :=
    hxw.comp ((measurable_pi_apply n).comp (measurable_pi_apply l))
      ((measurable_pi_apply n).comp (measurable_pi_apply l))
  simp only [pilotWindowSampleSTO_def]
  split_ifs with hn
  · simpa only [segmentVariance_def] using
      hasLaw_const_mul_add_circularComplexGaussian hs0 hw0 hind hxln hwln α₁
  · simpa only [segmentVariance_def] using
      hasLaw_const_mul_add_circularComplexGaussian hs0 hw0 hind hxln hwln α₂

private lemma lintegral_fin_nat_prod_eq_prod {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ i, SigmaFinite (μ i)] (f : Fin n → α → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → α, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      let g : (Fin n → α) → ℝ≥0∞ := fun y ↦ ∏ j, f j.succ (y j)
      have hg : Measurable g :=
        Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
      calc
        _ = ∫⁻ x : α × (Fin n → α), f 0 x.1 * g x.2
            ∂((μ 0).prod (Measure.pi fun j ↦ μ j.succ)) := by
          rw [← ((measurePreserving_piFinSuccAbove (fun i ↦ μ i) 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, Fin.cons_zero]
          rfl
        _ = (∫⁻ x, f 0 x ∂μ 0) * (∫⁻ y, g y ∂Measure.pi fun j ↦ μ j.succ) :=
          lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable
        _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
          rw [ih (fun j ↦ μ j.succ) (fun j ↦ f j.succ) (fun j ↦ hf j.succ), Fin.prod_univ_succ]

private lemma map_pair_pi_prod_pi {n : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Fin n → Measure α) (ν : Fin n → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun (p : (Fin n → α) × (Fin n → β)) i ↦
        (p.1 i, p.2 i)) =
      Measure.pi (fun i ↦ (μ i).prod (ν i)) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hm : Measurable (fun (p : (Fin n → α) × (Fin n → β)) i ↦ (p.1 i, p.2 i)) :=
    Measurable.of_eval fun i ↦
      (measurable_pi_apply i).comp measurable_fst |>.prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (p : (Fin n → α) × (Fin n → β)) i ↦ (p.1 i, p.2 i)) ⁻¹' (Set.univ.pi s) =
      {p | ∀ i, (p.1 i, p.2 i) ∈ s i} := by ext p; simp
  have hmset : MeasurableSet {p : (Fin n → α) × (Fin n → β) | ∀ i, (p.1 i, p.2 i) ∈ s i} :=
    hpre ▸ hm (MeasurableSet.univ_pi hs)
  rw [hpre, Measure.prod_apply hmset]
  have hslice (x : Fin n → α) :
      Measure.pi ν (Prod.mk x ⁻¹' {p : (Fin n → α) × (Fin n → β) | ∀ i, (p.1 i, p.2 i) ∈ s i}) =
        ∏ i, ν i (Prod.mk (x i) ⁻¹' s i) := by
    have hset : Prod.mk x ⁻¹' {p : (Fin n → α) × (Fin n → β) | ∀ i, (p.1 i, p.2 i) ∈ s i} =
        Set.univ.pi (fun i ↦ Prod.mk (x i) ⁻¹' s i) := by ext y; simp
    rw [hset, Measure.pi_pi]
  simp_rw [hslice]
  have hmeas (i : Fin n) : Measurable (fun a : α ↦ ν i (Prod.mk a ⁻¹' s i)) :=
    measurable_measure_prodMk_left (hs i)
  rw [lintegral_fin_nat_prod_eq_prod _ _ hmeas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.prod_apply (hs i)]

/-- Joint matrix law of `pilotWindowSampleSTO` on `Fin L → Fin Np → ℂ`: under independent i.i.d.
complex Gaussian RF source and noise matrices, the received pilot matrix has the product measure
`pilotMatrixMeasure`. -/
theorem hasLaw_pilotMatrixSTO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L Np : ℕ} {x w : Ω → Fin L → Fin Np → ℂ} (α₁ α₂ : ℂ) (n₀ : ℕ) {σsSq σwSq : ℝ}
    (hs0 : 0 ≤ σsSq) (hw0 : 0 ≤ σwSq)
    (hx : HasLaw x (Measure.pi fun _ : Fin L ↦
      Measure.pi fun _ : Fin Np ↦ circularComplexGaussian σsSq) P)
    (hw : HasLaw w (Measure.pi fun _ : Fin L ↦
      Measure.pi fun _ : Fin Np ↦ circularComplexGaussian σwSq) P)
    (hxw : IndepFun x w P) :
    HasLaw (fun ω ↦ pilotWindowSampleSTO α₁ α₂ n₀ (x ω) (w ω))
      (pilotMatrixMeasure L Np n₀ (segmentVariance α₁ σsSq σwSq)
        (segmentVariance α₂ σsSq σwSq)) P := by
  have _ : IsProbabilityMeasure P := hx.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦ (x ω, w ω))
      ((Measure.pi fun _ : Fin L ↦ Measure.pi fun _ : Fin Np ↦ circularComplexGaussian σsSq).prod
        (Measure.pi fun _ : Fin L ↦ Measure.pi fun _ : Fin Np ↦ circularComplexGaussian σwSq)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hx hw).mp hxw
  have hcomp :
      (fun ω ↦ pilotWindowSampleSTO α₁ α₂ n₀ (x ω) (w ω)) =
        (fun (q : Fin L → Fin Np → ℂ × ℂ) l (n : Fin Np) ↦
          (if n.1 < n₀ then α₁ else α₂) * (q l n).1 + (q l n).2) ∘
          (fun (r : Fin L → (Fin Np → ℂ) × (Fin Np → ℂ)) l n ↦ ((r l).1 n, (r l).2 n)) ∘
          (fun (p : (Fin L → Fin Np → ℂ) × (Fin L → Fin Np → ℂ)) l ↦ (p.1 l, p.2 l)) ∘
          (fun ω ↦ (x ω, w ω)) := by
    funext ω l n; simp only [Function.comp_apply, pilotWindowSampleSTO_def]; split_ifs <;> rfl
  rw [hcomp]
  have h1 : HasLaw
      ((fun (p : (Fin L → Fin Np → ℂ) × (Fin L → Fin Np → ℂ)) l ↦ (p.1 l, p.2 l)) ∘
        fun ω ↦ (x ω, w ω))
      (Measure.pi fun _ : Fin L ↦
        (Measure.pi fun _ : Fin Np ↦ circularComplexGaussian σsSq).prod
          (Measure.pi fun _ : Fin Np ↦ circularComplexGaussian σwSq)) P := by
    refine HasLaw.comp ⟨?_, map_pair_pi_prod_pi _ _⟩ hprod
    exact (Measurable.of_eval fun l ↦
      (measurable_pi_apply l).comp measurable_fst |>.prodMk
        ((measurable_pi_apply l).comp measurable_snd)).aemeasurable
  have h2 : HasLaw
      ((fun (r : Fin L → (Fin Np → ℂ) × (Fin Np → ℂ)) l n ↦ ((r l).1 n, (r l).2 n)) ∘
        (fun (p : (Fin L → Fin Np → ℂ) × (Fin L → Fin Np → ℂ)) l ↦ (p.1 l, p.2 l)) ∘
        fun ω ↦ (x ω, w ω))
      (Measure.pi fun _ : Fin L ↦ Measure.pi fun _ : Fin Np ↦
        (circularComplexGaussian σsSq).prod (circularComplexGaussian σwSq)) P := by
    have hm_row : Measurable (fun (q : (Fin Np → ℂ) × (Fin Np → ℂ)) n ↦ (q.1 n, q.2 n)) :=
      Measurable.of_eval fun n ↦
        (measurable_pi_apply n).comp measurable_fst |>.prodMk
          ((measurable_pi_apply n).comp measurable_snd)
    refine HasLaw.comp ⟨?_, ?_⟩ h1
    · exact (Measurable.of_eval fun l ↦ hm_row.comp (measurable_pi_apply l)).aemeasurable
    · rw [Measure.pi_map_pi (fun _ ↦ hm_row.aemeasurable)]
      congr 1; funext _; exact map_pair_pi_prod_pi _ _
  have hrow_map (n : Fin Np) :
      ((circularComplexGaussian σsSq).prod (circularComplexGaussian σwSq)).map
          (fun q : ℂ × ℂ ↦ (if (n : ℕ) < n₀ then α₁ else α₂) * q.1 + q.2) =
        circularComplexGaussian (if (n : ℕ) < n₀ then segmentVariance α₁ σsSq σwSq
          else segmentVariance α₂ σsSq σwSq) := by
    have hfst : HasLaw (Prod.fst : ℂ × ℂ → ℂ) (circularComplexGaussian σsSq)
        ((circularComplexGaussian σsSq).prod (circularComplexGaussian σwSq)) :=
      ⟨measurable_fst.aemeasurable, by simp⟩
    have hsnd : HasLaw (Prod.snd : ℂ × ℂ → ℂ) (circularComplexGaussian σwSq)
        ((circularComplexGaussian σsSq).prod (circularComplexGaussian σwSq)) :=
      ⟨measurable_snd.aemeasurable, by simp⟩
    have hind : IndepFun (Prod.fst : ℂ × ℂ → ℂ) (Prod.snd : ℂ × ℂ → ℂ)
        ((circularComplexGaussian σsSq).prod (circularComplexGaussian σwSq)) :=
      (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr ⟨measurable_id.aemeasurable, by simp⟩
    have hlaw := hasLaw_const_mul_add_circularComplexGaussian hs0 hw0 hind hfst hsnd
      (if (n : ℕ) < n₀ then α₁ else α₂)
    convert hlaw.map_eq using 2
    split_ifs <;> simp [segmentVariance_def]
  have hm_entry (n : Fin Np) :
      Measurable (fun q : ℂ × ℂ ↦ (if (n : ℕ) < n₀ then α₁ else α₂) * q.1 + q.2) := by
    fun_prop
  have hm_mat : Measurable (fun (q : Fin Np → ℂ × ℂ) (n : Fin Np) ↦
      (if n.1 < n₀ then α₁ else α₂) * (q n).1 + (q n).2) :=
    Measurable.of_eval fun n ↦ (hm_entry n).comp (measurable_pi_apply n)
  refine HasLaw.comp ⟨?_, ?_⟩ h2
  · exact (Measurable.of_eval fun l ↦ hm_mat.comp (measurable_pi_apply l)).aemeasurable
  · rw [Measure.pi_map_pi (fun _ ↦ hm_mat.aemeasurable), pilotMatrixMeasure_def]
    congr 1; funext _
    rw [Measure.pi_map_pi (fun n ↦ (hm_entry n).aemeasurable)]
    congr 1; funext n; exact hrow_map n

end Papers.arxiv_2510_02981
