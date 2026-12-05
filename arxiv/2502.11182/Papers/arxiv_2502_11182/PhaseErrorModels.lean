module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Chao Xu,
   Jiancheng An, Chau Yuen, Lajos Hanzo, "Stacked Intelligent Metasurface-Based Transceiver
   Design for Near-Field Wideband Systems", arXiv:2502.11182 (v1),
   https://arxiv.org/abs/2502.11182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.VonMises.Angle

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SIM Phase Tuning Error Probability Distributions

Formalization of the uniform and von Mises phase tuning error models (Section II.B) and
characteristic-factor / moment derivations (Appendix A) of Qingchao Li, Mohammed El-Hajjar, Chao Xu,
Jiancheng An, Chau Yuen, and Lajos Hanzo, *"Stacked Intelligent Metasurface-Based Transceiver Design
for Near-Field Wideband Systems"* (`arXiv:2502.11182v1`).

## Main declarations

* `Papers.arxiv_2502_11182.uniformPhaseErrorMeasure`: symmetric uniform phase tuning error law
  $\mathcal{U}(-\iota_{\mathrm{p}}, \iota_{\mathrm{p}})$, with mean $0$
  (`integral_id_uniformPhaseError`), variance $\frac{1}{3} \iota_{\mathrm{p}}^2$
  (`variance_id_uniformPhaseError`, `integral_sq_uniformPhaseError`), characteristic factor
  $\xi = \sin(\iota_{\mathrm{p}}) / \iota_{\mathrm{p}}$ (`integral_exp_I_mul_uniformPhaseError`),
  and Taylor series representation (`hasSum_sin_div_self`, eq. (35)).
* `Papers.arxiv_2502_11182.vonMisesPhaseErrorMeasure`: zero-mean von Mises phase tuning error law
  $\mathcal{VM}(0, \varpi_{\mathrm{p}})$ on $[-\pi, \pi)$, with mean $0$
  (`integral_id_vonMisesPhaseError`), characteristic factor
  $\xi = I_1(\varpi_{\mathrm{p}}) / I_0(\varpi_{\mathrm{p}})$
  (`integral_exp_I_mul_vonMisesPhaseError`, eq. (36)), strict bound
  $\mathbb{E}[\widetilde{\theta}^2] < \pi^2$ (`integral_sq_vonMisesPhaseError_lt_pi_sq`, showing
  that eq. (16)/(36)'s $\sigma_{\mathrm{p}}^2 = 1 / \varpi_{\mathrm{p}}$ does not hold as an exact
  identity at small $\varpi_{\mathrm{p}}$), and large-concentration asymptotic
  $\varpi_{\mathrm{p}} \mathbb{E}[\widetilde{\theta}^2] \to 1$ as $\varpi_{\mathrm{p}} \to \infty$
  (`tendsto_mul_integral_sq_vonMisesPhaseError_atTop`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped BigOperators

namespace Papers.arxiv_2502_11182

/-! ### Uniform Phase Tuning Error Statistics -/

section UniformPhaseError

/-- Symmetric uniform phase tuning error distribution $\mathcal{U}(-\iota_{\mathrm{p}},
\iota_{\mathrm{p}})$ modeled via `TauCeti.Probability.uniformMeasure`. -/
noncomputable def uniformPhaseErrorMeasure (ιp : ℝ) : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-ιp) ιp

lemma uniformPhaseErrorMeasure_def (ιp : ℝ) :
    uniformPhaseErrorMeasure ιp = TauCeti.Probability.uniformMeasure (-ιp) ιp := rfl

/-- For `0 < ιp`, `uniformPhaseErrorMeasure ιp` is a probability measure. -/
theorem isProbabilityMeasure_uniformPhaseErrorMeasure {ιp : ℝ} (hι : 0 < ιp) :
    IsProbabilityMeasure (uniformPhaseErrorMeasure ιp) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)

/-- Mean $\mathbb{E}[\widetilde{\theta}] = 0$ for $\widetilde{\theta} \sim
\mathcal{U}(-\iota_{\mathrm{p}}, \iota_{\mathrm{p}})$. -/
theorem integral_id_uniformPhaseError {ιp : ℝ} (hι : 0 < ιp) :
    ∫ θ, θ ∂uniformPhaseErrorMeasure ιp = 0 := by
  rw [uniformPhaseErrorMeasure_def, TauCeti.Probability.integral_id_uniformMeasure (by linarith)]
  ring

/-- Variance $\mathrm{Var}(\widetilde{\theta}) = \frac{1}{3} \iota_{\mathrm{p}}^2$ for
$\widetilde{\theta} \sim \mathcal{U}(-\iota_{\mathrm{p}}, \iota_{\mathrm{p}})$. -/
theorem variance_id_uniformPhaseError {ιp : ℝ} (hι : 0 < ιp) :
    ProbabilityTheory.variance id (uniformPhaseErrorMeasure ιp) = ιp ^ 2 / 3 := by
  rw [uniformPhaseErrorMeasure_def, TauCeti.Probability.variance_id_uniformMeasure (by linarith)]
  ring

/-- Second moment $\mathbb{E}[\widetilde{\theta}^2] = \frac{1}{3} \iota_{\mathrm{p}}^2$ for
$\widetilde{\theta} \sim \mathcal{U}(-\iota_{\mathrm{p}}, \iota_{\mathrm{p}})$ (eq. (35)). -/
theorem integral_sq_uniformPhaseError {ιp : ℝ} (hι : 0 < ιp) :
    ∫ θ, θ ^ 2 ∂uniformPhaseErrorMeasure ιp = ιp ^ 2 / 3 := by
  rw [uniformPhaseErrorMeasure_def,
    TauCeti.Probability.integral_uniformMeasure (a := -ιp) (b := ιp) (by linarith)]
  simp only [integral_pow, smul_eq_mul]
  field_simp [hι.ne']
  ring

/-- Characteristic factor $\mathbb{E}[\mathrm{e}^{\jmath \widetilde{\theta}}] =
\frac{\sin(\iota_{\mathrm{p}})}{\iota_{\mathrm{p}}}$ for $\widetilde{\theta} \sim
\mathcal{U}(-\iota_{\mathrm{p}}, \iota_{\mathrm{p}})$ (eq. (35)). -/
theorem integral_exp_I_mul_uniformPhaseError {ιp : ℝ} (hι : 0 < ιp) :
    ∫ θ, Complex.exp (Complex.I * (θ : ℂ)) ∂uniformPhaseErrorMeasure ιp =
      ((Real.sin ιp / ιp : ℝ) : ℂ) := by
  have hcf := TauCeti.Probability.charFun_uniformMeasure (a := -ιp) (b := ιp) (t := 1)
    (by linarith) one_ne_zero
  have hint_eq : (∫ θ, Complex.exp (Complex.I * (θ : ℂ)) ∂uniformPhaseErrorMeasure ιp) =
      charFun (uniformPhaseErrorMeasure ιp) 1 := by
    rw [charFun_apply_real]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    simp [mul_comm]
  rw [hint_eq, uniformPhaseErrorMeasure_def, hcf]
  have hcast1 : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  have hcast_neg : ((-ιp : ℝ) : ℂ) = -(ιp : ℂ) := Complex.ofReal_neg ιp
  have hcast_sub : ((ιp - -ιp : ℝ) : ℂ) = 2 * (ιp : ℂ) := by
    push_cast
    ring
  rw [hcast1, hcast_neg, hcast_sub, mul_one, mul_one]
  have h1 : Complex.exp (Complex.I * (ιp : ℂ)) =
      (Real.cos ιp : ℂ) + (Real.sin ιp : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h2 : Complex.exp (Complex.I * -(ιp : ℂ)) =
      (Real.cos ιp : ℂ) - (Real.sin ιp : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [h1, h2]
  have hneI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hneι : (ιp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hι.ne'
  rw [Complex.ofReal_div]
  field_simp [hneI, hneι]
  ring

/-- Conjugate characteristic factor $\mathbb{E}[\mathrm{e}^{-\jmath \widetilde{\theta}}] =
\frac{\sin(\iota_{\mathrm{p}})}{\iota_{\mathrm{p}}}$ for $\widetilde{\theta} \sim
\mathcal{U}(-\iota_{\mathrm{p}}, \iota_{\mathrm{p}})$. -/
theorem integral_exp_neg_I_mul_uniformPhaseError {ιp : ℝ} (hι : 0 < ιp) :
    ∫ θ, Complex.exp (-Complex.I * (θ : ℂ)) ∂uniformPhaseErrorMeasure ιp =
      ((Real.sin ιp / ιp : ℝ) : ℂ) := by
  have hconj : (fun θ : ℝ ↦ Complex.exp (-Complex.I * (θ : ℂ))) =
      fun θ : ℝ ↦ starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) := by
    ext θ
    rw [← Complex.exp_conj]
    simp [mul_comm]
  rw [hconj, integral_conj, integral_exp_I_mul_uniformPhaseError hι, Complex.conj_ofReal]

/-- Power-series representation $\frac{\sin(\iota_{\mathrm{p}})}{\iota_{\mathrm{p}}} =
\sum_{i=0}^{\infty} \frac{(-1)^i \iota_{\mathrm{p}}^{2i}}{(2i+1)!}$ (Appendix A, eq. (35)). -/
theorem hasSum_sin_div_self {ιp : ℝ} (hι : ιp ≠ 0) :
    HasSum (fun i : ℕ ↦ (-1 : ℝ) ^ i * ιp ^ (2 * i) / ((2 * i + 1).factorial : ℝ))
      (Real.sin ιp / ιp) := by
  have hs := (Real.hasSum_sin ιp).div_const ιp
  refine hs.congr_fun fun i ↦ ?_
  field_simp [hι]
  rw [pow_add, pow_one]

/-- Magnitude bound $|\sin(x) / x| \le 1$ for all real $x$. -/
theorem abs_sin_div_le_one (x : ℝ) : |Real.sin x / x| ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [abs_div, div_le_one (abs_pos.mpr hx)]
    exact Real.abs_sin_le_abs

/-- Strict magnitude bound $|\sin(x) / x| < 1$ for all $x \neq 0$. -/
theorem abs_sin_div_lt_one {x : ℝ} (hx : x ≠ 0) : |Real.sin x / x| < 1 := by
  rw [abs_div, div_lt_one (abs_pos.mpr hx)]
  exact Real.abs_sin_lt_abs hx

end UniformPhaseError

/-! ### von Mises Phase Tuning Error Statistics -/

section VonMisesPhaseError

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Zero-mean von Mises phase tuning error distribution $\mathcal{VM}(0, \varpi_{\mathrm{p}})$
represented on $[-\pi, \pi)$ via `TauCeti.Probability.vonMisesAngleMeasure`. -/
noncomputable def vonMisesPhaseErrorMeasure (ϖp : ℝ) : Measure ℝ :=
  TauCeti.Probability.vonMisesAngleMeasure 0 ϖp

lemma vonMisesPhaseErrorMeasure_def (ϖp : ℝ) :
    vonMisesPhaseErrorMeasure ϖp = TauCeti.Probability.vonMisesAngleMeasure 0 ϖp := rfl

/-- For `0 ≤ ϖp`, `vonMisesPhaseErrorMeasure ϖp` is a probability measure. -/
theorem isProbabilityMeasure_vonMisesPhaseErrorMeasure {ϖp : ℝ} (hϖ : 0 ≤ ϖp) :
    IsProbabilityMeasure (vonMisesPhaseErrorMeasure ϖp) :=
  TauCeti.Probability.isProbabilityMeasure_vonMisesAngleMeasure 0 hϖ

/-- Every sample under `vonMisesPhaseErrorMeasure ϖp` lies in `Set.Ico (-π) π` almost surely. -/
theorem ae_mem_Ico_vonMisesPhaseErrorMeasure (ϖp : ℝ) :
    ∀ᵐ θ ∂vonMisesPhaseErrorMeasure ϖp, θ ∈ Set.Ico (-Real.pi) Real.pi :=
  TauCeti.Probability.ae_mem_Ico_vonMisesAngleMeasure 0 ϖp

/-- Interval integral formula for expectations under `vonMisesPhaseErrorMeasure ϖp` (`0 ≤ ϖp`):
$\mathbb{E}[f(\widetilde{\theta})] = \frac{1}{2\pi I_0(\varpi_{\mathrm{p}})} \int_{-\pi}^{\pi}
f(\theta) \exp(\varpi_{\mathrm{p}} \cos \theta) \, \mathrm{d}\theta$. -/
theorem integral_vonMisesPhaseError_eq_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϖp : ℝ} (hϖ : 0 ≤ ϖp) (f : ℝ → E) :
    ∫ θ, f θ ∂vonMisesPhaseErrorMeasure ϖp =
      (∫ t in (-Real.pi)..Real.pi,
        (Real.exp (ϖp * Real.cos t) / (Real.besselI 0 ϖp * (2 * Real.pi))) • f t) := by
  have hpi_le : -Real.pi ≤ Real.pi := (neg_lt_self Real.pi_pos).le
  have hdens : Measurable fun t : ℝ ↦
      ENNReal.ofReal (TauCeti.Probability.vonMisesPDFReal 0 ϖp t / (2 * Real.pi)) :=
    ((TauCeti.Probability.continuous_vonMisesPDFReal 0 ϖp).comp
      (AddCircle.continuous_mk' _)).measurable.div_const _ |>.ennreal_ofReal
  have hpdf_zero : ∀ t : ℝ,
      TauCeti.Probability.vonMisesPDFReal 0 ϖp (t : AddCircle (2 * Real.pi)) =
        Real.exp (ϖp * Real.cos t) / Real.besselI 0 ϖp := by
    intro t
    have h0 : (0 : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := rfl
    rw [h0, TauCeti.Probability.vonMisesPDFReal_coe_coe, sub_zero]
  rw [vonMisesPhaseErrorMeasure_def, TauCeti.Probability.vonMisesAngleMeasure_eq_withDensity hϖ,
    Measure.restrict_congr_set Ico_ae_eq_Ioc,
    integral_withDensity_eq_integral_toReal_smul₀ hdens.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← intervalIntegral.integral_of_le hpi_le]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ ↦ ?_)
  rw [ENNReal.toReal_ofReal
    (div_nonneg (TauCeti.Probability.vonMisesPDFReal_pos _ _ _).le Real.two_pi_pos.le),
    hpdf_zero t, div_div]

/-- Mean $\mathbb{E}[\widetilde{\theta}] = 0$ for $\widetilde{\theta} \sim
\mathcal{VM}(0, \varpi_{\mathrm{p}})$. -/
theorem integral_id_vonMisesPhaseError {ϖp : ℝ} (hϖ : 0 ≤ ϖp) :
    ∫ θ, θ ∂vonMisesPhaseErrorMeasure ϖp = 0 := by
  rw [integral_vonMisesPhaseError_eq_interval hϖ (fun t : ℝ ↦ t)]
  have hneg := intervalIntegral.integral_comp_neg (a := (-Real.pi)) (b := Real.pi)
    (fun t : ℝ ↦ (Real.exp (ϖp * Real.cos t) / (Real.besselI 0 ϖp * (2 * Real.pi))) • t)
  simp only [Real.cos_neg, smul_eq_mul, mul_neg, intervalIntegral.integral_neg, neg_neg] at hneg
  simp only [smul_eq_mul]
  linarith

/-- Characteristic factor $\mathbb{E}[\mathrm{e}^{\jmath \widetilde{\theta}}] =
\frac{I_1(\varpi_{\mathrm{p}})}{I_0(\varpi_{\mathrm{p}})}$ for $\widetilde{\theta} \sim
\mathcal{VM}(0, \varpi_{\mathrm{p}})$ (eq. (36)). -/
theorem integral_exp_I_mul_vonMisesPhaseError {ϖp : ℝ} (hϖ : 0 ≤ ϖp) :
    ∫ θ, Complex.exp (Complex.I * (θ : ℂ)) ∂vonMisesPhaseErrorMeasure ϖp =
      ((Real.besselI 1 ϖp / Real.besselI 0 ϖp : ℝ) : ℂ) := by
  have hm : Measurable (fun θ : AddCircle (2 * Real.pi) ↦
      (AddCircle.equivIco (2 * Real.pi) (-Real.pi) θ : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) (-Real.pi)).measurable
  have hcast : ∀ θ : AddCircle (2 * Real.pi),
      Complex.exp (Complex.I * ((AddCircle.equivIco (2 * Real.pi) (-Real.pi) θ : ℝ) : ℂ)) =
        fourier 1 θ := by
    intro θ
    have hcoe : ((AddCircle.equivIco (2 * Real.pi) (-Real.pi) θ : ℝ) :
        AddCircle (2 * Real.pi)) = θ :=
      (AddCircle.equivIco (2 * Real.pi) (-Real.pi)).symm_apply_apply θ
    conv_rhs => rw [← hcoe, fourier_coe_apply]
    congr 1
    push_cast
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi_ne]
  have hf_int : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      ((TauCeti.Probability.vonMisesMeasure 0 ϖp).map
        (fun θ : AddCircle (2 * Real.pi) ↦
          (AddCircle.equivIco (2 * Real.pi) (-Real.pi) θ : ℝ))) := by
    fun_prop
  rw [vonMisesPhaseErrorMeasure_def, TauCeti.Probability.vonMisesAngleMeasure_def,
    integral_map hm.aemeasurable hf_int]
  have hint_eq : (∫ θ : AddCircle (2 * Real.pi),
      Complex.exp (Complex.I * ((AddCircle.equivIco (2 * Real.pi) (-Real.pi) θ : ℝ) : ℂ))
        ∂TauCeti.Probability.vonMisesMeasure 0 ϖp) =
      ∫ θ : AddCircle (2 * Real.pi), fourier 1 θ ∂TauCeti.Probability.vonMisesMeasure 0 ϖp := by
    refine integral_congr_ae (ae_of_all _ hcast)
  rw [hint_eq, TauCeti.Probability.integral_fourier_vonMisesMeasure 0 hϖ 1]
  simp

/-- Conjugate characteristic factor $\mathbb{E}[\mathrm{e}^{-\jmath \widetilde{\theta}}] =
\frac{I_1(\varpi_{\mathrm{p}})}{I_0(\varpi_{\mathrm{p}})}$ for $\widetilde{\theta} \sim
\mathcal{VM}(0, \varpi_{\mathrm{p}})$. -/
theorem integral_exp_neg_I_mul_vonMisesPhaseError {ϖp : ℝ} (hϖ : 0 ≤ ϖp) :
    ∫ θ, Complex.exp (-Complex.I * (θ : ℂ)) ∂vonMisesPhaseErrorMeasure ϖp =
      ((Real.besselI 1 ϖp / Real.besselI 0 ϖp : ℝ) : ℂ) := by
  have hconj : (fun θ : ℝ ↦ Complex.exp (-Complex.I * (θ : ℂ))) =
      fun θ : ℝ ↦ starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) := by
    ext θ
    rw [← Complex.exp_conj]
    simp [mul_comm]
  rw [hconj, integral_conj, integral_exp_I_mul_vonMisesPhaseError hϖ, Complex.conj_ofReal]

/-- Strict unit bound $|\frac{I_1(\varpi_{\mathrm{p}})}{I_0(\varpi_{\mathrm{p}})}| < 1$ for
all $\varpi_{\mathrm{p}} \ge 0$. -/
theorem abs_vonMisesChar_lt_one {ϖp : ℝ} (hϖ : 0 ≤ ϖp) :
    |Real.besselI 1 ϖp / Real.besselI 0 ϖp| < 1 := by
  rcases hϖ.eq_or_lt with rfl | hpos
  · simp
  · have hrat : Real.besselI 1 ϖp / Real.besselI 0 ϖp = Real.besselIRatio 0 ϖp := by
      rw [Real.besselIRatio_eq_div 0 hpos, zero_add]
    rw [hrat]
    exact Real.abs_besselIRatio_lt_one (by norm_num : (-1 / 2 : ℝ) ≤ 0) ϖp

/-- Nonnegativity of the second moment $\mathbb{E}[\widetilde{\theta}^2] \ge 0$ for
$\widetilde{\theta} \sim \mathcal{VM}(0, \varpi_{\mathrm{p}})$. -/
theorem integral_sq_vonMisesPhaseError_nonneg (ϖp : ℝ) :
    0 ≤ ∫ θ, θ ^ 2 ∂vonMisesPhaseErrorMeasure ϖp :=
  integral_nonneg fun θ ↦ sq_nonneg θ

/-- Strict upper bound $\mathbb{E}[\widetilde{\theta}^2] < \pi^2$ for all
$\varpi_{\mathrm{p}} \ge 0$ under $\mathcal{VM}(0, \varpi_{\mathrm{p}})$. This refutes the exact
equality $\mathbb{E}[\widetilde{\theta}^2] = 1 / \varpi_{\mathrm{p}}$ in eqs. (16) and (36)
for all $0 < \varpi_{\mathrm{p}} \le 1 / \pi^2$. -/
theorem integral_sq_vonMisesPhaseError_lt_pi_sq {ϖp : ℝ} (hϖ : 0 ≤ ϖp) :
    ∫ θ, θ ^ 2 ∂vonMisesPhaseErrorMeasure ϖp < Real.pi ^ 2 := by
  rw [integral_vonMisesPhaseError_eq_interval hϖ (fun t : ℝ ↦ t ^ 2)]
  have hprob : ∫ t in (-Real.pi)..Real.pi,
      (Real.exp (ϖp * Real.cos t) / (Real.besselI 0 ϖp * (2 * Real.pi))) • (1 : ℝ) = 1 := by
    have h := integral_vonMisesPhaseError_eq_interval hϖ (fun _ : ℝ ↦ (1 : ℝ))
    have := isProbabilityMeasure_vonMisesPhaseErrorMeasure hϖ
    simpa using h.symm
  let w : ℝ → ℝ := fun t ↦ Real.exp (ϖp * Real.cos t) / (Real.besselI 0 ϖp * (2 * Real.pi))
  have hw_pos : ∀ t : ℝ, 0 < w t := fun t ↦
    div_pos (Real.exp_pos _) (mul_pos (Real.besselI_zero_left_pos ϖp) Real.two_pi_pos)
  have hdiff_cont : Continuous (fun t : ℝ ↦ w t * (Real.pi ^ 2 - t ^ 2)) := by
    refine (Continuous.div (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))
      continuous_const (fun _ ↦ ?_)).mul (continuous_const.sub (continuous_pow 2))
    exact (mul_pos (Real.besselI_zero_left_pos ϖp) Real.two_pi_pos).ne'
  have hdiff_pos : 0 < ∫ t in (-Real.pi)..Real.pi, w t * (Real.pi ^ 2 - t ^ 2) := by
    refine intervalIntegral.integral_pos (neg_lt_self Real.pi_pos) hdiff_cont.continuousOn
      (fun t ht ↦ mul_nonneg (hw_pos t).le
        (by nlinarith [ht.1, ht.2]))
      ⟨0, ⟨(neg_lt_zero.mpr Real.pi_pos).le, Real.pi_pos.le⟩,
        mul_pos (hw_pos 0) (by simp [sq_pos_iff.mpr Real.pi_ne_zero])⟩
  have hsplit : (∫ t in (-Real.pi)..Real.pi, w t * (Real.pi ^ 2 - t ^ 2)) =
      Real.pi ^ 2 * (∫ t in (-Real.pi)..Real.pi, w t • (1 : ℝ)) -
        ∫ t in (-Real.pi)..Real.pi, w t • t ^ 2 := by
    have hA : IntervalIntegrable (fun t : ℝ ↦ Real.pi ^ 2 * w t) volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (continuous_const.mul (Continuous.div
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)) continuous_const
        (fun _ ↦ (mul_pos (Real.besselI_zero_left_pos ϖp) Real.two_pi_pos).ne'))) _ _
    have hB : IntervalIntegrable (fun t : ℝ ↦ w t * t ^ 2) volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable ((Continuous.div
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)) continuous_const
        (fun _ ↦ (mul_pos (Real.besselI_zero_left_pos ϖp) Real.two_pi_pos).ne')).mul
        (continuous_pow 2)) _ _
    have hfun : (fun t : ℝ ↦ w t * (Real.pi ^ 2 - t ^ 2)) =
        fun t : ℝ ↦ Real.pi ^ 2 * w t - w t * t ^ 2 := by
      ext t
      ring
    rw [hfun, intervalIntegral.integral_sub hA hB, intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul, mul_one]
  rw [hsplit, hprob, mul_one, sub_pos] at hdiff_pos
  exact hdiff_pos

private lemma cos_sub_one_add_sq_div_two_nonneg (x : ℝ) :
    0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
  sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos

private lemma cos_sub_one_add_sq_div_two_le (x : ℝ) :
    Real.cos x - (1 - x ^ 2 / 2) ≤ x ^ 4 / 24 := by
  wlog hx : 0 ≤ x
  · have h := this (-x) (neg_nonneg.mpr (le_of_not_ge hx))
    simpa [Real.cos_neg, neg_sq, show (-x) ^ 4 = x ^ 4 by ring] using h
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have hd : HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)) using 1
        ring
      exact (h1.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    rw [hd.deriv]
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    linarith [Real.sin_gt_sub_cube ht_pos]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  dsimp [f] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at h0
  linarith

private lemma exp_sub_exp_le_of_le {a b : ℝ} (hab : a ≤ b) :
    Real.exp b - Real.exp a ≤ (b - a) * Real.exp b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
      (fun x _ ↦ Real.continuous_exp.continuousWithinAt)
      (fun x _ ↦ Real.hasDerivAt_exp x)
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc
    rw [← hc, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc_mem.2.le) (sub_nonneg.mpr hab)

private lemma integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt Real.pi / (2 * b * Real.sqrt b) := by
  have hioi : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      Real.sqrt Real.pi / (4 * b * Real.sqrt b) := by
    have hgam_eq := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) zero_lt_two
      (by norm_num) hb
    have hgam32 : Real.Gamma ((2 + 1) / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
      rw [show ((2 + 1) / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hpow_eq : b ^ (-(2 + 1) / 2 : ℝ) = (b * Real.sqrt b)⁻¹ := by
      rw [show (-(2 + 1) / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hb.le,
        Real.rpow_add hb, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 : ℝ) * Real.exp (-b * x ^ (2 : ℝ)) =
        ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp
    rw [hcongr] at hgam_eq
    rw [hgam_eq, hgam32, hpow_eq]
    field_simp [hb.ne', (Real.sqrt_pos.mpr hb).ne']
    ring
  have hint : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  have heven : ∫ x in Set.Iic (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2))
    rw [neg_zero] at hneg
    rw [← hneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp
  rw [← integral_add_compl measurableSet_Ioi hint, Set.compl_Ioi, heven, hioi]
  ring

/-- Large-concentration variance asymptotic
$\lim_{\varpi_{\mathrm{p}} \to \infty} \varpi_{\mathrm{p}} \mathbb{E}[\widetilde{\theta}^2] = 1$
for $\widetilde{\theta} \sim \mathcal{VM}(0, \varpi_{\mathrm{p}})$, showing that
$1 / \varpi_{\mathrm{p}}$ in eqs. (16) and (36) is the asymptotic variance as
$\varpi_{\mathrm{p}} \to \infty$. -/
theorem tendsto_mul_integral_sq_vonMisesPhaseError_atTop :
    Tendsto (fun ϖp : ℝ ↦ ϖp * ∫ θ, θ ^ 2 ∂vonMisesPhaseErrorMeasure ϖp) atTop (𝓝 1) := by
  let c : ℝ := 2 / Real.pi ^ 2
  have hc : 0 < c := by positivity
  have hpi_le : -Real.pi ≤ Real.pi := (neg_lt_self Real.pi_pos).le
  let Imain : ℝ → ℝ := fun ϖp ↦ ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (ϖp * (Real.cos t - 1))
  let Igauss : ℝ → ℝ := fun ϖp ↦ ∫ t : ℝ, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)
  have hgauss_val : ∀ ϖp : ℝ, 0 < ϖp →
      Igauss ϖp = Real.sqrt (2 * Real.pi) / (ϖp * Real.sqrt ϖp) := by
    intro ϖp hϖ
    dsimp [Igauss]
    rw [integral_sq_mul_exp_neg_mul_sq (half_pos hϖ)]
    have hsqrt2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul zero_le_two Real.pi
    have hsqrt_half : Real.sqrt (ϖp / 2) = Real.sqrt ϖp / Real.sqrt 2 :=
      Real.sqrt_div hϖ.le 2
    rw [hsqrt2, hsqrt_half]
    field_simp [hϖ.ne', (Real.sqrt_pos.mpr hϖ).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  have herr_diff : ∀ ϖp : ℝ, 0 < ϖp →
      |Imain ϖp - ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)| ≤
        (1 / (6 * (c / 2) ^ 2)) * ϖp⁻¹ *
          ∫ t : ℝ, t ^ 2 * Real.exp (-(c / 2 * ϖp) * t ^ 2) := by
    intro ϖp hϖ
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ t ^ 2 * Real.exp (ϖp * (Real.cos t - 1))) volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)) volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi
    have hint_dom : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-(c / 2 * ϖp) * t ^ 2)) := by
      simpa using integrable_rpow_mul_exp_neg_mul_sq (mul_pos (half_pos hc) hϖ)
        (by norm_num : (-1 : ℝ) < 2)
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hle1 : |∫ t in (-Real.pi)..Real.pi,
          (t ^ 2 * Real.exp (ϖp * (Real.cos t - 1)) - t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2))| ≤
        ∫ t in (-Real.pi)..Real.pi,
          |t ^ 2 * Real.exp (ϖp * (Real.cos t - 1)) - t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)| :=
      intervalIntegral.abs_integral_le_integral_abs hpi_le
    have hle2 : (∫ t in (-Real.pi)..Real.pi,
          |t ^ 2 * Real.exp (ϖp * (Real.cos t - 1)) - t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)|) ≤
        ∫ t in (-Real.pi)..Real.pi,
          (1 / (6 * (c / 2) ^ 2)) * ϖp⁻¹ * (t ^ 2 * Real.exp (-(c / 2 * ϖp) * t ^ 2)) := by
      refine intervalIntegral.integral_mono_on hpi_le (hint1.sub hint2).abs ?_ fun t ht ↦ ?_
      · exact (hint_dom.intervalIntegrable).const_mul _
      · have ht_abs : |t| ≤ Real.pi := abs_le.mpr ht
        have hcos_hi : Real.cos t - 1 ≤ -c * t ^ 2 := by
          have h := sub_le_sub_right (Real.cos_le_one_sub_mul_cos_sq ht_abs) 1
          have hrhs : 1 - 2 / Real.pi ^ 2 * t ^ 2 - 1 = -c * t ^ 2 := by
            dsimp [c]
            ring
          rwa [hrhs] at h
        have hcos_lo : -(ϖp / 2) * t ^ 2 ≤ ϖp * (Real.cos t - 1) := by
          have := cos_sub_one_add_sq_div_two_nonneg t
          nlinarith
        have hcos_gap : ϖp * (Real.cos t - 1) - (-(ϖp / 2) * t ^ 2) ≤ ϖp * t ^ 4 / 24 := by
          have := cos_sub_one_add_sq_div_two_le t
          nlinarith
        have hexp_diff : 0 ≤ Real.exp (ϖp * (Real.cos t - 1)) - Real.exp (-(ϖp / 2) * t ^ 2) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr hcos_lo)
        have hexp_bd := exp_sub_exp_le_of_le hcos_lo
        have hexp_hi : Real.exp (ϖp * (Real.cos t - 1)) ≤ Real.exp (-c * ϖp * t ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hu_sq : ((c / 2) * ϖp * t ^ 2) ^ 2 * Real.exp (-((c / 2) * ϖp * t ^ 2)) ≤ 4 := by
          let u : ℝ := (c / 2) * ϖp * t ^ 2
          have hu_le : u / 2 ≤ Real.exp (u / 2) := by
            linarith [Real.add_one_le_exp (u / 2)]
          have hu_sq_le : u ^ 2 ≤ 4 * Real.exp u := by
            have h1 : (u / 2) ^ 2 ≤ Real.exp (u / 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hu_le 2
            have h2 : Real.exp (u / 2) ^ 2 = Real.exp u := by
              rw [← Real.exp_nat_mul]
              ring_nf
            rw [h2] at h1
            linarith
          have hexp_neg_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
          calc u ^ 2 * Real.exp (-u) ≤ (4 * Real.exp u) * Real.exp (-u) :=
                mul_le_mul_of_nonneg_right hu_sq_le hexp_neg_pos.le
            _ = 4 * (Real.exp u * Real.exp (-u)) := by ring
            _ = 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        have hstep1 : |t ^ 2 * Real.exp (ϖp * (Real.cos t - 1)) -
              t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)| ≤
            t ^ 2 * (ϖp * t ^ 4 / 24) * Real.exp (-c * ϖp * t ^ 2) := by
          rw [← mul_sub, abs_mul, abs_sq, abs_of_nonneg hexp_diff]
          calc t ^ 2 * (Real.exp (ϖp * (Real.cos t - 1)) - Real.exp (-(ϖp / 2) * t ^ 2))
              ≤ t ^ 2 * ((ϖp * t ^ 4 / 24) * Real.exp (ϖp * (Real.cos t - 1))) := by
                gcongr
                exact hexp_bd.trans (mul_le_mul_of_nonneg_right hcos_gap (Real.exp_pos _).le)
            _ ≤ t ^ 2 * ((ϖp * t ^ 4 / 24) * Real.exp (-c * ϖp * t ^ 2)) := by
                gcongr
            _ = t ^ 2 * (ϖp * t ^ 4 / 24) * Real.exp (-c * ϖp * t ^ 2) := by ring
        have hstep2 : t ^ 2 * (ϖp * t ^ 4 / 24) * Real.exp (-c * ϖp * t ^ 2) =
            (1 / (24 * (c / 2) ^ 2)) * ϖp⁻¹ *
              (((c / 2) * ϖp * t ^ 2) ^ 2 * Real.exp (-((c / 2) * ϖp * t ^ 2))) *
              (t ^ 2 * Real.exp (-(c / 2 * ϖp) * t ^ 2)) := by
          have hexp_split : Real.exp (-c * ϖp * t ^ 2) =
              Real.exp (-((c / 2) * ϖp * t ^ 2)) * Real.exp (-(c / 2 * ϖp) * t ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp_split]
          field_simp [hc.ne', hϖ.ne']
        rw [hstep2] at hstep1
        have hstep3 : (1 / (24 * (c / 2) ^ 2)) * ϖp⁻¹ *
              (((c / 2) * ϖp * t ^ 2) ^ 2 * Real.exp (-((c / 2) * ϖp * t ^ 2))) *
              (t ^ 2 * Real.exp (-(c / 2 * ϖp) * t ^ 2)) ≤
            (1 / (24 * (c / 2) ^ 2)) * ϖp⁻¹ * 4 *
              (t ^ 2 * Real.exp (-(c / 2 * ϖp) * t ^ 2)) := by
          gcongr
        calc |t ^ 2 * Real.exp (ϖp * (Real.cos t - 1)) - t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)|
            ≤ (1 / (24 * (c / 2) ^ 2)) * ϖp⁻¹ * 4 *
                (t ^ 2 * Real.exp (-(c / 2 * ϖp) * t ^ 2)) := hstep1.trans hstep3
          _ = (1 / (6 * (c / 2) ^ 2)) * ϖp⁻¹ * (t ^ 2 * Real.exp (-(c / 2 * ϖp) * t ^ 2)) := by
                ring
    have hle3 : (∫ t in (-Real.pi)..Real.pi,
          (1 / (6 * (c / 2) ^ 2)) * ϖp⁻¹ * (t ^ 2 * Real.exp (-(c / 2 * ϖp) * t ^ 2))) ≤
        (1 / (6 * (c / 2) ^ 2)) * ϖp⁻¹ *
          ∫ t : ℝ, t ^ 2 * Real.exp (-(c / 2 * ϖp) * t ^ 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hpi_le]
      have hset : ∫ t in Set.Ioc (-Real.pi) Real.pi,
            t ^ 2 * Real.exp (-(c / 2 * ϖp) * t ^ 2) ≤
          ∫ t : ℝ, t ^ 2 * Real.exp (-(c / 2 * ϖp) * t ^ 2) :=
        setIntegral_le_integral hint_dom (ae_of_all _ fun t ↦
          mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)
      exact mul_le_mul_of_nonneg_left hset (by positivity)
    exact hle1.trans (hle2.trans hle3)
  have herr_tail : ∀ ϖp : ℝ, 0 < ϖp →
      |Igauss ϖp - ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)| ≤
        Real.exp (-(ϖp / 4) * Real.pi ^ 2) * Igauss (ϖp / 2) := by
    intro ϖp hϖ
    have hint_g : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)) := by
      simpa using integrable_rpow_mul_exp_neg_mul_sq (half_pos hϖ) (by norm_num : (-1 : ℝ) < 2)
    have hsub_eq : Igauss ϖp - ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2) =
        ∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2) := by
      dsimp [Igauss]
      rw [intervalIntegral.integral_of_le hpi_le, ← integral_add_compl measurableSet_Ioc hint_g]
      ring
    have hnonneg : 0 ≤ Igauss ϖp -
        ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2) := by
      rw [hsub_eq]
      exact setIntegral_nonneg measurableSet_Ioc.compl fun t _ ↦
        mul_nonneg (sq_nonneg t) (Real.exp_pos _).le
    rw [abs_of_nonneg hnonneg, hsub_eq]
    have hint_half : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-((ϖp / 2) / 2) * t ^ 2)) := by
      simpa using integrable_rpow_mul_exp_neg_mul_sq (half_pos (half_pos hϖ))
        (by norm_num : (-1 : ℝ) < 2)
    have hle_comp : (∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)) ≤
        ∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
          Real.exp (-(ϖp / 4) * Real.pi ^ 2) * (t ^ 2 * Real.exp (-((ϖp / 2) / 2) * t ^ 2)) := by
      refine setIntegral_mono_on (hint_g.integrableOn)
        ((hint_half.const_mul _).integrableOn) measurableSet_Ioc.compl fun t ht ↦ ?_
      have hpi_sq : Real.pi ^ 2 ≤ t ^ 2 := by
        rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with ht_le | ht_gt
        · nlinarith [Real.pi_pos]
        · nlinarith [Real.pi_pos]
      have hexp_le : Real.exp (-(ϖp / 2) * t ^ 2) ≤
          Real.exp (-(ϖp / 4) * Real.pi ^ 2) * Real.exp (-((ϖp / 2) / 2) * t ^ 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)
          ≤ t ^ 2 * (Real.exp (-(ϖp / 4) * Real.pi ^ 2) * Real.exp (-((ϖp / 2) / 2) * t ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (sq_nonneg t)
        _ = Real.exp (-(ϖp / 4) * Real.pi ^ 2) * (t ^ 2 * Real.exp (-((ϖp / 2) / 2) * t ^ 2)) :=
            by ring
    refine hle_comp.trans ?_
    rw [integral_const_mul]
    have hset : ∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
          t ^ 2 * Real.exp (-((ϖp / 2) / 2) * t ^ 2) ≤
        Igauss (ϖp / 2) :=
      setIntegral_le_integral hint_half (ae_of_all _ fun t ↦
        mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_left hset (Real.exp_pos _).le
  have hmain_asymp : Tendsto (fun ϖp : ℝ ↦ ϖp * Real.sqrt ϖp * Imain ϖp)
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
    have h1 : Tendsto (fun ϖp : ℝ ↦ ϖp * Real.sqrt ϖp *
        |Imain ϖp - ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)|)
        atTop (𝓝 0) := by
      let C1 : ℝ :=
        (1 / (6 * (c / 2) ^ 2)) * (Real.sqrt Real.pi / (2 * (c / 2) * Real.sqrt (c / 2)))
      have htend1 : Tendsto (fun ϖp : ℝ ↦ C1 * ϖp⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul C1
      refine squeeze_zero' ?_ ?_ htend1
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ϖp hϖ
        positivity
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ϖp hϖ
        have hd := herr_diff ϖp hϖ
        rw [integral_sq_mul_exp_neg_mul_sq (mul_pos (half_pos hc) hϖ)] at hd
        have hsqrt_prod : Real.sqrt (c / 2 * ϖp) = Real.sqrt (c / 2) * Real.sqrt ϖp :=
          Real.sqrt_mul (half_pos hc).le ϖp
        calc ϖp * Real.sqrt ϖp *
              |Imain ϖp - ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)|
            ≤ ϖp * Real.sqrt ϖp * ((1 / (6 * (c / 2) ^ 2)) * ϖp⁻¹ *
                (Real.sqrt Real.pi / (2 * (c / 2 * ϖp) * Real.sqrt (c / 2 * ϖp)))) := by
              gcongr
          _ = C1 * ϖp⁻¹ := by
              dsimp [C1]
              rw [hsqrt_prod]
              field_simp [hϖ.ne', hc.ne', (Real.sqrt_pos.mpr hϖ).ne',
                (Real.sqrt_pos.mpr (half_pos hc)).ne']
    have h1' : Tendsto (fun ϖp : ℝ ↦ ϖp * Real.sqrt ϖp *
        (Imain ϖp - ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ϖp hϖ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hϖ (Real.sqrt_pos.mpr hϖ))]
    have h2 : Tendsto (fun ϖp : ℝ ↦ ϖp * Real.sqrt ϖp *
        (Igauss ϖp - ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)))
        atTop (𝓝 0) := by
      have hexp_neg : -(Real.pi ^ 2 / 4) < 0 := neg_neg_of_pos (by positivity)
      have hexp0 : Tendsto (fun ϖp : ℝ ↦
          Real.sqrt (2 * Real.pi) * (2 * Real.sqrt 2) * Real.exp (-(Real.pi ^ 2 / 4) * ϖp))
          atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg hexp_neg)).const_mul
          (Real.sqrt (2 * Real.pi) * (2 * Real.sqrt 2))
      refine squeeze_zero' ?_ ?_ hexp0
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ϖp hϖ
        have hint_g : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)) := by
          simpa using integrable_rpow_mul_exp_neg_mul_sq (half_pos hϖ) (by norm_num : (-1 : ℝ) < 2)
        have hsub_nn : 0 ≤ Igauss ϖp -
            ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2) := by
          have hc_nn : 0 ≤ ∫ t in (Set.Ioc (-Real.pi) Real.pi)ᶜ,
              t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2) :=
            setIntegral_nonneg measurableSet_Ioc.compl fun t _ ↦
              mul_nonneg (sq_nonneg t) (Real.exp_pos _).le
          have hadd := integral_add_compl (s := Set.Ioc (-Real.pi) Real.pi) measurableSet_Ioc hint_g
          have hioc : ∫ t in Set.Ioc (-Real.pi) Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2) =
              ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2) :=
            (intervalIntegral.integral_of_le hpi_le).symm
          change 0 ≤ (∫ t : ℝ, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)) -
            ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2)
          linarith
        exact mul_nonneg (mul_pos hϖ (Real.sqrt_pos.mpr hϖ)).le hsub_nn
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ϖp hϖ
        have ht := (le_abs_self _).trans (herr_tail ϖp hϖ)
        rw [hgauss_val (ϖp / 2) (half_pos hϖ)] at ht
        have hsqrt_half : Real.sqrt (ϖp / 2) = Real.sqrt ϖp / Real.sqrt 2 :=
          Real.sqrt_div hϖ.le 2
        calc ϖp * Real.sqrt ϖp *
              (Igauss ϖp - ∫ t in (-Real.pi)..Real.pi, t ^ 2 * Real.exp (-(ϖp / 2) * t ^ 2))
            ≤ ϖp * Real.sqrt ϖp * (Real.exp (-(ϖp / 4) * Real.pi ^ 2) *
                (Real.sqrt (2 * Real.pi) / ((ϖp / 2) * Real.sqrt (ϖp / 2)))) := by
              gcongr
          _ = Real.sqrt (2 * Real.pi) * (2 * Real.sqrt 2) * Real.exp (-(Real.pi ^ 2 / 4) * ϖp) := by
              rw [hsqrt_half]
              have hexp_eq : Real.exp (-(ϖp / 4) * Real.pi ^ 2) =
                  Real.exp (-(Real.pi ^ 2 / 4) * ϖp) := by
                congr 1
                ring
              rw [hexp_eq]
              field_simp [hϖ.ne', (Real.sqrt_pos.mpr hϖ).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    have h3 : Tendsto (fun ϖp : ℝ ↦ ϖp * Real.sqrt ϖp * Igauss ϖp)
        atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ϖp hϖ
      rw [hgauss_val ϖp hϖ]
      field_simp [hϖ.ne', (Real.sqrt_pos.mpr hϖ).ne']
    have hcomb := (h3.sub h2).add h1'
    simp only [sub_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ _
    ring
  have hbes := Real.tendsto_sqrt_mul_exp_neg_mul_besselI 0
  have hratio : Tendsto
      (fun ϖp : ℝ ↦ (ϖp * Real.sqrt ϖp * Imain ϖp) /
        (Real.sqrt (2 * Real.pi * ϖp) * Real.exp (-ϖp) * Real.besselI 0 ϖp))
      atTop (𝓝 (Real.sqrt (2 * Real.pi) / 1)) :=
    hmain_asymp.div hbes one_ne_zero
  rw [div_one] at hratio
  have hfinal : Tendsto
      (fun ϖp : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) *
        ((ϖp * Real.sqrt ϖp * Imain ϖp) /
          (Real.sqrt (2 * Real.pi * ϖp) * Real.exp (-ϖp) * Real.besselI 0 ϖp)))
      atTop (𝓝 1) := by
    have h := hratio.const_mul (1 / Real.sqrt (2 * Real.pi))
    have hlim : (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * Real.pi) = 1 :=
      one_div_mul_cancel (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    rw [hlim] at h
    exact h
  refine hfinal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ϖp hϖ
  rw [integral_vonMisesPhaseError_eq_interval hϖ.le (fun t : ℝ ↦ t ^ 2)]
  have himain_eq : (∫ t in (-Real.pi)..Real.pi,
      (Real.exp (ϖp * Real.cos t) / (Real.besselI 0 ϖp * (2 * Real.pi))) • t ^ 2) =
      (Real.exp ϖp / (Real.besselI 0 ϖp * (2 * Real.pi))) * Imain ϖp := by
    dsimp [Imain]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ ↦ ?_)
    have hexp_rw : Real.exp ϖp * Real.exp (ϖp * (Real.cos t - 1)) = Real.exp (ϖp * Real.cos t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    change (Real.exp (ϖp * Real.cos t) / (Real.besselI 0 ϖp * (2 * Real.pi))) * t ^ 2 =
      (Real.exp ϖp / (Real.besselI 0 ϖp * (2 * Real.pi))) *
        (t ^ 2 * Real.exp (ϖp * (Real.cos t - 1)))
    rw [← hexp_rw]
    ring
  rw [himain_eq]
  have hsqrt_eq : Real.sqrt (2 * Real.pi * ϖp) = Real.sqrt (2 * Real.pi) * Real.sqrt ϖp :=
    Real.sqrt_mul Real.two_pi_pos.le ϖp
  have hexp_neg : Real.exp (-ϖp) = (Real.exp ϖp)⁻¹ := Real.exp_neg ϖp
  have hI0_pos : 0 < Real.besselI 0 ϖp := Real.besselI_zero_left_pos ϖp
  have hsq2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt Real.two_pi_pos.le
  rw [hsqrt_eq, hexp_neg]
  field_simp [hϖ.ne', hI0_pos.ne', Real.two_pi_pos.ne',
    (Real.sqrt_pos.mpr Real.two_pi_pos).ne', (Real.sqrt_pos.mpr hϖ).ne', (Real.exp_pos ϖp).ne']
  rw [hsq2pi]

end VonMisesPhaseError

end Papers.arxiv_2502_11182
