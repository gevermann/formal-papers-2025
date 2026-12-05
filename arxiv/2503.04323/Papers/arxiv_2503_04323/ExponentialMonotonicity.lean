module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Alessandro Bondi, Nathan
   De Carvalho, Eyal Neuman, Sturmius Tuschmann, "Fredholm Approach to Nonlinear Propagator
   Models", arXiv:2503.04323 (v1), https://arxiv.org/abs/2503.04323. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2503_04323.KernelExamples
import PaperLib.Analysis.Real.DiniDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Order.LeftRight
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Exponential Propagator Monotonicity, Arrow–Pratt Ratio, and Power Impact Specification

Monotonicity of `𝐀` for single-exponential Volterra propagators, Arrow–Pratt characterization of
`x ↦ x h'(x)` monotonicity, and smoothness, concavity, admissibility, and sharp `1 / 2 ≤ c`
threshold for `h_{x₀, c}` in `arXiv:2503.04323v1` under standard Lean axioms.

## Main declarations
* `Papers.«arxiv-2503.04323».expTerminalDistortion`,
  `Papers.«arxiv-2503.04323».inner_nonlinearOp_expKernel_sub_eq`,
  `Papers.«arxiv-2503.04323».isMonotoneOp_expKernel`: single-exponential IBP and monotonicity.
* `Papers.«arxiv-2503.04323».arrowPrattRatio`,
  `Papers.«arxiv-2503.04323».monotone_mul_deriv_iff_arrowPrattRatio_le_one`: Arrow–Pratt criterion.
* `Papers.«arxiv-2503.04323».impactSpec`, `Papers.«arxiv-2503.04323».deriv_impactSpec`,
  `Papers.«arxiv-2503.04323».arrowPrattRatio_impactSpec_le_one_iff`,
  `Papers.«arxiv-2503.04323».isAdmissibleImpact_impactSpec`,
  `Papers.«arxiv-2503.04323».isMonotoneOp_expKernel_impactSpec`: specification `h_{x₀, c}` API.

## Source correspondence
* Sections 2, 3.2, and 5 (`Nonlinear_Impact_paper.tex`, lines 470–491, 685–753, 1127–1179):
  `\label{P:one_exponential_case}`, `\label{eq:exponential_kernel_def}`, `\label{eq:dynamics_Z_u}`,
  `\label{eq:arrow_pratt_ratio_condition}`, `\label{s:sufficient_conditions_A_monotone}`,
  `\label{eq:impact_function_specification}`, `\label{eq:impact_function_specification_derivative}`,
  `\label{eq:impact_function_specification_second_derivative}`,
  `\label{P:arrow_pratt_ratio_for_f_x_0_c}`, `\label{eq:arrow_pratt_ratio_condition_satisfied}`,
  and `\label{R:limit_behaviors_impact_function}`.
-/

public section
namespace Papers.arxiv_2503_04323
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section ExponentialMonotonicity
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T a b : ℝ}
private theorem HasBoundedDeriv.differentiable {h : ℝ → ℝ} (hh : HasBoundedDeriv h) :
    Differentiable ℝ h := ((hasBoundedDeriv_iff h).mp hh).1
private theorem ae_omega_ae_time_exp {P : Measure Ω} [SFinite P]
    {Q : Set.Icc (0 : ℝ) T × Ω → Prop} (hQ : ∀ᵐ p ∂(ambMeasure T P), Q p) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), Q (s, ω) := by
  rw [ambMeasure_def] at hQ; exact Measure.ae_ae_of_ae_prod <| (Measure.measurePreserving_swap
    (μ := P) (ν := timeMeasure T)).quasiMeasurePreserving.tendsto_ae hQ
variable {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
private theorem integral_ibp_lincomb {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) : ∫ x, (a * (f₁ x + f₂ x) - b * f₃ x - b * f₄ x) ∂μ =
      a * ((∫ x, f₁ x ∂μ) + ∫ x, f₂ x ∂μ) - b * (∫ x, f₃ x ∂μ) - b * ∫ x, f₄ x ∂μ := by
  have h12 : Integrable (fun x ↦ a * (f₁ x + f₂ x)) μ := (h₁.add h₂).const_mul a
  have h123 : Integrable (fun x ↦ a * (f₁ x + f₂ x) - b * f₃ x) μ := h12.sub (h₃.const_mul b)
  rw [integral_sub h123 (h₄.const_mul b), integral_sub h12 (h₃.const_mul b), integral_const_mul,
    integral_add h₁ h₂, integral_const_mul, integral_const_mul]
private noncomputable def expPathZ (a b : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  a * Real.exp (-b * t) * ∫ s in (0 : ℝ)..t, Real.exp (b * s) * w s
private theorem expPathZ_eq_setIntegral {w : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    expPathZ a b w t = ∫ s in Set.Icc 0 t, a * Real.exp (-b * (t - s)) * w s := by
  dsimp only [expPathZ]; rw [intervalIntegral.integral_of_le ht.1, restrict_Ioc_eq_restrict_Icc,
    ← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  rw [show a * Real.exp (-b * t) * (Real.exp (b * s) * w s) = a * (Real.exp (-b * t) *
    Real.exp (b * s)) * w s by ring, ← Real.exp_add, show -b * t + b * s = -b * (t - s) by ring]
private theorem expPathZ_ac_and_deriv (hT : 0 ≤ T) {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Icc 0 T)) :
    AbsolutelyContinuousOnInterval (expPathZ a b w) 0 T ∧ expPathZ a b w 0 = 0 ∧ ∀ᵐ t ∂volume,
      t ∈ uIoc 0 T → HasDerivAt (expPathZ a b w) (a * w t - b * expPathZ a b w t) t := by
  have hg_on : IntegrableOn (fun s ↦ Real.exp (b * s) * w s) (Set.Icc 0 T) := by
    simpa only [mul_comm (Real.exp _)] using
      hw.mul_continuousOn (Continuous.continuousOn (by fun_prop)) isCompact_Icc
  have hg_ii := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (hg_on.mono_set Ioc_subset_Icc_self)
  have hE_ac : AbsolutelyContinuousOnInterval (fun t ↦ a * Real.exp (-b * t)) 0 T :=
    (ContDiff.contDiffOn (n := 1) (by fun_prop)).absolutelyContinuousOnInterval
  refine ⟨hE_ac.mul (hg_ii.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc),
    by simp [expPathZ], ?_⟩; filter_upwards [hg_ii.ae_hasDerivAt_integral] with t ht hmem
  have hdE : HasDerivAt (fun s : ℝ ↦ a * Real.exp (-b * s)) (a * (Real.exp (-b * t) * (-b))) t :=
    ((by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-b) :
      HasDerivAt (fun s : ℝ ↦ -b * s) (-b) t).exp).const_mul a
  refine (hdE.mul (ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc)).congr_deriv ?_
  have hexp : Real.exp (-b * t) * Real.exp (b * t) = 1 := by
    rw [← Real.exp_add, show -b * t + b * t = 0 by ring, Real.exp_zero]
  dsimp only [expPathZ]; rw [show (a * (Real.exp (-b * t) * -b) * ∫ s in (0 : ℝ)..t,
      Real.exp (b * s) * w s) + a * Real.exp (-b * t) * (Real.exp (b * t) * w t) =
    a * (Real.exp (-b * t) * Real.exp (b * t)) * w t - b * (a * Real.exp (-b * t) *
      ∫ s in (0 : ℝ)..t, Real.exp (b * s) * w s) by ring, hexp, mul_one]
private theorem integrableOn_deriv_comp_mul {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {z w : ℝ → ℝ}
    (hz : ContinuousOn z (Set.Icc 0 T)) (hw : IntegrableOn w (Set.Icc 0 T)) :
    IntegrableOn (fun t ↦ deriv h (z t) * w t) (Set.Icc 0 T) := by
  have hmeas : AEStronglyMeasurable (fun t ↦ deriv h (z t)) (volume.restrict (Set.Icc 0 T)) :=
    ((measurable_deriv h).comp_aemeasurable
      (hz.aestronglyMeasurable measurableSet_Icc).aemeasurable).aestronglyMeasurable
  refine (hw.norm.const_mul (derivSupNorm h)).mono' (hmeas.mul hw.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ?_); rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_deriv_le_derivSupNorm hh (z t)) (abs_nonneg _)
private theorem pathwise_expKernel_ibp (hT : 0 ≤ T) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc 0 T)) (hg : IntegrableOn g (Set.Icc 0 T)) :
    let zf := expPathZ a b f; let zg := expPathZ a b g
    a * ((∫ t in Set.Icc 0 T, (f t - g t) * (h (zf t) - h (zg t))) +
        ∫ t in Set.Icc 0 T, (zf t - zg t) * (deriv h (zf t) * f t - deriv h (zg t) * g t)) =
      (h (zf T) - h (zg T)) * (zf T - zg T) +
        b * (∫ t in Set.Icc 0 T, (h (zf t) - h (zg t)) * (zf t - zg t)) + b * ∫ t in Set.Icc 0 T,
          (deriv h (zf t) * zf t - deriv h (zg t) * zg t) * (zf t - zg t) := by
  intro zf zg; obtain ⟨hzf_ac, hzf0, hzf_d⟩ := expPathZ_ac_and_deriv (a := a) (b := b) hT hf
  obtain ⟨hzg_ac, hzg0, hzg_d⟩ := expPathZ_ac_and_deriv (a := a) (b := b) hT hg
  have hdiff := hh.differentiable; let Φ : ℝ → ℝ := fun t ↦ (h (zf t) - h (zg t)) * (zf t - zg t)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 T :=
    ((hh.lipschitzWith.comp_absolutelyContinuousOnInterval hzf_ac).sub
      (hh.lipschitzWith.comp_absolutelyContinuousOnInterval hzg_ac)).mul (hzf_ac.sub hzg_ac)
  let q₁ := fun t ↦ (f t - g t) * (h (zf t) - h (zg t))
  let q₂ := fun t ↦ (zf t - zg t) * (deriv h (zf t) * f t - deriv h (zg t) * g t)
  let r₂ := fun t ↦ (deriv h (zf t) * zf t - deriv h (zg t) * zg t) * (zf t - zg t)
  have hΦ_d : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      HasDerivAt Φ (a * (q₁ t + q₂ t) - b * Φ t - b * r₂ t) t := by
    filter_upwards [hzf_d, hzg_d] with t htf htg hmem; exact ((((hdiff (zf t)).hasDerivAt.comp t
      (htf hmem)).sub ((hdiff (zg t)).hasDerivAt.comp t (htg hmem))).mul ((htf hmem).sub
      (htg hmem))).congr_deriv (by
        dsimp only [Φ, q₁, q₂, r₂, Pi.sub_apply, Function.comp_apply]; ring)
  have hzf_c : ContinuousOn zf (Set.Icc 0 T) := by simpa [uIcc_of_le hT] using hzf_ac.continuousOn
  have hzg_c : ContinuousOn zg (Set.Icc 0 T) := by simpa [uIcc_of_le hT] using hzg_ac.continuousOn
  have hhc : ContinuousOn (fun t ↦ h (zf t) - h (zg t)) (Set.Icc 0 T) :=
    (hdiff.continuous.comp_continuousOn hzf_c).sub (hdiff.continuous.comp_continuousOn hzg_c)
  have hq₁ : IntegrableOn q₁ (Set.Icc 0 T) := (hf.sub hg).mul_continuousOn hhc isCompact_Icc
  have hq₂ : IntegrableOn q₂ (Set.Icc 0 T) := (((integrableOn_deriv_comp_mul hh hzf_c hf).sub
    (integrableOn_deriv_comp_mul hh hzg_c hg)).mul_continuousOn (hzf_c.sub hzg_c)
    isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hΦ_i : IntegrableOn Φ (Set.Icc 0 T) := (hhc.mul (hzf_c.sub hzg_c)).integrableOn_Icc
  have hr₂ : IntegrableOn r₂ (Set.Icc 0 T) := (((integrableOn_deriv_comp_mul hh hzf_c
    hzf_c.integrableOn_Icc).sub (integrableOn_deriv_comp_mul hh hzg_c
    hzg_c.integrableOn_Icc)).mul_continuousOn (hzf_c.sub hzg_c) isCompact_Icc).congr_fun
    (fun _ _ ↦ rfl) measurableSet_Icc
  have hftc := hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hΦ_d
  have hΦ0 : Φ 0 = 0 := by dsimp only [Φ, zf, zg]; rw [hzf0, hzg0]; ring
  rw [intervalIntegral.integral_of_le hT, restrict_Ioc_eq_restrict_Icc,
    integral_ibp_lincomb hq₁ hq₂ hΦ_i hr₂, hΦ0, sub_zero] at hftc
  dsimp only [Φ, q₁, q₂, r₂] at hftc; linarith
/-- Pathwise terminal distortion `Z^u_T(ω)` for `expKernel a b` (`\label{eq:def_Z}`). -/
noncomputable def expTerminalDistortion (a b : ℝ) (u : ProgL2 ℱ P) (ω : Ω) : ℝ :=
  ∫ s in Set.Icc (0 : ℝ) T, a * Real.exp (-b * (T - s)) * evalProg u s ω
/-- Pointwise evaluation of `expTerminalDistortion`. -/
@[simp] theorem expTerminalDistortion_apply (a b : ℝ) (u : ProgL2 ℱ P) (ω : Ω) :
    expTerminalDistortion a b u ω =
      ∫ s in Set.Icc (0 : ℝ) T, a * Real.exp (-b * (T - s)) * evalProg u s ω := by rfl
/-- Unapplied definitional unfolding of `expTerminalDistortion`. -/
theorem expTerminalDistortion_def (a b : ℝ) (u : ProgL2 ℱ P) : expTerminalDistortion a b u =
    fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, a * Real.exp (-b * (T - s)) * evalProg u s ω := by rfl
private abbrev aeAmb (w : ProgL2 ℱ P) (φ : ℝ → Ω → ℝ) : Prop :=
  (w : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P] fun p ↦ φ p.1.1 p.2
private theorem progL2_sub_coe (w₁ w₂ : ProgL2 ℱ P) :
    ((w₁ - w₂ : ProgL2 ℱ P) : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      fun p ↦ (w₁ : _ → ℝ) p - (w₂ : _ → ℝ) p :=
  (Lp.coeFn_sub (w₁ : Lp ℝ 2 (ambMeasure T P)) (w₂ : Lp ℝ 2 (ambMeasure T P))).mono fun _ h ↦ h
private noncomputable def progSlicePair (w₁ w₂ : ProgL2 ℱ P) (ω : Ω) : ℝ :=
  ∫ t : Set.Icc (0 : ℝ) T, (w₁ : _ → ℝ) (t, ω) * (w₂ : _ → ℝ) (t, ω) ∂(timeMeasure T)
private theorem integrable_progSlicePair [SFinite P] (w₁ w₂ : ProgL2 ℱ P) :
    Integrable (progSlicePair w₁ w₂) P := Integrable.integral_prod_right <| by
  rw [← ambMeasure_def]; exact (Lp.memLp (w₁ : Lp ℝ 2 (ambMeasure T P))).integrable_mul
    (Lp.memLp (w₂ : Lp ℝ 2 (ambMeasure T P)))
private theorem progSlicePair_sub_ae [SFinite P] {a₁ a₂ b₁ b₂ : ProgL2 ℱ P}
    (α₁ α₂ β₁ β₂ : ℝ → Ω → ℝ) (ha₁ : aeAmb a₁ α₁) (ha₂ : aeAmb a₂ α₂) (hb₁ : aeAmb b₁ β₁)
    (hb₂ : aeAmb b₂ β₂) : progSlicePair (a₁ - a₂) (b₁ - b₂) =ᵐ[P]
      fun ω ↦ ∫ t in Set.Icc 0 T, (α₁ t ω - α₂ t ω) * (β₁ t ω - β₂ t ω) := by
  have hprod : ∀ᵐ p : Set.Icc (0 : ℝ) T × Ω ∂(ambMeasure T P),
      ((a₁ - a₂ : ProgL2 ℱ P) : _ → ℝ) p * ((b₁ - b₂ : ProgL2 ℱ P) : _ → ℝ) p =
        (α₁ p.1.1 p.2 - α₂ p.1.1 p.2) * (β₁ p.1.1 p.2 - β₂ p.1.1 p.2) := by
    filter_upwards [progL2_sub_coe a₁ a₂, progL2_sub_coe b₁ b₂, ha₁, ha₂, hb₁, hb₂]
      with p hsa hsb h1 h2 h3 h4; rw [hsa, hsb, h1, h2, h3, h4]
  filter_upwards [ae_omega_ae_time_exp hprod] with ω hω; exact (integral_congr_ae hω).trans
    (integral_timeMeasure T fun t ↦ (α₁ t ω - α₂ t ω) * (β₁ t ω - β₂ t ω))
private noncomputable abbrev expDist [SFinite P] (a b : ℝ) (u : ProgL2 ℱ P) : ProgL2 ℱ P :=
  distortionProcess ℱ P (isAdmissibleKernel_expKernel T a b) 0 u
private noncomputable abbrev expComp [IsFiniteMeasure P] {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (z : ProgL2 ℱ P) : ProgL2 ℱ P := compProgL2 ℱ P hh.hasLinearGrowth z
private noncomputable abbrev expMul {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (z w : ProgL2 ℱ P) :
    ProgL2 ℱ P := mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z w
private noncomputable def expIbpRhs [IsFiniteMeasure P] (a b : ℝ) {h : ℝ → ℝ}
    (hh : HasBoundedDeriv h) (u v : ProgL2 ℱ P) (ω : Ω) : ℝ :=
  let zu := expDist a b u; let zv := expDist a b v
  a * (progSlicePair (u - v) (expComp hh zu - expComp hh zv) ω +
      progSlicePair (zu - zv) (expMul hh zu u - expMul hh zv v) ω) -
    b * progSlicePair (expComp hh zu - expComp hh zv) (zu - zv) ω -
    b * progSlicePair (expMul hh zu zu - expMul hh zv zv) (zu - zv) ω
private theorem ae_eq_expKernel_ibp_omega [IsFiniteMeasure P] (hT : 0 ≤ T) {h : ℝ → ℝ}
    (hh : HasBoundedDeriv h) (u v : ProgL2 ℱ P) :
    (fun ω ↦ (h (expTerminalDistortion a b u ω) - h (expTerminalDistortion a b v ω)) *
      (expTerminalDistortion a b u ω - expTerminalDistortion a b v ω)) =ᵐ[P]
        expIbpRhs a b hh u v := by
  let zf (w : ProgL2 ℱ P) (t : ℝ) (ω : Ω) : ℝ := expPathZ a b (fun s ↦ evalProg w s ω) t
  have hw_ae : ∀ w : ProgL2 ℱ P, aeAmb w (evalProg w) :=
    fun w ↦ Filter.Eventually.of_forall fun p ↦ (evalProg_coe w p.1 p.2).symm
  have hz_ae : ∀ w : ProgL2 ℱ P, aeAmb (expDist a b w) (zf w) := fun w ↦ by
    dsimp only [aeAmb, expDist]; rw [distortionProcess_def, zero_add]
    refine (volterraOp_coeFn ℱ P _ w).trans (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [zf]; rw [expPathZ_eq_setIntegral p.1.2]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by simp [expKernel_apply, hs.2]
  have hc_ae : ∀ w : ProgL2 ℱ P, aeAmb (expComp hh (expDist a b w)) fun t ω ↦ h (zf w t ω) := by
    intro w; filter_upwards [compProgL2_coeFn ℱ P hh.hasLinearGrowth _, hz_ae w] with p hc hz
    rw [hc, hz]
  have hm_ae : ∀ (w₁ w₂ : ProgL2 ℱ P) (φ : ℝ → Ω → ℝ), aeAmb w₂ φ →
      aeAmb (expMul hh (expDist a b w₁) w₂) fun t ω ↦ deriv h (zf w₁ t ω) * φ t ω := by
    intro w₁ w₂ _ hφ; filter_upwards [mulBoundedProgL2_coeFn ℱ P (measurable_deriv h)
      (abs_deriv_le_derivSupNorm hh) _ w₂, hz_ae w₁, hφ] with p hm hz hpφ; rw [hm, hz, hpφ]
  have hint_ev : ∀ w : ProgL2 ℱ P, ∀ᵐ ω ∂P, IntegrableOn (evalProg w · ω) (Set.Icc 0 T) := by
    intro w; filter_upwards [ae_omega_ae_time_exp (progRep_ae_eq w), ae_integrable_time_sq w]
      with ω hr hsq
    have hm := ((measurable_progRep w).comp
      (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.congr hr
    exact (integrable_timeMeasure_iff T _).mp <| by simpa only [evalProg_coe] using
      ((memLp_two_iff_integrable_sq hm).mpr hsq).integrable one_le_two
  let hu := fun t ω ↦ h (zf u t ω); let hv := fun t ω ↦ h (zf v t ω)
  let du := fun t ω ↦ deriv h (zf u t ω) * evalProg u t ω
  let dv := fun t ω ↦ deriv h (zf v t ω) * evalProg v t ω
  let mu := fun t ω ↦ deriv h (zf u t ω) * zf u t ω
  let mv := fun t ω ↦ deriv h (zf v t ω) * zf v t ω
  filter_upwards [progSlicePair_sub_ae (evalProg u) (evalProg v) hu hv (hw_ae u) (hw_ae v)
      (hc_ae u) (hc_ae v), progSlicePair_sub_ae (zf u) (zf v) du dv (hz_ae u) (hz_ae v)
      (hm_ae u u _ (hw_ae u)) (hm_ae v v _ (hw_ae v)), progSlicePair_sub_ae hu hv (zf u) (zf v)
      (hc_ae u) (hc_ae v) (hz_ae u) (hz_ae v), progSlicePair_sub_ae mu mv (zf u) (zf v)
      (hm_ae u _ (zf u) (hz_ae u)) (hm_ae v _ (zf v) (hz_ae v)) (hz_ae u) (hz_ae v),
    hint_ev u, hint_ev v] with ω hs₁ hs₂ hs₃ hs₄ hfu hfv
  have hibp := pathwise_expKernel_ibp (a := a) (b := b) hT hh hfu hfv
  have hzfT : zf u T ω = expTerminalDistortion a b u ω := expPathZ_eq_setIntegral ⟨hT, le_rfl⟩
  have hzgT : zf v T ω = expTerminalDistortion a b v ω := expPathZ_eq_setIntegral ⟨hT, le_rfl⟩
  dsimp only [expIbpRhs, hu, hv, du, dv, mu, mv, zf] at *
  rw [hs₁, hs₂, hs₃, hs₄, ← hzfT, ← hzgT]; linarith
/-- Integrability of `ω ↦ (h(Z^u_T(ω)) - h(Z^v_T(ω))) (Z^u_T(ω) - Z^v_T(ω))` under `P`. -/
theorem integrable_expTerminalDistortion_pairing (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (hT : 0 ≤ T) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (u v : ProgL2 ℱ P) : Integrable (fun ω ↦
      (h (expTerminalDistortion a b u ω) - h (expTerminalDistortion a b v ω)) *
        (expTerminalDistortion a b u ω - expTerminalDistortion a b v ω)) P :=
  (((((integrable_progSlicePair _ _).add (integrable_progSlicePair _ _)).const_mul a).sub
    ((integrable_progSlicePair _ _).const_mul b)).sub ((integrable_progSlicePair _ _).const_mul
      b)).congr (EventuallyEq.symm (ae_eq_expKernel_ibp_omega (a := a) (b := b) hT hh u v))
/-- Integration-by-parts identity for `⟪u - v, 𝐀(u) - 𝐀(v)⟫_ℝ` (`\label{eq:dynamics_Z_u}`). -/
theorem inner_nonlinearOp_expKernel_sub_eq (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (ha : a ≠ 0) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (u v : ProgL2 ℱ P) : let hG := isAdmissibleKernel_expKernel T a b
    let zu := distortionProcess ℱ P hG 0 u; let zv := distortionProcess ℱ P hG 0 v
    ⟪u - v, nonlinearOp ℱ P hG hh 0 u - nonlinearOp ℱ P hG hh 0 v⟫_ℝ =
      (1 / a) * (∫ ω, (h (expTerminalDistortion a b u ω) - h (expTerminalDistortion a b v ω)) *
          (expTerminalDistortion a b u ω - expTerminalDistortion a b v ω) ∂P) +
        (b / a) * ⟪compProgL2 ℱ P hh.hasLinearGrowth zu -
          compProgL2 ℱ P hh.hasLinearGrowth zv, zu - zv⟫_ℝ +
        (b / a) * ⟪mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) zu zu -
          mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) zv zv,
          zu - zv⟫_ℝ := by
  intro hG zu zv; have hzu_sub : zu - zv = volterraOp ℱ P hG (u - v) := by
    dsimp only [zu, zv]; rw [distortionProcess_def, distortionProcess_def, zero_add, zero_add,
      map_sub]
  have hop : ⟪u - v, nonlinearOp ℱ P hG hh 0 u - nonlinearOp ℱ P hG hh 0 v⟫_ℝ =
      ⟪u - v, expComp hh zu - expComp hh zv⟫_ℝ + ⟪zu - zv, expMul hh zu u - expMul hh zv v⟫_ℝ := by
    rw [nonlinearOp_def, nonlinearOp_def, show (expComp hh zu + volterraAdjoint ℱ P hG
        (expMul hh zu u)) - (expComp hh zv + volterraAdjoint ℱ P hG (expMul hh zv v)) =
      (expComp hh zu - expComp hh zv) + volterraAdjoint ℱ P hG (expMul hh zu u - expMul hh zv v)
      by rw [map_sub]; abel, inner_add_right, ← inner_volterraOp_eq_volterraAdjoint, hzu_sub]
  have hint_eq := integral_congr_ae (ae_eq_expKernel_ibp_omega (a := a) (b := b) hT hh u v)
  dsimp only [expIbpRhs, expDist] at hint_eq; rw [integral_ibp_lincomb
    (integrable_progSlicePair _ _) (integrable_progSlicePair _ _) (integrable_progSlicePair _ _)
    (integrable_progSlicePair _ _)] at hint_eq; dsimp only [progSlicePair] at hint_eq
  rw [← inner_progL2_eq, ← inner_progL2_eq, ← inner_progL2_eq, ← inner_progL2_eq] at hint_eq
  rw [hop]; dsimp only [zu, zv] at *; field_simp [ha]; linarith
private theorem monotone_mul_sub_nonneg {φ : ℝ → ℝ} (hφ : Monotone φ) (x y : ℝ) :
    0 ≤ (φ x - φ y) * (x - y) := (le_total y x).elim
  (fun hxy ↦ mul_nonneg (sub_nonneg.mpr (hφ hxy)) (sub_nonneg.mpr hxy))
  (fun hyx ↦ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hφ hyx)) (sub_nonpos.mpr hyx))
private theorem inner_sub_nonneg_of_monotone {φ : ℝ → ℝ} (hφ : Monotone φ)
    (w₁ w₂ z₁ z₂ : ProgL2 ℱ P)
    (hw₁ : (w₁ : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P] fun p ↦ φ ((z₁ : _ → ℝ) p))
    (hw₂ : (w₂ : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P] fun p ↦ φ ((z₂ : _ → ℝ) p)) :
    0 ≤ ⟪w₁ - w₂, z₁ - z₂⟫_ℝ := by
  rw [inner_progL2_ambMeasure]; refine integral_nonneg_of_ae ?_
  filter_upwards [progL2_sub_coe w₁ w₂, progL2_sub_coe z₁ z₂, hw₁, hw₂] with p hp1 hp2 h1 h2
  rw [hp1, hp2, h1, h2]; exact monotone_mul_sub_nonneg hφ _ _
/-- Monotonicity of `𝐀` for `expKernel a b` with `g = 0` (`\label{P:one_exponential_case}`). -/
theorem isMonotoneOp_expKernel (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 ≤ b) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (hh_mono : Monotone h) (hxh_mono : Monotone (fun x : ℝ ↦ x * deriv h x)) :
    IsMonotoneOp ℱ P (isAdmissibleKernel_expKernel T a b) hh 0 := by
  rw [isMonotoneOp_iff]; intro u v; rw [inner_nonlinearOp_expKernel_sub_eq ℱ P hT ha.ne' hh u v]
  let zu := expDist (ℱ := ℱ) (P := P) a b u; let zv := expDist (ℱ := ℱ) (P := P) a b v
  have ht1 : 0 ≤ (1 / a) * ∫ ω, (h (expTerminalDistortion a b u ω) -
      h (expTerminalDistortion a b v ω)) * (expTerminalDistortion a b u ω -
      expTerminalDistortion a b v ω) ∂P :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ monotone_mul_sub_nonneg hh_mono _ _)
  have ht2 := inner_sub_nonneg_of_monotone hh_mono (expComp hh zu) (expComp hh zv) zu zv
    (compProgL2_coeFn ℱ P hh.hasLinearGrowth zu) (compProgL2_coeFn ℱ P hh.hasLinearGrowth zv)
  have hcomm : ∀ z : ProgL2 ℱ P, (expMul hh z z : _ → ℝ) =ᵐ[ambMeasure T P]
      fun p ↦ (z : _ → ℝ) p * deriv h ((z : _ → ℝ) p) := fun z ↦
    (mulBoundedProgL2_coeFn ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z z).mono
      fun _ hp ↦ hp.trans (mul_comm _ _)
  exact add_nonneg (add_nonneg ht1 (mul_nonneg (div_nonneg hb ha.le) ht2)) (mul_nonneg
    (div_nonneg hb ha.le) (inner_sub_nonneg_of_monotone hxh_mono _ _ zu zv (hcomm zu) (hcomm zv)))
end ExponentialMonotonicity

section ArrowPrattRatio
/-- Arrow–Pratt risk ratio `-x h''(x) / h'(x)` (`\label{eq:arrow_pratt_ratio_condition}`). -/
noncomputable def arrowPrattRatio (h : ℝ → ℝ) (x : ℝ) : ℝ := -x * deriv (deriv h) x / deriv h x
/-- Pointwise evaluation of `arrowPrattRatio`. -/
@[simp] theorem arrowPrattRatio_apply (h : ℝ → ℝ) (x : ℝ) :
    arrowPrattRatio h x = -x * deriv (deriv h) x / deriv h x := by rfl
/-- Unapplied definitional unfolding of `arrowPrattRatio`. -/
theorem arrowPrattRatio_def (h : ℝ → ℝ) :
    arrowPrattRatio h = fun x ↦ -x * deriv (deriv h) x / deriv h x := by rfl
private theorem hasDerivAt_mul_deriv {h : ℝ → ℝ} {x : ℝ} (hd : DifferentiableAt ℝ (deriv h) x) :
    HasDerivAt (fun y : ℝ ↦ y * deriv h y) (deriv h x + x * deriv (deriv h) x) x :=
  (((hasDerivAt_id x).mul hd.hasDerivAt).congr_deriv (by simp)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
private theorem arrowPrattRatio_le_one_iff_deriv_nonneg {h : ℝ → ℝ} {x : ℝ}
    (hpos : 0 < deriv h x) : arrowPrattRatio h x ≤ 1 ↔ 0 ≤ deriv h x + x * deriv (deriv h) x := by
  rw [arrowPrattRatio_apply, div_le_iff₀ hpos]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private theorem monotone_mul_deriv_iff_of_continuous {h : ℝ → ℝ}
    (hf_cont : Continuous (fun x ↦ x * deriv h x)) {A : Set ℝ} (hA : A.Countable)
    (hd2 : ∀ x ∈ Aᶜ, DifferentiableAt ℝ (deriv h) x) (hpos : ∀ x ∈ Aᶜ, 0 < deriv h x) :
    Monotone (fun x : ℝ ↦ x * deriv h x) ↔ ∀ x ∈ Aᶜ, arrowPrattRatio h x ≤ 1 := by
  refine ⟨fun hf x hx ↦ ?_, fun hle ↦ ?_⟩
  · rw [arrowPrattRatio_le_one_iff_deriv_nonneg (hpos x hx),
      ← (hasDerivAt_mul_deriv (hd2 x hx)).deriv]; exact hf.deriv_nonneg
  · refine monotoneOn_univ.mp (Real.monotoneOn_of_upperRightDini_nonneg_off_countable
      convex_univ hf_cont.continuousOn hA fun x hx ↦ ?_)
    rw [(Real.hasDerivAt_iff_dini.mp (hasDerivAt_mul_deriv (hd2 x hx.2))).1]
    exact EReal.coe_nonneg.mpr
      ((arrowPrattRatio_le_one_iff_deriv_nonneg (hpos x hx.2)).mp (hle x hx.2))
private theorem continuousWithinAt_Ioi_mul_deriv {h : ℝ → ℝ} (hh : Differentiable ℝ h) {x₀ δ : ℝ}
    (hδ : 0 < δ) (hright : MonotoneOn (fun x ↦ x * deriv h x) (Set.Ioo x₀ (x₀ + δ))) :
    ContinuousWithinAt (fun x ↦ x * deriv h x) (Set.Ioi x₀) x₀ := by
  let f : ℝ → ℝ := fun x ↦ x * deriv h x; let G : ℝ → ℝ := fun x ↦ x * h x
  have hG : ∀ x : ℝ, HasDerivAt G (h x + f x) x := fun x ↦ (((hasDerivAt_id x).mul
    (hh x).hasDerivAt).congr_deriv (by simp [f])).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hex : ∀ {ε r : ℝ}, 0 < ε → 0 < r → ∃ c ∈ Set.Ioo x₀ (x₀ + r), |f c - f x₀| < ε := by
    intro ε r hε hr; obtain ⟨η₁, hη₁, hb₁⟩ := Metric.continuousAt_iff.mp
      hh.continuous.continuousAt (ε / 2) (half_pos hε)
    obtain ⟨η₂, hη₂, hb₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope.mp (hG x₀)) (ε / 2) (half_pos hε)
    let η := min r (min η₁ η₂); have hη : 0 < η := lt_min hr (lt_min hη₁ hη₂)
    obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope G (by linarith : x₀ < x₀ + η / 2)
      (fun x _ ↦ (hG x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hG x).differentiableAt.differentiableWithinAt)
    have hhc : |h c - h x₀| < ε / 2 := hb₁ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      linarith [hc.2, (min_le_right r (min η₁ η₂)).trans (min_le_left η₁ η₂)])
    have hdG : |h c + f c - (h x₀ + f x₀)| < ε / 2 := by
      rw [← (hG c).deriv, heq, ← slope_def_field]
      refine @hb₂ (x₀ + η / 2) (show x₀ + η / 2 ≠ x₀ by linarith) ?_
      rw [Real.dist_eq, show x₀ + η / 2 - x₀ = η / 2 by ring, abs_of_pos (half_pos hη)]
      linarith [(min_le_right r (min η₁ η₂)).trans (min_le_right η₁ η₂)]
    exact ⟨c, ⟨hc.1, by linarith [hc.2, min_le_left r (min η₁ η₂)]⟩, abs_lt.mpr
      ⟨by linarith [(abs_lt.mp hhc).2, (abs_lt.mp hdG).1],
        by linarith [(abs_lt.mp hhc).1, (abs_lt.mp hdG).2]⟩⟩
  have hge : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), f x₀ ≤ f x := fun x hx ↦ le_of_forall_pos_le_add
    fun ε hε ↦ by
      obtain ⟨c, hc, hfc⟩ := hex hε (sub_pos.mpr hx.1)
      linarith [hright ⟨hc.1, by linarith [hx.2, hc.2]⟩ hx (by linarith [hc.2]), (abs_lt.mp hfc).1]
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨c, hc, hfc⟩ := hex hε hδ; refine ⟨c - x₀, sub_pos.mpr hc.1, fun x hx hxd ↦ ?_⟩
  rw [Real.dist_eq] at hxd ⊢
  have hxin : x ∈ Set.Ioo x₀ (x₀ + δ) := ⟨hx, by linarith [(abs_lt.mp hxd).2, hc.2]⟩
  exact abs_lt.mpr ⟨by linarith [hge x hxin],
    by linarith [hright hxin hc (by linarith [(abs_lt.mp hxd).2]), (abs_lt.mp hfc).2]⟩
private theorem continuousAt_mul_deriv_of_punctured {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hleft : MonotoneOn (fun x ↦ x * deriv h x) (Set.Ioo (x₀ - δ) x₀))
    (hright : MonotoneOn (fun x ↦ x * deriv h x) (Set.Ioo x₀ (x₀ + δ))) :
    ContinuousAt (fun x ↦ x * deriv h x) x₀ := by
  rw [continuousAt_iff_continuous_left'_right']; refine ⟨?_,
    continuousWithinAt_Ioi_mul_deriv hh hδ hright⟩; let k : ℝ → ℝ := fun y ↦ -h (-y)
  have hk_hd : ∀ y : ℝ, HasDerivAt k (deriv h (-y)) y := fun y ↦
    (((hh (-y)).hasDerivAt.comp y (hasDerivAt_neg y)).neg.congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hk_m : MonotoneOn (fun y ↦ y * deriv k y) (Set.Ioo (-x₀) (-x₀ + δ)) := by
    intro y₁ hy₁ y₂ hy₂ hy; simp only [(hk_hd _).deriv]
    have hle := @hleft (-y₂) ⟨by linarith [hy₂.2], by linarith [hy₂.1]⟩ (-y₁)
      ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩ (by linarith); dsimp only at hle; linarith
  have hc := (continuousWithinAt_Ioi_mul_deriv (h := k) (fun y ↦ (hk_hd y).differentiableAt)
    hδ hk_m).neg.comp (continuous_neg.continuousWithinAt (s := Set.Iio x₀))
    (fun x hx ↦ neg_lt_neg (mem_Iio.mp hx))
  exact hc.congr (fun x _ ↦ by simp [(hk_hd (-x)).deriv]) (by simp [(hk_hd (-x₀)).deriv])
/-- Arrow–Pratt criterion off discrete `A ⊆ ℝ` (`\label{eq:arrow_pratt_ratio_condition}`). -/
theorem monotone_mul_deriv_iff_arrowPrattRatio_le_one {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (A : Set ℝ) [DiscreteTopology A] (hd2 : ∀ x ∈ Aᶜ, DifferentiableAt ℝ (deriv h) x)
    (hpos : ∀ x ∈ Aᶜ, 0 < deriv h x) :
    Monotone (fun x : ℝ ↦ x * deriv h x) ↔ ∀ x ∈ Aᶜ, arrowPrattRatio h x ≤ 1 := by
  have hA_cnt : A.Countable := Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  let f : ℝ → ℝ := fun x ↦ x * deriv h x; refine ⟨fun hf x hx ↦ ?_, fun hle ↦ ?_⟩
  · rw [arrowPrattRatio_le_one_iff_deriv_nonneg (hpos x hx),
      ← (hasDerivAt_mul_deriv (hd2 x hx)).deriv]; exact hf.deriv_nonneg
  · have hnonneg : ∀ x ∈ Aᶜ, 0 ≤ deriv h x + x * deriv (deriv h) x := fun x hx ↦
      (arrowPrattRatio_le_one_iff_deriv_nonneg (hpos x hx)).mp (hle x hx)
    have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x₀ ↦ by
      by_cases hx₀ : x₀ ∈ A
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({⟨x₀, hx₀⟩} : Set A))
          ⟨x₀, hx₀⟩ rfl
        have hdisj : ∀ y ∈ Metric.ball x₀ δ, y ≠ x₀ → y ∈ Aᶜ := fun y hy hne hyA ↦
          hne (congrArg Subtype.val (hball (show dist (⟨y, hyA⟩ : A) ⟨x₀, hx₀⟩ < δ from hy)))
        have hmono_on : ∀ a b : ℝ, Set.Ioo a b ⊆ Aᶜ → MonotoneOn f (Set.Ioo a b) := fun a b hs ↦ by
          have hd : ∀ y ∈ Set.Ioo a b, HasDerivAt f (deriv h y + y * deriv (deriv h) y) y :=
            fun y hy ↦ hasDerivAt_mul_deriv (hd2 y (hs hy))
          refine monotoneOn_of_deriv_nonneg (convex_Ioo a b)
            (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt) (fun y hy ↦
              (hd y (by rwa [interior_Ioo] at hy)).differentiableAt.differentiableWithinAt) ?_
          intro y hy; have hy' : y ∈ Set.Ioo a b := by rwa [interior_Ioo] at hy
          rw [(hd y hy').deriv]; exact hnonneg y (hs hy')
        exact continuousAt_mul_deriv_of_punctured hh hδ (hmono_on (x₀ - δ) x₀ fun y hy ↦
            hdisj y (by rw [Real.ball_eq_Ioo]; exact ⟨hy.1, by linarith [hy.2]⟩) hy.2.ne)
          (hmono_on x₀ (x₀ + δ) fun y hy ↦
            hdisj y (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1], hy.2⟩) hy.1.ne')
      · exact (hasDerivAt_mul_deriv (hd2 x₀ hx₀)).continuousAt
    exact (monotone_mul_deriv_iff_of_continuous hf_cont hA_cnt hd2 hpos).mpr hle
end ArrowPrattRatio

section ImpactSpecification
variable {x₀ c : ℝ}
/-- Linear-to-power price impact `h_{x₀, c}` (`\label{eq:impact_function_specification}`). -/
noncomputable def impactSpec (x₀ c x : ℝ) : ℝ := if |x| ≤ x₀ then x
  else Real.sign x * ((1 / c) * |x| * x₀ ^ (1 / c - 1) - (1 / c - 1) * x₀ ^ (1 / c)) ^ c
/-- Pointwise evaluation of `impactSpec`. -/
theorem impactSpec_apply (x₀ c x : ℝ) : impactSpec x₀ c x = if |x| ≤ x₀ then x else
    Real.sign x * ((1 / c) * |x| * x₀ ^ (1 / c - 1) - (1 / c - 1) * x₀ ^ (1 / c)) ^ c := by rfl
/-- Unapplied definitional unfolding of `impactSpec`. -/
theorem impactSpec_def (x₀ c : ℝ) : impactSpec x₀ c = fun x ↦ if |x| ≤ x₀ then x else
    Real.sign x * ((1 / c) * |x| * x₀ ^ (1 / c - 1) - (1 / c - 1) * x₀ ^ (1 / c)) ^ c := by rfl
/-- Oddness `h_{x₀, c}(-x) = -h_{x₀, c}(x)` (`\label{P:arrow_pratt_ratio_for_f_x_0_c}`). -/
@[simp] theorem impactSpec_neg (x₀ c x : ℝ) : impactSpec x₀ c (-x) = -impactSpec x₀ c x := by
  simp only [impactSpec_apply, abs_neg, Real.sign_neg, neg_mul]
  by_cases hx : |x| ≤ x₀ <;> simp [hx]
/-- Zero-at-origin evaluation `h_{x₀, c}(0) = 0`. -/
@[simp] theorem impactSpec_zero (x₀ c : ℝ) : impactSpec x₀ c 0 = 0 := by simp [impactSpec_apply]
/-- Sign-free branch representation of `impactSpec` for `0 ≤ x₀`. -/
theorem impactSpec_eq_ite_nonneg (hx₀ : 0 ≤ x₀) (c x : ℝ) :
    impactSpec x₀ c x = if |x| ≤ x₀ then x else (if 0 ≤ x then 1 else -1) *
      ((1 / c) * |x| * x₀ ^ (1 / c - 1) - (1 / c - 1) * x₀ ^ (1 / c)) ^ c := by
  rw [impactSpec_apply]; split_ifs with hle hnonneg <;> try rfl
  · rw [Real.sign_of_pos (lt_of_le_of_ne hnonneg fun h0 ↦ hle (by simp [← h0, hx₀]))]
  · rw [Real.sign_of_neg (lt_of_not_ge hnonneg)]
private noncomputable abbrev impactBase (x₀ c u : ℝ) : ℝ :=
  (1 / c) * u * x₀ ^ (1 / c - 1) - (1 / c - 1) * x₀ ^ (1 / c)
private theorem rpow_one_div_sub_one_mul_self (hx₀ : 0 < x₀) (c : ℝ) :
    x₀ ^ (1 / c - 1) * x₀ = x₀ ^ (1 / c) := by
  simpa only [sub_add_cancel, Real.rpow_one] using (Real.rpow_add hx₀ (1 / c - 1) 1).symm
private theorem impactBase_eq_factored (hx₀ : 0 < x₀) (c u : ℝ) :
    impactBase x₀ c u = x₀ ^ (1 / c - 1) * ((1 / c) * (u - x₀) + x₀) := by
  dsimp only [impactBase]; rw [← rpow_one_div_sub_one_mul_self hx₀ c]; ring
private theorem impactBase_self (hx₀ : 0 < x₀) (c : ℝ) : impactBase x₀ c x₀ = x₀ ^ (1 / c) := by
  rw [impactBase_eq_factored hx₀, sub_self, mul_zero, zero_add, rpow_one_div_sub_one_mul_self hx₀]
private theorem impactBase_pos {u : ℝ} (hx₀ : 0 < x₀) (hc : 0 < c) (hu : (1 - c) * x₀ < u) :
    0 < impactBase x₀ c u := by
  rw [impactBase_eq_factored hx₀]; refine mul_pos (Real.rpow_pos_of_pos hx₀ _) ?_
  have hsim : c * ((1 / c) * (u - x₀) + x₀) = u - (1 - c) * x₀ := by field_simp [hc.ne']; ring
  exact pos_of_mul_pos_right (by linarith) hc.le
private theorem hasDerivAt_impactBase {u : ℝ} :
    HasDerivAt (impactBase x₀ c) ((1 / c) * x₀ ^ (1 / c - 1)) u := by
  simpa only [sub_zero, id_eq, mul_one, one_mul] using (((hasDerivAt_id u).const_mul
    (1 / c)).mul_const (x₀ ^ (1 / c - 1))).sub_const ((1 / c - 1) * x₀ ^ (1 / c))
private theorem hasDerivAt_impactBase_rpow {u : ℝ} (hx₀ : 0 < x₀) (hc : 0 < c)
    (hu : (1 - c) * x₀ < u) : HasDerivAt (fun v ↦ (impactBase x₀ c v) ^ c)
      (x₀ ^ (1 / c - 1) * (impactBase x₀ c u) ^ (c - 1)) u := by
  refine ((Real.hasDerivAt_rpow_const (p := c) (Or.inl (impactBase_pos hx₀ hc hu).ne')).comp u
    hasDerivAt_impactBase).congr_deriv ?_; have hc_ne : c ≠ 0 := hc.ne'; field_simp [hc_ne]
private theorem impactBase_rpow_self (hx₀ : 0 < x₀) (hc : c ≠ 0) :
    (impactBase x₀ c x₀) ^ c = x₀ := by
  rw [impactBase_self hx₀, ← Real.rpow_mul hx₀.le, one_div_mul_cancel hc, Real.rpow_one]
private theorem deriv_outer_at_self (hx₀ : 0 < x₀) (hc : c ≠ 0) :
    x₀ ^ (1 / c - 1) * (impactBase x₀ c x₀) ^ (c - 1) = 1 := by
  rw [impactBase_self hx₀, ← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀,
    show 1 / c - 1 + 1 / c * (c - 1) = 0 by field_simp [hc]; ring, Real.rpow_zero]
private theorem impactSpec_of_ge {z : ℝ} (hx₀ : 0 < x₀) (hc : c ≠ 0) (hz : x₀ ≤ z) :
    impactSpec x₀ c z = (impactBase x₀ c z) ^ c := by
  rcases eq_or_lt_of_le hz with rfl | hgt
  · rw [impactSpec_apply, abs_of_pos hx₀, impactBase_rpow_self hx₀ hc]; simp
  · have hz_pos : 0 < z := hx₀.trans hgt; rw [impactSpec_apply, abs_of_pos hz_pos,
      Real.sign_of_pos hz_pos, one_mul, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
private theorem hasDerivAt_impactSpec_aux (hx₀ : 0 < x₀) (hc : 0 < c) (x : ℝ) :
    HasDerivAt (impactSpec x₀ c)
      (if |x| ≤ x₀ then 1 else x₀ ^ (1 / c - 1) * (impactBase x₀ c |x|) ^ (c - 1)) x := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → HasDerivAt (impactSpec x₀ c)
      (if |y| ≤ x₀ then 1 else x₀ ^ (1 / c - 1) * (impactBase x₀ c |y|) ^ (c - 1)) y := by
    intro y hy; rcases lt_trichotomy y x₀ with hlt | hy_eq | hgt
    · simp only [show |y| ≤ x₀ by rw [abs_of_nonneg hy]; exact hlt.le, ↓reduceIte]
      refine (hasDerivAt_id y).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith : -x₀ < y) hlt] with z hz
      simp [impactSpec_apply, abs_le.mpr ⟨hz.1.le, hz.2.le⟩]
    · subst y; simp only [abs_of_pos hx₀, le_rfl, ↓reduceIte]
      have hleft : HasDerivWithinAt (impactSpec x₀ c) 1 (Set.Iic x₀) x₀ := by
        refine (hasDerivWithinAt_id x₀ (Set.Iic x₀)).congr_of_eventuallyEq ?_
          (by rw [impactSpec_apply, abs_of_pos hx₀]; simp)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -x₀ < x₀)),
          self_mem_nhdsWithin] with z hz1 hz2
        simp [impactSpec_apply, abs_le.mpr ⟨(mem_Ioi.mp hz1).le, mem_Iic.mp hz2⟩]
      have hd_out : HasDerivAt (fun v ↦ (impactBase x₀ c v) ^ c) 1 x₀ := by
        simpa only [deriv_outer_at_self hx₀ hc.ne'] using
          hasDerivAt_impactBase_rpow hx₀ hc (by nlinarith : (1 - c) * x₀ < x₀)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x₀)]; exact hleft.union
        (hd_out.hasDerivWithinAt.congr (fun z hz ↦ impactSpec_of_ge hx₀ hc.ne' (mem_Ici.mp hz))
          (impactSpec_of_ge hx₀ hc.ne' le_rfl))
    · rw [abs_of_pos (hx₀.trans hgt), ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
      refine (hasDerivAt_impactBase_rpow hx₀ hc (by nlinarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      exact impactSpec_of_ge hx₀ hc.ne' (mem_Ioi.mp hz).le
  rcases le_or_gt 0 x with hx | hx
  · exact hnonneg x hx
  · have hd_neg := hnonneg (-x) (by linarith); simp only [abs_neg] at hd_neg
    exact (((hd_neg.comp x (hasDerivAt_neg x)).neg).congr_deriv
      (by rw [mul_neg_one, neg_neg])).congr_of_eventuallyEq (.of_forall fun y ↦ by
        change impactSpec x₀ c y = -impactSpec x₀ c (-y); rw [impactSpec_neg, neg_neg])
/-- First derivative of `impactSpec` (`\label{eq:impact_function_specification_derivative}`). -/
theorem deriv_impactSpec (hx₀ : 0 < x₀) (hc : 0 < c) (x : ℝ) :
    deriv (impactSpec x₀ c) x = if |x| ≤ x₀ then 1 else x₀ ^ (1 / c - 1) *
      ((1 / c) * |x| * x₀ ^ (1 / c - 1) - (1 / c - 1) * x₀ ^ (1 / c)) ^ (c - 1) :=
  (hasDerivAt_impactSpec_aux hx₀ hc x).deriv
/-- Global differentiability of `impactSpec x₀ c` on `ℝ` for `0 < x₀` and `0 < c`. -/
theorem differentiable_impactSpec (hx₀ : 0 < x₀) (hc : 0 < c) :
    Differentiable ℝ (impactSpec x₀ c) :=
  fun x ↦ (hasDerivAt_impactSpec_aux hx₀ hc x).differentiableAt
private theorem deriv_impactSpec_eq_max (hx₀ : 0 < x₀) (hc : 0 < c) (x : ℝ) :
    deriv (impactSpec x₀ c) x = x₀ ^ (1 / c - 1) * (impactBase x₀ c (max |x| x₀)) ^ (c - 1) := by
  rw [deriv_impactSpec hx₀ hc x]; split_ifs with hle
  · rw [max_eq_right hle, deriv_outer_at_self hx₀ hc.ne']
  · rw [max_eq_left (le_of_not_ge hle)]
private theorem impactBase_max_pos (hx₀ : 0 < x₀) (hc : 0 < c) (u : ℝ) :
    0 < impactBase x₀ c (max u x₀) :=
  impactBase_pos hx₀ hc (lt_of_lt_of_le (by nlinarith) (le_max_right u x₀))
private theorem impactBase_mono_of_pos (hx₀ : 0 < x₀) (hc : 0 < c) {u v : ℝ} (huv : u ≤ v) :
    impactBase x₀ c u ≤ impactBase x₀ c v := by
  rw [impactBase_eq_factored hx₀, impactBase_eq_factored hx₀]; exact mul_le_mul_of_nonneg_left
    (by nlinarith [show 0 ≤ 1 / c by positivity]) (Real.rpow_pos_of_pos hx₀ _).le
/-- Continuity of `deriv (impactSpec x₀ c)` on `ℝ` for `0 < x₀` and `0 < c`. -/
theorem continuous_deriv_impactSpec (hx₀ : 0 < x₀) (hc : 0 < c) :
    Continuous (deriv (impactSpec x₀ c)) := by
  simp only [funext (deriv_impactSpec_eq_max hx₀ hc)]
  have hcb : Continuous (fun x : ℝ ↦ impactBase x₀ c (max |x| x₀)) := by fun_prop
  exact continuous_const.mul (hcb.rpow_const fun x ↦ Or.inl (impactBase_max_pos hx₀ hc |x|).ne')
/-- Strict positivity `0 < deriv (impactSpec x₀ c) x` at every `x : ℝ` for `0 < x₀` and `0 < c`. -/
theorem deriv_impactSpec_pos (hx₀ : 0 < x₀) (hc : 0 < c) (x : ℝ) :
    0 < deriv (impactSpec x₀ c) x := by
  rw [deriv_impactSpec_eq_max hx₀ hc x]
  exact mul_pos (Real.rpow_pos_of_pos hx₀ _) (Real.rpow_pos_of_pos (impactBase_max_pos hx₀ hc _) _)
/-- Upper bound `deriv (impactSpec x₀ c) x ≤ 1` (`\label{P:arrow_pratt_ratio_for_f_x_0_c}`). -/
theorem deriv_impactSpec_le_one (hx₀ : 0 < x₀) (hc : c ∈ Set.Ioc (0 : ℝ) 1) (x : ℝ) :
    deriv (impactSpec x₀ c) x ≤ 1 := by
  rw [deriv_impactSpec_eq_max hx₀ hc.1 x]
  have h0 : 0 < impactBase x₀ c x₀ := by rw [impactBase_self hx₀]; positivity
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h0
    (impactBase_mono_of_pos hx₀ hc.1 (le_max_right |x| x₀)) (sub_nonpos.mpr hc.2))
    (Real.rpow_pos_of_pos hx₀ _).le).trans_eq (deriv_outer_at_self hx₀ hc.1.ne')
/-- Bounded derivative of `impactSpec x₀ c` (`\label{P:arrow_pratt_ratio_for_f_x_0_c}`). -/
theorem hasBoundedDeriv_impactSpec (hx₀ : 0 < x₀) (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    HasBoundedDeriv (impactSpec x₀ c) := by
  rw [hasBoundedDeriv_iff]; refine ⟨differentiable_impactSpec hx₀ hc.1, 1, ?_⟩; rintro _ ⟨x, rfl⟩
  dsimp only; rw [abs_of_pos (deriv_impactSpec_pos hx₀ hc.1 x)]
  exact deriv_impactSpec_le_one hx₀ hc x
/-- Monotonicity of `impactSpec x₀ c` on `ℝ` for `0 < x₀` and `0 < c`. -/
theorem monotone_impactSpec (hx₀ : 0 < x₀) (hc : 0 < c) :
    Monotone (impactSpec x₀ c) := (strictMono_of_deriv_pos (deriv_impactSpec_pos hx₀ hc)).monotone
private theorem antitoneOn_deriv_impactSpec_Ici (hx₀ : 0 < x₀) (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    AntitoneOn (deriv (impactSpec x₀ c)) (Set.Ici 0) := by
  intro x hx y hy hxy; rw [deriv_impactSpec_eq_max hx₀ hc.1 x, deriv_impactSpec_eq_max hx₀ hc.1 y,
    abs_of_nonneg (mem_Ici.mp hx), abs_of_nonneg (mem_Ici.mp hy)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (impactBase_max_pos hx₀ hc.1 x)
    (impactBase_mono_of_pos hx₀ hc.1 (max_le_max_right x₀ hxy)) (sub_nonpos.mpr hc.2))
    (Real.rpow_pos_of_pos hx₀ _).le
/-- Concavity of `impactSpec x₀ c` on `[0, ∞)` (`\label{P:arrow_pratt_ratio_for_f_x_0_c}`). -/
theorem concaveOn_impactSpec_Ici (hx₀ : 0 < x₀) (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Ici 0) (impactSpec x₀ c) :=
  (antitoneOn_deriv_impactSpec_Ici hx₀ hc |>.mono interior_subset).concaveOn_of_deriv
    (convex_Ici 0) (differentiable_impactSpec hx₀ hc.1).continuous.continuousOn
    (differentiable_impactSpec hx₀ hc.1).differentiableOn
private theorem hasDerivAt_deriv_impactSpec_aux (hx₀ : 0 < x₀) (hc : 0 < c) {x : ℝ}
    (hx : |x| ≠ x₀) : HasDerivAt (deriv (impactSpec x₀ c)) (if |x| < x₀ then 0 else
      ((c - 1) / c) * x₀ ^ (2 * (1 / c - 1)) * (impactBase x₀ c |x|) ^ (c - 2) *
        Real.sign x) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp only [hlt, ↓reduceIte]; refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2] with y hy
    rw [deriv_impactSpec hx₀ hc y,
      ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) h]
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    have hpos_case : ∀ y : ℝ, x₀ < y → HasDerivAt (deriv (impactSpec x₀ c))
        (((c - 1) / c) * x₀ ^ (2 * (1 / c - 1)) * (impactBase x₀ c y) ^ (c - 2)) y := fun y hy ↦ by
      have hb_pos := impactBase_pos hx₀ hc (show (1 - c) * x₀ < y by nlinarith)
      refine ((((Real.hasDerivAt_rpow_const (p := c - 1) (Or.inl hb_pos.ne')).comp y
        hasDerivAt_impactBase).const_mul (x₀ ^ (1 / c - 1))).congr_deriv (by
          rw [show c - 1 - 1 = c - 2 by ring, div_eq_mul_one_div (c - 1) c,
            show x₀ ^ (2 * (1 / c - 1)) = x₀ ^ (1 / c - 1) * x₀ ^ (1 / c - 1) by
              rw [← Real.rpow_add hx₀, two_mul]]; ring)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hy] with z hz
      rw [deriv_impactSpec hx₀ hc z, abs_of_pos (hx₀.trans hz),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)]; rfl
    rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp only [abs_zero] at hgt; linarith) with
      hneg | hpos
    · rw [abs_of_neg hneg, Real.sign_of_neg hneg]
      exact ((hpos_case (-x) (by rw [abs_of_neg hneg] at hgt; linarith)).comp x
        (hasDerivAt_neg x)).congr_of_eventuallyEq (.of_forall fun y ↦ by
          change deriv (impactSpec x₀ c) y = deriv (impactSpec x₀ c) (-y)
          simp [deriv_impactSpec hx₀ hc, abs_neg])
    · rw [abs_of_pos hpos, Real.sign_of_pos hpos, mul_one]
      exact hpos_case x (by rwa [abs_of_pos hpos] at hgt)
/-- Second derivative (`\label{eq:impact_function_specification_second_derivative}`). -/
theorem deriv_deriv_impactSpec (hx₀ : 0 < x₀) (hc : 0 < c) {x : ℝ} (hx : |x| ≠ x₀) :
    deriv (deriv (impactSpec x₀ c)) x = if |x| < x₀ then 0 else ((c - 1) / c) *
      x₀ ^ (2 * (1 / c - 1)) * ((1 / c) * |x| * x₀ ^ (1 / c - 1) - (1 / c - 1) * x₀ ^ (1 / c)) ^
        (c - 2) * Real.sign x := (hasDerivAt_deriv_impactSpec_aux hx₀ hc hx).deriv
/-- Closed-form Arrow–Pratt ratio of `impactSpec` (`\label{P:arrow_pratt_ratio_for_f_x_0_c}`). -/
theorem arrowPrattRatio_impactSpec (hx₀ : 0 < x₀) (hc : 0 < c) {x : ℝ} (hx : |x| ≠ x₀) :
    arrowPrattRatio (impactSpec x₀ c) x =
      if |x| < x₀ then 0 else (1 - c) * |x| / (|x| - (1 - c) * x₀) := by
  rw [arrowPrattRatio_apply, deriv_deriv_impactSpec hx₀ hc hx, deriv_impactSpec hx₀ hc x]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp [hlt, hlt.le]
  · simp only [not_lt.mpr hgt.le, not_le.mpr hgt, ↓reduceIte]
    have hsign_mul : x * Real.sign x = |x| := by
      rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp only [abs_zero] at hgt; linarith) with
        hn | hp
      · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
      · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]
    let B := impactBase x₀ c |x|; have hB_pos : 0 < B := impactBase_pos hx₀ hc (by nlinarith)
    have hB_pow : B ^ (c - 1) = B ^ (c - 2) * B := by
      simpa only [show c - 2 + 1 = c - 1 by ring, Real.rpow_one] using
        Real.rpow_add hB_pos (c - 2) 1
    have hcB : c * B = x₀ ^ (1 / c - 1) * (|x| - (1 - c) * x₀) := by
      dsimp only [B]; rw [impactBase_eq_factored hx₀]; field_simp [hc.ne']; ring
    have hc_ne : c ≠ 0 := hc.ne'; rw [show x₀ ^ (2 * (1 / c - 1)) =
      x₀ ^ (1 / c - 1) * x₀ ^ (1 / c - 1) by rw [← Real.rpow_add hx₀, two_mul], hB_pow,
      div_eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos hx₀ _).ne'
        (mul_ne_zero (Real.rpow_pos_of_pos hB_pos _).ne' hB_pos.ne')) (by nlinarith)]
    calc -x * ((c - 1) / c * (x₀ ^ (1 / c - 1) * x₀ ^ (1 / c - 1)) * B ^ (c - 2) * x.sign) *
          (|x| - (1 - c) * x₀)
      _ = (1 - c) / c * (x * x.sign) * x₀ ^ (1 / c - 1) * B ^ (c - 2) *
          (x₀ ^ (1 / c - 1) * (|x| - (1 - c) * x₀)) := by field_simp [hc_ne]; ring
      _ = (1 - c) * |x| * (x₀ ^ (1 / c - 1) * (B ^ (c - 2) * B)) := by
          rw [hsign_mul, ← hcB]; field_simp [hc_ne]
/-- Arrow–Pratt threshold for `impactSpec` (`\label{eq:arrow_pratt_ratio_condition_satisfied}`). -/
theorem arrowPrattRatio_impactSpec_le_one_iff (hx₀ : 0 < x₀) (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ x : ℝ, |x| ≠ x₀ → arrowPrattRatio (impactSpec x₀ c) x ≤ 1) ↔ 1 / 2 ≤ c := by
  refine ⟨fun hall ↦ ?_, fun hge x hx ↦ ?_⟩
  · by_contra hlt; rw [not_le] at hlt; let x := x₀ / (2 * c); have hc_pos : 0 < c := hc.1
    have hx_gt : x₀ < x := by dsimp only [x]; rw [lt_div_iff₀ (by positivity)]; nlinarith
    have hx_abs : |x| = x := abs_of_pos (hx₀.trans hx_gt)
    have hle := hall x (by rw [hx_abs]; exact hx_gt.ne')
    rw [arrowPrattRatio_impactSpec hx₀ hc_pos (by rw [hx_abs]; exact hx_gt.ne'), hx_abs,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_gt.le),
      div_le_one (by nlinarith : 0 < x - (1 - c) * x₀)] at hle
    have hcx : c * x = x₀ / 2 := (by dsimp only [x]; field_simp [hc_pos.ne']); nlinarith
  · rw [arrowPrattRatio_impactSpec hx₀ hc.1 hx]; split_ifs with hlt
    · exact zero_le_one
    · have hgt : x₀ < |x| := lt_of_le_of_ne (not_lt.mp hlt) hx.symm
      rw [div_le_one (by nlinarith [hc.1] : 0 < |x| - (1 - c) * x₀)]; nlinarith [hc.1]
/-- Main `impactSpec` properties (`\label{P:arrow_pratt_ratio_for_f_x_0_c}`). -/
theorem impactSpec_odd_concaveOn_hasBoundedDeriv_and_arrowPrattRatio (hx₀ : 0 < x₀)
    (hc : c ∈ Set.Ioc (0 : ℝ) 1) : Function.Odd (impactSpec x₀ c) ∧
      ConcaveOn ℝ (Set.Ici 0) (impactSpec x₀ c) ∧ HasBoundedDeriv (impactSpec x₀ c) ∧
      ((∀ x : ℝ, |x| ≠ x₀ → arrowPrattRatio (impactSpec x₀ c) x ≤ 1) ↔ 1 / 2 ≤ c) :=
  ⟨impactSpec_neg x₀ c, concaveOn_impactSpec_Ici hx₀ hc, hasBoundedDeriv_impactSpec hx₀ hc,
    arrowPrattRatio_impactSpec_le_one_iff hx₀ hc⟩
/-- Monotonicity of `x ↦ x h'_{x₀, c}(x)` (`\label{eq:arrow_pratt_ratio_condition_satisfied}`). -/
theorem monotone_mul_deriv_impactSpec_iff (hx₀ : 0 < x₀) (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    Monotone (fun x : ℝ ↦ x * deriv (impactSpec x₀ c) x) ↔ 1 / 2 ≤ c := by
  let A : Set ℝ := {-x₀, x₀}; have hA : A.Countable := (Set.countable_singleton x₀).insert (-x₀)
  have hmem : ∀ x : ℝ, x ∈ Aᶜ ↔ |x| ≠ x₀ := fun x ↦ by
    simp only [A, mem_compl_iff, mem_insert_iff, mem_singleton_iff, ne_eq, abs_eq hx₀.le]; tauto
  rw [monotone_mul_deriv_iff_of_continuous
      (continuous_id.mul (continuous_deriv_impactSpec hx₀ hc.1)) hA
      (fun x hx ↦ (hasDerivAt_deriv_impactSpec_aux hx₀ hc.1 ((hmem x).mp hx)).differentiableAt)
      (fun x _ ↦ deriv_impactSpec_pos hx₀ hc.1 x), ← arrowPrattRatio_impactSpec_le_one_iff hx₀ hc]
  exact ⟨fun h x hx ↦ h x ((hmem x).mpr hx), fun h x hx ↦ h x ((hmem x).mp hx)⟩
/-- Monotonicity of `𝐀` for `expKernel a b` and `impactSpec x₀ c` when `c ∈ [1 / 2, 1]`
(`\label{P:one_exponential_case}`, `\label{R:limit_behaviors_impact_function}`). -/
theorem isMonotoneOp_expKernel_impactSpec {Ω : Type*} {mΩ : MeasurableSpace Ω} {T a b : ℝ}
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 ≤ b) (hx₀ : 0 < x₀) (hc : c ∈ Set.Icc (1 / 2 : ℝ) 1) :
    IsMonotoneOp ℱ P (isAdmissibleKernel_expKernel T a b)
      (hasBoundedDeriv_impactSpec hx₀ ⟨by linarith [hc.1], hc.2⟩) 0 := by
  have hc_ioc : c ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
  exact isMonotoneOp_expKernel ℱ P hT ha hb (hasBoundedDeriv_impactSpec hx₀ hc_ioc)
    (monotone_impactSpec hx₀ hc_ioc.1) ((monotone_mul_deriv_impactSpec_iff hx₀ hc_ioc).mpr hc.1)
/-- Strict sublinear growth of `impactSpec x₀ c` (`\label{def:admissible_impact_function}`). -/
theorem hasStrictSublinearGrowth_impactSpec (hx₀ : 0 < x₀) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    HasStrictSublinearGrowth (impactSpec x₀ c) := by
  rw [hasStrictSublinearGrowth_iff]; let K : ℝ := ((1 / c) * x₀ ^ (1 / c - 1)) ^ c
  refine ⟨c, hc, max x₀ K, lt_max_of_lt_left hx₀, fun x ↦ ?_⟩
  have hpow_nn : 0 ≤ |x| ^ c := Real.rpow_nonneg (abs_nonneg x) c
  rw [impactSpec_apply]; split_ifs with hle
  · exact hle.trans ((le_max_left x₀ K).trans
      (le_mul_of_one_le_right (le_max_of_le_left hx₀.le) (by linarith)))
  · have hx_ne : x ≠ 0 := fun h0 ↦ hle (by simp [h0, hx₀.le])
    have hsign_abs : |Real.sign x| = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero x hx_ne with hs | hs <;> simp [hs]
    have hb_pos := impactBase_pos hx₀ hc.1 (lt_of_lt_of_le (by nlinarith [hc.1]) (le_of_not_ge hle))
    have hsub_pos := mul_pos (by linarith [(one_lt_div hc.1).mpr hc.2] : 0 < 1 / c - 1)
      (Real.rpow_pos_of_pos hx₀ (1 / c))
    have hrpow_le : (impactBase x₀ c |x|) ^ c ≤ K * |x| ^ c :=
      (Real.rpow_le_rpow hb_pos.le (by dsimp only [impactBase]; linarith) hc.1.le).trans_eq
        (Real.mul_rpow (mul_pos (by positivity [hc.1]) (Real.rpow_pos_of_pos hx₀ _)).le
          (abs_nonneg x))
    rw [abs_mul, hsign_abs, one_mul, abs_of_pos (Real.rpow_pos_of_pos hb_pos c)]
    exact hrpow_le.trans ((mul_le_mul_of_nonneg_right (le_max_right x₀ K) hpow_nn).trans
      (mul_le_mul_of_nonneg_left (by linarith) (le_max_of_le_left hx₀.le)))
/-- Admissibility of `impactSpec x₀ c` (`\label{def:admissible_impact_function}`). -/
theorem isAdmissibleImpact_impactSpec (hx₀ : 0 < x₀) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    IsAdmissibleImpact (impactSpec x₀ c) :=
  (isAdmissibleImpact_iff _).mpr ⟨hasBoundedDeriv_impactSpec hx₀ ⟨hc.1, hc.2.le⟩,
    hasStrictSublinearGrowth_impactSpec hx₀ hc⟩
/-- Linear limit `h_{x₀, 1} = id` (`\label{R:limit_behaviors_impact_function}`). -/
theorem impactSpec_one (hx₀ : 0 < x₀) : impactSpec x₀ 1 = id := by
  ext x; rw [impactSpec_apply, id_eq]; split_ifs with hle <;> try rfl
  simp only [div_one, sub_self, Real.rpow_zero, mul_one, zero_mul, sub_zero, Real.rpow_one]
  rcases lt_or_gt_of_ne (show x ≠ 0 from fun h0 ↦ hle (by simp [h0, hx₀.le])) with hn | hp
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · rw [Real.sign_of_pos hp, abs_of_pos hp]; ring
/-- Square-root specialization `h_{x₀, 1 / 2}` (`\label{R:limit_behaviors_impact_function}`). -/
theorem impactSpec_one_half (hx₀ : 0 < x₀) (x : ℝ) : impactSpec x₀ (1 / 2) x =
    if |x| ≤ x₀ then x else Real.sign x * Real.sqrt (2 * |x| * x₀ - x₀ ^ 2) := by
  rw [impactSpec_apply]; split_ifs with hle <;> try rfl
  rw [Real.sqrt_eq_rpow]; congr 2; rw [one_div_one_div, show (2 : ℝ) - 1 = 1 by ring,
    show (2 : ℝ) = 1 + 1 by ring, Real.rpow_add hx₀ 1 1, Real.rpow_one]; ring
/-- Explicit derivative of `h_{x₀, 1 / 2}` (`\label{R:limit_behaviors_impact_function}`). -/
theorem deriv_impactSpec_one_half (hx₀ : 0 < x₀) (x : ℝ) : deriv (impactSpec x₀ (1 / 2)) x =
    if |x| ≤ x₀ then 1 else x₀ / Real.sqrt (2 * |x| * x₀ - x₀ ^ 2) := by
  rw [deriv_impactSpec hx₀ (by norm_num : (0 : ℝ) < 1 / 2) x]; split_ifs with hle <;> try rfl
  have hrad_pos : 0 < 2 * |x| * x₀ - x₀ ^ 2 := by nlinarith [lt_of_not_ge hle]
  rw [one_div_one_div, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, Real.rpow_two, one_mul,
    show (1 / 2 : ℝ) - 1 = -(1 / (2 : ℝ)) by ring, Real.rpow_neg hrad_pos.le,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]
end ImpactSpecification
end Papers.arxiv_2503_04323
