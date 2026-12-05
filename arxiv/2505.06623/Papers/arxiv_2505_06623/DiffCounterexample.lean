module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ouattara Kouma, Gossrin Jean-Marc
   Bomisso, Bérenger Akon Kpata, Kidjégbo Augustin Touré, "Analysis of the weak formulation
   of a coupled nonlinear parabolic system modeling a heat exchanger", arXiv:2505.06623,
   https://arxiv.org/abs/2505.06623. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06623.GainOfRegularity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Counterexamples to $H^2(0,1)$ regularity under non-$C^1$ differentiable diffusion

Section 1 of Kouma et al. (`kouma_projet2.tex`, line 157) assumes that the diffusion coefficients
$E_\alpha$ are continuous, everywhere differentiable, strictly positive, and bounded on $[0,1]$,
while Theorem 5.1 (`kouma_projet2.tex`, lines 680–696) claims $L^2(0,T;(H^2(0,1))^4)$ spatial
regularity under those assumptions without requiring $E_\alpha'$ to be continuous or bounded on
$[0,1]$.

This file constructs the explicit oscillatory diffusion coefficient
$$
  E_f(x) = 2 + x \sqrt{x}\,\sin(x^{-1}) \qquad (E_f(0) = 2),
$$
bundles it into an admissible `HeatExchangerCoeff` instance `diffCounterexampleCoeff` satisfying
all Section 1 hypotheses, and proves both stationary (`elliptic_regularity_H2_counterexample`) and
parabolic (`gain_of_regularity_counterexample`) counterexamples refuting $H^2(0,1)$ spatial
regularity when $E_f \notin C^1([0,1])$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal Distributions ContDiff Topology

namespace Papers.arxiv_2505_06623

/-- Oscillatory diffusion coefficient $E_f(x) = 2 + x \sqrt{x} \sin(x^{-1})$ (`E_f(0) = 2`), which
is continuous, everywhere differentiable, strictly positive, and bounded on $[0,1]$, yet has
unbounded derivative with $\int_0^1 |E_f'(x)|^2\,dx = \infty$. -/
def efCounterexample (x : ℝ) : ℝ :=
  2 + x * Real.sqrt x * Real.sin x⁻¹

theorem efCounterexample_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 ≤ efCounterexample x ∧ efCounterexample x ≤ 3 := by
  have hsqrt_le : Real.sqrt x ≤ 1 := Real.sqrt_le_one.2 hx.2
  have hprod_le : x * Real.sqrt x ≤ 1 := by
    nlinarith [hx.1, hx.2, Real.sqrt_nonneg x, hsqrt_le]
  have hprod_nn : 0 ≤ x * Real.sqrt x := mul_nonneg hx.1 (Real.sqrt_nonneg x)
  have habs : |x * Real.sqrt x * Real.sin x⁻¹| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hprod_nn]
    calc (x * Real.sqrt x) * |Real.sin x⁻¹|
        ≤ 1 * 1 := mul_le_mul hprod_le (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hbounds := abs_le.1 habs
  dsimp [efCounterexample]
  exact ⟨by linarith, by linarith⟩

theorem efCounterexample_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < efCounterexample x :=
  lt_of_lt_of_le zero_lt_one (efCounterexample_bounds hx).1

/-- Derivative of `efCounterexample` on $(0, \infty)$. -/
def efDeriv (x : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.sqrt x * Real.sin x⁻¹ - (Real.sqrt x)⁻¹ * Real.cos x⁻¹

theorem hasDerivAt_efCounterexample_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt efCounterexample (efDeriv x) x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hs_ne : Real.sqrt x ≠ 0 := hs_pos.ne'
  have hx_ne : x ≠ 0 := hx.ne'
  have hd_xsqrt : HasDerivAt (fun y : ℝ => y * Real.sqrt y) ((3 / 2 : ℝ) * Real.sqrt x) x := by
    have h1 := (hasDerivAt_id' (x := x)).mul (Real.hasDerivAt_sqrt hx_ne)
    refine h1.congr_deriv ?_
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    calc 1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x))
        = Real.sqrt x + Real.sqrt x ^ 2 / (2 * Real.sqrt x) := by rw [hsq]; ring
      _ = (3 / 2 : ℝ) * Real.sqrt x := by field_simp [hs_ne]; ring
  have hd_sin : HasDerivAt (fun y : ℝ => Real.sin y⁻¹) (Real.cos x⁻¹ * -(x ^ 2)⁻¹) x :=
    (hasDerivAt_inv hx_ne).sin
  have hd_prod := (hd_xsqrt.mul hd_sin).const_add 2
  refine hd_prod.congr_deriv ?_
  have hsq : x ^ 2 = Real.sqrt x ^ 4 := by
    have h := Real.sq_sqrt hx.le
    calc x ^ 2 = (Real.sqrt x ^ 2) ^ 2 := by rw [h]
      _ = Real.sqrt x ^ 4 := by ring
  have h2 : x * Real.sqrt x = Real.sqrt x ^ 3 := by
    have h := Real.sq_sqrt hx.le
    calc x * Real.sqrt x = Real.sqrt x ^ 2 * Real.sqrt x := by rw [h]
      _ = Real.sqrt x ^ 3 := by ring
  dsimp [efDeriv]
  rw [h2, hsq]
  field_simp [hs_ne]
  ring

theorem efCounterexample_continuousOn : ContinuousOn efCounterexample (Icc 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [ContinuousWithinAt, show efCounterexample 0 = 2 by simp [efCounterexample]]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun y : ℝ => y * Real.sqrt y) (𝓝[Icc 0 1] 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ => y * Real.sqrt y) :=
        continuous_id.mul Real.continuous_sqrt
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hnn : 0 ≤ y * Real.sqrt y := mul_nonneg hy.1 (Real.sqrt_nonneg y)
    simp only [efCounterexample, add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_right hnn (Real.abs_sin_le_one _)
  · exact (hasDerivAt_efCounterexample_of_pos hx_pos).continuousAt.continuousWithinAt

theorem efCounterexample_differentiableOn : DifferentiableOn ℝ efCounterexample (Icc 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · have hd0 : HasDerivWithinAt efCounterexample 0 (Icc 0 1) 0 := by
      rw [hasDerivWithinAt_iff_tendsto]
      have hlim : Tendsto Real.sqrt (𝓝[Icc 0 1] 0) (𝓝 0) := by
        simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => by positivity) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simp [efCounterexample]
      · have hy_ne : y ≠ 0 := hy_pos.ne'
        have hef0 : efCounterexample 0 = 2 := by simp [efCounterexample]
        rw [hef0]
        simp only [sub_zero, smul_zero, efCounterexample, add_sub_cancel_left, Real.norm_eq_abs,
          abs_of_pos hy_pos, abs_mul, abs_of_nonneg (Real.sqrt_nonneg y)]
        calc y⁻¹ * (y * Real.sqrt y * |Real.sin y⁻¹|)
            = Real.sqrt y * |Real.sin y⁻¹| := by field_simp [hy_ne]
          _ ≤ Real.sqrt y * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg y)
          _ = Real.sqrt y := mul_one _
    exact hd0.differentiableWithinAt
  · exact (hasDerivAt_efCounterexample_of_pos hx_pos).differentiableAt.differentiableWithinAt

/-- Admissible `HeatExchangerCoeff` parameter bundle satisfying all Section 1 assumptions
(`diff_continuousOn`, `diff_differentiableOn`, `diff_pos`, bounded positive `exchange`), with
$E_f = \mathrm{efCounterexample} \notin C^1([0,1])$. -/
def diffCounterexampleCoeff : HeatExchangerCoeff where
  diff
    | .f => efCounterexample
    | _ => fun _ => 1
  diff_continuousOn
    | .f => efCounterexample_continuousOn
    | .s | .g | .p => continuousOn_const
  diff_differentiableOn
    | .f => efCounterexample_differentiableOn
    | .s | .g | .p => differentiableOn_const 1
  diff_pos
    | .f, _, hx => efCounterexample_pos hx
    | .s, _, _ | .g, _, _ | .p, _, _ => zero_lt_one
  convFluid := 1
  convFluid_pos := zero_lt_one
  convGas := 1
  convGas_pos := zero_lt_one
  exchange _ _ := 1
  exchange_continuousOn _ := continuousOn_const
  exchange_pos _ _ _ := zero_lt_one
  exchange_bddAbove _ := ⟨1, fun _ _ => le_rfl⟩
  inletFluid := 1
  inletFluid_pos := zero_lt_one
  inletGas := 1
  inletGas_pos := zero_lt_one

@[simp] theorem diffCounterexampleCoeff_diff_f :
    diffCounterexampleCoeff.diff .f = efCounterexample := rfl

@[simp] theorem diffCounterexampleCoeff_convFluid :
    diffCounterexampleCoeff.convFluid = 1 := rfl

@[simp] theorem diffCounterexampleCoeff_exchange (j : Fin 6) (x : ℝ) :
    diffCounterexampleCoeff.exchange j x = 1 := rfl

/-- First derivative profile $g(x) = (1 - x) / E_f(x)$ of the stationary counterexample state. -/
def diffCounterexampleGradFun (x : ℝ) : ℝ :=
  (1 - x) / efCounterexample x

/-- Temperature profile $u_f(x) = \int_0^x (1 - y) / E_f(y)\,dy$ of the stationary counterexample
state. -/
def diffCounterexampleValFun (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, diffCounterexampleGradFun y

theorem memLp_mu01_of_continuousOn_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 mu01 := by
  have : IsFiniteMeasure mu01 := ⟨by simp⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound
    ((hf.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

theorem continuousOn_diffCounterexampleGradFun :
    ContinuousOn diffCounterexampleGradFun (Icc 0 1) :=
  (continuousOn_const.sub continuousOn_id).div efCounterexample_continuousOn
    fun _ hx => (efCounterexample_pos hx).ne'

theorem memLp_diffCounterexampleGradFun : MemLp diffCounterexampleGradFun 2 mu01 :=
  memLp_mu01_of_continuousOn_Icc continuousOn_diffCounterexampleGradFun

theorem continuousOn_diffCounterexampleValFun :
    ContinuousOn diffCounterexampleValFun (Icc 0 1) := by
  have hI : IntegrableOn diffCounterexampleGradFun (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_diffCounterexampleGradFun.integrableOn_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval hI
  rwa [uIcc_of_le zero_le_one] at hc

theorem memLp_diffCounterexampleValFun : MemLp diffCounterexampleValFun 2 mu01 :=
  memLp_mu01_of_continuousOn_Icc continuousOn_diffCounterexampleValFun

/-- Fluid $H^1(0,1)$ component $u_f(x) = \int_0^x (1 - y) / E_f(y)\,dy$ for the counterexample. -/
def diffCounterexampleH1 : H1Space :=
  TauCeti.W1p.mk
    (memLp_diffCounterexampleValFun.toLp diffCounterexampleValFun)
    (memLp_diffCounterexampleGradFun.toLp diffCounterexampleGradFun)
    (TauCeti.hasWeakFDerivOn_iff.2 fun v => by
      have hw1 : TauCeti.HasWeakLineDerivOn volume omega01
          diffCounterexampleValFun diffCounterexampleGradFun 1 :=
        TauCeti.hasWeakLineDerivOn_intervalIntegral_left
          (memLp_diffCounterexampleGradFun.integrable one_le_two)
      have hwv := hw1.smul_direction v
      rw [smul_eq_mul, mul_one] at hwv
      refine (hwv.congr_ae memLp_diffCounterexampleValFun.coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [memLp_diffCounterexampleGradFun.coeFn_toLp] with x hx
      simp [hx, innerSL_apply_apply])

theorem value_diffCounterexampleH1_ae :
    (TauCeti.W1p.value diffCounterexampleH1 : ℝ → ℝ) =ᵐ[mu01] diffCounterexampleValFun := by
  dsimp [diffCounterexampleH1]
  rw [TauCeti.W1p.value_mk]
  exact memLp_diffCounterexampleValFun.coeFn_toLp

theorem gradient_diffCounterexampleH1_ae :
    (TauCeti.W1p.gradient diffCounterexampleH1 : ℝ → ℝ) =ᵐ[mu01] diffCounterexampleGradFun := by
  dsimp [diffCounterexampleH1]
  rw [TauCeti.W1p.gradient_mk]
  exact memLp_diffCounterexampleGradFun.coeFn_toLp

theorem mem_regionSubmodule_f_diffCounterexampleH1 :
    diffCounterexampleH1 ∈ regionSubmodule .f := by
  rw [mem_regionSubmodule_f_iff, TauCeti.W1p.intervalTraceL_apply]
  let wMap : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨(Icc (0 : ℝ) 1).domRestrict diffCounterexampleValFun,
      continuousOn_diffCounterexampleValFun.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one diffCounterexampleH1 = wMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ _).2
    filter_upwards [value_diffCounterexampleH1_ae, ae_restrict_mem measurableSet_Ioo]
      with x hx hmem
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    rfl
  rw [hrep]
  change diffCounterexampleValFun 0 = 0
  simp [diffCounterexampleValFun]

/-- Stationary state $u \in \mathcal{V}$ concentrated in the fluid region for
`diffCounterexampleCoeff`. -/
def diffCounterexampleState : RegionProd diffCounterexampleCoeff :=
  singleV diffCounterexampleCoeff .f ⟨⟨diffCounterexampleH1,
    mem_regionSubmodule_f_diffCounterexampleH1⟩⟩

@[simp] theorem diffCounterexampleState_f :
    diffCounterexampleState .f =
      ⟨⟨diffCounterexampleH1, mem_regionSubmodule_f_diffCounterexampleH1⟩⟩ :=
  singleV_apply_same diffCounterexampleCoeff .f _

@[simp] theorem diffCounterexampleState_ne {β : Region} (h : β ≠ .f) :
    diffCounterexampleState β = 0 :=
  singleV_apply_ne diffCounterexampleCoeff h _

local instance : IsFiniteMeasure mu01 := ⟨by simp⟩

theorem memLp_diffCounterexampleReaction :
    MemLp (fun x => diffCounterexampleCoeff.regionWeight .f x *
      TauCeti.W1p.value diffCounterexampleH1 x) 2 mu01 := by
  have hf : AEStronglyMeasurable (diffCounterexampleCoeff.regionWeight .f) mu01 :=
    (diffCounterexampleCoeff.regionWeight_continuousOn .f).aestronglyMeasurable measurableSet_Ioo
  refine (Lp.memLp (TauCeti.W1p.value diffCounterexampleH1)).of_le_mul
    (c := 2 * diffCounterexampleCoeff.exchangeMax)
    (hf.mul (Lp.memLp (TauCeti.W1p.value diffCounterexampleH1)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (diffCounterexampleCoeff.regionWeight_pos .f hx),
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (diffCounterexampleCoeff.regionWeight_le_two_mul_exchangeMax .f hx) (abs_nonneg _)

/-- Bounded $L^2$ source vector $f \in \mathbb{H}_2$ paired with `diffCounterexampleState`. -/
def diffCounterexampleSource : H2Space :=
  WithLp.toLp 2 fun α => match α with
    | .f => Lp.const 2 mu01 1 +
        memLp_diffCounterexampleReaction.toLp (fun x =>
          diffCounterexampleCoeff.regionWeight .f x * TauCeti.W1p.value diffCounterexampleH1 x) +
        TauCeti.W1p.gradient diffCounterexampleH1
    | .s => -TauCeti.W1p.value diffCounterexampleH1
    | .g => 0
    | .p => 0

@[simp] theorem diffCounterexampleSource_f :
    diffCounterexampleSource .f =
      Lp.const 2 mu01 1 +
        memLp_diffCounterexampleReaction.toLp (fun x =>
          diffCounterexampleCoeff.regionWeight .f x * TauCeti.W1p.value diffCounterexampleH1 x) +
        TauCeti.W1p.gradient diffCounterexampleH1 := rfl

@[simp] theorem diffCounterexampleSource_s :
    diffCounterexampleSource .s = -TauCeti.W1p.value diffCounterexampleH1 := rfl

@[simp] theorem diffCounterexampleSource_g : diffCounterexampleSource .g = 0 := rfl

@[simp] theorem diffCounterexampleSource_p : diffCounterexampleSource .p = 0 := rfl

private theorem formAlpha_zero_left (C : HeatExchangerCoeff) (α : Region)
    (u₂ : RegionSpace C α) : formAlpha C α 0 u₂ = 0 := by
  rw [formAlpha_def, inner_zero_left, RegionSpace.val_zero, Submodule.coe_zero, zero_add]
  have hg0 : (TauCeti.W1p.gradient (0 : H1Space) : ℝ → ℝ) =ᵐ[mu01] 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 mu01
  rw [integral_congr_ae (hg0.mono fun x hx => by rw [hx, Pi.zero_apply, zero_mul]),
    integral_zero, mul_zero]

theorem coupledOp_diffCounterexampleState :
    coupledOp diffCounterexampleCoeff diffCounterexampleState =
      (embedV diffCounterexampleCoeff).gelfandDual diffCounterexampleSource := by
  have : IsFiniteMeasure (volume.restrict (omega01 : Set ℝ)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  ext φ
  have hg_ae := gradient_diffCounterexampleH1_ae
  let aff : H1Space := TauCeti.W1p.const 1 -
    TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2)
  have haff_rep : ∀ x ∈ Ioo (0 : ℝ) 1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one aff (projIcc 0 1 zero_le_one x) =
        1 - x := by
    intro x hx
    have hxc := Ioo_subset_Icc_self hx
    rw [projIcc_of_mem zero_le_one hxc]
    simp only [aff, map_sub, ContinuousMap.sub_apply,
      TauCeti.W1p.intervalRepresentativeL_const, ContinuousMap.const_apply,
      TauCeti.W1p.intervalRepresentativeL_intervalCoord]
  have haff_grad : (TauCeti.W1p.gradient aff : ℝ → ℝ) =ᵐ[mu01] fun _ => (-1 : ℝ) := by
    rw [← TauCeti.W1p.gradientL_apply]
    simp only [aff, map_sub, TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_const, zero_sub]
    filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient
        (TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2))),
      TauCeti.W1p.gradient_intervalCoord (a := 0) (b := 1) (p := 2)] with x hneg hc
    rw [hneg, Pi.neg_apply, hc]
  have hflux_int : ∫ x in Ioo (0 : ℝ) 1,
      efCounterexample x * (TauCeti.W1p.gradient diffCounterexampleH1 x *
        TauCeti.W1p.gradient (φ .f).val.1 x) =
      ∫ x in Ioo (0 : ℝ) 1, 1 * TauCeti.W1p.value (φ .f).val.1 x := by
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
      zero_lt_one aff (φ .f).val.1
    have htr_aff : TauCeti.W1p.intervalTraceL zero_lt_one aff = (1, 0) := by
      simp only [aff, map_sub, TauCeti.W1p.intervalTraceL_apply]
      rw [TauCeti.W1p.intervalRepresentativeL_const]
      ext <;> simp
    have htr_φ : (TauCeti.W1p.intervalTraceL zero_lt_one (φ .f).val.1).1 = 0 :=
      (mem_regionSubmodule_f_iff _).1 (φ .f).val.2
    rw [htr_aff, htr_φ] at hibp
    simp only [zero_mul, mul_zero, sub_zero, zero_sub,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hibp
    have hL : ∫ x in Ioo (0 : ℝ) 1,
        efCounterexample x * (TauCeti.W1p.gradient diffCounterexampleH1 x *
          TauCeti.W1p.gradient (φ .f).val.1 x) =
        ∫ x in Ioo (0 : ℝ) 1,
          TauCeti.W1p.intervalRepresentativeL zero_lt_one aff (projIcc 0 1 zero_le_one x) *
            TauCeti.W1p.gradient (φ .f).val.1 x := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_ae] with x hx hg
      have hne : efCounterexample x ≠ 0 := (efCounterexample_pos (Ioo_subset_Icc_self hx)).ne'
      rw [hg, haff_rep x hx]
      dsimp [diffCounterexampleGradFun]
      field_simp [hne]
    have hR : -∫ x in Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient aff x *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (φ .f).val.1
            (projIcc 0 1 zero_le_one x) =
        ∫ x in Ioo (0 : ℝ) 1, 1 * TauCeti.W1p.value (φ .f).val.1 x := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [haff_grad,
        TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (φ .f).val.1] with x hg hv
      rw [hg, ← hv]
      ring
    exact hL.trans (hibp.trans hR)
  have hopA_f : opA diffCounterexampleCoeff diffCounterexampleState φ .f =
      (∫ x in Ioo (0 : ℝ) 1, 1 * TauCeti.W1p.value (φ .f).val.1 x) +
      (∫ x in Ioo (0 : ℝ) 1,
        diffCounterexampleCoeff.regionWeight .f x *
          (TauCeti.W1p.value diffCounterexampleH1 x * TauCeti.W1p.value (φ .f).val.1 x)) +
      (∫ x in Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient diffCounterexampleH1 x * TauCeti.W1p.value (φ .f).val.1 x) := by
    rw [opA_apply, formAlpha_f, diffCounterexampleState_f, diffCounterexampleCoeff_convFluid,
      one_mul, RegionSpace.inner_def, weightedInner_eq_add, diffCounterexampleCoeff_diff_f,
      hflux_int]
  have hopA_zero : ∀ β : Region, β ≠ .f →
      opA diffCounterexampleCoeff diffCounterexampleState φ β = 0 := by
    intro β hβ
    rw [opA_apply, diffCounterexampleState_ne hβ, formAlpha_zero_left]
  have hz : (0 : L2Space) =ᵐ[mu01] 0 := Lp.coeFn_zero ℝ 2 mu01
  have hopK_f : opK diffCounterexampleCoeff diffCounterexampleState φ .f = 0 := by
    rw [opK_apply, opKH2_f, embedV_apply,
      diffCounterexampleState_ne (by decide : Region.s ≠ .f), map_zero]
    rw [integral_congr_ae (hz.mono fun x hx => by rw [hx, Pi.zero_apply, mul_zero, zero_mul])]
    exact integral_zero _ _
  have hopK_s : opK diffCounterexampleCoeff diffCounterexampleState φ .s =
      ∫ x in Ioo (0 : ℝ) 1,
        TauCeti.W1p.value diffCounterexampleH1 x * TauCeti.W1p.value (φ .s).val.1 x := by
    rw [opK_apply, opKH2_s, embedV_apply, embedV_apply, embedV_apply,
      diffCounterexampleState_f, diffCounterexampleState_ne (by decide : Region.g ≠ .f),
      map_zero, RegionSpace.toL2_apply, RegionSpace.toL2_apply]
    refine integral_congr_ae ?_
    filter_upwards [hz] with x hx
    rw [diffCounterexampleCoeff_exchange, diffCounterexampleCoeff_exchange,
      hx, Pi.zero_apply, mul_zero, add_zero, one_mul]
  have hopK_g : opK diffCounterexampleCoeff diffCounterexampleState φ .g = 0 := by
    rw [opK_apply, opKH2_g, embedV_apply, embedV_apply,
      diffCounterexampleState_ne (by decide : Region.s ≠ .f),
      diffCounterexampleState_ne (by decide : Region.p ≠ .f), map_zero, map_zero]
    rw [integral_congr_ae (hz.mono fun x hx => by
      rw [hx, Pi.zero_apply, mul_zero, mul_zero, add_zero, zero_mul])]
    exact integral_zero _ _
  have hopK_p : opK diffCounterexampleCoeff diffCounterexampleState φ .p = 0 := by
    rw [opK_apply, opKH2_p, embedV_apply,
      diffCounterexampleState_ne (by decide : Region.g ≠ .f), map_zero]
    rw [integral_congr_ae (hz.mono fun x hx => by rw [hx, Pi.zero_apply, mul_zero, zero_mul])]
    exact integral_zero _ _
  have huniv : (Finset.univ : Finset Region) = {.f, .s, .g, .p} := by
    ext r; cases r <;> simp
  rw [coupledOp_apply, ContinuousLinearMap.gelfandDual_apply, PiLp.inner_apply, huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  rw [hopA_f, hopA_zero .s (by decide), hopA_zero .g (by decide), hopA_zero .p (by decide),
    hopK_f, hopK_s, hopK_g, hopK_p]
  have hinner_f : ⟪diffCounterexampleSource .f, embedV diffCounterexampleCoeff φ .f⟫_ℝ =
      (∫ x in Ioo (0 : ℝ) 1, 1 * TauCeti.W1p.value (φ .f).val.1 x) +
      (∫ x in Ioo (0 : ℝ) 1,
        diffCounterexampleCoeff.regionWeight .f x *
          (TauCeti.W1p.value diffCounterexampleH1 x * TauCeti.W1p.value (φ .f).val.1 x)) +
      (∫ x in Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient diffCounterexampleH1 x * TauCeti.W1p.value (φ .f).val.1 x) := by
    rw [diffCounterexampleSource_f, embedV_apply, RegionSpace.toL2_apply,
      inner_add_left, inner_add_left, L2.inner_def, L2.inner_def, L2.inner_def]
    congr 1
    · congr 1
      · refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_const 2 mu01 (1 : ℝ)] with x hx
        rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, hx,
          Function.const_apply, mul_comm]
      · refine integral_congr_ae ?_
        filter_upwards [memLp_diffCounterexampleReaction.coeFn_toLp] with x hx
        rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, hx]
        ring
    · exact integral_congr_ae (ae_of_all _ fun _ => by simp [mul_comm])
  have hinner_s : ⟪diffCounterexampleSource .s, embedV diffCounterexampleCoeff φ .s⟫_ℝ =
      -∫ x in Ioo (0 : ℝ) 1,
        TauCeti.W1p.value diffCounterexampleH1 x * TauCeti.W1p.value (φ .s).val.1 x := by
    rw [diffCounterexampleSource_s, embedV_apply, RegionSpace.toL2_apply,
      inner_neg_left, L2.inner_def]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => by simp [mul_comm])
  have hinner_g : ⟪diffCounterexampleSource .g, embedV diffCounterexampleCoeff φ .g⟫_ℝ = 0 := by
    rw [diffCounterexampleSource_g, inner_zero_left]
  have hinner_p : ⟪diffCounterexampleSource .p, embedV diffCounterexampleCoeff φ .p⟫_ℝ = 0 := by
    rw [diffCounterexampleSource_p, inner_zero_left]
  rw [hinner_f, hinner_s, hinner_g, hinner_p]
  ring

private theorem dyadic_harmonic_lower_bound (r : ℕ) :
    (r : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ r), (1 : ℝ) / ((k : ℝ) + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, mul_two]
    rw [hpow, Finset.sum_range_add]
    have hblock : (1 / 2 : ℝ) ≤
        ∑ j ∈ Finset.range (2 ^ r), (1 : ℝ) / (((2 ^ r + j : ℕ) : ℝ) + 1) := by
      have hterm : ∀ j ∈ Finset.range (2 ^ r),
          (1 : ℝ) / (2 * (2 ^ r : ℝ)) ≤ (1 : ℝ) / (((2 ^ r + j : ℕ) : ℝ) + 1) := by
        intro j hj
        have hj_lt : j < 2 ^ r := Finset.mem_range.1 hj
        have hj_le : (j : ℝ) + 1 ≤ (2 ^ r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_lt
        have hpos : (0 : ℝ) < ((2 ^ r + j : ℕ) : ℝ) + 1 := by positivity
        refine one_div_le_one_div_of_le hpos ?_
        push_cast
        linarith
      have hsum := Finset.sum_le_sum hterm
      have hconst : ∑ _ ∈ Finset.range (2 ^ r), (1 : ℝ) / (2 * (2 ^ r : ℝ)) = 1 / 2 := by
        have hne : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        field_simp [hne]
      linarith
    push_cast at hblock ⊢
    linarith

/-- Second derivative profile $g'(x) = (-E_f(x) - (1-x) E_f'(x)) / E_f(x)^2$ on $(0,1)$. -/
def diffCounterexampleSecondDerivFun (x : ℝ) : ℝ :=
  (-efCounterexample x - (1 - x) * efDeriv x) / efCounterexample x ^ 2

theorem not_exists_h2_lift_diffCounterexampleH1 :
    ¬ ∃ w : H2SobolevSpace, TauCeti.Wkp.lowerOrder 1 w = diffCounterexampleH1 := by
  rintro ⟨w, hw⟩
  have hderiv_g : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt diffCounterexampleGradFun (diffCounterexampleSecondDerivFun x) x := by
    intro x hx
    have hd1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      (hasDerivAt_id' (x := x)).const_sub (1 : ℝ)
    have hd2 := hasDerivAt_efCounterexample_of_pos hx.1
    have hne : efCounterexample x ≠ 0 := (efCounterexample_pos (Ioo_subset_Icc_self hx)).ne'
    refine (hd1.div hd2 hne).congr_deriv ?_
    dsimp [diffCounterexampleSecondDerivFun]
    ring
  have hcont_g2 : ContinuousOn diffCounterexampleSecondDerivFun (Ioo 0 1) := by
    have hc_sqrt : ContinuousOn Real.sqrt (Ioo 0 1) := Real.continuous_sqrt.continuousOn
    have hc_inv : ContinuousOn (fun x : ℝ => x⁻¹) (Ioo 0 1) :=
      continuousOn_inv₀.mono fun _ hx => hx.1.ne'
    have hc_efDeriv : ContinuousOn efDeriv (Ioo 0 1) :=
      ((continuousOn_const.mul hc_sqrt).mul (Real.continuous_sin.comp_continuousOn hc_inv)).sub
        ((hc_sqrt.inv₀ fun _ hx => (Real.sqrt_pos.2 hx.1).ne').mul
          (Real.continuous_cos.comp_continuousOn hc_inv))
    exact ((efCounterexample_continuousOn.mono Ioo_subset_Icc_self).neg.sub
      ((continuousOn_const.sub continuousOn_id).mul hc_efDeriv)).div
      ((efCounterexample_continuousOn.mono Ioo_subset_Icc_self).pow 2)
      fun _ hx => pow_ne_zero 2 (efCounterexample_pos (Ioo_subset_Icc_self hx)).ne'
  have hg_weak : TauCeti.HasWeakLineDerivOn volume omega01
      diffCounterexampleGradFun diffCounterexampleSecondDerivFun 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((continuousOn_diffCounterexampleGradFun.mono Ioo_subset_Icc_self).locallyIntegrableOn
        isOpen_Ioo.measurableSet)
      (hcont_g2.locallyIntegrableOn isOpen_Ioo.measurableSet)
      (fun x hx => by simpa using (hderiv_g x hx).hasFDerivAt.hasLineDerivAt 1)
  have hw_grad := TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder w
  rw [hw] at hw_grad
  have hg_ae := gradient_diffCounterexampleH1_ae
  have hg2_ae : (fun x => TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[mu01]
      diffCounterexampleSecondDerivFun :=
    (hw_grad.congr_ae hg_ae).ae_eq hg_weak
  let eval1 : TauCeti.IteratedGradient ℝ 1 →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  let wG : L2Space := eval1.compLp (TauCeti.Wkp.iteratedGradient 1 w)
  have hint_g2_sq : Integrable (fun x => diffCounterexampleSecondDerivFun x ^ 2) mu01 := by
    refine (Lp.memLp wG).integrable_sq.congr ?_
    filter_upwards [eval1.coeFn_compLp (TauCeti.Wkp.iteratedGradient 1 w), hg2_ae] with x hx1 hx2
    have hx2' : TauCeti.Wkp.iteratedGradient 1 w x 1 = diffCounterexampleSecondDerivFun x := hx2
    dsimp [wG] at hx1
    rw [hx1, ContinuousLinearMap.apply_apply, hx2']
  let a : ℕ → ℝ := fun k => (2 * Real.pi * ((k : ℝ) + 1) + Real.pi)⁻¹
  let b : ℕ → ℝ := fun k => (2 * Real.pi * ((k : ℝ) + 1) + 2 * Real.pi / 3)⁻¹
  let Jk : ℕ → Set ℝ := fun k => Ioc (a k) (b k)
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hden_pos : ∀ k : ℕ, 4 < 2 * Real.pi * ((k : ℝ) + 1) + 2 * Real.pi / 3 := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hab_lt : ∀ k : ℕ, a k < b k := by
    intro k
    exact inv_strictAnti₀ (hden_pos k |>.trans' (by norm_num)) (by linarith)
  have hsub : ∀ k : ℕ, Jk k ⊆ Ioo (0 : ℝ) 1 := by
    intro k x hx
    have ha_pos : 0 < a k := inv_pos.2 (by linarith [hden_pos k])
    have hb_half : b k ≤ 1 / 2 := by
      dsimp [b]
      rw [inv_le_comm₀ (by linarith [hden_pos k]) (by norm_num)]
      linarith [hden_pos k]
    exact ⟨lt_trans ha_pos hx.1, lt_of_le_of_lt (hx.2.trans hb_half) (by norm_num)⟩
  have hdisj : Pairwise (Function.onFun Disjoint Jk) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    dsimp only [Function.onFun]
    rw [Set.disjoint_iff]
    rintro x ⟨hxi, hxj⟩
    have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hbj_lt_ai : b j < a i := by
      refine inv_strictAnti₀ (by linarith [hden_pos i]) ?_
      nlinarith
    linarith [hxi.1, hxj.2]
  have hcos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have hrew : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hrew, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hlower_k : ∀ k : ℕ,
      (1 : ℝ) / (17496 * ((k : ℝ) + 1)) ≤
        ∫ x in Jk k, diffCounterexampleSecondDerivFun x ^ 2 := by
    intro k
    let m : ℝ := (k : ℝ) + 1
    have hm_ge : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpt : ∀ x ∈ Jk k, (Real.pi * m / 648) ≤ diffCounterexampleSecondDerivFun x ^ 2 := by
      intro x hx
      have hxIoo := hsub k hx
      have hx_pos : 0 < x := hxIoo.1
      have hx_half : x ≤ 1 / 2 := by
        have hb_half : b k ≤ 1 / 2 := by
          dsimp [b]
          rw [inv_le_comm₀ (by linarith [hden_pos k]) (by norm_num)]
          linarith [hden_pos k]
        exact hx.2.trans hb_half
      have hy_lo : 2 * Real.pi * m + 2 * Real.pi / 3 ≤ x⁻¹ := by
        have := inv_anti₀ hx_pos hx.2
        simpa [b, m] using this
      have hy_hi : x⁻¹ ≤ 2 * Real.pi * m + Real.pi := by
        have ha_pos : 0 < a k := inv_pos.2 (by linarith [hden_pos k])
        have := inv_anti₀ ha_pos hx.1.le
        simpa [a, m] using this
      let θ : ℝ := x⁻¹ - 2 * Real.pi * m
      have hθ_lo : 2 * Real.pi / 3 ≤ θ := by dsimp [θ]; linarith
      have hθ_hi : θ ≤ Real.pi := by dsimp [θ]; linarith
      have hrew : x⁻¹ = θ + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp [θ, m]; push_cast; ring
      have hsin_nn : 0 ≤ Real.sin x⁻¹ := by
        rw [hrew, Real.sin_add_nat_mul_two_pi]
        exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, hθ_hi⟩
      have hcos_le : Real.cos x⁻¹ ≤ -(1 / 2 : ℝ) := by
        rw [hrew, Real.cos_add_nat_mul_two_pi, ← hcos_two_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, hθ_hi⟩ hθ_lo
      have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx_pos
      have hsinv_pos : 0 < (Real.sqrt x)⁻¹ := inv_pos.2 hs_pos
      have hefD : (1 / 2 : ℝ) * (Real.sqrt x)⁻¹ ≤ efDeriv x := by
        have h1 : 0 ≤ (3 / 2 : ℝ) * Real.sqrt x * Real.sin x⁻¹ :=
          mul_nonneg (mul_nonneg (by norm_num) hs_pos.le) hsin_nn
        have h2 : (1 / 2 : ℝ) * (Real.sqrt x)⁻¹ ≤ -(Real.sqrt x)⁻¹ * Real.cos x⁻¹ := by
          nlinarith
        dsimp [efDeriv]
        linarith
      have hef_bds := efCounterexample_bounds (Ioo_subset_Icc_self hxIoo)
      have hnum : (1 / 4 : ℝ) * (Real.sqrt x)⁻¹ ≤
          efCounterexample x + (1 - x) * efDeriv x := by
        have h1mx : 1 / 2 ≤ 1 - x := by linarith
        have hprod : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (Real.sqrt x)⁻¹) ≤ (1 - x) * efDeriv x :=
          mul_le_mul h1mx hefD (by positivity) (by linarith)
        linarith [hef_bds.1]
      have hden_sq : efCounterexample x ^ 2 ≤ 9 := by
        nlinarith [hef_bds.1, hef_bds.2]
      have hg2_ge : (1 / 36 : ℝ) * (Real.sqrt x)⁻¹ ≤ -diffCounterexampleSecondDerivFun x := by
        have hpos_sq : 0 < efCounterexample x ^ 2 := sq_pos_of_pos (by linarith [hef_bds.1])
        have hrew_g2 : -diffCounterexampleSecondDerivFun x =
            (efCounterexample x + (1 - x) * efDeriv x) / efCounterexample x ^ 2 := by
          dsimp [diffCounterexampleSecondDerivFun]; ring
        rw [hrew_g2, le_div_iff₀ hpos_sq]
        have h9 : ((1 / 36 : ℝ) * (Real.sqrt x)⁻¹) * efCounterexample x ^ 2 ≤
            ((1 / 36 : ℝ) * (Real.sqrt x)⁻¹) * 9 :=
          mul_le_mul_of_nonneg_left hden_sq (by positivity)
        linarith
      have hg2_sq : ((1 / 36 : ℝ) * (Real.sqrt x)⁻¹) ^ 2 ≤
          diffCounterexampleSecondDerivFun x ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hg2_ge 2
        simpa [neg_sq] using h1
      have hsinv_sq : ((1 / 36 : ℝ) * (Real.sqrt x)⁻¹) ^ 2 = (1 / 1296 : ℝ) * x⁻¹ := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hx_pos.le]
        norm_num
      rw [hsinv_sq] at hg2_sq
      have hxinv_ge : 2 * Real.pi * m ≤ x⁻¹ := by linarith
      nlinarith
    have hmono : ∫ _ in Jk k, (Real.pi * m / 648) ≤
        ∫ x in Jk k, diffCounterexampleSecondDerivFun x ^ 2 :=
      setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
        (hint_g2_sq.mono_measure (Measure.restrict_mono (hsub k) le_rfl))
        measurableSet_Ioc hpt
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (hab_lt k).le, smul_eq_mul] at hmono
    have hlen : 1 / (27 * Real.pi * m ^ 2) ≤ b k - a k := by
      let da := 2 * Real.pi * m + Real.pi
      let db := 2 * Real.pi * m + 2 * Real.pi / 3
      have hda_pos : 0 < da := by dsimp [da, m]; linarith [hden_pos k]
      have hdb_pos : 0 < db := by dsimp [db, m]; linarith [hden_pos k]
      have hdiff_eq : b k - a k = (Real.pi / 3) / (da * db) := by
        change db⁻¹ - da⁻¹ = (Real.pi / 3) / (da * db)
        have hsub_d : da - db = Real.pi / 3 := by dsimp [da, db]; ring
        rw [inv_sub_inv hdb_pos.ne' hda_pos.ne', hsub_d]
        ring
      have hprod_le : da * db ≤ 9 * Real.pi ^ 2 * m ^ 2 := by
        have hda_le : da ≤ 3 * Real.pi * m := by dsimp [da]; nlinarith
        have hdb_le : db ≤ 3 * Real.pi * m := by dsimp [db]; nlinarith
        nlinarith [mul_le_mul hda_le hdb_le hdb_pos.le (by positivity)]
      rw [hdiff_eq]
      have h9_pos : 0 < 9 * Real.pi ^ 2 * m ^ 2 := by positivity
      calc 1 / (27 * Real.pi * m ^ 2)
          = (Real.pi / 3) / (9 * Real.pi ^ 2 * m ^ 2) := by
            field_simp [Real.pi_ne_zero, (by positivity : m ≠ 0)]
            ring
        _ ≤ (Real.pi / 3) / (da * db) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hda_pos hdb_pos) hprod_le
    have hprod_bound : (1 : ℝ) / (17496 * m) ≤ (b k - a k) * (Real.pi * m / 648) := by
      calc (1 : ℝ) / (17496 * m)
          = (1 / (27 * Real.pi * m ^ 2)) * (Real.pi * m / 648) := by
            field_simp [Real.pi_ne_zero, (by positivity : m ≠ 0)]
            ring
        _ ≤ (b k - a k) * (Real.pi * m / 648) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
    dsimp [m] at hprod_bound hmono
    linarith
  let M_int := ∫ x in Ioo (0 : ℝ) 1, diffCounterexampleSecondDerivFun x ^ 2
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * 17496 * M_int + 1)
  have hharm := dyadic_harmonic_lower_bound r
  have hsum_le : (1 / 17496 : ℝ) * ((r : ℝ) / 2) ≤ M_int := by
    calc (1 / 17496 : ℝ) * ((r : ℝ) / 2)
        ≤ (1 / 17496 : ℝ) * ∑ k ∈ Finset.range (2 ^ r), (1 : ℝ) / ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hharm (by norm_num)
      _ = ∑ k ∈ Finset.range (2 ^ r), (1 : ℝ) / (17496 * ((k : ℝ) + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk1]
      _ ≤ ∑ k ∈ Finset.range (2 ^ r), ∫ x in Jk k, diffCounterexampleSecondDerivFun x ^ 2 :=
          Finset.sum_le_sum fun k _ => hlower_k k
      _ = ∫ x in ⋃ k ∈ Finset.range (2 ^ r), Jk k, diffCounterexampleSecondDerivFun x ^ 2 :=
          (integral_biUnion_finset (Finset.range (2 ^ r)) (fun _ _ => measurableSet_Ioc)
            (hdisj.set_pairwise _)
            (fun k _ => hint_g2_sq.mono_measure (Measure.restrict_mono (hsub k) le_rfl))).symm
      _ ≤ M_int := by
          refine setIntegral_mono_set hint_g2_sq
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall fun x hx => ?_)
          rcases mem_iUnion₂.1 hx with ⟨k, _, hxk⟩
          exact hsub k hxk
  linarith

/-- Stationary counterexample showing that the Section 1 hypotheses (`diff_continuousOn`,
`diff_differentiableOn`, `diff_pos`, bounded positive `exchange`) do not suffice for $H^2(0,1)$
elliptic regularity without $E_\alpha \in C^1([0,1])$ (or bounded $E_\alpha'$). -/
theorem elliptic_regularity_H2_counterexample :
    coupledOp diffCounterexampleCoeff diffCounterexampleState =
      (embedV diffCounterexampleCoeff).gelfandDual diffCounterexampleSource ∧
    ¬ ∃ uH2 : H2SobolevVec,
        ∀ α : Region, TauCeti.Wkp.lowerOrder 1 (uH2 α) = (diffCounterexampleState α).val.1 := by
  refine ⟨coupledOp_diffCounterexampleState, ?_⟩
  rintro ⟨uH2, huH2⟩
  apply not_exists_h2_lift_diffCounterexampleH1
  refine ⟨uH2 .f, ?_⟩
  have hf := huH2 .f
  simpa [diffCounterexampleState_f] using hf

/-! ### Parabolic Theorem 5.1 counterexample under non-$C^1$ differentiable diffusion -/

theorem exists_const_weakSolution (C : HeatExchangerCoeff) {T : ℝ} (hT : 0 < T)
    (U₀ : RegionProd C) (f₀ : H2Space)
    (heq : coupledOp C U₀ = (embedV C).gelfandDual f₀) :
    ∃ U : TauCeti.EvolutionSpace (embedV C) 0 T,
      IsWeakSolution C T hT (fun _ => f₀) (embedV C U₀) U ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), TauCeti.EvolutionSpace.value U t = U₀) := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let uLp : Lp (RegionProd C) 2 μ := Lp.const 2 μ U₀
  let dLp : Lp (DualRegionProd C) 2 μ := 0
  have hd_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t => (embedV C).gelfandDual (embedV C (uLp t))) dLp 1 := by
    have hconst := TauCeti.hasWeakLineDerivOn_const
      (μ := volume) (Ω := ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩) (v := (1 : ℝ))
      ((embedV C).gelfandDual (embedV C U₀))
    refine (hconst.congr_ae ?_).congr_ae_deriv (Lp.coeFn_zero (DualRegionProd C) 2 μ).symm
    filter_upwards [Lp.coeFn_const 2 μ U₀] with t ht
    have ht' : uLp t = U₀ := ht
    exact congrArg (fun v => (embedV C).gelfandDual (embedV C v)) ht'.symm
  let U : TauCeti.EvolutionSpace (embedV C) 0 T := TauCeti.EvolutionSpace.mk uLp dLp hd_weak
  have hae_val : ∀ᵐ t ∂μ, TauCeti.EvolutionSpace.value U t = U₀ := by
    filter_upwards [Lp.coeFn_const 2 μ U₀] with t hu
    dsimp only [U]
    rw [TauCeti.EvolutionSpace.value_mk]
    exact hu
  refine ⟨U, ⟨?_, ?_⟩, hae_val⟩
  · filter_upwards [hae_val, Lp.coeFn_zero (DualRegionProd C) 2 μ] with t hval hd
    rw [forall_region_eq_iff_dual_eq]
    have hder : TauCeti.EvolutionSpace.timeDeriv U t = 0 := by
      dsimp only [U]
      rw [TauCeti.EvolutionSpace.timeDeriv_mk]
      exact hd
    rw [hval, hder, zero_add]
    exact heq
  · let wMap : C(Icc (0 : ℝ) T, H2Space) := ContinuousMap.const (Icc (0 : ℝ) T) (embedV C U₀)
    have hmap : TauCeti.EvolutionSpace.toContinuousMap hT U = wMap := by
      rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
      filter_upwards [hae_val] with t hval
      rw [hval]
      rfl
    rw [hmap]
    exact ContinuousMap.const_apply _ _

/-- Parabolic counterexample to Theorem 5.1 (`gain_of_regularity`) without
$E_\alpha \in C^1([0,1])$: for any $T > 0$, the admissible parameter bundle
`diffCounterexampleCoeff`, boundary-compatible initial state `diffCounterexampleState` in
$\mathcal{V}$, and square-integrable source `fun _ => diffCounterexampleSource` admit a weak
solution `U` on $(0,T)$ that has no $H^2(0,1)^4$ lift almost everywhere on $(0,T)$. -/
theorem gain_of_regularity_counterexample {T : ℝ} (hT : 0 < T) :
    let C := diffCounterexampleCoeff
    let S : ℝ → H2Space := fun _ => diffCounterexampleSource
    let U₀ : RegionProd C := diffCounterexampleState
    MemLp S 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
    ∃ U : TauCeti.EvolutionSpace (embedV C) 0 T,
      IsWeakSolution C T hT S (embedV C U₀) U ∧
      ¬ ∃ uH2 : ℝ → H2SobolevVec,
          ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ∀ α : Region,
            TauCeti.Wkp.lowerOrder 1 (uH2 t α) = (TauCeti.EvolutionSpace.value U t α).val.1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨U, hU_sol, hae_val⟩ := exists_const_weakSolution diffCounterexampleCoeff hT
    diffCounterexampleState diffCounterexampleSource coupledOp_diffCounterexampleState
  refine ⟨memLp_const diffCounterexampleSource, U, hU_sol, ?_⟩
  rintro ⟨uH2, huH2⟩
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) T))).NeBot :=
    ae_restrict_neBot.2 (by simp [hT])
  obtain ⟨t, ht1, ht2⟩ := (huH2.and hae_val).exists
  refine elliptic_regularity_H2_counterexample.2 ⟨uH2 t, fun α => ?_⟩
  exact (ht1 α).trans (congrArg (fun v : RegionProd diffCounterexampleCoeff => (v α).val.1) ht2)

end Papers.arxiv_2505_06623
