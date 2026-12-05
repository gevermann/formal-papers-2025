module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott A. McKinley, Gary A. Hoover,
   "Inequality and Mobility in a Minimal Model for Evolving Income Distributions",
   arXiv:2503.17375 (v1), https://arxiv.org/abs/2503.17375. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17375.Defs
public import Papers.arxiv_2503_17375.FlatGrowth
public import TauCeti.Probability.Distributions.LogNormal.Basic
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Moment Dynamics and Quantile ODEs for `arXiv:2503.17375v1`

Formalizes Section 3.3 of McKinley and Hoover (*Inequality and Mobility in a Minimal Model for
Evolving Income Distributions*, `arXiv:2503.17375v1`) under standard Lean axioms:
* `Papers.«arxiv-2503.17375».lowerPercentileIncome` (`eq:defn-income-p`) and
  `lowerPercentileIncome_eq_sub_integral`;
* `Papers.«arxiv-2503.17375».curved_quantile_ode` (`prop:curved-rp-meas`, `eq:ode-quantile`,
  repaired `-` sign) and `curved_quantile_ode_wrong_sign_counterexample`;
* `Papers.«arxiv-2503.17375».curved_lowerPercentileIncome_ode` (`eq:ode-income`);
* `Papers.«arxiv-2503.17375».curved_mean_ode` (`eq:mean-ode`, without an `x^3 f' → 0` boundary
  assumption) and `curved_mean_ode_witness` (`V > 0`, `R_* > 0` log-normal witness at `t = 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_17375

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### Lower-Percentile Income (`eq:defn-income-p`) -/

/-- Lower-percentile income `I_p(t) = ∫₀^{Q_p(t)} x f(x, t) dx`, representing the total income
earned by individuals at or below the `100p`-th percentile (`eq:defn-income-p`). -/
def lowerPercentileIncome (f Q : ℝ → ℝ → ℝ) (p t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Q p t, x * f x t

/-- Unapplied definitional equation for `lowerPercentileIncome`. -/
theorem lowerPercentileIncome_def :
    lowerPercentileIncome = fun (f Q : ℝ → ℝ → ℝ) (p t : ℝ) ↦
      ∫ x in (0 : ℝ)..Q p t, x * f x t := (rfl)

/-- Applied characterization of `lowerPercentileIncome`. -/
@[simp, grind =]
theorem lowerPercentileIncome_apply (f Q : ℝ → ℝ → ℝ) (p t : ℝ) :
    lowerPercentileIncome f Q p t = ∫ x in (0 : ℝ)..Q p t, x * f x t := (rfl)

/-- Integration-by-parts representation of lower-percentile income:
`I_p(t) = Q_p(t) * p - ∫₀^{Q_p(t)} F(x, t) dx` when `F(x, t) = ∫₀^x f(ξ, t) dξ` and
`F(Q_p(t), t) = p`. -/
theorem lowerPercentileIncome_eq_sub_integral {f F Q : ℝ → ℝ → ℝ} {p t : ℝ}
    (hQ_nonneg : 0 ≤ Q p t)
    (hF_int : ∀ x ∈ Set.Icc (0 : ℝ) (Q p t), F x t = ∫ ξ in (0 : ℝ)..x, f ξ t)
    (hFQ : F (Q p t) t = p)
    (hf_cont : ContinuousOn (fun ξ ↦ f ξ t) (Set.Icc (0 : ℝ) (Q p t))) :
    lowerPercentileIncome f Q p t = Q p t * p - ∫ x in (0 : ℝ)..Q p t, F x t := by
  let q : ℝ := Q p t; let v : ℝ → ℝ := fun x ↦ ∫ ξ in (0 : ℝ)..x, f ξ t
  have huIcc : Set.uIcc (0 : ℝ) q = Set.Icc 0 q := Set.uIcc_of_le hQ_nonneg
  have hf_uIcc : ContinuousOn (fun ξ ↦ f ξ t) (Set.uIcc 0 q) := huIcc ▸ hf_cont
  have hv_cont : ContinuousOn v (Set.uIcc 0 q) :=
    intervalIntegral.continuousOn_primitive_interval' hf_uIcc.intervalIntegrable Set.left_mem_uIcc
  have hv_deriv : ∀ x ∈ Set.Ioo (min (0 : ℝ) q) (max (0 : ℝ) q),
      HasDerivAt v (f x t) x := fun x hx ↦ by
    rw [min_eq_left hQ_nonneg, max_eq_right hQ_nonneg] at hx
    have hf_Ioo := hf_cont.mono Set.Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right
      ((hf_cont.mono (Set.uIcc_of_le hx.1.le ▸
        Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun y hy ↦ hf_Ioo.continuousAt (isOpen_Ioo.mem_nhds hy)) x hx)
      (hf_Ioo.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := id) (v := v) (u' := fun _ ↦ 1) (v' := fun ξ ↦ f ξ t)
    continuousOn_id hv_cont (fun x _ ↦ hasDerivAt_id x) hv_deriv
    continuousOn_const.intervalIntegrable hf_uIcc.intervalIntegrable
  have hvq : v q = p := by
    change (∫ ξ in (0 : ℝ)..q, f ξ t) = p; rw [← hF_int q ⟨hQ_nonneg, le_rfl⟩, hFQ]
  have hcongr : (∫ x in (0 : ℝ)..q, 1 * v x) = ∫ x in (0 : ℝ)..q, F x t :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [one_mul]; exact (hF_int x (huIcc ▸ hx)).symm
  rw [lowerPercentileIncome_apply]
  change (∫ x in (0 : ℝ)..q, id x * f x t) = q * p - ∫ x in (0 : ℝ)..q, F x t
  rw [hibp, id_eq, id_eq, zero_mul, sub_zero, hvq, hcongr]

/-! ### Quantile ODE (`prop:curved-rp-meas`, `eq:ode-quantile`) -/

/-- Repaired quantile ODE (`prop:curved-rp-meas`, `eq:ode-quantile`):
`d/dt (log (Q_p(t))) = (α(p) - 2β) - β * Q_p(t) * f'(Q_p(t), t) / f(Q_p(t), t)`.
The printed paper formula has `+` instead of `-` before `β Q_p f'/f`; see
`curved_quantile_ode_wrong_sign_counterexample`. -/
theorem curved_quantile_ode {R : ℝ → ℝ} {V t₀ : ℝ} {F₀ : ℝ → ℝ} {f F Q : ℝ → ℝ → ℝ} {p t : ℝ}
    (hCDF : IsIncomeCDFSolution R V t₀ F₀ F) (ht : t₀ < t)
    (hQ_pos : 0 < Q p t) (hFQ : ∀ᶠ τ in 𝓝 t, F (Q p τ) τ = p)
    (hQ_diff : DifferentiableAt ℝ (Q p) t)
    (hF_diff : DifferentiableAt ℝ (Function.uncurry F) (Q p t, t))
    (hf_eq : (fun ξ ↦ f ξ t) =ᶠ[𝓝 (Q p t)] deriv (fun ξ ↦ F ξ t))
    (hf_ne : f (Q p t) t ≠ 0) :
    deriv (fun τ ↦ Real.log (Q p τ)) t =
      (infinitesimalMean R p - 2 * infinitesimalVar V) -
        infinitesimalVar V * Q p t * deriv (fun ξ ↦ f ξ t) (Q p t) / f (Q p t) t := by
  have hchain : deriv (fun τ ↦ F (Q p t) τ) t +
      deriv (Q p) t * deriv (fun ξ ↦ F ξ t) (Q p t) = 0 :=
    (hasDerivAt_comp_moving_interface_deriv (w := F) (s := Q p)
      hF_diff hQ_diff.hasDerivAt).unique ((hasDerivAt_const t p).congr_of_eventuallyEq hFQ)
  have hpde := ((isIncomeCDFSolution_iff R V t₀ F₀ F).mp hCDF).1 (Q p t) hQ_pos t ht |>.2.2.2
  have hfx : deriv (fun ξ ↦ F ξ t) (Q p t) = f (Q p t) t := hf_eq.eq_of_nhds.symm
  rw [hFQ.self_of_nhds, hfx, hf_eq.deriv_eq.symm] at hpde; rw [hfx] at hchain
  have hlog : HasDerivAt (fun τ ↦ Real.log (Q p τ)) (deriv (Q p) t / Q p t) t :=
    ((Real.hasDerivAt_log hQ_pos.ne').comp t hQ_diff.hasDerivAt).congr_deriv
      (by rw [div_eq_mul_inv, mul_comm])
  rw [hlog.deriv]; field_simp [hQ_pos.ne', hf_ne]; linarith

private lemma hasDerivAt_flatCDF_x_local (μ₀ σ₀ Rstar V t₀ : ℝ) {t ξ : ℝ}
    (hσ₀ : σ₀ ≠ 0) (ht : t₀ ≤ t) (hξ : 0 < ξ) :
    HasDerivAt (fun u ↦ flatCDF μ₀ σ₀ Rstar V t₀ u t) (flatPDF μ₀ σ₀ Rstar V t₀ ξ t) ξ := by
  have hβ : 0 ≤ infinitesimalVar V := infinitesimalVar_nonneg V
  let v := flatVar σ₀ (infinitesimalVar V) (t - t₀)
  let m := flatMu μ₀ (infinitesimalMean (fun _ ↦ Rstar) 0) (infinitesimalVar V) (t - t₀)
  have hv_ne := flatVarNN_ne_zero_of_pos (flatVar_pos_of_ne_zero hσ₀ hβ (sub_nonneg.mpr ht))
  have hev : (fun u ↦ flatCDF μ₀ σ₀ Rstar V t₀ u t) =ᶠ[𝓝 ξ]
      fun u ↦ (1 + TauCeti.Real.erf ((Real.log u - m) / √(2 * v))) / 2 := by
    filter_upwards [Ioi_mem_nhds hξ] with u hu
    rw [flatCDF_apply, flatLogNormalMeasure_apply, cdf_logNormalMeasure_eq _ hv_ne,
      ite_eq_right (not_le.mpr hu), coe_flatVarNN hβ (sub_nonneg.mpr ht)]
  have herf := (TauCeti.Real.hasDerivAt_erf ((Real.log ξ - m) / √(2 * v))).comp ξ
    (((Real.hasDerivAt_log hξ.ne').sub_const m).div_const _)
  refine (((herf.const_add 1).div_const 2).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [flatPDF_apply, logNormalPDFReal_of_pos hξ, coe_flatVarNN hβ (sub_nonneg.mpr ht)]
  have h2v_pos : 0 < 2 * v := mul_pos two_pos (flatVar_pos_of_ne_zero hσ₀ hβ (sub_nonneg.mpr ht))
  rw [show -((Real.log ξ - m) / √(2 * v)) ^ 2 = -(Real.log ξ - m) ^ 2 / (2 * v) by
      rw [div_pow, Real.sq_sqrt h2v_pos.le]; ring,
    show √(2 * π * v) = √π * √(2 * v) by
      rw [show 2 * π * v = π * (2 * v) by ring, Real.sqrt_mul Real.pi_pos.le]]
  field_simp [hξ.ne', (Real.sqrt_pos.mpr h2v_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- Counterexample (`prop:curved-rp-meas` erratum): the paper's printed `+` sign in
`eq:ode-quantile` (`L533`) is false in general. Using the flat log-normal solution
(`R _ := 0`, `V = 100`, `μ₀ = 0`, `σ₀ = 1`, `t₀ = 0`, `p = 1/2`, `t = 1`), all hypotheses hold
while `d/dt (log Q_{1/2}(1)) = -β` whereas the printed RHS equals `-3β` with `β > 0`. -/
theorem curved_quantile_ode_wrong_sign_counterexample :
    ¬ ∀ (R : ℝ → ℝ) (V t₀ : ℝ) (f₀ F₀ : ℝ → ℝ) (f F Q : ℝ → ℝ → ℝ) (p t : ℝ),
      IsAdmissibleGrowthVar R V → IsAdmissibleInitialPDF f₀ →
      (∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ) →
      IsIncomePDFSolution R V t₀ f₀ f F → IsIncomeCDFSolution R V t₀ F₀ F →
      0 ≤ t₀ → t₀ < t → p ∈ Set.Ioo (0 : ℝ) 1 → 0 < Q p t →
      (∀ᶠ τ in 𝓝 t, F (Q p τ) τ = p) → DifferentiableAt ℝ (Q p) t →
      DifferentiableAt ℝ (Function.uncurry F) (Q p t, t) →
      ((fun ξ ↦ f ξ t) =ᶠ[𝓝 (Q p t)] deriv (fun ξ ↦ F ξ t)) → 0 < f (Q p t) t →
      deriv (fun τ ↦ Real.log (Q p τ)) t =
        (infinitesimalMean R p - 2 * infinitesimalVar V) +
          infinitesimalVar V * Q p t * deriv (fun ξ ↦ f ξ t) (Q p t) / f (Q p t) t := by
  intro h
  let R : ℝ → ℝ := fun _ ↦ 0; let V : ℝ := 100; let β : ℝ := infinitesimalVar V
  let f₀ : ℝ → ℝ := logNormalPDFReal 0 (NNReal.mk (1 ^ 2) (sq_nonneg 1))
  let F₀ : ℝ → ℝ := fun x ↦ cdf (logNormalMeasure 0 (NNReal.mk (1 ^ 2) (sq_nonneg 1))) x
  let f : ℝ → ℝ → ℝ := flatPDF 0 1 0 V 0; let F : ℝ → ℝ → ℝ := flatCDF 0 1 0 V 0
  let Q : ℝ → ℝ → ℝ := quantileOfMeasure (flatLogNormalMeasure 0 1 0 V 0)
  have hβ_pos : 0 < β := infinitesimalVar_pos_iff.mpr (by norm_num [V])
  have hRV : IsAdmissibleGrowthVar R V := isAdmissibleGrowthVar_flat (by norm_num) (by norm_num)
  have hf₀_adm : IsAdmissibleInitialPDF f₀ :=
    isAdmissibleInitialPDF_logNormalPDFReal 0 fun h0 ↦ by
      have := congrArg NNReal.toReal h0; norm_num at this
  have hPDF := flatLogNormal_isIncomePDFSolution 0 (Rstar := 0) (V := V) (t₀ := 0) one_ne_zero
  have hCDF := flatLogNormal_isIncomeCDFSolution 0 (Rstar := 0) (V := V) (t₀ := 0) one_ne_zero
  have hF₀_int : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ := fun x hx ↦ by
    have h1 := ((isIncomePDFSolution_iff R V 0 f₀ f F).mp hPDF).1 x hx 0 le_rfl
    have h2 := ((isIncomeCDFSolution_iff R V 0 F₀ F).mp hCDF).2.1 x hx
    have h3 : (∫ ξ in (0 : ℝ)..x, f ξ 0) = ∫ ξ in (0 : ℝ)..x, f₀ ξ :=
      intervalIntegral.integral_congr fun ξ hξ ↦ ((isIncomePDFSolution_iff R V 0 f₀ f F).mp
        hPDF).2.2.1 ξ ((Set.uIcc_of_le hx ▸ hξ).1)
    linarith
  have hα0 : infinitesimalMean (fun _ ↦ 0) 0 = 0 := by simp [infinitesimalMean_apply]
  have hQ_eq : ∀ τ : ℝ, Q (1 / 2) τ = Real.exp (-β * τ) := fun τ ↦ by
    simpa [Q, hα0, β] using flatLogNormal_median 0 1 0 V 0 τ
  have hQ_pos : 0 < Q (1 / 2) 1 := by rw [hQ_eq]; positivity
  have hFQ : ∀ᶠ τ in 𝓝 (1 : ℝ), F (Q (1 / 2) τ) τ = 1 / 2 := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with τ (hτ : 0 < τ)
    have hv_ne := flatVarNN_ne_zero_of_pos (flatVar_pos_of_ne_zero one_ne_zero hβ_pos.le hτ.le)
    simp only [F, flatCDF_apply, flatLogNormalMeasure_apply, sub_zero,
      cdf_logNormalMeasure_eq _ hv_ne, hQ_eq τ, ite_eq_right (not_le.mpr (Real.exp_pos _)),
      Real.log_exp, flatMu_apply, β]
    simp [TauCeti.Real.erf_zero]
  have hQ_diff : DifferentiableAt ℝ (Q (1 / 2)) 1 := by
    rw [show Q (1 / 2) = fun τ ↦ Real.exp (-β * τ) from funext hQ_eq]
    exact (((hasDerivAt_id (1 : ℝ)).const_mul (-β)).exp).differentiableAt
  have hF_diff : DifferentiableAt ℝ (Function.uncurry F) (Q (1 / 2) 1, 1) := by
    let g : ℝ × ℝ → ℝ := fun z ↦
      (1 + TauCeti.Real.erf ((Real.log z.1 - (-β * z.2)) / √(2 * (1 + 2 * β * z.2)))) / 2
    have hev : Function.uncurry F =ᶠ[𝓝 (Q (1 / 2) 1, 1)] g := by
      filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hQ_pos, zero_lt_one⟩] with z hz
      have hv_ne :=
        flatVarNN_ne_zero_of_pos (flatVar_pos_of_ne_zero one_ne_zero hβ_pos.le hz.2.le)
      simp only [Function.uncurry, F, g, flatCDF_apply, flatLogNormalMeasure_apply, sub_zero,
        hα0, cdf_logNormalMeasure_eq _ hv_ne, ite_eq_right (not_le.mpr hz.1),
        coe_flatVarNN hβ_pos.le hz.2.le, flatMu_apply, flatVar_apply, β,
        zero_add, zero_sub, neg_mul, one_pow]
    have hv_pos : 0 < 2 * (1 + 2 * β * 1) := by positivity
    have hfst : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.1) (Q (1 / 2) 1, 1) := differentiableAt_fst
    have hsnd : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.2) (Q (1 / 2) 1, 1) := differentiableAt_snd
    have hnum : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ Real.log z.1 - -β * z.2)
        (Q (1 / 2) 1, 1) := (hfst.log hQ_pos.ne').sub (hsnd.const_mul (-β))
    have hden : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ √(2 * (1 + 2 * β * z.2)))
        (Q (1 / 2) 1, 1) := (((hsnd.const_mul (2 * β)).const_add 1).const_mul 2).sqrt hv_pos.ne'
    have harg : DifferentiableAt ℝ
        (fun z : ℝ × ℝ ↦ (Real.log z.1 - -β * z.2) / √(2 * (1 + 2 * β * z.2)))
        (Q (1 / 2) 1, 1) := by
      simpa only [div_eq_mul_inv] using hnum.fun_mul
        ((hasDerivAt_inv (Real.sqrt_pos.mpr hv_pos).ne').differentiableAt.fun_comp'
          (Q (1 / 2) 1, 1) hden)
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    simpa only [g, div_eq_mul_inv] using
      (((TauCeti.Real.differentiable_erf _).fun_comp' (Q (1 / 2) 1, 1) harg).const_add
        (1 : ℝ)).mul_const (2 : ℝ)⁻¹
  have hf_eq : (fun ξ ↦ f ξ 1) =ᶠ[𝓝 (Q (1 / 2) 1)] deriv (fun ξ ↦ F ξ 1) := by
    filter_upwards [Ioi_mem_nhds hQ_pos] with ξ hξ
    exact (hasDerivAt_flatCDF_x_local 0 1 0 V 0 one_ne_zero zero_le_one hξ).deriv.symm
  have hf_pos : 0 < f (Q (1 / 2) 1) 1 := by
    have hv_ne := flatVarNN_ne_zero_of_pos
      (flatVar_pos_of_ne_zero one_ne_zero hβ_pos.le (sub_nonneg.mpr zero_le_one))
    dsimp only [f]; rw [flatPDF_apply]; exact logNormalPDFReal_pos _ hv_ne hQ_pos
  have hprinted := h R V 0 f₀ F₀ f F Q (1 / 2) 1 hRV hf₀_adm hF₀_int hPDF hCDF le_rfl
    zero_lt_one (by norm_num) hQ_pos hFQ hQ_diff hF_diff hf_eq hf_pos
  have hrepaired := curved_quantile_ode hCDF zero_lt_one hQ_pos hFQ hQ_diff
    hF_diff hf_eq hf_pos.ne'
  have hderiv_log : deriv (fun τ ↦ Real.log (Q (1 / 2) τ)) 1 = -β := by
    rw [show (fun τ ↦ Real.log (Q (1 / 2) τ)) = fun τ ↦ -β * τ from
      funext fun τ ↦ by rw [hQ_eq, Real.log_exp]]; simp
  have hα : infinitesimalMean R (1 / 2) = 0 := by simp [R, infinitesimalMean_apply]
  rw [hderiv_log, hα] at hprinted hrepaired; linarith

/-! ### Lower-Percentile Income ODE (`prop:curved-rp-meas`, `eq:ode-income`) -/

private lemma tendsto_intervalIntegral_zero_right_local {φ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hInt : IntervalIntegrable φ volume 0 b) :
    Filter.Tendsto (fun ε ↦ ∫ ξ in (0 : ℝ)..ε, φ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlim0 := ((intervalIntegral.continuousOn_primitive_interval' hInt Set.left_mem_uIcc)
    0 Set.left_mem_uIcc).tendsto
  rw [intervalIntegral.integral_same] at hlim0
  refine hlim0.mono_left (nhdsWithin_le_of_mem ?_)
  filter_upwards [Ioo_mem_nhdsGT hb] with ε hε
  rw [Set.uIcc_of_le hb.le]; exact ⟨hε.1.le, hε.2.le⟩

private lemma tendsto_intervalIntegral_left_zero_right_local {φ : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hInt : IntervalIntegrable φ volume 0 q) :
    Filter.Tendsto (fun ε ↦ ∫ ξ in ε..q, φ ξ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ ξ in (0 : ℝ)..q, φ ξ)) := by
  have hsub : Filter.Tendsto (fun ε ↦ (∫ ξ in (0 : ℝ)..q, φ ξ) - ∫ ξ in (0 : ℝ)..ε, φ ξ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ ξ in (0 : ℝ)..q, φ ξ)) := by
    simpa only [sub_zero] using
      (tendsto_intervalIntegral_zero_right_local hq hInt).const_sub (∫ ξ in (0 : ℝ)..q, φ ξ)
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hq] with ε hε
  have hsub1 : Set.uIcc (0 : ℝ) ε ⊆ Set.uIcc 0 q := by
    rw [Set.uIcc_of_le hε.1.le, Set.uIcc_of_le hq.le]; exact Set.Icc_subset_Icc_right hε.2.le
  have hsub2 : Set.uIcc ε q ⊆ Set.uIcc 0 q := by
    rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le hq.le]; exact Set.Icc_subset_Icc_left hε.1.le
  linarith [intervalIntegral.integral_add_adjacent_intervals (hInt.mono_set hsub1)
    (hInt.mono_set hsub2)]

/-- ODE for lower-percentile income `I_p(t)` (`prop:curved-rp-meas`, `eq:ode-income`):
`d/dt I_p(t) = ∫₀^{Q_p(t)} α(F(x, t)) x f(x, t) dx - β Q_p(t)^2 f(Q_p(t), t)`. -/
theorem curved_lowerPercentileIncome_ode {R : ℝ → ℝ} {V t₀ : ℝ} {f₀ F₀ : ℝ → ℝ}
    {f F Q : ℝ → ℝ → ℝ} {p t : ℝ}
    (hRV : IsAdmissibleGrowthVar R V) (hPDF : IsIncomePDFSolution R V t₀ f₀ f F)
    (hCDF : IsIncomeCDFSolution R V t₀ F₀ F) (ht : t₀ < t) (hQ_pos : 0 < Q p t)
    (hFQ : ∀ᶠ τ in 𝓝 t, F (Q p τ) τ = p) (hQ_diff : DifferentiableAt ℝ (Q p) t)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ioi t₀))
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Ici 0 ×ˢ Set.Ioi t₀))
    (hFt_cont : ContinuousOn (Function.uncurry fun x τ ↦ deriv (F x) τ)
      (Set.Ici 0 ×ˢ Set.Ioi t₀))
    (hF_range : ∀ x ∈ Set.Icc (0 : ℝ) (Q p t), F x t ∈ Set.Icc (0 : ℝ) 1) :
    deriv (lowerPercentileIncome f Q p) t =
      (∫ x in (0 : ℝ)..Q p t, infinitesimalMean R (F x t) * x * f x t) -
        infinitesimalVar V * Q p t ^ 2 * f (Q p t) t := by
  let q : ℝ := Q p t; let δ : ℝ := (t - t₀) / 2; let B : ℝ := q + 1
  have hδ : 0 < δ := div_pos (sub_pos.mpr ht) two_pos
  have hrect_sub : Set.Icc 0 B ×ˢ Set.Icc (t - δ) (t + δ) ⊆ Set.Ici 0 ×ˢ Set.Ioi t₀ :=
    fun ⟨_, _⟩ ⟨hx, hτ⟩ ↦ ⟨hx.1, show t₀ < _ by dsimp only [δ] at hτ; linarith [hτ.1, ht]⟩
  have hQ_mem : ∀ᶠ τ in 𝓝 t, Q p τ ∈ Set.Icc 0 B :=
    (hQ_diff.continuousAt.tendsto.eventually
      (isOpen_Ioo.mem_nhds ⟨hQ_pos, by dsimp only [q, B]; linarith⟩)).mono
      fun _ hτ ↦ Set.Ioo_subset_Icc_self hτ
  have hFt_deriv : ∀ x ∈ Set.Icc 0 B, ∀ τ ∈ Set.Icc (t - δ) (t + δ),
      HasDerivAt (fun u ↦ F x u) (deriv (F x) τ) τ := fun x hx τ hτ ↦ by
    have hτ_gt : t₀ < τ := by dsimp only [δ] at hτ; linarith [hτ.1, ht]
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have h0 : HasDerivAt (F 0) 0 τ := (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hτ_gt) fun u hu ↦
          ((isIncomeCDFSolution_iff R V t₀ F₀ F).mp hCDF).2.2.1 u hu)
      simpa only [h0.deriv] using h0
    · exact (((isIncomeCDFSolution_iff R V t₀ F₀ F).mp hCDF).1 x hx_pos τ hτ_gt).1.hasDerivAt
  have hLeibniz := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (F := F) (Ft := fun x τ ↦ deriv (F x) τ) (s := Q p) (A := 0) (B := B) (δ := δ)
    (a := 0) (t₀ := t) (s' := deriv (Q p) t) hδ
    (hF_cont.mono hrect_sub) (hFt_cont.mono hrect_sub) hFt_deriv
    ⟨le_rfl, by dsimp only [B]; linarith⟩ hQ_mem hQ_diff.hasDerivAt
  have hQp_deriv : HasDerivAt (fun τ ↦ Q p τ * p - ∫ x in (0 : ℝ)..Q p τ, F x τ)
      (-∫ x in (0 : ℝ)..q, deriv (F x) t) t := by
    refine ((hQ_diff.hasDerivAt.mul_const p).sub hLeibniz).congr_deriv ?_
    rw [hFQ.self_of_nhds]
    change deriv (Q p) t * p - (p * deriv (Q p) t + ∫ x in (0 : ℝ)..q, deriv (F x) t) = _; ring
  have hev_Ip : lowerPercentileIncome f Q p =ᶠ[𝓝 t]
      fun τ ↦ Q p τ * p - ∫ x in (0 : ℝ)..Q p τ, F x τ := by
    filter_upwards [Ioi_mem_nhds ht, hQ_mem, hFQ] with τ (hτ : t₀ < τ) hQτ hFQτ
    exact lowerPercentileIncome_eq_sub_integral hQτ.1
      (fun x hx ↦ ((isIncomePDFSolution_iff R V t₀ f₀ f F).mp hPDF).1 x hx.1 τ hτ.le)
      hFQτ (hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ ⟨hξ.1, hτ⟩)
  rw [(hQp_deriv.congr_of_eventuallyEq hev_Ip).deriv, ← intervalIntegral.integral_neg]
  have hf_slice : ContinuousOn (fun ξ ↦ f ξ t) (Set.Ici 0) :=
    hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩
  have hF_slice : ContinuousOn (fun ξ ↦ F ξ t) (Set.Ici 0) :=
    hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩
  have hFt_slice : ContinuousOn (fun ξ ↦ deriv (F ξ) t) (Set.Ici 0) :=
    hFt_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩
  have hf_Ioi : ContinuousOn (fun ξ ↦ f ξ t) (Set.Ioi 0) := hf_slice.mono Set.Ioi_subset_Ici_self
  have hF_deriv_pos : ∀ ξ > 0, HasDerivAt (fun u ↦ F u t) (f ξ t) ξ := fun ξ hξ ↦
    (intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hξ.le]; exact hf_slice.mono Icc_subset_Ici_self))
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun y hy ↦ hf_Ioi.continuousAt (Ioi_mem_nhds hy)) ξ hξ)
      (hf_Ioi.continuousAt (Ioi_mem_nhds hξ))).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hξ) fun u (hu : 0 < u) ↦
        ((isIncomePDFSolution_iff R V t₀ f₀ f F).mp hPDF).1 u hu.le t ht.le)
  have hpde_pos : ∀ x > 0,
      -deriv (F x) t =
        infinitesimalMean R (F x t) * x * f x t - 2 * infinitesimalVar V * x * f x t -
          infinitesimalVar V * x ^ 2 * deriv (fun ξ ↦ f ξ t) x ∧
      DifferentiableAt ℝ (fun ξ ↦ f ξ t) x := fun x hx ↦ by
    have hcdf_x := ((isIncomeCDFSolution_iff R V t₀ F₀ F).mp hCDF).1 x hx t ht
    have hev_fx : (fun u ↦ f u t) =ᶠ[𝓝 x] deriv (fun u ↦ F u t) :=
      eventually_of_mem (Ioi_mem_nhds hx) fun u hu ↦ (hF_deriv_pos u hu).deriv.symm
    have hpde := hcdf_x.2.2.2; rw [(hF_deriv_pos x hx).deriv, hev_fx.deriv_eq.symm] at hpde
    exact ⟨by linarith, hcdf_x.2.2.1.congr_of_eventuallyEq hev_fx⟩
  by_cases hβ : infinitesimalVar V = 0
  · rw [hβ, zero_mul, zero_mul, sub_zero]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le ((Set.uIcc_of_le hQ_pos.le ▸ hx).1) with rfl | hx_pos
    · have h0 : deriv (F 0) t = 0 := ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦
          ((isIncomeCDFSolution_iff R V t₀ F₀ F).mp hCDF).2.2.1 u hu)).deriv
      rw [h0, neg_zero, mul_zero, zero_mul]
    · have := (hpde_pos x hx_pos).1; rw [hβ] at this; linarith
  · have hα_cont : ContinuousOn (fun x ↦ infinitesimalMean R (F x t) * x * f x t)
        (Set.Icc 0 q) :=
      (((contDiffOn_infinitesimalMean hRV).continuousOn.comp
        (hF_slice.mono Set.Icc_subset_Ici_self) hF_range).mul continuousOn_id).mul
        (hf_slice.mono Set.Icc_subset_Ici_self)
    have hFt_uIcc : IntervalIntegrable (fun x ↦ -deriv (F x) t) volume 0 q :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hQ_pos.le]; exact (hFt_slice.mono Set.Icc_subset_Ici_self).neg)
    have hα_uIcc : IntervalIntegrable (fun x ↦ infinitesimalMean R (F x t) * x * f x t)
        volume 0 q := (Set.uIcc_of_le hQ_pos.le ▸ hα_cont).intervalIntegrable
    have hf0_lim : Filter.Tendsto (fun ε ↦ infinitesimalVar V * ε ^ 2 * f ε t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hpow : Filter.Tendsto (fun ε : ℝ ↦ infinitesimalVar V * ε ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        ((continuous_const.mul (continuous_pow 2)).tendsto' 0 0
          (by simp)).mono_left nhdsWithin_le_nhds
      simpa only [zero_mul] using hpow.mul
        ((hf_slice 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
    have h_lim_rhs : Filter.Tendsto
        (fun ε ↦ (∫ x in ε..q, infinitesimalMean R (F x t) * x * f x t) -
          (infinitesimalVar V * q ^ 2 * f q t - infinitesimalVar V * ε ^ 2 * f ε t))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((∫ x in (0 : ℝ)..q, infinitesimalMean R (F x t) * x * f x t) -
          infinitesimalVar V * q ^ 2 * f q t)) := by
      simpa only [sub_zero] using
        (tendsto_intervalIntegral_left_zero_right_local hQ_pos hα_uIcc).sub
          (tendsto_const_nhds.sub hf0_lim)
    have h_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∫ x in ε..q, (-deriv (F x) t)) =
          (∫ x in ε..q, infinitesimalMean R (F x t) * x * f x t) -
            (infinitesimalVar V * q ^ 2 * f q t - infinitesimalVar V * ε ^ 2 * f ε t) := by
      filter_upwards [Ioo_mem_nhdsGT hQ_pos] with ε hε
      have hIcc_pos : ∀ x ∈ Set.uIcc ε q, 0 < x := fun x hx ↦
        lt_of_lt_of_le hε.1 (Set.uIcc_of_le hε.2.le ▸ hx).1
      have hIcc_sub : Set.uIcc ε q ⊆ Set.Icc 0 q := by
        rw [Set.uIcc_of_le hε.2.le]; exact Set.Icc_subset_Icc_left hε.1.le
      have hIci_sub : Set.uIcc ε q ⊆ Set.Ici 0 := hIcc_sub.trans Set.Icc_subset_Ici_self
      have hα_int := (hα_cont.mono hIcc_sub).intervalIntegrable (μ := volume)
      have h2β_int :
          IntervalIntegrable (fun x ↦ 2 * infinitesimalVar V * x * f x t) volume ε q :=
        ((continuousOn_const.mul continuousOn_id).mul
          (hf_slice.mono hIci_sub)).intervalIntegrable
      have hf'_cont : ContinuousOn (fun x ↦ deriv (fun ξ ↦ f ξ t) x) (Set.uIcc ε q) := by
        have h2 := ((contDiffOn_infinitesimalMean hRV).continuousOn.comp (hF_slice.mono hIci_sub)
          (fun x hx ↦ hF_range x (hIcc_sub hx))).sub
          (continuousOn_const (c := 2 * infinitesimalVar V))
        refine (((hFt_slice.mono hIci_sub).add ((h2.mul continuousOn_id).mul
          (hf_slice.mono hIci_sub))).div (continuousOn_const.mul (continuousOn_id.pow 2))
          fun x hx ↦ mul_ne_zero hβ (pow_ne_zero 2 (hIcc_pos x hx).ne')).congr fun x hx ↦ by
          have hx_pos := hIcc_pos x hx; have hpde := (hpde_pos x hx_pos).1
          dsimp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply,
            Pi.pow_apply, id_eq]
          field_simp [mul_ne_zero hβ (pow_ne_zero 2 hx_pos.ne')]; linarith
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun x ↦ infinitesimalVar V * x ^ 2) (v := fun x ↦ f x t)
        (u' := fun x ↦ 2 * infinitesimalVar V * x) (v' := fun x ↦ deriv (fun ξ ↦ f ξ t) x)
        (fun x _ ↦ by convert (hasDerivAt_pow 2 x).const_mul (infinitesimalVar V) using 1; ring)
        (fun x hx ↦ (hpde_pos x (hIcc_pos x hx)).2.hasDerivAt)
        ((continuousOn_const.mul continuousOn_id).intervalIntegrable) hf'_cont.intervalIntegrable
      have hdiff_int : IntervalIntegrable
          (fun x ↦ infinitesimalVar V * x ^ 2 * deriv (fun ξ ↦ f ξ t) x) volume ε q :=
        ((continuousOn_const.mul (continuousOn_id.pow 2)).mul hf'_cont).intervalIntegrable
      rw [intervalIntegral.integral_congr fun x hx ↦ (hpde_pos x (hIcc_pos x hx)).1,
        intervalIntegral.integral_sub (hα_int.sub h2β_int) hdiff_int,
        intervalIntegral.integral_sub hα_int h2β_int, hibp]
      ring
    exact tendsto_nhds_unique
      ((tendsto_intervalIntegral_left_zero_right_local hQ_pos hFt_uIcc).congr' h_ev) h_lim_rhs

/-! ### Mean-Income ODE (`eq:mean-ode`) and Non-Degenerate Witness -/

private lemma hasDerivAt_x_mul_deriv_sub {g g' g'' : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g' (g'' x) x) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun y ↦ y * g' y - g y) (x * g'' x) x :=
  (((hasDerivAt_id x).mul (hg' x hx)).sub (hg x hx)).congr_deriv
    (by simp only [id_eq, one_mul]; ring)

private lemma contra_x_mul_deriv_zero_right_pos {G G' : ℝ → ℝ}
    (hG_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt G (G' x) x)
    (hG_0 : Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    {L : ℝ} (hL_pos : 0 < L)
    (hG_lim : Filter.Tendsto (fun x ↦ x * G' x - G x) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    False := by
  have hG'_lim : Filter.Tendsto (fun x ↦ x * G' x) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    simpa only [add_zero] using (hG_lim.add hG_0).congr fun x ↦ by ring
  obtain ⟨m, hm_pos, hm_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hG'_lim.eventually (Ici_mem_nhds (by linarith : L / 2 < L)))
  let m₁ : ℝ := m / 2; have hm₁_pos : 0 < m₁ := by positivity
  let φ : ℝ → ℝ := fun x ↦ G x - (L / 2) * Real.log x
  have hφ_deriv : ∀ x > 0, HasDerivAt φ (G' x - (L / 2) * x⁻¹) x := fun x hx ↦
    (hG_deriv x hx).sub ((Real.hasDerivAt_log hx.ne').const_mul (L / 2))
  have hφ_mono : MonotoneOn φ (Set.Ioc 0 m₁) := monotoneOn_of_deriv_nonneg (convex_Ioc 0 m₁)
    (fun x hx ↦ (hφ_deriv x hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioc] at hx; exact (hφ_deriv x hx.1).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioc] at hx
      have hge : L / 2 ≤ x * G' x := hm_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
        dsimp only [m₁] at hx; linarith [hx.2], hx.1⟩
      rw [(hφ_deriv x hx.1).deriv, sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hx.1]; linarith)
  have hbound : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), G x ≤ φ m₁ + (L / 2) * Real.log x := by
    filter_upwards [Ioo_mem_nhdsGT hm₁_pos] with x hx
    have hle := hφ_mono (Set.Ioo_subset_Ioc_self hx) ⟨hm₁_pos, le_rfl⟩ hx.2.le
    change G x - (L / 2) * Real.log x ≤ φ m₁ at hle; linarith
  have hlog_bot := (tendsto_const_nhds (x := φ m₁)).add_atBot
    ((Filter.tendsto_const_mul_atBot_of_pos (by linarith : 0 < L / 2)).mpr
      Real.tendsto_log_nhdsGT_zero)
  obtain ⟨x, hx1, hx2, hx3⟩ := (hbound.and ((hlog_bot.eventually (Iio_mem_atBot (-1))).and
    (hG_0.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))))).exists
  linarith

private lemma tendsto_x_mul_deriv_sub_self_zero_right {g g' g'' : ℝ → ℝ}
    (hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x)
    (hg'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g' (g'' x) x)
    (hg''_int : IntegrableOn (fun x ↦ x * g'' x) (Set.Ioi 0))
    (hg_0 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Filter.Tendsto (fun x ↦ x * g' x - g x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let h : ℝ → ℝ := fun x ↦ x * g' x - g x
  have hint01 : IntervalIntegrable (fun x ↦ x * g'' x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hg''_int.mono_set Set.Ioc_subset_Ioi_self)
  let L₀ : ℝ := h 1 - ∫ u in (0 : ℝ)..1, u * g'' u
  have hh_lim : Filter.Tendsto h (nhdsWithin 0 (Set.Ioi 0)) (nhds L₀) := by
    have hbase : Filter.Tendsto (fun x ↦ L₀ + ∫ u in (0 : ℝ)..x, u * g'' u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L₀) := by
      simpa only [add_zero] using
        (tendsto_intervalIntegral_zero_right_local zero_lt_one hint01).const_add L₀
    refine hbase.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hx1 := hint01.mono_set (by
      rw [Set.uIcc_of_le hx.2.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_left hx.1.le)
    have h0x := hint01.mono_set (by
      rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right hx.2.le)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦
      hasDerivAt_x_mul_deriv_sub hg_deriv hg'_deriv
        (lt_of_lt_of_le hx.1 (Set.uIcc_of_le hx.2.le ▸ hu).1)) hx1
    have hsum := intervalIntegral.integral_add_adjacent_intervals h0x hx1
    dsimp only [L₀]; linarith
  have hL₀_zero : L₀ = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact contra_x_mul_deriv_zero_right_pos (G := fun x ↦ -g x) (G' := fun x ↦ -g' x)
        (fun x hx ↦ (hg_deriv x hx).neg) (by simpa only [neg_zero] using hg_0.neg)
        (neg_pos.mpr hneg) (hh_lim.neg.congr fun x ↦ by dsimp only [h]; ring)
    · exact contra_x_mul_deriv_zero_right_pos hg_deriv hg_0 hpos hh_lim
  rwa [hL₀_zero] at hh_lim

private lemma contra_x_mul_deriv_atTop_pos {G G' : ℝ → ℝ}
    (hG_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt G (G' x) x)
    (hG_top : Filter.Tendsto G Filter.atTop (nhds 0))
    {L : ℝ} (hL_pos : 0 < L)
    (hG_lim : Filter.Tendsto (fun x ↦ x * G' x - G x) Filter.atTop (nhds L)) :
    False := by
  have hG'_lim : Filter.Tendsto (fun x ↦ x * G' x) Filter.atTop (nhds L) := by
    simpa only [add_zero] using (hG_lim.add hG_top).congr fun x ↦ by ring
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hG'_lim.eventually (Ici_mem_nhds (by linarith : L / 2 < L)))
  let M : ℝ := max M₀ 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  let φ : ℝ → ℝ := fun x ↦ G x - (L / 2) * Real.log x
  have hφ_deriv : ∀ x > 0, HasDerivAt φ (G' x - (L / 2) * x⁻¹) x := fun x hx ↦
    (hG_deriv x hx).sub ((Real.hasDerivAt_log hx.ne').const_mul (L / 2))
  have hφ_mono : MonotoneOn φ (Set.Ici M) := monotoneOn_of_deriv_nonneg (convex_Ici M)
    (fun x hx ↦ (hφ_deriv x (lt_of_lt_of_le hM_pos hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (hφ_deriv x (lt_trans hM_pos hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx; have hx_pos := lt_trans hM_pos hx
      have hge := hM₀ x (le_trans (le_max_left M₀ 1) hx.le)
      rw [(hφ_deriv x hx_pos).deriv, sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hx_pos]; linarith)
  have hbound : ∀ᶠ x in Filter.atTop, φ M + (L / 2) * Real.log x ≤ G x := by
    filter_upwards [eventually_ge_atTop M] with x hx
    have hle := hφ_mono (Set.mem_Ici.mpr le_rfl) hx hx
    change φ M ≤ G x - (L / 2) * Real.log x at hle; linarith
  have hlog_top := (tendsto_const_nhds (x := φ M)).add_atTop
    ((Filter.tendsto_const_mul_atTop_of_pos (by linarith : 0 < L / 2)).mpr Real.tendsto_log_atTop)
  obtain ⟨x, hx1, hx2, hx3⟩ := (hbound.and ((hlog_top.eventually (Ioi_mem_atTop 1)).and
    (hG_top.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))))).exists
  linarith

private lemma tendsto_x_mul_deriv_sub_self_atTop {g g' g'' : ℝ → ℝ}
    (hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x)
    (hg'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g' (g'' x) x)
    (hg''_int : IntegrableOn (fun x ↦ x * g'' x) (Set.Ioi 0))
    (hg_top : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun x ↦ x * g' x - g x) Filter.atTop (nhds 0) := by
  let h : ℝ → ℝ := fun x ↦ x * g' x - g x
  have hh_lim : Filter.Tendsto h Filter.atTop (nhds (limUnder Filter.atTop h)) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
      (fun _ hx ↦ hasDerivAt_x_mul_deriv_sub hg_deriv hg'_deriv (lt_trans zero_lt_one hx))
      (hg''_int.mono_set (Set.Ioi_subset_Ioi zero_le_one))
  let L₁ : ℝ := limUnder Filter.atTop h
  have hL₁_zero : L₁ = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact contra_x_mul_deriv_atTop_pos (G := fun x ↦ -g x) (G' := fun x ↦ -g' x)
        (fun x hx ↦ (hg_deriv x hx).neg) (by simpa only [neg_zero] using hg_top.neg)
        (neg_pos.mpr hneg) (hh_lim.neg.congr fun x ↦ by dsimp only [h]; ring)
    · exact contra_x_mul_deriv_atTop_pos hg_deriv hg_top hpos hh_lim
  change Filter.Tendsto h Filter.atTop (nhds L₁) at hh_lim; rwa [hL₁_zero] at hh_lim

private lemma integrableOn_Ioi_of_integrableOn_mul_deriv {k k' : ℝ → ℝ}
    (hk_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt k (k' x) x)
    (hk'_int : IntegrableOn (fun x ↦ x * k' x) (Set.Ioi 0))
    (hk_top : Filter.Tendsto k Filter.atTop (nhds 0)) :
    IntegrableOn k (Set.Ioi 0) := by
  have hk_meas : AEStronglyMeasurable k (volume.restrict (Set.Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable
      (fun x hx ↦ (hk_deriv x hx).continuousAt.continuousWithinAt) measurableSet_Ioi
  have hw_int : IntegrableOn (fun y ↦ ‖y * k' y‖) (Set.Ioi 0) := hk'_int.norm
  let m : ℝ → ℝ := hw_int.aestronglyMeasurable.mk (fun y ↦ ‖y * k' y‖)
  have hm_meas : Measurable m := hw_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hm_ae : (fun y ↦ ‖y * k' y‖) =ᵐ[volume.restrict (Set.Ioi 0)] m :=
    hw_int.aestronglyMeasurable.ae_eq_mk
  let F : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ if x < y then ENNReal.ofReal (‖m y‖ / y) else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((hm_meas.norm.comp measurable_snd).div measurable_snd).ennreal_ofReal measurable_const
  have hk_enorm_le : ∀ x ∈ Set.Ioi (0 : ℝ), ‖k x‖ₑ ≤ ∫⁻ y in Set.Ioi 0, F x y := fun x hx ↦ by
    have hk'_int_x : IntegrableOn k' (Set.Ioi x) := by
      have hk'_meas : AEStronglyMeasurable k' (volume.restrict (Set.Ioi x)) := by
        refine (((continuousOn_inv₀.mono fun y hy ↦ (lt_trans hx hy).ne').aestronglyMeasurable
          measurableSet_Ioi).mul
          (hk'_int.mono_set (Set.Ioi_subset_Ioi hx.le)).aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        dsimp only [Pi.mul_apply]; field_simp [(lt_trans hx hy).ne']
      refine ((hw_int.mono_set (Set.Ioi_subset_Ioi hx.le)).const_mul x⁻¹).mono' hk'_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy_pos : 0 < y := lt_trans hx hy
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hy_pos]
      calc |k' y| = y⁻¹ * (y * |k' y|) := by field_simp [hy_pos.ne']
        _ ≤ x⁻¹ * (y * |k' y|) := mul_le_mul_of_nonneg_right (inv_anti₀ hx hy.le) (by positivity)
    have hftc : ∫ y in Set.Ioi x, k' y = -k x := by
      simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun y hy ↦ hk_deriv y (lt_of_lt_of_le hx hy)) hk'_int_x hk_top
    have hnorm : ‖k x‖ₑ ≤ ∫⁻ y in Set.Ioi x, ‖k' y‖ₑ := by
      rw [← eNorm_neg, ← hftc]; exact eNorm_integral_le_lintegral_eNorm _
    refine hnorm.trans ?_
    have hsub_ae : (fun y ↦ ‖k' y‖ₑ) =ᵐ[volume.restrict (Set.Ioi x)]
        fun y ↦ ENNReal.ofReal (‖m y‖ / y) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioi_subset_Ioi hx.le) hm_ae,
        ae_restrict_mem measurableSet_Ioi] with y hy_m hy
      have hy_pos : 0 < y := lt_trans hx hy
      rw [Real.eNorm_eq_ofReal_abs, show ‖m y‖ = y * |k' y| by
          rw [← hy_m, norm_norm, Real.norm_eq_abs, abs_mul, abs_of_pos hy_pos],
        mul_div_cancel_left₀ _ hy_pos.ne']
    rw [lintegral_congr_ae hsub_ae,
      show Set.Ioi x = Set.Ioi x ∩ Set.Ioi 0 from (Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi
        hx.le)).symm, ← setLIntegral_indicator (measurableSet_Ioi (a := x))]
    refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun y _ ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Ioi, F]; split_ifs <;> [exact le_rfl; exact zero_le]
  have hle1 : (∫⁻ x in Set.Ioi 0, ‖k x‖ₑ) ≤ ∫⁻ x in Set.Ioi 0, ∫⁻ y in Set.Ioi 0, F x y :=
    setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hk_enorm_le)
  have heq2 : ∫⁻ y in Set.Ioi 0, ∫⁻ x in Set.Ioi 0, F x y = ∫⁻ y in Set.Ioi 0, ‖y * k' y‖ₑ := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ by
      have heq : (fun x ↦ F x y) = (Set.Iio y).indicator (fun _ ↦ ENNReal.ofReal (‖m y‖ / y)) :=
        funext fun x ↦ by simp [F, Set.indicator_apply]
      rw [heq, setLIntegral_indicator measurableSet_Iio, setLIntegral_const,
        show Set.Iio y ∩ Set.Ioi 0 = Set.Ioo 0 y from Set.inter_comm _ _, Real.volume_Ioo,
        sub_zero, ← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) hy.le),
        div_mul_cancel₀ _ hy.ne']]
    refine lintegral_congr_ae (hm_ae.mono fun y hy ↦ ?_)
    dsimp only; rw [← hy, norm_norm, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  exact ⟨hk_meas, (hle1.trans_eq ((lintegral_lintegral_swap hF_meas.aemeasurable).trans
    heq2)).trans_lt hk'_int.2⟩

/-- Mean-income ODE (`eq:mean-ode`, `income_ineq.tex:585-615`), proved without adding any
`x^3 f' → 0` boundary condition: the boundary relation `x g'(x) - g(x) → 0` at `0⁺` and `∞`
for `g(x) = x^2 f(x, t)` is derived from `(x g' - g)' = x g'' ∈ L¹(0, ∞)` and `g → 0`. -/
private lemma integral_x_mul_deriv_t_eq {R : ℝ → ℝ} {V t₀ : ℝ} {f₀ : ℝ → ℝ}
    {f F : ℝ → ℝ → ℝ} {t : ℝ}
    (hRV : IsAdmissibleGrowthVar R V) (hPDF : IsIncomePDFSolution R V t₀ f₀ f F) (ht : t₀ < t)
    (hF_range : ∀ x > 0, F x t ∈ Set.Icc (0 : ℝ) 1)
    (hC2 : ContDiffOn ℝ 2 (fun ξ ↦ f ξ t) (Set.Ioi 0))
    (hLim0 : Filter.Tendsto (fun x ↦ x ^ 2 * f x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hLimTop : Filter.Tendsto (fun x ↦ x ^ 2 * f x t) Filter.atTop (nhds 0))
    (hInt_drift : IntegrableOn
      (fun x ↦ x * deriv (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t) x) (Set.Ioi 0))
    (hInt_diff : IntegrableOn
      (fun x ↦ x * deriv (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t)) x) (Set.Ioi 0)) :
    ∫ x in Set.Ioi 0, x * deriv (f x) t =
      ∫ x in Set.Ioi 0, infinitesimalMean R (F x t) * x * f x t := by
  let k : ℝ → ℝ := fun x ↦ infinitesimalMean R (F x t) * x * f x t
  let d : ℝ → ℝ := fun x ↦ deriv (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t)) x
  have hpde := (isIncomePDFSolution_iff R V t₀ f₀ f F).mp hPDF |>.2.1
  have hsplit : ∫ x in Set.Ioi 0, x * deriv (f x) t =
      -(∫ x in Set.Ioi 0, x * deriv k x) + ∫ x in Set.Ioi 0, x * d x := by
    have hcongr : Set.EqOn (fun x ↦ x * deriv (f x) t)
        (fun x ↦ x * d x - x * deriv k x) (Set.Ioi 0) := fun x hx ↦ by
      have h1 := (hpde x hx t ht).2.2.2.2; change deriv (f x) t + deriv k x = d x at h1
      linarith [show x * deriv (f x) t = x * (d x - deriv k x) by rw [← h1]; ring]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hInt_diff hInt_drift]; ring
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ), ‖infinitesimalMean R (F x t)‖ ≤ M := by
    obtain ⟨p₀, _, hp₀⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
      (continuous_norm.comp_continuousOn (contDiffOn_infinitesimalMean hRV).continuousOn)
    exact ⟨‖infinitesimalMean R p₀‖, fun x hx ↦ isMaxOn_iff.mp hp₀ (F x t) (hF_range x hx)⟩
  have hk_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt k (deriv k x) x :=
    fun x hx ↦ (hpde x hx t ht).2.1.hasDerivAt
  have hxk_lim : ∀ {l : Filter ℝ}, (∀ᶠ x in l, 0 < x) →
      Filter.Tendsto (fun x ↦ x ^ 2 * f x t) l (nhds 0) →
      Filter.Tendsto (fun x ↦ x * k x) l (nhds 0) := fun hpos hlim ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hlim).const_mul M)
      (.of_forall fun _ ↦ norm_nonneg _)
      (hpos.mono fun x hx ↦ by
        rw [show x * k x = infinitesimalMean R (F x t) * (x ^ 2 * f x t) by dsimp only [k]; ring,
          norm_mul]
        exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)))
  have hxk_0 := hxk_lim (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))) hLim0
  have hxk_top := hxk_lim (eventually_gt_atTop 0) hLimTop
  have hk_top : Filter.Tendsto k Filter.atTop (nhds 0) := by
    refine (by simpa using tendsto_inv_atTop_zero.mul hxk_top :
      Filter.Tendsto (fun x : ℝ ↦ x⁻¹ * (x * k x)) Filter.atTop (nhds 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
  have hk_int := integrableOn_Ioi_of_integrableOn_mul_deriv hk_deriv hInt_drift hk_top
  have hdrift_eq : ∫ x in Set.Ioi 0, x * deriv k x = -∫ x in Set.Ioi 0, k x := by
    have hsum_int : IntegrableOn ((fun _ ↦ (1 : ℝ)) * k + id * deriv k) (Set.Ioi 0) :=
      (hk_int.add hInt_drift).congr_fun
        (fun x _ ↦ by dsimp only [k]; simp [id_eq]) measurableSet_Ioi
    have h_sub := integral_Ioi_deriv_mul_eq_sub
      (u := id) (u' := fun _ ↦ (1 : ℝ)) (v := k) (v' := deriv k) (a := 0) (a' := 0) (b' := 0)
      (fun x _ ↦ hasDerivAt_id x) hk_deriv hsum_int
      (by simpa [Pi.mul_def] using hxk_0) (by simpa [Pi.mul_def] using hxk_top)
    have hadd : ∫ x in Set.Ioi 0, (1 * k x + id x * deriv k x) =
        (∫ x in Set.Ioi 0, k x) + ∫ x in Set.Ioi 0, x * deriv k x := by
      rw [← integral_add hk_int hInt_drift]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        dsimp only [k, id_eq]; rw [one_mul]
    change (∫ x in Set.Ioi 0, (1 * k x + id x * deriv k x)) = 0 - 0 at h_sub; linarith
  have hdiff_eq : ∫ x in Set.Ioi 0, x * d x = 0 := by
    by_cases hβ : infinitesimalVar V = 0
    · rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ)) fun x _ ↦ by
        dsimp only [d]; rw [hβ]; simp only [zero_mul, deriv_const', mul_zero], integral_zero]
    · let g : ℝ → ℝ := fun ξ ↦ ξ ^ 2 * f ξ t
      have hg_C2 : ContDiffOn ℝ 2 g (Set.Ioi 0) := (contDiffOn_id.pow 2).mul hC2
      have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (deriv g x) x := fun x hx ↦
        ((hg_C2.differentiableOn (by norm_num) x hx).differentiableAt
          (Ioi_mem_nhds hx)).hasDerivAt
      have hg'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv g) (deriv (deriv g) x) x :=
        fun x hx ↦ (((hg_C2.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
          one_ne_zero x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
      have hd_eq : Set.EqOn d (fun x ↦ infinitesimalVar V * deriv (deriv g) x) (Set.Ioi 0) :=
        fun x _ ↦ by
          have hev : (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t) =
              fun ξ ↦ infinitesimalVar V * g ξ := funext fun ξ ↦ by dsimp only [g]; ring
          dsimp only [d]
          rw [show deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t) =
              fun ξ ↦ infinitesimalVar V * deriv g ξ from
            funext fun ξ ↦ by rw [hev, deriv_const_mul_field], deriv_const_mul_field]
      have hg''_int : IntegrableOn (fun x ↦ x * deriv (deriv g) x) (Set.Ioi 0) :=
        IntegrableOn.congr_fun (hInt_diff.const_mul (infinitesimalVar V)⁻¹) (fun x hx ↦ by
          change (infinitesimalVar V)⁻¹ * (x * d x) = x * deriv (deriv g) x
          rw [hd_eq hx]; field_simp [hβ]) measurableSet_Ioi
      have h_int_g'' : ∫ x in Set.Ioi 0, x * deriv (deriv g) x = 0 := by
        simpa only [zero_mul, one_mul, zero_add, sub_zero] using integral_Ioi_deriv_mul_eq_sub
          (u := fun _ ↦ (1 : ℝ)) (u' := fun _ ↦ (0 : ℝ))
          (v := fun y ↦ y * deriv g y - g y) (v' := fun x ↦ x * deriv (deriv g) x)
          (a := 0) (a' := 0) (b' := 0) (fun x _ ↦ hasDerivAt_const x (1 : ℝ))
          (fun _ hx ↦ hasDerivAt_x_mul_deriv_sub hg_deriv hg'_deriv hx)
          (hg''_int.congr_fun (fun x _ ↦ by simp) measurableSet_Ioi)
          (by simpa [Pi.mul_def] using
            tendsto_x_mul_deriv_sub_self_zero_right hg_deriv hg'_deriv hg''_int hLim0)
          (by simpa [Pi.mul_def] using
            tendsto_x_mul_deriv_sub_self_atTop hg_deriv hg'_deriv hg''_int hLimTop)
      rw [setIntegral_congr_fun measurableSet_Ioi
        (g := fun x ↦ infinitesimalVar V * (x * deriv (deriv g) x))
        (fun x hx ↦ by dsimp only; rw [hd_eq hx]; ring), integral_const_mul, h_int_g'', mul_zero]
  rw [hsplit, hdrift_eq, hdiff_eq, neg_neg, add_zero]

/-- Mean-income ODE (`eq:mean-ode`, `income_ineq.tex:585-615`), proved without adding any
`x^3 f' → 0` boundary condition: the boundary relation `x g'(x) - g(x) → 0` at `0⁺` and `∞`
for `g(x) = x^2 f(x, t)` is derived from `(x g' - g)' = x g'' ∈ L¹(0, ∞)` and `g → 0`. -/
theorem curved_mean_ode {R : ℝ → ℝ} {V t₀ : ℝ} {f₀ : ℝ → ℝ} {f F : ℝ → ℝ → ℝ} {t : ℝ}
    (hRV : IsAdmissibleGrowthVar R V) (hPDF : IsIncomePDFSolution R V t₀ f₀ f F) (ht : t₀ < t)
    (hF_range : ∀ x > 0, F x t ∈ Set.Icc (0 : ℝ) 1)
    (hC2 : ContDiffOn ℝ 2 (fun ξ ↦ f ξ t) (Set.Ioi 0))
    (hLim0 : Filter.Tendsto (fun x ↦ x ^ 2 * f x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hLimTop : Filter.Tendsto (fun x ↦ x ^ 2 * f x t) Filter.atTop (nhds 0))
    (hInt_drift : IntegrableOn
      (fun x ↦ x * deriv (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t) x) (Set.Ioi 0))
    (hInt_diff : IntegrableOn
      (fun x ↦ x * deriv (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t)) x) (Set.Ioi 0))
    (hLeibniz : HasDerivAt (fun τ ↦ ∫ x in Set.Ioi 0, x * f x τ)
      (∫ x in Set.Ioi 0, x * deriv (f x) t) t) :
    deriv (fun τ ↦ ∫ x in Set.Ioi 0, x * f x τ) t =
      ∫ x in Set.Ioi 0, infinitesimalMean R (F x t) * x * f x t := by
  rw [hLeibniz.deriv]
  exact integral_x_mul_deriv_t_eq hRV hPDF ht hF_range hC2 hLim0 hLimTop hInt_drift hInt_diff

private lemma abs_log_sub_le (m : ℝ) {x : ℝ} (hx : 0 < x) :
    |Real.log x - m| ≤ Real.exp (-m) * x + Real.exp m * x⁻¹ := by
  have h1 : Real.exp (Real.log x - m) = Real.exp (-m) * x := by
    rw [Real.exp_sub, Real.exp_log hx, Real.exp_neg, div_eq_mul_inv, mul_comm]
  have h2 : Real.exp (-(Real.log x - m)) = Real.exp m * x⁻¹ := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hx, div_eq_mul_inv]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [Real.add_one_le_exp (-(Real.log x - m)), Real.exp_pos (Real.log x - m)]
  · linarith [Real.add_one_le_exp (Real.log x - m), Real.exp_pos (-(Real.log x - m))]

private lemma continuousAt_logNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (logNormalPDFReal m v) x := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine (((continuousAt_id.mul continuousAt_const).inv₀
      (mul_ne_zero hx.ne' (Real.sqrt_pos.mpr (by positivity)).ne')).mul
    (Real.continuous_exp.continuousAt.comp (((((Real.continuousAt_log hx.ne').sub
      continuousAt_const).pow 2).neg).div_const _))).congr
    (eventually_of_mem (Ioi_mem_nhds hx) fun _ hu ↦ (logNormalPDFReal_of_pos hu m v).symm)

private lemma integrableOn_rpow_mul_logNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (q : ℝ) :
    IntegrableOn (fun x ↦ x ^ q * logNormalPDFReal m v x) (Set.Ioi 0) := by
  have hint := integrable_rpow_logNormalMeasure m v q
  rw [logNormalMeasure_eq_withDensity m hv,
    integrable_withDensity_iff (measurable_logNormalPDF m v)
      (ae_of_all _ fun x ↦ by rw [logNormalPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)] at hint
  exact (hint.congr (.of_forall fun x ↦ by dsimp only; rw [toReal_logNormalPDF])).integrableOn

private lemma integrableOn_x_mul_log_pow_logNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (j : ℕ) :
    IntegrableOn (fun x ↦ x * (Real.log x - m) ^ j * logNormalPDFReal m v x) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ x * (Real.log x - m) ^ j * logNormalPDFReal m v x)
      (volume.restrict (Set.Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun x (hx : 0 < x) ↦
      ((continuousAt_id.mul (((Real.continuousAt_log hx.ne').sub
        (continuousAt_const (y := m))).pow j)).mul
        (continuousAt_logNormalPDFReal m hv hx)).continuousWithinAt) measurableSet_Ioi
  refine (((integrableOn_rpow_mul_logNormalPDFReal m hv (1 + (j : ℝ))).const_mul
      ((2 * Real.exp (-m)) ^ j)).add
    ((integrableOn_rpow_mul_logNormalPDFReal m hv (1 - (j : ℝ))).const_mul
      ((2 * Real.exp m) ^ j))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hf_nn := logNormalPDFReal_nonneg m v x
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx, abs_pow, abs_of_nonneg hf_nn]
  let a := Real.exp (-m) * x; let b := Real.exp m * x⁻¹
  have hab : |Real.log x - m| ^ j ≤ 2 ^ j * (a ^ j + b ^ j) := by
    have hmax : (max a b) ^ j ≤ a ^ j + b ^ j := by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (by dsimp [a]; positivity)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (by dsimp [b]; positivity)
    calc |Real.log x - m| ^ j ≤ (2 * max a b) ^ j := pow_le_pow_left₀ (abs_nonneg _)
          ((abs_log_sub_le m hx).trans (by linarith [le_max_left a b, le_max_right a b])) j
      _ = 2 ^ j * (max a b) ^ j := mul_pow 2 (max a b) j
      _ ≤ 2 ^ j * (a ^ j + b ^ j) := by gcongr
  calc x * |Real.log x - m| ^ j * logNormalPDFReal m v x
      ≤ x * (2 ^ j * (a ^ j + b ^ j)) * logNormalPDFReal m v x := by gcongr
    _ = (2 * Real.exp (-m)) ^ j * (x ^ (1 + (j : ℝ)) * logNormalPDFReal m v x) +
          (2 * Real.exp m) ^ j * (x ^ (1 - (j : ℝ)) * logNormalPDFReal m v x) := by
        have hr1 : x * x ^ j = x ^ (1 + (j : ℝ)) := by
          rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_natCast]
        have hr2 : x * (x⁻¹) ^ j = x ^ (1 - (j : ℝ)) := by
          rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
        dsimp only [a, b]; simp only [mul_pow]; rw [← hr1, ← hr2]; ring

private lemma tendsto_x_sq_mul_logNormalPDFReal_zero_and_top (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Filter.Tendsto (fun x ↦ x ^ 2 * logNormalPDFReal m v x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (fun x ↦ x ^ 2 * logNormalPDFReal m v x) Filter.atTop (nhds 0) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let s : ℝ := √(2 * π * (v : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hbd0 : ∀ {x : ℝ}, 0 < x → x ^ 2 * logNormalPDFReal m v x ≤ s⁻¹ * x := fun {x} hx ↦ by
    rw [logNormalPDFReal_of_pos hx]
    have hexp : Real.exp (-(Real.log x - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have heq : x ^ 2 * ((x * s)⁻¹ * Real.exp (-(Real.log x - m) ^ 2 / (2 * (v : ℝ)))) =
        s⁻¹ * x * Real.exp (-(Real.log x - m) ^ 2 / (2 * (v : ℝ))) := by
      field_simp [hx.ne', hs_pos.ne']
    rw [heq]; nlinarith [show 0 ≤ s⁻¹ * x by positivity]
  have hbdTop : ∀ {x : ℝ}, 0 < x →
      x ^ 2 * logNormalPDFReal m v x ≤ (s⁻¹ * Real.exp (2 * m + 2 * (v : ℝ))) * x⁻¹ :=
    fun {x} hx ↦ by
      let y : ℝ := Real.log x - m
      have hexp : Real.exp (2 * y) * Real.exp (-y ^ 2 / (2 * (v : ℝ))) ≤
          Real.exp (2 * (v : ℝ)) := by
        rw [← Real.exp_add, neg_div, ← sub_eq_add_neg]; apply Real.exp_le_exp.mpr
        have hsq : 0 ≤ (y - 2 * (v : ℝ)) ^ 2 / (2 * (v : ℝ)) := by positivity
        linarith [show 2 * (v : ℝ) - (2 * y - y ^ 2 / (2 * (v : ℝ))) =
          (y - 2 * (v : ℝ)) ^ 2 / (2 * (v : ℝ)) by field_simp [hv_pos.ne']; ring]
      have hpre : x ^ 2 * (x * s)⁻¹ = s⁻¹ * Real.exp (2 * m) * x⁻¹ * Real.exp (2 * y) := by
        have hx2 : x ^ 2 = Real.exp (2 * m) * Real.exp (2 * y) := by
          rw [← Real.exp_add, show 2 * m + 2 * y = Real.log x * 2 by dsimp [y]; ring,
            Real.exp_mul, Real.exp_log hx, Real.rpow_two]
        calc x ^ 2 * (x * s)⁻¹ = s⁻¹ * (x ^ 2 * x⁻¹) := by field_simp [hx.ne', hs_pos.ne']
          _ = s⁻¹ * Real.exp (2 * m) * x⁻¹ * Real.exp (2 * y) := by rw [hx2]; ring
      rw [logNormalPDFReal_of_pos hx]
      calc x ^ 2 * ((x * s)⁻¹ * Real.exp (-y ^ 2 / (2 * (v : ℝ))))
          = s⁻¹ * Real.exp (2 * m) * x⁻¹ *
              (Real.exp (2 * y) * Real.exp (-y ^ 2 / (2 * (v : ℝ)))) := by
            rw [← mul_assoc, hpre]; ring
        _ ≤ s⁻¹ * Real.exp (2 * m) * x⁻¹ * Real.exp (2 * (v : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (s⁻¹ * Real.exp (2 * m + 2 * (v : ℝ))) * x⁻¹ := by rw [Real.exp_add]; ring
  have hnn : ∀ x : ℝ, 0 ≤ x ^ 2 * logNormalPDFReal m v x := fun x ↦
    mul_nonneg (sq_nonneg x) (logNormalPDFReal_nonneg m v x)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds)
      (.of_forall hnn) (eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ hbd0 hx),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using
        tendsto_inv_atTop_zero.const_mul (s⁻¹ * Real.exp (2 * m + 2 * (v : ℝ))))
      (.of_forall hnn) (eventually_of_mem (eventually_gt_atTop (0 : ℝ)) fun _ hx ↦ hbdTop hx)⟩

private lemma hasDerivAt_x_mul_logNormal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun u ↦ u * logNormalPDFReal m v u)
      (-((Real.log ξ - m) / (v : ℝ)) * logNormalPDFReal m v ξ) ξ := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let c : ℝ := (√(2 * π * (v : ℝ)))⁻¹
  have hev : (fun u ↦ u * logNormalPDFReal m v u) =ᶠ[𝓝 ξ]
      fun u ↦ c * Real.exp (-(Real.log u - m) ^ 2 / (2 * (v : ℝ))) := by
    filter_upwards [Ioi_mem_nhds hξ] with u hu
    rw [logNormalPDFReal_of_pos hu, mul_inv, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hu.ne', one_mul]
  have harg : HasDerivAt (fun u ↦ -(Real.log u - m) ^ 2 / (2 * (v : ℝ)))
      (-((2 * (Real.log ξ - m)) * ξ⁻¹) / (2 * (v : ℝ))) ξ := by
    simpa [Pi.neg_def] using
      ((((Real.hasDerivAt_log hξ.ne').sub_const m).pow 2).neg).div_const (2 * (v : ℝ))
  refine ((harg.exp.const_mul c).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [logNormalPDFReal_of_pos hξ]; dsimp only [c]; field_simp [hξ.ne', hv_pos.ne']

private lemma hasDerivAt_deriv_x_sq_mul_logNormal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (deriv (fun u ↦ u ^ 2 * logNormalPDFReal m v u))
      (logNormalPDFReal m v ξ * (-1 / (v : ℝ) - (Real.log ξ - m) / (v : ℝ) +
        (Real.log ξ - m) ^ 2 / (v : ℝ) ^ 2)) ξ := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hd_sq : ∀ {u : ℝ}, 0 < u → HasDerivAt (fun z ↦ z ^ 2 * logNormalPDFReal m v z)
      (u * logNormalPDFReal m v u * (1 - (Real.log u - m) / (v : ℝ))) u := fun {u} hu ↦
    (((hasDerivAt_id u).mul (hasDerivAt_x_mul_logNormal m hv hu)).congr_of_eventuallyEq
      (.of_forall fun z ↦ by dsimp; ring)).congr_deriv (by simp only [id_eq, one_mul]; ring)
  have hev : deriv (fun u ↦ u ^ 2 * logNormalPDFReal m v u) =ᶠ[𝓝 ξ]
      fun u ↦ (u * logNormalPDFReal m v u) * (1 - (Real.log u - m) / (v : ℝ)) :=
    eventually_of_mem (Ioi_mem_nhds hξ) fun _ hu ↦ (hd_sq hu).deriv
  have hfac : HasDerivAt (fun u ↦ 1 - (Real.log u - m) / (v : ℝ)) (-(ξ⁻¹ / (v : ℝ))) ξ := by
    simpa [Pi.sub_def] using
      (hasDerivAt_const ξ (1 : ℝ)).sub (((Real.hasDerivAt_log hξ.ne').sub_const m).div_const _)
  refine (((hasDerivAt_x_mul_logNormal m hv hξ).mul hfac).congr_of_eventuallyEq
    hev).congr_deriv ?_
  field_simp [hξ.ne', hv_pos.ne']; ring

/-- Non-degenerate joint witness (`V = 100 > 0`, `R_* = 5 > 0`, `σ₀ = 1`) at `t = 1` verifying all
hypotheses of `curved_mean_ode`, the boundary conditions `x^2 f(x, 1) → 0` at `0⁺` and `∞`,
and the resulting mean-income ODE `d/dt E[X(1)] = ∫₀^∞ α(F(x, 1)) x f(x, 1) dx`. -/
theorem curved_mean_ode_witness :
    let R : ℝ → ℝ := fun _ ↦ 5; let V : ℝ := 100; let t₀ : ℝ := 0
    let f₀ : ℝ → ℝ := logNormalPDFReal 0 1
    let f : ℝ → ℝ → ℝ := flatPDF 0 1 5 100 0; let F : ℝ → ℝ → ℝ := flatCDF 0 1 5 100 0
    0 < infinitesimalVar V ∧ IsAdmissibleGrowthVar R V ∧ IsAdmissibleInitialPDF f₀ ∧
      IsIncomePDFSolution R V t₀ f₀ f F ∧
      Filter.Tendsto (fun x ↦ x ^ 2 * f x 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun x ↦ x ^ 2 * f x 1) Filter.atTop (nhds 0) ∧
      deriv (fun τ ↦ ∫ x in Set.Ioi 0, x * f x τ) 1 =
        ∫ x in Set.Ioi 0, infinitesimalMean R (F x 1) * x * f x 1 := by
  intro R V t₀ f₀ f F
  let α : ℝ := infinitesimalMean (fun _ ↦ 5) 0; let β : ℝ := infinitesimalVar 100
  have hβ_pos : 0 < β := infinitesimalVar_pos_iff.mpr (by norm_num)
  have hRV : IsAdmissibleGrowthVar R V := isAdmissibleGrowthVar_flat (by norm_num) (by norm_num)
  have hf₀_eq : f₀ = logNormalPDFReal 0 (NNReal.mk (1 ^ 2) (sq_nonneg 1)) := by
    dsimp only [f₀]; congr 1; ext; norm_num
  have hf₀_adm : IsAdmissibleInitialPDF f₀ := hf₀_eq ▸ isAdmissibleInitialPDF_logNormalPDFReal 0
    fun h0 ↦ by have := congrArg NNReal.toReal h0; norm_num at this
  have hPDF : IsIncomePDFSolution R V t₀ f₀ f F :=
    hf₀_eq ▸ flatLogNormal_isIncomePDFSolution 0 (σ₀ := 1) one_ne_zero
  let m₁ : ℝ := flatMu 0 α β 1; let v₁ : ℝ≥0 := flatVarNN 1 β 1
  have hv₁_ne : v₁ ≠ 0 :=
    flatVarNN_ne_zero_of_pos (flatVar_pos_of_ne_zero one_ne_zero hβ_pos.le zero_le_one)
  have hf1_eq : (fun x ↦ f x 1) = logNormalPDFReal m₁ v₁ :=
    funext fun x ↦ by simp only [f, flatPDF_apply, sub_zero, m₁, v₁, α, β]
  have hlim := tendsto_x_sq_mul_logNormalPDFReal_zero_and_top m₁ hv₁_ne
  rw [← hf1_eq] at hlim
  have hF_range : ∀ x > 0, F x 1 ∈ Set.Icc (0 : ℝ) 1 := fun x _ ↦ by
    dsimp only [F]; rw [flatCDF_apply]; exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have hC2 : ContDiffOn ℝ 2 (fun ξ ↦ f ξ 1) (Set.Ioi 0) := by
    rw [hf1_eq]
    have hv_pos : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁_ne)
    refine ContDiffOn.congr (fun ξ (hξ : 0 < ξ) ↦
      (((contDiffAt_id.mul contDiffAt_const).inv
        (mul_ne_zero hξ.ne' (Real.sqrt_pos.mpr (by positivity)).ne')).mul
        (((((Real.contDiffAt_log.mpr hξ.ne').sub contDiffAt_const).pow 2).neg).div_const
          (2 * (v₁ : ℝ))).exp).contDiffWithinAt) fun ξ hξ ↦ logNormalPDFReal_of_pos hξ m₁ v₁
  have hI := integrableOn_x_mul_log_pow_logNormalPDFReal m₁ hv₁_ne
  have hInt_drift : IntegrableOn
      (fun x ↦ x * deriv (fun ξ ↦ infinitesimalMean R (F ξ 1) * ξ * f ξ 1) x) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hI 1).const_mul (-(α / (v₁ : ℝ)))) (fun x (hx : 0 < x) ↦ by
      have hev : (fun ξ ↦ infinitesimalMean R (F ξ 1) * ξ * f ξ 1) =
          fun ξ ↦ α * (ξ * logNormalPDFReal m₁ v₁ ξ) := funext fun ξ ↦ by
        simp only [α, R, infinitesimalMean_apply, congrFun hf1_eq ξ, mul_assoc]
      rw [hev, deriv_const_mul_field, (hasDerivAt_x_mul_logNormal m₁ hv₁_ne hx).deriv]; ring)
      measurableSet_Ioi
  have hInt_diff : IntegrableOn
      (fun x ↦ x * deriv (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ 1)) x) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((((hI 0).const_mul (-(β / (v₁ : ℝ)))).add ((hI 1).const_mul (-(β / (v₁ : ℝ))))).add
        ((hI 2).const_mul (β / (v₁ : ℝ) ^ 2)))
      (fun x (hx : 0 < x) ↦ by
        have hev : (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ 1) =
            fun ξ ↦ β * (ξ ^ 2 * logNormalPDFReal m₁ v₁ ξ) :=
          funext fun ξ ↦ by dsimp only [V]; rw [congrFun hf1_eq ξ]; ring
        rw [show deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ 1) =
            fun ξ ↦ β * deriv (fun u ↦ u ^ 2 * logNormalPDFReal m₁ v₁ u) ξ from
          funext fun ξ ↦ by rw [hev, deriv_const_mul_field], deriv_const_mul_field,
          (hasDerivAt_deriv_x_sq_mul_logNormal m₁ hv₁_ne hx).deriv]
        simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hMom : ∀ τ ≥ 0, ∫ x in Set.Ioi 0, x * f x τ = Real.exp (1 / 2 + α * τ) := fun τ hτ ↦ by
    have hv_ne : flatVarNN 1 (infinitesimalVar 100) τ ≠ 0 :=
      flatVarNN_ne_zero_of_pos (flatVar_pos_of_ne_zero one_ne_zero hβ_pos.le hτ)
    have h1 := flatLogNormal_mean 0 1 5 100 hτ
    rw [flatLogNormalMeasure_apply, sub_zero, logNormalMeasure_eq_withDensity _ hv_ne,
      integral_withDensity_eq_integral_toReal_smul (measurable_logNormalPDF _ _)
        (ae_of_all _ fun x ↦ by rw [logNormalPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi 0) fun x hx ↦ by
        simp [toReal_logNormalPDF, logNormalPDFReal_of_nonpos (not_lt.mp hx)]] at h1
    simpa only [f, flatPDF_apply, sub_zero, α, smul_eq_mul, toReal_logNormalPDF,
      mul_comm, zero_add, one_pow] using h1
  have hLeibniz : HasDerivAt (fun τ ↦ ∫ x in Set.Ioi 0, x * f x τ)
      (∫ x in Set.Ioi 0, x * deriv (f x) 1) 1 := by
    rw [integral_x_mul_deriv_t_eq hRV hPDF zero_lt_one hF_range hC2 hlim.1 hlim.2 hInt_drift
      hInt_diff, setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ α * (x * f x 1))
      fun x _ ↦ by simp only [α, R, infinitesimalMean_apply, mul_assoc],
      integral_const_mul, hMom 1 zero_le_one]
    exact (((((hasDerivAt_id (1 : ℝ)).const_mul α).const_add (1 / 2 : ℝ)).exp).congr_deriv
      (by simp only [id_eq]; ring)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun τ hτ ↦ hMom τ hτ.le)
  exact ⟨hβ_pos, hRV, hf₀_adm, hPDF, hlim.1, hlim.2,
    curved_mean_ode hRV hPDF zero_lt_one hF_range hC2 hlim.1 hlim.2 hInt_drift hInt_diff hLeibniz⟩

end Papers.arxiv_2503_17375
