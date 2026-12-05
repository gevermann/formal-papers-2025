module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import Papers.arxiv_2503_13096.HeavyTailedAbelian

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Anomalous Subdiffusive CTRW Scaling Limit and Green Function Equivalence

Formalizes the Hurst scaling limit (`\label{scaling}`–`\label{MontrollWeissscaled3}`,
`ex_article.tex`, lines 528–569) and the Fourier–Laplace equivalence for the fractional Cauchy
problem (`\label{Green}`, `\label{90}`, `\label{98}`, lines 549–569 and 651–685) of Cypres
Verbeeck and Nikolaos Sfakianakis, *"Beyond Classical Diffusion: Fractional Derivatives in Transport
and Stochastic Systems"* (`arXiv:2503.13096v1`), under standard Lean axioms:

1. **Hurst scaling limit and Pareto witness**: `hurstExponent`, `hurstTimeScale`,
   `tendsto_hurst_montrollWeiss`, `paretoWaitingPDF`, `paretoJumpPDF`, and
   `tendsto_pareto_hurst_montrollWeiss`.
2. **Green function Fourier–Laplace equivalence**: `fourierLaplace_rieszSingularIntegral`,
   `angularFourier_caputoDeriv`, `fourierLaplace_caputoDeriv`, `greenCauchy_fourierLaplace_iff`,
   and `fourierLaplace_of_greenCauchy`.

## Source correspondence

* `\label{subdifflim}`, `\label{scaling}`–`\label{MontrollWeissscaled3}` (`ex_article.tex`,
  lines 528–548): `hurstExponent`, `hurstTimeScale`, `tendsto_hurst_montrollWeiss`,
  `paretoWaitingPDF`, `paretoJumpPDF`, `tendsto_pareto_hurst_montrollWeiss`.
* `\label{Green}`, `\label{90}`, `\label{98}` (`ex_article.tex`, lines 549–569, 651–685):
  `fourierLaplace_rieszSingularIntegral`, `angularFourier_caputoDeriv`,
  `fourierLaplace_caputoDeriv`, `greenCauchy_fourierLaplace_iff`, `fourierLaplace_of_greenCauchy`.

## Formalization notes

See `SpaceTimeWeakLimit.lean` for the space-time characteristic-function normalization note
at `\label{char}`, lines 691–699.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Complex Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Nat Real Topology

/-! ### Section 1: Hurst Exponent, Anomalous Scaling Limit, and Pareto Witness -/

section HurstScalingLimit

/-- Anomalous scaling (Hurst) exponent $H = \beta / \alpha$. -/
def hurstExponent (α β : ℝ) : ℝ := β / α

lemma hurstExponent_def (α β : ℝ) : hurstExponent α β = β / α := by rfl

/-- Classical Brownian diffusion ($\alpha = 2$, $\beta = 1$) has Hurst exponent $H = 1 / 2$. -/
@[simp, grind =]
theorem hurstExponent_brownian : hurstExponent 2 1 = 1 / 2 := by norm_num [hurstExponent_def]

/-- Canonical Hurst temporal scale $r(h) = ((c_2 / c_1) h^\alpha)^{1 / \beta}$. -/
def hurstTimeScale (A b α β h : ℝ) : ℝ :=
  (powerLawFourierConst b α / powerLawLaplaceConst A β * h ^ α) ^ (1 / β)

lemma hurstTimeScale_def (A b α β h : ℝ) :
    hurstTimeScale A b α β h =
      (powerLawFourierConst b α / powerLawLaplaceConst A β * h ^ α) ^ (1 / β) := by rfl

/-- Positivity of `hurstTimeScale` for $A, b, h > 0$, $\alpha \in (0, 2)$, and $\beta \in (0, 1)$.
-/
theorem hurstTimeScale_pos {A b α β h : ℝ} (hA : 0 < A) (hb : 0 < b) (hα : α ∈ Ioo 0 2)
    (hβ : β ∈ Ioo 0 1) (hh : 0 < h) : 0 < hurstTimeScale A b α β h :=
  Real.rpow_pos_of_pos (mul_pos (div_pos (powerLawFourierConst_pos hb hα)
    (powerLawLaplaceConst_pos hA hβ)) (Real.rpow_pos_of_pos hh α)) _

/-- Exact anomalous scaling identity $c_1 r(h)^\beta = c_2 h^\alpha$ for $h \ge 0$. -/
theorem hurstTimeScale_scaling {A b α β h : ℝ} (hA : 0 < A) (hb : 0 < b) (hα : α ∈ Ioo 0 2)
    (hβ : β ∈ Ioo 0 1) (hh : 0 ≤ h) :
    powerLawLaplaceConst A β * hurstTimeScale A b α β h ^ β =
      powerLawFourierConst b α * h ^ α := by
  have hc₁ : 0 < powerLawLaplaceConst A β := powerLawLaplaceConst_pos hA hβ
  have hbase : 0 ≤ powerLawFourierConst b α / powerLawLaplaceConst A β * h ^ α :=
    mul_nonneg (div_pos (powerLawFourierConst_pos hb hα) hc₁).le (Real.rpow_nonneg hh α)
  rw [hurstTimeScale, ← Real.rpow_mul hbase, one_div_mul_cancel hβ.1.ne', Real.rpow_one]
  field_simp [hc₁.ne']

/-- Power-law representation $r(h) = (c_2 / c_1)^{1 / \beta} h^{1 / H}$ via `hurstExponent`. -/
theorem hurstTimeScale_eq_rpow_hurstExponent {A b α β h : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hα : α ∈ Ioo 0 2) (hβ : β ∈ Ioo 0 1) (hh : 0 ≤ h) :
    hurstTimeScale A b α β h =
      (powerLawFourierConst b α / powerLawLaplaceConst A β) ^ (1 / β) *
        h ^ (hurstExponent α β)⁻¹ := by
  have hc : 0 ≤ powerLawFourierConst b α / powerLawLaplaceConst A β :=
    (div_pos (powerLawFourierConst_pos hb hα) (powerLawLaplaceConst_pos hA hβ)).le
  rw [hurstTimeScale, Real.mul_rpow hc (Real.rpow_nonneg hh α), ← Real.rpow_mul hh,
    hurstExponent_def, inv_div, mul_one_div]

private lemma re_cpow_pos_of_re_pos {β : ℝ} (hβ : β ∈ Ioo 0 1) {s : ℂ} (hs : 0 < s.re) :
    0 < (s ^ (β : ℂ)).re := by
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs))
  rw [Complex.cpow_ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs_ne) β)
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hβ.1, hβ.2, Real.pi_pos],
      by nlinarith [hβ.1, hβ.2, Real.pi_pos]⟩)

/-- Macroscopic Hurst scaling limit of the rescaled Montroll–Weiss transform: under
$c_1 r(h)^\beta = c_2 h^\alpha$ ($h \to 0^+$), the rescaled CTRW Fourier–Laplace transform
converges to $\mathcal{F}[p_0](k) \frac{s^{\beta - 1}}{|k|^\alpha + s^\beta}$ for all
$k \in \mathbb{R}$ and $\mathrm{Re}(s) > 0$. -/
theorem tendsto_hurst_montrollWeiss {α β A b : ℝ} {w η r : ℝ → ℝ}
    (hα : α ∈ Ioo 0 2) (hβ : β ∈ Ioo 0 1) (hA : 0 < A) (hb : 0 < b)
    (hw_even : ∀ x, w (-x) = w x) (hw_int : Integrable w volume) (hw_norm : ∫ x : ℝ, w x = 1)
    (hw_tail : Tendsto (fun x : ℝ ↦ x ^ (1 + α) * w x) atTop (𝓝 b))
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη_norm : ∫ τ in Ioi (0 : ℝ), η τ = 1)
    (hη_tail : Tendsto (fun τ : ℝ ↦ τ ^ (1 + β) * η τ) atTop (𝓝 A))
    (hr_pos : ∀ h > 0, 0 < r h)
    (hr_scale : ∀ h > 0,
      powerLawLaplaceConst A β * (r h) ^ β = powerLawFourierConst b α * h ^ α)
    (p₀ : ℝ → ℝ) (k : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun h : ℝ ↦
      montrollWeissTransform p₀ (rescaledJumpPDF h w) (rescaledWaitingPDF (r h) η) k s)
      (𝓝[>] 0)
      (𝓝 (angularFourier (fun x ↦ (p₀ x : ℂ)) k *
        (s ^ (((β - 1 : ℝ) : ℂ)) / (((|k| ^ α : ℝ) : ℂ) + s ^ (β : ℂ))))) := by
  let c₁ : ℝ := powerLawLaplaceConst A β
  let c₂ : ℝ := powerLawFourierConst b α
  have hc₁ : 0 < c₁ := powerLawLaplaceConst_pos hA hβ
  have hc₂ : 0 < c₂ := powerLawFourierConst_pos hb hα
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hr_tend : Tendsto r (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall hr_pos⟩
    have heq : r =ᶠ[𝓝[>] 0] hurstTimeScale A b α β := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have h1 : (r h) ^ β = (c₂ / c₁) * h ^ α := by
        rw [div_mul_eq_mul_div, eq_div_iff hc₁.ne']; linarith [hr_scale h hh]
      rw [hurstTimeScale]; dsimp only [c₁, c₂] at h1
      rw [← h1, ← Real.rpow_mul (hr_pos h hh).le, mul_one_div_cancel hβ.1.ne', Real.rpow_one]
    have hc : Continuous (hurstTimeScale A b α β) :=
      (continuous_const.mul (Real.continuous_rpow_const hα.1.le)).rpow_const
        fun _ ↦ Or.inr (one_div_pos.mpr hβ.1).le
    refine Tendsto.congr' heq.symm ?_
    simpa [hurstTimeScale, Real.zero_rpow hα.1.ne',
      Real.zero_rpow (inv_ne_zero hβ.1.ne')] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  let L : ℝ → ℂ := fun h ↦ PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) ((r h : ℂ) * s)
  let Fw : ℝ → ℂ := fun h ↦ angularFourier (fun x ↦ (w x : ℂ)) (h * k)
  let qL : ℝ → ℂ := fun h ↦ (1 - L h) / (((c₁ * (r h) ^ β : ℝ) : ℂ))
  let qF : ℝ → ℂ := fun h ↦ (1 - Fw h) / (((c₂ * h ^ α : ℝ) : ℂ))
  have hqL : Tendsto qL (𝓝[>] 0) (𝓝 (s ^ (β : ℂ))) := by
    have ht := ((tendsto_one_sub_oneSidedLaplace_powerLaw hβ hs hη_int hη_norm hη_tail).comp
      hr_tend).div_const (c₁ : ℂ)
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc₁.ne')] at ht
    exact ht.congr' (eventually_nhdsWithin_of_forall fun h _ ↦ by
      dsimp only [qL, L, Function.comp_apply]; rw [Complex.ofReal_mul, div_div, mul_comm (c₁ : ℂ)])
  have hqF : Tendsto qF (𝓝[>] 0) (𝓝 ((|k| ^ α : ℝ) : ℂ)) := by
    have ht := (tendsto_one_sub_angularFourier_powerLaw hα hw_even hw_int hw_norm hw_tail
      k).div_const (c₂ : ℂ)
    rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc₂.ne')] at ht
    exact ht.congr' (eventually_nhdsWithin_of_forall fun h _ ↦ by
      dsimp only [qF, Fw]; rw [Complex.ofReal_mul, div_div, mul_comm (c₂ : ℂ)])
  have hFw1 : Tendsto Fw (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun h : ℝ ↦ (((c₂ * h ^ α : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hα.1.le))
    have hz : Tendsto (fun h : ℝ ↦ (((c₂ * h ^ α : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα.1.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (fun h : ℝ ↦ qF h * (((c₂ * h ^ α : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hqF.mul hz
    have h1 := (tendsto_const_nhds (x := (1 : ℂ))).sub h0; rw [sub_zero] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
    have hne : (((c₂ * h ^ α : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos hc₂ (Real.rpow_pos_of_pos hh α)).ne'
    dsimp only [qF]; rw [div_mul_cancel₀ _ hne, sub_sub_cancel]
  have hden_ne : (((|k| ^ α : ℝ) : ℂ) + s ^ (β : ℂ)) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Real.rpow_nonneg (abs_nonneg k) α, re_cpow_pos_of_re_pos hβ hs]
  have hfrac : Tendsto (fun h ↦ qL h / (qF h + Fw h * qL h)) (𝓝[>] 0)
      (𝓝 (s ^ (β : ℂ) / (((|k| ^ α : ℝ) : ℂ) + s ^ (β : ℂ)))) := by
    simpa only [Pi.div_def, one_mul] using
      hqL.div (hqF.add (hFw1.mul hqL)) (by simpa only [one_mul] using hden_ne)
  have hm := (tendsto_const_nhds (x := angularFourier (fun x ↦ (p₀ x : ℂ)) k / s)).mul hfrac
  have hpow : s * s ^ (((β - 1 : ℝ) : ℂ)) = s ^ (β : ℂ) := by
    nth_rw 1 [← Complex.cpow_one s]; rw [← Complex.cpow_add _ _ hs_ne]; congr 1; push_cast; ring
  rw [show angularFourier (fun x ↦ (p₀ x : ℂ)) k / s *
      (s ^ (β : ℂ) / (((|k| ^ α : ℝ) : ℂ) + s ^ (β : ℂ))) =
      angularFourier (fun x ↦ (p₀ x : ℂ)) k *
        (s ^ (((β - 1 : ℝ) : ℂ)) / (((|k| ^ α : ℝ) : ℂ) + s ^ (β : ℂ))) by
    rw [← hpow]; field_simp [hs_ne, hden_ne]] at hm
  refine hm.congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
  dsimp only; symm; rw [montrollWeissTransform_rescaled (hr_pos h hh) hh]; congr 1
  dsimp only [qL, qF, L, Fw]
  have hsc : (((c₁ * (r h) ^ β : ℝ) : ℂ)) = (((c₂ * h ^ α : ℝ) : ℂ)) :=
    congrArg Complex.ofReal (hr_scale h hh)
  have hne : (((c₂ * h ^ α : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hc₂ (Real.rpow_pos_of_pos hh α)).ne'
  rw [hsc]; field_simp [hne]; ring

/-- Shifted Pareto heavy-tailed waiting-time PDF
$\eta_\beta(\tau) = \beta (1 + \tau)^{-(1 + \beta)} \mathbf{1}_{\tau > 0}$. -/
def paretoWaitingPDF (β τ : ℝ) : ℝ := if 0 < τ then β * (1 + τ) ^ (-(1 + β)) else 0

lemma paretoWaitingPDF_def (β τ : ℝ) :
    paretoWaitingPDF β τ = if 0 < τ then β * (1 + τ) ^ (-(1 + β)) else 0 := by rfl

/-- Symmetric Lomax/Pareto heavy-tailed jump PDF
$w_\alpha(x) = \frac{\alpha}{2} (1 + |x|)^{-(1 + \alpha)}$. -/
def paretoJumpPDF (α x : ℝ) : ℝ := α / 2 * (1 + |x|) ^ (-(1 + α))

lemma paretoJumpPDF_def (α x : ℝ) :
    paretoJumpPDF α x = α / 2 * (1 + |x|) ^ (-(1 + α)) := by rfl

/-- Symmetry `paretoJumpPDF α (-x) = paretoJumpPDF α x`. -/
theorem paretoJumpPDF_even (α x : ℝ) : paretoJumpPDF α (-x) = paretoJumpPDF α x := by
  simp [paretoJumpPDF]

/-- Nonnegativity of `paretoJumpPDF α` for $\alpha \ge 0$. -/
theorem paretoJumpPDF_nonneg {α : ℝ} (hα : 0 ≤ α) (x : ℝ) : 0 ≤ paretoJumpPDF α x :=
  mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)

private lemma integral_paretoWaitingPDF {β : ℝ} (hβ : 0 < β) :
    (∫ τ in Ioi (0 : ℝ), paretoWaitingPDF β τ) = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by
    rw [paretoWaitingPDF, ite_eq_left hτ]]
  have hderiv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -(1 + x) ^ (-β)) (β * (1 + τ) ^ (-(1 + β))) τ :=
    fun τ (hτ : 0 ≤ τ) ↦ by
      have h1 : 0 < 1 + τ := by linarith
      exact (((Real.hasDerivAt_rpow_const (p := -β) (Or.inl h1.ne')).comp τ
        ((hasDerivAt_id τ).const_add 1)).neg).congr_deriv
        (by rw [show -β - 1 = -(1 + β) by ring]; ring)
  have htend : Tendsto (fun x : ℝ ↦ -(1 + x) ^ (-β)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hβ).comp (tendsto_const_nhds.add_atTop tendsto_id)).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun τ (hτ : 0 < τ) ↦ mul_nonneg hβ.le (Real.rpow_nonneg (by linarith) _)) htend]; simp

private lemma integrableOn_paretoWaitingPDF {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (paretoWaitingPDF β) (Ioi 0) volume := by
  by_contra hni; exact one_ne_zero ((integral_paretoWaitingPDF hβ).symm.trans (integral_undef hni))

private lemma tendsto_rpow_mul_paretoWaitingPDF (β : ℝ) :
    Tendsto (fun τ : ℝ ↦ τ ^ (1 + β) * paretoWaitingPDF β τ) atTop (𝓝 β) := by
  have hev : (fun τ : ℝ ↦ τ ^ (1 + β) * paretoWaitingPDF β τ) =ᶠ[atTop]
      fun τ ↦ β * (1 + τ⁻¹) ^ (-(1 + β)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [paretoWaitingPDF, ite_eq_left hτ, show 1 + τ = τ * (1 + τ⁻¹) by field_simp [hτ.ne']; ring,
      Real.mul_rpow hτ.le (by positivity), ← mul_assoc, mul_comm (τ ^ (1 + β)) β, mul_assoc β,
      ← mul_assoc (τ ^ (1 + β)), ← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero, one_mul]
  have ht : Tendsto (fun τ : ℝ ↦ 1 + τ⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hrp : Tendsto (fun τ : ℝ ↦ β * (1 + τ⁻¹) ^ (-(1 + β))) atTop (𝓝 β) := by
    simpa using (tendsto_const_nhds (x := β)).mul
      ((Real.continuousAt_rpow_const 1 (-(1 + β)) (Or.inl one_ne_zero)).tendsto.comp ht)
  exact hrp.congr' hev.symm

private lemma integral_even_eq_two_mul_Ioi' {g : ℝ → ℝ} (hg_even : ∀ x, g (-x) = g x)
    (hg_int : Integrable g volume) : (∫ x : ℝ, g x) = 2 * ∫ x in Ioi (0 : ℝ), g x := by
  have hneg : (∫ x in Iic (0 : ℝ), g x) = ∫ x in Ioi (0 : ℝ), g x := by
    simpa only [neg_zero, hg_even] using integral_comp_neg_Iic (0 : ℝ) g
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg_int.integrableOn hg_int.integrableOn, hneg, two_mul]

/-- Integrability of `paretoJumpPDF α` on $\mathbb{R}$ for $\alpha > 0$. -/
theorem integrable_paretoJumpPDF {α : ℝ} (hα : 0 < α) : Integrable (paretoJumpPDF α) volume := by
  have hIoi : IntegrableOn (paretoJumpPDF α) (Ioi 0) volume :=
    IntegrableOn.congr_fun ((integrableOn_paretoWaitingPDF hα).const_mul (1 / 2))
      (fun x (hx : 0 < x) ↦ by
        rw [paretoWaitingPDF, ite_eq_left hx, paretoJumpPDF, abs_of_pos hx]; ring) measurableSet_Ioi
  have hIio : IntegrableOn (paretoJumpPDF α) (Iio 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine ((hIoi.integrable_indicator measurableSet_Ioi).comp_neg).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; by_cases hx : x ∈ Iio (0 : ℝ)
    · rw [Set.indicator_of_mem (neg_pos.mpr hx : -x ∈ Ioi (0 : ℝ)), Set.indicator_of_mem hx,
        paretoJumpPDF_even]
    · have hnx : -x ∉ Ioi (0 : ℝ) := fun (h : 0 < -x) ↦ hx (neg_pos.mp h)
      rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx]
  have hIic : IntegrableOn (paretoJumpPDF α) (Iic 0) volume := by
    rwa [integrableOn_Iic_iff_integrableOn_Iio' (by simp)]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi

/-- Normalization $\int_{\mathbb{R}} w_\alpha(x)\,\mathrm{d}x = 1$ for $\alpha > 0$. -/
theorem integral_paretoJumpPDF {α : ℝ} (hα : 0 < α) : (∫ x : ℝ, paretoJumpPDF α x) = 1 := by
  have hsub : (∫ x in Ioi (0 : ℝ), paretoJumpPDF α x) =
      (1 / 2) * ∫ x in Ioi (0 : ℝ), paretoWaitingPDF α x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [paretoJumpPDF, paretoWaitingPDF, ite_eq_left hx, abs_of_pos hx]; ring
  rw [integral_even_eq_two_mul_Ioi' (paretoJumpPDF_even α) (integrable_paretoJumpPDF hα), hsub,
    integral_paretoWaitingPDF hα]; ring

/-- Tail asymptotic $\lim_{x \to \infty} x^{1 + \alpha} w_\alpha(x) = \alpha / 2$. -/
theorem tendsto_rpow_mul_paretoJumpPDF (α : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (1 + α) * paretoJumpPDF α x) atTop (𝓝 (α / 2)) := by
  have hev : (fun x : ℝ ↦ x ^ (1 + α) * paretoJumpPDF α x) =ᶠ[atTop]
      fun x ↦ (1 / 2) * (x ^ (1 + α) * paretoWaitingPDF α x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [paretoJumpPDF, paretoWaitingPDF, ite_eq_left hx, abs_of_pos hx]; ring
  simpa [div_eq_mul_inv, mul_comm] using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
    (tendsto_rpow_mul_paretoWaitingPDF α)).congr' hev.symm

/-- Non-vacuous concrete instantiation of `tendsto_hurst_montrollWeiss` on the Pareto heavy-tailed
CTRW pair `(paretoJumpPDF α, paretoWaitingPDF β)`. -/
theorem tendsto_pareto_hurst_montrollWeiss {α β : ℝ} (hα : α ∈ Ioo 0 2) (hβ : β ∈ Ioo 0 1)
    (p₀ : ℝ → ℝ) (k : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun h : ℝ ↦
      montrollWeissTransform p₀ (rescaledJumpPDF h (paretoJumpPDF α))
        (rescaledWaitingPDF (hurstTimeScale β (α / 2) α β h) (paretoWaitingPDF β)) k s)
      (𝓝[>] 0)
      (𝓝 (angularFourier (fun x ↦ (p₀ x : ℂ)) k *
        (s ^ (((β - 1 : ℝ) : ℂ)) / (((|k| ^ α : ℝ) : ℂ) + s ^ (β : ℂ))))) :=
  tendsto_hurst_montrollWeiss hα hβ hβ.1 (half_pos hα.1) (paretoJumpPDF_even α)
    (integrable_paretoJumpPDF hα.1) (integral_paretoJumpPDF hα.1)
    (tendsto_rpow_mul_paretoJumpPDF α) (integrableOn_paretoWaitingPDF hβ.1)
    (integral_paretoWaitingPDF hβ.1) (tendsto_rpow_mul_paretoWaitingPDF β)
    (fun _ hh ↦ hurstTimeScale_pos hβ.1 (half_pos hα.1) hα hβ hh)
    (fun _ hh ↦ hurstTimeScale_scaling hβ.1 (half_pos hα.1) hα hβ hh.le) p₀ k hs

end HurstScalingLimit

/-! ### Section 2: Fractional-Diffusion Green Function Fourier–Laplace Equivalence -/

section GreenCauchy

/-- Fourier–Laplace multiplier identity for `rieszSingularIntegral` ($\alpha \in (0, 2)$). -/
theorem fourierLaplace_rieszSingularIntegral {α : ℝ} (hα : α ∈ Ioo 0 2) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ t > 0, ContDiff ℝ 2 (fun x ↦ u x t))
    (hu_int : ∀ t > 0, Integrable (fun x ↦ u x t) volume)
    (hu2_int : ∀ t > 0, Integrable (iteratedDeriv 2 (fun x ↦ u x t)) volume) (k : ℝ) (s : ℂ) :
    fourierLaplace (fun x t ↦ rieszSingularIntegral α (fun y ↦ u y t) x) k s =
      -((|k| ^ α : ℝ) : ℂ) * fourierLaplace u k s := by
  rw [fourierLaplace_def, fourierLaplace_def, PaleyWiener.oneSidedLaplace_def,
    PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [angularFourier_rieszSingularIntegral hα (hu_cd t ht) (hu_int t ht) (hu2_int t ht) k]; ring

private lemma hasDerivAt_angularFourier {u : ℝ → ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hu_int : ∀ t > 0, Integrable (fun x ↦ u x t) volume)
    (hdiff : ∀ x : ℝ, ∀ t > 0, DifferentiableAt ℝ (u x) t)
    (hB : ∃ B : ℝ → ℝ, Integrable B volume ∧ ∀ᶠ r in 𝓝 τ, ∀ x : ℝ, |deriv (u x) r| ≤ B x)
    (k : ℝ) :
    HasDerivAt (fun r ↦ angularFourier (fun x ↦ (u x r : ℂ)) k)
      (angularFourier (fun x ↦ ((deriv (u x) τ : ℝ) : ℂ)) k) τ := by
  obtain ⟨B, hB_int, hB_ev⟩ := hB
  let s_nbhd : Set ℝ := Ioi 0 ∩ {r : ℝ | ∀ x : ℝ, |deriv (u x) r| ≤ B x}
  have hs_mem : s_nbhd ∈ 𝓝 τ := Filter.inter_mem (Ioi_mem_nhds hτ) hB_ev
  let F : ℝ → ℝ → ℂ := fun r x ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (u x r : ℂ)
  let F' : ℝ → ℝ → ℂ := fun r x ↦
    Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * ((deriv (u x) r : ℝ) : ℂ)
  have hnorm_e : ∀ x : ℝ, ‖Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))‖ = 1 := fun x ↦ by
    rw [show -(Complex.I * (k : ℂ) * (x : ℂ)) = ((-(k * x) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hF_meas : ∀ᶠ r in 𝓝 τ, AEStronglyMeasurable (F r) volume := by
    filter_upwards [Ioi_mem_nhds hτ] with r (hr : 0 < r)
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.ofRealCLM.integrable_comp (hu_int r hr)).aestronglyMeasurable
  have hF_int : Integrable (F τ) volume := (hu_int τ hτ).norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.ofRealCLM.integrable_comp (hu_int τ hτ)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by dsimp only [F]; rw [norm_mul, hnorm_e x, one_mul, Complex.norm_real])
  have hdu_meas : AEStronglyMeasurable (fun x : ℝ ↦ deriv (u x) τ) volume := by
    let dq : ℕ → ℝ → ℝ := fun n x ↦ ((n : ℝ) + 1) * (u x (τ + ((n : ℝ) + 1)⁻¹) - u x τ)
    have hdq_meas : ∀ n, AEStronglyMeasurable (dq n) volume := fun n ↦
      ((hu_int _ (add_pos hτ (inv_pos.mpr (by positivity)))).sub
        (hu_int τ hτ)).aestronglyMeasurable.const_mul _
    refine aestronglyMeasurable_of_tendsto_ae atTop hdq_meas (ae_of_all _ fun x ↦ ?_)
    have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds), Filter.Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
    exact (((hdiff x τ hτ).hasDerivAt.tendsto_slope_zero).comp hinv).congr fun n ↦ by
      dsimp only [dq, Function.comp_apply, smul_eq_mul]; rw [inv_inv]
  have hF'_meas : AEStronglyMeasurable (F' τ) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hdu_meas)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int hF'_meas
    (ae_of_all _ fun x r hr ↦ by
      dsimp only [F']; rw [norm_mul, hnorm_e x, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hr.2 x) hB_int
    (ae_of_all _ fun x r hr ↦ (((hdiff x r hr.1).hasDerivAt.ofReal_comp).const_mul _))).2

/-- Commutation of spatial `angularFourier` with `MeasureTheory.caputoDeriv β 0`. -/
theorem angularFourier_caputoDeriv {β t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_int : ∀ τ > 0, Integrable (fun x ↦ u x τ) volume)
    (hdiff : ∀ x : ℝ, ∀ τ > 0, DifferentiableAt ℝ (u x) τ)
    (hB₁ : ∀ τ > 0, ∃ B : ℝ → ℝ, Integrable B volume ∧ ∀ᶠ r in 𝓝 τ, ∀ x : ℝ, |deriv (u x) r| ≤ B x)
    (hK : Integrable (fun p : ℝ × ℝ ↦ (t - p.2) ^ (-β) * deriv (u p.1) p.2)
      (volume.prod (volume.restrict (Ioo 0 t)))) (k : ℝ) :
    angularFourier (fun x ↦ ((MeasureTheory.caputoDeriv β 0 (u x) t : ℝ) : ℂ)) k =
      MeasureTheory.caputoDeriv β 0 (fun τ ↦ angularFourier (fun x ↦ (u x τ : ℂ)) k) t := by
  let H : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-(Complex.I * (k : ℂ) * (p.1 : ℂ))) *
    ((((t - p.2) ^ (-β) / Real.Gamma (1 - β) * deriv (u p.1) p.2 : ℝ) : ℂ))
  have hK' : Integrable (fun p : ℝ × ℝ ↦ (t - p.2) ^ (-β) / Real.Gamma (1 - β) * deriv (u p.1) p.2)
      (volume.prod (volume.restrict (Ioo 0 t))) :=
    (hK.const_mul (Real.Gamma (1 - β))⁻¹).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
  have hH_int : Integrable H (volume.prod (volume.restrict (Ioo 0 t))) :=
    hK'.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hK'.aestronglyMeasurable))
      (ae_of_all _ fun p ↦ by
        dsimp only [H]; rw [norm_mul, show -(Complex.I * (k : ℂ) * (p.1 : ℂ)) =
          ((-(k * p.1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  have hlhs : angularFourier (fun x ↦ ((MeasureTheory.caputoDeriv β 0 (u x) t : ℝ) : ℂ)) k =
      ∫ x : ℝ, ∫ τ in Ioo 0 t, H (x, τ) := by
    rw [angularFourier_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [H]; rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def,
      ← integral_complex_ofReal, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
      rw [show 1 - β - 1 = -β by ring, smul_eq_mul]
  rw [hlhs, integral_integral_swap hH_int, MeasureTheory.caputoDeriv_def,
    MeasureTheory.riemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  rw [(hasDerivAt_angularFourier hτ.1 hu_int hdiff (hB₁ τ hτ.1) k).deriv, Complex.real_smul,
    show 1 - β - 1 = -β by ring, angularFourier_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [H]; push_cast; ring)

/-- Fourier–Laplace identity for `MeasureTheory.caputoDeriv β 0` ($\beta \in (0, 1)$,
$\mathrm{Re}(s) > 0$). -/
theorem fourierLaplace_caputoDeriv {β : ℝ} {s : ℂ} {u : ℝ → ℝ → ℝ} (hβ : β ∈ Ioo 0 1)
    (hs : 0 < s.re) (hu_int : ∀ t ≥ 0, Integrable (fun x ↦ u x t) volume)
    (hdiff : ∀ x : ℝ, ∀ t > 0, DifferentiableAt ℝ (u x) t)
    (h0 : ∀ x : ℝ, Tendsto (u x) (𝓝[>] 0) (𝓝 (u x 0)))
    (hB₀ : ∃ B₀ : ℝ → ℝ, Integrable B₀ volume ∧ ∀ᶠ t in 𝓝[>] 0, ∀ x : ℝ, |u x t| ≤ B₀ x)
    (hB₁ : ∀ τ > 0, ∃ B : ℝ → ℝ, Integrable B volume ∧ ∀ᶠ r in 𝓝 τ, ∀ x : ℝ, |deriv (u x) r| ≤ B x)
    (hK : ∀ t > 0, Integrable (fun p : ℝ × ℝ ↦ (t - p.2) ^ (-β) * deriv (u p.1) p.2)
      (volume.prod (volume.restrict (Ioo 0 t)))) (k : ℝ)
    (hg : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (u x t : ℂ)) k) (Ioi 0))
    (hg' : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ ((deriv (u x) t : ℝ) : ℂ)) k) (Ioi 0)) :
    fourierLaplace (fun x t ↦ MeasureTheory.caputoDeriv β 0 (u x) t) k s =
      (s * fourierLaplace u k s - angularFourier (fun x ↦ (u x 0 : ℂ)) k) *
        s ^ (((β - 1 : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦ angularFourier (fun x ↦ (u x t : ℂ)) k
  have hcomm : PaleyWiener.oneSidedLaplace
      (fun t ↦ angularFourier (fun x ↦ ((MeasureTheory.caputoDeriv β 0 (u x) t : ℝ) : ℂ)) k) s =
      PaleyWiener.oneSidedLaplace (MeasureTheory.caputoDeriv β 0 g) s := by
    rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      dsimp only [g]
      rw [angularFourier_caputoDeriv (fun τ hτ ↦ hu_int τ hτ.le) hdiff hB₁ (hK t ht) k]
  obtain ⟨B₀, hB₀_int, hB₀_ev⟩ := hB₀
  have hnorm_e : ∀ x : ℝ, ‖Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))‖ = 1 := fun x ↦ by
    rw [show -(Complex.I * (k : ℂ) * (x : ℂ)) = ((-(k * x) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence B₀ ?_ ?_ hB₀_int ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.ofRealCLM.integrable_comp (hu_int t ht.le)).aestronglyMeasurable
    · filter_upwards [hB₀_ev] with t ht
      exact ae_of_all _ fun x ↦ by
        rw [norm_mul, hnorm_e x, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact ht x
    · exact ae_of_all _ fun x ↦
        (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (h0 x)))
  have hg'_eq : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * deriv g t) (Ioi 0) :=
    hg'.congr_fun (fun t (ht : 0 < t) ↦ by
      rw [(hasDerivAt_angularFourier ht (fun τ hτ ↦ hu_int τ hτ.le) hdiff (hB₁ t ht) k).deriv])
      measurableSet_Ioi
  rw [fourierLaplace_def, hcomm, oneSidedLaplace_caputoDeriv_complex hβ hs
    (fun t ht ↦ (hasDerivAt_angularFourier ht (fun τ hτ ↦ hu_int τ hτ.le) hdiff (hB₁ t ht)
      k).differentiableAt) hg0 hg hg'_eq, ← fourierLaplace_def]

/-- Algebraic equivalence of the Fourier–Laplace fractional Cauchy relation with
$\mathcal{L}[\mathcal{F}[u]](k, s) = \mathcal{F}[u(\cdot, 0)](k)
\frac{s^{\beta - 1}}{s^\beta + |k|^\alpha}$ for $\beta \in (0, 1)$ and $\mathrm{Re}(s) > 0$. -/
theorem greenCauchy_fourierLaplace_iff {α β : ℝ} (hβ : β ∈ Ioo 0 1) {u : ℝ → ℝ → ℝ} (k : ℝ)
    {s : ℂ} (hs : 0 < s.re) :
    ((s * fourierLaplace u k s - angularFourier (fun x ↦ (u x 0 : ℂ)) k) *
        s ^ (((β - 1 : ℝ) : ℂ)) = -((|k| ^ α : ℝ) : ℂ) * fourierLaplace u k s) ↔
      fourierLaplace u k s = angularFourier (fun x ↦ (u x 0 : ℂ)) k *
        (s ^ (((β - 1 : ℝ) : ℂ)) / (s ^ (β : ℂ) + ((|k| ^ α : ℝ) : ℂ))) := by
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hpow : s * s ^ (((β - 1 : ℝ) : ℂ)) = s ^ (β : ℂ) := by
    nth_rw 1 [← Complex.cpow_one s]; rw [← Complex.cpow_add _ _ hs_ne]; congr 1; push_cast; ring
  have hden : s ^ (β : ℂ) + ((|k| ^ α : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Real.rpow_nonneg (abs_nonneg k) α, re_cpow_pos_of_re_pos hβ hs]
  rw [sub_mul, mul_right_comm s _ _, hpow, ← mul_div_assoc, eq_div_iff hden]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Every classical solution $u$ of the Caputo–Riesz fractional diffusion Cauchy problem
$\partial_t^\beta u = \partial_{|x|}^\alpha u$ ($\alpha \in (0, 2)$, $\beta \in (0, 1)$) satisfies
$\mathcal{L}[\mathcal{F}[u]](k, s) = \mathcal{F}[u(\cdot, 0)](k)
\frac{s^{\beta - 1}}{s^\beta + |k|^\alpha}$ for $\mathrm{Re}(s) > 0$. -/
theorem fourierLaplace_of_greenCauchy {α β : ℝ} {s : ℂ} {u : ℝ → ℝ → ℝ}
    (hα : α ∈ Ioo 0 2) (hβ : β ∈ Ioo 0 1) (hs : 0 < s.re)
    (hpde : ∀ x : ℝ, ∀ t > 0,
      MeasureTheory.caputoDeriv β 0 (u x) t = rieszSingularIntegral α (fun y ↦ u y t) x)
    (hu_cd : ∀ t > 0, ContDiff ℝ 2 (fun x ↦ u x t))
    (hu_int : ∀ t ≥ 0, Integrable (fun x ↦ u x t) volume)
    (hu2_int : ∀ t > 0, Integrable (iteratedDeriv 2 (fun x ↦ u x t)) volume)
    (hdiff : ∀ x : ℝ, ∀ t > 0, DifferentiableAt ℝ (u x) t)
    (h0 : ∀ x : ℝ, Tendsto (u x) (𝓝[>] 0) (𝓝 (u x 0)))
    (hB₀ : ∃ B₀ : ℝ → ℝ, Integrable B₀ volume ∧ ∀ᶠ t in 𝓝[>] 0, ∀ x : ℝ, |u x t| ≤ B₀ x)
    (hB₁ : ∀ τ > 0, ∃ B : ℝ → ℝ, Integrable B volume ∧ ∀ᶠ r in 𝓝 τ, ∀ x : ℝ, |deriv (u x) r| ≤ B x)
    (hK : ∀ t > 0, Integrable (fun p : ℝ × ℝ ↦ (t - p.2) ^ (-β) * deriv (u p.1) p.2)
      (volume.prod (volume.restrict (Ioo 0 t)))) (k : ℝ)
    (hg : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (u x t : ℂ)) k) (Ioi 0))
    (hg' : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ ((deriv (u x) t : ℝ) : ℂ)) k) (Ioi 0)) :
    fourierLaplace u k s = angularFourier (fun x ↦ (u x 0 : ℂ)) k *
      (s ^ (((β - 1 : ℝ) : ℂ)) / (s ^ (β : ℂ) + ((|k| ^ α : ℝ) : ℂ))) := by
  have heq : fourierLaplace (fun x t ↦ MeasureTheory.caputoDeriv β 0 (u x) t) k s =
      fourierLaplace (fun x t ↦ rieszSingularIntegral α (fun y ↦ u y t) x) k s := by
    rw [fourierLaplace_def, fourierLaplace_def, PaleyWiener.oneSidedLaplace_def,
      PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      congr 1; congr 1; ext x; rw [hpde x t ht]
  rw [fourierLaplace_caputoDeriv hβ hs hu_int hdiff h0 hB₀ hB₁ hK k hg hg',
    fourierLaplace_rieszSingularIntegral hα hu_cd (fun t ht ↦ hu_int t ht.le) hu2_int k s] at heq
  exact (greenCauchy_fourierLaplace_iff hβ k hs).mp heq

end GreenCauchy

end Papers.arxiv_2503_13096
