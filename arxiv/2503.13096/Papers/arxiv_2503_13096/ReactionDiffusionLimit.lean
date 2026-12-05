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

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Papers.arxiv_2503_13096.AnomalousLimit
public import Papers.arxiv_2503_13096.MesoscopicReaction

import PaperLib.Analysis.FractionalCalculus.Substantial
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fractional Reaction-Diffusion Scaling Limit, Macroscopic PDE, and Joint Witnesses

Formalizes the 1D heavy-tailed reaction-diffusion scaling limit and macroscopic fractional
reaction-diffusion PDE of Section 2.5 (`\label{MontrollWeissscaledrho}`–`\label{rhoinitial}`,
`ex_article.tex`, lines 765–833) of Cypres Verbeeck and Nikolaos Sfakianakis, *"Beyond Classical
Diffusion: Fractional Derivatives in Transport and Stochastic Systems"* (`arXiv:2503.13096v1`),
together with joint non-vacuity witnesses for both the $d$-dimensional mesoscopic CTRW system
(`MesoscopicReaction.lean`) and the macroscopic fractional reaction-diffusion PDE, under standard
Lean axioms:

1. **One-dimensional reaction-diffusion Montroll–Weiss limit (`\label{MontrollWeissscaledrho}`,
   `\label{MontrollWeissscaledrhofinal}`)**:
   `mesoscopicReactionTransform`, `mesoscopicReactionTransform_rescaled`,
   `tendsto_hurst_mesoscopicReaction_montrollWeiss`, and its Pareto heavy-tailed instantiation
   `tendsto_pareto_hurst_mesoscopicReaction_montrollWeiss`.
2. **Fractional reaction-diffusion PDE (`\label{fracrho}`, `\label{rhoinitial}`)**:
   `oneSidedLaplace_riemannLiouvilleIntegral_reaction`, `angularFourier_riemannLiouvilleIntegral`,
   `fourierLaplace_riemannLiouvilleIntegral_reaction`, `fracReactionDiffusion_fourierLaplace_iff`,
   and `fourierLaplace_of_fracReactionDiffusion`.
3. **Joint non-vacuity witnesses**:
   `exists_mesoscopicReaction_witness` (in every dimension $d \in \mathbb{N}$) and
   `exists_mesoscopicReaction_pde_witness` (time-varying classical solution for every
   $\alpha \in (0, 2)$ and $\beta \in (0, 1)$).

## Source correspondence

* `\label{MontrollWeissscaledrho}`, `\label{MontrollWeissscaledrhofinal}` (`ex_article.tex`,
  lines 765–781): `mesoscopicReactionTransform`, `mesoscopicReactionTransform_rescaled`,
  `tendsto_hurst_mesoscopicReaction_montrollWeiss`,
  `tendsto_pareto_hurst_mesoscopicReaction_montrollWeiss`.
* `\label{fracrho}`, `\label{rhoinitial}` (`ex_article.tex`, lines 782–832):
  `oneSidedLaplace_riemannLiouvilleIntegral_reaction`, `angularFourier_riemannLiouvilleIntegral`,
  `fourierLaplace_riemannLiouvilleIntegral_reaction`, `fracReactionDiffusion_fourierLaplace_iff`,
  `fourierLaplace_of_fracReactionDiffusion`, `exists_mesoscopicReaction_witness`,
  `exists_mesoscopicReaction_pde_witness`.

## Formalization notes

Minor bracket/copy-paste typos in the intermediate display at lines 828–829 of
`ex_article.tex`, where $\mathcal{F}[u(\cdot, t)]$ is written instead of $\mathcal{F}[F(\cdot, t)]$,
are noted in the docstring of `fracReactionDiffusion_fourierLaplace_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Complex Filter MeasureTheory Set
open scoped ContDiff Convolution ENNReal InnerProductSpace NNReal Real Topology

/-! ### Section 1: One-Dimensional Reaction-Diffusion Scaling Limit -/

section ReactionScalingLimit

/-- One-dimensional reaction-diffusion Montroll–Weiss Fourier–Laplace transform
$\frac{\mathcal{F}[\rho_0](k) + \mathcal{L}[\mathcal{F}[F]](k, s)}
{1 - \mathcal{F}[w](k)\,\mathcal{L}[\eta](s)} \frac{1 - \mathcal{L}[\eta](s)}{s}$. -/
def mesoscopicReactionTransform (ρ₀ w η : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (k : ℝ) (s : ℂ) : ℂ :=
  ((angularFourier (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplace F k s) /
    (1 - angularFourier (fun x ↦ (w x : ℂ)) k *
      PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s)) *
    ((1 - PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s) / s)

/-- Definitional unfolding of `mesoscopicReactionTransform`. -/
lemma mesoscopicReactionTransform_def (ρ₀ w η : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (k : ℝ) (s : ℂ) :
    mesoscopicReactionTransform ρ₀ w η F k s =
      ((angularFourier (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplace F k s) /
        (1 - angularFourier (fun x ↦ (w x : ℂ)) k *
          PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s)) *
        ((1 - PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s) / s) := by rfl

/-- Rescaled 1D reaction-diffusion Montroll–Weiss transform for $r, h > 0$. -/
theorem mesoscopicReactionTransform_rescaled {r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (ρ₀ w η : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (k : ℝ) (s : ℂ) :
    mesoscopicReactionTransform ρ₀ (rescaledJumpPDF h w) (rescaledWaitingPDF r η) F k s =
      ((angularFourier (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplace F k s) /
        (1 - angularFourier (fun x ↦ (w x : ℂ)) (h * k) *
          PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) ((r : ℂ) * s))) *
        ((1 - PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) ((r : ℂ) * s)) / s) := by
  rw [mesoscopicReactionTransform_def, angularFourier_rescaledJumpPDF hh w k,
    oneSidedLaplace_rescaledWaitingPDF hr η s]

private lemma re_cpow_pos_of_re_pos' {β : ℝ} (hβ : β ∈ Ioo 0 1) {s : ℂ} (hs : 0 < s.re) :
    0 < (s ^ (β : ℂ)).re := by
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs))
  rw [Complex.cpow_ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs_ne) β)
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hβ.1, hβ.2, Real.pi_pos],
      by nlinarith [hβ.1, hβ.2, Real.pi_pos]⟩)

/-- Macroscopic Hurst scaling limit of the 1D reaction-diffusion Montroll–Weiss transform: under
$c_1 r(h)^\beta = c_2 h^\alpha$ ($h \to 0^+$), the rescaled transform converges to
$(\mathcal{F}[\rho_0](k) + \mathcal{L}[\mathcal{F}[F]](k, s))
\frac{s^{\beta - 1}}{|k|^\alpha + s^\beta}$ for all $k \in \mathbb{R}$ and $\mathrm{Re}(s) > 0$.
-/
theorem tendsto_hurst_mesoscopicReaction_montrollWeiss {α β A b : ℝ} {w η r : ℝ → ℝ}
    (hα : α ∈ Ioo 0 2) (hβ : β ∈ Ioo 0 1) (hA : 0 < A) (hb : 0 < b)
    (hw_even : ∀ x, w (-x) = w x) (hw_int : Integrable w volume) (hw_norm : ∫ x : ℝ, w x = 1)
    (hw_tail : Tendsto (fun x : ℝ ↦ x ^ (1 + α) * w x) atTop (𝓝 b))
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη_norm : ∫ τ in Ioi (0 : ℝ), η τ = 1)
    (hη_tail : Tendsto (fun τ : ℝ ↦ τ ^ (1 + β) * η τ) atTop (𝓝 A))
    (hr_pos : ∀ h > 0, 0 < r h)
    (hr_scale : ∀ h > 0,
      powerLawLaplaceConst A β * (r h) ^ β = powerLawFourierConst b α * h ^ α)
    (ρ₀ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (k : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun h : ℝ ↦
      mesoscopicReactionTransform ρ₀ (rescaledJumpPDF h w) (rescaledWaitingPDF (r h) η) F k s)
      (𝓝[>] 0)
      (𝓝 ((angularFourier (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplace F k s) *
        (s ^ (((β - 1 : ℝ) : ℂ)) / (((|k| ^ α : ℝ) : ℂ) + s ^ (β : ℂ))))) := by
  let a : ℝ := Real.pi / (4 * (|k| + 1))
  have ha_pos : 0 < a := by positivity
  let p₀ : ℝ → ℝ := Set.indicator (Ioo 0 a) (fun _ ↦ 1)
  have hbase := tendsto_hurst_montrollWeiss hα hβ hA hb hw_even hw_int hw_norm hw_tail hη_int
    hη_norm hη_tail hr_pos hr_scale p₀ k hs
  have hp₀_ne : angularFourier (fun x ↦ (p₀ x : ℂ)) k ≠ 0 := by
    intro h0
    have hre0 : (angularFourier (fun x ↦ (p₀ x : ℂ)) k).re = 0 := by rw [h0]; rfl
    have hre_eq : (angularFourier (fun x ↦ (p₀ x : ℂ)) k).re =
        ∫ x in Ioo 0 a, Real.cos (k * x) := by
      rw [angularFourier_def]
      have hint : Integrable (fun x : ℝ ↦
          Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (p₀ x : ℂ)) volume := by
        have hrew : (fun x : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (p₀ x : ℂ)) =
            Set.indicator (Ioo 0 a) (fun x ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))) := by
          ext x; dsimp only [p₀]
          by_cases hx : x ∈ Ioo 0 a
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Complex.ofReal_one, mul_one]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Complex.ofReal_zero,
              mul_zero]
        rw [hrew]
        exact ((Continuous.integrableOn_Icc (by fun_prop)).mono_set
          Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
      have hre_int := Complex.reCLM.integral_comp_comm hint
      change Complex.reCLM
          (∫ x : ℝ, Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (p₀ x : ℂ)) = _
      rw [← hre_int]
      have hind : (fun x : ℝ ↦ Complex.reCLM
          (Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (p₀ x : ℂ))) =
          Set.indicator (Ioo 0 a) (fun x ↦ Real.cos (k * x)) := by
        ext x; dsimp only [p₀]
        by_cases hx : x ∈ Ioo 0 a
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Complex.ofReal_one, mul_one,
            Complex.reCLM_apply, show -(Complex.I * (k : ℂ) * (x : ℂ)) =
              ((-(k * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Complex.ofReal_zero,
            mul_zero, map_zero]
      rw [hind, integral_indicator measurableSet_Ioo]
    have hcos_ge : ∀ x ∈ Ioo 0 a, (1 / 2 : ℝ) ≤ Real.cos (k * x) := fun x hx ↦ by
      have habs : |k * x| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_pos hx.1]
        have hka : |k| * x ≤ |k| * a := mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg k)
        have hlt : |k| * a ≤ Real.pi / 4 := by
          dsimp only [a]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos, abs_nonneg k]
        linarith [Real.pi_pos]
      rw [← Real.cos_abs (k * x), show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) by
        rw [Real.cos_pi_div_three]]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
    have hge : (∫ _ in Ioo 0 a, (1 / 2 : ℝ)) ≤ ∫ x in Ioo 0 a, Real.cos (k * x) :=
      setIntegral_mono_on ((Continuous.integrableOn_Icc continuous_const).mono_set
        Ioo_subset_Icc_self) ((Continuous.integrableOn_Icc (by fun_prop)).mono_set
        Ioo_subset_Icc_self) measurableSet_Ioo hcos_ge
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      sub_zero, smul_eq_mul] at hge
    linarith [hre0, hre_eq, hge, ha_pos]
  let coeff : ℂ := (angularFourier (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplace F k s) /
    angularFourier (fun x ↦ (p₀ x : ℂ)) k
  have hmul := (tendsto_const_nhds (x := coeff)).mul hbase
  have hlim : coeff * (angularFourier (fun x ↦ (p₀ x : ℂ)) k *
      (s ^ (((β - 1 : ℝ) : ℂ)) / (((|k| ^ α : ℝ) : ℂ) + s ^ (β : ℂ)))) =
      (angularFourier (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplace F k s) *
        (s ^ (((β - 1 : ℝ) : ℂ)) / (((|k| ^ α : ℝ) : ℂ) + s ^ (β : ℂ))) := by
    dsimp only [coeff]; rw [← mul_assoc, div_mul_cancel₀ _ hp₀_ne]
  rw [hlim] at hmul
  refine hmul.congr' (eventually_nhdsWithin_of_forall fun h _ ↦ ?_)
  dsimp only [coeff]
  rw [montrollWeissTransform_def, mesoscopicReactionTransform_def]
  field_simp [hp₀_ne]

/-- Concrete Pareto heavy-tailed instantiation of `tendsto_hurst_mesoscopicReaction_montrollWeiss`
on `(paretoJumpPDF α, paretoWaitingPDF β)`. -/
theorem tendsto_pareto_hurst_mesoscopicReaction_montrollWeiss {α β : ℝ} (hα : α ∈ Ioo 0 2)
    (hβ : β ∈ Ioo 0 1) (ρ₀ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (k : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun h : ℝ ↦
      mesoscopicReactionTransform ρ₀ (rescaledJumpPDF h (paretoJumpPDF α))
        (rescaledWaitingPDF (hurstTimeScale β (α / 2) α β h) (paretoWaitingPDF β)) F k s)
      (𝓝[>] 0)
      (𝓝 ((angularFourier (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplace F k s) *
        (s ^ (((β - 1 : ℝ) : ℂ)) / (((|k| ^ α : ℝ) : ℂ) + s ^ (β : ℂ))))) := by
  have hη_int : IntegrableOn (paretoWaitingPDF β) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun τ : ℝ ↦ β * (1 + τ) ^ (-(1 + β))) (Ioi 0) volume := by
      have hshift : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 + β))) (Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith [hβ.1]) zero_lt_one
      have hcomp := (hshift.integrable_indicator measurableSet_Ioi).comp_add_left 1
      have hsub : IntegrableOn (fun τ : ℝ ↦ (1 + τ) ^ (-(1 + β))) (Ioi 0) volume := by
        rw [← integrable_indicator_iff measurableSet_Ioi]
        exact hcomp.congr (ae_of_all _ fun τ ↦ by
          dsimp only [Function.comp_def]
          by_cases hτ : 0 < τ
          · rw [Set.indicator_of_mem (show 1 < 1 + τ by linarith), Set.indicator_of_mem hτ]
          · rw [Set.indicator_of_notMem (show ¬ 1 < 1 + τ by linarith), Set.indicator_of_notMem hτ])
      exact hsub.const_mul β
    exact h1.congr_fun (fun τ (hτ : 0 < τ) ↦ by rw [paretoWaitingPDF_def, ite_eq_left hτ])
      measurableSet_Ioi
  have hη_norm : (∫ τ in Ioi (0 : ℝ), paretoWaitingPDF β τ) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by
      rw [paretoWaitingPDF_def, ite_eq_left hτ]]
    have hderiv : ∀ τ ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -(1 + x) ^ (-β)) (β * (1 + τ) ^ (-(1 + β))) τ :=
      fun τ (hτ : 0 ≤ τ) ↦ by
        have h1 : 0 < 1 + τ := by linarith
        exact (((Real.hasDerivAt_rpow_const (p := -β) (Or.inl h1.ne')).comp τ
          ((hasDerivAt_id τ).const_add 1)).neg).congr_deriv
          (by rw [show -β - 1 = -(1 + β) by ring]; ring)
    have htend : Tendsto (fun x : ℝ ↦ -(1 + x) ^ (-β)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hβ.1).comp (tendsto_const_nhds.add_atTop tendsto_id)).neg
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun τ (hτ : 0 < τ) ↦ mul_nonneg hβ.1.le (Real.rpow_nonneg (by linarith) _)) htend]; simp
  have hη_tail : Tendsto (fun τ : ℝ ↦ τ ^ (1 + β) * paretoWaitingPDF β τ) atTop (𝓝 β) := by
    have hev : (fun τ : ℝ ↦ τ ^ (1 + β) * paretoWaitingPDF β τ) =ᶠ[atTop]
        fun τ ↦ β * (1 + τ⁻¹) ^ (-(1 + β)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      rw [paretoWaitingPDF_def, ite_eq_left hτ,
        show 1 + τ = τ * (1 + τ⁻¹) by field_simp [hτ.ne']; ring,
        Real.mul_rpow hτ.le (by positivity), ← mul_assoc, mul_comm (τ ^ (1 + β)) β, mul_assoc β,
        ← mul_assoc (τ ^ (1 + β)), ← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero, one_mul]
    have ht : Tendsto (fun τ : ℝ ↦ 1 + τ⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have hrp : Tendsto (fun τ : ℝ ↦ β * (1 + τ⁻¹) ^ (-(1 + β))) atTop (𝓝 β) := by
      simpa using (tendsto_const_nhds (x := β)).mul
        ((Real.continuousAt_rpow_const 1 (-(1 + β)) (Or.inl one_ne_zero)).tendsto.comp ht)
    exact hrp.congr' hev.symm
  exact tendsto_hurst_mesoscopicReaction_montrollWeiss hα hβ hβ.1 (half_pos hα.1)
    (paretoJumpPDF_even α) (integrable_paretoJumpPDF hα.1) (integral_paretoJumpPDF hα.1)
    (tendsto_rpow_mul_paretoJumpPDF α) hη_int hη_norm hη_tail
    (fun _ hh ↦ hurstTimeScale_pos hβ.1 (half_pos hα.1) hα hβ hh)
    (fun _ hh ↦ hurstTimeScale_scaling hβ.1 (half_pos hα.1) hα hβ hh.le) ρ₀ F k hs

end ReactionScalingLimit

/-! ### Section 2: Fractional Reaction-Diffusion PDE Fourier–Laplace Equivalence -/

section FractionalReactionPDE

private lemma riemannLiouvilleIntegral_ofReal_comp (μ a : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral μ a (fun τ ↦ (g τ : ℂ)) t =
      ((MeasureTheory.riemannLiouvilleIntegral μ a g t : ℝ) : ℂ) := by
  rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
    ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [Complex.real_smul, smul_eq_mul]

/-- Unilateral Laplace transform of the Riemann–Liouville fractional reaction integral
$\mathcal{L}[I_{0^+}^{1 - \beta} g](s) = \mathcal{L}[g](s)\,s^{\beta - 1}$ for
$\beta \in (0, 1)$ and $\mathrm{Re}(s) > 0$. -/
theorem oneSidedLaplace_riemannLiouvilleIntegral_reaction {β : ℝ} {s : ℂ} {g : ℝ → ℝ}
    (hβ : β ∈ Ioo 0 1) (hs : 0 < s.re)
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace
        (fun t ↦ ((MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 g t : ℝ) : ℂ)) s =
      PaleyWiener.oneSidedLaplace (fun t ↦ (g t : ℂ)) s * s ^ (((β - 1 : ℝ) : ℂ)) := by
  have hsub := MeasureTheory.oneSidedLaplace_riemannLiouvilleSubstantialIntegral
    (α := 1 - β) (lam := 0) (z := s) (g := fun τ ↦ (g τ : ℂ))
    (sub_pos.mpr hβ.2) (by simpa using hs) hg
  rw [add_zero] at hsub
  have hfn : (fun t ↦ ((MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 g t : ℝ) : ℂ)) =
      MeasureTheory.riemannLiouvilleSubstantialIntegral (1 - β) 0 (fun τ ↦ (g τ : ℂ)) := by
    ext t
    rw [MeasureTheory.riemannLiouvilleSubstantialIntegral_lam_zero,
      riemannLiouvilleIntegral_ofReal_comp]
  rw [hfn, hsub, show -(((1 - β : ℝ) : ℂ)) = (((β - 1 : ℝ) : ℂ)) by push_cast; ring, mul_comm]

/-- Commutation of spatial `angularFourier` with the Riemann–Liouville fractional integral
$I_{0^+}^{1 - \beta}$. -/
theorem angularFourier_riemannLiouvilleIntegral {β t : ℝ} {F : ℝ → ℝ → ℝ}
    (hKF : Integrable (fun p : ℝ × ℝ ↦ (t - p.2) ^ (-β) * F p.1 p.2)
      (volume.prod (volume.restrict (Ioo 0 t)))) (k : ℝ) :
    angularFourier
        (fun x ↦ ((MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t : ℝ) : ℂ)) k =
      MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
        (fun τ ↦ angularFourier (fun x ↦ (F x τ : ℂ)) k) t := by
  let H : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-(Complex.I * (k : ℂ) * (p.1 : ℂ))) *
    ((((t - p.2) ^ (-β) / Real.Gamma (1 - β) * F p.1 p.2 : ℝ) : ℂ))
  have hK' : Integrable (fun p : ℝ × ℝ ↦ (t - p.2) ^ (-β) / Real.Gamma (1 - β) * F p.1 p.2)
      (volume.prod (volume.restrict (Ioo 0 t))) :=
    (hKF.const_mul (Real.Gamma (1 - β))⁻¹).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
  have hH_int : Integrable H (volume.prod (volume.restrict (Ioo 0 t))) :=
    hK'.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hK'.aestronglyMeasurable))
      (ae_of_all _ fun p ↦ by
        dsimp only [H]; rw [norm_mul, show -(Complex.I * (k : ℂ) * (p.1 : ℂ)) =
          ((-(k * p.1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  have hlhs : angularFourier
      (fun x ↦ ((MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t : ℝ) : ℂ)) k =
      ∫ x : ℝ, ∫ τ in Ioo 0 t, H (x, τ) := by
    rw [angularFourier_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [H]; rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_complex_ofReal,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
      rw [show 1 - β - 1 = -β by ring, smul_eq_mul]
  rw [hlhs, integral_integral_swap hH_int, MeasureTheory.riemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [Complex.real_smul, show 1 - β - 1 = -β by ring, angularFourier_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [H]; push_cast; ring)

/-- Joint Fourier–Laplace transform of the Riemann–Liouville fractional reaction integral:
$\mathcal{L}[\mathcal{F}[I_{0^+}^{1 - \beta} F]](k, s) =
\mathcal{L}[\mathcal{F}[F]](k, s)\,s^{\beta - 1}$ for $\beta \in (0, 1)$ and $\mathrm{Re}(s) > 0$.
-/
theorem fourierLaplace_riemannLiouvilleIntegral_reaction {β : ℝ} {s : ℂ} {F : ℝ → ℝ → ℝ}
    (hβ : β ∈ Ioo 0 1) (hs : 0 < s.re)
    (hKF : ∀ t > 0, Integrable (fun p : ℝ × ℝ ↦ (t - p.2) ^ (-β) * F p.1 p.2)
      (volume.prod (volume.restrict (Ioo 0 t)))) (k : ℝ)
    (hLF : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (F x t : ℂ)) k) (Ioi 0)) :
    fourierLaplace (fun x t ↦ MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t) k s =
      fourierLaplace F k s * s ^ (((β - 1 : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦ angularFourier (fun x ↦ (F x t : ℂ)) k
  have hcomm : PaleyWiener.oneSidedLaplace (fun t ↦ angularFourier
      (fun x ↦ ((MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t : ℝ) : ℂ)) k) s =
      PaleyWiener.oneSidedLaplace (MeasureTheory.riemannLiouvilleSubstantialIntegral (1 - β) 0 g)
        s := by
    rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      dsimp only [g]
      rw [angularFourier_riemannLiouvilleIntegral (hKF t ht) k,
        MeasureTheory.riemannLiouvilleSubstantialIntegral_lam_zero]
  have hsub := MeasureTheory.oneSidedLaplace_riemannLiouvilleSubstantialIntegral
    (α := 1 - β) (lam := 0) (z := s) (g := g) (sub_pos.mpr hβ.2) (by simpa using hs) hLF
  rw [add_zero] at hsub
  rw [fourierLaplace_def, hcomm, hsub, show -(((1 - β : ℝ) : ℂ)) = (((β - 1 : ℝ) : ℂ)) by
    push_cast; ring, mul_comm, ← fourierLaplace_def]

/-- Algebraic equivalence of the Fourier–Laplace fractional reaction-diffusion equation with
$\mathcal{L}[\mathcal{F}[u]](k, s) =
(\mathcal{F}[u(\cdot, 0)](k) + \mathcal{L}[\mathcal{F}[F]](k, s))
\frac{s^{\beta - 1}}{s^\beta + |k|^\alpha}$ for $\beta \in (0, 1)$ and $\mathrm{Re}(s) > 0$.
(Note: lines 828–829 of `ex_article.tex` contain minor copy-paste/bracket typos printing
$\mathcal{F}[u(\cdot, t)]$ in place of $\mathcal{F}[F(\cdot, t)]$; the mathematically intended
reaction term $\mathcal{L}[\mathcal{F}[F]](k, s)$ from lines 826 and 792 is used here.) -/
theorem fracReactionDiffusion_fourierLaplace_iff {α β : ℝ} (hβ : β ∈ Ioo 0 1)
    {u F : ℝ → ℝ → ℝ} (k : ℝ) {s : ℂ} (hs : 0 < s.re) :
    ((s * fourierLaplace u k s - angularFourier (fun x ↦ (u x 0 : ℂ)) k) *
          s ^ (((β - 1 : ℝ) : ℂ)) =
        -((|k| ^ α : ℝ) : ℂ) * fourierLaplace u k s +
          fourierLaplace F k s * s ^ (((β - 1 : ℝ) : ℂ))) ↔
      fourierLaplace u k s =
        (angularFourier (fun x ↦ (u x 0 : ℂ)) k + fourierLaplace F k s) *
          (s ^ (((β - 1 : ℝ) : ℂ)) / (s ^ (β : ℂ) + ((|k| ^ α : ℝ) : ℂ))) := by
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hpow : s * s ^ (((β - 1 : ℝ) : ℂ)) = s ^ (β : ℂ) := by
    nth_rw 1 [← Complex.cpow_one s]; rw [← Complex.cpow_add _ _ hs_ne]; congr 1; push_cast; ring
  have hden : s ^ (β : ℂ) + ((|k| ^ α : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Real.rpow_nonneg (abs_nonneg k) α, re_cpow_pos_of_re_pos' hβ hs]
  rw [sub_mul, mul_right_comm s _ _, hpow, ← mul_div_assoc, eq_div_iff hden]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

private lemma integrableOn_exp_riemannLiouville {β : ℝ} {s : ℂ} {g : ℝ → ℂ} (hβ : β ∈ Ioo 0 1)
    (hs : 0 < s.re)
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * g t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 g t)
      (Ioi 0) := by
  have hker : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * (((t ^ (-β) / Real.Gamma (1 - β) : ℝ) : ℂ))) (Ioi 0) := by
    have hreal : IntegrableOn (fun t : ℝ ↦ t ^ (-β) * Real.exp (-s.re * t)) (Ioi 0) volume := by
      simpa [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
        (by linarith [hβ.2] : -1 < -β) zero_lt_one hs
    refine (hreal.const_mul (|Real.Gamma (1 - β)|)⁻¹).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((measurable_id.pow_const (-β)).div_const _).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    have hre : (-s * (t : ℂ)).re = -s.re * t := by simp [Complex.mul_re]
    rw [hre, div_eq_mul_inv]; exact le_of_eq (by ring)
  refine (integrable_posConvolution hg hker (ContinuousLinearMap.mul ℝ ℂ)).integrableOn.congr_fun
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [posConvolution, indicator_of_mem ht, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo, MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  simp only [ContinuousLinearMap.mul_apply', Complex.real_smul, show 1 - β - 1 = -β by ring]
  have hexp : Complex.exp (-s * (t : ℂ)) =
      Complex.exp (-s * (τ : ℂ)) * Complex.exp (-s * ((t - τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Every classical solution $u$ of the fractional reaction-diffusion PDE
$\partial_t^\beta u = \partial_{|x|}^\alpha u + I_{0^+}^{1 - \beta} F$ ($\alpha \in (0, 2)$,
$\beta \in (0, 1)$) with initial density $u(x, 0) = \rho_0(x)$ satisfies
$\mathcal{L}[\mathcal{F}[u]](k, s) = (\mathcal{F}[\rho_0](k) + \mathcal{L}[\mathcal{F}[F]](k, s))
\frac{s^{\beta - 1}}{s^\beta + |k|^\alpha}$ for all $k \in \mathbb{R}$ and $\mathrm{Re}(s) > 0$.
-/
theorem fourierLaplace_of_fracReactionDiffusion {α β : ℝ} {s : ℂ} {ρ₀ : ℝ → ℝ} {u F : ℝ → ℝ → ℝ}
    (hα : α ∈ Ioo 0 2) (hβ : β ∈ Ioo 0 1) (hs : 0 < s.re)
    (hpde : ∀ x : ℝ, ∀ t > 0, MeasureTheory.caputoDeriv β 0 (u x) t =
      rieszSingularIntegral α (fun y ↦ u y t) x +
        MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t)
    (hinit : ∀ x : ℝ, u x 0 = ρ₀ x)
    (hu_cd : ∀ t > 0, ContDiff ℝ 2 (fun x ↦ u x t))
    (hu_int : ∀ t ≥ 0, Integrable (fun x ↦ u x t) volume)
    (hu2_int : ∀ t > 0, Integrable (iteratedDeriv 2 (fun x ↦ u x t)) volume)
    (hdiff : ∀ x : ℝ, ∀ t > 0, DifferentiableAt ℝ (u x) t)
    (h0 : ∀ x : ℝ, Tendsto (u x) (𝓝[>] 0) (𝓝 (u x 0)))
    (hB₀ : ∃ B₀ : ℝ → ℝ, Integrable B₀ volume ∧ ∀ᶠ t in 𝓝[>] 0, ∀ x : ℝ, |u x t| ≤ B₀ x)
    (hB₁ : ∀ τ > 0, ∃ B : ℝ → ℝ, Integrable B volume ∧ ∀ᶠ r in 𝓝 τ, ∀ x : ℝ, |deriv (u x) r| ≤ B x)
    (hK : ∀ t > 0, Integrable (fun p : ℝ × ℝ ↦ (t - p.2) ^ (-β) * deriv (u p.1) p.2)
      (volume.prod (volume.restrict (Ioo 0 t))))
    (hKF : ∀ t > 0, Integrable (fun p : ℝ × ℝ ↦ (t - p.2) ^ (-β) * F p.1 p.2)
      (volume.prod (volume.restrict (Ioo 0 t)))) (k : ℝ)
    (hg : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (u x t : ℂ)) k) (Ioi 0))
    (hg' : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ ((deriv (u x) t : ℝ) : ℂ)) k) (Ioi 0))
    (hLF : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (F x t : ℂ)) k) (Ioi 0)) :
    fourierLaplace u k s =
      (angularFourier (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplace F k s) *
        (s ^ (((β - 1 : ℝ) : ℂ)) / (s ^ (β : ℂ) + ((|k| ^ α : ℝ) : ℂ))) := by
  have hnorm_e : ∀ x : ℝ, ‖Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))‖ = 1 := fun x ↦ by
    rw [show -(Complex.I * (k : ℂ) * (x : ℂ)) = ((-(k * x) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hF_add : ∀ t > 0,
      angularFourier (fun x ↦ ((MeasureTheory.caputoDeriv β 0 (u x) t : ℝ) : ℂ)) k =
        angularFourier (fun x ↦ (rieszSingularIntegral α (fun y ↦ u y t) x : ℂ)) k +
          angularFourier (fun x ↦
            ((MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t : ℝ) : ℂ)) k := fun t ht ↦ by
    have hr_int : Integrable (fun x ↦ rieszSingularIntegral α (fun y ↦ u y t) x) volume :=
      integrable_rieszSingularIntegral hα (hu_cd t ht) (hu_int t ht.le) (hu2_int t ht)
    have hrl_int : Integrable
        (fun x ↦ MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t) volume := by
      have hscaled : Integrable (fun p : ℝ × ℝ ↦ (t - p.2) ^ (-β) / Real.Gamma (1 - β) * F p.1 p.2)
          (volume.prod (volume.restrict (Ioo 0 t))) :=
        ((hKF t ht).const_mul (Real.Gamma (1 - β))⁻¹).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
      exact hscaled.integral_prod_left.congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [MeasureTheory.riemannLiouvilleIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          rw [show 1 - β - 1 = -β by ring, smul_eq_mul])
    have he1 : Integrable (fun x : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
        (rieszSingularIntegral α (fun y ↦ u y t) x : ℂ)) volume :=
      hr_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hr_int.aestronglyMeasurable))
        (ae_of_all _ fun x ↦ by rw [norm_mul, hnorm_e x, one_mul, Complex.norm_real])
    have he2 : Integrable (fun x : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
        ((MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t : ℝ) : ℂ)) volume :=
      hrl_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hrl_int.aestronglyMeasurable))
        (ae_of_all _ fun x ↦ by rw [norm_mul, hnorm_e x, one_mul, Complex.norm_real])
    rw [angularFourier_def, angularFourier_def, angularFourier_def, ← integral_add he1 he2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hpde x t ht]; push_cast; ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      angularFourier (fun x ↦ (rieszSingularIntegral α (fun y ↦ u y t) x : ℂ)) k) (Ioi 0) :=
    IntegrableOn.congr_fun (hg.const_mul (-((|k| ^ α : ℝ) : ℂ))) (fun t (ht : 0 < t) ↦ by
      rw [angularFourier_rieszSingularIntegral hα (hu_cd t ht) (hu_int t ht.le) (hu2_int t ht) k]
      ring) measurableSet_Ioi
  have hint2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      angularFourier (fun x ↦
        ((MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t : ℝ) : ℂ)) k) (Ioi 0) :=
    (integrableOn_exp_riemannLiouville hβ hs hLF).congr_fun (fun t (ht : 0 < t) ↦ by
      dsimp only; rw [angularFourier_riemannLiouvilleIntegral (hKF t ht) k]) measurableSet_Ioi
  have heq : fourierLaplace (fun x t ↦ MeasureTheory.caputoDeriv β 0 (u x) t) k s =
      fourierLaplace (fun x t ↦ rieszSingularIntegral α (fun y ↦ u y t) x) k s +
        fourierLaplace (fun x t ↦ MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t)
          k s := by
    rw [fourierLaplace_def, fourierLaplace_def, fourierLaplace_def, PaleyWiener.oneSidedLaplace_def,
      PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def, ← integral_add hint1 hint2]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [hF_add t ht, mul_add]
  rw [fourierLaplace_caputoDeriv hβ hs hu_int hdiff h0 hB₀ hB₁ hK k hg hg',
    fourierLaplace_rieszSingularIntegral hα hu_cd (fun t ht ↦ hu_int t ht.le) hu2_int k s,
    fourierLaplace_riemannLiouvilleIntegral_reaction hβ hs hKF k hLF] at heq
  have hsol := (fracReactionDiffusion_fourierLaplace_iff hβ k hs).mp heq
  rwa [show (fun x : ℝ ↦ (u x 0 : ℂ)) = fun x ↦ (ρ₀ x : ℂ) from funext fun x ↦ by rw [hinit x]]
    at hsol

end FractionalReactionPDE

/-! ### Section 3: Joint Non-Vacuity Witnesses -/

section JointWitnesses

private lemma integral_Ioi_exp_neg_rate {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ τ in Ioi t, Real.exp (-a * τ)) = Real.exp (-a * t) / a := by
  have hd : ∀ τ ∈ Ici t,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-a * u) / a) (Real.exp (-a * τ)) τ := fun τ _ ↦ by
    have h1 := ((((hasDerivAt_id τ).const_mul (-a)).exp).neg).div_const a
    exact h1.congr_deriv (by dsimp only [id_eq]; field_simp [ha.ne'])
  have ht : Tendsto (fun u : ℝ ↦ -Real.exp (-a * u) / a) atTop (𝓝 0) := by
    have hmul : Tendsto (fun u : ℝ ↦ -a * u) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp hmul).neg).div_const a
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ (Real.exp_pos _).le) ht]; ring

private lemma integral_Ioo_exp_neg_half {t : ℝ} (ht : 0 < t) :
    (∫ τ in Ioo (0 : ℝ) t, (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * τ)) =
      1 - Real.exp (-(1 / 2 : ℝ) * t) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
  have hd : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * u))
        ((1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * τ)) τ := fun τ _ ↦
    ((((hasDerivAt_id τ).const_mul (-(1 / 2 : ℝ))).exp).neg).congr_deriv (by
      dsimp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp; ring

private lemma integrable_stdGaussNd (d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∏ i : Fin d, (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x.ofLp i) ^ 2)) volume := by
  have h1 : Integrable (fun u : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2)) volume := by
    simpa [one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.sqrt Real.pi)⁻¹
  have hpi : Integrable (fun f : Fin d → ℝ ↦
      ∏ i : Fin d, (Real.sqrt Real.pi)⁻¹ * Real.exp (-(f i) ^ 2)) volume :=
    Integrable.fintype_prod (f := fun (_ : Fin d) (u : ℝ) ↦
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2)) (fun _ ↦ h1)
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  exact hmp.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding |>.mpr hpi

private lemma integral_stdGaussNd (d : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin d),
      ∏ i : Fin d, (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x.ofLp i) ^ 2)) = 1 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hcomp := hmp.integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun f : Fin d → ℝ ↦ ∏ i : Fin d, (Real.sqrt Real.pi)⁻¹ * Real.exp (-(f i) ^ 2))
  rw [show (∫ x : EuclideanSpace ℝ (Fin d),
      ∏ i : Fin d, (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x.ofLp i) ^ 2)) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (fun f : Fin d → ℝ ↦ ∏ i : Fin d, (Real.sqrt Real.pi)⁻¹ * Real.exp (-(f i) ^ 2))
          ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) by rfl,
    hcomp, show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d ↦ volume) from rfl,
    integral_fintype_prod_eq_prod (f := fun (_ : Fin d) (u : ℝ) ↦
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2))]
  have h1 : (∫ u : ℝ, (Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2)) = 1 := by
    have hg : (∫ u : ℝ, Real.exp (-u ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [integral_const_mul, hg, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
  simp [h1]

/-- Joint non-vacuity witness for `fourierLaplaceNd_eq_mesoscopicReaction_montrollWeiss` in every
dimension $d \in \mathbb{N}$: Gaussian jump and initial densities with exponential waiting times
and nonzero reaction source $F(\vec{x}, t) = \mathrm{e}^{-t / 2}(\frac{1}{2}\rho_0(\vec{x}) -
(\rho_0 * w)(\vec{x}))$ satisfy every hypothesis simultaneously for all $\vec{k} \in \mathbb{R}^d$
and $\mathrm{Re}(s) > 0$. -/
theorem exists_mesoscopicReaction_witness (d : ℕ) :
    ∃ (ρ₀ w : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
      (j ρ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
      Integrable ρ₀ volume ∧ Integrable w volume ∧ (∫ y : EuclideanSpace ℝ (Fin d), w y = 1) ∧
      IntegrableOn η (Ioi 0) volume ∧ (∫ τ in Ioi (0 : ℝ), η τ = 1) ∧
      (∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d),
        ρ x t = mesoscopicMasterRHS ρ₀ (fun y τ ↦ w y * η τ) j x t) ∧
      (∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d),
        j x t = mesoscopicFluxRHS ρ₀ (fun y τ ↦ w y * η τ) j F x t) ∧
      (∃ x : EuclideanSpace ℝ (Fin d), ∃ t > 0, F x t ≠ 0) ∧
      (∀ (k : EuclideanSpace ℝ (Fin d)) (s : ℂ), 0 < s.re →
        fourierLaplaceNd ρ k s = mesoscopicReactionTransformNd ρ₀ w η F k s) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∏ i : Fin d, (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x.ofLp i) ^ 2)
  let η : ℝ → ℝ := fun τ ↦ Real.exp (-τ)
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ Real.exp (-t / 2) * g x
  let j : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ (1 / 2) * Real.exp (-t / 2) * g x
  let conv : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ z : EuclideanSpace ℝ (Fin d), g (x - z) * g z
  let F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦
    Real.exp (-t / 2) * ((1 / 2) * g x - conv x)
  have hg_int : Integrable g volume := integrable_stdGaussNd d
  have hg_norm : ∫ x : EuclideanSpace ℝ (Fin d), g x = 1 := integral_stdGaussNd d
  have hg_nn : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ g x := fun x ↦
    Finset.prod_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.exp_pos _).le
  have hη_int : IntegrableOn η (Ioi 0) volume := by
    simpa [η] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr zero_lt_one) 0
  have hη_norm : (∫ τ in Ioi (0 : ℝ), η τ) = 1 := by
    simpa [η] using integral_Ioi_exp_neg_rate zero_lt_one 0
  have hψ_eq : ∀ t : ℝ, survivalProbNd (fun y τ ↦ g y * η τ) t = Real.exp (-t) := fun t ↦ by
    rw [survivalProbNd_mul hg_norm t]
    simpa [η] using integral_Ioi_exp_neg_rate zero_lt_one t
  have htime : ∀ t > 0, Real.exp (-t) +
      ∫ τ in Ioo (0 : ℝ) t, (1 / 2) * Real.exp (-(t - τ) / 2) * Real.exp (-τ) =
        Real.exp (-t / 2) := fun t ht ↦ by
    have hpull : (∫ τ in Ioo (0 : ℝ) t, (1 / 2) * Real.exp (-(t - τ) / 2) * Real.exp (-τ)) =
        Real.exp (-t / 2) * ∫ τ in Ioo (0 : ℝ) t, (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * τ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      have he : Real.exp (-(t - τ) / 2) * Real.exp (-τ) =
          Real.exp (-t / 2) * Real.exp (-(1 / 2 : ℝ) * τ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [mul_assoc, he]; ring
    rw [hpull, integral_Ioo_exp_neg_half ht, mul_sub, mul_one, ← Real.exp_add,
      show -t / 2 + -(1 / 2 : ℝ) * t = -t by ring]; ring
  have hρ_eq : ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ρ x t = mesoscopicMasterRHS g (fun y τ ↦ g y * η τ) j x t := fun t ht x ↦ by
    rw [mesoscopicMasterRHS_def]
    simp_rw [hψ_eq]
    have hfac : (∫ τ in Ioo (0 : ℝ) t, j x (t - τ) * Real.exp (-τ)) =
        g x * ∫ τ in Ioo (0 : ℝ) t, (1 / 2) * Real.exp (-(t - τ) / 2) * Real.exp (-τ) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp only [j]; ring
    rw [hfac, ← mul_add, htime t ht]; dsimp only [ρ]; ring
  have hj_eq : ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      j x t = mesoscopicFluxRHS g (fun y τ ↦ g y * η τ) j F x t := fun t ht x ↦ by
    rw [mesoscopicFluxRHS_def]
    have h1 : (∫ z : EuclideanSpace ℝ (Fin d), g (x - z) * (g z * η t)) =
        conv x * Real.exp (-t) := by
      dsimp only [conv, η]; rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have h2 : (∫ τ in Ioo (0 : ℝ) t,
        ∫ z : EuclideanSpace ℝ (Fin d), j (x - z) (t - τ) * (g z * η τ)) =
        conv x * ∫ τ in Ioo (0 : ℝ) t, (1 / 2) * Real.exp (-(t - τ) / 2) * Real.exp (-τ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      dsimp only [j, conv, η]; rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [h1, h2, add_assoc, ← mul_add, htime t ht]; dsimp only [F, j]; ring
  have hconv_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g (p.1 - p.2) * g p.2)
      (volume.prod volume) :=
    (hg_int.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg_int).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hconv_int : Integrable conv volume := hconv_prod.integral_prod_left
  have hconv_val : ∫ x : EuclideanSpace ℝ (Fin d), conv x = 1 := by
    have h := angularFourierEuclidean_spatialConv hg_int hg_int 0
    simp only [MeasureTheory.angularFourierEuclidean_apply, inner_zero_right, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, integral_complex_ofReal] at h
    exact Complex.ofReal_injective (by simpa [conv, hg_norm] using h)
  have hF_ne : ∃ x : EuclideanSpace ℝ (Fin d), ∃ t > 0, F x t ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : (∫ x : EuclideanSpace ℝ (Fin d), F x 1) = 0 := by
      rw [show (fun x ↦ F x 1) = fun _ ↦ 0 from funext fun x ↦ hall x 1 zero_lt_one, integral_zero]
    have hval : (∫ x : EuclideanSpace ℝ (Fin d), F x 1) = Real.exp (-1 / 2) * (-(1 / 2)) := by
      dsimp only [F]
      rw [integral_const_mul, integral_sub (hg_int.const_mul _) hconv_int, integral_const_mul,
        hg_norm, hconv_val]; ring
    have hpos : Real.exp (-1 / 2) * (1 / 2 : ℝ) > 0 := by positivity
    linarith
  refine ⟨g, g, η, j, ρ, F, hg_int, hg_int, hg_norm, hη_int, hη_norm, hρ_eq, hj_eq, hF_ne, ?_⟩
  intro k s hs
  have hFt : ∀ t > 0, Integrable (fun x ↦ F x t) volume := fun t _ ↦
    ((hg_int.const_mul (1 / 2)).sub hconv_int).const_mul (Real.exp (-t / 2))
  have hjψ : ∀ t > 0, Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        j q.1 (t - q.2) * survivalProbNd (fun y τ ↦ g y * η τ) q.2)
      (volume.prod (volume.restrict (Ioo 0 t))) := fun t _ ↦ by
    have hτ : IntegrableOn
        (fun τ : ℝ ↦ (1 / 2) * Real.exp (-(t - τ) / 2) * Real.exp (-τ)) (Ioo 0 t) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    exact (hg_int.mul_prod hτ).congr (ae_of_all _ fun q ↦ by
      dsimp only [j]; rw [hψ_eq q.2]; ring)
  have hI2 : ∀ t > 0, Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
        j (q.1 - q.2.2) (t - q.2.1) * (g q.2.2 * η q.2.1))
      (volume.prod ((volume.restrict (Ioo 0 t)).prod volume)) := fun t _ ↦ by
    have hτ : IntegrableOn
        (fun τ : ℝ ↦ (1 / 2) * Real.exp (-(t - τ) / 2) * η τ) (Ioo 0 t) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    have htriple : Integrable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
        (g (p.1.1 - p.1.2) * g p.1.2) * ((1 / 2) * Real.exp (-(t - p.2) / 2) * η p.2))
        ((volume.prod volume).prod (volume.restrict (Ioo 0 t))) :=
      hconv_prod.mul_prod hτ
    let e : EuclideanSpace ℝ (Fin d) × (ℝ × EuclideanSpace ℝ (Fin d)) ≃ᵐ
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ :=
      ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.prodComm)).trans
        (MeasurableEquiv.prodAssoc).symm
    have hmp : MeasurePreserving e
        (volume.prod ((volume.restrict (Ioo 0 t)).prod volume))
        ((volume.prod volume).prod (volume.restrict (Ioo 0 t))) :=
      ((MeasurePreserving.id _).prod (Measure.measurePreserving_swap)).trans
        (measurePreserving_prodAssoc volume volume (volume.restrict (Ioo 0 t))).symm
    exact (hmp.integrable_comp_emb e.measurableEmbedding |>.mpr htriple).congr
      (ae_of_all _ fun ⟨x, τ, z⟩ ↦ by
        have he : e (x, τ, z) = ((x, z), τ) := rfl
        rw [Function.comp_apply, he]; dsimp only [j]; ring)
  have hexp_int : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (Real.exp (-t / 2) : ℂ)) (Ioi 0) volume := by
    have hreal : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re + 1 / 2) * t)) (Ioi 0) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (by linarith : -(s.re + 1 / 2) < 0) 0
    exact hreal.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t ↦ by
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          ← Real.exp_add]
        exact le_of_eq (by congr 1; simp [Complex.mul_re]; ring))
  have hLj : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun x ↦ (j x t : ℂ)) k) (Ioi 0) := by
    have hfac : ∀ t : ℝ, MeasureTheory.angularFourierEuclidean (fun x ↦ (j x t : ℂ)) k =
        ((1 / 2 : ℂ) * MeasureTheory.angularFourierEuclidean (fun x ↦ (g x : ℂ)) k) *
          (Real.exp (-t / 2) : ℂ) := fun t ↦ by
      rw [MeasureTheory.angularFourierEuclidean_apply, MeasureTheory.angularFourierEuclidean_apply,
        ← integral_const_mul, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [j]; push_cast; ring)
    exact (hexp_int.const_mul
      ((1 / 2 : ℂ) * MeasureTheory.angularFourierEuclidean (fun x ↦ (g x : ℂ)) k)).congr
      (ae_of_all _ fun t ↦ by dsimp only; rw [hfac t]; ring)
  have hLF : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun x ↦ (F x t : ℂ)) k) (Ioi 0) := by
    have hfac : ∀ t : ℝ, MeasureTheory.angularFourierEuclidean (fun x ↦ (F x t : ℂ)) k =
        MeasureTheory.angularFourierEuclidean (fun x ↦ (((1 / 2) * g x - conv x : ℝ) : ℂ)) k *
          (Real.exp (-t / 2) : ℂ) := fun t ↦ by
      rw [MeasureTheory.angularFourierEuclidean_apply, MeasureTheory.angularFourierEuclidean_apply,
        ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [F]; push_cast; ring)
    exact (hexp_int.const_mul
      (MeasureTheory.angularFourierEuclidean (fun x ↦ (((1 / 2) * g x - conv x : ℝ) : ℂ)) k)).congr
      (ae_of_all _ fun t ↦ by dsimp only; rw [hfac t]; ring)
  have hne : MeasureTheory.angularFourierEuclidean (fun x ↦ (g x : ℂ)) k *
      PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s ≠ 1 := by
    have hnorm_g : ‖MeasureTheory.angularFourierEuclidean (fun x ↦ (g x : ℂ)) k‖ ≤ 1 := by
      rw [MeasureTheory.angularFourierEuclidean_apply]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      rw [← hg_norm]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only
        rw [norm_mul, show -Complex.I * (⟪x, k⟫_ℝ : ℂ) = ((-⟪x, k⟫_ℝ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hg_nn x)])
    have hnorm_η : ‖PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s‖ < 1 := by
      rw [PaleyWiener.oneSidedLaplace_def]
      have hle : ‖∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * (η τ : ℂ)‖ ≤
          ∫ τ in Ioi (0 : ℝ), Real.exp (-(s.re + 1) * τ) :=
        (norm_integral_le_integral_norm _).trans (le_of_eq <|
          setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
            rw [norm_mul, Complex.norm_exp, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
            congr 1; simp [Complex.mul_re]; ring)
      rw [integral_Ioi_exp_neg_rate (by linarith : 0 < s.re + 1) 0, mul_zero, Real.exp_zero] at hle
      exact hle.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
    intro heq
    have h1 : (1 : ℝ) = ‖MeasureTheory.angularFourierEuclidean (fun x ↦ (g x : ℂ)) k‖ *
        ‖PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s‖ := by rw [← norm_mul, heq, norm_one]
    nlinarith [norm_nonneg (PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s)]
  exact fourierLaplaceNd_eq_mesoscopicReaction_montrollWeiss hs hρ_eq hj_eq hg_int hg_int hg_norm
    hη_int hη_norm hFt hjψ hI2 hLj hLF hne

private lemma integrable_cexp_rpow_Ioi {p : ℝ} (hp : -1 < p) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((t ^ p : ℝ) : ℂ)) (Ioi 0) volume := by
  have hreal : IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-s.re * t)) (Ioi 0) volume := by
    simpa [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hp zero_lt_one hs
  refine hreal.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (measurable_id.pow_const p).aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have hre : (-s * (t : ℂ)).re = -s.re * t := by simp [Complex.mul_re]
  rw [hre]; exact le_of_eq (mul_comm _ _)

private lemma rlInt_smul_real {μ a t : ℝ} {f : ℝ → ℝ} (c : ℝ)
    (hf : MeasureTheory.RiemannLiouvilleIntegrable μ a f t) :
    MeasureTheory.RiemannLiouvilleIntegrable μ a (c • f) t := by
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hf ⊢
  exact (hf.const_mul c).congr (ae_of_all _ fun _ ↦ by simp [smul_eq_mul]; ring)

/-- Joint non-vacuity witness for `fourierLaplace_of_fracReactionDiffusion`: for every
$\alpha \in (0, 2)$ and $\beta \in (0, 1)$, the time-varying non-steady classical solution
$u(x, t) = (1 + t)\,\mathrm{e}^{-x^2}$ with initial density $\rho_0(x) = \mathrm{e}^{-x^2}$ and
fractional reaction source
$F(x, t) = \mathrm{e}^{-x^2} - (\partial_{|x|}^\alpha \mathrm{e}^{-\cdot^2})(x)
(t^{\beta - 1}/\Gamma(\beta) + t^\beta/\Gamma(1 + \beta))$ satisfies the fractional
reaction-diffusion PDE, initial condition, and Fourier–Laplace formula for all $k \in \mathbb{R}$
and $\mathrm{Re}(s) > 0$. -/
theorem exists_mesoscopicReaction_pde_witness {α β : ℝ} (hα : α ∈ Ioo 0 2) (hβ : β ∈ Ioo 0 1) :
    ∃ (ρ₀ : ℝ → ℝ) (u F : ℝ → ℝ → ℝ),
      (∀ x : ℝ, u x 0 = ρ₀ x) ∧
      (∀ x : ℝ, ∀ t > 0, MeasureTheory.caputoDeriv β 0 (u x) t =
        rieszSingularIntegral α (fun y ↦ u y t) x +
          MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t) ∧
      u 0 0 ≠ 0 ∧ deriv (u 0) 1 ≠ 0 ∧
      (∀ (k : ℝ) (s : ℂ), 0 < s.re →
        fourierLaplace u k s =
          (angularFourier (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplace F k s) *
            (s ^ (((β - 1 : ℝ) : ℂ)) / (s ^ (β : ℂ) + ((|k| ^ α : ℝ) : ℂ)))) := by
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2)
  let Rφ : ℝ → ℝ := rieszSingularIntegral α φ
  let u : ℝ → ℝ → ℝ := fun x t ↦ (1 + t) * φ x
  let F : ℝ → ℝ → ℝ := fun x t ↦
    φ x - Rφ x * (t ^ (β - 1) / Real.Gamma β + t ^ β / Real.Gamma (1 + β))
  have hφ_cd : ContDiff ℝ 2 φ := by dsimp only [φ]; fun_prop
  have hφ_int : Integrable φ volume := by
    simpa [φ, one_mul] using integrable_exp_neg_mul_sq zero_lt_one
  have hφ_deriv : ∀ y : ℝ, HasDerivAt φ (-2 * y * φ y) y := fun y ↦
    (((hasDerivAt_pow 2 y).neg).exp).congr_deriv (by dsimp only [φ, Pi.neg_apply]; ring)
  have hφ_d2 : ∀ x : ℝ, iteratedDeriv 2 φ x = (4 * x ^ 2 - 2) * φ x := fun x ↦ by
    have hd1 : deriv φ = fun y ↦ -2 * y * φ y := funext fun y ↦ (hφ_deriv y).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have ha : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    exact ((ha.mul (hφ_deriv x)).congr_deriv (by ring)).deriv
  have hφ2_int : Integrable (iteratedDeriv 2 φ) volume := by
    have hhalf : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2 * φ x) volume := by
      refine (hhalf.const_mul 2).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)]
      have hexp : x ^ 2 / 2 + 1 ≤ Real.exp (x ^ 2 / 2) := Real.add_one_le_exp (x ^ 2 / 2)
      have hmul : x ^ 2 * Real.exp (-x ^ 2) =
          (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hbd : x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ 2 := by
        have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
        rw [show -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ hpos]
        linarith
      change x ^ 2 * Real.exp (-x ^ 2) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
      rw [hmul]; exact mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
    exact ((hsq.const_mul 4).sub (hφ_int.const_mul 2)).congr (ae_of_all _ fun x ↦ by
      dsimp only [Pi.sub_apply]; rw [hφ_d2 x]; ring)
  have hRφ_int : Integrable Rφ volume := integrable_rieszSingularIntegral hα hφ_cd hφ_int hφ2_int
  have hdu : ∀ x t : ℝ, deriv (u x) t = φ x := fun x t ↦ by
    have hd : HasDerivAt (u x) (φ x) t := by
      simpa using (((hasDerivAt_id t).const_add 1).mul_const (φ x))
    exact hd.deriv
  have hpde : ∀ x : ℝ, ∀ t > 0, MeasureTheory.caputoDeriv β 0 (u x) t =
      rieszSingularIntegral α (fun y ↦ u y t) x +
        MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t := fun x t ht ↦ by
    have hcap : MeasureTheory.caputoDeriv β 0 (u x) t =
        (t ^ (1 - β) / Real.Gamma (2 - β)) * φ x := by
      rw [MeasureTheory.caputoDeriv_def, show deriv (u x) = fun _ ↦ φ x from funext (hdu x),
        MeasureTheory.riemannLiouvilleIntegral_const (sub_pos.mpr hβ.2) ht.le (φ x),
        sub_zero, smul_eq_mul, show 1 - β + 1 = 2 - β by ring]
    have hriesz : rieszSingularIntegral α (fun y ↦ u y t) x = (1 + t) * Rφ x := by
      dsimp only [Rφ, u]
      rw [rieszSingularIntegral_def, rieszSingularIntegral_def, mul_left_comm (1 + t)]
      congr 1; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    have hrl_const : MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (fun _ ↦ φ x) t =
        (t ^ (1 - β) / Real.Gamma (2 - β)) * φ x := by
      rw [MeasureTheory.riemannLiouvilleIntegral_const (sub_pos.mpr hβ.2) ht.le (φ x),
        sub_zero, smul_eq_mul, show 1 - β + 1 = 2 - β by ring]
    have hrl_p1 : MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
        (fun τ : ℝ ↦ τ ^ (β - 1)) t = Real.Gamma β := by
      have h := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (a := 0) (sub_pos.mpr hβ.2)
        (by linarith [hβ.1] : -1 < β - 1) ht
      simp only [sub_zero, show β - 1 + 1 = β by ring, show 1 - β + (β - 1) = 0 by ring,
        zero_add, Real.Gamma_one, div_one, Real.rpow_zero, mul_one] at h
      exact h
    have hrl_p2 : MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
        (fun τ : ℝ ↦ τ ^ β) t = Real.Gamma (1 + β) * t := by
      have h := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (a := 0) (sub_pos.mpr hβ.2)
        (by linarith [hβ.1] : -1 < β) ht
      have hG2 : Real.Gamma (1 + 1) = 1 := by
        rw [Real.Gamma_add_one one_ne_zero, one_mul, Real.Gamma_one]
      simp only [sub_zero, show β + 1 = 1 + β by ring, show 1 - β + β = 1 by ring, hG2, div_one,
        Real.rpow_one] at h
      exact h
    have hi_c : MeasureTheory.RiemannLiouvilleIntegrable (1 - β) 0 (fun _ : ℝ ↦ φ x) t := by
      have h0 := MeasureTheory.riemannLiouvilleIntegrable_sub_rpow
        (sub_pos.mpr hβ.2) (by norm_num : (-1 : ℝ) < 0) 0 t
      have h0' : MeasureTheory.RiemannLiouvilleIntegrable (1 - β) 0 (fun _ : ℝ ↦ (1 : ℝ)) t := by
        rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h0 ⊢
        exact h0.congr_fun (fun τ _ ↦ by simp) measurableSet_Ioo
      simpa using rlInt_smul_real (φ x) h0'
    have hi_p1 : MeasureTheory.RiemannLiouvilleIntegrable (1 - β) 0
        (fun τ : ℝ ↦ τ ^ (β - 1)) t := by
      simpa [sub_zero] using MeasureTheory.riemannLiouvilleIntegrable_sub_rpow
        (sub_pos.mpr hβ.2) (by linarith [hβ.1] : -1 < β - 1) 0 t
    have hi_p2 : MeasureTheory.RiemannLiouvilleIntegrable (1 - β) 0
        (fun τ : ℝ ↦ τ ^ β) t := by
      simpa [sub_zero] using MeasureTheory.riemannLiouvilleIntegrable_sub_rpow
        (sub_pos.mpr hβ.2) (by linarith [hβ.1] : -1 < β) 0 t
    have hi_s1 : MeasureTheory.RiemannLiouvilleIntegrable (1 - β) 0
        (fun τ : ℝ ↦ (Real.Gamma β)⁻¹ * τ ^ (β - 1)) t :=
      rlInt_smul_real (Real.Gamma β)⁻¹ hi_p1
    have hi_s2 : MeasureTheory.RiemannLiouvilleIntegrable (1 - β) 0
        (fun τ : ℝ ↦ (Real.Gamma (1 + β))⁻¹ * τ ^ β) t :=
      rlInt_smul_real (Real.Gamma (1 + β))⁻¹ hi_p2
    have hF_rew : F x = (fun _ : ℝ ↦ φ x) - Rφ x •
        ((fun τ : ℝ ↦ (Real.Gamma β)⁻¹ * τ ^ (β - 1)) +
          fun τ : ℝ ↦ (Real.Gamma (1 + β))⁻¹ * τ ^ β) := by
      ext τ; dsimp only [F, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have hrl_F : MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (F x) t =
        (t ^ (1 - β) / Real.Gamma (2 - β)) * φ x - (1 + t) * Rφ x := by
      rw [hF_rew,
        MeasureTheory.riemannLiouvilleIntegral_sub hi_c (rlInt_smul_real _ (hi_s1.add hi_s2)),
        MeasureTheory.riemannLiouvilleIntegral_const_smul,
        MeasureTheory.riemannLiouvilleIntegral_add hi_s1 hi_s2,
        show (fun τ : ℝ ↦ (Real.Gamma β)⁻¹ * τ ^ (β - 1)) = (Real.Gamma β)⁻¹ • (fun τ ↦ τ ^ (β - 1))
          from rfl,
        show (fun τ : ℝ ↦ (Real.Gamma (1 + β))⁻¹ * τ ^ β) = (Real.Gamma (1 + β))⁻¹ • (fun τ ↦ τ ^ β)
          from rfl,
        MeasureTheory.riemannLiouvilleIntegral_const_smul,
        MeasureTheory.riemannLiouvilleIntegral_const_smul, hrl_const, hrl_p1, hrl_p2, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      have hG1 : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ.1).ne'
      have hG2 : Real.Gamma (1 + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hβ.1])).ne'
      field_simp [hG1, hG2]
    rw [hcap, hriesz, hrl_F]; ring
  refine ⟨φ, u, F, fun x ↦ by simp [u], hpde, by simp [u, φ], by rw [hdu]; simp [φ], ?_⟩
  intro k s hs
  have hB₀ : ∃ B₀ : ℝ → ℝ, Integrable B₀ volume ∧ ∀ᶠ t in 𝓝[>] 0, ∀ x : ℝ, |u x t| ≤ B₀ x := by
    refine ⟨fun x ↦ 2 * φ x, hφ_int.const_mul 2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht x
    dsimp only [u]
    rw [abs_mul, abs_of_pos (by linarith [ht.1] : 0 < 1 + t), abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos (-x ^ 2), ht.2]
  have hB₁ : ∀ τ > 0, ∃ B : ℝ → ℝ, Integrable B volume ∧
      ∀ᶠ r in 𝓝 τ, ∀ x : ℝ, |deriv (u x) r| ≤ B x := fun _ _ ↦
    ⟨φ, hφ_int, Filter.Eventually.of_forall fun r x ↦ by
      rw [hdu x r, abs_of_pos (Real.exp_pos _)]⟩
  have hK : ∀ t > 0, Integrable (fun p : ℝ × ℝ ↦ (t - p.2) ^ (-β) * deriv (u p.1) p.2)
      (volume.prod (volume.restrict (Ioo 0 t))) := fun t _ ↦ by
    have hτ : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-β)) (Ioo 0 t) volume := by
      have h0 := MeasureTheory.riemannLiouvilleIntegrable_sub_rpow
        (sub_pos.mpr hβ.2) (by norm_num : (-1 : ℝ) < 0) 0 t
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h0
      exact IntegrableOn.congr_fun (h0.const_mul (Real.Gamma (1 - β))) (fun τ _ ↦ by
        simp only [sub_zero, Real.rpow_zero, smul_eq_mul, mul_one, show 1 - β - 1 = -β by ring]
        field_simp [(Real.Gamma_pos_of_pos (sub_pos.mpr hβ.2)).ne']) measurableSet_Ioo
    exact (hφ_int.mul_prod hτ).congr (ae_of_all _ fun p ↦ by dsimp only; rw [hdu p.1 p.2]; ring)
  have hKF : ∀ t > 0, Integrable (fun p : ℝ × ℝ ↦ (t - p.2) ^ (-β) * F p.1 p.2)
      (volume.prod (volume.restrict (Ioo 0 t))) := fun t _ ↦ by
    have hG : Real.Gamma (1 - β) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hβ.2)).ne'
    have hτ0 : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-β)) (Ioo 0 t) volume := by
      have h0 := MeasureTheory.riemannLiouvilleIntegrable_sub_rpow
        (sub_pos.mpr hβ.2) (by norm_num : (-1 : ℝ) < 0) 0 t
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h0
      exact IntegrableOn.congr_fun (h0.const_mul (Real.Gamma (1 - β))) (fun τ _ ↦ by
        simp only [sub_zero, Real.rpow_zero, smul_eq_mul, mul_one, show 1 - β - 1 = -β by ring]
        field_simp [hG]) measurableSet_Ioo
    have hτ1 : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-β) * (τ ^ (β - 1) / Real.Gamma β))
        (Ioo 0 t) volume := by
      have h1 := MeasureTheory.riemannLiouvilleIntegrable_sub_rpow
        (sub_pos.mpr hβ.2) (by linarith [hβ.1] : -1 < β - 1) 0 t
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
      exact IntegrableOn.congr_fun (h1.const_mul (Real.Gamma (1 - β) / Real.Gamma β)) (fun τ _ ↦ by
        simp only [sub_zero, smul_eq_mul, show 1 - β - 1 = -β by ring]
        field_simp [hG]) measurableSet_Ioo
    have hτ2 : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-β) * (τ ^ β / Real.Gamma (1 + β)))
        (Ioo 0 t) volume := by
      have h2 := MeasureTheory.riemannLiouvilleIntegrable_sub_rpow
        (sub_pos.mpr hβ.2) (by linarith [hβ.1] : -1 < β) 0 t
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h2
      exact IntegrableOn.congr_fun (h2.const_mul (Real.Gamma (1 - β) / Real.Gamma (1 + β)))
        (fun τ _ ↦ by
          simp only [sub_zero, smul_eq_mul, show 1 - β - 1 = -β by ring]
          field_simp [hG]) measurableSet_Ioo
    exact ((hφ_int.mul_prod hτ0).sub (hRφ_int.mul_prod (hτ1.add hτ2))).congr
      (ae_of_all _ fun p ↦ by dsimp only [F, Pi.sub_apply, Pi.add_apply]; ring)
  have hcexp0 := integrable_cexp_rpow_Ioi (p := 0) (by norm_num) hs
  have hcexp1 := integrable_cexp_rpow_Ioi (p := 1) (by norm_num) hs
  have hcexp_bm1 := integrable_cexp_rpow_Ioi (p := β - 1) (by linarith [hβ.1]) hs
  have hcexp_b := integrable_cexp_rpow_Ioi (p := β) (by linarith [hβ.1]) hs
  have hFu : ∀ t : ℝ, angularFourier (fun x ↦ (u x t : ℂ)) k =
      ((1 + t : ℝ) : ℂ) * angularFourier (fun x ↦ (φ x : ℂ)) k := fun t ↦ by
    rw [angularFourier_def, angularFourier_def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [u]; push_cast; ring)
  have hg : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (u x t : ℂ)) k) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((hcexp0.add hcexp1).const_mul (angularFourier (fun x ↦ (φ x : ℂ)) k))
      (fun t _ ↦ by
        dsimp only [Pi.add_apply]
        rw [hFu t, Real.rpow_zero, Real.rpow_one]; push_cast; ring) measurableSet_Ioi
  have hg' : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ ((deriv (u x) t : ℝ) : ℂ)) k) (Ioi 0) :=
    IntegrableOn.congr_fun (hcexp0.const_mul (angularFourier (fun x ↦ (φ x : ℂ)) k))
      (fun t _ ↦ by
        rw [show (fun x ↦ ((deriv (u x) t : ℝ) : ℂ)) = fun x ↦ (φ x : ℂ) from
          funext fun x ↦ by rw [hdu x t], Real.rpow_zero]; push_cast; ring) measurableSet_Ioi
  have hLF : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (F x t : ℂ)) k) (Ioi 0) := by
    have hnorm_e : ∀ x : ℝ, ‖Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))‖ = 1 := fun x ↦ by
      rw [show -(Complex.I * (k : ℂ) * (x : ℂ)) = ((-(k * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have he1 : Integrable (fun x : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (φ x : ℂ))
        volume :=
      hφ_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_int.aestronglyMeasurable))
        (ae_of_all _ fun x ↦ by rw [norm_mul, hnorm_e x, one_mul, Complex.norm_real])
    have he2 : Integrable (fun x : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (Rφ x : ℂ))
        volume :=
      hRφ_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hRφ_int.aestronglyMeasurable))
        (ae_of_all _ fun x ↦ by rw [norm_mul, hnorm_e x, one_mul, Complex.norm_real])
    have hFF : ∀ t : ℝ, angularFourier (fun x ↦ (F x t : ℂ)) k =
        angularFourier (fun x ↦ (φ x : ℂ)) k -
          angularFourier (fun x ↦ (Rφ x : ℂ)) k *
            ((t ^ (β - 1) / Real.Gamma β + t ^ β / Real.Gamma (1 + β) : ℝ) : ℂ) := fun t ↦ by
      rw [angularFourier_def, angularFourier_def, angularFourier_def, ← integral_mul_const,
        ← integral_sub he1 (he2.mul_const _)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [F]; push_cast; ring)
    exact IntegrableOn.congr_fun
      ((hcexp0.const_mul (angularFourier (fun x ↦ (φ x : ℂ)) k)).sub
        (((hcexp_bm1.const_mul ((Real.Gamma β : ℂ)⁻¹)).add
          (hcexp_b.const_mul ((Real.Gamma (1 + β) : ℂ)⁻¹))).const_mul
            (angularFourier (fun x ↦ (Rφ x : ℂ)) k)))
      (fun t _ ↦ by
        dsimp only [Pi.sub_apply, Pi.add_apply]
        rw [hFF t, Real.rpow_zero]; push_cast; ring) measurableSet_Ioi
  exact fourierLaplace_of_fracReactionDiffusion hα hβ hs hpde (fun x ↦ by simp [u])
    (fun t _ ↦ contDiff_const.mul hφ_cd) (fun t _ ↦ hφ_int.const_mul (1 + t))
    (fun t _ ↦ by
      have h2 : iteratedDeriv 2 (fun x ↦ u x t) = fun x ↦ (1 + t) * iteratedDeriv 2 φ x := by
        ext x; dsimp only [u]; rw [iteratedDeriv_const_mul_field]
      rw [h2]; exact hφ2_int.const_mul (1 + t))
    (fun x t _ ↦ by dsimp only [u]; fun_prop)
    (fun x ↦ (Continuous.continuousAt (by dsimp only [u]; fun_prop)).tendsto.mono_left
      nhdsWithin_le_nhds)
    hB₀ hB₁ hK hKF k hg hg' hLF

end JointWitnesses

end Papers.arxiv_2503_13096
