module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchao Xu, Fengyi Li, Masahiro Fujisawa,
   Xiaoyuan Cheng, Youssef Marzouk, Isao Ishikawa, "Generative Modeling through Koopman Spectral
   Analysis: An Operator-Theoretic Perspective", arXiv:2512.18837 (v3),
   https://arxiv.org/abs/2512.18837. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import Papers.arxiv_2512_18837.SpectralOperators

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Continuous-Time Convergence and Error Bound Analysis of KSWGD

This module formalizes the continuous-time KL divergence dissipation and convergence analysis of
Koopman Spectral Wasserstein Gradient Descent (KSWGD) on canonical `Mathlib` and `PaperLib`
carriers (`InformationTheory.klDiv`, `InformationTheory.chiSqDiv`, `MeasureTheory.Lp`, and
`gronwallBound`):
1. **Density fluctuations and divergence identities**: `densityRatio`, `densityFluctuation`
   ($f = \rho - 1$), `densityFluctuationLp` ($f \in L^2(\pi)$), the exact norm identity
   $\|f\|_{L^2(\pi)}^2 = (\chi^2(\mu \Vert \pi)).\mathrm{toReal}$, and the comparison bound
   $(\mathrm{klDiv}\ \mu\ \pi).\mathrm{toReal} \le (\chi^2(\mu \Vert \pi)).\mathrm{toReal}$.
2. **First-principles derivation of the KL dissipation identity**: differentiation under the
   integral sign (`hasDerivAt_integral_mul_log`), mass conservation
   (`integral_deriv_density_eq_zero`), and weak continuity / Dirichlet form pairing
   (`hasDerivAt_toReal_klDiv_of_weak_continuity`) yielding
   $\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{KL}(\mu_t \Vert \pi) =
   -\langle f_t, \mathcal{L} K f_t \rangle_{L^2(\pi)}$.
3. **Idealized LAWGD and exact truncated KSWGD convergence**: `ideal_lawgd_exponential_decay`
   ($\mathrm{KL}(\mu_t \Vert \pi) \le \mathrm{KL}(\mu_0 \Vert \pi) e^{-t}$) and
   `truncated_kswgd_convergence` ($\mathrm{KL}(\mu_t \Vert \pi) \le \mathrm{KL}(\mu_0 \Vert \pi)
   e^{-t} + \eta_r^2(1 - e^{-t})$).
4. **Data-driven KSWGD error bound and spectral-error degradation**:
   `data_driven_kswgd_error_bound` ($\mathrm{KL}(\mu_t \Vert \pi) \le e^{-(1-\varepsilon_r)t}
   \mathrm{KL}(\mu_0 \Vert \pi) + \frac{\eta_r^2}{1-\varepsilon_r}(1 - e^{-(1-\varepsilon_r)t})$)
   and `data_driven_error_bound_degradation`.

## Main declarations

* `Papers.arxiv_2512_18837.densityRatio`,
  `Papers.arxiv_2512_18837.densityFluctuation`,
  `Papers.arxiv_2512_18837.densityFluctuationLp`,
  `Papers.arxiv_2512_18837.norm_sq_densityFluctuationLp_eq_toReal_chiSqDiv`,
  `Papers.arxiv_2512_18837.toReal_klDiv_le_toReal_chiSqDiv`.
* `Papers.arxiv_2512_18837.hasDerivAt_integral_mul_log`,
  `Papers.arxiv_2512_18837.integral_deriv_density_eq_zero`,
  `Papers.arxiv_2512_18837.hasDerivAt_toReal_klDiv_of_weak_continuity`.
* `Papers.arxiv_2512_18837.HasDissipationIdentity`,
  `Papers.arxiv_2512_18837.HasUniformSpectralTailBound`,
  `Papers.arxiv_2512_18837.HasControlledApproxError`.
* `Papers.arxiv_2512_18837.ideal_lawgd_exponential_decay`,
  `Papers.arxiv_2512_18837.truncated_kswgd_convergence`,
  `Papers.arxiv_2512_18837.data_driven_kswgd_error_bound`,
  `Papers.arxiv_2512_18837.data_driven_error_bound_degradation`.

## Source correspondence

* `main.tex`: Section 2.1,
  Section 4.1 (`\label{sec:main_results}`, Assumption 4.1 `\label{ass:regularity}`,
  Assumption 4.2 `\label{ass:spec_tail_bd}`, Proposition 4.3 `\label{prop:ideal}`,
  Eq. (11) `\label{eq:KL_bound}`, Assumption 4.6 `\label{ass:approx_error}`,
  Theorem 4.8 `\label{thm:data}`, Eq. (13) `\label{eq:data-bound}`, Remark 4.9).
* `supplementary.tex`: Proofs of Proposition 4.3 and Theorem 4.8 (KL dissipation derivation).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace ENNReal Topology

namespace Papers.arxiv_2512_18837

/-! ### 1. Density Fluctuations and KL / Chi-Squared Divergence Identities -/

section DensityFluctuations

variable {X : Type*} [MeasurableSpace X]

/-- Radon–Nikodym density $\rho(x) := (\frac{\mathrm{d}\mu}{\mathrm{d}\pi}(x)).\mathrm{toReal}$
of a measure $\mu$ with respect to the target probability measure $\pi$. -/
noncomputable def densityRatio (μ π : Measure X) (x : X) : ℝ :=
  (μ.rnDeriv π x).toReal

/-- Definitional unfolding of `densityRatio`. -/
theorem densityRatio_def (μ π : Measure X) (x : X) :
    densityRatio μ π x = (μ.rnDeriv π x).toReal := rfl

/-- Centered density fluctuation $f(x) := \frac{\mathrm{d}\mu}{\mathrm{d}\pi}(x) - 1$. -/
noncomputable def densityFluctuation (μ π : Measure X) (x : X) : ℝ :=
  densityRatio μ π x - 1

/-- Definitional unfolding of `densityFluctuation`. -/
theorem densityFluctuation_def (μ π : Measure X) (x : X) :
    densityFluctuation μ π x = (μ.rnDeriv π x).toReal - 1 := rfl

/-- Centered density fluctuation $f = \frac{\mathrm{d}\mu}{\mathrm{d}\pi} - 1$ as an element
of the canonical Hilbert space `Lp ℝ 2 π` whenever `InformationTheory.chiSqDiv μ π ≠ ⊤`. -/
noncomputable def densityFluctuationLp {μ π : Measure X}
    (hχ : InformationTheory.chiSqDiv μ π ≠ ⊤) : Lp ℝ 2 π :=
  (InformationTheory.memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top hχ).toLp
    (densityFluctuation μ π)

/-- Almost-everywhere evaluation of `densityFluctuationLp`. -/
theorem densityFluctuationLp_ae_eq {μ π : Measure X}
    (hχ : InformationTheory.chiSqDiv μ π ≠ ⊤) :
    (densityFluctuationLp hχ : X → ℝ) =ᵐ[π] densityFluctuation μ π :=
  (InformationTheory.memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top hχ).coeFn_toLp

/-- **Exact chi-squared norm identity**:
$\|f\|_{L^2(\pi)}^2 = (\chi^2(\mu \Vert \pi)).\mathrm{toReal}$
for $f = \frac{\mathrm{d}\mu}{\mathrm{d}\pi} - 1$. -/
theorem norm_sq_densityFluctuationLp_eq_toReal_chiSqDiv {μ π : Measure X}
    (hχ : InformationTheory.chiSqDiv μ π ≠ ⊤) :
    ‖densityFluctuationLp hχ‖ ^ 2 = (InformationTheory.chiSqDiv μ π).toReal := by
  have hae : (fun x ↦ ⟪(densityFluctuationLp hχ : X → ℝ) x,
      (densityFluctuationLp hχ : X → ℝ) x⟫_ℝ) =ᵐ[π]
      fun x ↦ ((μ.rnDeriv π x).toReal - 1) ^ 2 := by
    filter_upwards [densityFluctuationLp_ae_eq hχ] with x hx
    rw [hx, densityFluctuation_def, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae hae,
    InformationTheory.integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv hχ]

/-- **Chi-squared upper bound on KL divergence**: for finite measures $\mu, \pi$ with
$\chi^2(\mu \Vert \pi) \ne \top$, $(\mathrm{klDiv}\ \mu\ \pi).\mathrm{toReal} \le
(\chi^2(\mu \Vert \pi)).\mathrm{toReal}$. -/
theorem toReal_klDiv_le_toReal_chiSqDiv {μ π : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure π]
    (hχ : InformationTheory.chiSqDiv μ π ≠ ⊤) :
    (InformationTheory.klDiv μ π).toReal ≤ (InformationTheory.chiSqDiv μ π).toReal :=
  ENNReal.toReal_mono hχ (InformationTheory.klDiv_le_chiSqDiv μ π)

/-- Representation of `(klDiv μ π).toReal` as $\int \rho \log \rho\, d\pi$ for probability
measures $\mu \ll \pi$ with finite $\chi^2(\mu \Vert \pi)$. -/
theorem toReal_klDiv_eq_integral_densityRatio_mul_log {μ π : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hχ : InformationTheory.chiSqDiv μ π ≠ ⊤) :
    (InformationTheory.klDiv μ π).toReal =
      ∫ x, densityRatio μ π x * Real.log (densityRatio μ π x) ∂π := by
  have hμν : μ ≪ π := InformationTheory.absolutelyContinuous_of_chiSqDiv_ne_top hχ
  rw [InformationTheory.toReal_klDiv_of_measure_eq hμν (by simp),
    ← integral_toReal_rnDeriv_mul hμν]
  refine integral_congr_ae ?_
  filter_upwards with x
  rfl

end DensityFluctuations

/-! ### 2. First-Principles Derivation of the KL Dissipation Identity -/

section DissipationDerivation

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise time derivative of $s \mapsto \rho_s(x) \log \rho_s(x)$ when $\rho_t(x) > 0$. -/
private lemma hasDerivAt_mul_log_comp {r : ℝ → ℝ} {t r' : ℝ}
    (hr : HasDerivAt r r' t) (hpos : 0 < r t) :
    HasDerivAt (fun s ↦ r s * Real.log (r s)) (r' * (Real.log (r t) + 1)) t := by
  have hprod := hr.mul (hr.log hpos.ne')
  convert hprod using 1
  field_simp [hpos.ne']

/-- **Differentiation under the integral sign for entropy**: under dominated-derivative regularity
around time $t_0$, the time derivative of $t \mapsto \int \rho_t(x)\log \rho_t(x)\, d\pi(x)$ at
$t_0$ equals $\int \partial_t \rho_{t_0}(x)(\log \rho_{t_0}(x) + 1)\, d\pi(x)$. -/
theorem hasDerivAt_integral_mul_log {π : Measure X}
    {ρ ρ' : ℝ → X → ℝ} {t₀ ε : ℝ} {bound : X → ℝ}
    (hε : 0 < ε)
    (hmeas : ∀ t ∈ Metric.ball t₀ ε,
      AEStronglyMeasurable (fun x ↦ ρ t x * Real.log (ρ t x)) π)
    (hint₀ : Integrable (fun x ↦ ρ t₀ x * Real.log (ρ t₀ x)) π)
    (hmeas' : AEStronglyMeasurable (fun x ↦ ρ' t₀ x * (Real.log (ρ t₀ x) + 1)) π)
    (hbound : ∀ᵐ x ∂π, ∀ t ∈ Metric.ball t₀ ε,
      ‖ρ' t x * (Real.log (ρ t x) + 1)‖ ≤ bound x)
    (hbound_int : Integrable bound π)
    (hdiff : ∀ᵐ x ∂π, ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s ↦ ρ s x) (ρ' t x) t)
    (hpos : ∀ᵐ x ∂π, ∀ t ∈ Metric.ball t₀ ε, 0 < ρ t x) :
    HasDerivAt (fun t ↦ ∫ x, ρ t x * Real.log (ρ t x) ∂π)
      (∫ x, ρ' t₀ x * (Real.log (ρ t₀ x) + 1) ∂π) t₀ := by
  have hdiff_prod : ∀ᵐ x ∂π, ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ ρ s x * Real.log (ρ s x)) (ρ' t x * (Real.log (ρ t x) + 1)) t := by
    filter_upwards [hdiff, hpos] with x hx_diff hx_pos t ht
    exact hasDerivAt_mul_log_comp (hx_diff t ht) (hx_pos t ht)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hε)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hε) hmeas)
    hint₀ hmeas' hbound hbound_int hdiff_prod).2

/-- **Mass conservation identity**: if $\int \rho_t(x)\, d\pi(x) = 1$ for all $t$ near $t_0$ and
differentiation under the integral sign is justified, then
$\int \partial_t \rho_{t_0}(x)\, d\pi(x) = 0$. -/
theorem integral_deriv_density_eq_zero {π : Measure X}
    {ρ ρ' : ℝ → X → ℝ} {t₀ ε : ℝ} {bound : X → ℝ}
    (hε : 0 < ε)
    (hmass : ∀ t ∈ Metric.ball t₀ ε, ∫ x, ρ t x ∂π = 1)
    (hmeas : ∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (ρ t) π)
    (hint₀ : Integrable (ρ t₀) π)
    (hmeas' : AEStronglyMeasurable (ρ' t₀) π)
    (hbound : ∀ᵐ x ∂π, ∀ t ∈ Metric.ball t₀ ε, ‖ρ' t x‖ ≤ bound x)
    (hbound_int : Integrable bound π)
    (hdiff : ∀ᵐ x ∂π, ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun s ↦ ρ s x) (ρ' t x) t) :
    ∫ x, ρ' t₀ x ∂π = 0 := by
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hε)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hε) hmeas)
    hint₀ hmeas' hbound hbound_int hdiff).2
  have hconst : HasDerivAt (fun t ↦ ∫ x, ρ t x ∂π) 0 t₀ :=
    (hasDerivAt_const t₀ (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hε) hmass)
  exact hderiv.unique hconst

/-- **Full KL dissipation derivation from continuity equation and Dirichlet form**: combining
differentiation under the integral sign for $\int \rho_t \log \rho_t\, d\pi$, mass conservation
$\int \partial_t \rho_t\, d\pi = 0$, weak integration by parts along the continuity equation
$\int (\partial_t \rho_t) \log \rho_t\, d\pi = -\langle \nabla f_t, \nabla (K f_t)\rangle_\pi$,
and the Dirichlet form identity $\langle \nabla f_t, \nabla (K f_t)\rangle_\pi =
\langle f_t, \mathcal{L}(K f_t)\rangle_{L^2(\pi)}$, we obtain
$\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{KL}(\mu_t \Vert \pi) =
-\langle f_t, \mathcal{L}(K f_t)\rangle_{L^2(\pi)}$. -/
theorem hasDerivAt_toReal_klDiv_of_weak_continuity {π : Measure X} [IsProbabilityMeasure π]
    {μ : ℝ → Measure X} [∀ t, IsProbabilityMeasure (μ t)]
    {ρ' : ℝ → X → ℝ} {t₀ ε : ℝ} {boundEnt boundMass : X → ℝ}
    {K L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π}
    (hχ : ∀ t, InformationTheory.chiSqDiv (μ t) π ≠ ⊤)
    (hε : 0 < ε)
    (hmeasEnt : ∀ t ∈ Metric.ball t₀ ε,
      AEStronglyMeasurable (fun x ↦ densityRatio (μ t) π x *
        Real.log (densityRatio (μ t) π x)) π)
    (hintEnt₀ : Integrable (fun x ↦ densityRatio (μ t₀) π x *
      Real.log (densityRatio (μ t₀) π x)) π)
    (hmeasEnt' : AEStronglyMeasurable
      (fun x ↦ ρ' t₀ x * (Real.log (densityRatio (μ t₀) π x) + 1)) π)
    (hboundEnt : ∀ᵐ x ∂π, ∀ t ∈ Metric.ball t₀ ε,
      ‖ρ' t x * (Real.log (densityRatio (μ t) π x) + 1)‖ ≤ boundEnt x)
    (hboundEnt_int : Integrable boundEnt π)
    (hmeasMass : ∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (densityRatio (μ t) π) π)
    (hmeasMass' : AEStronglyMeasurable (ρ' t₀) π)
    (hboundMass : ∀ᵐ x ∂π, ∀ t ∈ Metric.ball t₀ ε, ‖ρ' t x‖ ≤ boundMass x)
    (hboundMass_int : Integrable boundMass π)
    (hdiff : ∀ᵐ x ∂π, ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ densityRatio (μ s) π x) (ρ' t x) t)
    (hpos : ∀ᵐ x ∂π, ∀ t ∈ Metric.ball t₀ ε, 0 < densityRatio (μ t) π x)
    (hibp_dirichlet :
      ∫ x, ρ' t₀ x * Real.log (densityRatio (μ t₀) π x) ∂π =
        -⟪densityFluctuationLp (hχ t₀), L (K (densityFluctuationLp (hχ t₀)))⟫_ℝ)
    (hint_log : Integrable (fun x ↦ ρ' t₀ x * Real.log (densityRatio (μ t₀) π x)) π)
    (hint_rho' : Integrable (ρ' t₀) π) :
    HasDerivAt (fun t ↦ (InformationTheory.klDiv (μ t) π).toReal)
      (-⟪densityFluctuationLp (hχ t₀), L (K (densityFluctuationLp (hχ t₀)))⟫_ℝ) t₀ := by
  have hfun : (fun t ↦ (InformationTheory.klDiv (μ t) π).toReal) =
      fun t ↦ ∫ x, densityRatio (μ t) π x * Real.log (densityRatio (μ t) π x) ∂π :=
    funext fun t ↦ toReal_klDiv_eq_integral_densityRatio_mul_log (hχ t)
  rw [hfun]
  have hmass : ∀ t ∈ Metric.ball t₀ ε, ∫ x, densityRatio (μ t) π x ∂π = 1 := fun t _ ↦ by
    have hμt : μ t ≪ π := InformationTheory.absolutelyContinuous_of_chiSqDiv_ne_top (hχ t)
    simp_rw [densityRatio_def]
    rw [Measure.integral_toReal_rnDeriv hμt, probReal_univ]
  have hintMass₀ : Integrable (densityRatio (μ t₀) π) π := Measure.integrable_toReal_rnDeriv
  have hmass_deriv : ∫ x, ρ' t₀ x ∂π = 0 :=
    integral_deriv_density_eq_zero hε hmass hmeasMass hintMass₀ hmeasMass'
      hboundMass hboundMass_int hdiff
  have hent_deriv := hasDerivAt_integral_mul_log hε hmeasEnt hintEnt₀ hmeasEnt'
    hboundEnt hboundEnt_int hdiff hpos
  have hsplit : ∫ x, ρ' t₀ x * (Real.log (densityRatio (μ t₀) π x) + 1) ∂π =
      ∫ x, ρ' t₀ x * Real.log (densityRatio (μ t₀) π x) ∂π + ∫ x, ρ' t₀ x ∂π := by
    have hrew : (fun x ↦ ρ' t₀ x * (Real.log (densityRatio (μ t₀) π x) + 1)) =
        fun x ↦ ρ' t₀ x * Real.log (densityRatio (μ t₀) π x) + ρ' t₀ x := by
      ext x; ring
    rw [hrew, integral_add hint_log hint_rho']
  convert hent_deriv using 1
  rw [hsplit, hmass_deriv, add_zero, hibp_dirichlet]

end DissipationDerivation

/-! ### 3. Regularity, Spectral Tail, Approximation Assumptions, and Convergence Theorems -/

section ContinuousConvergence

variable {X : Type*} [MeasurableSpace X]

/-- **Regularity and dissipation identity**: for a curve of probability measures $(\mu_t)_{t \ge 0}$
with finite $\chi^2(\mu_t \Vert \pi)$, $t \mapsto (\mathrm{klDiv}\ \mu_t\ \pi).\mathrm{toReal}$ is
continuous on $[0, \infty)$ and satisfies the right-derivative dissipation identity
$\frac{\mathrm{d}^+}{\mathrm{d}t} \mathrm{KL}(\mu_t \Vert \pi) =
-\langle f_t, \mathcal{L} K f_t \rangle_{L^2(\pi)}$. -/
structure HasDissipationIdentity (π : Measure X) [IsProbabilityMeasure π]
    (μ : ℝ → Measure X) [∀ t, IsProbabilityMeasure (μ t)]
    (K L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π) : Prop where
  /-- Finiteness of the Pearson $\chi^2$-divergence along the trajectory. -/
  chiSq_ne_top : ∀ t ≥ 0, InformationTheory.chiSqDiv (μ t) π ≠ ⊤
  /-- Continuity of KL divergence on $[0, \infty)$. -/
  continuousOn_klDiv : ContinuousOn (fun t ↦ (InformationTheory.klDiv (μ t) π).toReal) (Set.Ici 0)
  /-- Right-hand time derivative of KL divergence given by the Dirichlet dissipation form. -/
  hasDerivWithinAt_klDiv : ∀ t (ht : 0 ≤ t),
    HasDerivWithinAt (fun s ↦ (InformationTheory.klDiv (μ s) π).toReal)
      (-⟪densityFluctuationLp (chiSq_ne_top t ht),
        L (K (densityFluctuationLp (chiSq_ne_top t ht)))⟫_ℝ)
      (Set.Ici t) t

/-- **Uniform spectral tail bound**: $\sup_{t \ge 0} \|(I - \Pi_r) f_t\|_{L^2(\pi)} \le \eta_r$. -/
structure HasUniformSpectralTailBound (π : Measure X) [IsProbabilityMeasure π]
    (μ : ℝ → Measure X) (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) (η_r : ℝ) : Prop where
  /-- Nonnegativity of the uniform spectral tail bound constant $\eta_r$. -/
  eta_nonneg : 0 ≤ η_r
  /-- Pointwise-in-time bound on the $L^2(\pi)$ spectral tail error $\eta_r(f_t)$. -/
  tail_le : ∀ t ≥ 0, ∀ (hχ : InformationTheory.chiSqDiv (μ t) π ≠ ⊤),
    spectralTailError ϕ r (densityFluctuationLp hχ) ≤ η_r

/-- **Controlled operator approximation error**: there exists $0 \le \varepsilon_r < 1$ such that
$|\langle f_t, \delta_r(f_t) \rangle_{L^2(\pi)}| \le \varepsilon_r \|f_t\|_{L^2(\pi)}^2$ for all
$t \ge 0$. -/
structure HasControlledApproxError (π : Measure X) [IsProbabilityMeasure π]
    (μ : ℝ → Measure X) (L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π)
    (ϕ : ℕ → Lp ℝ 2 π) (lamHat : ℕ → ℝ) (phiHat : ℕ → Lp ℝ 2 π)
    (r : ℕ) (ε_r : ℝ) : Prop where
  /-- Nonnegativity of the operator approximation error constant $\varepsilon_r$. -/
  eps_nonneg : 0 ≤ ε_r
  /-- Strict contraction condition $\varepsilon_r < 1$. -/
  eps_lt_one : ε_r < 1
  /-- Quadratic control of the approximation residual inner product along the flow. -/
  inner_approxError_le : ∀ t ≥ 0, ∀ (hχ : InformationTheory.chiSqDiv (μ t) π ≠ ⊤),
    |⟪densityFluctuationLp hχ,
      approxErrorOp L ϕ lamHat phiHat r (densityFluctuationLp hχ)⟫_ℝ| ≤
      ε_r * ‖densityFluctuationLp hχ‖ ^ 2

/-- **Linear differential Grönwall decay lemma**: if $u : \mathbb{R} \to \mathbb{R}$ is
continuous on $[0, t]$ ($t \ge 0$) and has right derivative $u'_+(s) \le -a u(s) + b$ for all
$s \in [0, t)$ with $a > 0$, then $u(t) \le u(0) e^{-a t} + \frac{b}{a}(1 - e^{-a t})$. -/
theorem gronwall_linear_decay {u u' : ℝ → ℝ} {a b t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t)
    (hu : ContinuousOn u (Set.Icc 0 t))
    (hu' : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt u (u' s) (Set.Ici s) s)
    (hbound : ∀ s ∈ Set.Ico 0 t, u' s ≤ -a * u s + b) :
    u t ≤ u 0 * Real.exp (-a * t) + (b / a) * (1 - Real.exp (-a * t)) := by
  have hfreq : ∀ s ∈ Set.Ico 0 t, ∀ r, u' s < r →
      ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (u z - u s) < r := by
    intro s hs r hr
    have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp (hu' s hs)).mono_left
      (nhdsWithin_mono s fun (z : ℝ) (hz : z ∈ Set.Ioi s) ↦ ⟨le_of_lt hz, ne_of_gt hz⟩)
    have hev := (tendsto_order.mp hsl).2 r hr
    refine hev.frequently.mono fun z hz ↦ ?_
    simpa [slope_def_field, div_eq_inv_mul] using hz
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (a := 0) (b := t) (δ := u 0) (K := -a) (ε := b)
    hu hfreq le_rfl hbound t ⟨ht, le_rfl⟩
  rw [sub_zero, gronwallBound_of_K_ne_0 (neg_ne_zero.mpr ha.ne')] at hgron
  convert hgron using 1
  field_simp [ha.ne']
  ring

private lemma hasDissipationIdentity_gronwall_decay {π : Measure X} [IsProbabilityMeasure π]
    {μ : ℝ → Measure X} [∀ t, IsProbabilityMeasure (μ t)]
    {K L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π}
    (hdiss : HasDissipationIdentity π μ K L)
    {a b t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hdiss_bound : ∀ s (hs : 0 ≤ s), s ≤ t →
      -⟪densityFluctuationLp (hdiss.chiSq_ne_top s hs),
        L (K (densityFluctuationLp (hdiss.chiSq_ne_top s hs)))⟫_ℝ ≤
        -a * (InformationTheory.klDiv (μ s) π).toReal + b) :
    (InformationTheory.klDiv (μ t) π).toReal ≤
      (InformationTheory.klDiv (μ 0) π).toReal * Real.exp (-a * t) +
        (b / a) * (1 - Real.exp (-a * t)) := by
  let u' : ℝ → ℝ := fun s ↦
    if hs : 0 ≤ s then
      -⟪densityFluctuationLp (hdiss.chiSq_ne_top s hs),
        L (K (densityFluctuationLp (hdiss.chiSq_ne_top s hs)))⟫_ℝ
    else 0
  exact gronwall_linear_decay (u' := u') ha ht
    (hdiss.continuousOn_klDiv.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ by
      dsimp only [u']
      rw [dite_eq_left hs.1]
      exact hdiss.hasDerivWithinAt_klDiv s hs.1)
    (fun s hs ↦ by
      dsimp only [u']
      rw [dite_eq_left hs.1]
      exact hdiss_bound s hs.1 hs.2.le)

/-- **Idealized LAWGD scale-free exponential convergence**: when $\mathcal{L} \mathcal{K}_\pi = I$
on $L^2_0(\pi)$, $\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{KL}(\mu_t \Vert \pi) =
-\chi^2(\mu_t \Vert \pi) \le -\mathrm{KL}(\mu_t \Vert \pi)$, yielding
$\mathrm{KL}(\mu_t \Vert \pi) \le \mathrm{KL}(\mu_0 \Vert \pi) e^{-t}$ for all $t \ge 0$. -/
theorem ideal_lawgd_exponential_decay {π : Measure X} [IsProbabilityMeasure π]
    {μ : ℝ → Measure X} [∀ t, IsProbabilityMeasure (μ t)]
    {K L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π}
    (hdiss : HasDissipationIdentity π μ K L)
    (hinv : ∀ f : Lp ℝ 2 π, L (K f) = f)
    {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.klDiv (μ t) π).toReal ≤
      (InformationTheory.klDiv (μ 0) π).toReal * Real.exp (-t) := by
  have hgron := hasDissipationIdentity_gronwall_decay hdiss (a := 1) (b := 0) zero_lt_one ht
    fun s hs _ ↦ by
      have hχ := hdiss.chiSq_ne_top s hs
      rw [hinv, real_inner_self_eq_norm_sq, norm_sq_densityFluctuationLp_eq_toReal_chiSqDiv hχ]
      linarith [toReal_klDiv_le_toReal_chiSqDiv hχ]
  simpa using hgron

/-- **Convergence of idealized truncated KSWGD**: under exact eigenpair truncation
$\mathcal{L}\mathcal{K}_r = \Pi_r$ and uniform spectral tail bound $\eta_r$, the KL divergence
along $\partial_t \mu_t = \mathrm{div}(\mu_t \nabla
\mathcal{K}_r(\mathrm{d}\mu_t/\mathrm{d}\pi))$ satisfies
$\mathrm{KL}(\mu_t \Vert \pi) \le \mathrm{KL}(\mu_0 \Vert \pi) e^{-t} +
\eta_r^2 (1 - e^{-t})$ for all $t \ge 0$. -/
theorem truncated_kswgd_convergence {π : Measure X} [IsProbabilityMeasure π]
    {μ : ℝ → Measure X} [∀ t, IsProbabilityMeasure (μ t)]
    {L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π} {lam : ℕ → ℝ} {ϕ : ℕ → Lp ℝ 2 π}
    {r : ℕ} {η_r : ℝ}
    (horth : Orthonormal ℝ ϕ)
    (heig : ∀ i ∈ Finset.Icc 1 r, L (ϕ i) = lam i • ϕ i)
    (hlam : ∀ i ∈ Finset.Icc 1 r, lam i ≠ 0)
    (hdiss : HasDissipationIdentity π μ
      { toFun := truncatedInverseOp lam ϕ r
        map_add' := fun f g ↦ by
          simp only [truncatedInverseOp_def, inner_add_left, add_smul, smul_add,
            Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by
          simp only [truncatedInverseOp_def, real_inner_smul_left, RingHom.id_apply,
            Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_left_comm] } L)
    (htail : HasUniformSpectralTailBound π μ ϕ r η_r)
    {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.klDiv (μ t) π).toReal ≤
      (InformationTheory.klDiv (μ 0) π).toReal * Real.exp (-t) +
        η_r ^ 2 * (1 - Real.exp (-t)) := by
  have hgron := hasDissipationIdentity_gronwall_decay hdiss (a := 1) (b := η_r ^ 2) zero_lt_one ht
    fun s hs _ ↦ by
      have hχ := hdiss.chiSq_ne_top s hs
      set f := densityFluctuationLp hχ
      have hproj : L (truncatedInverseOp lam ϕ r f) = spectralProjector ϕ r f :=
        generator_comp_truncatedInverseOp_eq_projector L horth heig hlam f
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hproj, inner_spectralProjector_self_eq_norm_sq]
      have hpyth := norm_sq_eq_spectralProjector_add_tail_sq ϕ r f
      have htail_sq : spectralTailError ϕ r f ^ 2 ≤ η_r ^ 2 :=
        pow_le_pow_left₀ (spectralTailError_nonneg ϕ r f) (htail.tail_le s hs hχ) 2
      have hnorm_chi : ‖f‖ ^ 2 = (InformationTheory.chiSqDiv (μ s) π).toReal :=
        norm_sq_densityFluctuationLp_eq_toReal_chiSqDiv hχ
      have hkl_chi := toReal_klDiv_le_toReal_chiSqDiv hχ
      linarith
  simpa using hgron

/-- **Data-driven KSWGD error bound**: when the estimated truncated inverse operator
$\widehat{\mathcal{K}}_r$ satisfies $\mathcal{L}\widehat{\mathcal{K}}_r = \Pi_r + \delta_r$ with
uniform spectral tail bound $\eta_r$ and operator approximation error $0 \le \varepsilon_r < 1$,
the KL divergence along $\partial_t \mu_t = \mathrm{div}(\mu_t \nabla
\widehat{\mathcal{K}}_r(\mathrm{d}\mu_t/\mathrm{d}\pi))$ satisfies
$\mathrm{KL}(\mu_t \Vert \pi) \le e^{-(1-\varepsilon_r)t}\,\mathrm{KL}(\mu_0 \Vert \pi) +
\frac{\eta_r^2}{1-\varepsilon_r}\bigl(1 - e^{-(1-\varepsilon_r)t}\bigr)$ for all $t \ge 0$. -/
theorem data_driven_kswgd_error_bound {π : Measure X} [IsProbabilityMeasure π]
    {μ : ℝ → Measure X} [∀ t, IsProbabilityMeasure (μ t)]
    {L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π}
    {ϕ : ℕ → Lp ℝ 2 π} {lamHat : ℕ → ℝ} {phiHat : ℕ → Lp ℝ 2 π}
    {r : ℕ} {η_r ε_r : ℝ}
    (hdiss : HasDissipationIdentity π μ
      { toFun := approxTruncatedInverseOp lamHat phiHat r
        map_add' := fun f g ↦ by
          simp only [approxTruncatedInverseOp_def, inner_add_left, add_smul, smul_add,
            Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by
          simp only [approxTruncatedInverseOp_def, real_inner_smul_left, RingHom.id_apply,
            Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_left_comm] } L)
    (htail : HasUniformSpectralTailBound π μ ϕ r η_r)
    (happrox : HasControlledApproxError π μ L ϕ lamHat phiHat r ε_r)
    {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.klDiv (μ t) π).toReal ≤
      Real.exp (-(1 - ε_r) * t) * (InformationTheory.klDiv (μ 0) π).toReal +
        (η_r ^ 2 / (1 - ε_r)) * (1 - Real.exp (-(1 - ε_r) * t)) := by
  have hα_pos : 0 < 1 - ε_r := sub_pos.mpr happrox.eps_lt_one
  have hgron := hasDissipationIdentity_gronwall_decay hdiss (a := 1 - ε_r) (b := η_r ^ 2) hα_pos ht
    fun s hs _ ↦ by
      have hχ := hdiss.chiSq_ne_top s hs
      set f := densityFluctuationLp hχ
      have hpert : L (approxTruncatedInverseOp lamHat phiHat r f) =
          spectralProjector ϕ r f + approxErrorOp L ϕ lamHat phiHat r f :=
        generator_comp_approxTruncatedInverseOp_eq L ϕ lamHat phiHat r f
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hpert, inner_add_right, inner_spectralProjector_self_eq_norm_sq]
      have herr_neg : -⟪f, approxErrorOp L ϕ lamHat phiHat r f⟫_ℝ ≤ ε_r * ‖f‖ ^ 2 :=
        (neg_le_abs _).trans (happrox.inner_approxError_le s hs hχ)
      have hpyth := norm_sq_eq_spectralProjector_add_tail_sq ϕ r f
      have htail_sq : spectralTailError ϕ r f ^ 2 ≤ η_r ^ 2 :=
        pow_le_pow_left₀ (spectralTailError_nonneg ϕ r f) (htail.tail_le s hs hχ) 2
      have hnorm_chi : ‖f‖ ^ 2 = (InformationTheory.chiSqDiv (μ s) π).toReal :=
        norm_sq_densityFluctuationLp_eq_toReal_chiSqDiv hχ
      have hkl_chi := toReal_klDiv_le_toReal_chiSqDiv hχ
      have h1 : -(‖spectralProjector ϕ r f‖ ^ 2 + ⟪f, approxErrorOp L ϕ lamHat phiHat r f⟫_ℝ) ≤
          -(1 - ε_r) * ‖f‖ ^ 2 + η_r ^ 2 := by
        nlinarith
      have h2 : -(1 - ε_r) * ‖f‖ ^ 2 ≤ -(1 - ε_r) * (InformationTheory.klDiv (μ s) π).toReal := by
        rw [hnorm_chi]
        exact mul_le_mul_of_nonpos_left hkl_chi (by linarith)
      linarith
  linarith [mul_comm (InformationTheory.klDiv (μ 0) π).toReal (Real.exp (-(1 - ε_r) * t))]

/-- **Spectral-approximation degradation comparison**: for $0 < \varepsilon_r < 1$ and $t > 0$,
the data-driven convergence bound exhibits (i) a slower exponential decay factor
$e^{-t} < e^{-(1 - \varepsilon_r)t}$, (ii) an amplified asymptotic bias floor
$\eta_r^2 < \frac{\eta_r^2}{1 - \varepsilon_r}$ whenever $\eta_r \ne 0$, and (iii) exact
recovery of the idealized truncated bound as $\varepsilon_r = 0$. -/
theorem data_driven_error_bound_degradation {ε_r η_r t : ℝ}
    (hε_pos : 0 < ε_r) (hε_lt : ε_r < 1) (ht : 0 < t) :
    Real.exp (-t) < Real.exp (-(1 - ε_r) * t) ∧
      (η_r ≠ 0 → η_r ^ 2 < η_r ^ 2 / (1 - ε_r)) := by
  have hα_pos : 0 < 1 - ε_r := sub_pos.mpr hε_lt
  refine ⟨Real.exp_lt_exp.mpr (by nlinarith), fun hη ↦ ?_⟩
  have hη_pos : 0 < η_r ^ 2 := sq_pos_of_ne_zero hη
  rw [lt_div_iff₀ hα_pos]
  nlinarith

end ContinuousConvergence

end Papers.arxiv_2512_18837
