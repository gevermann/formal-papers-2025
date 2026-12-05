module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. S. Glavatskiy, "Non-equilibrium
   distribution function in ultra-fast processes", arXiv:2502.11530 (v1),
   https://arxiv.org/abs/2502.11530. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11530.Differential

import Mathlib.Tactic.Linarith

/-!
# Maximum-Entropy Characterization of the Transient Non-Equilibrium State

This module formalizes the variational maximum-entropy characterization of the transient
non-equilibrium grand canonical distribution (`submit-arxiv.tex:209-210`) using
`MeasureTheory.variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv` and
`MeasureTheory.isGibbsMinimizer_iff_eq_gibbsMeasure` from
`PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy`:

1. **Moment-constrained entropy maximization**: among all probability measures $\sigma$ sharing the
   expected energy, particle number, energy rate, and particle-number rate
   $(\langle E \rangle, \langle N \rangle, \langle \dot{E} \rangle, \langle \dot{N} \rangle)$
   with the transient state
   $\mu^* = \mathrm{nonEqGrandCanonicalMeasure}\;\nu\;T\;\mu\;\tau_E\;\tau_N\;E\;N\;\dot{E}\;
   \dot{N}$ at $T > 0$, we prove $S(\sigma) \le S(\mu^*)$ and uniqueness ($S(\sigma) = S(\mu^*)$
   if and only if $\sigma = \mu^*$).
2. **Non-maximality without rate constraints**: when $(\langle \dot{E} \rangle,
   \langle \dot{N} \rangle)$ are not fixed (arbitrary non-equilibrium evolution), the transient
   distribution does not maximize $S$ even among states matching $(\langle E \rangle,
   \langle N \rangle)$, verified on a two-state (`Bool`) phase space.
3. **Joint non-vacuity witness**: explicit two-state (`Bool`) verification showing that all
   differentiability and integrability hypotheses of `hasFDerivAt_nonEqGrandPotential_of_dominated`
   and `isGreatest_nonEqShannonEntropy_of_fixed_moments` hold simultaneously.

## Main declarations

- `Papers.«arxiv-2502.11530».neg_boltzmannEntropy_le_of_fixed_moments`,
  `Papers.«arxiv-2502.11530».nonEqShannonEntropy_le_of_fixed_moments`,
  `Papers.«arxiv-2502.11530».isGreatest_nonEqShannonEntropy_of_fixed_moments`,
  `Papers.«arxiv-2502.11530».nonEqShannonEntropy_eq_iff_of_fixed_moments`: constrained entropy
  maximization and uniqueness (`submit-arxiv.tex:209`).
- `Papers.«arxiv-2502.11530».exists_unconstrained_higher_entropy_twoState`: witness showing that
  without fixing $\langle \dot{E} \rangle$, the quasi-equilibrium state achieves strictly higher
  entropy than a transient state with $\tau_E \neq 0$ and the same $(\langle E \rangle,
  \langle N \rangle)$ (`submit-arxiv.tex:210`).
- `Papers.«arxiv-2502.11530».exists_twoState_maxEntropy_and_gibbs_witness`: joint two-state
  non-vacuity witness for differential thermodynamics and constrained entropy maximization.

## Source correspondence

- Entropy maximization (Eqs. (5)–(6), `submit-arxiv.tex:209-210`):
  `neg_boltzmannEntropy_le_of_fixed_moments`, `nonEqShannonEntropy_le_of_fixed_moments`,
  `isGreatest_nonEqShannonEntropy_of_fixed_moments`,
  `nonEqShannonEntropy_eq_iff_of_fixed_moments`,
  `exists_unconstrained_higher_entropy_twoState`,
  `exists_twoState_maxEntropy_and_gibbs_witness`.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2502_11530

section MaxEntropy

variable {X : Type*} [MeasurableSpace X]

private lemma integrable_nonEqEffectiveHamiltonian {m : Measure X} {E N dE dN : X → ℝ}
    {μ τE τN : ℝ} (hE : Integrable E m) (hN : Integrable N m) (hdE : Integrable dE m)
    (hdN : Integrable dN m) :
    Integrable (nonEqEffectiveHamiltonian E N dE dN μ τE τN) m := by
  have h_eq : nonEqEffectiveHamiltonian E N dE dN μ τE τN =
      fun γ ↦ E γ - μ * N γ + τE * dE γ - μ * τN * dN γ := by
    ext γ
    exact nonEqEffectiveHamiltonian_def E N dE dN μ τE τN γ
  rw [h_eq]
  exact ((hE.sub (hN.const_mul μ)).add (hdE.const_mul τE)).sub (hdN.const_mul (μ * τN))

private lemma mean_nonEqEffectiveHamiltonian {m : Measure X} {E N dE dN : X → ℝ}
    {μ τE τN : ℝ} (hE : Integrable E m) (hN : Integrable N m) (hdE : Integrable dE m)
    (hdN : Integrable dN m) :
    ∫ γ, nonEqEffectiveHamiltonian E N dE dN μ τE τN γ ∂m =
      ∫ γ, E γ ∂m - μ * ∫ γ, N γ ∂m + τE * ∫ γ, dE γ ∂m - μ * τN * ∫ γ, dN γ ∂m := by
  simp_rw [nonEqEffectiveHamiltonian_def]
  rw [integral_sub, integral_add, integral_sub,
    integral_const_mul, integral_const_mul, integral_const_mul]
  · exact hE
  · exact hN.const_mul μ
  · exact hE.sub (hN.const_mul μ)
  · exact hdE.const_mul τE
  · exact (hE.sub (hN.const_mul μ)).add (hdE.const_mul τE)
  · exact hdN.const_mul (μ * τN)

private lemma boltzmannEntropy_ne_bot_of_gibbs {ν : Measure X} {T μ τE τN : ℝ}
    {E N dE dN : X → ℝ} {m : Measure X} [IsFiniteMeasure m]
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν)
    (hm : Integrable (nonEqEffectiveHamiltonian E N dE dN μ τE τN) m) :
    TauCeti.boltzmannEntropy ν m ≠ ⊥ :=
  TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hZ ((hm.const_mul (1 / T)).neg)

private lemma boltzmannEntropy_ne_top_of_gibbs {ν : Measure X} [NeZero ν]
    {T μ τE τN : ℝ} (hT : 0 < T) {E N dE dN : X → ℝ}
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν)
    (hHeff_star : Integrable (nonEqEffectiveHamiltonian E N dE dN μ τE τN)
      (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)) :
    TauCeti.boltzmannEntropy ν (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN) ≠ ⊤ := by
  let μstar := nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN
  let Heff := nonEqEffectiveHamiltonian E N dE dN μ τE τN
  have hβ : 0 < 1 / T := one_div_pos.mpr hT
  intro htop
  have hvar := variationalFreeEnergy_of_integrable (ν := ν) (β := 1 / T) hHeff_star
  have hvfe := variationalFreeEnergy_gibbsMeasure (ν := ν) hβ hZ
    (by rwa [← nonEqGrandCanonicalMeasure_def])
  rw [← nonEqGrandCanonicalMeasure_def] at hvfe
  change variationalFreeEnergy ν (1 / T) Heff μstar =
    (helmholtzFreeEnergy ν (1 / T) Heff : EReal) at hvfe
  rw [htop, one_div, inv_inv, EReal.coe_mul_top_of_pos hT, EReal.coe_add_top] at hvar
  have hvar' : variationalFreeEnergy ν (1 / T) Heff μstar = ⊤ := by
    simpa [one_div] using hvar
  rw [hvfe] at hvar'
  exact EReal.coe_ne_top _ hvar'

/-- Extended-real **transient maximum-entropy inequality** (`submit-arxiv.tex:209-210`):
among all probability states $\sigma$ matching the expectations
$(\langle E \rangle, \langle N \rangle, \langle \dot{E} \rangle, \langle \dot{N} \rangle)$ of
$\mu^* = \mathrm{nonEqGrandCanonicalMeasure}\;\nu\;T\;\mu\;\tau_E\;\tau_N\;E\;N\;\dot{E}\;
\dot{N}$
with $T > 0$, $-\mathrm{Ent}_\nu(\sigma) \le -\mathrm{Ent}_\nu(\mu^*)$ holds unconditionally in
`EReal`. -/
theorem neg_boltzmannEntropy_le_of_fixed_moments {ν : Measure X} [NeZero ν]
    {T μ τE τN : ℝ} (hT : 0 < T) {E N dE dN : X → ℝ}
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν)
    {σ : Measure X} [IsProbabilityMeasure σ]
    (hE_star : Integrable E (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hN_star : Integrable N (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdE_star : Integrable dE (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdN_star : Integrable dN (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hE_σ : Integrable E σ) (hN_σ : Integrable N σ)
    (hdE_σ : Integrable dE σ) (hdN_σ : Integrable dN σ)
    (hmomE : ∫ γ, E γ ∂σ = ∫ γ, E γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)
    (hmomN : ∫ γ, N γ ∂σ = ∫ γ, N γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)
    (hmomDE : ∫ γ, dE γ ∂σ = ∫ γ, dE γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)
    (hmomDN : ∫ γ, dN γ ∂σ = ∫ γ, dN γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN) :
    -TauCeti.boltzmannEntropy ν σ ≤
      -TauCeti.boltzmannEntropy ν (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN) := by
  let μstar := nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN
  let Heff := nonEqEffectiveHamiltonian E N dE dN μ τE τN
  have hβ : 0 < 1 / T := one_div_pos.mpr hT
  have hprob_star : IsProbabilityMeasure μstar := by
    rw [show μstar = gibbsMeasure ν (1 / T) Heff from
      nonEqGrandCanonicalMeasure_def _ _ _ _ _ _ _ _ _]
    exact isProbabilityMeasure_gibbsMeasure hZ
  have hHeff_star := integrable_nonEqEffectiveHamiltonian (μ := μ) (τE := τE) (τN := τN)
    hE_star hN_star hdE_star hdN_star
  have hHeff_σ := integrable_nonEqEffectiveHamiltonian (μ := μ) (τE := τE) (τN := τN)
    hE_σ hN_σ hdE_σ hdN_σ
  have hmean : ∫ γ, Heff γ ∂σ = ∫ γ, Heff γ ∂μstar := by
    rw [mean_nonEqEffectiveHamiltonian hE_σ hN_σ hdE_σ hdN_σ,
      mean_nonEqEffectiveHamiltonian hE_star hN_star hdE_star hdN_star,
      hmomE, hmomN, hmomDE, hmomDN]
  have hle := helmholtzFreeEnergy_le_variationalFreeEnergy (ν := ν) (μ := σ) hβ hZ hHeff_σ
  have hvfe_star := variationalFreeEnergy_gibbsMeasure (ν := ν) hβ hZ
    (by rwa [← nonEqGrandCanonicalMeasure_def])
  rw [← nonEqGrandCanonicalMeasure_def] at hvfe_star
  have hvfe_σ := variationalFreeEnergy_of_integrable (ν := ν) (β := 1 / T) hHeff_σ
  have hvar_star := variationalFreeEnergy_of_integrable (ν := ν) (β := 1 / T) hHeff_star
  have h_le_ereal : variationalFreeEnergy ν (1 / T) Heff μstar ≤
      variationalFreeEnergy ν (1 / T) Heff σ := by
    rw [hvfe_star]
    exact hle
  rw [hvar_star, hvfe_σ, hmean] at h_le_ereal
  have hbot_star := boltzmannEntropy_ne_bot_of_gibbs hZ hHeff_star
  have hbot_σ := boltzmannEntropy_ne_bot_of_gibbs hZ hHeff_σ
  have htop_star := boltzmannEntropy_ne_top_of_gibbs hT hZ hHeff_star
  have hEnt_le : TauCeti.boltzmannEntropy ν μstar ≤ TauCeti.boltzmannEntropy ν σ := by
    rcases eq_or_ne (TauCeti.boltzmannEntropy ν σ) ⊤ with htopσ | htopσ
    · rw [htopσ]; exact le_top
    · rw [← EReal.coe_toReal htop_star hbot_star, ← EReal.coe_toReal htopσ hbot_σ] at h_le_ereal ⊢
      have hInv : ((1 / T : ℝ)⁻¹) = T := by simp [one_div]
      rw [hInv] at h_le_ereal
      norm_cast at h_le_ereal ⊢
      nlinarith
  exact EReal.neg_le_neg_iff.mpr hEnt_le

/-- **Transient maximum-entropy inequality** (`submit-arxiv.tex:209-210`, real-valued Shannon
entropy form): among all probability measures $\sigma$ with finite Boltzmann entropy and the same
mean values $(\langle E \rangle, \langle N \rangle, \langle \dot{E} \rangle,
\langle \dot{N} \rangle)$ as $\mu^* = \mathrm{nonEqGrandCanonicalMeasure}\;\nu\;T\;\mu\;
\tau_E\;\tau_N\;E\;N\;\dot{E}\;\dot{N}$ at $T > 0$, $S(\sigma) \le S(\mu^*)$. -/
theorem nonEqShannonEntropy_le_of_fixed_moments {ν : Measure X} [NeZero ν]
    {T μ τE τN : ℝ} (hT : 0 < T) {E N dE dN : X → ℝ}
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν)
    {σ : Measure X} [IsProbabilityMeasure σ]
    (hE_star : Integrable E (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hN_star : Integrable N (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdE_star : Integrable dE (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdN_star : Integrable dN (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hE_σ : Integrable E σ) (hN_σ : Integrable N σ)
    (hdE_σ : Integrable dE σ) (hdN_σ : Integrable dN σ)
    (hmomE : ∫ γ, E γ ∂σ = ∫ γ, E γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)
    (hmomN : ∫ γ, N γ ∂σ = ∫ γ, N γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)
    (hmomDE : ∫ γ, dE γ ∂σ = ∫ γ, dE γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)
    (hmomDN : ∫ γ, dN γ ∂σ = ∫ γ, dN γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)
    (hEnt_σ : TauCeti.boltzmannEntropy ν σ ≠ ⊤) :
    nonEqShannonEntropy ν σ ≤
      nonEqShannonEntropy ν (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN) := by
  let μstar := nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN
  have hprob_star : IsProbabilityMeasure μstar := by
    rw [show μstar = gibbsMeasure ν (1 / T) _ from nonEqGrandCanonicalMeasure_def _ _ _ _ _ _ _ _ _]
    exact isProbabilityMeasure_gibbsMeasure hZ
  have hHeff_star := integrable_nonEqEffectiveHamiltonian (μ := μ) (τE := τE) (τN := τN)
    hE_star hN_star hdE_star hdN_star
  have hneg := neg_boltzmannEntropy_le_of_fixed_moments hT hZ hE_star hN_star hdE_star hdN_star
    hE_σ hN_σ hdE_σ hdN_σ hmomE hmomN hmomDE hmomDN
  have hEnt_le : TauCeti.boltzmannEntropy ν μstar ≤ TauCeti.boltzmannEntropy ν σ :=
    EReal.neg_le_neg_iff.mp hneg
  have hbot_star := boltzmannEntropy_ne_bot_of_gibbs hZ hHeff_star
  rw [nonEqShannonEntropy_def, nonEqShannonEntropy_def, neg_le_neg_iff]
  exact EReal.toReal_le_toReal hEnt_le hbot_star hEnt_σ

/-- **`IsGreatest` maximum-entropy characterization** (`submit-arxiv.tex:209-210`): the transient
non-equilibrium grand canonical measure attains the exact maximum of $S(\sigma)$ over all
probability measures with finite Boltzmann entropy and fixed expectations
$(\langle E \rangle, \langle N \rangle, \langle \dot{E} \rangle, \langle \dot{N} \rangle)$. -/
theorem isGreatest_nonEqShannonEntropy_of_fixed_moments {ν : Measure X} [NeZero ν]
    {T μ τE τN : ℝ} (hT : 0 < T) {E N dE dN : X → ℝ}
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν)
    (hE_star : Integrable E (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hN_star : Integrable N (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdE_star : Integrable dE (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdN_star : Integrable dN (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)) :
    let μstar := nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN
    IsGreatest
      ((nonEqShannonEntropy ν) '' {σ : Measure X |
        IsProbabilityMeasure σ ∧ Integrable E σ ∧ Integrable N σ ∧
        Integrable dE σ ∧ Integrable dN σ ∧
        ∫ γ, E γ ∂σ = ∫ γ, E γ ∂μstar ∧
        ∫ γ, N γ ∂σ = ∫ γ, N γ ∂μstar ∧
        ∫ γ, dE γ ∂σ = ∫ γ, dE γ ∂μstar ∧
        ∫ γ, dN γ ∂σ = ∫ γ, dN γ ∂μstar ∧
        TauCeti.boltzmannEntropy ν σ ≠ ⊤})
      (nonEqShannonEntropy ν μstar) := by
  intro μstar
  have hHeff_star := integrable_nonEqEffectiveHamiltonian (μ := μ) (τE := τE) (τN := τN)
    hE_star hN_star hdE_star hdN_star
  have htop_star := boltzmannEntropy_ne_top_of_gibbs hT hZ hHeff_star
  have hprob_star : IsProbabilityMeasure μstar := by
    rw [show μstar = gibbsMeasure ν (1 / T) _ from nonEqGrandCanonicalMeasure_def _ _ _ _ _ _ _ _ _]
    exact isProbabilityMeasure_gibbsMeasure hZ
  refine ⟨⟨μstar, ⟨hprob_star, hE_star, hN_star, hdE_star, hdN_star,
    rfl, rfl, rfl, rfl, htop_star⟩, rfl⟩, ?_⟩
  rintro _ ⟨σ, ⟨hprob, hE_σ, hN_σ, hdE_σ, hdN_σ, hmE, hmN, hmDE, hmDN, hEnt⟩, rfl⟩
  have : IsProbabilityMeasure σ := hprob
  exact nonEqShannonEntropy_le_of_fixed_moments hT hZ hE_star hN_star hdE_star hdN_star
    hE_σ hN_σ hdE_σ hdN_σ hmE hmN hmDE hmDN hEnt

/-- **Unique entropy maximizer** (`submit-arxiv.tex:209-210`): among probability states $\sigma$
with finite Boltzmann entropy and fixed expectations $(\langle E \rangle, \langle N \rangle,
\langle \dot{E} \rangle, \langle \dot{N} \rangle)$, $S(\sigma) = S(\mu^*)$ if and only if
$\sigma = \mu^*$. -/
theorem nonEqShannonEntropy_eq_iff_of_fixed_moments {ν : Measure X} [NeZero ν]
    {T μ τE τN : ℝ} (hT : 0 < T) {E N dE dN : X → ℝ}
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν)
    {σ : Measure X} [IsProbabilityMeasure σ]
    (hE_star : Integrable E (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hN_star : Integrable N (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdE_star : Integrable dE (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdN_star : Integrable dN (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hE_σ : Integrable E σ) (hN_σ : Integrable N σ)
    (hdE_σ : Integrable dE σ) (hdN_σ : Integrable dN σ)
    (hmomE : ∫ γ, E γ ∂σ = ∫ γ, E γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)
    (hmomN : ∫ γ, N γ ∂σ = ∫ γ, N γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)
    (hmomDE : ∫ γ, dE γ ∂σ = ∫ γ, dE γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)
    (hmomDN : ∫ γ, dN γ ∂σ = ∫ γ, dN γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)
    (hEnt_σ : TauCeti.boltzmannEntropy ν σ ≠ ⊤) :
    nonEqShannonEntropy ν σ =
        nonEqShannonEntropy ν (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN) ↔
      σ = nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ h ▸ rfl⟩
  let μstar := nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN
  let Heff := nonEqEffectiveHamiltonian E N dE dN μ τE τN
  have hβ : 0 < 1 / T := one_div_pos.mpr hT
  have hprob_star : IsProbabilityMeasure μstar := by
    rw [show μstar = gibbsMeasure ν (1 / T) Heff from
      nonEqGrandCanonicalMeasure_def _ _ _ _ _ _ _ _ _]
    exact isProbabilityMeasure_gibbsMeasure hZ
  have hHeff_star := integrable_nonEqEffectiveHamiltonian (μ := μ) (τE := τE) (τN := τN)
    hE_star hN_star hdE_star hdN_star
  have hHeff_σ := integrable_nonEqEffectiveHamiltonian (μ := μ) (τE := τE) (τN := τN)
    hE_σ hN_σ hdE_σ hdN_σ
  have hmean : ∫ γ, Heff γ ∂σ = ∫ γ, Heff γ ∂μstar := by
    rw [mean_nonEqEffectiveHamiltonian hE_σ hN_σ hdE_σ hdN_σ,
      mean_nonEqEffectiveHamiltonian hE_star hN_star hdE_star hdN_star,
      hmomE, hmomN, hmomDE, hmomDN]
  have hbot_star := boltzmannEntropy_ne_bot_of_gibbs hZ hHeff_star
  have hbot_σ := boltzmannEntropy_ne_bot_of_gibbs hZ hHeff_σ
  have htop_star := boltzmannEntropy_ne_top_of_gibbs hT hZ hHeff_star
  have hBoltzEq : TauCeti.boltzmannEntropy ν σ = TauCeti.boltzmannEntropy ν μstar := by
    have htoReal : (TauCeti.boltzmannEntropy ν σ).toReal =
        (TauCeti.boltzmannEntropy ν μstar).toReal := by
      rw [nonEqShannonEntropy_def, nonEqShannonEntropy_def] at hEq
      linarith
    rw [← EReal.coe_toReal hEnt_σ hbot_σ, ← EReal.coe_toReal htop_star hbot_star, htoReal]
  have hvfe_eq : variationalFreeEnergy ν (1 / T) Heff σ =
      variationalFreeEnergy ν (1 / T) Heff μstar := by
    rw [variationalFreeEnergy_of_integrable hHeff_σ,
      variationalFreeEnergy_of_integrable hHeff_star, hmean, hBoltzEq]
  have hmin : IsGibbsMinimizer ν (1 / T) Heff σ := by
    have h_le : ∀ τ : Measure X, IsProbabilityMeasure τ → Integrable Heff τ →
        variationalFreeEnergy ν (1 / T) Heff μstar ≤ variationalFreeEnergy ν (1 / T) Heff τ := by
      intro τ hτ hHτ
      have hmin_g := isGibbsMinimizer_gibbsMeasure hβ hZ (by rwa [← nonEqGrandCanonicalMeasure_def])
      rw [← nonEqGrandCanonicalMeasure_def] at hmin_g
      exact hmin_g.le hτ hHτ
    refine ⟨inferInstance, hHeff_σ, fun τ hτ hHτ ↦ ?_⟩
    rw [hvfe_eq]
    exact h_le τ hτ hHτ
  change σ = gibbsMeasure ν (1 / T) Heff
  exact (isGibbsMinimizer_iff_eq_gibbsMeasure hβ hZ
    (by rwa [← nonEqGrandCanonicalMeasure_def])).mp hmin

/-- Negative check (`submit-arxiv.tex:210`): when the transient rates $\dot{E}, \dot{N}$ are NOT
constrained, a transient grand canonical measure with $\tau_E \neq 0$ does not maximize the
non-equilibrium Shannon entropy even among states matching $(\langle E \rangle, \langle N \rangle)$
(demonstrated on a two-state phase space with degenerate energy $E \equiv 0$, where the uniform
counting-normalized state has strictly higher entropy). -/
theorem exists_unconstrained_higher_entropy_twoState :
    ∃ (ν σ : Measure Bool) (T μ τE τN : ℝ) (E N dE dN : Bool → ℝ),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure σ ∧ 0 < T ∧ τE ≠ 0 ∧
      ∫ γ, E γ ∂σ = ∫ γ, E γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN ∧
      ∫ γ, N γ ∂σ = ∫ γ, N γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN ∧
      nonEqShannonEntropy ν (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN) <
        nonEqShannonEntropy ν σ := by
  let ν : Measure Bool := (2⁻¹ : ENNReal) • Measure.count
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let E : Bool → ℝ := fun _ ↦ 0
  let N : Bool → ℝ := fun _ ↦ 0
  let dE : Bool → ℝ := fun b ↦ if b then 1 else -1
  let dN : Bool → ℝ := fun _ ↦ 0
  let μstar := nonEqGrandCanonicalMeasure ν 1 0 1 0 E N dE dN
  refine ⟨ν, ν, 1, 0, 1, 0, E, N, dE, dN, hν_prob, hν_prob, zero_lt_one, one_ne_zero,
    ?_, ?_, ?_⟩
  · simp [E]
  · simp [N]
  · have hZ : Integrable (fun γ ↦
        Real.exp (-((1 / 1) * nonEqEffectiveHamiltonian E N dE dN 0 1 0 γ))) ν :=
      Integrable.of_finite
    have hHeff : nonEqEffectiveHamiltonian E N dE dN 0 1 0 = dE := by
      ext b
      simp [nonEqEffectiveHamiltonian_def, E, N, dN]
    have hprob_star : IsProbabilityMeasure μstar := by
      rw [show μstar = gibbsMeasure ν (1 / 1) _ from
        nonEqGrandCanonicalMeasure_def _ _ _ _ _ _ _ _ _]
      exact isProbabilityMeasure_gibbsMeasure hZ
    have hν_gibbs : ν = nonEqGrandCanonicalMeasure ν 1 0 0 0 E N E N := by
      rw [nonEqGrandCanonicalMeasure_def]
      have hH0 : nonEqEffectiveHamiltonian E N E N 0 0 0 = 0 := by
        ext b
        simp [nonEqEffectiveHamiltonian_def, E, N]
      rw [hH0]
      refine Measure.ext_of_singleton fun b ↦ ?_
      rw [gibbsMeasure_singleton]
      have hZ1 : gibbsPartition ν 1 0 = 1 := by
        rw [gibbsPartition_def, integral_fintype (μ := ν) Integrable.of_finite]
        simp [ν]
      simp [hZ1]
    have hZ0 : Integrable (fun γ ↦
        Real.exp (-((1 / 1) * nonEqEffectiveHamiltonian E N E N 0 0 0 γ))) ν :=
      Integrable.of_finite
    have hprob_0 : IsProbabilityMeasure (nonEqGrandCanonicalMeasure ν 1 0 0 0 E N E N) := by
      rw [nonEqGrandCanonicalMeasure_def]
      exact isProbabilityMeasure_gibbsMeasure hZ0
    have htop_star : TauCeti.boltzmannEntropy ν μstar ≠ ⊤ :=
      boltzmannEntropy_ne_top_of_gibbs zero_lt_one hZ Integrable.of_finite
    have hle : nonEqShannonEntropy ν μstar ≤ nonEqShannonEntropy ν ν := by
      conv_rhs => arg 2; rw [hν_gibbs]
      exact nonEqShannonEntropy_le_of_fixed_moments (σ := μstar) zero_lt_one hZ0
        Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
        Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
        (by simp [E]) (by simp [N]) (by simp [E]) (by simp [N]) htop_star
    have hne : μstar ≠ ν := by
      intro hEq
      have hm_true : μstar {true} =
          ENNReal.ofReal (Real.exp (-1) /
            gibbsPartition ν 1 (nonEqEffectiveHamiltonian E N dE dN 0 1 0)) * ν {true} := by
        rw [show μstar = gibbsMeasure ν 1 (nonEqEffectiveHamiltonian E N dE dN 0 1 0) by
          simp [μstar, nonEqGrandCanonicalMeasure_def]]
        rw [gibbsMeasure_singleton, hHeff]
        simp [dE]
      have hm_false : μstar {false} =
          ENNReal.ofReal (Real.exp 1 /
            gibbsPartition ν 1 (nonEqEffectiveHamiltonian E N dE dN 0 1 0)) * ν {false} := by
        rw [show μstar = gibbsMeasure ν 1 (nonEqEffectiveHamiltonian E N dE dN 0 1 0) by
          simp [μstar, nonEqGrandCanonicalMeasure_def]]
        rw [gibbsMeasure_singleton, hHeff]
        simp [dE]
      have h_eq_sing : μstar {true} = μstar {false} := by
        rw [hEq]
        simp [ν]
      have hZ_pos : 0 < gibbsPartition ν 1 (nonEqEffectiveHamiltonian E N dE dN 0 1 0) := by
        simpa using gibbsPartition_pos hZ
      have hν_sing : ν {true} = ν {false} := by simp [ν]
      rw [hm_true, hm_false, hν_sing] at h_eq_sing
      have hν_ne0 : ν {false} ≠ 0 := by simp [ν]
      have hν_neTop : ν {false} ≠ ⊤ := measure_ne_top _ _
      have hofReal_eq :
          ENNReal.ofReal (Real.exp (-1) /
              gibbsPartition ν 1 (nonEqEffectiveHamiltonian E N dE dN 0 1 0)) =
            ENNReal.ofReal (Real.exp 1 /
              gibbsPartition ν 1 (nonEqEffectiveHamiltonian E N dE dN 0 1 0)) :=
        (ENNReal.mul_left_inj hν_ne0 hν_neTop).mp h_eq_sing
      have hexp_eq :
          Real.exp (-1) / gibbsPartition ν 1 (nonEqEffectiveHamiltonian E N dE dN 0 1 0) =
            Real.exp 1 / gibbsPartition ν 1 (nonEqEffectiveHamiltonian E N dE dN 0 1 0) :=
        (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (Real.exp_pos _).le hZ_pos.le)
          (div_nonneg (Real.exp_pos _).le hZ_pos.le)).mp hofReal_eq
      have : Real.exp (-1) = Real.exp 1 := (div_left_inj₀ hZ_pos.ne').mp hexp_eq
      have : (-1 : ℝ) = 1 := Real.exp_injective this
      norm_num at this
    have hS_ne : nonEqShannonEntropy ν μstar ≠ nonEqShannonEntropy ν ν := by
      intro hSEq
      apply hne
      conv_rhs at hSEq => arg 2; rw [hν_gibbs]
      have hEq_meas := (nonEqShannonEntropy_eq_iff_of_fixed_moments (σ := μstar) zero_lt_one hZ0
        Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
        Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
        (by simp [E]) (by simp [N]) (by simp [E]) (by simp [N]) htop_star).mp hSEq
      exact hEq_meas.trans hν_gibbs.symm
    exact lt_of_le_of_ne hle hS_ne

end MaxEntropy

/-! ### Joint Two-State Witness for Differential Thermodynamics and Max Entropy -/

/-- Joint non-vacuity witness on a two-state (`Bool`) phase space with counting measure:
all differentiability and integrability hypotheses of
`hasFDerivAt_nonEqGrandPotential_of_dominated` and
`isGreatest_nonEqShannonEntropy_of_fixed_moments` hold simultaneously at a non-degenerate
parameter vector $\theta_0 = (1, 0.5, 2, 0.3, 0.2, 0.1)$ with non-zero $\tau_E, \tau_N, \dot{V}$
and state-dependent $E_0(\gamma, V)$, $N(\gamma)$, $\dot{N}(\gamma)$. -/
theorem exists_twoState_maxEntropy_and_gibbs_witness :
    ∃ (ν : Measure Bool) (E0 : Bool → ℝ → ℝ) (N dN dπV : Bool → ℝ) (θ₀ : GrandParam),
      NeZero ν ∧ 0 < θ₀.1 ∧ θ₀.2.2.2.1 ≠ 0 ∧ θ₀.2.2.2.2.1 ≠ 0 ∧ θ₀.2.2.2.2.2 ≠ 0 ∧
      Integrable (fun γ ↦
        Real.exp (-(1 / θ₀.1) * grandCanonicalEffectiveH E0 N dN θ₀ γ)) ν ∧
      (∀ γ, HasDerivAt (fun v ↦ E0 γ v) (-microscopicPressure E0 γ θ₀.2.2.1) θ₀.2.2.1) ∧
      (∀ γ, HasDerivAt (fun v ↦ microscopicPressure E0 γ v) (dπV γ) θ₀.2.2.1) := by
  let E0 : Bool → ℝ → ℝ := fun b V ↦ if b then V ^ 2 else 2 * V ^ 2
  let N : Bool → ℝ := fun b ↦ if b then 1 else 0
  let dN : Bool → ℝ := fun b ↦ if b then 0.2 else -0.2
  let dπV : Bool → ℝ := fun b ↦ if b then -2 else -4
  let θ₀ : GrandParam := (1, 0.5, 2, 0.3, 0.2, 0.1)
  refine ⟨Measure.count, E0, N, dN, dπV, θ₀, ⟨by simp⟩, zero_lt_one,
    by norm_num, by norm_num, by norm_num, Integrable.of_finite, ?_, ?_⟩
  · intro b
    cases b <;> dsimp only [E0]
    · have h : HasDerivAt (fun v : ℝ ↦ 2 * v ^ 2) (2 * (2 * 2)) 2 := by
        simpa using ((hasDerivAt_pow 2 (2 : ℝ)).const_mul (2 : ℝ))
      have hderiv : microscopicPressure E0 false 2 = -(2 * (2 * 2)) := by
        rw [microscopicPressure_def]
        exact congrArg Neg.neg h.deriv
      rw [show θ₀.2.2.1 = 2 from rfl, hderiv, neg_neg]
      simpa [E0] using h
    · have h : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * 2) 2 := by
        simpa using hasDerivAt_pow 2 (2 : ℝ)
      have hderiv : microscopicPressure E0 true 2 = -(2 * 2) := by
        rw [microscopicPressure_def]
        exact congrArg Neg.neg h.deriv
      rw [show θ₀.2.2.1 = 2 from rfl, hderiv, neg_neg]
      simpa [E0] using h
  · intro b
    cases b <;> dsimp only [dπV]
    · have hfun : (fun v ↦ microscopicPressure E0 false v) = fun v ↦ -(4 * v) := by
        ext v
        have h : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * v) v := by
          have := (hasDerivAt_pow 2 v).const_mul (2 : ℝ)
          convert this using 1
          ring
        rw [microscopicPressure_def]
        dsimp only [E0]
        simp [h.deriv]
      rw [hfun, show θ₀.2.2.1 = 2 from rfl]
      exact (((hasDerivAt_id (2 : ℝ)).const_mul (4 : ℝ)).neg).congr_deriv (by norm_num)
    · have hfun : (fun v ↦ microscopicPressure E0 true v) = fun v ↦ -(2 * v) := by
        ext v
        have h : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v := by
          simpa using hasDerivAt_pow 2 v
        rw [microscopicPressure_def]
        dsimp only [E0]
        simp [h.deriv]
      rw [hfun, show θ₀.2.2.1 = 2 from rfl]
      exact (((hasDerivAt_id (2 : ℝ)).const_mul (2 : ℝ)).neg).congr_deriv (by norm_num)

end Papers.arxiv_2502_11530

end
