module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Papers.arxiv_2505_15618.InfiniteLineQuenched
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Annealed Cumulants, Variational Profile, and SSEP on the Infinite Line (`arXiv:2505.15618v1`)

Formalization of Section 18 (`\section{Non-steady state situations: the case of the infinite line}`,
lines 1908–1921 and 1938–1965) of Bernard Derrida, *Lecture notes on large deviations in
non-equilibrium diffusive systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0), proved under standard Lean axioms.

## Main declarations

- **Annealed cumulant generating functions and Legendre–Fenchel comparison**:
  - `annealedLogMGF`, `annealedLogMGF_def`, `annealedLogMGF_apply`,
    `annealedScaledCGF`, `annealedScaledCGF_def`, `annealedScaledCGF_apply`,
    `annealedLogMGF_eq_sqrt_mul_annealedScaledCGF`, `annealedScaledCGF_eq`.
  - `fenchelConjugate_coe_antitone`, `quenchedScaledCGF_le_annealedScaledCGF`,
    `quenchedScaledCGF_lt_annealedScaledCGF`,
    `fenchelConjugate_annealedScaledCGF_le_quenchedScaledCGF`.
- **Annealed variational formula, optimal initial profile, and printed-profile comparison**:
  - `freeEnergyRW`, `freeEnergyRW_def`, `freeEnergyRW_apply`,
    `bregmanRW`, `bregmanRW_def`, `bregmanRW_apply`, `bregmanRW_eq`.
  - `annealedVarIntegrand`, `annealedVarIntegrand_def`, `annealedVarIntegrand_apply`,
    `integral_Iic_annealedVarIntegrand_eq`.
  - `annealedOptProfile`, `annealedOptProfile_def`, `annealedOptProfile_apply`,
    `printedAnnealedOptProfile`, `printedAnnealedOptProfile_def`, `printedAnnealedOptProfile_apply`.
  - `annealedVarIntegrand_le`, `annealedVarIntegrand_eq_iff`,
    `integral_Iic_annealedVarIntegrand_le`, `integral_Iic_annealedVarIntegrand_opt`,
    `not_isMax_printed_annealed_optProfile_zero`, `not_isMax_printed_annealed_optProfile`.
- **SSEP infinite-line annealed CGF and low-density limit**:
  - `ssepInfLineScaledCGF`, `ssepInfLineScaledCGF_def`, `ssepInfLineScaledCGF_apply`,
    `one_add_mul_exp_sub_one_mul_exp_neg_sq_pos`, `integrable_ssepInfLineIntegrand`,
    `tendsto_inv_mul_ssepInfLineScaledCGF`,
    `tendsto_inv_mul_ssepInfLineScaledCGF_sub_annealedScaledCGF`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`), Section 18:
  - Annealed vs. quenched cumulant and rate-function inequalities (`\label{mumu}`, lines 1916–1920
    and 1947): `fenchelConjugate_coe_antitone`, `quenchedScaledCGF_le_annealedScaledCGF`,
    `quenchedScaledCGF_lt_annealedScaledCGF`,
    `fenchelConjugate_annealedScaledCGF_le_quenchedScaledCGF`.
  - Annealed Poisson-initial-condition generating function (`\label{annealed}`, lines 1938–1945):
    `annealedLogMGF`, `annealedScaledCGF`, `annealedLogMGF_eq_sqrt_mul_annealedScaledCGF`,
    `annealedScaledCGF_eq`.
  - Variational representation over initial profiles $\rho_0$ and maximizing profile
    (`\label{eQannealed}`, lines 1950–1959): `freeEnergyRW`, `bregmanRW`,
    `annealedVarIntegrand`, `integral_Iic_annealedVarIntegrand_eq`, `annealedOptProfile`,
    `annealedVarIntegrand_le`, `annealedVarIntegrand_eq_iff`,
    `integral_Iic_annealedVarIntegrand_le`, `integral_Iic_annealedVarIntegrand_opt`.
  - SSEP infinite-line annealed cumulant generating function for $\rho_b = 0$ and low-density
    reduction to free particles (lines 1961–1965): `ssepInfLineScaledCGF`,
    `integrable_ssepInfLineIntegrand`, `tendsto_inv_mul_ssepInfLineScaledCGF`,
    `tendsto_inv_mul_ssepInfLineScaledCGF_sub_annealedScaledCGF`.

## Formalization Notes

- `main.tex` (`arXiv:2505.15618v1`), Section 18, line 1958: the displayed optimal initial
  profile for non-interacting particles in
  `\label{eQannealed}` is written as $\rho_0(x) = \rho_a \exp[(e^\lambda - 1) g(y / \sqrt{t})]$
  (with spatial variable $x$ on the left-hand side and $y$ on the right-hand side). Maximizing the
  variational integrand with free-energy density $f(\rho) = \rho \log \rho - \rho$ gives the
  stationarity relation $\log(\rho_0(y) / \rho_a) = \log(1 + (e^\lambda - 1) g(y / \sqrt{t}))$, so
  the maximizing profile is $\rho_0(y) = \rho_a (1 + (e^\lambda - 1) g(y / \sqrt{t}))$
  (`annealedOptProfile`, `annealedVarIntegrand_eq_iff`, `integral_Iic_annealedVarIntegrand_opt`),
  whereas the printed exponential expression omits the outer logarithm in the exponent and yields a
  strictly smaller variational objective at $\rho_a = 1, \lambda = 1, t = 1$
  (`not_isMax_printed_annealed_optProfile_zero`, `not_isMax_printed_annealed_optProfile`).
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology NNReal

/-! ### 1. Annealed cumulant generating functions and Legendre–Fenchel comparison -/

/-- Finite-time annealed log-moment generating function
$\log \langle e^{\lambda Q_t} \rangle_{\mathrm{annealed}} =
\int_{-\infty}^0 \rho_a (e^\lambda - 1) g(x / \sqrt{t})\,\mathrm{d}x$ for a Poisson initial
configuration of density $\rho_a$ on $(-\infty, 0]$. -/
def annealedLogMGF (ρa lam t : ℝ) : ℝ :=
  ∫ x in Set.Iic (0 : ℝ), ρa * (Real.exp lam - 1) * crossingKernel (x / Real.sqrt t)

/-- Definitional function equality for `annealedLogMGF`. -/
theorem annealedLogMGF_def :
    annealedLogMGF = fun ρa lam t : ℝ ↦
      ∫ x in Set.Iic (0 : ℝ), ρa * (Real.exp lam - 1) * crossingKernel (x / Real.sqrt t) := rfl

@[simp, grind =]
theorem annealedLogMGF_apply (ρa lam t : ℝ) :
    annealedLogMGF ρa lam t =
      ∫ x in Set.Iic (0 : ℝ), ρa * (Real.exp lam - 1) * crossingKernel (x / Real.sqrt t) := rfl

/-- Annealed scaled cumulant generating function
$\mu_{\mathrm{annealed}}(\lambda) = \rho_a (e^\lambda - 1) \int_{-\infty}^0 g(u)\,\mathrm{d}u$. -/
def annealedScaledCGF (ρa lam : ℝ) : ℝ :=
  ρa * (Real.exp lam - 1) * ∫ u in Set.Iic (0 : ℝ), crossingKernel u

/-- Definitional function equality for `annealedScaledCGF`. -/
theorem annealedScaledCGF_def :
    annealedScaledCGF = fun ρa lam : ℝ ↦
      ρa * (Real.exp lam - 1) * ∫ u in Set.Iic (0 : ℝ), crossingKernel u := rfl

@[simp, grind =]
theorem annealedScaledCGF_apply (ρa lam : ℝ) :
    annealedScaledCGF ρa lam =
      ρa * (Real.exp lam - 1) * ∫ u in Set.Iic (0 : ℝ), crossingKernel u := rfl

/-- Exact diffusive scaling of `annealedLogMGF` for $0 < t$:
$\log \langle e^{\lambda Q_t} \rangle_{\mathrm{annealed}} =
\sqrt{t}\,\mu_{\mathrm{annealed}}(\lambda)$. -/
theorem annealedLogMGF_eq_sqrt_mul_annealedScaledCGF (ρa lam : ℝ) {t : ℝ} (ht : 0 < t) :
    annealedLogMGF ρa lam t = Real.sqrt t * annealedScaledCGF ρa lam := by
  rw [annealedLogMGF_apply, annealedScaledCGF_apply]
  simp_rw [div_eq_inv_mul]
  rw [integral_const_mul, integral_Iic_crossingKernel_div ht]
  ring

/-- Closed form of `annealedScaledCGF`:
$\mu_{\mathrm{annealed}}(\lambda) = \rho_a (e^\lambda - 1) / \sqrt{\pi}$. -/
theorem annealedScaledCGF_eq (ρa lam : ℝ) :
    annealedScaledCGF ρa lam = ρa * (Real.exp lam - 1) / Real.sqrt Real.pi := by
  rw [annealedScaledCGF_apply, integral_Iic_crossingKernel, div_eq_mul_inv]

/-- Order-reversal of the Legendre–Fenchel conjugate `TauCeti.fenchelConjugate`: if
$\mu_1(\lambda) \le \mu_2(\lambda)$ for all $\lambda \in \mathbb{R}$, then
$\mu_2^\star(q) \le \mu_1^\star(q)$. -/
theorem fenchelConjugate_coe_antitone {μ₁ μ₂ : ℝ → ℝ} (h : ∀ lam, μ₁ lam ≤ μ₂ lam) (q : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun lam ↦ (μ₂ lam : EReal)) q ≤
      TauCeti.fenchelConjugate (innerₗ ℝ) (fun lam ↦ (μ₁ lam : EReal)) q :=
  TauCeti.fenchelConjugate_antitone (innerₗ ℝ) (fun lam ↦ EReal.coe_le_coe_iff.mpr (h lam)) q

/-- For $0 \le \rho_a$ and $\lambda \in \mathbb{R}$,
$\mu_{\mathrm{quenched}}(\lambda) \le \mu_{\mathrm{annealed}}(\lambda)$. -/
theorem quenchedScaledCGF_le_annealedScaledCGF {ρa : ℝ} (hρa : 0 ≤ ρa) (lam : ℝ) :
    quenchedScaledCGF ρa lam ≤ annealedScaledCGF ρa lam := by
  rw [quenchedScaledCGF_apply, annealedScaledCGF_apply]
  conv_rhs => rw [mul_assoc, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_Iic_quenchedIntegrand lam)
    (integrableOn_Iic_crossingKernel.const_mul (Real.exp lam - 1)) measurableSet_Iic fun u _ ↦ ?_)
    hρa
  exact (Real.log_le_sub_one_of_pos (one_add_exp_sub_one_mul_crossingKernel_pos lam u)).trans_eq
    (by ring)

/-- Strict cumulant inequality: for $0 < \rho_a$ and $\lambda \neq 0$,
$\mu_{\mathrm{quenched}}(\lambda) < \mu_{\mathrm{annealed}}(\lambda)$. -/
theorem quenchedScaledCGF_lt_annealedScaledCGF {ρa lam : ℝ} (hρa : 0 < ρa) (hlam : lam ≠ 0) :
    quenchedScaledCGF ρa lam < annealedScaledCGF ρa lam := by
  rw [quenchedScaledCGF_apply, annealedScaledCGF_apply]
  conv_rhs => rw [mul_assoc, ← integral_const_mul]
  refine mul_lt_mul_of_pos_left ?_ hρa
  let f : ℝ → ℝ := fun u ↦ (Real.exp lam - 1) * crossingKernel u -
    Real.log (1 + (Real.exp lam - 1) * crossingKernel u)
  have hf_int : IntegrableOn f (Set.Iic 0) :=
    (integrableOn_Iic_crossingKernel.const_mul (Real.exp lam - 1)).sub
      (integrableOn_Iic_quenchedIntegrand lam)
  have hf_pos : ∀ u : ℝ, 0 < f u := fun u ↦ by
    have h1 : 1 + (Real.exp lam - 1) * crossingKernel u ≠ 1 := by
      have hexp : Real.exp lam - 1 ≠ 0 := sub_ne_zero.mpr (mt (@Real.exp_eq_one_iff lam).mp hlam)
      intro h; exact hexp ((mul_eq_zero.mp (by linarith)).resolve_right (crossingKernel_pos u).ne')
    linarith [Real.log_lt_sub_one_of_pos (one_add_exp_sub_one_mul_crossingKernel_pos lam u) h1]
  have hpos_int : 0 < ∫ u in Set.Iic (0 : ℝ), f u := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun u ↦ (hf_pos u).le) hf_int]
    have hsupp : Function.support f ∩ Set.Iic 0 = Set.Iic 0 := by
      ext u; exact ⟨fun h ↦ h.2, fun hu ↦ ⟨(hf_pos u).ne', hu⟩⟩
    rw [hsupp, Real.volume_Iic]; exact ENNReal.zero_lt_top
  have hsub := integral_sub (integrableOn_Iic_crossingKernel.const_mul (Real.exp lam - 1))
    (integrableOn_Iic_quenchedIntegrand lam)
  change 0 < ∫ u in Set.Iic (0 : ℝ),
      ((Real.exp lam - 1) * crossingKernel u -
        Real.log (1 + (Real.exp lam - 1) * crossingKernel u)) at hpos_int
  linarith

/-- Rate-function inequality $I_{\mathrm{annealed}}(q) \le I_{\mathrm{quenched}}(q)$ for
$0 \le \rho_a$, expressed via `TauCeti.fenchelConjugate`. -/
theorem fenchelConjugate_annealedScaledCGF_le_quenchedScaledCGF {ρa : ℝ} (hρa : 0 ≤ ρa) (q : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun lam ↦ (annealedScaledCGF ρa lam : EReal)) q ≤
      TauCeti.fenchelConjugate (innerₗ ℝ) (fun lam ↦ (quenchedScaledCGF ρa lam : EReal)) q :=
  fenchelConjugate_coe_antitone (quenchedScaledCGF_le_annealedScaledCGF hρa) q

/-! ### 2. Annealed variational formula, optimal initial profile, and printed-profile comparison -/

/-- Free-energy density $f(\rho) = \rho \log \rho - \rho$ of non-interacting diffusive particles. -/
def freeEnergyRW (ρ : ℝ) : ℝ := ρ * Real.log ρ - ρ

/-- Definitional function equality for `freeEnergyRW`. -/
theorem freeEnergyRW_def : freeEnergyRW = fun ρ : ℝ ↦ ρ * Real.log ρ - ρ := rfl

@[grind =]
theorem freeEnergyRW_apply (ρ : ℝ) : freeEnergyRW ρ = ρ * Real.log ρ - ρ := rfl

/-- Pointwise relative free-energy (Bregman divergence) integrand
$f(\rho_0) - f(\rho_a) - (\rho_0 - \rho_a) f'(\rho_a)$ with $f'(\rho_a) = \log \rho_a$. -/
def bregmanRW (ρ₀ ρa : ℝ) : ℝ :=
  freeEnergyRW ρ₀ - freeEnergyRW ρa - (ρ₀ - ρa) * Real.log ρa

/-- Definitional function equality for `bregmanRW`. -/
theorem bregmanRW_def :
    bregmanRW = fun ρ₀ ρa : ℝ ↦ freeEnergyRW ρ₀ - freeEnergyRW ρa - (ρ₀ - ρa) * Real.log ρa := rfl

@[grind =]
theorem bregmanRW_apply (ρ₀ ρa : ℝ) :
    bregmanRW ρ₀ ρa = freeEnergyRW ρ₀ - freeEnergyRW ρa - (ρ₀ - ρa) * Real.log ρa := rfl

/-- Relative-entropy identity for `bregmanRW` when $0 < \rho_0$ and $0 < \rho_a$:
$\mathrm{bregmanRW}(\rho_0, \rho_a) = \rho_0 \log(\rho_0 / \rho_a) - \rho_0 + \rho_a$. -/
theorem bregmanRW_eq {ρ₀ ρa : ℝ} (hρ₀ : 0 < ρ₀) (hρa : 0 < ρa) :
    bregmanRW ρ₀ ρa = ρ₀ * Real.log (ρ₀ / ρa) - ρ₀ + ρa := by
  rw [bregmanRW_apply, freeEnergyRW_apply, freeEnergyRW_apply, Real.log_div hρ₀.ne' hρa.ne']; ring

/-- Pointwise integrand $-\mathrm{bregmanRW}(\rho_0, \rho_a) + \rho_0 \log(1 + (e^\lambda - 1) p)$
of the annealed variational functional over initial profiles on $(-\infty, 0]$. -/
def annealedVarIntegrand (ρa lam p ρ₀ : ℝ) : ℝ :=
  -bregmanRW ρ₀ ρa + ρ₀ * Real.log (1 + (Real.exp lam - 1) * p)

/-- Definitional function equality for `annealedVarIntegrand`. -/
theorem annealedVarIntegrand_def :
    annealedVarIntegrand = fun ρa lam p ρ₀ : ℝ ↦
      -bregmanRW ρ₀ ρa + ρ₀ * Real.log (1 + (Real.exp lam - 1) * p) := rfl

@[simp, grind =]
theorem annealedVarIntegrand_apply (ρa lam p ρ₀ : ℝ) :
    annealedVarIntegrand ρa lam p ρ₀ =
      -bregmanRW ρ₀ ρa + ρ₀ * Real.log (1 + (Real.exp lam - 1) * p) := rfl

/-- Decomposition of the half-line variational integral into minus the initial-profile free-energy
functional $-\mathcal{F}(\rho_0)$ plus the conditional log-MGF `quenchedProfileLogMGF ρ₀ lam t` when
both terms are integrable on $(-\infty, 0]$. -/
theorem integral_Iic_annealedVarIntegrand_eq (ρa lam t : ℝ) {ρ₀ : ℝ → ℝ}
    (hbreg : IntegrableOn (fun y ↦ bregmanRW (ρ₀ y) ρa) (Set.Iic 0))
    (hlog : IntegrableOn (fun y ↦
      ρ₀ y * Real.log (1 + (Real.exp lam - 1) * crossingKernel (y / Real.sqrt t))) (Set.Iic 0)) :
    ∫ y in Set.Iic (0 : ℝ),
        annealedVarIntegrand ρa lam (crossingKernel (y / Real.sqrt t)) (ρ₀ y) =
      -(∫ y in Set.Iic (0 : ℝ), bregmanRW (ρ₀ y) ρa) + quenchedProfileLogMGF ρ₀ lam t := by
  have hbreg' : IntegrableOn (fun y ↦ -bregmanRW (ρ₀ y) ρa) (Set.Iic 0) := hbreg.neg
  simp_rw [annealedVarIntegrand_apply]
  rw [integral_add hbreg' hlog, integral_neg, quenchedProfileLogMGF_apply]

/-- Optimal initial density profile maximizing the annealed variational functional:
$\rho_0^{\mathrm{opt}}(y) = \rho_a \bigl(1 + (e^\lambda - 1) g(y / \sqrt{t})\bigr)$. -/
def annealedOptProfile (ρa lam t y : ℝ) : ℝ :=
  ρa * (1 + (Real.exp lam - 1) * crossingKernel (y / Real.sqrt t))

/-- Definitional function equality for `annealedOptProfile`. -/
theorem annealedOptProfile_def :
    annealedOptProfile = fun ρa lam t y : ℝ ↦
      ρa * (1 + (Real.exp lam - 1) * crossingKernel (y / Real.sqrt t)) := rfl

@[simp, grind =]
theorem annealedOptProfile_apply (ρa lam t y : ℝ) :
    annealedOptProfile ρa lam t y =
      ρa * (1 + (Real.exp lam - 1) * crossingKernel (y / Real.sqrt t)) := rfl

/-- Exponential candidate initial density profile
$\rho_0^{\mathrm{printed}}(y) = \rho_a \exp\bigl((e^\lambda - 1) g(y / \sqrt{t})\bigr)$. -/
def printedAnnealedOptProfile (ρa lam t y : ℝ) : ℝ :=
  ρa * Real.exp ((Real.exp lam - 1) * crossingKernel (y / Real.sqrt t))

/-- Definitional function equality for `printedAnnealedOptProfile`. -/
theorem printedAnnealedOptProfile_def :
    printedAnnealedOptProfile = fun ρa lam t y : ℝ ↦
      ρa * Real.exp ((Real.exp lam - 1) * crossingKernel (y / Real.sqrt t)) := rfl

@[simp, grind =]
theorem printedAnnealedOptProfile_apply (ρa lam t y : ℝ) :
    printedAnnealedOptProfile ρa lam t y =
      ρa * Real.exp ((Real.exp lam - 1) * crossingKernel (y / Real.sqrt t)) := rfl

private lemma annealedVarIntegrand_eq_mul_log {ρa lam p ρ₀ : ℝ} (hρa : 0 < ρa) (hp0 : 0 < p)
    (hp1 : p < 1) (hρ₀ : 0 < ρ₀) :
    annealedVarIntegrand ρa lam p ρ₀ =
      ρ₀ * Real.log (ρa * (1 + (Real.exp lam - 1) * p) / ρ₀) + ρ₀ - ρa := by
  have h1p : 0 < 1 + (Real.exp lam - 1) * p := one_add_exp_sub_one_mul_pos hp0 hp1
  have hdiv : ρa * (1 + (Real.exp lam - 1) * p) / ρ₀ =
      (1 + (Real.exp lam - 1) * p) / (ρ₀ / ρa) := by field_simp [hρa.ne', hρ₀.ne']
  rw [annealedVarIntegrand_apply, bregmanRW_eq hρ₀ hρa, hdiv,
    Real.log_div h1p.ne' (div_pos hρ₀ hρa).ne']; ring

/-- Pointwise variational inequality: for $0 < \rho_a$, $\lambda \in \mathbb{R}$, $0 < p < 1$, and
$0 < \rho_0$, $\mathrm{annealedVarIntegrand}(\rho_a, \lambda, p, \rho_0) \le
\rho_a (e^\lambda - 1) p$. -/
theorem annealedVarIntegrand_le {ρa lam p ρ₀ : ℝ} (hρa : 0 < ρa) (hp0 : 0 < p) (hp1 : p < 1)
    (hρ₀ : 0 < ρ₀) :
    annealedVarIntegrand ρa lam p ρ₀ ≤ ρa * (Real.exp lam - 1) * p := by
  let q : ℝ := ρa * (1 + (Real.exp lam - 1) * p)
  have hq : 0 < q := mul_pos hρa (one_add_exp_sub_one_mul_pos hp0 hp1)
  have h_mul : ρ₀ * Real.log (q / ρ₀) ≤ q - ρ₀ :=
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hρ₀)) hρ₀.le).trans_eq
      (by field_simp [hρ₀.ne'])
  rw [annealedVarIntegrand_eq_mul_log hρa hp0 hp1 hρ₀]
  linarith [show q - ρa = ρa * (Real.exp lam - 1) * p by dsimp [q]; ring]

/-- Equality holds in `annealedVarIntegrand_le` if and only if
$\rho_0 = \rho_a (1 + (e^\lambda - 1) p)$. -/
theorem annealedVarIntegrand_eq_iff {ρa lam p ρ₀ : ℝ} (hρa : 0 < ρa) (hp0 : 0 < p) (hp1 : p < 1)
    (hρ₀ : 0 < ρ₀) :
    annealedVarIntegrand ρa lam p ρ₀ = ρa * (Real.exp lam - 1) * p ↔
      ρ₀ = ρa * (1 + (Real.exp lam - 1) * p) := by
  let q : ℝ := ρa * (1 + (Real.exp lam - 1) * p)
  have hq : 0 < q := mul_pos hρa (one_add_exp_sub_one_mul_pos hp0 hp1)
  have hq_sub : q - ρa = ρa * (Real.exp lam - 1) * p := by dsimp [q]; ring
  rw [annealedVarIntegrand_eq_mul_log hρa hp0 hp1 hρ₀]
  constructor
  · intro heq; by_contra hne
    have hne' : q / ρ₀ ≠ 1 := fun hdiv1 ↦ hne ((div_eq_one_iff_eq hρ₀.ne').mp hdiv1).symm
    have hmul_lt : ρ₀ * Real.log (q / ρ₀) < q - ρ₀ :=
      (mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hq hρ₀) hne') hρ₀).trans_eq
        (by field_simp [hρ₀.ne'])
    linarith
  · intro heq
    have hdiv1 : ρa * (1 + (Real.exp lam - 1) * p) / ρ₀ = 1 := by rw [← heq, div_self hρ₀.ne']
    rw [hdiv1, Real.log_one, mul_zero, zero_add, ← hq_sub, heq]

/-- Integrated variational upper bound: for $0 < \rho_a$, $\lambda \in \mathbb{R}$, $0 < t$, and any
profile $\rho_0$ strictly positive on $(-\infty, 0]$ with integrable variational integrand, the
half-line integral is at most $\sqrt{t}\,\mu_{\mathrm{annealed}}(\lambda)$. -/
theorem integral_Iic_annealedVarIntegrand_le {ρa t : ℝ} (hρa : 0 < ρa) (lam : ℝ) (ht : 0 < t)
    {ρ₀ : ℝ → ℝ} (hρ₀_pos : ∀ y ≤ 0, 0 < ρ₀ y)
    (hint : IntegrableOn (fun y ↦
      annealedVarIntegrand ρa lam (crossingKernel (y / Real.sqrt t)) (ρ₀ y)) (Set.Iic 0)) :
    ∫ y in Set.Iic (0 : ℝ),
        annealedVarIntegrand ρa lam (crossingKernel (y / Real.sqrt t)) (ρ₀ y) ≤
      Real.sqrt t * annealedScaledCGF ρa lam := by
  have hs : 0 < (Real.sqrt t)⁻¹ := by positivity
  have hint_g : IntegrableOn (fun y : ℝ ↦
      ρa * (Real.exp lam - 1) * crossingKernel ((Real.sqrt t)⁻¹ * y)) (Set.Iic 0) := by
    have hcont : Continuous fun y : ℝ ↦ crossingKernel ((Real.sqrt t)⁻¹ * y) :=
      continuous_crossingKernel.comp (continuous_const.mul continuous_id)
    have hb : IntegrableOn (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(4 * t)⁻¹ * y ^ 2))
        (Set.Iic 0) :=
      ((integrable_exp_neg_mul_sq (b := (4 * t)⁻¹) (by positivity)).const_mul _).integrableOn
    have h0 : IntegrableOn (fun y : ℝ ↦ crossingKernel ((Real.sqrt t)⁻¹ * y)) (Set.Iic 0) := by
      refine hb.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      rw [Real.norm_of_nonneg (crossingKernel_pos _).le]
      refine (crossingKernel_le_half_mul_exp (u := (Real.sqrt t)⁻¹ * y)
        (mul_nonpos_of_nonneg_of_nonpos hs.le hy)).trans_eq ?_
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      rw [show -((Real.sqrt t)⁻¹ * y) ^ 2 / 4 = -(4 * t)⁻¹ * y ^ 2 by
        field_simp [ht.ne']; rw [hsq]; ring]
    exact h0.const_mul (ρa * (Real.exp lam - 1))
  have hrhs : ∫ y in Set.Iic (0 : ℝ),
      ρa * (Real.exp lam - 1) * crossingKernel ((Real.sqrt t)⁻¹ * y) =
      Real.sqrt t * annealedScaledCGF ρa lam := by
    rw [integral_const_mul, integral_Iic_crossingKernel_div ht, annealedScaledCGF_apply]; ring
  rw [← hrhs]
  refine setIntegral_mono_on hint hint_g measurableSet_Iic fun y hy ↦ ?_
  rw [div_eq_inv_mul]
  exact annealedVarIntegrand_le hρa (crossingKernel_pos _) (crossingKernel_lt_one _) (hρ₀_pos y hy)

/-- Attainment of the variational maximum at `annealedOptProfile`: for $0 < \rho_a$,
$\lambda \in \mathbb{R}$, and $0 < t$, the variational integral equals
$\sqrt{t}\,\mu_{\mathrm{annealed}}(\lambda)$. -/
theorem integral_Iic_annealedVarIntegrand_opt {ρa t : ℝ} (hρa : 0 < ρa) (lam : ℝ) (ht : 0 < t) :
    ∫ y in Set.Iic (0 : ℝ),
        annealedVarIntegrand ρa lam (crossingKernel (y / Real.sqrt t))
          (annealedOptProfile ρa lam t y) =
      Real.sqrt t * annealedScaledCGF ρa lam := by
  have hfun : ∀ y : ℝ,
      annealedVarIntegrand ρa lam (crossingKernel (y / Real.sqrt t))
        (annealedOptProfile ρa lam t y) =
      ρa * (Real.exp lam - 1) * crossingKernel ((Real.sqrt t)⁻¹ * y) := fun y ↦ by
    have hpos : 0 < annealedOptProfile ρa lam t y :=
      mul_pos hρa (one_add_exp_sub_one_mul_crossingKernel_pos lam (y / Real.sqrt t))
    simpa [div_eq_inv_mul] using (annealedVarIntegrand_eq_iff hρa
      (crossingKernel_pos (y / Real.sqrt t)) (crossingKernel_lt_one (y / Real.sqrt t)) hpos).mpr
      (annealedOptProfile_apply ρa lam t y)
  simp_rw [hfun, integral_const_mul]
  rw [integral_Iic_crossingKernel_div ht, annealedScaledCGF_apply]; ring

/-- Pointwise strict suboptimality of `printedAnnealedOptProfile` at $\rho_a = 1$, $\lambda = 1$,
$t = 1$, and $y = 0$: `annealedVarIntegrand` at `printedAnnealedOptProfile 1 1 1 0` is strictly less
than at `annealedOptProfile 1 1 1 0`. -/
theorem not_isMax_printed_annealed_optProfile_zero :
    annealedVarIntegrand 1 1 (crossingKernel (0 / Real.sqrt 1))
        (printedAnnealedOptProfile 1 1 1 0) <
      annealedVarIntegrand 1 1 (crossingKernel (0 / Real.sqrt 1))
        (annealedOptProfile 1 1 1 0) := by
  have hpr_pos : 0 < printedAnnealedOptProfile 1 1 1 0 := by
    rw [printedAnnealedOptProfile_apply]; positivity
  have hlt := annealedVarIntegrand_le (lam := 1) one_pos (crossingKernel_pos (0 / Real.sqrt 1))
    (crossingKernel_lt_one (0 / Real.sqrt 1)) hpr_pos
  have hne : printedAnnealedOptProfile 1 1 1 0 ≠ annealedOptProfile 1 1 1 0 := by
    rw [printedAnnealedOptProfile_apply, annealedOptProfile_apply, zero_div, crossingKernel_zero,
      one_mul, one_mul]
    have h12 : (0 : ℝ) < (Real.exp 1 - 1) * (1 / 2) := by
      have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos; positivity
    linarith [Real.add_one_lt_exp h12.ne']
  have heq_opt : annealedVarIntegrand 1 1 (crossingKernel (0 / Real.sqrt 1))
        (annealedOptProfile 1 1 1 0) =
      1 * (Real.exp 1 - 1) * crossingKernel (0 / Real.sqrt 1) :=
    (annealedVarIntegrand_eq_iff (lam := 1) one_pos (crossingKernel_pos _) (crossingKernel_lt_one _)
      (by rw [annealedOptProfile_apply, zero_div, crossingKernel_zero, one_mul]
          linarith [Real.one_lt_exp_iff.mpr one_pos])).mpr (annealedOptProfile_apply 1 1 1 0)
  rw [heq_opt]
  exact lt_of_le_of_ne hlt fun h ↦ hne ((annealedVarIntegrand_eq_iff (lam := 1) one_pos
    (crossingKernel_pos _) (crossingKernel_lt_one _) hpr_pos).mp h)

/-- Integrated strict suboptimality of `printedAnnealedOptProfile` at $\rho_a = 1$, $\lambda = 1$,
and $t = 1$: its variational integral over $(-\infty, 0]$ is strictly smaller than that of
`annealedOptProfile 1 1 1`. -/
theorem not_isMax_printed_annealed_optProfile :
    ∫ y in Set.Iic (0 : ℝ),
        annealedVarIntegrand 1 1 (crossingKernel (y / Real.sqrt 1))
          (printedAnnealedOptProfile 1 1 1 y) <
      ∫ y in Set.Iic (0 : ℝ),
        annealedVarIntegrand 1 1 (crossingKernel (y / Real.sqrt 1))
          (annealedOptProfile 1 1 1 y) := by
  have hexp1_lt3 : Real.exp 1 < 3 := by
    have h16 : (5 : ℝ) / 6 ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
    have h6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
      rw [show (-1 / 6 : ℝ) = -(1 / 6) by ring, Real.exp_neg,
        le_inv_comm₀ (by positivity) (Real.exp_pos _)] at h16
      exact h16.trans_eq (by norm_num)
    have hpow : (Real.exp (1 / 6 : ℝ)) ^ 6 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    rw [← hpow]; exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le h6 6) (by norm_num)
  let diff : ℝ → ℝ := fun y ↦
    1 * (Real.exp 1 - 1) * crossingKernel (y / Real.sqrt 1) -
      annealedVarIntegrand 1 1 (crossingKernel (y / Real.sqrt 1))
        (printedAnnealedOptProfile 1 1 1 y)
  have hdiff_eq : ∀ y : ℝ, diff y =
      Real.exp ((Real.exp 1 - 1) * crossingKernel y) *
        ((Real.exp 1 - 1) * crossingKernel y -
          Real.log (1 + (Real.exp 1 - 1) * crossingKernel y)) +
      ((Real.exp 1 - 1) * crossingKernel y + 1 -
        Real.exp ((Real.exp 1 - 1) * crossingKernel y)) := fun y ↦ by
    have hpr_pos : 0 < printedAnnealedOptProfile 1 1 1 y := by
      rw [printedAnnealedOptProfile_apply]; positivity
    dsimp only [diff]
    rw [annealedVarIntegrand_apply, bregmanRW_eq hpr_pos one_pos, printedAnnealedOptProfile_apply]
    simp only [Real.sqrt_one, div_one, one_mul, Real.log_exp]; ring
  have hdiff_nonneg : ∀ y ≤ 0, 0 ≤ diff y := fun y _ ↦ by
    have hpr_pos : 0 < printedAnnealedOptProfile 1 1 1 y := by
      rw [printedAnnealedOptProfile_apply]; positivity
    exact sub_nonneg.mpr (annealedVarIntegrand_le one_pos (crossingKernel_pos _)
      (crossingKernel_lt_one _) hpr_pos)
  have hdiff_cont : Continuous diff := by
    rw [funext hdiff_eq]
    have h1 : Continuous fun y : ℝ ↦ Real.exp ((Real.exp 1 - 1) * crossingKernel y) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_crossingKernel)
    have h2 : Continuous fun y : ℝ ↦
        (Real.exp 1 - 1) * crossingKernel y -
          Real.log (1 + (Real.exp 1 - 1) * crossingKernel y) :=
      (continuous_const.mul continuous_crossingKernel).sub
        ((continuous_const.add (continuous_const.mul continuous_crossingKernel)).log fun u ↦
          (one_add_exp_sub_one_mul_crossingKernel_pos 1 u).ne')
    exact (h1.mul h2).add ((continuous_const.mul continuous_crossingKernel).add
      continuous_const |>.sub h1)
  have hdiff_int : IntegrableOn diff (Set.Iic 0) := by
    let C : ℝ := Real.exp ((Real.exp 1 - 1) / 2) *
        ((Real.exp 1 - 1) + (min 1 (Real.exp 1))⁻¹ * (Real.exp 1 + 1)) + (Real.exp 1 - 1)
    refine (integrableOn_Iic_crossingKernel.const_mul C).mono' hdiff_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    have hy0 : 0 < crossingKernel y := crossingKernel_pos y
    have hy_half : crossingKernel y ≤ 1 / 2 := crossingKernel_le_half hy
    have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
    let x : ℝ := (Real.exp 1 - 1) * crossingKernel y
    have hx0 : 0 < x := mul_pos he1 hy0
    have hx_ub : x ≤ (Real.exp 1 - 1) / 2 := by dsimp [x]; nlinarith
    have hx_le1 : |x| ≤ 1 := by rw [abs_of_pos hx0]; linarith
    have h_e : Real.exp x ≤ Real.exp ((Real.exp 1 - 1) / 2) := Real.exp_le_exp.mpr hx_ub
    have h_e_sub : |x + 1 - Real.exp x| ≤ x := by
      rw [show x + 1 - Real.exp x = -(Real.exp x - 1 - x) by ring, abs_neg]
      exact (Real.abs_exp_sub_one_sub_id_le hx_le1).trans (by nlinarith)
    have h_log : |x - Real.log (1 + x)| ≤
        ((Real.exp 1 - 1) + (min 1 (Real.exp 1))⁻¹ * (Real.exp 1 + 1)) * crossingKernel y := by
      have h1 := abs_log_one_add_mul_le (lam := 1) hy0.le (crossingKernel_lt_one y).le
      rw [abs_of_pos one_pos] at h1
      calc |x - Real.log (1 + x)| ≤ |x| + |Real.log (1 + x)| := abs_sub _ _
        _ ≤ (Real.exp 1 - 1) * crossingKernel y +
              (min 1 (Real.exp 1))⁻¹ * (Real.exp 1 + 1) * crossingKernel y := by
            rw [abs_of_pos hx0]; exact add_le_add le_rfl h1
        _ = _ := by ring
    rw [Real.norm_eq_abs, hdiff_eq]
    calc |Real.exp x * (x - Real.log (1 + x)) + (x + 1 - Real.exp x)|
        ≤ |Real.exp x * (x - Real.log (1 + x))| + |x + 1 - Real.exp x| := abs_add_le _ _
      _ = Real.exp x * |x - Real.log (1 + x)| + |x + 1 - Real.exp x| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos x)]
      _ ≤ Real.exp ((Real.exp 1 - 1) / 2) *
            (((Real.exp 1 - 1) + (min 1 (Real.exp 1))⁻¹ * (Real.exp 1 + 1)) *
              crossingKernel y) + ((Real.exp 1 - 1) * crossingKernel y) := by gcongr
      _ = C * crossingKernel y := by dsimp [C]; ring
  have hdiff_pos : 0 < ∫ y in Set.Iic (0 : ℝ), diff y := by
    have h_m1 : 0 < diff (-1) := by
      have hpr_pos : 0 < printedAnnealedOptProfile 1 1 1 (-1) := by
        rw [printedAnnealedOptProfile_apply]; positivity
      have hle := annealedVarIntegrand_le (lam := 1) one_pos (crossingKernel_pos (-1 / Real.sqrt 1))
        (crossingKernel_lt_one (-1 / Real.sqrt 1)) hpr_pos
      have hne : printedAnnealedOptProfile 1 1 1 (-1) ≠ annealedOptProfile 1 1 1 (-1) := by
        rw [printedAnnealedOptProfile_apply, annealedOptProfile_apply, one_mul, one_mul]
        have hpos_arg : 0 < (Real.exp 1 - 1) * crossingKernel (-1 / Real.sqrt 1) :=
          mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)) (crossingKernel_pos _)
        linarith [Real.add_one_lt_exp hpos_arg.ne']
      exact sub_pos.mpr (lt_of_le_of_ne hle fun h ↦ hne
        ((annealedVarIntegrand_eq_iff (lam := 1) one_pos (crossingKernel_pos _)
          (crossingKernel_lt_one _) hpr_pos).mp h))
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Iic).mpr (.of_forall hdiff_nonneg)) hdiff_int]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_lt continuous_const hdiff_cont).mem_nhds h_m1)
    have hsub : Set.Ioo (max (-1 - δ) (-2)) (min (-1 + δ) 0) ⊆
        Function.support diff ∩ Set.Iic 0 := fun y hy ↦ by
      have hy_ball : y ∈ Metric.ball (-1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2, le_max_left (-1 - δ) (-2), min_le_left (-1 + δ) 0]
      exact ⟨(hball hy_ball).ne', le_trans hy.2.le (min_le_right _ _)⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]; simp only [ENNReal.ofReal_pos, sub_pos]
    exact lt_trans (max_lt (by linarith) (by norm_num : (-2 : ℝ) < -1))
      (lt_min (by linarith) (by norm_num : (-1 : ℝ) < 0))
  have hrhs : ∫ y in Set.Iic (0 : ℝ),
      annealedVarIntegrand 1 1 (crossingKernel (y / Real.sqrt 1))
        (annealedOptProfile 1 1 1 y) =
      ∫ y in Set.Iic (0 : ℝ), 1 * (Real.exp 1 - 1) * crossingKernel (y / Real.sqrt 1) :=
    setIntegral_congr_fun measurableSet_Iic fun y _ ↦
      (annealedVarIntegrand_eq_iff one_pos (crossingKernel_pos _) (crossingKernel_lt_one _)
        (by rw [annealedOptProfile_apply, one_mul]
            exact one_add_exp_sub_one_mul_crossingKernel_pos 1 _)).mpr
        (annealedOptProfile_apply 1 1 1 y)
  have h1_int : IntegrableOn (fun y : ℝ ↦ 1 * (Real.exp 1 - 1) * crossingKernel (y / Real.sqrt 1))
      (Set.Iic 0) := by
    have h0 : IntegrableOn (fun y : ℝ ↦ 1 * (Real.exp 1 - 1) * crossingKernel y) (Set.Iic 0) :=
      Integrable.const_mul integrableOn_Iic_crossingKernel (1 * (Real.exp 1 - 1))
    simpa [Real.sqrt_one, div_one] using h0
  have hpr_int : IntegrableOn (fun y : ℝ ↦
      annealedVarIntegrand 1 1 (crossingKernel (y / Real.sqrt 1))
        (printedAnnealedOptProfile 1 1 1 y)) (Set.Iic 0) := by
    have heq : (fun y : ℝ ↦ annealedVarIntegrand 1 1 (crossingKernel (y / Real.sqrt 1))
        (printedAnnealedOptProfile 1 1 1 y)) =
        fun y ↦ 1 * (Real.exp 1 - 1) * crossingKernel (y / Real.sqrt 1) - diff y := by
      ext y; dsimp [diff]; ring
    rw [heq]; exact h1_int.sub hdiff_int
  have h_sub := integral_sub h1_int hpr_int
  rw [hrhs]
  change 0 < ∫ y in Set.Iic (0 : ℝ),
      (1 * (Real.exp 1 - 1) * crossingKernel (y / Real.sqrt 1) -
        annealedVarIntegrand 1 1 (crossingKernel (y / Real.sqrt 1))
          (printedAnnealedOptProfile 1 1 1 y)) at hdiff_pos
  linarith

/-! ### 3. SSEP infinite-line annealed CGF and low-density limit -/

/-- Scaled annealed cumulant generating function of the symmetric simple exclusion process on the
infinite line with $\rho_b = 0$:
$\mu_{\mathrm{SSEP}}(\rho_a, \lambda) =
\int_{-\infty}^\infty \pi^{-1} \log\bigl(1 + \rho_a (e^\lambda - 1) e^{-k^2}\bigr)\,\mathrm{d}k$. -/
def ssepInfLineScaledCGF (ρa lam : ℝ) : ℝ :=
  ∫ k : ℝ, (Real.pi)⁻¹ * Real.log (1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2))

/-- Definitional function equality for `ssepInfLineScaledCGF`. -/
theorem ssepInfLineScaledCGF_def :
    ssepInfLineScaledCGF = fun ρa lam : ℝ ↦
      ∫ k : ℝ, (Real.pi)⁻¹ * Real.log (1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2)) := rfl

@[simp, grind =]
theorem ssepInfLineScaledCGF_apply (ρa lam : ℝ) :
    ssepInfLineScaledCGF ρa lam =
      ∫ k : ℝ, (Real.pi)⁻¹ * Real.log (1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2)) := rfl

/-- Positivity of $1 + \rho_a (e^\lambda - 1) e^{-k^2}$ whenever $0 \le \rho_a \le 1$. -/
theorem one_add_mul_exp_sub_one_mul_exp_neg_sq_pos {ρa : ℝ} (hρa0 : 0 ≤ ρa) (hρa1 : ρa ≤ 1)
    (lam k : ℝ) :
    0 < 1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2) := by
  have he : 0 < Real.exp lam := Real.exp_pos lam
  have hk0 : 0 < Real.exp (-k ^ 2) := Real.exp_pos _
  have hk1 : Real.exp (-k ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg k])
  have hp0 : 0 ≤ ρa * Real.exp (-k ^ 2) := mul_nonneg hρa0 hk0.le
  have hp1 : ρa * Real.exp (-k ^ 2) ≤ 1 := by nlinarith
  rcases le_or_gt 1 (Real.exp lam) with h | h
  · linarith [mul_nonneg hp0 (sub_nonneg.mpr h), show ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2) =
      ρa * Real.exp (-k ^ 2) * (Real.exp lam - 1) by ring]
  · have : (Real.exp lam - 1) * 1 ≤ (Real.exp lam - 1) * (ρa * Real.exp (-k ^ 2)) :=
      mul_le_mul_of_nonpos_left hp1 (sub_nonpos.mpr h.le)
    linarith

/-- Integrability of the SSEP infinite-line cumulant integrand for $0 \le \rho_a \le 1$. -/
theorem integrable_ssepInfLineIntegrand {ρa : ℝ} (hρa0 : 0 ≤ ρa) (hρa1 : ρa ≤ 1) (lam : ℝ) :
    Integrable fun k : ℝ ↦
      (Real.pi)⁻¹ * Real.log (1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2)) := by
  rcases eq_or_lt_of_le hρa0 with rfl | hρa_pos
  · simp
  have hcont : Continuous fun k : ℝ ↦
      (Real.pi)⁻¹ * Real.log (1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2)) :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))))).log fun k ↦
        (one_add_mul_exp_sub_one_mul_exp_neg_sq_pos hρa0 hρa1 lam k).ne')
  let C : ℝ := (min 1 (Real.exp lam))⁻¹ * (Real.exp |lam| + 1)
  have hbound : Integrable fun k : ℝ ↦ (Real.pi)⁻¹ * (C * (ρa * Real.exp (-k ^ 2))) := by
    have h0 : Integrable fun k : ℝ ↦ Real.exp (-1 * k ^ 2) := integrable_exp_neg_mul_sq one_pos
    simpa [neg_mul, one_mul, mul_assoc, mul_left_comm, mul_comm] using
      h0.const_mul ((Real.pi)⁻¹ * C * ρa)
  refine hbound.mono' hcont.aestronglyMeasurable (.of_forall fun k ↦ ?_)
  have hk0 : 0 ≤ ρa * Real.exp (-k ^ 2) := by positivity
  have hk1 : ρa * Real.exp (-k ^ 2) ≤ 1 := by
    have h1 : Real.exp (-k ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg k])
    nlinarith
  have h_log := abs_log_one_add_mul_le (lam := lam) hk0 hk1
  rw [show 1 + (Real.exp lam - 1) * (ρa * Real.exp (-k ^ 2)) =
      1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2) by ring] at h_log
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  exact mul_le_mul_of_nonneg_left h_log (inv_pos.mpr Real.pi_pos).le

/-- Low-density limit of `ssepInfLineScaledCGF`: as $\rho_a \to 0^+$,
$\rho_a^{-1} \mu_{\mathrm{SSEP}}(\rho_a, \lambda) \to (e^\lambda - 1) / \sqrt{\pi}$. -/
theorem tendsto_inv_mul_ssepInfLineScaledCGF (lam : ℝ) :
    Tendsto (fun ρa : ℝ ↦ ρa⁻¹ * ssepInfLineScaledCGF ρa lam) (𝓝[>] 0)
      (𝓝 ((Real.exp lam - 1) / Real.sqrt Real.pi)) := by
  have h_eq : ∀ᶠ ρa : ℝ in 𝓝[>] (0 : ℝ),
      ρa⁻¹ * ssepInfLineScaledCGF ρa lam =
        ∫ k : ℝ, (Real.pi)⁻¹ *
          (ρa⁻¹ * Real.log (1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2))) := by
    filter_upwards [self_mem_nhdsWithin] with ρa _
    rw [ssepInfLineScaledCGF_apply, ← integral_const_mul]; congr 1; ext k; ring
  let C : ℝ := (min 1 (Real.exp lam))⁻¹ * (Real.exp |lam| + 1)
  have hlim_rhs : Tendsto (fun ρa : ℝ ↦
      ∫ k : ℝ, (Real.pi)⁻¹ *
        (ρa⁻¹ * Real.log (1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2))))
      (𝓝[>] 0) (𝓝 (∫ k : ℝ, (Real.pi)⁻¹ * ((Real.exp lam - 1) * Real.exp (-k ^ 2)))) := by
    let bound : ℝ → ℝ := fun k ↦ (Real.pi)⁻¹ * C * Real.exp (-k ^ 2)
    have hbound_int : Integrable bound := by
      have h0 : Integrable fun k : ℝ ↦ Real.exp (-1 * k ^ 2) := integrable_exp_neg_mul_sq one_pos
      simpa [bound, neg_mul, one_mul, mul_assoc] using h0.const_mul ((Real.pi)⁻¹ * C)
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρa _
      have hm : Measurable fun k : ℝ ↦ (Real.pi)⁻¹ *
          (ρa⁻¹ * Real.log (1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2))) := by fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρa hρa
      refine .of_forall fun k ↦ ?_
      have hρa0 : 0 < ρa := hρa.1
      have hk0 : 0 ≤ ρa * Real.exp (-k ^ 2) := by positivity
      have hk1 : ρa * Real.exp (-k ^ 2) ≤ 1 := by
        have hex1 : Real.exp (-k ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg k])
        nlinarith [hρa.2]
      have h_log := abs_log_one_add_mul_le (lam := lam) hk0 hk1
      rw [show 1 + (Real.exp lam - 1) * (ρa * Real.exp (-k ^ 2)) =
          1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2) by ring] at h_log
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos),
        abs_of_pos (inv_pos.mpr hρa0)]
      dsimp [bound]
      calc (Real.pi)⁻¹ * (ρa⁻¹ * |Real.log (1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2))|)
          ≤ (Real.pi)⁻¹ * (ρa⁻¹ * (C * (ρa * Real.exp (-k ^ 2)))) := by gcongr
        _ = (Real.pi)⁻¹ * C * Real.exp (-k ^ 2) := by field_simp [hρa0.ne']
    · filter_upwards with k
      have hlin : HasDerivAt (fun ρa : ℝ ↦ 1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2))
          ((Real.exp lam - 1) * Real.exp (-k ^ 2)) 0 := by
        have h0 : HasDerivAt (fun ρa : ℝ ↦ 1 + ρa * ((Real.exp lam - 1) * Real.exp (-k ^ 2)))
            (1 * ((Real.exp lam - 1) * Real.exp (-k ^ 2))) 0 :=
          ((hasDerivAt_id 0).mul_const ((Real.exp lam - 1) * Real.exp (-k ^ 2))).const_add 1
        exact (h0.congr_of_eventuallyEq (.of_forall fun ρa ↦ by dsimp; ring)).congr_deriv
          (one_mul _)
      have hderiv : HasDerivAt (fun ρa : ℝ ↦
          Real.log (1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2)))
          ((Real.exp lam - 1) * Real.exp (-k ^ 2)) 0 := by simpa using hlin.log (by norm_num)
      have hslope : Tendsto (fun ρa : ℝ ↦
          ρa⁻¹ * Real.log (1 + ρa * (Real.exp lam - 1) * Real.exp (-k ^ 2)))
          (𝓝[>] 0) (𝓝 ((Real.exp lam - 1) * Real.exp (-k ^ 2))) := by
        simpa [smul_eq_mul, zero_add] using hderiv.tendsto_slope_zero_right
      exact hslope.const_mul (Real.pi)⁻¹
  have h_val : ∫ k : ℝ, (Real.pi)⁻¹ * ((Real.exp lam - 1) * Real.exp (-k ^ 2)) =
      (Real.exp lam - 1) / Real.sqrt Real.pi := by
    have hgauss : ∫ k : ℝ, Real.exp (-k ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [show (fun k : ℝ ↦ (Real.pi)⁻¹ * ((Real.exp lam - 1) * Real.exp (-k ^ 2))) =
        fun k ↦ ((Real.pi)⁻¹ * (Real.exp lam - 1)) * Real.exp (-k ^ 2) by ext k; ring,
      integral_const_mul, hgauss]
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [Real.pi_pos.ne']; rw [hsq]; ring
  rw [h_val] at hlim_rhs; exact hlim_rhs.congr' (h_eq.mono fun _ h ↦ h.symm)

/-- Low-density reduction of `ssepInfLineScaledCGF` to `annealedScaledCGF`: as $\rho_a \to 0^+$,
$\rho_a^{-1} \bigl(\mu_{\mathrm{SSEP}}(\rho_a, \lambda) -
\mu_{\mathrm{annealed}}(\rho_a, \lambda)\bigr) \to 0$. -/
theorem tendsto_inv_mul_ssepInfLineScaledCGF_sub_annealedScaledCGF (lam : ℝ) :
    Tendsto (fun ρa : ℝ ↦ ρa⁻¹ * (ssepInfLineScaledCGF ρa lam - annealedScaledCGF ρa lam))
      (𝓝[>] 0) (𝓝 0) := by
  have h_eq : ∀ᶠ ρa : ℝ in 𝓝[>] (0 : ℝ),
      ρa⁻¹ * (ssepInfLineScaledCGF ρa lam - annealedScaledCGF ρa lam) =
        ρa⁻¹ * ssepInfLineScaledCGF ρa lam - (Real.exp lam - 1) / Real.sqrt Real.pi := by
    filter_upwards [self_mem_nhdsWithin] with ρa hρa
    have hne : ρa ≠ 0 := (Set.mem_Ioi.mp hρa).ne'
    rw [annealedScaledCGF_eq]
    field_simp [hne]
  simpa [sub_self] using ((tendsto_inv_mul_ssepInfLineScaledCGF lam).sub_const
    ((Real.exp lam - 1) / Real.sqrt Real.pi)).congr' (h_eq.mono fun _ h ↦ h.symm)

end

end Papers.arxiv_2505_15618
