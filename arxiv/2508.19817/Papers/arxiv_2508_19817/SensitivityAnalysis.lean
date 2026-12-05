module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. O. Tijani, I. Ghosh, S. D. Oloniiju, H.
   O. Fatoyinbo, "Disrupting the scammer lifecycle: A dynamically-consistent numerical analysis
   of a compartment model for scam-victim dynamics", arXiv:2508.19817,
   https://arxiv.org/abs/2508.19817. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19817.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Sensitivity Indices of $\mathcal{R}_0$ and Accumulated Prevalence Integrals

This module formalizes Section 4.3 of Tijani, Ghosh, Oloniiju, and Fatoyinbo (`arXiv:2508.19817`):

1. **Normalized local sensitivity indices of $\mathcal{R}_0$ (Section 4.3.1, Eqs. (4.35)–(4.36),
   Table 3; note that `\setcounter{equation}{0}` is commented out in `scammain.tex`)**: for a
   differentiable scalar observable $f : \mathbb{R} \to \mathbb{R}$, the normalized local
   sensitivity index is $S_p = \frac{\partial \mathcal{R}_0}{\partial p} \cdot
   \frac{p}{\mathcal{R}_0}$. We compute the exact partial derivatives of `basicReproNum` with
   respect to each parameter $\beta, \psi, \gamma, \mu, \lambda, \delta$, prove the six closed-form
   sensitivity formulas
   $$
   S_\beta = 1, \quad S_\psi = \frac{\gamma}{\gamma + \psi}, \quad
   S_\gamma = -\frac{\gamma}{\gamma + \psi}, \quad
   S_\mu = -\frac{\mu}{\mu + \lambda - \delta}, \quad
   S_\lambda = -\frac{\lambda}{\mu + \lambda - \delta}, \quad
   S_\delta = \frac{\delta}{\mu + \lambda - \delta},
   $$
   prove the structural conservation identities $S_\psi + S_\gamma = 0$ and
   $S_\mu + S_\lambda + S_\delta = -1$, establish sign and ordering bounds when
   $\mu + \lambda > \delta$, and verify the numerical evaluations at `nominalParams` from Table 3.
2. **Accumulated victim and active-scammer integrals (Section 4.3.2, Eq. (4.37))**:
   $A_s^\dagger(T) = \int_0^T A_s(t)\, dt$ and $V^\dagger(T) = \int_0^T V(t)\, dt$, together with
   non-negativity and exact cumulative balance identities along solutions of system (2.1).

## Main declarations

- `Papers.arxiv_2508_19817.normalizedSensitivity`: normalized local elasticity
  $\mathrm{deriv}\ f\ x \cdot (x / f\ x)$.
- `Papers.arxiv_2508_19817.sensBeta`, `Papers.arxiv_2508_19817.sensPsi`,
  `Papers.arxiv_2508_19817.sensGamma`, `Papers.arxiv_2508_19817.sensMu`,
  `Papers.arxiv_2508_19817.sensLambda`, `Papers.arxiv_2508_19817.sensDelta`: closed-form
  normalized sensitivity indices of $\mathcal{R}_0$.
- `Papers.arxiv_2508_19817.normalizedSensitivity_basicReproNum_beta` (and `_psi`, `_gamma`,
  `_mu`, `_lambda`, `_delta`): exact derivative proofs of Eq. (4.36).
- `Papers.arxiv_2508_19817.sensPsi_add_sensGamma`,
  `Papers.arxiv_2508_19817.sensMu_add_sensLambda_add_sensDelta`: conservation identities.
- `Papers.arxiv_2508_19817.accumulatedActiveScammers`,
  `Papers.arxiv_2508_19817.accumulatedVictims`,
  `Papers.arxiv_2508_19817.removedScammer_sub_eq_lam_mul_accumulatedActiveScammers`.

## Source correspondence

- `scammain.tex` (`arXiv:2508.19817`):
  - Section 4.3.1, Eqs. (4.35)–(4.36), Table 3 (`\label{tab:sensitivityindex}`, lines 684–710;
    the prose on line 692 prints `$-\gamma/(\gamma+\mu)$` as a typographical slip for Eq. (4.36)'s
    `$-\gamma/(\gamma+\psi)$`).
  - Section 4.3.2, Eq. (4.37) (lines 716–718).
-/

public section

namespace Papers.arxiv_2508_19817

open Set MeasureTheory intervalIntegral

/-- Normalized local sensitivity (elasticity) index $S_p = f'(p) \cdot \frac{p}{f(p)}$ of a
scalar function $f : \mathbb{R} \to \mathbb{R}$ at $p$. -/
noncomputable def normalizedSensitivity (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  deriv f p * (p / f p)

/-- Definition lemma for `normalizedSensitivity`. -/
theorem normalizedSensitivity_def (f : ℝ → ℝ) (p : ℝ) :
    normalizedSensitivity f p = deriv f p * (p / f p) := by rfl

/-- Closed-form normalized sensitivity index $S_\beta = 1$ of $\mathcal{R}_0$ with respect to
$\beta$. -/
def sensBeta : ℝ := 1

/-- Closed-form normalized sensitivity index $S_\psi = \frac{\gamma}{\gamma + \psi}$ of
$\mathcal{R}_0$ with respect to $\psi$. -/
noncomputable def sensPsi (p : Params) : ℝ :=
  p.γ / (p.γ + p.ψ)

/-- Closed-form normalized sensitivity index $S_\gamma = -\frac{\gamma}{\gamma + \psi}$ of
$\mathcal{R}_0$ with respect to $\gamma$. -/
noncomputable def sensGamma (p : Params) : ℝ :=
  -p.γ / (p.γ + p.ψ)

/-- Closed-form normalized sensitivity index $S_\mu = -\frac{\mu}{\mu + \lambda - \delta}$ of
$\mathcal{R}_0$ with respect to $\mu$. -/
noncomputable def sensMu (p : Params) : ℝ :=
  -p.μ / (p.μ + p.lam - p.δ)

/-- Closed-form normalized sensitivity index $S_\lambda = -\frac{\lambda}{\mu + \lambda - \delta}$
of $\mathcal{R}_0$ with respect to $\lambda$. -/
noncomputable def sensLambda (p : Params) : ℝ :=
  -p.lam / (p.μ + p.lam - p.δ)

/-- Closed-form normalized sensitivity index $S_\delta = \frac{\delta}{\mu + \lambda - \delta}$ of
$\mathcal{R}_0$ with respect to $\delta$. -/
noncomputable def sensDelta (p : Params) : ℝ :=
  p.δ / (p.μ + p.lam - p.δ)

theorem sensBeta_def : sensBeta = 1 := by rfl
theorem sensPsi_def (p : Params) : sensPsi p = p.γ / (p.γ + p.ψ) := by rfl
theorem sensGamma_def (p : Params) : sensGamma p = -p.γ / (p.γ + p.ψ) := by rfl
theorem sensMu_def (p : Params) : sensMu p = -p.μ / (p.μ + p.lam - p.δ) := by rfl
theorem sensLambda_def (p : Params) : sensLambda p = -p.lam / (p.μ + p.lam - p.δ) := by rfl
theorem sensDelta_def (p : Params) : sensDelta p = p.δ / (p.μ + p.lam - p.δ) := by rfl

/-- Partial derivative of $\mathcal{R}_0$ with respect to $\beta$. -/
theorem hasDerivAt_basicReproNum_beta (p : Params) (N : ℝ) :
    HasDerivAt (fun b : ℝ ↦ (b * p.ψ * N) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ)))
      ((p.ψ * N) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ))) p.β := by
  have h1 : HasDerivAt (fun b : ℝ ↦ b * p.ψ * N) (1 * p.ψ * N) p.β :=
    ((hasDerivAt_id p.β).mul_const p.ψ).mul_const N
  have h2 := h1.div_const ((p.γ + p.ψ) * (p.μ + p.lam - p.δ))
  simpa [one_mul] using h2

/-- Partial derivative of $\mathcal{R}_0$ with respect to $\psi$. -/
theorem hasDerivAt_basicReproNum_psi (p : Params) (N : ℝ) (hγψ : p.γ + p.ψ ≠ 0)
    (hden : p.μ + p.lam - p.δ ≠ 0) :
    HasDerivAt (fun q : ℝ ↦ (p.β * q * N) / ((p.γ + q) * (p.μ + p.lam - p.δ)))
      ((p.β * p.γ * N) / ((p.γ + p.ψ) ^ 2 * (p.μ + p.lam - p.δ))) p.ψ := by
  have hnum : HasDerivAt (fun q : ℝ ↦ p.β * q * N) (p.β * 1 * N) p.ψ :=
    (((hasDerivAt_id p.ψ).const_mul p.β).mul_const N)
  have hden_deriv : HasDerivAt (fun q : ℝ ↦ (p.γ + q) * (p.μ + p.lam - p.δ))
      (1 * (p.μ + p.lam - p.δ)) p.ψ :=
    (((hasDerivAt_id p.ψ).const_add p.γ).mul_const (p.μ + p.lam - p.δ))
  have hden_ne : (p.γ + p.ψ) * (p.μ + p.lam - p.δ) ≠ 0 := mul_ne_zero hγψ hden
  have hq := hnum.div hden_deriv hden_ne
  convert hq using 1
  field_simp [hγψ, hden]
  ring

/-- Partial derivative of $\mathcal{R}_0$ with respect to $\gamma$. -/
theorem hasDerivAt_basicReproNum_gamma (p : Params) (N : ℝ) (hγψ : p.γ + p.ψ ≠ 0)
    (hden : p.μ + p.lam - p.δ ≠ 0) :
    HasDerivAt (fun g : ℝ ↦ (p.β * p.ψ * N) / ((g + p.ψ) * (p.μ + p.lam - p.δ)))
      (-(p.β * p.ψ * N) / ((p.γ + p.ψ) ^ 2 * (p.μ + p.lam - p.δ))) p.γ := by
  have hden_deriv : HasDerivAt (fun g : ℝ ↦ (g + p.ψ) * (p.μ + p.lam - p.δ))
      (1 * (p.μ + p.lam - p.δ)) p.γ :=
    (((hasDerivAt_id p.γ).add_const p.ψ).mul_const (p.μ + p.lam - p.δ))
  have hden_ne : (p.γ + p.ψ) * (p.μ + p.lam - p.δ) ≠ 0 := mul_ne_zero hγψ hden
  have hq := (hasDerivAt_const p.γ (p.β * p.ψ * N)).div hden_deriv hden_ne
  convert hq using 1
  field_simp [hγψ, hden]
  ring

/-- Partial derivative of $\mathcal{R}_0$ with respect to $\mu$. -/
theorem hasDerivAt_basicReproNum_mu (p : Params) (N : ℝ) (hγψ : p.γ + p.ψ ≠ 0)
    (hden : p.μ + p.lam - p.δ ≠ 0) :
    HasDerivAt (fun m : ℝ ↦ (p.β * p.ψ * N) / ((p.γ + p.ψ) * (m + p.lam - p.δ)))
      (-(p.β * p.ψ * N) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ) ^ 2)) p.μ := by
  have hden_deriv : HasDerivAt (fun m : ℝ ↦ (p.γ + p.ψ) * (m + p.lam - p.δ))
      ((p.γ + p.ψ) * 1) p.μ :=
    ((((hasDerivAt_id p.μ).add_const p.lam).sub_const p.δ).const_mul (p.γ + p.ψ))
  have hden_ne : (p.γ + p.ψ) * (p.μ + p.lam - p.δ) ≠ 0 := mul_ne_zero hγψ hden
  have hq := (hasDerivAt_const p.μ (p.β * p.ψ * N)).div hden_deriv hden_ne
  convert hq using 1
  field_simp [hγψ, hden]
  ring

/-- Partial derivative of $\mathcal{R}_0$ with respect to $\lambda$. -/
theorem hasDerivAt_basicReproNum_lambda (p : Params) (N : ℝ) (hγψ : p.γ + p.ψ ≠ 0)
    (hden : p.μ + p.lam - p.δ ≠ 0) :
    HasDerivAt (fun l : ℝ ↦ (p.β * p.ψ * N) / ((p.γ + p.ψ) * (p.μ + l - p.δ)))
      (-(p.β * p.ψ * N) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ) ^ 2)) p.lam := by
  have hden_deriv : HasDerivAt (fun l : ℝ ↦ (p.γ + p.ψ) * (p.μ + l - p.δ))
      ((p.γ + p.ψ) * 1) p.lam :=
    ((((hasDerivAt_id p.lam).const_add p.μ).sub_const p.δ).const_mul (p.γ + p.ψ))
  have hden_ne : (p.γ + p.ψ) * (p.μ + p.lam - p.δ) ≠ 0 := mul_ne_zero hγψ hden
  have hq := (hasDerivAt_const p.lam (p.β * p.ψ * N)).div hden_deriv hden_ne
  convert hq using 1
  field_simp [hγψ, hden]
  ring

/-- Partial derivative of $\mathcal{R}_0$ with respect to $\delta$. -/
theorem hasDerivAt_basicReproNum_delta (p : Params) (N : ℝ) (hγψ : p.γ + p.ψ ≠ 0)
    (hden : p.μ + p.lam - p.δ ≠ 0) :
    HasDerivAt (fun d : ℝ ↦ (p.β * p.ψ * N) / ((p.γ + p.ψ) * (p.μ + p.lam - d)))
      ((p.β * p.ψ * N) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ) ^ 2)) p.δ := by
  have hden_deriv : HasDerivAt (fun d : ℝ ↦ (p.γ + p.ψ) * (p.μ + p.lam - d))
      ((p.γ + p.ψ) * (-1)) p.δ :=
    (((hasDerivAt_id p.δ).const_sub (p.μ + p.lam)).const_mul (p.γ + p.ψ))
  have hden_ne : (p.γ + p.ψ) * (p.μ + p.lam - p.δ) ≠ 0 := mul_ne_zero hγψ hden
  have hq := (hasDerivAt_const p.δ (p.β * p.ψ * N)).div hden_deriv hden_ne
  convert hq using 1
  field_simp [hγψ, hden]
  ring

/-- Normalized local sensitivity index of $\mathcal{R}_0$ with respect to $\beta$ equals
$S_\beta = 1$. -/
theorem normalizedSensitivity_basicReproNum_beta (p : Params) (N : ℝ) (hβ : p.β ≠ 0)
    (hψ : p.ψ ≠ 0) (hN : N ≠ 0) (hγψ : p.γ + p.ψ ≠ 0) (hden : p.μ + p.lam - p.δ ≠ 0) :
    normalizedSensitivity
      (fun b : ℝ ↦ (b * p.ψ * N) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ))) p.β = sensBeta := by
  rw [normalizedSensitivity_def, (hasDerivAt_basicReproNum_beta p N).deriv, sensBeta_def]
  field_simp [hβ, hψ, hN, hγψ, hden]

/-- Normalized local sensitivity index of $\mathcal{R}_0$ with respect to $\psi$ equals
$S_\psi = \frac{\gamma}{\gamma + \psi}$. -/
theorem normalizedSensitivity_basicReproNum_psi (p : Params) (N : ℝ) (hβ : p.β ≠ 0)
    (hψ : p.ψ ≠ 0) (hN : N ≠ 0) (hγψ : p.γ + p.ψ ≠ 0) (hden : p.μ + p.lam - p.δ ≠ 0) :
    normalizedSensitivity
      (fun q : ℝ ↦ (p.β * q * N) / ((p.γ + q) * (p.μ + p.lam - p.δ))) p.ψ = sensPsi p := by
  rw [normalizedSensitivity_def, (hasDerivAt_basicReproNum_psi p N hγψ hden).deriv, sensPsi_def]
  field_simp [hβ, hψ, hN, hγψ, hden]

/-- Normalized local sensitivity index of $\mathcal{R}_0$ with respect to $\gamma$ equals
$S_\gamma = -\frac{\gamma}{\gamma + \psi}$. -/
theorem normalizedSensitivity_basicReproNum_gamma (p : Params) (N : ℝ) (hβ : p.β ≠ 0)
    (hψ : p.ψ ≠ 0) (hN : N ≠ 0) (hγψ : p.γ + p.ψ ≠ 0) (hden : p.μ + p.lam - p.δ ≠ 0) :
    normalizedSensitivity
      (fun g : ℝ ↦ (p.β * p.ψ * N) / ((g + p.ψ) * (p.μ + p.lam - p.δ))) p.γ = sensGamma p := by
  rw [normalizedSensitivity_def, (hasDerivAt_basicReproNum_gamma p N hγψ hden).deriv, sensGamma_def]
  field_simp [hβ, hψ, hN, hγψ, hden]

/-- Normalized local sensitivity index of $\mathcal{R}_0$ with respect to $\mu$ equals
$S_\mu = -\frac{\mu}{\mu + \lambda - \delta}$. -/
theorem normalizedSensitivity_basicReproNum_mu (p : Params) (N : ℝ) (hβ : p.β ≠ 0)
    (hψ : p.ψ ≠ 0) (hN : N ≠ 0) (hγψ : p.γ + p.ψ ≠ 0) (hden : p.μ + p.lam - p.δ ≠ 0) :
    normalizedSensitivity
      (fun m : ℝ ↦ (p.β * p.ψ * N) / ((p.γ + p.ψ) * (m + p.lam - p.δ))) p.μ = sensMu p := by
  rw [normalizedSensitivity_def, (hasDerivAt_basicReproNum_mu p N hγψ hden).deriv, sensMu_def]
  field_simp [hβ, hψ, hN, hγψ, hden]

/-- Normalized local sensitivity index of $\mathcal{R}_0$ with respect to $\lambda$ equals
$S_\lambda = -\frac{\lambda}{\mu + \lambda - \delta}$. -/
theorem normalizedSensitivity_basicReproNum_lambda (p : Params) (N : ℝ) (hβ : p.β ≠ 0)
    (hψ : p.ψ ≠ 0) (hN : N ≠ 0) (hγψ : p.γ + p.ψ ≠ 0) (hden : p.μ + p.lam - p.δ ≠ 0) :
    normalizedSensitivity
      (fun l : ℝ ↦ (p.β * p.ψ * N) / ((p.γ + p.ψ) * (p.μ + l - p.δ))) p.lam = sensLambda p := by
  rw [normalizedSensitivity_def, (hasDerivAt_basicReproNum_lambda p N hγψ hden).deriv,
    sensLambda_def]
  field_simp [hβ, hψ, hN, hγψ, hden]

/-- Normalized local sensitivity index of $\mathcal{R}_0$ with respect to $\delta$ equals
$S_\delta = \frac{\delta}{\mu + \lambda - \delta}$. -/
theorem normalizedSensitivity_basicReproNum_delta (p : Params) (N : ℝ) (hβ : p.β ≠ 0)
    (hψ : p.ψ ≠ 0) (hN : N ≠ 0) (hγψ : p.γ + p.ψ ≠ 0) (hden : p.μ + p.lam - p.δ ≠ 0) :
    normalizedSensitivity
      (fun d : ℝ ↦ (p.β * p.ψ * N) / ((p.γ + p.ψ) * (p.μ + p.lam - d))) p.δ = sensDelta p := by
  rw [normalizedSensitivity_def, (hasDerivAt_basicReproNum_delta p N hγψ hden).deriv, sensDelta_def]
  field_simp [hβ, hψ, hN, hγψ, hden]

/-- Complementary conservation identity $S_\psi + S_\gamma = 0$. -/
theorem sensPsi_add_sensGamma (p : Params) : sensPsi p + sensGamma p = 0 := by
  rw [sensPsi_def, sensGamma_def]
  ring

/-- Scammer-turnover elasticity balance $S_\mu + S_\lambda + S_\delta = -1$ whenever
$\mu + \lambda - \delta \ne 0$. -/
theorem sensMu_add_sensLambda_add_sensDelta (p : Params) (hden : p.μ + p.lam - p.δ ≠ 0) :
    sensMu p + sensLambda p + sensDelta p = -1 := by
  rw [sensMu_def, sensLambda_def, sensDelta_def]
  field_simp [hden]
  ring

/-- Sign and interval bounds on the six sensitivity indices when parameters are strictly positive
and $\mu + \lambda > \delta$. -/
theorem sensitivity_signs_of_pos (p : Params) (hγ : 0 < p.γ) (hψ : 0 < p.ψ)
    (hδ : 0 < p.δ) (hμ : 0 < p.μ) (hlam : 0 < p.lam) (hsub : p.δ < p.μ + p.lam) :
    0 < sensPsi p ∧ sensPsi p < 1 ∧
      -1 < sensGamma p ∧ sensGamma p < 0 ∧
      sensMu p < 0 ∧ sensLambda p < 0 ∧ 0 < sensDelta p := by
  have hγψ : 0 < p.γ + p.ψ := by linarith
  have hden : 0 < p.μ + p.lam - p.δ := by linarith
  rw [sensPsi_def, sensGamma_def, sensMu_def, sensLambda_def, sensDelta_def]
  refine ⟨div_pos hγ hγψ, (div_lt_one hγψ).mpr (by linarith), ?_, ?_, ?_, ?_, div_pos hδ hden⟩
  · rw [neg_div, neg_lt_neg_iff]
    exact (div_lt_one hγψ).mpr (by linarith)
  · rw [neg_div, Left.neg_neg_iff]
    exact div_pos hγ hγψ
  · rw [neg_div, Left.neg_neg_iff]
    exact div_pos hμ hden
  · rw [neg_div, Left.neg_neg_iff]
    exact div_pos hlam hden

/-- Numerical verification of the nominal local sensitivity indices from Table 3. -/
theorem nominalParams_sensitivity_bounds :
    4.0266 < sensDelta nominalParams ∧ sensDelta nominalParams < 4.0268 ∧
      -2.5587 < sensMu nominalParams ∧ sensMu nominalParams < -2.5585 ∧
      -2.4682 < sensLambda nominalParams ∧ sensLambda nominalParams < -2.4680 ∧
      0.9999 < sensPsi nominalParams ∧ sensPsi nominalParams < 1 ∧
      -1 < sensGamma nominalParams ∧ sensGamma nominalParams < -0.9999 := by
  rw [sensDelta_def, sensMu_def, sensLambda_def, sensPsi_def, sensGamma_def]
  simp only [nominalParams_δ, nominalParams_μ, nominalParams_lam, nominalParams_γ,
    nominalParams_ψ]
  norm_num

/-- Time-accumulated active-scammer prevalence $A_s^\dagger(T) = \int_0^T A_s(t)\, dt$. -/
noncomputable def accumulatedActiveScammers (x : ℝ → Fin 5 → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, x t 3

/-- Time-accumulated victim prevalence $V^\dagger(T) = \int_0^T V(t)\, dt$. -/
noncomputable def accumulatedVictims (x : ℝ → Fin 5 → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, x t 1

theorem accumulatedActiveScammers_def (x : ℝ → Fin 5 → ℝ) (T : ℝ) :
    accumulatedActiveScammers x T = ∫ t in (0 : ℝ)..T, x t 3 := by rfl

theorem accumulatedVictims_def (x : ℝ → Fin 5 → ℝ) (T : ℝ) :
    accumulatedVictims x T = ∫ t in (0 : ℝ)..T, x t 1 := by rfl

/-- Non-negativity of the accumulated active-scammer prevalence $A_s^\dagger(T) \ge 0$ for any
non-negative trajectory on $[0, T]$. -/
theorem accumulatedActiveScammers_nonneg {x : ℝ → Fin 5 → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ x t 3) :
    0 ≤ accumulatedActiveScammers x T := by
  rw [accumulatedActiveScammers_def]
  exact integral_nonneg hT hnonneg

/-- Non-negativity of the accumulated victim prevalence $V^\dagger(T) \ge 0$ for any non-negative
trajectory on $[0, T]$. -/
theorem accumulatedVictims_nonneg {x : ℝ → Fin 5 → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ x t 1) :
    0 ≤ accumulatedVictims x T := by
  rw [accumulatedVictims_def]
  exact integral_nonneg hT hnonneg

/-- Exact cumulative scammer-removal identity $R_s(T) - R_s(0) = \lambda A_s^\dagger(T)$ along any
solution on $[0, T]$. -/
theorem removedScammer_sub_eq_lam_mul_accumulatedActiveScammers {p : Params}
    {x : ℝ → Fin 5 → ℝ} (hx : IsSolution p x) {T : ℝ} (hT : 0 ≤ T) :
    x T 4 - x 0 4 = p.lam * accumulatedActiveScammers x T := by
  rw [accumulatedActiveScammers_def]
  have hcont : ContinuousOn (fun t ↦ x t 3) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact ((continuousOn_pi.mp hx.continuousOn) 3).mono Icc_subset_Ici_self
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (fun s ↦ x s 4) (p.lam * x t 3) t := by
    intro t ht
    simpa [rhs_apply_four] using hx.hasDerivAt_coord_of_pos ht.1 4
  have hcont4 : ContinuousOn (fun t ↦ x t 4) (Icc 0 T) :=
    ((continuousOn_pi.mp hx.continuousOn) 4).mono Icc_subset_Ici_self
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hT hcont4 hderiv
    (hcont.const_mul p.lam).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, hftc]

end Papers.arxiv_2508_19817
