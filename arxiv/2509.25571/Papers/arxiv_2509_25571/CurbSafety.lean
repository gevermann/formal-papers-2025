module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstić, Kwang Hak Kim, and
   Velimir Todorovski, "Half-Global Deadbeat Parking for Dubins Vehicle", arXiv:2509.25571 (v1),
   https://arxiv.org/abs/2509.25571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_25571.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonovershooting Curb-Safe Deadbeat Parking for the Dubins Vehicle

Formalization of Section IV-C of `arXiv:2509.25571v1` ("Parking without curb violation"),
establishing half-global finite-time deadbeat parking of the constant-speed polar Dubins vehicle
without half-plane curb violation ($\delta(t) \in (0, \pi) \subseteq [0, \pi)$ and $y(t) \le 0$):

1. **Nonovershooting controller, rate constants, and horizon**: `nonovB`, `nonovZeta`,
   `nonovBarOmega`, `nonovOmega`, explicit $\rho_0$-dependent decay rates `nonovBeta1 ≥ nonovBeta2 >
   0`, prefactors `nonovN2 ≥ nonovN1 > 0`, and horizon `nonovHorizon`.
2. **Positivity, curb safety, and closed-loop estimates**: zero-integral positivity of $\zeta(t) =
   \tan\gamma(t) + (c_1 / \rho(t)) \sin\delta(t)$, positivity of $\tan(\delta(t)/2)$ via
   `traj_ge_exp_inv_of_deriv_ge`, composite Lyapunov decay of $V(t) = \tan^2(\delta(t)/2) +
   \zeta(t)^2 / (4 c_1 c_2)$ via Young's inequality and `traj_le_exp_inv_of_deriv_le`, and a-priori
   estimates `dubins_nonovershoot_apriori`.
3. **Maximal parking, design corollary, witness, and decay-rate sharpness**:
   `dubins_nonovershoot_design`, `dubins_nonovershoot` (constructed via
   `exists_maximal_closedLoopPolarSol` on $I_\delta = (-\pi, \pi)$), concrete intended-domain
   witness `dubins_nonovershoot_witness`, and refutation of $\rho_0$-independent decay rates
   `not_exists_rho0_indep_beta_nonov`.

## Main declarations

* `nonovB`, `nonovB_def`, `nonovB_zero_zero`, `nonovB_nonneg`, `nonovB_sq`
* `nonovZeta`, `nonovZeta_def`, `nonovBarOmega`, `nonovBarOmega_def`, `nonovOmega`, `nonovOmega_def`
* `nonovBeta1`, `nonovBeta1_def`, `nonovBeta2`, `nonovBeta2_def`, `nonovBeta2_pos`,
  `nonovBeta2_le_nonovBeta1`
* `nonovN1`, `nonovN1_def`, `nonovN1_pos`, `nonovN2`, `nonovN2_def`, `nonovN1_le_nonovN2`
* `nonovHorizon`, `nonovHorizon_def`, `nonovHorizon_pos`
* `dubins_nonovershoot_apriori`, `dubins_nonovershoot_design`, `dubins_nonovershoot`,
  `dubins_nonovershoot_witness`, `not_exists_rho0_indep_beta_nonov`, `not_exists_uniform_c1_nonov`,
  `exists_curb_violation_of_fixed_c1`

## Source correspondence

* Section IV-C, `\eqref{eq-third-controller1}`, `\eqref{eq-nonovershoot2}`
  (`\eqref{eq-nonovershoot_omegabar2}`, `\eqref{eq-nonovershoot_zeta2}`): `nonovZeta`,
  `nonovBarOmega`, `nonovOmega`, `nonovB`.
* Gain condition `\eqref{eq:nonov2_c1}`, linear distance bound `\eqref{eq:nonov_rho_bound2}`,
  angular decay bound `\eqref{eq:nonov_deltan_bound2}`, steering decay bound
  `\eqref{eq:nonov_omega_bound2}`, horizon $t_1$, curb safety $\delta(t) \in [0, \pi)$, and lower
  half-plane invariance $y(t) \le 0$: `dubins_nonovershoot_apriori`, `dubins_nonovershoot_design`,
  `dubins_nonovershoot`, `dubins_nonovershoot_witness`, `not_exists_rho0_indep_beta_nonov`,
  `not_exists_uniform_c1_nonov`, `exists_curb_violation_of_fixed_c1`.

## Formalization Notes

* In Section IV-C, the gain condition `\eqref{eq:nonov2_c1}`, $c_1 > \max\{0,
  -\rho_0 \tan\gamma_0 / \sin\delta_0\}$, references the initial state $(\rho_0, \delta_0,
  \gamma_0)$ whereas `\label{thm:nonov2}` introduces $c_1$ before quantifying over $\rho_0 > 0$,
  $\delta_0 \in (0, \pi)$, and $\gamma_0 \in (-\pi / 2, \pi / 2)$. `not_exists_uniform_c1_nonov`
  proves that even for fixed $\rho_0 > 0$ no constant $c_1 \in \mathbb{R}$ satisfies
  `\eqref{eq:nonov2_c1}` uniformly across $(\delta_0, \gamma_0) \in (0, \pi) \times (-\pi / 2, \pi /
  2)$, and `exists_curb_violation_of_fixed_c1` constructs for every fixed $c_1, c_2 \in \mathbb{R}$,
  $v > 0$, and $\rho_0 > 0$ initial angles $(\delta_0, \gamma_0)$ whose closed-loop trajectory
  crosses into $\delta(t) \in (-\pi, 0)$ and $y(t) > 0$ at an interior active-ODE time $t \in (0,
  T)$ with $t < \rho_0 / v \le t_1$. Accordingly, `dubins_nonovershoot` fixes $(c_1, c_2, \rho_0)$
  and restricts $(\delta_0, \gamma_0)$ to initial states satisfying `\eqref{eq:nonov2_c1}`, while
  `dubins_nonovershoot_design` states the design order in which $c_1$ is chosen after $(\rho_0,
  \delta_0, \gamma_0)$.
* As in `\label{thm:Dubins-FT-stabilize2}`, the normalized exponential decay rates $\beta_1 \ge
  \beta_2 > 0$ in `\eqref{eq:nonov_deltan_bound2}` and `\eqref{eq:nonov_omega_bound2}` necessarily
  scale as $1 / \rho_0$ rather than remaining independent of $\rho_0 > 0$. Both
  `dubins_nonovershoot` and `dubins_nonovershoot_design` place $\rho_0$ before $\beta_1, \beta_2$
  (witnessed explicitly by `nonovBeta1` and `nonovBeta2`), and `not_exists_rho0_indep_beta_nonov`
  proves that no $\rho_0$-independent $\beta_1 \ge \beta_2 > 0$ can satisfy
  `\eqref{eq:nonov_deltan_bound2}` across all $\rho_0 > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2509_25571

open Filter Function Metric Set Topology ODE

/-! ## 1. Nonovershooting Controller, Constants, and Horizon -/

section CurbController

/-- Angular norm $B(\delta, \gamma) = \sqrt{\tan^2(\delta / 2) + \tan^2\gamma}$ for the
nonovershooting curb-safe Dubins controller. -/
noncomputable def nonovB (δ γ : ℝ) : ℝ :=
  Real.sqrt (Real.tan (δ / 2) ^ 2 + Real.tan γ ^ 2)

/-- Defining equality for `Papers.arxiv_2509_25571.nonovB`. -/
theorem nonovB_def (δ γ : ℝ) :
    nonovB δ γ = Real.sqrt (Real.tan (δ / 2) ^ 2 + Real.tan γ ^ 2) := rfl

@[simp, grind =]
theorem nonovB_zero_zero : nonovB 0 0 = 0 := by simp [nonovB_def]

/-- Nonnegativity of `Papers.arxiv_2509_25571.nonovB`. -/
theorem nonovB_nonneg (δ γ : ℝ) : 0 ≤ nonovB δ γ := Real.sqrt_nonneg _

/-- Squared angular norm identity $B(\delta, \gamma)^2 = \tan^2(\delta / 2) + \tan^2\gamma$. -/
theorem nonovB_sq (δ γ : ℝ) :
    nonovB δ γ ^ 2 = Real.tan (δ / 2) ^ 2 + Real.tan γ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Nonovershooting backstepping error variable $\zeta = \tan\gamma + (c_1 / \rho) \sin\delta$. -/
noncomputable def nonovZeta (c₁ ρ δ γ : ℝ) : ℝ :=
  Real.tan γ + (c₁ / ρ) * Real.sin δ

/-- Defining equality for `Papers.arxiv_2509_25571.nonovZeta`. -/
theorem nonovZeta_def (c₁ ρ δ γ : ℝ) :
    nonovZeta c₁ ρ δ γ = Real.tan γ + (c₁ / ρ) * Real.sin δ := rfl

/-- Virtual steering input
$\bar{\omega} = (1 / \rho)[c_1 (\sin\delta + \cos\delta \tan\gamma) +
c_2 (1 + \rho^2) (1 + \tan^2(\delta / 2))^2 \zeta]$ for the nonovershooting curb-safe controller. -/
noncomputable def nonovBarOmega (c₁ c₂ ρ δ γ : ℝ) : ℝ :=
  (1 / ρ) * (c₁ * (Real.sin δ + Real.cos δ * Real.tan γ) +
    c₂ * (1 + ρ ^ 2) * (1 + Real.tan (δ / 2) ^ 2) ^ 2 * nonovZeta c₁ ρ δ γ)

/-- Defining equality for `Papers.arxiv_2509_25571.nonovBarOmega`. -/
theorem nonovBarOmega_def (c₁ c₂ ρ δ γ : ℝ) :
    nonovBarOmega c₁ c₂ ρ δ γ =
      (1 / ρ) * (c₁ * (Real.sin δ + Real.cos δ * Real.tan γ) +
        c₂ * (1 + ρ ^ 2) * (1 + Real.tan (δ / 2) ^ 2) ^ 2 * nonovZeta c₁ ρ δ γ) := rfl

/-- Nonovershooting curb-safe steering control law
$\omega = (v / \rho)(\sin\gamma + \cos^3\gamma\, \bar{\omega})$. -/
noncomputable def nonovOmega (v c₁ c₂ ρ δ γ : ℝ) : ℝ :=
  (v / ρ) * (Real.sin γ + Real.cos γ ^ 3 * nonovBarOmega c₁ c₂ ρ δ γ)

/-- Defining equality for `Papers.arxiv_2509_25571.nonovOmega`. -/
theorem nonovOmega_def (v c₁ c₂ ρ δ γ : ℝ) :
    nonovOmega v c₁ c₂ ρ δ γ =
      (v / ρ) * (Real.sin γ + Real.cos γ ^ 3 * nonovBarOmega c₁ c₂ ρ δ γ) := rfl

/-- Explicit state-norm exponential rate
$\beta_1(c_1, c_2, \rho_0) = \min(c_1, 2 c_2) / (2 \rho_0)$ for the nonovershooting Dubins
controller. -/
noncomputable def nonovBeta1 (c₁ c₂ ρ₀ : ℝ) : ℝ :=
  min c₁ (2 * c₂) / (2 * ρ₀)

/-- Defining equality for `Papers.arxiv_2509_25571.nonovBeta1`. -/
theorem nonovBeta1_def (c₁ c₂ ρ₀ : ℝ) :
    nonovBeta1 c₁ c₂ ρ₀ = min c₁ (2 * c₂) / (2 * ρ₀) := rfl

/-- Explicit steering exponential rate
$\beta_2(c_1, c_2, \rho_0) = \min(c_1, 2 c_2) / (8 \rho_0)$ for the nonovershooting Dubins
controller. -/
noncomputable def nonovBeta2 (c₁ c₂ ρ₀ : ℝ) : ℝ :=
  min c₁ (2 * c₂) / (8 * ρ₀)

/-- Defining equality for `Papers.arxiv_2509_25571.nonovBeta2`. -/
theorem nonovBeta2_def (c₁ c₂ ρ₀ : ℝ) :
    nonovBeta2 c₁ c₂ ρ₀ = min c₁ (2 * c₂) / (8 * ρ₀) := rfl

/-- Positivity of `Papers.arxiv_2509_25571.nonovBeta2` for `0 < c₁`, `0 < c₂`, and `0 < ρ₀`. -/
theorem nonovBeta2_pos {c₁ c₂ ρ₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρ₀ : 0 < ρ₀) :
    0 < nonovBeta2 c₁ c₂ ρ₀ := by
  rw [nonovBeta2_def]; have hm : 0 < min c₁ (2 * c₂) := lt_min hc₁ (by linarith); positivity

/-- Ordering `nonovBeta2 c₁ c₂ ρ₀ ≤ nonovBeta1 c₁ c₂ ρ₀` for `0 < c₁`, `0 < c₂`, and `0 < ρ₀`. -/
theorem nonovBeta2_le_nonovBeta1 {c₁ c₂ ρ₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρ₀ : 0 < ρ₀) :
    nonovBeta2 c₁ c₂ ρ₀ ≤ nonovBeta1 c₁ c₂ ρ₀ := by
  rw [nonovBeta2_def, nonovBeta1_def]
  exact div_le_div_of_nonneg_left (lt_min hc₁ (by linarith)).le (by positivity) (by linarith)

/-- Explicit state-norm prefactor $N_1(c_1, c_2, \rho_0)$ for the squared angular-norm decay
bound under `Papers.arxiv_2509_25571.nonovOmega`. -/
noncomputable def nonovN1 (c₁ c₂ ρ₀ : ℝ) : ℝ :=
  (1 + 2 * c₁ / (c₂ * ρ₀ ^ 2) + 1 / (2 * c₁ * c₂)) *
    (1 + 8 * c₁ * c₂ + 64 * c₁ ^ 2 / min c₁ (2 * c₂) ^ 2) *
    Real.exp (min c₁ (2 * c₂) / ρ₀)

/-- Defining equality for `Papers.arxiv_2509_25571.nonovN1`. -/
theorem nonovN1_def (c₁ c₂ ρ₀ : ℝ) :
    nonovN1 c₁ c₂ ρ₀ =
      (1 + 2 * c₁ / (c₂ * ρ₀ ^ 2) + 1 / (2 * c₁ * c₂)) *
        (1 + 8 * c₁ * c₂ + 64 * c₁ ^ 2 / min c₁ (2 * c₂) ^ 2) *
        Real.exp (min c₁ (2 * c₂) / ρ₀) := rfl

/-- Positivity of `Papers.arxiv_2509_25571.nonovN1` for `0 < c₁`, `0 < c₂`, and `0 < ρ₀`. -/
theorem nonovN1_pos {c₁ c₂ ρ₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρ₀ : 0 < ρ₀) :
    0 < nonovN1 c₁ c₂ ρ₀ := by
  rw [nonovN1_def]; positivity

/-- Explicit steering prefactor $N_2(c_1, c_2, \rho_0) \ge N_1(c_1, c_2, \rho_0)$ for the
steering-input decay bound under `Papers.arxiv_2509_25571.nonovOmega`. -/
noncomputable def nonovN2 (c₁ c₂ ρ₀ : ℝ) : ℝ :=
  let N₁ := nonovN1 c₁ c₂ ρ₀
  let m := min c₁ (2 * c₂)
  let C₄ := 2 * max 1 (N₁ ^ 2)
  max N₁ (Real.sqrt N₁ *
    (8 / m + 128 * (3 * c₁ + c₂ * (1 + ρ₀ ^ 2) * C₄) / m ^ 2 +
      3072 * (2 * c₁ * c₂ * (1 + ρ₀ ^ 2) * C₄) / m ^ 3))

/-- Defining equality for `Papers.arxiv_2509_25571.nonovN2`. -/
theorem nonovN2_def (c₁ c₂ ρ₀ : ℝ) :
    nonovN2 c₁ c₂ ρ₀ =
      max (nonovN1 c₁ c₂ ρ₀) (Real.sqrt (nonovN1 c₁ c₂ ρ₀) *
        (8 / min c₁ (2 * c₂) +
          128 * (3 * c₁ + c₂ * (1 + ρ₀ ^ 2) * (2 * max 1 (nonovN1 c₁ c₂ ρ₀ ^ 2))) /
            min c₁ (2 * c₂) ^ 2 +
          3072 * (2 * c₁ * c₂ * (1 + ρ₀ ^ 2) * (2 * max 1 (nonovN1 c₁ c₂ ρ₀ ^ 2))) /
            min c₁ (2 * c₂) ^ 3)) := rfl

/-- Ordering `nonovN1 c₁ c₂ ρ₀ ≤ nonovN2 c₁ c₂ ρ₀`. -/
theorem nonovN1_le_nonovN2 (c₁ c₂ ρ₀ : ℝ) : nonovN1 c₁ c₂ ρ₀ ≤ nonovN2 c₁ c₂ ρ₀ :=
  le_max_left _ _

/-- Finite-time parking horizon bound
$t_1(\rho_0, \delta_0, \gamma_0, v, \beta_1, N_1) =
(\rho_0 / v) \sqrt{1 + N_1 e^{-\beta_1} B(\delta_0, \gamma_0)^2}$
for the nonovershooting Dubins controller. -/
noncomputable def nonovHorizon (ρ₀ δ₀ γ₀ v β₁ N₁ : ℝ) : ℝ :=
  (ρ₀ / v) * Real.sqrt (1 + N₁ * Real.exp (-β₁) * nonovB δ₀ γ₀ ^ 2)

/-- Defining equality for `Papers.arxiv_2509_25571.nonovHorizon`. -/
theorem nonovHorizon_def (ρ₀ δ₀ γ₀ v β₁ N₁ : ℝ) :
    nonovHorizon ρ₀ δ₀ γ₀ v β₁ N₁ =
      (ρ₀ / v) * Real.sqrt (1 + N₁ * Real.exp (-β₁) * nonovB δ₀ γ₀ ^ 2) := rfl

/-- Positivity of `Papers.arxiv_2509_25571.nonovHorizon` for `0 < ρ₀`, `0 < v`, and `0 ≤ N₁`. -/
theorem nonovHorizon_pos {ρ₀ v N₁ : ℝ} (hρ₀ : 0 < ρ₀) (hv : 0 < v) (hN₁ : 0 ≤ N₁)
    (δ₀ γ₀ β₁ : ℝ) :
    0 < nonovHorizon ρ₀ δ₀ γ₀ v β₁ N₁ := by
  rw [nonovHorizon_def]; exact mul_pos (div_pos hρ₀ hv) (Real.sqrt_pos.mpr (by positivity))

end CurbController

/-! ## 2. Trigonometric Identities, Positivity of `nonovZeta`, and Curb Safety -/

section CurbInvariance

private lemma abs_tan_half_le_nonovB (δ γ : ℝ) : |Real.tan (δ / 2)| ≤ nonovB δ γ := by
  rw [nonovB_def]; exact Real.abs_le_sqrt (by linarith [sq_nonneg (Real.tan γ)])

private lemma abs_tan_gamma_le_nonovB (δ γ : ℝ) : |Real.tan γ| ≤ nonovB δ γ := by
  rw [nonovB_def]; exact Real.abs_le_sqrt (by linarith [sq_nonneg (Real.tan (δ / 2))])

private lemma one_add_tan_half_sq_mul_sin {δ : ℝ} (hδ : δ ∈ Ioo (-Real.pi) Real.pi) :
    (1 + Real.tan (δ / 2) ^ 2) * Real.sin δ = 2 * Real.tan (δ / 2) := by
  have hcos : Real.cos (δ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ.1], by linarith [hδ.2]⟩).ne'
  have hsec : 1 + Real.tan (δ / 2) ^ 2 = 1 / Real.cos (δ / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]; exact Real.cos_sq_add_sin_sq _
  have hsin2 : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
    simpa only [show 2 * (δ / 2) = δ by ring] using Real.sin_two_mul (δ / 2)
  rw [hsec, hsin2, Real.tan_eq_sin_div_cos]; field_simp [hcos]

private lemma sin_sq_le_four_tan_half_sq {δ : ℝ} (hδ : δ ∈ Ioo (-Real.pi) Real.pi) :
    Real.sin δ ^ 2 ≤ 4 * Real.tan (δ / 2) ^ 2 := by
  have h1 : 1 ≤ (1 + Real.tan (δ / 2) ^ 2) ^ 2 := by nlinarith [sq_nonneg (Real.tan (δ / 2))]
  calc
    Real.sin δ ^ 2 ≤ (1 + Real.tan (δ / 2) ^ 2) ^ 2 * Real.sin δ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) h1
    _ = ((1 + Real.tan (δ / 2) ^ 2) * Real.sin δ) ^ 2 := by ring
    _ = 4 * Real.tan (δ / 2) ^ 2 := by rw [one_add_tan_half_sq_mul_sin hδ]; ring

private lemma abs_sin_le_two_mul_abs_tan_half {δ : ℝ} (hδ : δ ∈ Ioo (-Real.pi) Real.pi) :
    |Real.sin δ| ≤ 2 * |Real.tan (δ / 2)| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    |Real.sin δ| ^ 2 = Real.sin δ ^ 2 := sq_abs _
    _ ≤ 4 * Real.tan (δ / 2) ^ 2 := sin_sq_le_four_tan_half_sq hδ
    _ = (2 * |Real.tan (δ / 2)|) ^ 2 := by rw [mul_pow, sq_abs]; ring

private lemma add_mul_sin_sq_le {a b δ : ℝ} (hδ : δ ∈ Ioo (-Real.pi) Real.pi) :
    (a + b * Real.sin δ) ^ 2 ≤ 2 * a ^ 2 + 8 * b ^ 2 * Real.tan (δ / 2) ^ 2 := by
  have h1 : (a + b * Real.sin δ) ^ 2 ≤ 2 * a ^ 2 + 2 * (b * Real.sin δ) ^ 2 := by
    nlinarith [sq_nonneg (a - b * Real.sin δ)]
  have h2 := mul_le_mul_of_nonneg_left (sin_sq_le_four_tan_half_sq hδ)
    (show 0 ≤ 2 * b ^ 2 by positivity)
  linarith [show 2 * (b * Real.sin δ) ^ 2 = 2 * b ^ 2 * Real.sin δ ^ 2 by ring,
    show 2 * b ^ 2 * (4 * Real.tan (δ / 2) ^ 2) = 8 * b ^ 2 * Real.tan (δ / 2) ^ 2 by ring]

private lemma nonovZeta_zero_pos {c₁ ρ₀ δ₀ γ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ₀ : δ₀ ∈ Ioo 0 Real.pi)
    (hc₁ : max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < c₁) :
    0 < c₁ ∧ 0 < Real.sin δ₀ ∧ 0 < nonovZeta c₁ ρ₀ δ₀ γ₀ := by
  have hc₁_pos : 0 < c₁ := (le_max_left _ _).trans_lt hc₁
  have hsin_pos : 0 < Real.sin δ₀ := Real.sin_pos_of_pos_of_lt_pi hδ₀.1 hδ₀.2
  have hc₁_gt : -(ρ₀ * Real.tan γ₀ / Real.sin δ₀) < c₁ := (le_max_right _ _).trans_lt hc₁
  have hmul : -Real.tan γ₀ < (c₁ / ρ₀) * Real.sin δ₀ := by
    have h1 := mul_lt_mul_of_pos_right hc₁_gt (div_pos hsin_pos hρ₀)
    have hrew : -(ρ₀ * Real.tan γ₀ / Real.sin δ₀) * (Real.sin δ₀ / ρ₀) = -Real.tan γ₀ := by
      field_simp [hρ₀.ne', hsin_pos.ne']
    linarith [show c₁ * (Real.sin δ₀ / ρ₀) = (c₁ / ρ₀) * Real.sin δ₀ by ring]
  rw [nonovZeta_def]; exact ⟨hc₁_pos, hsin_pos, by linarith⟩

private lemma hasDerivWithinAt_nonovZeta {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (hγ_in : ∀ s ∈ Ico 0 T', γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ s ∈ Ico 0 T',
      HasDerivWithinAt (fun u ↦ nonovZeta c₁ (ρ u) (δ u) (γ u))
        (-((v * Real.cos (γ s) / ρ s ^ 2) * c₂ * (1 + ρ s ^ 2) *
          (1 + Real.tan (δ s / 2) ^ 2) ^ 2) * nonovZeta c₁ (ρ s) (δ s) (γ s))
        (Ico 0 T') s := by
  intro s hs
  have hcos_ne : Real.cos (γ s) ≠ 0 := (Real.cos_pos_of_mem_Ioo (hγ_in s hs)).ne'
  have hρ_ne : ρ s ≠ 0 := (hsol.rho_pos hs).ne'
  have hsin : Real.sin (γ s) = Real.cos (γ s) * Real.tan (γ s) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_ne]
  have hdtan := hsol.isPolarUnicycleSolOn.hasDerivWithinAt_tan_gamma_of_barOmega hs hcos_ne
    (nonovOmega_def v c₁ c₂ (ρ s) (δ s) (γ s))
  have hcρ : HasDerivWithinAt (fun u ↦ c₁ / ρ u)
      (-(c₁ * (-v * Real.cos (γ s)) / ρ s ^ 2)) (Ico 0 T') s :=
    (((hsol.hasDerivWithinAt_rho hs).inv hρ_ne).const_mul c₁).congr
      (fun u _ ↦ div_eq_mul_inv c₁ (ρ u)) (div_eq_mul_inv c₁ (ρ s)) |>.congr_deriv (by ring)
  have hdsinδ : HasDerivWithinAt (fun u ↦ Real.sin (δ u))
      (Real.cos (δ s) * (v / ρ s * Real.sin (γ s))) (Ico 0 T') s :=
    (Real.hasDerivAt_sin (δ s)).comp_hasDerivWithinAt s (hsol.hasDerivWithinAt_delta hs)
  refine (hdtan.add (hcρ.mul hdsinδ)).congr_deriv ?_
  rw [nonovBarOmega_def, hsin]; field_simp [hρ_ne]; ring

private lemma nonovZeta_pos_of_mem {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hδ₀ : δ₀ ∈ Ioo 0 Real.pi)
    (hc₁ : max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < c₁)
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (h_in : ∀ s ∈ Ico 0 T',
      δ s ∈ Ioo (-Real.pi) Real.pi ∧ γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ t ∈ Ico 0 T', 0 < nonovZeta c₁ (ρ t) (δ t) (γ t) := by
  obtain ⟨_, _, hζ0_pos⟩ := nonovZeta_zero_pos hρ₀ hδ₀ hc₁
  let ζ : ℝ → ℝ := fun s ↦ nonovZeta c₁ (ρ s) (δ s) (γ s)
  let q : ℝ → ℝ := fun s ↦
    (v * Real.cos (γ s) / ρ s ^ 2) * c₂ * (1 + ρ s ^ 2) * (1 + Real.tan (δ s / 2) ^ 2) ^ 2
  have hζd := hasDerivWithinAt_nonovZeta hsol fun s hs ↦ (h_in s hs).2
  have hζ_cont : ContinuousOn ζ (Ico 0 T') := fun s hs ↦ (hζd s hs).continuousWithinAt
  have hq_cont : ContinuousOn q (Ico 0 T') := by
    have hcos_half_ne : ∀ s ∈ Ico 0 T', Real.cos (δ s / 2) ≠ 0 := fun s hs ↦
      (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(h_in s hs).1.1], by linarith [(h_in s hs).1.2]⟩).ne'
    have hρ_sq_ne : ∀ s ∈ Ico 0 T', ρ s ^ 2 ≠ 0 := fun s hs ↦ pow_ne_zero 2 (hsol.rho_pos hs).ne'
    have htan_half : ContinuousOn (fun s ↦ Real.tan (δ s / 2)) (Ico 0 T') :=
      ((Real.continuousOn_sin.comp (hsol.continuousOn_delta.div_const 2) (mapsTo_univ _ _)).div
        (Real.continuousOn_cos.comp (hsol.continuousOn_delta.div_const 2) (mapsTo_univ _ _))
        hcos_half_ne).congr fun s _ ↦ Real.tan_eq_sin_div_cos (δ s / 2)
    have hcosγ : ContinuousOn (fun s ↦ Real.cos (γ s)) (Ico 0 T') :=
      Real.continuousOn_cos.comp hsol.continuousOn_gamma (mapsTo_univ _ _)
    exact ((((continuousOn_const.mul hcosγ).div (hsol.continuousOn_rho.pow 2) hρ_sq_ne).mul
      continuousOn_const).mul (continuousOn_const.add (hsol.continuousOn_rho.pow 2))).mul
      ((continuousOn_const.add (htan_half.pow 2)).pow 2)
  intro t₁ ht₁
  have hsub1 : Icc 0 t₁ ⊆ Ico 0 T' := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁.2⟩
  obtain ⟨smax, _, hsmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁.1) (hq_cont.mono hsub1)
  let M : ℝ := q smax
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t₁ | ζ s ≤ 0}
  have hS_closed : IsClosed S :=
    (hζ_cont.mono hsub1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S :=
    hS_closed.csInf_mem ⟨t₁, ⟨ht₁.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hζ0_eq : ζ 0 = nonovZeta c₁ ρ₀ δ₀ γ₀ := by
    dsimp only [ζ]; rw [hsol.rho_zero, hsol.delta_zero, hsol.gamma_zero]
  have htstar_pos : 0 < tstar := by
    refine lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ ?_
    have hle := htstar_mem.2; rw [← h0, hζ0_eq] at hle; exact not_lt_of_ge hle hζ0_pos
  have hbefore : ∀ s ∈ Ico 0 tstar, 0 < ζ s := fun s hs ↦ by_contra fun hle ↦
    not_le_of_gt hs.2
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, not_lt.mp hle⟩)
  let g : ℝ → ℝ := fun s ↦ ζ s * Real.exp (M * s)
  have hsub2 : Icc 0 tstar ⊆ Ico 0 T' :=
    fun s hs ↦ ⟨hs.1, (hs.2.trans htstar_mem.1.2).trans_lt ht₁.2⟩
  have hg_cont : ContinuousOn g (Icc 0 tstar) := (hζ_cont.mono hsub2).mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
  have hgd : ∀ s ∈ Ioo 0 tstar,
      HasDerivAt g ((M - q s) * ζ s * Real.exp (M * s)) s := fun s hs ↦ by
    have hs_ico : s ∈ Ico 0 T' := hsub2 ⟨hs.1.le, hs.2.le⟩
    have hζat : HasDerivAt ζ (-q s * ζ s) s :=
      (hζd s hs_ico).hasDerivAt (Ico_mem_nhds hs.1 hs_ico.2)
    have hexpat : HasDerivAt (fun u ↦ Real.exp (M * u)) (M * Real.exp (M * s)) s :=
      (((hasDerivAt_id' s).const_mul M).congr_deriv (mul_one M)).exp.congr_deriv (mul_comm _ _)
    exact (hζat.mul hexpat).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Icc 0 tstar) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 tstar) hg_cont
      (fun s hs ↦ (hgd s (by simpa only [interior_Icc] using hs)).differentiableAt
        |>.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Ioo 0 tstar := by simpa only [interior_Icc] using hs
        rw [(hgd s hs').deriv]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hsmax ⟨hs'.1.le, hs'.2.le.trans
          htstar_mem.1.2⟩)) (hbefore s ⟨hs'.1.le, hs'.2⟩).le) (Real.exp_nonneg _))
  have hg_le := hg_mono ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩ htstar_pos.le
  have hg0 : g 0 = nonovZeta c₁ ρ₀ δ₀ γ₀ := by
    dsimp only [g]; rw [mul_zero, Real.exp_zero, mul_one, hζ0_eq]
  have hgnp : g tstar ≤ 0 := mul_nonpos_of_nonpos_of_nonneg htstar_mem.2 (Real.exp_nonneg _)
  linarith

private lemma hasDerivWithinAt_tan_half {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (h_in : ∀ s ∈ Ico 0 T',
      δ s ∈ Ioo (-Real.pi) Real.pi ∧ γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ s ∈ Ico 0 T',
      HasDerivWithinAt (fun u ↦ Real.tan (δ u / 2))
        (-(c₁ * v * Real.cos (γ s) / ρ s ^ 2) * Real.tan (δ s / 2) +
          (v * Real.cos (γ s) / (2 * ρ s)) * (1 + Real.tan (δ s / 2) ^ 2) *
            nonovZeta c₁ (ρ s) (δ s) (γ s))
        (Ico 0 T') s := by
  intro s hs
  have hcos_half_ne : Real.cos (δ s / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(h_in s hs).1.1], by linarith [(h_in s hs).1.2]⟩).ne'
  have hcos_ne : Real.cos (γ s) ≠ 0 := (Real.cos_pos_of_mem_Ioo (h_in s hs).2).ne'
  have hρ_ne : ρ s ≠ 0 := (hsol.rho_pos hs).ne'
  have hsinγ : Real.sin (γ s) = Real.cos (γ s) * Real.tan (γ s) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_ne]
  have htan_sq : 1 / Real.cos (δ s / 2) ^ 2 = 1 + Real.tan (δ s / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_half_ne]
    exact (Real.cos_sq_add_sin_sq _).symm
  have hd_half : HasDerivWithinAt (fun u ↦ δ u / 2) ((v / ρ s * Real.sin (γ s)) / 2) (Ico 0 T') s :=
    (hsol.hasDerivWithinAt_delta hs).div_const 2
  refine ((Real.hasDerivAt_tan hcos_half_ne).comp_hasDerivWithinAt s hd_half).congr_deriv ?_
  rw [htan_sq, hsinγ, show Real.tan (γ s) =
      nonovZeta c₁ (ρ s) (δ s) (γ s) - (c₁ / ρ s) * Real.sin (δ s) by rw [nonovZeta_def]; ring]
  have hsinδ := one_add_tan_half_sq_mul_sin (h_in s hs).1
  calc
    (1 + Real.tan (δ s / 2) ^ 2) * (v / ρ s * (Real.cos (γ s) *
        (nonovZeta c₁ (ρ s) (δ s) (γ s) - c₁ / ρ s * Real.sin (δ s))) / 2)
      = -(c₁ * v * Real.cos (γ s) / (2 * ρ s ^ 2)) *
          ((1 + Real.tan (δ s / 2) ^ 2) * Real.sin (δ s)) +
          (v * Real.cos (γ s) / (2 * ρ s)) * (1 + Real.tan (δ s / 2) ^ 2) *
            nonovZeta c₁ (ρ s) (δ s) (γ s) := by field_simp [hρ_ne]; ring
    _ = -(c₁ * v * Real.cos (γ s) / ρ s ^ 2) * Real.tan (δ s / 2) +
          (v * Real.cos (γ s) / (2 * ρ s)) * (1 + Real.tan (δ s / 2) ^ 2) *
            nonovZeta c₁ (ρ s) (δ s) (γ s) := by rw [hsinδ]; field_simp [hρ_ne]

private lemma tan_half_ge_exp_inv {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v) (hρ₀ : 0 < ρ₀)
    (hδ₀ : δ₀ ∈ Ioo 0 Real.pi)
    (hc₁ : max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < c₁)
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (h_in : ∀ s ∈ Ico 0 T',
      δ s ∈ Ioo (-Real.pi) Real.pi ∧ γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ s ∈ Ico 0 T',
      Real.tan (δ₀ / 2) * Real.exp (c₁ * (1 / ρ₀ - 1 / ρ s)) ≤ Real.tan (δ s / 2) ∧
        0 < Real.tan (δ s / 2) ∧ δ s ∈ Ioo 0 Real.pi := by
  have hζ_pos := nonovZeta_pos_of_mem hρ₀ hδ₀ hc₁ hsol h_in
  have hdu := hasDerivWithinAt_tan_half hsol h_in
  have hge : ∀ s ∈ Ico 0 T',
      (c₁ * (-v * Real.cos (γ s)) / ρ s ^ 2) * Real.tan (δ s / 2) ≤
        -(c₁ * v * Real.cos (γ s) / ρ s ^ 2) * Real.tan (δ s / 2) +
          (v * Real.cos (γ s) / (2 * ρ s)) * (1 + Real.tan (δ s / 2) ^ 2) *
            nonovZeta c₁ (ρ s) (δ s) (γ s) := fun s hs ↦ by
    have hcos_pos : 0 < Real.cos (γ s) := Real.cos_pos_of_mem_Ioo (h_in s hs).2
    have hρ_pos : 0 < ρ s := hsol.rho_pos hs
    have hextra : 0 ≤ (v * Real.cos (γ s) / (2 * ρ s)) * (1 + Real.tan (δ s / 2) ^ 2) *
        nonovZeta c₁ (ρ s) (δ s) (γ s) :=
      mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hζ_pos s hs).le
    linarith [show (c₁ * (-v * Real.cos (γ s)) / ρ s ^ 2) * Real.tan (δ s / 2) =
      -(c₁ * v * Real.cos (γ s) / ρ s ^ 2) * Real.tan (δ s / 2) by ring]
  have hcomp := traj_ge_exp_inv_of_deriv_ge hsol.rho_zero (fun s hs ↦ hsol.rho_pos hs) hdu
    (fun s hs ↦ hsol.hasDerivWithinAt_rho hs) hge
  have hu0_pos : 0 < Real.tan (δ₀ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hδ₀.1) (by linarith [hδ₀.2])
  intro s hs
  have hbound : Real.tan (δ₀ / 2) * Real.exp (c₁ * (1 / ρ₀ - 1 / ρ s)) ≤ Real.tan (δ s / 2) := by
    simpa only [hsol.delta_zero] using hcomp s hs
  have hus_pos : 0 < Real.tan (δ s / 2) := (mul_pos hu0_pos (Real.exp_pos _)).trans_le hbound
  have hδs_pos : 0 < δ s := by
    have harctan := Real.arctan_strictMono hus_pos
    rw [Real.arctan_zero, Real.arctan_tan (by linarith [(h_in s hs).1.1])
      (by linarith [(h_in s hs).1.2])] at harctan
    linarith
  exact ⟨hbound, hus_pos, ⟨hδs_pos, (h_in s hs).1.2⟩⟩

end CurbInvariance

/-! ## 3. Composite Lyapunov Decay and Curb-Safe Deadbeat Parking -/

section CurbParking

private lemma nonov_lyapunov_deriv {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (h_in : ∀ s ∈ Ico 0 T',
      δ s ∈ Ioo (-Real.pi) Real.pi ∧ γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ s ∈ Ico 0 T',
      HasDerivWithinAt
        (fun u ↦ Real.tan (δ u / 2) ^ 2 +
          (1 / (4 * c₁ * c₂)) * nonovZeta c₁ (ρ u) (δ u) (γ u) ^ 2)
        ((v * Real.cos (γ s) / ρ s) *
          (Real.tan (δ s / 2) * (1 + Real.tan (δ s / 2) ^ 2) *
              nonovZeta c₁ (ρ s) (δ s) (γ s) -
            (2 * c₁ / ρ s) * Real.tan (δ s / 2) ^ 2 -
            ((1 + ρ s ^ 2) / (2 * c₁ * ρ s)) * (1 + Real.tan (δ s / 2) ^ 2) ^ 2 *
              nonovZeta c₁ (ρ s) (δ s) (γ s) ^ 2))
        (Ico 0 T') s := fun s hs ↦ by
  have hdu := hasDerivWithinAt_tan_half hsol h_in s hs
  have hdζ := hasDerivWithinAt_nonovZeta hsol (fun u hu ↦ (h_in u hu).2) s hs
  refine ((hdu.pow 2).add ((hdζ.pow 2).const_mul (1 / (4 * c₁ * c₂)))).congr_deriv ?_
  field_simp [hc₁.ne', hc₂.ne', (hsol.rho_pos hs).ne']; ring

private lemma rho_le_init_nonov {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v)
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (hcos_pos : ∀ s ∈ Ico 0 T', 0 < Real.cos (γ s)) :
    ∀ s ∈ Ico 0 T', ρ s ≤ ρ₀ := fun s hs ↦ by
  have hsub : Icc 0 s ⊆ Ico 0 T' := fun u hu ↦ ⟨hu.1, hu.2.trans_lt hs.2⟩
  have hcont : ContinuousOn ρ (Icc 0 s) :=
    fun u hu ↦ (hsol.hasDerivWithinAt_rho (hsub hu)).continuousWithinAt.mono hsub
  have hd : ∀ u ∈ Ioo 0 s, HasDerivAt ρ (-v * Real.cos (γ u)) u := fun u hu ↦
    (hsol.hasDerivWithinAt_rho ⟨hu.1.le, hu.2.trans hs.2⟩).hasDerivAt
      (Ico_mem_nhds hu.1 (hu.2.trans hs.2))
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hcont
    (fun u hu ↦
      (hd u (by simpa only [interior_Icc] using hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      have hu' : u ∈ Ioo 0 s := by simpa only [interior_Icc] using hu
      rw [(hd u hu').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le)
        (hcos_pos u ⟨hu'.1.le, hu'.2.trans hs.2⟩).le)
  exact hsol.rho_zero ▸ hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1

private lemma nonov_lyapunov_bound {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v) (hc₂ : 0 < c₂) (hρ₀ : 0 < ρ₀)
    (hδ₀ : δ₀ ∈ Ioo 0 Real.pi)
    (hc₁ : max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < c₁)
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (h_in : ∀ s ∈ Ico 0 T',
      δ s ∈ Ioo (-Real.pi) Real.pi ∧ γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ s ∈ Ico 0 T',
      nonovB (δ s) (γ s) ^ 2 ≤
        nonovN1 c₁ c₂ ρ₀ * Real.exp (-nonovBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * nonovB δ₀ γ₀ ^ 2 ∧
      ρ s ≤ ρ₀ := by
  have hc₁_pos : 0 < c₁ := (le_max_left _ _).trans_lt hc₁
  let m : ℝ := min c₁ (2 * c₂)
  have hm_pos : 0 < m := lt_min hc₁_pos (by linarith)
  have hcos_pos : ∀ s ∈ Ico 0 T', 0 < Real.cos (γ s) :=
    fun s hs ↦ Real.cos_pos_of_mem_Ioo (h_in s hs).2
  have hρ_le := rho_le_init_nonov hv hsol hcos_pos
  let V : ℝ → ℝ := fun s ↦
    Real.tan (δ s / 2) ^ 2 + (1 / (4 * c₁ * c₂)) * nonovZeta c₁ (ρ s) (δ s) (γ s) ^ 2
  have hV_ineq : ∀ s ∈ Ico 0 T',
      (v * Real.cos (γ s) / ρ s) *
        (Real.tan (δ s / 2) * (1 + Real.tan (δ s / 2) ^ 2) * nonovZeta c₁ (ρ s) (δ s) (γ s) -
          (2 * c₁ / ρ s) * Real.tan (δ s / 2) ^ 2 -
          ((1 + ρ s ^ 2) / (2 * c₁ * ρ s)) * (1 + Real.tan (δ s / 2) ^ 2) ^ 2 *
            nonovZeta c₁ (ρ s) (δ s) (γ s) ^ 2) ≤
        (m * (-v * Real.cos (γ s)) / ρ s ^ 2) * V s := by
    intro s hs
    have hρs_pos : 0 < ρ s := hsol.rho_pos hs
    have hcos_s : 0 < Real.cos (γ s) := hcos_pos s hs
    let u : ℝ := Real.tan (δ s / 2)
    let ζ : ℝ := nonovZeta c₁ (ρ s) (δ s) (γ s)
    have hyoung : u * (1 + u ^ 2) * ζ ≤
        (c₁ / ρ s) * u ^ 2 + (ρ s / (4 * c₁)) * (1 + u ^ 2) ^ 2 * ζ ^ 2 := by
      have hsq : 0 ≤ (c₁ * u - (ρ s / 2) * (1 + u ^ 2) * ζ) ^ 2 / (c₁ * ρ s) := by positivity
      have hid : (c₁ * u - (ρ s / 2) * (1 + u ^ 2) * ζ) ^ 2 / (c₁ * ρ s) =
          (c₁ / ρ s) * u ^ 2 + (ρ s / (4 * c₁)) * (1 + u ^ 2) ^ 2 * ζ ^ 2 -
            u * (1 + u ^ 2) * ζ := by field_simp [hc₁_pos.ne', hρs_pos.ne']; ring
      linarith
    have hsq_ge : 1 ≤ (1 + u ^ 2) ^ 2 := by nlinarith [sq_nonneg u]
    have hcoef_ge : 1 / (2 * c₁ * ρ s) ≤ (1 + ρ s ^ 2) / (2 * c₁ * ρ s) - ρ s / (4 * c₁) := by
      have hdiff : ((1 + ρ s ^ 2) / (2 * c₁ * ρ s) - ρ s / (4 * c₁)) - 1 / (2 * c₁ * ρ s) =
          ρ s / (4 * c₁) := by field_simp [hc₁_pos.ne', hρs_pos.ne']; ring
      linarith [show 0 ≤ ρ s / (4 * c₁) by positivity]
    have hζ_term : (1 / (2 * c₁ * ρ s)) * ζ ^ 2 ≤
        ((1 + ρ s ^ 2) / (2 * c₁ * ρ s) - ρ s / (4 * c₁)) * (1 + u ^ 2) ^ 2 * ζ ^ 2 :=
      mul_le_mul_of_nonneg_right ((mul_one (1 / (2 * c₁ * ρ s))).symm.le.trans
        (mul_le_mul hcoef_ge hsq_ge zero_le_one
          ((by positivity : (0 : ℝ) ≤ 1 / (2 * c₁ * ρ s)).trans hcoef_ge))) (sq_nonneg ζ)
    have hsplit : ((1 + ρ s ^ 2) / (2 * c₁ * ρ s) - ρ s / (4 * c₁)) * (1 + u ^ 2) ^ 2 * ζ ^ 2 =
        ((1 + ρ s ^ 2) / (2 * c₁ * ρ s)) * (1 + u ^ 2) ^ 2 * ζ ^ 2 -
          (ρ s / (4 * c₁)) * (1 + u ^ 2) ^ 2 * ζ ^ 2 := by ring
    have hu2 : (2 * c₁ / ρ s) * u ^ 2 = 2 * ((c₁ / ρ s) * u ^ 2) := by ring
    have hrew : (2 * c₂ / ρ s) * ((1 / (4 * c₁ * c₂)) * ζ ^ 2) = (1 / (2 * c₁ * ρ s)) * ζ ^ 2 := by
      field_simp [hc₁_pos.ne', hc₂.ne', hρs_pos.ne']; ring
    have hbracket : u * (1 + u ^ 2) * ζ - (2 * c₁ / ρ s) * u ^ 2 -
        ((1 + ρ s ^ 2) / (2 * c₁ * ρ s)) * (1 + u ^ 2) ^ 2 * ζ ^ 2 ≤
        -((c₁ / ρ s) * u ^ 2 + (2 * c₂ / ρ s) * ((1 / (4 * c₁ * c₂)) * ζ ^ 2)) := by
      linarith
    have hquad : m * V s ≤ c₁ * u ^ 2 + 2 * c₂ * ((1 / (4 * c₁ * c₂)) * ζ ^ 2) := by
      dsimp only [V, u, ζ, m]
      nlinarith [min_le_left c₁ (2 * c₂), min_le_right c₁ (2 * c₂), sq_nonneg u,
        show 0 ≤ (1 / (4 * c₁ * c₂)) * ζ ^ 2 by positivity]
    have hmul := mul_le_mul_of_nonneg_left hbracket
      (show 0 ≤ v * Real.cos (γ s) / ρ s by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hquad
      (show 0 ≤ v * Real.cos (γ s) / ρ s ^ 2 by positivity)
    linarith [show (v * Real.cos (γ s) / ρ s) *
        -((c₁ / ρ s) * u ^ 2 + (2 * c₂ / ρ s) * ((1 / (4 * c₁ * c₂)) * ζ ^ 2)) =
        -(v * Real.cos (γ s) / ρ s ^ 2 * (c₁ * u ^ 2 + 2 * c₂ * ((1 / (4 * c₁ * c₂)) * ζ ^ 2))) by
        ring,
      show (v * Real.cos (γ s) / ρ s ^ 2) * (m * V s) =
        -((m * (-v * Real.cos (γ s)) / ρ s ^ 2) * V s) by ring]
  have hV_comp := traj_le_exp_inv_of_deriv_le hsol.rho_zero (fun s hs ↦ hsol.rho_pos hs)
    (nonov_lyapunov_deriv hc₁_pos hc₂ hsol h_in) (fun s hs ↦ hsol.hasDerivWithinAt_rho hs) hV_ineq
  intro s hs
  have hρs_pos := hsol.rho_pos hs
  have hδ₀_in : δ₀ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hδ₀.1, Real.pi_pos], hδ₀.2⟩
  have hV0_le : V 0 ≤ (1 + 2 * c₁ / (c₂ * ρ₀ ^ 2) + 1 / (2 * c₁ * c₂)) * nonovB δ₀ γ₀ ^ 2 := by
    dsimp only [V]; rw [hsol.rho_zero, hsol.delta_zero, hsol.gamma_zero, nonovZeta_def, nonovB_sq]
    have hmul_c := mul_le_mul_of_nonneg_left
      (add_mul_sin_sq_le (a := Real.tan γ₀) (b := c₁ / ρ₀) hδ₀_in)
      (show 0 ≤ 1 / (4 * c₁ * c₂) by positivity)
    have hrew : 1 / (4 * c₁ * c₂) * (2 * Real.tan γ₀ ^ 2 +
        8 * (c₁ / ρ₀) ^ 2 * Real.tan (δ₀ / 2) ^ 2) =
        1 / (2 * c₁ * c₂) * Real.tan γ₀ ^ 2 + 2 * c₁ / (c₂ * ρ₀ ^ 2) * Real.tan (δ₀ / 2) ^ 2 := by
      field_simp [hc₁_pos.ne', hc₂.ne', hρ₀.ne']; ring
    nlinarith [sq_nonneg (Real.tan (δ₀ / 2)), sq_nonneg (Real.tan γ₀),
      show 0 ≤ 1 / (2 * c₁ * c₂) by positivity, show 0 ≤ 2 * c₁ / (c₂ * ρ₀ ^ 2) by positivity]
  have hB_le_V : nonovB (δ s) (γ s) ^ 2 ≤ (1 + 8 * c₁ * c₂ + 8 * c₁ ^ 2 / ρ s ^ 2) * V s := by
    rw [nonovB_sq]
    have htan_eq : Real.tan (γ s) =
        nonovZeta c₁ (ρ s) (δ s) (γ s) + (-(c₁ / ρ s)) * Real.sin (δ s) := by
      rw [nonovZeta_def]; ring
    have htan_sq := htan_eq ▸ add_mul_sin_sq_le (a := nonovZeta c₁ (ρ s) (δ s) (γ s))
      (b := -(c₁ / ρ s)) (h_in s hs).1
    have hrew : 8 * (-(c₁ / ρ s)) ^ 2 * Real.tan (δ s / 2) ^ 2 =
        (8 * c₁ ^ 2 / ρ s ^ 2) * Real.tan (δ s / 2) ^ 2 := by ring
    have hrew2 : (8 * c₁ * c₂) * ((1 / (4 * c₁ * c₂)) * nonovZeta c₁ (ρ s) (δ s) (γ s) ^ 2) =
        2 * nonovZeta c₁ (ρ s) (δ s) (γ s) ^ 2 := by field_simp [hc₁_pos.ne', hc₂.ne']; ring
    dsimp only [V]
    nlinarith [sq_nonneg (Real.tan (δ s / 2)),
      show 0 ≤ (1 / (4 * c₁ * c₂)) * nonovZeta c₁ (ρ s) (δ s) (γ s) ^ 2 by positivity,
      show 0 ≤ 8 * c₁ * c₂ by positivity, show 0 ≤ 8 * c₁ ^ 2 / ρ s ^ 2 by positivity]
  have hexp_split : Real.exp (m * (1 / ρ₀ - 1 / ρ s)) =
      Real.exp (m / ρ₀) * Real.exp (-(m / 2) / ρ s) *
        Real.exp (-nonovBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) := by
    rw [← Real.exp_add, ← Real.exp_add, nonovBeta1_def]; congr 1
    dsimp only [m]; field_simp [hρ₀.ne', hρs_pos.ne']; ring
  have habsorb : (1 + 8 * c₁ * c₂ + 8 * c₁ ^ 2 / ρ s ^ 2) * Real.exp (-(m / 2) / ρ s) ≤
      1 + 8 * c₁ * c₂ + 64 * c₁ ^ 2 / m ^ 2 := by
    have hexp_le_one : Real.exp (-(m / 2) / ρ s) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hm_pos).le) hρs_pos.le)
    have hmul_sq := mul_le_mul_of_nonneg_left (inv_sq_mul_exp_neg_div_le (half_pos hm_pos) hρs_pos)
      (show 0 ≤ 8 * c₁ ^ 2 by positivity)
    have h1c : 0 ≤ 1 + 8 * c₁ * c₂ := by positivity
    have hid : (1 + 8 * c₁ * c₂ + 8 * c₁ ^ 2 / ρ s ^ 2) * Real.exp (-(m / 2) / ρ s) =
        (1 + 8 * c₁ * c₂) * Real.exp (-(m / 2) / ρ s) +
          8 * c₁ ^ 2 * ((1 / ρ s ^ 2) * Real.exp (-(m / 2) / ρ s)) := by ring
    have hrew : (1 + 8 * c₁ * c₂) * 1 + 8 * c₁ ^ 2 * (2 / (m / 2) ^ 2) =
        1 + 8 * c₁ * c₂ + 64 * c₁ ^ 2 / m ^ 2 := by field_simp [hm_pos.ne']; ring
    nlinarith
  refine ⟨?_, hρ_le s hs⟩
  have hstep1 := hB_le_V.trans (mul_le_mul_of_nonneg_left
    ((hV_comp s hs).trans (mul_le_mul_of_nonneg_right hV0_le (Real.exp_nonneg _))) (by positivity))
  rw [hexp_split] at hstep1
  have hmul := mul_le_mul_of_nonneg_right habsorb (show 0 ≤
    (1 + 2 * c₁ / (c₂ * ρ₀ ^ 2) + 1 / (2 * c₁ * c₂)) * Real.exp (m / ρ₀) *
      Real.exp (-nonovBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * nonovB δ₀ γ₀ ^ 2 by positivity)
  rw [nonovN1_def]; dsimp only [m] at hmul hstep1 ⊢
  linarith [hstep1, show (1 + 8 * c₁ * c₂ + 8 * c₁ ^ 2 / ρ s ^ 2) *
      (((1 + 2 * c₁ / (c₂ * ρ₀ ^ 2) + 1 / (2 * c₁ * c₂)) * nonovB δ₀ γ₀ ^ 2) *
        (Real.exp (min c₁ (2 * c₂) / ρ₀) * Real.exp (-(min c₁ (2 * c₂) / 2) / ρ s) *
          Real.exp (-nonovBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)))) =
    ((1 + 8 * c₁ * c₂ + 8 * c₁ ^ 2 / ρ s ^ 2) * Real.exp (-(min c₁ (2 * c₂) / 2) / ρ s)) *
      ((1 + 2 * c₁ / (c₂ * ρ₀ ^ 2) + 1 / (2 * c₁ * c₂)) * Real.exp (min c₁ (2 * c₂) / ρ₀) *
        Real.exp (-nonovBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * nonovB δ₀ γ₀ ^ 2) by ring,
    show (1 + 8 * c₁ * c₂ + 64 * c₁ ^ 2 / min c₁ (2 * c₂) ^ 2) *
        ((1 + 2 * c₁ / (c₂ * ρ₀ ^ 2) + 1 / (2 * c₁ * c₂)) * Real.exp (min c₁ (2 * c₂) / ρ₀) *
          Real.exp (-nonovBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * nonovB δ₀ γ₀ ^ 2) =
      (1 + 2 * c₁ / (c₂ * ρ₀ ^ 2) + 1 / (2 * c₁ * c₂)) *
        (1 + 8 * c₁ * c₂ + 64 * c₁ ^ 2 / min c₁ (2 * c₂) ^ 2) *
        Real.exp (min c₁ (2 * c₂) / ρ₀) *
        Real.exp (-nonovBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * nonovB δ₀ γ₀ ^ 2 by ring]

private lemma abs_nonovOmega_le {v c₁ c₂ ρ ρ₀ δ γ δ₀ γ₀ N₁ : ℝ}
    (hv : 0 ≤ v) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hρ : 0 < ρ) (hρ_le : ρ ≤ ρ₀) (hδ : δ ∈ Ioo (-Real.pi) Real.pi)
    (hcos : 0 < Real.cos γ) (hB_le : nonovB δ γ ^ 2 ≤ N₁ * nonovB δ₀ γ₀ ^ 2) :
    let C₄ := 2 * max 1 (N₁ ^ 2)
    |nonovOmega v c₁ c₂ ρ δ γ| ≤
      v * (1 + nonovB δ₀ γ₀ ^ 4) * nonovB δ γ *
        (1 / ρ + (3 * c₁ + c₂ * (1 + ρ₀ ^ 2) * C₄) / ρ ^ 2 +
          (2 * c₁ * c₂ * (1 + ρ₀ ^ 2) * C₄) / ρ ^ 3) := by
  intro C₄
  let B := nonovB δ γ; let B₀ := nonovB δ₀ γ₀
  have hB_nonneg : 0 ≤ B := nonovB_nonneg δ γ
  have hB0_nonneg : 0 ≤ B₀ := nonovB_nonneg δ₀ γ₀
  have h1B4 : 1 ≤ 1 + B₀ ^ 4 := by linarith [pow_nonneg hB0_nonneg 4]
  have htan_le : |Real.tan γ| ≤ B := abs_tan_gamma_le_nonovB δ γ
  have hsinδ_le : |Real.sin δ| ≤ 2 * B :=
    (abs_sin_le_two_mul_abs_tan_half hδ).trans (by gcongr; exact abs_tan_half_le_nonovB δ γ)
  have hcos_le : Real.cos γ ≤ 1 := Real.cos_le_one γ
  have hcos3_pos : 0 < Real.cos γ ^ 3 := pow_pos hcos 3
  have hcos3_le : Real.cos γ ^ 3 ≤ 1 := pow_le_one₀ hcos.le hcos_le
  have hsinγ_le : |Real.sin γ| ≤ B := by
    rw [show Real.sin γ = Real.cos γ * Real.tan γ by
      rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos.ne'], abs_mul, abs_of_pos hcos]
    exact (mul_le_mul hcos_le htan_le (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hζ_le : |nonovZeta c₁ ρ δ γ| ≤ (1 + 2 * c₁ / ρ) * B := by
    rw [nonovZeta_def]
    calc
      |Real.tan γ + (c₁ / ρ) * Real.sin δ| ≤ |Real.tan γ| + (c₁ / ρ) * |Real.sin δ| := by
        have h := abs_add_le (Real.tan γ) ((c₁ / ρ) * Real.sin δ)
        rwa [abs_mul, abs_of_nonneg (div_nonneg hc₁ hρ.le)] at h
      _ ≤ B + (c₁ / ρ) * (2 * B) :=
        add_le_add htan_le (mul_le_mul_of_nonneg_left hsinδ_le (div_nonneg hc₁ hρ.le))
      _ = (1 + 2 * c₁ / ρ) * B := by ring
  have hpow4_le : (1 + Real.tan (δ / 2) ^ 2) ^ 2 ≤ C₄ * (1 + B₀ ^ 4) := by
    have hu2_le : Real.tan (δ / 2) ^ 2 ≤ B ^ 2 := by
      dsimp only [B]; rw [nonovB_sq]; linarith [sq_nonneg (Real.tan γ)]
    have hsq1 : (1 + Real.tan (δ / 2) ^ 2) ^ 2 ≤ (1 + N₁ * B₀ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hsq2 : (1 + N₁ * B₀ ^ 2) ^ 2 ≤ 2 * (1 + N₁ ^ 2 * B₀ ^ 4) := by
      nlinarith [sq_nonneg (1 - N₁ * B₀ ^ 2), show (N₁ * B₀ ^ 2) ^ 2 = N₁ ^ 2 * B₀ ^ 4 by ring]
    have hmax1 : 1 ≤ max 1 (N₁ ^ 2) := le_max_left _ _
    have hmul4 := mul_le_mul_of_nonneg_right (le_max_right 1 (N₁ ^ 2)) (pow_nonneg hB0_nonneg 4)
    exact (hsq1.trans hsq2).trans (by dsimp only [C₄]; linarith)
  have hρ_sq_le : 1 + ρ ^ 2 ≤ 1 + ρ₀ ^ 2 := by nlinarith
  have hterm1 : |c₁ * (Real.sin δ + Real.cos δ * Real.tan γ)| ≤ 3 * c₁ * (1 + B₀ ^ 4) * B := by
    have hlin : |Real.sin δ + Real.cos δ * Real.tan γ| ≤ 3 * B := calc
      |Real.sin δ + Real.cos δ * Real.tan γ| ≤ |Real.sin δ| + |Real.cos δ| * |Real.tan γ| :=
        (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ 2 * B + 1 * B :=
        add_le_add hsinδ_le (mul_le_mul (Real.abs_cos_le_one _) htan_le (abs_nonneg _) zero_le_one)
      _ = 3 * B := by ring
    rw [abs_mul, abs_of_nonneg hc₁]
    nlinarith [mul_le_mul_of_nonneg_left hlin hc₁, mul_nonneg hc₁ hB_nonneg]
  have hterm2 : |c₂ * (1 + ρ ^ 2) * (1 + Real.tan (δ / 2) ^ 2) ^ 2 * nonovZeta c₁ ρ δ γ| ≤
      c₂ * (1 + ρ₀ ^ 2) * C₄ * (1 + 2 * c₁ / ρ) * (1 + B₀ ^ 4) * B := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ c₂ * (1 + ρ ^ 2) * (1 + Real.tan (δ / 2) ^ 2) ^ 2 by
      positivity)]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hρ_sq_le hc₂) hpow4_le (by positivity)
      (by positivity)) hζ_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hbar_le : |nonovBarOmega c₁ c₂ ρ δ γ| ≤
      (1 / ρ) * (3 * c₁ + c₂ * (1 + ρ₀ ^ 2) * C₄ * (1 + 2 * c₁ / ρ)) * (1 + B₀ ^ 4) * B := by
    rw [nonovBarOmega_def, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hρ.le)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hterm1 hterm2))
      (one_div_nonneg.mpr hρ.le)).trans_eq (by ring)
  rw [nonovOmega_def, abs_mul, abs_of_nonneg (div_nonneg hv hρ.le)]
  have hsum : |Real.sin γ + Real.cos γ ^ 3 * nonovBarOmega c₁ c₂ ρ δ γ| ≤ (1 + B₀ ^ 4) * B *
      (1 + (3 * c₁ + c₂ * (1 + ρ₀ ^ 2) * C₄) / ρ +
        (2 * c₁ * c₂ * (1 + ρ₀ ^ 2) * C₄) / ρ ^ 2) := by
    have hsinγ_B4 : |Real.sin γ| ≤ (1 + B₀ ^ 4) * B := hsinγ_le.trans (by nlinarith)
    calc
      |Real.sin γ + Real.cos γ ^ 3 * nonovBarOmega c₁ c₂ ρ δ γ|
        ≤ |Real.sin γ| + Real.cos γ ^ 3 * |nonovBarOmega c₁ c₂ ρ δ γ| := by
            have h := abs_add_le (Real.sin γ) (Real.cos γ ^ 3 * nonovBarOmega c₁ c₂ ρ δ γ)
            rwa [abs_mul, abs_of_pos hcos3_pos] at h
      _ ≤ (1 + B₀ ^ 4) * B + 1 * ((1 / ρ) * (3 * c₁ + c₂ * (1 + ρ₀ ^ 2) * C₄ *
            (1 + 2 * c₁ / ρ)) * (1 + B₀ ^ 4) * B) :=
          add_le_add hsinγ_B4 (mul_le_mul hcos3_le hbar_le (abs_nonneg _) zero_le_one)
      _ = (1 + B₀ ^ 4) * B * (1 + (3 * c₁ + c₂ * (1 + ρ₀ ^ 2) * C₄) / ρ +
            (2 * c₁ * c₂ * (1 + ρ₀ ^ 2) * C₄) / ρ ^ 2) := by field_simp [hρ.ne']; ring
  exact (mul_le_mul_of_nonneg_left hsum (div_nonneg hv hρ.le)).trans_eq
    (by dsimp only [B, B₀]; field_simp [hρ.ne'])

private lemma nonovB_le_sqrt_mul_exp {B N₁ b q B₀ : ℝ}
    (hN₁ : 0 ≤ N₁) (hB₀ : 0 ≤ B₀) (hsq : B ^ 2 ≤ N₁ * Real.exp (-b / q) * B₀ ^ 2) :
    B ≤ Real.sqrt N₁ * Real.exp (-(b / 2) / q) * B₀ := by
  have hrhs : 0 ≤ Real.sqrt N₁ * Real.exp (-(b / 2) / q) * B₀ := by positivity
  have hexp_sq : Real.exp (-(b / 2) / q) ^ 2 = Real.exp (-b / q) := by
    rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  refine le_of_sq_le_sq (hsq.trans_eq ?_) hrhs
  rw [mul_pow, mul_pow, Real.sq_sqrt hN₁, hexp_sq]

private lemma exp_neg_div_le_exp_neg {b r ρ₀ : ℝ}
    (hb : 0 ≤ b) (hr : 0 < r) (hρ₀ : 0 < ρ₀) (hle : r ≤ ρ₀) :
    Real.exp (-b / (r / ρ₀)) ≤ Real.exp (-b) := by
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonpos_left (one_le_one_div (div_pos hr hρ₀) ((div_le_one hρ₀).mpr hle))
    (neg_nonpos.mpr hb)
  linarith [show -b * (1 / (r / ρ₀)) = -b / (r / ρ₀) by ring]

/-- **A-priori estimates for the nonovershooting curb-safe Dubins controller**: along any
closed-loop polar trajectory `(ρ, δ, γ)` on `[0, T)` under `Papers.arxiv_2509_25571.nonovOmega`
starting from `ρ₀ > 0`,
`δ₀ ∈ (0, π)`, and `γ₀ ∈ (-π / 2, π / 2)` with `0 < v`, `0 < c₂`, and gain condition
`max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < c₁`, the horizon satisfies
`T ≤ nonovHorizon ρ₀ δ₀ γ₀ v β₁ N₁`, both angles remain trapped via bootstrap invariance with
`δ t ∈ (0, π)`, `0 < nonovZeta c₁ (ρ t) (δ t) (γ t)`, and `polarCartY (ρ t) (δ t) ≤ 0`, and the
linear-horizon distance, squared-norm, and steering decay bounds hold. -/
theorem dubins_nonovershoot_apriori {v c₁ c₂ ρ₀ δ₀ γ₀ T : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v) (hc₂ : 0 < c₂) (hρ₀ : 0 < ρ₀)
    (hδ₀ : δ₀ ∈ Ioo 0 Real.pi) (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hc₁ : max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < c₁)
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ) :
    let β₁ := nonovBeta1 c₁ c₂ ρ₀
    let β₂ := nonovBeta2 c₁ c₂ ρ₀
    let N₁ := nonovN1 c₁ c₂ ρ₀
    let N₂ := nonovN2 c₁ c₂ ρ₀
    let t₁ := nonovHorizon ρ₀ δ₀ γ₀ v β₁ N₁
    T ≤ t₁ ∧
      (∀ t ∈ Ico 0 T,
        |δ t| ≤ 2 * Real.arctan (Real.sqrt N₁ * Real.exp (-β₁ / 2) * nonovB δ₀ γ₀) ∧
          δ t ∈ Ioo 0 Real.pi ∧
        |γ t| ≤ Real.arctan (Real.sqrt N₁ * Real.exp (-β₁ / 2) * nonovB δ₀ γ₀) ∧
          γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ 0 < Real.cos (γ t) ∧
        0 < nonovZeta c₁ (ρ t) (δ t) (γ t) ∧ polarCartY (ρ t) (δ t) ≤ 0) ∧
      (∀ t ∈ Ico 0 T,
        nonovB (δ t) (γ t) ^ 2 ≤
          N₁ * Real.exp (-β₁ / (ρ t / ρ₀)) * nonovB δ₀ γ₀ ^ 2 ∧
        |nonovOmega v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
          v * N₂ * Real.exp (-β₂ / (ρ t / ρ₀)) * (1 + nonovB δ₀ γ₀ ^ 4) * nonovB δ₀ γ₀) ∧
      ∀ t ∈ Ico 0 (min t₁ T),
        ρ t ≤ ρ₀ * (1 - t / t₁) ∧
        nonovB (δ t) (γ t) ^ 2 ≤ N₁ * Real.exp (-β₁ / (1 - t / t₁)) * nonovB δ₀ γ₀ ^ 2 ∧
        |nonovOmega v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
          v * N₂ * Real.exp (-β₂ / (1 - t / t₁)) * (1 + nonovB δ₀ γ₀ ^ 4) * nonovB δ₀ γ₀ ∧
        δ t ∈ Ico 0 Real.pi ∧ polarCartY (ρ t) (δ t) ≤ 0 := by
  intro β₁ β₂ N₁ N₂ t₁
  have hc₁_pos : 0 < c₁ := (le_max_left _ _).trans_lt hc₁
  have hm_pos : 0 < min c₁ (2 * c₂) := lt_min hc₁_pos (by linarith)
  have hN₁_pos : 0 < N₁ := nonovN1_pos hc₁_pos hc₂ hρ₀
  have hβ₁_pos : 0 < β₁ := div_pos hm_pos (by positivity)
  have hβ₂_pos : 0 < β₂ := nonovBeta2_pos hc₁_pos hc₂ hρ₀
  have hB0_nonneg : 0 ≤ nonovB δ₀ γ₀ := nonovB_nonneg δ₀ γ₀
  let R : ℝ := Real.sqrt N₁ * Real.exp (-β₁ / 2) * nonovB δ₀ γ₀
  have hR_nonneg : 0 ≤ R := by positivity
  have hR_sq : R ^ 2 = N₁ * Real.exp (-β₁) * nonovB δ₀ γ₀ ^ 2 := by
    dsimp only [R]
    have hexp_sq : Real.exp (-β₁ / 2) ^ 2 = Real.exp (-β₁) := by
      rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt hN₁_pos.le, hexp_sq]
  have hδ₀_open : δ₀ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hδ₀.1, Real.pi_pos], hδ₀.2⟩
  have hboot := abs_delta_gamma_le_arctan_of_bootstrap (K₁ := R ^ 2) (K₂ := R ^ 2)
    hsol.continuousOn_delta hsol.continuousOn_gamma
    (hsol.delta_zero.symm ▸ hδ₀_open) (hsol.gamma_zero.symm ▸ hγ₀)
    (sq_nonneg R) (sq_nonneg R) fun t' ht' h_sub s hs ↦ by
      obtain ⟨hB_sub, hρ_sub⟩ :=
        nonov_lyapunov_bound hv hc₂ hρ₀ hδ₀ hc₁ (hsol.restrict ht'.1 ht'.2) h_sub s hs
      have hexp_le := exp_neg_div_le_exp_neg hβ₁_pos.le
        (hsol.rho_pos ⟨hs.1, hs.2.trans_le ht'.2⟩) hρ₀ hρ_sub
      have hB_le_R : nonovB (δ s) (γ s) ^ 2 ≤ R ^ 2 :=
        hB_sub.trans ((by gcongr : N₁ * Real.exp (-β₁ / (ρ s / ρ₀)) * nonovB δ₀ γ₀ ^ 2 ≤
          N₁ * Real.exp (-β₁) * nonovB δ₀ γ₀ ^ 2).trans_eq hR_sq.symm)
      rw [nonovB_sq] at hB_le_R
      exact ⟨by linarith [sq_nonneg (Real.tan (γ s))], by linarith [sq_nonneg (Real.tan (δ s / 2))]⟩
  have h_in_all : ∀ t ∈ Ico 0 T,
      δ t ∈ Ioo (-Real.pi) Real.pi ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun t ht ↦ ⟨(hboot t ht).2.1, (hboot t ht).2.2.2.1⟩
  have hζ_all := nonovZeta_pos_of_mem hρ₀ hδ₀ hc₁ hsol h_in_all
  have hcurb_all := tan_half_ge_exp_inv hv hρ₀ hδ₀ hc₁ hsol h_in_all
  have hlyap := nonov_lyapunov_bound hv hc₂ hρ₀ hδ₀ hc₁ hsol h_in_all
  have hδ_all : ∀ t ∈ Ico 0 T,
      |δ t| ≤ 2 * Real.arctan R ∧ δ t ∈ Ioo 0 Real.pi ∧
        |γ t| ≤ Real.arctan R ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        0 < Real.cos (γ t) ∧ 0 < nonovZeta c₁ (ρ t) (δ t) (γ t) ∧
        polarCartY (ρ t) (δ t) ≤ 0 := fun t ht ↦ by
    obtain ⟨habsδ, _, habsγ, hγ_mem, hcosγ⟩ := hboot t ht
    have hδ_pos := (hcurb_all t ht).2.2
    rw [Real.sqrt_sq hR_nonneg] at habsδ habsγ
    exact ⟨habsδ, hδ_pos, habsγ, hγ_mem, hcosγ, hζ_all t ht,
      polarCartY_nonpos (hsol.rho_pos ht).le ⟨hδ_pos.1.le, hδ_pos.2⟩⟩
  have hB_const : ∀ t ∈ Ico 0 T, nonovB (δ t) (γ t) ^ 2 ≤ R ^ 2 := fun t ht ↦ by
    have hexp_le := exp_neg_div_le_exp_neg hβ₁_pos.le (hsol.rho_pos ht) hρ₀ (hlyap t ht).2
    exact (hlyap t ht).1.trans
      ((by gcongr : N₁ * Real.exp (-β₁ / (ρ t / ρ₀)) * nonovB δ₀ γ₀ ^ 2 ≤
        N₁ * Real.exp (-β₁) * nonovB δ₀ γ₀ ^ 2).trans_eq hR_sq.symm)
  have hω_ratio : ∀ t ∈ Ico 0 T,
      |nonovOmega v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
        v * N₂ * Real.exp (-β₂ / (ρ t / ρ₀)) * (1 + nonovB δ₀ γ₀ ^ 4) * nonovB δ₀ γ₀ := by
    intro t ht
    have hρt_pos := hsol.rho_pos ht
    have hB_unsq := nonovB_le_sqrt_mul_exp hN₁_pos.le hB0_nonneg (hlyap t ht).1
    have hB_N₁ : nonovB (δ t) (γ t) ^ 2 ≤ N₁ * nonovB δ₀ γ₀ ^ 2 := by
      have hexp_le_one : Real.exp (-β₁ / (ρ t / ρ₀)) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ₁_pos.le) (div_nonneg hρt_pos.le hρ₀.le))
      calc
        nonovB (δ t) (γ t) ^ 2 ≤ N₁ * Real.exp (-β₁ / (ρ t / ρ₀)) * nonovB δ₀ γ₀ ^ 2 :=
          (hlyap t ht).1
        _ ≤ N₁ * 1 * nonovB δ₀ γ₀ ^ 2 := by gcongr
        _ = N₁ * nonovB δ₀ γ₀ ^ 2 := by ring
    let m : ℝ := min c₁ (2 * c₂); let c₈ : ℝ := m / 8
    have hc₈_pos : 0 < c₈ := by dsimp only [c₈, m]; positivity
    have hexp_split : Real.exp (-(β₁ / 2) / (ρ t / ρ₀)) =
        Real.exp (-c₈ / ρ t) * Real.exp (-β₂ / (ρ t / ρ₀)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [β₁, β₂, c₈, m]
      rw [nonovBeta1_def, nonovBeta2_def]; field_simp [hρ₀.ne', hρt_pos.ne']; ring
    let C₄ : ℝ := 2 * max 1 (N₁ ^ 2)
    let A₂ : ℝ := 3 * c₁ + c₂ * (1 + ρ₀ ^ 2) * C₄
    let A₃ : ℝ := 2 * c₁ * c₂ * (1 + ρ₀ ^ 2) * C₄
    have habsorb : (1 / ρ t + A₂ / ρ t ^ 2 + A₃ / ρ t ^ 3) * Real.exp (-c₈ / ρ t) ≤
        8 / m + 128 * A₂ / m ^ 2 + 3072 * A₃ / m ^ 3 := by
      have hm1 := inv_mul_exp_neg_div_le hc₈_pos hρt_pos
      have hm2 := mul_le_mul_of_nonneg_left (inv_sq_mul_exp_neg_div_le hc₈_pos hρt_pos)
        (by dsimp only [A₂, C₄]; positivity : 0 ≤ A₂)
      have hm3 := mul_le_mul_of_nonneg_left (inv_cube_mul_exp_neg_div_le hc₈_pos hρt_pos)
        (by dsimp only [A₃, C₄]; positivity : 0 ≤ A₃)
      have hrew1 : (1 / ρ t + A₂ / ρ t ^ 2 + A₃ / ρ t ^ 3) * Real.exp (-c₈ / ρ t) =
          (1 / ρ t) * Real.exp (-c₈ / ρ t) + A₂ * ((1 / ρ t ^ 2) * Real.exp (-c₈ / ρ t)) +
            A₃ * ((1 / ρ t ^ 3) * Real.exp (-c₈ / ρ t)) := by ring
      have hrew2 : 1 / c₈ + A₂ * (2 / c₈ ^ 2) + A₃ * (6 / c₈ ^ 3) =
          8 / m + 128 * A₂ / m ^ 2 + 3072 * A₃ / m ^ 3 := by
        dsimp only [c₈]; field_simp [hm_pos.ne']; ring
      linarith
    have hN₂_ge : Real.sqrt N₁ * (8 / m + 128 * A₂ / m ^ 2 + 3072 * A₃ / m ^ 3) ≤ N₂ := by
      dsimp only [N₂, A₂, A₃, C₄, m]; rw [nonovN2_def]; exact le_max_right _ _
    have hpoly_nonneg : 0 ≤ 1 / ρ t + A₂ / ρ t ^ 2 + A₃ / ρ t ^ 3 := by
      dsimp only [A₂, A₃, C₄]; positivity
    have hω_raw := abs_nonovOmega_le hv.le hc₁_pos.le hc₂.le hρt_pos (hlyap t ht).2
      (h_in_all t ht).1 (hδ_all t ht).2.2.2.2.1 hB_N₁
    calc
      |nonovOmega v c₁ c₂ (ρ t) (δ t) (γ t)|
        ≤ v * (1 + nonovB δ₀ γ₀ ^ 4) * nonovB (δ t) (γ t) *
            (1 / ρ t + A₂ / ρ t ^ 2 + A₃ / ρ t ^ 3) := hω_raw
      _ ≤ v * (1 + nonovB δ₀ γ₀ ^ 4) *
            (Real.sqrt N₁ * Real.exp (-(β₁ / 2) / (ρ t / ρ₀)) * nonovB δ₀ γ₀) *
            (1 / ρ t + A₂ / ρ t ^ 2 + A₃ / ρ t ^ 3) := by gcongr
      _ = (Real.sqrt N₁ * ((1 / ρ t + A₂ / ρ t ^ 2 + A₃ / ρ t ^ 3) * Real.exp (-c₈ / ρ t))) *
            (v * Real.exp (-β₂ / (ρ t / ρ₀)) * (1 + nonovB δ₀ γ₀ ^ 4) * nonovB δ₀ γ₀) := by
          rw [hexp_split]; ring
      _ ≤ (Real.sqrt N₁ * (8 / m + 128 * A₂ / m ^ 2 + 3072 * A₃ / m ^ 3)) *
            (v * Real.exp (-β₂ / (ρ t / ρ₀)) * (1 + nonovB δ₀ γ₀ ^ 4) * nonovB δ₀ γ₀) := by gcongr
      _ ≤ N₂ * (v * Real.exp (-β₂ / (ρ t / ρ₀)) * (1 + nonovB δ₀ γ₀ ^ 4) * nonovB δ₀ γ₀) := by
          gcongr
      _ = v * N₂ * Real.exp (-β₂ / (ρ t / ρ₀)) * (1 + nonovB δ₀ γ₀ ^ 4) * nonovB δ₀ γ₀ := by
          ring
  have htan_const : ∀ t ∈ Ico 0 T,
      Real.tan (γ t) ^ 2 ≤ N₁ * Real.exp (-β₁) * nonovB δ₀ γ₀ ^ 2 := fun t ht ↦ by
    have htan_le : Real.tan (γ t) ^ 2 ≤ nonovB (δ t) (γ t) ^ 2 := by
      rw [nonovB_sq]; linarith [sq_nonneg (Real.tan (δ t / 2))]
    exact htan_le.trans ((hB_const t ht).trans_eq hR_sq)
  have hρ_lin : ∀ t ∈ Ico 0 T, ρ t ≤ ρ₀ * (1 - t / t₁) := by
    simpa only [t₁, nonovHorizon_def] using rho_le_linear_of_tan_sq_le hv hρ₀ (by positivity)
      hsol.rho_zero (fun t ht ↦ hsol.hasDerivWithinAt_rho ht)
      (fun t ht ↦ (hδ_all t ht).2.2.2.2.1) htan_const
  have hT_le : T ≤ t₁ := by
    by_contra hgt
    have ht₁_pos := nonovHorizon_pos hρ₀ hv hN₁_pos.le δ₀ γ₀ β₁
    have ht₁_mem : t₁ ∈ Ico 0 T := ⟨ht₁_pos.le, not_le.mp hgt⟩
    have h1 := hsol.rho_pos ht₁_mem; have h2 := hρ_lin t₁ ht₁_mem
    rw [div_self ht₁_pos.ne', sub_self, mul_zero] at h2; linarith
  refine ⟨hT_le, hδ_all, fun t ht ↦ ⟨(hlyap t ht).1, hω_ratio t ht⟩, fun t ht ↦ ?_⟩
  have ht_T : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hq_lin : ρ t / ρ₀ ≤ 1 - t / t₁ := (div_le_iff₀ hρ₀).mpr (by linarith [hρ_lin t ht_T])
  have hinv_le := one_div_le_one_div_of_le (div_pos (hsol.rho_pos ht_T) hρ₀) hq_lin
  have hexp_mon : ∀ {b : ℝ}, 0 ≤ b →
      Real.exp (-b / (ρ t / ρ₀)) ≤ Real.exp (-b / (1 - t / t₁)) := fun {b} hb ↦ by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonpos_left hinv_le (neg_nonpos.mpr hb)
    linarith [show -b * (1 / (ρ t / ρ₀)) = -b / (ρ t / ρ₀) by ring,
      show -b * (1 / (1 - t / t₁)) = -b / (1 - t / t₁) by ring]
  have hN₂_nonneg : 0 ≤ N₂ := hN₁_pos.le.trans (nonovN1_le_nonovN2 c₁ c₂ ρ₀)
  refine ⟨hρ_lin t ht_T, (hlyap t ht_T).1.trans ?_, (hω_ratio t ht_T).trans ?_,
    ⟨(hδ_all t ht_T).2.1.1.le, (hδ_all t ht_T).2.1.2⟩, (hδ_all t ht_T).2.2.2.2.2.2⟩
  · have hm := hexp_mon hβ₁_pos.le; gcongr
  · have hm := hexp_mon hβ₂_pos.le; gcongr

private lemma tendsto_exp_neg_div_zero {r : ℝ → ℝ} {b T : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hr_pos : ∀ t ∈ Ico 0 T, 0 < r t)
    (hr_tend : Tendsto r (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t ↦ Real.exp (-b / r t)) (𝓝[<] T) (𝓝 0) := by
  have hupper : Tendsto (fun t ↦ (1 / b) * r t) (𝓝[<] T) (𝓝 0) := by
    simpa only [mul_zero] using hr_tend.const_mul (1 / b)
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t _ ↦ Real.exp_nonneg _) ?_ hupper
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have hrt := hr_pos t ⟨ht.1.le, ht.2⟩
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (inv_mul_exp_neg_div_le hb hrt) hrt.le)
  field_simp [hrt.ne']

private lemma tendsto_delta_gamma_zero_of_tendsto_nonovB {δ γ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hδ : ∀ t ∈ Ico 0 T, δ t ∈ Ioo (-Real.pi) Real.pi)
    (hγ : ∀ t ∈ Ico 0 T, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hB : Tendsto (fun t ↦ nonovB (δ t) (γ t)) (𝓝[<] T) (𝓝 0)) :
    Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) := by
  have htan_half : Tendsto (fun t ↦ Real.tan (δ t / 2)) (𝓝[<] T) (𝓝 0) := squeeze_zero_norm'
    (eventually_nhdsWithin_of_forall fun t _ ↦ abs_tan_half_le_nonovB (δ t) (γ t)) hB
  have harctan_half : Tendsto (fun t ↦ 2 * Real.arctan (Real.tan (δ t / 2))) (𝓝[<] T) (𝓝 0) := by
    simpa only [Function.comp_def, Real.arctan_zero, mul_zero] using
      ((Real.continuous_arctan.tendsto 0).comp htan_half).const_mul 2
  have hδ_tend : Tendsto δ (𝓝[<] T) (𝓝 0) := by
    refine harctan_half.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    have ht_in := hδ t ⟨ht.1.le, ht.2⟩
    rw [Real.arctan_tan (by linarith [ht_in.1]) (by linarith [ht_in.2])]; ring
  have htanγ : Tendsto (fun t ↦ Real.tan (γ t)) (𝓝[<] T) (𝓝 0) := squeeze_zero_norm'
    (eventually_nhdsWithin_of_forall fun t _ ↦ abs_tan_gamma_le_nonovB (δ t) (γ t)) hB
  have harctanγ : Tendsto (fun t ↦ Real.arctan (Real.tan (γ t))) (𝓝[<] T) (𝓝 0) := by
    simpa only [Function.comp_def, Real.arctan_zero] using
      (Real.continuous_arctan.tendsto 0).comp htanγ
  refine ⟨hδ_tend, harctanγ.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  exact Real.arctan_tan (hγ t ⟨ht.1.le, ht.2⟩).1 (hγ t ⟨ht.1.le, ht.2⟩).2

private lemma contDiffOn_nonovClosedLoopVec (v c₁ c₂ : ℝ) :
    ContDiffOn ℝ 1 (polarClosedLoopVec (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂))
      {z : Fin 3 → ℝ | 0 < z 0 ∧ z 1 ∈ Ioo (-Real.pi) Real.pi ∧
        z 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} := by
  let Ω : Set (Fin 3 → ℝ) :=
    {z : Fin 3 → ℝ | 0 < z 0 ∧ z 1 ∈ Ioo (-Real.pi) Real.pi ∧
      z 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
  refine contDiffOn_polarClosedLoopVec (fun z hz ↦ hz.1.ne') contDiffOn_const ?_
  have hz0 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 0) Ω := (contDiffOn_pi.mp contDiffOn_id) 0
  have hz1 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 1) Ω := (contDiffOn_pi.mp contDiffOn_id) 1
  have hz2 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 2) Ω := (contDiffOn_pi.mp contDiffOn_id) 2
  have hsin1 := Real.contDiff_sin.contDiffOn.comp hz1 (mapsTo_univ _ _)
  have hcos1 := Real.contDiff_cos.contDiffOn.comp hz1 (mapsTo_univ _ _)
  have hsin2 := Real.contDiff_sin.contDiffOn.comp hz2 (mapsTo_univ _ _)
  have hcos2 := Real.contDiff_cos.contDiffOn.comp hz2 (mapsTo_univ _ _)
  have htan2 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ Real.tan (z 2)) Ω :=
    (hsin2.div hcos2 fun z hz ↦ (Real.cos_pos_of_mem_Ioo hz.2.2).ne').congr
      fun z _ ↦ Real.tan_eq_sin_div_cos (z 2)
  have htan_h : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ Real.tan (z 1 / 2)) Ω :=
    ((Real.contDiff_sin.contDiffOn.comp (hz1.div_const 2) (mapsTo_univ _ _)).div
      (Real.contDiff_cos.contDiffOn.comp (hz1.div_const 2) (mapsTo_univ _ _))
      fun z hz ↦ (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩).ne').congr
      fun z _ ↦ Real.tan_eq_sin_div_cos (z 1 / 2)
  have hζ : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ nonovZeta c₁ (z 0) (z 1) (z 2)) Ω :=
    htan2.add ((contDiffOn_const.div hz0 fun z hz ↦ hz.1.ne').mul hsin1)
  have hbar : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ nonovBarOmega c₁ c₂ (z 0) (z 1) (z 2)) Ω :=
    (contDiffOn_const.div hz0 fun z hz ↦ hz.1.ne').mul
      ((contDiffOn_const.mul (hsin1.add (hcos1.mul htan2))).add
        (((contDiffOn_const.mul (contDiffOn_const.add (hz0.pow 2))).mul
          ((contDiffOn_const.add (htan_h.pow 2)).pow 2)).mul hζ))
  exact (contDiffOn_const.div hz0 fun z hz ↦ hz.1.ne').mul (hsin2.add ((hcos2.pow 3).mul hbar))

/-- **Control-design formulation of nonovershooting curb-safe deadbeat parking**: for any
constant speed `0 < v`, initial state `ρ₀ > 0`, `δ₀ ∈ (0, π)`, `γ₀ ∈ (-π / 2, π / 2)`, gain
`c₁` satisfying `max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < c₁`, and `0 < c₂`, using the
explicit constants `β₁ = nonovBeta1 c₁ c₂ ρ₀`, `β₂ = nonovBeta2 c₁ c₂ ρ₀`,
`N₁ = nonovN1 c₁ c₂ ρ₀`, `N₂ = nonovN2 c₁ c₂ ρ₀`, and horizon
`t₁ = nonovHorizon ρ₀ δ₀ γ₀ v β₁ N₁`, there exist a unique maximal deadbeat parking horizon
`0 < T ≤ t₁` and a closed-loop trajectory `(ρ, δ, γ)` under `Papers.arxiv_2509_25571.nonovOmega`
such that
`(ρ, δ, γ, ω) → 0` as `t → T⁻`, `(ρ T, δ T, γ T) = (0, 0, 0)`, `δ t ∈ (0, π) ⊆ [0, π)`,
`polarCartY (ρ t) (δ t) ≤ 0`, and the linear-horizon distance, squared-norm, and steering decay
bounds hold on `[0, min t₁ T)`. -/
theorem dubins_nonovershoot_design {v ρ₀ δ₀ γ₀ c₁ c₂ : ℝ}
    (hv : 0 < v) (hρ₀ : 0 < ρ₀) (hδ₀ : δ₀ ∈ Ioo 0 Real.pi)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hc₁ : max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < c₁) (hc₂ : 0 < c₂) :
    let β₁ := nonovBeta1 c₁ c₂ ρ₀
    let β₂ := nonovBeta2 c₁ c₂ ρ₀
    let N₁ := nonovN1 c₁ c₂ ρ₀
    let N₂ := nonovN2 c₁ c₂ ρ₀
    let t₁ := nonovHorizon ρ₀ δ₀ γ₀ v β₁ N₁
    ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
      0 < T ∧ T ≤ t₁ ∧
      IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ ∧
      (∀ t ∈ Ico 0 T, δ t ∈ Ioo 0 Real.pi ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        polarCartY (ρ t) (δ t) ≤ 0) ∧
      Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t ↦ nonovOmega v c₁ c₂ (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) ∧
      ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 ∧
      (∀ (T' : ℝ) (ρ' δ' γ' : ℝ → ℝ), 0 < T' →
        IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ' δ' γ' →
        (∀ t ∈ Ico 0 T',
          δ' t ∈ Ioo (-Real.pi) Real.pi ∧ γ' t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
        T' ≤ T ∧ EqOn ρ' ρ (Ico 0 T') ∧ EqOn δ' δ (Ico 0 T') ∧ EqOn γ' γ (Ico 0 T')) ∧
      ∀ t ∈ Ico 0 (min t₁ T),
        ρ t ≤ ρ₀ * (1 - t / t₁) ∧
        nonovB (δ t) (γ t) ^ 2 ≤ N₁ * Real.exp (-β₁ / (1 - t / t₁)) * nonovB δ₀ γ₀ ^ 2 ∧
        |nonovOmega v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
          v * N₂ * Real.exp (-β₂ / (1 - t / t₁)) * (1 + nonovB δ₀ γ₀ ^ 4) * nonovB δ₀ γ₀ ∧
        δ t ∈ Ico 0 Real.pi ∧ polarCartY (ρ t) (δ t) ≤ 0 := by
  intro β₁ β₂ N₁ N₂ t₁
  have hc₁_pos : 0 < c₁ := (le_max_left _ _).trans_lt hc₁
  have hm_pos : 0 < min c₁ (2 * c₂) := lt_min hc₁_pos (by linarith)
  have hβ₁_pos : 0 < β₁ := div_pos hm_pos (by positivity)
  have hβ₂_pos : 0 < β₂ := nonovBeta2_pos hc₁_pos hc₂ hρ₀
  have hN₁_pos : 0 < N₁ := nonovN1_pos hc₁_pos hc₂ hρ₀
  let R : ℝ := Real.sqrt N₁ * Real.exp (-β₁ / 2) * nonovB δ₀ γ₀
  let Kδγ : Set (ℝ × ℝ) :=
    Icc (-(2 * Real.arctan R)) (2 * Real.arctan R) ×ˢ Icc (-Real.arctan R) (Real.arctan R)
  have hK_sub : Kδγ ⊆ Ioo (-Real.pi) Real.pi ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rintro ⟨d, g⟩ ⟨hd, hg⟩
    have harctan_lt : Real.arctan R < Real.pi / 2 := Real.arctan_lt_pi_div_two R
    exact ⟨⟨by linarith [hd.1], by linarith [hd.2]⟩, ⟨by linarith [hg.1], by linarith [hg.2]⟩⟩
  have hδ₀_open : δ₀ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hδ₀.1, Real.pi_pos], hδ₀.2⟩
  obtain ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, hmem, htend_ρ, hρT, hδT, hγT, hmax⟩ :=
    exists_maximal_closedLoopPolarSol isOpen_Ioo (contDiffOn_nonovClosedLoopVec v c₁ c₂)
      hρ₀ hδ₀_open hγ₀ (fun _ _ ↦ hv) (isCompact_Icc.prod isCompact_Icc) hK_sub
      (nonovHorizon_pos hρ₀ hv hN₁_pos.le δ₀ γ₀ β₁) fun T' ρ' δ' γ' _ hsol' _ ↦ by
        obtain ⟨hT'_le, h_all, _, _⟩ := dubins_nonovershoot_apriori hv hc₂ hρ₀ hδ₀ hγ₀ hc₁ hsol'
        exact ⟨hT'_le, fun t ht ↦ ⟨abs_le.mp (h_all t ht).1, abs_le.mp (h_all t ht).2.2.1⟩⟩
  obtain ⟨_, h_all, hratios, hbounds⟩ := dubins_nonovershoot_apriori hv hc₂ hρ₀ hδ₀ hγ₀ hc₁ hsol
  have hq_pos : ∀ t ∈ Ico 0 T, 0 < ρ t / ρ₀ := fun t ht ↦ div_pos (hsol.rho_pos ht) hρ₀
  have hq_tend : Tendsto (fun t ↦ ρ t / ρ₀) (𝓝[<] T) (𝓝 0) := by
    simpa only [zero_div] using htend_ρ.div_const ρ₀
  have hB_tend : Tendsto (fun t ↦ nonovB (δ t) (γ t)) (𝓝[<] T) (𝓝 0) := by
    have hexp_half := tendsto_exp_neg_div_zero hT_pos (half_pos hβ₁_pos) hq_pos hq_tend
    have hupper : Tendsto
        (fun t ↦ Real.sqrt N₁ * Real.exp (-(β₁ / 2) / (ρ t / ρ₀)) * nonovB δ₀ γ₀)
        (𝓝[<] T) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (hexp_half.const_mul (Real.sqrt N₁)).mul_const (nonovB δ₀ γ₀)
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t _ ↦ nonovB_nonneg (δ t) (γ t))
      ?_ hupper
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
    exact nonovB_le_sqrt_mul_exp hN₁_pos.le (nonovB_nonneg δ₀ γ₀) (hratios t ⟨ht.1.le, ht.2⟩).1
  obtain ⟨hδ_tend, hγ_tend⟩ :=
    tendsto_delta_gamma_zero_of_tendsto_nonovB hT_pos (fun t ht ↦ (hmem t ht).1)
      (fun t ht ↦ (hmem t ht).2) hB_tend
  have hω_tend : Tendsto (fun t ↦ nonovOmega v c₁ c₂ (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) := by
    have hexp2 := tendsto_exp_neg_div_zero hT_pos hβ₂_pos hq_pos hq_tend
    have hupper : Tendsto
        (fun t ↦ v * N₂ * Real.exp (-β₂ / (ρ t / ρ₀)) * (1 + nonovB δ₀ γ₀ ^ 4) * nonovB δ₀ γ₀)
        (𝓝[<] T) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((hexp2.const_mul (v * N₂)).mul_const (1 + nonovB δ₀ γ₀ ^ 4)).mul_const (nonovB δ₀ γ₀)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht using (hratios t ⟨ht.1.le, ht.2⟩).2
  exact ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol,
    fun t ht ↦ ⟨(h_all t ht).2.1, (h_all t ht).2.2.2.1, (h_all t ht).2.2.2.2.2.2⟩,
    htend_ρ, hδ_tend, hγ_tend, hω_tend, hρT, hδT, hγT, hmax, hbounds⟩

/-- **Half-global nonovershooting curb-safe finite-time deadbeat parking**: for any `0 < c₁`,
`0 < c₂`, and `0 < ρ₀`, there exist uniform decay rates `β₁ ≥ β₂ > 0` and prefactors `N₂ ≥ N₁ > 0`
such that for all constant speeds `0 < v`, initial polar angles `δ₀ ∈ (0, π)`, and line-of-sight
angles `γ₀ ∈ (-π / 2, π / 2)` satisfying `max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < c₁`,
there exist a unique maximal deadbeat parking horizon `0 < T ≤ nonovHorizon ρ₀ δ₀ γ₀ v β₁ N₁`
and a closed-loop trajectory `(ρ, δ, γ)` under `Papers.arxiv_2509_25571.nonovOmega` with `(ρ, δ,
γ, ω) → 0` as
`t → T⁻`, `(ρ T, δ T, γ T) = 0`, `δ t ∈ (0, π) ⊆ [0, π)`, `polarCartY (ρ t) (δ t) ≤ 0`, and
linear-horizon distance, squared-norm, and steering decay bounds on `[0, min t₁ T)`. -/
theorem dubins_nonovershoot {c₁ c₂ ρ₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρ₀ : 0 < ρ₀) :
    ∃ β₁ β₂ N₁ N₂ : ℝ,
      β₁ ≥ β₂ ∧ β₂ > 0 ∧ N₂ ≥ N₁ ∧ N₁ > 0 ∧
      ∀ {v : ℝ}, 0 < v →
        ∀ (δ₀ γ₀ : ℝ),
          δ₀ ∈ Ioo 0 Real.pi → γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
          max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < c₁ →
          ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
            0 < T ∧ T ≤ nonovHorizon ρ₀ δ₀ γ₀ v β₁ N₁ ∧
            IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ ∧
            (∀ t ∈ Ico 0 T, δ t ∈ Ioo 0 Real.pi ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
              polarCartY (ρ t) (δ t) ≤ 0) ∧
            Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) ∧
            Tendsto (fun t ↦ nonovOmega v c₁ c₂ (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) ∧
            ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 ∧
            (∀ (T' : ℝ) (ρ' δ' γ' : ℝ → ℝ), 0 < T' →
              IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ' δ' γ' →
              (∀ t ∈ Ico 0 T',
                δ' t ∈ Ioo (-Real.pi) Real.pi ∧ γ' t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
              T' ≤ T ∧ EqOn ρ' ρ (Ico 0 T') ∧ EqOn δ' δ (Ico 0 T') ∧ EqOn γ' γ (Ico 0 T')) ∧
            ∀ t ∈ Ico 0 (min (nonovHorizon ρ₀ δ₀ γ₀ v β₁ N₁) T),
              ρ t ≤ ρ₀ * (1 - t / nonovHorizon ρ₀ δ₀ γ₀ v β₁ N₁) ∧
              nonovB (δ t) (γ t) ^ 2 ≤
                N₁ * Real.exp (-β₁ / (1 - t / nonovHorizon ρ₀ δ₀ γ₀ v β₁ N₁)) *
                  nonovB δ₀ γ₀ ^ 2 ∧
              |nonovOmega v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
                v * N₂ * Real.exp (-β₂ / (1 - t / nonovHorizon ρ₀ δ₀ γ₀ v β₁ N₁)) *
                  (1 + nonovB δ₀ γ₀ ^ 4) * nonovB δ₀ γ₀ ∧
              δ t ∈ Ico 0 Real.pi ∧ polarCartY (ρ t) (δ t) ≤ 0 := by
  refine ⟨nonovBeta1 c₁ c₂ ρ₀, nonovBeta2 c₁ c₂ ρ₀, nonovN1 c₁ c₂ ρ₀, nonovN2 c₁ c₂ ρ₀,
    nonovBeta2_le_nonovBeta1 hc₁ hc₂ hρ₀, nonovBeta2_pos hc₁ hc₂ hρ₀,
    nonovN1_le_nonovN2 c₁ c₂ ρ₀, nonovN1_pos hc₁ hc₂ hρ₀,
    fun hv δ₀ γ₀ hδ₀ hγ₀ hgain ↦ dubins_nonovershoot_design hv hρ₀ hδ₀ hγ₀ hgain hc₂⟩

/-- Concrete intended-domain witness for `Papers.arxiv_2509_25571.dubins_nonovershoot` at
`(v, ρ₀, δ₀, γ₀, c₁, c₂) = (1 / 2, 1, π / 2, -π / 4, 2, 1)`. -/
theorem dubins_nonovershoot_witness :
    ∃ (β₁ β₂ N₁ N₂ T : ℝ) (ρ δ γ : ℝ → ℝ),
      β₁ ≥ β₂ ∧ β₂ > 0 ∧ N₂ ≥ N₁ ∧ N₁ > 0 ∧
      0 < T ∧ T ≤ nonovHorizon 1 (Real.pi / 2) (-(Real.pi / 4)) (1 / 2) β₁ N₁ ∧
      IsClosedLoopPolarSolOn (fun _ _ _ ↦ (1 / 2 : ℝ))
        (nonovOmega (1 / 2) 2 1) 1 (Real.pi / 2) (-(Real.pi / 4)) T ρ δ γ ∧
      (∀ t ∈ Ico 0 T, δ t ∈ Ioo 0 Real.pi ∧ polarCartY (ρ t) (δ t) ≤ 0) ∧
      Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t ↦ nonovOmega (1 / 2) 2 1 (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) ∧
      ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 := by
  have hgain : max 0 (-(1 * Real.tan (-(Real.pi / 4)) / Real.sin (Real.pi / 2))) < (2 : ℝ) := by
    rw [Real.tan_neg, Real.tan_pi_div_four, Real.sin_pi_div_two]; norm_num
  obtain ⟨β₁, β₂, N₁, N₂, hβ, hβ₂, hN, hN₁, hall⟩ :=
    dubins_nonovershoot (c₁ := 2) (c₂ := 1) (ρ₀ := 1) (by norm_num) one_pos one_pos
  obtain ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, hsafe, hρ, hδ, hγ, hω, hρT, hδT, hγT, _, _⟩ :=
    hall (v := 1 / 2) (by norm_num) (Real.pi / 2) (-(Real.pi / 4))
      ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hgain
  exact ⟨β₁, β₂, N₁, N₂, T, ρ, δ, γ, hβ, hβ₂, hN, hN₁, hT_pos, hT_le, hsol,
    fun t ht ↦ ⟨(hsafe t ht).1, (hsafe t ht).2.2⟩, hρ, hδ, hγ, hω, hρT, hδT, hγT⟩

/-- **Sharpness of $\rho_0$-dependent exponential decay rates**: for `(v, c₁, c₂) = (1, 1, 1)`,
there do not exist $\rho_0$-independent constants `β₁ ≥ β₂ > 0` such that for every `ρ₀ > 0` some
`N₂ ≥ N₁ > 0` makes the linear-horizon squared-norm bound
`nonovB (δ t) (γ t) ^ 2 ≤ N₁ * exp (-β₁ / (1 - t / t₁)) * nonovB δ₀ γ₀ ^ 2`
hold across all initial angles `δ₀ ∈ (0, π)`, `γ₀ ∈ (-π / 2, π / 2)` satisfying
`max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < 1` and all maximal closed-loop trajectories of
`Papers.arxiv_2509_25571.nonovOmega 1 1 1`. -/
theorem not_exists_rho0_indep_beta_nonov :
    ¬ ∃ β₁ β₂ : ℝ, β₁ ≥ β₂ ∧ β₂ > 0 ∧
      ∀ ρ₀ : ℝ, 0 < ρ₀ →
        ∃ N₁ N₂ : ℝ, N₂ ≥ N₁ ∧ N₁ > 0 ∧
          ∀ (δ₀ γ₀ : ℝ),
            δ₀ ∈ Ioo 0 Real.pi → γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
            max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < 1 →
            ∀ (T : ℝ) (ρ δ γ : ℝ → ℝ),
              IsClosedLoopPolarSolOn (fun _ _ _ ↦ (1 : ℝ)) (nonovOmega 1 1 1)
                ρ₀ δ₀ γ₀ T ρ δ γ →
              (∀ t ∈ Ico 0 T,
                δ t ∈ Ioo (-Real.pi) Real.pi ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
              Tendsto ρ (𝓝[<] T) (𝓝 0) →
              ∀ t ∈ Ico 0 (min (nonovHorizon ρ₀ δ₀ γ₀ 1 β₁ N₁) T),
                nonovB (δ t) (γ t) ^ 2 ≤
                  N₁ * Real.exp (-β₁ / (1 - t / nonovHorizon ρ₀ δ₀ γ₀ 1 β₁ N₁)) *
                    nonovB δ₀ γ₀ ^ 2 := by
  rintro ⟨β₁, β₂, hβ, hβ₂_pos, hforall_ρ₀⟩
  have hβ₁_pos : 0 < β₁ := hβ₂_pos.trans_le hβ
  have hρ₀_pos : 0 < 4 / β₁ := div_pos (by norm_num) hβ₁_pos
  obtain ⟨N₁, _, _, hN₁_pos, hclaim⟩ := hforall_ρ₀ (4 / β₁) hρ₀_pos
  obtain ⟨ρ₀, hρ₀_def⟩ : ∃ r : ℝ, r = 4 / β₁ := ⟨4 / β₁, rfl⟩
  rw [← hρ₀_def] at hρ₀_pos hclaim
  obtain ⟨ε, hε_def⟩ : ∃ e : ℝ, e = min (1 / 2) (β₁ / (4 * (N₁ + 1))) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_def]; exact lt_min (by norm_num) (by positivity)
  have hε_small : ε ≤ β₁ / (4 * (N₁ + 1)) := hε_def ▸ min_le_right _ _
  obtain ⟨τ, hτ_def⟩ : ∃ s : ℝ, s = Real.sqrt ((ε / 3) / (N₁ * Real.exp (-β₁))) := ⟨_, rfl⟩
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hτ_sq : τ ^ 2 = (ε / 3) / (N₁ * Real.exp (-β₁)) := by
    rw [hτ_def]; exact Real.sq_sqrt (by positivity)
  obtain ⟨δ₀, hδ₀_def⟩ : ∃ d : ℝ, d = 2 * Real.arctan τ := ⟨_, rfl⟩
  have hδ₀_mem : δ₀ ∈ Ioo 0 Real.pi := by
    rw [hδ₀_def]
    have h1 : 0 < Real.arctan τ := by
      simpa only [Real.arctan_zero] using Real.arctan_strictMono hτ_pos
    exact ⟨by linarith, by linarith [Real.arctan_lt_pi_div_two τ]⟩
  have hγ₀_mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_lt_zero.mpr (half_pos Real.pi_pos), half_pos Real.pi_pos⟩
  have hgain0 : max 0 (-(ρ₀ * Real.tan 0 / Real.sin δ₀)) < 1 := by
    rw [Real.tan_zero, mul_zero, zero_div, neg_zero, max_self]; exact one_pos
  obtain ⟨T, ρ, δ, γ, hT_pos, _, hsol, hsafe, htend_ρ, _, _, _, _, _, _, _, _⟩ :=
    dubins_nonovershoot_design (v := 1) one_pos hρ₀_pos hδ₀_mem hγ₀_mem hgain0 one_pos
  have h_in : ∀ s ∈ Ico 0 T,
      δ s ∈ Ioo (-Real.pi) Real.pi ∧ γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun s hs ↦
    ⟨⟨by linarith [(hsafe s hs).1.1, Real.pi_pos], (hsafe s hs).1.2⟩, (hsafe s hs).2.1⟩
  have hρ_lower : ∀ s ∈ Ico 0 T, ρ₀ - s ≤ ρ s := fun s hs ↦ by
    have h :=
      rho_ge_sub_mul zero_le_one hsol.rho_zero (fun u hu ↦ hsol.hasDerivWithinAt_rho hu) s hs
    linarith
  have hρ₀_le_T : ρ₀ ≤ T := by
    have hle := le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds) htend_ρ
      (by filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs using hρ_lower s ⟨hs.1.le, hs.2⟩)
    linarith
  obtain ⟨t₁, ht₁_def⟩ : ∃ h : ℝ, h = nonovHorizon ρ₀ δ₀ 0 1 β₁ N₁ := ⟨_, rfl⟩
  have htan_δ0 : Real.tan (δ₀ / 2) = τ := by
    rw [hδ₀_def, show 2 * Real.arctan τ / 2 = Real.arctan τ by ring, Real.tan_arctan]
  have hB0_sq : nonovB δ₀ 0 ^ 2 = τ ^ 2 := by
    rw [nonovB_sq, htan_δ0, Real.tan_zero, zero_pow two_ne_zero, add_zero]
  have ht₁_eq : t₁ = ρ₀ * Real.sqrt (1 + ε / 3) := by
    rw [ht₁_def, nonovHorizon_def, div_one, hB0_sq, hτ_sq]
    congr 2; field_simp [hN₁_pos.ne', (Real.exp_pos (-β₁)).ne']
  have hρ₀_le_t₁ : ρ₀ ≤ t₁ := by
    rw [ht₁_eq]; nlinarith [Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ 1 + ε / 3)]
  have ht₁_le : t₁ ≤ ρ₀ * (1 + ε / 3) := by
    rw [ht₁_eq]
    have hsqrt_le : Real.sqrt (1 + ε / 3) ≤ 1 + ε / 3 :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt (by linarith)]; nlinarith) (by linarith)
    exact mul_le_mul_of_nonneg_left hsqrt_le hρ₀_pos.le
  obtain ⟨t, ht_def⟩ : ∃ u : ℝ, u = ρ₀ * (1 - ε) := ⟨_, rfl⟩
  have ht_pos : 0 < t := by
    have hε_half : ε ≤ 1 / 2 := hε_def ▸ min_le_left _ _
    rw [ht_def]; exact mul_pos hρ₀_pos (by linarith)
  have ht_lt_ρ₀ : t < ρ₀ := by rw [ht_def]; nlinarith
  have ht_mem_T : t ∈ Ico 0 T := ⟨ht_pos.le, ht_lt_ρ₀.trans_le hρ₀_le_T⟩
  have hupper := hclaim δ₀ 0 hδ₀_mem hγ₀_mem hgain0 T ρ δ γ hsol h_in htend_ρ t
    ⟨ht_pos.le, ht_lt_ρ₀.trans_le (ht₁_def ▸ le_min hρ₀_le_t₁ hρ₀_le_T)⟩
  rw [← ht₁_def, hB0_sq] at hupper
  have hu_low := (tan_half_ge_exp_inv one_pos hρ₀_pos hδ₀_mem hgain0 hsol h_in t ht_mem_T).1
  rw [htan_δ0, one_mul] at hu_low
  have hρt_ge : ρ₀ * ε ≤ ρ t := by linarith [hρ_lower t ht_mem_T]
  have hexp_low : Real.exp (-β₁ / (2 * ε)) ≤ Real.exp (2 * (1 / ρ₀ - 1 / ρ t)) := by
    apply Real.exp_le_exp.mpr
    have hinv_le := one_div_le_one_div_of_le (mul_pos hρ₀_pos hε_pos) hρt_ge
    have hrew : -2 / (ρ₀ * ε) = -β₁ / (2 * ε) := by
      rw [hρ₀_def]; field_simp [hβ₁_pos.ne', hε_pos.ne']; ring
    linarith [show 0 ≤ 2 / ρ₀ by positivity,
      show 2 * (1 / ρ₀ - 1 / ρ t) = 2 / ρ₀ - 2 * (1 / ρ t) by ring,
      show -2 * (1 / (ρ₀ * ε)) = -2 / (ρ₀ * ε) by ring]
  have hB_low : τ ^ 2 * Real.exp (-β₁ / (2 * ε)) ≤ nonovB (δ t) (γ t) ^ 2 := by
    have hsq_u : (τ * Real.exp (1 / ρ₀ - 1 / ρ t)) ^ 2 ≤ Real.tan (δ t / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hu_low 2
    have hexp_sq : Real.exp (1 / ρ₀ - 1 / ρ t) ^ 2 = Real.exp (2 * (1 / ρ₀ - 1 / ρ t)) := by
      rw [← Real.exp_nat_mul]; push_cast; rfl
    rw [mul_pow, hexp_sq] at hsq_u
    have hB_ge : Real.tan (δ t / 2) ^ 2 ≤ nonovB (δ t) (γ t) ^ 2 := by
      rw [nonovB_sq]; linarith [sq_nonneg (Real.tan (γ t))]
    exact (mul_le_mul_of_nonneg_left hexp_low (sq_nonneg τ)).trans (hsq_u.trans hB_ge)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hρ₀_pos hρ₀_le_t₁
  have h1mt_pos : 0 < 1 - t / t₁ := by
    linarith [(div_lt_one ht₁_pos).mpr (ht_lt_ρ₀.trans_le hρ₀_le_t₁)]
  have h1mt_le : 1 - t / t₁ ≤ 4 * ε / 3 := by
    rw [show 1 - t / t₁ = (t₁ - t) / t₁ by field_simp [ht₁_pos.ne']]
    calc
      (t₁ - t) / t₁ ≤ (ρ₀ * (4 * ε / 3)) / t₁ :=
        div_le_div_of_nonneg_right (by linarith) ht₁_pos.le
      _ ≤ (ρ₀ * (4 * ε / 3)) / ρ₀ :=
        div_le_div_of_nonneg_left (by positivity) hρ₀_pos hρ₀_le_t₁
      _ = 4 * ε / 3 := mul_div_cancel_left₀ _ hρ₀_pos.ne'
  have hexp_high : Real.exp (-β₁ / (1 - t / t₁)) ≤ Real.exp (-3 * β₁ / (4 * ε)) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonpos_left (one_div_le_one_div_of_le h1mt_pos h1mt_le)
      (neg_nonpos.mpr hβ₁_pos.le)
    have hrew : -β₁ * (1 / (4 * ε / 3)) = -3 * β₁ / (4 * ε) := by field_simp [hε_pos.ne']
    linarith [show -β₁ * (1 / (1 - t / t₁)) = -β₁ / (1 - t / t₁) by ring]
  have hupper' : nonovB (δ t) (γ t) ^ 2 ≤ N₁ * Real.exp (-3 * β₁ / (4 * ε)) * τ ^ 2 :=
    hupper.trans (by gcongr)
  have hgap : Real.exp (-β₁ / (2 * ε)) ≤ N₁ * Real.exp (-3 * β₁ / (4 * ε)) :=
    le_of_mul_le_mul_right (by linarith [hB_low.trans hupper']) (sq_pos_of_pos hτ_pos)
  have hm := mul_le_mul_of_nonneg_right hgap (Real.exp_nonneg (3 * β₁ / (4 * ε)))
  have hlhs : Real.exp (-β₁ / (2 * ε)) * Real.exp (3 * β₁ / (4 * ε)) = Real.exp (β₁ / (4 * ε)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hε_pos.ne']; ring
  have hrhs : N₁ * Real.exp (-3 * β₁ / (4 * ε)) * Real.exp (3 * β₁ / (4 * ε)) = N₁ := by
    rw [mul_assoc, ← Real.exp_add, show -3 * β₁ / (4 * ε) + 3 * β₁ / (4 * ε) = 0 by ring,
      Real.exp_zero, mul_one]
  have hexp_le : Real.exp (β₁ / (4 * ε)) ≤ N₁ := by linarith
  have hlin : N₁ + 1 ≤ β₁ / (4 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hε_small (show 0 ≤ 4 * (N₁ + 1) by positivity)
    have hrew : β₁ / (4 * (N₁ + 1)) * (4 * (N₁ + 1)) = β₁ := by
      field_simp [(by positivity : 4 * (N₁ + 1) ≠ 0)]
    linarith
  linarith [Real.add_one_le_exp (β₁ / (4 * ε))]

/-- **Uniform-gain refutation for the curb-safety gain condition**: for any fixed initial radius
`0 < ρ₀`, no single constant `c₁ : ℝ` satisfies `max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < c₁`
across all initial angles `δ₀ ∈ (0, π)` and `γ₀ ∈ (-π / 2, π / 2)`. -/
theorem not_exists_uniform_c1_nonov {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ¬ ∃ c₁ : ℝ, ∀ δ₀ ∈ Ioo 0 Real.pi,
      ∀ γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        max 0 (-(ρ₀ * Real.tan γ₀ / Real.sin δ₀)) < c₁ := by
  rintro ⟨c₁, hc₁⟩
  let r : ℝ := (max c₁ 0 + 1) / ρ₀
  let γ₀ : ℝ := -Real.arctan r
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hmemδ : Real.pi / 2 ∈ Ioo 0 Real.pi :=
    ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hmemγ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have ha := Real.arctan_lt_pi_div_two r
    have ha_pos : 0 < Real.arctan r := by
      simpa only [Real.arctan_zero] using Real.arctan_strictMono hr_pos
    exact ⟨by dsimp [γ₀]; linarith, by dsimp [γ₀]; linarith⟩
  have hlt := hc₁ (Real.pi / 2) hmemδ γ₀ hmemγ
  have htan : Real.tan γ₀ = -r := by dsimp [γ₀]; rw [Real.tan_neg, Real.tan_arctan]
  rw [htan, Real.sin_pi_div_two, div_one] at hlt
  have hval : -(ρ₀ * -r) = max c₁ 0 + 1 := by dsimp [r]; field_simp [hρ₀.ne']
  linarith [le_max_left c₁ 0, le_max_right 0 (-(ρ₀ * -r))]

/-- **Interior finite-time curb violation when the gain condition fails**: for any fixed gains
`c₁, c₂ : ℝ`, speed `0 < v`, and initial radius `0 < ρ₀`, there exist initial angles
`δ₀ ∈ (0, π)` and `γ₀ ∈ (-π / 2, π / 2)` together with a smooth closed-loop trajectory
`(ρ, δ, γ)` under `Papers.arxiv_2509_25571.nonovOmega v c₁ c₂` on `[0, T)` (`0 < T`) staying in
`(-π, π) × (-π / 2, π / 2)` and reaching an interior time `t ∈ [0, T)` with `t < ρ₀ / v` where
`δ t ∈ (-π, 0)` and `0 < polarCartY (ρ t) (δ t)` (entering the half-plane `y > 0`). -/
theorem exists_curb_violation_of_fixed_c1 {v ρ₀ : ℝ} (c₁ c₂ : ℝ)
    (hv : 0 < v) (hρ₀ : 0 < ρ₀) :
    ∃ (δ₀ : ℝ), δ₀ ∈ Ioo 0 Real.pi ∧
      ∃ (γ₀ : ℝ), γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
          0 < T ∧
          IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ ∧
          (∀ t ∈ Ico 0 T, δ t ∈ Ioo (-Real.pi) Real.pi ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
          ∃ t ∈ Ico 0 T, t < ρ₀ / v ∧ δ t ∈ Ioo (-Real.pi) 0 ∧ 0 < polarCartY (ρ t) (δ t) := by
  let Ω : Set (Fin 3 → ℝ) :=
    {z : Fin 3 → ℝ | 0 < z 0 ∧ z 1 ∈ Ioo (-Real.pi) Real.pi ∧
      z 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
  have hΩ_open : IsOpen Ω :=
    (isOpen_Ioi.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))
  let F := polarClosedLoopVec (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂)
  have hvec : ContDiffOn ℝ 1 F Ω := contDiffOn_nonovClosedLoopVec v c₁ c₂
  let γ₀ : ℝ := -(Real.pi / 4)
  have hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by dsimp [γ₀]; linarith [Real.pi_pos], by dsimp [γ₀]; linarith [Real.pi_pos]⟩
  let zCenter : Fin 3 → ℝ := ![ρ₀, 0, γ₀]
  have hzC : zCenter ∈ Ω := ⟨hρ₀, ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩, hγ₀⟩
  have hsinγ0_neg : Real.sin γ₀ < 0 := by
    have hp : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rw [show γ₀ = -(Real.pi / 4) by rfl, Real.sin_neg]; linarith
  let κ : ℝ := -((v / ρ₀) * Real.sin γ₀) / 2
  have hκ_pos : 0 < κ := half_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos hv hρ₀) hsinγ0_neg))
  have hcont_F1 : ContinuousAt (fun z : Fin 3 → ℝ ↦ F z 1) zCenter :=
    (continuous_apply 1).continuousAt.comp (hvec.continuousOn.continuousAt (hΩ_open.mem_nhds hzC))
  have hF1_center : F zCenter 1 = -2 * κ := by dsimp [F, κ, zCenter]; ring
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp hcont_F1 κ hκ_pos
  let Ω' : Set (Fin 3 → ℝ) := Ω ∩ ball zCenter η
  have hΩ'_open : IsOpen Ω' := hΩ_open.inter isOpen_ball
  have hzC' : zCenter ∈ Ω' := ⟨hzC, mem_ball_self hη_pos⟩
  have hv_lip' : LocallyLipschitzOn Ω' F := fun z hz ↦ by
    obtain ⟨K, s, hs, hlip⟩ :=
      ((hvec z hz.1).contDiffAt (hΩ_open.mem_nhds hz.1)).exists_lipschitzOnWith
    exact ⟨K, s, nhdsWithin_le_nhds hs, hlip⟩
  obtain ⟨r, hr_pos, T₀, hT₀_pos, hball_sub, hex_ball⟩ :=
    exists_ball_localForwardODESol hΩ'_open hv_lip' hzC'
  let T : ℝ := min T₀ (ρ₀ / (2 * v))
  have hT_pos : 0 < T := lt_min hT₀_pos (div_pos hρ₀ (by linarith))
  have hT_le_T₀ : T ≤ T₀ := min_le_left _ _
  have hT_lt_rad : T < ρ₀ / v :=
    (min_le_right T₀ (ρ₀ / (2 * v))).trans_lt (by field_simp [hv.ne']; linarith)
  let δ₀ : ℝ := min (κ * T / 2) (min (r / 2) (Real.pi / 2))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (half_pos (mul_pos hκ_pos hT_pos)) (lt_min (half_pos hr_pos) (half_pos Real.pi_pos))
  have hδ₀_mem : δ₀ ∈ Ioo 0 Real.pi :=
    ⟨hδ₀_pos, (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos))⟩
  let z₀ : Fin 3 → ℝ := ![ρ₀, δ₀, γ₀]
  have hz₀_ball : z₀ ∈ closedBall zCenter r := by
    rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hr_pos.le]
    intro i; fin_cases i
    · change ‖ρ₀ - ρ₀‖ ≤ r; rw [sub_self, norm_zero]; exact hr_pos.le
    · change ‖δ₀ - 0‖ ≤ r
      rw [sub_zero, Real.norm_eq_abs, abs_of_pos hδ₀_pos]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (half_lt_self hr_pos).le)
    · change ‖γ₀ - γ₀‖ ≤ r; rw [sub_self, norm_zero]; exact hr_pos.le
  obtain ⟨z, hz_sol⟩ := hex_ball z₀ hz₀_ball
  have hz_mem_Ω : ∀ t ∈ Icc 0 T₀, z t ∈ Ω := fun t ht ↦ (hball_sub (hz_sol.mem_domain ht)).1
  have hF1_le : ∀ t ∈ Icc 0 T₀, F (z t) 1 ≤ -κ := fun t ht ↦ by
    have hdist : dist (F (z t) 1) (F zCenter 1) < κ :=
      hη_ball (hball_sub (hz_sol.mem_domain ht)).2
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.2, hF1_center]
  let ρ : ℝ → ℝ := fun t ↦ z t 0
  let δ : ℝ → ℝ := fun t ↦ z t 1
  let γ : ℝ → ℝ := fun t ↦ z t 2
  have hsub_T : Ico 0 T ⊆ Icc 0 T₀ := Ico_subset_Icc_self.trans (Icc_subset_Icc_right hT_le_T₀)
  have hsol_polar :
      IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (nonovOmega v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ := by
    refine ⟨congr_fun hz_sol.apply_zero 0, congr_fun hz_sol.apply_zero 1,
      congr_fun hz_sol.apply_zero 2, hT_pos,
      fun t ht ↦ (hz_mem_Ω t (hsub_T ht)).1, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa only [F, polarClosedLoopVec_zero] using
        ((hasDerivWithinAt_pi.mp (hz_sol.hasDerivWithinAt (hsub_T ht))) 0).mono hsub_T
    · simpa only [F, polarClosedLoopVec_one] using
        ((hasDerivWithinAt_pi.mp (hz_sol.hasDerivWithinAt (hsub_T ht))) 1).mono hsub_T
    · simpa only [F, polarClosedLoopVec_two] using
        ((hasDerivWithinAt_pi.mp (hz_sol.hasDerivWithinAt (hsub_T ht))) 2).mono hsub_T
  have hδ_slope : ∀ t ∈ Icc 0 T₀, δ t ≤ δ₀ - κ * t := by
    let g : ℝ → ℝ := fun s ↦ δ s + κ * s
    have hcont : ContinuousOn g (Icc 0 T₀) :=
      ((continuous_apply 1).comp_continuousOn hz_sol.continuousOn).add
        (continuousOn_const.mul continuousOn_id)
    have hd : ∀ s ∈ Ioo 0 T₀, HasDerivAt g (F (z s) 1 + κ) s := fun s hs ↦ by
      have hd1 : HasDerivAt δ (F (z s) 1) s :=
        ((hasDerivWithinAt_pi.mp (hz_sol.hasDerivWithinAt (Ioo_subset_Icc_self hs))) 1).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)
      exact hd1.add ((hasDerivAt_id s).const_mul κ |>.congr_deriv (mul_one κ))
    have hanti : AntitoneOn g (Icc 0 T₀) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T₀) hcont
      (fun s hs ↦ (hd s (by simpa only [interior_Icc] using hs)).differentiableAt
        |>.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Ioo 0 T₀ := by simpa only [interior_Icc] using hs
        rw [(hd s hs').deriv]; linarith [hF1_le s (Ioo_subset_Icc_self hs')])
    intro t ht
    have hgt := hanti ⟨le_rfl, hT₀_pos.le⟩ ht ht.1
    dsimp only [g] at hgt
    rw [mul_zero, add_zero, show δ 0 = δ₀ from hsol_polar.delta_zero] at hgt
    linarith
  let t : ℝ := 3 * T / 4
  have ht_mem : t ∈ Ico 0 T := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have ht_lt_rad : t < ρ₀ / v := ht_mem.2.trans hT_lt_rad
  have hδt_neg : δ t < 0 := by
    have h1 := hδ_slope t (hsub_T ht_mem)
    have h2 : δ₀ ≤ κ * T / 2 := min_le_left _ _
    have hκT : 0 < κ * T := mul_pos hκ_pos hT_pos
    dsimp [t] at h1; linarith
  have hδt_mem : δ t ∈ Ioo (-Real.pi) 0 := ⟨(hz_mem_Ω t (hsub_T ht_mem)).2.1.1, hδt_neg⟩
  have hsin_neg : Real.sin (δ t) < 0 := by
    have hpos : 0 < Real.sin (-δ t) :=
      Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hδt_neg) (by linarith [hδt_mem.1])
    rw [Real.sin_neg] at hpos; linarith
  have hy_pos : 0 < polarCartY (ρ t) (δ t) := by
    rw [polarCartY_apply]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hsol_polar.rho_pos ht_mem)) hsin_neg
  exact ⟨δ₀, hδ₀_mem, γ₀, hγ₀, T, ρ, δ, γ, hT_pos, hsol_polar,
    fun s hs ↦ (hz_mem_Ω s (hsub_T hs)).2, t, ht_mem, ht_lt_rad, hδt_mem, hy_pos⟩

end CurbParking

end Papers.arxiv_2509_25571
