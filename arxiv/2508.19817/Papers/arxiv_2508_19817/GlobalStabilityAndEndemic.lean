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

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Asymptotic Stability of the SFE Manifold and Non-Existence of Endemic Equilibria

This module formalizes Sections 3.2–3.3 (Theorems 3.4 and 3.5) of Tijani, Ghosh, Oloniiju, and
Fatoyinbo (`arXiv:2508.19817`) and resolves two mathematical discrepancies in those sections:

1. **Global stability of the scam-free equilibrium manifold for $\mathcal{R}_0 < 1$
   (Section 3.2, Theorem 3.4)**:
   - `sfeLyapunov`: the linear Lyapunov functional
     $L(x) = \frac{\psi}{\gamma + \psi} V + A_s$.
   - `hasDerivWithinAt_sfeLyapunov`, `deriv_sfeLyapunov_le`, `sfeLyapunov_antitoneOn`: along any
     non-negative solution with $S(t) \le N$,
     $$\frac{dL}{dt} = A_s(\mu + \lambda - \delta)
       \left(\frac{\beta\psi S}{(\gamma + \psi)(\mu + \lambda - \delta)} - 1\right)
       \le A_s(\mu + \lambda - \delta)(\mathcal{R}_0 - 1) \le 0.$$
   - `tendsto_scammed_zero_of_basicReproNum_lt_one`: whenever $\mathcal{R}_0 < 1$,
     $\delta < \mu + \lambda$, and $\gamma, \psi, \sigma > 0$, every bounded non-negative
     solution satisfies $V(t) \to 0$, $R(t) \to 0$, and $A_s(t) \to 0$ as $t \to \infty$, i.e.,
     converges to the scam-free equilibrium manifold
     $\{y \in \mathbb{R}_+^5 : V = R = A_s = 0\}$.
2. **Non-existence of scam-endemic equilibria and counterexamples (Section 3.3, Theorem 3.5)**:
   - `eq_zero_of_rhs_eq_zero`: whenever $\beta, \sigma, \gamma, \psi, \lambda > 0$, any
     equilibrium $f(x^*) = 0$ satisfies $V^* = R^* = A_s^* = 0$, so no endemic equilibrium with
     $A_s^* > 0$ exists for any value of $\mathcal{R}_0$.
   - `no_positive_endemic_equilibrium_even_if_lam_zero`: even when $\lambda = 0$, summing the
     first three steady-state equations yields $-\psi V^* = 0$, forcing $V^* = R^* = 0$ and
     $S^* A_s^* = 0$.
   - `counterexample_no_endemic_equilibrium_supercritical`: at `nominalParams` with supercritical
     population $N = 20000$, $\mathcal{R}_0 > 1$ while every equilibrium satisfies $A_s^* = 0$.
   - `counterexample_sfe_manifold_stationary`: for every $N > 0$ and $\varepsilon \in (0, N)$,
     $y_0 = (N - \varepsilon, 0, 0, 0, \varepsilon) \in \Gamma(0)$ is stationary at distance
     $\varepsilon$ from $\phi_0 = (N, 0, 0, 0, 0)$ and does not converge to $\phi_0$.

## Main declarations

- `Papers.arxiv_2508_19817.sfeLyapunov`: Lyapunov functional
  $L(x) = \frac{\psi}{\gamma + \psi} V + A_s$.
- `Papers.arxiv_2508_19817.hasDerivWithinAt_sfeLyapunov`,
  `Papers.arxiv_2508_19817.deriv_sfeLyapunov_le`,
  `Papers.arxiv_2508_19817.sfeLyapunov_antitoneOn`: Lyapunov derivative identity, bound, and
  monotonicity.
- `Papers.arxiv_2508_19817.tendsto_scammed_zero_of_basicReproNum_lt_one`: global convergence of
  $(V(t), R(t), A_s(t))$ to $(0, 0, 0)$ when $\mathcal{R}_0 < 1$.
- `Papers.arxiv_2508_19817.eq_zero_of_rhs_eq_zero`,
  `Papers.arxiv_2508_19817.no_positive_endemic_equilibrium_even_if_lam_zero`: non-existence of
  endemic equilibria.
- `Papers.arxiv_2508_19817.counterexample_no_endemic_equilibrium_supercritical`,
  `Papers.arxiv_2508_19817.counterexample_sfe_manifold_stationary`: counterexamples to
  Theorem 3.5 and single-point SFE attraction.

## Source correspondence

- `scammain.tex` (`arXiv:2508.19817`):
  - Section 3.2, Theorem 3.4 (lines 430–456): `sfeLyapunov`, `sfeLyapunov_nonneg`,
    `sfeLyapunov_eq_zero_iff`, `hasDerivWithinAt_sfeLyapunov`, `deriv_sfeLyapunov_le`,
    `sfeLyapunov_antitoneOn`, `tendsto_scammed_zero_of_basicReproNum_lt_one` (formalized with
    the exact prefactor $(\mu + \lambda - \delta)$ and explicit hypothesis $\delta < \mu + \lambda$;
    see `README.md#formalization-notes`).
  - Section 3.3, Eq. (3.26) & Theorem 3.5 (lines 458–503): `eq_zero_of_rhs_eq_zero`,
    `no_positive_endemic_equilibrium_even_if_lam_zero`,
    `counterexample_no_endemic_equilibrium_supercritical`,
    `counterexample_sfe_manifold_stationary` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_19817

open Filter Set Topology

/-! ### 1. Global Stability of the Scam-Free Equilibrium Manifold (Theorem 3.4) -/

/-- Linear Lyapunov functional $L(x) = \frac{\psi}{\gamma + \psi} V + A_s$ for Theorem 3.4. -/
noncomputable def sfeLyapunov (p : Params) (x : Fin 5 → ℝ) : ℝ :=
  (p.ψ / (p.γ + p.ψ)) * x 1 + x 3

/-- Definitional equation for `sfeLyapunov`. -/
theorem sfeLyapunov_def (p : Params) (x : Fin 5 → ℝ) :
    sfeLyapunov p x = (p.ψ / (p.γ + p.ψ)) * x 1 + x 3 := by rfl

/-- Evaluation rule for `sfeLyapunov`. -/
@[simp]
theorem sfeLyapunov_apply (p : Params) (x : Fin 5 → ℝ) :
    sfeLyapunov p x = (p.ψ / (p.γ + p.ψ)) * x 1 + x 3 := by rfl

/-- Non-negativity of `sfeLyapunov` on the non-negative orthant $\mathbb{R}_+^5$. -/
theorem sfeLyapunov_nonneg (p : Params) {x : Fin 5 → ℝ} (hx : x ∈ nonnegOrthant5) :
    0 ≤ sfeLyapunov p x := by
  simp only [sfeLyapunov_apply]
  have hx' := mem_nonnegOrthant5_iff.mp hx
  have hcoeff : 0 ≤ p.ψ / (p.γ + p.ψ) := div_nonneg p.hψ (add_nonneg p.hγ p.hψ)
  have hx1 : 0 ≤ x 1 := hx' 1
  have hx3 : 0 ≤ x 3 := hx' 3
  positivity

/-- On $\mathbb{R}_+^5$, when $\gamma + \psi > 0$ and $\psi > 0$, `sfeLyapunov p x = 0` holds if
and only if $V = x_1 = 0$ and $A_s = x_3 = 0$. -/
theorem sfeLyapunov_eq_zero_iff (p : Params) (hγψ : 0 < p.γ + p.ψ) (hψ : 0 < p.ψ)
    {x : Fin 5 → ℝ} (hx : x ∈ nonnegOrthant5) :
    sfeLyapunov p x = 0 ↔ x 1 = 0 ∧ x 3 = 0 := by
  simp only [sfeLyapunov_apply]
  have hx' := mem_nonnegOrthant5_iff.mp hx
  have hcoeff : 0 < p.ψ / (p.γ + p.ψ) := div_pos hψ hγψ
  constructor
  · intro hzero
    have h1_nn : 0 ≤ (p.ψ / (p.γ + p.ψ)) * x 1 := mul_nonneg hcoeff.le (hx' 1)
    have h3_nn : 0 ≤ x 3 := hx' 3
    have h1_eq : (p.ψ / (p.γ + p.ψ)) * x 1 = 0 := by linarith
    have hx3 : x 3 = 0 := by linarith
    exact ⟨(mul_eq_zero.mp h1_eq).resolve_left hcoeff.ne', hx3⟩
  · rintro ⟨hx1, hx3⟩
    simp [hx1, hx3]

/-- Time derivative of `sfeLyapunov` along any solution of system (2.1) for $t \ge 0$:
$$\frac{dL}{dt} = A_s(\mu + \lambda - \delta)
  \left(\frac{\beta\psi S}{(\gamma + \psi)(\mu + \lambda - \delta)} - 1\right).$$ -/
theorem hasDerivWithinAt_sfeLyapunov {p : Params} {x : ℝ → Fin 5 → ℝ} (hx : IsSolution p x)
    (hγψ : 0 < p.γ + p.ψ) (hμlam : p.μ + p.lam - p.δ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ sfeLyapunov p (x s))
      (x t 3 * (p.μ + p.lam - p.δ) *
        ((p.β * p.ψ * x t 0) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ)) - 1))
      (Ici 0) t := by
  have h1 : HasDerivWithinAt (fun s ↦ (p.ψ / (p.γ + p.ψ)) * x s 1)
      ((p.ψ / (p.γ + p.ψ)) * rhs p (x t) 1) (Ici 0) t :=
    (hx.hasDerivWithinAt_coord ht 1).const_mul (p.ψ / (p.γ + p.ψ))
  have h3 : HasDerivWithinAt (fun s ↦ x s 3) (rhs p (x t) 3) (Ici 0) t :=
    hx.hasDerivWithinAt_coord ht 3
  have hsum : HasDerivWithinAt (fun s ↦ sfeLyapunov p (x s))
      ((p.ψ / (p.γ + p.ψ)) * rhs p (x t) 1 + rhs p (x t) 3) (Ici 0) t := h1.add h3
  refine hsum.congr_deriv ?_
  simp only [rhs_apply_one, rhs_apply_three]
  field_simp [hγψ.ne', hμlam]
  ring

/-- Upper bound on the Lyapunov derivative when $S(t) \le N$, $A_s(t) \ge 0$,
$\delta < \mu + \lambda$, and $\gamma + \psi > 0$. -/
theorem deriv_sfeLyapunov_le (p : Params) {x : ℝ → Fin 5 → ℝ} {N t : ℝ}
    (hx0 : x t 0 ≤ N) (hx3 : 0 ≤ x t 3) (hμlam : p.δ < p.μ + p.lam) (hγψ : 0 < p.γ + p.ψ) :
    x t 3 * (p.μ + p.lam - p.δ) *
      ((p.β * p.ψ * x t 0) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ)) - 1) ≤
    x t 3 * (p.μ + p.lam - p.δ) * (basicReproNum p N - 1) := by
  have hden : 0 < (p.γ + p.ψ) * (p.μ + p.lam - p.δ) := mul_pos hγψ (sub_pos.mpr hμlam)
  have hβψ : 0 ≤ p.β * p.ψ := mul_nonneg p.hβ p.hψ
  have hpre : 0 ≤ x t 3 * (p.μ + p.lam - p.δ) := mul_nonneg hx3 (sub_pos.mpr hμlam).le
  rw [basicReproNum_def]
  gcongr

/-- Monotonicity of `sfeLyapunov` along any non-negative solution with $S(t) \le N$ whenever
$\gamma + \psi > 0$, $\delta < \mu + \lambda$, and $\mathcal{R}_0 \le 1$. -/
theorem sfeLyapunov_antitoneOn {p : Params} {x : ℝ → Fin 5 → ℝ} {N : ℝ}
    (hx : IsSolution p x) (hx_nonneg : ∀ t ≥ 0, x t ∈ nonnegOrthant5)
    (hx0_le : ∀ t ≥ 0, x t 0 ≤ N) (hγψ : 0 < p.γ + p.ψ)
    (hμlam : p.δ < p.μ + p.lam) (hR0 : basicReproNum p N ≤ 1) :
    AntitoneOn (fun t ↦ sfeLyapunov p (x t)) (Ici 0) := by
  have hcont : ContinuousOn (fun t ↦ sfeLyapunov p (x t)) (Ici 0) := by
    have hc1 : ContinuousOn (fun t ↦ x t 1) (Ici 0) :=
      (continuous_apply 1).continuousOn.comp hx.continuousOn (mapsTo_univ _ _)
    have hc3 : ContinuousOn (fun t ↦ x t 3) (Ici 0) :=
      (continuous_apply 3).continuousOn.comp hx.continuousOn (mapsTo_univ _ _)
    exact (continuousOn_const.mul hc1).add hc3
  let V' : ℝ → ℝ := fun t ↦ x t 3 * (p.μ + p.lam - p.δ) *
    ((p.β * p.ψ * x t 0) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ)) - 1)
  intro a ha b hb hab
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := fun t ↦ sfeLyapunov p (x t)) (V' := V') (lam := 0)
    (hcont.mono (fun _ ht ↦ ha.trans ht))
    (fun s hs ↦ (hasDerivWithinAt_sfeLyapunov hx hγψ (sub_pos.mpr hμlam).ne'
      (ha.trans hs)).mono (fun _ hr ↦ (ha.trans hs).trans hr))
    (fun s hs ↦ by
      have hs0 : 0 ≤ s := ha.trans hs
      have hx3_nn : 0 ≤ x s 3 := (mem_nonnegOrthant5_iff.mp (hx_nonneg s hs0)) 3
      have hstep := deriv_sfeLyapunov_le p (hx0_le s hs0) hx3_nn hμlam hγψ
      have hnonpos : x s 3 * (p.μ + p.lam - p.δ) * (basicReproNum p N - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hx3_nn (sub_pos.mpr hμlam).le)
          (sub_nonpos.mpr hR0)
      simp only [neg_zero, zero_mul]
      exact hstep.trans hnonpos)
    hab
  simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hle

private lemma tendsto_zero_of_hasDerivWithinAt_le_neg_mul_add {v v' g : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hv_nonneg : ∀ t ≥ 0, 0 ≤ v t) (hv_cont : ContinuousOn v (Ici 0))
    (hvd : ∀ t ≥ 0, HasDerivWithinAt v (v' t) (Ici 0) t)
    (hle : ∀ t ≥ 0, v' t ≤ -μ * v t + g t)
    (hg : Tendsto g atTop (nhds 0)) :
    Tendsto v atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg (μ * (ε / 2)) (by positivity)
  let T : ℝ := max T₀ 0
  have hT : 0 ≤ T := le_max_right T₀ 0
  have haff : ∀ t ≥ T, v t ≤ v T * Real.exp (-μ * (t - T)) + ε / 2 := by
    intro t ht
    have hcmp := ODE.le_affine_exp_of_hasDerivWithinAt_le (c := μ * (ε / 2)) hμ
      (hv_cont.mono (fun _ hs ↦ hT.trans hs))
      (fun s hs ↦ (hvd s (hT.trans hs)).mono (fun _ hr ↦ (hT.trans hs).trans hr))
      (fun s hs ↦ by
        have hsT₀ : T₀ ≤ s := (le_max_left T₀ 0).trans hs
        have hgs := hT₀ s hsT₀
        rw [Real.dist_eq, sub_zero] at hgs
        have hgs_le : g s ≤ μ * (ε / 2) := (abs_lt.mp hgs).2.le
        linarith [hle s (hT.trans hs)])
      ht
    have hexp_pos : 0 < Real.exp (-μ * (t - T)) := Real.exp_pos _
    have hcoeff : (μ * (ε / 2)) / μ = ε / 2 := by field_simp [hμ.ne']
    rw [hcoeff] at hcmp
    nlinarith
  have htend_exp : Tendsto (fun t ↦ v T * Real.exp (-μ * (t - T))) atTop (nhds 0) := by
    have hlin : Tendsto (fun t ↦ -μ * (t - T)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)
        (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp htend_exp (ε / 2) (half_pos hε)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left T T₁).trans ht
  have htT₁ : T₁ ≤ t := (le_max_right T T₁).trans ht
  have h1 := hT₁ t htT₁
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (hv_nonneg T hT) (Real.exp_pos _).le)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv_nonneg t (hT.trans htT))]
  linarith [haff t htT]

/-- **Global asymptotic stability of the scam-free equilibrium manifold (Theorem 3.4)**:
when $\mathcal{R}_0 < 1$, $\delta < \mu + \lambda$, and $\gamma, \psi, \sigma > 0$, every
non-negative solution with $S(t) \le N$ satisfies $A_s(t) \to 0$, $V(t) \to 0$, and $R(t) \to 0$
as $t \to \infty$. -/
theorem tendsto_scammed_zero_of_basicReproNum_lt_one {p : Params} {x : ℝ → Fin 5 → ℝ} {N : ℝ}
    (hx : IsSolution p x) (hx_nonneg : ∀ t ≥ 0, x t ∈ nonnegOrthant5)
    (hx0_le : ∀ t ≥ 0, x t 0 ≤ N) (hγ : 0 < p.γ) (hψ : 0 < p.ψ) (hσ : 0 < p.σ)
    (hμlam : p.δ < p.μ + p.lam) (hR0 : basicReproNum p N < 1) :
    Tendsto (fun t ↦ x t 3) atTop (nhds 0) ∧
      Tendsto (fun t ↦ x t 1) atTop (nhds 0) ∧
      Tendsto (fun t ↦ x t 2) atTop (nhds 0) := by
  have hγψ : 0 < p.γ + p.ψ := add_pos hγ hψ
  let V : ℝ → ℝ := fun t ↦ sfeLyapunov p (x t)
  let V' : ℝ → ℝ := fun t ↦ x t 3 * (p.μ + p.lam - p.δ) *
    ((p.β * p.ψ * x t 0) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ)) - 1)
  have hV_nonneg : ∀ t ≥ 0, 0 ≤ V t := fun t ht ↦ sfeLyapunov_nonneg p (hx_nonneg t ht)
  have hV_anti : AntitoneOn V (Ici 0) :=
    sfeLyapunov_antitoneOn hx hx_nonneg hx0_le hγψ hμlam hR0.le
  have hV_cont : ContinuousOn V (Ici 0) := by
    have hc1 : ContinuousOn (fun t ↦ x t 1) (Ici 0) :=
      (continuous_apply 1).continuousOn.comp hx.continuousOn (mapsTo_univ _ _)
    have hc3 : ContinuousOn (fun t ↦ x t 3) (Ici 0) :=
      (continuous_apply 3).continuousOn.comp hx.continuousOn (mapsTo_univ _ _)
    exact (continuousOn_const.mul hc1).add hc3
  have hV_le0 : ∀ t ≥ 0, V t ≤ V 0 := fun t ht ↦ hV_anti le_rfl ht ht
  have hx3_bdd : ∀ t ≥ 0, x t 3 ≤ V 0 := fun t ht ↦ by
    have h1_nn : 0 ≤ (p.ψ / (p.γ + p.ψ)) * x t 1 :=
      mul_nonneg (div_nonneg p.hψ hγψ.le) ((mem_nonnegOrthant5_iff.mp (hx_nonneg t ht)) 1)
    have hVt : V t = (p.ψ / (p.γ + p.ψ)) * x t 1 + x t 3 := sfeLyapunov_apply p (x t)
    linarith [hV_le0 t ht]
  have hx1_bdd : ∀ t ≥ 0, x t 1 ≤ ((p.γ + p.ψ) / p.ψ) * V 0 := fun t ht ↦ by
    have h3_nn : 0 ≤ x t 3 := (mem_nonnegOrthant5_iff.mp (hx_nonneg t ht)) 3
    have hVt : V t = (p.ψ / (p.γ + p.ψ)) * x t 1 + x t 3 := sfeLyapunov_apply p (x t)
    have hmul : (p.ψ / (p.γ + p.ψ)) * x t 1 ≤ V 0 := by linarith [hV_le0 t ht]
    calc x t 1 = ((p.γ + p.ψ) / p.ψ) * ((p.ψ / (p.γ + p.ψ)) * x t 1) := by
          field_simp [hψ.ne', hγψ.ne']
      _ ≤ ((p.γ + p.ψ) / p.ψ) * V 0 :=
          mul_le_mul_of_nonneg_left hmul (div_nonneg hγψ.le hψ.le)
  let M : ℝ := (|p.δ - p.μ - p.lam| + 1) * V 0 + p.ψ * (((p.γ + p.ψ) / p.ψ) * V 0) + 1
  have hM_pos : 0 < M := by
    have hV0_nn : 0 ≤ V 0 := hV_nonneg 0 le_rfl
    have h1 : 0 ≤ (|p.δ - p.μ - p.lam| + 1) * V 0 := by positivity
    have h2 : 0 ≤ p.ψ * (((p.γ + p.ψ) / p.ψ) * V 0) := by positivity
    dsimp [M]; linarith
  have hx3_lip : ∀ s ≥ 0, ∀ t ≥ 0, ‖x t 3 - x s 3‖ ≤ M * |t - s| := by
    have hbnd : ∀ r ∈ Ici (0 : ℝ), ‖rhs p (x r) 3‖ ≤ M := fun r hr ↦ by
      rw [rhs_apply_three, Real.norm_eq_abs]
      have h3_nn : 0 ≤ x r 3 := (mem_nonnegOrthant5_iff.mp (hx_nonneg r hr)) 3
      have h1_nn : 0 ≤ x r 1 := (mem_nonnegOrthant5_iff.mp (hx_nonneg r hr)) 1
      have h3_le : x r 3 ≤ V 0 := hx3_bdd r hr
      have h1_le : x r 1 ≤ ((p.γ + p.ψ) / p.ψ) * V 0 := hx1_bdd r hr
      have hterm1 : |(p.δ - p.μ - p.lam) * x r 3| ≤ |p.δ - p.μ - p.lam| * V 0 := by
        rw [abs_mul, abs_of_nonneg h3_nn]
        exact mul_le_mul_of_nonneg_left h3_le (abs_nonneg _)
      have hterm2 : |p.ψ * x r 1| ≤ p.ψ * (((p.γ + p.ψ) / p.ψ) * V 0) := by
        rw [abs_mul, abs_of_nonneg p.hψ, abs_of_nonneg h1_nn]
        exact mul_le_mul_of_nonneg_left h1_le p.hψ
      have hrew : p.δ * x r 3 - p.μ * x r 3 - p.lam * x r 3 + p.ψ * x r 1 =
          (p.δ - p.μ - p.lam) * x r 3 + p.ψ * x r 1 := by ring
      rw [hrew]
      have habs_tri := abs_add_le ((p.δ - p.μ - p.lam) * x r 3) (p.ψ * x r 1)
      have hV0_nn : 0 ≤ V 0 := hV_nonneg 0 le_rfl
      dsimp [M]
      linarith
    intro s hs t ht
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ hx.hasDerivWithinAt_coord hr 3) hbnd hs ht
  have hL_tendsto : Tendsto V atTop (nhds (sInf (V '' Ici 0))) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hbdd : BddBelow (V '' Ici 0) := ⟨0, fun _ ⟨t, ht, hyt⟩ ↦ hyt ▸ hV_nonneg t ht⟩
    have hne : (V '' Ici (0 : ℝ)).Nonempty := Set.Nonempty.image V ⟨0, le_rfl⟩
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd ⟨s, hs0, rfl⟩))]
    linarith [hV_anti hT0 hs0 ((le_max_left T 0).trans hs)]
  let c : ℝ := (p.μ + p.lam - p.δ) * (1 - basicReproNum p N)
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hμlam) (sub_pos.mpr hR0)
  have hx3_tendsto : Tendsto (fun t ↦ x t 3) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    let δ : ℝ := ε / (2 * M)
    have hδ_pos : 0 < δ := div_pos hε (mul_pos zero_lt_two hM_pos)
    let drop : ℝ := c * (ε / 2) * δ
    have hdrop_pos : 0 < drop := by positivity
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hL_tendsto (drop / 4) (by positivity)
    obtain ⟨t, htT₀, hxt_ge⟩ := hnot (max T₀ 0)
    have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans htT₀
    have htT₀' : T₀ ≤ t := (le_max_left T₀ 0).trans htT₀
    have hxt_ge' : ε ≤ x t 3 := by
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg ((mem_nonnegOrthant5_iff.mp (hx_nonneg t ht0)) 3)] at hxt_ge
      exact hxt_ge
    have hsub : Icc t (t + δ) ⊆ Ici 0 := fun _ hs ↦ ht0.trans hs.1
    have hV_drop := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun s ↦ V s + (c * (ε / 2)) * s)
      (V' := fun s ↦ V' s + c * (ε / 2)) (lam := 0)
      ((hV_cont.mono hsub).add (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ ((hasDerivWithinAt_sfeLyapunov hx hγψ (sub_pos.mpr hμlam).ne'
        (ht0.trans hs.1)).mono (fun _ hr ↦ (ht0.trans hs.1).trans hr)).add
        (by simpa using ((hasDerivAt_id s).const_mul (c * (ε / 2))).hasDerivWithinAt))
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := ht0.trans hs.1
        have hx3_nn : 0 ≤ x s 3 := (mem_nonnegOrthant5_iff.mp (hx_nonneg s hs0)) 3
        have hdiff_le : |x s 3 - x t 3| ≤ ε / 2 := by
          have hlip := hx3_lip t ht0 s hs0
          rw [Real.norm_eq_abs] at hlip
          have habs : |s - t| ≤ δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
          calc |x s 3 - x t 3| ≤ M * |s - t| := hlip
            _ ≤ M * δ := mul_le_mul_of_nonneg_left habs hM_pos.le
            _ = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
        have hxs_ge : ε / 2 ≤ x s 3 := by linarith [(abs_le.mp hdiff_le).1]
        have hV's : V' s ≤ -c * x s 3 := by
          have h1 := deriv_sfeLyapunov_le p (hx0_le s hs0) hx3_nn hμlam hγψ
          have heq : x s 3 * (p.μ + p.lam - p.δ) * (basicReproNum p N - 1) = -c * x s 3 := by
            dsimp [c]; ring
          linarith
        have hcs : -c * x s 3 ≤ -(c * (ε / 2)) := by nlinarith
        simp only [neg_zero, zero_mul]
        linarith)
      ⟨le_add_of_nonneg_right hδ_pos.le, le_rfl⟩
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hV_drop
    have hV_step : V (t + δ) - V t ≤ -drop := by
      dsimp [drop]; linarith
    have h1 := hT₀ t htT₀'
    have h2 := hT₀ (t + δ) (by linarith)
    rw [Real.dist_eq] at h1 h2
    have h1' : |sInf (V '' Ici 0) - V t| < drop / 4 := by rwa [abs_sub_comm]
    have hdiff_lt : |V (t + δ) - V t| < drop / 2 :=
      (abs_sub_le (V (t + δ)) (sInf (V '' Ici 0)) (V t)).trans_lt (by linarith)
    have hge_drop : drop ≤ |V (t + δ) - V t| := by
      rw [abs_of_nonpos (by linarith [hV_step, hdrop_pos])]
      linarith [hV_step]
    linarith [hdiff_lt, hge_drop, hdrop_pos]
  have hN_nonneg : 0 ≤ N := ((mem_nonnegOrthant5_iff.mp (hx_nonneg 0 le_rfl)) 0).trans
    (hx0_le 0 le_rfl)
  have hx1_tendsto : Tendsto (fun t ↦ x t 1) atTop (nhds 0) := by
    refine tendsto_zero_of_hasDerivWithinAt_le_neg_mul_add hγψ
      (fun t ht ↦ (mem_nonnegOrthant5_iff.mp (hx_nonneg t ht)) 1)
      ((continuous_apply 1).continuousOn.comp hx.continuousOn (mapsTo_univ _ _))
      (fun t ht ↦ hx.hasDerivWithinAt_coord ht 1)
      (fun t ht ↦ ?_)
      (by simpa using hx3_tendsto.const_mul (p.β * N))
    rw [rhs_apply_one]
    have h3_nn : 0 ≤ x t 3 := (mem_nonnegOrthant5_iff.mp (hx_nonneg t ht)) 3
    have hprod : p.β * x t 0 * x t 3 ≤ p.β * N * x t 3 := by
      have h1 : p.β * x t 0 ≤ p.β * N := mul_le_mul_of_nonneg_left (hx0_le t ht) p.hβ
      exact mul_le_mul_of_nonneg_right h1 h3_nn
    linarith
  have hx2_tendsto : Tendsto (fun t ↦ x t 2) atTop (nhds 0) := by
    refine tendsto_zero_of_hasDerivWithinAt_le_neg_mul_add hσ
      (fun t ht ↦ (mem_nonnegOrthant5_iff.mp (hx_nonneg t ht)) 2)
      ((continuous_apply 2).continuousOn.comp hx.continuousOn (mapsTo_univ _ _))
      (fun t ht ↦ hx.hasDerivWithinAt_coord ht 2)
      (fun t ht ↦ ?_)
      (by simpa using hx1_tendsto.const_mul p.γ)
    rw [rhs_apply_two]
    linarith
  exact ⟨hx3_tendsto, hx1_tendsto, hx2_tendsto⟩

/-! ### 2. Non-Existence of Scam-Endemic Equilibria and Counterexamples (Section 3.3) -/

/-- **Non-existence of a scam-endemic equilibrium (refuting Theorem 3.5)**: whenever
$\beta, \sigma, \gamma, \psi, \lambda > 0$, any steady state $f(x^*) = 0$ of system (2.1)
satisfies $V^* = 0$, $R^* = 0$, and $A_s^* = 0$. Consequently, no equilibrium with $A_s^* > 0$
exists for any parameter values. -/
theorem eq_zero_of_rhs_eq_zero {p : Params} (hβ : 0 < p.β) (hσ : 0 < p.σ) (hγ : 0 < p.γ)
    (hψ : 0 < p.ψ) (hlam : 0 < p.lam) {x : Fin 5 → ℝ} (h : rhs p x = 0) :
    x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  have _ := hβ
  have _ := hγ
  have h2 : rhs p x 2 = 0 := congr_fun h 2
  have h3 : rhs p x 3 = 0 := congr_fun h 3
  have h4 : rhs p x 4 = 0 := congr_fun h 4
  simp only [rhs_apply_two, rhs_apply_three, rhs_apply_four] at h2 h3 h4
  have hx3 : x 3 = 0 := (mul_eq_zero.mp h4).resolve_left hlam.ne'
  simp only [hx3, mul_zero, sub_zero, zero_add] at h3
  have hx1 : x 1 = 0 := (mul_eq_zero.mp h3).resolve_left hψ.ne'
  simp only [hx1, mul_zero, zero_sub, neg_eq_zero] at h2
  have hx2 : x 2 = 0 := (mul_eq_zero.mp h2).resolve_left hσ.ne'
  exact ⟨hx1, hx2, hx3⟩

/-- Even if the enforcement rate $\lambda$ vanishes ($\lambda = 0$), summing the first three
steady-state equations gives $-\psi V^* = 0$, so whenever $\beta, \sigma, \gamma, \psi > 0$,
every equilibrium satisfies $V^* = 0$, $R^* = 0$, and $S^* A_s^* = 0$ (hence no strictly
positive equilibrium $(S^*, V^*, R^*, A_s^*, R_s^*)$ exists). -/
theorem no_positive_endemic_equilibrium_even_if_lam_zero {p : Params}
    (hβ : 0 < p.β) (hσ : 0 < p.σ) (hγ : 0 < p.γ) (hψ : 0 < p.ψ)
    {x : Fin 5 → ℝ} (h : rhs p x = 0) :
    x 1 = 0 ∧ x 2 = 0 ∧ x 0 * x 3 = 0 := by
  have _ := hγ
  have h0 : rhs p x 0 = 0 := congr_fun h 0
  have h1 : rhs p x 1 = 0 := congr_fun h 1
  have h2 : rhs p x 2 = 0 := congr_fun h 2
  simp only [rhs_apply_zero, rhs_apply_one, rhs_apply_two] at h0 h1 h2
  have hsum : -p.ψ * x 1 = 0 := by linarith
  have hx1 : x 1 = 0 := (mul_eq_zero.mp hsum).resolve_left (neg_ne_zero.mpr hψ.ne')
  simp only [hx1, mul_zero, zero_sub, neg_eq_zero] at h2
  have hx2 : x 2 = 0 := (mul_eq_zero.mp h2).resolve_left hσ.ne'
  simp only [hx2, mul_zero, add_zero] at h0
  have hprod : -p.β * (x 0 * x 3) = 0 := by linarith
  have hx03 : x 0 * x 3 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (neg_ne_zero.mpr hβ.ne')
  exact ⟨hx1, hx2, hx03⟩

/-- Concrete supercritical counterexample to Theorem 3.5 using `nominalParams` and population
$N = 20000$: $\mathcal{R}_0(20000) > 1$, yet every steady state of the ODE system satisfies
$A_s^* = 0$. -/
theorem counterexample_no_endemic_equilibrium_supercritical :
    1 < basicReproNum nominalParams 20000 ∧
      ∀ x : Fin 5 → ℝ, rhs nominalParams x = 0 → x 3 = 0 := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · simp only [basicReproNum_def, nominalParams_β, nominalParams_ψ, nominalParams_γ,
      nominalParams_μ, nominalParams_lam, nominalParams_δ]
    norm_num
  · exact (eq_zero_of_rhs_eq_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hx).2.2

/-- Counterexample showing that solutions in $\Gamma(0)$ need not converge to the single point
$\phi_0 = (N, 0, 0, 0, 0)$ (refuting single-point attraction in Theorems 3.3 and 3.4): for any
$N > 0$ and $\varepsilon \in (0, N)$, $y_0 = (N - \varepsilon, 0, 0, 0, \varepsilon) \in \Gamma(0)$
is a stationary solution at distance $\varepsilon$ from $\phi_0$. -/
theorem counterexample_sfe_manifold_stationary (p : Params) {N ε : ℝ}
    (hN : 0 < N) (hε : ε ∈ Ioo 0 N) :
    let y₀ : Fin 5 → ℝ := ![N - ε, 0, 0, 0, ε]
    y₀ ∈ gammaAt p N 0 ∧ rhs p y₀ = 0 ∧ IsSolution p (fun _ ↦ y₀) ∧
      ‖y₀ - sfe N‖ = ε ∧ ¬ Tendsto (fun _ : ℝ ↦ y₀) atTop (nhds (sfe N)) := by
  intro y₀
  have hpop : totalPop y₀ = N := by
    have h0 : y₀ 0 = N - ε := rfl
    have h1 : y₀ 1 = 0 := rfl
    have h2 : y₀ 2 = 0 := rfl
    have h3 : y₀ 3 = 0 := rfl
    have h4 : y₀ 4 = ε := rfl
    rw [totalPop_apply, h0, h1, h2, h3, h4]
    ring
  have hγ : y₀ ∈ gammaAt p N 0 := by
    rw [mem_gammaAt_iff, hpop]
    refine ⟨fun i ↦ ?_, hN, ?_⟩
    · fin_cases i <;> simp [y₀] <;> linarith [hε.1, hε.2]
    · simp only [mul_zero, Real.exp_zero, mul_one, le_refl]
  have hrhs : rhs p y₀ = 0 := by
    ext i
    fin_cases i <;> simp [y₀]
  have hsol : IsSolution p (fun _ ↦ y₀) := by
    rw [isSolution_iff]
    intro t _
    rw [hrhs]
    exact hasDerivWithinAt_const t (Ici 0) y₀
  have hnorm : ‖y₀ - sfe N‖ = ε := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hε.1.le]
      intro i
      fin_cases i <;> simp [y₀, Real.norm_eq_abs, abs_of_pos hε.1, hε.1.le]
    · have h4 : ‖(y₀ - sfe N) 4‖ ≤ ‖y₀ - sfe N‖ := norm_le_pi_norm (y₀ - sfe N) 4
      have hev : (y₀ - sfe N) 4 = ε := by simp [y₀]
      rw [hev, Real.norm_eq_abs, abs_of_pos hε.1] at h4
      exact h4
  refine ⟨hγ, hrhs, hsol, hnorm, ?_⟩
  rw [tendsto_const_nhds_iff]
  intro heq
  have h0 : ‖y₀ - sfe N‖ = 0 := by rw [heq, sub_self, norm_zero]
  linarith [hε.1]

end Papers.arxiv_2508_19817
