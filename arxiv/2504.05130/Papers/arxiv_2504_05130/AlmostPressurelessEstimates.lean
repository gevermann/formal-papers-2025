module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, "Viscous pressureless flows with
   free boundary in one space dimension: The constant viscosity case", arXiv:2504.05130,
   https://arxiv.org/abs/2504.05130. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_05130.CalculusTools

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Lagrangian Almost-Pressureless Navier–Stokes–Fourier System: Pointwise and A Priori Estimates

Formalization of Section 3.1 (`\label{sys:nsf-lg}`, `\label{nsf:001}`–`\label{nsf:005}`) and
Section 3.2
(`\label{nsf:006}`–`\label{nsf:0082}`) of Xin Liu, *Viscous pressureless flows with free boundary
in one space dimension: The constant viscosity case*, `arXiv:2504.05130`.

## Main Definitions and Theorems

- `LagrangianNSFSol`: Global classical solution $(\eta, v, \Theta)$ on $[-1, 1] \times [0, \infty)$
  to the Lagrangian Navier–Stokes–Fourier system `\eqref{sys:nsf-lg}`, from which the
  time-differentiated equations
  `\eqref{nsf:009}` and `\eqref{nsf:016}` are derived via Schwarz mixed-partial commutativity.
- `LagrangianNSFSol.basic_energy_deriv` & `LagrangianNSFSol.basic_energy_le_initial`: Basic
  total-energy dissipation and conservation bound.
- `LagrangianNSFSol.spatial_momentum_temp_deriv` &
  `LagrangianNSFSol.jacobian_variation_of_constants`: Integrated momentum-temperature ODE and
  variation-of-constants Jacobian formula.
- `LagrangianNSFSol.jacobian_bounds` & `LagrangianNSFSol.jacobian_bounds_of_apriori`:
  Pointwise Jacobian bounds and uniform two-sided Jacobian control under the *a priori*
  temperature integral bound.
- `LagrangianNSFSol.velocity_l2_diff_ineq`, `LagrangianNSFSol.velocity_l2_gronwall`,
  `LagrangianNSFSol.vx_over_etax_sup_sq_bound`, `LagrangianNSFSol.vx_over_etax_l2_bound`:
  Velocity $L^2$ and $v_x / \eta_x$ estimates (`\label{nsf:006}`–`\label{nsf:0082}`).
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccNsf {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sliceNsf {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma supBoundNsf {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ M := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hf.norm
  refine ⟨|f x₀|, abs_nonneg _, fun x hx ↦ ?_⟩
  simpa using hx₀ hx

/-! ### 1. Lagrangian Navier–Stokes–Fourier System -/

/-- Global classical solution $(\eta, v, \Theta)$ on $[-1, 1] \times [0, \infty)$ to the
rescaled Lagrangian Navier–Stokes–Fourier system `\eqref{sys:nsf-lg}` with constant viscosity
$\mu > 0$, heat conductivity $\kappa > 0$, and parameter $M > 0$. -/
@[ext]
structure LagrangianNSFSol (μ κ M : ℝ) (ρ₀ v₀ Θ₀ : ℝ → ℝ) where
  /-- Particle trajectory $\eta(x, t)$. -/
  η : ℝ → ℝ → ℝ
  /-- First spatial derivative $\eta_x(x, t)$. -/
  ηx : ℝ → ℝ → ℝ
  /-- Second spatial derivative $\eta_{xx}(x, t)$. -/
  ηxx : ℝ → ℝ → ℝ
  /-- Lagrangian velocity $v(x, t)$. -/
  v : ℝ → ℝ → ℝ
  /-- First spatial derivative $v_x(x, t)$. -/
  vx : ℝ → ℝ → ℝ
  /-- Second spatial derivative $v_{xx}(x, t)$. -/
  vxx : ℝ → ℝ → ℝ
  /-- Time derivative $v_t(x, t)$. -/
  vt : ℝ → ℝ → ℝ
  /-- Mixed space-time derivative $v_{xt}(x, t)$. -/
  vxt : ℝ → ℝ → ℝ
  /-- Second time derivative $v_{tt}(x, t)$. -/
  vtt : ℝ → ℝ → ℝ
  /-- Rescaled Lagrangian temperature $\Theta(x, t) \ge 0$. -/
  Θ : ℝ → ℝ → ℝ
  /-- First spatial derivative $\Theta_x(x, t)$. -/
  Θx : ℝ → ℝ → ℝ
  /-- Second spatial derivative $\Theta_{xx}(x, t)$. -/
  Θxx : ℝ → ℝ → ℝ
  /-- Time derivative $\Theta_t(x, t)$. -/
  Θt : ℝ → ℝ → ℝ
  /-- Mixed space-time derivative $\Theta_{xt}(x, t)$. -/
  Θxt : ℝ → ℝ → ℝ
  /-- Second time derivative $\Theta_{tt}(x, t)$. -/
  Θtt : ℝ → ℝ → ℝ
  /-- Regularity and positivity/non-negativity of initial data $(\rho_0, v_0, \Theta_0)$. -/
  ρ₀_cont : ContinuousOn ρ₀ (Set.Icc (-1) 1)
  ρ₀_pos : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → 0 < ρ₀ x
  v₀_cont : ContinuousOn v₀ (Set.Icc (-1) 1)
  Θ₀_cont : ContinuousOn Θ₀ (Set.Icc (-1) 1)
  Θ₀_nonneg : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ Θ₀ x
  /-- Joint continuity of all trajectory, velocity, and temperature fields. -/
  η_cont : ContinuousOn η.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  ηx_cont : ContinuousOn ηx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  ηxx_cont : ContinuousOn ηxx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  v_cont : ContinuousOn v.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  vx_cont : ContinuousOn vx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  vxx_cont : ContinuousOn vxx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  vt_cont : ContinuousOn vt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  vxt_cont : ContinuousOn vxt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  vtt_cont : ContinuousOn vtt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  Θ_cont : ContinuousOn Θ.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  Θx_cont : ContinuousOn Θx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  Θxx_cont : ContinuousOn Θxx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  Θt_cont : ContinuousOn Θt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  Θxt_cont : ContinuousOn Θxt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  Θtt_cont : ContinuousOn Θtt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  /-- Spatial derivatives on $[-1, 1]$. -/
  hasDerivAt_η_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ η ξ t) (ηx x t) x
  hasDerivAt_ηx_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ ηx ξ t) (ηxx x t) x
  hasDerivAt_v_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ v ξ t) (vx x t) x
  hasDerivAt_vx_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ vx ξ t) (vxx x t) x
  hasDerivAt_vt_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ vt ξ t) (vxt x t) x
  hasDerivAt_Θ_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ Θ ξ t) (Θx x t) x
  hasDerivAt_Θx_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ Θx ξ t) (Θxx x t) x
  hasDerivAt_Θt_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ Θt ξ t) (Θxt x t) x
  /-- Temporal derivatives on $[0, \infty)$. -/
  hasDerivWithinAt_η_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ η x s) (v x t) (Set.Ici 0) t
  hasDerivWithinAt_ηx_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ ηx x s) (vx x t) (Set.Ici 0) t
  hasDerivWithinAt_v_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ v x s) (vt x t) (Set.Ici 0) t
  hasDerivWithinAt_vx_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ vx x s) (vxt x t) (Set.Ici 0) t
  hasDerivWithinAt_vt_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ vt x s) (vtt x t) (Set.Ici 0) t
  hasDerivWithinAt_Θ_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ Θ x s) (Θt x t) (Set.Ici 0) t
  hasDerivWithinAt_Θx_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ Θx x s) (Θxt x t) (Set.Ici 0) t
  hasDerivWithinAt_Θt_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ Θt x s) (Θtt x t) (Set.Ici 0) t
  /-- Jacobian positivity $\eta_x(x, t) > 0$. -/
  ηx_pos : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t → 0 < ηx x t
  /-- Non-negativity of temperature $\Theta(x, t) \ge 0$. -/
  Θ_nonneg : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t → 0 ≤ Θ x t
  /-- Initial conditions at $t = 0$. -/
  η_init : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → η x 0 = x
  ηx_init : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ηx x 0 = 1
  v_init : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → v x 0 = v₀ x
  Θ_init : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → Θ x 0 = Θ₀ x
  /-- Stress-free and Dirichlet boundary conditions and their
  time derivatives at $x = \pm 1$. -/
  v_bc_left : ∀ {t : ℝ}, 0 ≤ t → vx (-1) t = 0
  v_bc_right : ∀ {t : ℝ}, 0 ≤ t → vx 1 t = 0
  vxt_bc_left : ∀ {t : ℝ}, 0 ≤ t → vxt (-1) t = 0
  vxt_bc_right : ∀ {t : ℝ}, 0 ≤ t → vxt 1 t = 0
  Θ_bc_left : ∀ {t : ℝ}, 0 ≤ t → Θ (-1) t = 0
  Θ_bc_right : ∀ {t : ℝ}, 0 ≤ t → Θ 1 t = 0
  Θt_bc_left : ∀ {t : ℝ}, 0 ≤ t → Θt (-1) t = 0
  Θt_bc_right : ∀ {t : ℝ}, 0 ≤ t → Θt 1 t = 0
  /-- Lagrangian momentum equation `\eqref{eq:nsf-v-lg}`:
  $\partial_x\bigl(\mu \frac{v_x}{\eta_x} - \frac{1}{M^2}\frac{\rho_0 \Theta}{\eta_x}\bigr) =
  \rho_0 v_t$. -/
  pde_v : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivAt
      (fun ξ ↦ μ * (vx ξ t / ηx ξ t) - (1 / M ^ 2) * (ρ₀ ξ * Θ ξ t / ηx ξ t))
      (ρ₀ x * vt x t) x
  /-- Lagrangian temperature equation `\eqref{eq:nsf-theta-lg}`:
  $\partial_x\bigl(\kappa \frac{\Theta_x}{\eta_x}\bigr) =
  \rho_0 \Theta_t + \frac{1}{M^2}\rho_0 \Theta \frac{v_x}{\eta_x} - \mu \frac{v_x^2}{\eta_x}$. -/
  pde_Θ : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivAt (fun ξ ↦ κ * (Θx ξ t / ηx ξ t))
      (ρ₀ x * Θt x t + (1 / M ^ 2) * ρ₀ x * Θ x t * (vx x t / ηx x t) -
        μ * (vx x t ^ 2 / ηx x t)) x

private lemma hasDerivWithinAt_nsf_Icc {G Gt : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hGt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gt p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hG_deriv : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → ∀ (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun r ↦ G x r) (Gt x t) (Set.Ici 0) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (-1 : ℝ)..1, G x t)
      (∫ x in (-1 : ℝ)..1, Gt x t₀) (Set.Ici 0) t₀ :=
  hasDerivWithinAt_integral_Icc
    (F := fun r x ↦ G x r) (Ft := fun r x ↦ Gt x r)
    (fun _ hr ↦ sliceNsf hG_cont hr)
    (hGt_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ h ↦ ⟨h.2, h.1⟩)
    (fun t ht x hx ↦ hG_deriv x hx t ht) ht₀

private lemma hasDerivWithinAt_nsf_Ioc {G Gt : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hGt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gt p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hG_deriv : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → ∀ (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun r ↦ G x r) (Gt x t) (Set.Ici 0) t)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t ↦ ∫ y in (-1 : ℝ)..x, G y t)
      (∫ y in (-1 : ℝ)..x, Gt y t₀) (Set.Ici 0) t₀ :=
  hasDerivWithinAt_integral_Ioc_left
    (F := fun r y ↦ G y r) (Ft := fun r y ↦ Gt y r)
    (fun _ hr ↦ sliceNsf hG_cont hr)
    (hGt_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ h ↦ ⟨h.2, h.1⟩)
    (fun t ht y hy ↦ hG_deriv y hy t ht) hx ht₀

namespace LagrangianNSFSol

variable {μ κ M : ℝ} {ρ₀ v₀ Θ₀ : ℝ → ℝ}

/-- Total conserved mass $\mathcal{M}_0 = \int_{-1}^1 \rho_0(x)\,dx > 0$. -/
@[expose] def totalMass (_sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ρ₀ x

theorem totalMass_pos (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) : 0 < sol.totalMass :=
  intervalIntegral.integral_pos (by norm_num) sol.ρ₀_cont
    (fun _ hx ↦ (sol.ρ₀_pos ⟨hx.1.le, hx.2⟩).le) ⟨0, by norm_num, sol.ρ₀_pos (by norm_num)⟩

/-- Initial kinetic energy $\int_{-1}^1 \rho_0(x)\,v_0(x)^2\,dx \ge 0$. -/
@[expose] def initialKineticEnergy (_sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x ^ 2

theorem initialKineticEnergy_def (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) :
    sol.initialKineticEnergy = ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x ^ 2 :=
  rfl

theorem initialKineticEnergy_nonneg (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) :
    0 ≤ sol.initialKineticEnergy :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
    mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)

/-- Initial thermal energy $\int_{-1}^1 \rho_0(x)\,\Theta_0(x)\,dx \ge 0$. -/
@[expose] def initialThermalEnergy (_sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ρ₀ x * Θ₀ x

theorem initialThermalEnergy_nonneg (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) :
    0 ≤ sol.initialThermalEnergy :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
    mul_nonneg (sol.ρ₀_pos hx).le (sol.Θ₀_nonneg hx)

/-- Basic initial total energy $\frac{1}{2}\int_{-1}^1 \rho_0 v_0^2\,dx +
\int_{-1}^1 \rho_0 \Theta_0\,dx \ge 0$. -/
@[expose] def basicInitialEnergy (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) : ℝ :=
  (1 / 2) * sol.initialKineticEnergy + sol.initialThermalEnergy

variable (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀)

theorem basicInitialEnergy_nonneg : 0 ≤ sol.basicInitialEnergy := by
  dsimp only [basicInitialEnergy]
  have := sol.initialKineticEnergy_nonneg
  have := sol.initialThermalEnergy_nonneg
  linarith

/-! ### 2. Basic Energy Dissipation (`\label{nsf:001}`–`\label{nsf:002}`) -/

private lemma theta_x_bc_signs {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sol.Θx (-1) t ∧ sol.Θx 1 t ≤ 0 := by
  refine ⟨?_, ?_⟩
  · have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ h ↦ Set.mem_compl_singleton_iff.mpr h.ne'
    have hd : Tendsto (fun r : ℝ ↦ r⁻¹ * (sol.Θ (-1 + r) t - sol.Θ (-1) t)) (𝓝[>] 0)
        (𝓝 (sol.Θx (-1) t)) := by
      have h0 := sol.hasDerivAt_Θ_x ht (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
      simpa [smul_eq_mul] using h0.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)
    refine ge_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with r hr
    have hmem : -1 + r ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [sol.Θ_bc_left ht, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hr.1.le) (sol.Θ_nonneg hmem ht)
  · have hsub : Set.Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ h ↦ Set.mem_compl_singleton_iff.mpr h.ne
    have hd : Tendsto (fun r : ℝ ↦ r⁻¹ * (sol.Θ (1 + r) t - sol.Θ 1 t)) (𝓝[<] 0)
        (𝓝 (sol.Θx 1 t)) := by
      have h0 := sol.hasDerivAt_Θ_x ht (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
      simpa [smul_eq_mul] using h0.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)
    refine le_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-2 : ℝ) < 0)] with r hr
    have hmem : 1 + r ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [sol.Θ_bc_right ht, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hr.2.le) (sol.Θ_nonneg hmem ht)

/-- **Basic total-energy dissipation**: for $\mu > 0$, $\kappa > 0$, $M \ne 0$,
and $t \ge 0$,
$$\frac{d}{dt}\left(\frac{1}{2}\int_{-1}^1 \rho_0(x)\,v(x, t)^2\,dx +
\int_{-1}^1 \rho_0(x)\,\Theta(x, t)\,dx\right) =
\kappa \frac{\Theta_x(1, t)}{\eta_x(1, t)} -
\kappa \frac{\Theta_x(-1, t)}{\eta_x(-1, t)} \le 0.$$ -/
theorem basic_energy_deriv (hκ : 0 < κ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ (1 / 2) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x s ^ 2) +
        ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x s)
      (κ * (sol.Θx 1 t / sol.ηx 1 t) - κ * (sol.Θx (-1) t / sol.ηx (-1) t))
      (Set.Ici 0) t ∧
    κ * (sol.Θx 1 t / sol.ηx 1 t) - κ * (sol.Θx (-1) t / sol.ηx (-1) t) ≤ 0 := by
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  refine ⟨?_, ?_⟩
  · have hd_v : HasDerivWithinAt
        (fun s ↦ (1 / 2) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x s ^ 2)
        (∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t)) (Set.Ici 0) t := by
      have hd0 := hasDerivWithinAt_nsf_Icc
        (G := fun x s ↦ ρ₀ x * sol.v x s ^ 2)
        (Gt := fun x s ↦ 2 * (ρ₀ x * (sol.v x s * sol.vt x s)))
        (hρ_prod.mul (sol.v_cont.pow 2))
        (continuousOn_const.mul (hρ_prod.mul (sol.v_cont.mul sol.vt_cont)))
        (fun x hx s hs ↦ by
          convert ((sol.hasDerivWithinAt_v_t hx hs).pow 2).const_mul (ρ₀ x) using 1
          ring) ht
      convert hd0.const_mul (1 / 2) using 1
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      ring
    have hd_Θ : HasDerivWithinAt
        (fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x s)
        (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t) (Set.Ici 0) t :=
      hasDerivWithinAt_nsf_Icc
        (G := fun x s ↦ ρ₀ x * sol.Θ x s)
        (Gt := fun x s ↦ ρ₀ x * sol.Θt x s)
        (hρ_prod.mul sol.Θ_cont)
        (hρ_prod.mul sol.Θt_cont)
        (fun x hx s hs ↦ (sol.hasDerivWithinAt_Θ_t hx hs).const_mul (ρ₀ x)) ht
    have hibp_v : ∫ x in (-1 : ℝ)..1,
        sol.v x t * (ρ₀ x * sol.vt x t) =
        -∫ x in (-1 : ℝ)..1,
          sol.vx x t * (μ * (sol.vx x t / sol.ηx x t) -
            (1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t)) := by
      apply integral_mul_deriv_eq_zero_of_boundary_zero
        (fun _ hx ↦ sol.hasDerivAt_v_x ht hx)
        (fun _ hx ↦ sol.pde_v hx ht)
        (sliceNsf sol.vx_cont ht)
        ((sol.ρ₀_cont).mul (sliceNsf sol.vt_cont ht))
      · rw [sol.v_bc_left ht, sol.Θ_bc_left ht]
        ring
      · rw [sol.v_bc_right ht, sol.Θ_bc_right ht]
        ring
    have hftc_Θ : ∫ x in (-1 : ℝ)..1,
        (ρ₀ x * sol.Θt x t + (1 / M ^ 2) * ρ₀ x * sol.Θ x t * (sol.vx x t / sol.ηx x t) -
          μ * (sol.vx x t ^ 2 / sol.ηx x t)) =
        κ * (sol.Θx 1 t / sol.ηx 1 t) - κ * (sol.Θx (-1) t / sol.ηx (-1) t) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ξ ↦ κ * (sol.Θx ξ t / sol.ηx ξ t)) (a := (-1 : ℝ)) (b := 1)
        (fun x hx ↦ ?_) ?_
      · rw [Set.uIcc_of_le (by norm_num)] at hx
        convert sol.pde_Θ hx ht using 1
      · apply intIccNsf (by norm_num)
        refine (((sol.ρ₀_cont.mul (sliceNsf sol.Θt_cont ht)).add
          ((((continuousOn_const.mul sol.ρ₀_cont).mul (sliceNsf sol.Θ_cont ht)).mul
            ((sliceNsf sol.vx_cont ht).div (sliceNsf sol.ηx_cont ht)
              fun _ hx ↦ (sol.ηx_pos hx ht).ne')))).sub
          (continuousOn_const.mul (((sliceNsf sol.vx_cont ht).pow 2).div
            (sliceNsf sol.ηx_cont ht) fun _ hx ↦ (sol.ηx_pos hx ht).ne')))
    have hv_slice : IntervalIntegrable (fun x ↦ sol.v x t * (ρ₀ x * sol.vt x t))
        volume (-1) 1 :=
      intIccNsf (by norm_num) ((sliceNsf sol.v_cont ht).mul
        (sol.ρ₀_cont.mul (sliceNsf sol.vt_cont ht)))
    have hΘ_slice : IntervalIntegrable (fun x ↦ ρ₀ x * sol.Θt x t) volume (-1) 1 :=
      intIccNsf (by norm_num) (sol.ρ₀_cont.mul (sliceNsf sol.Θt_cont ht))
    have hsum_eq : (∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t)) +
        (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t) =
        κ * (sol.Θx 1 t / sol.ηx 1 t) - κ * (sol.Θx (-1) t / sol.ηx (-1) t) := by
      have h1 : (∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t)) =
          ∫ x in (-1 : ℝ)..1, sol.v x t * (ρ₀ x * sol.vt x t) := by
        apply intervalIntegral.integral_congr; intro x _; ring
      have hrem_int : IntervalIntegrable
          (fun x ↦ (1 / M ^ 2) * ρ₀ x * sol.Θ x t * (sol.vx x t / sol.ηx x t) -
            μ * (sol.vx x t ^ 2 / sol.ηx x t)) volume (-1) 1 :=
        intIccNsf (by norm_num)
          (((((continuousOn_const.mul sol.ρ₀_cont).mul (sliceNsf sol.Θ_cont ht)).mul
            ((sliceNsf sol.vx_cont ht).div (sliceNsf sol.ηx_cont ht)
              fun _ hx ↦ (sol.ηx_pos hx ht).ne'))).sub
          (continuousOn_const.mul (((sliceNsf sol.vx_cont ht).pow 2).div
            (sliceNsf sol.ηx_cont ht) fun _ hx ↦ (sol.ηx_pos hx ht).ne')))
      have hsplit_Θ : ∫ x in (-1 : ℝ)..1,
          (ρ₀ x * sol.Θt x t + (1 / M ^ 2) * ρ₀ x * sol.Θ x t * (sol.vx x t / sol.ηx x t) -
            μ * (sol.vx x t ^ 2 / sol.ηx x t)) =
          (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t) +
          ∫ x in (-1 : ℝ)..1, ((1 / M ^ 2) * ρ₀ x * sol.Θ x t * (sol.vx x t / sol.ηx x t) -
            μ * (sol.vx x t ^ 2 / sol.ηx x t)) := by
        rw [← intervalIntegral.integral_add hΘ_slice hrem_int]
        apply intervalIntegral.integral_congr; intro x _; dsimp only; ring
      have hneg_eq : (-∫ x in (-1 : ℝ)..1,
          sol.vx x t * (μ * (sol.vx x t / sol.ηx x t) -
            (1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t))) =
          ∫ x in (-1 : ℝ)..1, ((1 / M ^ 2) * ρ₀ x * sol.Θ x t * (sol.vx x t / sol.ηx x t) -
            μ * (sol.vx x t ^ 2 / sol.ηx x t)) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr; intro x _; ring
      linarith [h1, hibp_v, hneg_eq, hftc_Θ, hsplit_Θ]
    convert hd_v.add hd_Θ using 1
    exact hsum_eq.symm
  · obtain ⟨h_left, h_right⟩ := sol.theta_x_bc_signs ht
    have hη_neg := sol.ηx_pos (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1) ht
    have hη_pos := sol.ηx_pos (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) ht
    have h1 : 0 ≤ κ * (sol.Θx (-1) t / sol.ηx (-1) t) :=
      mul_nonneg hκ.le (div_nonneg h_left hη_neg.le)
    have h2 : κ * (sol.Θx 1 t / sol.ηx 1 t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hκ.le (div_nonpos_of_nonpos_of_nonneg h_right hη_pos.le)
    linarith

/-- **Basic total-energy bound**: for all $t \ge 0$,
$$\frac{1}{2}\int_{-1}^1 \rho_0(x)\,v(x, t)^2\,dx + \int_{-1}^1 \rho_0(x)\,\Theta(x, t)\,dx
\le \frac{1}{2}\int_{-1}^1 \rho_0(x)\,v_0(x)^2\,dx + \int_{-1}^1 \rho_0(x)\,\Theta_0(x)\,dx.$$ -/
theorem basic_energy_le_initial (hκ : 0 < κ) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
      ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ≤ sol.basicInitialEnergy := by
  let E : ℝ → ℝ := fun s ↦
    (1 / 2) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x s ^ 2) +
      ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x s
  have hE_cont : ContinuousOn E (Set.Ici 0) :=
    fun s hs ↦ (sol.basic_energy_deriv hκ hs).1.continuousWithinAt
  have hanti : AntitoneOn E (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hE_cont
      (fun s hs ↦ ((sol.basic_energy_deriv hκ (interior_subset hs)).1).mono interior_subset)
      (fun s hs ↦ (sol.basic_energy_deriv hκ (interior_subset hs)).2)
  have hle : E t ≤ E 0 := hanti Set.self_mem_Ici ht ht
  have hv0 : (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x 0 ^ 2) = sol.initialKineticEnergy := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx; dsimp only; rw [sol.v_init hx]
  have hΘ0 : (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x 0) = sol.initialThermalEnergy := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx; dsimp only; rw [sol.Θ_init hx]
  have hE0 : E 0 = sol.basicInitialEnergy := by
    dsimp only [E, basicInitialEnergy]; rw [hv0, hΘ0]
  dsimp only [E] at hle
  rw [hv0, hΘ0] at hle
  dsimp only [basicInitialEnergy]
  linarith

/-! ### 3. Variation-of-Constants Jacobian Formula (`\label{nsf:003}`–`\label{asmp:aprior-2}`) -/

/-- **Integrated momentum–temperature relation**: for all $x \in [-1, 1]$
and $t \ge 0$,
$$\partial_t\int_{-1}^x \rho_0(y)\,v(y, t)\,dy + \frac{1}{M^2}\frac{\rho_0(x)\,\Theta(x, t)}
{\eta_x(x, t)} = \mu \frac{v_x(x, t)}{\eta_x(x, t)}.$$ -/
theorem spatial_momentum_temp_deriv {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s)
      (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t) (Set.Ici 0) t ∧
    (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t) +
      (1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t) =
      μ * (sol.vx x t / sol.ηx x t) := by
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  refine ⟨?_, ?_⟩
  · exact hasDerivWithinAt_nsf_Ioc
      (G := fun y s ↦ ρ₀ y * sol.v y s)
      (Gt := fun y s ↦ ρ₀ y * sol.vt y s)
      (hρ_prod.mul sol.v_cont)
      (hρ_prod.mul sol.vt_cont)
      (fun y hy s hs ↦ (sol.hasDerivWithinAt_v_t hy hs).const_mul (ρ₀ y)) hx ht
  · have hsub : Set.uIcc (-1 : ℝ) x ⊆ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le hx.1]
      exact fun _ hy ↦ ⟨hy.1, hy.2.trans hx.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ sol.pde_v (hsub hy) ht)
      ((sol.ρ₀_cont.mul (sliceNsf sol.vt_cont ht)).mono hsub).intervalIntegrable
    rw [sol.v_bc_left ht, sol.Θ_bc_left ht] at hftc
    linarith [show μ * (0 / sol.ηx (-1) t) - (1 / M ^ 2) * (ρ₀ (-1) * 0 / sol.ηx (-1) t) = 0 by
      ring]

/-- **Variation-of-constants formula for the Jacobian**: for $\mu > 0$,
$x \in [-1, 1]$, and $t \ge 0$,
$$\eta_x(x, t) = \exp\!\left(\frac{1}{\mu}\int_{-1}^x \rho_0(y)\,v(y, t)\,dy -
\frac{1}{\mu}\int_{-1}^x \rho_0(y)\,v_0(y)\,dy\right) +
\frac{1}{\mu M^2}\int_0^t \rho_0(x)\,\Theta(x, s)
\exp\!\left(\frac{1}{\mu}\int_{-1}^x \rho_0(y)\,v(y, t)\,dy -
\frac{1}{\mu}\int_{-1}^x \rho_0(y)\,v(y, s)\,dy\right) ds.$$ -/
theorem jacobian_variation_of_constants (hμ : 0 < μ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    sol.ηx x t =
      Real.exp ((1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) -
        (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y)) +
      (1 / (μ * M ^ 2)) * ∫ s in (0 : ℝ)..t,
        ρ₀ x * sol.Θ x s *
          Real.exp ((1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) -
            (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s)) := by
  let Q : ℝ → ℝ := fun s ↦ (1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s
  let Q' : ℝ → ℝ := fun s ↦ (1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y s
  have hQ_deriv : ∀ s ≥ 0, HasDerivWithinAt Q (Q' s) (Set.Ici 0) s :=
    fun s hs ↦ ((sol.spatial_momentum_temp_deriv hx hs).1).const_mul (1 / μ)
  let E : ℝ → ℝ := fun s ↦ sol.ηx x s * Real.exp (-Q s)
  let E' : ℝ → ℝ := fun s ↦ (1 / (μ * M ^ 2)) * (ρ₀ x * sol.Θ x s * Real.exp (-Q s))
  have hE_deriv : ∀ s ≥ 0, HasDerivWithinAt E (E' s) (Set.Ici 0) s := by
    intro s hs
    have hexp_d : HasDerivWithinAt (fun r ↦ Real.exp (-Q r))
        (Real.exp (-Q s) * -Q' s) (Set.Ici 0) s :=
      (hQ_deriv s hs).neg.exp
    convert (sol.hasDerivWithinAt_ηx_t hx hs).mul hexp_d using 1
    have hode := (sol.spatial_momentum_temp_deriv hx hs).2
    have hη_ne : sol.ηx x s ≠ 0 := (sol.ηx_pos hx hs).ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    dsimp only [E', Q']
    have hvx_alg : sol.vx x s - (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y s) * sol.ηx x s =
        (1 / (μ * M ^ 2)) * (ρ₀ x * sol.Θ x s) := by
      have hmul := congr_arg (fun z ↦ (sol.ηx x s / μ) * z) hode
      have h1 : (sol.ηx x s / μ) * ((∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y s) +
          (1 / M ^ 2) * (ρ₀ x * sol.Θ x s / sol.ηx x s)) =
          (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y s) * sol.ηx x s +
            (1 / (μ * M ^ 2)) * (ρ₀ x * sol.Θ x s) := by field_simp
      have h2 : (sol.ηx x s / μ) * (μ * (sol.vx x s / sol.ηx x s)) = sol.vx x s := by field_simp
      linarith
    calc
      (1 / (μ * M ^ 2)) * (ρ₀ x * sol.Θ x s * Real.exp (-Q s))
          = ((1 / (μ * M ^ 2)) * (ρ₀ x * sol.Θ x s)) * Real.exp (-Q s) := by ring
      _ = (sol.vx x s - (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y s) * sol.ηx x s) *
            Real.exp (-Q s) := by rw [← hvx_alg]
      _ = sol.vx x s * Real.exp (-Q s) + sol.ηx x s * (Real.exp (-Q s) * -Q' s) := by
            dsimp only [Q']; ring
  have hE'_cont : ContinuousOn E' (Set.Icc 0 t) := by
    have hQ_cont : ContinuousOn Q (Set.Ici 0) :=
      fun s hs ↦ (hQ_deriv s hs).continuousWithinAt
    have hΘ_c : ContinuousOn (fun s ↦ sol.Θ x s) (Set.Icc 0 t) :=
      sol.Θ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (by rintro s (hs : s ∈ Set.Icc 0 t); exact ⟨hx, hs.1⟩)
    exact continuousOn_const.mul
      ((continuousOn_const.mul hΘ_c).mul
        (Real.continuous_exp.comp_continuousOn
          (hQ_cont.neg.mono (by rintro s (hs : s ∈ Set.Icc 0 t); exact hs.1))))
  have hftc : ∫ s in (0 : ℝ)..t, E' s = E t - E 0 := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos
        (fun s hs ↦ (hE_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
        (intIccNsf ht hE'_cont)
        ((hE_deriv 0 le_rfl).continuousWithinAt.mono Set.Ioi_subset_Ici_self)
        ((hE_deriv t ht).hasDerivAt (Ici_mem_nhds ht_pos)).continuousAt.continuousWithinAt
  have hE0 : E 0 = Real.exp (-Q 0) := by
    dsimp only [E]
    rw [sol.ηx_init hx, one_mul]
  have hQ0 : Q 0 = (1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y := by
    dsimp only [Q]
    congr 1
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hx.1] at hy
    dsimp only
    rw [sol.v_init ⟨hy.1, hy.2.trans hx.2⟩]
  have hmul_exp := congr_arg (fun z ↦ Real.exp (Q t) * z) hftc
  have hlhs : Real.exp (Q t) * ∫ s in (0 : ℝ)..t, E' s =
      (1 / (μ * M ^ 2)) * ∫ s in (0 : ℝ)..t,
        ρ₀ x * sol.Θ x s * Real.exp (Q t - Q s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [E']
    calc
      Real.exp (Q t) * ((1 / (μ * M ^ 2)) * (ρ₀ x * sol.Θ x s * Real.exp (-Q s)))
          = (1 / (μ * M ^ 2)) * (ρ₀ x * sol.Θ x s * (Real.exp (Q t) * Real.exp (-Q s))) := by ring
      _ = (1 / (μ * M ^ 2)) * (ρ₀ x * sol.Θ x s * Real.exp (Q t - Q s)) := by
            rw [← Real.exp_add, sub_eq_add_neg]
  have hrhs : Real.exp (Q t) * (E t - E 0) =
      sol.ηx x t - Real.exp (Q t - Q 0) := by
    rw [hE0]
    dsimp only [E]
    calc
      Real.exp (Q t) * (sol.ηx x t * Real.exp (-Q t) - Real.exp (-Q 0))
          = sol.ηx x t * (Real.exp (Q t) * Real.exp (-Q t)) -
              Real.exp (Q t) * Real.exp (-Q 0) := by ring
      _ = sol.ηx x t * Real.exp (Q t + -Q t) - Real.exp (Q t + -Q 0) := by
            rw [← Real.exp_add, ← Real.exp_add]
      _ = sol.ηx x t - Real.exp (Q t - Q 0) := by
            simp [sub_eq_add_neg]
  rw [hlhs, hrhs, hQ0] at hmul_exp
  linarith

/-- Uniform constant $c_3 > 1$ in the Jacobian bounds `\eqref{nsf:005}`, independent of $M$
and $t$. -/
@[expose] def nsfJacobianBound (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) (μ : ℝ) : ℝ :=
  Real.exp (2 * Real.sqrt (2 * sol.totalMass * sol.basicInitialEnergy) / μ) + 1

theorem one_lt_nsfJacobianBound (hμ : 0 < μ) : 1 < sol.nsfJacobianBound μ := by
  dsimp only [nsfJacobianBound]
  have h1 : 1 ≤ Real.exp (2 * Real.sqrt (2 * sol.totalMass * sol.basicInitialEnergy) / μ) :=
    Real.one_le_exp (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hμ.le)
  linarith

theorem nsfJacobianBound_pos (hμ : 0 < μ) : 0 < sol.nsfJacobianBound μ :=
  zero_lt_one.trans (sol.one_lt_nsfJacobianBound hμ)

/-- **Pointwise Jacobian bounds**: for $\mu > 0$, $\kappa > 0$, $M \ne 0$,
$x \in [-1, 1]$, and $t \ge 0$,
$$\frac{1}{c_3} \le \eta_x(x, t) \le
c_3 + \frac{c_3}{\mu M^2}\int_0^t \rho_0(x)\,\Theta(x, s)\,ds.$$ -/
theorem jacobian_bounds (hμ : 0 < μ) (hκ : 0 < κ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    1 / sol.nsfJacobianBound μ ≤ sol.ηx x t ∧
    sol.ηx x t ≤ sol.nsfJacobianBound μ +
      (sol.nsfJacobianBound μ / (μ * M ^ 2)) * ∫ s in (0 : ℝ)..t, ρ₀ x * sol.Θ x s := by
  let B : ℝ := Real.sqrt (2 * sol.totalMass * sol.basicInitialEnergy)
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  have hQ_bd : ∀ s ≥ 0,
      |(1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s| ≤ B / μ := by
    intro s hs
    have hcs := weighted_cauchy_schwarz_Ioc sol.ρ₀_cont
      (fun _ hy ↦ (sol.ρ₀_pos hy).le) (sliceNsf sol.v_cont hs) hx
    have hmon2 : ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.v y s ^ 2 ≤ 2 * sol.basicInitialEnergy := by
      have hΘ_nonneg : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.Θ y s :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ₀_pos hy).le (sol.Θ_nonneg hy hs)
      have hbe := sol.basic_energy_le_initial hκ hs
      linarith
    have hsq_le : (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s) ^ 2 ≤ B ^ 2 := by
      have hB_sq : B ^ 2 = 2 * sol.totalMass * sol.basicInitialEnergy :=
        Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) sol.totalMass_pos.le)
          sol.basicInitialEnergy_nonneg)
      have hprod := mul_le_mul_of_nonneg_left hmon2 sol.totalMass_pos.le
      have htot : sol.totalMass = ∫ y in (-1 : ℝ)..1, ρ₀ y := rfl
      rw [← htot] at hcs
      have hcomm : sol.totalMass * (2 * sol.basicInitialEnergy) =
          2 * sol.totalMass * sol.basicInitialEnergy := by ring
      linarith
    have habs_int : |∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s| ≤ B :=
      abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hB_nonneg)
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hμ), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right habs_int hμ.le
  have hQ0_bd : |(1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y| ≤ B / μ := by
    have h0 := hQ_bd 0 le_rfl
    have heq : (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y 0) = ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le hx.1] at hy
      dsimp only
      rw [sol.v_init ⟨hy.1, hy.2.trans hx.2⟩]
    rwa [heq] at h0
  have hexp_diff : ∀ s ≥ 0,
      1 / sol.nsfJacobianBound μ ≤
        Real.exp ((1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) -
          (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s)) ∧
      Real.exp ((1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) -
        (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s)) ≤
        sol.nsfJacobianBound μ := by
    intro s hs
    have hQt := abs_le.mp (hQ_bd t ht)
    have hQs := abs_le.mp (hQ_bd s hs)
    have h2B_lo : -(2 * B / μ) = -(B / μ) - (B / μ) := by ring
    have h2B_hi : 2 * B / μ = B / μ + B / μ := by ring
    have hdiff_lo : -(2 * B / μ) ≤
        (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) -
          (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s) := by linarith
    have hdiff_hi : (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) -
          (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s) ≤ 2 * B / μ := by linarith
    refine ⟨?_, ?_⟩
    · have hc3_pos := sol.nsfJacobianBound_pos hμ
      have h1 : 1 / sol.nsfJacobianBound μ ≤ Real.exp (-(2 * B / μ)) := by
        rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div hc3_pos (Real.exp_pos _)]
        dsimp only [nsfJacobianBound, B]
        linarith
      exact h1.trans (Real.exp_le_exp.mpr hdiff_lo)
    · have h2 : Real.exp (2 * B / μ) ≤ sol.nsfJacobianBound μ := by
        dsimp only [nsfJacobianBound, B]
        linarith
      exact (Real.exp_le_exp.mpr hdiff_hi).trans h2
  have hexp_init :
      1 / sol.nsfJacobianBound μ ≤
        Real.exp ((1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) -
          (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y)) ∧
      Real.exp ((1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) -
        (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y)) ≤
        sol.nsfJacobianBound μ := by
    have h0 := hexp_diff 0 le_rfl
    have heq : (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y 0) = ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le hx.1] at hy
      dsimp only
      rw [sol.v_init ⟨hy.1, hy.2.trans hx.2⟩]
    rwa [heq] at h0
  have hvoc := sol.jacobian_variation_of_constants hμ hx ht
  have hint_nonneg : 0 ≤ (1 / (μ * M ^ 2)) * ∫ s in (0 : ℝ)..t,
      ρ₀ x * sol.Θ x s *
        Real.exp ((1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) -
          (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s)) := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun s hs ↦ ?_)
    exact mul_nonneg (mul_nonneg (sol.ρ₀_pos hx).le (sol.Θ_nonneg hx hs.1)) (Real.exp_pos _).le
  refine ⟨by linarith [hexp_init.1], ?_⟩
  have hcont_exp : ContinuousOn
      (fun s ↦ Real.exp ((1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) -
        (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s))) (Set.Icc 0 t) := by
    have hd_int : ∀ s ≥ 0, HasDerivWithinAt
        (fun r ↦ (1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y r)
        ((1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y s) (Set.Ici 0) s :=
      fun s hs ↦ ((sol.spatial_momentum_temp_deriv hx hs).1).const_mul (1 / μ)
    have hc_int : ContinuousOn
        (fun r ↦ (1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y r) (Set.Ici 0) :=
      fun r hr ↦ (hd_int r hr).continuousWithinAt
    exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.sub hc_int).mono fun _ h ↦ h.1)
  have hΘ_slice : ContinuousOn (fun s ↦ ρ₀ x * sol.Θ x s) (Set.Icc 0 t) :=
    continuousOn_const.mul
      (sol.Θ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hx, hs.1⟩)
  have hint_upper : ∫ s in (0 : ℝ)..t,
      ρ₀ x * sol.Θ x s *
        Real.exp ((1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) -
          (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s)) ≤
    sol.nsfJacobianBound μ * ∫ s in (0 : ℝ)..t, ρ₀ x * sol.Θ x s := by
    have hmul_c : sol.nsfJacobianBound μ * ∫ s in (0 : ℝ)..t, ρ₀ x * sol.Θ x s =
        ∫ s in (0 : ℝ)..t, sol.nsfJacobianBound μ * (ρ₀ x * sol.Θ x s) :=
      (intervalIntegral.integral_const_mul _ _).symm
    rw [hmul_c]
    refine intervalIntegral.integral_mono_on ht
      (intIccNsf ht (hΘ_slice.mul hcont_exp))
      (intIccNsf ht (continuousOn_const.mul hΘ_slice)) ?_
    intro s hs
    have hprod_nonneg : 0 ≤ ρ₀ x * sol.Θ x s :=
      mul_nonneg (sol.ρ₀_pos hx).le (sol.Θ_nonneg hx hs.1)
    exact (mul_le_mul_of_nonneg_left (hexp_diff s hs.1).2 hprod_nonneg).trans_eq (mul_comm _ _)
  have hcoef_nonneg : 0 ≤ 1 / (μ * M ^ 2) := by positivity
  have hmul_up := mul_le_mul_of_nonneg_left hint_upper hcoef_nonneg
  have hrew_up : (1 / (μ * M ^ 2)) *
      (sol.nsfJacobianBound μ * ∫ s in (0 : ℝ)..t, ρ₀ x * sol.Θ x s) =
      (sol.nsfJacobianBound μ / (μ * M ^ 2)) * ∫ s in (0 : ℝ)..t, ρ₀ x * sol.Θ x s := by ring
  linarith [hexp_init.2]

/-- **A priori temperature integral assumption**: on $[0, T]$,
$$\sup_{(x, t) \in [-1, 1] \times [0, T]} \frac{1}{\mu M^2}\int_0^t \rho_0(x)\,\Theta(x, s)\,ds
\le 1.$$ -/
@[expose] def AprioriTempBound (T : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) T,
    (1 / (μ * M ^ 2)) * ∫ s in (0 : ℝ)..t, ρ₀ x * sol.Θ x s ≤ 1

/-- **Uniform two-sided Jacobian control**: under `AprioriTempBound T`,
for all $(x, t) \in [-1, 1] \times [0, T]$,
$$\frac{1}{2 c_3} \le \eta_x(x, t) \le 2 c_3 \qquad\text{and}\qquad
\frac{1}{2 c_3} \le \frac{1}{\eta_x(x, t)} \le c_3 \le 2 c_3.$$ -/
theorem jacobian_bounds_of_apriori (hμ : 0 < μ) (hκ : 0 < κ) {T : ℝ}
    (hap : sol.AprioriTempBound T) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    1 / (2 * sol.nsfJacobianBound μ) ≤ sol.ηx x t ∧
    sol.ηx x t ≤ 2 * sol.nsfJacobianBound μ ∧
    1 / (2 * sol.nsfJacobianBound μ) ≤ (sol.ηx x t)⁻¹ ∧
    (sol.ηx x t)⁻¹ ≤ sol.nsfJacobianBound μ := by
  obtain ⟨hlo, hhi⟩ := sol.jacobian_bounds hμ hκ hx ht.1
  have hc3_pos := sol.nsfJacobianBound_pos hμ
  have hη_pos := sol.ηx_pos hx ht.1
  have hap_xt := hap x hx t ht
  have hupper : sol.ηx x t ≤ 2 * sol.nsfJacobianBound μ := by
    have hmul := mul_le_mul_of_nonneg_left hap_xt hc3_pos.le
    have hrew : sol.nsfJacobianBound μ *
        ((1 / (μ * M ^ 2)) * ∫ s in (0 : ℝ)..t, ρ₀ x * sol.Θ x s) =
        (sol.nsfJacobianBound μ / (μ * M ^ 2)) * ∫ s in (0 : ℝ)..t, ρ₀ x * sol.Θ x s := by ring
    linarith
  have hlower : 1 / (2 * sol.nsfJacobianBound μ) ≤ sol.ηx x t := by
    have h1 : 1 / (2 * sol.nsfJacobianBound μ) ≤ 1 / sol.nsfJacobianBound μ :=
      one_div_le_one_div_of_le hc3_pos (by linarith)
    linarith
  have hinv_upper : (sol.ηx x t)⁻¹ ≤ sol.nsfJacobianBound μ := by
    rw [inv_le_comm₀ hη_pos hc3_pos]
    simpa [one_div] using hlo
  have hinv_lower : 1 / (2 * sol.nsfJacobianBound μ) ≤ (sol.ηx x t)⁻¹ := by
    rw [one_div, inv_le_inv₀ (by positivity) hη_pos]
    exact hupper
  exact ⟨hlower, hupper, hinv_lower, hinv_upper⟩

/-! ### 4. Velocity $L^2$ and $v_x / \eta_x$ Estimates under `\eqref{asmp:aprior}`
(`\label{nsf:006}`–`\label{nsf:0082}`) -/

/-- Conservation of total momentum: if $\int_{-1}^1 \rho_0(x)\,v_0(x)\,dx = 0$, then
$\int_{-1}^1 \rho_0(x)\,v(x, t)\,dx = 0$ and $\int_{-1}^1 \rho_0(x)\,v_t(x, t)\,dx = 0$
for all $t \ge 0$. -/
theorem momentum_conserved (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t = 0) ∧
    (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t = 0) := by
  have hdt : ∀ s ≥ 0,
      HasDerivWithinAt (fun r ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x r) 0 (Set.Ici 0) s ∧
      ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s = 0 := by
    intro s hs
    obtain ⟨hd, hode⟩ := sol.spatial_momentum_temp_deriv (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) hs
    rw [sol.v_bc_right hs, sol.Θ_bc_right hs] at hode
    have hzero : ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s = 0 := by
      linarith [show (1 / M ^ 2) * (ρ₀ 1 * 0 / sol.ηx 1 s) = 0 by ring,
        show μ * (0 / sol.ηx 1 s) = 0 by ring]
    rw [hzero] at hd
    exact ⟨hd, hzero⟩
  let P : ℝ → ℝ := fun r ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x r
  have hP_cont : ContinuousOn P (Set.Ici 0) :=
    fun s hs ↦ (hdt s hs).1.continuousWithinAt
  have hanti : AntitoneOn P (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hP_cont
      (fun s hs ↦ ((hdt s (interior_subset hs)).1).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hmono : MonotoneOn P (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hP_cont
      (fun s hs ↦ ((hdt s (interior_subset hs)).1).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hP0 : P 0 = 0 := by
    dsimp only [P]
    have heq : (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x 0) = ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      dsimp only
      rw [sol.v_init hx]
    rw [heq, hmom]
  have hPt : P t = 0 := le_antisymm ((hanti Set.self_mem_Ici ht ht).trans hP0.le)
    (hP0.ge.trans (hmono Set.self_mem_Ici ht ht))
  exact ⟨hPt, (hdt t ht).2⟩

/-- Positive lower bound $\rho_{\min} = \min_{x \in [-1, 1]} \rho_0(x) > 0$. -/
noncomputable def minDensity (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) : ℝ :=
  ρ₀ (isCompact_Icc.exists_isMinOn (⟨(0 : ℝ), by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty)
    sol.ρ₀_cont).choose

theorem minDensity_pos : 0 < sol.minDensity :=
  sol.ρ₀_pos (isCompact_Icc.exists_isMinOn (⟨(0 : ℝ), by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty)
    sol.ρ₀_cont).choose_spec.1

theorem minDensity_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : sol.minDensity ≤ ρ₀ x :=
  (isCompact_Icc.exists_isMinOn (⟨(0 : ℝ), by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty)
    sol.ρ₀_cont).choose_spec.2 hx

/-- Upper bound $\rho_{\max} = \max_{x \in [-1, 1]} \rho_0(x) > 0$. -/
noncomputable def maxDensity (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) : ℝ :=
  ρ₀ (isCompact_Icc.exists_isMaxOn (⟨(0 : ℝ), by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty)
    sol.ρ₀_cont).choose

theorem le_maxDensity {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : ρ₀ x ≤ sol.maxDensity :=
  (isCompact_Icc.exists_isMaxOn (⟨(0 : ℝ), by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty)
    sol.ρ₀_cont).choose_spec.2 hx

theorem maxDensity_le {B : ℝ} (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ρ₀ x ≤ B) : sol.maxDensity ≤ B :=
  hB _ (isCompact_Icc.exists_isMaxOn (⟨(0 : ℝ), by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty)
    sol.ρ₀_cont).choose_spec.1

theorem maxDensity_pos : 0 < sol.maxDensity :=
  lt_of_lt_of_le (sol.ρ₀_pos (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1))
    (sol.le_maxDensity (by norm_num))

/-- Weighted Poincaré constant $C_P = 2 \mathcal{M}_0 > 0$. -/
@[expose] noncomputable def velPoincareConst (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) : ℝ :=
  2 * sol.totalMass

theorem velPoincareConst_pos : 0 < sol.velPoincareConst := by
  dsimp only [velPoincareConst]
  have := sol.totalMass_pos
  positivity

/-- Velocity damping rate $c_4 > 0$, independent of $M$. -/
@[expose] noncomputable def velDecayRate (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) (μ : ℝ) : ℝ :=
  min (μ / (4 * sol.nsfJacobianBound μ * sol.velPoincareConst))
    (μ / (4 * sol.nsfJacobianBound μ))

theorem velDecayRate_pos (hμ : 0 < μ) : 0 < sol.velDecayRate μ := by
  dsimp only [velDecayRate]
  have := sol.nsfJacobianBound_pos hμ
  have := sol.velPoincareConst_pos
  exact lt_min (by positivity) (by positivity)

/-- Temperature-coupling coefficient $c_5 = \frac{2 c_3^3 \rho_{\max}}{\mu} > 0$, independent of
$M$. -/
@[expose] noncomputable def velSourceConst (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) (μ : ℝ) : ℝ :=
  2 * sol.nsfJacobianBound μ ^ 3 * sol.maxDensity / μ

theorem velSourceConst_pos (hμ : 0 < μ) : 0 < sol.velSourceConst μ := by
  dsimp only [velSourceConst]
  have := sol.nsfJacobianBound_pos hμ
  have := sol.maxDensity_pos
  positivity

/-- **Velocity $L^2$ differential inequality (`\label{nsf:006}`–`\label{nsf:007}`)**:
under `AprioriTempBound T` and zero initial momentum, for all $t \in [0, T]$,
$$\frac{d}{dt}\int_{-1}^1 \rho_0(x)\,v(x, t)^2\,dx + c_4 \int_{-1}^1 \rho_0(x)\,v(x, t)^2\,dx +
c_4 \int_{-1}^1 v_x(x, t)^2\,dx \le \frac{c_5}{M^4}\int_{-1}^1 \rho_0(x)\,\Theta(x, t)^2\,dx.$$ -/
theorem velocity_l2_diff_ineq (hμ : 0 < μ) (hκ : 0 < κ)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x s ^ 2)
      (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t)) (Set.Ici 0) t ∧
    (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t)) +
      sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
      sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) ≤
      (sol.velSourceConst μ / M ^ 4) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 := by
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  refine ⟨?_, ?_⟩
  · convert hasDerivWithinAt_nsf_Icc
      (G := fun x s ↦ ρ₀ x * sol.v x s ^ 2)
      (Gt := fun x s ↦ 2 * (ρ₀ x * (sol.v x s * sol.vt x s)))
      (hρ_prod.mul (sol.v_cont.pow 2))
      (continuousOn_const.mul (hρ_prod.mul (sol.v_cont.mul sol.vt_cont)))
      (fun x hx s hs ↦ by
        convert ((sol.hasDerivWithinAt_v_t hx hs).pow 2).const_mul (ρ₀ x) using 1
        ring) ht.1 using 1
    rw [intervalIntegral.integral_const_mul]
  · have hibp : ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t) =
        -∫ x in (-1 : ℝ)..1,
          sol.vx x t * (μ * (sol.vx x t / sol.ηx x t) -
            (1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t)) := by
      have hrew : (∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t)) =
          ∫ x in (-1 : ℝ)..1, sol.v x t * (ρ₀ x * sol.vt x t) := by
        apply intervalIntegral.integral_congr; intro x _; ring
      rw [hrew]
      apply integral_mul_deriv_eq_zero_of_boundary_zero
        (fun _ hx ↦ sol.hasDerivAt_v_x ht.1 hx) (fun _ hx ↦ sol.pde_v hx ht.1)
        (sliceNsf sol.vx_cont ht.1) (sol.ρ₀_cont.mul (sliceNsf sol.vt_cont ht.1))
      · rw [sol.v_bc_left ht.1, sol.Θ_bc_left ht.1]; ring
      · rw [sol.v_bc_right ht.1, sol.Θ_bc_right ht.1]; ring
    let c₃ : ℝ := sol.nsfJacobianBound μ
    have hc₃_pos : 0 < c₃ := sol.nsfJacobianBound_pos hμ
    have hpt : (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t)) +
        (μ / (2 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 ≤
        (sol.velSourceConst μ / M ^ 4) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 := by
      have h1 : 2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t) =
          ∫ x in (-1 : ℝ)..1,
            (-2 * μ * (sol.vx x t ^ 2 / sol.ηx x t) +
              (2 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t)) := by
        rw [hibp, mul_neg, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr; intro x _; ring
      have hsum : (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t)) +
          (μ / (2 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 =
          ∫ x in (-1 : ℝ)..1,
            ((-2 * μ * (sol.vx x t ^ 2 / sol.ηx x t) +
              (2 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t)) +
              (μ / (2 * c₃)) * sol.vx x t ^ 2) := by
        rw [h1, ← intervalIntegral.integral_const_mul]
        exact (intervalIntegral.integral_add
          (intIccNsf (by norm_num) ((continuousOn_const.mul
            (((sliceNsf sol.vx_cont ht.1).pow 2).div (sliceNsf sol.ηx_cont ht.1)
              fun _ hx ↦ (sol.ηx_pos hx ht.1).ne')).add
            (continuousOn_const.mul ((((sol.ρ₀_cont.mul (sliceNsf sol.Θ_cont ht.1)).mul
              (sliceNsf sol.vx_cont ht.1))).div (sliceNsf sol.ηx_cont ht.1)
              fun _ hx ↦ (sol.ηx_pos hx ht.1).ne'))))
          (intIccNsf (by norm_num) (continuousOn_const.mul
            ((sliceNsf sol.vx_cont ht.1).pow 2)))).symm
      rw [hsum, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by norm_num)
        (intIccNsf (by norm_num) (((continuousOn_const.mul
          (((sliceNsf sol.vx_cont ht.1).pow 2).div (sliceNsf sol.ηx_cont ht.1)
            fun _ hx ↦ (sol.ηx_pos hx ht.1).ne')).add
          (continuousOn_const.mul ((((sol.ρ₀_cont.mul (sliceNsf sol.Θ_cont ht.1)).mul
            (sliceNsf sol.vx_cont ht.1))).div (sliceNsf sol.ηx_cont ht.1)
            fun _ hx ↦ (sol.ηx_pos hx ht.1).ne'))).add
          (continuousOn_const.mul ((sliceNsf sol.vx_cont ht.1).pow 2))))
        (intIccNsf (by norm_num) (continuousOn_const.mul
          (sol.ρ₀_cont.mul ((sliceNsf sol.Θ_cont ht.1).pow 2))))
      intro x hx
      simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.div_apply]
      obtain ⟨_, _, hinv_lo, hinv_hi⟩ := sol.jacobian_bounds_of_apriori hμ hκ hap hx ht
      have hη_pos := sol.ηx_pos hx ht.1
      have hinv_eq : (sol.ηx x t)⁻¹ = 1 / sol.ηx x t := inv_eq_one_div _
      have hdiss : (μ / c₃) * sol.vx x t ^ 2 ≤ 2 * μ * (sol.vx x t ^ 2 / sol.ηx x t) := by
        have h1 : (1 / (2 * c₃)) * sol.vx x t ^ 2 ≤ (sol.ηx x t)⁻¹ * sol.vx x t ^ 2 :=
          mul_le_mul_of_nonneg_right hinv_lo (sq_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * μ)
        have hlhs_eq : 2 * μ * ((1 / (2 * c₃)) * sol.vx x t ^ 2) = (μ / c₃) * sol.vx x t ^ 2 := by
          have := hc₃_pos.ne'
          field_simp
        have hrhs_eq : 2 * μ * ((sol.ηx x t)⁻¹ * sol.vx x t ^ 2) =
            2 * μ * (sol.vx x t ^ 2 / sol.ηx x t) := by
          rw [div_eq_mul_inv]
          ring
        linarith
      have hyoung : (2 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t) ≤
          (μ / (2 * c₃)) * sol.vx x t ^ 2 +
          (sol.velSourceConst μ / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2) := by
        have h1 : 0 ≤ (Real.sqrt (μ / (2 * c₃)) * sol.vx x t -
            Real.sqrt (2 * c₃ / μ) * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t))) ^ 2 :=
          sq_nonneg _
        have hs1 : Real.sqrt (μ / (2 * c₃)) ^ 2 = μ / (2 * c₃) := Real.sq_sqrt (by positivity)
        have hs2 : Real.sqrt (2 * c₃ / μ) ^ 2 = 2 * c₃ / μ := Real.sq_sqrt (by positivity)
        have hs12 : Real.sqrt (μ / (2 * c₃)) * Real.sqrt (2 * c₃ / μ) = 1 := by
          rw [← Real.sqrt_mul (by positivity)]
          have hmul : (μ / (2 * c₃)) * (2 * c₃ / μ) = 1 := by
            have := hμ.ne'
            have := hc₃_pos.ne'
            field_simp
          rw [hmul, Real.sqrt_one]
        have hcross : 2 * (Real.sqrt (μ / (2 * c₃)) * sol.vx x t) *
            (Real.sqrt (2 * c₃ / μ) * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t))) =
            (2 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t) := by
          calc
            2 * (Real.sqrt (μ / (2 * c₃)) * sol.vx x t) *
                (Real.sqrt (2 * c₃ / μ) * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t)))
                = 2 * (Real.sqrt (μ / (2 * c₃)) * Real.sqrt (2 * c₃ / μ)) *
                    (sol.vx x t * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t))) := by ring
            _ = (2 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t) := by
                  rw [hs12]
                  ring
        have hquad : (2 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t) ≤
            (μ / (2 * c₃)) * sol.vx x t ^ 2 +
            (2 * c₃ / μ) * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t)) ^ 2 := by
          nlinarith [sq_nonneg (sol.vx x t),
            sq_nonneg ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t))]
        have hinv_sq : ((sol.ηx x t)⁻¹) ^ 2 ≤ c₃ ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hinv_hi 2
        have hρ_le := sol.le_maxDensity hx
        have hρ_nonneg := (sol.ρ₀_pos hx).le
        have hterm2 : (2 * c₃ / μ) * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t)) ^ 2 ≤
            (sol.velSourceConst μ / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2) := by
          have heq : (2 * c₃ / μ) * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t)) ^ 2 =
              ((2 * c₃ / μ) * (1 / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2)) *
                (ρ₀ x * ((sol.ηx x t)⁻¹) ^ 2) := by
            rw [div_eq_mul_inv]
            ring
          rw [heq]
          have h1 : ρ₀ x * ((sol.ηx x t)⁻¹) ^ 2 ≤ sol.maxDensity * c₃ ^ 2 :=
            mul_le_mul hρ_le hinv_sq (sq_nonneg _) sol.maxDensity_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1
            (by positivity : 0 ≤ (2 * c₃ / μ) * (1 / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2))
          have hrhs_eq : (2 * c₃ / μ) * (1 / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2) *
              (sol.maxDensity * c₃ ^ 2) =
              (sol.velSourceConst μ / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2) := by
            dsimp only [velSourceConst, c₃]
            ring
          linarith
        linarith
      have hhalf : (μ / (2 * c₃)) * sol.vx x t ^ 2 =
          (μ / c₃) * sol.vx x t ^ 2 - (μ / (2 * c₃)) * sol.vx x t ^ 2 := by
        have := hc₃_pos.ne'
        field_simp
        ring
      linarith
    have hpoinc : ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2 ≤
        sol.velPoincareConst * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 :=
      weighted_poincare_Icc sol.ρ₀_cont (fun _ hx ↦ (sol.ρ₀_pos hx).le) sol.totalMass_pos
        (fun _ hx ↦ sol.hasDerivAt_v_x ht.1 hx) (sliceNsf sol.vx_cont ht.1)
        (sol.momentum_conserved hmom ht.1).1
    have h_v : sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) ≤
        (μ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 := by
      have h1 : sol.velDecayRate μ ≤ μ / (4 * c₃ * sol.velPoincareConst) :=
        min_le_left _ _
      have h_v_nonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
          mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right h1 h_v_nonneg
      have hrate_nonneg : 0 ≤ μ / (4 * c₃ * sol.velPoincareConst) :=
        div_nonneg hμ.le (mul_nonneg (mul_nonneg (by norm_num) hc₃_pos.le)
          sol.velPoincareConst_pos.le)
      have h3 := mul_le_mul_of_nonneg_left hpoinc hrate_nonneg
      have h4 : (μ / (4 * c₃ * sol.velPoincareConst)) *
          (sol.velPoincareConst * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) =
          (μ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 := by
        have := sol.velPoincareConst_pos.ne'
        field_simp
      linarith
    have h_vx : sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) ≤
        (μ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 := by
      have h_vx_nonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) h_vx_nonneg
    have h_sum_rates : sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
        sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) ≤
        (μ / (2 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 := by
      have hq : μ / (4 * c₃) + μ / (4 * c₃) = μ / (2 * c₃) := by
        have := hc₃_pos.ne'; field_simp; ring
      calc
        sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
            sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2)
            ≤ (μ / (4 * c₃)) * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) +
              (μ / (4 * c₃)) * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) := add_le_add h_v h_vx
        _ = (μ / (4 * c₃) + μ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 := by ring
        _ = (μ / (2 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 := by rw [hq]
    calc
      (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t)) +
          sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
          sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2)
          = (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t)) +
              (sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
                sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2)) := by ring
      _ ≤ (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x t * sol.vt x t)) +
            (μ / (2 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 :=
            add_le_add_right h_sum_rates _
      _ ≤ (sol.velSourceConst μ / M ^ 4) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 := hpt

/-- **Velocity $L^2$ Grönwall estimate**: under `AprioriTempBound T` and
zero initial momentum, for all $t \in [0, T]$,
$$e^{c_4 t}\int_{-1}^1 \rho_0(x)\,v(x, t)^2\,dx +
c_4 \int_0^t e^{c_4 s}\int_{-1}^1 v_x(x, s)^2\,dx\,ds \le
\int_{-1}^1 \rho_0(x)\,v_0(x)^2\,dx +
\frac{c_5}{M^4}\int_0^t e^{c_4 s}\int_{-1}^1 \rho_0(x)\,\Theta(x, s)^2\,dx\,ds.$$ -/
theorem velocity_l2_gronwall (hμ : 0 < μ) (hκ : 0 < κ)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Real.exp (sol.velDecayRate μ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
      sol.velDecayRate μ * ∫ s in (0 : ℝ)..t,
        Real.exp (sol.velDecayRate μ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 ≤
      sol.initialKineticEnergy +
      (sol.velSourceConst μ / M ^ 4) * ∫ s in (0 : ℝ)..t,
        Real.exp (sol.velDecayRate μ * s) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x s ^ 2 := by
  let c₄ : ℝ := sol.velDecayRate μ
  let E : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x s ^ 2
  let E' : ℝ → ℝ := fun s ↦ 2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.v x s * sol.vt x s)
  let D : ℝ → ℝ := fun s ↦ c₄ * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2
  let F : ℝ → ℝ := fun s ↦ (sol.velSourceConst μ / M ^ 4) *
    ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x s ^ 2
  let G : ℝ → ℝ := fun s ↦ Real.exp (c₄ * s) * E s +
    ∫ τ in (0 : ℝ)..s, Real.exp (c₄ * τ) * (D τ - F τ)
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hE_deriv : ∀ s ≥ 0, HasDerivWithinAt E (E' s) (Set.Ici 0) s := by
    intro s hs
    convert hasDerivWithinAt_nsf_Icc
      (G := fun x r ↦ ρ₀ x * sol.v x r ^ 2)
      (Gt := fun x r ↦ 2 * (ρ₀ x * (sol.v x r * sol.vt x r)))
      (hρ_prod.mul (sol.v_cont.pow 2))
      (continuousOn_const.mul (hρ_prod.mul (sol.v_cont.mul sol.vt_cont)))
      (fun x hx r hr ↦ by
        convert ((sol.hasDerivWithinAt_v_t hx hr).pow 2).const_mul (ρ₀ x) using 1
        ring) hs using 1
    rw [intervalIntegral.integral_const_mul]
  have hcont_sp : ∀ {g : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) →
      ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, g x s) (Set.Ici 0) := by
    intro g hg
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (t₀ + 1)) :=
      isCompact_Icc.prod isCompact_Icc
    have hsub : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (t₀ + 1) ⊆
        Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ) := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
    obtain ⟨δ₀, hδ₀_pos, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (hcomp.uniformContinuousOn_of_continuous (hg.mono hsub)) (ε / 4) (by linarith)
    refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rw [← intervalIntegral.integral_sub (intIccNsf (by norm_num) (sliceNsf hg hs))
      (intIccNsf (by norm_num) (sliceNsf hg ht₀))]
    calc
      |∫ x in (-1 : ℝ)..1, (g x s - g x t₀)|
          ≤ ∫ x in (-1 : ℝ)..1, |g x s - g x t₀| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _ in (-1 : ℝ)..1, (ε / 4) := by
            apply intervalIntegral.integral_mono_on (by norm_num)
              (intIccNsf (by norm_num) ((sliceNsf hg hs).sub (sliceNsf hg ht₀)).abs)
              intervalIntegrable_const
            intro x hx
            have hd : dist (x, s) (x, t₀) < δ₀ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
              exact lt_of_lt_of_le hdist (min_le_left _ _)
            have habs := abs_le.mp (hdist.le.trans (min_le_right _ _))
            exact (hmod (x, s) ⟨hx, hs, by linarith⟩
              (x, t₀) ⟨hx, ht₀, by linarith⟩ hd).le
      _ = ε / 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]
            ring
      _ < ε := by linarith
  have hD_c : ContinuousOn D (Set.Ici 0) :=
    continuousOn_const.mul (hcont_sp (sol.vx_cont.pow 2))
  have hF_c : ContinuousOn F (Set.Ici 0) :=
    continuousOn_const.mul (hcont_sp (hρ_prod.mul (sol.Θ_cont.pow 2)))
  have hDF_cont : ContinuousOn (fun τ ↦ Real.exp (c₄ * τ) * (D τ - F τ)) (Set.Ici 0) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
      (hD_c.sub hF_c)
  have hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt G (Real.exp (c₄ * s) * (E' s + c₄ * E s + D s - F s)) (Set.Icc 0 T) s := by
    intro s hs
    have hexp_d : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (c₄ * r))
        (c₄ * Real.exp (c₄ * s)) (Set.Icc 0 T) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul c₄).exp).hasDerivWithinAt
    have hint_ici : HasDerivWithinAt (fun r ↦ ∫ τ in (0 : ℝ)..r, Real.exp (c₄ * τ) * (D τ - F τ))
        (Real.exp (c₄ * s) * (D s - F s)) (Set.Ici 0) s := by
      have hint0 : IntervalIntegrable (fun τ ↦ Real.exp (c₄ * τ) * (D τ - F τ)) volume 0 s :=
        intIccNsf hs.1 (hDF_cont.mono fun _ h ↦ h.1)
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · have hmeas : StronglyMeasurableAtFilter
            (fun τ ↦ Real.exp (c₄ * τ) * (D τ - F τ)) (𝓝[>] 0) volume :=
          ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsGT zero_lt_one,
            (hDF_cont.mono fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.le).aestronglyMeasurable
              measurableSet_Ioo⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right hint0 hmeas
          ((hDF_cont 0 le_rfl).mono Set.Ioi_subset_Ici_self)
      · have hmeas : StronglyMeasurableAtFilter
            (fun τ ↦ Real.exp (c₄ * τ) * (D τ - F τ)) (𝓝 s) volume :=
          (hDF_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs_pos
        exact (intervalIntegral.integral_hasDerivAt_right hint0 hmeas
          (hDF_cont.continuousAt (Ici_mem_nhds hs_pos))).hasDerivWithinAt
    have hint_d := hint_ici.mono (fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1)
    convert ((hexp_d.mul ((hE_deriv s hs.1).mono fun _ h ↦ h.1)).add hint_d) using 1
    ring
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    fun s hs ↦ (hG_deriv s hs).continuousWithinAt
  have hanti : AntitoneOn G (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hG_cont
      (fun s hs ↦ (hG_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
        have hstep := (sol.velocity_l2_diff_ineq hμ hκ hmom hap (interior_subset hs)).2
        dsimp only [E', E, D, F, c₄]
        linarith))
  have hle : G t ≤ G 0 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hG0 : G 0 = sol.initialKineticEnergy := by
    dsimp only [G, E, initialKineticEnergy]
    simp only [mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, add_zero]
    apply intervalIntegral.integral_congr; intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx; dsimp only; rw [sol.v_init hx]
  have hint_split : ∫ τ in (0 : ℝ)..t, Real.exp (c₄ * τ) * (D τ - F τ) =
      (c₄ * ∫ τ in (0 : ℝ)..t, Real.exp (c₄ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) -
      (sol.velSourceConst μ / M ^ 4) * ∫ τ in (0 : ℝ)..t,
        Real.exp (c₄ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x τ ^ 2 := by
    have hD_int : IntervalIntegrable (fun τ ↦ Real.exp (c₄ * τ) * D τ) volume 0 t :=
      intIccNsf ht.1 (((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_id)).mul hD_c).mono
        (by rintro τ (hτ : τ ∈ Set.Icc 0 t); exact hτ.1))
    have hF_int : IntervalIntegrable (fun τ ↦ Real.exp (c₄ * τ) * F τ) volume 0 t :=
      intIccNsf ht.1 (((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_id)).mul hF_c).mono
        (by rintro τ (hτ : τ ∈ Set.Icc 0 t); exact hτ.1))
    have heq_sub : (fun τ ↦ Real.exp (c₄ * τ) * (D τ - F τ)) =
        fun τ ↦ Real.exp (c₄ * τ) * D τ - Real.exp (c₄ * τ) * F τ := by ext τ; ring
    rw [heq_sub, intervalIntegral.integral_sub hD_int hF_int]
    have h1 : ∫ τ in (0 : ℝ)..t, Real.exp (c₄ * τ) * D τ =
        c₄ * ∫ τ in (0 : ℝ)..t, Real.exp (c₄ * τ) * ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro τ _; dsimp only [D]; ring
    have h2 : ∫ τ in (0 : ℝ)..t, Real.exp (c₄ * τ) * F τ =
        (sol.velSourceConst μ / M ^ 4) * ∫ τ in (0 : ℝ)..t,
          Real.exp (c₄ * τ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x τ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro τ _; dsimp only [F]; ring
    rw [h1, h2]
  have hG0_rew : (Real.exp (c₄ * 0) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x 0 ^ 2) +
      ∫ τ in (0 : ℝ)..0, Real.exp (c₄ * τ) * (D τ - F τ) = sol.initialKineticEnergy := hG0
  dsimp only [G, E] at hle; rw [hint_split, hG0_rew] at hle; dsimp only [c₄] at hle; linarith

private lemma spatial_vt_integral_sq_le {x t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t) ^ 2 ≤
      sol.totalMass * ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2 :=
  weighted_cauchy_schwarz_Ioc sol.ρ₀_cont (fun _ hy ↦ (sol.ρ₀_pos hy).le)
    (sliceNsf sol.vt_cont ht) hx

/-- Pointwise / $L^\infty$ bound on $v_x / \eta_x$: under
`AprioriTempBound T`, for all $(x, t) \in [-1, 1] \times [0, T]$,
$$\left(\frac{v_x(x, t)}{\eta_x(x, t)}\right)^2 \le
\max\!\left(\frac{2 \mathcal{M}_0}{\mu^2},\; \frac{4 c_3^2 \rho_{\max}^2}{\mu^2}\right)
\left(\int_{-1}^1 \rho_0(y)\,v_t(y, t)^2\,dy +
\frac{1}{M^4}\int_{-1}^1 \Theta_x(y, t)^2\,dy\right).$$ -/
theorem vx_over_etax_sup_sq_bound (hμ : 0 < μ) (hκ : 0 < κ) {T : ℝ}
    (hap : sol.AprioriTempBound T) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (sol.vx x t / sol.ηx x t) ^ 2 ≤
      max (2 * sol.totalMass / μ ^ 2)
          (4 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity ^ 2 / μ ^ 2) *
        ((∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) +
          (1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) := by
  have hode := (sol.spatial_momentum_temp_deriv hx ht.1).2
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hratio : sol.vx x t / sol.ηx x t =
      (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t) +
        (1 / μ) * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t)) := by
    have hmul := congr_arg (fun z ↦ (1 / μ) * z) hode
    have h1 : (1 / μ) * (μ * (sol.vx x t / sol.ηx x t)) = sol.vx x t / sol.ηx x t := by field_simp
    linarith
  have hvt_sq := sol.spatial_vt_integral_sq_le hx ht.1
  have hΘ_sup := dirichlet_sup_sq_le_two_mul_integral_deriv_sq
    (fun _ hy ↦ sol.hasDerivAt_Θ_x ht.1 hy) (sliceNsf sol.Θx_cont ht.1)
    (sol.Θ_bc_left ht.1) hx
  obtain ⟨_, _, _, hinv_hi⟩ := sol.jacobian_bounds_of_apriori hμ hκ hap hx ht
  have hinv_sq : ((sol.ηx x t)⁻¹) ^ 2 ≤ sol.nsfJacobianBound μ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (sol.ηx_pos hx ht.1).le) hinv_hi 2
  have hρ_sq : ρ₀ x ^ 2 ≤ sol.maxDensity ^ 2 :=
    pow_le_pow_left₀ (sol.ρ₀_pos hx).le (sol.le_maxDensity hx) 2
  have hc₃_pos := sol.nsfJacobianBound_pos hμ
  have hΘ_term : ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t)) ^ 2 ≤
      (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity ^ 2) *
        ((1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) := by
    have heq : ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t)) ^ 2 =
        (1 / M ^ 4) * (ρ₀ x ^ 2 * ((sol.ηx x t)⁻¹) ^ 2 * sol.Θ x t ^ 2) := by
      rw [div_eq_mul_inv]; ring
    rw [heq]
    have h1 : ρ₀ x ^ 2 * ((sol.ηx x t)⁻¹) ^ 2 ≤
        sol.maxDensity ^ 2 * sol.nsfJacobianBound μ ^ 2 :=
      mul_le_mul hρ_sq hinv_sq (sq_nonneg _) (sq_nonneg _)
    have h2 : (ρ₀ x ^ 2 * ((sol.ηx x t)⁻¹) ^ 2) * sol.Θ x t ^ 2 ≤
        (sol.maxDensity ^ 2 * sol.nsfJacobianBound μ ^ 2) *
          (2 * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) :=
      mul_le_mul h1 hΘ_sup (sq_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / M ^ 4)
    have hrhs_eq : (1 / M ^ 4) * ((sol.maxDensity ^ 2 * sol.nsfJacobianBound μ ^ 2) *
        (2 * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2)) =
        (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity ^ 2) *
          ((1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) := by ring
    linarith
  have h2sq : (sol.vx x t / sol.ηx x t) ^ 2 ≤
      (2 * sol.totalMass / μ ^ 2) * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) +
      (4 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity ^ 2 / μ ^ 2) *
        ((1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) := by
    rw [hratio]
    set a := (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t)
    set b := (1 / μ) * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t))
    have hsqab : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have ha_bd : 2 * a ^ 2 ≤ (2 * sol.totalMass / μ ^ 2) *
        (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) := by
      have ha_eq : 2 * a ^ 2 = (2 / μ ^ 2) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t) ^ 2 := by
        dsimp only [a]; ring
      rw [ha_eq]
      have h1 := mul_le_mul_of_nonneg_left hvt_sq (by positivity : 0 ≤ 2 / μ ^ 2)
      have h2 : (2 / μ ^ 2) * (sol.totalMass * ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) =
          (2 * sol.totalMass / μ ^ 2) * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) := by ring
      linarith
    have hb_bd : 2 * b ^ 2 ≤ (4 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity ^ 2 / μ ^ 2) *
        ((1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) := by
      have hb_eq : 2 * b ^ 2 = (2 / μ ^ 2) *
          ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t)) ^ 2 := by dsimp only [b]; ring
      rw [hb_eq]
      have h1 := mul_le_mul_of_nonneg_left hΘ_term (by positivity : 0 ≤ 2 / μ ^ 2)
      have h2 : (2 / μ ^ 2) * ((2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity ^ 2) *
          ((1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2)) =
          (4 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity ^ 2 / μ ^ 2) *
            ((1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) := by ring
      linarith
    linarith
  let C₈ : ℝ := max (2 * sol.totalMass / μ ^ 2)
    (4 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity ^ 2 / μ ^ 2)
  have h1 : (2 * sol.totalMass / μ ^ 2) * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) ≤
      C₈ * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _)
      (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ₀_pos hy).le (sq_nonneg _))
  have h2 : (4 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity ^ 2 / μ ^ 2) *
      ((1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) ≤
      C₈ * ((1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
        sq_nonneg _))
  dsimp only [C₈] at h1 h2
  linarith

/-- **$L^2$ bound on $v_x / \eta_x$**: under `AprioriTempBound T`, for all
$t \in [0, T]$,
$$\int_{-1}^1 \left(\frac{v_x(x, t)}{\eta_x(x, t)}\right)^2 dx \le
\max\!\left(\frac{4 \mathcal{M}_0}{\mu^2},\; \frac{2 c_3^2 \rho_{\max}}{\mu^2}\right)
\left(\int_{-1}^1 \rho_0(y)\,v_t(y, t)^2\,dy +
\frac{1}{M^4}\int_{-1}^1 \rho_0(y)\,\Theta(y, t)^2\,dy\right).$$ -/
theorem vx_over_etax_l2_bound (hμ : 0 < μ) (hκ : 0 < κ) {T : ℝ}
    (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∫ x in (-1 : ℝ)..1, (sol.vx x t / sol.ηx x t) ^ 2 ≤
      max (4 * sol.totalMass / μ ^ 2) (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity / μ ^ 2) *
        ((∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) +
          (1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.Θ y t ^ 2) := by
  let C₈₁ : ℝ := max (4 * sol.totalMass / μ ^ 2)
    (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity / μ ^ 2)
  have hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (sol.vx x t / sol.ηx x t) ^ 2 ≤
        (2 * sol.totalMass / μ ^ 2) * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) +
        (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity / μ ^ 2) *
          ((1 / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2)) := by
    intro x hx
    have hode := (sol.spatial_momentum_temp_deriv hx ht.1).2
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hratio : sol.vx x t / sol.ηx x t =
        (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t) +
          (1 / μ) * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t)) := by
      have hmul := congr_arg (fun z ↦ (1 / μ) * z) hode
      have h1 : (1 / μ) * (μ * (sol.vx x t / sol.ηx x t)) = sol.vx x t / sol.ηx x t := by field_simp
      linarith
    have hvt_sq := sol.spatial_vt_integral_sq_le hx ht.1
    obtain ⟨_, _, _, hinv_hi⟩ := sol.jacobian_bounds_of_apriori hμ hκ hap hx ht
    have hinv_sq : ((sol.ηx x t)⁻¹) ^ 2 ≤ sol.nsfJacobianBound μ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (sol.ηx_pos hx ht.1).le) hinv_hi 2
    have hρ_le := sol.le_maxDensity hx
    have hρ_nonneg := (sol.ρ₀_pos hx).le
    have hμ_nonneg := hμ.le
    have hc₃_pos := sol.nsfJacobianBound_pos hμ
    rw [hratio]
    set a := (1 / μ) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t)
    set b := (1 / μ) * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t / sol.ηx x t))
    have hsqab : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have ha_bd : 2 * a ^ 2 ≤ (2 * sol.totalMass / μ ^ 2) *
        (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) := by
      have ha_eq : 2 * a ^ 2 = (2 / μ ^ 2) * (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t) ^ 2 := by
        dsimp only [a]; ring
      rw [ha_eq]
      have h1 := mul_le_mul_of_nonneg_left hvt_sq (by positivity : 0 ≤ 2 / μ ^ 2)
      have h2 : (2 / μ ^ 2) * (sol.totalMass * ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) =
          (2 * sol.totalMass / μ ^ 2) * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) := by ring
      linarith
    have hb_bd : 2 * b ^ 2 ≤ (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity / μ ^ 2) *
        ((1 / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2)) := by
      have hb_eq : 2 * b ^ 2 = ((2 / μ ^ 2) * (1 / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2)) *
          (ρ₀ x * ((sol.ηx x t)⁻¹) ^ 2) := by
        dsimp only [b]; rw [div_eq_mul_inv]; ring
      rw [hb_eq]
      have h1 : ρ₀ x * ((sol.ηx x t)⁻¹) ^ 2 ≤ sol.maxDensity * sol.nsfJacobianBound μ ^ 2 :=
        mul_le_mul hρ_le hinv_sq (sq_nonneg _) sol.maxDensity_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1
        (by positivity : 0 ≤ (2 / μ ^ 2) * (1 / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2))
      have h3 : (2 / μ ^ 2) * (1 / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2) *
          (sol.maxDensity * sol.nsfJacobianBound μ ^ 2) =
          (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity / μ ^ 2) *
            ((1 / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2)) := by ring
      linarith
    linarith
  have hint_mono : ∫ x in (-1 : ℝ)..1, (sol.vx x t / sol.ηx x t) ^ 2 ≤
      ∫ x in (-1 : ℝ)..1,
        ((2 * sol.totalMass / μ ^ 2) * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) +
          (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity / μ ^ 2) *
            ((1 / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2))) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (intIccNsf (by norm_num) (((sliceNsf sol.vx_cont ht.1).div (sliceNsf sol.ηx_cont ht.1)
        fun _ hx ↦ (sol.ηx_pos hx ht.1).ne').pow 2))
      (intIccNsf (by norm_num) (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_const.mul
          (sol.ρ₀_cont.mul ((sliceNsf sol.Θ_cont ht.1).pow 2)))))) hpt
  have hsum : ∫ x in (-1 : ℝ)..1,
      ((2 * sol.totalMass / μ ^ 2) * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) +
        (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity / μ ^ 2) *
          ((1 / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2))) =
      (4 * sol.totalMass / μ ^ 2) * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) +
      (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity / μ ^ 2) *
        ((1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.Θ y t ^ 2) := by
    let cA := (2 * sol.totalMass / μ ^ 2) * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2)
    let cB := (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity / μ ^ 2) * (1 / M ^ 4)
    have hρΘ2 : ContinuousOn (fun x ↦ ρ₀ x * sol.Θ x t ^ 2) (Set.Icc (-1) 1) :=
      sol.ρ₀_cont.mul ((sliceNsf sol.Θ_cont ht.1).pow 2)
    have heq_fn : (fun x ↦
        (2 * sol.totalMass / μ ^ 2) * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) +
          (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity / μ ^ 2) *
            ((1 / M ^ 4) * (ρ₀ x * sol.Θ x t ^ 2))) =
        fun x ↦ cA + cB * (ρ₀ x * sol.Θ x t ^ 2) := by ext x; dsimp only [cA, cB]; ring
    rw [heq_fn, intervalIntegral.integral_add (intervalIntegrable_const (c := cA))
      (intIccNsf (by norm_num) (hρΘ2.const_mul cB))]
    simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    dsimp only [cA, cB]; ring
  rw [hsum] at hint_mono
  have h1 : (4 * sol.totalMass / μ ^ 2) * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) ≤
      C₈₁ * (∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _)
      (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ₀_pos hy).le (sq_nonneg _))
  have h2 : (2 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity / μ ^ 2) *
      ((1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.Θ y t ^ 2) ≤
      C₈₁ * ((1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.Θ y t ^ 2) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ₀_pos hy).le (sq_nonneg _)))
  dsimp only [C₈₁] at h1 h2
  linarith

end LagrangianNSFSol

end
end

end Papers.arxiv_2504_05130
