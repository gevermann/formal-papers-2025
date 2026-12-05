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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Viscous Pressureless Flow in Lagrangian Coordinates

Formalization of Section 2 (subsections 2.1–2.3, lines 175–337) of Xin Liu, *Viscous pressureless
flows with free boundary in one space dimension: The constant viscosity case*, `arXiv:2504.05130`.

In Lagrangian coordinates $(x, t) \in [-1, 1] \times [0, \infty)$ with particle trajectory
$\partial_t \eta(x, t) = v(x, t)$, $\eta(x, 0) = x$, and stress-free boundary conditions
$v_x(\pm 1, t) = 0$, the 1D viscous pressureless system takes the form
$$\rho_0(x)\,\partial_t v - \partial_x\!\left(\mu \frac{v_x}{\eta_x}\right) = 0.$$
We prove the basic kinetic energy dissipation identity, conservation of total momentum, the
pointwise logarithmic Jacobian identity
$\mu \log \eta_x(x, t) = \int_{-1}^x \rho_0 (v(t) - v_0)\,dx'$,
uniform positive upper and lower bounds $1/c_1 \le \eta_x(x, t) \le c_1$, exponential decay of
kinetic energy via the weighted Poincaré inequality, exponential convergence of the domain length
$\eta(1, t) - \eta(-1, t)$ to $\int_{-1}^1 \exp(-\frac{1}{\mu}\int_{-1}^x \rho_0 v_0\,dx')\,dx$,
and higher-order $H^1$/$H^2$ regularity estimates for $v_t, v_x, \eta_{xx}, v_{xx}$.

## Main declarations

- `LagrangianPressurelessSol`: classical global solution on $[-1, 1] \times [0, \infty)$ to the
  Lagrangian viscous pressureless system with stress-free boundary conditions.
- `LagrangianPressurelessSol.basic_energy_deriv`, `LagrangianPressurelessSol.basic_energy_eq`,
  `LagrangianPressurelessSol.kinetic_energy_le_initial`: basic energy balance and uniform bound.
- `LagrangianPressurelessSol.momentum_conserved`, `LagrangianPressurelessSol.mu_log_jacobian_eq`,
  `LagrangianPressurelessSol.jacobianBound`, `LagrangianPressurelessSol.jacobian_bounds`:
  momentum conservation and uniform positive bounds $1/c_1 \le \eta_x(x, t) \le c_1$.
- `LagrangianPressurelessSol.decayRate`, `LagrangianPressurelessSol.kinetic_energy_exp_decay`,
  `LagrangianPressurelessSol.weighted_vx_l2_integral_bound`,
  `LagrangianPressurelessSol.mu_log_jacobian_exp_conv`,
  `LagrangianPressurelessSol.tendsto_domain_length`: exponential kinetic energy decay and
  convergence of the evolving domain length.
- `uniformTranslatingLagrangianSol`: non-trivial moving-boundary solution witness.

## Source correspondence

`main.tex`, Section 2 (lines 175–277):
- `\label{def:lagrangian}`, `\label{sys:plf-lg}` (lines 181–196): `LagrangianPressurelessSol`.
- `\label{cnt-vis:001}`, `\label{cnt-vis:002}` (lines 212–218): `basic_energy_deriv`,
  `basic_energy_eq`.
- `\label{cnt-vis:003}`, `\label{cnt-vis:004}` (lines 222–228): `spatial_momentum_deriv`,
  `mu_log_jacobian_eq`.
- `\label{cnt-vis:005}`, `\label{cnt-vis:006}` (lines 230–236): `jacobianBound`,
  `jacobian_bounds`.
- `\label{cnt-vis:007}`–`\label{cnt-vis:010}` (lines 240–271): `decayRate`,
  `kinetic_energy_exp_decay`, `weighted_vx_l2_integral_bound`, `mu_log_jacobian_exp_conv`,
  `tendsto_domain_length`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2504_05130

private lemma intIcc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rwa [Set.uIcc_of_le hab]

/-- Global classical solution $(\eta, v)$ on $[-1, 1] \times [0, \infty)$ to the one-dimensional
viscous pressureless system in Lagrangian coordinates with viscosity $\mu > 0$, initial density
$\rho_0 > 0$, and initial velocity
$v_0$. -/
@[ext]
structure LagrangianPressurelessSol (μ : ℝ) (ρ₀ v₀ : ℝ → ℝ) where
  /-- Lagrangian flow map $\eta(x, t)$. -/
  η : ℝ → ℝ → ℝ
  /-- Spatial Jacobian $\eta_x(x, t) = \partial_x \eta(x, t)$. -/
  ηx : ℝ → ℝ → ℝ
  /-- Second spatial derivative $\eta_{xx}(x, t) = \partial_x^2 \eta(x, t)$. -/
  ηxx : ℝ → ℝ → ℝ
  /-- Lagrangian velocity $v(x, t)$. -/
  v : ℝ → ℝ → ℝ
  /-- Spatial velocity gradient $v_x(x, t) = \partial_x v(x, t)$. -/
  vx : ℝ → ℝ → ℝ
  /-- Second spatial velocity derivative $v_{xx}(x, t) = \partial_x^2 v(x, t)$. -/
  vxx : ℝ → ℝ → ℝ
  /-- Lagrangian acceleration $v_t(x, t) = \partial_t v(x, t)$. -/
  vt : ℝ → ℝ → ℝ
  /-- Mixed space-time velocity derivative $v_{xt}(x, t) = \partial_t \partial_x v(x, t)$. -/
  vxt : ℝ → ℝ → ℝ
  /-- Continuity of initial density $\rho_0$ on $[-1, 1]$. -/
  ρ₀_cont : ContinuousOn ρ₀ (Set.Icc (-1) 1)
  /-- Strict positivity of initial density $\rho_0(x) > 0$ on $[-1, 1]$. -/
  ρ₀_pos : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → 0 < ρ₀ x
  /-- Continuity of initial velocity $v_0$ on $[-1, 1]$. -/
  v₀_cont : ContinuousOn v₀ (Set.Icc (-1) 1)
  /-- Joint continuity of $\eta$ on $[-1, 1] \times [0, \infty)$. -/
  η_cont : ContinuousOn η.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  /-- Joint continuity of $\eta_x$ on $[-1, 1] \times [0, \infty)$. -/
  ηx_cont : ContinuousOn ηx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  /-- Joint continuity of $\eta_{xx}$ on $[-1, 1] \times [0, \infty)$. -/
  ηxx_cont : ContinuousOn ηxx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  /-- Joint continuity of $v$ on $[-1, 1] \times [0, \infty)$. -/
  v_cont : ContinuousOn v.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  /-- Joint continuity of $v_x$ on $[-1, 1] \times [0, \infty)$. -/
  vx_cont : ContinuousOn vx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  /-- Joint continuity of $v_{xx}$ on $[-1, 1] \times [0, \infty)$. -/
  vxx_cont : ContinuousOn vxx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  /-- Joint continuity of $v_t$ on $[-1, 1] \times [0, \infty)$. -/
  vt_cont : ContinuousOn vt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  /-- Joint continuity of $v_{xt}$ on $[-1, 1] \times [0, \infty)$. -/
  vxt_cont : ContinuousOn vxt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  /-- Spatial derivative $\partial_x \eta = \eta_x$. -/
  hasDerivAt_η_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ η ξ t) (ηx x t) x
  /-- Second spatial derivative $\partial_x \eta_x = \eta_{xx}$. -/
  hasDerivAt_ηx_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ ηx ξ t) (ηxx x t) x
  /-- Spatial derivative $\partial_x v = v_x$. -/
  hasDerivAt_v_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ v ξ t) (vx x t) x
  /-- Second spatial derivative $\partial_x v_x = v_{xx}$. -/
  hasDerivAt_vx_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ vx ξ t) (vxx x t) x
  /-- Mixed spatial derivative $\partial_x v_t = v_{xt}$. -/
  hasDerivAt_vt_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun ξ ↦ vt ξ t) (vxt x t) x
  /-- Kinematic trajectory ODE $\partial_t \eta(x, t) = v(x, t)$. -/
  hasDerivWithinAt_η_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ η x s) (v x t) (Set.Ici 0) t
  /-- Jacobian evolution $\partial_t \eta_x(x, t) = v_x(x, t)$. -/
  hasDerivWithinAt_ηx_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ ηx x s) (vx x t) (Set.Ici 0) t
  /-- Second-derivative evolution $\partial_t \eta_{xx}(x, t) = v_{xx}(x, t)$. -/
  hasDerivWithinAt_ηxx_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ ηxx x s) (vxx x t) (Set.Ici 0) t
  /-- Time derivative $\partial_t v(x, t) = v_t(x, t)$. -/
  hasDerivWithinAt_v_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ v x s) (vt x t) (Set.Ici 0) t
  /-- Mixed time derivative $\partial_t v_x(x, t) = v_{xt}(x, t)$. -/
  hasDerivWithinAt_vx_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ vx x s) (vxt x t) (Set.Ici 0) t
  /-- Strict positivity of the flow Jacobian $\eta_x(x, t) > 0$. -/
  ηx_pos : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t → 0 < ηx x t
  /-- Initial particle position $\eta(x, 0) = x$. -/
  η_init : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → η x 0 = x
  /-- Initial Jacobian $\eta_x(x, 0) = 1$. -/
  ηx_init : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ηx x 0 = 1
  /-- Initial second spatial derivative $\eta_{xx}(x, 0) = 0$. -/
  ηxx_init : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ηxx x 0 = 0
  /-- Initial velocity $v(x, 0) = v_0(x)$. -/
  v_init : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → v x 0 = v₀ x
  /-- Stress-free boundary condition $v_x(-1, t) = 0$. -/
  bc_left : ∀ {t : ℝ}, 0 ≤ t → vx (-1) t = 0
  /-- Stress-free boundary condition $v_x(1, t) = 0$. -/
  bc_right : ∀ {t : ℝ}, 0 ≤ t → vx 1 t = 0
  /-- Differentiated boundary condition $v_{xt}(-1, t) = 0$. -/
  bc_dt_left : ∀ {t : ℝ}, 0 ≤ t → vxt (-1) t = 0
  /-- Differentiated boundary condition $v_{xt}(1, t) = 0$. -/
  bc_dt_right : ∀ {t : ℝ}, 0 ≤ t → vxt 1 t = 0
  /-- Momentum balance $\rho_0 v_t = \partial_x(\mu v_x / \eta_x)$. -/
  pde : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    ρ₀ x * vt x t = μ * (vxx x t / ηx x t - vx x t * ηxx x t / ηx x t ^ 2)

namespace LagrangianPressurelessSol

private lemma continuousOn_swap {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))) :
    ContinuousOn (fun t x ↦ f x t).uncurry (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) := by
  have heq : (fun t x ↦ f x t).uncurry = f.uncurry ∘ Prod.swap := by
    ext ⟨t, x⟩
    rfl
  rw [heq]
  exact hf.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩

private lemma slice_continuousOn {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma hasDerivWithinAt_integral_right_Ici {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r ↦ ∫ τ in (0 : ℝ)..r, g τ) (g s) (Set.Ici 0) s := by
  have hint : IntervalIntegrable g volume 0 s :=
    intIcc hs (hg_cont.mono fun _ hx ↦ hx.1)
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hmeas : StronglyMeasurableAtFilter g (𝓝[>] 0) volume :=
      ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsGT zero_lt_one,
        (hg_cont.mono fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.le).aestronglyMeasurable
          measurableSet_Ioo⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas
      ((hg_cont 0 le_rfl).mono Set.Ioi_subset_Ici_self)
  · have hmeas : StronglyMeasurableAtFilter g (𝓝 s) volume :=
      (hg_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs_pos
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hg_cont.continuousAt (Ici_mem_nhds hs_pos))).hasDerivWithinAt

variable {μ : ℝ} {ρ₀ v₀ : ℝ → ℝ} (sol : LagrangianPressurelessSol μ ρ₀ v₀)

/-- Total initial mass $M_\rho = \int_{-1}^1 \rho_0(x)\,dx > 0$. -/
@[expose] def totalMass (_sol : LagrangianPressurelessSol μ ρ₀ v₀) : ℝ := ∫ x in (-1 : ℝ)..1, ρ₀ x

theorem totalMass_pos : 0 < sol.totalMass :=
  intervalIntegral.integral_pos (by norm_num) sol.ρ₀_cont
    (fun _ hx ↦ (sol.ρ₀_pos ⟨hx.1.le, hx.2⟩).le) ⟨0, by norm_num, sol.ρ₀_pos (by norm_num)⟩

/-- Initial kinetic energy $\mathcal{K}_0 = \int_{-1}^1 \rho_0(x)\,v_0(x)^2\,dx \ge 0$. -/
@[expose] def initialKineticEnergy (_sol : LagrangianPressurelessSol μ ρ₀ v₀) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x ^ 2

theorem initialKineticEnergy_nonneg : 0 ≤ sol.initialKineticEnergy :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
    mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)

/-- Spatial flux derivative identity: for each $t \ge 0$,
$\partial_x \left(\mu \frac{v_x(x, t)}{\eta_x(x, t)}\right) = \rho_0(x)\,v_t(x, t)$. -/
theorem hasDerivAt_viscousFlux_x {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (fun ξ ↦ μ * (sol.vx ξ t / sol.ηx ξ t)) (ρ₀ x * sol.vt x t) x := by
  have hη_ne : sol.ηx x t ≠ 0 := (sol.ηx_pos hx ht).ne'
  have hdiv := (sol.hasDerivAt_vx_x ht hx).div (sol.hasDerivAt_ηx_x ht hx) hη_ne
  convert hdiv.const_mul μ using 1
  rw [sol.pde hx ht]
  field_simp

/-! ### 1. Basic Kinetic Energy Identity and Bound -/

/-- **Basic energy differential identity**:
$$\frac{d}{dt}\left(\frac{1}{2}\int_{-1}^1 \rho_0(x)\,v(x, t)^2\,dx\right) =
-\int_{-1}^1 \mu \frac{v_x(x, t)^2}{\eta_x(x, t)}\,dx.$$ -/
theorem basic_energy_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x s ^ 2)
      (-∫ x in (-1 : ℝ)..1, μ * (sol.vx x t ^ 2 / sol.ηx x t)) (Set.Ici 0) t := by
  have hF_cont : ∀ s ≥ 0, ContinuousOn (fun x ↦ ρ₀ x * sol.v x s ^ 2) (Set.Icc (-1) 1) :=
    fun _ hs ↦ sol.ρ₀_cont.mul ((slice_continuousOn sol.v_cont hs).pow 2)
  have hFt_cont : ContinuousOn (fun s x ↦ 2 * ρ₀ x * sol.v x s * sol.vt x s).uncurry
      (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) := by
    have h1 : ContinuousOn (fun s x ↦ ρ₀ x).uncurry (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      sol.ρ₀_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact ((continuousOn_const.mul h1).mul (continuousOn_swap sol.v_cont)).mul
      (continuousOn_swap sol.vt_cont)
  have hF_deriv : ∀ s ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun r ↦ ρ₀ x * sol.v x r ^ 2)
        (2 * ρ₀ x * sol.v x s * sol.vt x s) (Set.Ici 0) s := by
    intro s hs x hx
    convert (HasDerivWithinAt.pow (sol.hasDerivWithinAt_v_t hx hs) 2).const_mul (ρ₀ x) using 1
    ring
  have hd_int := hasDerivWithinAt_integral_Icc hF_cont hFt_cont hF_deriv ht
  have hibp : ∫ x in (-1 : ℝ)..1, (2 * ρ₀ x * sol.v x t * sol.vt x t) =
      -2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vx x t ^ 2 / sol.ηx x t) := by
    have hrew1 : (fun x ↦ 2 * ρ₀ x * sol.v x t * sol.vt x t) =
        fun x ↦ 2 * (sol.v x t * (ρ₀ x * sol.vt x t)) := by
      ext x
      ring
    have hflux_cont : ContinuousOn (fun x ↦ ρ₀ x * sol.vt x t) (Set.Icc (-1) 1) :=
      sol.ρ₀_cont.mul (slice_continuousOn sol.vt_cont ht)
    rw [hrew1, intervalIntegral.integral_const_mul,
      integral_mul_deriv_eq_zero_of_boundary_zero
        (fun x hx ↦ sol.hasDerivAt_v_x ht hx) (fun x hx ↦ sol.hasDerivAt_viscousFlux_x ht hx)
        (slice_continuousOn sol.vx_cont ht) hflux_cont
        (by simp [sol.bc_left ht]) (by simp [sol.bc_right ht])]
    have hrew2 : (fun x ↦ sol.vx x t * (μ * (sol.vx x t / sol.ηx x t))) =
        fun x ↦ μ * (sol.vx x t ^ 2 / sol.ηx x t) := by
      ext x
      ring
    rw [hrew2]
    ring
  convert hd_int.const_mul (1 / 2 : ℝ) using 1
  rw [hibp]
  ring

/-- **Integrated basic energy identity**:
$$\frac{1}{2}\int_{-1}^1 \rho_0(x)\,v(x, t)^2\,dx +
\int_0^t \int_{-1}^1 \mu \frac{v_x(x, s)^2}{\eta_x(x, s)}\,dx\,ds =
\frac{1}{2}\int_{-1}^1 \rho_0(x)\,v_0(x)^2\,dx.$$ -/
theorem basic_energy_eq {t : ℝ} (ht : 0 ≤ t) :
    ((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
      (∫ s in (0 : ℝ)..t, ∫ x in (-1 : ℝ)..1, μ * (sol.vx x s ^ 2 / sol.ηx x s)) =
      (1 / 2 : ℝ) * sol.initialKineticEnergy := by
  let D : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, μ * (sol.vx x s ^ 2 / sol.ηx x s)
  have hD_cont : ContinuousOn D (Set.Ici 0) := by
    have hintegrand : ContinuousOn
        (fun s x ↦ μ * (sol.vx x s ^ 2 / sol.ηx x s)).uncurry
        (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) := by
      refine continuousOn_const.mul (((continuousOn_swap sol.vx_cont).pow 2).div
        (continuousOn_swap sol.ηx_cont) ?_)
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      exact (sol.ηx_pos hx hs).ne'
    intro s hs
    have hF_int : ∀ r ≥ 0, IntervalIntegrable (fun x ↦ μ * (sol.vx x r ^ 2 / sol.ηx x r))
        volume (-1) 1 := fun _ hr ↦ intIcc (by norm_num) (continuousOn_const.mul
          (((slice_continuousOn sol.vx_cont hr).pow 2).div (slice_continuousOn sol.ηx_cont hr)
            fun _ hx ↦ (sol.ηx_pos hx hr).ne'))
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hunif := ((isCompact_Icc (a := (0 : ℝ)) (b := s + 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
        (hintegrand.mono fun p hp ↦ ⟨hp.1.1, hp.2⟩)
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ₀, hδ₀, hmod⟩ := hunif (ε / 4) (by linarith)
    refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, ?_⟩
    intro r hr_mem hr_dist
    have hr_Icc : r ∈ Set.Icc (0 : ℝ) (s + 1) := by
      rw [Real.dist_eq] at hr_dist
      have h1 : |r - s| < 1 := lt_of_lt_of_le hr_dist (min_le_right _ _)
      exact ⟨hr_mem, by linarith [(abs_lt.mp h1).2]⟩
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) (s + 1) := ⟨hs, by linarith⟩
    rw [Real.dist_eq]
    have hdiff_eq : D r - D s = ∫ x in (-1 : ℝ)..1,
        (μ * (sol.vx x r ^ 2 / sol.ηx x r) - μ * (sol.vx x s ^ 2 / sol.ηx x s)) :=
      (intervalIntegral.integral_sub (hF_int r hr_mem) (hF_int s hs)).symm
    rw [hdiff_eq]
    calc
      |∫ x in (-1 : ℝ)..1,
          (μ * (sol.vx x r ^ 2 / sol.ηx x r) - μ * (sol.vx x s ^ 2 / sol.ηx x s))|
          ≤ ∫ x in (-1 : ℝ)..1,
              |μ * (sol.vx x r ^ 2 / sol.ηx x r) - μ * (sol.vx x s ^ 2 / sol.ηx x s)| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _ in (-1 : ℝ)..1, (ε / 4) := by
            apply intervalIntegral.integral_mono_on (by norm_num)
              ((hF_int r hr_mem).sub (hF_int s hs)).abs intervalIntegrable_const
            intro x hx
            have hd : dist (r, x) (s, x) < δ₀ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              exact lt_of_lt_of_le hr_dist (min_le_left _ _)
            exact (hmod (r, x) ⟨hr_Icc, hx⟩ (s, x) ⟨hs_Icc, hx⟩ hd).le
      _ = ε / 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]
            ring
      _ < ε := by linarith
  let E : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x s ^ 2
  have hG_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ E r + ∫ τ in (0 : ℝ)..r, D τ)
      0 (Set.Ici 0) s := by
    intro s hs
    convert (sol.basic_energy_deriv hs).add (hasDerivWithinAt_integral_right_Ici hD_cont hs) using 1
    ring
  have hG_diff : DifferentiableOn ℝ (fun r ↦ E r + ∫ τ in (0 : ℝ)..r, D τ) (Set.Ici 0) :=
    fun s hs ↦ (hG_deriv s hs).differentiableWithinAt
  have hG_fderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      fderivWithin ℝ (fun r ↦ E r + ∫ τ in (0 : ℝ)..r, D τ) (Set.Ici 0) s = 0 := by
    intro s hs
    rw [(hG_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
    simp
  have hconst := (convex_Ici 0).is_const_of_fderivWithin_eq_zero hG_diff hG_fderiv ht self_mem_Ici
  dsimp only [E, D] at hconst
  simp only [intervalIntegral.integral_same, add_zero] at hconst
  have h0 : ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x 0 ^ 2 = sol.initialKineticEnergy := by
    rw [initialKineticEnergy]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    dsimp only
    rw [sol.v_init hx]
  rw [h0] at hconst
  exact hconst

/-- Uniform kinetic energy bound: for $\mu > 0$ and all $t \ge 0$,
$\int_{-1}^1 \rho_0(x)\,v(x, t)^2\,dx \le \int_{-1}^1 \rho_0(x)\,v_0(x)^2\,dx$. -/
theorem kinetic_energy_le_initial (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2 ≤ sol.initialKineticEnergy := by
  have heq := sol.basic_energy_eq ht
  have hdiss_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ x in (-1 : ℝ)..1,
      μ * (sol.vx x s ^ 2 / sol.ηx x s) := by
    apply intervalIntegral.integral_nonneg ht
    intro _ hs
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro _ hx
    exact mul_nonneg hμ.le (div_nonneg (sq_nonneg _) (sol.ηx_pos hx hs.1).le)
  linarith

/-! ### 2. Momentum Conservation & Logarithmic Jacobian Bounds
(`\label{cnt-vis:003}`–`\label{cnt-vis:006}`) -/

/-- Integrated spatial momentum balance: for $x \in [-1, 1]$ and $t \ge 0$,
$$\frac{d}{dt}\int_{-1}^x \rho_0(y)\,v(y, t)\,dy = \mu \frac{v_x(x, t)}{\eta_x(x, t)} =
\frac{d}{dt}\bigl(\mu \log \eta_x(x, t)\bigr).$$ -/
theorem spatial_momentum_deriv {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s)
      (μ * (sol.vx x t / sol.ηx x t)) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s ↦ μ * Real.log (sol.ηx x s))
      (μ * (sol.vx x t / sol.ηx x t)) (Set.Ici 0) t := by
  constructor
  · have hF_cont : ∀ s ≥ 0, ContinuousOn (fun y ↦ ρ₀ y * sol.v y s) (Set.Icc (-1) 1) :=
      fun _ hs ↦ sol.ρ₀_cont.mul (slice_continuousOn sol.v_cont hs)
    have hFt_cont : ContinuousOn (fun s y ↦ ρ₀ y * sol.vt y s).uncurry
        (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) := by
      have h1 : ContinuousOn (fun s y ↦ ρ₀ y).uncurry (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) :=
        sol.ρ₀_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
      exact h1.mul (continuousOn_swap sol.vt_cont)
    have hF_deriv : ∀ s ≥ 0, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivWithinAt (fun r ↦ ρ₀ y * sol.v y r) (ρ₀ y * sol.vt y s) (Set.Ici 0) s :=
      fun _ hs _ hy ↦ (sol.hasDerivWithinAt_v_t hy hs).const_mul (ρ₀ _)
    have hd_int := hasDerivWithinAt_integral_Ioc_left hF_cont hFt_cont hF_deriv hx ht
    have hsub_uIcc : Set.uIcc (-1 : ℝ) x ⊆ Set.Icc (-1) 1 :=
      (convex_Icc (-1 : ℝ) 1).ordConnected.uIcc_subset ⟨le_rfl, by norm_num⟩ hx
    have hftc : ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.vt y t = μ * (sol.vx x t / sol.ηx x t) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy ↦ sol.hasDerivAt_viscousFlux_x ht (hsub_uIcc hy))
        (intIcc hx.1 ((sol.ρ₀_cont.mul (slice_continuousOn sol.vt_cont ht)).mono
          (Set.Icc_subset_Icc_right hx.2)))
      rw [sol.bc_left ht, zero_div, mul_zero, sub_zero] at h
      exact h
    rwa [hftc] at hd_int
  · have hlog := (sol.hasDerivWithinAt_ηx_t hx ht).log (sol.ηx_pos hx ht).ne'
    convert hlog.const_mul μ using 1

/-- Conservation of total momentum: $\int_{-1}^1 \rho_0(y)\,v(y, t)\,dy =
\int_{-1}^1 \rho_0(y)\,v_0(y)\,dy$ for all $t \ge 0$. -/
theorem momentum_conserved {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.v y t = ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y := by
  let P : ℝ → ℝ := fun s ↦ ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.v y s
  have hP_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt P 0 (Set.Ici 0) s := by
    intro s hs
    have hd := (sol.spatial_momentum_deriv ⟨by norm_num, le_rfl⟩ hs).1
    rw [sol.bc_right hs, zero_div, mul_zero] at hd
    exact hd
  have hP_diff : DifferentiableOn ℝ P (Set.Ici 0) :=
    fun s hs ↦ (hP_deriv s hs).differentiableWithinAt
  have hP_fderiv : ∀ s ∈ Set.Ici (0 : ℝ), fderivWithin ℝ P (Set.Ici 0) s = 0 := by
    intro s hs
    rw [(hP_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
    simp
  have hconst := (convex_Ici 0).is_const_of_fderivWithin_eq_zero hP_diff hP_fderiv ht self_mem_Ici
  dsimp only [P] at hconst
  rw [hconst]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (by norm_num)] at hy
  dsimp only
  rw [sol.v_init hy]

/-- **Pointwise logarithmic Jacobian identity**: for all
$(x, t) \in [-1, 1] \times [0, \infty)$,
$$\mu \log \eta_x(x, t) = \int_{-1}^x \rho_0(y)\,v(y, t)\,dy -
\int_{-1}^x \rho_0(y)\,v_0(y)\,dy.$$ -/
theorem mu_log_jacobian_eq {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    μ * Real.log (sol.ηx x t) =
      (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) - ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y := by
  let D : ℝ → ℝ := fun s ↦ μ * Real.log (sol.ηx x s) - ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y s
  have hD_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt D 0 (Set.Ici 0) s := by
    intro s hs
    obtain ⟨hd1, hd2⟩ := sol.spatial_momentum_deriv hx hs
    convert hd2.sub hd1 using 1
    ring
  have hD_diff : DifferentiableOn ℝ D (Set.Ici 0) :=
    fun s hs ↦ (hD_deriv s hs).differentiableWithinAt
  have hD_fderiv : ∀ s ∈ Set.Ici (0 : ℝ), fderivWithin ℝ D (Set.Ici 0) s = 0 := by
    intro s hs
    rw [(hD_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
    simp
  have hconst := (convex_Ici 0).is_const_of_fderivWithin_eq_zero hD_diff hD_fderiv ht self_mem_Ici
  dsimp only [D] at hconst
  rw [sol.ηx_init hx, Real.log_one, mul_zero, zero_sub, sub_eq_iff_eq_add] at hconst
  have h0 : ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y 0 = ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hx.1] at hy
    dsimp only
    rw [sol.v_init (Set.Icc_subset_Icc_right hx.2 hy)]
  rw [h0] at hconst
  rw [hconst]
  ring

/-- Uniform Jacobian bound constant $c_1 = \exp\bigl(\frac{2}{\mu}\sqrt{M_\rho \mathcal{K}_0}\bigr)
\ge 1$. -/
@[expose] def jacobianBound (μ : ℝ) (sol : LagrangianPressurelessSol μ ρ₀ v₀) : ℝ :=
  Real.exp ((2 / μ) * Real.sqrt (sol.totalMass * sol.initialKineticEnergy))

theorem one_le_jacobianBound (hμ : 0 < μ) : 1 ≤ jacobianBound μ sol := by
  rw [jacobianBound, Real.one_le_exp_iff]
  positivity

theorem jacobianBound_pos (hμ : 0 < μ) : 0 < jacobianBound μ sol :=
  lt_of_lt_of_le zero_lt_one (sol.one_le_jacobianBound hμ)

/-- **Uniform pointwise Jacobian bounds**: for
$\mu > 0$ and all $(x, t) \in [-1, 1] \times [0, \infty)$,
$$\frac{1}{c_1} \le \eta_x(x, t) \le c_1,$$
where $c_1 = \text{jacobianBound}\ \mu\ \text{sol} \ge 1$. -/
theorem jacobian_bounds (hμ : 0 < μ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    (jacobianBound μ sol)⁻¹ ≤ sol.ηx x t ∧ sol.ηx x t ≤ jacobianBound μ sol := by
  let B : ℝ := Real.sqrt (sol.totalMass * sol.initialKineticEnergy)
  have hcs_t : |∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t| ≤ B := by
    have hcs := weighted_cauchy_schwarz_Ioc sol.ρ₀_cont
      (fun _ hy ↦ (sol.ρ₀_pos hy).le) (slice_continuousOn sol.v_cont ht) hx
    have hke := sol.kinetic_energy_le_initial hμ ht
    have hbd : (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) ^ 2 ≤ B ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg sol.totalMass_pos.le sol.initialKineticEnergy_nonneg)]
      exact hcs.trans (mul_le_mul_of_nonneg_left hke sol.totalMass_pos.le)
    exact abs_le.mpr (abs_le_of_sq_le_sq' hbd (Real.sqrt_nonneg _))
  have hcs_0 : |∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y| ≤ B := by
    have hcs := weighted_cauchy_schwarz_Ioc sol.ρ₀_cont
      (fun _ hy ↦ (sol.ρ₀_pos hy).le) sol.v₀_cont hx
    have hbd : (∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y) ^ 2 ≤ B ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg sol.totalMass_pos.le sol.initialKineticEnergy_nonneg)]
      exact hcs
    exact abs_le.mpr (abs_le_of_sq_le_sq' hbd (Real.sqrt_nonneg _))
  have hlog_abs : |Real.log (sol.ηx x t)| ≤ (2 / μ) * B := by
    have heq := sol.mu_log_jacobian_eq hx ht
    have hmul_abs : μ * |Real.log (sol.ηx x t)| ≤ 2 * B := by
      have h1 : |μ * Real.log (sol.ηx x t)| = μ * |Real.log (sol.ηx x t)| := by
        rw [abs_mul, abs_of_pos hμ]
      calc
        μ * |Real.log (sol.ηx x t)|
            = |μ * Real.log (sol.ηx x t)| := h1.symm
        _ = |(∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) - ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y| := by
              rw [heq]
        _ ≤ |∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t| + |∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y| :=
              abs_sub (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) (∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y)
        _ ≤ B + B := add_le_add hcs_t hcs_0
        _ = 2 * B := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀' hμ]
    linarith
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hlog_abs
  have hηpos := sol.ηx_pos hx ht
  constructor
  · rw [jacobianBound, ← Real.exp_neg, ← Real.le_log_iff_exp_le hηpos]
    exact hlow
  · rw [jacobianBound, ← Real.log_le_iff_le_exp hηpos]
    exact hhigh

/-! ### 3. Exponential Decay and Asymptotic Domain Limit
(`\label{cnt-vis:007}`–`\label{cnt-vis:010}`) -/

/-- Exponential decay rate $c_2 = \frac{\mu}{c_1 M_\rho} > 0$. -/
@[expose] def decayRate (μ : ℝ) (sol : LagrangianPressurelessSol μ ρ₀ v₀) : ℝ :=
  μ / (jacobianBound μ sol * sol.totalMass)

theorem decayRate_def (μ : ℝ) (sol : LagrangianPressurelessSol μ ρ₀ v₀) :
    decayRate μ sol = μ / (jacobianBound μ sol * sol.totalMass) := rfl

theorem decayRate_pos (hμ : 0 < μ) : 0 < decayRate μ sol :=
  div_pos hμ (mul_pos (sol.jacobianBound_pos hμ) sol.totalMass_pos)

/-- **Exponential decay of kinetic energy (`\label{cnt-vis:007}`–`\label{cnt-vis:009}`)**:
when the initial momentum vanishes ($\int_{-1}^1 \rho_0 v_0\,dx = 0$) and $\mu > 0$,
$$\int_{-1}^1 \rho_0(x)\,v(x, t)^2\,dx \le e^{-c_2 t}\int_{-1}^1 \rho_0(x)\,v_0(x)^2\,dx.$$ -/
theorem kinetic_energy_exp_decay (hμ : 0 < μ)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2 ≤
      sol.initialKineticEnergy * Real.exp (-decayRate μ sol * t) := by
  let E : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x s ^ 2
  let E' : ℝ → ℝ := fun s ↦ -2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vx x s ^ 2 / sol.ηx x s)
  have hE_deriv : ∀ s ≥ 0, HasDerivWithinAt E (E' s) (Set.Ici 0) s := by
    intro s hs
    convert (sol.basic_energy_deriv hs).const_mul 2 using 1
    · ext r
      ring
    · dsimp only [E']
      ring
  have hineq : ∀ s ≥ 0, E' s + decayRate μ sol * E s ≤ 0 := by
    intro s hs
    have hc1 := sol.jacobianBound_pos hμ
    have hdiss_ge : (2 * μ / jacobianBound μ sol) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 ≤
        2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vx x s ^ 2 / sol.ηx x s) := by
      have hconst_int : (2 * μ / jacobianBound μ sol) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 =
          ∫ x in (-1 : ℝ)..1, 2 * (μ * (sol.vx x s ^ 2 / jacobianBound μ sol)) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        ring
      rw [hconst_int, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by norm_num)
        (intIcc (by norm_num) (continuousOn_const.mul (continuousOn_const.mul
          (((slice_continuousOn sol.vx_cont hs).pow 2).div_const _))))
        (intIcc (by norm_num) (continuousOn_const.mul (continuousOn_const.mul
          (((slice_continuousOn sol.vx_cont hs).pow 2).div
            (slice_continuousOn sol.ηx_cont hs) fun _ hx ↦ (sol.ηx_pos hx hs).ne'))))
      intro x hx
      simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      have hη_le := (sol.jacobian_bounds hμ hx hs).2
      have hη_pos := sol.ηx_pos hx hs
      have hdiv : sol.vx x s ^ 2 / jacobianBound μ sol ≤ sol.vx x s ^ 2 / sol.ηx x s :=
        div_le_div_of_nonneg_left (sq_nonneg _) hη_pos hη_le
      nlinarith
    have hmean_s : ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x s = 0 := by
      rw [sol.momentum_conserved hs, hmom]
    have hpoinc := weighted_poincare_Icc sol.ρ₀_cont (fun _ hx ↦ (sol.ρ₀_pos hx).le)
      sol.totalMass_pos (fun x hx ↦ sol.hasDerivAt_v_x hs hx)
      (slice_continuousOn sol.vx_cont hs) hmean_s
    have hrate : decayRate μ sol * (2 * sol.totalMass) = 2 * μ / jacobianBound μ sol := by
      rw [decayRate]
      have hM_ne : sol.totalMass ≠ 0 := sol.totalMass_pos.ne'
      field_simp
    have hcomb : decayRate μ sol * E s ≤
        (2 * μ / jacobianBound μ sol) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 := by
      calc
        decayRate μ sol * E s
            ≤ decayRate μ sol * (2 * sol.totalMass * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) :=
              mul_le_mul_of_nonneg_left hpoinc (sol.decayRate_pos hμ).le
        _ = (decayRate μ sol * (2 * sol.totalMass)) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 := by
              ring
        _ = (2 * μ / jacobianBound μ sol) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 := by
              rw [hrate]
    dsimp only [E']
    linarith
  have hdec := exp_decay_of_deriv_add_mul_le hE_deriv hineq ht
  have hE0 : E 0 = sol.initialKineticEnergy := by
    dsimp only [E, initialKineticEnergy]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    dsimp only
    rw [sol.v_init hx]
  rwa [hE0] at hdec

/-- **Time-weighted $L^2$ dissipation bound**:
$$\int_0^t e^{c_2 s / 2}\int_{-1}^1 v_x(x, s)^2\,dx\,ds \le
\frac{c_1}{\mu}\int_{-1}^1 \rho_0(x)\,v_0(x)^2\,dx.$$ -/
theorem weighted_vx_l2_integral_bound (hμ : 0 < μ)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp ((decayRate μ sol / 2) * s) *
      ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 ≤
      (jacobianBound μ sol / μ) * sol.initialKineticEnergy := by
  let c₂ : ℝ := decayRate μ sol
  let c₁ : ℝ := jacobianBound μ sol
  have hc₂ : 0 < c₂ := sol.decayRate_pos hμ
  have hc₁ : 0 < c₁ := sol.jacobianBound_pos hμ
  let E : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x s ^ 2
  let E' : ℝ → ℝ := fun s ↦ -2 * ∫ x in (-1 : ℝ)..1, μ * (sol.vx x s ^ 2 / sol.ηx x s)
  let D : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2
  have hE_deriv : ∀ s ≥ 0, HasDerivWithinAt E (E' s) (Set.Ici 0) s := by
    intro s hs
    convert (sol.basic_energy_deriv hs).const_mul 2 using 1
    · ext r
      ring
    · dsimp only [E']
      ring
  have hD_cont : ContinuousOn D (Set.Ici 0) := by
    have hint_vx2 : ContinuousOn (fun s x ↦ sol.vx x s ^ 2).uncurry
        (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) := (continuousOn_swap sol.vx_cont).pow 2
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hunif := ((isCompact_Icc (a := (0 : ℝ)) (b := s + 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
        (hint_vx2.mono fun p hp ↦ ⟨hp.1.1, hp.2⟩)
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ₀, hδ₀, hmod⟩ := hunif (ε / 4) (by linarith)
    refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, ?_⟩
    intro r hr_mem hr_dist
    have hr_Icc : r ∈ Set.Icc (0 : ℝ) (s + 1) := by
      rw [Real.dist_eq] at hr_dist
      have h1 : |r - s| < 1 := lt_of_lt_of_le hr_dist (min_le_right _ _)
      exact ⟨hr_mem, by linarith [(abs_lt.mp h1).2]⟩
    rw [Real.dist_eq]
    have hsub : D r - D s = ∫ x in (-1 : ℝ)..1, (sol.vx x r ^ 2 - sol.vx x s ^ 2) :=
      (intervalIntegral.integral_sub
        (intIcc (by norm_num) ((slice_continuousOn sol.vx_cont hr_mem).pow 2))
        (intIcc (by norm_num) ((slice_continuousOn sol.vx_cont hs).pow 2))).symm
    rw [hsub]
    calc
      |∫ x in (-1 : ℝ)..1, (sol.vx x r ^ 2 - sol.vx x s ^ 2)|
          ≤ ∫ x in (-1 : ℝ)..1, |sol.vx x r ^ 2 - sol.vx x s ^ 2| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _ in (-1 : ℝ)..1, (ε / 4) := by
            apply intervalIntegral.integral_mono_on (by norm_num)
              (intIcc (by norm_num) (((slice_continuousOn sol.vx_cont hr_mem).pow 2).sub
                ((slice_continuousOn sol.vx_cont hs).pow 2)).abs)
              intervalIntegrable_const
            intro x hx
            have hd : dist (r, x) (s, x) < δ₀ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              exact lt_of_lt_of_le hr_dist (min_le_left _ _)
            exact (hmod (r, x) ⟨hr_Icc, hx⟩ (s, x) ⟨⟨hs, by linarith⟩, hx⟩ hd).le
      _ = ε / 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]
            ring
      _ < ε := by linarith
  let W : ℝ → ℝ := fun s ↦ Real.exp ((c₂ / 2) * s) * E s
  let W' : ℝ → ℝ := fun s ↦ Real.exp ((c₂ / 2) * s) * (E' s + (c₂ / 2) * E s)
  have hW_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Set.Ici 0) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp ((c₂ / 2) * r))
        ((c₂ / 2) * Real.exp ((c₂ / 2) * s)) (Set.Ici 0) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (c₂ / 2)).exp.hasDerivWithinAt
    convert hexp.mul (hE_deriv s hs) using 1
    dsimp only [W']
    ring
  have hW_cont : ContinuousOn W (Set.Ici 0) := fun s hs ↦ (hW_deriv s hs).continuousWithinAt
  have hW'_cont : ContinuousOn W' (Set.Ici 0) := by
    have hE'_cont : ContinuousOn E' (Set.Ici 0) := by
      have h_int_cont : ContinuousOn
          (fun s ↦ ∫ x in (-1 : ℝ)..1, μ * (sol.vx x s ^ 2 / sol.ηx x s)) (Set.Ici 0) := by
        intro s hs
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hint_integrand : ContinuousOn
            (fun r x ↦ μ * (sol.vx x r ^ 2 / sol.ηx x r)).uncurry
            (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) := by
          refine continuousOn_const.mul (((continuousOn_swap sol.vx_cont).pow 2).div
            (continuousOn_swap sol.ηx_cont) ?_)
          rintro ⟨r, x⟩ ⟨hr, hx⟩
          exact (sol.ηx_pos hx hr).ne'
        have hunif := ((isCompact_Icc (a := (0 : ℝ)) (b := s + 1)).prod
          (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
            (hint_integrand.mono fun p hp ↦ ⟨hp.1.1, hp.2⟩)
        rw [Metric.uniformContinuousOn_iff] at hunif
        obtain ⟨δ₀, hδ₀, hmod⟩ := hunif (ε / 4) (by linarith)
        refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, ?_⟩
        intro r hr_mem hr_dist
        have hr_Icc : r ∈ Set.Icc (0 : ℝ) (s + 1) := by
          rw [Real.dist_eq] at hr_dist
          have h1 : |r - s| < 1 := lt_of_lt_of_le hr_dist (min_le_right _ _)
          exact ⟨hr_mem, by linarith [(abs_lt.mp h1).2]⟩
        have hF_int : ∀ q ≥ 0, IntervalIntegrable (fun x ↦ μ * (sol.vx x q ^ 2 / sol.ηx x q))
            volume (-1) 1 := fun _ hq ↦ intIcc (by norm_num) (continuousOn_const.mul
              (((slice_continuousOn sol.vx_cont hq).pow 2).div (slice_continuousOn sol.ηx_cont hq)
                fun _ hx ↦ (sol.ηx_pos hx hq).ne'))
        rw [Real.dist_eq, ← intervalIntegral.integral_sub (hF_int r hr_mem) (hF_int s hs)]
        calc
          |∫ x in (-1 : ℝ)..1,
              (μ * (sol.vx x r ^ 2 / sol.ηx x r) - μ * (sol.vx x s ^ 2 / sol.ηx x s))|
              ≤ ∫ x in (-1 : ℝ)..1,
                  |μ * (sol.vx x r ^ 2 / sol.ηx x r) - μ * (sol.vx x s ^ 2 / sol.ηx x s)| :=
                intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ _ in (-1 : ℝ)..1, (ε / 4) := by
                apply intervalIntegral.integral_mono_on (by norm_num)
                  ((hF_int r hr_mem).sub (hF_int s hs)).abs intervalIntegrable_const
                intro x hx
                have hd : dist (r, x) (s, x) < δ₀ := by
                  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
                  exact lt_of_lt_of_le hr_dist (min_le_left _ _)
                exact (hmod (r, x) ⟨hr_Icc, hx⟩ (s, x) ⟨⟨hs, by linarith⟩, hx⟩ hd).le
          _ = ε / 2 := by
                simp only [intervalIntegral.integral_const, smul_eq_mul]
                ring
          _ < ε := by linarith
      exact continuousOn_const.mul h_int_cont
    have hE_cont : ContinuousOn E (Set.Ici 0) := fun s hs ↦ (hE_deriv s hs).continuousWithinAt
    exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
      (hE'_cont.add (continuousOn_const.mul hE_cont))
  have hftc : ∫ s in (0 : ℝ)..t, W' s = W t - W 0 := by
    have hW_ab : ContinuousOn W [[0, t]] := by
      rw [Set.uIcc_of_le ht]
      exact hW_cont.mono fun _ h ↦ h.1
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hW_ab ?_
      (intIcc ht (hW'_cont.mono fun _ h ↦ h.1))
    intro s hs
    rw [min_eq_left ht, max_eq_right ht] at hs
    exact (hW_deriv s hs.1.le).mono (Set.Ioi_subset_Ici hs.1.le)
  have hstep : ∀ s ∈ Set.Icc (0 : ℝ) t,
      (2 * μ / c₁) * (Real.exp ((c₂ / 2) * s) * D s) ≤
        (c₂ / 2) * (sol.initialKineticEnergy * Real.exp (-(c₂ / 2) * s)) - W' s := by
    intro s hs
    have hdiss_ge : (2 * μ / c₁) * D s ≤ -E' s := by
      have hconst_int : (2 * μ / c₁) * D s =
          ∫ x in (-1 : ℝ)..1, 2 * (μ * (sol.vx x s ^ 2 / c₁)) := by
        dsimp only [D]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        ring
      rw [hconst_int]
      dsimp only [E']
      rw [neg_mul, neg_neg, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by norm_num)
        (intIcc (by norm_num) (continuousOn_const.mul (continuousOn_const.mul
          (((slice_continuousOn sol.vx_cont hs.1).pow 2).div_const _))))
        (intIcc (by norm_num) (continuousOn_const.mul (continuousOn_const.mul
          (((slice_continuousOn sol.vx_cont hs.1).pow 2).div
            (slice_continuousOn sol.ηx_cont hs.1)
            fun _ hx ↦ (sol.ηx_pos hx hs.1).ne'))))
      intro x hx
      simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      have hdiv : sol.vx x s ^ 2 / c₁ ≤ sol.vx x s ^ 2 / sol.ηx x s :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sol.ηx_pos hx hs.1)
          (sol.jacobian_bounds hμ hx hs.1).2
      nlinarith
    have hE_dec : E s ≤ sol.initialKineticEnergy * Real.exp (-c₂ * s) :=
      sol.kinetic_energy_exp_decay hμ hmom hs.1
    have hexp_mul : Real.exp ((c₂ / 2) * s) * E s ≤
        sol.initialKineticEnergy * Real.exp (-(c₂ / 2) * s) := by
      calc
        Real.exp ((c₂ / 2) * s) * E s
            ≤ Real.exp ((c₂ / 2) * s) * (sol.initialKineticEnergy * Real.exp (-c₂ * s)) :=
              mul_le_mul_of_nonneg_left hE_dec (Real.exp_pos _).le
        _ = sol.initialKineticEnergy * (Real.exp ((c₂ / 2) * s) * Real.exp (-c₂ * s)) := by ring
        _ = sol.initialKineticEnergy * Real.exp (-(c₂ / 2) * s) := by
              rw [← Real.exp_add]
              congr 2
              ring
    dsimp only [W']
    have hexp_pos : 0 ≤ Real.exp ((c₂ / 2) * s) := (Real.exp_pos _).le
    nlinarith
  have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp ((c₂ / 2) * s)) (Set.Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hexp_neg_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-(c₂ / 2) * s)) (Set.Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hint_exp_term : IntervalIntegrable
      (fun s : ℝ ↦ (c₂ / 2) * (sol.initialKineticEnergy * Real.exp (-(c₂ / 2) * s)))
      volume 0 t :=
    intIcc ht ((continuousOn_const.mul (continuousOn_const.mul hexp_neg_cont)).mono
      fun _ h ↦ h.1)
  have hint_lhs : ∫ s in (0 : ℝ)..t, (2 * μ / c₁) * (Real.exp ((c₂ / 2) * s) * D s) ≤
      ∫ s in (0 : ℝ)..t,
        ((c₂ / 2) * (sol.initialKineticEnergy * Real.exp (-(c₂ / 2) * s)) - W' s) := by
    apply intervalIntegral.integral_mono_on ht
      (intIcc ht (continuousOn_const.mul ((hexp_cont.mul hD_cont).mono fun _ h ↦ h.1)))
      (hint_exp_term.sub (intIcc ht (hW'_cont.mono fun _ h ↦ h.1)))
    exact hstep
  have hint_exp : ∫ s in (0 : ℝ)..t,
      (c₂ / 2) * (sol.initialKineticEnergy * Real.exp (-(c₂ / 2) * s)) =
      sol.initialKineticEnergy * (1 - Real.exp (-(c₂ / 2) * t)) := by
    have hprim : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ -sol.initialKineticEnergy * Real.exp (-(c₂ / 2) * r))
          ((c₂ / 2) * (sol.initialKineticEnergy * Real.exp (-(c₂ / 2) * s))) s := by
      intro s _
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(c₂ / 2) * r))
          (-(c₂ / 2) * Real.exp (-(c₂ / 2) * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(c₂ / 2))).exp
      convert hexp.const_mul (-sol.initialKineticEnergy) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_exp_term]
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint_exp_term (intIcc ht (hW'_cont.mono fun _ h ↦ h.1)),
    hint_exp, hftc] at hint_lhs
  have hW_nonneg : 0 ≤ W t := by
    dsimp only [W, E]
    exact mul_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
  have hW0 : W 0 = sol.initialKineticEnergy := by
    dsimp only [W, E, initialKineticEnergy]
    simp only [mul_zero, Real.exp_zero, one_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    dsimp only
    rw [sol.v_init hx]
  rw [hW0] at hint_lhs
  have hexp_t_nonneg : 0 ≤ sol.initialKineticEnergy * Real.exp (-(c₂ / 2) * t) :=
    mul_nonneg sol.initialKineticEnergy_nonneg (Real.exp_pos _).le
  have hbd2 : (2 * μ / c₁) * ∫ s in (0 : ℝ)..t, Real.exp ((c₂ / 2) * s) * D s ≤
      2 * sol.initialKineticEnergy := by
    linarith
  have hpos_coeff : 0 < 2 * μ / c₁ := div_pos (by linarith) hc₁
  have hdiv_res : ∫ s in (0 : ℝ)..t, Real.exp ((c₂ / 2) * s) * D s ≤
      (2 * sol.initialKineticEnergy) / (2 * μ / c₁) :=
    (le_div_iff₀' hpos_coeff).mpr hbd2
  have hsimp : (2 * sol.initialKineticEnergy) / (2 * μ / c₁) =
      (c₁ / μ) * sol.initialKineticEnergy := by
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
    field_simp
  rwa [hsimp] at hdiv_res

/-- **Exponential convergence of $\mu \log \eta_x(x, t)$**:
$$\left|\mu \log \eta_x(x, t) + \int_{-1}^x \rho_0(y)\,v_0(y)\,dy\right| \le
e^{-c_2 t / 2}\sqrt{M_\rho\,\mathcal{K}_0}.$$ -/
theorem mu_log_jacobian_exp_conv (hμ : 0 < μ)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y = 0) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    |μ * Real.log (sol.ηx x t) + ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y| ≤
      Real.exp (-(decayRate μ sol / 2) * t) *
        Real.sqrt (sol.totalMass * sol.initialKineticEnergy) := by
  have heq : μ * Real.log (sol.ηx x t) + ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y =
      ∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t := by
    rw [sol.mu_log_jacobian_eq hx ht]
    exact sub_add_cancel (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) (∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y)
  rw [heq]
  have hcs := weighted_cauchy_schwarz_Ioc sol.ρ₀_cont (fun _ hy ↦ (sol.ρ₀_pos hy).le)
    (slice_continuousOn sol.v_cont ht) hx
  have hdec := sol.kinetic_energy_exp_decay hμ hmom ht
  have hsq : (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) ^ 2 ≤
      (Real.exp (-(decayRate μ sol / 2) * t) *
        Real.sqrt (sol.totalMass * sol.initialKineticEnergy)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg sol.totalMass_pos.le sol.initialKineticEnergy_nonneg),
      ← Real.exp_nat_mul]
    have hexp_eq : (2 : ℕ) * (-(decayRate μ sol / 2) * t) = -decayRate μ sol * t := by
      push_cast
      ring
    rw [hexp_eq]
    calc
      (∫ y in (-1 : ℝ)..x, ρ₀ y * sol.v y t) ^ 2
          ≤ sol.totalMass * ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.v y t ^ 2 := hcs
      _ ≤ sol.totalMass * (sol.initialKineticEnergy * Real.exp (-decayRate μ sol * t)) :=
            mul_le_mul_of_nonneg_left hdec sol.totalMass_pos.le
      _ = Real.exp (-decayRate μ sol * t) * (sol.totalMass * sol.initialKineticEnergy) := by ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)))

/-- **Asymptotic terminal domain length**: for $\mu > 0$ and zero
initial momentum $\int_{-1}^1 \rho_0 v_0\,dx = 0$, the evolving domain length
$|\Omega(t)| = \eta(1, t) - \eta(-1, t)$ converges exponentially fast as $t \to \infty$ to
$$\int_{-1}^1 \exp\left(-\frac{1}{\mu}\int_{-1}^x \rho_0(y)\,v_0(y)\,dy\right)\,dx.$$ -/
theorem tendsto_domain_length (hμ : 0 < μ) (hmom : ∫ y in (-1 : ℝ)..1, ρ₀ y * v₀ y = 0) :
    Tendsto (fun t ↦ sol.η 1 t - sol.η (-1) t) atTop
      (𝓝 (∫ x in (-1 : ℝ)..1,
        Real.exp (-(1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y))) := by
  let c₁ : ℝ := jacobianBound μ sol
  let c₂ : ℝ := decayRate μ sol
  let B : ℝ := Real.sqrt (sol.totalMass * sol.initialKineticEnergy)
  let L_inf : ℝ := ∫ x in (-1 : ℝ)..1,
    Real.exp (-(1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y)
  have hc₁_pos : 0 < c₁ := sol.jacobianBound_pos hμ
  have hc₂_pos : 0 < c₂ := sol.decayRate_pos hμ
  have h_err_bound : ∀ t ≥ 0,
      |(sol.η 1 t - sol.η (-1) t) - L_inf| ≤ (2 * c₁ / μ) * B * Real.exp (-(c₂ / 2) * t) := by
    intro t ht
    have hftc : sol.η 1 t - sol.η (-1) t = ∫ x in (-1 : ℝ)..1, sol.ηx x t := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ sol.η x t)
        (fun x hx ↦ ?_) (intIcc (by norm_num) (slice_continuousOn sol.ηx_cont ht))).symm
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact sol.hasDerivAt_η_x ht hx
    have hexp_cont : ContinuousOn
        (fun x ↦ Real.exp (-(1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y)) (Set.Icc (-1) 1) := by
      refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
      have hint : IntegrableOn (fun y ↦ ρ₀ y * v₀ y) [[(-1 : ℝ), 1]] := by
        rw [Set.uIcc_of_le (by norm_num)]
        exact (sol.ρ₀_cont.mul sol.v₀_cont).integrableOn_Icc
      exact (intervalIntegral.continuousOn_primitive_interval hint).mono
        (by rw [Set.uIcc_of_le (by norm_num)])
    rw [hftc, ← intervalIntegral.integral_sub
      (intIcc (by norm_num) (slice_continuousOn sol.ηx_cont ht))
      (intIcc (by norm_num) hexp_cont)]
    calc
      |∫ x in (-1 : ℝ)..1,
          (sol.ηx x t - Real.exp (-(1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y))|
          ≤ ∫ x in (-1 : ℝ)..1,
              |sol.ηx x t - Real.exp (-(1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y)| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _ in (-1 : ℝ)..1, ((c₁ / μ) * B * Real.exp (-(c₂ / 2) * t)) := by
            apply intervalIntegral.integral_mono_on (by norm_num)
              (intIcc (by norm_num) ((slice_continuousOn sol.ηx_cont ht).sub hexp_cont).abs)
              intervalIntegrable_const
            intro x hx
            let u₁ : ℝ := Real.log (sol.ηx x t)
            let u₂ : ℝ := -(1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y
            have hu₁_exp : Real.exp u₁ = sol.ηx x t := Real.exp_log (sol.ηx_pos hx ht)
            have hu₁_le : u₁ ≤ Real.log c₁ :=
              Real.log_le_log (sol.ηx_pos hx ht) (sol.jacobian_bounds hμ hx ht).2
            have hu₂_le : u₂ ≤ Real.log c₁ := by
              have hcs := weighted_cauchy_schwarz_Ioc sol.ρ₀_cont
                (fun _ hy ↦ (sol.ρ₀_pos hy).le) sol.v₀_cont hx
              have habs : |∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y| ≤ B := by
                have hsq : (∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y) ^ 2 ≤ B ^ 2 := by
                  rw [Real.sq_sqrt
                    (mul_nonneg sol.totalMass_pos.le sol.initialKineticEnergy_nonneg)]
                  exact hcs
                exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _))
              have hlogc₁ : Real.log c₁ = (2 / μ) * B := by
                dsimp only [c₁, jacobianBound, B]
                exact Real.log_exp _
              rw [hlogc₁]
              dsimp only [u₂]
              have h1 : -(1 / μ) * ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y ≤ (1 / μ) * B := by
                have hneg := (abs_le.mp habs).1
                nlinarith [div_pos one_pos hμ]
              have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
              have h2 : (1 / μ) * B ≤ (2 / μ) * B :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hμ.le)
                  hB_nonneg
              exact h1.trans h2
            have hexp_lip : |Real.exp u₁ - Real.exp u₂| ≤ c₁ * |u₁ - u₂| := by
              have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                (f := Real.exp) (f' := Real.exp) (s := Set.Iic (Real.log c₁))
                (fun z _ ↦ (Real.hasDerivAt_exp z).hasDerivWithinAt)
                (fun z hz ↦ by
                  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
                  rw [Set.mem_Iic, Real.le_log_iff_exp_le hc₁_pos] at hz
                  exact hz)
                (convex_Iic _) hu₂_le hu₁_le
              simpa only [Real.norm_eq_abs, Real.dist_eq] using hmvt
            have hu_diff : |u₁ - u₂| ≤ (1 / μ) * (Real.exp (-(c₂ / 2) * t) * B) := by
              have hconv := sol.mu_log_jacobian_exp_conv hμ hmom hx ht
              have heq_u : u₁ - u₂ =
                  (1 / μ) * (μ * Real.log (sol.ηx x t) + ∫ y in (-1 : ℝ)..x, ρ₀ y * v₀ y) := by
                dsimp only [u₁, u₂]
                have hμ_ne : μ ≠ 0 := hμ.ne'
                field_simp
                ring
              rw [heq_u, abs_mul, abs_of_pos (div_pos one_pos hμ)]
              exact mul_le_mul_of_nonneg_left hconv (div_nonneg zero_le_one hμ.le)
            simp only [Pi.sub_apply]
            rw [← hu₁_exp]
            calc
              |Real.exp u₁ - Real.exp u₂| ≤ c₁ * |u₁ - u₂| := hexp_lip
              _ ≤ c₁ * ((1 / μ) * (Real.exp (-(c₂ / 2) * t) * B)) :=
                    mul_le_mul_of_nonneg_left hu_diff hc₁_pos.le
              _ = (c₁ / μ) * B * Real.exp (-(c₂ / 2) * t) := by ring
      _ = (2 * c₁ / μ) * B * Real.exp (-(c₂ / 2) * t) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]
            ring
  have hlim0 : Tendsto (fun t : ℝ ↦ (2 * c₁ / μ) * B * Real.exp (-(c₂ / 2) * t)) atTop (𝓝 0) := by
    have hneg_rate : 0 < c₂ / 2 := half_pos hc₂_pos
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(c₂ / 2) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hneg_rate))
    simpa only [mul_zero] using hexp0.const_mul ((2 * c₁ / μ) * B)
  rw [Metric.tendsto_atTop] at hlim0 ⊢
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := hlim0 ε hε
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have hT := hT₀ t ((le_max_left T₀ 0).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (mul_nonneg (div_nonneg (by linarith) hμ.le) (Real.sqrt_nonneg _))
      (Real.exp_pos _).le)] at hT
  rw [Real.dist_eq]
  exact (h_err_bound t ht0).trans_lt hT

end LagrangianPressurelessSol

/-! ### 4. Concrete Moving-Boundary Solution Witness -/

/-- Uniformly translating constant-density flow ($\rho_0(x) = \rho_c > 0$, $v_0(x) = u_c$,
$\eta(x, t) = x + u_c t$, $v(x, t) = u_c$) as a concrete global solution of
`LagrangianPressurelessSol`. -/
def uniformTranslatingLagrangianSol (μ ρ_c u_c : ℝ) (hρ : 0 < ρ_c) :
    LagrangianPressurelessSol μ (fun _ ↦ ρ_c) (fun _ ↦ u_c) where
  η x t := x + u_c * t
  ηx _ _ := 1
  ηxx _ _ := 0
  v _ _ := u_c
  vx _ _ := 0
  vxx _ _ := 0
  vt _ _ := 0
  vxt _ _ := 0
  ρ₀_cont := continuousOn_const
  ρ₀_pos _ := hρ
  v₀_cont := continuousOn_const
  η_cont := (continuous_fst.add (continuous_const.mul continuous_snd)).continuousOn
  ηx_cont := continuousOn_const
  ηxx_cont := continuousOn_const
  v_cont := continuousOn_const
  vx_cont := continuousOn_const
  vxx_cont := continuousOn_const
  vt_cont := continuousOn_const
  vxt_cont := continuousOn_const
  hasDerivAt_η_x := fun {t} _ {x} _ ↦ by simpa using (hasDerivAt_id x).add_const (u_c * t)
  hasDerivAt_ηx_x := fun {_} _ {x} _ ↦ hasDerivAt_const x 1
  hasDerivAt_v_x := fun {_} _ {x} _ ↦ hasDerivAt_const x u_c
  hasDerivAt_vx_x := fun {_} _ {x} _ ↦ hasDerivAt_const x 0
  hasDerivAt_vt_x := fun {_} _ {x} _ ↦ hasDerivAt_const x 0
  hasDerivWithinAt_η_t := fun {x} _ {t} _ ↦ by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul u_c).const_add x).hasDerivWithinAt
  hasDerivWithinAt_ηx_t := fun {_} _ {t} _ ↦ hasDerivWithinAt_const t (Set.Ici 0) 1
  hasDerivWithinAt_ηxx_t := fun {_} _ {t} _ ↦ hasDerivWithinAt_const t (Set.Ici 0) 0
  hasDerivWithinAt_v_t := fun {_} _ {t} _ ↦ hasDerivWithinAt_const t (Set.Ici 0) u_c
  hasDerivWithinAt_vx_t := fun {_} _ {t} _ ↦ hasDerivWithinAt_const t (Set.Ici 0) 0
  ηx_pos := fun {_} _ {_} _ ↦ zero_lt_one
  η_init := fun {x} _ ↦ by simp
  ηx_init _ := rfl
  ηxx_init _ := rfl
  v_init _ := rfl
  bc_left _ := rfl
  bc_right _ := rfl
  bc_dt_left _ := rfl
  bc_dt_right _ := rfl
  pde := fun {_} _ {_} _ ↦ by ring

end Papers.arxiv_2504_05130
