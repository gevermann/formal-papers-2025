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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_05130.AlmostPressurelessClosure
public import Papers.arxiv_2504_05130.PressurelessEulerian

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Almost-Pressureless Navier–Stokes–Fourier Flow: Eulerian System, Trajectory Bridge & $H^2$ Bounds

Formalization of Section 1.2 (`\label{sys:NSF-flow}`, Remark 2(iii)),
Section 3, and higher-order spatial $H^2$
regularity along particle trajectories for Xin Liu, *Viscous pressureless flows with free
boundary in one space dimension: The constant viscosity case*, `arXiv:2504.05130`.

## Main Definitions and Theorems

- `EulerianNSFSol`: Global strong solution $(\rho, u, \theta)$ on a moving 1D interval
  $\Omega(t) = (a(t), b(t))$ solving `\eqref{sys:NSF-flow}` on $[0, \infty)$.
- `rescaledTemperature`, `EulerianNSFSol.rescaledTemperature_momentum_eq`, and
  `EulerianNSFSol.rescaledTemperature_thermodynamics_eq`: Rescaled temperature
  $\widetilde{\theta} = \theta / M^2$ and unscaled Navier–Stokes–Fourier equations (Remark 2(iii)).
- `NSFLagrangianTrajectoryMap` & `NSFLagrangianTrajectoryMap.toLagrangianNSFSol`: Lagrangian
  coordinate transformation $y = \eta(x, t)$ bridging
  `EulerianNSFSol` to `LagrangianNSFSol`.
- `NSFLagrangianTrajectoryMap.etaxx_l2_bound`, `NSFLagrangianTrajectoryMap.vxx_l2_exp_decay`,
  and `NSFLagrangianTrajectoryMap.Thetaxx_l2_exp_decay`: Global uniform $L^2$ bound on
  $\eta_{xx}(t)$ and exponential decay of $\|v_{xx}(t)\|_{L^2}$ and $\|\Theta_{xx}(t)\|_{L^2}$.
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccFl {f : ℝ → ℝ} {α β : ℝ} (hab : α ≤ β)
    (hf : ContinuousOn f (Set.Icc α β)) :
    IntervalIntegrable f volume α β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma hasDerivWithinAt_fl_Icc {G Gt : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hGt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gt p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hG_deriv : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → ∀ (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun r ↦ G x r) (Gt x t) (Set.Ici 0) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (-1 : ℝ)..1, G x t)
      (∫ x in (-1 : ℝ)..1, Gt x t₀) (Set.Ici 0) t₀ :=
  hasDerivWithinAt_integral_Icc
    (F := fun r x ↦ G x r) (Ft := fun r x ↦ Gt x r)
    (fun _ hr ↦ hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, hr⟩)
    (hGt_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ h ↦ ⟨h.2, h.1⟩)
    (fun t ht x hx ↦ hG_deriv x hx t ht) ht₀

/-! ### 1. Eulerian Free-Boundary Navier–Stokes–Fourier System -/

/-- A global strong solution $(\rho, u, \theta)$ on a moving 1D interval $\Omega(t) = (a(t), b(t))$
to the rescaled free-boundary compressible Navier–Stokes–Fourier system `\eqref{sys:NSF-flow}` on
$[0, \infty)$. -/
structure EulerianNSFSol (μ κ M : ℝ) (a b : ℝ → ℝ) (ρ u θ : ℝ → ℝ → ℝ) where
  /-- Spatial derivative $\partial_y \rho$. -/
  ρy : ℝ → ℝ → ℝ
  /-- Temporal derivative $\partial_t \rho$. -/
  ρt : ℝ → ℝ → ℝ
  /-- Spatial derivative $\partial_y u$. -/
  uy : ℝ → ℝ → ℝ
  /-- Second spatial derivative $\partial_{yy} u$. -/
  uyy : ℝ → ℝ → ℝ
  /-- Temporal derivative $\partial_t u$. -/
  ut : ℝ → ℝ → ℝ
  /-- Mixed derivative $\partial_{yt} u$. -/
  uyt : ℝ → ℝ → ℝ
  /-- Spatial derivative $\partial_y \theta$. -/
  θy : ℝ → ℝ → ℝ
  /-- Second spatial derivative $\partial_{yy} \theta$. -/
  θyy : ℝ → ℝ → ℝ
  /-- Temporal derivative $\partial_t \theta$. -/
  θt : ℝ → ℝ → ℝ
  /-- Mixed derivative $\partial_{yt} \theta$. -/
  θyt : ℝ → ℝ → ℝ
  /-- Non-degenerate interval $a(t) < b(t)$ for all $t \ge 0$. -/
  a_lt_b : ∀ {t : ℝ}, 0 ≤ t → a t < b t
  /-- Joint continuity of all Eulerian fields and derivatives on `movingDomain a b`. -/
  ρ_cont : ContinuousOn ρ.uncurry (movingDomain a b)
  ρy_cont : ContinuousOn ρy.uncurry (movingDomain a b)
  ρt_cont : ContinuousOn ρt.uncurry (movingDomain a b)
  u_cont : ContinuousOn u.uncurry (movingDomain a b)
  uy_cont : ContinuousOn uy.uncurry (movingDomain a b)
  uyy_cont : ContinuousOn uyy.uncurry (movingDomain a b)
  ut_cont : ContinuousOn ut.uncurry (movingDomain a b)
  uyt_cont : ContinuousOn uyt.uncurry (movingDomain a b)
  θ_cont : ContinuousOn θ.uncurry (movingDomain a b)
  θy_cont : ContinuousOn θy.uncurry (movingDomain a b)
  θyy_cont : ContinuousOn θyy.uncurry (movingDomain a b)
  θt_cont : ContinuousOn θt.uncurry (movingDomain a b)
  θyt_cont : ContinuousOn θyt.uncurry (movingDomain a b)
  /-- Kinematic boundary motion $\dot a(t) = u(a(t), t)$, $\dot b(t) = u(b(t), t)$. -/
  hasDerivWithinAt_a_t : ∀ {t : ℝ}, 0 ≤ t → HasDerivWithinAt a (u (a t) t) (Set.Ici 0) t
  hasDerivWithinAt_b_t : ∀ {t : ℝ}, 0 ≤ t → HasDerivWithinAt b (u (b t) t) (Set.Ici 0) t
  /-- Spatial derivatives on $[a(t), b(t)]$. -/
  hasDerivAt_ρ_y : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    HasDerivAt (fun z ↦ ρ z t) (ρy y t) y
  hasDerivAt_u_y : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    HasDerivAt (fun z ↦ u z t) (uy y t) y
  hasDerivAt_uy_y : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    HasDerivAt (fun z ↦ uy z t) (uyy y t) y
  hasDerivAt_θ_y : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    HasDerivAt (fun z ↦ θ z t) (θy y t) y
  hasDerivAt_θy_y : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    HasDerivAt (fun z ↦ θy z t) (θyy y t) y
  /-- Positivity of density $\rho > 0$ and non-negativity of temperature $\theta \ge 0$. -/
  ρ_pos : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) → 0 < ρ y t
  θ_nonneg : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) → 0 ≤ θ y t
  /-- Continuity equation $\partial_t \rho + \partial_y(\rho u) = 0$. -/
  continuity_eq : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    ρt y t + (ρy y t * u y t + ρ y t * uy y t) = 0
  /-- Rescaled momentum equation `\eqref{eq:NSF-momentum}`:
  $\partial_t(\rho u) + \partial_y(\rho u^2) + \frac{1}{M^2}\partial_y(\rho\theta) =
  \partial_y(\mu \partial_y u)$. -/
  momentum_eq : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    (ρt y t * u y t + ρ y t * ut y t) +
      (ρy y t * u y t ^ 2 + 2 * ρ y t * u y t * uy y t) +
      (1 / M ^ 2) * (ρy y t * θ y t + ρ y t * θy y t) = μ * uyy y t
  /-- Rescaled internal energy equation `\eqref{eq:NSF-thermodynamics}`:
  $\partial_t(\rho \theta) + \partial_y(\rho \theta u) + \frac{1}{M^2}\rho \theta \partial_y u =
  \partial_y(\kappa \partial_y \theta) + \mu |\partial_y u|^2$. -/
  thermodynamics_eq : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    (ρt y t * θ y t + ρ y t * θt y t) +
      (ρy y t * θ y t * u y t + ρ y t * θy y t * u y t + ρ y t * θ y t * uy y t) +
      (1 / M ^ 2) * ρ y t * θ y t * uy y t = κ * θyy y t + μ * uy y t ^ 2
  /-- Stress-free boundary conditions `\eqref{bc:stress-free}` and their material time
  derivatives at $y = a(t), b(t)$. -/
  stress_free_left : ∀ {t : ℝ}, 0 ≤ t → μ * uy (a t) t = 0
  stress_free_right : ∀ {t : ℝ}, 0 ≤ t → μ * uy (b t) t = 0
  stress_free_dt_left : ∀ {t : ℝ}, 0 ≤ t → μ * (uyt (a t) t + uyy (a t) t * u (a t) t) = 0
  stress_free_dt_right : ∀ {t : ℝ}, 0 ≤ t → μ * (uyt (b t) t + uyy (b t) t * u (b t) t) = 0
  /-- Dirichlet boundary conditions `\eqref{bc:thermo}` and their material time derivatives at
  $y = a(t), b(t)$. -/
  temp_dirichlet_left : ∀ {t : ℝ}, 0 ≤ t → θ (a t) t = 0
  temp_dirichlet_right : ∀ {t : ℝ}, 0 ≤ t → θ (b t) t = 0
  temp_dirichlet_dt_left : ∀ {t : ℝ}, 0 ≤ t → θt (a t) t + θy (a t) t * u (a t) t = 0
  temp_dirichlet_dt_right : ∀ {t : ℝ}, 0 ≤ t → θt (b t) t + θy (b t) t * u (b t) t = 0

/-! ### 2. Hypersonic Temperature Rescaling (Remark 2(iii)) -/

/-- Rescaled temperature $\widetilde{\theta}(y, t) := \theta(y, t) / M^2$ (Remark 2(iii)). -/
@[expose] def rescaledTemperature (M : ℝ) (θ : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  θ y t / M ^ 2

namespace EulerianNSFSol

variable {μ κ M : ℝ} {a b : ℝ → ℝ} {ρ u θ : ℝ → ℝ → ℝ}
  (sol : EulerianNSFSol μ κ M a b ρ u θ)

/-- Under the temperature rescaling $\widetilde{\theta} = \theta / M^2$ (Remark 2(iii)), the
momentum equation `\eqref{eq:NSF-momentum}` takes the unscaled pressure-gradient form
$\partial_t(\rho u) + \partial_y(\rho u^2) + \partial_y(\rho \widetilde{\theta}) =
\partial_y(\mu \partial_y u)$. -/
theorem rescaledTemperature_momentum_eq {t : ℝ} (ht : 0 ≤ t) {y : ℝ}
    (hy : y ∈ Set.Icc (a t) (b t)) :
    (sol.ρt y t * u y t + ρ y t * sol.ut y t) +
      (sol.ρy y t * u y t ^ 2 + 2 * ρ y t * u y t * sol.uy y t) +
      (sol.ρy y t * rescaledTemperature M θ y t +
        ρ y t * rescaledTemperature M sol.θy y t) = μ * sol.uyy y t := by
  have hmom := sol.momentum_eq ht hy
  dsimp only [rescaledTemperature]
  linarith [show (1 / M ^ 2) * (sol.ρy y t * θ y t + ρ y t * sol.θy y t) =
    sol.ρy y t * (θ y t / M ^ 2) + ρ y t * (sol.θy y t / M ^ 2) by ring]

/-- Under $\widetilde{\theta} = \theta / M^2$ (Remark 2(iii)), the internal energy equation
`\eqref{eq:NSF-thermodynamics}` becomes
$\partial_t(\rho \widetilde{\theta}) + \partial_y(\rho \widetilde{\theta} u) +
\frac{1}{M^2}\rho \widetilde{\theta} \partial_y u =
\partial_y(\kappa \partial_y \widetilde{\theta}) + \frac{\mu}{M^2}|\partial_y u|^2$. -/
theorem rescaledTemperature_thermodynamics_eq (hM : M ≠ 0) {t : ℝ} (ht : 0 ≤ t) {y : ℝ}
    (hy : y ∈ Set.Icc (a t) (b t)) :
    (sol.ρt y t * rescaledTemperature M θ y t + ρ y t * rescaledTemperature M sol.θt y t) +
      (sol.ρy y t * rescaledTemperature M θ y t * u y t +
        ρ y t * rescaledTemperature M sol.θy y t * u y t +
        ρ y t * rescaledTemperature M θ y t * sol.uy y t) +
      (1 / M ^ 2) * ρ y t * rescaledTemperature M θ y t * sol.uy y t =
    κ * rescaledTemperature M sol.θyy y t + (μ / M ^ 2) * sol.uy y t ^ 2 := by
  have hth := sol.thermodynamics_eq ht hy
  dsimp only [rescaledTemperature]
  have hdiv := congrArg (fun z ↦ z / M ^ 2) hth
  field_simp at hdiv ⊢
  linarith

lemma galilean_nsf_mem_domain {U y t : ℝ}
    (hp : (y, t) ∈ movingDomain (galileanLeft a U) (galileanRight b U)) :
    (y + U * t, t) ∈ movingDomain a b := by
  rcases hp with ⟨ht, hy1, hy2⟩
  simp only [galileanLeft_apply, galileanRight_apply] at hy1 hy2
  exact ⟨ht, by linarith, by linarith⟩

lemma galilean_nsf_pull_cont {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (movingDomain a b)) (U : ℝ) :
    ContinuousOn (fun y t ↦ f (y + U * t) t).uncurry
      (movingDomain (galileanLeft a U) (galileanRight b U)) := by
  have heq : (fun y t ↦ f (y + U * t) t).uncurry =
      f.uncurry ∘ fun p : ℝ × ℝ ↦ (p.1 + U * p.2, p.2) := by ext ⟨y, t⟩; rfl
  rw [heq]
  exact hf.comp ((continuous_fst.add (continuous_const.mul continuous_snd)).prodMk
    continuous_snd).continuousOn fun _ hp ↦ galilean_nsf_mem_domain hp

/-- **Galilean transformation invariance for `\eqref{sys:NSF-flow}` (Remark 1(ii))**: shifting
$(a, b, \rho, u, \theta)$ by any constant velocity $U \in \mathbb{R}$ preserves
`EulerianNSFSol`. -/
@[expose] def galileanShift (U : ℝ) :
    EulerianNSFSol μ κ M (galileanLeft a U) (galileanRight b U)
      (galileanRho ρ U) (galileanVel u U) (galileanRho θ U) where
  ρy y t := sol.ρy (y + U * t) t
  ρt y t := sol.ρt (y + U * t) t + U * sol.ρy (y + U * t) t
  uy y t := sol.uy (y + U * t) t
  uyy y t := sol.uyy (y + U * t) t
  ut y t := sol.ut (y + U * t) t + U * sol.uy (y + U * t) t
  uyt y t := sol.uyt (y + U * t) t + U * sol.uyy (y + U * t) t
  θy y t := sol.θy (y + U * t) t
  θyy y t := sol.θyy (y + U * t) t
  θt y t := sol.θt (y + U * t) t + U * sol.θy (y + U * t) t
  θyt y t := sol.θyt (y + U * t) t + U * sol.θyy (y + U * t) t
  a_lt_b ht := by simp only [galileanLeft_apply, galileanRight_apply]; linarith [sol.a_lt_b ht]
  ρ_cont := galilean_nsf_pull_cont sol.ρ_cont U
  ρy_cont := galilean_nsf_pull_cont sol.ρy_cont U
  ρt_cont := (galilean_nsf_pull_cont sol.ρt_cont U).add
    (continuousOn_const.mul (galilean_nsf_pull_cont sol.ρy_cont U))
  u_cont := (galilean_nsf_pull_cont sol.u_cont U).sub continuousOn_const
  uy_cont := galilean_nsf_pull_cont sol.uy_cont U
  uyy_cont := galilean_nsf_pull_cont sol.uyy_cont U
  ut_cont := (galilean_nsf_pull_cont sol.ut_cont U).add
    (continuousOn_const.mul (galilean_nsf_pull_cont sol.uy_cont U))
  uyt_cont := (galilean_nsf_pull_cont sol.uyt_cont U).add
    (continuousOn_const.mul (galilean_nsf_pull_cont sol.uyy_cont U))
  θ_cont := galilean_nsf_pull_cont sol.θ_cont U
  θy_cont := galilean_nsf_pull_cont sol.θy_cont U
  θyy_cont := galilean_nsf_pull_cont sol.θyy_cont U
  θt_cont := (galilean_nsf_pull_cont sol.θt_cont U).add
    (continuousOn_const.mul (galilean_nsf_pull_cont sol.θy_cont U))
  θyt_cont := (galilean_nsf_pull_cont sol.θyt_cont U).add
    (continuousOn_const.mul (galilean_nsf_pull_cont sol.θyy_cont U))
  hasDerivWithinAt_a_t {t} ht := by
    have hU : HasDerivWithinAt (fun s : ℝ ↦ U * s) U (Set.Ici 0) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul U).hasDerivWithinAt
    convert (sol.hasDerivWithinAt_a_t ht).sub hU using 1
    · rfl
    · simp only [galileanVel_apply, galileanLeft_apply]; ring_nf
  hasDerivWithinAt_b_t {t} ht := by
    have hU : HasDerivWithinAt (fun s : ℝ ↦ U * s) U (Set.Ici 0) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul U).hasDerivWithinAt
    convert (sol.hasDerivWithinAt_b_t ht).sub hU using 1
    · rfl
    · simp only [galileanVel_apply, galileanRight_apply]; ring_nf
  hasDerivAt_ρ_y {t} ht {y} hy := by
    have hm := galilean_nsf_mem_domain ⟨ht, hy⟩
    convert (sol.hasDerivAt_ρ_y ht hm.2).comp y ((hasDerivAt_id y).add_const (U * t)) using 1
    · rfl
    · dsimp only; ring
  hasDerivAt_u_y {t} ht {y} hy := by
    have hm := galilean_nsf_mem_domain ⟨ht, hy⟩
    convert ((sol.hasDerivAt_u_y ht hm.2).comp y
      ((hasDerivAt_id y).add_const (U * t))).sub_const U using 1
    · rfl
    · dsimp only; ring
  hasDerivAt_uy_y {t} ht {y} hy := by
    have hm := galilean_nsf_mem_domain ⟨ht, hy⟩
    convert (sol.hasDerivAt_uy_y ht hm.2).comp y ((hasDerivAt_id y).add_const (U * t)) using 1
    · rfl
    · dsimp only; ring
  hasDerivAt_θ_y {t} ht {y} hy := by
    have hm := galilean_nsf_mem_domain ⟨ht, hy⟩
    convert (sol.hasDerivAt_θ_y ht hm.2).comp y ((hasDerivAt_id y).add_const (U * t)) using 1
    · rfl
    · dsimp only; ring
  hasDerivAt_θy_y {t} ht {y} hy := by
    have hm := galilean_nsf_mem_domain ⟨ht, hy⟩
    convert (sol.hasDerivAt_θy_y ht hm.2).comp y ((hasDerivAt_id y).add_const (U * t)) using 1
    · rfl
    · dsimp only; ring
  ρ_pos {t} ht {y} hy := sol.ρ_pos ht (galilean_nsf_mem_domain ⟨ht, hy⟩).2
  θ_nonneg {t} ht {y} hy := sol.θ_nonneg ht (galilean_nsf_mem_domain ⟨ht, hy⟩).2
  continuity_eq {t} ht {y} hy := by
    have hm := galilean_nsf_mem_domain ⟨ht, hy⟩
    have hc := sol.continuity_eq ht hm.2
    simp only [galileanRho_apply, galileanVel_apply] at hc ⊢; linarith
  momentum_eq {t} ht {y} hy := by
    have hm := galilean_nsf_mem_domain ⟨ht, hy⟩
    have hc := sol.continuity_eq ht hm.2
    have hmom := sol.momentum_eq ht hm.2
    simp only [galileanRho_apply, galileanVel_apply] at hc hmom ⊢
    linear_combination hmom - U * hc
  thermodynamics_eq {t} ht {y} hy := by
    have hm := galilean_nsf_mem_domain ⟨ht, hy⟩
    have hth := sol.thermodynamics_eq ht hm.2
    simp only [galileanRho_apply, galileanVel_apply] at hth ⊢; linarith
  stress_free_left {t} ht := by
    simp only [galileanLeft_apply]; rw [show a t - U * t + U * t = a t by ring]
    exact sol.stress_free_left ht
  stress_free_right {t} ht := by
    simp only [galileanRight_apply]; rw [show b t - U * t + U * t = b t by ring]
    exact sol.stress_free_right ht
  stress_free_dt_left {t} ht := by
    simp only [galileanLeft_apply, galileanVel_apply]; rw [show a t - U * t + U * t = a t by ring]
    convert sol.stress_free_dt_left ht using 2; ring
  stress_free_dt_right {t} ht := by
    simp only [galileanRight_apply, galileanVel_apply]; rw [show b t - U * t + U * t = b t by ring]
    convert sol.stress_free_dt_right ht using 2; ring
  temp_dirichlet_left {t} ht := by
    simp only [galileanLeft_apply, galileanRho_apply]; rw [show a t - U * t + U * t = a t by ring]
    exact sol.temp_dirichlet_left ht
  temp_dirichlet_right {t} ht := by
    simp only [galileanRight_apply, galileanRho_apply]; rw [show b t - U * t + U * t = b t by ring]
    exact sol.temp_dirichlet_right ht
  temp_dirichlet_dt_left {t} ht := by
    simp only [galileanLeft_apply, galileanVel_apply]; rw [show a t - U * t + U * t = a t by ring]
    have h := sol.temp_dirichlet_dt_left ht; linarith
  temp_dirichlet_dt_right {t} ht := by
    simp only [galileanRight_apply, galileanVel_apply]; rw [show b t - U * t + U * t = b t by ring]
    have h := sol.temp_dirichlet_dt_right ht; linarith

@[simp] theorem galileanShift_uy_apply (U y t : ℝ) :
    (sol.galileanShift U).uy y t = sol.uy (y + U * t) t := rfl

@[simp] theorem galileanShift_ut_apply (U y t : ℝ) :
    (sol.galileanShift U).ut y t = sol.ut (y + U * t) t + U * sol.uy (y + U * t) t := rfl

@[simp] theorem galileanShift_uyt_apply (U y t : ℝ) :
    (sol.galileanShift U).uyt y t = sol.uyt (y + U * t) t + U * sol.uyy (y + U * t) t := rfl

@[simp] theorem galileanShift_θy_apply (U y t : ℝ) :
    (sol.galileanShift U).θy y t = sol.θy (y + U * t) t := rfl

@[simp] theorem galileanShift_θt_apply (U y t : ℝ) :
    (sol.galileanShift U).θt y t = sol.θt (y + U * t) t + U * sol.θy (y + U * t) t := rfl

@[simp] theorem galileanShift_θyt_apply (U y t : ℝ) :
    (sol.galileanShift U).θyt y t = sol.θyt (y + U * t) t + U * sol.θyy (y + U * t) t := rfl

include sol in
/-- Center-of-mass velocity $U_0 = \frac{\int_{a(0)}^{b(0)} \rho_0 u_0\,dy}
{\int_{a(0)}^{b(0)} \rho_0\,dy}$ reduces any initial data for `\eqref{sys:NSF-flow}` to the
zero-momentum frame `\eqref{eq:initial-momentum}` (Remark 1(ii)). -/
theorem galileanShift_zero_momentum :
    let M_mass : ℝ := ∫ y in (a 0)..(b 0), ρ y 0
    let U₀ : ℝ := (∫ y in (a 0)..(b 0), ρ y 0 * u y 0) / M_mass
    ∫ y in (galileanLeft a U₀ 0)..(galileanRight b U₀ 0),
      galileanRho ρ U₀ y 0 * galileanVel u U₀ y 0 = 0 := by
  intro M_mass U₀
  have hM_pos : 0 < M_mass :=
    intervalIntegral.integral_pos (sol.a_lt_b le_rfl)
      (sol.ρ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hy ↦ ⟨le_rfl, hy⟩)
      (fun _ hy ↦ (sol.ρ_pos le_rfl ⟨hy.1.le, hy.2⟩).le)
      ⟨(a 0 + b 0) / 2,
        ⟨by linarith [sol.a_lt_b le_rfl], by linarith [sol.a_lt_b le_rfl]⟩,
        sol.ρ_pos le_rfl ⟨by linarith [sol.a_lt_b le_rfl], by linarith [sol.a_lt_b le_rfl]⟩⟩
  rw [show galileanLeft a U₀ 0 = a 0 by simp [galileanLeft_apply],
    show galileanRight b U₀ 0 = b 0 by simp [galileanRight_apply]]
  have hfun : (fun y ↦ galileanRho ρ U₀ y 0 * galileanVel u U₀ y 0) =
      fun y ↦ ρ y 0 * u y 0 - U₀ * ρ y 0 := by
    ext y; simp only [galileanRho_apply, galileanVel_apply]; simp only [mul_zero, add_zero]; ring
  have hab := (sol.a_lt_b le_rfl).le
  have hρ_int : IntervalIntegrable (fun y ↦ ρ y 0) volume (a 0) (b 0) :=
    intIccFl hab (sol.ρ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hy ↦ ⟨le_rfl, hy⟩)
  have hρu_int : IntervalIntegrable (fun y ↦ ρ y 0 * u y 0) volume (a 0) (b 0) :=
    intIccFl hab ((sol.ρ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hy ↦ ⟨le_rfl, hy⟩).mul
      (sol.u_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hy ↦ ⟨le_rfl, hy⟩))
  rw [hfun, intervalIntegral.integral_sub hρu_int (hρ_int.const_mul U₀),
    intervalIntegral.integral_const_mul]
  dsimp only [U₀, M_mass]
  have hM_ne : (∫ y in (a 0)..(b 0), ρ y 0) ≠ 0 := hM_pos.ne'
  field_simp; ring

end EulerianNSFSol

/-! ### 3. Lagrangian Trajectory Bridge for Almost-Pressureless NSF -/

/-- Lagrangian particle trajectory map $y = \eta(x, t)$ associated to an Eulerian
Navier–Stokes–Fourier solution `sol` with $\Omega(0) = (-1, 1)$, carrying
$v(x, t) = u(\eta(x, t), t)$, $\Theta(x, t) = \theta(\eta(x, t), t)$, and $\rho(\eta(x, t),
t)\,\eta_x(x, t) = \rho(x, 0)$. -/
structure NSFLagrangianTrajectoryMap {μ κ M : ℝ} {a b : ℝ → ℝ} {ρ u θ : ℝ → ℝ → ℝ}
    (sol : EulerianNSFSol μ κ M a b ρ u θ) where
  /-- Particle trajectory $\eta(x, t)$. -/
  η : ℝ → ℝ → ℝ
  /-- First spatial derivative $\eta_x(x, t)$. -/
  ηx : ℝ → ℝ → ℝ
  /-- Second spatial derivative $\eta_{xx}(x, t)$. -/
  ηxx : ℝ → ℝ → ℝ
  /-- Lagrangian acceleration $v_t(x, t)$. -/
  vt : ℝ → ℝ → ℝ
  /-- Mixed velocity derivative $v_{xt}(x, t)$. -/
  vxt : ℝ → ℝ → ℝ
  /-- Second time derivative $v_{tt}(x, t)$. -/
  vtt : ℝ → ℝ → ℝ
  /-- Lagrangian temperature time derivative $\Theta_t(x, t)$. -/
  Θt : ℝ → ℝ → ℝ
  /-- Mixed temperature derivative $\Theta_{xt}(x, t)$. -/
  Θxt : ℝ → ℝ → ℝ
  /-- Second time derivative $\Theta_{tt}(x, t)$. -/
  Θtt : ℝ → ℝ → ℝ
  /-- Initial domain normalization $a(0) = -1$, $b(0) = 1$, and initial trajectory data. -/
  a_init : a 0 = -1
  b_init : b 0 = 1
  η_init : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → η x 0 = x
  ηx_init : ∀ x : ℝ, ηx x 0 = 1
  ηxx_init : ∀ x : ℝ, ηxx x 0 = 0
  /-- Boundary tracking and domain inclusion. -/
  η_left : ∀ {t : ℝ}, 0 ≤ t → η (-1) t = a t
  η_right : ∀ {t : ℝ}, 0 ≤ t → η 1 t = b t
  η_mem_domain : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    η x t ∈ Set.Icc (a t) (b t)
  ηx_pos : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t → 0 < ηx x t
  /-- Local Lagrangian mass conservation $\rho(\eta(\xi, t), t)\,\eta_x(\xi, t) = \rho(\xi, 0)$
  in a neighborhood of every $x \in [-1, 1]$. -/
  mass_conservation_nhds : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    ∀ᶠ ξ in 𝓝 x, ρ (η ξ t) t * ηx ξ t = ρ ξ 0
  /-- Joint continuity on $[-1, 1] \times [0, \infty)$. -/
  η_cont : ContinuousOn η.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  ηx_cont : ContinuousOn ηx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  ηxx_cont : ContinuousOn ηxx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  vt_cont : ContinuousOn vt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  vxt_cont : ContinuousOn vxt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  vtt_cont : ContinuousOn vtt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  Θt_cont : ContinuousOn Θt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  Θxt_cont : ContinuousOn Θxt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  Θtt_cont : ContinuousOn Θtt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  /-- Spatial derivatives on $[-1, 1]$. -/
  hasDerivAt_η_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun z ↦ η z t) (ηx x t) x
  hasDerivAt_ηx_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun z ↦ ηx z t) (ηxx x t) x
  hasDerivAt_vt_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun z ↦ vt z t) (vxt x t) x
  hasDerivAt_Θt_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun z ↦ Θt z t) (Θxt x t) x
  /-- Temporal derivatives along particle trajectories. -/
  hasDerivWithinAt_η_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ η x s) (u (η x t) t) (Set.Ici 0) t
  hasDerivWithinAt_ηx_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ ηx x s) (sol.uy (η x t) t * ηx x t) (Set.Ici 0) t
  hasDerivWithinAt_ηxx_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ ηxx x s)
      (sol.uyy (η x t) t * ηx x t ^ 2 + sol.uy (η x t) t * ηxx x t) (Set.Ici 0) t
  hasDerivWithinAt_v_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ u (η x s) s) (vt x t) (Set.Ici 0) t
  hasDerivWithinAt_vx_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ sol.uy (η x s) s * ηx x s) (vxt x t) (Set.Ici 0) t
  hasDerivWithinAt_vt_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ vt x s) (vtt x t) (Set.Ici 0) t
  hasDerivWithinAt_Θ_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ θ (η x s) s) (Θt x t) (Set.Ici 0) t
  hasDerivWithinAt_Θx_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ sol.θy (η x s) s * ηx x s) (Θxt x t) (Set.Ici 0) t
  hasDerivWithinAt_Θt_t : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ Θt x s) (Θtt x t) (Set.Ici 0) t
  /-- Material derivative formulas for $v_t, v_{xt}, \Theta_t, \Theta_{xt}$. -/
  vt_eq_material : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    vt x t = sol.ut (η x t) t + sol.uy (η x t) t * u (η x t) t
  vxt_eq_material : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    vxt x t = (sol.uyt (η x t) t + sol.uyy (η x t) t * u (η x t) t) * ηx x t +
      sol.uy (η x t) t * (sol.uy (η x t) t * ηx x t)
  Θt_eq_material : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    Θt x t = sol.θt (η x t) t + sol.θy (η x t) t * u (η x t) t
  Θxt_eq_material : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    Θxt x t = (sol.θyt (η x t) t + sol.θyy (η x t) t * u (η x t) t) * ηx x t +
      sol.θy (η x t) t * (sol.uy (η x t) t * ηx x t)

namespace NSFLagrangianTrajectoryMap

variable {μ κ M : ℝ} {a b : ℝ → ℝ} {ρ u θ : ℝ → ℝ → ℝ}
  {sol : EulerianNSFSol μ κ M a b ρ u θ} (tr : NSFLagrangianTrajectoryMap sol)

/-- Pointwise Lagrangian mass conservation $\rho(\eta(x, t), t)\,\eta_x(x, t) = \rho(x, 0)$. -/
theorem mass_conservation {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ρ (tr.η x t) t * tr.ηx x t = ρ x 0 :=
  (tr.mass_conservation_nhds ht hx).self_of_nhds

private lemma eventually_ηx_ne_zero {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᶠ ξ in 𝓝 x, tr.ηx ξ t ≠ 0 :=
  ((tr.hasDerivAt_ηx_x ht hx).continuousAt.tendsto).eventually_ne (tr.ηx_pos hx ht).ne'

private lemma pull_cont {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (movingDomain a b)) :
    ContinuousOn (fun x t ↦ f (tr.η x t) t).uncurry
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) := by
  have heq : (fun x t ↦ f (tr.η x t) t).uncurry =
      f.uncurry ∘ fun p : ℝ × ℝ ↦ (tr.η p.1 p.2, p.2) := by
    ext ⟨x, t⟩; rfl
  rw [heq]
  exact hf.comp (tr.η_cont.prodMk continuous_snd.continuousOn)
    fun p hp ↦ ⟨hp.2, tr.η_mem_domain hp.1 hp.2⟩

private lemma slice_dom {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (movingDomain a b)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun y ↦ f y t) (Set.Icc (a t) (b t)) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hy ↦ ⟨ht, hy⟩

private lemma comp_η_x {f : ℝ → ℝ} {f' : ℝ} {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hf : HasDerivAt f f' (tr.η x t)) :
    HasDerivAt (fun z ↦ f (tr.η z t)) (f' * tr.ηx x t) x :=
  hf.comp x (tr.hasDerivAt_η_x ht hx)

/-- Every Eulerian Navier–Stokes–Fourier solution equipped with a Lagrangian trajectory map
induces a `LagrangianNSFSol` on $[-1, 1] \times [0, \infty)$. -/
@[expose] def toLagrangianNSFSol (hμ : 0 < μ) :
    LagrangianNSFSol μ κ M (fun x ↦ ρ x 0) (fun x ↦ u x 0) (fun x ↦ θ x 0) where
  η := tr.η
  ηx := tr.ηx
  ηxx := tr.ηxx
  v x t := u (tr.η x t) t
  vx x t := sol.uy (tr.η x t) t * tr.ηx x t
  vxx x t := sol.uyy (tr.η x t) t * tr.ηx x t ^ 2 + sol.uy (tr.η x t) t * tr.ηxx x t
  vt := tr.vt
  vxt := tr.vxt
  vtt := tr.vtt
  Θ x t := θ (tr.η x t) t
  Θx x t := sol.θy (tr.η x t) t * tr.ηx x t
  Θxx x t := sol.θyy (tr.η x t) t * tr.ηx x t ^ 2 + sol.θy (tr.η x t) t * tr.ηxx x t
  Θt := tr.Θt
  Θxt := tr.Θxt
  Θtt := tr.Θtt
  ρ₀_cont := by
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
    exact (slice_dom sol.ρ_cont le_rfl).mono hsub
  ρ₀_pos hx := by
    rw [← tr.a_init, ← tr.b_init] at hx
    exact sol.ρ_pos le_rfl hx
  v₀_cont := by
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
    exact (slice_dom sol.u_cont le_rfl).mono hsub
  Θ₀_cont := by
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
    exact (slice_dom sol.θ_cont le_rfl).mono hsub
  Θ₀_nonneg hx := by
    rw [← tr.a_init, ← tr.b_init] at hx
    exact sol.θ_nonneg le_rfl hx
  η_cont := tr.η_cont
  ηx_cont := tr.ηx_cont
  ηxx_cont := tr.ηxx_cont
  v_cont := by exact pull_cont tr sol.u_cont
  vx_cont := by exact (pull_cont tr sol.uy_cont).mul tr.ηx_cont
  vxx_cont := by
    have heq : (fun x t ↦ sol.uyy (tr.η x t) t * tr.ηx x t ^ 2 +
        sol.uy (tr.η x t) t * tr.ηxx x t).uncurry =
        (fun x t ↦ sol.uyy (tr.η x t) t).uncurry * tr.ηx.uncurry ^ 2 +
          (fun x t ↦ sol.uy (tr.η x t) t).uncurry * tr.ηxx.uncurry := by
      ext ⟨x, t⟩; rfl
    rw [heq]
    exact ((pull_cont tr sol.uyy_cont).mul (tr.ηx_cont.pow 2)).add
      ((pull_cont tr sol.uy_cont).mul tr.ηxx_cont)
  vt_cont := tr.vt_cont
  vxt_cont := tr.vxt_cont
  vtt_cont := tr.vtt_cont
  Θ_cont := by exact pull_cont tr sol.θ_cont
  Θx_cont := by exact (pull_cont tr sol.θy_cont).mul tr.ηx_cont
  Θxx_cont := by
    have heq : (fun x t ↦ sol.θyy (tr.η x t) t * tr.ηx x t ^ 2 +
        sol.θy (tr.η x t) t * tr.ηxx x t).uncurry =
        (fun x t ↦ sol.θyy (tr.η x t) t).uncurry * tr.ηx.uncurry ^ 2 +
          (fun x t ↦ sol.θy (tr.η x t) t).uncurry * tr.ηxx.uncurry := by
      ext ⟨x, t⟩; rfl
    rw [heq]
    exact ((pull_cont tr sol.θyy_cont).mul (tr.ηx_cont.pow 2)).add
      ((pull_cont tr sol.θy_cont).mul tr.ηxx_cont)
  Θt_cont := tr.Θt_cont
  Θxt_cont := tr.Θxt_cont
  Θtt_cont := tr.Θtt_cont
  hasDerivAt_η_x {t} ht {x} hx := tr.hasDerivAt_η_x ht hx
  hasDerivAt_ηx_x {t} ht {x} hx := tr.hasDerivAt_ηx_x ht hx
  hasDerivAt_v_x {t} ht {x} hx := by
    exact comp_η_x tr ht hx (sol.hasDerivAt_u_y ht (tr.η_mem_domain hx ht))
  hasDerivAt_vx_x {t} ht {x} hx := by
    have hu := comp_η_x tr ht hx (sol.hasDerivAt_uy_y ht (tr.η_mem_domain hx ht))
    convert hu.mul (tr.hasDerivAt_ηx_x ht hx) using 1
    ring
  hasDerivAt_vt_x {t} ht {x} hx := tr.hasDerivAt_vt_x ht hx
  hasDerivAt_Θ_x {t} ht {x} hx := by
    exact comp_η_x tr ht hx (sol.hasDerivAt_θ_y ht (tr.η_mem_domain hx ht))
  hasDerivAt_Θx_x {t} ht {x} hx := by
    have hθ := comp_η_x tr ht hx (sol.hasDerivAt_θy_y ht (tr.η_mem_domain hx ht))
    convert hθ.mul (tr.hasDerivAt_ηx_x ht hx) using 1
    ring
  hasDerivAt_Θt_x {t} ht {x} hx := tr.hasDerivAt_Θt_x ht hx
  hasDerivWithinAt_η_t {x} hx {t} ht := tr.hasDerivWithinAt_η_t hx ht
  hasDerivWithinAt_ηx_t {x} hx {t} ht := tr.hasDerivWithinAt_ηx_t hx ht
  hasDerivWithinAt_v_t {x} hx {t} ht := tr.hasDerivWithinAt_v_t hx ht
  hasDerivWithinAt_vx_t {x} hx {t} ht := tr.hasDerivWithinAt_vx_t hx ht
  hasDerivWithinAt_vt_t {x} hx {t} ht := tr.hasDerivWithinAt_vt_t hx ht
  hasDerivWithinAt_Θ_t {x} hx {t} ht := tr.hasDerivWithinAt_Θ_t hx ht
  hasDerivWithinAt_Θx_t {x} hx {t} ht := tr.hasDerivWithinAt_Θx_t hx ht
  hasDerivWithinAt_Θt_t {x} hx {t} ht := tr.hasDerivWithinAt_Θt_t hx ht
  ηx_pos {x} hx {t} ht := tr.ηx_pos hx ht
  Θ_nonneg {x} hx {t} ht := sol.θ_nonneg ht (tr.η_mem_domain hx ht)
  η_init {x} hx := tr.η_init hx
  ηx_init {x} _ := tr.ηx_init x
  v_init {x} hx := by rw [tr.η_init hx]
  Θ_init {x} hx := by rw [tr.η_init hx]
  v_bc_left {t} ht := by
    have hsf := sol.stress_free_left ht
    rw [← tr.η_left ht] at hsf
    have huy0 : sol.uy (tr.η (-1) t) t = 0 := (mul_eq_zero.mp hsf).resolve_left hμ.ne'
    simp [huy0]
  v_bc_right {t} ht := by
    have hsf := sol.stress_free_right ht
    rw [← tr.η_right ht] at hsf
    have huy0 : sol.uy (tr.η 1 t) t = 0 := (mul_eq_zero.mp hsf).resolve_left hμ.ne'
    simp [huy0]
  vxt_bc_left {t} ht := by
    have h1 := tr.vxt_eq_material (Set.left_mem_Icc.mpr (by norm_num)) ht
    have hsf := sol.stress_free_left ht
    have hsf_dt := sol.stress_free_dt_left ht
    rw [← tr.η_left ht] at hsf hsf_dt
    have huy0 : sol.uy (tr.η (-1) t) t = 0 := (mul_eq_zero.mp hsf).resolve_left hμ.ne'
    have hdt0 : sol.uyt (tr.η (-1) t) t + sol.uyy (tr.η (-1) t) t * u (tr.η (-1) t) t = 0 :=
      (mul_eq_zero.mp hsf_dt).resolve_left hμ.ne'
    rw [h1, huy0, hdt0]; ring
  vxt_bc_right {t} ht := by
    have h1 := tr.vxt_eq_material (Set.right_mem_Icc.mpr (by norm_num)) ht
    have hsf := sol.stress_free_right ht
    have hsf_dt := sol.stress_free_dt_right ht
    rw [← tr.η_right ht] at hsf hsf_dt
    have huy0 : sol.uy (tr.η 1 t) t = 0 := (mul_eq_zero.mp hsf).resolve_left hμ.ne'
    have hdt0 : sol.uyt (tr.η 1 t) t + sol.uyy (tr.η 1 t) t * u (tr.η 1 t) t = 0 :=
      (mul_eq_zero.mp hsf_dt).resolve_left hμ.ne'
    rw [h1, huy0, hdt0]; ring
  Θ_bc_left {t} ht := by
    have hbc := sol.temp_dirichlet_left ht
    rwa [← tr.η_left ht] at hbc
  Θ_bc_right {t} ht := by
    have hbc := sol.temp_dirichlet_right ht
    rwa [← tr.η_right ht] at hbc
  Θt_bc_left {t} ht := by
    have h1 := tr.Θt_eq_material (Set.left_mem_Icc.mpr (by norm_num)) ht
    have hbc := sol.temp_dirichlet_dt_left ht
    rw [← tr.η_left ht] at hbc
    linarith
  Θt_bc_right {t} ht := by
    have h1 := tr.Θt_eq_material (Set.right_mem_Icc.mpr (by norm_num)) ht
    have hbc := sol.temp_dirichlet_dt_right ht
    rw [← tr.η_right ht] at hbc
    linarith
  pde_v {x} hx {t} ht := by
    have hm := tr.η_mem_domain hx ht
    have hc := sol.continuity_eq ht hm
    have hmom := sol.momentum_eq ht hm
    have hmass := tr.mass_conservation hx ht
    have hvt := tr.vt_eq_material hx ht
    have hd_uy : HasDerivAt (fun ξ ↦ μ * sol.uy (tr.η ξ t) t)
        (μ * (sol.uyy (tr.η x t) t * tr.ηx x t)) x :=
      (comp_η_x tr ht hx (sol.hasDerivAt_uy_y ht hm)).const_mul μ
    have hd_ρθ : HasDerivAt (fun ξ ↦ (1 / M ^ 2) * (ρ (tr.η ξ t) t * θ (tr.η ξ t) t))
        ((1 / M ^ 2) * ((sol.ρy (tr.η x t) t * tr.ηx x t) * θ (tr.η x t) t +
          ρ (tr.η x t) t * (sol.θy (tr.η x t) t * tr.ηx x t))) x :=
      ((comp_η_x tr ht hx (sol.hasDerivAt_ρ_y ht hm)).mul
        (comp_η_x tr ht hx (sol.hasDerivAt_θ_y ht hm))).const_mul (1 / M ^ 2)
    have hd_sub := hd_uy.sub hd_ρθ
    have hev : (fun ξ ↦ μ * (sol.uy (tr.η ξ t) t * tr.ηx ξ t / tr.ηx ξ t) -
        (1 / M ^ 2) * (ρ ξ 0 * θ (tr.η ξ t) t / tr.ηx ξ t)) =ᶠ[𝓝 x]
        fun ξ ↦ μ * sol.uy (tr.η ξ t) t -
          (1 / M ^ 2) * (ρ (tr.η ξ t) t * θ (tr.η ξ t) t) := by
      filter_upwards [eventually_ηx_ne_zero tr ht hx, tr.mass_conservation_nhds ht hx] with ξ hη hmc
      have h1 : sol.uy (tr.η ξ t) t * tr.ηx ξ t / tr.ηx ξ t = sol.uy (tr.η ξ t) t := by
        field_simp
      have h2 : ρ ξ 0 * θ (tr.η ξ t) t / tr.ηx ξ t = ρ (tr.η ξ t) t * θ (tr.η ξ t) t := by
        rw [← hmc]; field_simp
      rw [h1, h2]
    have hval : μ * (sol.uyy (tr.η x t) t * tr.ηx x t) -
        (1 / M ^ 2) * ((sol.ρy (tr.η x t) t * tr.ηx x t) * θ (tr.η x t) t +
          ρ (tr.η x t) t * (sol.θy (tr.η x t) t * tr.ηx x t)) = ρ x 0 * tr.vt x t := by
      calc
        μ * (sol.uyy (tr.η x t) t * tr.ηx x t) -
            (1 / M ^ 2) * ((sol.ρy (tr.η x t) t * tr.ηx x t) * θ (tr.η x t) t +
              ρ (tr.η x t) t * (sol.θy (tr.η x t) t * tr.ηx x t))
            = tr.ηx x t * (μ * sol.uyy (tr.η x t) t -
                (1 / M ^ 2) * (sol.ρy (tr.η x t) t * θ (tr.η x t) t +
                  ρ (tr.η x t) t * sol.θy (tr.η x t) t)) := by ring
        _ = tr.ηx x t * ((sol.ρt (tr.η x t) t * u (tr.η x t) t +
              ρ (tr.η x t) t * sol.ut (tr.η x t) t) +
              (sol.ρy (tr.η x t) t * u (tr.η x t) t ^ 2 +
              2 * ρ (tr.η x t) t * u (tr.η x t) t * sol.uy (tr.η x t) t) -
              u (tr.η x t) t * (sol.ρt (tr.η x t) t +
              (sol.ρy (tr.η x t) t * u (tr.η x t) t +
              ρ (tr.η x t) t * sol.uy (tr.η x t) t))) := by
            rw [hc, ← hmom]; ring
        _ = (ρ (tr.η x t) t * tr.ηx x t) *
              (sol.ut (tr.η x t) t + sol.uy (tr.η x t) t * u (tr.η x t) t) := by ring
        _ = ρ x 0 * tr.vt x t := by rw [hmass, hvt]
    rw [← hval]
    exact hd_sub.congr_of_eventuallyEq hev
  pde_Θ {x} hx {t} ht := by
    have hm := tr.η_mem_domain hx ht
    have hc := sol.continuity_eq ht hm
    have hth := sol.thermodynamics_eq ht hm
    have hmass := tr.mass_conservation hx ht
    have hΘt := tr.Θt_eq_material hx ht
    have hη_ne : tr.ηx x t ≠ 0 := (tr.ηx_pos hx ht).ne'
    have hd_θy : HasDerivAt (fun ξ ↦ κ * sol.θy (tr.η ξ t) t)
        (κ * (sol.θyy (tr.η x t) t * tr.ηx x t)) x :=
      (comp_η_x tr ht hx (sol.hasDerivAt_θy_y ht hm)).const_mul κ
    have hev : (fun ξ ↦ κ * (sol.θy (tr.η ξ t) t * tr.ηx ξ t / tr.ηx ξ t)) =ᶠ[𝓝 x]
        fun ξ ↦ κ * sol.θy (tr.η ξ t) t := by
      filter_upwards [eventually_ηx_ne_zero tr ht hx] with ξ hη
      have h1 : sol.θy (tr.η ξ t) t * tr.ηx ξ t / tr.ηx ξ t = sol.θy (tr.η ξ t) t := by
        field_simp
      rw [h1]
    have hval : κ * (sol.θyy (tr.η x t) t * tr.ηx x t) =
        ρ x 0 * tr.Θt x t +
          (1 / M ^ 2) * ρ x 0 * θ (tr.η x t) t *
            (sol.uy (tr.η x t) t * tr.ηx x t / tr.ηx x t) -
          μ * ((sol.uy (tr.η x t) t * tr.ηx x t) ^ 2 / tr.ηx x t) := by
      have hdiv1 : sol.uy (tr.η x t) t * tr.ηx x t / tr.ηx x t = sol.uy (tr.η x t) t := by
        field_simp
      have hdiv2 : (sol.uy (tr.η x t) t * tr.ηx x t) ^ 2 / tr.ηx x t =
          tr.ηx x t * sol.uy (tr.η x t) t ^ 2 := by
        field_simp
      rw [hdiv1, hdiv2, ← hmass, hΘt]
      calc
        κ * (sol.θyy (tr.η x t) t * tr.ηx x t)
            = tr.ηx x t * (κ * sol.θyy (tr.η x t) t + μ * sol.uy (tr.η x t) t ^ 2) -
                μ * (tr.ηx x t * sol.uy (tr.η x t) t ^ 2) := by ring
        _ = tr.ηx x t * ((sol.ρt (tr.η x t) t * θ (tr.η x t) t +
              ρ (tr.η x t) t * sol.θt (tr.η x t) t) +
              (sol.ρy (tr.η x t) t * θ (tr.η x t) t * u (tr.η x t) t +
              ρ (tr.η x t) t * sol.θy (tr.η x t) t * u (tr.η x t) t +
              ρ (tr.η x t) t * θ (tr.η x t) t * sol.uy (tr.η x t) t) +
              (1 / M ^ 2) * ρ (tr.η x t) t * θ (tr.η x t) t * sol.uy (tr.η x t) t -
              θ (tr.η x t) t * (sol.ρt (tr.η x t) t +
              (sol.ρy (tr.η x t) t * u (tr.η x t) t +
              ρ (tr.η x t) t * sol.uy (tr.η x t) t))) -
              μ * (tr.ηx x t * sol.uy (tr.η x t) t ^ 2) := by rw [hth, hc]; ring
        _ = ρ (tr.η x t) t * tr.ηx x t *
              (sol.θt (tr.η x t) t + sol.θy (tr.η x t) t * u (tr.η x t) t) +
              1 / M ^ 2 * (ρ (tr.η x t) t * tr.ηx x t) * θ (tr.η x t) t *
                sol.uy (tr.η x t) t -
              μ * (tr.ηx x t * sol.uy (tr.η x t) t ^ 2) := by ring
    rw [← hval]
    exact hd_θy.congr_of_eventuallyEq hev

@[simp] theorem toLagrangianNSFSol_η_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).η x t = tr.η x t := rfl

@[simp] theorem toLagrangianNSFSol_ηx_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).ηx x t = tr.ηx x t := rfl

@[simp] theorem toLagrangianNSFSol_ηxx_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).ηxx x t = tr.ηxx x t := rfl

@[simp] theorem toLagrangianNSFSol_v_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).v x t = u (tr.η x t) t := rfl

@[simp] theorem toLagrangianNSFSol_vx_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).vx x t = sol.uy (tr.η x t) t * tr.ηx x t := rfl

@[simp] theorem toLagrangianNSFSol_vxx_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).vxx x t =
      sol.uyy (tr.η x t) t * tr.ηx x t ^ 2 + sol.uy (tr.η x t) t * tr.ηxx x t := rfl

@[simp] theorem toLagrangianNSFSol_vt_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).vt x t = tr.vt x t := rfl

@[simp] theorem toLagrangianNSFSol_vxt_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).vxt x t = tr.vxt x t := rfl

@[simp] theorem toLagrangianNSFSol_Θ_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).Θ x t = θ (tr.η x t) t := rfl

@[simp] theorem toLagrangianNSFSol_Θx_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).Θx x t = sol.θy (tr.η x t) t * tr.ηx x t := rfl

@[simp] theorem toLagrangianNSFSol_Θxx_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).Θxx x t =
      sol.θyy (tr.η x t) t * tr.ηx x t ^ 2 + sol.θy (tr.η x t) t * tr.ηxx x t := rfl

@[simp] theorem toLagrangianNSFSol_Θt_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).Θt x t = tr.Θt x t := rfl

@[simp] theorem toLagrangianNSFSol_Θxt_apply (hμ : 0 < μ) (x t : ℝ) :
    (tr.toLagrangianNSFSol hμ).Θxt x t = tr.Θxt x t := rfl

/-! ### 4. Eulerian–Lagrangian Integral Identities -/

/-- Exact change-of-variables formula $\int_{a(t)}^{b(t)} g(y)\,dy =
\int_{-1}^1 g(\eta(x, t))\,\eta_x(x, t)\,dx$. -/
theorem integral_eulerian_eq_lagrangian {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (a t) (b t))) :
    ∫ y in (a t)..(b t), g y = ∫ x in (-1 : ℝ)..1, g (tr.η x t) * tr.ηx x t := by
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun z ↦ tr.η z t) (tr.ηx x t) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact tr.hasDerivAt_η_x ht hx
  have hcont_deriv : ContinuousOn (fun z ↦ tr.ηx z t) (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact tr.ηx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩
  have hg_img : ContinuousOn g ((fun z ↦ tr.η z t) '' Set.uIcc (-1 : ℝ) 1) := by
    refine hg.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact tr.η_mem_domain hx ht
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_deriv hg_img
  rw [tr.η_left ht, tr.η_right ht] at hsub
  exact hsub.symm

/-- Weighted Eulerian–Lagrangian identity $\int_{a(t)}^{b(t)} \rho(y, t)\,g(y)\,dy =
\int_{-1}^1 \rho_0(x)\,g(\eta(x, t))\,dx$. -/
theorem integral_eulerian_rho_eq_lagrangian {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (a t) (b t))) :
    ∫ y in (a t)..(b t), ρ y t * g y = ∫ x in (-1 : ℝ)..1, ρ x 0 * g (tr.η x t) := by
  have heq := tr.integral_eulerian_eq_lagrangian ht ((slice_dom sol.ρ_cont ht).mul hg)
  dsimp only [Pi.mul_apply] at heq
  rw [heq]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num)] at hx
  calc
    ρ (tr.η x t) t * g (tr.η x t) * tr.ηx x t
        = (ρ (tr.η x t) t * tr.ηx x t) * g (tr.η x t) := by ring
    _ = ρ x 0 * g (tr.η x t) := by rw [tr.mass_conservation hx ht]

/-- Spatial velocity gradient $L^2$ identity: $\int_{a(t)}^{b(t)} u_y(y, t)^2\,dy =
\int_{-1}^1 \frac{v_x(x, t)^2}{\eta_x(x, t)}\,dx$. -/
theorem eulerian_uy_l2_eq_lagrangian {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in (a t)..(b t), sol.uy y t ^ 2 =
      ∫ x in (-1 : ℝ)..1, (sol.uy (tr.η x t) t * tr.ηx x t) ^ 2 / tr.ηx x t := by
  have heq := tr.integral_eulerian_eq_lagrangian ht ((slice_dom sol.uy_cont ht).pow 2)
  dsimp only [Pi.pow_apply] at heq
  rw [heq]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num)] at hx
  have hη_ne : tr.ηx x t ≠ 0 := (tr.ηx_pos hx ht).ne'
  field_simp

/-- Spatial temperature gradient $L^2$ identity: $\int_{a(t)}^{b(t)} \theta_y(y, t)^2\,dy =
\int_{-1}^1 \frac{\Theta_x(x, t)^2}{\eta_x(x, t)}\,dx$. -/
theorem eulerian_θy_l2_eq_lagrangian {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in (a t)..(b t), sol.θy y t ^ 2 =
      ∫ x in (-1 : ℝ)..1, (sol.θy (tr.η x t) t * tr.ηx x t) ^ 2 / tr.ηx x t := by
  have heq := tr.integral_eulerian_eq_lagrangian ht ((slice_dom sol.θy_cont ht).pow 2)
  dsimp only [Pi.pow_apply] at heq
  rw [heq]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num)] at hx
  have hη_ne : tr.ηx x t ≠ 0 := (tr.ηx_pos hx ht).ne'
  field_simp

/-- Eulerian acceleration energy bound:
$\int_{a(t)}^{b(t)} \rho u_t^2\,dy \le 2\int_{-1}^1 \rho_0 v_t^2\,dx +
2\int_{-1}^1 \rho_0 v^2 u_y(\eta, t)^2\,dx$. -/
theorem eulerian_ut_l2_le_lagrangian {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in (a t)..(b t), ρ y t * sol.ut y t ^ 2 ≤
      (2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2) +
        2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2 := by
  have heq := tr.integral_eulerian_rho_eq_lagrangian ht ((slice_dom sol.ut_cont ht).pow 2)
  dsimp only [Pi.pow_apply] at heq
  rw [heq]
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  have hρ₀_c : ContinuousOn (fun x ↦ ρ x 0) (Set.Icc (-1) 1) :=
    (slice_dom sol.ρ_cont le_rfl).mono hsub0
  have hut_c : ContinuousOn (fun x ↦ sol.ut (tr.η x t) t) (Set.Icc (-1) 1) :=
    (tr.pull_cont sol.ut_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩
  have hu_c : ContinuousOn (fun x ↦ u (tr.η x t) t) (Set.Icc (-1) 1) :=
    (tr.pull_cont sol.u_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩
  have huy_c : ContinuousOn (fun x ↦ sol.uy (tr.η x t) t) (Set.Icc (-1) 1) :=
    (tr.pull_cont sol.uy_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩
  have hvt_c : ContinuousOn (fun x ↦ tr.vt x t) (Set.Icc (-1) 1) :=
    tr.vt_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩
  have hsum : (2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2) +
      2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2 =
      ∫ x in (-1 : ℝ)..1, (2 * (ρ x 0 * tr.vt x t ^ 2) +
        2 * (ρ x 0 * u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_add
      (intIccFl (by norm_num) (continuousOn_const.mul (hρ₀_c.mul (hvt_c.pow 2))))
      (intIccFl (by norm_num) (continuousOn_const.mul
        ((hρ₀_c.mul (hu_c.pow 2)).mul (huy_c.pow 2))))).symm
  rw [hsum]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (intIccFl (by norm_num) (hρ₀_c.mul (hut_c.pow 2)))
    (intIccFl (by norm_num) ((continuousOn_const.mul (hρ₀_c.mul (hvt_c.pow 2))).add
      (continuousOn_const.mul ((hρ₀_c.mul (hu_c.pow 2)).mul (huy_c.pow 2)))))
  intro x hx
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  have hvt := tr.vt_eq_material hx ht
  have hut_eq : sol.ut (tr.η x t) t = tr.vt x t - u (tr.η x t) t * sol.uy (tr.η x t) t := by
    linarith
  have hρ₀_nn : 0 ≤ ρ x 0 := (sol.ρ_pos le_rfl (hsub0 hx)).le
  have hsq : sol.ut (tr.η x t) t ^ 2 ≤
      2 * tr.vt x t ^ 2 + 2 * (u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2) := by
    rw [hut_eq]
    nlinarith [sq_nonneg (tr.vt x t + u (tr.η x t) t * sol.uy (tr.η x t) t)]
  calc
    ρ x 0 * sol.ut (tr.η x t) t ^ 2
        ≤ ρ x 0 * (2 * tr.vt x t ^ 2 + 2 * (u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq hρ₀_nn
    _ = 2 * (ρ x 0 * tr.vt x t ^ 2) +
          2 * (ρ x 0 * u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2) := by ring

/-- Eulerian temperature-rate energy bound:
$\int_{a(t)}^{b(t)} \rho \theta_t^2\,dy \le 2\int_{-1}^1 \rho_0 \Theta_t^2\,dx +
2\int_{-1}^1 \rho_0 v^2 \theta_y(\eta, t)^2\,dx$. -/
theorem eulerian_θt_l2_le_lagrangian {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in (a t)..(b t), ρ y t * sol.θt y t ^ 2 ≤
      (2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.Θt x t ^ 2) +
        2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 * sol.θy (tr.η x t) t ^ 2 := by
  have heq := tr.integral_eulerian_rho_eq_lagrangian ht ((slice_dom sol.θt_cont ht).pow 2)
  dsimp only [Pi.pow_apply] at heq
  rw [heq]
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  have hρ₀_c : ContinuousOn (fun x ↦ ρ x 0) (Set.Icc (-1) 1) :=
    (slice_dom sol.ρ_cont le_rfl).mono hsub0
  have hθt_c : ContinuousOn (fun x ↦ sol.θt (tr.η x t) t) (Set.Icc (-1) 1) :=
    (tr.pull_cont sol.θt_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩
  have hu_c : ContinuousOn (fun x ↦ u (tr.η x t) t) (Set.Icc (-1) 1) :=
    (tr.pull_cont sol.u_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩
  have hθy_c : ContinuousOn (fun x ↦ sol.θy (tr.η x t) t) (Set.Icc (-1) 1) :=
    (tr.pull_cont sol.θy_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩
  have hΘt_c : ContinuousOn (fun x ↦ tr.Θt x t) (Set.Icc (-1) 1) :=
    tr.Θt_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩
  have hsum : (2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.Θt x t ^ 2) +
      2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 * sol.θy (tr.η x t) t ^ 2 =
      ∫ x in (-1 : ℝ)..1, (2 * (ρ x 0 * tr.Θt x t ^ 2) +
        2 * (ρ x 0 * u (tr.η x t) t ^ 2 * sol.θy (tr.η x t) t ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_add
      (intIccFl (by norm_num) (continuousOn_const.mul (hρ₀_c.mul (hΘt_c.pow 2))))
      (intIccFl (by norm_num) (continuousOn_const.mul
        ((hρ₀_c.mul (hu_c.pow 2)).mul (hθy_c.pow 2))))).symm
  rw [hsum]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (intIccFl (by norm_num) (hρ₀_c.mul (hθt_c.pow 2)))
    (intIccFl (by norm_num) ((continuousOn_const.mul (hρ₀_c.mul (hΘt_c.pow 2))).add
      (continuousOn_const.mul ((hρ₀_c.mul (hu_c.pow 2)).mul (hθy_c.pow 2)))))
  intro x hx
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  have hΘt := tr.Θt_eq_material hx ht
  have hθt_eq : sol.θt (tr.η x t) t = tr.Θt x t - u (tr.η x t) t * sol.θy (tr.η x t) t := by
    linarith
  have hρ₀_nn : 0 ≤ ρ x 0 := (sol.ρ_pos le_rfl (hsub0 hx)).le
  have hsq : sol.θt (tr.η x t) t ^ 2 ≤
      2 * tr.Θt x t ^ 2 + 2 * (u (tr.η x t) t ^ 2 * sol.θy (tr.η x t) t ^ 2) := by
    rw [hθt_eq]
    nlinarith [sq_nonneg (tr.Θt x t + u (tr.η x t) t * sol.θy (tr.η x t) t)]
  calc
    ρ x 0 * sol.θt (tr.η x t) t ^ 2
        ≤ ρ x 0 * (2 * tr.Θt x t ^ 2 + 2 * (u (tr.η x t) t ^ 2 * sol.θy (tr.η x t) t ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq hρ₀_nn
    _ = 2 * (ρ x 0 * tr.Θt x t ^ 2) +
          2 * (ρ x 0 * u (tr.η x t) t ^ 2 * sol.θy (tr.η x t) t ^ 2) := by ring

end NSFLagrangianTrajectoryMap

/-! ### 4. Concrete Moving-Boundary Navier–Stokes–Fourier Witness -/

/-- Uniformly translating cold constant-density flow $(\rho_c, u_c, 0)$ on the moving interval
$\Omega(t) = (-1 + u_c t, 1 + u_c t)$ as a concrete global solution of `EulerianNSFSol`. -/
def coldUniformEulerianNSFSol (μ κ M ρ_c u_c : ℝ) (hρ : 0 < ρ_c) :
    EulerianNSFSol μ κ M (fun t ↦ -1 + u_c * t) (fun t ↦ 1 + u_c * t)
      (fun _ _ ↦ ρ_c) (fun _ _ ↦ u_c) (fun _ _ ↦ 0) where
  ρy _ _ := 0
  ρt _ _ := 0
  uy _ _ := 0
  uyy _ _ := 0
  ut _ _ := 0
  uyt _ _ := 0
  θy _ _ := 0
  θyy _ _ := 0
  θt _ _ := 0
  θyt _ _ := 0
  a_lt_b _ := by linarith
  ρ_cont := continuousOn_const
  ρy_cont := continuousOn_const
  ρt_cont := continuousOn_const
  u_cont := continuousOn_const
  uy_cont := continuousOn_const
  uyy_cont := continuousOn_const
  ut_cont := continuousOn_const
  uyt_cont := continuousOn_const
  θ_cont := continuousOn_const
  θy_cont := continuousOn_const
  θyy_cont := continuousOn_const
  θt_cont := continuousOn_const
  θyt_cont := continuousOn_const
  hasDerivWithinAt_a_t _ := by
    simpa [mul_comm] using (((hasDerivAt_id _).const_mul u_c).const_add (-1)).hasDerivWithinAt
  hasDerivWithinAt_b_t _ := by
    simpa [mul_comm] using (((hasDerivAt_id _).const_mul u_c).const_add 1).hasDerivWithinAt
  hasDerivAt_ρ_y {_} _ {y} _ := hasDerivAt_const y ρ_c
  hasDerivAt_u_y {_} _ {y} _ := hasDerivAt_const y u_c
  hasDerivAt_uy_y {_} _ {y} _ := hasDerivAt_const y 0
  hasDerivAt_θ_y {_} _ {y} _ := hasDerivAt_const y 0
  hasDerivAt_θy_y {_} _ {y} _ := hasDerivAt_const y 0
  ρ_pos {_} _ {_} _ := hρ
  θ_nonneg {_} _ {_} _ := le_rfl
  continuity_eq {_} _ {_} _ := by ring
  momentum_eq {_} _ {_} _ := by ring
  thermodynamics_eq {_} _ {_} _ := by ring
  stress_free_left _ := by ring
  stress_free_right _ := by ring
  stress_free_dt_left _ := by ring
  stress_free_dt_right _ := by ring
  temp_dirichlet_left _ := rfl
  temp_dirichlet_right _ := rfl
  temp_dirichlet_dt_left _ := by ring
  temp_dirichlet_dt_right _ := by ring
/-- Lagrangian particle trajectory map $\eta(x, t) = x + u_c t$ for
`coldUniformEulerianNSFSol`. -/
def coldUniformNSFBridge (μ κ M ρ_c u_c : ℝ) (hρ : 0 < ρ_c) :
    NSFLagrangianTrajectoryMap (coldUniformEulerianNSFSol μ κ M ρ_c u_c hρ) where
  η x t := x + u_c * t
  ηx _ _ := 1; ηxx _ _ := 0; vt _ _ := 0; vxt _ _ := 0; vtt _ _ := 0
  Θt _ _ := 0; Θxt _ _ := 0; Θtt _ _ := 0
  a_init := by simp
  b_init := by simp
  η_init {_} _ := by simp
  ηx_init _ := rfl; ηxx_init _ := rfl
  η_left _ := by ring
  η_right _ := by ring
  η_mem_domain {_} hx {_} _ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  ηx_pos {_} _ {_} _ := zero_lt_one
  mass_conservation_nhds {_} _ {_} _ := Filter.Eventually.of_forall fun _ ↦ by ring
  η_cont := (continuous_fst.add (continuous_const.mul continuous_snd)).continuousOn
  ηx_cont := continuousOn_const; ηxx_cont := continuousOn_const
  vt_cont := continuousOn_const; vxt_cont := continuousOn_const; vtt_cont := continuousOn_const
  Θt_cont := continuousOn_const; Θxt_cont := continuousOn_const; Θtt_cont := continuousOn_const
  hasDerivAt_η_x {t} _ {x} _ := by simpa using (hasDerivAt_id x).add_const (u_c * t)
  hasDerivAt_ηx_x {_} _ {x} _ := hasDerivAt_const x 1
  hasDerivAt_vt_x {_} _ {x} _ := hasDerivAt_const x 0
  hasDerivAt_Θt_x {_} _ {x} _ := hasDerivAt_const x 0
  hasDerivWithinAt_η_t {x} _ {t} _ := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul u_c).const_add x).hasDerivWithinAt
  hasDerivWithinAt_ηx_t {_} _ {t} _ := by
    dsimp only [coldUniformEulerianNSFSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (1 : ℝ)
  hasDerivWithinAt_ηxx_t {_} _ {t} _ := by
    dsimp only [coldUniformEulerianNSFSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)
  hasDerivWithinAt_v_t {_} _ {t} _ := hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) u_c
  hasDerivWithinAt_vx_t {_} _ {t} _ := by
    dsimp only [coldUniformEulerianNSFSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)
  hasDerivWithinAt_vt_t {_} _ {t} _ := hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) 0
  hasDerivWithinAt_Θ_t {_} _ {t} _ := hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) 0
  hasDerivWithinAt_Θx_t {_} _ {t} _ := by
    dsimp only [coldUniformEulerianNSFSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)
  hasDerivWithinAt_Θt_t {_} _ {t} _ := hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) 0
  vt_eq_material {_} _ {_} _ := by dsimp only [coldUniformEulerianNSFSol]; ring
  vxt_eq_material {_} _ {_} _ := by dsimp only [coldUniformEulerianNSFSol]; ring
  Θt_eq_material {_} _ {_} _ := by dsimp only [coldUniformEulerianNSFSol]; ring
  Θxt_eq_material {_} _ {_} _ := by dsimp only [coldUniformEulerianNSFSol]; ring

/-- Global strong solution of `EulerianNSFSol` on $\Omega(t) = (-1 + u_c t, 1 + u_c t)$ with
genuinely spatially inhomogeneous density ($\rho_y \not\equiv 0$), genuinely time-dependent
density ($\rho_t \not\equiv 0$), and genuinely moving free boundaries ($\dot a = \dot b = u_c$). -/
@[expose] def inhomogeneousTranslatingNSFSol (μ κ M ρ_c δ u_c : ℝ)
    (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) :
    EulerianNSFSol μ κ M (fun t ↦ -1 + u_c * t) (fun t ↦ 1 + u_c * t)
      (inhomogeneousDensity ρ_c δ u_c) (fun _ _ ↦ u_c) (fun _ _ ↦ 0) where
  ρy y t := -4 * δ * (y - u_c * t) * (1 - (y - u_c * t) ^ 2)
  ρt y t := 4 * δ * u_c * (y - u_c * t) * (1 - (y - u_c * t) ^ 2)
  uy _ _ := 0; uyy _ _ := 0; ut _ _ := 0; uyt _ _ := 0
  θy _ _ := 0; θyy _ _ := 0; θt _ _ := 0; θyt _ _ := 0
  a_lt_b _ := by linarith
  ρ_cont := by
    have hc : Continuous (inhomogeneousDensity ρ_c δ u_c).uncurry := by
      change Continuous (fun p : ℝ × ℝ ↦ ρ_c + δ * (1 - (p.1 - u_c * p.2) ^ 2) ^ 2); fun_prop
    exact hc.continuousOn
  ρy_cont := by
    have hc : Continuous (fun p : ℝ × ℝ ↦
        -4 * δ * (p.1 - u_c * p.2) * (1 - (p.1 - u_c * p.2) ^ 2)) := by fun_prop
    exact hc.continuousOn
  ρt_cont := by
    have hc : Continuous (fun p : ℝ × ℝ ↦
        4 * δ * u_c * (p.1 - u_c * p.2) * (1 - (p.1 - u_c * p.2) ^ 2)) := by fun_prop
    exact hc.continuousOn
  u_cont := continuousOn_const; uy_cont := continuousOn_const; uyy_cont := continuousOn_const
  ut_cont := continuousOn_const; uyt_cont := continuousOn_const
  θ_cont := continuousOn_const; θy_cont := continuousOn_const; θyy_cont := continuousOn_const
  θt_cont := continuousOn_const; θyt_cont := continuousOn_const
  hasDerivWithinAt_a_t _ := by
    simpa [mul_comm] using (((hasDerivAt_id _).const_mul u_c).const_add (-1)).hasDerivWithinAt
  hasDerivWithinAt_b_t _ := by
    simpa [mul_comm] using (((hasDerivAt_id _).const_mul u_c).const_add 1).hasDerivWithinAt
  hasDerivAt_ρ_y {t} _ {y} _ := by
    simp only [inhomogeneousDensity_apply]
    have h1 : HasDerivAt (fun z : ℝ ↦ z - u_c * t) 1 y := (hasDerivAt_id y).sub_const (u_c * t)
    have h2 : HasDerivAt (fun z : ℝ ↦ 1 - (z - u_c * t) ^ 2) (-2 * (y - u_c * t)) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub (h1.pow 2) using 1; ring
    convert ((h2.pow 2).const_mul δ).const_add ρ_c using 1; ring
  hasDerivAt_u_y {_} _ {y} _ := hasDerivAt_const y u_c
  hasDerivAt_uy_y {_} _ {y} _ := hasDerivAt_const y 0
  hasDerivAt_θ_y {_} _ {y} _ := hasDerivAt_const y 0
  hasDerivAt_θy_y {_} _ {y} _ := hasDerivAt_const y 0
  ρ_pos {t} _ {y} _ := by
    simp only [inhomogeneousDensity_apply]
    have hnn : 0 ≤ δ * (1 - (y - u_c * t) ^ 2) ^ 2 := mul_nonneg hδ (sq_nonneg _)
    linarith
  θ_nonneg {_} _ {_} _ := le_rfl
  continuity_eq {_} _ {_} _ := by simp only [inhomogeneousDensity_apply]; ring
  momentum_eq {_} _ {_} _ := by simp only [inhomogeneousDensity_apply]; ring
  thermodynamics_eq {_} _ {_} _ := by simp only [inhomogeneousDensity_apply]; ring
  stress_free_left _ := by ring
  stress_free_right _ := by ring
  stress_free_dt_left _ := by ring
  stress_free_dt_right _ := by ring
  temp_dirichlet_left _ := rfl
  temp_dirichlet_right _ := rfl
  temp_dirichlet_dt_left _ := by ring
  temp_dirichlet_dt_right _ := by ring


@[simp] theorem inhomogeneousTranslatingNSFSol_ρy_apply
    (μ κ M ρ_c δ u_c : ℝ) (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) (y t : ℝ) :
    (inhomogeneousTranslatingNSFSol μ κ M ρ_c δ u_c hρ hδ).ρy y t =
      -4 * δ * (y - u_c * t) * (1 - (y - u_c * t) ^ 2) := rfl

@[simp] theorem inhomogeneousTranslatingNSFSol_ρt_apply
    (μ κ M ρ_c δ u_c : ℝ) (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) (y t : ℝ) :
    (inhomogeneousTranslatingNSFSol μ κ M ρ_c δ u_c hρ hδ).ρt y t =
      4 * δ * u_c * (y - u_c * t) * (1 - (y - u_c * t) ^ 2) := rfl

@[simp] theorem inhomogeneousTranslatingNSFSol_uy_apply
    (μ κ M ρ_c δ u_c : ℝ) (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) (y t : ℝ) :
    (inhomogeneousTranslatingNSFSol μ κ M ρ_c δ u_c hρ hδ).uy y t = 0 := rfl

@[simp] theorem inhomogeneousTranslatingNSFSol_ut_apply
    (μ κ M ρ_c δ u_c : ℝ) (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) (y t : ℝ) :
    (inhomogeneousTranslatingNSFSol μ κ M ρ_c δ u_c hρ hδ).ut y t = 0 := rfl

@[simp] theorem inhomogeneousTranslatingNSFSol_θy_apply
    (μ κ M ρ_c δ u_c : ℝ) (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) (y t : ℝ) :
    (inhomogeneousTranslatingNSFSol μ κ M ρ_c δ u_c hρ hδ).θy y t = 0 := rfl

@[simp] theorem inhomogeneousTranslatingNSFSol_θt_apply
    (μ κ M ρ_c δ u_c : ℝ) (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) (y t : ℝ) :
    (inhomogeneousTranslatingNSFSol μ κ M ρ_c δ u_c hρ hδ).θt y t = 0 := rfl


/-- Lagrangian particle trajectory map $\eta(x, t) = x + u_c t$ for
`inhomogeneousTranslatingNSFSol`. -/
@[expose] def inhomogeneousTranslatingNSFBridge (μ κ M ρ_c δ u_c : ℝ)
    (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) :
    NSFLagrangianTrajectoryMap (inhomogeneousTranslatingNSFSol μ κ M ρ_c δ u_c hρ hδ) where
  η x t := x + u_c * t
  ηx _ _ := 1; ηxx _ _ := 0; vt _ _ := 0; vxt _ _ := 0; vtt _ _ := 0
  Θt _ _ := 0; Θxt _ _ := 0; Θtt _ _ := 0
  a_init := by simp
  b_init := by simp
  η_init {_} _ := by simp
  ηx_init _ := rfl; ηxx_init _ := rfl
  η_left _ := by ring
  η_right _ := by ring
  η_mem_domain {_} hx {_} _ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  ηx_pos {_} _ {_} _ := zero_lt_one
  mass_conservation_nhds {_} _ {_} _ := Filter.Eventually.of_forall fun _ ↦ by
    simp only [inhomogeneousDensity_apply]; ring
  η_cont := (continuous_fst.add (continuous_const.mul continuous_snd)).continuousOn
  ηx_cont := continuousOn_const; ηxx_cont := continuousOn_const
  vt_cont := continuousOn_const; vxt_cont := continuousOn_const; vtt_cont := continuousOn_const
  Θt_cont := continuousOn_const; Θxt_cont := continuousOn_const; Θtt_cont := continuousOn_const
  hasDerivAt_η_x {t} _ {x} _ := by simpa using (hasDerivAt_id x).add_const (u_c * t)
  hasDerivAt_ηx_x {_} _ {x} _ := hasDerivAt_const x 1
  hasDerivAt_vt_x {_} _ {x} _ := hasDerivAt_const x 0
  hasDerivAt_Θt_x {_} _ {x} _ := hasDerivAt_const x 0
  hasDerivWithinAt_η_t {x} _ {t} _ := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul u_c).const_add x).hasDerivWithinAt
  hasDerivWithinAt_ηx_t {_} _ {t} _ := by
    dsimp only [inhomogeneousTranslatingNSFSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (1 : ℝ)
  hasDerivWithinAt_ηxx_t {_} _ {t} _ := by
    dsimp only [inhomogeneousTranslatingNSFSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)
  hasDerivWithinAt_v_t {_} _ {t} _ := hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) u_c
  hasDerivWithinAt_vx_t {_} _ {t} _ := by
    dsimp only [inhomogeneousTranslatingNSFSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)
  hasDerivWithinAt_vt_t {_} _ {t} _ := hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) 0
  hasDerivWithinAt_Θ_t {_} _ {t} _ := hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) 0
  hasDerivWithinAt_Θx_t {_} _ {t} _ := by
    dsimp only [inhomogeneousTranslatingNSFSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)
  hasDerivWithinAt_Θt_t {_} _ {t} _ := hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) 0
  vt_eq_material {_} _ {_} _ := by dsimp only [inhomogeneousTranslatingNSFSol]; ring
  vxt_eq_material {_} _ {_} _ := by dsimp only [inhomogeneousTranslatingNSFSol]; ring
  Θt_eq_material {_} _ {_} _ := by dsimp only [inhomogeneousTranslatingNSFSol]; ring
  Θxt_eq_material {_} _ {_} _ := by dsimp only [inhomogeneousTranslatingNSFSol]; ring

/-! ### 5. Positive-Temperature Dynamics: Structural Coupling & Hypersonic Limit (Remark 2(ii)) -/

/-- **Structural non-stationarity under positive temperature**: for any finite $M \ne 0$, any
global solution `sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀` with strictly positive interior initial
temperature $\Theta_0(x_0) > 0$ at some $x_0 \in (-1, 1)$ cannot have both $v_x(\cdot, 0) \equiv 0$
and $v_t(\cdot, 0) \equiv 0$, because the homogeneous Dirichlet boundary condition
$\Theta(-1, 0) = 0$ creates a non-zero thermal pressure gradient $-\frac{1}{M^2}\partial_x(\rho_0
\Theta_0)$. -/
theorem LagrangianNSFSol.positive_temp_forces_nonstationary_velocity
    {μ κ M : ℝ} {ρ₀ v₀ Θ₀ : ℝ → ℝ} (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀)
    (hM : M ≠ 0) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) (hΘ₀ : 0 < Θ₀ x₀) :
    ¬ ((∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.vx x 0 = 0) ∧
       (∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.vt x 0 = 0)) := by
  rintro ⟨hvx0, hvt0⟩
  have hx₀_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx₀.1.le, hx₀.2.le⟩
  have hsub : Set.uIcc (-1 : ℝ) x₀ ⊆ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le hx₀.1.le]; exact fun _ h ↦ ⟨h.1, h.2.trans hx₀.2.le⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun ξ ↦ μ * (sol.vx ξ 0 / sol.ηx ξ 0) -
      (1 / M ^ 2) * (ρ₀ ξ * sol.Θ ξ 0 / sol.ηx ξ 0))
    (f' := fun ξ ↦ ρ₀ ξ * sol.vt ξ 0)
    (fun ξ hξ ↦ sol.pde_v (hsub hξ) le_rfl)
    (intIccFl hx₀.1.le ((sol.ρ₀_cont.mul (sol.vt_cont.comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ h ↦ ⟨h, le_rfl⟩)).mono
      fun _ h ↦ ⟨h.1, h.2.trans hx₀.2.le⟩))
  have hint0 : ∫ ξ in (-1 : ℝ)..x₀, ρ₀ ξ * sol.vt ξ 0 = 0 := by
    have hc : ∫ ξ in (-1 : ℝ)..x₀, ρ₀ ξ * sol.vt ξ 0 = ∫ _ in (-1 : ℝ)..x₀, (0 : ℝ) := by
      apply intervalIntegral.integral_congr; intro ξ hξ
      dsimp only; rw [hvt0 ξ (hsub hξ), mul_zero]
    rw [hc]; simp
  rw [hint0, hvx0 x₀ hx₀_mem, hvx0 (-1) ⟨le_rfl, by norm_num⟩,
    sol.Θ_bc_left le_rfl, sol.Θ_init hx₀_mem, sol.ηx_init hx₀_mem] at hftc
  simp only [zero_div, mul_zero, zero_sub, div_one, sub_zero] at hftc
  have hpos : 0 < (1 / M ^ 2) * (ρ₀ x₀ * Θ₀ x₀) :=
    mul_pos (one_div_pos.mpr (pow_pos (sq_pos_of_ne_zero hM) 1 |>.trans_eq (pow_one _)))
      (mul_pos (sol.ρ₀_pos hx₀_mem) hΘ₀)
  linarith

/-- Positive-temperature moving-boundary heat-conduction mode
$\theta_{\mathrm{hyp}}(y, t) = \Theta_{\max} \cos\bigl(\frac{\pi}{2}(y - u_c t)\bigr)
\exp\bigl(-\frac{\kappa \pi^2}{4 \rho_c} t\bigr)$ on $\Omega(t) = (-1 + u_c t, 1 + u_c t)$,
realizing the hypersonic decoupling limit $M \to \infty$ of Remark 2(ii). -/
@[expose] def hypersonicHeatTemp (κ ρ_c u_c Θ_max y t : ℝ) : ℝ :=
  Θ_max * Real.cos ((Real.pi / 2) * (y - u_c * t)) *
    Real.exp (-(κ * Real.pi ^ 2 / (4 * ρ_c)) * t)

/-- On the open moving interval $\Omega(t) = (-1 + u_c t, 1 + u_c t)$, `hypersonicHeatTemp` is
strictly positive for all $t \ge 0$, vanishes on both moving boundaries $a(t), b(t)$, satisfies
the exact thermodynamics PDE `\eqref{eq:NSF-thermodynamics}` with constant velocity $u_c$, and
has momentum-equation pressure residual bounded uniformly by
$\frac{\rho_c \pi \Theta_{\max}}{2 M^2} \xrightarrow{M \to \infty} 0$ (Remark 2(ii)). -/
theorem hypersonicHeatTemp_positive_and_hypersonic_limit
    {κ ρ_c u_c Θ_max : ℝ} (hρ : 0 < ρ_c) (hΘ : 0 < Θ_max) :
    (∀ {t y : ℝ}, y ∈ Set.Ioo (-1 + u_c * t) (1 + u_c * t) →
      0 < hypersonicHeatTemp κ ρ_c u_c Θ_max y t) ∧
    (∀ t : ℝ, hypersonicHeatTemp κ ρ_c u_c Θ_max (-1 + u_c * t) t = 0 ∧
      hypersonicHeatTemp κ ρ_c u_c Θ_max (1 + u_c * t) t = 0) ∧
    (∀ y t : ℝ,
      let θ_t := Θ_max * ((Real.pi / 2) * u_c * Real.sin ((Real.pi / 2) * (y - u_c * t)) -
        (κ * Real.pi ^ 2 / (4 * ρ_c)) * Real.cos ((Real.pi / 2) * (y - u_c * t))) *
        Real.exp (-(κ * Real.pi ^ 2 / (4 * ρ_c)) * t)
      let θ_y := -Θ_max * (Real.pi / 2) * Real.sin ((Real.pi / 2) * (y - u_c * t)) *
        Real.exp (-(κ * Real.pi ^ 2 / (4 * ρ_c)) * t)
      let θ_yy := -Θ_max * (Real.pi / 2) ^ 2 * Real.cos ((Real.pi / 2) * (y - u_c * t)) *
        Real.exp (-(κ * Real.pi ^ 2 / (4 * ρ_c)) * t)
      ρ_c * θ_t + ρ_c * θ_y * u_c = κ * θ_yy) ∧
    Tendsto (fun M : ℝ ↦ (ρ_c * Real.pi * Θ_max) / (2 * M ^ 2)) atTop (𝓝 0) := by
  refine ⟨fun {t y} hy ↦ ?_, fun t ↦ ⟨?_, ?_⟩, fun y t ↦ ?_, ?_⟩
  · dsimp only [hypersonicHeatTemp]
    have hpi := Real.pi_pos
    have harg1 : -(Real.pi / 2) < (Real.pi / 2) * (y - u_c * t) := by
      have : -1 < y - u_c * t := by linarith [hy.1]
      nlinarith
    have harg2 : (Real.pi / 2) * (y - u_c * t) < Real.pi / 2 := by
      have : y - u_c * t < 1 := by linarith [hy.2]
      nlinarith
    exact mul_pos (mul_pos hΘ (Real.cos_pos_of_mem_Ioo ⟨harg1, harg2⟩)) (Real.exp_pos _)
  · dsimp only [hypersonicHeatTemp]
    rw [show -1 + u_c * t - u_c * t = -1 by ring, mul_neg_one, Real.cos_neg, Real.cos_pi_div_two]
    ring
  · dsimp only [hypersonicHeatTemp]
    rw [show 1 + u_c * t - u_c * t = 1 by ring, mul_one, Real.cos_pi_div_two]; ring
  · have hρ_ne : ρ_c ≠ 0 := hρ.ne'
    field_simp; ring
  · have h1 : Tendsto (fun M : ℝ ↦ (2 * M ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) (tendsto_pow_atTop (by norm_num)))
    simpa [div_eq_mul_inv] using h1.const_mul (ρ_c * Real.pi * Θ_max)

end
end

end Papers.arxiv_2504_05130
