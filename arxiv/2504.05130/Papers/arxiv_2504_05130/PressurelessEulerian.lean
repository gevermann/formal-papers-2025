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
public import Papers.arxiv_2504_05130.PressurelessLagrangian
public import Papers.arxiv_2504_05130.PressurelessRegularity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Viscous Pressureless Flow in Eulerian Coordinates and Lagrangian Trajectory Bridge

Formalization of Section 1.2 (`\label{sys:pressureless-flows}`, Remark 1(ii)) and Section 2.1 of
Xin Liu, *Viscous pressureless flows
with free boundary in one space dimension: The constant viscosity case*, `arXiv:2504.05130`.
For classical uniqueness, inverse Lagrangian-to-Eulerian reconstruction, and uniform Theorem 1,
see `PressurelessUniquenessAndTheorem`.

## Main Definitions and Theorems

- `EulerianPressurelessSol`: Global strong solution $(\rho, u)$ on a moving 1D domain
  $\Omega(t) = (a(t), b(t))$ solving `\eqref{sys:pressureless-flows}`.
- `EulerianPressurelessSol.galileanShift` and
  `EulerianPressurelessSol.galileanShift_zero_momentum`: Galilean shift invariance (Remark 1(ii))
  reducing arbitrary initial momentum to the zero-momentum frame `\eqref{eq:initial-momentum}`.
- `LagrangianTrajectoryMap` and `LagrangianTrajectoryMap.toLagrangianRegularSol`: Exact coordinate
  transformation $y = \eta(x, t)$ between Eulerian and Lagrangian
  formulations when $\Omega(0) = (-1, 1)$, without pre-assuming $v_{xxt}$ or time-differentiated
  PDEs.
- `inhomogeneousTranslatingEulerianSol` and `inhomogeneousTranslatingBridge`: Non-constant-density
  moving-boundary solution witness with $\rho_y \not\equiv 0$, $\rho_t \not\equiv 0$, and
  $\dot a = \dot b = u_c \ne 0$.
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

/-- Moving spacetime domain $\{(y, t) : t \ge 0,\; a(t) \le y \le b(t)\}$. -/
@[expose] def movingDomain (a b : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.1 ∈ Set.Icc (a p.2) (b p.2)}

private lemma intIccEul {f : ℝ → ℝ} {α β : ℝ} (hab : α ≤ β)
    (hf : ContinuousOn f (Set.Icc α β)) :
    IntervalIntegrable f volume α β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

/-! ### 1. Eulerian Free-Boundary System -/

/-- A global strong solution $(\rho, u)$ on a moving 1D interval $\Omega(t) = (a(t), b(t))$ to
the viscous pressureless free-boundary system `\eqref{sys:pressureless-flows}` on $[0, \infty)$. -/
structure EulerianPressurelessSol (μ : ℝ) (a b : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) where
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
  /-- Non-degenerate interval $a(t) < b(t)$ for all $t \ge 0$. -/
  a_lt_b : ∀ {t : ℝ}, 0 ≤ t → a t < b t
  /-- Joint continuity of $\rho$ on the moving spacetime domain. -/
  ρ_cont : ContinuousOn ρ.uncurry (movingDomain a b)
  /-- Joint continuity of $\partial_y \rho$. -/
  ρy_cont : ContinuousOn ρy.uncurry (movingDomain a b)
  /-- Joint continuity of $\partial_t \rho$. -/
  ρt_cont : ContinuousOn ρt.uncurry (movingDomain a b)
  /-- Joint continuity of $u$ on the moving spacetime domain. -/
  u_cont : ContinuousOn u.uncurry (movingDomain a b)
  /-- Joint continuity of $\partial_y u$. -/
  uy_cont : ContinuousOn uy.uncurry (movingDomain a b)
  /-- Joint continuity of $\partial_{yy} u$. -/
  uyy_cont : ContinuousOn uyy.uncurry (movingDomain a b)
  /-- Joint continuity of $\partial_t u$. -/
  ut_cont : ContinuousOn ut.uncurry (movingDomain a b)
  /-- Joint continuity of $\partial_{yt} u$. -/
  uyt_cont : ContinuousOn uyt.uncurry (movingDomain a b)
  /-- Kinematic left boundary motion $\dot a(t) = u(a(t), t)$. -/
  hasDerivWithinAt_a_t : ∀ {t : ℝ}, 0 ≤ t → HasDerivWithinAt a (u (a t) t) (Set.Ici 0) t
  /-- Kinematic right boundary motion $\dot b(t) = u(b(t), t)$. -/
  hasDerivWithinAt_b_t : ∀ {t : ℝ}, 0 ≤ t → HasDerivWithinAt b (u (b t) t) (Set.Ici 0) t
  /-- Spatial derivative $\partial_y \rho(y, t)$. -/
  hasDerivAt_ρ_y : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    HasDerivAt (fun z ↦ ρ z t) (ρy y t) y
  /-- Spatial derivative $\partial_y u(y, t)$. -/
  hasDerivAt_u_y : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    HasDerivAt (fun z ↦ u z t) (uy y t) y
  /-- Second spatial derivative $\partial_{yy} u(y, t)$. -/
  hasDerivAt_uy_y : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    HasDerivAt (fun z ↦ uy z t) (uyy y t) y
  /-- Positivity of density $\rho(y, t) > 0$ on $\overline{\Omega(t)}$. -/
  ρ_pos : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) → 0 < ρ y t
  /-- Continuity equation $\partial_t \rho + \partial_y(\rho u) = 0$. -/
  continuity_eq : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    ρt y t + (ρy y t * u y t + ρ y t * uy y t) = 0
  /-- Momentum equation $\partial_t(\rho u) + \partial_y(\rho u^2) = \partial_y(\mu \partial_y
  u)$. -/
  momentum_eq : ∀ {t : ℝ}, 0 ≤ t → ∀ {y : ℝ}, y ∈ Set.Icc (a t) (b t) →
    (ρt y t * u y t + ρ y t * ut y t) +
      (ρy y t * u y t ^ 2 + 2 * ρ y t * u y t * uy y t) = μ * uyy y t
  /-- Stress-free left boundary condition $\mu \partial_y u(a(t), t) = 0$. -/
  stress_free_left : ∀ {t : ℝ}, 0 ≤ t → μ * uy (a t) t = 0
  /-- Stress-free right boundary condition $\mu \partial_y u(b(t), t) = 0$. -/
  stress_free_right : ∀ {t : ℝ}, 0 ≤ t → μ * uy (b t) t = 0
  /-- Material time derivative of left stress-free condition
  $\mu (\partial_{yt} u + u \partial_{yy} u)(a(t), t) = 0$. -/
  stress_free_dt_left : ∀ {t : ℝ}, 0 ≤ t → μ * (uyt (a t) t + uyy (a t) t * u (a t) t) = 0
  /-- Material time derivative of right stress-free condition
  $\mu (\partial_{yt} u + u \partial_{yy} u)(b(t), t) = 0$. -/
  stress_free_dt_right : ∀ {t : ℝ}, 0 ≤ t → μ * (uyt (b t) t + uyy (b t) t * u (b t) t) = 0

/-! ### 2. Galilean Shift Invariance (Remark 1(ii)) -/

/-- Galilean-shifted left boundary $a_U(t) = a(t) - U t$. -/
@[expose] def galileanLeft (a : ℝ → ℝ) (U t : ℝ) : ℝ := a t - U * t

/-- Galilean-shifted right boundary $b_U(t) = b(t) - U t$. -/
@[expose] def galileanRight (b : ℝ → ℝ) (U t : ℝ) : ℝ := b t - U * t

/-- Galilean-shifted density $\rho_U(y, t) = \rho(y + U t, t)$. -/
@[expose] def galileanRho (ρ : ℝ → ℝ → ℝ) (U y t : ℝ) : ℝ := ρ (y + U * t) t

/-- Galilean-shifted velocity $u_U(y, t) = u(y + U t, t) - U$. -/
@[expose] def galileanVel (u : ℝ → ℝ → ℝ) (U y t : ℝ) : ℝ := u (y + U * t) t - U

@[simp] theorem galileanLeft_apply (a : ℝ → ℝ) (U t : ℝ) :
    galileanLeft a U t = a t - U * t := rfl

@[simp] theorem galileanRight_apply (b : ℝ → ℝ) (U t : ℝ) :
    galileanRight b U t = b t - U * t := rfl

@[simp] theorem galileanRho_apply (ρ : ℝ → ℝ → ℝ) (U y t : ℝ) :
    galileanRho ρ U y t = ρ (y + U * t) t := rfl

@[simp] theorem galileanVel_apply (u : ℝ → ℝ → ℝ) (U y t : ℝ) :
    galileanVel u U y t = u (y + U * t) t - U := rfl

namespace EulerianPressurelessSol

variable {μ : ℝ} {a b : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ} (sol : EulerianPressurelessSol μ a b ρ u)

lemma galilean_mem_domain {U y t : ℝ}
    (hp : (y, t) ∈ movingDomain (galileanLeft a U) (galileanRight b U)) :
    (y + U * t, t) ∈ movingDomain a b := by
  rcases hp with ⟨ht, hy1, hy2⟩
  dsimp only [galileanLeft, galileanRight] at hy1 hy2
  exact ⟨ht, by linarith, by linarith⟩

lemma galilean_pullback_cont {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (movingDomain a b)) (U : ℝ) :
    ContinuousOn (fun y t ↦ f (y + U * t) t).uncurry
      (movingDomain (galileanLeft a U) (galileanRight b U)) := by
  have heq : (fun y t ↦ f (y + U * t) t).uncurry =
      f.uncurry ∘ fun p : ℝ × ℝ ↦ (p.1 + U * p.2, p.2) := by
    ext ⟨y, t⟩
    rfl
  rw [heq]
  exact hf.comp ((continuous_fst.add (continuous_const.mul continuous_snd)).prodMk
    continuous_snd).continuousOn fun _ hp ↦ galilean_mem_domain hp

/-- **Galilean transformation invariance (Remark 1(ii))**: for any constant velocity
$U \in \mathbb{R}$, shifting $(a, b, \rho, u)$ to
$(a(t) - U t, b(t) - U t, \rho(y + U t, t), u(y + U t, t) - U)$
produces another global strong solution of `\eqref{sys:pressureless-flows}`. -/
@[expose] def galileanShift (U : ℝ) :
    EulerianPressurelessSol μ (galileanLeft a U) (galileanRight b U)
      (galileanRho ρ U) (galileanVel u U) where
  ρy y t := sol.ρy (y + U * t) t
  ρt y t := sol.ρt (y + U * t) t + U * sol.ρy (y + U * t) t
  uy y t := sol.uy (y + U * t) t
  uyy y t := sol.uyy (y + U * t) t
  ut y t := sol.ut (y + U * t) t + U * sol.uy (y + U * t) t
  uyt y t := sol.uyt (y + U * t) t + U * sol.uyy (y + U * t) t
  a_lt_b ht := by
    dsimp only [galileanLeft, galileanRight]
    linarith [sol.a_lt_b ht]
  ρ_cont := galilean_pullback_cont sol.ρ_cont U
  ρy_cont := galilean_pullback_cont sol.ρy_cont U
  ρt_cont := (galilean_pullback_cont sol.ρt_cont U).add
    (continuousOn_const.mul (galilean_pullback_cont sol.ρy_cont U))
  u_cont := (galilean_pullback_cont sol.u_cont U).sub continuousOn_const
  uy_cont := galilean_pullback_cont sol.uy_cont U
  uyy_cont := galilean_pullback_cont sol.uyy_cont U
  ut_cont := (galilean_pullback_cont sol.ut_cont U).add
    (continuousOn_const.mul (galilean_pullback_cont sol.uy_cont U))
  uyt_cont := (galilean_pullback_cont sol.uyt_cont U).add
    (continuousOn_const.mul (galilean_pullback_cont sol.uyy_cont U))
  hasDerivWithinAt_a_t {t} ht := by
    have hU : HasDerivWithinAt (fun s : ℝ ↦ U * s) U (Set.Ici 0) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul U).hasDerivWithinAt
    convert (sol.hasDerivWithinAt_a_t ht).sub hU using 1
    · rfl
    · dsimp only [galileanVel, galileanLeft]
      ring_nf
  hasDerivWithinAt_b_t {t} ht := by
    have hU : HasDerivWithinAt (fun s : ℝ ↦ U * s) U (Set.Ici 0) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul U).hasDerivWithinAt
    convert (sol.hasDerivWithinAt_b_t ht).sub hU using 1
    · rfl
    · dsimp only [galileanVel, galileanRight]
      ring_nf
  hasDerivAt_ρ_y {t} ht {y} hy := by
    have hm := galilean_mem_domain ⟨ht, hy⟩
    have hshift : HasDerivAt (fun z : ℝ ↦ z + U * t) 1 y := (hasDerivAt_id y).add_const (U * t)
    convert (sol.hasDerivAt_ρ_y ht hm.2).comp y hshift using 1
    · rfl
    · dsimp only
      ring
  hasDerivAt_u_y {t} ht {y} hy := by
    have hm := galilean_mem_domain ⟨ht, hy⟩
    have hshift : HasDerivAt (fun z : ℝ ↦ z + U * t) 1 y := (hasDerivAt_id y).add_const (U * t)
    convert ((sol.hasDerivAt_u_y ht hm.2).comp y hshift).sub_const U using 1
    · rfl
    · dsimp only
      ring
  hasDerivAt_uy_y {t} ht {y} hy := by
    have hm := galilean_mem_domain ⟨ht, hy⟩
    have hshift : HasDerivAt (fun z : ℝ ↦ z + U * t) 1 y := (hasDerivAt_id y).add_const (U * t)
    convert (sol.hasDerivAt_uy_y ht hm.2).comp y hshift using 1
    · rfl
    · dsimp only
      ring
  ρ_pos {t} ht {y} hy := sol.ρ_pos ht (galilean_mem_domain ⟨ht, hy⟩).2
  continuity_eq {t} ht {y} hy := by
    have hm := galilean_mem_domain ⟨ht, hy⟩
    have hc := sol.continuity_eq ht hm.2
    dsimp only [galileanRho, galileanVel] at hc ⊢
    linarith
  momentum_eq {t} ht {y} hy := by
    have hm := galilean_mem_domain ⟨ht, hy⟩
    have hc := sol.continuity_eq ht hm.2
    have hmom := sol.momentum_eq ht hm.2
    dsimp only [galileanRho, galileanVel] at hc hmom ⊢
    linear_combination hmom - U * hc
  stress_free_left {t} ht := by
    dsimp only [galileanLeft]
    have heq : a t - U * t + U * t = a t := by ring
    rw [heq]
    exact sol.stress_free_left ht
  stress_free_right {t} ht := by
    dsimp only [galileanRight]
    have heq : b t - U * t + U * t = b t := by ring
    rw [heq]
    exact sol.stress_free_right ht
  stress_free_dt_left {t} ht := by
    dsimp only [galileanLeft, galileanVel]
    have heq : a t - U * t + U * t = a t := by ring
    rw [heq]
    have hsf := sol.stress_free_dt_left ht
    convert hsf using 2
    ring
  stress_free_dt_right {t} ht := by
    dsimp only [galileanRight, galileanVel]
    have heq : b t - U * t + U * t = b t := by ring
    rw [heq]
    have hsf := sol.stress_free_dt_right ht
    convert hsf using 2
    ring

@[simp] theorem galileanShift_uy_apply (U y t : ℝ) :
    (sol.galileanShift U).uy y t = sol.uy (y + U * t) t := rfl

@[simp] theorem galileanShift_ut_apply (U y t : ℝ) :
    (sol.galileanShift U).ut y t = sol.ut (y + U * t) t + U * sol.uy (y + U * t) t := rfl

@[simp] theorem galileanShift_uyt_apply (U y t : ℝ) :
    (sol.galileanShift U).uyt y t = sol.uyt (y + U * t) t + U * sol.uyy (y + U * t) t := rfl

include sol in
/-- Choosing the center-of-mass velocity $U_0 = \frac{\int_{a(0)}^{b(0)} \rho_0 u_0\,dy}
{\int_{a(0)}^{b(0)} \rho_0\,dy}$ reduces any initial data to the zero-momentum frame
`\eqref{eq:initial-momentum}` (Remark 1(ii)). -/
theorem galileanShift_zero_momentum :
    let M₀ : ℝ := ∫ y in (a 0)..(b 0), ρ y 0
    let U₀ : ℝ := (∫ y in (a 0)..(b 0), ρ y 0 * u y 0) / M₀
    ∫ y in (galileanLeft a U₀ 0)..(galileanRight b U₀ 0),
      galileanRho ρ U₀ y 0 * galileanVel u U₀ y 0 = 0 := by
  intro M₀ U₀
  have hM₀_pos : 0 < M₀ :=
    intervalIntegral.integral_pos (sol.a_lt_b le_rfl)
      (sol.ρ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hy ↦ ⟨le_rfl, hy⟩)
      (fun _ hy ↦ (sol.ρ_pos le_rfl ⟨hy.1.le, hy.2⟩).le)
      ⟨(a 0 + b 0) / 2,
        ⟨by linarith [sol.a_lt_b le_rfl], by linarith [sol.a_lt_b le_rfl]⟩,
        sol.ρ_pos le_rfl ⟨by linarith [sol.a_lt_b le_rfl], by linarith [sol.a_lt_b le_rfl]⟩⟩
  have h0_l : galileanLeft a U₀ 0 = a 0 := by simp [galileanLeft]
  have h0_r : galileanRight b U₀ 0 = b 0 := by simp [galileanRight]
  rw [h0_l, h0_r]
  have hfun : (fun y ↦ galileanRho ρ U₀ y 0 * galileanVel u U₀ y 0) =
      fun y ↦ ρ y 0 * u y 0 - U₀ * ρ y 0 := by
    ext y
    dsimp only [galileanRho, galileanVel]
    simp only [mul_zero, add_zero]
    ring
  have hab := (sol.a_lt_b le_rfl).le
  have hρ_int : IntervalIntegrable (fun y ↦ ρ y 0) volume (a 0) (b 0) :=
    intIccEul hab (sol.ρ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hy ↦ ⟨le_rfl, hy⟩)
  have hρu_int : IntervalIntegrable (fun y ↦ ρ y 0 * u y 0) volume (a 0) (b 0) :=
    intIccEul hab ((sol.ρ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hy ↦ ⟨le_rfl, hy⟩).mul
      (sol.u_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hy ↦ ⟨le_rfl, hy⟩))
  rw [hfun, intervalIntegral.integral_sub hρu_int (hρ_int.const_mul U₀),
    intervalIntegral.integral_const_mul]
  dsimp only [U₀, M₀]
  have hM₀_ne : (∫ y in (a 0)..(b 0), ρ y 0) ≠ 0 := hM₀_pos.ne'
  field_simp
  ring

end EulerianPressurelessSol

/-! ### 3. Lagrangian Coordinate Trajectory Bridge -/

/-- Lagrangian particle trajectory map $y = \eta(x, t)$ associated to
an Eulerian solution `sol` with normalized initial interval $\Omega(0) = (-1, 1)$, carrying
the change-of-variables identities $f(x, t) = \rho(\eta(x, t), t) = \rho_0(x) / \eta_x(x, t)$ and
$v(x, t) = u(\eta(x, t), t)$. -/
structure LagrangianTrajectoryMap {μ : ℝ} {a b : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ}
    (sol : EulerianPressurelessSol μ a b ρ u) where
  /-- Particle trajectory map $\eta : [-1, 1] \times [0, \infty) \to \mathbb{R}$. -/
  η : ℝ → ℝ → ℝ
  /-- Spatial Jacobian $\eta_x = \partial_x \eta > 0$. -/
  ηx : ℝ → ℝ → ℝ
  /-- Second spatial derivative $\eta_{xx} = \partial_{xx} \eta$. -/
  ηxx : ℝ → ℝ → ℝ
  /-- Lagrangian acceleration $v_t = \partial_t(u(\eta(x, t), t))$. -/
  vt : ℝ → ℝ → ℝ
  /-- Mixed derivative $v_{xt} = \partial_{xt}(u(\eta(x, t), t))$. -/
  vxt : ℝ → ℝ → ℝ
  /-- Second temporal derivative $v_{tt} = \partial_{tt}(u(\eta(x, t), t))$. -/
  vtt : ℝ → ℝ → ℝ
  /-- Initial domain normalization $a(0) = -1$. -/
  a_init : a 0 = -1
  /-- Initial domain normalization $b(0) = 1$. -/
  b_init : b 0 = 1
  /-- Initial trajectory $\eta(x, 0) = x$. -/
  η_init : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → η x 0 = x
  /-- Initial Jacobian $\eta_x(x, 0) = 1$. -/
  ηx_init : ∀ x : ℝ, ηx x 0 = 1
  /-- Initial second derivative $\eta_{xx}(x, 0) = 0$. -/
  ηxx_init : ∀ x : ℝ, ηxx x 0 = 0
  /-- Left boundary tracking $\eta(-1, t) = a(t)$. -/
  η_left : ∀ {t : ℝ}, 0 ≤ t → η (-1) t = a t
  /-- Right boundary tracking $\eta(1, t) = b(t)$. -/
  η_right : ∀ {t : ℝ}, 0 ≤ t → η 1 t = b t
  /-- Trajectory maps $[-1, 1]$ into $[a(t), b(t)]$. -/
  η_mem_domain : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    η x t ∈ Set.Icc (a t) (b t)
  /-- Positive Jacobian $\eta_x(x, t) > 0$. -/
  ηx_pos : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t → 0 < ηx x t
  /-- Lagrangian mass conservation $\rho(\eta(x, t), t)\,\eta_x(x, t) = \rho(x, 0)$. -/
  mass_conservation : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    ρ (η x t) t * ηx x t = ρ x 0
  /-- Continuity of $\eta, \eta_x, \eta_{xx}, v_t, v_{xt}, v_{tt}$. -/
  η_cont : ContinuousOn η.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  ηx_cont : ContinuousOn ηx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  ηxx_cont : ContinuousOn ηxx.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  vt_cont : ContinuousOn vt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  vxt_cont : ContinuousOn vxt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  vtt_cont : ContinuousOn vtt.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))
  /-- Spatial derivatives $\partial_x \eta = \eta_x$, $\partial_x \eta_x = \eta_{xx}$,
  $\partial_x v_t = v_{xt}$. -/
  hasDerivAt_η_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun z ↦ η z t) (ηx x t) x
  hasDerivAt_ηx_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun z ↦ ηx z t) (ηxx x t) x
  hasDerivAt_vt_x : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasDerivAt (fun z ↦ vt z t) (vxt x t) x
  /-- Temporal derivatives along particle paths. -/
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
  /-- Material derivative formulas for $v_t$ and $v_{xt}$. -/
  vt_eq_material : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    vt x t = sol.ut (η x t) t + sol.uy (η x t) t * u (η x t) t
  vxt_eq_material : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → ∀ {t : ℝ}, 0 ≤ t →
    vxt x t = (sol.uyt (η x t) t + sol.uyy (η x t) t * u (η x t) t) * ηx x t +
      sol.uy (η x t) t * (sol.uy (η x t) t * ηx x t)

namespace LagrangianTrajectoryMap

variable {μ : ℝ} {a b : ℝ → ℝ} {ρ u : ℝ → ℝ → ℝ}
  {sol : EulerianPressurelessSol μ a b ρ u} (tr : LagrangianTrajectoryMap sol)

lemma pull_domain_cont {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (movingDomain a b)) :
    ContinuousOn (fun x t ↦ f (tr.η x t) t).uncurry
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) := by
  have heq : (fun x t ↦ f (tr.η x t) t).uncurry =
      f.uncurry ∘ fun p : ℝ × ℝ ↦ (tr.η p.1 p.2, p.2) := by
    ext ⟨x, t⟩
    rfl
  rw [heq]
  exact hf.comp (tr.η_cont.prodMk continuous_snd.continuousOn)
    fun p hp ↦ ⟨hp.2, tr.η_mem_domain hp.1 hp.2⟩

lemma slice_domain_cont {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (movingDomain a b)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun y ↦ f y t) (Set.Icc (a t) (b t)) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hy ↦ ⟨ht, hy⟩

/-- Every Eulerian solution equipped with a Lagrangian trajectory map induces a
`LagrangianPressurelessRegularSol` on $[-1, 1] \times [0, \infty)$ when $\mu > 0$. -/
@[expose] def toLagrangianRegularSol (hμ : 0 < μ) :
    LagrangianPressurelessRegularSol μ (fun x ↦ ρ x 0) (fun x ↦ u x 0) where
  η := tr.η
  ηx := tr.ηx
  ηxx := tr.ηxx
  v x t := u (tr.η x t) t
  vx x t := sol.uy (tr.η x t) t * tr.ηx x t
  vxx x t := sol.uyy (tr.η x t) t * tr.ηx x t ^ 2 + sol.uy (tr.η x t) t * tr.ηxx x t
  vt := tr.vt
  vxt := tr.vxt
  vtt := tr.vtt
  ρ₀_cont := by
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by
      rw [tr.a_init, tr.b_init]
    exact (sol.ρ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨le_rfl, hsub hx⟩).mono fun _ hx ↦ hx
  ρ₀_pos hx := by
    rw [← tr.a_init, ← tr.b_init] at hx
    exact sol.ρ_pos le_rfl hx
  v₀_cont := by
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by
      rw [tr.a_init, tr.b_init]
    exact (sol.u_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨le_rfl, hsub hx⟩).mono fun _ hx ↦ hx
  η_cont := tr.η_cont
  ηx_cont := tr.ηx_cont
  ηxx_cont := tr.ηxx_cont
  v_cont := tr.pull_domain_cont sol.u_cont
  vx_cont := (tr.pull_domain_cont sol.uy_cont).mul tr.ηx_cont
  vxx_cont := by
    exact ((tr.pull_domain_cont sol.uyy_cont).mul (tr.ηx_cont.pow 2)).add
      ((tr.pull_domain_cont sol.uy_cont).mul tr.ηxx_cont)
  vt_cont := tr.vt_cont
  vxt_cont := tr.vxt_cont
  vtt_cont := tr.vtt_cont
  hasDerivAt_η_x {t} ht {x} hx := tr.hasDerivAt_η_x ht hx
  hasDerivAt_ηx_x {t} ht {x} hx := tr.hasDerivAt_ηx_x ht hx
  hasDerivAt_v_x {t} ht {x} hx := by
    convert (sol.hasDerivAt_u_y ht (tr.η_mem_domain hx ht)).comp x
      (tr.hasDerivAt_η_x ht hx) using 1
    rfl
  hasDerivAt_vx_x {t} ht {x} hx := by
    have hu : HasDerivAt (fun z ↦ sol.uy (tr.η z t) t)
        (sol.uyy (tr.η x t) t * tr.ηx x t) x := by
      convert (sol.hasDerivAt_uy_y ht (tr.η_mem_domain hx ht)).comp x
        (tr.hasDerivAt_η_x ht hx) using 1
      rfl
    convert hu.mul (tr.hasDerivAt_ηx_x ht hx) using 1
    ring
  hasDerivAt_vt_x {t} ht {x} hx := tr.hasDerivAt_vt_x ht hx
  hasDerivWithinAt_η_t {x} hx {t} ht := tr.hasDerivWithinAt_η_t hx ht
  hasDerivWithinAt_ηx_t {x} hx {t} ht := tr.hasDerivWithinAt_ηx_t hx ht
  hasDerivWithinAt_ηxx_t {x} hx {t} ht := tr.hasDerivWithinAt_ηxx_t hx ht
  hasDerivWithinAt_v_t {x} hx {t} ht := tr.hasDerivWithinAt_v_t hx ht
  hasDerivWithinAt_vx_t {x} hx {t} ht := tr.hasDerivWithinAt_vx_t hx ht
  hasDerivWithinAt_vt_t {x} hx {t} ht := tr.hasDerivWithinAt_vt_t hx ht
  ηx_pos {x} hx {t} ht := tr.ηx_pos hx ht
  η_init {x} hx := tr.η_init hx
  ηx_init {x} _ := tr.ηx_init x
  ηxx_init {x} _ := tr.ηxx_init x
  v_init {x} hx := by rw [tr.η_init hx]
  bc_left {t} ht := by
    have hsf := sol.stress_free_left ht
    rw [← tr.η_left ht] at hsf
    have huy0 : sol.uy (tr.η (-1) t) t = 0 := (mul_eq_zero.mp hsf).resolve_left hμ.ne'
    simp [huy0]
  bc_right {t} ht := by
    have hsf := sol.stress_free_right ht
    rw [← tr.η_right ht] at hsf
    have huy0 : sol.uy (tr.η 1 t) t = 0 := (mul_eq_zero.mp hsf).resolve_left hμ.ne'
    simp [huy0]
  bc_dt_left {t} ht := by
    have h1 := tr.vxt_eq_material (Set.left_mem_Icc.mpr (by norm_num)) ht
    have hsf := sol.stress_free_left ht
    have hsf_dt := sol.stress_free_dt_left ht
    rw [← tr.η_left ht] at hsf hsf_dt
    have huy0 : sol.uy (tr.η (-1) t) t = 0 := (mul_eq_zero.mp hsf).resolve_left hμ.ne'
    have hdt0 : sol.uyt (tr.η (-1) t) t + sol.uyy (tr.η (-1) t) t * u (tr.η (-1) t) t = 0 :=
      (mul_eq_zero.mp hsf_dt).resolve_left hμ.ne'
    rw [h1, huy0, hdt0]
    ring
  bc_dt_right {t} ht := by
    have h1 := tr.vxt_eq_material (Set.right_mem_Icc.mpr (by norm_num)) ht
    have hsf := sol.stress_free_right ht
    have hsf_dt := sol.stress_free_dt_right ht
    rw [← tr.η_right ht] at hsf hsf_dt
    have huy0 : sol.uy (tr.η 1 t) t = 0 := (mul_eq_zero.mp hsf).resolve_left hμ.ne'
    have hdt0 : sol.uyt (tr.η 1 t) t + sol.uyy (tr.η 1 t) t * u (tr.η 1 t) t = 0 :=
      (mul_eq_zero.mp hsf_dt).resolve_left hμ.ne'
    rw [h1, huy0, hdt0]
    ring
  pde {x} hx {t} ht := by
    have hm := tr.η_mem_domain hx ht
    have hc := sol.continuity_eq ht hm
    have hmom := sol.momentum_eq ht hm
    have hmass := tr.mass_conservation hx ht
    have hvt := tr.vt_eq_material hx ht
    have hη_ne : tr.ηx x t ≠ 0 := (tr.ηx_pos hx ht).ne'
    have hrho_eq : ρ x 0 * tr.vt x t = μ * sol.uyy (tr.η x t) t * tr.ηx x t := by
      calc
        ρ x 0 * tr.vt x t
            = (ρ (tr.η x t) t * tr.ηx x t) *
                (sol.ut (tr.η x t) t + sol.uy (tr.η x t) t * u (tr.η x t) t) := by
              rw [hmass, hvt]
        _ = tr.ηx x t * ((sol.ρt (tr.η x t) t * u (tr.η x t) t +
              ρ (tr.η x t) t * sol.ut (tr.η x t) t) +
              (sol.ρy (tr.η x t) t * u (tr.η x t) t ^ 2 +
              2 * ρ (tr.η x t) t * u (tr.η x t) t * sol.uy (tr.η x t) t) -
              u (tr.η x t) t * (sol.ρt (tr.η x t) t +
              (sol.ρy (tr.η x t) t * u (tr.η x t) t +
              ρ (tr.η x t) t * sol.uy (tr.η x t) t))) := by ring
        _ = tr.ηx x t * (μ * sol.uyy (tr.η x t) t - u (tr.η x t) t * 0) := by rw [hmom, hc]
        _ = μ * sol.uyy (tr.η x t) t * tr.ηx x t := by ring
    rw [hrho_eq]
    field_simp
    ring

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

/-- Kinetic energy identity: $\int_{a(t)}^{b(t)} \rho(y, t)\,u(y, t)^2\,dy =
\int_{-1}^1 \rho_0(x)\,v(x, t)^2\,dx$. -/
theorem eulerian_kinetic_eq_lagrangian {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in (a t)..(b t), ρ y t * u y t ^ 2 =
      ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 := by
  have heq := tr.integral_eulerian_eq_lagrangian ht
    ((slice_domain_cont sol.ρ_cont ht).mul ((slice_domain_cont sol.u_cont ht).pow 2))
  dsimp only [Pi.mul_apply, Pi.pow_apply] at heq
  rw [heq]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num)] at hx
  calc
    ρ (tr.η x t) t * u (tr.η x t) t ^ 2 * tr.ηx x t
        = (ρ (tr.η x t) t * tr.ηx x t) * u (tr.η x t) t ^ 2 := by ring
    _ = ρ x 0 * u (tr.η x t) t ^ 2 := by rw [tr.mass_conservation hx ht]

/-- Spatial velocity gradient $L^2$ identity: $\int_{a(t)}^{b(t)} u_y(y, t)^2\,dy =
\int_{-1}^1 \frac{v_x(x, t)^2}{\eta_x(x, t)}\,dx$. -/
theorem eulerian_uy_l2_eq_lagrangian {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in (a t)..(b t), sol.uy y t ^ 2 =
      ∫ x in (-1 : ℝ)..1, (sol.uy (tr.η x t) t * tr.ηx x t) ^ 2 / tr.ηx x t := by
  have heq := tr.integral_eulerian_eq_lagrangian ht ((slice_domain_cont sol.uy_cont ht).pow 2)
  dsimp only [Pi.pow_apply] at heq
  rw [heq]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num)] at hx
  have hη_ne : tr.ηx x t ≠ 0 := (tr.ηx_pos hx ht).ne'
  field_simp

/-- Eulerian acceleration energy bound in terms of Lagrangian quantities:
$$\int_{a(t)}^{b(t)} \rho(y, t)\,u_t(y, t)^2\,dy \le
2\int_{-1}^1 \rho_0(x)\,v_t(x, t)^2\,dx +
2\int_{-1}^1 \rho_0(x)\,u(\eta(x, t), t)^2\,u_y(\eta(x, t), t)^2\,dx.$$ -/
theorem eulerian_ut_l2_le_lagrangian {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in (a t)..(b t), ρ y t * sol.ut y t ^ 2 ≤
      (2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2) +
        2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2 := by
  have heq := tr.integral_eulerian_eq_lagrangian ht
    ((slice_domain_cont sol.ρ_cont ht).mul ((slice_domain_cont sol.ut_cont ht).pow 2))
  dsimp only [Pi.mul_apply, Pi.pow_apply] at heq
  rw [heq]
  have hρ₀_c : ContinuousOn (fun x ↦ ρ x 0) (Set.Icc (-1) 1) := by
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
    exact (slice_domain_cont sol.ρ_cont le_rfl).mono hsub
  have hρt_c : ContinuousOn (fun x ↦ ρ (tr.η x t) t) (Set.Icc (-1) 1) :=
    (tr.pull_domain_cont sol.ρ_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩
  have hut_c : ContinuousOn (fun x ↦ sol.ut (tr.η x t) t) (Set.Icc (-1) 1) :=
    (tr.pull_domain_cont sol.ut_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩
  have hu_c : ContinuousOn (fun x ↦ u (tr.η x t) t) (Set.Icc (-1) 1) :=
    (tr.pull_domain_cont sol.u_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩
  have huy_c : ContinuousOn (fun x ↦ sol.uy (tr.η x t) t) (Set.Icc (-1) 1) :=
    (tr.pull_domain_cont sol.uy_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩
  have hvt_c : ContinuousOn (fun x ↦ tr.vt x t) (Set.Icc (-1) 1) :=
    tr.vt_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩
  have hηx_c : ContinuousOn (fun x ↦ tr.ηx x t) (Set.Icc (-1) 1) :=
    tr.ηx_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩
  have hsum : (2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2) +
      2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2 =
      ∫ x in (-1 : ℝ)..1, (2 * (ρ x 0 * tr.vt x t ^ 2) +
        2 * (ρ x 0 * u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_add
      (intIccEul (by norm_num) (continuousOn_const.mul (hρ₀_c.mul (hvt_c.pow 2))))
      (intIccEul (by norm_num) (continuousOn_const.mul
        ((hρ₀_c.mul (hu_c.pow 2)).mul (huy_c.pow 2))))).symm
  rw [hsum]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (intIccEul (by norm_num) ((hρt_c.mul (hut_c.pow 2)).mul hηx_c))
    (intIccEul (by norm_num) ((continuousOn_const.mul (hρ₀_c.mul (hvt_c.pow 2))).add
      (continuousOn_const.mul ((hρ₀_c.mul (hu_c.pow 2)).mul (huy_c.pow 2)))))
  intro x hx
  simp only [Pi.mul_apply, Pi.add_apply]
  have hmass := tr.mass_conservation hx ht
  have hvt := tr.vt_eq_material hx ht
  have hut_eq : sol.ut (tr.η x t) t = tr.vt x t - u (tr.η x t) t * sol.uy (tr.η x t) t := by
    linarith
  have hρ₀_nonneg : 0 ≤ ρ x 0 := by
    rw [← tr.a_init, ← tr.b_init] at hx
    exact (sol.ρ_pos le_rfl hx).le
  have hsq : sol.ut (tr.η x t) t ^ 2 ≤
      2 * tr.vt x t ^ 2 + 2 * (u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2) := by
    rw [hut_eq]
    nlinarith [sq_nonneg (tr.vt x t + u (tr.η x t) t * sol.uy (tr.η x t) t)]
  calc
    ρ (tr.η x t) t * sol.ut (tr.η x t) t ^ 2 * tr.ηx x t
        = ρ x 0 * sol.ut (tr.η x t) t ^ 2 := by
          rw [← hmass]
          ring
    _ ≤ ρ x 0 * (2 * tr.vt x t ^ 2 + 2 * (u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq hρ₀_nonneg
    _ = 2 * (ρ x 0 * tr.vt x t ^ 2) +
          2 * (ρ x 0 * u (tr.η x t) t ^ 2 * sol.uy (tr.η x t) t ^ 2) := by ring

/-! ### 5. Eulerian Mixed-Derivative Bound & Concrete Moving-Boundary Witnesses -/

private lemma exp_neg_mul_self_le {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) :
    Real.exp (-α * t) * Real.exp (-α * t) ≤ Real.exp (-α * t) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem eulerian_uyt_l2_bound (tr : LagrangianTrajectoryMap sol) (hμ : 0 < μ)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 = 0)
    {c₁ c₂ K_vx V_sup_sq C_vxx C_eta : ℝ}
    (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) (hK_vx_nonneg : 0 ≤ K_vx)
    (hV_sup_nonneg : 0 ≤ V_sup_sq) (_hC_vxx_nonneg : 0 ≤ C_vxx)
    (hc₁_eq : (tr.toLagrangianRegularSol hμ).toLagrangianPressurelessSol.jacobianBound μ = c₁)
    (hc₂_eq : (tr.toLagrangianRegularSol hμ).toLagrangianPressurelessSol.decayRate μ = c₂)
    (hK_vx_eq : (2 * c₁ ^ 2 *
      (tr.toLagrangianRegularSol hμ).toLagrangianPressurelessSol.totalMass / μ ^ 2) *
      ((tr.toLagrangianRegularSol hμ).initialAccelEnergy *
        Real.exp ((c₁ ^ 6 *
          (tr.toLagrangianRegularSol hμ).toLagrangianPressurelessSol.totalMass *
          (tr.toLagrangianRegularSol hμ).toLagrangianPressurelessSol.initialKineticEnergy) /
          μ ^ 2)) = 2 * K_vx)
    (hv_sup_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      u (tr.η x t) t ^ 2 ≤ V_sup_sq)
    (hC_vxx_bd : ∀ {t : ℝ}, 0 ≤ t →
      ∫ x in (-1 : ℝ)..1, (tr.toLagrangianRegularSol hμ).vxx x t ^ 2 ≤
        C_vxx * Real.exp (-(c₂ / 4) * t))
    (hC_eta_bd : ∀ {t : ℝ}, 0 ≤ t →
      ∫ x in (-1 : ℝ)..1, (tr.toLagrangianRegularSol hμ).ηxx x t ^ 2 ≤ C_eta ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in (a t)..(b t), sol.uyt y t ^ 2 ≤
      4 * c₁ * (Real.exp ((c₂ / 8) * t) *
        ∫ x in (-1 : ℝ)..1, (tr.toLagrangianRegularSol hμ).vxt x t ^ 2) +
      (4 * c₁ ^ 3 * K_vx * (2 * K_vx) + 4 * c₁ ^ 3 * V_sup_sq * C_vxx +
        4 * c₁ ^ 5 * V_sup_sq * K_vx * C_eta ^ 2) * Real.exp (-(c₂ / 4) * t) := by
  let lreg := tr.toLagrangianRegularSol hμ
  let lsol := lreg.toLagrangianPressurelessSol
  have heq_uyt := tr.integral_eulerian_eq_lagrangian ht
    ((slice_domain_cont sol.uyt_cont ht).pow 2)
  dsimp only [Pi.pow_apply] at heq_uyt
  rw [heq_uyt]
  let A1 : ℝ := 4 * c₁ * Real.exp ((c₂ / 8) * t)
  let A2 : ℝ := 4 * c₁ ^ 3 * (K_vx * Real.exp (-(c₂ / 4) * t))
  let A3 : ℝ := 4 * c₁ ^ 3 * V_sup_sq
  let A4 : ℝ := 4 * c₁ ^ 5 * V_sup_sq * (K_vx * Real.exp (-(c₂ / 4) * t))
  have hvx_sq_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      lreg.vx x t ^ 2 ≤ K_vx * Real.exp (-(c₂ / 4) * t) := by
    intro x hx
    have h0 := lreg.vx_sq_exp_decay hμ hmom hx ht
    dsimp only [lreg] at h0
    rw [hc₁_eq, hc₂_eq] at h0
    have hhalf : c₁ ^ 2 * (tr.toLagrangianRegularSol hμ).totalMass / μ ^ 2 *
        ((tr.toLagrangianRegularSol hμ).initialAccelEnergy *
          Real.exp (c₁ ^ 6 * (tr.toLagrangianRegularSol hμ).totalMass *
            (tr.toLagrangianRegularSol hμ).initialKineticEnergy / μ ^ 2)) = K_vx := by
      have h2 : 2 * (c₁ ^ 2 * (tr.toLagrangianRegularSol hμ).totalMass / μ ^ 2 *
          ((tr.toLagrangianRegularSol hμ).initialAccelEnergy *
            Real.exp (c₁ ^ 6 * (tr.toLagrangianRegularSol hμ).totalMass *
              (tr.toLagrangianRegularSol hμ).initialKineticEnergy / μ ^ 2))) = 2 * K_vx := by
        linarith [show 2 * (c₁ ^ 2 * (tr.toLagrangianRegularSol hμ).totalMass / μ ^ 2 *
          ((tr.toLagrangianRegularSol hμ).initialAccelEnergy *
            Real.exp (c₁ ^ 6 * (tr.toLagrangianRegularSol hμ).totalMass *
              (tr.toLagrangianRegularSol hμ).initialKineticEnergy / μ ^ 2))) =
          2 * c₁ ^ 2 * (tr.toLagrangianRegularSol hμ).totalMass / μ ^ 2 *
            ((tr.toLagrangianRegularSol hμ).initialAccelEnergy *
              Real.exp (c₁ ^ 6 * (tr.toLagrangianRegularSol hμ).totalMass *
                (tr.toLagrangianRegularSol hμ).initialKineticEnergy / μ ^ 2)) by ring]
      linarith
    rw [hhalf] at h0
    exact h0
  have hint_uyt : ∫ x in (-1 : ℝ)..1, sol.uyt (tr.η x t) t ^ 2 * tr.ηx x t ≤
      A1 * (∫ x in (-1 : ℝ)..1, lreg.vxt x t ^ 2) +
      A2 * (∫ x in (-1 : ℝ)..1, lreg.vx x t ^ 2) +
      A3 * (∫ x in (-1 : ℝ)..1, lreg.vxx x t ^ 2) +
      A4 * (∫ x in (-1 : ℝ)..1, tr.ηxx x t ^ 2) := by
    have hsum : A1 * (∫ x in (-1 : ℝ)..1, lreg.vxt x t ^ 2) +
        A2 * (∫ x in (-1 : ℝ)..1, lreg.vx x t ^ 2) +
        A3 * (∫ x in (-1 : ℝ)..1, lreg.vxx x t ^ 2) +
        A4 * (∫ x in (-1 : ℝ)..1, tr.ηxx x t ^ 2) =
        ∫ x in (-1 : ℝ)..1, (A1 * lreg.vxt x t ^ 2 + A2 * lreg.vx x t ^ 2 +
          A3 * lreg.vxx x t ^ 2 + A4 * tr.ηxx x t ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have i1 : IntervalIntegrable (fun x ↦ A1 * lreg.vxt x t ^ 2) volume (-1) 1 :=
        intIccEul (by norm_num) (continuousOn_const.mul
          ((lreg.vxt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ hx ↦ ⟨hx, ht⟩).pow 2))
      have i2 : IntervalIntegrable (fun x ↦ A2 * lreg.vx x t ^ 2) volume (-1) 1 :=
        intIccEul (by norm_num) (continuousOn_const.mul
          ((lreg.vx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ hx ↦ ⟨hx, ht⟩).pow 2))
      have i3 : IntervalIntegrable (fun x ↦ A3 * lreg.vxx x t ^ 2) volume (-1) 1 :=
        intIccEul (by norm_num) (continuousOn_const.mul
          ((lreg.vxx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ hx ↦ ⟨hx, ht⟩).pow 2))
      have i4 : IntervalIntegrable (fun x ↦ A4 * tr.ηxx x t ^ 2) volume (-1) 1 :=
        intIccEul (by norm_num) (continuousOn_const.mul
          ((tr.ηxx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ hx ↦ ⟨hx, ht⟩).pow 2))
      rw [intervalIntegral.integral_add (i1.add i2 |>.add i3) i4,
        intervalIntegral.integral_add (i1.add i2) i3,
        intervalIntegral.integral_add i1 i2]
    rw [hsum]
    apply intervalIntegral.integral_mono_on (by norm_num)
      (intIccEul (by norm_num) (((tr.pull_domain_cont sol.uyt_cont).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun _ hx ↦ ⟨hx, ht⟩).pow 2 |>.mul
        (tr.ηx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hx ↦ ⟨hx, ht⟩)))
      (intIccEul (by norm_num) ((((continuousOn_const.mul
        ((lreg.vxt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hx ↦ ⟨hx, ht⟩).pow 2)).add (continuousOn_const.mul
        ((lreg.vx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hx ↦ ⟨hx, ht⟩).pow 2))).add (continuousOn_const.mul
        ((lreg.vxx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hx ↦ ⟨hx, ht⟩).pow 2))).add (continuousOn_const.mul
        ((tr.ηxx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hx ↦ ⟨hx, ht⟩).pow 2))))
    intro x hx
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
    have hη_pos := tr.ηx_pos hx ht
    have hη_ne : tr.ηx x t ≠ 0 := hη_pos.ne'
    have hinv : (tr.ηx x t)⁻¹ ≤ c₁ := by
      rw [inv_le_comm₀ hη_pos hc₁_pos, ← hc₁_eq]
      exact (lsol.jacobian_bounds hμ hx ht).1
    have hinv_nonneg : 0 ≤ (tr.ηx x t)⁻¹ := inv_nonneg.mpr hη_pos.le
    have hinv3 : ((tr.ηx x t)⁻¹) ^ 3 ≤ c₁ ^ 3 := pow_le_pow_left₀ hinv_nonneg hinv 3
    have hinv5 : ((tr.ηx x t)⁻¹) ^ 5 ≤ c₁ ^ 5 := pow_le_pow_left₀ hinv_nonneg hinv 5
    have hvxt_m := tr.vxt_eq_material hx ht
    have huyt_id : sol.uyt (tr.η x t) t =
        lreg.vxt x t / tr.ηx x t - lreg.vx x t ^ 2 / tr.ηx x t ^ 2 -
          lreg.v x t * lreg.vxx x t / tr.ηx x t ^ 2 +
          lreg.v x t * lreg.vx x t * tr.ηxx x t / tr.ηx x t ^ 3 := by
      dsimp only [lreg, toLagrangianRegularSol]
      rw [hvxt_m]
      field_simp
      ring
    have h4sq : sol.uyt (tr.η x t) t ^ 2 ≤
        4 * (lreg.vxt x t / tr.ηx x t) ^ 2 +
        4 * (lreg.vx x t ^ 2 / tr.ηx x t ^ 2) ^ 2 +
        4 * (lreg.v x t * lreg.vxx x t / tr.ηx x t ^ 2) ^ 2 +
        4 * (lreg.v x t * lreg.vx x t * tr.ηxx x t / tr.ηx x t ^ 3) ^ 2 := by
      rw [huyt_id]
      set p := lreg.vxt x t / tr.ηx x t
      set q := lreg.vx x t ^ 2 / tr.ηx x t ^ 2
      set r := lreg.v x t * lreg.vxx x t / tr.ηx x t ^ 2
      set s := lreg.v x t * lreg.vx x t * tr.ηxx x t / tr.ηx x t ^ 3
      linarith [sq_nonneg (p + q), sq_nonneg (r + s), sq_nonneg ((p - q) - (-r + s))]
    have hvx_sq := hvx_sq_bd x hx
    have hv_sq : lreg.v x t ^ 2 ≤ V_sup_sq := hv_sup_bd ht x hx
    have hexp1 : 1 ≤ Real.exp ((c₂ / 8) * t) := Real.one_le_exp (by positivity)
    have ht1 : 4 * (lreg.vxt x t / tr.ηx x t) ^ 2 * tr.ηx x t ≤ A1 * lreg.vxt x t ^ 2 := by
      have heq : 4 * (lreg.vxt x t / tr.ηx x t) ^ 2 * tr.ηx x t =
          (4 * (tr.ηx x t)⁻¹) * lreg.vxt x t ^ 2 := by field_simp
      rw [heq]
      dsimp only [A1]
      have hcoef : 4 * (tr.ηx x t)⁻¹ ≤ 4 * c₁ * Real.exp ((c₂ / 8) * t) := by
        have h1 := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 4)
        have h2 := mul_le_mul_of_nonneg_left hexp1 (by positivity : 0 ≤ 4 * c₁)
        linarith
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have ht2 : 4 * (lreg.vx x t ^ 2 / tr.ηx x t ^ 2) ^ 2 * tr.ηx x t ≤
        A2 * lreg.vx x t ^ 2 := by
      have heq : 4 * (lreg.vx x t ^ 2 / tr.ηx x t ^ 2) ^ 2 * tr.ηx x t =
          (4 * ((tr.ηx x t)⁻¹) ^ 3 * lreg.vx x t ^ 2) * lreg.vx x t ^ 2 := by field_simp
      rw [heq]
      dsimp only [A2]
      have hcoef : 4 * ((tr.ηx x t)⁻¹) ^ 3 * lreg.vx x t ^ 2 ≤
          4 * c₁ ^ 3 * (K_vx * Real.exp (-(c₂ / 4) * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv3 (by norm_num : (0 : ℝ) ≤ 4))
          hvx_sq (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have ht3 : 4 * (lreg.v x t * lreg.vxx x t / tr.ηx x t ^ 2) ^ 2 * tr.ηx x t ≤
        A3 * lreg.vxx x t ^ 2 := by
      have heq : 4 * (lreg.v x t * lreg.vxx x t / tr.ηx x t ^ 2) ^ 2 * tr.ηx x t =
          (4 * ((tr.ηx x t)⁻¹) ^ 3 * lreg.v x t ^ 2) * lreg.vxx x t ^ 2 := by field_simp
      rw [heq]
      dsimp only [A3]
      have hcoef : 4 * ((tr.ηx x t)⁻¹) ^ 3 * lreg.v x t ^ 2 ≤ 4 * c₁ ^ 3 * V_sup_sq :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv3 (by norm_num : (0 : ℝ) ≤ 4))
          hv_sq (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have ht4 : 4 * (lreg.v x t * lreg.vx x t * tr.ηxx x t / tr.ηx x t ^ 3) ^ 2 * tr.ηx x t ≤
        A4 * tr.ηxx x t ^ 2 := by
      have heq : 4 * (lreg.v x t * lreg.vx x t * tr.ηxx x t / tr.ηx x t ^ 3) ^ 2 * tr.ηx x t =
          4 * ((tr.ηx x t)⁻¹) ^ 5 * lreg.v x t ^ 2 * lreg.vx x t ^ 2 * tr.ηxx x t ^ 2 := by
        field_simp
      rw [heq]
      dsimp only [A4]
      have hprod_le : 4 * ((tr.ηx x t)⁻¹) ^ 5 * lreg.v x t ^ 2 * lreg.vx x t ^ 2 ≤
          4 * c₁ ^ 5 * V_sup_sq * (K_vx * Real.exp (-(c₂ / 4) * t)) := by
        have h12 : ((tr.ηx x t)⁻¹) ^ 5 * lreg.v x t ^ 2 ≤ c₁ ^ 5 * V_sup_sq :=
          mul_le_mul hinv5 hv_sq (sq_nonneg _) (pow_nonneg hc₁_pos.le 5)
        have h123 := mul_le_mul h12 hvx_sq (sq_nonneg _)
          (mul_nonneg (pow_nonneg hc₁_pos.le 5) hV_sup_nonneg)
        linarith
      exact mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
    have hpt1 : sol.uyt (tr.η x t) t ^ 2 * tr.ηx x t ≤
        4 * (lreg.vxt x t / tr.ηx x t) ^ 2 * tr.ηx x t +
        4 * (lreg.vx x t ^ 2 / tr.ηx x t ^ 2) ^ 2 * tr.ηx x t +
        4 * (lreg.v x t * lreg.vxx x t / tr.ηx x t ^ 2) ^ 2 * tr.ηx x t +
        4 * (lreg.v x t * lreg.vx x t * tr.ηxx x t / tr.ηx x t ^ 3) ^ 2 * tr.ηx x t := by
      have hm := mul_le_mul_of_nonneg_right h4sq hη_pos.le
      linarith
    exact hpt1.trans (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)
  have hvx_l2 : ∫ x in (-1 : ℝ)..1, lreg.vx x t ^ 2 ≤ (2 * K_vx) * Real.exp (-(c₂ / 4) * t) := by
    have h0 := lreg.vx_l2_exp_decay hμ hmom ht
    have hc1 : lsol.jacobianBound μ = c₁ := hc₁_eq
    rw [hc1, hK_vx_eq, hc₂_eq] at h0
    exact h0
  have hexp_sq_le : Real.exp (-(c₂ / 4) * t) * Real.exp (-(c₂ / 4) * t) ≤
      Real.exp (-(c₂ / 4) * t) := exp_neg_mul_self_le (by positivity) ht
  have hb2 : A2 * ∫ x in (-1 : ℝ)..1, lreg.vx x t ^ 2 ≤
      4 * c₁ ^ 3 * K_vx * (2 * K_vx) * Real.exp (-(c₂ / 4) * t) := by
    have h1 := mul_le_mul_of_nonneg_left hvx_l2 (by positivity : 0 ≤ A2)
    have h2 := mul_le_mul_of_nonneg_left hexp_sq_le
      (by positivity : 0 ≤ 4 * c₁ ^ 3 * K_vx * (2 * K_vx))
    have heq : A2 * ((2 * K_vx) * Real.exp (-(c₂ / 4) * t)) =
        4 * c₁ ^ 3 * K_vx * (2 * K_vx) *
          (Real.exp (-(c₂ / 4) * t) * Real.exp (-(c₂ / 4) * t)) := by ring
    linarith
  have hb3 : A3 * ∫ x in (-1 : ℝ)..1, lreg.vxx x t ^ 2 ≤
      4 * c₁ ^ 3 * V_sup_sq * C_vxx * Real.exp (-(c₂ / 4) * t) := by
    have h1 := mul_le_mul_of_nonneg_left (hC_vxx_bd ht) (by positivity : 0 ≤ A3)
    have heq : A3 * (C_vxx * Real.exp (-(c₂ / 4) * t)) =
        4 * c₁ ^ 3 * V_sup_sq * C_vxx * Real.exp (-(c₂ / 4) * t) := by ring
    linarith
  have hb4 : A4 * ∫ x in (-1 : ℝ)..1, tr.ηxx x t ^ 2 ≤
      4 * c₁ ^ 5 * V_sup_sq * K_vx * C_eta ^ 2 * Real.exp (-(c₂ / 4) * t) := by
    have h1 : A4 * ∫ x in (-1 : ℝ)..1, tr.ηxx x t ^ 2 ≤ A4 * C_eta ^ 2 :=
      mul_le_mul_of_nonneg_left (hC_eta_bd ht) (by positivity : 0 ≤ A4)
    have heq : A4 * C_eta ^ 2 =
        4 * c₁ ^ 5 * V_sup_sq * K_vx * C_eta ^ 2 * Real.exp (-(c₂ / 4) * t) := by ring
    linarith
  have hA1_eq : A1 * ∫ x in (-1 : ℝ)..1, lreg.vxt x t ^ 2 =
      4 * c₁ * (Real.exp ((c₂ / 8) * t) * ∫ x in (-1 : ℝ)..1, lreg.vxt x t ^ 2) := by
    dsimp only [A1]; ring
  linarith

end LagrangianTrajectoryMap

/-! ### 6. Concrete Moving-Boundary Solution Witnesses -/

/-- Uniformly translating constant-density flow on the moving interval
$\Omega(t) = (-1 + u_c t, 1 + u_c t)$ as a concrete global solution of
`EulerianPressurelessSol`. -/
def uniformTranslatingEulerianSol (μ ρ_c u_c : ℝ) (hρ : 0 < ρ_c) :
    EulerianPressurelessSol μ (fun t ↦ -1 + u_c * t) (fun t ↦ 1 + u_c * t)
      (fun _ _ ↦ ρ_c) (fun _ _ ↦ u_c) where
  ρy _ _ := 0; ρt _ _ := 0; uy _ _ := 0; uyy _ _ := 0; ut _ _ := 0; uyt _ _ := 0
  a_lt_b _ := by linarith
  ρ_cont := continuousOn_const; ρy_cont := continuousOn_const; ρt_cont := continuousOn_const
  u_cont := continuousOn_const; uy_cont := continuousOn_const; uyy_cont := continuousOn_const
  ut_cont := continuousOn_const; uyt_cont := continuousOn_const
  hasDerivWithinAt_a_t _ := by
    simpa [mul_comm] using (((hasDerivAt_id _).const_mul u_c).const_add (-1)).hasDerivWithinAt
  hasDerivWithinAt_b_t _ := by
    simpa [mul_comm] using (((hasDerivAt_id _).const_mul u_c).const_add 1).hasDerivWithinAt
  hasDerivAt_ρ_y {_} _ {y} _ := hasDerivAt_const y ρ_c
  hasDerivAt_u_y {_} _ {y} _ := hasDerivAt_const y u_c
  hasDerivAt_uy_y {_} _ {y} _ := hasDerivAt_const y 0
  ρ_pos {_} _ {_} _ := hρ
  continuity_eq {_} _ {_} _ := by ring
  momentum_eq {_} _ {_} _ := by ring
  stress_free_left _ := by ring
  stress_free_right _ := by ring
  stress_free_dt_left _ := by ring
  stress_free_dt_right _ := by ring

/-- Lagrangian particle trajectory map $\eta(x, t) = x + u_c t$ for
`uniformTranslatingEulerianSol`. -/
def uniformTranslatingBridge (μ ρ_c u_c : ℝ) (hρ : 0 < ρ_c) :
    LagrangianTrajectoryMap (uniformTranslatingEulerianSol μ ρ_c u_c hρ) where
  η x t := x + u_c * t
  ηx _ _ := 1; ηxx _ _ := 0; vt _ _ := 0; vxt _ _ := 0; vtt _ _ := 0
  a_init := by simp
  b_init := by simp
  η_init {_} _ := by simp
  ηx_init _ := rfl; ηxx_init _ := rfl
  η_left _ := by ring
  η_right _ := by ring
  η_mem_domain {_} hx {_} _ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  ηx_pos {_} _ {_} _ := zero_lt_one
  mass_conservation {_} _ {_} _ := by ring
  η_cont := (continuous_fst.add (continuous_const.mul continuous_snd)).continuousOn
  ηx_cont := continuousOn_const; ηxx_cont := continuousOn_const
  vt_cont := continuousOn_const; vxt_cont := continuousOn_const
  vtt_cont := continuousOn_const
  hasDerivAt_η_x {t} _ {x} _ := by simpa using (hasDerivAt_id x).add_const (u_c * t)
  hasDerivAt_ηx_x {_} _ {x} _ := hasDerivAt_const x 1
  hasDerivAt_vt_x {_} _ {x} _ := hasDerivAt_const x 0
  hasDerivWithinAt_η_t {x} _ {t} _ := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul u_c).const_add x).hasDerivWithinAt
  hasDerivWithinAt_ηx_t {_} _ {t} _ := by
    dsimp only [uniformTranslatingEulerianSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (1 : ℝ)
  hasDerivWithinAt_ηxx_t {_} _ {t} _ := by
    dsimp only [uniformTranslatingEulerianSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)
  hasDerivWithinAt_v_t {_} _ {t} _ := hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) u_c
  hasDerivWithinAt_vx_t {_} _ {t} _ := by
    dsimp only [uniformTranslatingEulerianSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)
  hasDerivWithinAt_vt_t {_} _ {t} _ := hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) 0
  vt_eq_material {_} _ {_} _ := by dsimp only [uniformTranslatingEulerianSol]; ring
  vxt_eq_material {_} _ {_} _ := by dsimp only [uniformTranslatingEulerianSol]; ring

/-- Spatially inhomogeneous, time-dependent density profile
$\rho(y, t) = \rho_c + \delta\bigl(1 - (y - u_c t)^2\bigr)^2$ advected on the moving interval
$\Omega(t) = (-1 + u_c t, 1 + u_c t)$ (`\dot a = \dot b = u_c`). -/
@[expose] def inhomogeneousDensity (ρ_c δ u_c y t : ℝ) : ℝ :=
  ρ_c + δ * (1 - (y - u_c * t) ^ 2) ^ 2

@[simp] theorem inhomogeneousDensity_apply (ρ_c δ u_c y t : ℝ) :
    inhomogeneousDensity ρ_c δ u_c y t = ρ_c + δ * (1 - (y - u_c * t) ^ 2) ^ 2 := rfl

/-- Global strong solution of `EulerianPressurelessSol` with genuinely spatially inhomogeneous
density ($\rho_y \not\equiv 0$), genuinely time-dependent density ($\rho_t \not\equiv 0$), and
genuinely moving free boundaries ($\dot a(t) = \dot b(t) = u_c \ne 0$). -/
@[expose] def inhomogeneousTranslatingEulerianSol (μ ρ_c δ u_c : ℝ)
    (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) :
    EulerianPressurelessSol μ (fun t ↦ -1 + u_c * t) (fun t ↦ 1 + u_c * t)
      (inhomogeneousDensity ρ_c δ u_c) (fun _ _ ↦ u_c) where
  ρy y t := -4 * δ * (y - u_c * t) * (1 - (y - u_c * t) ^ 2)
  ρt y t := 4 * δ * u_c * (y - u_c * t) * (1 - (y - u_c * t) ^ 2)
  uy _ _ := 0; uyy _ _ := 0; ut _ _ := 0; uyt _ _ := 0
  a_lt_b _ := by linarith
  ρ_cont := by
    have hc : Continuous (inhomogeneousDensity ρ_c δ u_c).uncurry := by
      unfold Function.uncurry inhomogeneousDensity; fun_prop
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
  hasDerivWithinAt_a_t _ := by
    simpa [mul_comm] using (((hasDerivAt_id _).const_mul u_c).const_add (-1)).hasDerivWithinAt
  hasDerivWithinAt_b_t _ := by
    simpa [mul_comm] using (((hasDerivAt_id _).const_mul u_c).const_add 1).hasDerivWithinAt
  hasDerivAt_ρ_y {t} _ {y} _ := by
    dsimp only [inhomogeneousDensity]
    have h1 : HasDerivAt (fun z : ℝ ↦ z - u_c * t) 1 y := (hasDerivAt_id y).sub_const (u_c * t)
    have h2 : HasDerivAt (fun z : ℝ ↦ 1 - (z - u_c * t) ^ 2) (-2 * (y - u_c * t)) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub (h1.pow 2) using 1; ring
    convert ((h2.pow 2).const_mul δ).const_add ρ_c using 1; ring
  hasDerivAt_u_y {_} _ {y} _ := hasDerivAt_const y u_c
  hasDerivAt_uy_y {_} _ {y} _ := hasDerivAt_const y 0
  ρ_pos {t} _ {y} _ := by
    dsimp only [inhomogeneousDensity]
    have hnn : 0 ≤ δ * (1 - (y - u_c * t) ^ 2) ^ 2 := mul_nonneg hδ (sq_nonneg _)
    linarith
  continuity_eq {_} _ {_} _ := by dsimp only [inhomogeneousDensity]; ring
  momentum_eq {_} _ {_} _ := by dsimp only [inhomogeneousDensity]; ring
  stress_free_left _ := by ring
  stress_free_right _ := by ring
  stress_free_dt_left _ := by ring
  stress_free_dt_right _ := by ring

@[simp] theorem inhomogeneousTranslatingEulerianSol_uy_apply
    (μ ρ_c δ u_c : ℝ) (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) (y t : ℝ) :
    (inhomogeneousTranslatingEulerianSol μ ρ_c δ u_c hρ hδ).uy y t = 0 := rfl

@[simp] theorem inhomogeneousTranslatingEulerianSol_ut_apply
    (μ ρ_c δ u_c : ℝ) (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) (y t : ℝ) :
    (inhomogeneousTranslatingEulerianSol μ ρ_c δ u_c hρ hδ).ut y t = 0 := rfl

@[simp] theorem inhomogeneousTranslatingEulerianSol_uyt_apply
    (μ ρ_c δ u_c : ℝ) (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) (y t : ℝ) :
    (inhomogeneousTranslatingEulerianSol μ ρ_c δ u_c hρ hδ).uyt y t = 0 := rfl

/-- Lagrangian particle trajectory map $\eta(x, t) = x + u_c t$ for
`inhomogeneousTranslatingEulerianSol`. -/
@[expose] def inhomogeneousTranslatingBridge (μ ρ_c δ u_c : ℝ) (hρ : 0 < ρ_c) (hδ : 0 ≤ δ) :
    LagrangianTrajectoryMap (inhomogeneousTranslatingEulerianSol μ ρ_c δ u_c hρ hδ) where
  η x t := x + u_c * t
  ηx _ _ := 1; ηxx _ _ := 0; vt _ _ := 0; vxt _ _ := 0; vtt _ _ := 0
  a_init := by simp
  b_init := by simp
  η_init {_} _ := by simp
  ηx_init _ := rfl; ηxx_init _ := rfl
  η_left _ := by ring
  η_right _ := by ring
  η_mem_domain {_} hx {_} _ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  ηx_pos {_} _ {_} _ := zero_lt_one
  mass_conservation {_} _ {_} _ := by dsimp only [inhomogeneousDensity]; ring
  η_cont := (continuous_fst.add (continuous_const.mul continuous_snd)).continuousOn
  ηx_cont := continuousOn_const; ηxx_cont := continuousOn_const
  vt_cont := continuousOn_const; vxt_cont := continuousOn_const
  vtt_cont := continuousOn_const
  hasDerivAt_η_x {t} _ {x} _ := by simpa using (hasDerivAt_id x).add_const (u_c * t)
  hasDerivAt_ηx_x {_} _ {x} _ := hasDerivAt_const x 1
  hasDerivAt_vt_x {_} _ {x} _ := hasDerivAt_const x 0
  hasDerivWithinAt_η_t {x} _ {t} _ := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul u_c).const_add x).hasDerivWithinAt
  hasDerivWithinAt_ηx_t {_} _ {t} _ := by
    dsimp only [inhomogeneousTranslatingEulerianSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (1 : ℝ)
  hasDerivWithinAt_ηxx_t {_} _ {t} _ := by
    dsimp only [inhomogeneousTranslatingEulerianSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)
  hasDerivWithinAt_v_t {_} _ {t} _ := hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) u_c
  hasDerivWithinAt_vx_t {_} _ {t} _ := by
    dsimp only [inhomogeneousTranslatingEulerianSol]
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)
  hasDerivWithinAt_vt_t {_} _ {t} _ := hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) 0
  vt_eq_material {_} _ {_} _ := by dsimp only [inhomogeneousTranslatingEulerianSol]; ring
  vxt_eq_material {_} _ {_} _ := by dsimp only [inhomogeneousTranslatingEulerianSol]; ring

/-- For $\delta > 0$ and $u_c \ne 0$, `inhomogeneousTranslatingEulerianSol` has genuinely
non-constant density ($\rho_y(1/2, 0) \ne 0$), genuinely time-dependent density
($\rho_t(1/2, 0) \ne 0$), and genuinely moving free boundaries ($\dot a = \dot b = u_c \ne 0$). -/
theorem inhomogeneousTranslating_nontrivial {μ ρ_c δ u_c : ℝ}
    (hρ : 0 < ρ_c) (hδ : 0 < δ) (huc : u_c ≠ 0) :
    (inhomogeneousTranslatingEulerianSol μ ρ_c δ u_c hρ hδ.le).ρy (1 / 2) 0 ≠ 0 ∧
    (inhomogeneousTranslatingEulerianSol μ ρ_c δ u_c hρ hδ.le).ρt (1 / 2) 0 ≠ 0 ∧
    (∀ t ≥ 0, (-1 + u_c * (t + 1)) ≠ (-1 + u_c * t)) := by
  dsimp only [inhomogeneousTranslatingEulerianSol]
  refine ⟨?_, ?_, fun t _ h ↦ huc (by linarith)⟩
  · intro h; linarith
  · intro h
    have h1 : δ * u_c = 0 := by linarith
    exact (mul_eq_zero.mp h1).elim hδ.ne' huc

end
end Papers.arxiv_2504_05130
