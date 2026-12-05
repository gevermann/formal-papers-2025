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
public import Papers.arxiv_2504_05130.AlmostPressurelessFlow

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Almost-Pressureless Navier–Stokes–Fourier Flow: Higher-Order $H^2$ Regularity

Higher-order spatial regularity bounds for global solutions of the rescaled free-boundary
Navier–Stokes–Fourier system `\eqref{sys:NSF-flow}` in Lagrangian coordinates, supporting the
global Eulerian gradient-rate dissipation bounds in Theorem 2 of Xin Liu,
*Viscous pressureless flows with free boundary in one space dimension: The constant viscosity
case*, `arXiv:2504.05130`.

## Main Theorems

- `NSFLagrangianTrajectoryMap.mass_deriv_identity`: Differentiated Lagrangian mass conservation
  $\rho_y(\eta(x, t), t)\,\eta_x(x, t)^2 + \rho(\eta(x, t), t)\,\eta_{xx}(x, t) = \rho_y(x, 0)$.
- `NSFLagrangianTrajectoryMap.mu_vxx_eq` & `NSFLagrangianTrajectoryMap.kappa_Thetaxx_eq`:
  Pointwise expressions for $\mu\,v_{xx}$ and $\kappa\,\Theta_{xx}$ in terms of $\eta_{xx}$ and
  lower-order derivatives.
- `NSFLagrangianTrajectoryMap.etaxx_l2_bound`: Uniform-in-time $L^2(-1, 1)$ bound on $\eta_{xx}(t)$.
- `NSFLagrangianTrajectoryMap.vxx_l2_exp_decay` &
  `NSFLagrangianTrajectoryMap.Thetaxx_l2_exp_decay`: Exponential decay of $\|v_{xx}(t)\|_{L^2}^2$
  and $\|\Theta_{xx}(t)\|_{L^2}^2$ at rate $\mathfrak{c}_1$.
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccHr {f : ℝ → ℝ} {α β : ℝ} (hab : α ≤ β)
    (hf : ContinuousOn f (Set.Icc α β)) :
    IntervalIntegrable f volume α β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sliceHr {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma hasDerivWithinAt_hr_Icc {G Gt : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hGt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gt p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hG_deriv : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → ∀ (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun r ↦ G x r) (Gt x t) (Set.Ici 0) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (-1 : ℝ)..1, G x t)
      (∫ x in (-1 : ℝ)..1, Gt x t₀) (Set.Ici 0) t₀ :=
  hasDerivWithinAt_integral_Icc
    (F := fun r x ↦ G x r) (Ft := fun r x ↦ Gt x r)
    (fun _ hr ↦ sliceHr hG_cont hr)
    (hGt_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ h ↦ ⟨h.2, h.1⟩)
    (fun t ht x hx ↦ hG_deriv x hx t ht) ht₀

private lemma sup_bound_Icc_hr {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ M := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hf.norm
  refine ⟨|f x₀|, abs_nonneg _, fun x hx ↦ ?_⟩
  simpa using hx₀ hx

private lemma slice_dom_hr {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (movingDomain a b)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun y ↦ f y t) (Set.Icc (a t) (b t)) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hy ↦ ⟨ht, hy⟩

namespace NSFLagrangianTrajectoryMap

variable {μ κ M : ℝ} {a b : ℝ → ℝ} {ρ u θ : ℝ → ℝ → ℝ}
  {sol : EulerianNSFSol μ κ M a b ρ u θ} (tr : NSFLagrangianTrajectoryMap sol)

private lemma comp_η_x_hr {f : ℝ → ℝ} {f' : ℝ} {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hf : HasDerivAt f f' (tr.η x t)) :
    HasDerivAt (fun z ↦ f (tr.η z t)) (f' * tr.ηx x t) x :=
  hf.comp x (tr.hasDerivAt_η_x ht hx)

/-- Spatial derivative of Lagrangian mass conservation:
$\rho_y(\eta(x, t), t)\,\eta_x(x, t)^2 + \rho(\eta(x, t), t)\,\eta_{xx}(x, t) = \rho_y(x, 0)$. -/
theorem mass_deriv_identity {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    sol.ρy (tr.η x t) t * tr.ηx x t ^ 2 + ρ (tr.η x t) t * tr.ηxx x t = sol.ρy x 0 := by
  have hm := tr.η_mem_domain hx ht
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  have hd_lhs : HasDerivAt (fun ξ ↦ ρ (tr.η ξ t) t * tr.ηx ξ t)
      ((sol.ρy (tr.η x t) t * tr.ηx x t) * tr.ηx x t + ρ (tr.η x t) t * tr.ηxx x t) x :=
    (comp_η_x_hr tr ht hx (sol.hasDerivAt_ρ_y ht hm)).mul (tr.hasDerivAt_ηx_x ht hx)
  have hd_rhs : HasDerivAt (fun ξ ↦ ρ ξ 0) (sol.ρy x 0) x :=
    sol.hasDerivAt_ρ_y le_rfl (hsub0 hx)
  have heq := (hd_lhs.congr_of_eventuallyEq
    (Filter.EventuallyEq.symm (tr.mass_conservation_nhds ht hx))).unique hd_rhs
  linarith [show (sol.ρy (tr.η x t) t * tr.ηx x t) * tr.ηx x t + ρ (tr.η x t) t * tr.ηxx x t =
    sol.ρy (tr.η x t) t * tr.ηx x t ^ 2 + ρ (tr.η x t) t * tr.ηxx x t by ring]

/-- Pointwise expression for $\mu\,v_{xx}(x, t)$ in terms of $\eta_{xx}(x, t)$ and
lower-order Lagrangian fields. -/
theorem mu_vxx_eq (hμ : 0 < μ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    let lsol := tr.toLagrangianNSFSol hμ
    μ * lsol.vxx x t =
      (μ * (lsol.vx x t / tr.ηx x t) -
        (1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t)) * tr.ηxx x t +
      tr.ηx x t * (ρ x 0 * tr.vt x t) +
      (1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t + ρ x 0 * lsol.Θx x t) := by
  intro lsol
  have hm := tr.η_mem_domain hx ht
  have hc := sol.continuity_eq ht hm
  have hmom := sol.momentum_eq ht hm
  have hmass := tr.mass_conservation hx ht
  have hmd := tr.mass_deriv_identity hx ht
  have hvt := tr.vt_eq_material hx ht
  have hη_ne : tr.ηx x t ≠ 0 := (tr.ηx_pos hx ht).ne'
  have hρ_eq : ρ (tr.η x t) t = ρ x 0 / tr.ηx x t := by
    rw [eq_div_iff hη_ne]; exact hmass
  have hρy_eq : sol.ρy (tr.η x t) t * tr.ηx x t ^ 2 =
      sol.ρy x 0 - (ρ x 0 / tr.ηx x t) * tr.ηxx x t := by
    rw [← hρ_eq]; linarith
  have hμuyy : μ * sol.uyy (tr.η x t) t =
      ρ (tr.η x t) t * tr.vt x t +
        (1 / M ^ 2) * (sol.ρy (tr.η x t) t * θ (tr.η x t) t +
          ρ (tr.η x t) t * sol.θy (tr.η x t) t) := by
    have hzero : u (tr.η x t) t * (sol.ρt (tr.η x t) t +
        (sol.ρy (tr.η x t) t * u (tr.η x t) t + ρ (tr.η x t) t * sol.uy (tr.η x t) t)) = 0 := by
      rw [hc, mul_zero]
    rw [hvt]
    linarith [hmom, hzero,
      show (sol.ρt (tr.η x t) t * u (tr.η x t) t + ρ (tr.η x t) t * sol.ut (tr.η x t) t) +
        (sol.ρy (tr.η x t) t * u (tr.η x t) t ^ 2 +
          2 * ρ (tr.η x t) t * u (tr.η x t) t * sol.uy (tr.η x t) t) =
        u (tr.η x t) t * (sol.ρt (tr.η x t) t +
          (sol.ρy (tr.η x t) t * u (tr.η x t) t + ρ (tr.η x t) t * sol.uy (tr.η x t) t)) +
        ρ (tr.η x t) t * (sol.ut (tr.η x t) t + sol.uy (tr.η x t) t * u (tr.η x t) t) by ring]
  dsimp only [lsol]
  simp only [toLagrangianNSFSol_vxx_apply, toLagrangianNSFSol_vx_apply, toLagrangianNSFSol_Θ_apply,
    toLagrangianNSFSol_Θx_apply]
  calc
    μ * (sol.uyy (tr.η x t) t * tr.ηx x t ^ 2 + sol.uy (tr.η x t) t * tr.ηxx x t)
        = (μ * sol.uyy (tr.η x t) t) * tr.ηx x t ^ 2 +
            μ * sol.uy (tr.η x t) t * tr.ηxx x t := by ring
    _ = (ρ (tr.η x t) t * tr.vt x t +
          (1 / M ^ 2) * (sol.ρy (tr.η x t) t * θ (tr.η x t) t +
            ρ (tr.η x t) t * sol.θy (tr.η x t) t)) * tr.ηx x t ^ 2 +
          μ * sol.uy (tr.η x t) t * tr.ηxx x t := by rw [hμuyy]
    _ = (ρ (tr.η x t) t * tr.ηx x t) * tr.ηx x t * tr.vt x t +
          (1 / M ^ 2) * ((sol.ρy (tr.η x t) t * tr.ηx x t ^ 2) * θ (tr.η x t) t +
            (ρ (tr.η x t) t * tr.ηx x t) * (sol.θy (tr.η x t) t * tr.ηx x t)) +
          μ * sol.uy (tr.η x t) t * tr.ηxx x t := by ring
    _ = ρ x 0 * tr.ηx x t * tr.vt x t +
          (1 / M ^ 2) * ((sol.ρy x 0 - (ρ x 0 / tr.ηx x t) * tr.ηxx x t) * θ (tr.η x t) t +
            ρ x 0 * (sol.θy (tr.η x t) t * tr.ηx x t)) +
          μ * sol.uy (tr.η x t) t * tr.ηxx x t := by rw [hmass, hρy_eq]
    _ = (μ * (sol.uy (tr.η x t) t * tr.ηx x t / tr.ηx x t) -
          1 / M ^ 2 * (ρ x 0 * θ (tr.η x t) t / tr.ηx x t)) * tr.ηxx x t +
        tr.ηx x t * (ρ x 0 * tr.vt x t) +
        1 / M ^ 2 * (sol.ρy x 0 * θ (tr.η x t) t +
          ρ x 0 * (sol.θy (tr.η x t) t * tr.ηx x t)) := by
          field_simp; ring

/-- Pointwise expression for $\kappa\,\Theta_{xx}(x, t)$ in terms of $\eta_{xx}(x, t)$ and
lower-order Lagrangian fields. -/
theorem kappa_Thetaxx_eq (hμ : 0 < μ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    let lsol := tr.toLagrangianNSFSol hμ
    κ * lsol.Θxx x t =
      κ * (lsol.Θx x t / tr.ηx x t) * tr.ηxx x t +
      tr.ηx x t * (ρ x 0 * tr.Θt x t +
        (1 / M ^ 2) * ρ x 0 * lsol.Θ x t * (lsol.vx x t / tr.ηx x t) -
        μ * (lsol.vx x t ^ 2 / tr.ηx x t)) := by
  intro lsol
  have hm := tr.η_mem_domain hx ht
  have hc := sol.continuity_eq ht hm
  have hth := sol.thermodynamics_eq ht hm
  have hmass := tr.mass_conservation hx ht
  have hΘt := tr.Θt_eq_material hx ht
  have hη_ne : tr.ηx x t ≠ 0 := (tr.ηx_pos hx ht).ne'
  have hκθyy : κ * sol.θyy (tr.η x t) t =
      ρ (tr.η x t) t * tr.Θt x t +
        (1 / M ^ 2) * ρ (tr.η x t) t * θ (tr.η x t) t * sol.uy (tr.η x t) t -
        μ * sol.uy (tr.η x t) t ^ 2 := by
    have hzero : θ (tr.η x t) t * (sol.ρt (tr.η x t) t +
        (sol.ρy (tr.η x t) t * u (tr.η x t) t + ρ (tr.η x t) t * sol.uy (tr.η x t) t)) = 0 := by
      rw [hc, mul_zero]
    rw [hΘt]
    linarith [hth, hzero,
      show (sol.ρt (tr.η x t) t * θ (tr.η x t) t + ρ (tr.η x t) t * sol.θt (tr.η x t) t) +
        (sol.ρy (tr.η x t) t * θ (tr.η x t) t * u (tr.η x t) t +
          ρ (tr.η x t) t * sol.θy (tr.η x t) t * u (tr.η x t) t +
          ρ (tr.η x t) t * θ (tr.η x t) t * sol.uy (tr.η x t) t) =
        θ (tr.η x t) t * (sol.ρt (tr.η x t) t +
          (sol.ρy (tr.η x t) t * u (tr.η x t) t + ρ (tr.η x t) t * sol.uy (tr.η x t) t)) +
        ρ (tr.η x t) t * (sol.θt (tr.η x t) t + sol.θy (tr.η x t) t * u (tr.η x t) t) by ring]
  dsimp only [lsol]
  simp only [toLagrangianNSFSol_Θxx_apply, toLagrangianNSFSol_Θx_apply, toLagrangianNSFSol_Θ_apply,
    toLagrangianNSFSol_vx_apply]
  calc
    κ * (sol.θyy (tr.η x t) t * tr.ηx x t ^ 2 + sol.θy (tr.η x t) t * tr.ηxx x t)
        = (κ * sol.θyy (tr.η x t) t) * tr.ηx x t ^ 2 +
            κ * sol.θy (tr.η x t) t * tr.ηxx x t := by ring
    _ = (ρ (tr.η x t) t * tr.Θt x t +
          (1 / M ^ 2) * ρ (tr.η x t) t * θ (tr.η x t) t * sol.uy (tr.η x t) t -
          μ * sol.uy (tr.η x t) t ^ 2) * tr.ηx x t ^ 2 +
          κ * sol.θy (tr.η x t) t * tr.ηxx x t := by rw [hκθyy]
    _ = tr.ηx x t * ((ρ (tr.η x t) t * tr.ηx x t) * tr.Θt x t +
          (1 / M ^ 2) * (ρ (tr.η x t) t * tr.ηx x t) * θ (tr.η x t) t * sol.uy (tr.η x t) t -
          μ * (tr.ηx x t * sol.uy (tr.η x t) t ^ 2)) +
          κ * sol.θy (tr.η x t) t * tr.ηxx x t := by ring
    _ = κ * (sol.θy (tr.η x t) t * tr.ηx x t / tr.ηx x t) * tr.ηxx x t +
        tr.ηx x t * (ρ x 0 * tr.Θt x t +
          1 / M ^ 2 * ρ x 0 * θ (tr.η x t) t *
            (sol.uy (tr.η x t) t * tr.ηx x t / tr.ηx x t) -
          μ * ((sol.uy (tr.η x t) t * tr.ηx x t) ^ 2 / tr.ηx x t)) := by
          rw [hmass]; field_simp; ring

private lemma three_sq_sum_le {c₃ d_max B M_ρy K_Θx : ℝ}
    (hc₃ : 0 ≤ c₃) (hd : 0 ≤ d_max) (hB : 0 ≤ B) (hM : 0 ≤ M_ρy) (hK : 0 ≤ K_Θx) :
    3 * (4 * c₃ ^ 2 * d_max * B) + 3 * (4 * M_ρy ^ 2 * K_Θx) + 3 * (d_max ^ 2 * K_Θx) ≤
      (2 * (2 * c₃ * Real.sqrt (d_max * B) +
        M_ρy * Real.sqrt (4 * K_Θx) + d_max * Real.sqrt K_Θx)) ^ 2 := by
  set u1 := 2 * c₃ * Real.sqrt (d_max * B)
  set u2 := M_ρy * Real.sqrt (4 * K_Θx)
  set u3 := d_max * Real.sqrt K_Θx
  have hu1 : 0 ≤ u1 := by positivity
  have hu2 : 0 ≤ u2 := by positivity
  have hu3 : 0 ≤ u3 := by positivity
  have hs1 : u1 ^ 2 = 4 * c₃ ^ 2 * d_max * B := by
    dsimp only [u1]; rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hd hB)]; ring
  have hs2 : u2 ^ 2 = 4 * M_ρy ^ 2 * K_Θx := by
    dsimp only [u2]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hs3 : u3 ^ 2 = d_max ^ 2 * K_Θx := by
    dsimp only [u3]; rw [mul_pow, Real.sq_sqrt hK]
  nlinarith [mul_nonneg hu1 hu2, mul_nonneg hu1 hu3, mul_nonneg hu2 hu3]

private lemma etaxx_sup_bounds (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t → (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    let lsol := tr.toLagrangianNSFSol hμ
    let c₁ := lsol.nsfDecayRate μ κ
    let K_Θx := lsol.initialTempGradEnergy + (c₁ + 1) * B
    let K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
    (∫ x in (-1 : ℝ)..1, lsol.Θx x t ^ 2 ≤ K_Θx * Real.exp (-c₁ * t)) ∧
    (∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2 ≤ B * Real.exp (-c₁ * t)) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |lsol.Θ x t| ≤ Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |lsol.vx x t| ≤ Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t)) := by
  intro lsol c₁ K_Θx K_vx
  have hc₁_pos : 0 < c₁ := lsol.nsfDecayRate_pos hμ hκ
  have hM_pos : 0 < M := by linarith
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  have hK_vx_nn : 0 ≤ K_vx := by
    have := lsol.vxSupCoeff_pos hμ; have := lsol.initialTempGradEnergy_nonneg; positivity
  have hK_Θx_nn : 0 ≤ K_Θx := by
    have := lsol.initialTempGradEnergy_nonneg; positivity
  have hE_t := hE_le ht
  have hvx_sup_t : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      lsol.vx x t ^ 2 ≤ K_vx * Real.exp (-c₁ * t) := by
    intro x hx
    have h1 := lsol.vx_sq_le_vxSupBound hμ hκ (hap ht) hx ⟨ht, le_rfl⟩
    rw [LagrangianNSFSol.vxSupBound_def] at h1
    have hΘx_bd := lsol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ ht le_rfl
    have hvt_bd : Real.exp (c₁ * t) * ∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y t ^ 2 ≤ B := by
      dsimp only [lsol, c₁] at hE_t ⊢
      rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_t
      simp only [toLagrangianNSFSol_v_apply, toLagrangianNSFSol_vt_apply,
        toLagrangianNSFSol_Θ_apply, toLagrangianNSFSol_Θt_apply, toLagrangianNSFSol_vx_apply,
        toLagrangianNSFSol_vxt_apply, toLagrangianNSFSol_Θx_apply,
        toLagrangianNSFSol_Θxt_apply] at hE_t ⊢
      have p1 : 0 ≤ Real.exp ((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y t) t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
      have p2 : 0 ≤ Real.exp ((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, ρ y 0 * θ (tr.η y t) t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
      have p3 : 0 ≤ Real.exp ((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.Θt y t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
      have p4 : 0 ≤ ∫ s in (0 : ℝ)..t,
          Real.exp ((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * s) *
            ((∫ y in (-1 : ℝ)..1, (sol.uy (tr.η y s) s * tr.ηx y s) ^ 2) +
              (∫ y in (-1 : ℝ)..1, tr.vxt y s ^ 2)) :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
          (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
            (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
      have p5 : 0 ≤ ∫ s in (0 : ℝ)..t,
          Real.exp ((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * s) *
            ((∫ y in (-1 : ℝ)..1, (sol.θy (tr.η y s) s * tr.ηx y s) ^ 2) +
              (∫ y in (-1 : ℝ)..1, tr.Θxt y s ^ 2)) :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
          (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
            (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
      linarith
    have hM4_le : 1 / M ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hM
    have hΘx_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hexp_pos := Real.exp_pos (c₁ * t)
    have hexp_sup : Real.exp (c₁ * t) * lsol.vxSupBound μ M t ≤ K_vx := by
      rw [LagrangianNSFSol.vxSupBound_def]
      dsimp only [K_vx, K_Θx, c₁] at hΘx_bd hE_t ⊢
      have hm1 : (1 / M ^ 4) * (Real.exp (lsol.nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2) ≤
          lsol.initialTempGradEnergy + (lsol.nsfDecayRate μ κ + 1) * B := by
        have hprod_nn : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
            ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 :=
          mul_nonneg (Real.exp_pos _).le hΘx_nn
        have hc1p : 0 ≤ lsol.nsfDecayRate μ κ + 1 := by positivity
        nlinarith
      have hCvx := (lsol.vxSupCoeff_pos hμ).le
      nlinarith [show Real.exp (lsol.nsfDecayRate μ κ * t) *
          (lsol.vxSupCoeff μ * ((∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y t ^ 2) +
            (1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2)) =
          lsol.vxSupCoeff μ * (Real.exp (lsol.nsfDecayRate μ κ * t) *
            ∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y t ^ 2) +
          lsol.vxSupCoeff μ * ((1 / M ^ 4) * (Real.exp (lsol.nsfDecayRate μ κ * t) *
            ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2)) by ring]
    have hcancel : Real.exp (-c₁ * t) * (Real.exp (c₁ * t) * lsol.vx x t ^ 2) =
        lsol.vx x t ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -c₁ * t + c₁ * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith [show Real.exp (-c₁ * t) * (Real.exp (c₁ * t) * lsol.vx x t ^ 2) ≤
      Real.exp (-c₁ * t) * K_vx from mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left h1 hexp_pos.le).trans hexp_sup) (Real.exp_pos _).le,
      show Real.exp (-c₁ * t) * K_vx = K_vx * Real.exp (-c₁ * t) by ring]
  have hΘx_int_t : ∫ x in (-1 : ℝ)..1, lsol.Θx x t ^ 2 ≤ K_Θx * Real.exp (-c₁ * t) := by
    have hΘx_bd := lsol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ ht le_rfl
    have hexp_pos := Real.exp_pos (c₁ * t)
    have h1 : Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, lsol.Θx x t ^ 2 ≤ K_Θx := by
      dsimp only [K_Θx, c₁] at hΘx_bd ⊢; nlinarith
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-c₁ * t)).le
    have hcancel : Real.exp (-c₁ * t) *
        (Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, lsol.Θx x t ^ 2) =
        ∫ x in (-1 : ℝ)..1, lsol.Θx x t ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -c₁ * t + c₁ * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith [show Real.exp (-c₁ * t) * K_Θx = K_Θx * Real.exp (-c₁ * t) by ring]
  have hvt_int_t : ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2 ≤ B * Real.exp (-c₁ * t) := by
    have hexp_pos := Real.exp_pos (c₁ * t)
    have h1 : Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2 ≤ B := by
      dsimp only [lsol, c₁] at hE_t ⊢
      rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_t
      simp only [toLagrangianNSFSol_v_apply, toLagrangianNSFSol_vt_apply,
        toLagrangianNSFSol_Θ_apply, toLagrangianNSFSol_Θt_apply, toLagrangianNSFSol_vx_apply,
        toLagrangianNSFSol_vxt_apply, toLagrangianNSFSol_Θx_apply,
        toLagrangianNSFSol_Θxt_apply] at hE_t ⊢
      have p1 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y t) t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
      have p2 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, ρ y 0 * θ (tr.η y t) t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
      have p3 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.Θt y t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
      have p4 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
          ((∫ y in (-1 : ℝ)..1, (sol.uy (tr.η y s) s * tr.ηx y s) ^ 2) +
            (∫ y in (-1 : ℝ)..1, tr.vxt y s ^ 2)) :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
          (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
            (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
      have p5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
          ((∫ y in (-1 : ℝ)..1, (sol.θy (tr.η y s) s * tr.ηx y s) ^ 2) +
            (∫ y in (-1 : ℝ)..1, tr.Θxt y s ^ 2)) :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
          (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
            (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
      linarith
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-c₁ * t)).le
    have hcancel : Real.exp (-c₁ * t) *
        (Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2) =
        ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x t ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -c₁ * t + c₁ * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith [show Real.exp (-c₁ * t) * B = B * Real.exp (-c₁ * t) by ring]
  have hΘ_sup : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |lsol.Θ x t| ≤ Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) := by
    intro x hx
    have hsup := dirichlet_sup_sq_le_two_mul_integral_deriv_sq
      (fun _ hy ↦ lsol.hasDerivAt_Θ_x ht hy) (sliceHr lsol.Θx_cont ht)
      (lsol.Θ_bc_left ht) hx
    have hsq1 : lsol.Θ x t ^ 2 ≤ (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) ^ 2 := by
      have h1 : Real.sqrt (2 * K_Θx) ^ 2 = 2 * K_Θx := Real.sq_sqrt (by positivity)
      have h2 : Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h3 : (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) ^ 2 =
          (2 * K_Θx) * Real.exp (-c₁ * t) := by
        rw [mul_pow, h1, h2]
      linarith
    have habs_sq : |lsol.Θ x t| ^ 2 ≤ (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) ^ 2 := by
      rwa [sq_abs]
    have hprod_nn : 0 ≤ Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) := by positivity
    nlinarith [abs_nonneg (lsol.Θ x t), hprod_nn]
  have hvx_abs : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |lsol.vx x t| ≤ Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) := by
    intro x hx
    have hsq1 : |lsol.vx x t| ^ 2 ≤ (Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hK_vx_nn,
        show Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) by
          rw [sq, ← Real.exp_add]; congr 1; ring]
      exact hvx_sup_t x hx
    have hprod_nn : 0 ≤ Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) := by positivity
    nlinarith [abs_nonneg (lsol.vx x t), hprod_nn]
  exact ⟨hΘx_int_t, hvt_int_t, hΘ_sup, hvx_abs⟩

private lemma etaxx_diff_ineq (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    {B : ℝ} (hB_nn : 0 ≤ B)
    {M_ρy : ℝ} (hM_ρy_nn : 0 ≤ M_ρy)
    (hM_ρy_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.ρy x 0| ≤ M_ρy)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t → (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤ B) :
    let lsol := tr.toLagrangianNSFSol hμ
    let c₃ := lsol.nsfJacobianBound μ
    let c₁ := lsol.nsfDecayRate μ κ
    let K_Θx := lsol.initialTempGradEnergy + (c₁ + 1) * B
    let K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
    let C_α := c₃ * (μ * Real.sqrt K_vx + lsol.maxDensity * Real.sqrt (2 * K_Θx))
    let C_β := 2 * (2 * c₃ * Real.sqrt (lsol.maxDensity * B) +
      M_ρy * Real.sqrt (4 * K_Θx) + lsol.maxDensity * Real.sqrt K_Θx)
    ∀ {t : ℝ}, 0 ≤ t →
      μ * (∫ x in (-1 : ℝ)..1, tr.ηxx x t * lsol.vxx x t) ≤
        (C_α * Real.exp (-(c₁ / 2) * t)) *
          (∫ x in (-1 : ℝ)..1, tr.ηxx x t ^ 2) +
        (C_β * Real.exp (-(c₁ / 2) * t)) *
          Real.sqrt (∫ x in (-1 : ℝ)..1, tr.ηxx x t ^ 2) := by
  intro lsol c₃ c₁ K_Θx K_vx C_α C_β t ht
  have hc₃_pos : 0 < c₃ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < c₁ := lsol.nsfDecayRate_pos hμ hκ
  have hM_pos : 0 < M := by linarith
  have hM2_ge : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  have hK_vx_nn : 0 ≤ K_vx := by
    have := lsol.vxSupCoeff_pos hμ; have := lsol.initialTempGradEnergy_nonneg; positivity
  have hK_Θx_nn : 0 ≤ K_Θx := by
    have := lsol.initialTempGradEnergy_nonneg; positivity
  let α : ℝ → ℝ := fun s ↦ C_α * Real.exp (-(c₁ / 2) * s)
  let β : ℝ → ℝ := fun s ↦ C_β * Real.exp (-(c₁ / 2) * s)
  let F : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, tr.ηxx x s ^ 2
  have hF_nn : ∀ s ≥ 0, 0 ≤ F s := fun _ _ ↦
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  obtain ⟨hΘx_int_t, hvt_int_t, hΘ_sup, hvx_abs⟩ :=
    tr.etaxx_sup_bounds hμ hκ hM hB_nn hap hE_le ht
  have hsplit : μ * (∫ x in (-1 : ℝ)..1, tr.ηxx x t * lsol.vxx x t) =
      ∫ x in (-1 : ℝ)..1, tr.ηxx x t * (μ * lsol.vxx x t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _; ring
  rw [hsplit]
  have h_α_pt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      tr.ηxx x t * ((μ * (lsol.vx x t / tr.ηx x t) -
        (1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t)) * tr.ηxx x t) ≤
      α t * tr.ηxx x t ^ 2 := by
    intro x hx
    obtain ⟨_, _, _, hinv_x⟩ := lsol.jacobian_bounds_of_apriori hμ hκ (hap ht) hx ⟨ht, le_rfl⟩
    have hη_pos := tr.ηx_pos hx ht
    have hρ_le := lsol.le_maxDensity hx
    have hρ_nn := (sol.ρ_pos le_rfl (hsub0 hx)).le
    have hcoef : |μ * (lsol.vx x t / tr.ηx x t) -
        (1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t)| ≤ α t := by
      have h1 := abs_sub (μ * (lsol.vx x t / tr.ηx x t))
        ((1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t))
      have h2 : |μ * (lsol.vx x t / tr.ηx x t)| ≤
          c₃ * μ * Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) := by
        rw [abs_mul, abs_of_pos hμ, abs_div, abs_of_pos hη_pos, div_eq_mul_inv]
        have hm1 : |lsol.vx x t| * (tr.ηx x t)⁻¹ ≤
            (Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t)) * c₃ :=
          mul_le_mul (hvx_abs x hx) hinv_x (inv_nonneg.mpr hη_pos.le) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hm1 hμ.le
        linarith [show μ * (Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) * c₃) =
          c₃ * μ * Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) by ring]
      have h3 : |(1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t)| ≤
          c₃ * lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / M ^ 2),
          abs_div, abs_mul, abs_of_nonneg hρ_nn, abs_of_pos hη_pos,
          div_eq_mul_inv, div_eq_mul_inv]
        have h1M : 1 / M ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hM2_ge
        have hm1 : ρ x 0 * |lsol.Θ x t| * (tr.ηx x t)⁻¹ ≤
            lsol.maxDensity * (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) * c₃ :=
          mul_le_mul (mul_le_mul hρ_le (hΘ_sup x hx) (abs_nonneg _) lsol.maxDensity_pos.le)
            hinv_x (inv_nonneg.mpr hη_pos.le)
            (mul_nonneg lsol.maxDensity_pos.le (by positivity))
        have hm2 : (1 / M ^ 2) * (ρ x 0 * |lsol.Θ x t| * (tr.ηx x t)⁻¹) ≤
            1 * (lsol.maxDensity * (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) * c₃) :=
          mul_le_mul h1M hm1 (by positivity) zero_le_one
        rw [one_div] at hm2
        linarith [show 1 * (M ^ 2)⁻¹ * (ρ x 0 * |lsol.Θ x t| * (tr.ηx x t)⁻¹) =
            (M ^ 2)⁻¹ * (ρ x 0 * |lsol.Θ x t| * (tr.ηx x t)⁻¹) by ring,
          show 1 * (lsol.maxDensity * (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) * c₃) =
            c₃ * lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) by ring]
      dsimp only [α, C_α]
      linarith [show c₃ * (μ * Real.sqrt K_vx + lsol.maxDensity * Real.sqrt (2 * K_Θx)) *
        Real.exp (-(c₁ / 2) * t) =
        c₃ * μ * Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) +
        c₃ * lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) by ring]
    have hsq_eq : tr.ηxx x t * ((μ * (lsol.vx x t / tr.ηx x t) -
        (1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t)) * tr.ηxx x t) =
        (μ * (lsol.vx x t / tr.ηx x t) -
          (1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t)) * tr.ηxx x t ^ 2 := by ring
    rw [hsq_eq]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hcoef) (sq_nonneg _)
  let g_src : ℝ → ℝ := fun x ↦
    tr.ηx x t * (ρ x 0 * tr.vt x t) +
    (1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t + ρ x 0 * lsol.Θx x t)
  have hg_cont : ContinuousOn g_src (Set.Icc (-1) 1) :=
    ((sliceHr tr.ηx_cont ht).mul (lsol.ρ₀_cont.mul (sliceHr tr.vt_cont ht))).add
      (continuousOn_const.mul
        ((((slice_dom_hr sol.ρy_cont le_rfl).mono hsub0).mul (sliceHr lsol.Θ_cont ht)).add
          (lsol.ρ₀_cont.mul (sliceHr lsol.Θx_cont ht))))
  have hpt_all : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      tr.ηxx x t * (μ * lsol.vxx x t) ≤ α t * tr.ηxx x t ^ 2 + tr.ηxx x t * g_src x := by
    intro x hx
    rw [tr.mu_vxx_eq hμ hx ht]
    dsimp only [g_src]
    linarith [h_α_pt x hx, show tr.ηxx x t * ((μ * (lsol.vx x t / tr.ηx x t) -
        1 / M ^ 2 * (ρ x 0 * lsol.Θ x t / tr.ηx x t)) * tr.ηxx x t +
      tr.ηx x t * (ρ x 0 * tr.vt x t) +
      1 / M ^ 2 * (sol.ρy x 0 * lsol.Θ x t + ρ x 0 * lsol.Θx x t)) =
      tr.ηxx x t * ((μ * (lsol.vx x t / tr.ηx x t) -
        1 / M ^ 2 * (ρ x 0 * lsol.Θ x t / tr.ηx x t)) * tr.ηxx x t) +
      tr.ηxx x t * (tr.ηx x t * (ρ x 0 * tr.vt x t) +
        1 / M ^ 2 * (sol.ρy x 0 * lsol.Θ x t + ρ x 0 * lsol.Θx x t)) by ring]
  have hint1 := intervalIntegral.integral_mono_on (by norm_num)
    (intIccHr (by norm_num) ((sliceHr tr.ηxx_cont ht).mul
      (continuousOn_const.mul (sliceHr lsol.vxx_cont ht))))
    (intIccHr (by norm_num) ((continuousOn_const.mul ((sliceHr tr.ηxx_cont ht).pow 2)).add
      ((sliceHr tr.ηxx_cont ht).mul hg_cont))) hpt_all
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hint1
  have hc_a : ContinuousOn (fun x ↦ α t * tr.ηxx x t ^ 2) (Set.Icc (-1) 1) :=
    continuousOn_const.mul ((sliceHr tr.ηxx_cont ht).pow 2)
  have hadd1 := intervalIntegral.integral_add
    (intIccHr (by norm_num) hc_a)
    (intIccHr (by norm_num) ((sliceHr tr.ηxx_cont ht).mul hg_cont))
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hadd1
  rw [hadd1, intervalIntegral.integral_const_mul] at hint1
  have hcs := sq_integral_mul_le_integral_sq_mul (by norm_num : (-1 : ℝ) ≤ 1)
    (sliceHr tr.ηxx_cont ht) hg_cont
  have hg_l2 : ∫ x in (-1 : ℝ)..1, g_src x ^ 2 ≤ β t ^ 2 := by
    have hg_pt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        g_src x ^ 2 ≤
          3 * (tr.ηx x t * (ρ x 0 * tr.vt x t)) ^ 2 +
          3 * ((1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t)) ^ 2 +
          3 * ((1 / M ^ 2) * (ρ x 0 * lsol.Θx x t)) ^ 2 := by
      intro x _
      dsimp only [g_src]
      set p := tr.ηx x t * (ρ x 0 * tr.vt x t)
      set q := (1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t)
      set r := (1 / M ^ 2) * (ρ x 0 * lsol.Θx x t)
      linarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (q - r),
        show (p + (q + r)) ^ 2 =
          3 * p ^ 2 + 3 * q ^ 2 + 3 * r ^ 2 -
            ((p - q) ^ 2 + (p - r) ^ 2 + (q - r) ^ 2) by ring]
    have hc_g1 : ContinuousOn (fun x ↦ 3 * (tr.ηx x t * (ρ x 0 * tr.vt x t)) ^ 2)
        (Set.Icc (-1) 1) :=
      continuousOn_const.mul
        (((sliceHr tr.ηx_cont ht).mul (lsol.ρ₀_cont.mul (sliceHr tr.vt_cont ht))).pow 2)
    have hc_g2 : ContinuousOn (fun x ↦ 3 * ((1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t)) ^ 2)
        (Set.Icc (-1) 1) :=
      continuousOn_const.mul ((continuousOn_const.mul
        (((slice_dom_hr sol.ρy_cont le_rfl).mono hsub0).mul (sliceHr lsol.Θ_cont ht))).pow 2)
    have hc_g3 : ContinuousOn (fun x ↦ 3 * ((1 / M ^ 2) * (ρ x 0 * lsol.Θx x t)) ^ 2)
        (Set.Icc (-1) 1) :=
      continuousOn_const.mul ((continuousOn_const.mul
        (lsol.ρ₀_cont.mul (sliceHr lsol.Θx_cont ht))).pow 2)
    have hint_g := intervalIntegral.integral_mono_on (by norm_num)
      (intIccHr (by norm_num) (hg_cont.pow 2))
      (intIccHr (by norm_num) ((hc_g1.add hc_g2).add hc_g3)) hg_pt
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hint_g
    have hadd_g1 := intervalIntegral.integral_add
      (intIccHr (by norm_num) (hc_g1.add hc_g2))
      (intIccHr (by norm_num) hc_g3)
    have hadd_g2 := intervalIntegral.integral_add
      (intIccHr (by norm_num) hc_g1)
      (intIccHr (by norm_num) hc_g2)
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hadd_g1 hadd_g2
    rw [hadd_g1, hadd_g2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_g
    have ht1 : ∫ x in (-1 : ℝ)..1, (tr.ηx x t * (ρ x 0 * tr.vt x t)) ^ 2 ≤
        4 * c₃ ^ 2 * lsol.maxDensity * B * Real.exp (-c₁ * t) := by
      have hpt1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          (tr.ηx x t * (ρ x 0 * tr.vt x t)) ^ 2 ≤
            (4 * c₃ ^ 2 * lsol.maxDensity) * (ρ x 0 * tr.vt x t ^ 2) := by
        intro x hx
        obtain ⟨_, hη_x_hi, _, _⟩ := lsol.jacobian_bounds_of_apriori hμ hκ (hap ht) hx ⟨ht, le_rfl⟩
        have hη_pos := tr.ηx_pos hx ht
        have hρ_le := lsol.le_maxDensity hx
        have hρ_nn := (sol.ρ_pos le_rfl (hsub0 hx)).le
        have hη_sq : tr.ηx x t ^ 2 ≤ 4 * c₃ ^ 2 := by
          have := pow_le_pow_left₀ hη_pos.le hη_x_hi 2
          linarith [show (2 * c₃) ^ 2 = 4 * c₃ ^ 2 by ring]
        have hm1 : tr.ηx x t ^ 2 * ρ x 0 ≤ 4 * c₃ ^ 2 * lsol.maxDensity :=
          mul_le_mul hη_sq hρ_le hρ_nn (by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hρ_nn (sq_nonneg (tr.vt x t)))
        linarith [show (tr.ηx x t * (ρ x 0 * tr.vt x t)) ^ 2 =
          (tr.ηx x t ^ 2 * ρ x 0) * (ρ x 0 * tr.vt x t ^ 2) by ring]
      have hm := intervalIntegral.integral_mono_on (by norm_num)
        (intIccHr (by norm_num) (((sliceHr tr.ηx_cont ht).mul
          (lsol.ρ₀_cont.mul (sliceHr tr.vt_cont ht))).pow 2))
        (intIccHr (by norm_num) (continuousOn_const.mul
          (lsol.ρ₀_cont.mul ((sliceHr tr.vt_cont ht).pow 2)))) hpt1
      dsimp only [Pi.mul_apply, Pi.pow_apply] at hm
      rw [intervalIntegral.integral_const_mul] at hm
      have hm2 := mul_le_mul_of_nonneg_left hvt_int_t
        (by have := lsol.maxDensity_pos; positivity : 0 ≤ 4 * c₃ ^ 2 * lsol.maxDensity)
      linarith [show (4 * c₃ ^ 2 * lsol.maxDensity) * (B * Real.exp (-c₁ * t)) =
        4 * c₃ ^ 2 * lsol.maxDensity * B * Real.exp (-c₁ * t) by ring]
    have ht2 : ∫ x in (-1 : ℝ)..1, ((1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t)) ^ 2 ≤
        4 * M_ρy ^ 2 * K_Θx * Real.exp (-c₁ * t) := by
      have hpt2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          ((1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t)) ^ 2 ≤
            M_ρy ^ 2 * (2 * K_Θx * Real.exp (-c₁ * t)) := by
        intro x hx
        have h1M : (1 / M ^ 2) ^ 2 ≤ 1 := by
          have hle : 1 / M ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hM2_ge
          exact pow_le_one₀ (by positivity) hle
        have hρy_sq : sol.ρy x 0 ^ 2 ≤ M_ρy ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_ρy_bd x hx) 2
        have hΘ_sq : lsol.Θ x t ^ 2 ≤ 2 * K_Θx * Real.exp (-c₁ * t) := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hΘ_sup x hx) 2
          rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity),
            show Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) by
              rw [sq, ← Real.exp_add]; congr 1; ring] at this
          exact this
        have hm1 := mul_le_mul hρy_sq hΘ_sq (sq_nonneg _) (sq_nonneg M_ρy)
        have hm2 := mul_le_mul_of_nonneg_right h1M
          (mul_nonneg (sq_nonneg (sol.ρy x 0)) (sq_nonneg (lsol.Θ x t)))
        linarith [show ((1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t)) ^ 2 =
          (1 / M ^ 2) ^ 2 * (sol.ρy x 0 ^ 2 * lsol.Θ x t ^ 2) by ring]
      have hm := intervalIntegral.integral_mono_on (by norm_num)
        (intIccHr (by norm_num) ((continuousOn_const.mul
          (((slice_dom_hr sol.ρy_cont le_rfl).mono hsub0).mul (sliceHr lsol.Θ_cont ht))).pow 2))
        intervalIntegrable_const hpt2
      dsimp only [Pi.mul_apply, Pi.pow_apply] at hm
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith [show (1 - (-1 : ℝ)) * (M_ρy ^ 2 * (2 * K_Θx * Real.exp (-c₁ * t))) =
        4 * M_ρy ^ 2 * K_Θx * Real.exp (-c₁ * t) by ring]
    have ht3 : ∫ x in (-1 : ℝ)..1, ((1 / M ^ 2) * (ρ x 0 * lsol.Θx x t)) ^ 2 ≤
        lsol.maxDensity ^ 2 * K_Θx * Real.exp (-c₁ * t) := by
      have hpt3 : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          ((1 / M ^ 2) * (ρ x 0 * lsol.Θx x t)) ^ 2 ≤
            lsol.maxDensity ^ 2 * lsol.Θx x t ^ 2 := by
        intro x hx
        have h1M : (1 / M ^ 2) ^ 2 ≤ 1 := by
          have hle : 1 / M ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hM2_ge
          exact pow_le_one₀ (by positivity) hle
        have hρ_nn := (sol.ρ_pos le_rfl (hsub0 hx)).le
        have hρ_sq : ρ x 0 ^ 2 ≤ lsol.maxDensity ^ 2 :=
          pow_le_pow_left₀ hρ_nn (lsol.le_maxDensity hx) 2
        have hm1 := mul_le_mul_of_nonneg_right hρ_sq (sq_nonneg (lsol.Θx x t))
        have hm2 := mul_le_mul_of_nonneg_right h1M
          (mul_nonneg (sq_nonneg (ρ x 0)) (sq_nonneg (lsol.Θx x t)))
        linarith [show ((1 / M ^ 2) * (ρ x 0 * lsol.Θx x t)) ^ 2 =
          (1 / M ^ 2) ^ 2 * (ρ x 0 ^ 2 * lsol.Θx x t ^ 2) by ring]
      have hm := intervalIntegral.integral_mono_on (by norm_num)
        (intIccHr (by norm_num) ((continuousOn_const.mul
          (lsol.ρ₀_cont.mul (sliceHr lsol.Θx_cont ht))).pow 2))
        (intIccHr (by norm_num) (continuousOn_const.mul ((sliceHr lsol.Θx_cont ht).pow 2))) hpt3
      dsimp only [Pi.mul_apply, Pi.pow_apply] at hm
      rw [intervalIntegral.integral_const_mul] at hm
      have hm2 := mul_le_mul_of_nonneg_left hΘx_int_t (sq_nonneg lsol.maxDensity)
      linarith [show lsol.maxDensity ^ 2 * (K_Θx * Real.exp (-c₁ * t)) =
        lsol.maxDensity ^ 2 * K_Θx * Real.exp (-c₁ * t) by ring]
    have hβ_sq : β t ^ 2 =
        (2 * (2 * c₃ * Real.sqrt (lsol.maxDensity * B) +
          M_ρy * Real.sqrt (4 * K_Θx) + lsol.maxDensity * Real.sqrt K_Θx)) ^ 2 *
        Real.exp (-c₁ * t) := by
      dsimp only [β, C_β]
      rw [mul_pow, show Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) by
        rw [sq, ← Real.exp_add]; congr 1; ring]
    have h3_le := three_sq_sum_le hc₃_pos.le lsol.maxDensity_pos.le hB_nn
      hM_ρy_nn hK_Θx_nn
    have hm_exp := mul_le_mul_of_nonneg_right h3_le (Real.exp_pos (-c₁ * t)).le
    linarith
  have hint_g_le : ∫ x in (-1 : ℝ)..1, tr.ηxx x t * g_src x ≤ β t * Real.sqrt (F t) := by
    have hsq : (∫ x in (-1 : ℝ)..1, tr.ηxx x t * g_src x) ^ 2 ≤ (β t * Real.sqrt (F t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hF_nn t ht)]
      exact hcs.trans ((mul_le_mul_of_nonneg_left hg_l2 (hF_nn t ht)).trans_eq (mul_comm _ _))
    have hβ_nn : 0 ≤ β t := by dsimp only [β, C_β]; have := lsol.maxDensity_pos; positivity
    nlinarith [mul_nonneg hβ_nn (Real.sqrt_nonneg (F t))]
  dsimp only [α, β, F, c₁, lsol] at *
  linarith

/-- Explicit uniform $L^2(-1, 1)$ upper bound constant for $\eta_{xx}(t)$ parameterized by
$B \ge 0$ and $|\rho_y(\cdot, 0)| \le M_{\rho_y}$. -/
@[expose] def etaxxBoundConstNSF (hμ : 0 < μ) (κ B M_ρy : ℝ) : ℝ :=
  let lsol := tr.toLagrangianNSFSol hμ
  let c₃ := lsol.nsfJacobianBound μ
  let c₁ := lsol.nsfDecayRate μ κ
  let K_Θx := lsol.initialTempGradEnergy + (c₁ + 1) * B
  let K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
  let C_α := c₃ * (μ * Real.sqrt K_vx + lsol.maxDensity * Real.sqrt (2 * K_Θx))
  let C_β := 2 * (2 * c₃ * Real.sqrt (lsol.maxDensity * B) +
    M_ρy * Real.sqrt (4 * K_Θx) + lsol.maxDensity * Real.sqrt K_Θx)
  ((1 / μ) * (C_β * (2 / c₁))) * Real.exp ((1 / μ) * (C_α * (2 / c₁)))

/-- **Explicit uniform $L^2(-1, 1)$ bound on $\eta_{xx}(t)$** parameterized by $B \ge 0$ and
$|\rho_y(\cdot, 0)| \le M_{\rho_y}$. -/
theorem etaxx_l2_bound_of_rhoy_le (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    {B : ℝ} (hB_nn : 0 ≤ B)
    {M_ρy : ℝ} (hM_ρy_nn : 0 ≤ M_ρy)
    (hM_ρy_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.ρy x 0| ≤ M_ρy)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t → (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (-1 : ℝ)..1, tr.ηxx x t ^ 2 ≤ (tr.etaxxBoundConstNSF hμ κ B M_ρy) ^ 2 := by
  let lsol := tr.toLagrangianNSFSol hμ
  let c₃ := lsol.nsfJacobianBound μ
  let c₁ := lsol.nsfDecayRate μ κ
  have hc₃_pos : 0 < c₃ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < c₁ := lsol.nsfDecayRate_pos hμ hκ
  let K_Θx := lsol.initialTempGradEnergy + (c₁ + 1) * B
  let K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
  let C_α := c₃ * (μ * Real.sqrt K_vx + lsol.maxDensity * Real.sqrt (2 * K_Θx))
  let C_β := 2 * (2 * c₃ * Real.sqrt (lsol.maxDensity * B) +
    M_ρy * Real.sqrt (4 * K_Θx) + lsol.maxDensity * Real.sqrt K_Θx)
  have hC_α_nn : 0 ≤ C_α := by have := lsol.maxDensity_pos; positivity
  have hC_β_nn : 0 ≤ C_β := by have := lsol.maxDensity_pos; positivity
  let α : ℝ → ℝ := fun s ↦ C_α * Real.exp (-(c₁ / 2) * s)
  let β : ℝ → ℝ := fun s ↦ C_β * Real.exp (-(c₁ / 2) * s)
  let F : ℝ → ℝ := fun s ↦ ∫ x in (-1 : ℝ)..1, tr.ηxx x s ^ 2
  have hF_nn : ∀ s ≥ 0, 0 ≤ F s := fun _ _ ↦
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    have hcongr : ∫ x in (-1 : ℝ)..1, tr.ηxx x 0 ^ 2 = ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr; intro x _; dsimp only; rw [tr.ηxx_init x]; ring
    rw [hcongr, intervalIntegral.integral_zero]
  have hF_deriv : ∀ s ≥ 0,
      HasDerivWithinAt F (2 * ∫ x in (-1 : ℝ)..1, tr.ηxx x s * lsol.vxx x s) (Set.Ici 0) s := by
    intro s hs
    convert hasDerivWithinAt_hr_Icc
      (G := fun x r ↦ tr.ηxx x r ^ 2)
      (Gt := fun x r ↦ 2 * (tr.ηxx x r * lsol.vxx x r))
      (tr.ηxx_cont.pow 2)
      (continuousOn_const.mul (tr.ηxx_cont.mul lsol.vxx_cont))
      (fun x hx r hr ↦ by
        convert (tr.hasDerivWithinAt_ηxx_t hx hr).pow 2 using 1
        dsimp only [lsol]
        simp only [toLagrangianNSFSol_vxx_apply]
        ring) hs using 1
    rw [intervalIntegral.integral_const_mul]
  have hα_cont : ContinuousOn α (Set.Ici 0) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))
  have hβ_cont : ContinuousOn β (Set.Ici 0) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul continuousOn_id))
  let I_α : ℝ := (1 / μ) * (C_α * (2 / c₁))
  let I_β : ℝ := (1 / μ) * (C_β * (2 / c₁))
  change F t ≤ (I_β * Real.exp I_α) ^ 2
  have h_eps : ∀ ε > 0, Real.sqrt (F t + ε) ≤
      (Real.sqrt ε + (1 / μ) * ∫ s in (0 : ℝ)..t, β s) *
        Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s) := by
    intro ε hε
    let Y : ℝ → ℝ := fun s ↦ Real.sqrt (F s + ε)
    let Y' : ℝ → ℝ := fun s ↦ (∫ x in (-1 : ℝ)..1, tr.ηxx x s * lsol.vxx x s) / Y s
    have hY_pos : ∀ s ≥ 0, 0 < Y s := fun s hs ↦
      Real.sqrt_pos.mpr (by linarith [hF_nn s hs])
    have hY_sq : ∀ s ≥ 0, Y s ^ 2 = F s + ε := fun s hs ↦
      Real.sq_sqrt (by linarith [hF_nn s hs])
    have hY_deriv : ∀ s ≥ 0, HasDerivWithinAt Y (Y' s) (Set.Ici 0) s := by
      intro s hs
      have hd1 : HasDerivWithinAt (fun r ↦ F r + ε)
          (2 * ∫ x in (-1 : ℝ)..1, tr.ηxx x s * lsol.vxx x s) (Set.Ici 0) s :=
        (hF_deriv s hs).add_const ε
      convert HasDerivWithinAt.sqrt hd1 (by linarith [hF_nn s hs]) using 1
      dsimp only [Y', Y]; field_simp
    have hY_ineq : ∀ s ≥ 0, μ * (Y s * Y' s) ≤ α s * Y s ^ 2 + β s * Y s := by
      intro s hs
      have hYs := hY_pos s hs
      have hmul : μ * (Y s * Y' s) = μ * ∫ x in (-1 : ℝ)..1, tr.ηxx x s * lsol.vxx x s := by
        dsimp only [Y']; field_simp
      have hα_nn : 0 ≤ α s := by dsimp only [α]; positivity
      have hβ_nn : 0 ≤ β s := by dsimp only [β]; positivity
      have hsqrt_le : Real.sqrt (F s) ≤ Y s := by
        have hsq : Real.sqrt (F s) ^ 2 ≤ Y s ^ 2 := by
          rw [Real.sq_sqrt (hF_nn s hs), hY_sq s hs]; linarith
        nlinarith [Real.sqrt_nonneg (F s), hYs.le]
      have h1 : α s * F s ≤ α s * Y s ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith [hY_sq s hs]) hα_nn
      have h2 : β s * Real.sqrt (F s) ≤ β s * Y s :=
        mul_le_mul_of_nonneg_left hsqrt_le hβ_nn
      linarith [tr.etaxx_diff_ineq hμ hκ hM hB_nn hM_ρy_nn hM_ρy_bd hap hE_le hs]
    have hY_linear : ∀ s ≥ 0, Y' s ≤ (α s / μ) * Y s + (β s / μ) := by
      intro s hs
      have hYs := hY_pos s hs
      have hdiv_pos : 0 < μ * Y s := mul_pos hμ hYs
      have hrhs : (α s / μ) * Y s + β s / μ = (α s * Y s ^ 2 + β s * Y s) / (μ * Y s) := by
        have hμ_ne : μ ≠ 0 := hμ.ne'
        have hY_ne : Y s ≠ 0 := hYs.ne'
        field_simp
      rw [hrhs, le_div_iff₀ hdiv_pos]
      linarith [hY_ineq s hs, show Y' s * (μ * Y s) = μ * (Y s * Y' s) by ring]
    have hgr := gronwall_exp_inhomog_of_deriv_le (c := 0) hY_deriv
      (hα_cont.div_const μ) (hβ_cont.div_const μ)
      (fun s hs ↦ by simpa only [zero_mul, add_zero] using hY_linear s hs) ht
    simp only [zero_mul, zero_sub] at hgr
    have hA_int : ∫ s in (0 : ℝ)..t, α s / μ = (1 / μ) * ∫ s in (0 : ℝ)..t, α s := by
      simp_rw [div_eq_mul_inv, mul_comm _ μ⁻¹]
      rw [intervalIntegral.integral_const_mul]
      ring
    have hB_int : ∫ s in (0 : ℝ)..t, β s / μ = (1 / μ) * ∫ s in (0 : ℝ)..t, β s := by
      simp_rw [div_eq_mul_inv, mul_comm _ μ⁻¹]
      rw [intervalIntegral.integral_const_mul]
      ring
    have hα_int_Icc : IntegrableOn (fun s ↦ α s / μ) (Set.Icc 0 t) :=
      ((hα_cont.div_const μ).mono Set.Icc_subset_Ici_self).integrableOn_Icc
    have hA_cont_int :
        ContinuousOn (fun s ↦ Real.exp (-∫ τ in (0 : ℝ)..s, α τ / μ)) (Set.Icc 0 t) :=
      Real.continuous_exp.comp_continuousOn (ContinuousOn.neg
        ((intervalIntegral.continuousOn_primitive hα_int_Icc).congr
          fun _ hs ↦ intervalIntegral.integral_of_le hs.1))
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-∫ τ in (0 : ℝ)..s, α τ / μ) * (β s / μ) ≤
        (1 / μ) * ∫ s in (0 : ℝ)..t, β s := by
      rw [← hB_int]
      apply intervalIntegral.integral_mono_on ht
        (intIccHr ht (hA_cont_int.mul ((hβ_cont.div_const μ).mono Set.Icc_subset_Ici_self)))
        (intIccHr ht ((hβ_cont.div_const μ).mono Set.Icc_subset_Ici_self))
      intro s hs
      have hα_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..s, α τ / μ :=
        intervalIntegral.integral_nonneg hs.1 fun _ _ ↦
          div_nonneg (by dsimp only [α]; positivity) hμ.le
      have hexp_le : Real.exp (-∫ τ in (0 : ℝ)..s, α τ / μ) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      exact mul_le_of_le_one_left (div_nonneg (by dsimp only [β]; positivity) hμ.le) hexp_le
    rw [hA_int] at hgr
    have hY0 : Y 0 = Real.sqrt ε := by dsimp only [Y]; rw [hF0, zero_add]
    rw [hY0] at hgr
    dsimp only [Y] at hgr
    have hm_exp := mul_le_mul_of_nonneg_left hgr
      (Real.exp_pos ((1 / μ) * ∫ s in (0 : ℝ)..t, α s)).le
    have hcancel_lhs : Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s) *
        (Real.exp (-((1 / μ) * ∫ s in (0 : ℝ)..t, α s)) * Real.sqrt (F t + ε)) =
        Real.sqrt (F t + ε) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hcancel_lhs] at hm_exp
    have hsum_le : Real.sqrt ε + ∫ s in (0 : ℝ)..t,
        Real.exp (-∫ τ in (0 : ℝ)..s, α τ / μ) * (β s / μ) ≤
        Real.sqrt ε + (1 / μ) * ∫ s in (0 : ℝ)..t, β s :=
      add_le_add_right hint_le _
    exact hm_exp.trans ((mul_le_mul_of_nonneg_left hsum_le
      (Real.exp_pos ((1 / μ) * ∫ s in (0 : ℝ)..t, α s)).le).trans_eq (mul_comm _ _))
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ Real.sqrt (F t + ε)) (𝓝[>] 0) (𝓝 (Real.sqrt (F t))) := by
    have h0 : Real.sqrt (F t + 0) = Real.sqrt (F t) := by rw [add_zero]
    have hc : Continuous (fun ε : ℝ ↦ Real.sqrt (F t + ε)) :=
      Real.continuous_sqrt.comp (continuous_const.add continuous_id)
    simpa only [h0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      (Real.sqrt ε + (1 / μ) * ∫ s in (0 : ℝ)..t, β s) *
        Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s)) (𝓝[>] 0)
      (𝓝 (((1 / μ) * ∫ s in (0 : ℝ)..t, β s) * Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s))) := by
    have hc : Continuous (fun ε : ℝ ↦
        (Real.sqrt ε + (1 / μ) * ∫ s in (0 : ℝ)..t, β s) *
          Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s)) :=
      (Real.continuous_sqrt.add continuous_const).mul continuous_const
    simpa only [Real.sqrt_zero, zero_add] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hsqrt_le : Real.sqrt (F t) ≤
      ((1 / μ) * ∫ s in (0 : ℝ)..t, β s) * Real.exp ((1 / μ) * ∫ s in (0 : ℝ)..t, α s) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)
  have hint_exp2 : ∫ s in (0 : ℝ)..t, Real.exp (-(c₁ / 2) * s) ≤ 2 / c₁ := by
    have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-(c₁ / 2) * s)) (Set.Icc 0 t) :=
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id (s := Set.Ici (0 : ℝ))))).mono fun _ h ↦ h.1
    have hprim : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ -(2 / c₁) * Real.exp (-(c₁ / 2) * r))
          (Real.exp (-(c₁ / 2) * s)) s := by
      intro s _
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(c₁ / 2) * r))
          (-(c₁ / 2) * Real.exp (-(c₁ / 2) * s)) s := by
        simpa only [id_eq, one_mul, mul_comm] using ((hasDerivAt_id s).const_mul (-(c₁ / 2))).exp
      convert hexp.const_mul (-(2 / c₁)) using 1
      have hc₁_ne : c₁ ≠ 0 := hc₁_pos.ne'
      calc Real.exp (-(c₁ / 2) * s)
          = (c₁ / c₁) * Real.exp (-(c₁ / 2) * s) := by rw [div_self hc₁_ne, one_mul]
        _ = -(2 / c₁) * (-(c₁ / 2) * Real.exp (-(c₁ / 2) * s)) := by ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (intIccHr ht hexp_cont)]
    simp only [mul_zero, Real.exp_zero]
    have hpos : 0 ≤ (2 / c₁) * Real.exp (-(c₁ / 2) * t) := by positivity
    linarith
  have hint_α_le : (1 / μ) * ∫ s in (0 : ℝ)..t, α s ≤ I_α := by
    dsimp only [α, I_α]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_exp2 hC_α_nn) (by positivity)
  have hint_β_le : (1 / μ) * ∫ s in (0 : ℝ)..t, β s ≤ I_β := by
    dsimp only [β, I_β]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_exp2 hC_β_nn) (by positivity)
  have hsqrt_bd : Real.sqrt (F t) ≤ I_β * Real.exp I_α :=
    hsqrt_le.trans (mul_le_mul hint_β_le (Real.exp_le_exp.mpr hint_α_le)
      (Real.exp_pos _).le (by dsimp only [I_β]; positivity))
  have hsq_bd : Real.sqrt (F t) ^ 2 ≤ (I_β * Real.exp I_α) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_bd 2
  rwa [Real.sq_sqrt (hF_nn t ht)] at hsq_bd

/-- **Uniform $L^2(-1, 1)$ bound on $\eta_{xx}(t)$**: under the global *a priori* temperature
bound and uniform energy ceiling $B \ge 0$ with $M \ge 1$, there exists a $t$-independent constant
$C_{\eta_{xx}} \ge 0$ such that $\int_{-1}^1 \eta_{xx}(x, t)^2\,dx \le C_{\eta_{xx}}^2$ for all
$t \ge 0$. -/
theorem etaxx_l2_bound (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t → (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤ B) :
    ∃ C_eta : ℝ, 0 ≤ C_eta ∧ ∀ {t : ℝ}, 0 ≤ t →
      ∫ x in (-1 : ℝ)..1, tr.ηxx x t ^ 2 ≤ C_eta ^ 2 := by
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  obtain ⟨M_ρy, hM_ρy_nn, hM_ρy_bd⟩ :=
    sup_bound_Icc_hr ((slice_dom_hr sol.ρy_cont le_rfl).mono hsub0)
  let lsol := tr.toLagrangianNSFSol hμ
  have hc₃_pos : 0 < lsol.nsfJacobianBound μ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < lsol.nsfDecayRate μ κ := lsol.nsfDecayRate_pos hμ hκ
  have hmd_pos : 0 < lsol.maxDensity := lsol.maxDensity_pos
  have hC_nn : 0 ≤ tr.etaxxBoundConstNSF hμ κ B M_ρy := by
    dsimp only [etaxxBoundConstNSF]; positivity
  exact ⟨tr.etaxxBoundConstNSF hμ κ B M_ρy, hC_nn,
    fun ht ↦ tr.etaxx_l2_bound_of_rhoy_le hμ hκ hM hB_nn hM_ρy_nn hM_ρy_bd hap hE_le ht⟩

/-- Explicit prefactor `vxxDecayConstNSF` for $\|v_{xx}(t)\|_{L^2(-1, 1)}^2$ parameterized by
$B \ge 0$ and $|\rho_y(\cdot, 0)| \le M_{\rho_y}$. -/
@[expose] def vxxDecayConstNSF (hμ : 0 < μ) (κ B M_ρy : ℝ) : ℝ :=
  let lsol := tr.toLagrangianNSFSol hμ
  let c₃ := lsol.nsfJacobianBound μ
  let c₁ := lsol.nsfDecayRate μ κ
  let K_Θx := lsol.initialTempGradEnergy + (c₁ + 1) * B
  let K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
  let C_α := c₃ * (μ * Real.sqrt K_vx + lsol.maxDensity * Real.sqrt (2 * K_Θx))
  let C_eta := tr.etaxxBoundConstNSF hμ κ B M_ρy
  (3 * C_α ^ 2 * C_eta ^ 2 + 12 * c₃ ^ 2 * lsol.maxDensity * B +
    24 * M_ρy ^ 2 * K_Θx + 6 * lsol.maxDensity ^ 2 * K_Θx) / μ ^ 2

/-- **Explicit exponential $L^2(-1, 1)$ decay of $v_{xx}(t)$** parameterized by $B \ge 0$ and
$|\rho_y(\cdot, 0)| \le M_{\rho_y}$. -/
theorem vxx_l2_exp_decay_of_rhoy_le (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    {B : ℝ} (hB_nn : 0 ≤ B)
    {M_ρy : ℝ} (hM_ρy_nn : 0 ≤ M_ρy)
    (hM_ρy_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.ρy x 0| ≤ M_ρy)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t → (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).vxx x t ^ 2 ≤
      tr.vxxDecayConstNSF hμ κ B M_ρy *
        Real.exp (-(tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) := by
  let lsol := tr.toLagrangianNSFSol hμ
  let c₃ := lsol.nsfJacobianBound μ
  let c₁ := lsol.nsfDecayRate μ κ
  have hc₃_pos : 0 < c₃ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < c₁ := lsol.nsfDecayRate_pos hμ hκ
  have hM_pos : 0 < M := by linarith
  have hM2_ge : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  let C_eta := tr.etaxxBoundConstNSF hμ κ B M_ρy
  have hC_eta_bd : ∀ {s : ℝ}, 0 ≤ s → ∫ x in (-1 : ℝ)..1, tr.ηxx x s ^ 2 ≤ C_eta ^ 2 :=
    fun hs ↦ tr.etaxx_l2_bound_of_rhoy_le hμ hκ hM hB_nn hM_ρy_nn hM_ρy_bd hap hE_le hs
  let K_vx : ℝ := lsol.vxSupCoeff μ * (B + (lsol.initialTempGradEnergy + (c₁ + 1) * B))
  let K_Θx : ℝ := lsol.initialTempGradEnergy + (c₁ + 1) * B
  have hK_vx_nn : 0 ≤ K_vx := by
    have := lsol.vxSupCoeff_pos hμ; have := lsol.initialTempGradEnergy_nonneg; positivity
  have hK_Θx_nn : 0 ≤ K_Θx := by
    have := lsol.initialTempGradEnergy_nonneg; positivity
  let C_α : ℝ := c₃ * (μ * Real.sqrt K_vx + lsol.maxDensity * Real.sqrt (2 * K_Θx))
  have hC_α_nn : 0 ≤ C_α := by have := lsol.maxDensity_pos; positivity
  let C_vxx : ℝ := tr.vxxDecayConstNSF hμ κ B M_ρy
  have hE_t := hE_le ht
  have hvx_sup_t : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      lsol.vx x t ^ 2 ≤ K_vx * Real.exp (-c₁ * t) := by
    intro x hx
    have h1 := lsol.vx_sq_le_vxSupBound hμ hκ (hap ht) hx ⟨ht, le_rfl⟩
    rw [LagrangianNSFSol.vxSupBound_def] at h1
    have hΘx_bd := lsol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ ht le_rfl
    have hvt_bd : Real.exp (c₁ * t) * ∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y t ^ 2 ≤ B := by
      dsimp only [lsol, c₁] at hE_t ⊢
      rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_t
      simp only [toLagrangianNSFSol_v_apply, toLagrangianNSFSol_vt_apply,
        toLagrangianNSFSol_Θ_apply, toLagrangianNSFSol_Θt_apply, toLagrangianNSFSol_vx_apply,
        toLagrangianNSFSol_vxt_apply, toLagrangianNSFSol_Θx_apply,
        toLagrangianNSFSol_Θxt_apply] at hE_t ⊢
      have p1 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y t) t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
      have p2 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, ρ y 0 * θ (tr.η y t) t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
      have p3 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
          ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.Θt y t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
      have p4 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
          ((∫ y in (-1 : ℝ)..1, (sol.uy (tr.η y s) s * tr.ηx y s) ^ 2) +
            (∫ y in (-1 : ℝ)..1, tr.vxt y s ^ 2)) :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
          (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
            (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
      have p5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
          ((∫ y in (-1 : ℝ)..1, (sol.θy (tr.η y s) s * tr.ηx y s) ^ 2) +
            (∫ y in (-1 : ℝ)..1, tr.Θxt y s ^ 2)) :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
          (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
            (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
      linarith
    have hsum_bd :
        (∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y t ^ 2) +
          (∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2) ≤
        K_vx / lsol.vxSupCoeff μ * Real.exp (-c₁ * t) := by
      have hexp_pos := Real.exp_pos (c₁ * t)
      have hexp_inv : (Real.exp (c₁ * t))⁻¹ = Real.exp (-c₁ * t) := by
        rw [← Real.exp_neg]; ring_nf
      have h1' : ∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y t ^ 2 ≤ B * Real.exp (-c₁ * t) := by
        rw [← hexp_inv, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
        linarith
      have h2' : ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 ≤ K_Θx * Real.exp (-c₁ * t) := by
        rw [← hexp_inv, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
        dsimp only [K_Θx, lsol, c₁] at hE_t hΘx_bd ⊢
        nlinarith
      have hcoeff_ne : lsol.vxSupCoeff μ ≠ 0 := (lsol.vxSupCoeff_pos hμ).ne'
      have hK_div : K_vx / lsol.vxSupCoeff μ = B + K_Θx := by
        dsimp only [K_vx, K_Θx]; field_simp
      rw [hK_div]
      linarith [show (B + K_Θx) * Real.exp (-c₁ * t) =
        B * Real.exp (-c₁ * t) + K_Θx * Real.exp (-c₁ * t) by ring]
    have hmul := mul_le_mul_of_nonneg_left hsum_bd (lsol.vxSupCoeff_pos hμ).le
    have hrhs : lsol.vxSupCoeff μ * (K_vx / lsol.vxSupCoeff μ * Real.exp (-c₁ * t)) =
        K_vx * Real.exp (-c₁ * t) := by
      have hcoeff_ne : lsol.vxSupCoeff μ ≠ 0 := (lsol.vxSupCoeff_pos hμ).ne'
      field_simp
    have hM4_le : 1 / M ^ 4 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hM
    have hΘx_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have h1M4 := mul_le_of_le_one_left hΘx_nn hM4_le
    have hCvx := (lsol.vxSupCoeff_pos hμ).le
    nlinarith
  have hΘx_int_t : ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 ≤ K_Θx * Real.exp (-c₁ * t) := by
    have hΘx_bd := lsol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ ht le_rfl
    have hexp_pos := Real.exp_pos (c₁ * t)
    have hexp_inv : (Real.exp (c₁ * t))⁻¹ = Real.exp (-c₁ * t) := by
      rw [← Real.exp_neg]; ring_nf
    rw [← hexp_inv, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
    dsimp only [K_Θx, lsol, c₁] at hE_t hΘx_bd ⊢
    nlinarith
  have hvt_int_t : ∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y t ^ 2 ≤ B * Real.exp (-c₁ * t) := by
    have hexp_pos := Real.exp_pos (c₁ * t)
    have hexp_inv : (Real.exp (c₁ * t))⁻¹ = Real.exp (-c₁ * t) := by
      rw [← Real.exp_neg]; ring_nf
    rw [← hexp_inv, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
    dsimp only [lsol, c₁] at hE_t ⊢
    rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_t
    simp only [toLagrangianNSFSol_v_apply, toLagrangianNSFSol_vt_apply,
      toLagrangianNSFSol_Θ_apply, toLagrangianNSFSol_Θt_apply, toLagrangianNSFSol_vx_apply,
      toLagrangianNSFSol_vxt_apply, toLagrangianNSFSol_Θx_apply,
      toLagrangianNSFSol_Θxt_apply] at hE_t ⊢
    have p1 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y t) t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p2 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * θ (tr.η y t) t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p3 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.Θt y t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p4 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (sol.uy (tr.η y s) s * tr.ηx y s) ^ 2) +
          (∫ y in (-1 : ℝ)..1, tr.vxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    have p5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (sol.θy (tr.η y s) s * tr.ηx y s) ^ 2) +
          (∫ y in (-1 : ℝ)..1, tr.Θxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    linarith
  have hΘ_sup : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |lsol.Θ x t| ≤ Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) := by
    intro x hx
    have hsup := dirichlet_sup_sq_le_two_mul_integral_deriv_sq
      (fun _ hy ↦ lsol.hasDerivAt_Θ_x ht hy) (sliceHr lsol.Θx_cont ht)
      (lsol.Θ_bc_left ht) hx
    have hsq : lsol.Θ x t ^ 2 ≤ (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) ^ 2 := by
      have h1 : Real.sqrt (2 * K_Θx) ^ 2 = 2 * K_Θx := Real.sq_sqrt (by positivity)
      have h2 : Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, h1, h2]
      linarith
    have habs_sq : |lsol.Θ x t| ^ 2 ≤ (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) ^ 2 := by
      rwa [sq_abs]
    have hprod_nn : 0 ≤ Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) := by positivity
    nlinarith [abs_nonneg (lsol.Θ x t), hprod_nn]
  have hvx_abs : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |lsol.vx x t| ≤ Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) := by
    intro x hx
    have hsq1 : |lsol.vx x t| ^ 2 ≤ (Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hK_vx_nn,
        show Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) by
          rw [sq, ← Real.exp_add]; congr 1; ring]
      exact hvx_sup_t x hx
    have hprod_nn : 0 ≤ Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) := by positivity
    nlinarith [abs_nonneg (lsol.vx x t), hprod_nn]
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hvxx_eq : ∫ x in (-1 : ℝ)..1, lsol.vxx x t ^ 2 =
      (1 / μ ^ 2) * ∫ x in (-1 : ℝ)..1, (μ * lsol.vxx x t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _
    field_simp
  have hpt_vxx : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (μ * lsol.vxx x t) ^ 2 ≤
        (3 * C_α ^ 2 * Real.exp (-c₁ * t)) * tr.ηxx x t ^ 2 +
        (12 * c₃ ^ 2 * lsol.maxDensity) * (ρ x 0 * tr.vt x t ^ 2) +
        (6 * ((1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t)) ^ 2 +
          6 * ((1 / M ^ 2) * (ρ x 0 * lsol.Θx x t)) ^ 2) := by
    intro x hx
    obtain ⟨_, hη_x_hi, _, hinv_x⟩ := lsol.jacobian_bounds_of_apriori hμ hκ (hap ht) hx ⟨ht, le_rfl⟩
    have hη_pos := tr.ηx_pos hx ht
    have hρ_le := lsol.le_maxDensity hx
    have hρ_nn := (sol.ρ_pos le_rfl (hsub0 hx)).le
    have hcoef : |μ * (lsol.vx x t / tr.ηx x t) -
        (1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t)| ≤
        C_α * Real.exp (-(c₁ / 2) * t) := by
      have h1 := abs_sub (μ * (lsol.vx x t / tr.ηx x t))
        ((1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t))
      have h2 : |μ * (lsol.vx x t / tr.ηx x t)| ≤
          c₃ * μ * Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) := by
        rw [abs_mul, abs_of_pos hμ, abs_div, abs_of_pos hη_pos, div_eq_mul_inv]
        have hm1 : |lsol.vx x t| * (tr.ηx x t)⁻¹ ≤
            (Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t)) * c₃ :=
          mul_le_mul (hvx_abs x hx) hinv_x (inv_nonneg.mpr hη_pos.le) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hm1 hμ.le
        linarith [show μ * (Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) * c₃) =
          c₃ * μ * Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) by ring]
      have h3 : |(1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t)| ≤
          c₃ * lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / M ^ 2),
          abs_div, abs_mul, abs_of_nonneg hρ_nn, abs_of_pos hη_pos,
          div_eq_mul_inv, div_eq_mul_inv]
        have h1M : 1 / M ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hM2_ge
        have hm1 : ρ x 0 * |lsol.Θ x t| * (tr.ηx x t)⁻¹ ≤
            lsol.maxDensity * (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) * c₃ :=
          mul_le_mul (mul_le_mul hρ_le (hΘ_sup x hx) (abs_nonneg _) lsol.maxDensity_pos.le)
            hinv_x (inv_nonneg.mpr hη_pos.le)
            (mul_nonneg lsol.maxDensity_pos.le (by positivity))
        have hm2 := mul_le_mul h1M hm1 (by positivity) zero_le_one
        rw [one_div] at hm2
        linarith [show 1 * (M ^ 2)⁻¹ * (ρ x 0 * |lsol.Θ x t| * (tr.ηx x t)⁻¹) =
            (M ^ 2)⁻¹ * (ρ x 0 * |lsol.Θ x t| * (tr.ηx x t)⁻¹) by ring,
          show 1 * (lsol.maxDensity * (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) * c₃) =
            c₃ * lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) by ring]
      dsimp only [C_α]
      linarith [show c₃ * (μ * Real.sqrt K_vx + lsol.maxDensity * Real.sqrt (2 * K_Θx)) *
        Real.exp (-(c₁ / 2) * t) =
        c₃ * μ * Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) +
        c₃ * lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) by ring]
    have hsq1 : ((μ * (lsol.vx x t / tr.ηx x t) -
        (1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t)) * tr.ηxx x t) ^ 2 ≤
        (C_α ^ 2 * Real.exp (-c₁ * t)) * tr.ηxx x t ^ 2 := by
      rw [mul_pow]
      have hcsq : (μ * (lsol.vx x t / tr.ηx x t) -
          (1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t)) ^ 2 ≤
          C_α ^ 2 * Real.exp (-c₁ * t) := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) hcoef 2
        rw [mul_pow, show Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) by
          rw [sq, ← Real.exp_add]; congr 1; ring] at this
        exact this
      exact mul_le_mul_of_nonneg_right hcsq (sq_nonneg _)
    have hsq2 : (tr.ηx x t * (ρ x 0 * tr.vt x t)) ^ 2 ≤
        (4 * c₃ ^ 2 * lsol.maxDensity) * (ρ x 0 * tr.vt x t ^ 2) := by
      have hη_sq : tr.ηx x t ^ 2 ≤ 4 * c₃ ^ 2 := by
        have := pow_le_pow_left₀ hη_pos.le hη_x_hi 2
        linarith [show (2 * c₃) ^ 2 = 4 * c₃ ^ 2 by ring]
      have hm1 : tr.ηx x t ^ 2 * ρ x 0 ≤ 4 * c₃ ^ 2 * lsol.maxDensity :=
        mul_le_mul hη_sq hρ_le hρ_nn (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hρ_nn (sq_nonneg (tr.vt x t)))
      linarith [show (tr.ηx x t * (ρ x 0 * tr.vt x t)) ^ 2 =
        (tr.ηx x t ^ 2 * ρ x 0) * (ρ x 0 * tr.vt x t ^ 2) by ring]
    rw [tr.mu_vxx_eq hμ hx ht]
    set p := (μ * (lsol.vx x t / tr.ηx x t) -
      (1 / M ^ 2) * (ρ x 0 * lsol.Θ x t / tr.ηx x t)) * tr.ηxx x t
    set q := tr.ηx x t * (ρ x 0 * tr.vt x t)
    set r1 := (1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t)
    set r2 := (1 / M ^ 2) * (ρ x 0 * lsol.Θx x t)
    have htri3 : (p + q + (r1 + r2)) ^ 2 ≤ 3 * p ^ 2 + 3 * q ^ 2 + (6 * r1 ^ 2 + 6 * r2 ^ 2) := by
      linarith [sq_nonneg (p - q), sq_nonneg (p - (r1 + r2)), sq_nonneg (q - (r1 + r2)),
        sq_nonneg (r1 - r2),
        show (p + q + (r1 + r2)) ^ 2 =
          3 * p ^ 2 + 3 * q ^ 2 + 3 * (r1 + r2) ^ 2 -
            ((p - q) ^ 2 + (p - (r1 + r2)) ^ 2 + (q - (r1 + r2)) ^ 2) by ring,
        show (r1 + r2) ^ 2 = 2 * r1 ^ 2 + 2 * r2 ^ 2 - (r1 - r2) ^ 2 by ring]
    linarith
  have hc_v1 : ContinuousOn (fun x ↦ (3 * C_α ^ 2 * Real.exp (-c₁ * t)) * tr.ηxx x t ^ 2)
      (Set.Icc (-1) 1) :=
    continuousOn_const.mul ((sliceHr tr.ηxx_cont ht).pow 2)
  have hc_v2 : ContinuousOn (fun x ↦ (12 * c₃ ^ 2 * lsol.maxDensity) * (ρ x 0 * tr.vt x t ^ 2))
      (Set.Icc (-1) 1) :=
    continuousOn_const.mul (lsol.ρ₀_cont.mul ((sliceHr tr.vt_cont ht).pow 2))
  have hc_v3 : ContinuousOn (fun x ↦ 6 * ((1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t)) ^ 2)
      (Set.Icc (-1) 1) :=
    continuousOn_const.mul ((continuousOn_const.mul
      (((slice_dom_hr sol.ρy_cont le_rfl).mono hsub0).mul (sliceHr lsol.Θ_cont ht))).pow 2)
  have hc_v4 : ContinuousOn (fun x ↦ 6 * ((1 / M ^ 2) * (ρ x 0 * lsol.Θx x t)) ^ 2)
      (Set.Icc (-1) 1) :=
    continuousOn_const.mul ((continuousOn_const.mul
      (lsol.ρ₀_cont.mul (sliceHr lsol.Θx_cont ht))).pow 2)
  have hint_mono := intervalIntegral.integral_mono_on (by norm_num)
    (intIccHr (by norm_num) ((continuousOn_const.mul (sliceHr lsol.vxx_cont ht)).pow 2))
    (intIccHr (by norm_num) ((hc_v1.add hc_v2).add (hc_v3.add hc_v4))) hpt_vxx
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hint_mono
  have ha1 := intervalIntegral.integral_add
    (intIccHr (by norm_num) (hc_v1.add hc_v2))
    (intIccHr (by norm_num) (hc_v3.add hc_v4))
  have ha2 := intervalIntegral.integral_add
    (intIccHr (by norm_num) hc_v1)
    (intIccHr (by norm_num) hc_v2)
  have ha3 := intervalIntegral.integral_add
    (intIccHr (by norm_num) hc_v3)
    (intIccHr (by norm_num) hc_v4)
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at ha1 ha2 ha3
  rw [ha1, ha2, ha3, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
  have ht2_r : ∫ x in (-1 : ℝ)..1, ((1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t)) ^ 2 ≤
      4 * M_ρy ^ 2 * K_Θx * Real.exp (-c₁ * t) := by
    have hpt2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ((1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t)) ^ 2 ≤
          M_ρy ^ 2 * (2 * K_Θx * Real.exp (-c₁ * t)) := by
      intro x hx
      have h1M : (1 / M ^ 2) ^ 2 ≤ 1 := by
        have hle : 1 / M ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hM2_ge
        exact pow_le_one₀ (by positivity) hle
      have hρy_sq : sol.ρy x 0 ^ 2 ≤ M_ρy ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_ρy_bd x hx) 2
      have hΘ_sq : lsol.Θ x t ^ 2 ≤ 2 * K_Θx * Real.exp (-c₁ * t) := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hΘ_sup x hx) 2
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity),
          show Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) by
            rw [sq, ← Real.exp_add]; congr 1; ring] at this
        exact this
      have hm1 := mul_le_mul hρy_sq hΘ_sq (sq_nonneg _) (sq_nonneg M_ρy)
      have hm2 := mul_le_mul_of_nonneg_right h1M
        (mul_nonneg (sq_nonneg (sol.ρy x 0)) (sq_nonneg (lsol.Θ x t)))
      linarith [show ((1 / M ^ 2) * (sol.ρy x 0 * lsol.Θ x t)) ^ 2 =
        (1 / M ^ 2) ^ 2 * (sol.ρy x 0 ^ 2 * lsol.Θ x t ^ 2) by ring]
    have hm := intervalIntegral.integral_mono_on (by norm_num)
      (intIccHr (by norm_num) ((continuousOn_const.mul
        (((slice_dom_hr sol.ρy_cont le_rfl).mono hsub0).mul (sliceHr lsol.Θ_cont ht))).pow 2))
      intervalIntegrable_const hpt2
    dsimp only [Pi.mul_apply, Pi.pow_apply] at hm
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith [show (1 - (-1 : ℝ)) * (M_ρy ^ 2 * (2 * K_Θx * Real.exp (-c₁ * t))) =
      4 * M_ρy ^ 2 * K_Θx * Real.exp (-c₁ * t) by ring]
  have ht3_r : ∫ x in (-1 : ℝ)..1, ((1 / M ^ 2) * (ρ x 0 * lsol.Θx x t)) ^ 2 ≤
      lsol.maxDensity ^ 2 * K_Θx * Real.exp (-c₁ * t) := by
    have hpt3 : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ((1 / M ^ 2) * (ρ x 0 * lsol.Θx x t)) ^ 2 ≤
          lsol.maxDensity ^ 2 * lsol.Θx x t ^ 2 := by
      intro x hx
      have h1M : (1 / M ^ 2) ^ 2 ≤ 1 := by
        have hle : 1 / M ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hM2_ge
        exact pow_le_one₀ (by positivity) hle
      have hρ_nn := (sol.ρ_pos le_rfl (hsub0 hx)).le
      have hρ_sq : ρ x 0 ^ 2 ≤ lsol.maxDensity ^ 2 :=
        pow_le_pow_left₀ hρ_nn (lsol.le_maxDensity hx) 2
      have hm1 := mul_le_mul_of_nonneg_right hρ_sq (sq_nonneg (lsol.Θx x t))
      have hm2 := mul_le_mul_of_nonneg_right h1M
        (mul_nonneg (sq_nonneg (ρ x 0)) (sq_nonneg (lsol.Θx x t)))
      linarith [show ((1 / M ^ 2) * (ρ x 0 * lsol.Θx x t)) ^ 2 =
        (1 / M ^ 2) ^ 2 * (ρ x 0 ^ 2 * lsol.Θx x t ^ 2) by ring]
    have hm := intervalIntegral.integral_mono_on (by norm_num)
      (intIccHr (by norm_num) ((continuousOn_const.mul
        (lsol.ρ₀_cont.mul (sliceHr lsol.Θx_cont ht))).pow 2))
      (intIccHr (by norm_num) (continuousOn_const.mul ((sliceHr lsol.Θx_cont ht).pow 2))) hpt3
    dsimp only [Pi.mul_apply, Pi.pow_apply] at hm
    rw [intervalIntegral.integral_const_mul] at hm
    have hm2 := mul_le_mul_of_nonneg_left hΘx_int_t (sq_nonneg lsol.maxDensity)
    linarith [show lsol.maxDensity ^ 2 * (K_Θx * Real.exp (-c₁ * t)) =
      lsol.maxDensity ^ 2 * K_Θx * Real.exp (-c₁ * t) by ring]
  have hb1 := mul_le_mul_of_nonneg_left (hC_eta_bd ht)
    (by positivity : 0 ≤ 3 * C_α ^ 2 * Real.exp (-c₁ * t))
  have hb2 := mul_le_mul_of_nonneg_left hvt_int_t
    (by have := lsol.maxDensity_pos; positivity : 0 ≤ 12 * c₃ ^ 2 * lsol.maxDensity)
  dsimp only [lsol] at hb2
  simp only [toLagrangianNSFSol_vt_apply] at hb2
  have hb3 := mul_le_mul_of_nonneg_left ht2_r (by norm_num : (0 : ℝ) ≤ 6)
  have hb4 := mul_le_mul_of_nonneg_left ht3_r (by norm_num : (0 : ℝ) ≤ 6)
  have hsum_all : ∫ x in (-1 : ℝ)..1, (μ * lsol.vxx x t) ^ 2 ≤
      (3 * C_α ^ 2 * C_eta ^ 2 + 12 * c₃ ^ 2 * lsol.maxDensity * B +
        24 * M_ρy ^ 2 * K_Θx + 6 * lsol.maxDensity ^ 2 * K_Θx) * Real.exp (-c₁ * t) := by
    refine hint_mono.trans ?_
    linarith [hb1, hb2, hb3, hb4,
      show (3 * C_α ^ 2 * Real.exp (-c₁ * t)) * C_eta ^ 2 +
        (12 * c₃ ^ 2 * lsol.maxDensity) * (B * Real.exp (-c₁ * t)) +
        (6 * (4 * M_ρy ^ 2 * K_Θx * Real.exp (-c₁ * t)) +
          6 * (lsol.maxDensity ^ 2 * K_Θx * Real.exp (-c₁ * t))) =
        (3 * C_α ^ 2 * C_eta ^ 2 + 12 * c₃ ^ 2 * lsol.maxDensity * B +
          24 * M_ρy ^ 2 * K_Θx + 6 * lsol.maxDensity ^ 2 * K_Θx) * Real.exp (-c₁ * t) by ring]
  rw [hvxx_eq]
  have hmul_μ := mul_le_mul_of_nonneg_left hsum_all (by positivity : 0 ≤ 1 / μ ^ 2)
  dsimp only [C_vxx, vxxDecayConstNSF, lsol, c₁, c₃, K_vx, K_Θx, C_α, C_eta] at hmul_μ ⊢
  linarith [show (1 / μ ^ 2) *
      ((3 * C_α ^ 2 * C_eta ^ 2 + 12 * c₃ ^ 2 * lsol.maxDensity * B +
        24 * M_ρy ^ 2 * K_Θx + 6 * lsol.maxDensity ^ 2 * K_Θx) *
        Real.exp (-lsol.nsfDecayRate μ κ * t)) =
      ((3 * C_α ^ 2 * C_eta ^ 2 + 12 * c₃ ^ 2 * lsol.maxDensity * B +
        24 * M_ρy ^ 2 * K_Θx + 6 * lsol.maxDensity ^ 2 * K_Θx) / μ ^ 2) *
        Real.exp (-lsol.nsfDecayRate μ κ * t) by ring]

/-- **Exponential $L^2(-1, 1)$ decay of $v_{xx}(t)$**: under the global *a priori* temperature
bound and uniform energy ceiling $B \ge 0$ with $M \ge 1$, there exists $C_{v_{xx}} \ge 0$ such that
$\int_{-1}^1 v_{xx}(x, t)^2\,dx \le C_{v_{xx}}\,e^{-\mathfrak{c}_1 t}$ for all $t \ge 0$. -/
theorem vxx_l2_exp_decay (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t → (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤ B) :
    ∃ C_vxx : ℝ, 0 ≤ C_vxx ∧ ∀ {t : ℝ}, 0 ≤ t →
      ∫ x in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).vxx x t ^ 2 ≤
        C_vxx * Real.exp (-(tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) := by
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  obtain ⟨M_ρy, hM_ρy_nn, hM_ρy_bd⟩ :=
    sup_bound_Icc_hr ((slice_dom_hr sol.ρy_cont le_rfl).mono hsub0)
  let lsol := tr.toLagrangianNSFSol hμ
  have hc₃_pos : 0 < lsol.nsfJacobianBound μ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < lsol.nsfDecayRate μ κ := lsol.nsfDecayRate_pos hμ hκ
  have hmd_pos : 0 < lsol.maxDensity := lsol.maxDensity_pos
  have hvx_pos : 0 < lsol.vxSupCoeff μ := lsol.vxSupCoeff_pos hμ
  have hG0_nn : 0 ≤ lsol.initialTempGradEnergy := lsol.initialTempGradEnergy_nonneg
  have hC_nn : 0 ≤ tr.vxxDecayConstNSF hμ κ B M_ρy := by
    dsimp only [vxxDecayConstNSF]; positivity
  exact ⟨tr.vxxDecayConstNSF hμ κ B M_ρy, hC_nn,
    fun ht ↦ tr.vxx_l2_exp_decay_of_rhoy_le hμ hκ hM hB_nn hM_ρy_nn hM_ρy_bd hap hE_le ht⟩

end NSFLagrangianTrajectoryMap

end
end

end Papers.arxiv_2504_05130
