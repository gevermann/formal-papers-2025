module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "Kinetic Theory and the
   Mechanics of Isothermal Gas Spheres: Derivation of the Classical Emden--Chandrasekhar
   Equation via the Vlasov--Poisson Formalism", arXiv:2511.08814 (v1),
   https://arxiv.org/abs/2511.08814v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2511_08814.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Emden--Chandrasekhar Equation, Asymptotics, and Schoenberg--Chandrasekhar Limit

Formalizes Sections 1.1--1.6 and 2.1 of `arXiv:2511.08814v1` (`ISOTHERMALFINAL.tex`, L116--604),
including the hydrostatic derivation of the Boltzmann density and Poisson--Boltzmann equation,
the radial Laplacian reduction and dimensionless Emden--Chandrasekhar ODE, small-radius and
asymptotic profiles, Bonnor--Ebert spheres, the polytrope isothermal limit, homology invariance,
first-order and autonomous homology reductions, and the Schoenberg--Chandrasekhar core mass
fraction (with a concrete Case-1 counterexample and correction for the sign typo in eq. (2.21)).
-/

open MeasureTheory Real Set Filter Topology
open scoped Laplacian

namespace Papers.arxiv_2511_08814

public section

private lemma hasDerivAt_sq_mul {g : ℝ → ℝ} {r : ℝ} (hg : DifferentiableAt ℝ g r) :
    HasDerivAt (fun s ↦ s ^ 2 * g s) (2 * r * g r + r ^ 2 * deriv g r) r :=
  (by simpa using hasDerivAt_pow 2 r :
    HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r).fun_mul hg.hasDerivAt

/-! ### Section 1.1: Classical Emden--Chandrasekhar Equation -/

/-- Hydrostatic equilibrium for an isothermal ideal gas on a convex open domain `Ω ⊆ ℝ^3` yields
the Boltzmann density law `ρ(x) = ρ(x₀) exp(-(m / (k_B T)) (Φ(x) - Φ(x₀)))`
(`ISOTHERMALFINAL.tex:118-158`). -/
theorem boltzmann_density_of_isothermal_hydrostatic
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {P ρ Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {kB T m : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hx₀ : x₀ ∈ Ω)
    (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hρ_diff : DifferentiableOn ℝ ρ Ω) (hΦ_diff : DifferentiableOn ℝ Φ Ω)
    (hP : ∀ x ∈ Ω, P x = (kB * T / m) * ρ x)
    (hHydro : ∀ x ∈ Ω, gradient P x = -(ρ x) • gradient Φ x) :
    ∀ x ∈ Ω, ρ x = ρ x₀ * Real.exp (-(m / (kB * T)) * (Φ x - Φ x₀)) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ Real.log (ρ y) + (m / (kB * T)) * Φ y
  have hg_diff : DifferentiableOn ℝ g Ω := fun y hy ↦
    (((hρ_diff.differentiableAt (hΩ_open.mem_nhds hy)).log (hρ_pos y hy).ne').add
      ((hΦ_diff.differentiableAt (hΩ_open.mem_nhds hy)).const_mul _)).differentiableWithinAt
  have hg_deriv : ∀ y ∈ Ω, fderivWithin ℝ g Ω y = 0 := by
    intro y hy
    rw [fderivWithin_of_isOpen hΩ_open hy]
    have hρy : DifferentiableAt ℝ ρ y := hρ_diff.differentiableAt (hΩ_open.mem_nhds hy)
    have hΦy : DifferentiableAt ℝ Φ y := hΦ_diff.differentiableAt (hΩ_open.mem_nhds hy)
    have hP_ev : P =ᶠ[𝓝 y] fun z ↦ (kB * T / m) * ρ z :=
      Filter.eventually_of_mem (hΩ_open.mem_nhds hy) fun z hz ↦ hP z hz
    have hgrad_P : gradient P y = (kB * T / m) • gradient ρ y := by
      rw [gradient, hP_ev.fderiv_eq, fderiv_const_mul hρy, map_smul, ← gradient]
    have hgrad_zero : (ρ y)⁻¹ • gradient ρ y + (m / (kB * T)) • gradient Φ y = 0 := by
      have h1 := congrArg (((m / (kB * T)) * (ρ y)⁻¹) • ·) (hgrad_P.symm.trans (hHydro y hy))
      rw [smul_smul, smul_smul,
        show (m / (kB * T)) * (ρ y)⁻¹ * (kB * T / m) = (ρ y)⁻¹ by
          field_simp [hkB.ne', hT.ne', hm.ne', (hρ_pos y hy).ne'],
        show (m / (kB * T)) * (ρ y)⁻¹ * -(ρ y) = -(m / (kB * T)) by
          field_simp [(hρ_pos y hy).ne'],
        neg_smul] at h1
      rw [h1, neg_add_cancel]
    have hlog : HasFDerivAt (fun z ↦ Real.log (ρ z)) ((ρ y)⁻¹ • fderiv ℝ ρ y) y := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log (hρ_pos y hy).ne').comp_hasFDerivAt y hρy.hasFDerivAt
    have hfg : HasFDerivAt g
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)))
          ((ρ y)⁻¹ • gradient ρ y + (m / (kB * T)) • gradient Φ y)) y := by
      refine (hlog.add (hΦy.hasFDerivAt.const_mul _)).congr_fderiv ?_
      ext v
      simp [toDual_gradient]
    rw [hgrad_zero, map_zero] at hfg
    exact hfg.fderiv
  intro x hx
  have hconst := hΩ_conv.is_const_of_fderivWithin_eq_zero hg_diff hg_deriv hx hx₀
  have hlog_eq : Real.log (ρ x) = Real.log (ρ x₀) - (m / (kB * T)) * (Φ x - Φ x₀) := by
    dsimp only [g] at hconst; linarith
  calc ρ x = Real.exp (Real.log (ρ x)) := (Real.exp_log (hρ_pos x hx)).symm
    _ = Real.exp (Real.log (ρ x₀) + -(m / (kB * T)) * (Φ x - Φ x₀)) := by
        rw [hlog_eq]; ring_nf
    _ = ρ x₀ * Real.exp (-(m / (kB * T)) * (Φ x - Φ x₀)) := by
        rw [Real.exp_add, neg_mul, Real.exp_log (hρ_pos x₀ hx₀)]

/-- Combining the Boltzmann density law with Poisson's equation yields the general-coordinate
Poisson--Boltzmann equation `Δ Φ(x) = 4 π G ρ₀ exp(-(m / (k_B T)) Φ(x))` with
`ρ₀ = ρ(x₀) exp((m / (k_B T)) Φ(x₀))` (`ISOTHERMALFINAL.tex:160-167`). -/
theorem poissonBoltzmann_of_isothermal_hydrostatic
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {P ρ Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {kB T m G : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hx₀ : x₀ ∈ Ω)
    (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hρ_diff : DifferentiableOn ℝ ρ Ω) (hΦ_diff : DifferentiableOn ℝ Φ Ω)
    (hP : ∀ x ∈ Ω, P x = (kB * T / m) * ρ x)
    (hHydro : ∀ x ∈ Ω, gradient P x = -(ρ x) • gradient Φ x)
    (hPoisson : SatisfiesPoisson G Ω ρ Φ) :
    ∀ x ∈ Ω, Laplacian.laplacian Φ x =
      4 * Real.pi * G * (ρ x₀ * Real.exp ((m / (kB * T)) * Φ x₀)) *
        Real.exp (-(m / (kB * T)) * Φ x) := by
  have hboltz := boltzmann_density_of_isothermal_hydrostatic
    hΩ_open hΩ_conv hx₀ hkB hT hm hρ_pos hρ_diff hΦ_diff hP hHydro
  intro x hx
  rw [(satisfiesPoisson_iff G Ω ρ Φ).mp hPoisson x hx, hboltz x hx,
    show -(m / (kB * T)) * (Φ x - Φ x₀) =
      (m / (kB * T)) * Φ x₀ + -(m / (kB * T)) * Φ x by ring, Real.exp_add]
  ring

/-- Radial Laplacian formula in `ℝ^3`: for `φ` twice differentiable at `‖x‖` with `x ≠ 0`,
`Δ (y ↦ φ ‖y‖) x = (1 / ‖x‖^2) d/dr (r^2 φ'(r))|_{r = ‖x‖}`
(`ISOTHERMALFINAL.tex:171`). -/
theorem radial_laplacian_eq {φ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hφ : ContDiffAt ℝ 2 φ ‖x‖) (hx : x ≠ 0) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ φ ‖y‖) x =
      (1 / ‖x‖ ^ 2) * deriv (fun r ↦ r ^ 2 * deriv φ r) ‖x‖ := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hΔ := hφ.laplacian_comp_norm hx
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  have hφ'_diff : DifferentiableAt ℝ (deriv φ) ‖x‖ :=
    (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [hΔ, hdim, (hasDerivAt_sq_mul hφ'_diff).deriv]
  field_simp [hnorm]; ring

private lemma deriv_rescaled_eventuallyEq {φ : ℝ → ℝ} {r₀ ξ : ℝ}
    (hr₀ : 0 < r₀) (hξ : 0 < ξ) (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0)) :
    (fun s ↦ s ^ 2 * deriv (fun t ↦ φ (r₀ * t)) s) =ᶠ[𝓝 ξ]
      fun s ↦ (1 / r₀) * ((r₀ * s) ^ 2 * deriv φ (r₀ * s)) := by
  filter_upwards [isOpen_Ioi.mem_nhds hξ] with s hs
  have hφs : DifferentiableAt ℝ φ (r₀ * s) :=
    (hφ.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hr₀ hs))).differentiableAt (by norm_num)
  have hd : HasDerivAt (fun t ↦ φ (r₀ * t)) (deriv φ (r₀ * s) * r₀) s :=
    hφs.hasDerivAt.comp s (by simpa using (hasDerivAt_id s).const_mul r₀)
  rw [hd.deriv]
  field_simp [hr₀.ne']

/-- Rescaling the radial Poisson--Boltzmann equation by `r₀ = √(k_B T / (4 π G m ρ₀))` and
`Ψ(ξ) = (m / (k_B T)) (φ(r₀ ξ) - φ(0))` yields the dimensionless Emden--Chandrasekhar ODE
`(1 / ξ^2) d/dξ (ξ^2 Ψ'(ξ)) = exp(-Ψ(ξ))` for `ξ > 0`, with `Ψ(0) = 0` and `Ψ'(0) = 0`
(`ISOTHERMALFINAL.tex:182-220`). -/
theorem dimensionless_emdenChandrasekhar_of_radial_poissonBoltzmann
    {φ : ℝ → ℝ} {kB T m G ρ₀ : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m) (hG : 0 < G) (hρ₀ : 0 < ρ₀)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hφ_diff0 : DifferentiableAt ℝ φ 0) (hφ_deriv0 : deriv φ 0 = 0)
    (hPB : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ φ ‖y‖) x =
        4 * Real.pi * G * ρ₀ * Real.exp (-(m / (kB * T)) * (φ ‖x‖ - φ 0))) :
    let r₀ := Real.sqrt (kB * T / (4 * Real.pi * G * m * ρ₀))
    let Ψ : ℝ → ℝ := fun ξ ↦ (m / (kB * T)) * (φ (r₀ * ξ) - φ 0)
    (∀ ξ > 0, (1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Ψ s) ξ = Real.exp (-Ψ ξ)) ∧
      Ψ 0 = 0 ∧ deriv Ψ 0 = 0 := by
  intro r₀ Ψ
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hr₀_sq : r₀ ^ 2 = kB * T / (4 * Real.pi * G * m * ρ₀) := Real.sq_sqrt (by positivity)
  refine ⟨fun ξ hξ ↦ ?_, by simp [Ψ], ?_⟩
  · have hΨ_ev : (fun s ↦ s ^ 2 * deriv Ψ s) =ᶠ[𝓝 ξ]
        fun s ↦ ((m / (kB * T)) / r₀) * ((r₀ * s) ^ 2 * deriv φ (r₀ * s)) := by
      filter_upwards [deriv_rescaled_eventuallyEq hr₀_pos hξ hφ_c2,
        isOpen_Ioi.mem_nhds hξ] with s hs_eq hs
      have hφs : DifferentiableAt ℝ φ (r₀ * s) :=
        (hφ_c2.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hr₀_pos hs))).differentiableAt
          (by norm_num)
      have hmul : HasDerivAt (fun t ↦ r₀ * t) r₀ s := by
        simpa using (hasDerivAt_id s).const_mul r₀
      have hd1 : HasDerivAt Ψ ((m / (kB * T)) * deriv (fun t ↦ φ (r₀ * t) - φ 0) s) s :=
        ((hφs.comp s hmul.differentiableAt).sub_const _).hasDerivAt.const_mul _
      rw [hd1.deriv, deriv_sub_const]
      calc s ^ 2 * ((m / (kB * T)) * deriv (fun t ↦ φ (r₀ * t)) s)
          = (m / (kB * T)) * (s ^ 2 * deriv (fun t ↦ φ (r₀ * t)) s) := by ring
        _ = (m / (kB * T)) * ((1 / r₀) * ((r₀ * s) ^ 2 * deriv φ (r₀ * s))) := by rw [hs_eq]
        _ = ((m / (kB * T)) / r₀) * ((r₀ * s) ^ 2 * deriv φ (r₀ * s)) := by ring
    have hφ_at : ContDiffAt ℝ 2 φ (r₀ * ξ) :=
      hφ_c2.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hr₀_pos hξ))
    have hφ'_diff : DifferentiableAt ℝ (deriv φ) (r₀ * ξ) :=
      (hφ_at.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hchain : HasDerivAt (fun s ↦ (r₀ * s) ^ 2 * deriv φ (r₀ * s))
        (deriv (fun r ↦ r ^ 2 * deriv φ r) (r₀ * ξ) * r₀) ξ :=
      (hasDerivAt_sq_mul hφ'_diff).differentiableAt.hasDerivAt.comp ξ
        (by simpa using (hasDerivAt_id ξ).const_mul r₀)
    rw [hΨ_ev.deriv_eq, (hchain.const_mul ((m / (kB * T)) / r₀)).deriv]
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let x : EuclideanSpace ℝ (Fin 3) := (r₀ * ξ) • e₀
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hx_norm : ‖x‖ = r₀ * ξ := by
      simp only [x, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hr₀_pos hξ)]
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have : ‖x‖ = 0 := by rw [h0, norm_zero]
      linarith [mul_pos hr₀_pos hξ]
    have hrad := radial_laplacian_eq (hx_norm ▸ hφ_at) hx_ne
    have hpb := hPB x hx_ne
    rw [hx_norm] at hrad hpb
    have hode : (1 / (r₀ * ξ) ^ 2) * deriv (fun r ↦ r ^ 2 * deriv φ r) (r₀ * ξ) =
        4 * Real.pi * G * ρ₀ * Real.exp (-Ψ ξ) := by
      rw [← hrad, hpb]; dsimp only [Ψ]; ring_nf
    have hcancel :
        (1 / ξ ^ 2) * (((m / (kB * T)) / r₀) *
          (deriv (fun r ↦ r ^ 2 * deriv φ r) (r₀ * ξ) * r₀)) =
          (m / (kB * T)) * r₀ ^ 2 *
            ((1 / (r₀ * ξ) ^ 2) * deriv (fun r ↦ r ^ 2 * deriv φ r) (r₀ * ξ)) := by
      field_simp [hξ.ne', hr₀_pos.ne']
    rw [hcancel, hode, hr₀_sq]
    field_simp [hkB.ne', hT.ne', hm.ne', hG.ne', hρ₀.ne', Real.pi_ne_zero]
  · have hmul : HasDerivAt (fun t ↦ r₀ * t) r₀ 0 := by
      simpa using (hasDerivAt_id 0).const_mul r₀
    have hφd : HasDerivAt φ (deriv φ 0) (r₀ * 0) := (mul_zero r₀).symm ▸ hφ_diff0.hasDerivAt
    have hΨd : HasDerivAt Ψ ((m / (kB * T)) * (deriv φ 0 * r₀)) 0 :=
      ((hφd.comp 0 hmul).sub_const (φ 0)).const_mul _
    rw [hΨd.deriv, hφ_deriv0, zero_mul, mul_zero]

/-! ### Section 1.2: Basic Properties and Asymptotics -/

/-- Small-radius quadratic ansatz `Ψ(r) = A r^2`: `(1/r^2) (r^2 Ψ')' = 6 A` for `r ≠ 0`,
matching `4 π G (m / (k_B T)) ρ₀` if and only if `A = 2 π G m ρ₀ / (3 k_B T)`
(`ISOTHERMALFINAL.tex:229-245`). -/
theorem small_r_quadratic_ansatz (A G m kB T ρ₀ r : ℝ)
    (hr : r ≠ 0) (hkB : 0 < kB) (hT : 0 < T) :
    (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * deriv (fun t ↦ A * t ^ 2) s) r = 6 * A ∧
      ((1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * deriv (fun t ↦ A * t ^ 2) s) r =
        4 * Real.pi * G * (m / (kB * T)) * ρ₀ ↔
        A = 2 * Real.pi * G * m * ρ₀ / (3 * kB * T)) := by
  have heq : (fun s ↦ s ^ 2 * deriv (fun t ↦ A * t ^ 2) s) = fun s ↦ 2 * A * s ^ 3 := by
    ext s
    rw [(by simpa using (hasDerivAt_pow 2 s).const_mul A :
      HasDerivAt (fun t : ℝ ↦ A * t ^ 2) (A * (2 * s)) s).deriv]
    ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * A * s ^ 3) (2 * A * (3 * r ^ 2)) r := by
    simpa using (hasDerivAt_pow 3 r).const_mul (2 * A)
  have hlhs : (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * deriv (fun t ↦ A * t ^ 2) s) r = 6 * A := by
    rw [heq, hd2.deriv]; field_simp [hr]; ring
  refine ⟨hlhs, ?_⟩
  rw [hlhs]
  constructor
  · intro h; field_simp [hkB.ne', hT.ne'] at h ⊢; linarith
  · intro h; rw [h]; field_simp [hkB.ne', hT.ne']; ring

/-- The Newtonian potential `Ψ(r) = -C₁ / r + C₂` satisfies the radial Laplace equation
`(1 / r^2) d/dr (r^2 dΨ/dr) = 0` for `r ≠ 0` (`ISOTHERMALFINAL.tex:253-261`). -/
theorem harmonic_radial_solution (C₁ C₂ r : ℝ) (hr : r ≠ 0) :
    (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * deriv (fun t ↦ -C₁ / t + C₂) s) r = 0 := by
  have hev : (fun s ↦ s ^ 2 * deriv (fun t ↦ -C₁ / t + C₂) s) =ᶠ[𝓝 r] fun _ ↦ C₁ := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    have hdiv : HasDerivAt (fun t : ℝ ↦ -C₁ / t + C₂) (-C₁ * -(s ^ 2)⁻¹) s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_inv hs).const_mul (-C₁)).add_const C₂
    rw [hdiv.deriv]; field_simp [hs]
  rw [hev.deriv_eq, deriv_const, mul_zero]

/-- The singular isothermal sphere profile `Ψ(r) = 2 log r - log 2` is an exact solution of the
dimensionless Emden--Chandrasekhar equation on `r > 0` (`ISOTHERMALFINAL.tex:262-290`). -/
theorem singular_isothermal_sphere_solution (r : ℝ) (hr : 0 < r) :
    let Ψ : ℝ → ℝ := fun s ↦ 2 * Real.log s - Real.log 2
    (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Ψ s) r = Real.exp (-Ψ r) := by
  intro Ψ
  have hev : (fun s ↦ s ^ 2 * deriv Ψ s) =ᶠ[𝓝 r] fun s ↦ 2 * s := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s (hs : 0 < s)
    rw [(((Real.hasDerivAt_log hs.ne').const_mul 2).sub_const _ :
      HasDerivAt Ψ (2 * s⁻¹) s).deriv]
    field_simp [hs.ne']
  rw [hev.deriv_eq, (by simpa using (hasDerivAt_id r).const_mul 2 :
    HasDerivAt (fun s : ℝ ↦ 2 * s) 2 r).deriv]
  dsimp only [Ψ]
  rw [show -(2 * Real.log r - Real.log 2) = Real.log 2 - ((2 : ℕ) : ℝ) * Real.log r by ring,
    Real.exp_sub, Real.exp_log (by norm_num), Real.exp_nat_mul, Real.exp_log hr]
  ring

/-- For an inverse-square density `ρ(r) = c / r^2` (`c > 0`) on `r > 0`, the enclosed mass inside
radius `R ≥ 0` is `4 π c R`, which diverges to `atTop` as `R → ∞`
(`ISOTHERMALFINAL.tex:292-302`). -/
theorem singular_isothermal_mass_diverges {ρ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hρ : ∀ r > 0, ρ r = c / r ^ 2) :
    (∀ R : ℝ, 0 ≤ R →
      ∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2 * ρ r = 4 * Real.pi * c * R) ∧
    Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2 * ρ r)
      Filter.atTop Filter.atTop := by
  have hmass : ∀ R : ℝ, 0 ≤ R →
      ∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2 * ρ r = 4 * Real.pi * c * R := by
    intro R hR
    rw [intervalIntegral.integral_of_le hR]
    have hcongr : ∫ r in Set.Ioc 0 R, 4 * Real.pi * r ^ 2 * ρ r =
        ∫ _r in Set.Ioc 0 R, (4 * Real.pi * c) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [hρ r hr.1]; field_simp [hr.1.ne']
    rw [hcongr, ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    ring
  refine ⟨hmass, ?_⟩
  have hpos : 0 < 4 * Real.pi * c := by positivity
  refine (Filter.Tendsto.const_mul_atTop hpos Filter.tendsto_id).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  exact (hmass R hR).symm

/-! ### Section 1.3: Bonnor--Ebert Sphere Relations -/

/-- For a Bonnor--Ebert isothermal sphere truncated at radius `R` by external pressure `P_ext`,
the dimensionless boundary potential satisfies `Ψ(R) = -log(ρ_ext / ρ_c)`
(`ISOTHERMALFINAL.tex:311-335`). -/
theorem bonnorEbert_boundary_potential {ρ P Ψ : ℝ → ℝ} {ρ_c kB T m R P_ext ρ_ext : ℝ}
    (hρc : 0 < ρ_c) (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hρ : ∀ r, ρ r = ρ_c * Real.exp (-Ψ r))
    (hP : ∀ r, P r = (kB * T / m) * ρ r)
    (hPR : P R = P_ext)
    (hρ_ext : ρ_ext = m * P_ext / (kB * T)) :
    Ψ R = -Real.log (ρ_ext / ρ_c) := by
  have hρ_eq : ρ_ext = ρ_c * Real.exp (-Ψ R) := by
    rw [hρ_ext, ← hPR, hP R, hρ R]; field_simp [hkB.ne', hT.ne', hm.ne']
  have hdiv : ρ_ext / ρ_c = Real.exp (-Ψ R) := by rw [hρ_eq]; field_simp [hρc.ne']
  rw [hdiv, Real.log_exp, neg_neg]

/-! ### Section 1.4: Polytrope Isothermal Limit -/

/-- Under the polytropic substitution `θ(ξ) = exp(-Ψ(ξ) / n)` (`n > 0`), `θ(ξ)^n = exp(-Ψ(ξ))`
(`ISOTHERMALFINAL.tex:373-379`). -/
theorem polytrope_rpow_eq_exp (Ψ : ℝ → ℝ) {n ξ : ℝ} (hn : 0 < n) :
    let θ : ℝ → ℝ := fun s ↦ Real.exp (-Ψ s / n)
    (θ ξ) ^ n = Real.exp (-Ψ ξ) := by
  intro θ
  dsimp only [θ]
  rw [← Real.exp_mul]
  congr 1; field_simp [hn.ne']

/-- In the isothermal limit `n → ∞` with `θ_n(s) = exp(-Ψ(s) / n)`, the rescaled radial
Lane--Emden operator `-n (1/ξ^2) (ξ^2 θ_n')'` converges to `(1/ξ^2) (ξ^2 Ψ')'`
(`ISOTHERMALFINAL.tex:370-383`). -/
theorem polytrope_isothermal_limit {Ψ : ℝ → ℝ} {ξ : ℝ}
    (hξ : 0 < ξ) (hΨ : ContDiffAt ℝ 2 Ψ ξ) :
    Filter.Tendsto
      (fun n : ℝ ↦
        -n * (1 / ξ ^ 2) *
          deriv (fun s ↦ s ^ 2 * deriv (fun t ↦ Real.exp (-Ψ t / n)) s) ξ)
      Filter.atTop
      (nhds ((1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Ψ s) ξ)) := by
  have hΨ_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Ψ s :=
    (hΨ.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)
  have hΨ'_diff : DifferentiableAt ℝ (deriv Ψ) ξ :=
    (hΨ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hΨ_diff : DifferentiableAt ℝ Ψ ξ := hΨ.differentiableAt (by norm_num)
  have hquad_diff : DifferentiableAt ℝ (fun s ↦ s ^ 2 * deriv Ψ s) ξ :=
    (hasDerivAt_sq_mul hΨ'_diff).differentiableAt
  have hform : ∀ n : ℝ, n ≠ 0 →
      -n * (1 / ξ ^ 2) *
        deriv (fun s ↦ s ^ 2 * deriv (fun t ↦ Real.exp (-Ψ t / n)) s) ξ =
        Real.exp (-Ψ ξ / n) *
          (-(1 / n) * (deriv Ψ ξ) ^ 2 +
            (1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Ψ s) ξ) := by
    intro n hn
    have hev : (fun s ↦ s ^ 2 * deriv (fun t ↦ Real.exp (-Ψ t / n)) s) =ᶠ[𝓝 ξ]
        fun s ↦ -(1 / n) * (Real.exp (-Ψ s / n) * (s ^ 2 * deriv Ψ s)) := by
      filter_upwards [hΨ_ev] with s hs
      have harg : HasDerivAt (fun t ↦ -Ψ t / n) (-deriv Ψ s / n) s := by
        simpa using (hs.hasDerivAt.neg).div_const n
      rw [harg.exp.deriv]; ring
    have hexp_at : HasDerivAt (fun s ↦ Real.exp (-Ψ s / n))
        (Real.exp (-Ψ ξ / n) * (-deriv Ψ ξ / n)) ξ :=
      (by simpa using (hΨ_diff.hasDerivAt.neg).div_const n :
        HasDerivAt (fun s ↦ -Ψ s / n) (-deriv Ψ ξ / n) ξ).exp
    have hprod : HasDerivAt (fun s ↦ -(1 / n) * (Real.exp (-Ψ s / n) * (s ^ 2 * deriv Ψ s)))
        (-(1 / n) * (Real.exp (-Ψ ξ / n) * (-deriv Ψ ξ / n) * (ξ ^ 2 * deriv Ψ ξ) +
          Real.exp (-Ψ ξ / n) * deriv (fun s ↦ s ^ 2 * deriv Ψ s) ξ)) ξ := by
      simpa using (hexp_at.mul hquad_diff.hasDerivAt).const_mul (-(1 / n))
    rw [hev.deriv_eq, hprod.deriv]
    field_simp [hn, hξ.ne']
  have hexp_tend : Filter.Tendsto (fun n : ℝ ↦ Real.exp (-Ψ ξ / n)) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop Filter.tendsto_id))
  have hinv_tend : Filter.Tendsto (fun n : ℝ ↦ -(1 / n) * (deriv Ψ ξ) ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Filter.tendsto_id).neg.mul_const
      ((deriv Ψ ξ) ^ 2)
  have hrhs_tend : Filter.Tendsto
      (fun n : ℝ ↦ Real.exp (-Ψ ξ / n) *
        (-(1 / n) * (deriv Ψ ξ) ^ 2 +
          (1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Ψ s) ξ))
      Filter.atTop (nhds ((1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Ψ s) ξ)) := by
    convert hexp_tend.mul
      (hinv_tend.add_const ((1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Ψ s) ξ)) using 1
    simp
  refine hrhs_tend.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with n hn
  exact (hform n hn.ne').symm

/-! ### Section 1.5: Homology and Scale Invariance -/

/-- Scale (homology) invariance of the Emden--Chandrasekhar equation: if `Ψ` solves the equation on
`(0, ∞)`, then for any `A > 0`, `Ψ̃(ξ) = Ψ(A ξ) - 2 log A` also solves it on `(0, ∞)`
(`ISOTHERMALFINAL.tex:391-434`). -/
theorem emdenChandrasekhar_homology_invariance {Ψ : ℝ → ℝ} {A : ℝ}
    (hΨ : ContDiffOn ℝ 2 Ψ (Set.Ioi 0))
    (hEC : ∀ u > 0, (1 / u ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Ψ s) u = Real.exp (-Ψ u))
    (hA : 0 < A) :
    let Ψ_tilde : ℝ → ℝ := fun ξ ↦ Ψ (A * ξ) - 2 * Real.log A
    ∀ ξ > 0, (1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Ψ_tilde s) ξ = Real.exp (-Ψ_tilde ξ) := by
  intro Ψ_tilde ξ hξ
  have hev : (fun s ↦ s ^ 2 * deriv Ψ_tilde s) =ᶠ[𝓝 ξ]
      fun s ↦ (1 / A) * ((A * s) ^ 2 * deriv Ψ (A * s)) := by
    filter_upwards [deriv_rescaled_eventuallyEq hA hξ hΨ,
      isOpen_Ioi.mem_nhds hξ] with s hs_eq hs
    have hΨs : DifferentiableAt ℝ Ψ (A * s) :=
      (hΨ.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hA hs))).differentiableAt (by norm_num)
    have hmul : HasDerivAt (fun t ↦ A * t) A s := by simpa using (hasDerivAt_id s).const_mul A
    have hcomp : HasDerivAt (fun t ↦ Ψ (A * t)) (deriv Ψ (A * s) * A) s :=
      hΨs.hasDerivAt.comp s hmul
    have htilde : HasDerivAt Ψ_tilde (deriv Ψ (A * s) * A) s := by
      simpa [Ψ_tilde] using hcomp.sub_const (2 * Real.log A)
    rw [htilde.deriv, ← hcomp.deriv, hs_eq]
  have hAξ : A * ξ ∈ Set.Ioi (0 : ℝ) := mul_pos hA hξ
  have hΨ'_diff : DifferentiableAt ℝ (deriv Ψ) (A * ξ) :=
    ((hΨ.contDiffAt (isOpen_Ioi.mem_nhds hAξ)).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hchain : HasDerivAt (fun s ↦ (A * s) ^ 2 * deriv Ψ (A * s))
      (deriv (fun u ↦ u ^ 2 * deriv Ψ u) (A * ξ) * A) ξ :=
    (hasDerivAt_sq_mul hΨ'_diff).differentiableAt.hasDerivAt.comp ξ
      (by simpa using (hasDerivAt_id ξ).const_mul A)
  rw [hev.deriv_eq, (hchain.const_mul (1 / A)).deriv]
  have hscale :
      (1 / ξ ^ 2) * ((1 / A) * (deriv (fun u ↦ u ^ 2 * deriv Ψ u) (A * ξ) * A)) =
        A ^ 2 * ((1 / (A * ξ) ^ 2) * deriv (fun u ↦ u ^ 2 * deriv Ψ u) (A * ξ)) := by
    field_simp [hξ.ne', hA.ne']
  rw [hscale, hEC (A * ξ) hAξ]
  dsimp only [Ψ_tilde]
  rw [show -(Ψ (A * ξ) - 2 * Real.log A) = ((2 : ℕ) : ℝ) * Real.log A + -Ψ (A * ξ) by
      norm_num; ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log hA]

/-! ### Section 1.6: First-Order and Autonomous Homology Systems -/

/-- Setting `v(ξ) = ξ^2 Ψ'(ξ)` reduces the Emden--Chandrasekhar ODE to the first-order system
`Ψ'(ξ) = v(ξ) / ξ^2` and `v'(ξ) = ξ^2 exp(-Ψ(ξ))` for `ξ > 0`
(`ISOTHERMALFINAL.tex:440-447`). -/
theorem emdenChandrasekhar_firstOrder_system {Ψ : ℝ → ℝ}
    (hEC : ∀ ξ > 0, (1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Ψ s) ξ = Real.exp (-Ψ ξ)) :
    let v : ℝ → ℝ := fun ξ ↦ ξ ^ 2 * deriv Ψ ξ
    ∀ ξ > 0, deriv Ψ ξ = v ξ / ξ ^ 2 ∧ deriv v ξ = ξ ^ 2 * Real.exp (-Ψ ξ) := by
  intro v ξ hξ
  refine ⟨by dsimp only [v]; field_simp [hξ.ne'], ?_⟩
  have h := hEC ξ hξ
  change (1 / ξ ^ 2) * deriv v ξ = Real.exp (-Ψ ξ) at h
  calc deriv v ξ = ξ ^ 2 * ((1 / ξ ^ 2) * deriv v ξ) := by field_simp [hξ.ne']
    _ = ξ ^ 2 * Real.exp (-Ψ ξ) := by rw [h]

/-- In logarithmic homology coordinates `t = log ξ` (`ξ = exp t`), `u(t) = exp t * Ψ'(exp t)` and
`w(t) = (exp t)^2 exp(-Ψ(exp t))` satisfy the autonomous planar system
`u' = -u + w`, `w' = 2 w - u w`, and `dw / du = w (2 - u) / (w - u)`
(`ISOTHERMALFINAL.tex:448-461`). -/
theorem emdenChandrasekhar_homology_autonomous {Ψ : ℝ → ℝ}
    (hΨ : ContDiffOn ℝ 2 Ψ (Set.Ioi 0))
    (hEC : ∀ ξ > 0, (1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Ψ s) ξ = Real.exp (-Ψ ξ)) :
    let u : ℝ → ℝ := fun t ↦ Real.exp t * deriv Ψ (Real.exp t)
    let w : ℝ → ℝ := fun t ↦ (Real.exp t) ^ 2 * Real.exp (-Ψ (Real.exp t))
    ∀ t : ℝ, HasDerivAt u (-u t + w t) t ∧ HasDerivAt w (2 * w t - u t * w t) t ∧
      (w t - u t ≠ 0 → deriv w t / deriv u t = w t * (2 - u t) / (w t - u t)) := by
  intro u w t
  have hξ : 0 < Real.exp t := Real.exp_pos t
  have hΨ_at : ContDiffAt ℝ 2 Ψ (Real.exp t) := hΨ.contDiffAt (isOpen_Ioi.mem_nhds hξ)
  have hΨ_diff : DifferentiableAt ℝ Ψ (Real.exp t) := hΨ_at.differentiableAt (by norm_num)
  have hΨ'_diff : DifferentiableAt ℝ (deriv Ψ) (Real.exp t) :=
    (hΨ_at.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hexp : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  have hode := hEC (Real.exp t) hξ
  rw [(hasDerivAt_sq_mul hΨ'_diff).deriv] at hode
  have h2nd : (Real.exp t) ^ 2 * deriv (deriv Ψ) (Real.exp t) =
      -2 * Real.exp t * deriv Ψ (Real.exp t) +
        (Real.exp t) ^ 2 * Real.exp (-Ψ (Real.exp t)) := by
    have hmul := congrArg ((Real.exp t) ^ 2 * ·) hode
    field_simp [hξ.ne'] at hmul
    have hmul' := congrArg (Real.exp t * ·) hmul
    linarith
  have hu : HasDerivAt u (-u t + w t) t := by
    refine (hexp.fun_mul (hΨ'_diff.hasDerivAt.comp t hexp)).congr_deriv ?_
    dsimp only [u, w, Function.comp_apply]; linarith
  have hw : HasDerivAt w (2 * w t - u t * w t) t := by
    have h1 : HasDerivAt (fun s ↦ (Real.exp s) ^ 2) (2 * Real.exp t * Real.exp t) t := by
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (Real.exp t)).comp t hexp
    have harg : HasDerivAt (fun s ↦ -Ψ (Real.exp s)) (-deriv Ψ (Real.exp t) * Real.exp t) t :=
      (hΨ_diff.hasDerivAt.comp t hexp).fun_neg.congr_deriv (by ring)
    refine (h1.fun_mul harg.exp).congr_deriv ?_
    dsimp only [u, w]; ring
  refine ⟨hu, hw, fun _ ↦ ?_⟩
  rw [hw.deriv, hu.deriv, show -u t + w t = w t - u t by ring]; ring

/-! ### Section 2.1: Schoenberg--Chandrasekhar Core Mass Fraction -/

private lemma mul_rpow_half {x : ℝ} (hx : 0 < x) :
    x * x ^ ((1 : ℝ) / 2) = x ^ ((3 : ℝ) / 2) := by
  calc x * x ^ ((1 : ℝ) / 2) = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
    _ = x ^ (1 + (1 : ℝ) / 2) := (Real.rpow_add hx 1 ((1 : ℝ) / 2)).symm
    _ = x ^ ((3 : ℝ) / 2) := by norm_num

/-- Rescaling the core mass integral `4 π ∫_0^{r_b} ρ(r) r^2 dr` by `r = r₀ ξ` with
`r₀ = a / √(4 π G ρ_c)` gives `(a^3 / (G^(3/2) (4 π)^(1/2) ρ_c^(1/2))) ∫_0^{ξ_b} exp(-Φ(ξ)) ξ^2 dξ`
(`ISOTHERMALFINAL.tex:533-539`, eq. (2.13)). -/
theorem schoenbergChandrasekhar_coreMass_eq {Φ ρ : ℝ → ℝ} {a G ρ_c ξ_b : ℝ}
    (ha : 0 < a) (hG : 0 < G) (hρc : 0 < ρ_c)
    (hρ : ∀ r, ρ r = ρ_c * Real.exp (-Φ (r / (a / Real.sqrt (4 * Real.pi * G * ρ_c))))) :
    let r₀ := a / Real.sqrt (4 * Real.pi * G * ρ_c)
    let r_b := ξ_b * r₀
    4 * Real.pi * ∫ r in (0 : ℝ)..r_b, ρ r * r ^ 2 =
      (a ^ 3 / (G ^ ((3 : ℝ) / 2) * (4 * Real.pi) ^ ((1 : ℝ) / 2) *
        ρ_c ^ ((1 : ℝ) / 2))) *
        ∫ ξ in (0 : ℝ)..ξ_b, Real.exp (-Φ ξ) * ξ ^ 2 := by
  intro r₀ r_b
  have hs_pos : 0 < 4 * Real.pi * G * ρ_c := by positivity
  have hr₀_pos : 0 < r₀ := div_pos ha (Real.sqrt_pos.mpr hs_pos)
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun r ↦ Real.exp (-Φ (r / r₀)) * r ^ 2) (a := (0 : ℝ)) (b := ξ_b) hr₀_pos.ne'
  rw [show (fun ξ ↦ Real.exp (-Φ (r₀ * ξ / r₀)) * (r₀ * ξ) ^ 2) =
      fun ξ ↦ r₀ ^ 2 * (Real.exp (-Φ ξ) * ξ ^ 2) from funext fun ξ ↦ by
        rw [mul_div_cancel_left₀ _ hr₀_pos.ne']; ring,
    intervalIntegral.integral_const_mul, mul_zero, mul_comm r₀ ξ_b, smul_eq_mul] at hcomp
  have hr_eq : ∫ r in (0 : ℝ)..r_b, ρ r * r ^ 2 =
      (ρ_c * r₀ ^ 3) * ∫ ξ in (0 : ℝ)..ξ_b, Real.exp (-Φ ξ) * ξ ^ 2 := by
    rw [show (fun r ↦ ρ r * r ^ 2) = fun r ↦ ρ_c * (Real.exp (-Φ (r / r₀)) * r ^ 2)
        from funext fun r ↦ by rw [hρ r]; ring,
      intervalIntegral.integral_const_mul]
    have hmul := congrArg (r₀ * ·) hcomp
    rw [mul_inv_cancel_left₀ hr₀_pos.ne'] at hmul
    rw [show r_b = ξ_b * r₀ from rfl, ← hmul]; ring
  rw [hr_eq, ← mul_assoc]
  congr 1
  have hsqrt : Real.sqrt (4 * Real.pi * G * ρ_c) =
      (4 * Real.pi) ^ ((1 : ℝ) / 2) * G ^ ((1 : ℝ) / 2) * ρ_c ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hρc.le,
      Real.mul_rpow (by positivity) hG.le]
  have hr3 : r₀ ^ 3 = a ^ 3 /
      ((4 * Real.pi * G * ρ_c) * Real.sqrt (4 * Real.pi * G * ρ_c)) := by
    dsimp only [r₀]
    rw [div_pow, show Real.sqrt (4 * Real.pi * G * ρ_c) ^ 3 =
      Real.sqrt (4 * Real.pi * G * ρ_c) ^ 2 * Real.sqrt (4 * Real.pi * G * ρ_c) by ring,
      Real.sq_sqrt hs_pos.le]
  rw [hr3, hsqrt, ← mul_rpow_half hG]
  field_simp [hG.ne', hρc.ne', Real.pi_ne_zero,
    (by positivity : (4 * Real.pi) ^ ((1 : ℝ) / 2) ≠ 0),
    (by positivity : G ^ ((1 : ℝ) / 2) ≠ 0), (by positivity : ρ_c ^ ((1 : ℝ) / 2) ≠ 0)]

/-- Pressure matching `a^2 ρ_b = K ρ_b^{1 + 1/n}` at the core--envelope interface solves for
`K = a^2 ρ_b^{-1/n}` (`ISOTHERMALFINAL.tex:566-570`, eqs. (2.17)--(2.18)). -/
theorem schoenbergChandrasekhar_matching_K {a ρ_b K n : ℝ}
    (hρb : 0 < ρ_b) (hn : n ≠ 0)
    (hmatch : a ^ 2 * ρ_b = K * ρ_b ^ (1 + 1 / n)) :
    K = a ^ 2 * ρ_b ^ (-1 / n) := by
  rw [Real.rpow_add hρb, Real.rpow_one] at hmatch
  have hinv : ρ_b ^ (1 / n) * ρ_b ^ (-1 / n) = 1 := by
    rw [← Real.rpow_add hρb, show 1 / n + -1 / n = 0 by field_simp [hn]; norm_num, Real.rpow_zero]
  have h1 : a ^ 2 = K * ρ_b ^ (1 / n) := by
    have := congrArg (· / ρ_b) hmatch; field_simp [hρb.ne'] at this; exact this
  rw [h1, mul_assoc, hinv, mul_one]

/-- For an `n = 3` radiative polytropic envelope with `K = a^2 ρ_b^{-1/3}` and
`ρ_b = ρ_c exp(-Φ(ξ_b))`, the total stellar mass is
`M = 4 π ω₃ (a^3 / G^(3/2)) ρ_c^(-1/2) exp(Φ(ξ_b) / 2)`
(`ISOTHERMALFINAL.tex:574-580`, eqs. (2.19)--(2.20)). -/
theorem schoenbergChandrasekhar_envelopeMass_n3 {Φ : ℝ → ℝ} {a G ρ_c ρ_b K ω₃ ξ_b : ℝ}
    (ha : 0 < a) (hG : 0 < G) (hρc : 0 < ρ_c)
    (hρb : ρ_b = ρ_c * Real.exp (-Φ ξ_b))
    (hK : K = a ^ 2 * ρ_b ^ (-1 / (3 : ℝ))) :
    4 * Real.pi * ω₃ * (K / G) ^ ((3 : ℝ) / 2) =
      4 * Real.pi * ω₃ * (a ^ 3 / G ^ ((3 : ℝ) / 2)) *
        ρ_c ^ (-1 / (2 : ℝ)) * Real.exp (Φ ξ_b / 2) := by
  have hρb_pos : 0 < ρ_b := by rw [hρb]; exact mul_pos hρc (Real.exp_pos _)
  have hpow : (K / G) ^ ((3 : ℝ) / 2) =
      (a ^ 3 / G ^ ((3 : ℝ) / 2)) * ρ_b ^ (-1 / (2 : ℝ)) := by
    rw [show K / G = (a ^ 2 / G) * ρ_b ^ (-1 / (3 : ℝ)) by rw [hK]; ring,
      Real.mul_rpow (div_nonneg (sq_nonneg a) hG.le) (Real.rpow_pos_of_pos hρb_pos _).le,
      Real.div_rpow (sq_nonneg a) hG.le, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le,
      ← Real.rpow_mul hρb_pos.le]
    norm_num
  have hρb_pow : ρ_b ^ (-1 / (2 : ℝ)) = ρ_c ^ (-1 / (2 : ℝ)) * Real.exp (Φ ξ_b / 2) := by
    rw [hρb, Real.mul_rpow hρc.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  rw [hpow, hρb_pow]; ring

/-- Corrected core mass fraction (fixing the sign error in eq. (2.21),
`ISOTHERMALFINAL.tex:587`): dividing core mass by total mass yields
`J(ξ_b) exp(-Φ(ξ_b) / 2) / ((4 π)^(3/2) ω₃)`. -/
theorem schoenbergChandrasekhar_coreMassFraction_corrected
    {Φ ρ : ℝ → ℝ} {a G ρ_c ρ_b K ω₃ ξ_b : ℝ}
    (ha : 0 < a) (hG : 0 < G) (hρc : 0 < ρ_c) (hω : ω₃ ≠ 0)
    (hρ : ∀ r, ρ r = ρ_c * Real.exp (-Φ (r / (a / Real.sqrt (4 * Real.pi * G * ρ_c)))))
    (hρb : ρ_b = ρ_c * Real.exp (-Φ ξ_b))
    (hK : K = a ^ 2 * ρ_b ^ (-1 / (3 : ℝ))) :
    let r₀ := a / Real.sqrt (4 * Real.pi * G * ρ_c)
    let r_b := ξ_b * r₀
    let coreMass := 4 * Real.pi * ∫ r in (0 : ℝ)..r_b, ρ r * r ^ 2
    let totalMass := 4 * Real.pi * ω₃ * (K / G) ^ ((3 : ℝ) / 2)
    let J := ∫ ξ in (0 : ℝ)..ξ_b, Real.exp (-Φ ξ) * ξ ^ 2
    coreMass / totalMass =
      J * Real.exp (-Φ ξ_b / 2) / ((4 * Real.pi) ^ ((3 : ℝ) / 2) * ω₃) := by
  intro r₀ r_b coreMass totalMass J
  have hcore : coreMass = (a ^ 3 / (G ^ ((3 : ℝ) / 2) * (4 * Real.pi) ^ ((1 : ℝ) / 2) *
      ρ_c ^ ((1 : ℝ) / 2))) * J := schoenbergChandrasekhar_coreMass_eq ha hG hρc hρ
  have henv : totalMass = 4 * Real.pi * ω₃ * (a ^ 3 / G ^ ((3 : ℝ) / 2)) *
      ρ_c ^ (-1 / (2 : ℝ)) * Real.exp (Φ ξ_b / 2) :=
    schoenbergChandrasekhar_envelopeMass_n3 ha hG hρc hρb hK
  have hρc_inv : ρ_c ^ (-1 / (2 : ℝ)) = (ρ_c ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show (-1 / (2 : ℝ)) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hρc.le]
  have hG32 : G ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  have h4pi12 : (4 * Real.pi) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
  have hρ12 : ρ_c ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
  rw [hcore, henv, hρc_inv, ← mul_rpow_half (show (0 : ℝ) < 4 * Real.pi by positivity),
    show Real.exp (-Φ ξ_b / 2) = (Real.exp (Φ ξ_b / 2))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
  field_simp [ha.ne', hω, hG32, h4pi12, hρ12, Real.exp_ne_zero _, Real.pi_ne_zero]

/-- Concrete Case-1 counterexample (`a = G = ρ_c = ω₃ = J = 1`, `Φ(ξ_b) = 2`) witnessing the
sign typo `exp(+Φ(ξ_b)/2)` instead of `exp(-Φ(ξ_b)/2)` in eq. (2.21)
(`ISOTHERMALFINAL.tex:587`). -/
theorem schoenbergChandrasekhar_eq_2_21_counterexample :
    let a : ℝ := 1
    let G : ℝ := 1
    let ρ_c : ℝ := 1
    let ω₃ : ℝ := 1
    let Φ : ℝ → ℝ := fun _ ↦ 2
    let ξ_b : ℝ := (3 * Real.exp 2) ^ ((1 : ℝ) / 3)
    let r₀ : ℝ := a / Real.sqrt (4 * Real.pi * G * ρ_c)
    let r_b : ℝ := ξ_b * r₀
    let ρ : ℝ → ℝ := fun r ↦ ρ_c * Real.exp (-Φ (r / r₀))
    let ρ_b : ℝ := ρ_c * Real.exp (-Φ ξ_b)
    let K : ℝ := a ^ 2 * ρ_b ^ (-1 / (3 : ℝ))
    let coreMass : ℝ := 4 * Real.pi * ∫ r in (0 : ℝ)..r_b, ρ r * r ^ 2
    let totalMass : ℝ := 4 * Real.pi * ω₃ * (K / G) ^ ((3 : ℝ) / 2)
    let J : ℝ := ∫ ξ in (0 : ℝ)..ξ_b, Real.exp (-Φ ξ) * ξ ^ 2
    J = 1 ∧ Φ ξ_b = 2 ∧
      coreMass / totalMass =
        J * Real.exp (-Φ ξ_b / 2) / ((4 * Real.pi) ^ ((3 : ℝ) / 2) * ω₃) ∧
      coreMass / totalMass ≠
        J * Real.exp (Φ ξ_b / 2) / ((4 * Real.pi) ^ ((3 : ℝ) / 2) * ω₃) := by
  intro a G ρ_c ω₃ Φ ξ_b r₀ r_b ρ ρ_b K coreMass totalMass J
  have hJ : J = 1 := by
    have hcube : ξ_b ^ 3 = 3 * Real.exp 2 := by
      dsimp only [ξ_b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    dsimp only [J, Φ]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num [hcube, Real.exp_neg]
  have hfrac : coreMass / totalMass =
      J * Real.exp (-Φ ξ_b / 2) / ((4 * Real.pi) ^ ((3 : ℝ) / 2) * ω₃) :=
    schoenbergChandrasekhar_coreMassFraction_corrected
      one_pos one_pos one_pos one_ne_zero (fun _ ↦ rfl) rfl rfl
  refine ⟨hJ, rfl, hfrac, ?_⟩
  rw [hfrac, hJ]
  intro heq
  have hden : (4 * Real.pi) ^ ((3 : ℝ) / 2) * ω₃ ≠ 0 := by positivity
  have hmul := congrArg (· * ((4 * Real.pi) ^ ((3 : ℝ) / 2) * ω₃)) heq
  field_simp [hden] at hmul
  have harg := Real.exp_injective (by simpa [Φ, ω₃] using hmul :
    Real.exp (-(2 : ℝ) / 2) = Real.exp ((2 : ℝ) / 2))
  norm_num at harg

/-- For any `C^2` solution `Φ` of the Emden--Chandrasekhar ODE on `(0, ∞)` that is `C^1` at `0`
with `Φ(0) = 0`, any boundary radius `ξ_b > 0` satisfies `J(ξ_b) > 0` and `Φ(ξ_b) > 0`, so the
uncorrected eq. (2.21) fails for every regular solution (`ISOTHERMALFINAL.tex:587`). -/
theorem schoenbergChandrasekhar_eq_2_21_ne_of_solution
    {Φ ρ : ℝ → ℝ} {a G ρ_c ρ_b K ω₃ ξ_b : ℝ}
    (ha : 0 < a) (hG : 0 < G) (hρc : 0 < ρ_c) (hω : ω₃ ≠ 0) (hξb : 0 < ξ_b)
    (hΦ_c2 : ContDiffOn ℝ 2 Φ (Set.Ioi 0))
    (hΦ_c1 : ContDiffAt ℝ 1 Φ 0) (hΦ0 : Φ 0 = 0)
    (hEC : ∀ ξ > 0, (1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Φ s) ξ = Real.exp (-Φ ξ))
    (hρ : ∀ r, ρ r = ρ_c * Real.exp (-Φ (r / (a / Real.sqrt (4 * Real.pi * G * ρ_c)))))
    (hρb : ρ_b = ρ_c * Real.exp (-Φ ξ_b))
    (hK : K = a ^ 2 * ρ_b ^ (-1 / (3 : ℝ))) :
    let r₀ := a / Real.sqrt (4 * Real.pi * G * ρ_c)
    let r_b := ξ_b * r₀
    let coreMass := 4 * Real.pi * ∫ r in (0 : ℝ)..r_b, ρ r * r ^ 2
    let totalMass := 4 * Real.pi * ω₃ * (K / G) ^ ((3 : ℝ) / 2)
    let J := ∫ ξ in (0 : ℝ)..ξ_b, Real.exp (-Φ ξ) * ξ ^ 2
    0 < J ∧ 0 < Φ ξ_b ∧
      coreMass / totalMass ≠
        J * Real.exp (Φ ξ_b / 2) / ((4 * Real.pi) ^ ((3 : ℝ) / 2) * ω₃) := by
  intro r₀ r_b coreMass totalMass J
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 ξ_b) := fun s hs ↦
    (eq_or_lt_of_le hs.1).elim
      (fun hs0 ↦ hs0 ▸ hΦ_c1.continuousAt.continuousWithinAt)
      (fun hsp ↦ (hΦ_c2.contDiffAt (isOpen_Ioi.mem_nhds hsp)).continuousAt.continuousWithinAt)
  have hΦ'_cont : ContinuousOn (fun s ↦ s ^ 2 * deriv Φ s) (Set.Icc 0 ξ_b) :=
    (continuous_pow 2).continuousOn.mul fun s hs ↦
      (eq_or_lt_of_le hs.1).elim
        (fun hs0 ↦ hs0 ▸
          (hΦ_c1.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt)
        (fun hsp ↦ ((hΦ_c2.contDiffAt (isOpen_Ioi.mem_nhds hsp)).derivWithin (m := 1)
          (by norm_num)).continuousAt.continuousWithinAt)
  have hΦ'_pos : ∀ s ∈ Set.Ioo 0 ξ_b, 0 < deriv Φ s := by
    intro s hs
    have hmono : StrictMonoOn (fun t ↦ t ^ 2 * deriv Φ t) (Set.Icc 0 s) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 s)
        (hΦ'_cont.mono (Set.Icc_subset_Icc_right hs.2.le)) fun t ht ↦ ?_
      have ht_pos : 0 < t := (interior_Icc (a := (0 : ℝ)) (b := s) ▸ ht).1
      calc 0 < t ^ 2 * Real.exp (-Φ t) := mul_pos (sq_pos_of_pos ht_pos) (Real.exp_pos _)
        _ = t ^ 2 * ((1 / t ^ 2) * deriv (fun u ↦ u ^ 2 * deriv Φ u) t) := by
            rw [hEC t ht_pos]
        _ = deriv (fun u ↦ u ^ 2 * deriv Φ u) t := by field_simp [ht_pos.ne']
    have h0s : (0 : ℝ) ^ 2 * deriv Φ 0 < s ^ 2 * deriv Φ s :=
      hmono (Set.left_mem_Icc.mpr hs.1.le) (Set.right_mem_Icc.mpr hs.1.le) hs.1
    rw [zero_pow (by norm_num), zero_mul] at h0s
    exact pos_of_mul_pos_right h0s (sq_nonneg s)
  have hΦ_mono : StrictMonoOn Φ (Set.Icc 0 ξ_b) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 ξ_b) hΦ_cont fun s hs ↦
      hΦ'_pos s (interior_Icc (a := (0 : ℝ)) (b := ξ_b) ▸ hs)
  have hΦξb_pos : 0 < Φ ξ_b := hΦ0 ▸
    hΦ_mono (Set.left_mem_Icc.mpr hξb.le) (Set.right_mem_Icc.mpr hξb.le) hξb
  have hJ_pos : 0 < J :=
    intervalIntegral.integral_pos hξb (hΦ_cont.neg.rexp.mul (continuous_pow 2).continuousOn)
      (fun ξ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      ⟨ξ_b, Set.right_mem_Icc.mpr hξb.le, mul_pos (Real.exp_pos _) (sq_pos_of_pos hξb)⟩
  refine ⟨hJ_pos, hΦξb_pos, ?_⟩
  rw [schoenbergChandrasekhar_coreMassFraction_corrected ha hG hρc hω hρ hρb hK]
  intro heq
  have hden : (4 * Real.pi) ^ ((3 : ℝ) / 2) * ω₃ ≠ 0 := by positivity
  have hmul := congrArg (· * ((4 * Real.pi) ^ ((3 : ℝ) / 2) * ω₃)) heq
  field_simp [hden] at hmul
  have harg := Real.exp_injective (mul_left_cancel₀ hJ_pos.ne'
    (show J * Real.exp (-(Φ ξ_b / 2)) = J * Real.exp (Φ ξ_b / 2) from hmul))
  linarith

end

end Papers.arxiv_2511_08814
