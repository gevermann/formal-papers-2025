module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2507_00747.BeamPDE

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for the Dimensionless Beam PDE Statement

Smooth clamped counterexamples refuting the stated non-dimensionalization scales and trailing
`= 0` in Section 4.2, Eqs. `\eqref{eq:beam}`–`\eqref{eq:beam_nd}` (lines 350–360) of
Delgado-Cano, Kracht, Fasel, and Herrmann, *SINDy on slow manifolds* (`arXiv:2507.00747v1`).

## Main declarations

- `beamBuckledBeam`, `beamBuckledBeamZero`, `beamBuckledBeamDamped`, `beamBuckledProfile`,
  `integral_deriv_sq_beamBuckledProfile`, `beamSolvesDim_beamBuckledProfile`,
  `beamBuckledPaperND`, `beamRegular_beamBuckledPaperND`, `beamClampedOn_beamBuckledPaperND`,
  `beamPaperNDRhs_beamBuckledPaperND_at_zero`, `not_beamSolvesPaperND_beamBuckled`,
  `not_beamSolvesRepairedND_paperParams_beamBuckled`.
- `beamSolvesPaperND_implies_accel_zero`, `beamOscProfile`, `not_beamSolvesPaperND_beamOscProfile`,
  `beamGrowthProfile`, `beamSolvesRepairedND_beamGrowthProfile`,
  `not_beamSolvesPaperND_beamGrowthProfile`.

## Source correspondence

- `manuscript_arxiv.tex`, Section 4.2, Eqs. `\eqref{eq:beam}` and
  `\eqref{eq:beam_nd}`, lines 350–360.
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

open scoped ContDiff

section BeamCounterexamples

/-! #### Shared calculus helpers for trigonometric derivatives and iterated derivatives -/

private lemma iteratedDeriv_two_eq (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma iteratedDeriv_four_eq_two (f : ℝ → ℝ) :
    iteratedDeriv 4 f = iteratedDeriv 2 (iteratedDeriv 2 f) := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

private lemma deriv_cos_mul (k x : ℝ) :
    deriv (fun s : ℝ ↦ Real.cos (k * s)) x = -k * Real.sin (k * x) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ k * s) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (k * s)) (-Real.sin (k * x) * k) x :=
    (Real.hasDerivAt_cos (k * x)).comp x h1
  rw [h2.deriv]
  ring

private lemma deriv_sin_mul (k x : ℝ) :
    deriv (fun s : ℝ ↦ Real.sin (k * s)) x = k * Real.cos (k * x) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ k * s) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (k * s)) (Real.cos (k * x) * k) x :=
    (Real.hasDerivAt_sin (k * x)).comp x h1
  rw [h2.deriv]
  ring

private lemma deriv_exp_mul (k x : ℝ) :
    deriv (fun s : ℝ ↦ Real.exp (k * s)) x = k * Real.exp (k * x) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ k * s) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (k * s)) (Real.exp (k * x) * k) x :=
    (Real.hasDerivAt_exp (k * x)).comp x h1
  rw [h2.deriv]
  ring

/-! #### Stationary smooth clamped counterexample on `[0, 2]` -/

/-- Physical parameters `L = 2, ρ = 1, A = 1, E = 1, I = 1, N = 2π²` with damping `C ≥ 0`. -/
noncomputable def beamBuckledBeam (C : ℝ) (hC : 0 ≤ C) : EulerBernoulliBeam where
  rho := 1
  area := 1
  young := 1
  inertia := 1
  damping := C
  axialLoad := 2 * Real.pi ^ 2
  length := 2
  rho_pos := one_pos
  area_pos := one_pos
  young_pos := one_pos
  inertia_pos := one_pos
  damping_nonneg := hC
  length_pos := two_pos

/-- Undamped (`C = 0`) physical parameters `L = 2, ρ = 1, A = 1, E = 1, I = 1, N = 2π²`. -/
noncomputable def beamBuckledBeamZero : EulerBernoulliBeam :=
  beamBuckledBeam 0 le_rfl

/-- Strictly damped (`C = 1 > 0`) physical parameters `L = 2, ρ = 1, A = 1, E = 1, I = 1,
N = 2π²`. -/
noncomputable def beamBuckledBeamDamped : EulerBernoulliBeam :=
  beamBuckledBeam 1 zero_le_one

/-- Exact smooth stationary buckled deflection profile $w(x, t) = 2(1 - \cos(\pi x))$ on `[0, 2]`.
-/
noncomputable def beamBuckledProfile (x _t : ℝ) : ℝ :=
  2 * (1 - Real.cos (Real.pi * x))

/-- `beamBuckledProfile` is $C^4$-smooth in space and $C^2$-smooth in time. -/
theorem beamRegular_beamBuckledProfile : BeamRegular beamBuckledProfile := by
  refine ⟨fun t ↦ ?_, fun x ↦ ?_⟩
  · change ContDiff ℝ 4 (fun x : ℝ ↦ 2 * (1 - Real.cos (Real.pi * x)))
    fun_prop
  · change ContDiff ℝ 2 (fun _ : ℝ ↦ 2 * (1 - Real.cos (Real.pi * x)))
    exact contDiff_const

private lemma deriv_beamBuckledProfile_x (x t : ℝ) :
    deriv (fun s ↦ beamBuckledProfile s t) x = 2 * Real.pi * Real.sin (Real.pi * x) := by
  have hfun : (fun s ↦ beamBuckledProfile s t) = fun s ↦ 2 - 2 * Real.cos (Real.pi * s) := by
    ext s
    simp only [beamBuckledProfile]
    ring
  have hd : DifferentiableAt ℝ (fun s ↦ Real.cos (Real.pi * s)) x := by fun_prop
  rw [hfun, deriv_const_sub, deriv_const_mul _ hd, deriv_cos_mul]
  ring

private lemma iteratedDeriv_two_beamBuckledProfile_x (x t : ℝ) :
    iteratedDeriv 2 (fun s ↦ beamBuckledProfile s t) x =
      2 * Real.pi ^ 2 * Real.cos (Real.pi * x) := by
  rw [iteratedDeriv_two_eq]
  have hfun : deriv (fun s ↦ beamBuckledProfile s t) =
      fun s ↦ (2 * Real.pi) * Real.sin (Real.pi * s) :=
    funext fun s ↦ deriv_beamBuckledProfile_x s t
  have hd : DifferentiableAt ℝ (fun s ↦ Real.sin (Real.pi * s)) x := by fun_prop
  rw [hfun, deriv_const_mul _ hd, deriv_sin_mul]
  ring

private lemma iteratedDeriv_four_beamBuckledProfile_x (x t : ℝ) :
    iteratedDeriv 4 (fun s ↦ beamBuckledProfile s t) x =
      -(2 * Real.pi ^ 4 * Real.cos (Real.pi * x)) := by
  have h2 : iteratedDeriv 2 (fun s ↦ beamBuckledProfile s t) =
      fun s ↦ (2 * Real.pi ^ 2) * Real.cos (Real.pi * s) :=
    funext fun s ↦ iteratedDeriv_two_beamBuckledProfile_x s t
  rw [iteratedDeriv_four_eq_two, h2, iteratedDeriv_two_eq]
  have hd1 : deriv (fun s ↦ (2 * Real.pi ^ 2) * Real.cos (Real.pi * s)) =
      fun s ↦ -(2 * Real.pi ^ 3) * Real.sin (Real.pi * s) := by
    ext s
    have hd : DifferentiableAt ℝ (fun u ↦ Real.cos (Real.pi * u)) s := by fun_prop
    rw [deriv_const_mul _ hd, deriv_cos_mul]
    ring
  have hd2 : DifferentiableAt ℝ (fun s ↦ Real.sin (Real.pi * s)) x := by fun_prop
  rw [hd1, deriv_const_mul _ hd2, deriv_sin_mul]
  ring

/-- `beamBuckledProfile` satisfies the clamped boundary conditions on `[0, 2]`. -/
theorem beamClampedOn_beamBuckledProfile : BeamClampedOn 0 2 beamBuckledProfile := by
  rw [beamClampedOn_iff]
  intro t
  have h0 : beamBuckledProfile 0 t = 0 := by simp [beamBuckledProfile]
  have h2 : beamBuckledProfile 2 t = 0 := by
    simp [beamBuckledProfile, mul_comm Real.pi 2, Real.cos_two_pi]
  have hd0 : deriv (fun s ↦ beamBuckledProfile s t) 0 = 0 := by
    simp [deriv_beamBuckledProfile_x]
  have hd2 : deriv (fun s ↦ beamBuckledProfile s t) 2 = 0 := by
    simp [deriv_beamBuckledProfile_x, mul_comm Real.pi 2, Real.sin_two_pi]
  exact ⟨h0, hd0, h2, hd2⟩

private lemma integral_sin_sq_pi_mul_two :
    ∫ x in (0 : ℝ)..2, (Real.sin (Real.pi * x)) ^ 2 = 1 := by
  let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * Real.pi * x) / (4 * Real.pi)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt F ((Real.sin (Real.pi * x)) ^ 2) x := by
    intro x _
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * Real.pi * u))
        (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
      (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x h1
    have h3 : HasDerivAt (fun u : ℝ ↦ u / 2 - Real.sin (2 * Real.pi * u) / (4 * Real.pi))
        (1 / 2 - Real.cos (2 * Real.pi * x) * (2 * Real.pi) / (4 * Real.pi)) x :=
      ((hasDerivAt_id x).div_const 2).fun_sub (h2.div_const (4 * Real.pi))
    have hcos : Real.cos (2 * Real.pi * x) = 1 - 2 * (Real.sin (Real.pi * x)) ^ 2 := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]
      linarith [Real.cos_sq_add_sin_sq (Real.pi * x)]
    have hval : 1 / 2 - Real.cos (2 * Real.pi * x) * (2 * Real.pi) / (4 * Real.pi) =
        (Real.sin (Real.pi * x)) ^ 2 := by
      rw [hcos]
      field_simp [hpi]
      ring
    rwa [hval] at h3
  have hcont : Continuous (fun x ↦ (Real.sin (Real.pi * x)) ^ 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 2)]
  have h4pi : Real.sin (2 * Real.pi * 2) = 0 := by
    rw [show (2 : ℝ) * Real.pi * 2 = ((4 : ℕ) : ℝ) * Real.pi by ring]
    exact Real.sin_nat_mul_pi 4
  simp [F, h4pi]

/-- Exact spatial gradient energy integral $\int_0^2 (\partial_x w)^2 \, dx = 4\pi^2$ for
`beamBuckledProfile`. -/
theorem integral_deriv_sq_beamBuckledProfile (t : ℝ) :
    ∫ x in (0 : ℝ)..2, (deriv (fun s ↦ beamBuckledProfile s t) x) ^ 2 = 4 * Real.pi ^ 2 := by
  have hfun : (fun x ↦ (deriv (fun s ↦ beamBuckledProfile s t) x) ^ 2) =
      fun x ↦ 4 * Real.pi ^ 2 * (Real.sin (Real.pi * x)) ^ 2 := by
    ext x
    rw [deriv_beamBuckledProfile_x]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_sin_sq_pi_mul_two, mul_one]

/-- `beamBuckledProfile` solves the dimensional Euler–Bernoulli / von Kármán beam PDE on
`[0, 2]` for every damping `C ≥ 0` (and satisfies the pointwise PDE everywhere on `ℝ × ℝ`). -/
theorem beamSolvesDim_beamBuckledProfile (C : ℝ) (hC : 0 ≤ C) :
    BeamSolvesDim (beamBuckledBeam C hC) beamBuckledProfile := by
  refine ⟨beamRegular_beamBuckledProfile, beamClampedOn_beamBuckledProfile, ?_⟩
  intro x _ t
  have hdt : deriv (beamBuckledProfile x) t = 0 := deriv_const t _
  have hdtt : iteratedDeriv 2 (beamBuckledProfile x) t = 0 := by
    rw [iteratedDeriv_two_eq]
    have h0 : deriv (beamBuckledProfile x) = fun _ ↦ (0 : ℝ) := funext fun s ↦ deriv_const s _
    rw [h0, deriv_const]
  simp only [beamBuckledBeam]
  rw [hdtt, hdt, iteratedDeriv_four_beamBuckledProfile_x,
    iteratedDeriv_two_beamBuckledProfile_x, integral_deriv_sq_beamBuckledProfile]
  ring

/-- Paper's spatial/temporal rescaling of `beamBuckledProfile` on `[-1, 1]` with deflection scale
`W₀`: $w_{\mathrm{nd}}(\xi, \tau) = w(\xi + 1, 4\tau) / W_0$. -/
noncomputable def beamBuckledPaperND (W₀ ξ τ : ℝ) : ℝ :=
  beamBuckledProfile (ξ + 1) (4 * τ) / W₀

private lemma beamBuckledPaperND_eq (W₀ ξ τ : ℝ) :
    beamBuckledPaperND W₀ ξ τ = (2 / W₀) * (1 + Real.cos (Real.pi * ξ)) := by
  simp only [beamBuckledPaperND, beamBuckledProfile]
  have hcos : Real.cos (Real.pi * (ξ + 1)) = -Real.cos (Real.pi * ξ) := by
    rw [mul_add, mul_one, Real.cos_add_pi]
  rw [hcos]
  ring

private lemma deriv_beamBuckledPaperND_x (W₀ ξ τ : ℝ) :
    deriv (fun s ↦ beamBuckledPaperND W₀ s τ) ξ =
      -(2 * Real.pi / W₀) * Real.sin (Real.pi * ξ) := by
  have hfun : (fun s ↦ beamBuckledPaperND W₀ s τ) =
      fun s ↦ (2 / W₀) * (1 + Real.cos (Real.pi * s)) :=
    funext fun s ↦ beamBuckledPaperND_eq W₀ s τ
  have hd : DifferentiableAt ℝ (fun s ↦ 1 + Real.cos (Real.pi * s)) ξ := by fun_prop
  have hdcos : DifferentiableAt ℝ (fun s ↦ Real.cos (Real.pi * s)) ξ := by fun_prop
  rw [hfun, deriv_const_mul _ hd, deriv_const_add, deriv_cos_mul]
  ring

/-- `beamBuckledPaperND W₀` is $C^4$-smooth in space and $C^2$-smooth in time. -/
theorem beamRegular_beamBuckledPaperND (W₀ : ℝ) : BeamRegular (beamBuckledPaperND W₀) := by
  refine ⟨fun τ ↦ ?_, fun ξ ↦ ?_⟩
  · change ContDiff ℝ 4 (fun ξ : ℝ ↦ 2 * (1 - Real.cos (Real.pi * (ξ + 1))) / W₀)
    fun_prop
  · change ContDiff ℝ 2 (fun _ : ℝ ↦ 2 * (1 - Real.cos (Real.pi * (ξ + 1))) / W₀)
    exact contDiff_const

/-- `beamBuckledPaperND W₀` satisfies the clamped boundary conditions on `[-1, 1]`. -/
theorem beamClampedOn_beamBuckledPaperND (W₀ : ℝ) :
    BeamClampedOn (-1) 1 (beamBuckledPaperND W₀) := by
  rw [beamClampedOn_iff]
  intro τ
  have hcos_pos : Real.cos (Real.pi * (1 + 1)) = 1 := by
    rw [show Real.pi * ((1 : ℝ) + 1) = 2 * Real.pi by ring, Real.cos_two_pi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [beamBuckledPaperND, beamBuckledProfile]
  · simp [deriv_beamBuckledPaperND_x, Real.sin_neg, Real.sin_pi]
  · simp [beamBuckledPaperND, beamBuckledProfile, hcos_pos]
  · simp [deriv_beamBuckledPaperND_x, Real.sin_pi]

private lemma iteratedDeriv_two_beamBuckledPaperND_x (W₀ ξ τ : ℝ) :
    iteratedDeriv 2 (fun s ↦ beamBuckledPaperND W₀ s τ) ξ =
      -(2 * Real.pi ^ 2 / W₀) * Real.cos (Real.pi * ξ) := by
  rw [iteratedDeriv_two_eq]
  have hfun : deriv (fun s ↦ beamBuckledPaperND W₀ s τ) =
      fun s ↦ -(2 * Real.pi / W₀) * Real.sin (Real.pi * s) :=
    funext fun s ↦ deriv_beamBuckledPaperND_x W₀ s τ
  have hd : DifferentiableAt ℝ (fun s ↦ Real.sin (Real.pi * s)) ξ := by fun_prop
  rw [hfun, deriv_const_mul _ hd, deriv_sin_mul]
  ring

private lemma iteratedDeriv_four_beamBuckledPaperND_x (W₀ ξ τ : ℝ) :
    iteratedDeriv 4 (fun s ↦ beamBuckledPaperND W₀ s τ) ξ =
      (2 * Real.pi ^ 4 / W₀) * Real.cos (Real.pi * ξ) := by
  have h2 : iteratedDeriv 2 (fun s ↦ beamBuckledPaperND W₀ s τ) =
      fun s ↦ -(2 * Real.pi ^ 2 / W₀) * Real.cos (Real.pi * s) :=
    funext fun s ↦ iteratedDeriv_two_beamBuckledPaperND_x W₀ s τ
  rw [iteratedDeriv_four_eq_two, h2, iteratedDeriv_two_eq]
  have h1 : deriv (fun s ↦ -(2 * Real.pi ^ 2 / W₀) * Real.cos (Real.pi * s)) =
      fun s ↦ (2 * Real.pi ^ 3 / W₀) * Real.sin (Real.pi * s) := by
    ext s
    have hd : DifferentiableAt ℝ (fun u ↦ Real.cos (Real.pi * u)) s := by fun_prop
    rw [deriv_const_mul _ hd, deriv_cos_mul]
    ring
  have hd2 : DifferentiableAt ℝ (fun s ↦ Real.sin (Real.pi * s)) ξ := by fun_prop
  rw [h1, deriv_const_mul _ hd2, deriv_sin_mul]
  ring

private lemma integral_sin_sq_pi_symm_one :
    ∫ ξ in (-1 : ℝ)..1, (Real.sin (Real.pi * ξ)) ^ 2 = 1 := by
  have hshift := intervalIntegral.integral_comp_add_right
    (fun x ↦ (Real.sin (Real.pi * x)) ^ 2) (-1 : ℝ) (a := (0 : ℝ)) (b := 2)
  have hper : ∀ x : ℝ, (Real.sin (Real.pi * (x + -1))) ^ 2 = (Real.sin (Real.pi * x)) ^ 2 := by
    intro x
    rw [mul_add, mul_neg_one, ← sub_eq_add_neg, Real.sin_sub_pi]
    ring
  simp_rw [hper] at hshift
  rw [zero_add, show (2 : ℝ) + (-1 : ℝ) = 1 by norm_num] at hshift
  linarith [integral_sin_sq_pi_mul_two]

private lemma integral_deriv_sq_beamBuckledPaperND (W₀ τ : ℝ) :
    ∫ ξ in (-1 : ℝ)..1, (deriv (fun s ↦ beamBuckledPaperND W₀ s τ) ξ) ^ 2 =
      4 * Real.pi ^ 2 / W₀ ^ 2 := by
  have hfun : (fun ξ ↦ (deriv (fun s ↦ beamBuckledPaperND W₀ s τ) ξ) ^ 2) =
      fun ξ ↦ (4 * Real.pi ^ 2 / W₀ ^ 2) * (Real.sin (Real.pi * ξ)) ^ 2 := by
    ext ξ
    rw [deriv_beamBuckledPaperND_x]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_sin_sq_pi_symm_one, mul_one]

/-- Exact evaluation of the paper's dimensionless residual on `beamBuckledPaperND W₀` at `ξ = 0`,
`τ = 0`: $(2\pi^4 / W_0)(3 + 4(1 - 1/W_0^2))$. -/
theorem beamPaperNDRhs_beamBuckledPaperND_at_zero (C : ℝ) (hC : 0 ≤ C) {W₀ : ℝ}
    (hW₀ : W₀ ≠ 0) :
    beamPaperNDRhs
        (beamPaperC₁ (beamBuckledBeam C hC))
        (beamPaperC₂ (beamBuckledBeam C hC))
        (beamPaperC₃ (beamBuckledBeam C hC))
        1 (beamBuckledPaperND W₀) 0 0 =
      (2 * Real.pi ^ 4 / W₀) * (3 + 4 * (1 - 1 / W₀ ^ 2)) := by
  have hdt : deriv (beamBuckledPaperND W₀ 0) 0 = 0 := by
    have hconst : beamBuckledPaperND W₀ 0 = fun _ ↦ beamBuckledPaperND W₀ 0 0 := by
      ext τ
      simp [beamBuckledPaperND, beamBuckledProfile]
    rw [hconst, deriv_const]
  simp only [beamPaperNDRhs_def, hdt, iteratedDeriv_four_beamBuckledPaperND_x,
    iteratedDeriv_two_beamBuckledPaperND_x, integral_deriv_sq_beamBuckledPaperND]
  simp only [beamPaperC₁_def, beamPaperC₂_def, beamPaperC₃_def, beamBuckledBeam]
  have hc2 : (2 * Real.pi ^ 2) * (2 : ℝ) ^ 2 / ((1 : ℝ) * 1) = 8 * Real.pi ^ 2 := by ring
  have hc3 : (1 : ℝ) * (2 : ℝ) ^ 2 / (4 * 1) = 1 := by norm_num
  rw [hc2, hc3]
  simp only [mul_zero, zero_sub, Real.cos_zero, mul_one]
  field_simp [hW₀]
  ring

/-- At `W₀ = 1` (`L / 2`), the dimensionless residual at `ξ = 0` equals `6 * Real.pi ^ 4 ≠ 0`. -/
theorem beamPaperNDRhs_beamBuckledPaperND_one (C : ℝ) (hC : 0 ≤ C) :
    beamPaperNDRhs
        (beamPaperC₁ (beamBuckledBeam C hC))
        (beamPaperC₂ (beamBuckledBeam C hC))
        (beamPaperC₃ (beamBuckledBeam C hC))
        1 (beamBuckledPaperND 1) 0 0 =
      6 * Real.pi ^ 4 := by
  rw [beamPaperNDRhs_beamBuckledPaperND_at_zero C hC one_ne_zero]
  ring

/-- At `W₀ = 2` (`L`), the dimensionless residual at `ξ = 0` equals `6 * Real.pi ^ 4 ≠ 0`. -/
theorem beamPaperNDRhs_beamBuckledPaperND_two (C : ℝ) (hC : 0 ≤ C) :
    beamPaperNDRhs
        (beamPaperC₁ (beamBuckledBeam C hC))
        (beamPaperC₂ (beamBuckledBeam C hC))
        (beamPaperC₃ (beamBuckledBeam C hC))
        1 (beamBuckledPaperND 2) 0 0 =
      6 * Real.pi ^ 4 := by
  rw [beamPaperNDRhs_beamBuckledPaperND_at_zero C hC two_ne_zero]
  ring

private lemma beamPaperNDRhs_beamBuckledPaperND_pos (C : ℝ) (hC : 0 ≤ C) {W₀ : ℝ}
    (hW₀ : 1 ≤ W₀) :
    0 < beamPaperNDRhs
      (beamPaperC₁ (beamBuckledBeam C hC))
      (beamPaperC₂ (beamBuckledBeam C hC))
      (beamPaperC₃ (beamBuckledBeam C hC))
      1 (beamBuckledPaperND W₀) 0 0 := by
  have hW₀_ne : W₀ ≠ 0 := by linarith
  rw [beamPaperNDRhs_beamBuckledPaperND_at_zero C hC hW₀_ne]
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  have hW₀_pos : 0 < W₀ := by linarith
  have hW₀_sq : 1 ≤ W₀ ^ 2 := by nlinarith
  have hinv_le : 1 / W₀ ^ 2 ≤ 1 := div_le_one_of_le₀ hW₀_sq (by positivity)
  have hfac : 0 < 3 + 4 * (1 - 1 / W₀ ^ 2) := by linarith
  exact mul_pos (div_pos (mul_pos two_pos hpi4) hW₀_pos) hfac

/-- The paper's stated dimensionless equation fails on `beamBuckledPaperND W₀` for every
`W₀ ≥ 1` (even though `beamBuckledProfile` solves `BeamSolvesDim` and `beamBuckledPaperND W₀`
is smooth and clamped on `[-1, 1]`). -/
theorem not_beamSolvesPaperND_beamBuckled (C : ℝ) (hC : 0 ≤ C) {W₀ : ℝ} (hW₀ : 1 ≤ W₀) :
    ¬ BeamSolvesPaperND (beamBuckledBeam C hC) (beamBuckledPaperND W₀) := by
  intro hpaper
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrhs := (hpaper.2.2 0 h0 0).2
  have hpos := beamPaperNDRhs_beamBuckledPaperND_pos C hC hW₀
  linarith

/-- Even after removing the trailing `= 0`, the paper's dimensionless parameters `c₁, c₂, c₃` and
`[0, L] → [-1, 1]` rescaling fail on `beamBuckledPaperND W₀` for every `W₀ ≥ 1`. -/
theorem not_beamSolvesRepairedND_paperParams_beamBuckled (C : ℝ) (hC : 0 ≤ C) {W₀ : ℝ}
    (hW₀ : 1 ≤ W₀) :
    ¬ BeamSolvesRepairedND
        (beamPaperC₁ (beamBuckledBeam C hC))
        (beamPaperC₂ (beamBuckledBeam C hC))
        (beamPaperC₃ (beamBuckledBeam C hC))
        1 (beamBuckledPaperND W₀) := by
  intro hrep
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpde := hrep.2.2 0 h0 0
  have hdtt : iteratedDeriv 2 (beamBuckledPaperND W₀ 0) 0 = 0 := by
    have hconst : beamBuckledPaperND W₀ 0 = fun _ ↦ beamBuckledPaperND W₀ 0 0 := by
      ext τ
      simp [beamBuckledPaperND, beamBuckledProfile]
    rw [iteratedDeriv_two_eq]
    have hd0 : deriv (beamBuckledPaperND W₀ 0) = fun _ ↦ (0 : ℝ) := by
      ext τ
      rw [hconst, deriv_const]
    rw [hd0, deriv_const]
  have hpos := beamPaperNDRhs_beamBuckledPaperND_pos C hC hW₀
  linarith

/-! #### Non-static smooth clamped counterexamples for the trailing `= 0` -/

/-- The literal dimensionless system with trailing `= 0` forces temporal acceleration
$\partial_\tau v = \partial_{\tau\tau} w_{\mathrm{nd}} = 0$ identically on `[-1, 1] × ℝ`. -/
theorem beamSolvesPaperND_implies_accel_zero {p : EulerBernoulliBeam} {w_nd : ℝ → ℝ → ℝ}
    (h : BeamSolvesPaperND p w_nd) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ τ : ℝ, iteratedDeriv 2 (w_nd ξ) τ = 0 := by
  intro ξ hξ τ
  obtain ⟨h1, h2⟩ := h.2.2 ξ hξ τ
  exact h1.trans h2

/-- Smooth non-static clamped oscillatory profile $w_{\mathrm{osc}}(\xi, \tau) =
\cos(\tau)(1 + \cos(\pi \xi))$ on `[-1, 1]`. -/
noncomputable def beamOscProfile (ξ τ : ℝ) : ℝ :=
  Real.cos τ * (1 + Real.cos (Real.pi * ξ))

/-- `beamOscProfile` satisfies the classical spatial $C^4$ and temporal $C^2$ regularity. -/
theorem beamRegular_beamOscProfile : BeamRegular beamOscProfile := by
  refine ⟨fun τ ↦ ?_, fun ξ ↦ ?_⟩
  · change ContDiff ℝ 4 (fun ξ : ℝ ↦ Real.cos τ * (1 + Real.cos (Real.pi * ξ)))
    fun_prop
  · change ContDiff ℝ 2 (fun τ : ℝ ↦ Real.cos τ * (1 + Real.cos (Real.pi * ξ)))
    fun_prop

/-- `beamOscProfile` satisfies the clamped boundary conditions on `[-1, 1]`. -/
theorem beamClampedOn_beamOscProfile : BeamClampedOn (-1) 1 beamOscProfile := by
  rw [beamClampedOn_iff]
  intro τ
  have hd (ξ : ℝ) : deriv (fun s ↦ beamOscProfile s τ) ξ =
      -(Real.cos τ * Real.pi * Real.sin (Real.pi * ξ)) := by
    have hd1 : DifferentiableAt ℝ (fun s ↦ 1 + Real.cos (Real.pi * s)) ξ := by fun_prop
    have hdcos : DifferentiableAt ℝ (fun s ↦ Real.cos (Real.pi * s)) ξ := by fun_prop
    change deriv (fun s ↦ Real.cos τ * (1 + Real.cos (Real.pi * s))) ξ = _
    rw [deriv_const_mul _ hd1, deriv_const_add, deriv_cos_mul]
    ring
  have hm1 : beamOscProfile (-1) τ = 0 := by
    simp [beamOscProfile, Real.cos_neg, Real.cos_pi]
  have hp1 : beamOscProfile 1 τ = 0 := by
    simp [beamOscProfile, Real.cos_pi]
  have hdm1 : deriv (fun s ↦ beamOscProfile s τ) (-1) = 0 := by
    simp [hd, Real.sin_neg, Real.sin_pi]
  have hdp1 : deriv (fun s ↦ beamOscProfile s τ) 1 = 0 := by
    simp [hd, Real.sin_pi]
  exact ⟨hm1, hdm1, hp1, hdp1⟩

/-- At $(\xi, \tau) = (0, 0)$, `beamOscProfile` has nonzero temporal acceleration `-2`. -/
theorem iteratedDeriv_two_beamOscProfile_zero :
    iteratedDeriv 2 (beamOscProfile 0) 0 = -2 := by
  have hfun : beamOscProfile 0 = fun τ : ℝ ↦ 2 * Real.cos τ := by
    ext τ
    simp [beamOscProfile, Real.cos_zero]
    ring
  rw [hfun, iteratedDeriv_two_eq]
  have hd : deriv (fun τ : ℝ ↦ 2 * Real.cos τ) = fun τ ↦ -2 * Real.sin τ := by
    ext τ
    rw [deriv_const_mul _ Real.differentiableAt_cos, Real.deriv_cos]
    ring
  rw [hd, deriv_const_mul _ Real.differentiableAt_sin, Real.deriv_sin, Real.cos_zero]
  norm_num

/-- `beamOscProfile` refutes `BeamSolvesPaperND` for every `p : EulerBernoulliBeam`. -/
theorem not_beamSolvesPaperND_beamOscProfile (p : EulerBernoulliBeam) :
    ¬ BeamSolvesPaperND p beamOscProfile := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hzero := beamSolvesPaperND_implies_accel_zero h 0 h0 0
  rw [iteratedDeriv_two_beamOscProfile_zero] at hzero
  norm_num at hzero

/-- Exact non-static $C^\infty$ clamped solution
$w_{\mathrm{growth}}(\xi, \tau) = e^{2\pi^2 \tau}(\cos(\pi \xi) + \cos(2\pi \xi))$ of the
linearized dimensionless beam equation (`c₁ = 0, c₂ = 5π², c₃ = 0, α₄ = 1`). -/
noncomputable def beamGrowthProfile (ξ τ : ℝ) : ℝ :=
  Real.exp (2 * Real.pi ^ 2 * τ) * (Real.cos (Real.pi * ξ) + Real.cos (2 * Real.pi * ξ))

/-- `beamGrowthProfile` satisfies the classical spatial $C^4$ and temporal $C^2$ regularity. -/
theorem beamRegular_beamGrowthProfile : BeamRegular beamGrowthProfile := by
  refine ⟨fun τ ↦ ?_, fun ξ ↦ ?_⟩
  · change ContDiff ℝ 4 (fun ξ : ℝ ↦
      Real.exp (2 * Real.pi ^ 2 * τ) * (Real.cos (Real.pi * ξ) + Real.cos (2 * Real.pi * ξ)))
    fun_prop
  · change ContDiff ℝ 2 (fun τ : ℝ ↦
      Real.exp (2 * Real.pi ^ 2 * τ) * (Real.cos (Real.pi * ξ) + Real.cos (2 * Real.pi * ξ)))
    fun_prop

private lemma deriv_beamGrowthProfile_x (ξ τ : ℝ) :
    deriv (fun s ↦ beamGrowthProfile s τ) ξ =
      Real.exp (2 * Real.pi ^ 2 * τ) *
        (-Real.pi * Real.sin (Real.pi * ξ) - 2 * Real.pi * Real.sin (2 * Real.pi * ξ)) := by
  have hd1 : DifferentiableAt ℝ (fun s ↦ Real.cos (Real.pi * s)) ξ := by fun_prop
  have hd2 : DifferentiableAt ℝ (fun s ↦ Real.cos (2 * Real.pi * s)) ξ := by fun_prop
  change deriv (fun s ↦ Real.exp (2 * Real.pi ^ 2 * τ) *
    (Real.cos (Real.pi * s) + Real.cos (2 * Real.pi * s))) ξ = _
  rw [deriv_const_mul_field, deriv_fun_add hd1 hd2, deriv_cos_mul, deriv_cos_mul]
  ring

/-- `beamGrowthProfile` satisfies the clamped boundary conditions on `[-1, 1]`. -/
theorem beamClampedOn_beamGrowthProfile : BeamClampedOn (-1) 1 beamGrowthProfile := by
  rw [beamClampedOn_iff]
  intro τ
  have hcos2 : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
  have hsin2 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  have hcos2n : Real.cos (2 * Real.pi * (-1 : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (-1 : ℝ) = -(2 * Real.pi) by ring, Real.cos_neg, hcos2]
  have hsin2n : Real.sin (2 * Real.pi * (-1 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (-1 : ℝ) = -(2 * Real.pi) by ring, Real.sin_neg, hsin2, neg_zero]
  have hm1 : beamGrowthProfile (-1) τ = 0 := by
    simp [beamGrowthProfile, Real.cos_neg, Real.cos_pi]
  have hp1 : beamGrowthProfile 1 τ = 0 := by
    simp [beamGrowthProfile, hcos2, Real.cos_pi]
  have hdm1 : deriv (fun s ↦ beamGrowthProfile s τ) (-1) = 0 := by
    simp [deriv_beamGrowthProfile_x, Real.sin_neg, Real.sin_pi]
  have hdp1 : deriv (fun s ↦ beamGrowthProfile s τ) 1 = 0 := by
    simp [deriv_beamGrowthProfile_x, hsin2, Real.sin_pi]
  exact ⟨hm1, hdm1, hp1, hdp1⟩

private lemma iteratedDeriv_two_beamGrowthProfile_t (ξ τ : ℝ) :
    iteratedDeriv 2 (beamGrowthProfile ξ) τ = 4 * Real.pi ^ 4 * beamGrowthProfile ξ τ := by
  have h1 : deriv (beamGrowthProfile ξ) =
      fun s ↦ 2 * Real.pi ^ 2 * beamGrowthProfile ξ s := by
    ext s
    have hd : DifferentiableAt ℝ (fun u ↦ Real.exp (2 * Real.pi ^ 2 * u)) s := by fun_prop
    change deriv (fun u ↦ Real.exp (2 * Real.pi ^ 2 * u) *
      (Real.cos (Real.pi * ξ) + Real.cos (2 * Real.pi * ξ))) s = _
    rw [deriv_mul_const hd, deriv_exp_mul]
    simp only [beamGrowthProfile]
    ring
  rw [iteratedDeriv_two_eq, h1, deriv_const_mul_field]
  have hτ : deriv (beamGrowthProfile ξ) τ = 2 * Real.pi ^ 2 * beamGrowthProfile ξ τ := by
    rw [h1]
  rw [hτ]
  ring

private lemma iteratedDeriv_two_beamGrowthProfile_x (ξ τ : ℝ) :
    iteratedDeriv 2 (fun s ↦ beamGrowthProfile s τ) ξ =
      Real.exp (2 * Real.pi ^ 2 * τ) *
        (-(Real.pi ^ 2 * Real.cos (Real.pi * ξ)) -
          4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * ξ)) := by
  have hd : deriv (fun s ↦ beamGrowthProfile s τ) =
      fun s ↦ Real.exp (2 * Real.pi ^ 2 * τ) *
        (-Real.pi * Real.sin (Real.pi * s) - 2 * Real.pi * Real.sin (2 * Real.pi * s)) :=
    funext fun s ↦ deriv_beamGrowthProfile_x s τ
  rw [iteratedDeriv_two_eq, hd, deriv_const_mul_field]
  have hs1 : DifferentiableAt ℝ (fun s ↦ -Real.pi * Real.sin (Real.pi * s)) ξ := by fun_prop
  have hs2 : DifferentiableAt ℝ (fun s ↦ 2 * Real.pi * Real.sin (2 * Real.pi * s)) ξ := by fun_prop
  rw [deriv_fun_sub hs1 hs2, deriv_const_mul_field, deriv_const_mul_field,
    deriv_sin_mul, deriv_sin_mul]
  ring

private lemma iteratedDeriv_four_beamGrowthProfile_x (ξ τ : ℝ) :
    iteratedDeriv 4 (fun s ↦ beamGrowthProfile s τ) ξ =
      Real.exp (2 * Real.pi ^ 2 * τ) *
        (Real.pi ^ 4 * Real.cos (Real.pi * ξ) +
          16 * Real.pi ^ 4 * Real.cos (2 * Real.pi * ξ)) := by
  have h2 : iteratedDeriv 2 (fun s ↦ beamGrowthProfile s τ) =
      fun s ↦ Real.exp (2 * Real.pi ^ 2 * τ) *
        (-(Real.pi ^ 2 * Real.cos (Real.pi * s)) -
          4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * s)) :=
    funext fun s ↦ iteratedDeriv_two_beamGrowthProfile_x s τ
  rw [iteratedDeriv_four_eq_two, h2, iteratedDeriv_two_eq]
  have hd : deriv (fun s ↦ Real.exp (2 * Real.pi ^ 2 * τ) *
      (-(Real.pi ^ 2 * Real.cos (Real.pi * s)) -
        4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * s))) =
      fun s ↦ Real.exp (2 * Real.pi ^ 2 * τ) *
        (Real.pi ^ 3 * Real.sin (Real.pi * s) +
          8 * Real.pi ^ 3 * Real.sin (2 * Real.pi * s)) := by
    ext s
    have hc1 : DifferentiableAt ℝ (fun u ↦ -(Real.pi ^ 2 * Real.cos (Real.pi * u))) s := by
      fun_prop
    have hc2 : DifferentiableAt ℝ (fun u ↦ 4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * u)) s := by
      fun_prop
    rw [deriv_const_mul_field, deriv_fun_sub hc1 hc2,
      show (fun u ↦ -(Real.pi ^ 2 * Real.cos (Real.pi * u))) =
        fun u ↦ (-Real.pi ^ 2) * Real.cos (Real.pi * u) by ext u; ring,
      deriv_const_mul_field, deriv_const_mul_field, deriv_cos_mul, deriv_cos_mul]
    ring
  rw [hd, deriv_const_mul_field]
  have hs1 : DifferentiableAt ℝ (fun u ↦ Real.pi ^ 3 * Real.sin (Real.pi * u)) ξ := by fun_prop
  have hs2 : DifferentiableAt ℝ (fun u ↦ 8 * Real.pi ^ 3 * Real.sin (2 * Real.pi * u)) ξ := by
    fun_prop
  rw [deriv_fun_add hs1 hs2, deriv_const_mul_field, deriv_const_mul_field,
    deriv_sin_mul, deriv_sin_mul]
  ring

/-- `beamGrowthProfile` is an exact non-static clamped solution to the repaired linearized beam
equation (`c₁ = 0`, `c₂ = 5π²`, `c₃ = 0`, `α₄ = 1`) on `[-1, 1] × ℝ`. -/
theorem beamSolvesRepairedND_beamGrowthProfile :
    BeamSolvesRepairedND 0 (5 * Real.pi ^ 2) 0 1 beamGrowthProfile := by
  refine ⟨beamRegular_beamGrowthProfile, beamClampedOn_beamGrowthProfile, ?_⟩
  intro ξ _ τ
  simp only [beamPaperNDRhs_def, zero_mul, sub_zero, neg_zero, one_mul]
  rw [iteratedDeriv_two_beamGrowthProfile_t, iteratedDeriv_four_beamGrowthProfile_x,
    iteratedDeriv_two_beamGrowthProfile_x]
  simp only [beamGrowthProfile]
  ring

/-- At $(\xi, \tau) = (0, 0)$, `beamGrowthProfile` has nonzero temporal acceleration $8\pi^4$. -/
theorem iteratedDeriv_two_beamGrowthProfile_zero :
    iteratedDeriv 2 (beamGrowthProfile 0) 0 = 8 * Real.pi ^ 4 := by
  rw [iteratedDeriv_two_beamGrowthProfile_t]
  simp [beamGrowthProfile]
  ring

/-- `beamGrowthProfile` fails `BeamSolvesPaperND` for every `p : EulerBernoulliBeam` because of the
trailing `= 0` forcing zero acceleration. -/
theorem not_beamSolvesPaperND_beamGrowthProfile (p : EulerBernoulliBeam) :
    ¬ BeamSolvesPaperND p beamGrowthProfile := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hzero := beamSolvesPaperND_implies_accel_zero h 0 h0 0
  rw [iteratedDeriv_two_beamGrowthProfile_zero] at hzero
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  linarith


end BeamCounterexamples

end Papers.arxiv_2507_00747
