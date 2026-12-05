module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Kavousanakis, Gianluca Fabiani,
   Anastasia Georgiou, Constantinos Siettos, Panagiotis Kevrekidis, Ioannis Kevrekidis, "Going
   with the Flow: Solving for Symmetry-Driven PDE dynamics with Physics-informed Neural
   Networks", arXiv:2509.15963 (arXiv:2509.15963v1), https://arxiv.org/abs/2509.15963v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_15963.DaeCollocation
public import Papers.arxiv_2509_15963.SymmetryReduction
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Case Studies 3–4: Axisymmetric 2D Porous Medium and Viscous Burgers Equations

This module formalizes Sections 5.3 and 5.4 of Kavousanakis, Fabiani, Georgiou, Siettos,
Kevrekidis, and Kevrekidis, *"Going with the Flow: Solving for Symmetry-Driven PDE dynamics with
Physics-informed Neural Networks"* (`arXiv:2509.15963v1`), proved under standard Lean axioms.

1. **Axisymmetric 2D porous medium equation (Section 5.3)**:
   the radial porous medium operator `pmeAxisymOp`, exact identification with the 2D Cartesian
   Laplacian `Δ(u^2)` away from the origin (`pmeAxisymOp_eq_cartesian_laplacian`), spatial scaling
   `pmeAxisymOp_scaling`, the dynamically rescaled PDE equivalence (`pmeAxisym_rescaled_iff` and
   the focusing convention `pmeAxisym_focusing_rescaled_iff`), step-template and pinning closures,
   steady-state exponents `pmeWidthExponent` and `pmeAmpExponent` with temporal scaling laws,
   numerical exponent verification (`pme_numerical_ratio_check`), an exact radial Barenblatt
   paraboloid solution (`pmeBarenblattSol_solves_pme2d`), and the sign/exponent erratum
   counterexample (`erratum_pme_sign_and_exponent_counterexample`).
2. **Viscous Burgers equation, Cole–Hopf theorem, and Whitham solution (Section 5.4)**:
   the 1D viscous Burgers operator `burgersOp`, scale-translation transformation
   (`burgersOp_scaleShift`, `burgers_scale_prefactors_eq_iff`, `burgersOp_invScaleShift`),
   dynamically rescaled Burgers PDE (`burgers_rescaled_iff`), coupled template optimality
   (`burgersTemplateMismatch_critical_iff`), the Cole–Hopf theorem (`coleHopf_solves_burgers`),
   Whitham's `erfc`-based self-similar solution (`whithamBurgersSol`), its positivity, heat
   reduction, Burgers PDE satisfaction, total spatial mass `AStar` (`integral_whithamBurgersSol`),
   and joint intended-domain non-vacuity (`whithamRescaledProfile_daeTotalLoss_eq_zero`).

## Main declarations

- **Section 5.3 (2D Axisymmetric PME)**: `pmeAxisymOp`, `pmeAxisymOp_eq_cartesian_laplacian`,
  `pmeAxisymOp_scaling`, `pmeAxisym_rescaled_iff`, `pmeAxisym_focusing_rescaled_iff`,
  `pmeStepTemplate`, `pmeOrthogResidual`, `pmePinningResidual`, `pmeInitialProfile`,
  `contDiff_pmeStepTemplate`, `strictMono_pmeStepTemplate`, `pmeStepTemplate_seven`,
  `pmeStepTemplate_bounds`, `contDiff_pmeInitialProfile`, `pmeInitialProfile_bounds`,
  `pmeWidthExponent`, `pmeAmpExponent`, `two_mul_pmeWidthExponent_sub_pmeAmpExponent`,
  `pme_steady_rates_scaling`, `pme_focusing_steady_rates_scaling`, `pme_numerical_ratio_check`,
  `pmeBarenblattProfile`, `pmeBarenblattSol`, `pmeBarenblattSol_pos`,
  `pmeBarenblattSol_solves_pme2d`, `erratum_pme_sign_and_exponent_counterexample`,
  `pmeFieldArch`, `pmeRateArch`.
- **Section 5.4 (Burgers, Cole–Hopf, Whitham)**: `burgersOp`, `burgersOp_scaleShift`,
  `burgers_scale_prefactors_eq_iff`, `burgersOp_invScaleShift`, `burgers_rescaled_iff`,
  `burgersTemplateMismatch`, `burgersTemplateMismatch_critical_iff`,
  `burgersTemplateMismatch_gaussian_critical`, `burgersFieldArch`, `burgersRateArch`,
  `coleHopf_solves_burgers`, `whithamDenom`, `whithamBurgersSol`, `whithamDenom_pos`,
  `whithamDenom_solves_heat`, `whithamBurgersSol_solves_burgers`,
  `integrable_whithamBurgersSol`, `integral_whithamBurgersSol`, `whithamRescaledProfile`,
  `whithamRescaledProfile_dynamicAnsatz_eq`, `whithamRescaledProfile_solves_stationary_burgersMN`,
  `whithamRescaledProfile_daeTotalLoss_eq_zero`.

## Source correspondence

From `AA_main_Arxiv.tex`:
- Section 5.3 (lines 862–990): Eqs. `\label{eq:pme2d}`,
  `\label{eq:templateorthog}`–`\label{eq:initial_pme}`, architectures, and
  steady-state scaling exponents.
- Section 5.4 (lines 1030–1163): Eqs. `\label{eq:burgers}`, `AB = 1` scaling invariance,
  architectures, and Whitham's analytical
  self-similar solution `\label{eq:burgersanalytic}`.

## Formalization Notes

In `arXiv:2509.15963v1`, Section 5.3 contains two discrepancies relative to its stated definitions
`G ≡ ∂_τ B / B`, `C ≡ ∂_τ A / A`, and `∂_t τ = B A^{-2}`:
1. Eq. `\label{eq:pmeMN}` (line 917) prints `∂_τ w - (∂_τ B / B) w + (∂_τ A / A) ρ ∂_ρ w`,
   which corresponds to the focusing convention `logRate A = -C, logRate B = -G`; for literal
   `logRate A = ∂_τ A / A`, `logRate B = ∂_τ B / B`, the chain rule yields
   `∂_τ w + (∂_τ B / B) w - (∂_τ A / A) ρ ∂_ρ w`.
2. Lines 980 and 983 print the steady-state temporal exponents with denominator
   `2 G_{steady} - C_{steady}` instead of `2 C_{steady} - G_{steady}`, although the reported
   numerical values `0.85593` and `0.711856` match `C_{steady} / (2 C_{steady} - G_{steady})` and
   `G_{steady} / (2 C_{steady} - G_{steady})` at `G_{steady} / C_{steady} = 0.831677`.
Both discrepancies are witnessed on the exact radial Barenblatt paraboloid solution in
`erratum_pme_sign_and_exponent_counterexample`.
-/

public section

namespace Papers.arxiv_2509_15963

open scoped ContDiff

/-! ### Auxiliary Calculus Helpers -/

section Helpers

private lemma deriv_comp_affine_div_local (f : ℝ → ℝ) {A : ℝ} (hA : A ≠ 0) (c x : ℝ) :
    deriv (fun z ↦ f ((z - c) / A)) x = A⁻¹ * deriv f ((x - c) / A) := by
  by_cases hf : DifferentiableAt ℝ f ((x - c) / A)
  · have hlin : HasDerivAt (fun z ↦ (z - c) / A) A⁻¹ x := by
      simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id x).sub_const c).div_const A
    have hcomp : HasDerivAt (fun z ↦ f ((z - c) / A)) (deriv f ((x - c) / A) * A⁻¹) x :=
      hf.hasDerivAt.comp x hlin
    rw [hcomp.deriv, mul_comm]
  · have hnot : ¬ DifferentiableAt ℝ (fun z ↦ f ((z - c) / A)) x := by
      intro hg
      have hinv : DifferentiableAt ℝ (fun y ↦ A * y + c) ((x - c) / A) :=
        (differentiableAt_id.const_mul A).add_const c
      have hpt : A * ((x - c) / A) + c = x := by field_simp [hA]; ring
      have hcomp := DifferentiableAt.comp (g := fun z ↦ f ((z - c) / A))
        (f := fun y ↦ A * y + c) ((x - c) / A) (hpt.symm ▸ hg) hinv
      have heq : ((fun z ↦ f ((z - c) / A)) ∘ fun y ↦ A * y + c) = f := by
        ext y; change f (((A * y + c) - c) / A) = f y; congr 1; field_simp [hA]; ring
      exact hf (heq ▸ hcomp)
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf, mul_zero]

private lemma deriv_comp_div_local (f : ℝ → ℝ) {A : ℝ} (hA : A ≠ 0) (r : ℝ) :
    deriv (fun s ↦ f (s / A)) r = A⁻¹ * deriv f (r / A) := by
  simpa [sub_zero] using deriv_comp_affine_div_local f hA 0 r

private lemma second_deriv_radial_comp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x y : ℝ}
    (hpos : 0 < x ^ 2 + y ^ 2) :
    deriv (deriv (fun x' ↦ f (Real.sqrt (x' ^ 2 + y ^ 2)))) x =
      deriv (deriv f) (Real.sqrt (x ^ 2 + y ^ 2)) * (x ^ 2 / (x ^ 2 + y ^ 2)) +
        deriv f (Real.sqrt (x ^ 2 + y ^ 2)) * (y ^ 2 / (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3) := by
  set r := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
  have hU_open : IsOpen {x' : ℝ | 0 < x' ^ 2 + y ^ 2} :=
    isOpen_lt continuous_const ((continuous_id.pow 2).add continuous_const)
  have hderiv1 : ∀ x' ∈ {x' : ℝ | 0 < x' ^ 2 + y ^ 2},
      deriv (fun z ↦ f (Real.sqrt (z ^ 2 + y ^ 2))) x' =
        deriv f (Real.sqrt (x' ^ 2 + y ^ 2)) * (x' / Real.sqrt (x' ^ 2 + y ^ 2)) := by
    intro x' hx'
    have hinner : HasDerivAt (fun z : ℝ ↦ z ^ 2 + y ^ 2) (2 * x') x' := by
      simpa using (hasDerivAt_pow 2 x').add_const (y ^ 2)
    have hsqrt := hinner.sqrt hx'.ne'
    have hf' := ((hf.differentiable (by norm_num)) (Real.sqrt (x' ^ 2 + y ^ 2))).hasDerivAt
    have hcomp : HasDerivAt (fun z ↦ f (Real.sqrt (z ^ 2 + y ^ 2)))
        (deriv f (Real.sqrt (x' ^ 2 + y ^ 2)) * ((2 * x') / (2 * Real.sqrt (x' ^ 2 + y ^ 2))))
        x' := hf'.comp x' hsqrt
    rw [hcomp.deriv]
    field_simp [(Real.sqrt_pos.mpr hx').ne']
  have heq : deriv (fun z ↦ f (Real.sqrt (z ^ 2 + y ^ 2))) =ᶠ[nhds x]
      fun x' ↦ deriv f (Real.sqrt (x' ^ 2 + y ^ 2)) * (x' / Real.sqrt (x' ^ 2 + y ^ 2)) :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds hpos) hderiv1
  rw [heq.deriv_eq]
  have hinner_x : HasDerivAt (fun z : ℝ ↦ z ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have hsqrt_x : HasDerivAt (fun z ↦ Real.sqrt (z ^ 2 + y ^ 2)) (x / r) x :=
    (hinner_x.sqrt hpos.ne').congr_deriv (by
      change (2 * x) / (2 * r) = x / r; field_simp [hr_pos.ne'])
  have hterm1 : HasDerivAt (fun x' ↦ deriv f (Real.sqrt (x' ^ 2 + y ^ 2)))
      (deriv (deriv f) r * (x / r)) x := by
    simpa only [Function.comp_def] using (hf.differentiable_deriv_two r).hasDerivAt.comp x hsqrt_x
  have hterm2 : HasDerivAt (fun x' ↦ x' / Real.sqrt (x' ^ 2 + y ^ 2))
      ((1 * r - x * (x / r)) / r ^ 2) x := (hasDerivAt_id x).div hsqrt_x hr_pos.ne'
  have hprod : HasDerivAt (fun x' ↦ deriv f (Real.sqrt (x' ^ 2 + y ^ 2)) *
        (x' / Real.sqrt (x' ^ 2 + y ^ 2)))
      (deriv (deriv f) r * (x / r) * (x / r) +
        deriv f r * ((1 * r - x * (x / r)) / r ^ 2)) x := hterm1.mul hterm2
  rw [hprod.deriv]
  have hr3_ne : r ^ 3 ≠ 0 := pow_ne_zero 3 hr_pos.ne'
  calc deriv (deriv f) r * (x / r) * (x / r) + deriv f r * ((1 * r - x * (x / r)) / r ^ 2)
    _ = deriv (deriv f) r * (x ^ 2 / r ^ 2) + deriv f r * ((r ^ 2 - x ^ 2) / r ^ 3) := by
        field_simp [hr_pos.ne', hr3_ne]
    _ = deriv (deriv f) r * (x ^ 2 / (x ^ 2 + y ^ 2)) + deriv f r * (y ^ 2 / r ^ 3) := by
        rw [hr_sq]; ring_nf

private lemma logRate_exp_mul {A₀ : ℝ} (hA₀ : A₀ ≠ 0) (C τ : ℝ) :
    logRate (fun s ↦ A₀ * Real.exp (C * s)) τ = C := by
  have hmul : HasDerivAt (fun s : ℝ ↦ C * s) C τ := by simpa using (hasDerivAt_id τ).const_mul C
  have hderiv : HasDerivAt (fun s ↦ A₀ * Real.exp (C * s)) (A₀ * (C * Real.exp (C * τ))) τ :=
    (hmul.exp.congr_deriv (by ring)).const_mul A₀
  rw [logRate_apply, hderiv.deriv]; field_simp [hA₀, (Real.exp_pos (C * τ)).ne']

end Helpers

/-! ### Case Study 3: Axisymmetric 2D Porous Medium Equation (Section 5.3) -/

section PorousMedium2D

/-- Axisymmetric 2D porous medium spatial operator
`pmeAxisymOp u r = ∂_{rr}^2 (u^2)(r) + (1 / r) ∂_r (u^2)(r)`. -/
noncomputable def pmeAxisymOp (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv (fun s ↦ (u s) ^ 2)) r + (1 / r) * deriv (fun s ↦ (u s) ^ 2) r

lemma pmeAxisymOp_def (u : ℝ → ℝ) (r : ℝ) : pmeAxisymOp u r =
    deriv (deriv (fun s ↦ (u s) ^ 2)) r + (1 / r) * deriv (fun s ↦ (u s) ^ 2) r := by rfl

@[simp, grind =] lemma pmeAxisymOp_apply (u : ℝ → ℝ) (r : ℝ) : pmeAxisymOp u r =
    deriv (deriv (fun s ↦ (u s) ^ 2)) r + (1 / r) * deriv (fun s ↦ (u s) ^ 2) r := by rfl

/-- Away from `(0, 0)`, the 2D Cartesian Laplacian of `(x, y) ↦ (u √(x^2 + y^2))^2` coincides
with `pmeAxisymOp u √(x^2 + y^2)`. -/
theorem pmeAxisymOp_eq_cartesian_laplacian {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    let U : ℝ → ℝ → ℝ := fun x' y' ↦ u (Real.sqrt (x' ^ 2 + y' ^ 2))
    deriv (deriv (fun x' ↦ (U x' y) ^ 2)) x + deriv (deriv (fun y' ↦ (U x y') ^ 2)) y =
      pmeAxisymOp u (Real.sqrt (x ^ 2 + y ^ 2)) := by
  intro U
  have hpos : 0 < x ^ 2 + y ^ 2 := by
    by_contra hle
    have h0 : x ^ 2 + y ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    exact hxy (Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg x, sq_nonneg y]))
      (sq_eq_zero_iff.mp (by linarith [sq_nonneg x, sq_nonneg y])))
  set f : ℝ → ℝ := fun s ↦ (u s) ^ 2
  have hf : ContDiff ℝ 2 f := hu.pow 2
  have hx := second_deriv_radial_comp hf hpos
  have hy_eq : (fun y' ↦ (U x y') ^ 2) = fun y' ↦ f (Real.sqrt (y' ^ 2 + x ^ 2)) := by
    ext y'; simp only [U, f, add_comm]
  have hy := second_deriv_radial_comp hf (by linarith [hpos] : 0 < y ^ 2 + x ^ 2)
  rw [hy_eq, hy]
  change deriv (deriv (fun x' ↦ f (Real.sqrt (x' ^ 2 + y ^ 2)))) x + _ = _
  rw [hx]
  set r := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
  rw [show Real.sqrt (y ^ 2 + x ^ 2) = r by simp [r, add_comm], pmeAxisymOp_apply]
  dsimp only [f]
  calc deriv (deriv (fun s ↦ u s ^ 2)) r * (x ^ 2 / (x ^ 2 + y ^ 2)) +
        deriv (fun s ↦ u s ^ 2) r * (y ^ 2 / r ^ 3) +
        (deriv (deriv (fun s ↦ u s ^ 2)) r * (y ^ 2 / (y ^ 2 + x ^ 2)) +
          deriv (fun s ↦ u s ^ 2) r * (x ^ 2 / r ^ 3))
    _ = deriv (deriv (fun s ↦ u s ^ 2)) r * ((x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2)) +
          deriv (fun s ↦ u s ^ 2) r * ((x ^ 2 + y ^ 2) / r ^ 3) := by
        rw [show y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 by ring]; ring
    _ = deriv (deriv (fun s ↦ u s ^ 2)) r + 1 / r * deriv (fun s ↦ u s ^ 2) r := by
        rw [← hr_sq]; field_simp [hr_pos.ne']

/-- Spatial scaling covariance of `pmeAxisymOp`:
`pmeAxisymOp (fun s ↦ B * w (s / A)) r = B ^ 2 * A ^ (-2 : ℝ) * pmeAxisymOp w (r / A)`. -/
theorem pmeAxisymOp_scaling {A : ℝ} (hA : 0 < A) (B : ℝ) (w : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    pmeAxisymOp (fun s ↦ B * w (s / A)) r = B ^ 2 * A ^ (-2 : ℝ) * pmeAxisymOp w (r / A) := by
  set g : ℝ → ℝ := fun s ↦ (w s) ^ 2
  have hsq : (fun s ↦ (B * w (s / A)) ^ 2) = fun s ↦ B ^ 2 * g (s / A) := by
    ext s; simp only [g]; ring
  have h1 : deriv (fun s ↦ (B * w (s / A)) ^ 2) = fun z ↦ (B ^ 2 * A⁻¹) * deriv g (z / A) := by
    ext z; rw [hsq, deriv_const_mul_field, deriv_comp_div_local g hA.ne' z]; ring
  have h2 : deriv (deriv (fun s ↦ (B * w (s / A)) ^ 2)) r =
      B ^ 2 * A ^ (-2 : ℝ) * deriv (deriv g) (r / A) := by
    rw [h1, deriv_const_mul_field, deriv_comp_div_local (deriv g) hA.ne' r,
      show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hA.le, Real.rpow_natCast, sq]; ring
  rw [pmeAxisymOp_apply, pmeAxisymOp_apply, h2, h1,
    show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hA.le, Real.rpow_natCast, sq]
  dsimp only [g]; field_simp [hA.ne', hr]

/-- Equivalence between the 2D axisymmetric PME `∂_t u = pmeAxisymOp u` for
`u(r, t) = B(τ(t)) w(r / A(τ(t)), τ(t))` (`∂_t τ = B A^{-2}`) and the repaired renormalized PDE
`∂_τ w + (∂_τ B / B) w - (∂_τ A / A) ρ ∂_ρ w = pmeAxisymOp w ρ`. -/
theorem pmeAxisym_rescaled_iff {A B τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hA : 0 < A (τ t)) (hB : 0 < B (τ t))
    (hDiffA : DifferentiableAt ℝ A (τ t)) (hDiffB : DifferentiableAt ℝ B (τ t))
    (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (Function.uncurry w) (r / A (τ t), τ t))
    (hτ : deriv τ t = B (τ t) * (A (τ t)) ^ (-2 : ℝ)) :
    deriv (dynamicAnsatz A B (fun _ ↦ 0) τ w r) t =
        pmeAxisymOp (fun s ↦ dynamicAnsatz A B (fun _ ↦ 0) τ w s t) r ↔
      deriv (w (r / A (τ t))) (τ t) +
          logRate B (τ t) * w (r / A (τ t)) (τ t) -
          logRate A (τ t) * (r / A (τ t)) * deriv (fun s ↦ w s (τ t)) (r / A (τ t)) =
        pmeAxisymOp (fun s ↦ w s (τ t)) (r / A (τ t)) := by
  set s₀ := τ t
  set ρ := r / A s₀
  have hcoord : rescaledCoord A (fun _ ↦ 0) r s₀ = ρ := by simp [rescaledCoord_apply, ρ]
  have hdt := deriv_t_dynamicAnsatz (c := fun _ ↦ 0) hA.ne' hDiffA hDiffB
    (differentiableAt_const 0) hDiffτ (hcoord ▸ hDiffw)
  rw [hcoord, deriv_const] at hdt
  have hrhs : pmeAxisymOp (fun s ↦ dynamicAnsatz A B (fun _ ↦ 0) τ w s t) r =
      B s₀ ^ 2 * A s₀ ^ (-2 : ℝ) * pmeAxisymOp (fun s ↦ w s s₀) ρ := by
    rw [show (fun s ↦ dynamicAnsatz A B (fun _ ↦ 0) τ w s t) = fun s ↦ B s₀ * w (s / A s₀) s₀
      from funext fun s ↦ by simp only [dynamicAnsatz_apply, rescaledCoord_apply, sub_zero]; rfl]
    exact pmeAxisymOp_scaling hA (B s₀) (fun s ↦ w s s₀) hr.ne'
  rw [hdt, hrhs, hτ]
  have hpos : 0 < B s₀ ^ 2 * A s₀ ^ (-2 : ℝ) :=
    mul_pos (sq_pos_of_pos hB) (Real.rpow_pos_of_pos hA (-2))
  have hlhs :
      (deriv B s₀ * w ρ s₀ + B s₀ * deriv (fun z ↦ w z s₀) ρ * ((-0 - deriv A s₀ * ρ) / A s₀) +
          B s₀ * deriv (w ρ) s₀) * (B s₀ * A s₀ ^ (-2 : ℝ)) =
        (B s₀ ^ 2 * A s₀ ^ (-2 : ℝ)) *
          (deriv (w ρ) s₀ + logRate B s₀ * w ρ s₀ -
            logRate A s₀ * ρ * deriv (fun z ↦ w z s₀) ρ) := by
    rw [logRate_apply, logRate_apply]
    field_simp [hA.ne', hB.ne']; ring
  rw [hlhs, mul_right_inj' hpos.ne']

/-- Focusing/hole-closing convention for the 2D axisymmetric PME: when
`logRate A (τ t) = -C (τ t)` and `logRate B (τ t) = -G (τ t)`, the renormalized PDE holds with
the signs `- G (τ t) * w + C (τ t) * ρ * ∂_ρ w`. -/
theorem pmeAxisym_focusing_rescaled_iff {A B C G τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hA : 0 < A (τ t)) (hB : 0 < B (τ t))
    (hDiffA : DifferentiableAt ℝ A (τ t)) (hDiffB : DifferentiableAt ℝ B (τ t))
    (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (Function.uncurry w) (r / A (τ t), τ t))
    (hτ : deriv τ t = B (τ t) * (A (τ t)) ^ (-2 : ℝ))
    (hC : logRate A (τ t) = -C (τ t)) (hG : logRate B (τ t) = -G (τ t)) :
    deriv (dynamicAnsatz A B (fun _ ↦ 0) τ w r) t =
        pmeAxisymOp (fun s ↦ dynamicAnsatz A B (fun _ ↦ 0) τ w s t) r ↔
      deriv (w (r / A (τ t))) (τ t) -
          G (τ t) * w (r / A (τ t)) (τ t) +
          C (τ t) * (r / A (τ t)) * deriv (fun s ↦ w s (τ t)) (r / A (τ t)) =
        pmeAxisymOp (fun s ↦ w s (τ t)) (r / A (τ t)) := by
  rw [pmeAxisym_rescaled_iff hr hA hB hDiffA hDiffB hDiffτ hDiffw hτ, hC, hG]
  constructor <;> intro h <;> linarith

/-- Exponential focusing corollary for `A s = A₀ * exp (-C * s)` and `B s = B₀ * exp (-G * s)`. -/
theorem pmeAxisym_focusing_exp_rescaled_iff {A₀ B₀ C G : ℝ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀)
    {τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {r t : ℝ} (hr : 0 < r) (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (Function.uncurry w) (r / (A₀ * Real.exp (-C * τ t)), τ t))
    (hτ : deriv τ t = (B₀ * Real.exp (-G * τ t)) * (A₀ * Real.exp (-C * τ t)) ^ (-2 : ℝ)) :
    let A : ℝ → ℝ := fun s ↦ A₀ * Real.exp (-C * s)
    let B : ℝ → ℝ := fun s ↦ B₀ * Real.exp (-G * s)
    deriv (dynamicAnsatz A B (fun _ ↦ 0) τ w r) t =
        pmeAxisymOp (fun s ↦ dynamicAnsatz A B (fun _ ↦ 0) τ w s t) r ↔
      deriv (w (r / A (τ t))) (τ t) -
          G * w (r / A (τ t)) (τ t) +
          C * (r / A (τ t)) * deriv (fun s ↦ w s (τ t)) (r / A (τ t)) =
        pmeAxisymOp (fun s ↦ w s (τ t)) (r / A (τ t)) := by
  intro A B
  have hDiffA : DifferentiableAt ℝ A (τ t) :=
    (Real.differentiableAt_exp.comp _ (differentiableAt_id.const_mul (-C))).const_mul A₀
  have hDiffB : DifferentiableAt ℝ B (τ t) :=
    (Real.differentiableAt_exp.comp _ (differentiableAt_id.const_mul (-G))).const_mul B₀
  exact pmeAxisym_focusing_rescaled_iff (C := fun _ ↦ C) (G := fun _ ↦ G)
    hr (mul_pos hA₀ (Real.exp_pos _)) (mul_pos hB₀ (Real.exp_pos _)) hDiffA hDiffB hDiffτ hDiffw hτ
    (logRate_exp_mul hA₀.ne' (-C) (τ t)) (logRate_exp_mul hB₀.ne' (-G) (τ t))

/-- Smooth step-like template function `T(ρ) = -1 + 2 / (1 + exp (-(5 / 2) * (ρ - 7)))`. -/
noncomputable def pmeStepTemplate (ρ : ℝ) : ℝ :=
  -1 + 2 / (1 + Real.exp (-(5 / 2) * (ρ - 7)))

lemma pmeStepTemplate_def (ρ : ℝ) :
    pmeStepTemplate ρ = -1 + 2 / (1 + Real.exp (-(5 / 2) * (ρ - 7))) := by rfl

@[simp, grind =] lemma pmeStepTemplate_apply (ρ : ℝ) :
    pmeStepTemplate ρ = -1 + 2 / (1 + Real.exp (-(5 / 2) * (ρ - 7))) := by rfl

/-- Orthogonality residual `∫_{ρMin}^{ρMax} w(ρ) T(ρ) dρ`. -/
noncomputable def pmeOrthogResidual (ρMin ρMax : ℝ) (w T : ℝ → ℝ) : ℝ :=
  ∫ ρ in ρMin..ρMax, w ρ * T ρ

lemma pmeOrthogResidual_def (ρMin ρMax : ℝ) (w T : ℝ → ℝ) :
    pmeOrthogResidual ρMin ρMax w T = ∫ ρ in ρMin..ρMax, w ρ * T ρ := by rfl

@[simp, grind =] lemma pmeOrthogResidual_apply (ρMin ρMax : ℝ) (w T : ℝ → ℝ) :
    pmeOrthogResidual ρMin ρMax w T = ∫ ρ in ρMin..ρMax, w ρ * T ρ := by rfl

/-- Amplitude pinning residual `w(p) - 1` specializing `pinningConstraint p 1 w`. -/
def pmePinningResidual (p : ℝ) (w : ℝ → ℝ) : ℝ := pinningConstraint p 1 w

lemma pmePinningResidual_def (p : ℝ) (w : ℝ → ℝ) :
    pmePinningResidual p w = pinningConstraint p 1 w := by rfl

@[simp, grind =] lemma pmePinningResidual_apply (p : ℝ) (w : ℝ → ℝ) :
    pmePinningResidual p w = w p - 1 := by rw [pmePinningResidual_def, pinningConstraint_apply]

theorem pmePinningResidual_eq_zero_iff (p : ℝ) (w : ℝ → ℝ) :
    pmePinningResidual p w = 0 ↔ w p = 1 := pinningConstraint_eq_zero_iff p 1 w

/-- Initial rescaled PME profile `w(ρ, 0) = 1 / (1 + exp (-(5 / 2) * (ρ - 4)))`. -/
noncomputable def pmeInitialProfile (ρ : ℝ) : ℝ := 1 / (1 + Real.exp (-(5 / 2) * (ρ - 4)))

lemma pmeInitialProfile_def (ρ : ℝ) :
    pmeInitialProfile ρ = 1 / (1 + Real.exp (-(5 / 2) * (ρ - 4))) := by rfl

@[simp, grind =] lemma pmeInitialProfile_apply (ρ : ℝ) :
    pmeInitialProfile ρ = 1 / (1 + Real.exp (-(5 / 2) * (ρ - 4))) := by rfl

/-- The PME step template `pmeStepTemplate` is `C^∞` on `ℝ`. -/
theorem contDiff_pmeStepTemplate : ContDiff ℝ ⊤ pmeStepTemplate := by
  have hden : ContDiff ℝ ⊤ (fun ρ : ℝ ↦ 1 + Real.exp (-(5 / 2) * (ρ - 7))) :=
    contDiff_const.add
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  exact contDiff_const.add
    (contDiff_const.div hden fun ρ ↦ (by positivity : 0 < 1 + Real.exp _).ne')

/-- `pmeStepTemplate` is strictly increasing on `ℝ`. -/
theorem strictMono_pmeStepTemplate : StrictMono pmeStepTemplate := by
  intro a b hab
  rw [pmeStepTemplate_apply, pmeStepTemplate_apply]
  have hexp : Real.exp (-(5 / 2) * (b - 7)) < Real.exp (-(5 / 2) * (a - 7)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hdiv : 2 / (1 + Real.exp (-(5 / 2) * (a - 7))) <
      2 / (1 + Real.exp (-(5 / 2) * (b - 7))) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  linarith

/-- `pmeStepTemplate` vanishes at `ρ = 7`. -/
theorem pmeStepTemplate_seven : pmeStepTemplate 7 = 0 := by rw [pmeStepTemplate_apply]; norm_num

/-- `pmeStepTemplate` takes values strictly inside `(-1, 1)`. -/
theorem pmeStepTemplate_bounds (ρ : ℝ) : -1 < pmeStepTemplate ρ ∧ pmeStepTemplate ρ < 1 := by
  rw [pmeStepTemplate_apply]
  have hexp : 0 < Real.exp (-(5 / 2) * (ρ - 7)) := Real.exp_pos _
  have h1 : 0 < 2 / (1 + Real.exp (-(5 / 2) * (ρ - 7))) := div_pos (by norm_num) (by linarith)
  have h2 : 2 / (1 + Real.exp (-(5 / 2) * (ρ - 7))) < 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  exact ⟨by linarith, by linarith⟩

/-- The PME initial profile `pmeInitialProfile` is `C^∞` on `ℝ`. -/
theorem contDiff_pmeInitialProfile : ContDiff ℝ ⊤ pmeInitialProfile := by
  have hden : ContDiff ℝ ⊤ (fun ρ : ℝ ↦ 1 + Real.exp (-(5 / 2) * (ρ - 4))) :=
    contDiff_const.add
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  exact contDiff_const.div hden fun ρ ↦ (by positivity : 0 < 1 + Real.exp _).ne'

/-- `pmeInitialProfile` takes values strictly inside `(0, 1)`. -/
theorem pmeInitialProfile_bounds (ρ : ℝ) : 0 < pmeInitialProfile ρ ∧ pmeInitialProfile ρ < 1 := by
  rw [pmeInitialProfile_apply]
  have hexp : 0 < Real.exp (-(5 / 2) * (ρ - 4)) := Real.exp_pos _
  exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Steady-state width similarity exponent `α = Csteady / (2 * Csteady - Gsteady)`. -/
noncomputable def pmeWidthExponent (Gsteady Csteady : ℝ) : ℝ := Csteady / (2 * Csteady - Gsteady)

lemma pmeWidthExponent_def (Gsteady Csteady : ℝ) :
    pmeWidthExponent Gsteady Csteady = Csteady / (2 * Csteady - Gsteady) := by rfl

/-- Steady-state amplitude similarity exponent `β = Gsteady / (2 * Csteady - Gsteady)`. -/
noncomputable def pmeAmpExponent (Gsteady Csteady : ℝ) : ℝ := Gsteady / (2 * Csteady - Gsteady)

lemma pmeAmpExponent_def (Gsteady Csteady : ℝ) :
    pmeAmpExponent Gsteady Csteady = Gsteady / (2 * Csteady - Gsteady) := by rfl

/-- Scaling relation `2 α - β = 1` linking the PME width and amplitude exponents. -/
theorem two_mul_pmeWidthExponent_sub_pmeAmpExponent {Gsteady Csteady : ℝ}
    (hden : 2 * Csteady - Gsteady ≠ 0) :
    2 * pmeWidthExponent Gsteady Csteady - pmeAmpExponent Gsteady Csteady = 1 := by
  rw [pmeWidthExponent_def, pmeAmpExponent_def]; field_simp [hden]

private lemma pme_exp_power_scaling {A₀ B₀ Gsteady Csteady σ t : ℝ} {sf : ℝ → ℝ}
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hden : 0 < 2 * Csteady - Gsteady)
    (hσ : σ ^ 2 = 1) (hsf_pos : 0 < sf t) (hsf_deriv : HasDerivAt sf σ t) :
    let A : ℝ → ℝ := fun s ↦ A₀ * Real.exp (σ * Csteady * s)
    let B : ℝ → ℝ := fun s ↦ B₀ * Real.exp (σ * Gsteady * s)
    let K : ℝ := (2 * Csteady - Gsteady) * B₀ / A₀ ^ 2
    let τ : ℝ → ℝ := fun s ↦ (σ / (2 * Csteady - Gsteady)) * Real.log (K * sf s)
    logRate A (τ t) = σ * Csteady ∧
      logRate B (τ t) = σ * Gsteady ∧
      deriv τ t = B (τ t) * (A (τ t)) ^ (-2 : ℝ) ∧
      A (τ t) = A₀ * (K * sf t) ^ pmeWidthExponent Gsteady Csteady ∧
      B (τ t) = B₀ * (K * sf t) ^ pmeAmpExponent Gsteady Csteady := by
  intro A B K τ
  have hK : 0 < K := div_pos (mul_pos hden hB₀) (sq_pos_of_pos hA₀)
  have hKt : 0 < K * sf t := mul_pos hK hsf_pos
  have hA_eq : A (τ t) = A₀ * (K * sf t) ^ pmeWidthExponent Gsteady Csteady := by
    simp only [A, τ, pmeWidthExponent_def]
    rw [show σ * Csteady * (σ / (2 * Csteady - Gsteady) * Real.log (K * sf t)) =
        Real.log (K * sf t) * (σ ^ 2 * (Csteady / (2 * Csteady - Gsteady))) by ring,
      hσ, one_mul, ← Real.rpow_def_of_pos hKt]
  have hB_eq : B (τ t) = B₀ * (K * sf t) ^ pmeAmpExponent Gsteady Csteady := by
    simp only [B, τ, pmeAmpExponent_def]
    rw [show σ * Gsteady * (σ / (2 * Csteady - Gsteady) * Real.log (K * sf t)) =
        Real.log (K * sf t) * (σ ^ 2 * (Gsteady / (2 * Csteady - Gsteady))) by ring,
      hσ, one_mul, ← Real.rpow_def_of_pos hKt]
  have hτ_deriv : HasDerivAt τ (1 / ((2 * Csteady - Gsteady) * sf t)) t := by
    refine (((hsf_deriv.const_mul K).log hKt.ne').const_mul
        (σ / (2 * Csteady - Gsteady))).congr_deriv ?_
    calc (σ / (2 * Csteady - Gsteady)) * (K * σ / (K * sf t))
      _ = σ ^ 2 / ((2 * Csteady - Gsteady) * sf t) := by
          field_simp [hK.ne', hden.ne', hsf_pos.ne']
      _ = 1 / ((2 * Csteady - Gsteady) * sf t) := by rw [hσ]
  have hτ_rate : deriv τ t = B (τ t) * (A (τ t)) ^ (-2 : ℝ) := by
    rw [hτ_deriv.deriv, hA_eq, hB_eq]
    have hpow : (A₀ * (K * sf t) ^ pmeWidthExponent Gsteady Csteady) ^ (-2 : ℝ) =
        A₀ ^ (-2 : ℝ) * (K * sf t) ^ (-(2 * pmeWidthExponent Gsteady Csteady)) := by
      rw [Real.mul_rpow hA₀.le (Real.rpow_nonneg hKt.le _), ← Real.rpow_mul hKt.le]; ring_nf
    rw [hpow, show B₀ * (K * sf t) ^ pmeAmpExponent Gsteady Csteady *
        (A₀ ^ (-2 : ℝ) * (K * sf t) ^ (-(2 * pmeWidthExponent Gsteady Csteady))) =
        (B₀ * A₀ ^ (-2 : ℝ)) * ((K * sf t) ^ pmeAmpExponent Gsteady Csteady *
          (K * sf t) ^ (-(2 * pmeWidthExponent Gsteady Csteady))) by ring,
      ← Real.rpow_add hKt,
      show pmeAmpExponent Gsteady Csteady + -(2 * pmeWidthExponent Gsteady Csteady) = -1 by
        linarith [two_mul_pmeWidthExponent_sub_pmeAmpExponent hden.ne'],
      Real.rpow_neg_one, show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hA₀.le,
      Real.rpow_natCast]
    simp only [K]; field_simp [hA₀.ne', hB₀.ne', hden.ne', hsf_pos.ne']
  exact ⟨logRate_exp_mul hA₀.ne' (σ * Csteady) (τ t),
    logRate_exp_mul hB₀.ne' (σ * Gsteady) (τ t), hτ_rate, hA_eq, hB_eq⟩

/-- Steady-state exponential rates `A τ = A₀ exp (Csteady * τ)`, `B τ = B₀ exp (Gsteady * τ)`
and `τ(t) = (1 / (2 Csteady - Gsteady)) log (((2 Csteady - Gsteady) B₀ / A₀^2) (t + t₀))`
satisfy `∂_t τ = B A^{-2}` and induce exact `(t + t₀)` power-law scaling. -/
theorem pme_steady_rates_scaling {A₀ B₀ Gsteady Csteady t₀ t : ℝ}
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hden : 0 < 2 * Csteady - Gsteady) (ht : 0 < t + t₀) :
    let A : ℝ → ℝ := fun s ↦ A₀ * Real.exp (Csteady * s)
    let B : ℝ → ℝ := fun s ↦ B₀ * Real.exp (Gsteady * s)
    let K : ℝ := (2 * Csteady - Gsteady) * B₀ / A₀ ^ 2
    let τ : ℝ → ℝ := fun s ↦ (1 / (2 * Csteady - Gsteady)) * Real.log (K * (s + t₀))
    logRate A (τ t) = Csteady ∧
      logRate B (τ t) = Gsteady ∧
      deriv τ t = B (τ t) * (A (τ t)) ^ (-2 : ℝ) ∧
      A (τ t) = A₀ * (K * (t + t₀)) ^ pmeWidthExponent Gsteady Csteady ∧
      B (τ t) = B₀ * (K * (t + t₀)) ^ pmeAmpExponent Gsteady Csteady := by
  have hsf : HasDerivAt (fun s : ℝ ↦ s + t₀) 1 t := by
    simpa using (hasDerivAt_id t).add_const t₀
  simpa using pme_exp_power_scaling (sf := fun s ↦ s + t₀) (Gsteady := Gsteady)
    (Csteady := Csteady) hA₀ hB₀ hden (one_pow 2) ht hsf

/-- Focusing (`t < tStar`) counterpart of `pme_steady_rates_scaling`: with
`A τ = A₀ exp (-Csteady * τ)`, `B τ = B₀ exp (-Gsteady * τ)`, and
`τ(t) = -(1 / (2 Csteady - Gsteady)) log (((2 Csteady - Gsteady) B₀ / A₀^2) (tStar - t))`,
both `∂_t τ = B A^{-2}` and power-law collapse `(tStar - t)^α`, `(tStar - t)^β` hold. -/
theorem pme_focusing_steady_rates_scaling {A₀ B₀ Gsteady Csteady tStar t : ℝ}
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hden : 0 < 2 * Csteady - Gsteady) (ht : t < tStar) :
    let A : ℝ → ℝ := fun s ↦ A₀ * Real.exp (-Csteady * s)
    let B : ℝ → ℝ := fun s ↦ B₀ * Real.exp (-Gsteady * s)
    let K : ℝ := (2 * Csteady - Gsteady) * B₀ / A₀ ^ 2
    let τ : ℝ → ℝ := fun s ↦ -(1 / (2 * Csteady - Gsteady)) * Real.log (K * (tStar - s))
    logRate A (τ t) = -Csteady ∧
      logRate B (τ t) = -Gsteady ∧
      deriv τ t = B (τ t) * (A (τ t)) ^ (-2 : ℝ) ∧
      A (τ t) = A₀ * (K * (tStar - t)) ^ pmeWidthExponent Gsteady Csteady ∧
      B (τ t) = B₀ * (K * (tStar - t)) ^ pmeAmpExponent Gsteady Csteady := by
  have hsf : HasDerivAt (fun s : ℝ ↦ tStar - s) (-1) t :=
    ((hasDerivAt_const t tStar).sub (hasDerivAt_id t)).congr_deriv (by ring)
  simpa [neg_div] using pme_exp_power_scaling (sf := fun s ↦ tStar - s) (Gsteady := Gsteady)
    (Csteady := Csteady) hA₀ hB₀ hden (by norm_num : (-1 : ℝ) ^ 2 = 1) (sub_pos.mpr ht) hsf

/-- Verification of the reported numerical exponents at `Gsteady / Csteady = 0.831677`:
`pmeWidthExponent` equals `1000000 / 1168323 ∈ (0.85592, 0.85593)` and `pmeAmpExponent` equals
`831677 / 1168323 ∈ (0.711855, 0.711856)`, whereas the swapped denominator `2 Gsteady - Csteady`
gives `1000000 / 663354 > 3 / 2`. -/
theorem pme_numerical_ratio_check {Gsteady Csteady : ℝ} (hC : Csteady ≠ 0)
    (hratio : Gsteady / Csteady = 831677 / 1000000) :
    pmeWidthExponent Gsteady Csteady = 1000000 / 1168323 ∧
      (85592 / 100000 < pmeWidthExponent Gsteady Csteady ∧
        pmeWidthExponent Gsteady Csteady < 85593 / 100000) ∧
      pmeAmpExponent Gsteady Csteady = 831677 / 1168323 ∧
      (711855 / 1000000 < pmeAmpExponent Gsteady Csteady ∧
        pmeAmpExponent Gsteady Csteady < 711856 / 1000000) ∧
      (Csteady / (2 * Gsteady - Csteady) = 1000000 / 663354 ∧
        3 / 2 < Csteady / (2 * Gsteady - Csteady)) := by
  have hG : Gsteady = (831677 / 1000000) * Csteady := (div_eq_iff hC).mp hratio
  have hw : pmeWidthExponent Gsteady Csteady = 1000000 / 1168323 := by
    rw [pmeWidthExponent_def, hG]; field_simp [hC]; norm_num
  have ha : pmeAmpExponent Gsteady Csteady = 831677 / 1168323 := by
    rw [pmeAmpExponent_def, hG]; field_simp [hC]; norm_num
  have hswap : Csteady / (2 * Gsteady - Csteady) = 1000000 / 663354 := by
    rw [hG]; field_simp [hC]; norm_num
  refine ⟨hw, ⟨by rw [hw]; norm_num, by rw [hw]; norm_num⟩,
    ha, ⟨by rw [ha]; norm_num, by rw [ha]; norm_num⟩,
    hswap, by rw [hswap]; norm_num⟩

/-- Exact self-similar Barenblatt paraboloid profile `w(ρ) = 1 - ρ^2 / 16` for the 2D PME. -/
noncomputable def pmeBarenblattProfile (ρ : ℝ) : ℝ := 1 - ρ ^ 2 / 16

lemma pmeBarenblattProfile_def (ρ : ℝ) : pmeBarenblattProfile ρ = 1 - ρ ^ 2 / 16 := by rfl

@[simp, grind =] lemma pmeBarenblattProfile_apply (ρ : ℝ) :
    pmeBarenblattProfile ρ = 1 - ρ ^ 2 / 16 := by rfl

/-- Explicit time-dependent radial Barenblatt paraboloid solution
`u(r, t) = (t + t₀)^{-1/2} - r^2 / (16 (t + t₀))`. -/
noncomputable def pmeBarenblattSol (t₀ r t : ℝ) : ℝ :=
  (t + t₀) ^ (-1 / 2 : ℝ) - r ^ 2 / (16 * (t + t₀))

lemma pmeBarenblattSol_def (t₀ r t : ℝ) :
    pmeBarenblattSol t₀ r t = (t + t₀) ^ (-1 / 2 : ℝ) - r ^ 2 / (16 * (t + t₀)) := by rfl

@[simp, grind =] lemma pmeBarenblattSol_apply (t₀ r t : ℝ) :
    pmeBarenblattSol t₀ r t = (t + t₀) ^ (-1 / 2 : ℝ) - r ^ 2 / (16 * (t + t₀)) := by rfl

/-- Positivity of `pmeBarenblattSol t₀ r t` inside `0 < r < 4 (t + t₀)^{1/4}`. -/
theorem pmeBarenblattSol_pos {t₀ r t : ℝ} (hr0 : 0 < r) (ht : 0 < t + t₀)
    (hr : r < 4 * (t + t₀) ^ (1 / 4 : ℝ)) : 0 < pmeBarenblattSol t₀ r t := by
  rw [pmeBarenblattSol_apply, sub_pos, div_lt_iff₀ (by positivity)]
  have hr2 : r ^ 2 < 16 * (t + t₀) ^ (1 / 2 : ℝ) := by
    have h1 : r ^ 2 < (4 * (t + t₀) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
    have h2 : ((t + t₀) ^ (1 / 4 : ℝ)) ^ 2 = (t + t₀) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht.le]; norm_num
    linarith
  have hmul : (t + t₀) ^ (-1 / 2 : ℝ) * (16 * (t + t₀)) = 16 * (t + t₀) ^ (1 / 2 : ℝ) := by
    rw [show (t + t₀) ^ (-1 / 2 : ℝ) * (16 * (t + t₀)) =
        16 * ((t + t₀) ^ (-1 / 2 : ℝ) * (t + t₀) ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add ht]
    norm_num
  linarith

/-- Exact verification that `pmeBarenblattSol t₀` solves the 2D axisymmetric PME `pmeAxisymOp`
for every `r > 0` and `t + t₀ > 0`. -/
theorem pmeBarenblattSol_solves_pme2d {t₀ r t : ℝ} (hr : 0 < r) (ht : 0 < t + t₀) :
    deriv (pmeBarenblattSol t₀ r) t = pmeAxisymOp (fun s ↦ pmeBarenblattSol t₀ s t) r := by
  have hadd : HasDerivAt (fun s : ℝ ↦ s + t₀) 1 t := by
    simpa using (hasDerivAt_id t).add_const t₀
  have hp1 : HasDerivAt (fun s : ℝ ↦ (s + t₀) ^ (-1 / 2 : ℝ))
      ((-1 / 2 : ℝ) * (t + t₀) ^ (-3 / 2 : ℝ)) t :=
    (hadd.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl ht.ne')).congr_deriv (by
      rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]; ring)
  have hp2 : HasDerivAt (fun s : ℝ ↦ r ^ 2 / (16 * (s + t₀)))
      (-r ^ 2 / (16 * (t + t₀) ^ 2)) t :=
    ((hasDerivAt_const t (r ^ 2)).div (by simpa using hadd.const_mul 16)
      (by positivity)).congr_deriv (by field_simp [ht.ne']; ring)
  have hdt : HasDerivAt (fun s : ℝ ↦ (s + t₀) ^ (-1 / 2 : ℝ) - r ^ 2 / (16 * (s + t₀)))
      ((-1 / 2 : ℝ) * (t + t₀) ^ (-3 / 2 : ℝ) + r ^ 2 / (16 * (t + t₀) ^ 2)) t :=
    (hp1.sub hp2).congr_deriv (by ring)
  set T := t + t₀
  set a : ℝ := T ^ (-1 / 2 : ℝ)
  set b : ℝ := (16 * T)⁻¹
  have hsq_fun : (fun s ↦ (pmeBarenblattSol t₀ s t) ^ 2) =
      fun s ↦ a ^ 2 - 2 * a * b * s ^ 2 + b ^ 2 * s ^ 4 := by
    ext s; simp only [pmeBarenblattSol_apply, T, a, b, div_eq_mul_inv]; ring
  have hdx : ∀ z : ℝ, deriv (fun s ↦ (pmeBarenblattSol t₀ s t) ^ 2) z =
      -4 * a * b * z + 4 * b ^ 2 * z ^ 3 := fun z ↦ by
    have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * a * b * s ^ 2) (2 * a * b * (2 * z)) z := by
      simpa using (hasDerivAt_pow 2 z).const_mul (2 * a * b)
    have hd4 : HasDerivAt (fun s : ℝ ↦ b ^ 2 * s ^ 4) (b ^ 2 * (4 * z ^ 3)) z := by
      simpa using (hasDerivAt_pow 4 z).const_mul (b ^ 2)
    have hd : HasDerivAt (fun s : ℝ ↦ a ^ 2 - 2 * a * b * s ^ 2 + b ^ 2 * s ^ 4)
        (-4 * a * b * z + 4 * b ^ 2 * z ^ 3) z :=
      (((hasDerivAt_const z (a ^ 2)).sub hd2).add hd4).congr_deriv (by ring)
    rw [hsq_fun, hd.deriv]
  have hdxx : deriv (deriv (fun s ↦ (pmeBarenblattSol t₀ s t) ^ 2)) r =
      -4 * a * b + 12 * b ^ 2 * r ^ 2 := by
    have hlin : HasDerivAt (fun z : ℝ ↦ -4 * a * b * z) (-4 * a * b) r := by
      simpa using (hasDerivAt_id r).const_mul (-4 * a * b)
    have hcub : HasDerivAt (fun z : ℝ ↦ 4 * b ^ 2 * z ^ 3) (4 * b ^ 2 * (3 * r ^ 2)) r := by
      simpa using (hasDerivAt_pow 3 r).const_mul (4 * b ^ 2)
    have hd : HasDerivAt (fun z : ℝ ↦ -4 * a * b * z + 4 * b ^ 2 * z ^ 3)
        (-4 * a * b + 12 * b ^ 2 * r ^ 2) r := (hlin.add hcub).congr_deriv (by ring)
    rw [funext hdx, hd.deriv]
  have ha_sq_T : T ^ (-3 / 2 : ℝ) = a * T⁻¹ := by
    rw [show a = T ^ (-1 / 2 : ℝ) by rfl, ← Real.rpow_neg_one T, ← Real.rpow_add ht]; norm_num
  rw [show pmeBarenblattSol t₀ r = fun s ↦ (s + t₀) ^ (-1 / 2 : ℝ) - r ^ 2 / (16 * (s + t₀))
      by rfl, hdt.deriv, pmeAxisymOp_apply, hdxx, hdx r]
  change (-1 / 2 : ℝ) * T ^ (-3 / 2 : ℝ) + r ^ 2 / (16 * T ^ 2) = _
  rw [ha_sq_T]
  simp only [b, T]; field_simp [ht.ne', hr.ne']; ring

/-- Counterexample witnessing both Erratum 4 discrepancies in Section 5.3 on the exact radial
Barenblatt solution (`t₀ = 0`, `A τ = exp ((1 / 4) * τ)`, `B τ = exp (-(1 / 2) * τ)`,
`τ s = log s`): at `(ρ, τ) = (1, 0)` the literal Eq. `\label{eq:pmeMN}` LHS evaluates to
`7 / 16 ≠ -7 / 16` and the swapped denominator `2 Gsteady - Csteady` yields `-1 / 5 ≠ 1 / 4`
and `2 / 5 ≠ -1 / 2`. -/
theorem erratum_pme_sign_and_exponent_counterexample :
    let A : ℝ → ℝ := fun τ ↦ Real.exp ((1 / 4 : ℝ) * τ)
    let B : ℝ → ℝ := fun τ ↦ Real.exp (-(1 / 2 : ℝ) * τ)
    let τ : ℝ → ℝ := Real.log
    let w : ℝ → ℝ → ℝ := fun ρ _ ↦ pmeBarenblattProfile ρ
    (∀ (r t : ℝ), 0 < r → 0 < t →
      dynamicAnsatz A B (fun _ ↦ 0) τ w r t = pmeBarenblattSol 0 r t ∧
      deriv τ t = B (τ t) * (A (τ t)) ^ (-2 : ℝ) ∧
      deriv (dynamicAnsatz A B (fun _ ↦ 0) τ w r) t =
        pmeAxisymOp (fun s ↦ dynamicAnsatz A B (fun _ ↦ 0) τ w s t) r) ∧
      pmeWidthExponent (-1 / 2) (1 / 4) = 1 / 4 ∧
      pmeAmpExponent (-1 / 2) (1 / 4) = -1 / 2 ∧
      (∀ t > 0, A (τ t) = t ^ (1 / 4 : ℝ) ∧ B (τ t) = t ^ (-1 / 2 : ℝ)) ∧
      deriv (w 1) 0 - logRate B 0 * w 1 0 + logRate A 0 * 1 * deriv (fun s ↦ w s 0) 1 ≠
        pmeAxisymOp (fun s ↦ w s 0) 1 ∧
      (1 / 4 : ℝ) / (2 * (-1 / 2) - 1 / 4) ≠ pmeWidthExponent (-1 / 2) (1 / 4) ∧
      (-1 / 2 : ℝ) / (2 * (-1 / 2) - 1 / 4) ≠ pmeAmpExponent (-1 / 2) (1 / 4) ∧
      A (τ 16) ≠ (16 : ℝ) ^ ((1 / 4 : ℝ) / (2 * (-1 / 2) - 1 / 4)) ∧
      B (τ 16) ≠ (16 : ℝ) ^ ((-1 / 2 : ℝ) / (2 * (-1 / 2) - 1 / 4)) := by
  intro A B τ w
  have hAB : ∀ t : ℝ, 0 < t → A (τ t) = t ^ (1 / 4 : ℝ) ∧ B (τ t) = t ^ (-1 / 2 : ℝ) :=
    fun t ht ↦ ⟨by simp only [A, τ]; rw [mul_comm, ← Real.rpow_def_of_pos ht],
      by simp only [B, τ, show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
         rw [mul_comm, ← Real.rpow_def_of_pos ht]⟩
  have hdyn : ∀ (r t : ℝ), 0 < r → 0 < t →
      dynamicAnsatz A B (fun _ ↦ 0) τ w r t = pmeBarenblattSol 0 r t ∧
      deriv τ t = B (τ t) * (A (τ t)) ^ (-2 : ℝ) ∧
      deriv (dynamicAnsatz A B (fun _ ↦ 0) τ w r) t =
        pmeAxisymOp (fun s ↦ dynamicAnsatz A B (fun _ ↦ 0) τ w s t) r := by
    intro r t hr ht
    obtain ⟨hAt, hBt⟩ := hAB t ht
    have heq_rt : ∀ (r' t' : ℝ), 0 < t' →
        dynamicAnsatz A B (fun _ ↦ 0) τ w r' t' = pmeBarenblattSol 0 r' t' := by
      intro r' t' ht'
      obtain ⟨hAt', hBt'⟩ := hAB t' ht'
      simp only [dynamicAnsatz_apply, rescaledCoord_apply, sub_zero, w, pmeBarenblattProfile_apply,
        pmeBarenblattSol_apply, add_zero, hAt', hBt']
      have hsq : (t' ^ (1 / 4 : ℝ)) ^ 2 = t' ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul ht'.le]; norm_num
      have hratio : t' ^ (-1 / 2 : ℝ) / t' ^ (1 / 2 : ℝ) = t'⁻¹ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg ht'.le, ← Real.rpow_add ht',
          show (-1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
      rw [div_pow, hsq]
      calc t' ^ (-1 / 2 : ℝ) * (1 - r' ^ 2 / t' ^ (1 / 2 : ℝ) / 16)
        _ = t' ^ (-1 / 2 : ℝ) - r' ^ 2 * (t' ^ (-1 / 2 : ℝ) / t' ^ (1 / 2 : ℝ)) / 16 := by ring
        _ = t' ^ (-1 / 2 : ℝ) - r' ^ 2 / (16 * t') := by rw [hratio]; ring
    have htime : deriv (dynamicAnsatz A B (fun _ ↦ 0) τ w r) t = deriv (pmeBarenblattSol 0 r) t :=
      Filter.EventuallyEq.deriv_eq <| by
        filter_upwards [Ioi_mem_nhds ht] with s hs using heq_rt r s hs
    have hτ_rate : deriv τ t = B (τ t) * (A (τ t)) ^ (-2 : ℝ) := by
      rw [show deriv τ t = t⁻¹ from (Real.hasDerivAt_log ht.ne').deriv, hAt, hBt,
        ← Real.rpow_mul ht.le, ← Real.rpow_add ht,
        show (-1 / 2 : ℝ) + 1 / 4 * -2 = -1 by norm_num, Real.rpow_neg_one]
    refine ⟨heq_rt r t ht, hτ_rate, ?_⟩
    rw [htime, show (fun s ↦ dynamicAnsatz A B (fun _ ↦ 0) τ w s t) =
        fun s ↦ pmeBarenblattSol 0 s t from funext fun s ↦ heq_rt s t ht]
    exact pmeBarenblattSol_solves_pme2d hr (by linarith)
  have hlogA : logRate A 0 = 1 / 4 := by
    simpa [A] using logRate_exp_mul one_ne_zero (1 / 4 : ℝ) 0
  have hlogB : logRate B 0 = -1 / 2 := by
    rw [show B = fun s ↦ 1 * Real.exp ((-1 / 2 : ℝ) * s) by ext s; simp [B]; ring_nf]
    exact logRate_exp_mul one_ne_zero (-1 / 2 : ℝ) 0
  have hw_x : deriv (fun s ↦ w s 0) 1 = -1 / 8 := by
    have h : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 16) (-1 / 8) 1 :=
      ((hasDerivAt_const (1 : ℝ) 1).sub ((hasDerivAt_pow 2 (1 : ℝ)).div_const 16)).congr_deriv
        (by norm_num)
    simpa [w, pmeBarenblattProfile_apply] using h.deriv
  have hrhs : pmeAxisymOp (fun s ↦ w s 0) 1 = -7 / 16 := by
    have hsq_eq : (fun s ↦ (w s 0) ^ 2) = fun s ↦ 1 - s ^ 2 / 8 + s ^ 4 / 256 := by
      ext s; simp only [w, pmeBarenblattProfile_apply]; ring
    have hd1 : ∀ z : ℝ, deriv (fun s ↦ (w s 0) ^ 2) z = -z / 4 + z ^ 3 / 64 := fun z ↦ by
      have hd : HasDerivAt (fun s ↦ 1 - s ^ 2 / 8 + s ^ 4 / 256) (-z / 4 + z ^ 3 / 64) z :=
        (((hasDerivAt_const z 1).sub ((hasDerivAt_pow 2 z).div_const 8)).add
          ((hasDerivAt_pow 4 z).div_const 256)).congr_deriv (by ring)
      rw [hsq_eq, hd.deriv]
    have hd2 : deriv (deriv (fun s ↦ (w s 0) ^ 2)) 1 = -13 / 64 := by
      have hd : HasDerivAt (fun z : ℝ ↦ -z / 4 + z ^ 3 / 64) (-13 / 64) 1 :=
        (((hasDerivAt_id (1 : ℝ)).neg.div_const 4).add
          ((hasDerivAt_pow 3 (1 : ℝ)).div_const 64)).congr_deriv (by norm_num)
      rw [funext hd1, hd.deriv]
    rw [pmeAxisymOp_apply, hd2, hd1 1]; norm_num
  have hlhs_val : deriv (w 1) 0 - logRate B 0 * w 1 0 +
      logRate A 0 * 1 * deriv (fun s ↦ w s 0) 1 = 7 / 16 := by
    rw [deriv_const, hlogB, hlogA, hw_x]; simp only [w, pmeBarenblattProfile_apply]; norm_num
  have hA16 : A (τ 16) ≠ (16 : ℝ) ^ ((1 / 4 : ℝ) / (2 * (-1 / 2) - 1 / 4)) := by
    rw [(hAB 16 (by norm_num)).1, show ((1 / 4 : ℝ) / (2 * (-1 / 2) - 1 / 4)) = -1 / 5 by norm_num]
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 16)
        (by norm_num : (-1 / 5 : ℝ) < 0),
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 16) (by norm_num : (0 : ℝ) < 1 / 4)]
  have hB16 : B (τ 16) ≠ (16 : ℝ) ^ ((-1 / 2 : ℝ) / (2 * (-1 / 2) - 1 / 4)) := by
    rw [(hAB 16 (by norm_num)).2, show ((-1 / 2 : ℝ) / (2 * (-1 / 2) - 1 / 4)) = 2 / 5 by norm_num]
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 16)
        (by norm_num : (-1 / 2 : ℝ) < 0),
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 16) (by norm_num : (0 : ℝ) < 2 / 5)]
  refine ⟨hdyn, by rw [pmeWidthExponent_def]; norm_num, by rw [pmeAmpExponent_def]; norm_num,
    hAB, by rw [hlhs_val, hrhs]; norm_num, by rw [pmeWidthExponent_def]; norm_num,
    by rw [pmeAmpExponent_def]; norm_num, hA16, hB16⟩

/-- PME field neural network architecture `2 → 40 → 40 → 1` (two hidden layers of width 40). -/
def pmeFieldArch (L₁ : NeuralNetwork.AffineLayer 2 40) (L₂ : NeuralNetwork.AffineLayer 40 40)
    (L₃ : NeuralNetwork.AffineLayer 40 1) : NeuralNetwork.ANNChain 2 1 :=
  NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃))

/-- PME rate neural network architecture `1 → h → 2` predicting `(G(τ), C(τ))`. -/
def pmeRateArch {h : ℕ} (L₁ : NeuralNetwork.AffineLayer 1 h)
    (L₂ : NeuralNetwork.AffineLayer h 2) : NeuralNetwork.ANNChain 1 2 :=
  NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)

theorem pmeFieldArch_specs (L₁ : NeuralNetwork.AffineLayer 2 40)
    (L₂ : NeuralNetwork.AffineLayer 40 40) (L₃ : NeuralNetwork.AffineLayer 40 1) :
    (pmeFieldArch L₁ L₂ L₃).dims = [2, 40, 40, 1] ∧
      (pmeFieldArch L₁ L₂ L₃).hiddenLength = 2 ∧
      (pmeFieldArch L₁ L₂ L₃).hiddenDim = [40, 40] ∧
      (pmeFieldArch L₁ L₂ L₃).HasPosDims := by
  simp [pmeFieldArch, NeuralNetwork.ANNChain.hiddenLength_def]

theorem pmeRateArch_specs {h : ℕ} (hh : 0 < h) (L₁ : NeuralNetwork.AffineLayer 1 h)
    (L₂ : NeuralNetwork.AffineLayer h 2) :
    (pmeRateArch L₁ L₂).dims = [1, h, 2] ∧
      (pmeRateArch L₁ L₂).hiddenLength = 1 ∧
      (pmeRateArch L₁ L₂).hiddenDim = [h] ∧
      (pmeRateArch L₁ L₂).HasPosDims := by
  simp [pmeRateArch, NeuralNetwork.ANNChain.hiddenLength_def, hh]

end PorousMedium2D

/-! ### Case Study 4: Viscous Burgers Equation and Whitham's Solution (Section 5.4) -/

section ViscousBurgers

/-- 1D viscous Burgers spatial operator `burgersOp ν u x = ν ∂_{xx}^2 u(x) - u(x) ∂_x u(x)`. -/
noncomputable def burgersOp (ν : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ν * deriv (deriv u) x - u x * deriv u x

lemma burgersOp_def (ν : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    burgersOp ν u x = ν * deriv (deriv u) x - u x * deriv u x := by rfl

@[simp, grind =] lemma burgersOp_apply (ν : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    burgersOp ν u x = ν * deriv (deriv u) x - u x * deriv u x := by rfl

/-- Transformation of `burgersOp ν` under `scaleShiftProfile A B c w`. -/
theorem burgersOp_scaleShift (ν : ℝ) {A : ℝ} (hA : 0 < A) (B c : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    burgersOp ν (scaleShiftProfile A B c w) x =
      B * A ^ (-2 : ℝ) * ν * deriv (deriv w) ((x - c) / A) -
        B ^ 2 * A⁻¹ * w ((x - c) / A) * deriv w ((x - c) / A) := by
  have h1 : deriv (scaleShiftProfile A B c w) = fun z ↦ (B * A⁻¹) * deriv w ((z - c) / A) := by
    ext z
    rw [show scaleShiftProfile A B c w = fun s ↦ B * w ((s - c) / A) by
        ext s; simp only [scaleShiftProfile_apply],
      deriv_const_mul_field, deriv_comp_affine_div_local w hA.ne' c z]
    ring
  have h2 : deriv (deriv (scaleShiftProfile A B c w)) x =
      B * A ^ (-2 : ℝ) * deriv (deriv w) ((x - c) / A) := by
    rw [h1, deriv_const_mul_field, deriv_comp_affine_div_local (deriv w) hA.ne' c x,
      show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hA.le, Real.rpow_natCast, sq]
    ring
  rw [burgersOp_apply, h2, h1, scaleShiftProfile_apply]; ring

/-- Invariance of the viscous and convective prefactors in `burgersOp_scaleShift` holds for
`A, B > 0` if and only if `A * B = 1`. -/
theorem burgers_scale_prefactors_eq_iff {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    B * A ^ (-2 : ℝ) = B ^ 2 * A⁻¹ ↔ A * B = 1 := by
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hA.le, Real.rpow_natCast, sq]
  constructor
  · intro h
    have hmul := congrArg (· * A ^ 2) h
    have hAB : B = B ^ 2 * A := by
      calc B = B * (A * A)⁻¹ * A ^ 2 := by field_simp [hA.ne']
        _ = B ^ 2 * A⁻¹ * A ^ 2 := hmul
        _ = B ^ 2 * A := by field_simp [hA.ne']
    exact (mul_left_cancel₀ hB.ne' (by linarith [hAB] : B * 1 = B * (A * B))).symm
  · intro hAB; rw [eq_inv_of_mul_eq_one_right hAB]; ring

/-- Specialized Burgers operator invariance under `B = 1 / A`:
`burgersOp ν (scaleShiftProfile A (1 / A) c w) x = A ^ (-3 : ℝ) * burgersOp ν w ((x - c) / A)`. -/
theorem burgersOp_invScaleShift (ν : ℝ) {A : ℝ} (hA : 0 < A) (c : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    burgersOp ν (scaleShiftProfile A (1 / A) c w) x =
      A ^ (-3 : ℝ) * burgersOp ν w ((x - c) / A) := by
  rw [burgersOp_scaleShift ν hA (1 / A) c w x, burgersOp_apply,
    show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hA.le, Real.rpow_natCast,
    show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hA.le, Real.rpow_natCast]
  field_simp [hA.ne']

/-- Equivalence between the 1D viscous Burgers PDE `∂_t u = burgersOp ν u` for
`u(x, t) = (1 / A(τ(t))) w((x - c(τ(t))) / A(τ(t)), τ(t))` (`∂_t τ = A(τ)^{-2}`) and the
dynamically rescaled Burgers equation. -/
theorem burgers_rescaled_iff (ν : ℝ) {A c τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hA : 0 < A (τ t)) (hDiffA : DifferentiableAt ℝ A (τ t))
    (hDiffc : DifferentiableAt ℝ c (τ t)) (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (Function.uncurry w) (rescaledCoord A c x (τ t), τ t))
    (hτ : deriv τ t = (A (τ t)) ^ (-2 : ℝ)) :
    deriv (dynamicAnsatz A (fun s ↦ 1 / A s) c τ w x) t =
        burgersOp ν (fun z ↦ dynamicAnsatz A (fun s ↦ 1 / A s) c τ w z t) x ↔
      deriv (w (rescaledCoord A c x (τ t))) (τ t) =
        burgersOp ν (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) +
          logRate A (τ t) *
            (w (rescaledCoord A c x (τ t)) (τ t) +
              rescaledCoord A c x (τ t) *
                deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t))) +
          (deriv c (τ t) / A (τ t)) *
            deriv (fun z ↦ w z (τ t)) (rescaledCoord A c x (τ t)) := by
  set s₀ := τ t
  set y := rescaledCoord A c x s₀
  have hDiffB : DifferentiableAt ℝ (fun s ↦ 1 / A s) s₀ :=
    (differentiableAt_const (1 : ℝ)).div hDiffA hA.ne'
  have hdB : deriv (fun s ↦ 1 / A s) s₀ = -deriv A s₀ / A s₀ ^ 2 :=
    (((hasDerivAt_const s₀ (1 : ℝ)).div hDiffA.hasDerivAt hA.ne').congr_deriv (by simp)).deriv
  have hdt := deriv_t_dynamicAnsatz (B := fun s ↦ 1 / A s) hA.ne' hDiffA hDiffB hDiffc hDiffτ hDiffw
  have hrhs : burgersOp ν (fun z ↦ dynamicAnsatz A (fun s ↦ 1 / A s) c τ w z t) x =
      A s₀ ^ (-3 : ℝ) * burgersOp ν (fun z ↦ w z s₀) y := by
    have h1 := burgersOp_invScaleShift ν hA (c s₀) (fun z ↦ w z s₀) x
    have hy_eq : (x - c s₀) / A s₀ = y := by dsimp only [y]; rw [rescaledCoord_apply]
    rw [hy_eq] at h1
    rw [dynamicAnsatz_spatial_eq_scaleShiftProfile]
    exact h1
  rw [hdt, hrhs, hτ, hdB]
  have hpos : 0 < A s₀ ^ (-3 : ℝ) := Real.rpow_pos_of_pos hA (-3)
  have hA3 : A s₀ ^ (-3 : ℝ) = (A s₀)⁻¹ * A s₀ ^ (-2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hA]; norm_num
  have hlhs :
      (-deriv A s₀ / A s₀ ^ 2 * w y s₀ +
          1 / A s₀ * deriv (fun z ↦ w z s₀) y * ((-deriv c s₀ - deriv A s₀ * y) / A s₀) +
          1 / A s₀ * deriv (w y) s₀) * A s₀ ^ (-2 : ℝ) =
        A s₀ ^ (-3 : ℝ) *
          (deriv (w y) s₀ - logRate A s₀ * (w y s₀ + y * deriv (fun z ↦ w z s₀) y) -
            (deriv c s₀ / A s₀) * deriv (fun z ↦ w z s₀) y) := by
    rw [hA3, logRate_apply]; field_simp [hA.ne']; ring
  rw [hlhs, mul_right_inj' hpos.ne']
  constructor <;> intro h <;> linarith

/-- Coupled mass-preserving Burgers template mismatch functional
`∫_{yMin}^{yMax} (w(y) - (1 / A) T((y - c) / A))^2 dy`. -/
noncomputable def burgersTemplateMismatch (yMin yMax : ℝ) (w T : ℝ → ℝ) (A c : ℝ) : ℝ :=
  ∫ y in yMin..yMax, (w y - (1 / A) * T ((y - c) / A)) ^ 2

lemma burgersTemplateMismatch_def (yMin yMax : ℝ) (w T : ℝ → ℝ) (A c : ℝ) :
    burgersTemplateMismatch yMin yMax w T A c =
      ∫ y in yMin..yMax, (w y - (1 / A) * T ((y - c) / A)) ^ 2 := by rfl

/-- Stationarity of `burgersTemplateMismatch` at `(A, c) = (1, 0)` is equivalent to the two
Burgers template orthogonality equations. -/
theorem burgersTemplateMismatch_critical_iff (yMin yMax : ℝ) {w T : ℝ → ℝ}
    (hw : Continuous w) (hT : ContDiff ℝ 1 T) :
    (deriv (fun A ↦ burgersTemplateMismatch yMin yMax w T A 0) 1 = 0 ∧
        deriv (fun c ↦ burgersTemplateMismatch yMin yMax w T 1 c) 0 = 0) ↔
      (∫ y in yMin..yMax, (w y - T y) * (T y + y * deriv T y)) = 0 ∧
        (∫ y in yMin..yMax, (w y - T y) * deriv T y) = 0 := by
  have hA_eq : (fun A ↦ burgersTemplateMismatch yMin yMax w T A 0) =
      fun A ↦ templateMismatch yMin yMax w T A (1 / A) 0 := by
    ext A; simp only [burgersTemplateMismatch_def, templateMismatch_def]
  have hc_eq : (fun c ↦ burgersTemplateMismatch yMin yMax w T 1 c) =
      fun c ↦ templateMismatch yMin yMax w T 1 1 c := by
    ext c; simp only [burgersTemplateMismatch_def, templateMismatch_def, div_one]
  rw [hA_eq, hc_eq, (hasDerivAt_templateMismatch_invScale yMin yMax hw hT).deriv,
    (hasDerivAt_templateMismatch_c yMin yMax hw hT).deriv, templateShiftResidual_def]
  simp [mul_eq_zero]

/-- On `[-6, 6]`, the Burgers initial Gaussian profile `w(y) = T(y) = exp (-y^2)` satisfies both
critical template conditions at `τ = 0`. -/
theorem burgersTemplateMismatch_gaussian_critical :
    let T : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2))
    deriv (fun A ↦ burgersTemplateMismatch (-6) 6 T T A 0) 1 = 0 ∧
      deriv (fun c ↦ burgersTemplateMismatch (-6) 6 T T 1 c) 0 = 0 := by
  intro T
  have hT : ContDiff ℝ ⊤ T := Real.contDiff_exp.comp (contDiff_id.pow 2).neg
  rw [burgersTemplateMismatch_critical_iff (-6) 6 hT.continuous (hT.of_le (by norm_num))]
  simp

/-- Burgers field neural network architecture `2 → 20 → 20 → 20 → 1` (three hidden layers of
width 20). -/
def burgersFieldArch (L₁ : NeuralNetwork.AffineLayer 2 20) (L₂ : NeuralNetwork.AffineLayer 20 20)
    (L₃ : NeuralNetwork.AffineLayer 20 20) (L₄ : NeuralNetwork.AffineLayer 20 1) :
    NeuralNetwork.ANNChain 2 1 :=
  NeuralNetwork.ANNChain.cons L₁
    (NeuralNetwork.ANNChain.cons L₂
      (NeuralNetwork.ANNChain.cons L₃ (NeuralNetwork.ANNChain.single L₄)))

/-- Burgers rate neural network architecture `1 → 4 → 2` (one hidden layer of width 4). -/
def burgersRateArch (L₁ : NeuralNetwork.AffineLayer 1 4) (L₂ : NeuralNetwork.AffineLayer 4 2) :
    NeuralNetwork.ANNChain 1 2 :=
  NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)

theorem burgersFieldArch_specs (L₁ : NeuralNetwork.AffineLayer 2 20)
    (L₂ : NeuralNetwork.AffineLayer 20 20) (L₃ : NeuralNetwork.AffineLayer 20 20)
    (L₄ : NeuralNetwork.AffineLayer 20 1) :
    (burgersFieldArch L₁ L₂ L₃ L₄).dims = [2, 20, 20, 20, 1] ∧
      (burgersFieldArch L₁ L₂ L₃ L₄).hiddenLength = 3 ∧
      (burgersFieldArch L₁ L₂ L₃ L₄).hiddenDim = [20, 20, 20] ∧
      (burgersFieldArch L₁ L₂ L₃ L₄).HasPosDims := by
  simp [burgersFieldArch, NeuralNetwork.ANNChain.hiddenLength_def]

theorem burgersRateArch_specs (L₁ : NeuralNetwork.AffineLayer 1 4)
    (L₂ : NeuralNetwork.AffineLayer 4 2) :
    (burgersRateArch L₁ L₂).dims = [1, 4, 2] ∧
      (burgersRateArch L₁ L₂).hiddenLength = 1 ∧
      (burgersRateArch L₁ L₂).hiddenDim = [4] ∧
      (burgersRateArch L₁ L₂).HasPosDims := by
  simp [burgersRateArch, NeuralNetwork.ANNChain.hiddenLength_def]

/-- Cole–Hopf theorem: if `φ : ℝ → ℝ → ℝ` is `C^3` and nonvanishing on an open neighborhood `U` of
`(x₀, t₀)` and solves the 1D heat equation `∂_t φ = ν ∂_{xx}^2 φ` on `U`, then
`u(x, t) = -2 ν (∂_x φ(x, t)) / φ(x, t)` solves `∂_t u(x₀, t₀) = burgersOp ν (u · t₀) x₀`. -/
theorem coleHopf_solves_burgers (ν : ℝ) {φ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {x₀ t₀ : ℝ}
    (hU : IsOpen U) (hp₀ : (x₀, t₀) ∈ U)
    (hφ_smooth : ContDiffOn ℝ 3 (Function.uncurry φ) U)
    (hφ_ne : ∀ p ∈ U, φ p.1 p.2 ≠ 0)
    (hφ_heat : ∀ p ∈ U, deriv (φ p.1) p.2 = ν * deriv (deriv (fun z ↦ φ z p.2)) p.1) :
    let u : ℝ → ℝ → ℝ := fun x t ↦ -2 * ν * deriv (fun z ↦ φ z t) x / φ x t
    deriv (u x₀) t₀ = burgersOp ν (fun z ↦ u z t₀) x₀ := by
  intro u
  set F : ℝ × ℝ → ℝ := Function.uncurry φ
  set Fx : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (1, 0)
  set Ft : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (0, 1)
  have hF_at : ∀ p ∈ U, ContDiffAt ℝ 3 F p := fun p hp ↦ hφ_smooth.contDiffAt (hU.mem_nhds hp)
  have hF_at₀ := hF_at (x₀, t₀) hp₀
  have hFx_eq : ∀ p ∈ U, deriv (fun z ↦ φ z p.2) p.1 = Fx p := fun p hp ↦
    (HasFDerivAt.comp_hasDerivAt_of_eq (l := F) (f := fun z : ℝ ↦ (z, p.2)) p.1
      ((hF_at p hp).differentiableAt (by norm_num)).hasFDerivAt
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl).deriv
  have hFt_eq : ∀ p ∈ U, deriv (φ p.1) p.2 = Ft p := fun p hp ↦
    (HasFDerivAt.comp_hasDerivAt_of_eq (l := F) (f := fun s : ℝ ↦ (p.1, s)) p.2
      ((hF_at p hp).differentiableAt (by norm_num)).hasFDerivAt
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl).deriv
  have hDf_at₀ : DifferentiableAt ℝ (fderiv ℝ F) (x₀, t₀) :=
    (hF_at₀.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hFx_t_hasDeriv : HasDerivAt (fun s ↦ Fx (x₀, s))
      ((fderiv ℝ (fderiv ℝ F) (x₀, t₀)) (0, 1) (1, 0)) t₀ :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t₀
      (hDf_at₀.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id t₀)))
  have hFt_x_hasDeriv : HasDerivAt (fun z ↦ Ft (z, t₀))
      ((fderiv ℝ (fderiv ℝ F) (x₀, t₀)) (1, 0) (0, 1)) x₀ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x₀
      (hDf_at₀.hasFDerivAt.comp_hasDerivAt x₀ ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ t₀)))
  have hUx : IsOpen {z : ℝ | (z, t₀) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
  have hUt : IsOpen {s : ℝ | (x₀, s) ∈ U} := hU.preimage (continuous_const.prodMk continuous_id)
  have hslice_s : ContDiffOn ℝ 3 (fun z ↦ φ z t₀) {z : ℝ | (z, t₀) ∈ U} :=
    hφ_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hz ↦ hz
  have hslice_d1 := hslice_s.deriv_of_isOpen hUx (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)
  have hslice_d2 := hslice_d1.deriv_of_isOpen hUx (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have h_pt_φ : ∀ z ∈ {z : ℝ | (z, t₀) ∈ U}, DifferentiableAt ℝ (fun w ↦ φ w t₀) z := fun z hz ↦
    (hslice_s.contDiffAt (hUx.mem_nhds hz)).differentiableAt (by norm_num)
  have h_pt_φ' : ∀ z ∈ {z : ℝ | (z, t₀) ∈ U}, DifferentiableAt ℝ (deriv (fun w ↦ φ w t₀)) z :=
    fun z hz ↦ (hslice_d1.contDiffAt (hUx.mem_nhds hz)).differentiableAt (by norm_num)
  have hφt_x_ev : (fun z ↦ Ft (z, t₀)) =ᶠ[nhds x₀]
      fun z ↦ ν * deriv (deriv (fun w ↦ φ w t₀)) z := by
    filter_upwards [hUx.mem_nhds hp₀] with z hz; rw [← hFt_eq (z, t₀) hz]; exact hφ_heat (z, t₀) hz
  have hφxt_hasDeriv : HasDerivAt (fun s ↦ deriv (fun z ↦ φ z s) x₀)
      (ν * deriv (deriv (deriv (fun w ↦ φ w t₀))) x₀) t₀ := by
    refine (hFx_t_hasDeriv.congr_deriv ?_).congr_of_eventuallyEq <| by
      filter_upwards [hUt.mem_nhds hp₀] with s hs using hFx_eq (x₀, s) hs
    rw [(hF_at₀.isSymmSndFDerivAt (by simp; norm_num)).eq (0, 1) (1, 0),
      ← hFt_x_hasDeriv.deriv, hφt_x_ev.deriv_eq, deriv_const_mul_field]
  have hφ_t_hasDeriv : HasDerivAt (φ x₀) (ν * deriv (deriv (fun z ↦ φ z t₀)) x₀) t₀ := by
    have h : HasDerivAt (φ x₀) (Ft (x₀, t₀)) t₀ :=
      HasFDerivAt.comp_hasDerivAt_of_eq (l := F) (f := fun s : ℝ ↦ (x₀, s)) t₀
        (hF_at₀.differentiableAt (by norm_num)).hasFDerivAt
        ((hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id t₀)) rfl
    rwa [← hFt_eq (x₀, t₀) hp₀, hφ_heat (x₀, t₀) hp₀] at h
  set f0 := φ x₀ t₀; set f1 := deriv (fun z ↦ φ z t₀) x₀
  set f2 := deriv (deriv (fun z ↦ φ z t₀)) x₀; set f3 := deriv (deriv (deriv (fun z ↦ φ z t₀))) x₀
  have hf0_ne : f0 ≠ 0 := hφ_ne (x₀, t₀) hp₀
  have hu_t : deriv (u x₀) t₀ = (-2 * ν * (ν * f3) * f0 - (-2 * ν * f1) * (ν * f2)) / f0 ^ 2 :=
    (((hφxt_hasDeriv.const_mul (-2 * ν)).congr_deriv (by ring)).div hφ_t_hasDeriv hf0_ne).deriv
  have hu_x_on : ∀ z ∈ {z : ℝ | (z, t₀) ∈ U}, deriv (fun w ↦ u w t₀) z =
      (-2 * ν * deriv (deriv (fun w ↦ φ w t₀)) z * φ z t₀ -
        (-2 * ν * deriv (fun w ↦ φ w t₀) z) * deriv (fun w ↦ φ w t₀) z) / (φ z t₀) ^ 2 :=
    fun z hz ↦ (((h_pt_φ' z hz).hasDerivAt.const_mul (-2 * ν)).div
      (h_pt_φ z hz).hasDerivAt (hφ_ne (z, t₀) hz)).deriv
  have hu_xx0 : deriv (deriv (fun w ↦ u w t₀)) x₀ =
      (((-2 * ν * f3 * f0 + -2 * ν * f2 * f1) - (-2 * ν * f2 * f1 + -2 * ν * f1 * f2)) *
          f0 ^ 2 -
        (-2 * ν * f2 * f0 - (-2 * ν * f1) * f1) * (2 * f0 * f1)) / (f0 ^ 2) ^ 2 := by
    have hev : deriv (fun w ↦ u w t₀) =ᶠ[nhds x₀]
        fun z ↦ (-2 * ν * deriv (deriv (fun w ↦ φ w t₀)) z * φ z t₀ -
          (-2 * ν * deriv (fun w ↦ φ w t₀) z) * deriv (fun w ↦ φ w t₀) z) / (φ z t₀) ^ 2 :=
      Filter.eventuallyEq_of_mem (hUx.mem_nhds hp₀) hu_x_on
    rw [hev.deriv_eq]
    have hd0 := (h_pt_φ x₀ hp₀).hasDerivAt; have hd1 := (h_pt_φ' x₀ hp₀).hasDerivAt
    have hd2 := ((hslice_d2.contDiffAt (hUx.mem_nhds hp₀)).differentiableAt one_ne_zero).hasDerivAt
    exact ((((hd2.const_mul (-2 * ν)).mul hd0).congr_deriv (by ring)).sub
      (((hd1.const_mul (-2 * ν)).mul hd1).congr_deriv (by ring)) |>.div
      ((hd0.pow 2).congr_deriv (by ring)) (pow_ne_zero 2 hf0_ne)).deriv
  rw [burgersOp_apply, hu_t, hu_xx0, hu_x_on x₀ hp₀]
  change (-2 * ν * (ν * f3) * f0 - -2 * ν * f1 * (ν * f2)) / f0 ^ 2 =
    ν * (((-2 * ν * f3 * f0 + -2 * ν * f2 * f1 - (-2 * ν * f2 * f1 + -2 * ν * f1 * f2)) *
        f0 ^ 2 - (-2 * ν * f2 * f0 - -2 * ν * f1 * f1) * (2 * f0 * f1)) / (f0 ^ 2) ^ 2) -
      (-2 * ν * f1 / f0) * ((-2 * ν * f2 * f0 - -2 * ν * f1 * f1) / f0 ^ 2)
  field_simp [hf0_ne]; ring

/-- Cole–Hopf denominator `φ(x, t)` for Whitham's self-similar Burgers solution. -/
noncomputable def whithamDenom (ν AStar cStar x t : ℝ) : ℝ :=
  1 + ((Real.exp (AStar / (2 * ν)) - 1) / 2) *
    TauCeti.Real.erfc ((x - cStar) / Real.sqrt (4 * ν * t))

lemma whithamDenom_def (ν AStar cStar x t : ℝ) : whithamDenom ν AStar cStar x t =
    1 + ((Real.exp (AStar / (2 * ν)) - 1) / 2) *
      TauCeti.Real.erfc ((x - cStar) / Real.sqrt (4 * ν * t)) := by rfl

@[simp, grind =] lemma whithamDenom_apply (ν AStar cStar x t : ℝ) : whithamDenom ν AStar cStar x t =
    1 + ((Real.exp (AStar / (2 * ν)) - 1) / 2) *
      TauCeti.Real.erfc ((x - cStar) / Real.sqrt (4 * ν * t)) := by rfl

/-- Whitham's analytical self-similar solution of the 1D viscous Burgers equation. -/
noncomputable def whithamBurgersSol (ν AStar cStar x t : ℝ) : ℝ :=
  Real.sqrt (ν / (Real.pi * t)) *
    (((Real.exp (AStar / (2 * ν)) - 1) * Real.exp (-((x - cStar) ^ 2) / (4 * ν * t))) /
      whithamDenom ν AStar cStar x t)

lemma whithamBurgersSol_def (ν AStar cStar x t : ℝ) : whithamBurgersSol ν AStar cStar x t =
    Real.sqrt (ν / (Real.pi * t)) *
      (((Real.exp (AStar / (2 * ν)) - 1) * Real.exp (-((x - cStar) ^ 2) / (4 * ν * t))) /
        whithamDenom ν AStar cStar x t) := by rfl

@[simp, grind =] lemma whithamBurgersSol_apply (ν AStar cStar x t : ℝ) :
    whithamBurgersSol ν AStar cStar x t = Real.sqrt (ν / (Real.pi * t)) *
      (((Real.exp (AStar / (2 * ν)) - 1) * Real.exp (-((x - cStar) ^ 2) / (4 * ν * t))) /
        whithamDenom ν AStar cStar x t) := by rfl

private lemma whithamDenom_lower_bound (ν AStar cStar x t : ℝ) :
    min 1 (Real.exp (AStar / (2 * ν))) ≤ whithamDenom ν AStar cStar x t := by
  rw [whithamDenom_apply]
  set K := Real.exp (AStar / (2 * ν)) - 1
  set e := TauCeti.Real.erfc ((x - cStar) / Real.sqrt (4 * ν * t))
  have he_pos : 0 < e := TauCeti.Real.erfc_pos _
  have he_lt : e < 2 := TauCeti.Real.erfc_lt_two _
  by_cases hK : 0 ≤ K
  · exact (min_le_left _ _).trans (by nlinarith)
  · have hK' : K < 0 := lt_of_not_ge hK
    have h2 : 1 + K < 1 + K / 2 * e := by nlinarith
    rw [show 1 + K = Real.exp (AStar / (2 * ν)) by simp only [K]; ring] at h2
    exact (min_le_right _ _).trans h2.le

/-- Positivity of `whithamDenom ν AStar cStar x t` for all real parameters. -/
theorem whithamDenom_pos (ν AStar cStar x t : ℝ) : 0 < whithamDenom ν AStar cStar x t :=
  lt_of_lt_of_le (lt_min zero_lt_one (Real.exp_pos _)) (whithamDenom_lower_bound ν AStar cStar x t)

private lemma contDiff_erfc : ContDiff ℝ ∞ TauCeti.Real.erfc := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨TauCeti.Real.differentiable_erfc, ?_⟩
  rw [TauCeti.Real.deriv_erfc]
  exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)).neg

private lemma hasDerivAt_whithamDenom_x {ν : ℝ} (hν : 0 < ν) (AStar cStar x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z ↦ whithamDenom ν AStar cStar z t)
      (-((Real.exp (AStar / (2 * ν)) - 1) / (Real.sqrt Real.pi * Real.sqrt (4 * ν * t))) *
        Real.exp (-((x - cStar) ^ 2) / (4 * ν * t))) x := by
  set s := Real.sqrt (4 * ν * t)
  have hs_sq : s ^ 2 = 4 * ν * t := Real.sq_sqrt (by positivity)
  have hlin : HasDerivAt (fun z : ℝ ↦ (z - cStar) / s) (1 / s) x := by
    simpa [one_div] using ((hasDerivAt_id x).sub_const cStar).div_const s
  have herfc := (TauCeti.Real.hasDerivAt_erfc ((x - cStar) / s)).comp x hlin
  have hcomp : HasDerivAt (whithamDenom ν AStar cStar · t)
      (((Real.exp (AStar / (2 * ν)) - 1) / 2) *
        (-(2 / Real.sqrt Real.pi * Real.exp (-(((x - cStar) / s) ^ 2))) * (1 / s))) x := by
    simpa [whithamDenom_apply, s] using (herfc.const_mul _).const_add 1
  refine hcomp.congr_deriv ?_
  rw [show -(((x - cStar) / s) ^ 2) = -((x - cStar) ^ 2) / (4 * ν * t) by rw [div_pow, hs_sq]; ring]
  ring

/-- `whithamDenom` solves the 1D heat equation `∂_t φ = ν ∂_{xx}^2 φ` for `0 < ν` and `0 < t`,
and its Cole–Hopf transform `-2 ν ∂_x φ / φ` equals `whithamBurgersSol`. -/
theorem whithamDenom_solves_heat {ν : ℝ} (hν : 0 < ν) (AStar cStar x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (whithamDenom ν AStar cStar x) t =
        ν * deriv (deriv (fun z ↦ whithamDenom ν AStar cStar z t)) x ∧
      whithamBurgersSol ν AStar cStar x t =
        -2 * ν * deriv (fun z ↦ whithamDenom ν AStar cStar z t) x /
          whithamDenom ν AStar cStar x t := by
  set K := Real.exp (AStar / (2 * ν)) - 1
  set s := Real.sqrt (4 * ν * t)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 4 * ν * t := Real.sq_sqrt (by positivity)
  have hdx : ∀ z : ℝ, deriv (fun y ↦ whithamDenom ν AStar cStar y t) z =
      -(K / (Real.sqrt Real.pi * s)) * Real.exp (-((z - cStar) ^ 2) / (4 * ν * t)) := fun z ↦
    (hasDerivAt_whithamDenom_x hν AStar cStar z ht).deriv
  have hdxx : deriv (deriv (fun y ↦ whithamDenom ν AStar cStar y t)) x =
      (K / (Real.sqrt Real.pi * s)) * ((x - cStar) / (2 * ν * t)) *
        Real.exp (-((x - cStar) ^ 2) / (4 * ν * t)) := by
    rw [funext hdx]
    have hsq : HasDerivAt (fun z : ℝ ↦ (z - cStar) ^ 2) (2 * (x - cStar)) x :=
      (((hasDerivAt_id x).sub_const cStar).pow 2).congr_deriv (by simp)
    have hin : HasDerivAt (fun z : ℝ ↦ -((z - cStar) ^ 2) / (4 * ν * t))
        (-(2 * (x - cStar)) / (4 * ν * t)) x := (hsq.neg.div_const _).congr_deriv (by ring)
    exact ((hin.exp.const_mul (-(K / (Real.sqrt Real.pi * s)))).congr_deriv
      (by field_simp [hν.ne', ht.ne']; ring)).deriv
  have hdt : deriv (whithamDenom ν AStar cStar x) t =
      (K / (Real.sqrt Real.pi * s)) * ((x - cStar) / (2 * t)) *
        Real.exp (-((x - cStar) ^ 2) / (4 * ν * t)) := by
    have hinner : HasDerivAt (fun τ : ℝ ↦ 4 * ν * τ) (4 * ν) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * ν)
    have hsqrt : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (4 * ν * τ)) (2 * ν / s) t :=
      (hinner.sqrt (by positivity)).congr_deriv (by change (4 * ν) / (2 * s) = 2 * ν / s; ring)
    have harg : HasDerivAt (fun τ : ℝ ↦ (x - cStar) / Real.sqrt (4 * ν * τ))
        (-(x - cStar) / (2 * t * s)) t :=
      ((hasDerivAt_const t (x - cStar)).div hsqrt hs_pos.ne').congr_deriv (by
        calc (0 * s - (x - cStar) * (2 * ν / s)) / s ^ 2
          _ = -(x - cStar) * (2 * ν) / (s ^ 2 * s) := by ring
          _ = -(x - cStar) / (2 * t * s) := by
              rw [hs_sq]; field_simp [hs_pos.ne', hν.ne', ht.ne']; ring)
    have hfull : HasDerivAt (fun τ ↦ whithamDenom ν AStar cStar x τ)
        ((K / 2) * (-(2 / Real.sqrt Real.pi * Real.exp (-(((x - cStar) / s) ^ 2))) *
          (-(x - cStar) / (2 * t * s)))) t := by
      simpa [whithamDenom_apply, K, s] using
        (((TauCeti.Real.hasDerivAt_erfc ((x - cStar) / s)).comp t harg).const_mul
          (K / 2)).const_add 1
    rw [hfull.deriv, show -(((x - cStar) / s) ^ 2) = -((x - cStar) ^ 2) / (4 * ν * t) by
      rw [div_pow, hs_sq]; ring]; ring
  have hheat : deriv (whithamDenom ν AStar cStar x) t =
      ν * deriv (deriv (fun y ↦ whithamDenom ν AStar cStar y t)) x := by
    rw [hdt, hdxx]; field_simp [hν.ne', ht.ne']
  have hch : whithamBurgersSol ν AStar cStar x t =
      -2 * ν * deriv (fun y ↦ whithamDenom ν AStar cStar y t) x /
        whithamDenom ν AStar cStar x t := by
    rw [whithamBurgersSol_apply, hdx x]
    have h4 : Real.sqrt Real.pi * s = 2 * Real.sqrt (Real.pi * ν * t) := by
      calc Real.sqrt Real.pi * Real.sqrt (4 * ν * t)
        _ = Real.sqrt (Real.pi * (4 * ν * t)) := (Real.sqrt_mul Real.pi_pos.le _).symm
        _ = Real.sqrt (2 ^ 2 * (Real.pi * ν * t)) := by congr 1; ring
        _ = 2 * Real.sqrt (Real.pi * ν * t) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hrt' : Real.sqrt (ν / (Real.pi * t)) = ν / Real.sqrt (Real.pi * ν * t) := by
      calc Real.sqrt (ν / (Real.pi * t))
        _ = Real.sqrt (ν ^ 2 / (Real.pi * ν * t)) := by
          congr 1; field_simp [hν.ne', Real.pi_pos.ne', ht.ne']
        _ = Real.sqrt (ν ^ 2) / Real.sqrt (Real.pi * ν * t) := Real.sqrt_div (sq_nonneg _) _
        _ = ν / Real.sqrt (Real.pi * ν * t) := by rw [Real.sqrt_sq hν.le]
    have hrt : Real.sqrt (ν / (Real.pi * t)) = 2 * ν / (Real.sqrt Real.pi * s) := by
      rw [h4, hrt']; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < Real.pi * ν * t)).ne']
    rw [hrt]; simp only [K]; ring
  exact ⟨hheat, hch⟩

/-- Whitham's analytical solution `whithamBurgersSol ν AStar cStar` satisfies the 1D viscous Burgers
PDE on `Set.univ × Set.Ioi 0` for every `0 < ν`. -/
theorem whithamBurgersSol_solves_burgers {ν : ℝ} (hν : 0 < ν) (AStar cStar : ℝ) :
    IsEvolutionPDESolution1D (burgersOp ν) (whithamBurgersSol ν AStar cStar)
      Set.univ (Set.Ioi 0) := by
  rw [isEvolutionPDESolution1D_iff]
  intro x _ t ht
  set U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi 0
  have hφ_smooth : ContDiffOn ℝ 3 (Function.uncurry (whithamDenom ν AStar cStar)) U := by
    have h4 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ 4 * ν * p.2) U :=
      (contDiff_const.mul contDiff_snd).contDiffOn
    have hsqrt : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ Real.sqrt (4 * ν * p.2)) U :=
      ContDiffOn.sqrt h4 fun p hp ↦ (by have : 0 < p.2 := hp.2; positivity : (4 * ν * p.2) ≠ 0)
    have harg : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ (p.1 - cStar) / Real.sqrt (4 * ν * p.2)) U :=
      (contDiff_fst.sub contDiff_const).contDiffOn.div hsqrt fun p hp ↦
        (Real.sqrt_pos.mpr (by have : 0 < p.2 := hp.2; positivity)).ne'
    exact contDiffOn_const.add (contDiffOn_const.mul
      ((contDiff_erfc.of_le (by norm_num)).comp_contDiffOn harg))
  have hch_t := coleHopf_solves_burgers ν (x₀ := x) (t₀ := t) (isOpen_univ.prod isOpen_Ioi)
    ⟨trivial, ht⟩ hφ_smooth (fun p _ ↦ (whithamDenom_pos ν AStar cStar p.1 p.2).ne')
    (fun p hp ↦ (whithamDenom_solves_heat hν AStar cStar p.1 hp.2).1)
  have heq_spatial : (fun z ↦ whithamBurgersSol ν AStar cStar z t) =
      fun z ↦ -2 * ν * deriv (fun y ↦ whithamDenom ν AStar cStar y t) z /
        whithamDenom ν AStar cStar z t :=
    funext fun z ↦ (whithamDenom_solves_heat hν AStar cStar z ht).2
  have heq_time : whithamBurgersSol ν AStar cStar x =ᶠ[nhds t]
      fun s ↦ -2 * ν * deriv (fun y ↦ whithamDenom ν AStar cStar y s) x /
        whithamDenom ν AStar cStar x s := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (whithamDenom_solves_heat hν AStar cStar x hs).2
  rw [heq_time.deriv_eq, heq_spatial]
  exact hch_t

/-- Global spatial integrability of Whitham's solution `x ↦ whithamBurgersSol ν AStar cStar x t`
for `0 < ν` and `0 < t`. -/
theorem integrable_whithamBurgersSol {ν : ℝ} (hν : 0 < ν) (AStar cStar : ℝ)
    {t : ℝ} (ht : 0 < t) :
    MeasureTheory.Integrable (fun x ↦ whithamBurgersSol ν AStar cStar x t) := by
  set m := min 1 (Real.exp (AStar / (2 * ν)))
  have hm_pos : 0 < m := lt_min zero_lt_one (Real.exp_pos _)
  set C := Real.sqrt (ν / (Real.pi * t)) * |Real.exp (AStar / (2 * ν)) - 1| / m
  have hgauss : MeasureTheory.Integrable
      (fun x ↦ C * Real.exp (-((x - cStar) ^ 2) / (4 * ν * t))) := by
    have h0 := integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity : 0 < 4 * ν * t))
    have h1 : MeasureTheory.Integrable
        (fun x : ℝ ↦ Real.exp (-((x - cStar) ^ 2) / (4 * ν * t))) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h0.comp_sub_right cStar
    exact h1.const_mul C
  have hcont : Continuous (fun x ↦ whithamBurgersSol ν AStar cStar x t) :=
    continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).neg.div_const _))).div
      (continuous_const.add (continuous_const.mul (TauCeti.Real.continuous_erfc.comp
        ((continuous_id.sub continuous_const).div_const _))))
      fun x ↦ (whithamDenom_pos ν AStar cStar x t).ne')
  refine hgauss.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, whithamBurgersSol_apply]
  have hden_lb := whithamDenom_lower_bound ν AStar cStar x t
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (Real.exp_pos _), abs_of_pos (lt_of_lt_of_le hm_pos hden_lb)]
  calc Real.sqrt (ν / (Real.pi * t)) *
        (|Real.exp (AStar / (2 * ν)) - 1| * Real.exp (-((x - cStar) ^ 2) / (4 * ν * t)) /
          whithamDenom ν AStar cStar x t)
    _ ≤ Real.sqrt (ν / (Real.pi * t)) *
          (|Real.exp (AStar / (2 * ν)) - 1| * Real.exp (-((x - cStar) ^ 2) / (4 * ν * t)) / m) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hm_pos hden_lb) (Real.sqrt_nonneg _)
    _ = C * Real.exp (-((x - cStar) ^ 2) / (4 * ν * t)) := by simp only [C]; ring

/-- Total spatial mass conservation of Whitham's solution:
`∫ x : ℝ, whithamBurgersSol ν AStar cStar x t = AStar` for all `0 < ν` and `0 < t`. -/
theorem integral_whithamBurgersSol {ν : ℝ} (hν : 0 < ν) (AStar cStar : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, whithamBurgersSol ν AStar cStar x t) = AStar := by
  set F : ℝ → ℝ := fun x ↦ -2 * ν * Real.log (whithamDenom ν AStar cStar x t)
  have hderiv : ∀ x : ℝ, HasDerivAt F (whithamBurgersSol ν AStar cStar x t) x := fun x ↦ by
    have hden_x := hasDerivAt_whithamDenom_x hν AStar cStar x ht
    have hlog := hden_x.log (whithamDenom_pos ν AStar cStar x t).ne'
    have hF : HasDerivAt F (-2 * ν * deriv (fun z ↦ whithamDenom ν AStar cStar z t) x /
        whithamDenom ν AStar cStar x t) x :=
      (hlog.const_mul (-2 * ν)).congr_deriv (by rw [hden_x.deriv]; ring)
    rwa [← (whithamDenom_solves_heat hν AStar cStar x ht).2] at hF
  have hs_pos : 0 < Real.sqrt (4 * ν * t) := Real.sqrt_pos.mpr (by positivity)
  have harg_top : Filter.Tendsto (fun x : ℝ ↦ (x - cStar) / Real.sqrt (4 * ν * t))
      Filter.atTop Filter.atTop := Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨b * Real.sqrt (4 * ν * t) + cStar, fun x hx ↦ (le_div_iff₀ hs_pos).mpr (by linarith)⟩
  have harg_bot : Filter.Tendsto (fun x : ℝ ↦ (x - cStar) / Real.sqrt (4 * ν * t))
      Filter.atBot Filter.atBot := Filter.tendsto_atBot_atBot.mpr fun b ↦
    ⟨b * Real.sqrt (4 * ν * t) + cStar, fun x hx ↦ (div_le_iff₀ hs_pos).mpr (by linarith)⟩
  have hden_top : Filter.Tendsto (fun x ↦ whithamDenom ν AStar cStar x t)
      Filter.atTop (nhds 1) := by
    simpa [whithamDenom_apply] using ((TauCeti.Real.tendsto_erfc_atTop.comp harg_top).const_mul
      ((Real.exp (AStar / (2 * ν)) - 1) / 2)).const_add 1
  have hden_bot : Filter.Tendsto (fun x ↦ whithamDenom ν AStar cStar x t)
      Filter.atBot (nhds (Real.exp (AStar / (2 * ν)))) := by
    simpa [whithamDenom_apply,
      show 1 + (Real.exp (AStar / (2 * ν)) - 1) / 2 * 2 = Real.exp (AStar / (2 * ν)) by ring]
      using ((TauCeti.Real.tendsto_erfc_atBot.comp harg_bot).const_mul
        ((Real.exp (AStar / (2 * ν)) - 1) / 2)).const_add 1
  have hF_top : Filter.Tendsto F Filter.atTop (nhds 0) := by
    simpa [F] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hden_top).const_mul (-2 * ν)
  have hF_bot : Filter.Tendsto F Filter.atBot (nhds (-AStar)) := by
    have hmul := ((Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hden_bot).const_mul
      (-2 * ν)
    rw [Real.log_exp] at hmul
    rwa [show -2 * ν * (AStar / (2 * ν)) = -AStar by field_simp [hν.ne']] at hmul
  linarith [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (integrable_whithamBurgersSol hν AStar cStar ht) hF_bot hF_top]

/-- Stationary rescaled Whitham profile `w(y)` in the dynamically rescaled Burgers frame. -/
noncomputable def whithamRescaledProfile (ν AStar y : ℝ) : ℝ :=
  Real.sqrt (2 * ν / Real.pi) *
    (((Real.exp (AStar / (2 * ν)) - 1) * Real.exp (-(y ^ 2) / (2 * ν))) /
      (1 + ((Real.exp (AStar / (2 * ν)) - 1) / 2) * TauCeti.Real.erfc (y / Real.sqrt (2 * ν))))

lemma whithamRescaledProfile_def (ν AStar y : ℝ) : whithamRescaledProfile ν AStar y =
    Real.sqrt (2 * ν / Real.pi) *
      (((Real.exp (AStar / (2 * ν)) - 1) * Real.exp (-(y ^ 2) / (2 * ν))) /
        (1 + ((Real.exp (AStar / (2 * ν)) - 1) / 2) *
          TauCeti.Real.erfc (y / Real.sqrt (2 * ν)))) := by rfl

@[simp, grind =] lemma whithamRescaledProfile_apply (ν AStar y : ℝ) :
    whithamRescaledProfile ν AStar y = Real.sqrt (2 * ν / Real.pi) *
      (((Real.exp (AStar / (2 * ν)) - 1) * Real.exp (-(y ^ 2) / (2 * ν))) /
        (1 + ((Real.exp (AStar / (2 * ν)) - 1) / 2) *
          TauCeti.Real.erfc (y / Real.sqrt (2 * ν)))) := by rfl

private lemma whithamRescaledProfile_eq_half (ν AStar y : ℝ) :
    whithamRescaledProfile ν AStar y = whithamBurgersSol ν AStar 0 y (1 / 2) := by
  rw [whithamRescaledProfile_apply, whithamBurgersSol_apply, whithamDenom_apply]
  simp only [sub_zero, show ν / (Real.pi * (1 / 2)) = 2 * ν / Real.pi by ring,
    show 4 * ν * (1 / 2 : ℝ) = 2 * ν by ring]

/-- Dynamic Burgers ansatz `A(τ) = exp τ`, `c(τ) = cStar`, `τ(t) = (1 / 2) log (2 t)` applied to
`whithamRescaledProfile ν AStar` recovers `whithamBurgersSol ν AStar cStar` for `0 < ν, 0 < t`. -/
theorem whithamRescaledProfile_dynamicAnsatz_eq {ν : ℝ} (hν : 0 < ν) (AStar cStar x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    let A : ℝ → ℝ := Real.exp
    let c : ℝ → ℝ := fun _ ↦ cStar
    let τ : ℝ → ℝ := fun s ↦ (1 / 2) * Real.log (2 * s)
    dynamicAnsatz A (fun s ↦ 1 / A s) c τ (fun y _ ↦ whithamRescaledProfile ν AStar y) x t =
      whithamBurgersSol ν AStar cStar x t := by
  intro A c τ
  have h2t : 0 < 2 * t := by positivity
  have hA_eq : A (τ t) = Real.sqrt (2 * t) := by
    simp only [A, τ]; rw [mul_comm, ← Real.rpow_def_of_pos h2t, Real.sqrt_eq_rpow]
  have hs_sq : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt h2t.le
  simp only [dynamicAnsatz_apply, rescaledCoord_apply, whithamRescaledProfile_apply,
    whithamBurgersSol_apply, whithamDenom_apply, hA_eq]
  set y := (x - cStar) / Real.sqrt (2 * t)
  have hpref : 1 / Real.sqrt (2 * t) * Real.sqrt (2 * ν / Real.pi) =
      Real.sqrt (ν / (Real.pi * t)) := by
    calc 1 / Real.sqrt (2 * t) * Real.sqrt (2 * ν / Real.pi)
      _ = Real.sqrt (2 * ν / Real.pi) / Real.sqrt (2 * t) := by ring
      _ = Real.sqrt ((2 * ν / Real.pi) / (2 * t)) := (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt (ν / (Real.pi * t)) := by congr 1; field_simp [ht.ne', Real.pi_pos.ne']
  have hexp : -(y ^ 2) / (2 * ν) = -((x - cStar) ^ 2) / (4 * ν * t) := by
    simp only [y, div_pow, hs_sq]; ring
  have herfc_arg : y / Real.sqrt (2 * ν) = (x - cStar) / Real.sqrt (4 * ν * t) := by
    simp only [y, div_div]; rw [← Real.sqrt_mul h2t.le, show 2 * t * (2 * ν) = 4 * ν * t by ring]
  rw [← mul_assoc, hpref, hexp, herfc_arg]

/-- `whithamRescaledProfile ν AStar` satisfies the stationary (`∂_τ w = 0`) rescaled Burgers PDE
for all `0 < ν` and `y : ℝ`, and has total spatial mass `AStar`. -/
theorem whithamRescaledProfile_solves_stationary_burgersMN {ν : ℝ} (hν : 0 < ν) (AStar y : ℝ) :
    0 = burgersOp ν (whithamRescaledProfile ν AStar) y +
        1 * (whithamRescaledProfile ν AStar y + y * deriv (whithamRescaledProfile ν AStar) y) ∧
      MeasureTheory.Integrable (whithamRescaledProfile ν AStar) ∧
      (∫ z : ℝ, whithamRescaledProfile ν AStar z) = AStar := by
  have heq_half : whithamRescaledProfile ν AStar = fun z ↦ whithamBurgersSol ν AStar 0 z (1 / 2) :=
    funext (whithamRescaledProfile_eq_half ν AStar)
  have hint : MeasureTheory.Integrable (whithamRescaledProfile ν AStar) := by
    rw [heq_half]; exact integrable_whithamBurgersSol hν AStar 0 (by norm_num)
  have hmass : (∫ z : ℝ, whithamRescaledProfile ν AStar z) = AStar := by
    rw [heq_half]; exact integral_whithamBurgersSol hν AStar 0 (by norm_num)
  set A : ℝ → ℝ := Real.exp; set c : ℝ → ℝ := fun _ ↦ (0 : ℝ)
  set τ : ℝ → ℝ := fun s ↦ (1 / 2) * Real.log (2 * s)
  set w : ℝ → ℝ → ℝ := fun z _ ↦ whithamRescaledProfile ν AStar z
  have ht0 : τ (1 / 2) = 0 := by norm_num [τ]
  have hA_pos : 0 < A (τ (1 / 2)) := by rw [ht0]; exact Real.exp_pos 0
  have hDiffτ : HasDerivAt τ 1 (1 / 2) := by
    have hm : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul 2
    exact ((hm.log (by norm_num)).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num)
  have hτ_rate : deriv τ (1 / 2) = (A (τ (1 / 2))) ^ (-2 : ℝ) := by
    rw [hDiffτ.deriv, ht0, show A 0 = 1 from Real.exp_zero, Real.one_rpow]
  have hw_smooth : ContDiff ℝ ∞ (Function.uncurry w) := by
    have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        1 + ((Real.exp (AStar / (2 * ν)) - 1) / 2) *
          TauCeti.Real.erfc (p.1 / Real.sqrt (2 * ν))) :=
      contDiff_const.add (contDiff_const.mul (contDiff_erfc.comp (contDiff_fst.div_const _)))
    have hnum : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        (Real.exp (AStar / (2 * ν)) - 1) * Real.exp (-(p.1 ^ 2) / (2 * ν))) :=
      contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_fst.pow 2).neg.div_const _))
    have hne : ∀ p : ℝ × ℝ, 1 + ((Real.exp (AStar / (2 * ν)) - 1) / 2) *
        TauCeti.Real.erfc (p.1 / Real.sqrt (2 * ν)) ≠ 0 := fun p ↦ by
      have hpos := whithamDenom_pos ν AStar 0 p.1 (1 / 2)
      rw [whithamDenom_apply, sub_zero, show 4 * ν * (1 / 2 : ℝ) = 2 * ν by ring] at hpos
      exact hpos.ne'
    exact contDiff_const.mul (hnum.div hden hne)
  have hDiffw : DifferentiableAt ℝ (Function.uncurry w)
      (rescaledCoord A c y (τ (1 / 2)), τ (1 / 2)) :=
    (hw_smooth.differentiable (by simp)).differentiableAt
  have hsol_pt : deriv (dynamicAnsatz A (fun s ↦ 1 / A s) c τ w y) (1 / 2) =
      burgersOp ν (fun z ↦ dynamicAnsatz A (fun s ↦ 1 / A s) c τ w z (1 / 2)) y := by
    have hev_t : dynamicAnsatz A (fun s ↦ 1 / A s) c τ w y =ᶠ[nhds (1 / 2)]
        whithamBurgersSol ν AStar 0 y := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      exact whithamRescaledProfile_dynamicAnsatz_eq hν AStar 0 y hs
    have heq_z : (fun z ↦ dynamicAnsatz A (fun s ↦ 1 / A s) c τ w z (1 / 2)) =
        fun z ↦ whithamBurgersSol ν AStar 0 z (1 / 2) :=
      funext fun z ↦ whithamRescaledProfile_dynamicAnsatz_eq hν AStar 0 z (by norm_num)
    rw [hev_t.deriv_eq, heq_z]
    have hsol := whithamBurgersSol_solves_burgers hν AStar 0
    rw [isEvolutionPDESolution1D_iff] at hsol
    exact hsol y trivial (1 / 2) (by norm_num)
  have hred := (burgers_rescaled_iff ν hA_pos Real.differentiableAt_exp (differentiableAt_const 0)
    hDiffτ.differentiableAt hDiffw hτ_rate).mp hsol_pt
  have hy_coord : rescaledCoord A c y (τ (1 / 2)) = y := by
    rw [rescaledCoord_apply, ht0]; simp [A, c]
  have hlogA : logRate A (τ (1 / 2)) = 1 := by
    have h : A = fun s ↦ 1 * Real.exp (1 * s) := by ext s; simp [A]
    rw [h]; exact logRate_exp_mul one_ne_zero 1 (τ (1 / 2))
  rw [hy_coord, hlogA, deriv_const, deriv_const] at hred
  simp only [zero_div, zero_mul, add_zero, w] at hred
  exact ⟨hred, hint, hmass⟩

/-- Joint intended-domain non-vacuity connecting Sections 2, 3, 4, and 5.4: for any viscosity
`0 < ν` and mass `AStar`, Whitham's stationary rescaled profile `whithamRescaledProfile ν AStar`
with `p(τ) = (1, 0)` achieves zero `daeTotalLoss` and global optimality (`IsMinOn`) on arbitrary
collocation grids while preserving total spatial mass `AStar`. -/
theorem whithamRescaledProfile_daeTotalLoss_eq_zero {ν : ℝ} (hν : 0 < ν) (AStar : ℝ)
    {wPde wAlg wBc wIc : ℝ} (hwPde : 0 < wPde) (hwAlg : 0 < wAlg) (hwBc : 0 < wBc)
    (hwIc : 0 < wIc) (yGrid bcGrid τGrid : Finset ℝ) (yMin yMax : ℝ) :
    let T : ℝ → ℝ := whithamRescaledProfile ν AStar
    let w : ℝ → ℝ → ℝ := fun y _ ↦ T y
    let p : ℝ → (Fin 2 → ℝ) := fun _ j ↦ if j = 0 then 1 else 0
    let Lop : (ℝ → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ := fun f q y ↦
      burgersOp ν f y + q 0 * (f y + y * deriv f y) + q 1 * deriv f y
    let alg : Fin 2 → (ℝ → ℝ) → (Fin 2 → ℝ) → ℝ := fun j f _ ↦
      if j = 0 then ∫ y in yMin..yMax, (f y - T y) * (T y + y * deriv T y)
      else ∫ y in yMin..yMax, (f y - T y) * deriv T y
    let Bop : (ℝ → ℝ) → ℝ → ℝ := fun f y ↦ deriv f y
    let g : ℝ → ℝ → ℝ := fun y _ ↦ deriv T y
    daeTotalLoss wPde wAlg wBc wIc yGrid bcGrid τGrid Lop alg Bop g 0 T w p = 0 ∧
      IsMinOn (fun q : (ℝ → ℝ → ℝ) × (ℝ → Fin 2 → ℝ) ↦
        daeTotalLoss wPde wAlg wBc wIc yGrid bcGrid τGrid Lop alg Bop g 0 T q.1 q.2)
        Set.univ (w, p) ∧
      massConstraint AStar T = 0 := by
  intro T w p Lop alg Bop g
  have hPde : ∀ y ∈ yGrid, ∀ τ ∈ τGrid, deriv (w y) τ = Lop (fun z ↦ w z τ) (p τ) y := by
    intro y _ τ _
    have h0 : p τ 0 = 1 := rfl; have h1 : p τ 1 = 0 := rfl
    dsimp only [w, Lop, T]; rw [deriv_const, h0, h1, zero_mul, add_zero]
    exact (whithamRescaledProfile_solves_stationary_burgersMN hν AStar y).1
  have hAlg : ∀ (j : Fin 2), ∀ τ ∈ τGrid, alg j (fun z ↦ w z τ) (p τ) = 0 := fun j _ _ ↦ by
    fin_cases j <;> simp [alg, w]
  have hBc : ∀ y ∈ bcGrid, ∀ τ ∈ τGrid, Bop (fun z ↦ w z τ) y = g y τ := fun _ _ _ _ ↦ by
    simp [Bop, g, w]
  have hIc : ∀ y ∈ yGrid, w y 0 = T y := fun _ _ ↦ rfl
  exact ⟨(daeTotalLoss_eq_zero_iff hwPde hwAlg hwBc hwIc yGrid bcGrid τGrid
      Lop alg Bop g 0 T w p).mpr ⟨hPde, hAlg, hBc, hIc⟩,
    isMinOn_daeTotalLoss_of_exact hwPde.le hwAlg.le hwBc.le hwIc.le
      yGrid bcGrid τGrid Lop alg Bop g 0 T hPde hAlg hBc hIc,
    (massConstraint_eq_zero_iff AStar T).mpr
      (whithamRescaledProfile_solves_stationary_burgersMN hν AStar 0).2.2⟩

/-- Explicit specialization at the Section 5.4 viscosity `ν = 0.025 = 1 / 40` and `AStar = 1`. -/
theorem whithamRescaledProfile_section54_benchmark_nonvacuous (yGrid bcGrid τGrid : Finset ℝ) :
    let ν : ℝ := 1 / 40
    let AStar : ℝ := 1
    let T : ℝ → ℝ := whithamRescaledProfile ν AStar
    let w : ℝ → ℝ → ℝ := fun y _ ↦ T y
    let p : ℝ → (Fin 2 → ℝ) := fun _ j ↦ if j = 0 then 1 else 0
    let Lop : (ℝ → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ := fun f q y ↦
      burgersOp ν f y + q 0 * (f y + y * deriv f y) + q 1 * deriv f y
    let alg : Fin 2 → (ℝ → ℝ) → (Fin 2 → ℝ) → ℝ := fun j f _ ↦
      if j = 0 then ∫ y in (-6 : ℝ)..6, (f y - T y) * (T y + y * deriv T y)
      else ∫ y in (-6 : ℝ)..6, (f y - T y) * deriv T y
    let Bop : (ℝ → ℝ) → ℝ → ℝ := fun f y ↦ deriv f y
    let g : ℝ → ℝ → ℝ := fun y _ ↦ deriv T y
    daeTotalLoss 1 1 1 1 yGrid bcGrid τGrid Lop alg Bop g 0 T w p = 0 ∧
      massConstraint AStar T = 0 ∧
      IsEvolutionPDESolution1D (burgersOp ν) (whithamBurgersSol ν AStar (-18715 / 10000))
        Set.univ (Set.Ioi 0) :=
  have h := whithamRescaledProfile_daeTotalLoss_eq_zero (by norm_num : (0 : ℝ) < 1 / 40) 1
    one_pos one_pos one_pos one_pos yGrid bcGrid τGrid (-6) 6
  ⟨h.1, h.2.2, whithamBurgersSol_solves_burgers (by norm_num : (0 : ℝ) < 1 / 40) 1 (-18715 / 10000)⟩

end ViscousBurgers

end Papers.arxiv_2509_15963
