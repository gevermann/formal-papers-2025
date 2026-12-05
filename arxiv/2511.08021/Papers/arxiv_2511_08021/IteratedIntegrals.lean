module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laurent Mertz, "A control
   variate method based on polynomial approximation of Brownian path", arXiv:2511.08021,
   https://arxiv.org/abs/2511.08021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Stratonovich Drift, Parabolic Driver Integrals, and Taylor Estimates

Foundation module for Section 4.1 (`eq:basic_sde_strato`) and Appendix C (`app:solvesde`,
`lem:rk`) of Garnier and Mertz (`arXiv:2511.08021v1`), defining the multivariate Stratonovich drift,
iterated parabolic driver integrals $I_1, \dots, I_5$, the four-stage Runge--Kutta-type solver
`rkParabolaApprox`, and baseline Taylor and ODE displacement estimates.

## Main declarations

- `stratonovichDrift`, `stratonovichDrift_apply`, `stratonovichDrift_const`
- `rkI1`, `rkI2`, `rkI3`, `rkI4`, `rkI5`, `rkI2_eq`, `rkI3_eq`, `rkI5_eq`
- `parabDrive`, `continuous_parabDrive`, `rkI1_parabDrive`, `rkI3_parabDrive`, `rkI4_parabDrive`
- `rkParabolaApprox`, `rkParabolaApprox_const`
- `rkOp2`, `rkNormTaylorOneLe`, `rkNormTaylorTwoLe`, `rkSolDisplacementBound`, `rkMulSqrtEqRpow`

## Source correspondence

- Section 4.1 (`eq:basic_sde_strato`, lines 930--989): `stratonovichDrift`,
  `stratonovichDrift_apply`, `stratonovichDrift_const`, `parabDrive`.
- Appendix C (`app:solvesde`, `lem:rk`, `eq:lemrk`, lines 2050--2161): `rkI1`--`rkI5`,
  `rkI2_eq`, `rkI3_eq`, `rkI5_eq`, `rkParabolaApprox`, `rkParabolaApprox_const`.

## Formalization Notes

None in this foundational module (see `RungeKuttaSolver.lean` for Section 4.1 and Appendix C
errata).
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology BigOperators

namespace Papers.arxiv_2511_08021

section StratonovichDrift

/-- Stratonovich drift `b̃(x) = b(x) - (1 / 2) σ'(x) σ(x)` from Section 4.1 (`eq:basic_sde_strato`).
-/
noncomputable def stratonovichDrift {d : ℕ}
    (b σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  b x - (1 / 2 : ℝ) • (fderiv ℝ σ x) (σ x)

/-- Definitional expansion of `stratonovichDrift`. -/
theorem stratonovichDrift_def {d : ℕ}
    (b σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    stratonovichDrift b σ x = b x - (1 / 2 : ℝ) • (fderiv ℝ σ x) (σ x) := rfl

/-- Componentwise expansion of `stratonovichDrift` in standard coordinates when `σ` is
differentiable at `x`. -/
theorem stratonovichDrift_apply {d : ℕ}
    {b σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hσ : DifferentiableAt ℝ σ x) (i : Fin d) :
    stratonovichDrift b σ x i =
      b x i - (1 / 2 : ℝ) *
        ∑ j : Fin d, (fderiv ℝ (fun y ↦ σ y i) x (EuclideanSpace.single j 1)) * (σ x j) := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcoord : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ σ y i) x (EuclideanSpace.single j 1) =
        fderiv ℝ σ x (EuclideanSpace.single j 1) i := by
    intro j
    have hcomp : HasFDerivAt (fun y ↦ proj (σ y)) (proj.comp (fderiv ℝ σ x)) x :=
      proj.hasFDerivAt.comp x hσ.hasFDerivAt
    have hf : fderiv ℝ (fun y ↦ σ y i) x = proj.comp (fderiv ℝ σ x) := hcomp.fderiv
    simpa [proj] using
      congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) hf
  have hsum : σ x = ∑ j : Fin d, σ x j • (EuclideanSpace.single j (1 : ℝ)) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : fderiv ℝ σ x (σ x) =
      ∑ j : Fin d, σ x j • fderiv ℝ σ x (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => rw [hsum]
    simp [map_sum, map_smul]
  have hproj_sum : (fderiv ℝ σ x (σ x)) i =
      ∑ j : Fin d, σ x j * fderiv ℝ σ x (EuclideanSpace.single j (1 : ℝ)) i := by
    rw [hlin]
    change proj (∑ j : Fin d, σ x j • fderiv ℝ σ x (EuclideanSpace.single j (1 : ℝ))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [proj, smul_eq_mul]
  simp only [stratonovichDrift, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hproj_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcoord j]
  ring

@[simp]
theorem stratonovichDrift_const {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    stratonovichDrift b (fun _ ↦ c) = b := by
  ext x i
  simp [stratonovichDrift]

end StratonovichDrift

section IteratedIntegrals

/-- First parabolic driver integral `I₁(P) = ∫₀¹ P(u) du`. -/
noncomputable def rkI1 (P : ℝ → ℝ) : ℝ := ∫ u in (0 : ℝ)..1, P u

/-- Definitional expansion of `rkI1`. -/
theorem rkI1_def (P : ℝ → ℝ) : rkI1 P = ∫ u in (0 : ℝ)..1, P u := rfl

/-- Second parabolic driver integral `I₂(P) = ∫₀¹ (∫₀ᵘ P(u₁) du₁) P(u) du`. -/
noncomputable def rkI2 (P : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (∫ u1 in (0 : ℝ)..u, P u1) * P u

/-- Definitional expansion of `rkI2`. -/
theorem rkI2_def (P : ℝ → ℝ) :
    rkI2 P = ∫ u in (0 : ℝ)..1, (∫ u1 in (0 : ℝ)..u, P u1) * P u := rfl

/-- Third parabolic driver integral `I₃(P) = ∫₀¹ ∫₀ᵘ P(u₁) du₁ du`. -/
noncomputable def rkI3 (P : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ u1 in (0 : ℝ)..u, P u1

/-- Definitional expansion of `rkI3`. -/
theorem rkI3_def (P : ℝ → ℝ) : rkI3 P = ∫ u in (0 : ℝ)..1, ∫ u1 in (0 : ℝ)..u, P u1 := rfl

/-- Fourth parabolic driver integral `I₄(P) = ∫₀¹ u P(u) du`. -/
noncomputable def rkI4 (P : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u * P u

/-- Definitional expansion of `rkI4`. -/
theorem rkI4_def (P : ℝ → ℝ) : rkI4 P = ∫ u in (0 : ℝ)..1, u * P u := rfl

/-- Fifth parabolic driver integral `I₅(P) = ∫₀¹ (∫₀ᵘ (∫₀ᵘ¹ P(u₂) du₂) P(u₁) du₁) P(u) du`. -/
noncomputable def rkI5 (P : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) * P u

/-- Definitional expansion of `rkI5`. -/
theorem rkI5_def (P : ℝ → ℝ) :
    rkI5 P =
      ∫ u in (0 : ℝ)..1, (∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) * P u := rfl

/-- For any continuous `P`, `I₂(P) = I₁(P)² / 2`. -/
theorem rkI2_eq {P : ℝ → ℝ} (hP : Continuous P) :
    rkI2 P = (rkI1 P) ^ 2 / 2 := by
  let F : ℝ → ℝ := fun u ↦ ∫ u1 in (0 : ℝ)..u, P u1
  have hF_deriv : ∀ u, HasDerivAt F (P u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hP.intervalIntegrable 0 u)
      (hP.stronglyMeasurableAtFilter _ _) hP.continuousAt
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun u ↦ (hF_deriv u).continuousAt
  have hF2_deriv : ∀ u, HasDerivAt (fun x ↦ F x ^ 2 / 2) (F u * P u) u := by
    intro u
    have hpow := (hF_deriv u).pow 2
    convert hpow.div_const 2 using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hF2_deriv u) ((hF_cont.mul hP).intervalIntegrable 0 1)
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  simpa [rkI2, rkI1, F, hF0] using hftc

/-- For any continuous `P`, `I₃(P) = I₁(P) - I₄(P)`. -/
theorem rkI3_eq {P : ℝ → ℝ} (hP : Continuous P) :
    rkI3 P = rkI1 P - rkI4 P := by
  let F : ℝ → ℝ := fun u ↦ ∫ u1 in (0 : ℝ)..u, P u1
  have hF_deriv : ∀ u, HasDerivAt F (P u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hP.intervalIntegrable 0 u)
      (hP.stronglyMeasurableAtFilter _ _) hP.continuousAt
  have hid_deriv : ∀ u, HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := (0 : ℝ)) (b := 1)
    (u := fun x : ℝ ↦ x) (u' := fun _ ↦ 1) (v := F) (v' := P)
    (fun x _ ↦ (hid_deriv x).hasDerivWithinAt)
    (fun x _ ↦ (hF_deriv x).hasDerivWithinAt)
    (continuous_const.intervalIntegrable 0 1)
    (hP.intervalIntegrable 0 1)
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hibp' : rkI4 P = rkI1 P - rkI3 P := by
    simpa [rkI4, rkI1, rkI3, F, hF0] using hibp
  linarith

/-- For any continuous `P`, `I₅(P) = I₁(P)³ / 6`. -/
theorem rkI5_eq {P : ℝ → ℝ} (hP : Continuous P) :
    rkI5 P = (rkI1 P) ^ 3 / 6 := by
  let F : ℝ → ℝ := fun u ↦ ∫ u1 in (0 : ℝ)..u, P u1
  have hF_deriv : ∀ u, HasDerivAt F (P u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hP.intervalIntegrable 0 u)
      (hP.stronglyMeasurableAtFilter _ _) hP.continuousAt
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun u ↦ (hF_deriv u).continuousAt
  have hinner : ∀ u : ℝ, ∫ u1 in (0 : ℝ)..u, F u1 * P u1 = F u ^ 2 / 2 := by
    intro u
    have hF2_deriv : ∀ x, HasDerivAt (fun t ↦ F t ^ 2 / 2) (F x * P x) x := by
      intro x
      convert ((hF_deriv x).pow 2).div_const 2 using 1
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hF2_deriv x) ((hF_cont.mul hP).intervalIntegrable 0 u)
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    simpa [F, hF0] using hftc
  have hF3_deriv : ∀ u, HasDerivAt (fun x ↦ F x ^ 3 / 6) ((F u ^ 2 / 2) * P u) u := by
    intro u
    convert ((hF_deriv u).pow 3).div_const 6 using 1
    ring
  have hftc3 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hF3_deriv u) (((hF_cont.pow 2).div_const 2).mul hP |>.intervalIntegrable 0 1)
  have heq : rkI5 P = ∫ u in (0 : ℝ)..1, (F u ^ 2 / 2) * P u := by
    simp only [rkI5, F]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hinner u]
  rw [heq, hftc3]
  simp [rkI1, F]

/-- Affine parabolic driver `P(u) = A + B u` from Section 4.1. -/
def parabDrive (A B u : ℝ) : ℝ := A + B * u

/-- Pointwise evaluation of `parabDrive`. -/
@[simp]
theorem parabDrive_apply (A B u : ℝ) : parabDrive A B u = A + B * u := rfl

/-- Continuity of the affine parabolic driver `parabDrive A B`. -/
@[fun_prop]
theorem continuous_parabDrive (A B : ℝ) : Continuous (parabDrive A B) := by
  change Continuous fun u ↦ A + B * u
  fun_prop

@[simp]
theorem rkI1_parabDrive (A B : ℝ) :
    rkI1 (parabDrive A B) = A + B / 2 := by
  simp only [rkI1, parabDrive]
  have hderiv : ∀ u : ℝ, HasDerivAt (fun t ↦ A * t + B * t ^ 2 / 2) (A + B * u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ ↦ A * t) (A * 1) u := (hasDerivAt_id u).const_mul A
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      convert hasDerivAt_pow 2 u using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ B * t ^ 2 / 2) (B * (2 * u) / 2) u :=
      (hsq.const_mul B).div_const 2
    convert h1.add h2 using 1
    ring
  have hcont : Continuous fun u : ℝ ↦ A + B * u := by fun_prop
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hderiv u) (hcont.intervalIntegrable 0 1)

@[simp]
theorem rkI4_parabDrive (A B : ℝ) :
    rkI4 (parabDrive A B) = A / 2 + B / 3 := by
  simp only [rkI4, parabDrive]
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun t ↦ A * t ^ 2 / 2 + B * t ^ 3 / 3) (u * (A + B * u)) u := by
    intro u
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      convert hasDerivAt_pow 2 u using 1
      ring
    have h1 : HasDerivAt (fun t : ℝ ↦ A * t ^ 2 / 2) (A * (2 * u) / 2) u :=
      (hsq.const_mul A).div_const 2
    have hcb : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * u ^ 2) u := by
      simpa using hasDerivAt_pow 3 u
    have h2 : HasDerivAt (fun t : ℝ ↦ B * t ^ 3 / 3) (B * (3 * u ^ 2) / 3) u :=
      (hcb.const_mul B).div_const 3
    convert h1.add h2 using 1
    ring
  have hcont : Continuous fun u : ℝ ↦ u * (A + B * u) := by fun_prop
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hderiv u) (hcont.intervalIntegrable 0 1)

@[simp]
theorem rkI3_parabDrive (A B : ℝ) :
    rkI3 (parabDrive A B) = A / 2 + B / 6 := by
  rw [rkI3_eq (continuous_parabDrive A B), rkI1_parabDrive, rkI4_parabDrive]
  ring

end IteratedIntegrals

section RKSolver

/-- Four-stage Runge-Kutta-type solver `z_h` (`eq:lemrk`, Appendix C). -/
noncomputable def rkParabolaApprox {p : ℕ}
    (b σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (z₀ : EuclideanSpace ℝ (Fin p)) (P : ℝ → ℝ) (h : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  let S₀ := σ z₀
  let B₁ := b (z₀ + (Real.sqrt h * rkI3 P) • S₀)
  let S₁ := σ (z₀ + (Real.sqrt h * rkI1 P) • S₀)
  let S₂ := σ (z₀ + (h * rkI2 P) • S₀ + (h * Real.sqrt h * rkI4 P) • B₁)
  let S₃ := σ (z₀ + (Real.sqrt h * rkI1 P) • S₀ + (Real.sqrt h * rkI1 P) • S₁)
  z₀ + h • B₁ + S₂ - (1 - Real.sqrt h * rkI1 P) • S₀ +
    (Real.sqrt h * rkI1 P / 6) • (S₃ - (2 : ℝ) • S₁ + S₀)

/-- Definitional expansion of `rkParabolaApprox`. -/
theorem rkParabolaApprox_def {p : ℕ}
    (b σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (z₀ : EuclideanSpace ℝ (Fin p)) (P : ℝ → ℝ) (h : ℝ) :
    rkParabolaApprox b σ z₀ P h =
      let S₀ := σ z₀
      let B₁ := b (z₀ + (Real.sqrt h * rkI3 P) • S₀)
      let S₁ := σ (z₀ + (Real.sqrt h * rkI1 P) • S₀)
      let S₂ := σ (z₀ + (h * rkI2 P) • S₀ + (h * Real.sqrt h * rkI4 P) • B₁)
      let S₃ := σ (z₀ + (Real.sqrt h * rkI1 P) • S₀ + (Real.sqrt h * rkI1 P) • S₁)
      z₀ + h • B₁ + S₂ - (1 - Real.sqrt h * rkI1 P) • S₀ +
        (Real.sqrt h * rkI1 P / 6) • (S₃ - (2 : ℝ) • S₁ + S₀) := rfl

/-- Constant-volatility reduction of `rkParabolaApprox` (Appendix C, line 2090). -/
theorem rkParabolaApprox_const {p : ℕ}
    (b : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (s z₀ : EuclideanSpace ℝ (Fin p)) (P : ℝ → ℝ) (h : ℝ) :
    rkParabolaApprox b (fun _ ↦ s) z₀ P h =
      z₀ + h • b (z₀ + (Real.sqrt h * rkI3 P) • s) + (Real.sqrt h * rkI1 P) • s := by
  simp only [rkParabolaApprox]
  have h1 : s - (2 : ℝ) • s + s = 0 := by
    rw [two_smul]
    abel
  rw [h1, smul_zero, add_zero]
  rw [sub_smul, one_smul]
  abel

end RKSolver

section TaylorAndBounds

/-- First-order Taylor remainder bound for a `C²` map with bounded second Fréchet derivative. -/
theorem rkNormTaylorOneLe {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {M : ℝ} (hM : 0 ≤ M)
    (hf : ContDiff ℝ 2 f) (hf'' : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x v : E) :
    ‖f (x + v) - f x - fderiv ℝ f x v‖ ≤ M * ‖v‖ ^ 2 := by
  let g : ℝ → F := fun t ↦ f (x + t • v)
  have hcont : Continuous fun t : ℝ ↦ (fderiv ℝ f (x + t • v) - fderiv ℝ f x) v := by
    have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by decide)
    have hline : Continuous fun t : ℝ ↦ x + t • v := by fun_prop
    exact ((hfd.comp hline).sub continuous_const).clm_apply continuous_const
  have hg : ∀ t : ℝ, HasDerivAt g (fderiv ℝ f (x + t • v) v) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      have hsm : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t :=
        (hasDerivAt_id t).smul_const v
      simpa using hsm.const_add x
    have hf_at : HasFDerivAt f (fderiv ℝ f (x + t • v)) (x + t • v) :=
      (hf.differentiable (by decide) _).hasFDerivAt
    exact hf_at.comp_hasDerivAt t hline
  have hsub : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ g s - s • fderiv ℝ f x v)
      (fderiv ℝ f (x + t • v) v - fderiv ℝ f x v) t := by
    intro t
    exact (hg t).sub (by simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f x v))
  have hftc : (g 1 - (1 : ℝ) • fderiv ℝ f x v) - (g 0 - (0 : ℝ) • fderiv ℝ f x v) =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ f (x + t • v) - fderiv ℝ f x) v := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hsub t)
      (hcont.intervalIntegrable 0 1)
  have hrem : f (x + v) - f x - fderiv ℝ f x v =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ f (x + t • v) - fderiv ℝ f x) v := by
    have h1 : g 1 = f (x + v) := by simp [g]
    have h0 : g 0 = f x := by simp [g]
    have hlhs : (g 1 - (1 : ℝ) • fderiv ℝ f x v) - (g 0 - (0 : ℝ) • fderiv ℝ f x v) =
        f (x + v) - f x - fderiv ℝ f x v := by
      rw [h1, h0, one_smul, zero_smul, sub_zero]
      abel
    rw [← hlhs, hftc]
  have hdiff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hlip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ f (x + t • v) - fderiv ℝ f x) v‖ ≤ M * ‖v‖ ^ 2 := by
    intro t ht
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hdiff y)
      (fun y _ ↦ hf'' y) (mem_univ x) (mem_univ (x + t • v))
    have hsubv : x + t • v - x = t • v := by abel
    rw [hsubv, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmv
    calc ‖fderiv ℝ f (x + t • v) - fderiv ℝ f x‖ * ‖v‖
        ≤ (M * (t * ‖v‖)) * ‖v‖ := by gcongr
      _ ≤ (M * (1 * ‖v‖)) * ‖v‖ := by gcongr; exact ht.2
      _ = M * ‖v‖ ^ 2 := by ring
  rw [hrem]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M * ‖v‖ ^ 2) fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact hlip t ⟨ht.1.le, ht.2⟩
  simpa using hint

/-- Second-order Taylor remainder bound for a `C³` map with bounded third Fréchet derivative. -/
theorem rkNormTaylorTwoLe {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {M : ℝ} (hM : 0 ≤ M)
    (hf : ContDiff ℝ 3 f)
    (hf''' : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ M) (x v : E) :
    ‖f (x + v) - f x - fderiv ℝ f x v - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x v v‖ ≤
      (M / 2) * ‖v‖ ^ 3 := by
  let f₁ : E → E →L[ℝ] F := fderiv ℝ f
  let f₂ : E → E →L[ℝ] E →L[ℝ] F := fderiv ℝ f₁
  have hf1_cont : ContDiff ℝ 2 f₁ := hf.fderiv_right (m := 2) (by decide)
  have hf2_cont : ContDiff ℝ 1 f₂ := hf1_cont.fderiv_right (m := 1) (by decide)
  have hf1_diff : Differentiable ℝ f₁ := hf1_cont.differentiable (by decide)
  have hf2_diff : Differentiable ℝ f₂ := hf2_cont.differentiable (by decide)
  let Φ : ℝ → F := fun t ↦
    f (x + t • v) - t • f₁ x v - (t ^ 2 / 2) • f₂ x v v
  let Φ' : ℝ → F := fun t ↦
    f₁ (x + t • v) v - f₁ x v - t • f₂ x v v
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hf_at : HasFDerivAt f (f₁ (x + t • v)) (x + t • v) :=
      (hf.differentiable (by decide) _).hasFDerivAt
    have hcomp := hf_at.comp_hasDerivAt t hline
    have h1 : HasDerivAt (fun s : ℝ ↦ s • f₁ x v) ((1 : ℝ) • f₁ x v) t :=
      (hasDerivAt_id t).smul_const (f₁ x v)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1
        ring
      convert hpow.div_const 2 using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • f₂ x v v) (t • f₂ x v v) t :=
      hsq.smul_const (f₂ x v v)
    convert (hcomp.sub h1).sub h2 using 1
    · ext r; rfl
    · simp [Φ', one_smul]
  have hΦ'_cont : Continuous Φ' := by
    have hfd : Continuous f₁ := hf.continuous_fderiv (by decide)
    have hline : Continuous fun t : ℝ ↦ x + t • v := by fun_prop
    exact ((hfd.comp hline).clm_apply continuous_const |>.sub continuous_const).sub
      (continuous_id.smul continuous_const)
  have hftc : Φ 1 - Φ 0 = ∫ t in (0 : ℝ)..1, Φ' t := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hΦ_deriv t)
      (hΦ'_cont.intervalIntegrable 0 1)
  have hΦ10 : Φ 1 - Φ 0 = f (x + v) - f x - f₁ x v - (1 / 2 : ℝ) • f₂ x v v := by
    simp only [Φ, one_smul, zero_smul, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
      zero_div, one_pow]
    abel
  have hΦ'_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖Φ' t‖ ≤ (M / 2) * ‖v‖ ^ 3 := by
    intro t ht
    let ψ : ℝ → E →L[ℝ] F := fun s ↦ f₁ (x + s • v) - f₁ x - s • f₂ x v
    have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (f₂ (x + s • v) v - f₂ x v) s := by
      intro s
      have hline : HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add x
      have hf1_at : HasFDerivAt f₁ (f₂ (x + s • v)) (x + s • v) := (hf1_diff _).hasFDerivAt
      have hcomp := hf1_at.comp_hasDerivAt s hline
      have hlin : HasDerivAt (fun r : ℝ ↦ r • f₂ x v) ((1 : ℝ) • f₂ x v) s :=
        (hasDerivAt_id s).smul_const (f₂ x v)
      convert (hcomp.sub_const (f₁ x)).sub hlin using 1
      · ext r; rfl
      · simp [one_smul]
    have hψ_cont : Continuous fun s : ℝ ↦ f₂ (x + s • v) v - f₂ x v := by
      have hf2c : Continuous f₂ := hf2_cont.continuous
      have hline : Continuous fun s : ℝ ↦ x + s • v := by fun_prop
      exact ((hf2c.comp hline).clm_apply continuous_const).sub continuous_const
    have hψ_int : ψ t = ∫ s in (0 : ℝ)..t, (f₂ (x + s • v) v - f₂ x v) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hψ_deriv s)
        (hψ_cont.intervalIntegrable 0 t)
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      rw [h, hψ0, sub_zero]
    have hψ_norm : ‖ψ t‖ ≤ (M * (t ^ 2 / 2)) * ‖v‖ ^ 2 := by
      have hbound_s : ∀ s ∈ Icc (0 : ℝ) t,
          ‖f₂ (x + s • v) v - f₂ x v‖ ≤ (M * ‖v‖ ^ 2) * s := by
        intro s hs
        have heq : f₂ (x + s • v) v - f₂ x v = (f₂ (x + s • v) - f₂ x) v := by simp
        rw [heq]
        refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
        have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hf2_diff y)
          (fun y _ ↦ hf''' y) (mem_univ x) (mem_univ (x + s • v))
        have hsubv : x + s • v - x = s • v := by abel
        rw [hsubv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmv
        calc ‖f₂ (x + s • v) - f₂ x‖ * ‖v‖
            ≤ (M * (s * ‖v‖)) * ‖v‖ := by gcongr
          _ = (M * ‖v‖ ^ 2) * s := by ring
      have hlin_int : ∫ s in (0 : ℝ)..t, (M * ‖v‖ ^ 2) * s =
          (M * (t ^ 2 / 2)) * ‖v‖ ^ 2 := by
        have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (M * ‖v‖ ^ 2) * (r ^ 2 / 2))
            ((M * ‖v‖ ^ 2) * s) s := by
          intro s
          have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
            have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
              convert hasDerivAt_pow 2 s using 1
              ring
            convert hpow.div_const 2 using 1
            ring
          exact hsq.const_mul (M * ‖v‖ ^ 2)
        have hc : Continuous fun s : ℝ ↦ (M * ‖v‖ ^ 2) * s := by fun_prop
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
          (hc.intervalIntegrable 0 t)
        simpa using hi.trans (by ring)
      rw [hψ_int, ← hlin_int]
      have h_ae : ∀ᵐ s ∂volume, s ∈ Ioc 0 t →
          ‖f₂ (x + s • v) v - f₂ x v‖ ≤ (M * ‖v‖ ^ 2) * s := by
        filter_upwards with s hs
        exact hbound_s s ⟨hs.1.le, hs.2⟩
      exact intervalIntegral.norm_integral_le_of_norm_le ht.1 h_ae
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
    have hΦ'_eq : Φ' t = (ψ t) v := by
      simp [Φ', ψ]
    rw [hΦ'_eq]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    have ht2 : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
    have hM2 : 0 ≤ M * (t ^ 2 / 2) := by
      have : 0 ≤ t ^ 2 / 2 := by positivity
      exact mul_nonneg hM this
    calc ‖ψ t‖ * ‖v‖ ≤ ((M * (t ^ 2 / 2)) * ‖v‖ ^ 2) * ‖v‖ := by gcongr
      _ = M * (t ^ 2 / 2) * ‖v‖ ^ 3 := by ring
      _ ≤ M * (1 / 2) * ‖v‖ ^ 3 := by gcongr
      _ = (M / 2) * ‖v‖ ^ 3 := by ring
  rw [← hΦ10, hftc]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (M / 2) * ‖v‖ ^ 3) fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact hΦ'_bound t ⟨ht.1.le, ht.2⟩
  simpa using hint

/-- Uniform $O(h^{1/2})$ displacement bound for solutions of the parabolic-driven ODE on
$[0, 1]$. -/
theorem rkSolDisplacementBound {p : ℕ}
    {b σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {z₀ : EuclideanSpace ℝ (Fin p)} {P : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb_bd : ∀ x, ‖b x‖ ≤ M) (hσ_bd : ∀ x, ‖σ x‖ ≤ M)
    {C_P : ℝ} (hP_bd : ∀ u ∈ Icc (0 : ℝ) 1, |P u| ≤ C_P)
    {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1)
    {z : ℝ → EuclideanSpace ℝ (Fin p)}
    (hz0 : z 0 = z₀)
    (hz : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt z (h • b (z u) + Real.sqrt h • (P u • σ (z u))) (Icc 0 1) u) :
    ∀ u ∈ Icc (0 : ℝ) 1, ‖z u - z₀‖ ≤ (M + M * C_P) * Real.sqrt h := by
  intro u hu
  have hCP_nn : 0 ≤ C_P := (abs_nonneg (P 0)).trans (hP_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hderiv_bd : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖h • b (z t) + Real.sqrt h • (P t • σ (z t))‖ ≤ (M + M * C_P) * Real.sqrt h := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have h_le_sqrt : h ≤ Real.sqrt h := by
      have hs := Real.sqrt_le_sqrt hh.2
      rw [Real.sqrt_one] at hs
      calc h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh.1.le).symm
        _ ≤ 1 * Real.sqrt h := by gcongr
        _ = Real.sqrt h := one_mul _
    have h1 : h * ‖b (z t)‖ ≤ Real.sqrt h * M := by
      calc h * ‖b (z t)‖ ≤ Real.sqrt h * ‖b (z t)‖ := by gcongr
        _ ≤ Real.sqrt h * M := by gcongr; exact hb_bd (z t)
    have h2 : |P t| * ‖σ (z t)‖ ≤ C_P * M := by
      calc |P t| * ‖σ (z t)‖ ≤ C_P * ‖σ (z t)‖ := by gcongr; exact hP_bd t htIcc
        _ ≤ C_P * M := by gcongr; exact hσ_bd (z t)
    calc ‖h • b (z t) + Real.sqrt h • (P t • σ (z t))‖
        ≤ ‖h • b (z t)‖ + ‖Real.sqrt h • (P t • σ (z t))‖ := norm_add_le _ _
      _ = |h| * ‖b (z t)‖ + |Real.sqrt h| * (|P t| * ‖σ (z t)‖) := by
          simp [norm_smul, Real.norm_eq_abs]
      _ = h * ‖b (z t)‖ + Real.sqrt h * (|P t| * ‖σ (z t)‖) := by
          rw [abs_of_nonneg hh.1.le, abs_of_nonneg (Real.sqrt_nonneg h)]
      _ ≤ Real.sqrt h * M + Real.sqrt h * (C_P * M) := by
          gcongr
      _ = (M + M * C_P) * Real.sqrt h := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hz hderiv_bd u hu
  rw [hz0, sub_zero] at hmv
  have hnn : 0 ≤ (M + M * C_P) * Real.sqrt h := by positivity
  calc ‖z u - z₀‖ ≤ (M + M * C_P) * Real.sqrt h * u := hmv
    _ ≤ (M + M * C_P) * Real.sqrt h * 1 := by gcongr; exact hu.2
    _ = (M + M * C_P) * Real.sqrt h := mul_one _

/-- Second-order iterated differential operator `[(f' g)' g](x)` arising in Appendix C. -/
noncomputable def rkOp2 {p : ℕ}
    (f g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  fderiv ℝ (fderiv ℝ f) x (g x) (g x) + fderiv ℝ f x (fderiv ℝ g x (g x))

/-- Evaluation identity for `rkOp2`. -/
theorem rkOp2_apply {p : ℕ}
    (f g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) :
    rkOp2 f g x =
      fderiv ℝ (fderiv ℝ f) x (g x) (g x) + fderiv ℝ f x (fderiv ℝ g x (g x)) := rfl

/-- Power identity `h * √h = h ^ (3 / 2)` for `0 < h`. -/
theorem rkMulSqrtEqRpow {h : ℝ} (hh : 0 < h) :
    h * Real.sqrt h = h ^ (3 / 2 : ℝ) := by
  have h1 : h ^ (1 : ℝ) * h ^ (1 / 2 : ℝ) = h ^ ((1 : ℝ) + 1 / 2) :=
    (Real.rpow_add hh 1 (1 / 2)).symm
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at h1
  convert h1 using 2
  norm_num

end TaylorAndBounds

end Papers.arxiv_2511_08021
