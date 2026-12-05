module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Some Novel
   Aspects of the Plane Pendulum in Classical Mechanics", arXiv:2512.12169 (v1),
   https://arxiv.org/abs/2512.12169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# Differential Equations and Jacobi Elliptic Preliminaries

Defines the differential equations studied in Avinash Khare and Avadh Saxena,
*Some Novel Aspects of the Plane Pendulum in Classical Mechanics* (`arXiv:2512.12169v1`),
together with scaling laws, discrete reflection symmetries, and parameter-`m` Jacobi elliptic
function helpers (`m = k^2`) corresponding to Appendix C (`Eqs. (C1)–(C12)`).

## Main declarations

* `IsPlanePendulumSol`, `IsScaledPlanePendulumSol` — plane pendulum ODEs `Eqs. (1)–(2)`
* `IsInvertedPendulumSol`, `IsScaledInvertedPendulumSol` — inverted pendulum ODEs `Eqs. (1a)–(2a)`
* `IsHyperbolicPendulumSol`, `IsScaledHyperbolicPendulumSol` — hyperbolic pendulum `Eqs. (20)–(21)`
* `IsStaticSineGordonSol`, `IsStaticSinhGordonSol` — static SG and SHG ODEs `Eqs. (4), (7)`
* `IsMasterFirstSol`, `IsComplexMasterFirstSol` — nonlinear ODE `Eq. (3)`
* `IsMasterSecondSol` — nonlinear ODE `Eq. (19)`
* `IsQuarterAngleSol`, `IsComplexQuarterAngleSol` — nonlinear ODE `Eq. (33)`
* `IsCubicDuffingSol`, `IsComplexCubicDuffingSol` — first anharmonic ODEs `Eqs. (1.3), (1.5)`
* `IsDefocusingCubicSol`, `IsComplexDefocusingCubicSol` — hyperbolic anharmonic `Eqs. (B1)–(B2)`
* `IsQuinticDuffingSol` — second anharmonic ODEs `Eqs. (A1)–(A2)`
* `IsEllipticPendulumSol` — elliptic plane pendulum ODE `Eq. (2.1)`
* `jacSn`, `jacCn`, `jacobiDnM`, `ellipticKM` — parameter-`m` Jacobi elliptic functions (`m = k^2`)
* `sechR`, `sechC` — real and complex hyperbolic secant helpers

## Source correspondence

Compiled source `pendulum4.tex` (`arXiv:2512.12169v1`),
Sections II–IV (`Eqs. (1)–(47)`, `(1.1)–(1.5)`, `(2.1)`), Appendix A (`Eqs. (A1)–(A3)`),
Appendix B (`Eqs. (B1)–(B2)`), and Appendix C (`Eqs. (C1)–(C12)`).

## Formalization Notes

None in the differential equation definitions; downstream equation discrepancies are recorded in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_12169

open Real Filter Set
open scoped Topology

/-! ### Second-order ODE predicates -/

/-- A function `f : ℝ → ℝ` has second derivative `f'' : ℝ → ℝ` on `S : Set ℝ`. -/
@[expose] def HasSecondDerivOn (f f'' : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ f' : ℝ → ℝ, ∀ t ∈ S, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t

/-- A complex-valued function `f : ℝ → ℂ` has second derivative `f'' : ℝ → ℂ` on `S : Set ℝ`. -/
@[expose] def HasComplexSecondDerivOn (f f'' : ℝ → ℂ) (S : Set ℝ) : Prop :=
  ∃ f' : ℝ → ℂ, ∀ t ∈ S, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t

/-- Plane pendulum equation `θ_{tt} = -a sin(θ)` (`Eq. (1)`). -/
@[expose] def IsPlanePendulumSol (a : ℝ) (θ : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  HasSecondDerivOn θ (fun t ↦ -a * Real.sin (θ t)) S

/-- Scaled plane pendulum equation `θ_{tt} = -sin(θ)` (`Eq. (2)`). -/
@[expose] def IsScaledPlanePendulumSol (θ : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  HasSecondDerivOn θ (fun t ↦ -Real.sin (θ t)) S

/-- Inverted plane pendulum equation `θ_{tt} = a sin(θ)` (`Eq. (1a)`). -/
@[expose] def IsInvertedPendulumSol (a : ℝ) (θ : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  HasSecondDerivOn θ (fun t ↦ a * Real.sin (θ t)) S

/-- Scaled inverted plane pendulum equation `θ_{tt} = sin(θ)` (`Eq. (2a)`). -/
@[expose] def IsScaledInvertedPendulumSol (θ : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  HasSecondDerivOn θ (fun t ↦ Real.sin (θ t)) S

/-- Hyperbolic plane pendulum equation `θ_{tt} = -a sinh(θ)` (`Eq. (20)`). -/
@[expose] def IsHyperbolicPendulumSol (a : ℝ) (θ : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  HasSecondDerivOn θ (fun t ↦ -a * Real.sinh (θ t)) S

/-- Scaled hyperbolic plane pendulum equation `θ_{tt} = -sinh(θ)` (`Eq. (21)`). -/
@[expose] def IsScaledHyperbolicPendulumSol (θ : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  HasSecondDerivOn θ (fun t ↦ -Real.sinh (θ t)) S

/-- Static sine-Gordon equation `ϕ_{xx} = sin(ϕ)` (`Eq. (4)`). -/
@[expose] def IsStaticSineGordonSol (ϕ : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  HasSecondDerivOn ϕ (fun x ↦ Real.sin (ϕ x)) S

/-- Static sine hyperbolic-Gordon equation `ϕ_{xx} = sinh(ϕ)` (`Eq. (7)`). -/
@[expose] def IsStaticSinhGordonSol (ϕ : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  HasSecondDerivOn ϕ (fun x ↦ Real.sinh (ϕ x)) S

/-- Master nonlinear ODE I: `(1 - u^2) u_{yy} + u (u_y)^2 = -u (1 - u^2)^2` (`Eq. (3)`). -/
@[expose] def IsMasterFirstSol (u : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  ∃ u' u'' : ℝ → ℝ, ∀ y ∈ S,
    HasDerivAt u (u' y) y ∧ HasDerivAt u' (u'' y) y ∧
      (1 - u y ^ 2) * u'' y + u y * u' y ^ 2 = -u y * (1 - u y ^ 2) ^ 2

/-- Complex-valued master nonlinear ODE I (`Eq. (3)` for complex PT-invariant solutions). -/
@[expose] def IsComplexMasterFirstSol (u : ℝ → ℂ) (S : Set ℝ := univ) : Prop :=
  ∃ u' u'' : ℝ → ℂ, ∀ y ∈ S,
    HasDerivAt u (u' y) y ∧ HasDerivAt u' (u'' y) y ∧
      (1 - u y ^ 2) * u'' y + u y * u' y ^ 2 = -u y * (1 - u y ^ 2) ^ 2

/-- Master nonlinear ODE II: `(1 - v^2) v_{yy} + v (v_y)^2 = v (1 - v^2)^2` (`Eq. (19)`). -/
@[expose] def IsMasterSecondSol (v : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  ∃ v' v'' : ℝ → ℝ, ∀ y ∈ S,
    HasDerivAt v (v' y) y ∧ HasDerivAt v' (v'' y) y ∧
      (1 - v y ^ 2) * v'' y + v y * v' y ^ 2 = v y * (1 - v y ^ 2) ^ 2

/-- Tangent-quarter-angle ODE `(1 + w^2) w_{tt} - 2 w (w_t)^2 = -a w (1 - w^2)` (`Eq. (33)`). -/
@[expose] def IsQuarterAngleSol (a : ℝ) (w : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  ∃ w' w'' : ℝ → ℝ, ∀ t ∈ S,
    HasDerivAt w (w' t) t ∧ HasDerivAt w' (w'' t) t ∧
      (1 + w t ^ 2) * w'' t - 2 * w t * w' t ^ 2 = -a * w t * (1 - w t ^ 2)

/-- Complex-valued tangent-quarter-angle ODE (`Eq. (33)` for complex solutions). -/
@[expose] def IsComplexQuarterAngleSol (a : ℝ) (w : ℝ → ℂ) (S : Set ℝ := univ) : Prop :=
  ∃ w' w'' : ℝ → ℂ, ∀ t ∈ S,
    HasDerivAt w (w' t) t ∧ HasDerivAt w' (w'' t) t ∧
      (1 + w t ^ 2) * w'' t - 2 * w t * w' t ^ 2 = -a * w t * (1 - w t ^ 2)

/-- Cubic Duffing equation `θ_{tt} = -a θ + b θ^3` (`Eq. (1.5)`). -/
@[expose] def IsCubicDuffingSol (a b : ℝ) (θ : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  HasSecondDerivOn θ (fun t ↦ -a * θ t + b * θ t ^ 3) S

/-- Complex cubic Duffing equation `θ_{tt} = -a θ + b θ^3` (`Eq. (1.5)` over `ℂ`). -/
@[expose] def IsComplexCubicDuffingSol (a b : ℝ) (θ : ℝ → ℂ) (S : Set ℝ := univ) : Prop :=
  HasComplexSecondDerivOn θ (fun t ↦ -(a : ℂ) * θ t + (b : ℂ) * θ t ^ 3) S

/-- Defocusing cubic Duffing equation `θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`). -/
@[expose] def IsDefocusingCubicSol (a b : ℝ) (θ : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  HasSecondDerivOn θ (fun t ↦ -a * θ t - b * θ t ^ 3) S

/-- Complex defocusing cubic Duffing equation `θ_{tt} = -a θ - b θ^3` (`Eq. (B2)` over `ℂ`). -/
@[expose] def IsComplexDefocusingCubicSol (a b : ℝ) (θ : ℝ → ℂ) (S : Set ℝ := univ) : Prop :=
  HasComplexSecondDerivOn θ (fun t ↦ -(a : ℂ) * θ t - (b : ℂ) * θ t ^ 3) S

/-- Quintic Duffing equation `θ_{tt} = -a θ + b θ^3 - d θ^5` (`Eq. (A2)`). -/
@[expose] def IsQuinticDuffingSol (a b d : ℝ) (θ : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  HasSecondDerivOn θ (fun t ↦ -a * θ t + b * θ t ^ 3 - d * θ t ^ 5) S

/-! ### Parameter-`m` Jacobi elliptic functions (`m = k^2`) and hyperbolic secant -/

/-- Jacobi elliptic sine `sn(u, m)` in parameter `m = k^2` (`Appendix C`). -/
@[expose] noncomputable def jacSn (u m : ℝ) : ℝ := TauCeti.Real.jacobiSn (√m) u

/-- Jacobi elliptic cosine `cn(u, m)` in parameter `m = k^2` (`Appendix C`). -/
@[expose] noncomputable def jacCn (u m : ℝ) : ℝ := TauCeti.Real.jacobiCn (√m) u

/-- Jacobi elliptic delta amplitude `dn(u, m)` in parameter `m = k^2` (`Appendix C`). -/
@[expose] noncomputable def jacDn (u m : ℝ) : ℝ := TauCeti.Real.jacobiDn (√m) u

/-- Complete elliptic integral of the first kind `K(m)` in parameter `m = k^2` (`Appendix C`). -/
@[expose] noncomputable def ellipticKM (m : ℝ) : ℝ := TauCeti.Real.legendreK (√m)

/-- Real hyperbolic secant `sech(x) = (cosh x)⁻¹`. -/
@[expose] noncomputable def sechR (x : ℝ) : ℝ := (Real.cosh x)⁻¹

/-- Complex hyperbolic secant `sech(z) = (cosh z)⁻¹`. -/
@[expose] noncomputable def sechC (z : ℂ) : ℂ := (Complex.cosh z)⁻¹

/-- Elliptic plane pendulum equation `θ_{tt} = -a sn(θ, m) / dn(θ, m)` (`Eq. (2.1)`). -/
@[expose] def IsEllipticPendulumSol (a m : ℝ) (θ : ℝ → ℝ) (S : Set ℝ := univ) : Prop :=
  HasSecondDerivOn θ (fun t ↦ -a * (jacSn (θ t) m / jacDn (θ t) m)) S

/-! ### Evaluation and calculus API for ODEs, Jacobi functions, and `sech` -/

theorem hasSecondDerivOn_iff {f f'' : ℝ → ℝ} {S : Set ℝ} :
    HasSecondDerivOn f f'' S ↔
      ∃ f' : ℝ → ℝ, ∀ t ∈ S, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t :=
  Iff.rfl

theorem hasComplexSecondDerivOn_iff {f f'' : ℝ → ℂ} {S : Set ℝ} :
    HasComplexSecondDerivOn f f'' S ↔
      ∃ f' : ℝ → ℂ, ∀ t ∈ S, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t :=
  Iff.rfl

theorem isPlanePendulumSol_iff {a : ℝ} {θ : ℝ → ℝ} {S : Set ℝ} :
    IsPlanePendulumSol a θ S ↔ HasSecondDerivOn θ (fun t ↦ -a * Real.sin (θ t)) S :=
  Iff.rfl

theorem isScaledPlanePendulumSol_iff {θ : ℝ → ℝ} {S : Set ℝ} :
    IsScaledPlanePendulumSol θ S ↔ HasSecondDerivOn θ (fun t ↦ -Real.sin (θ t)) S :=
  Iff.rfl

theorem isInvertedPendulumSol_iff {a : ℝ} {θ : ℝ → ℝ} {S : Set ℝ} :
    IsInvertedPendulumSol a θ S ↔ HasSecondDerivOn θ (fun t ↦ a * Real.sin (θ t)) S :=
  Iff.rfl

theorem isScaledInvertedPendulumSol_iff {θ : ℝ → ℝ} {S : Set ℝ} :
    IsScaledInvertedPendulumSol θ S ↔ HasSecondDerivOn θ (fun t ↦ Real.sin (θ t)) S :=
  Iff.rfl

theorem isHyperbolicPendulumSol_iff {a : ℝ} {θ : ℝ → ℝ} {S : Set ℝ} :
    IsHyperbolicPendulumSol a θ S ↔ HasSecondDerivOn θ (fun t ↦ -a * Real.sinh (θ t)) S :=
  Iff.rfl

theorem isScaledHyperbolicPendulumSol_iff {θ : ℝ → ℝ} {S : Set ℝ} :
    IsScaledHyperbolicPendulumSol θ S ↔ HasSecondDerivOn θ (fun t ↦ -Real.sinh (θ t)) S :=
  Iff.rfl

theorem isStaticSineGordonSol_iff {ϕ : ℝ → ℝ} {S : Set ℝ} :
    IsStaticSineGordonSol ϕ S ↔ HasSecondDerivOn ϕ (fun x ↦ Real.sin (ϕ x)) S :=
  Iff.rfl

theorem isStaticSinhGordonSol_iff {ϕ : ℝ → ℝ} {S : Set ℝ} :
    IsStaticSinhGordonSol ϕ S ↔ HasSecondDerivOn ϕ (fun x ↦ Real.sinh (ϕ x)) S :=
  Iff.rfl

theorem isCubicDuffingSol_iff {a b : ℝ} {θ : ℝ → ℝ} {S : Set ℝ} :
    IsCubicDuffingSol a b θ S ↔ HasSecondDerivOn θ (fun t ↦ -a * θ t + b * θ t ^ 3) S :=
  Iff.rfl

theorem isComplexCubicDuffingSol_iff {a b : ℝ} {θ : ℝ → ℂ} {S : Set ℝ} :
    IsComplexCubicDuffingSol a b θ S ↔
      HasComplexSecondDerivOn θ (fun t ↦ -(a : ℂ) * θ t + (b : ℂ) * θ t ^ 3) S :=
  Iff.rfl

theorem isDefocusingCubicSol_iff {a b : ℝ} {θ : ℝ → ℝ} {S : Set ℝ} :
    IsDefocusingCubicSol a b θ S ↔ HasSecondDerivOn θ (fun t ↦ -a * θ t - b * θ t ^ 3) S :=
  Iff.rfl

theorem isComplexDefocusingCubicSol_iff {a b : ℝ} {θ : ℝ → ℂ} {S : Set ℝ} :
    IsComplexDefocusingCubicSol a b θ S ↔
      HasComplexSecondDerivOn θ (fun t ↦ -(a : ℂ) * θ t - (b : ℂ) * θ t ^ 3) S :=
  Iff.rfl

theorem isQuinticDuffingSol_iff {a b d : ℝ} {θ : ℝ → ℝ} {S : Set ℝ} :
    IsQuinticDuffingSol a b d θ S ↔
      HasSecondDerivOn θ (fun t ↦ -a * θ t + b * θ t ^ 3 - d * θ t ^ 5) S :=
  Iff.rfl

theorem isEllipticPendulumSol_iff {a m : ℝ} {θ : ℝ → ℝ} {S : Set ℝ} :
    IsEllipticPendulumSol a m θ S ↔
      HasSecondDerivOn θ (fun t ↦ -a * (jacSn (θ t) m / jacDn (θ t) m)) S :=
  Iff.rfl

@[simp]
theorem jacSn_apply (u m : ℝ) : jacSn u m = TauCeti.Real.jacobiSn (√m) u := rfl

@[simp]
theorem jacCn_apply (u m : ℝ) : jacCn u m = TauCeti.Real.jacobiCn (√m) u := rfl

@[simp]
theorem jacDn_apply (u m : ℝ) : jacDn u m = TauCeti.Real.jacobiDn (√m) u := rfl

@[simp]
theorem ellipticKM_apply (m : ℝ) : ellipticKM m = TauCeti.Real.legendreK (√m) := rfl

@[simp]
theorem sechR_apply (x : ℝ) : sechR x = (Real.cosh x)⁻¹ := rfl

@[simp]
theorem sechC_apply (z : ℂ) : sechC z = (Complex.cosh z)⁻¹ := rfl

private theorem hasSecondDerivOn_rescale {a c : ℝ} (ha : 0 ≤ a) {g f : ℝ → ℝ}
    (hf : HasSecondDerivOn f (fun s ↦ c * g (f s)) univ) :
    HasSecondDerivOn (fun t ↦ f (√a * t)) (fun t ↦ a * c * g (f (√a * t))) univ := by
  obtain ⟨f', hf'⟩ := hf
  refine ⟨fun t ↦ √a * f' (√a * t), fun t _ ↦ ?_⟩
  have hlin : HasDerivAt (fun s ↦ √a * s) (√a) t := by
    simpa using (hasDerivAt_id t).const_mul (√a)
  have h1 : HasDerivAt (fun s ↦ f (√a * s)) (f' (√a * t) * √a) t :=
    (hf' (√a * t) trivial).1.comp t hlin
  have h2 : HasDerivAt (fun s ↦ √a * f' (√a * s)) (√a * (c * g (f (√a * t)) * √a)) t :=
    ((hf' (√a * t) trivial).2.comp t hlin).const_mul (√a)
  refine ⟨by convert h1 using 1; ring, ?_⟩
  convert h2 using 1
  calc a * c * g (f (√a * t))
      = (√a ^ 2) * c * g (f (√a * t)) := by rw [Real.sq_sqrt ha]
    _ = √a * (c * g (f (√a * t)) * √a) := by ring

/-- Rescaling time `t ↦ f(√a t)` turns a scaled plane pendulum solution into a solution of
`θ_{tt} = -a sin(θ)` (`Eqs. (1)–(2)`). -/
theorem isPlanePendulumSol_rescale {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (hf : IsScaledPlanePendulumSol f) :
    IsPlanePendulumSol a (fun t ↦ f (√a * t)) := by
  have h := hasSecondDerivOn_rescale ha (c := -1) (g := Real.sin)
    (by simpa [IsScaledPlanePendulumSol] using hf)
  simpa [IsPlanePendulumSol] using h

/-- Rescaling time `t ↦ f(√a t)` turns a scaled inverted pendulum solution into a solution of
`θ_{tt} = a sin(θ)` (`Eqs. (1a)–(2a)`). -/
theorem isInvertedPendulumSol_rescale {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (hf : IsScaledInvertedPendulumSol f) :
    IsInvertedPendulumSol a (fun t ↦ f (√a * t)) := by
  have h := hasSecondDerivOn_rescale ha (c := 1) (g := Real.sin)
    (by simpa [IsScaledInvertedPendulumSol] using hf)
  simpa [IsInvertedPendulumSol] using h

/-- Rescaling time `t ↦ f(√a t)` turns a scaled hyperbolic pendulum solution into a solution of
`θ_{tt} = -a sinh(θ)` (`Eqs. (20)–(21)`). -/
theorem isHyperbolicPendulumSol_rescale {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (hf : IsScaledHyperbolicPendulumSol f) :
    IsHyperbolicPendulumSol a (fun t ↦ f (√a * t)) := by
  have h := hasSecondDerivOn_rescale ha (c := -1) (g := Real.sinh)
    (by simpa [IsScaledHyperbolicPendulumSol] using hf)
  simpa [IsHyperbolicPendulumSol] using h

private theorem hasSecondDerivOn_neg_arg_neg {f f' f'' : ℝ → ℝ}
    (h : ∀ y ∈ univ, HasDerivAt f (f' y) y ∧ HasDerivAt f' (f'' y) y) (y : ℝ) :
    HasDerivAt (fun s ↦ -f (-s)) (f' (-y)) y ∧
      HasDerivAt (fun s ↦ f' (-s)) (-f'' (-y)) y := by
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) y := (hasDerivAt_id y).neg
  have h1 : HasDerivAt (fun s ↦ -f (-s)) (-(f' (-y) * -1)) y :=
    ((h (-y) trivial).1.comp y hneg).neg
  have h2 : HasDerivAt (fun s ↦ f' (-s)) (f'' (-y) * -1) y :=
    (h (-y) trivial).2.comp y hneg
  exact ⟨by convert h1 using 1; ring, by convert h2 using 1; ring⟩

/-- Symmetry of master ODE I (`Eq. (3)`) under `u ↦ -u` and `y ↦ -y`. -/
theorem isMasterFirstSol_neg_arg_neg {u : ℝ → ℝ} (hu : IsMasterFirstSol u) :
    IsMasterFirstSol (fun y ↦ -u (-y)) := by
  obtain ⟨u', u'', h⟩ := hu
  refine ⟨fun y ↦ u' (-y), fun y ↦ -u'' (-y), fun y _ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hasSecondDerivOn_neg_arg_neg
    (fun z hz ↦ ⟨(h z hz).1, (h z hz).2.1⟩) y
  have heq := (h (-y) trivial).2.2
  exact ⟨h1, h2, by linear_combination -heq⟩

/-- Symmetry of master ODE II (`Eq. (19)`) under `v ↦ -v` and `y ↦ -y`. -/
theorem isMasterSecondSol_neg_arg_neg {v : ℝ → ℝ} (hv : IsMasterSecondSol v) :
    IsMasterSecondSol (fun y ↦ -v (-y)) := by
  obtain ⟨v', v'', h⟩ := hv
  refine ⟨fun y ↦ v' (-y), fun y ↦ -v'' (-y), fun y _ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hasSecondDerivOn_neg_arg_neg
    (fun z hz ↦ ⟨(h z hz).1, (h z hz).2.1⟩) y
  have heq := (h (-y) trivial).2.2
  exact ⟨h1, h2, by linear_combination -heq⟩

/-- Symmetry of tangent-quarter-angle ODE (`Eq. (33)`) under `w ↦ -w` and `t ↦ -t`. -/
theorem isQuarterAngleSol_neg_arg_neg {a : ℝ} {w : ℝ → ℝ} (hw : IsQuarterAngleSol a w) :
    IsQuarterAngleSol a (fun t ↦ -w (-t)) := by
  obtain ⟨w', w'', h⟩ := hw
  refine ⟨fun t ↦ w' (-t), fun t ↦ -w'' (-t), fun t _ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hasSecondDerivOn_neg_arg_neg
    (fun z hz ↦ ⟨(h z hz).1, (h z hz).2.1⟩) t
  have heq := (h (-t) trivial).2.2
  exact ⟨h1, h2, by linear_combination -heq⟩

/-! ### Appendix C Jacobi elliptic identities in parameter `m` -/

theorem sqrt_sq_lt_one_of_mem_Ico {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) : (√m) ^ 2 < 1 := by
  rwa [Real.sq_sqrt hm0]

theorem sqrt_sq_le_one_of_mem_Icc {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) : (√m) ^ 2 ≤ 1 := by
  rwa [Real.sq_sqrt hm0]

theorem jacSn_zero_param (u : ℝ) : jacSn u 0 = Real.sin u := by
  simp [jacSn]

theorem jacCn_zero_param (u : ℝ) : jacCn u 0 = Real.cos u := by
  simp [jacCn]

theorem jacDn_zero_param (u : ℝ) : jacDn u 0 = 1 := by
  simp [jacDn]

theorem tendsto_jacSn_nhdsLT_one (u : ℝ) :
    Tendsto (fun m ↦ jacSn u m) (𝓝[<] 1) (𝓝 (Real.tanh u)) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact Real.sqrt_lt' (by norm_num) |>.2 (by norm_num; exact hm)
  exact (TauCeti.Real.tendsto_jacobiSn_nhdsLT_one u).comp hsqrt

theorem tendsto_jacCn_nhdsLT_one (u : ℝ) :
    Tendsto (fun m ↦ jacCn u m) (𝓝[<] 1) (𝓝 (sechR u)) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact Real.sqrt_lt' (by norm_num) |>.2 (by norm_num; exact hm)
  simpa [Function.comp_def, sechR, one_div] using
    (TauCeti.Real.tendsto_jacobiCn_nhdsLT_one u).comp hsqrt

theorem tendsto_jacDn_nhdsLT_one (u : ℝ) :
    Tendsto (fun m ↦ jacDn u m) (𝓝[<] 1) (𝓝 (sechR u)) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact Real.sqrt_lt' (by norm_num) |>.2 (by norm_num; exact hm)
  simpa [Function.comp_def, sechR, one_div] using
    (TauCeti.Real.tendsto_jacobiDn_nhdsLT_one u).comp hsqrt

theorem jacSn_sq_add_jacCn_sq (u m : ℝ) : jacSn u m ^ 2 + jacCn u m ^ 2 = 1 :=
  TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq (√m) u

theorem jacDn_sq {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (u : ℝ) :
    jacDn u m ^ 2 = 1 - m * jacSn u m ^ 2 := by
  have h := TauCeti.Real.jacobiDn_sq (sqrt_sq_le_one_of_mem_Icc hm0 hm1) u
  rwa [Real.sq_sqrt hm0] at h

theorem jacDn_sq_add_mul_jacSn_sq {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (u : ℝ) :
    jacDn u m ^ 2 + m * jacSn u m ^ 2 = 1 := by
  rw [jacDn_sq hm0 hm1 u]
  ring

theorem jacDn_pos {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (u : ℝ) : 0 < jacDn u m :=
  TauCeti.Real.jacobiDn_pos (sqrt_sq_lt_one_of_mem_Ico hm0 hm1) u

theorem jacSn_periodic {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    Function.Periodic (fun u ↦ jacSn u m) (4 * ellipticKM m) :=
  TauCeti.Real.jacobiSn_periodic (sqrt_sq_lt_one_of_mem_Ico hm0 hm1)

theorem jacCn_periodic {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    Function.Periodic (fun u ↦ jacCn u m) (4 * ellipticKM m) :=
  TauCeti.Real.jacobiCn_periodic (sqrt_sq_lt_one_of_mem_Ico hm0 hm1)

theorem jacDn_periodic {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    Function.Periodic (fun u ↦ jacDn u m) (2 * ellipticKM m) :=
  TauCeti.Real.jacobiDn_periodic (sqrt_sq_lt_one_of_mem_Ico hm0 hm1)

theorem hasDerivAt_jacSn {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (u : ℝ) :
    HasDerivAt (fun x ↦ jacSn x m) (jacCn u m * jacDn u m) u :=
  TauCeti.Real.hasDerivAt_jacobiSn (sqrt_sq_lt_one_of_mem_Ico hm0 hm1) u

theorem hasDerivAt_jacCn {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (u : ℝ) :
    HasDerivAt (fun x ↦ jacCn x m) (-jacSn u m * jacDn u m) u :=
  TauCeti.Real.hasDerivAt_jacobiCn (sqrt_sq_lt_one_of_mem_Ico hm0 hm1) u

theorem hasDerivAt_jacDn {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (u : ℝ) :
    HasDerivAt (fun x ↦ jacDn x m) (-m * jacSn u m * jacCn u m) u := by
  have h := TauCeti.Real.hasDerivAt_jacobiDn (sqrt_sq_lt_one_of_mem_Ico hm0 hm1) u
  rwa [Real.sq_sqrt hm0] at h

theorem hasDerivAt_sechR (x : ℝ) : HasDerivAt sechR (-Real.tanh x * sechR x) x :=
  Real.hasDerivAt_inv_cosh x

theorem tanh_sq_add_sechR_sq (x : ℝ) : Real.tanh x ^ 2 + sechR x ^ 2 = 1 := by
  have h := Real.one_sub_tanh_sq x
  rw [one_div] at h
  rw [sechR_apply, inv_pow]
  linarith

end Papers.arxiv_2512_12169
