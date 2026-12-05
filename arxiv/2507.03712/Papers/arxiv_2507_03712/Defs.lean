module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb H. Chaudhry, Owen L. Lewis, Md Al
   Amin Molla, "Adjoint-based A Posteriori Error Analysis for Semi-explicit Index-1 and
   Hessenberg Index-2 Differential-Algebraic Equations", arXiv:2507.03712,
   https://arxiv.org/abs/2507.03712, DOI: https://doi.org/10.1007/s10543-026-01155-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.SecantAdjoint

/-!
# Core Definitions for Semi-Explicit Index-1 and Hessenberg Index-2 DAEs

Core types, partial Fréchet derivative operators, primal semi-explicit index-1 and Hessenberg
pure index-2 differential-algebraic equation (DAE) solution predicates, consistent initial
conditions, index-reduced ODE right-hand sides, uniform BDF-1 discretization chains,
piecewise-linear
nodal interpolation, quantities of interest (QoIs), and secant linearization operators.
-/

@[expose] public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Topology

/-! ### 1. Partial Fréchet Derivatives -/

section PartialDerivatives
variable {n m k : ℕ}

section DAEDerivDefs
variable (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k))
  (y : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) (t : ℝ)

/-- Partial Fréchet derivative `\partial F / \partial y` at `(y, z, t)`. -/
noncomputable def daeFDerivY : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  fderiv ℝ (fun u ↦ F u z t) y

/-- Definitional formula for `daeFDerivY`. -/
theorem daeFDerivY_def : daeFDerivY F y z t = fderiv ℝ (fun u ↦ F u z t) y := rfl

@[simp, grind =] theorem daeFDerivY_apply (v : EuclideanSpace ℝ (Fin n)) :
    daeFDerivY F y z t v = fderiv ℝ (fun u ↦ F u z t) y v := rfl

/-- Partial Fréchet derivative `\partial F / \partial z` at `(y, z, t)`. -/
noncomputable def daeFDerivZ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  fderiv ℝ (fun v ↦ F y v t) z

/-- Definitional formula for `daeFDerivZ`. -/
theorem daeFDerivZ_def : daeFDerivZ F y z t = fderiv ℝ (fun v ↦ F y v t) z := rfl

@[simp, grind =] theorem daeFDerivZ_apply (w : EuclideanSpace ℝ (Fin m)) :
    daeFDerivZ F y z t w = fderiv ℝ (fun v ↦ F y v t) z w := rfl

/-- Partial time derivative `\partial F / \partial t` at `(y, z, t)`. -/
noncomputable def daeFDerivT : EuclideanSpace ℝ (Fin k) := deriv (fun s ↦ F y z s) t

/-- Definitional formula for `daeFDerivT`. -/
theorem daeFDerivT_def : daeFDerivT F y z t = deriv (fun s ↦ F y z s) t := rfl

end DAEDerivDefs

section HessenbergDerivDefs
variable (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
  (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)

/-- Partial Fréchet derivative `g_y` of a Hessenberg constraint `g(y, t)`. -/
noncomputable def hessenbergFDerivY : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  fderiv ℝ (fun u ↦ g u t) y

/-- Definitional formula for `hessenbergFDerivY`. -/
theorem hessenbergFDerivY_def : hessenbergFDerivY g y t = fderiv ℝ (fun u ↦ g u t) y := rfl

@[simp, grind =] theorem hessenbergFDerivY_apply (v : EuclideanSpace ℝ (Fin n)) :
    hessenbergFDerivY g y t v = fderiv ℝ (fun u ↦ g u t) y v := rfl

/-- Partial time derivative `g_t` of a Hessenberg constraint `g(y, t)`. -/
noncomputable def hessenbergFDerivT : EuclideanSpace ℝ (Fin m) := deriv (fun s ↦ g y s) t

/-- Definitional formula for `hessenbergFDerivT`. -/
theorem hessenbergFDerivT_def : hessenbergFDerivT g y t = deriv (fun s ↦ g y s) t := rfl

/-- Second partial Fréchet derivative `g_{yy}` of `g(y, t)` with respect to `y`. -/
noncomputable def hessenbergFDerivYY :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  fderiv ℝ (fun u ↦ hessenbergFDerivY g u t) y

/-- Definitional formula for `hessenbergFDerivYY`. -/
theorem hessenbergFDerivYY_def :
    hessenbergFDerivYY g y t = fderiv ℝ (fun u ↦ hessenbergFDerivY g u t) y := rfl

/-- Mixed partial derivative `g_{yt} = \partial (g_y) / \partial t` of `g(y, t)`. -/
noncomputable def hessenbergFDerivYT : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  deriv (fun s ↦ hessenbergFDerivY g y s) t

/-- Definitional formula for `hessenbergFDerivYT`. -/
theorem hessenbergFDerivYT_def :
    hessenbergFDerivYT g y t = deriv (fun s ↦ hessenbergFDerivY g y s) t := rfl

/-- Second partial time derivative `g_{tt}` of `g(y, t)`. -/
noncomputable def hessenbergFDerivTT : EuclideanSpace ℝ (Fin m) :=
  deriv (fun s ↦ hessenbergFDerivT g y s) t

/-- Definitional formula for `hessenbergFDerivTT`. -/
theorem hessenbergFDerivTT_def :
    hessenbergFDerivTT g y t = deriv (fun s ↦ hessenbergFDerivT g y s) t := rfl

end HessenbergDerivDefs
end PartialDerivatives

/-! ### 2. Primal Semi-Explicit Index-1 and Hessenberg Index-2 DAEs -/

section PrimalDAEs
variable {n m : ℕ}

section SemiExplicitDAE
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))

/-- Solution predicate for the semi-explicit DAE `\dot{y} = f(y, z, t)`, `0 = g(y, z, t)` on
`[0, T]`. -/
def IsSemiExplicitDAESol (T : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, deriv y t = f (y t) (z t) t ∧ g (y t) (z t) t = 0

/-- Definitional formula for `IsSemiExplicitDAESol`. -/
theorem isSemiExplicitDAESol_def (T : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsSemiExplicitDAESol f g T y z =
      (∀ t ∈ Set.Icc (0 : ℝ) T, deriv y t = f (y t) (z t) t ∧ g (y t) (z t) t = 0) := rfl

@[simp, grind =] theorem isSemiExplicitDAESol_iff (T : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsSemiExplicitDAESol f g T y z ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, deriv y t = f (y t) (z t) t ∧ g (y t) (z t) t = 0 := Iff.rfl

/-- Consistent initial condition `g(y_0, z_0, 0) = 0` for a semi-explicit index-1 DAE. -/
def IsConsistentIndex1IC (y₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin m)) : Prop :=
  g y₀ z₀ 0 = 0

/-- Definitional formula for `IsConsistentIndex1IC`. -/
theorem isConsistentIndex1IC_def (y₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin m)) : IsConsistentIndex1IC g y₀ z₀ = (g y₀ z₀ 0 = 0) := rfl

@[simp, grind =] theorem isConsistentIndex1IC_iff (y₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin m)) : IsConsistentIndex1IC g y₀ z₀ ↔ g y₀ z₀ 0 = 0 := Iff.rfl

/-- Index-1 algebraic right-hand side `-(g_z)^{-1} (g_y f + g_t)` obtained by differentiating the
algebraic constraint once with respect to time. -/
noncomputable def index1ZDot (y : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m))
    (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  -Ring.inverse (daeFDerivZ g y z t) (daeFDerivY g y z t (f y z t) + daeFDerivT g y z t)

/-- Definitional formula for `index1ZDot`. -/
theorem index1ZDot_def (y : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    index1ZDot f g y z t =
      -Ring.inverse (daeFDerivZ g y z t) (daeFDerivY g y z t (f y z t) + daeFDerivT g y z t) := rfl

end SemiExplicitDAE

section HessenbergDAE
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))

/-- Solution predicate for the Hessenberg pure index-2 DAE `\dot{y} = f(y, z, t)`, `0 = g(y, t)` on
`[0, T]`. -/
def IsHessenbergDAESol (T : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, deriv y t = f (y t) (z t) t ∧ g (y t) t = 0

/-- Definitional formula for `IsHessenbergDAESol`. -/
theorem isHessenbergDAESol_def (T : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsHessenbergDAESol f g T y z =
      (∀ t ∈ Set.Icc (0 : ℝ) T, deriv y t = f (y t) (z t) t ∧ g (y t) t = 0) := rfl

@[simp, grind =] theorem isHessenbergDAESol_iff (T : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsHessenbergDAESol f g T y z ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, deriv y t = f (y t) (z t) t ∧ g (y t) t = 0 := Iff.rfl

/-- Equivalence viewing a Hessenberg DAE constraint `g(y, t) = 0` as a `z`-independent
semi-explicit DAE constraint. -/
theorem isHessenbergDAESol_iff_isSemiExplicitDAESol (T : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsHessenbergDAESol f g T y z ↔ IsSemiExplicitDAESol f (fun u _ t ↦ g u t) T y z := Iff.rfl

/-- Consistent initial conditions `g(y_0, 0) = 0` and `g_y(y_0, 0) f(y_0, z_0, 0) + g_t(y_0, 0) = 0`
for a Hessenberg index-2 DAE. -/
def IsConsistentIndex2IC (y₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin m)) : Prop :=
  g y₀ 0 = 0 ∧ hessenbergFDerivY g y₀ 0 (f y₀ z₀ 0) + hessenbergFDerivT g y₀ 0 = 0

/-- Definitional formula for `IsConsistentIndex2IC`. -/
theorem isConsistentIndex2IC_def (y₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin m)) :
    IsConsistentIndex2IC f g y₀ z₀ =
      (g y₀ 0 = 0 ∧ hessenbergFDerivY g y₀ 0 (f y₀ z₀ 0) + hessenbergFDerivT g y₀ 0 = 0) := rfl

@[simp, grind =] theorem isConsistentIndex2IC_iff (y₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin m)) :
    IsConsistentIndex2IC f g y₀ z₀ ↔
      g y₀ 0 = 0 ∧ hessenbergFDerivY g y₀ 0 (f y₀ z₀ 0) + hessenbergFDerivT g y₀ 0 = 0 := Iff.rfl

/-- Index-2 algebraic right-hand side
`-(g_y f_z)^{-1} (f^T g_{yy} f + g_y f_y f + 2 g_{yt} f + g_y f_t + g_{tt})`. -/
noncomputable def index2ZDot (y : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m))
    (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  -Ring.inverse ((hessenbergFDerivY g y t).comp (daeFDerivZ f y z t))
    ((hessenbergFDerivYY g y t (f y z t)) (f y z t) +
      (hessenbergFDerivY g y t) (daeFDerivY f y z t (f y z t)) +
      (2 : ℝ) • (hessenbergFDerivYT g y t (f y z t)) +
      (hessenbergFDerivY g y t) (daeFDerivT f y z t) +
      hessenbergFDerivTT g y t)

/-- Definitional formula for `index2ZDot`. -/
theorem index2ZDot_def (y : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    index2ZDot f g y z t =
      -Ring.inverse ((hessenbergFDerivY g y t).comp (daeFDerivZ f y z t))
        ((hessenbergFDerivYY g y t (f y z t)) (f y z t) +
          (hessenbergFDerivY g y t) (daeFDerivY f y z t (f y z t)) +
          (2 : ℝ) • (hessenbergFDerivYT g y t (f y z t)) +
          (hessenbergFDerivY g y t) (daeFDerivT f y z t) +
          hessenbergFDerivTT g y t) := rfl

end HessenbergDAE
end PrimalDAEs

/-! ### 3. BDF-1 Chains, Interpolation, Quantities of Interest & Secant Operators -/

section DiscretizationAndQoIs
variable {n m N : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))

section BDF1SemiExplicit
variable (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
  (T : ℝ) (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
  (ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m))

/-- Uniform-step BDF-1 (implicit Euler) discrete chain for a semi-explicit DAE on `[0, T]`. -/
def IsBDF1Chain : Prop :=
  ∀ k : Fin N, YNodes k.succ = YNodes k.castSucc +
    (T / (N : ℝ)) • f (YNodes k.succ) (ZNodes k.succ) (uniformNode 0 T N k.succ) ∧
    g (YNodes k.succ) (ZNodes k.succ) (uniformNode 0 T N k.succ) = 0

/-- Definitional formula for `IsBDF1Chain`. -/
theorem isBDF1Chain_def : IsBDF1Chain f g T YNodes ZNodes =
    (∀ k : Fin N, YNodes k.succ = YNodes k.castSucc +
      (T / (N : ℝ)) • f (YNodes k.succ) (ZNodes k.succ) (uniformNode 0 T N k.succ) ∧
      g (YNodes k.succ) (ZNodes k.succ) (uniformNode 0 T N k.succ) = 0) := rfl

@[simp, grind =] theorem isBDF1Chain_iff : IsBDF1Chain f g T YNodes ZNodes ↔
    ∀ k : Fin N, YNodes k.succ = YNodes k.castSucc +
      (T / (N : ℝ)) • f (YNodes k.succ) (ZNodes k.succ) (uniformNode 0 T N k.succ) ∧
      g (YNodes k.succ) (ZNodes k.succ) (uniformNode 0 T N k.succ) = 0 := Iff.rfl

end BDF1SemiExplicit

section BDF1Hessenberg
variable (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
  (T : ℝ) (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
  (ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m))

/-- Uniform-step BDF-1 discrete chain for a Hessenberg index-2 DAE on `[0, T]`. -/
def IsBDF1HessenbergChain : Prop :=
  ∀ k : Fin N, YNodes k.succ = YNodes k.castSucc +
    (T / (N : ℝ)) • f (YNodes k.succ) (ZNodes k.succ) (uniformNode 0 T N k.succ) ∧
    g (YNodes k.succ) (uniformNode 0 T N k.succ) = 0

/-- Definitional formula for `IsBDF1HessenbergChain`. -/
theorem isBDF1HessenbergChain_def : IsBDF1HessenbergChain f g T YNodes ZNodes =
    (∀ k : Fin N, YNodes k.succ = YNodes k.castSucc +
      (T / (N : ℝ)) • f (YNodes k.succ) (ZNodes k.succ) (uniformNode 0 T N k.succ) ∧
      g (YNodes k.succ) (uniformNode 0 T N k.succ) = 0) := rfl

@[simp, grind =] theorem isBDF1HessenbergChain_iff : IsBDF1HessenbergChain f g T YNodes ZNodes ↔
    ∀ k : Fin N, YNodes k.succ = YNodes k.castSucc +
      (T / (N : ℝ)) • f (YNodes k.succ) (ZNodes k.succ) (uniformNode 0 T N k.succ) ∧
      g (YNodes k.succ) (uniformNode 0 T N k.succ) = 0 := Iff.rfl

/-- Equivalence viewing a Hessenberg BDF-1 chain as a `z`-independent semi-explicit BDF-1 chain. -/
theorem isBDF1HessenbergChain_iff_isBDF1Chain :
    IsBDF1HessenbergChain f g T YNodes ZNodes ↔
      IsBDF1Chain f (fun u _ t ↦ g u t) T YNodes ZNodes := Iff.rfl

end BDF1Hessenberg
end DiscretizationAndQoIs

section BDF1InterpDef
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Continuous piecewise-linear interpolant across uniform nodes `t_k = k (T / N)` on `[0, T]`. -/
noncomputable def bdf1Interp (T : ℝ) {N : ℕ} (vals : Fin (N + 1) → E) : ℝ → E :=
  piecewiseLinearInterp (fun k : Fin (N + 1) ↦ uniformNode 0 T N k) vals

/-- Definitional formula for `bdf1Interp`. -/
theorem bdf1Interp_def (T : ℝ) {N : ℕ} (vals : Fin (N + 1) → E) :
    bdf1Interp T vals = piecewiseLinearInterp (fun k : Fin (N + 1) ↦ uniformNode 0 T N k) vals :=
  rfl

end BDF1InterpDef

section QuantitiesOfInterest
variable {n m : ℕ} (T : ℝ)

/-- Cumulative interval Quantity of Interest `\langle y, \psi^y\rangle + \langle z, \psi^z\rangle`
on `[0, T]`. -/
noncomputable def qoiInterval (ψy : ℝ → EuclideanSpace ℝ (Fin n))
    (ψz : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ := l2TimeInner 0 T y ψy + l2TimeInner 0 T z ψz

/-- Definitional formula for `qoiInterval`. -/
theorem qoiInterval_def (ψy : ℝ → EuclideanSpace ℝ (Fin n)) (ψz : ℝ → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiInterval T ψy ψz y z = l2TimeInner 0 T y ψy + l2TimeInner 0 T z ψz := rfl

@[simp, grind =] theorem qoiInterval_zero_ψy (ψz : ℝ → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiInterval T (fun _ ↦ 0) ψz y z = l2TimeInner 0 T z ψz := by simp [qoiInterval_def]

@[simp, grind =] theorem qoiInterval_zero_ψz (ψy : ℝ → EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiInterval T ψy (fun _ ↦ 0) y z = l2TimeInner 0 T y ψy := by simp [qoiInterval_def]

/-- Terminal-time Quantity of Interest `(y(T), \zeta^y) + (z(T), \zeta^z)`. -/
noncomputable def qoiTerminal (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  inner ℝ (y T) ζy + inner ℝ (z T) ζz

/-- Definitional formula for `qoiTerminal`. -/
theorem qoiTerminal_def (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiTerminal T ζy ζz y z = inner ℝ (y T) ζy + inner ℝ (z T) ζz := rfl

@[simp, grind =] theorem qoiTerminal_zero_ζy (ζz : EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiTerminal T 0 ζz y z = inner ℝ (z T) ζz := by simp [qoiTerminal_def]

@[simp, grind =] theorem qoiTerminal_zero_ζz (ζy : EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiTerminal T ζy 0 y z = inner ℝ (y T) ζy := by simp [qoiTerminal_def]

/-- Error `\langle y - Y, \psi^y\rangle + \langle z - Z, \psi^z\rangle` in the interval QoI. -/
noncomputable def qoiIntervalError (ψy : ℝ → EuclideanSpace ℝ (Fin n))
    (ψz : ℝ → EuclideanSpace ℝ (Fin m)) (y Y : ℝ → EuclideanSpace ℝ (Fin n))
    (z Z : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  l2TimeInner 0 T (fun t ↦ y t - Y t) ψy + l2TimeInner 0 T (fun t ↦ z t - Z t) ψz

/-- Definitional formula for `qoiIntervalError`. -/
theorem qoiIntervalError_def (ψy : ℝ → EuclideanSpace ℝ (Fin n))
    (ψz : ℝ → EuclideanSpace ℝ (Fin m)) (y Y : ℝ → EuclideanSpace ℝ (Fin n))
    (z Z : ℝ → EuclideanSpace ℝ (Fin m)) : qoiIntervalError T ψy ψz y Y z Z =
      l2TimeInner 0 T (fun t ↦ y t - Y t) ψy + l2TimeInner 0 T (fun t ↦ z t - Z t) ψz := rfl

@[simp, grind =] theorem qoiIntervalError_zero_ψy (ψz : ℝ → EuclideanSpace ℝ (Fin m))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiIntervalError T (fun _ ↦ 0) ψz y Y z Z = l2TimeInner 0 T (fun t ↦ z t - Z t) ψz := by
  simp [qoiIntervalError_def]

@[simp, grind =] theorem qoiIntervalError_zero_ψz (ψy : ℝ → EuclideanSpace ℝ (Fin n))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiIntervalError T ψy (fun _ ↦ 0) y Y z Z = l2TimeInner 0 T (fun t ↦ y t - Y t) ψy := by
  simp [qoiIntervalError_def]

/-- Error `(y(T) - Y(T), \zeta^y) + (z(T) - Z(T), \zeta^z)` in the terminal-time QoI. -/
noncomputable def qoiTerminalError (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  inner ℝ (y T - Y T) ζy + inner ℝ (z T - Z T) ζz

/-- Definitional formula for `qoiTerminalError`. -/
theorem qoiTerminalError_def (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiTerminalError T ζy ζz y Y z Z = inner ℝ (y T - Y T) ζy + inner ℝ (z T - Z T) ζz := rfl

@[simp, grind =] theorem qoiTerminalError_zero_ζy (ζz : EuclideanSpace ℝ (Fin m))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiTerminalError T 0 ζz y Y z Z = inner ℝ (z T - Z T) ζz := by simp [qoiTerminalError_def]

@[simp, grind =] theorem qoiTerminalError_zero_ζz (ζy : EuclideanSpace ℝ (Fin n))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiTerminalError T ζy 0 y Y z Z = inner ℝ (y T - Y T) ζy := by simp [qoiTerminalError_def]

@[simp] theorem qoiTerminal_sub_eq_qoiTerminalError (ζy : EuclideanSpace ℝ (Fin n))
    (ζz : EuclideanSpace ℝ (Fin m)) (y Y : ℝ → EuclideanSpace ℝ (Fin n))
    (z Z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiTerminal T ζy ζz y z - qoiTerminal T ζy ζz Y Z = qoiTerminalError T ζy ζz y Y z Z := by
  rw [qoiTerminal_def, qoiTerminal_def, qoiTerminalError_def, inner_sub_left, inner_sub_left]; ring

end QuantitiesOfInterest

section SecantOperators
variable {n m k : ℕ}
  (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k))
  (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)

/-- Time-dependent secant operator `\bar{F}_y(t)` in the differential variable. -/
noncomputable def secantBarFst : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  secantFDerivFst (fun u v ↦ F u v t) (y t) (Y t) (z t) (Z t)

/-- Definitional formula for `secantBarFst`. -/
theorem secantBarFst_def :
    secantBarFst F y Y z Z t = secantFDerivFst (fun u v ↦ F u v t) (y t) (Y t) (z t) (Z t) := rfl

/-- Time-dependent secant operator `\bar{F}_z(t)` in the algebraic variable. -/
noncomputable def secantBarSnd : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  secantFDerivSnd (fun u v ↦ F u v t) (y t) (Y t) (z t) (Z t)

/-- Definitional formula for `secantBarSnd`. -/
theorem secantBarSnd_def :
    secantBarSnd F y Y z Z t = secantFDerivSnd (fun u v ↦ F u v t) (y t) (Y t) (z t) (Z t) := rfl

/-- Time-dependent secant operator `\bar{g}_y(t)` for a Hessenberg constraint `g(y, t)`. -/
noncomputable def secantBarHessenberg (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  secantFDeriv (fun u ↦ g u t) (y t) (Y t)

/-- Definitional formula for `secantBarHessenberg`. -/
theorem secantBarHessenberg_def (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    secantBarHessenberg g y Y t = secantFDeriv (fun u ↦ g u t) (y t) (Y t) := rfl

end SecantOperators

end Papers.arxiv_2507_03712
