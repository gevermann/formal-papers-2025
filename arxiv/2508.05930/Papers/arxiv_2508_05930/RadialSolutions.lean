module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigifredo Herrón, Emer Lopera, and Diana
   Sánchez, "Nonexistence of positive radial solutions for semipositone φ-Laplacian problems with
   superlinear reaction term", arXiv:2508.05930 (HLS_Nonexistence-phi-Laplace.tex),
   https://arxiv.org/abs/2508.05930. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2508_05930.Hypotheses
public import PaperLib.Analysis.Calculus.RadialPotential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Radial PDE/ODE Formulation, Integral Representation, and PDE–ODE Correspondence

This module formalizes the radial $\varphi$-Laplacian Dirichlet problem, its one-dimensional
radial ODE reduction on $[0, 1]$, the expanded radial equation, the integral representation of
$u'(r)$, the radial divergence trace formula, the full PDE–ODE correspondence (including automatic
$C^1$ regularity at the boundary $r = 1$), and quadratic non-vacuity witnesses.

## Main declarations

* `PhiLaplace.phiLaplacian`, `PhiLaplace.phiLaplacian_def`, `PhiLaplace.phiLaplacian_apply`.
* `PhiLaplace.IsRadialPDESol`, `PhiLaplace.isRadialPDESol_def`,
  `PhiLaplace.isRadialPDESol_iff`, `PhiLaplace.IsPositiveRadialPDESol`,
  `PhiLaplace.isPositiveRadialPDESol_def`, `PhiLaplace.isPositiveRadialPDESol_iff`.
* `PhiLaplace.IsRadialODESol`, `PhiLaplace.isRadialODESol_def`,
  `PhiLaplace.isRadialODESol_iff`, `PhiLaplace.IsPositiveRadialODESol`,
  `PhiLaplace.isPositiveRadialODESol_def`, `PhiLaplace.isPositiveRadialODESol_iff`.
* `PhiLaplace.isRadialODESol_iff_edradial`.
* `PhiLaplace.IsRadialODESol.rpow_mul_phiProd_deriv_eq_neg_integral`,
  `PhiLaplace.IsRadialODESol.derivWithin_eq_neg_phiProdInv_integral`,
  `PhiLaplace.IsRadialODESol.deriv_eq_neg_phiProdInv_integral`,
  `PhiLaplace.IsRadialODESol.rpow_mul_phiProd_deriv_eq_neg_integral_of_nonneg`,
  `PhiLaplace.IsRadialODESol.derivWithin_eq_neg_phiProdInv_integral_of_nonneg`,
  `PhiLaplace.IsRadialODESol.deriv_eq_neg_phiProdInv_integral_of_nonneg`,
  `PhiLaplace.IsPositiveRadialODESol.rpow_mul_phiProd_deriv_eq_neg_integral`,
  `PhiLaplace.IsPositiveRadialODESol.derivWithin_eq_neg_phiProdInv_integral`,
  `PhiLaplace.IsPositiveRadialODESol.deriv_eq_neg_phiProdInv_integral`.
* `PhiLaplace.trace_radialFluxDeriv`, `PhiLaplace.phiLaplacian_radial`.
* `PhiLaplace.unitVec`, `PhiLaplace.IsRadialPDESol.toODE`,
  `PhiLaplace.IsPositiveRadialPDESol.toODE`, `PhiLaplace.IsRadialODESol.toPDE`,
  `PhiLaplace.IsPositiveRadialODESol.toPDE`.
* `PhiLaplace.isPositiveRadialODESol_quadratic_witness`,
  `PhiLaplace.isPositiveRadialPDESol_quadratic_witness`.

## Source correspondence

* `HLS_Nonexistence-phi-Laplace.tex`:
  * `\eqref{prob-Cauchy}`: `PhiLaplace.phiLaplacian`, `PhiLaplace.IsRadialPDESol`,
    `PhiLaplace.IsPositiveRadialPDESol`.
  * `\eqref{prob-Cauchy-radial}` and Definition 1: `PhiLaplace.IsRadialODESol`,
    `PhiLaplace.IsPositiveRadialODESol`.
  * `\eqref{form_int_u'}`: `PhiLaplace.IsRadialODESol.derivWithin_eq_neg_phiProdInv_integral`,
    `PhiLaplace.IsRadialODESol.deriv_eq_neg_phiProdInv_integral`.
  * `\eqref{edradial}`: `PhiLaplace.isRadialODESol_iff_edradial`.
  * Radial PDE–ODE equivalence: `PhiLaplace.IsRadialPDESol.toODE`,
    `PhiLaplace.IsPositiveRadialPDESol.toODE`, `PhiLaplace.IsRadialODESol.toPDE`.

-/

@[expose] public section

namespace Papers.arxiv_2508_05930.PhiLaplace

open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

/-! ### $\varphi$-Laplacian Operator and Radial PDE Solutions -/

/-- The $\varphi$-Laplacian operator
$\Delta_\phi U(x) = \mathrm{div}(\phi(\|\nabla U(x)\|) \nabla U(x))$
on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def phiLaplacian {N : ℕ} (ϕ : ℝ → ℝ) (U : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  TauCeti.PDE.pointwiseDiv (fun y ↦ ϕ ‖gradient U y‖ • gradient U y) x

/-- Defining formula for `PhiLaplace.phiLaplacian`. -/
theorem phiLaplacian_def {N : ℕ} (ϕ : ℝ → ℝ) (U : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    phiLaplacian ϕ U x =
      TauCeti.PDE.pointwiseDiv (fun y ↦ ϕ ‖gradient U y‖ • gradient U y) x := rfl

@[simp, grind =]
theorem phiLaplacian_apply {N : ℕ} (ϕ : ℝ → ℝ) (U : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    phiLaplacian ϕ U x =
      TauCeti.PDE.pointwiseDiv (fun y ↦ ϕ ‖gradient U y‖ • gradient U y) x := rfl

/-- A radially symmetric solution `U` on the unit ball in `ℝ^N` to the Dirichlet problem
`-\Delta_\phi U = \lambda f(U)` in `B_1(0) \ {0}`, `U = 0` on `\partial B_1(0)`. -/
def IsRadialPDESol (N : ℕ) (ϕ f : ℝ → ℝ) (lam : ℝ) (U : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ‖x‖ = ‖y‖ → U x = U y) ∧
    ContinuousOn U (Metric.closedBall 0 1) ∧ ContDiffOn ℝ 1 U (Metric.ball 0 1) ∧
    ContDiffOn ℝ 1 (fun x ↦ ϕ ‖gradient U x‖ • gradient U x) (Metric.ball 0 1 \ {0}) ∧
    (∀ x ∈ Metric.ball 0 1 \ {0}, -phiLaplacian ϕ U x = lam * f (U x)) ∧
    ∀ x ∈ Metric.sphere 0 1, U x = 0

/-- Defining formula for `PhiLaplace.IsRadialPDESol`. -/
theorem isRadialPDESol_def (N : ℕ) (ϕ f : ℝ → ℝ) (lam : ℝ) (U : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRadialPDESol N ϕ f lam U =
      ((∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
          ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ‖x‖ = ‖y‖ → U x = U y) ∧
        ContinuousOn U (Metric.closedBall 0 1) ∧ ContDiffOn ℝ 1 U (Metric.ball 0 1) ∧
        ContDiffOn ℝ 1 (fun x ↦ ϕ ‖gradient U x‖ • gradient U x) (Metric.ball 0 1 \ {0}) ∧
        (∀ x ∈ Metric.ball 0 1 \ {0}, -phiLaplacian ϕ U x = lam * f (U x)) ∧
        ∀ x ∈ Metric.sphere 0 1, U x = 0) := rfl

@[simp, grind =]
theorem isRadialPDESol_iff (N : ℕ) (ϕ f : ℝ → ℝ) (lam : ℝ) (U : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRadialPDESol N ϕ f lam U ↔
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
          ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ‖x‖ = ‖y‖ → U x = U y) ∧
        ContinuousOn U (Metric.closedBall 0 1) ∧ ContDiffOn ℝ 1 U (Metric.ball 0 1) ∧
        ContDiffOn ℝ 1 (fun x ↦ ϕ ‖gradient U x‖ • gradient U x) (Metric.ball 0 1 \ {0}) ∧
        (∀ x ∈ Metric.ball 0 1 \ {0}, -phiLaplacian ϕ U x = lam * f (U x)) ∧
        ∀ x ∈ Metric.sphere 0 1, U x = 0 := Iff.rfl

namespace IsRadialPDESol

section Accessors

variable {N : ℕ} {ϕ f : ℝ → ℝ} {lam : ℝ} {U : EuclideanSpace ℝ (Fin N) → ℝ}

/-- Radial symmetry of `U` on the closed unit ball: equal norms imply equal values. -/
theorem eq_of_norm_eq (hU : IsRadialPDESol N ϕ f lam U) {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall 0 1) (hy : y ∈ Metric.closedBall 0 1)
    (hxy : ‖x‖ = ‖y‖) : U x = U y := hU.1 x hx y hy hxy
/-- Continuity of `U` on the closed unit ball. -/
theorem continuousOn (hU : IsRadialPDESol N ϕ f lam U) :
    ContinuousOn U (Metric.closedBall 0 1) := hU.2.1
/-- `C^1` regularity of `U` on the open unit ball. -/
theorem contDiffOn (hU : IsRadialPDESol N ϕ f lam U) :
    ContDiffOn ℝ 1 U (Metric.ball 0 1) := hU.2.2.1
/-- `C^1` regularity of the flux `ϕ ‖gradient U x‖ • gradient U x` on the punctured ball. -/
theorem contDiffOn_flux (hU : IsRadialPDESol N ϕ f lam U) :
    ContDiffOn ℝ 1 (fun x ↦ ϕ ‖gradient U x‖ • gradient U x) (Metric.ball 0 1 \ {0}) := hU.2.2.2.1
/-- Pointwise PDE identity `-phiLaplacian ϕ U x = lam * f (U x)` on the punctured ball. -/
theorem pde_eq (hU : IsRadialPDESol N ϕ f lam U) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.ball 0 1 \ {0}) : -phiLaplacian ϕ U x = lam * f (U x) := hU.2.2.2.2.1 x hx
/-- Homogeneous Dirichlet boundary condition `U x = 0` on the unit sphere. -/
theorem boundary_eq_zero (hU : IsRadialPDESol N ϕ f lam U) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.sphere 0 1) : U x = 0 := hU.2.2.2.2.2 x hx
end Accessors
end IsRadialPDESol

/-- A positive radially symmetric solution `U` to `-\Delta_\phi U = \lambda f(U)` on the unit
ball, satisfying `0 < U x` for every `x ∈ Metric.ball 0 1`. -/
def IsPositiveRadialPDESol (N : ℕ) (ϕ f : ℝ → ℝ) (lam : ℝ)
    (U : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsRadialPDESol N ϕ f lam U ∧ ∀ x ∈ Metric.ball 0 1, 0 < U x

/-- Defining formula for `PhiLaplace.IsPositiveRadialPDESol`. -/
theorem isPositiveRadialPDESol_def (N : ℕ) (ϕ f : ℝ → ℝ) (lam : ℝ)
    (U : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsPositiveRadialPDESol N ϕ f lam U =
      (IsRadialPDESol N ϕ f lam U ∧ ∀ x ∈ Metric.ball 0 1, 0 < U x) := rfl

@[simp, grind =]
theorem isPositiveRadialPDESol_iff (N : ℕ) (ϕ f : ℝ → ℝ) (lam : ℝ)
    (U : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsPositiveRadialPDESol N ϕ f lam U ↔
      IsRadialPDESol N ϕ f lam U ∧ ∀ x ∈ Metric.ball 0 1, 0 < U x := Iff.rfl

namespace IsPositiveRadialPDESol

section Accessors

variable {N : ℕ} {ϕ f : ℝ → ℝ} {lam : ℝ} {U : EuclideanSpace ℝ (Fin N) → ℝ}

/-- Forget positivity to obtain the underlying `IsRadialPDESol`. -/
theorem toPDESol (hU : IsPositiveRadialPDESol N ϕ f lam U) : IsRadialPDESol N ϕ f lam U := hU.1
/-- Strict positivity of `U` on the open unit ball. -/
theorem pos_of_mem_ball (hU : IsPositiveRadialPDESol N ϕ f lam U)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) : 0 < U x := hU.2 x hx
/-- Nonnegativity of `U` on the closed unit ball. -/
theorem nonneg_of_mem_closedBall (hU : IsPositiveRadialPDESol N ϕ f lam U)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) : 0 ≤ U x := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rcases eq_or_lt_of_le hx with h_eq | h_lt
  · rw [hU.toPDESol.boundary_eq_zero (by simpa [Metric.mem_sphere, dist_zero_right] using h_eq)]
  · exact (hU.pos_of_mem_ball (by simpa [Metric.mem_ball, dist_zero_right] using h_lt)).le
end Accessors
end IsPositiveRadialPDESol

/-! ### Radial ODE Solutions and Expanded Form -/

/-- A radial ODE solution `u` on `[0, 1]` satisfying `u ∈ C^1([0, 1])`,
`phiProd ϕ ∘ deriv u ∈ C^1((0, 1))`, `(r ^ (N - 1) * phiProd ϕ (u'))' = -(r ^ (N - 1) * λ f(u))`
on `(0, 1)`, `u'(0) = 0`, and `u(1) = 0`. -/
def IsRadialODESol (N : ℕ) (ϕ f : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Set.Icc 0 1) ∧
    ContDiffOn ℝ 1 (fun r ↦ phiProd ϕ (deriv u r)) (Set.Ioo 0 1) ∧
    (∀ r ∈ Set.Ioo 0 1,
      HasDerivAt (fun s ↦ s ^ (N - 1) * phiProd ϕ (deriv u s))
        (-(r ^ (N - 1) * (lam * f (u r)))) r) ∧
    derivWithin u (Set.Icc 0 1) 0 = 0 ∧ u 1 = 0

/-- Defining formula for `PhiLaplace.IsRadialODESol`. -/
theorem isRadialODESol_def (N : ℕ) (ϕ f : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) :
    IsRadialODESol N ϕ f lam u =
      (ContDiffOn ℝ 1 u (Set.Icc 0 1) ∧
        ContDiffOn ℝ 1 (fun r ↦ phiProd ϕ (deriv u r)) (Set.Ioo 0 1) ∧
        (∀ r ∈ Set.Ioo 0 1,
          HasDerivAt (fun s ↦ s ^ (N - 1) * phiProd ϕ (deriv u s))
            (-(r ^ (N - 1) * (lam * f (u r)))) r) ∧
        derivWithin u (Set.Icc 0 1) 0 = 0 ∧ u 1 = 0) := rfl

@[simp, grind =]
theorem isRadialODESol_iff (N : ℕ) (ϕ f : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) :
    IsRadialODESol N ϕ f lam u ↔
      ContDiffOn ℝ 1 u (Set.Icc 0 1) ∧
        ContDiffOn ℝ 1 (fun r ↦ phiProd ϕ (deriv u r)) (Set.Ioo 0 1) ∧
        (∀ r ∈ Set.Ioo 0 1,
          HasDerivAt (fun s ↦ s ^ (N - 1) * phiProd ϕ (deriv u s))
            (-(r ^ (N - 1) * (lam * f (u r)))) r) ∧
        derivWithin u (Set.Icc 0 1) 0 = 0 ∧ u 1 = 0 := Iff.rfl

namespace IsRadialODESol

section Accessors

variable {N : ℕ} {ϕ f : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}

/-- `C^1` regularity of `u` on `[0, 1]`. -/
theorem contDiffOn (hu : IsRadialODESol N ϕ f lam u) : ContDiffOn ℝ 1 u (Set.Icc 0 1) := hu.1
/-- Continuity of `u` on `[0, 1]`. -/
theorem continuousOn (hu : IsRadialODESol N ϕ f lam u) : ContinuousOn u (Set.Icc 0 1) :=
  hu.1.continuousOn
/-- `C^0` regularity of `derivWithin u (Set.Icc 0 1)` on `[0, 1]`. -/
theorem contDiffOn_derivWithin (hu : IsRadialODESol N ϕ f lam u) :
    ContDiffOn ℝ 0 (derivWithin u (Set.Icc 0 1)) (Set.Icc 0 1) :=
  hu.1.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
/-- Continuity of `derivWithin u (Set.Icc 0 1)` on `[0, 1]`. -/
theorem continuousOn_derivWithin (hu : IsRadialODESol N ϕ f lam u) :
    ContinuousOn (derivWithin u (Set.Icc 0 1)) (Set.Icc 0 1) :=
  hu.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
/-- Within-interval derivative of `u` at any point of `[0, 1]`. -/
theorem hasDerivWithinAt_of_mem_Icc (hu : IsRadialODESol N ϕ f lam u) {r : ℝ}
    (hr : r ∈ Set.Icc 0 1) :
    HasDerivWithinAt u (derivWithin u (Set.Icc 0 1) r) (Set.Icc 0 1) r :=
  ((hu.contDiffOn.differentiableOn one_ne_zero) r hr).hasDerivWithinAt
/-- Classical derivative of `u` at any interior point `r ∈ (0, 1)`. -/
theorem hasDerivAt_of_mem_Ioo (hu : IsRadialODESol N ϕ f lam u) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 1) : HasDerivAt u (deriv u r) r :=
  (((hu.contDiffOn.differentiableOn one_ne_zero) r
    (Set.Ioo_subset_Icc_self hr)).differentiableAt (Icc_mem_nhds hr.1 hr.2)).hasDerivAt
/-- Agreement of `derivWithin u (Set.Icc 0 1) r` and `deriv u r` on `(0, 1)`. -/
theorem derivWithin_eq_deriv_of_mem_Ioo (hu : IsRadialODESol N ϕ f lam u) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 1) : derivWithin u (Set.Icc 0 1) r = deriv u r :=
  (hu.hasDerivAt_of_mem_Ioo hr).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc zero_lt_one) r (Set.Ioo_subset_Icc_self hr))
/-- `C^1` regularity of `r ↦ phiProd ϕ (deriv u r)` on `(0, 1)`. -/
theorem contDiffOn_phiProd (hu : IsRadialODESol N ϕ f lam u) :
    ContDiffOn ℝ 1 (fun r ↦ phiProd ϕ (deriv u r)) (Set.Ioo 0 1) := hu.2.1
/-- Divergence-form ODE identity at each `r ∈ (0, 1)`. -/
theorem hasDerivAt_ode (hu : IsRadialODESol N ϕ f lam u) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (fun s ↦ s ^ (N - 1) * phiProd ϕ (deriv u s))
      (-(r ^ (N - 1) * (lam * f (u r)))) r := hu.2.2.1 r hr
/-- Neumann symmetry condition `u'(0) = 0` as a within-interval derivative. -/
theorem derivWithin_zero (hu : IsRadialODESol N ϕ f lam u) :
    derivWithin u (Set.Icc 0 1) 0 = 0 := hu.2.2.2.1
/-- Dirichlet boundary condition `u(1) = 0`. -/
theorem eval_one (hu : IsRadialODESol N ϕ f lam u) : u 1 = 0 := hu.2.2.2.2
end Accessors
end IsRadialODESol

/-- A positive radial ODE solution `u` on `[0, 1]`, satisfying `0 < u r` for all `r ∈ [0, 1)`. -/
def IsPositiveRadialODESol (N : ℕ) (ϕ f : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) : Prop :=
  IsRadialODESol N ϕ f lam u ∧ ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < u r

/-- Defining formula for `PhiLaplace.IsPositiveRadialODESol`. -/
theorem isPositiveRadialODESol_def (N : ℕ) (ϕ f : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) :
    IsPositiveRadialODESol N ϕ f lam u =
      (IsRadialODESol N ϕ f lam u ∧ ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < u r) := rfl

@[simp, grind =]
theorem isPositiveRadialODESol_iff (N : ℕ) (ϕ f : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) :
    IsPositiveRadialODESol N ϕ f lam u ↔
      IsRadialODESol N ϕ f lam u ∧ ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < u r := Iff.rfl

namespace IsPositiveRadialODESol

section Accessors

variable {N : ℕ} {ϕ f : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}

/-- Forget positivity to obtain the underlying `IsRadialODESol`. -/
theorem toODESol (hu : IsPositiveRadialODESol N ϕ f lam u) : IsRadialODESol N ϕ f lam u := hu.1
/-- Strict positivity of `u` on `[0, 1)`. -/
theorem pos_of_mem_Ico (hu : IsPositiveRadialODESol N ϕ f lam u) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 < u r := hu.2 r hr
/-- Nonnegativity of `u` on `[0, 1]`. -/
theorem nonneg_of_mem_Icc (hu : IsPositiveRadialODESol N ϕ f lam u) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ u r := by
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · rw [hu.toODESol.eval_one]
  · exact (hu.pos_of_mem_Ico ⟨hr.1, hr1⟩).le
/-- Nonpositivity of the left derivative `u'(1)` for a positive radial ODE solution. -/
theorem derivWithin_one_nonpos (hu : IsPositiveRadialODESol N ϕ f lam u) :
    derivWithin u (Set.Icc 0 1) 1 ≤ 0 := by
  have h1 := hu.toODESol.hasDerivWithinAt_of_mem_Icc (Set.right_mem_Icc.mpr zero_le_one)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc 0 1 \ {1} := fun r hr ↦
    ⟨Set.Ioo_subset_Icc_self hr, hr.2.ne⟩
  have htend_Ioo := (hasDerivWithinAt_iff_tendsto_slope.mp h1).mono_left (nhdsWithin_mono 1 hsub)
  have hne : (𝓝[Set.Ioo (0 : ℝ) 1] 1).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm]
    exact closure_Ioo (zero_ne_one (α := ℝ)) ▸ Set.right_mem_Icc.mpr zero_le_one
  refine le_of_tendsto htend_Ioo ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [slope_def_field, hu.toODESol.eval_one, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hu.pos_of_mem_Ico ⟨hr.1.le, hr.2⟩).le
    (sub_nonpos.mpr hr.2.le)
end Accessors
end IsPositiveRadialODESol

private lemma hasDerivAt_rpow_mul_iff_edradial {N : ℕ} (hN : 1 < N) {w : ℝ → ℝ}
    {r y : ℝ} (hr : 0 < r) (hw : DifferentiableAt ℝ w r) :
    HasDerivAt (fun s ↦ s ^ (N - 1) * w s) (-(r ^ (N - 1) * y)) r ↔
      deriv w r + ((N - 1 : ℝ) / r) * w r = -y := by
  have hN1 : 1 ≤ N - 1 := Nat.le_sub_one_of_lt hN
  have hmul : HasDerivAt (fun s ↦ s ^ (N - 1) * w s)
      (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1) * w r + r ^ (N - 1) * deriv w r) r :=
    (hasDerivAt_pow (N - 1) r).mul hw.hasDerivAt
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN.le, Nat.cast_one]
  have hpow_eq : r ^ (N - 1) = r * r ^ (N - 1 - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ']
  have hderiv_eq : ((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1) * w r + r ^ (N - 1) * deriv w r =
      r ^ (N - 1) * (deriv w r + ((N - 1 : ℝ) / r) * w r) := by
    rw [hcast, mul_add, add_comm (r ^ (N - 1) * deriv w r), hpow_eq]
    congr 1; field_simp [hr.ne']
  constructor
  · intro h
    have heq := hmul.unique h
    rw [hderiv_eq] at heq
    exact mul_left_cancel₀ (pow_ne_zero _ hr.ne') (heq.trans (by ring))
  · intro h
    exact hmul.congr_deriv (by rw [hderiv_eq, h]; ring)

/-- Equivalence between the divergence-form ODE in `IsRadialODESol` and the expanded radial
equation `(\varphi(u'))' + ((N - 1) / r) \varphi(u') = -\lambda f(u)` for `1 < N`. -/
theorem isRadialODESol_iff_edradial {N : ℕ} (hN : 1 < N) (ϕ f : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) :
    IsRadialODESol N ϕ f lam u ↔
      ContDiffOn ℝ 1 u (Set.Icc 0 1) ∧
        ContDiffOn ℝ 1 (fun r ↦ phiProd ϕ (deriv u r)) (Set.Ioo 0 1) ∧
        (∀ r ∈ Set.Ioo 0 1,
          deriv (fun s ↦ phiProd ϕ (deriv u s)) r +
            ((N - 1 : ℝ) / r) * phiProd ϕ (deriv u r) = -(lam * f (u r))) ∧
        derivWithin u (Set.Icc 0 1) 0 = 0 ∧ u 1 = 0 := by
  rw [isRadialODESol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hcd ↦ ?_
  refine and_congr_left fun _ ↦ forall₂_congr fun r hr ↦ ?_
  exact hasDerivAt_rpow_mul_iff_edradial hN hr.1
    (((hcd.differentiableOn one_ne_zero) r hr).differentiableAt (isOpen_Ioo.mem_nhds hr))

/-! ### Integral Representation `\eqref{form_int_u'}` -/

private lemma rpow_mul_phiProd_deriv_eq_neg_integral_Ioo {N : ℕ} {ϕ f : ℝ → ℝ}
    {lam : ℝ} {u : ℝ → ℝ} (hN : 1 < N) (hϕ : Continuous ϕ) (hu_cd : ContDiffOn ℝ 1 u (Set.Ico 0 1))
    (hode : ∀ r ∈ Set.Ioo 0 1, HasDerivAt (fun s ↦ s ^ (N - 1) * phiProd ϕ (deriv u s))
      (-(r ^ (N - 1) * (lam * f (u r)))) r)
    (hu0 : derivWithin u (Set.Ico 0 1) 0 = 0) (hfu : ContinuousOn (f ∘ u) (Set.Icc 0 1))
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    r ^ (N - 1) * phiProd ϕ (deriv u r) = -∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t) := by
  let F : ℝ → ℝ := fun s ↦ s ^ (N - 1) * phiProd ϕ (deriv u s)
  let g : ℝ → ℝ := fun t ↦ -(lam * t ^ (N - 1) * f (u t))
  have hderiv : ∀ s ∈ Set.Ioo 0 r, HasDerivAt F (g s) s := fun s hs ↦ by
    simpa only [F, g, mul_assoc, mul_left_comm] using hode s ⟨hs.1, hs.2.trans hr.2⟩
  have hint : IntervalIntegrable g MeasureTheory.volume 0 r :=
    ((((continuous_const.mul (continuous_pow (N - 1))).continuousOn).mul
      (hfu.mono (Set.Icc_subset_Icc_right hr.2.le))).neg).intervalIntegrable_of_Icc hr.1.le
  have hcont_du := hu_cd.continuousOn_derivWithin (uniqueDiffOn_Ico 0 1) le_rfl
  have hφ_cont : Continuous (phiProd ϕ) := by
    rw [funext (phiProd_def ϕ)]; exact hϕ.mul continuous_id
  have hF_0 : Filter.Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hpow_0 : Filter.Tendsto (fun s : ℝ ↦ s ^ (N - 1)) (𝓝[>] 0) (𝓝 0) := by
      have ht := ((continuous_pow (N - 1)).continuousAt (x := (0 : ℝ))).tendsto
      rw [zero_pow (Nat.sub_ne_zero_of_lt hN)] at ht; exact ht.mono_left nhdsWithin_le_nhds
    have hdu_0 : Filter.Tendsto (fun s ↦ derivWithin u (Set.Ico 0 1) s) (𝓝[>] 0) (𝓝 0) := by
      have ht := (hcont_du 0 (Set.left_mem_Ico.mpr zero_lt_one)).tendsto; rw [hu0] at ht
      have hsub := inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)
      exact ht.mono_left (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset hsub fun s hs ↦ ⟨hs.1.le, hs.2⟩))
    have hphi_0 : Filter.Tendsto (fun s ↦ phiProd ϕ (derivWithin u (Set.Ico 0 1) s))
        (𝓝[>] 0) (𝓝 0) := by
      have hc := (hφ_cont.continuousAt (x := (0 : ℝ))).tendsto.comp hdu_0; rwa [phiProd_zero] at hc
    have hprod := hpow_0.mul hphi_0; rw [mul_zero] at hprod; refine hprod.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds zero_lt_one)] with s hs
    have hs_mem : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hdiff := ((hu_cd.differentiableOn one_ne_zero) s hs_mem).differentiableAt
      (Ico_mem_nhds hs.1 hs.2)
    simp only [F, hdiff.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 1) s hs_mem)]
  have hF_r : Filter.Tendsto F (𝓝[<] r) (𝓝 (F r)) :=
    ((hode r hr).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr.1 hderiv hint hF_0 hF_r
  rw [sub_zero] at hftc; change ∫ t in (0 : ℝ)..r, -(lam * t ^ (N - 1) * f (u t)) = F r at hftc
  rw [intervalIntegral.integral_neg] at hftc; exact hftc.symm

private lemma continuousOn_primitive_prod {N : ℕ} {f u : ℝ → ℝ} {lam : ℝ}
    (hfu : ContinuousOn (f ∘ u) (Set.Icc 0 1)) :
    ContinuousOn (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, lam * t ^ (N - 1) * f (u t)) (Set.Icc 0 1) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ lam * t ^ (N - 1) * f (u t))
      MeasureTheory.volume 0 1 := (((continuous_const.mul
    (continuous_pow (N - 1))).continuousOn).mul hfu).intervalIntegrable_of_Icc zero_le_one
  simpa only [Set.uIcc_of_le zero_le_one] using
    intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc

namespace IsRadialODESol

/-- Integrated radial ODE identity on `(0, 1]`:
`r ^ (N - 1) * phiProd ϕ (derivWithin u (Icc 0 1) r)` equals
`-∫ t in 0..r, lam * t ^ (N - 1) * f (u t)`. -/
theorem rpow_mul_phiProd_deriv_eq_neg_integral {N : ℕ} {ϕ f : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESol N ϕ f lam u) (hN : 1 < N) (hϕ : Continuous ϕ)
    (hfu : ContinuousOn (f ∘ u) (Set.Icc 0 1)) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    r ^ (N - 1) * phiProd ϕ (derivWithin u (Set.Icc 0 1) r) =
      -∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t) := by
  have hu_cd_Ico := hu.contDiffOn.mono Set.Ico_subset_Icc_self
  have hu0_Ico : derivWithin u (Set.Ico 0 1) 0 = 0 := by
    have h0 : HasDerivWithinAt u 0 (Set.Icc 0 1) 0 := by
      simpa only [hu.derivWithin_zero] using
        hu.hasDerivWithinAt_of_mem_Icc (Set.left_mem_Icc.mpr zero_le_one)
    exact (h0.mono Set.Ico_subset_Icc_self).derivWithin
      ((uniqueDiffOn_Ico 0 1) 0 (Set.left_mem_Ico.mpr zero_lt_one))
  have hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      s ^ (N - 1) * phiProd ϕ (derivWithin u (Set.Icc 0 1) s) =
        -∫ t in (0 : ℝ)..s, lam * t ^ (N - 1) * f (u t) := fun s hs ↦ by
    rw [hu.derivWithin_eq_deriv_of_mem_Ioo hs]
    exact rpow_mul_phiProd_deriv_eq_neg_integral_Ioo hN hϕ hu_cd_Ico
      (fun r hr ↦ hu.hasDerivAt_ode hr) hu0_Ico hfu hs
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · have hφ_cont : Continuous (phiProd ϕ) := by
      rw [funext (phiProd_def ϕ)]; exact hϕ.mul continuous_id
    have hlhs_cont := (continuous_pow (N - 1)).continuousOn.mul
      (hφ_cont.comp_continuousOn hu.continuousOn_derivWithin)
    have hrhs_cont := (continuousOn_primitive_prod (N := N) (lam := lam) hfu).neg
    have hne : (𝓝[Set.Ioo (0 : ℝ) 1] 1).NeBot := by
      rw [mem_closure_iff_nhdsWithin_neBot.symm]
      exact closure_Ioo (zero_ne_one (α := ℝ)) ▸ Set.right_mem_Icc.mpr zero_le_one
    have htend_lhs := (hlhs_cont 1 (Set.right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
    have htend_rhs := (hrhs_cont 1 (Set.right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
    refine tendsto_nhds_unique htend_lhs (htend_rhs.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using (hIoo s hs).symm
  · exact hIoo r ⟨hr.1, hr1⟩

/-- Integral representation on `(0, 1]` for `derivWithin u (Set.Icc 0 1) r` when `1 < N`,
`IsPhiWeight p c₁ c₂ ϕ`, and `f ∘ u` is continuous on `[0, 1]`. -/
theorem derivWithin_eq_neg_phiProdInv_integral {N : ℕ} {p c₁ c₂ : ℝ} {ϕ f : ℝ → ℝ}
    {lam : ℝ} {u : ℝ → ℝ} (hu : IsRadialODESol N ϕ f lam u) (hN : 1 < N)
    (hϕ : IsPhiWeight p c₁ c₂ ϕ) (hfu : ContinuousOn (f ∘ u) (Set.Icc 0 1))
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    derivWithin u (Set.Icc 0 1) r =
      -phiProdInv hϕ ((r ^ (N - 1))⁻¹ * ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t)) := by
  have hid := hu.rpow_mul_phiProd_deriv_eq_neg_integral hN hϕ.continuous hfu hr
  have hphi_eq : phiProd ϕ (derivWithin u (Set.Icc 0 1) r) =
      -((r ^ (N - 1))⁻¹ * ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t)) := by
    calc phiProd ϕ (derivWithin u (Set.Icc 0 1) r)
        = (r ^ (N - 1))⁻¹ * (r ^ (N - 1) * phiProd ϕ (derivWithin u (Set.Icc 0 1) r)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.1.ne'), one_mul]
      _ = -((r ^ (N - 1))⁻¹ * ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t)) := by rw [hid]; ring
  have hinv := congrArg (phiProdInv hϕ) hphi_eq
  rwa [phiProdInv_phiProd hϕ, phiProdInv_neg hϕ] at hinv

/-- Interior integral representation on `(0, 1)` for `deriv u r` when `1 < N`,
`IsPhiWeight p c₁ c₂ ϕ`, and `f ∘ u` is continuous on `[0, 1]`. -/
theorem deriv_eq_neg_phiProdInv_integral {N : ℕ} {p c₁ c₂ : ℝ} {ϕ f : ℝ → ℝ}
    {lam : ℝ} {u : ℝ → ℝ} (hu : IsRadialODESol N ϕ f lam u) (hN : 1 < N)
    (hϕ : IsPhiWeight p c₁ c₂ ϕ) (hfu : ContinuousOn (f ∘ u) (Set.Icc 0 1))
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    deriv u r =
      -phiProdInv hϕ ((r ^ (N - 1))⁻¹ * ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t)) := by
  rw [← hu.derivWithin_eq_deriv_of_mem_Ioo hr]
  exact hu.derivWithin_eq_neg_phiProdInv_integral hN hϕ hfu (Set.Ioo_subset_Ioc_self hr)

/-- Integrated radial ODE identity on `(0, 1]` under `ContinuousOn f (Set.Ici 0)` and
`∀ s ∈ Set.Icc 0 1, 0 ≤ u s`. -/
theorem rpow_mul_phiProd_deriv_eq_neg_integral_of_nonneg {N : ℕ} {ϕ f : ℝ → ℝ} {lam : ℝ}
    {u : ℝ → ℝ} (hu : IsRadialODESol N ϕ f lam u) (hN : 1 < N) (hϕ : Continuous ϕ)
    (hf : ContinuousOn f (Set.Ici 0)) (hu_nn : ∀ s ∈ Set.Icc 0 1, 0 ≤ u s)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    r ^ (N - 1) * phiProd ϕ (derivWithin u (Set.Icc 0 1) r) =
      -∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t) :=
  hu.rpow_mul_phiProd_deriv_eq_neg_integral hN hϕ (hf.comp hu.continuousOn hu_nn) hr

/-- Integral representation on `(0, 1]` for `derivWithin u (Set.Icc 0 1) r` under
`ContinuousOn f (Set.Ici 0)` and `∀ s ∈ Set.Icc 0 1, 0 ≤ u s`. -/
theorem derivWithin_eq_neg_phiProdInv_integral_of_nonneg {N : ℕ} {p c₁ c₂ : ℝ} {ϕ f : ℝ → ℝ}
    {lam : ℝ} {u : ℝ → ℝ} (hu : IsRadialODESol N ϕ f lam u) (hN : 1 < N)
    (hϕ : IsPhiWeight p c₁ c₂ ϕ) (hf : ContinuousOn f (Set.Ici 0))
    (hu_nn : ∀ s ∈ Set.Icc 0 1, 0 ≤ u s) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    derivWithin u (Set.Icc 0 1) r =
      -phiProdInv hϕ ((r ^ (N - 1))⁻¹ * ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t)) :=
  hu.derivWithin_eq_neg_phiProdInv_integral hN hϕ (hf.comp hu.continuousOn hu_nn) hr

/-- Interior integral representation on `(0, 1)` for `deriv u r` under
`ContinuousOn f (Set.Ici 0)` and `∀ s ∈ Set.Icc 0 1, 0 ≤ u s`. -/
theorem deriv_eq_neg_phiProdInv_integral_of_nonneg {N : ℕ} {p c₁ c₂ : ℝ} {ϕ f : ℝ → ℝ}
    {lam : ℝ} {u : ℝ → ℝ} (hu : IsRadialODESol N ϕ f lam u) (hN : 1 < N)
    (hϕ : IsPhiWeight p c₁ c₂ ϕ) (hf : ContinuousOn f (Set.Ici 0))
    (hu_nn : ∀ s ∈ Set.Icc 0 1, 0 ≤ u s) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    deriv u r =
      -phiProdInv hϕ ((r ^ (N - 1))⁻¹ * ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t)) :=
  hu.deriv_eq_neg_phiProdInv_integral hN hϕ (hf.comp hu.continuousOn hu_nn) hr

end IsRadialODESol

namespace IsPositiveRadialODESol

/-- Integrated radial ODE identity on `(0, 1]` for a positive radial ODE solution. -/
theorem rpow_mul_phiProd_deriv_eq_neg_integral {N : ℕ} {ϕ f : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveRadialODESol N ϕ f lam u) (hN : 1 < N) (hϕ : Continuous ϕ)
    (hf : ContinuousOn f (Set.Ici 0)) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    r ^ (N - 1) * phiProd ϕ (derivWithin u (Set.Icc 0 1) r) =
      -∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t) :=
  hu.toODESol.rpow_mul_phiProd_deriv_eq_neg_integral_of_nonneg hN hϕ hf
    (fun _ hs ↦ hu.nonneg_of_mem_Icc hs) hr

/-- Integral representation on `(0, 1]` for `derivWithin u (Set.Icc 0 1) r` along a positive
radial ODE solution. -/
theorem derivWithin_eq_neg_phiProdInv_integral {N : ℕ} {p c₁ c₂ : ℝ} {ϕ f : ℝ → ℝ}
    {lam : ℝ} {u : ℝ → ℝ} (hu : IsPositiveRadialODESol N ϕ f lam u) (hN : 1 < N)
    (hϕ : IsPhiWeight p c₁ c₂ ϕ) (hf : ContinuousOn f (Set.Ici 0)) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    derivWithin u (Set.Icc 0 1) r =
      -phiProdInv hϕ ((r ^ (N - 1))⁻¹ * ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t)) :=
  hu.toODESol.derivWithin_eq_neg_phiProdInv_integral_of_nonneg hN hϕ hf
    (fun _ hs ↦ hu.nonneg_of_mem_Icc hs) hr

/-- Interior integral representation on `(0, 1)` for `deriv u r` along a positive radial ODE
solution. -/
theorem deriv_eq_neg_phiProdInv_integral {N : ℕ} {p c₁ c₂ : ℝ} {ϕ f : ℝ → ℝ}
    {lam : ℝ} {u : ℝ → ℝ} (hu : IsPositiveRadialODESol N ϕ f lam u) (hN : 1 < N)
    (hϕ : IsPhiWeight p c₁ c₂ ϕ) (hf : ContinuousOn f (Set.Ici 0)) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    deriv u r =
      -phiProdInv hϕ ((r ^ (N - 1))⁻¹ * ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t)) :=
  hu.toODESol.deriv_eq_neg_phiProdInv_integral_of_nonneg hN hϕ hf
    (fun _ hs ↦ hu.nonneg_of_mem_Icc hs) hr

end IsPositiveRadialODESol

/-! ### Radial `phiLaplacian` Trace Identity and PDE–ODE Correspondence -/

/-- Trace of the radial flux Jacobian `radialFluxDeriv a b x` away from the origin:
`tr(radialFluxDeriv a b x) = a + (dim E - 1) * b`. -/
theorem trace_radialFluxDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a b : ℝ) {x : E} (hx : x ≠ 0) :
    LinearMap.trace ℝ E (radialFluxDeriv a b x : E →ₗ[ℝ] E) =
      a + ((Module.finrank ℝ E : ℝ) - 1) * b := by
  let φ : E →ₗ[ℝ] ℝ := ((a - b) / ‖x‖ ^ 2) • (innerSL ℝ x : E →ₗ[ℝ] ℝ)
  have hlin : (radialFluxDeriv a b x : E →ₗ[ℝ] E) = b • LinearMap.id + φ.smulRight x := by
    ext h
    simp only [ContinuousLinearMap.coe_coe, radialFluxDeriv_apply_of_ne_zero a b hx,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      φ, innerSL_apply_apply, smul_eq_mul]
  have hφx : φ x = a - b := by
    simp only [φ, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul]
    field_simp [norm_ne_zero_iff.mpr hx]
  rw [hlin, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, smul_eq_mul, hφx]
  ring

private lemma gradient_radial_of_eventuallyEq {N : ℕ} {U : EuclideanSpace ℝ (Fin N) → ℝ}
    {u : ℝ → ℝ} {u' : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0)
    (hU : U =ᶠ[𝓝 x] fun y ↦ u ‖y‖) (hu : HasDerivAt u u' ‖x‖) :
    gradient U x = (u' / ‖x‖) • x := by
  have hnorm_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (TauCeti.hasFDerivAt_norm_of_ne hx).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hcomp := hu.comp_hasGradientAt hnorm_grad
  have hU_grad : HasGradientAt U ((u' / ‖x‖) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasGradientAt_iff_hasFDerivAt.mp hcomp).congr_of_eventuallyEq hU).congr_fderiv ?_
    ext v; simp [smul_smul, div_eq_mul_inv]
  exact hU_grad.gradient

private lemma phi_norm_smul_eq_phiProd_smul {N : ℕ} {ϕ : ℝ → ℝ} (hϕ : Function.Even ϕ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (a : ℝ) :
    ϕ ‖(a / ‖x‖) • x‖ • ((a / ‖x‖) • x) = (phiProd ϕ a / ‖x‖) • x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : ‖(a / ‖x‖) • x‖ = |a| := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnx, div_mul_cancel₀ _ hnx.ne']
  have hϕ_abs : ϕ |a| = ϕ a := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha, hϕ a]
  rw [hnorm, hϕ_abs, smul_smul, phiProd_def, mul_div_assoc']

/-- Radial `phiLaplacian` formula away from the origin: if `U` agrees locally near `x ≠ 0` with
`y ↦ u ‖y‖`, `ϕ` is even, `u` has derivative `u'` near `‖x‖`, and `r ↦ phiProd ϕ (u' r)` has
derivative `w'` at `‖x‖`, then
`phiLaplacian ϕ U x = w' + ((N - 1 : ℝ) / ‖x‖) * phiProd ϕ (u' ‖x‖)`. -/
theorem phiLaplacian_radial {N : ℕ} {ϕ u u' : ℝ → ℝ} {U : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {w' : ℝ} (hx : x ≠ 0)
    (hU : U =ᶠ[𝓝 x] fun y ↦ u ‖y‖) (hϕ : Function.Even ϕ)
    (hu : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt u (u' r) r)
    (hw : HasDerivAt (fun r ↦ phiProd ϕ (u' r)) w' ‖x‖) :
    phiLaplacian ϕ U x = w' + ((N - 1 : ℝ) / ‖x‖) * phiProd ϕ (u' ‖x‖) := by
  have hflux_ev : (fun y ↦ ϕ ‖gradient U y‖ • gradient U y) =ᶠ[𝓝 x]
      radialFlux (fun r ↦ phiProd ϕ (u' r)) := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr hU, eventually_ne_nhds hx,
      continuous_norm.continuousAt.eventually hu] with y hy_U hy_ne hy_u
    rw [gradient_radial_of_eventuallyEq hy_ne hy_U hy_u,
      phi_norm_smul_eq_phiProd_smul hϕ hy_ne (u' ‖y‖),
      radialFlux_apply_of_ne_zero _ hy_ne]
  have hfd_eq : fderiv ℝ (fun y ↦ ϕ ‖gradient U y‖ • gradient U y) x =
      radialFluxDeriv w' (phiProd ϕ (u' ‖x‖) / ‖x‖) x :=
    (hflux_ev.fderiv_eq).trans (hasFDerivAt_radialFlux_of_ne_zero hx hw).fderiv
  rw [phiLaplacian_apply, TauCeti.PDE.pointwiseDiv_apply, hfd_eq,
    trace_radialFluxDeriv _ _ hx, finrank_euclideanSpace_fin]
  ring

/-- Canonical unit vector `e₀ = (1, 0, ..., 0)` in `EuclideanSpace ℝ (Fin N)` for `1 < N`. -/
noncomputable def unitVec (N : ℕ) (hN : 1 < N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single ⟨0, lt_trans zero_lt_one hN⟩ (1 : ℝ)
/-- Defining formula for `PhiLaplace.unitVec`. -/
theorem unitVec_def (N : ℕ) (hN : 1 < N) :
    unitVec N hN = EuclideanSpace.single ⟨0, lt_trans zero_lt_one hN⟩ (1 : ℝ) := rfl
@[simp, grind =]
theorem norm_unitVec (N : ℕ) (hN : 1 < N) : ‖unitVec N hN‖ = 1 := by simp [unitVec_def]
/-- The canonical unit vector `unitVec N hN` is nonzero. -/
theorem unitVec_ne_zero (N : ℕ) (hN : 1 < N) : unitVec N hN ≠ 0 := by
  intro h; have hnorm : ‖unitVec N hN‖ = 0 := by rw [h, norm_zero]
  exact one_ne_zero ((norm_unitVec N hN).symm.trans hnorm)
private lemma norm_smul_unitVec_of_nonneg {N : ℕ} (hN : 1 < N) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • unitVec N hN‖ = r := by rw [norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg hr]
private lemma smul_unitVec_ne_zero {N : ℕ} (hN : 1 < N) {r : ℝ} (hr : 0 < r) :
    r • unitVec N hN ≠ 0 := fun h0 ↦
  hr.ne' ((norm_smul_unitVec_of_nonneg hN hr.le).symm.trans (by rw [h0, norm_zero]))

private lemma contDiffOn_Icc_of_hasDerivAt_Ico_and_cont_ext {u v : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 1)) (hv_cont : ContinuousOn v (Set.Icc 0 1))
    (huv : ∀ r ∈ Set.Ico (0 : ℝ) 1, HasDerivAt u (v r) r) :
    ContDiffOn ℝ 1 u (Set.Icc 0 1) ∧
      ∀ r ∈ Set.Icc (0 : ℝ) 1, derivWithin u (Set.Icc 0 1) r = v r := by
  have hd : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u (v r) (Set.Icc 0 1) r := by
    intro r hr
    rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousWithinAt_iff.mp (hv_cont 1 (Set.right_mem_Icc.mpr zero_le_one)) ε hε
      refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun s hs hdist ↦ ?_⟩
      have hs0 : 0 ≤ s := hs.1.1; have hs1 : s < 1 := lt_of_le_of_ne hs.1.2 hs.2
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u v hs1
        (hu_cont.mono (Set.Icc_subset_Icc_left hs0))
        (fun c hc ↦ huv c ⟨le_trans hs0 hc.1.le, hc.2⟩)
      have hc_dist : dist c 1 < δ := by
        have hsd : dist s 1 < δ := lt_of_lt_of_le hdist (min_le_left δ 1)
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs1)] at hsd; linarith [hc.1]
      have hslope_eq : slope u 1 s = v c := by
        rw [slope_def_field, hslope]; field_simp [(sub_pos.mpr hs1).ne', (sub_neg.mpr hs1).ne]; ring
      rw [hslope_eq]; exact hδ ⟨le_trans hs0 hc.1.le, hc.2.le⟩ hc_dist
    · exact (huv r ⟨hr.1, hr1⟩).hasDerivWithinAt
  have hdw : ∀ r ∈ Set.Icc (0 : ℝ) 1, derivWithin u (Set.Icc 0 1) r = v r := fun r hr ↦
    (hd r hr).derivWithin ((uniqueDiffOn_Icc zero_lt_one) r hr)
  refine ⟨?_, hdw⟩
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  exact ⟨fun r hr ↦ (hd r hr).differentiableWithinAt, hv_cont.congr fun r hr ↦ hdw r hr⟩

private lemma continuousOn_flux_profile {N : ℕ} {p c₁ c₂ : ℝ} {ϕ f u : ℝ → ℝ} {lam : ℝ}
    (hϕ : IsPhiWeight p c₁ c₂ ϕ) (hfu_cont : ContinuousOn (f ∘ u) (Set.Icc 0 1)) :
    ContinuousOn (fun s : ℝ ↦
      -phiProdInv hϕ ((s ^ (N - 1))⁻¹ * ∫ t in (0 : ℝ)..s, lam * t ^ (N - 1) * f (u t)))
      (Set.Ioc 0 1) := by
  have hint_cont := continuousOn_primitive_prod (N := N) (lam := lam) hfu_cont
  have hpow_inv_cont : ContinuousOn (fun s : ℝ ↦ (s ^ (N - 1))⁻¹) (Set.Ioc 0 1) :=
    fun s hs ↦ ((continuous_pow (N - 1)).continuousAt.inv₀
      (pow_ne_zero _ hs.1.ne')).continuousWithinAt
  exact ((continuous_phiProdInv hϕ).comp_continuousOn
    (hpow_inv_cont.mul (hint_cont.mono Set.Ioc_subset_Icc_self))).neg

namespace IsRadialPDESol

/-- Every radial PDE solution `U` on the unit ball in `ℝ^N` (`1 < N`) that is nonnegative on
`B_1(0)` induces a radial ODE solution `r ↦ U (r • unitVec N hN)` on `[0, 1]`, with automatic
`C^1([0, 1])` boundary regularity at `r = 1`. -/
theorem toODE {N : ℕ} {p c₁ c₂ : ℝ} {ϕ f : ℝ → ℝ} {lam : ℝ}
    {U : EuclideanSpace ℝ (Fin N) → ℝ}
    (hU : IsRadialPDESol N ϕ f lam U) (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf : ContinuousOn f (Set.Ici 0)) (hU_nn : ∀ x ∈ Metric.ball 0 1, 0 ≤ U x) :
    IsRadialODESol N ϕ f lam (fun r ↦ U (r • unitVec N hN)) := by
  let e₀ := unitVec N hN
  let u : ℝ → ℝ := fun r ↦ U (r • e₀)
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun r ↦ r • e₀
  have he₀_norm : ‖e₀‖ = 1 := norm_unitVec N hN
  have hrad_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, U y = u ‖y‖ := fun y hy ↦ by
    have hy_cl : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      Metric.ball_subset_closedBall hy
    have hny : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hγ_cl : ‖y‖ • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul_unitVec_of_nonneg hN (norm_nonneg y)]
      exact hny.le
    exact hU.eq_of_norm_eq hy_cl hγ_cl (by rw [norm_smul_unitVec_of_nonneg hN (norm_nonneg y)])
  have hrad_nhds : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      U =ᶠ[𝓝 x] fun y ↦ u ‖y‖ := fun x hx ↦
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) hrad_ball
  have hu_even : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, u (-r) = u r := fun r hr ↦ by
    have hneg_cl : (-r) • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he₀_norm, mul_one,
        Real.norm_eq_abs, abs_neg]
      exact (abs_lt.mpr hr).le
    have hpos_cl : r • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he₀_norm, mul_one,
        Real.norm_eq_abs]
      exact (abs_lt.mpr hr).le
    exact hU.eq_of_norm_eq hneg_cl hpos_cl (by simp [norm_smul])
  have hγ_cd : ContDiff ℝ 1 γ := contDiff_id.smul contDiff_const
  have hγ_maps_ball : Set.MapsTo γ (Set.Ioo (-1) 1) (Metric.ball 0 1) := fun r hr ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    simpa only [γ, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs] using abs_lt.mpr hr
  have hu_Ioo11 : ContDiffOn ℝ 1 u (Set.Ioo (-1) 1) :=
    hU.contDiffOn.comp hγ_cd.contDiffOn hγ_maps_ball
  have hu_Ico : ContDiffOn ℝ 1 u (Set.Ico 0 1) :=
    hu_Ioo11.mono fun _ hr ↦ ⟨by linarith [hr.1], hr.2⟩
  have hu_diff_Ioo11 : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt u (deriv u r) r := fun r hr ↦
    (((hu_Ioo11.differentiableOn one_ne_zero) r hr).differentiableAt
      (isOpen_Ioo.mem_nhds hr)).hasDerivAt
  have hu0_deriv : deriv u 0 = 0 := by
    have h0 := hu_diff_Ioo11 0 ⟨by norm_num, zero_lt_one⟩
    have h0_neg : HasDerivAt u (deriv u (-0)) (-0) := by simpa only [neg_zero] using h0
    have hneg_ev : (fun r ↦ u (-r)) =ᶠ[𝓝 (0 : ℝ)] u :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by norm_num, zero_lt_one⟩) hu_even
    have hneg : HasDerivAt u (-(deriv u 0)) 0 :=
      ((h0_neg.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv
        (by simp)).congr_of_eventuallyEq hneg_ev.symm
    linarith [h0.unique hneg]
  have hu0_Ico : derivWithin u (Set.Ico 0 1) 0 = 0 := by
    have h0 := (hu_diff_Ioo11 0 ⟨by norm_num, zero_lt_one⟩).hasDerivWithinAt (s := Set.Ico 0 1)
    rw [h0.derivWithin ((uniqueDiffOn_Ico 0 1) 0 (Set.left_mem_Ico.mpr zero_lt_one)), hu0_deriv]
  have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
    hU.continuousOn.comp hγ_cd.continuous.continuousOn fun r hr ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_smul_unitVec_of_nonneg hN hr.1).le.trans hr.2
  have hu_eval_one : u 1 = 0 := hU.boundary_eq_zero
    (by rw [Metric.mem_sphere, dist_zero_right, one_smul, he₀_norm])
  have hfu_cont : ContinuousOn (f ∘ u) (Set.Icc 0 1) := hf.comp hu_cont fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · simp [hu_eval_one]
    · exact hU_nn (γ r) (by
        rw [Metric.mem_ball, dist_zero_right]
        exact (norm_smul_unitVec_of_nonneg hN hr.1).trans_lt hr1)
  have hu_phiProd_cd : ContDiffOn ℝ 1 (fun r ↦ phiProd ϕ (deriv u r)) (Set.Ioo 0 1) := by
    let V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun x ↦ ϕ ‖gradient U x‖ • gradient U x
    have hγ_maps_punct : Set.MapsTo γ (Set.Ioo 0 1) (Metric.ball 0 1 \ {0}) := fun r hr ↦
      ⟨hγ_maps_ball ⟨by linarith [hr.1], hr.2⟩, smul_unitVec_ne_zero hN hr.1⟩
    have hcomp_cd : ContDiffOn ℝ 1 (fun r ↦ ⟪e₀, V (γ r)⟫_ℝ) (Set.Ioo 0 1) :=
      (innerSL ℝ e₀).contDiff.comp_contDiffOn
        ((hU.contDiffOn_flux.comp hγ_cd.contDiffOn hγ_maps_punct).congr fun _ _ ↦ rfl)
    refine hcomp_cd.congr fun r hr ↦ ?_
    have hx_ne : γ r ≠ 0 := smul_unitVec_ne_zero hN hr.1
    have hx_ball : γ r ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      hγ_maps_ball ⟨by linarith [hr.1], hr.2⟩
    have hnorm_γ : ‖γ r‖ = r := norm_smul_unitVec_of_nonneg hN hr.1.le
    have hu_at : HasDerivAt u (deriv u ‖γ r‖) ‖γ r‖ := by
      rw [hnorm_γ]; exact hu_diff_Ioo11 r ⟨by linarith [hr.1], hr.2⟩
    have hgrad : gradient U (γ r) = (deriv u r / ‖γ r‖) • γ r := by
      simpa only [hnorm_γ] using
        gradient_radial_of_eventuallyEq hx_ne (hrad_nhds (γ r) hx_ball) hu_at
    have hV : V (γ r) = (phiProd ϕ (deriv u r) / r) • γ r := by
      change ϕ ‖gradient U (γ r)‖ • gradient U (γ r) = _
      rw [hgrad]
      simpa only [hnorm_γ] using phi_norm_smul_eq_phiProd_smul hϕ.even hx_ne (deriv u r)
    change phiProd ϕ (deriv u r) = ⟪e₀, V (γ r)⟫_ℝ
    rw [hV, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm,
      one_pow, mul_one, div_mul_cancel₀ _ hr.1.ne']
  have hode : ∀ r ∈ Set.Ioo 0 1,
      HasDerivAt (fun s ↦ s ^ (N - 1) * phiProd ϕ (deriv u s))
        (-(r ^ (N - 1) * (lam * f (u r)))) r := by
    intro r hr
    have hx_ne : γ r ≠ 0 := smul_unitVec_ne_zero hN hr.1
    have hx_ball : γ r ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      hγ_maps_ball ⟨by linarith [hr.1], hr.2⟩
    have hnorm_γ : ‖γ r‖ = r := norm_smul_unitVec_of_nonneg hN hr.1.le
    have hu_ev : ∀ᶠ s in 𝓝 ‖γ r‖, HasDerivAt u (deriv u s) s := by
      rw [hnorm_γ]
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      exact hu_diff_Ioo11 s ⟨by linarith [hs.1], hs.2⟩
    have hw_diff : DifferentiableAt ℝ (fun s ↦ phiProd ϕ (deriv u s)) r :=
      ((hu_phiProd_cd.differentiableOn one_ne_zero) r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
    have hw : HasDerivAt (fun s ↦ phiProd ϕ (deriv u s))
        (deriv (fun s ↦ phiProd ϕ (deriv u s)) ‖γ r‖) ‖γ r‖ := by
      simpa only [hnorm_γ] using hw_diff.hasDerivAt
    have hlap := phiLaplacian_radial hx_ne (hrad_nhds (γ r) hx_ball) hϕ.even hu_ev hw
    have hpde := hU.pde_eq (x := γ r) ⟨hx_ball, hx_ne⟩
    have hU_eq : U (γ r) = u r := rfl
    rw [hnorm_γ] at hlap; rw [hU_eq] at hpde
    exact (hasDerivAt_rpow_mul_iff_edradial hN hr.1 hw_diff).mpr (by linarith)
  let v : ℝ → ℝ := fun r ↦ if r = 0 then 0 else
    -phiProdInv hϕ ((r ^ (N - 1))⁻¹ * ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t))
  have hv_eq_deriv : ∀ r ∈ Set.Ico (0 : ℝ) 1, v r = deriv u r := by
    intro r hr; rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simp [v, hu0_deriv]
    · have hid := rpow_mul_phiProd_deriv_eq_neg_integral_Ioo hN hϕ.continuous hu_Ico hode
        hu0_Ico hfu_cont ⟨hr0, hr.2⟩
      have hphi_eq : phiProd ϕ (deriv u r) =
          -((r ^ (N - 1))⁻¹ * ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t)) := by
        calc phiProd ϕ (deriv u r)
            = (r ^ (N - 1))⁻¹ * (r ^ (N - 1) * phiProd ϕ (deriv u r)) := by
              rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr0.ne'), one_mul]
          _ = -((r ^ (N - 1))⁻¹ * ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t)) := by
              rw [hid]; ring
      have hinv := congrArg (phiProdInv hϕ) hphi_eq
      rw [phiProdInv_phiProd hϕ, phiProdInv_neg hϕ] at hinv; simp [v, hr0.ne', hinv]
  have hv_cont : ContinuousOn v (Set.Icc 0 1) := by
    intro r hr; rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · have hcont_du := hu_Ico.continuousOn_derivWithin (uniqueDiffOn_Ico 0 1) le_rfl 0
        (Set.left_mem_Ico.mpr zero_lt_one)
      refine (hcont_du.congr_of_eventuallyEq ?_ ?_).mono_of_mem_nhdsWithin ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hd_s := hu_diff_Ioo11 s ⟨by linarith [hs.1], hs.2⟩
        rw [hv_eq_deriv s hs, hd_s.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 1) s hs)]
      · rw [hv_eq_deriv 0 (Set.left_mem_Ico.mpr zero_lt_one), hu0_deriv, hu0_Ico]
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with s hs1 hs2 using ⟨hs2.1, hs1⟩
    · refine ((continuousOn_flux_profile (N := N) (lam := lam) hϕ hfu_cont r
          ⟨hr0, hr.2⟩).congr_of_eventuallyEq ?_ ?_).mono_of_mem_nhdsWithin ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs using by simp [v, hs.1.ne']
      · simp [v, hr0.ne']
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr0), self_mem_nhdsWithin]
          with s hs1 hs2 using ⟨hs1, hs2.2⟩
  obtain ⟨hu_cd_Icc, hdw_Icc⟩ := contDiffOn_Icc_of_hasDerivAt_Ico_and_cont_ext hu_cont hv_cont
    fun r hr ↦ by rw [hv_eq_deriv r hr]; exact hu_diff_Ioo11 r ⟨by linarith [hr.1], hr.2⟩
  exact ⟨hu_cd_Icc, hu_phiProd_cd, hode,
    by simpa [v] using hdw_Icc 0 (Set.left_mem_Icc.mpr zero_le_one), hu_eval_one⟩

end IsRadialPDESol

namespace IsPositiveRadialPDESol

/-- Every positive radial PDE solution `U` on the unit ball in `ℝ^N` (`1 < N`) induces a
positive radial ODE solution `r ↦ U (r • unitVec N hN)` on `[0, 1]`. -/
theorem toODE {N : ℕ} {p c₁ c₂ : ℝ} {ϕ f : ℝ → ℝ} {lam : ℝ} {U : EuclideanSpace ℝ (Fin N) → ℝ}
    (hU : IsPositiveRadialPDESol N ϕ f lam U) (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf : ContinuousOn f (Set.Ici 0)) :
    IsPositiveRadialODESol N ϕ f lam (fun r ↦ U (r • unitVec N hN)) := by
  refine ⟨hU.toPDESol.toODE hN hϕ hf fun _ hx ↦ (hU.pos_of_mem_ball hx).le, fun r hr ↦ ?_⟩
  apply hU.pos_of_mem_ball
  rw [Metric.mem_ball, dist_zero_right, norm_smul_unitVec_of_nonneg hN hr.1]; exact hr.2

end IsPositiveRadialPDESol

private lemma contDiffOn_ball_comp_norm {N : ℕ} {u : ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 1)) (hu0 : derivWithin u (Set.Icc 0 1) 0 = 0) :
    ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ u ‖x‖) (Metric.ball 0 1) := by
  let U : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u ‖x‖
  have hu_diff : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (deriv u r) r := fun r hr ↦
    (((hu_cd.differentiableOn one_ne_zero) r (Set.Ioo_subset_Icc_self hr)).differentiableAt
      (Icc_mem_nhds hr.1 hr.2)).hasDerivAt
  have hU_fderiv_nz : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 \ {0},
      HasFDerivAt U ((deriv u ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x := fun x hx ↦ by
    have hnx : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hx.1⟩
    exact ((hu_diff ‖x‖ hnx).comp_hasFDerivAt x
      (TauCeti.hasFDerivAt_norm_of_ne hx.2)).congr_fderiv (by rw [smul_smul])
  have hU_fderiv_0 : HasFDerivAt U (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, U, norm_zero, zero_apply, sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h0 : HasDerivWithinAt u 0 (Set.Icc 0 1) 0 := by
      simpa only [hu0] using
        ((hu_cd.differentiableOn one_ne_zero) 0 (Set.left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt
    have h0_o : (fun r ↦ u r - u 0) =o[𝓝[Set.Icc 0 1] 0] (fun r ↦ r - 0) := by
      simpa only [smul_zero, sub_zero] using hasDerivWithinAt_iff_isLittleO.mp h0
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((Asymptotics.isLittleO_iff.mp h0_o) hc))
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin N)) (lt_min hδ_pos zero_lt_one)]
      with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hy_mem : ‖y‖ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨norm_nonneg y, (lt_of_lt_of_le hy (min_le_right _ _)).le⟩
    have hy_δ : dist ‖y‖ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg y)]
      exact lt_of_lt_of_le hy (min_le_left _ _)
    simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)] using hδ hy_δ hy_mem
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨fun x hx ↦ ?_, fun h ↦ by simp at h, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx_ne
    · exact hU_fderiv_0.differentiableAt.differentiableWithinAt
    · exact (hU_fderiv_nz x ⟨hx, hx_ne⟩).differentiableAt.differentiableWithinAt
  · rw [contDiffOn_zero]
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx_ne
    · rw [ContinuousWithinAt, hU_fderiv_0.fderiv, tendsto_zero_iff_norm_tendsto_zero]
      have hcont_du := hu_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl 0
        (Set.left_mem_Icc.mpr zero_le_one)
      have hnorm_tend : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖)
          (𝓝[Metric.ball 0 1] 0) (𝓝[Set.Icc 0 1] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have ht := (continuous_norm.continuousAt (x := (0 : EuclideanSpace ℝ (Fin N)))).tendsto
          rw [norm_zero] at ht; exact ht.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          rw [Metric.mem_ball, dist_zero_right] at hy; exact ⟨norm_nonneg y, hy.le⟩
      have hdu_tend := (hcont_du.tendsto.comp hnorm_tend).abs
      rw [hu0, abs_zero] at hdu_tend
      refine hdu_tend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rcases eq_or_ne y 0 with rfl | hy_ne
      · change |(derivWithin u (Set.Icc 0 1) ∘ fun y ↦ ‖y‖) 0| = ‖fderiv ℝ U 0‖
        simp [hU_fderiv_0.fderiv, hu0]
      · have hy_oo : ‖y‖ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨norm_pos_iff.mpr hy_ne, by simpa [Metric.mem_ball, dist_zero_right] using hy⟩
        have hdw := (hu_diff ‖y‖ hy_oo).hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_Icc zero_lt_one) ‖y‖ (Set.Ioo_subset_Icc_self hy_oo))
        dsimp only [Function.comp_apply]
        rw [(hU_fderiv_nz y ⟨hy, hy_ne⟩).fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_pos hy_oo.1, innerSL_apply_norm, inv_mul_cancel_right₀ hy_oo.1.ne', hdw]
    · have hIoo_nhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 ‖x‖ := isOpen_Ioo.mem_nhds
        ⟨norm_pos_iff.mpr hx_ne, by simpa [Metric.mem_ball, dist_zero_right] using hx⟩
      have hu_at := hu_cd.contDiffAt (Filter.mem_of_superset hIoo_nhds Set.Ioo_subset_Icc_self)
      exact ((hu_at.comp x (contDiffAt_norm ℝ hx_ne)).continuousAt_fderiv
        one_ne_zero).continuousWithinAt

namespace IsRadialODESol

/-- Converse PDE–ODE correspondence: every radial ODE solution `u` on `[0, 1]` induces a radial
PDE solution `x ↦ u ‖x‖` on the unit ball in `ℝ^N` (`1 < N`). -/
theorem toPDE {N : ℕ} {p c₁ c₂ : ℝ} {ϕ f : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialODESol N ϕ f lam u) (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ) :
    IsRadialPDESol N ϕ f lam (fun x ↦ u ‖x‖) := by
  let U : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u ‖x‖
  have hcont_U : ContinuousOn U (Metric.closedBall 0 1) :=
    hu.continuousOn.comp continuous_norm.continuousOn fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; exact ⟨norm_nonneg x, hx⟩
  have hflux_cd : ContDiffOn ℝ 1 (fun x ↦ ϕ ‖gradient U x‖ • gradient U x)
      (Metric.ball 0 1 \ {0}) := by
    let ψ : ℝ → ℝ := fun r ↦ phiProd ϕ (deriv u r)
    have hnorm_cd : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖)
        (Metric.ball 0 1 \ {0}) := fun x hx ↦ (contDiffAt_norm ℝ hx.2).contDiffWithinAt
    have hmaps : Set.MapsTo (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖)
        (Metric.ball 0 1 \ {0}) (Set.Ioo 0 1) := fun x hx ↦
      ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hx.1⟩
    have hψ_cd := hu.contDiffOn_phiProd.comp hnorm_cd hmaps
    have hrad_cd := (hψ_cd.div hnorm_cd fun x hx ↦ norm_ne_zero_iff.mpr hx.2).smul contDiffOn_id
    refine hrad_cd.congr fun x hx ↦ ?_
    rw [gradient_radial_of_eventuallyEq hx.2 Filter.EventuallyEq.rfl
      (hu.hasDerivAt_of_mem_Ioo (hmaps hx))]
    exact phi_norm_smul_eq_phiProd_smul hϕ.even hx.2 (deriv u ‖x‖)
  have hpde : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 \ {0},
      -phiLaplacian ϕ U x = lam * f (U x) := by
    intro x hx
    have hnx : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hx.1⟩
    have hu_ev : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt u (deriv u r) r := by
      filter_upwards [isOpen_Ioo.mem_nhds hnx] with r hr using hu.hasDerivAt_of_mem_Ioo hr
    have hw := (((hu.contDiffOn_phiProd.differentiableOn one_ne_zero) ‖x‖ hnx).differentiableAt
      (isOpen_Ioo.mem_nhds hnx)).hasDerivAt
    have hlap := phiLaplacian_radial hx.2 Filter.EventuallyEq.rfl hϕ.even hu_ev hw
    have hedrad := ((isRadialODESol_iff_edradial hN ϕ f lam u).mp hu).2.2.1 ‖x‖ hnx
    rw [hlap]; change -(_ : ℝ) = lam * f (u ‖x‖); linarith
  refine ⟨fun _ _ _ _ hxy ↦ congrArg u hxy, hcont_U,
    contDiffOn_ball_comp_norm hu.contDiffOn hu.derivWithin_zero, hflux_cd, hpde, fun x hx ↦ ?_⟩
  rw [Metric.mem_sphere, dist_zero_right] at hx; simp only [hx, hu.eval_one]

end IsRadialODESol

namespace IsPositiveRadialODESol

/-- Converse PDE–ODE correspondence for positive solutions: every positive radial ODE solution `u`
on `[0, 1]` induces a positive radial PDE solution `x ↦ u ‖x‖` on the unit ball in `ℝ^N`
(`1 < N`). -/
theorem toPDE {N : ℕ} {p c₁ c₂ : ℝ} {ϕ f : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveRadialODESol N ϕ f lam u) (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ) :
    IsPositiveRadialPDESol N ϕ f lam (fun x ↦ u ‖x‖) := by
  refine ⟨hu.toODESol.toPDE hN hϕ, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact hu.pos_of_mem_Ico ⟨norm_nonneg x, hx⟩

end IsPositiveRadialODESol

/-! ### Non-Vacuity PDE and ODE Witnesses -/

/-- Non-vacuity ODE witness in every dimension `1 < N`: `u r = 1 - r ^ 2` is a positive radial
ODE solution for `ϕ = 1`, `f = 1`, and `lam = 2 * N`. -/
theorem isPositiveRadialODESol_quadratic_witness {N : ℕ} (hN : 1 < N) :
    IsPositiveRadialODESol N (fun _ ↦ 1) (fun _ ↦ 1) (2 * (N : ℝ)) (fun r ↦ 1 - r ^ 2) := by
  let u : ℝ → ℝ := fun r ↦ 1 - r ^ 2
  have hdu : ∀ r : ℝ, HasDerivAt u (-2 * r) r := fun r ↦
    ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).congr_deriv (by ring)
  have hderiv_eq : deriv u = fun r ↦ -2 * r := funext fun r ↦ (hdu r).deriv
  refine ⟨⟨(contDiff_const.sub (contDiff_id.pow 2)).contDiffOn, ?_, ?_, ?_, by norm_num [u]⟩, ?_⟩
  · have hfun : (fun r ↦ phiProd (fun _ ↦ 1) (deriv u r)) = fun r ↦ -2 * r :=
      funext fun r ↦ by rw [phiProd_def, one_mul, hderiv_eq]
    rw [hfun]; exact (contDiff_const.mul contDiff_id).contDiffOn
  · intro r _
    have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (lt_trans zero_lt_one hN)
    have hfun : (fun s ↦ s ^ (N - 1) * phiProd (fun _ ↦ 1) (deriv u s)) = fun s ↦ -2 * s ^ N :=
      funext fun s ↦ by
        rw [phiProd_def, one_mul, hderiv_eq]
        calc s ^ (N - 1) * (-2 * s) = -2 * (s ^ (N - 1) * s) := by ring
          _ = -2 * s ^ N := by rw [← pow_succ, hN1]
    rw [hfun]; exact ((hasDerivAt_pow N r).const_mul (-2 : ℝ)).congr_deriv (by ring)
  · rw [((hdu 0).hasDerivWithinAt (s := Set.Icc 0 1)).derivWithin
      ((uniqueDiffOn_Icc zero_lt_one) 0 (Set.left_mem_Icc.mpr zero_le_one))]; ring
  · intro r hr; dsimp only [u]; nlinarith [hr.1, hr.2]

/-- Non-vacuity PDE witness in every dimension `1 < N`: `U x = 1 - ‖x‖ ^ 2` is a positive radial
PDE solution for `ϕ = 1`, `f = 1`, and `lam = 2 * N`. -/
theorem isPositiveRadialPDESol_quadratic_witness {N : ℕ} (hN : 1 < N) :
    IsPositiveRadialPDESol N (fun _ ↦ 1) (fun _ ↦ 1) (2 * (N : ℝ))
      (fun x : EuclideanSpace ℝ (Fin N) ↦ 1 - ‖x‖ ^ 2) := by
  have hϕ : IsPhiWeight 2 1 1 (fun _ ↦ 1) := by
    refine ⟨by norm_num, one_pos, one_pos, continuous_const, fun _ ↦ zero_le_one,
      differentiableOn_const 1, monotoneOn_const, fun _ ↦ rfl, fun r _ ↦ ?_⟩
    rw [phiProd_def, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  exact (isPositiveRadialODESol_quadratic_witness hN).toPDE hN hϕ

end Papers.arxiv_2508_05930.PhiLaplace
