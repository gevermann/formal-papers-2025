module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Buenger, Weizhang Huang, Erik Van
   Vleck, "Robust Adaptive Meshing, Mesh Density Functions, and Nonlocal Observations for
   Ensemble Based Data Assimilation", arXiv:2502.09754 (v1), https://arxiv.org/abs/2502.09754.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.EquidistributedMesh.NonuniformStencil
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2502_09754.MeshDensity
public import Papers.arxiv_2502_09754.MetricTensor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Model Benchmarks, Moving Observers, Backward Euler Splitting, and Nonuniform Finite Differences

This module formalizes the three PDE benchmark models, moving observer trajectories, linearly
implicit backward Euler discretization, and nonuniform finite-difference operators from the
numerical experiments and appendix in Lean under standard Lean axioms:

1. **2D Inviscid Burgers' equation and moving observer trajectories**: the computational square
   domain $(-1/2, 1) \times (-1/2, 1)$, the Gaussian initial profile $\exp(-\gamma(x^2 + y^2))$
   with $\gamma = -\log(10^{-16})$, the conservation-flux identity for smooth fields, characteristic
   constancy, and containment, midpoint, and separation properties for the two moving-observer
   scenarios (two expanding quarter-circle arcs and two counter-orbiting circle arrays).
2. **2D Shallow Water Equations (SWE), non-dimensional scaling, and combined metric tensor**:
   the flat-orography gravity-wave PDE system, steady equilibrium verification, non-dimensional
   state transformation $(\tilde h, \tilde u, \tilde v)$ and exact $10^{-4}$ mechanical-head
   scaling identity, and the intersected Hessian metric tensor
   $\mathbb{M}(\tilde h) \cap
   \mathbb{M}(g\tilde h + \frac{1}{2}(\tilde u^2 + \tilde v^2)/\tilde h^2)$
   with SPD, symmetry, Loewner, and determinant dominance properties.
3. **Coupled 1D Kuramoto--Sivashinsky equations (KSE) and linearly implicit backward Euler**:
   odd reflection on $\mathbb{R}$ preserving $C^1$ regularity at zero under $u(0) = 0$, the
   space-time storm-tracker viscosity $\mu_2(x, t)$ (both its $\mu_{\max} - \mu_{\min}$ form and
   the literal compiled expression), exact $O(\Delta t^2)$ advection splitting error, the rescaled
   linearly implicit backward Euler operator equation, and spatial derivative and coupling
   rescaling onto $(0, 1)$.
4. **Nonuniform finite differences for KS equations**: the exact nonuniform one-sided first
   derivative, three-point second derivative, and iterated vs. expanded four-term fourth-derivative
   stencils, their unconditional algebraic equivalence, polynomial exactness on arbitrary strictly
   increasing grids (up to degree $2$) and uniform grids (up to degree $5$), bridge to
   `NumericalAnalysis.varCentralDiff2`, and nonuniform Taylor consistency bounds.

## Main declarations

* `Papers.arxiv_2502_09754.burgersDomain`,
  `Papers.arxiv_2502_09754.burgersGaussianInit`,
  `Papers.arxiv_2502_09754.burgers2D_conservation_flux`,
  `Papers.arxiv_2502_09754.burgersQuarterRadius`,
  `Papers.arxiv_2502_09754.burgersQuarterObs1`,
  `Papers.arxiv_2502_09754.burgersQuarterObs2`,
  `Papers.arxiv_2502_09754.burgersCircleObs1`,
  `Papers.arxiv_2502_09754.burgersCircleObs2`: 2D Burgers benchmark, conservation-flux
  identity, and moving-observer containment and geometry theorems.
* `Papers.arxiv_2502_09754.IsSWESolution`,
  `Papers.arxiv_2502_09754.sweTildeH`,
  `Papers.arxiv_2502_09754.sweTildeU`,
  `Papers.arxiv_2502_09754.sweTildeV`,
  `Papers.arxiv_2502_09754.sweMechHead`,
  `Papers.arxiv_2502_09754.sweMechHead_nondim_eq`,
  `Papers.arxiv_2502_09754.sweCombinedMetric`,
  `Papers.arxiv_2502_09754.sweStateCombinedMetric2D`: 2D SWE governing equations, non-dimensional
  mechanical-head identity, and intersected Hessian metric tensor properties.
* `Papers.arxiv_2502_09754.oddReflect`,
  `Papers.arxiv_2502_09754.stormTrackerViscosity`,
  `Papers.arxiv_2502_09754.stormTrackerViscosityPaperLiteral`,
  `Papers.arxiv_2502_09754.advectionLinearSplit`,
  `Papers.arxiv_2502_09754.advectionLinearSplit_error`,
  `Papers.arxiv_2502_09754.kseBackwardEulerLhsU`,
  `Papers.arxiv_2502_09754.kseBackwardEulerLhsV`,
  `Papers.arxiv_2502_09754.iteratedDeriv_rescaled`,
  `Papers.arxiv_2502_09754.kseMovingObs`: coupled KSE discretization ingredients, odd
  reflection, storm-tracker viscosity bounds/periodicity/non-constancy, spatial rescaling, and
  unit-interval moving-observer trajectories.
* `Papers.arxiv_2502_09754.nonuniformDiff1`,
  `Papers.arxiv_2502_09754.nonuniformDiff2`,
  `Papers.arxiv_2502_09754.nonuniformDiff4Iter`,
  `Papers.arxiv_2502_09754.nonuniformDiff4Expanded`,
  `Papers.arxiv_2502_09754.nonuniformDiff4Iter_eq_expanded`,
  `Papers.arxiv_2502_09754.nonuniformDiff4Expanded_quintic_uniform`,
  `Papers.arxiv_2502_09754.nonuniformDiff1_taylor_le`,
  `Papers.arxiv_2502_09754.nonuniformDiff2_taylor_le`: nonuniform finite-difference stencils,
  polynomial exactness, uniform-grid specialization, and Taylor truncation bounds.

## Source correspondence

* `main.tex` (`arXiv:2502.09754v1`), Section 6 (`\label{Numerics}`,
  lines 845–852): overview of the numerical benchmark experiments.
* `main.tex` (`arXiv:2502.09754v1`), Section 6.1
  (`\label{eq:Burgers2d}`,
  lines 853–906): 2D inviscid Burgers' equation, Gaussian initial condition, and moving observer
  scenarios I and II.
* `main.tex` (`arXiv:2502.09754v1`), Section 6.2
  (`\label{eq:swe}`, lines 1212–1250): 2D shallow water gravity-wave system,
  non-dimensional scaling, and combined metric tensor $\mathbb{M} = \mathbb{M}_1 \cap \mathbb{M}_2$.
* `main.tex` (`arXiv:2502.09754v1`), Section 6.3
  (`\label{coupledKSE}`, lines 1363–1410 and line 1564): coupled 1D Kuramoto--Sivashinsky
  equations, odd reflection, storm-tracker viscosity $\mu_2(x, t)$, advection splitting, backward
  Euler discretization, and sinusoidal moving-observer trajectories.
* `main.tex` (`arXiv:2502.09754v1`), Appendix B
  (`\label{AppB}`, lines 1703–1734): nonuniform finite differences for the KS equations.
* All `\begin{comment}` blocks and post-`\end{document}` draft notes (after line 1774) are
  excluded.

## Formalization Notes

* `main.tex` (`arXiv:2502.09754v1`), Section 6.3, line 1385: the
  compiled formula for the space-time storm-tracker viscosity prints
  $\mu_{\min} + (\mu_{\max} - \mu_{\max})(1 - |\sin(z)|)^2$ with $(\mu_{\max} - \mu_{\max})$ in
  place of $(\mu_{\max} - \mu_{\min})$. As verified in
  `Papers.arxiv_2502_09754.stormTrackerViscosityPaperLiteral_eq_const`, the literal expression is
  identically equal to the constant $\mu_{\min}$ for all $(x, t)$, whereas the intended
  $(\mu_{\max} - \mu_{\min})$ form (`Papers.arxiv_2502_09754.stormTrackerViscosity`) varies
  nontrivially in both $x$ and $t$ across $[\mu_{\min}, \mu_{\max}]$.
-/

@[expose] public section

open Filter Topology
open scoped Matrix Polynomial

namespace Papers.arxiv_2502_09754

/-! ### 1. 2D Inviscid Burgers' Equation and Moving Observer Scenarios -/

/-- The open computational square domain $(-1/2, 1) \times (-1/2, 1)$ for the 2D inviscid
Burgers' benchmark. -/
noncomputable def burgersDomain : Set (ℝ × ℝ) :=
  Set.Ioo (-1 / 2 : ℝ) 1 ×ˢ Set.Ioo (-1 / 2 : ℝ) 1

theorem burgersDomain_def :
    burgersDomain = Set.Ioo (-1 / 2 : ℝ) 1 ×ˢ Set.Ioo (-1 / 2 : ℝ) 1 := rfl

@[simp, grind =]
theorem mem_burgersDomain_iff {p : ℝ × ℝ} :
    p ∈ burgersDomain ↔ (-1 / 2 : ℝ) < p.1 ∧ p.1 < 1 ∧ (-1 / 2 : ℝ) < p.2 ∧ p.2 < 1 := by
  simp [burgersDomain, Set.mem_prod, Set.mem_Ioo, and_assoc]

/-- The Gaussian steepness parameter $\gamma = -\log(10^{-16})$. -/
noncomputable def burgersGaussianGamma : ℝ :=
  -Real.log ((10 : ℝ) ^ (-16 : ℤ))

theorem burgersGaussianGamma_def :
    burgersGaussianGamma = -Real.log ((10 : ℝ) ^ (-16 : ℤ)) := rfl

/-- Exact simplification $\gamma = 16 \log 10 > 0$ for `burgersGaussianGamma`. -/
theorem burgersGaussianGamma_eq : burgersGaussianGamma = 16 * Real.log 10 := by
  rw [burgersGaussianGamma_def, Real.log_zpow]; norm_num

theorem burgersGaussianGamma_pos : 0 < burgersGaussianGamma := by
  rw [burgersGaussianGamma_eq]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Gaussian initial condition $u_0(x, y) = \exp(-\gamma(x^2 + y^2))$ on $\mathbb{R}^2$. -/
noncomputable def burgersGaussianInit (γ x y : ℝ) : ℝ :=
  Real.exp (-γ * (x ^ 2 + y ^ 2))

theorem burgersGaussianInit_def (γ x y : ℝ) :
    burgersGaussianInit γ x y = Real.exp (-γ * (x ^ 2 + y ^ 2)) := rfl

/-- Strict positivity of `burgersGaussianInit` everywhere on $\mathbb{R}^2$. -/
theorem burgersGaussianInit_pos (γ x y : ℝ) : 0 < burgersGaussianInit γ x y :=
  Real.exp_pos _

/-- Peak value `burgersGaussianInit γ 0 0 = 1` at the origin. -/
@[simp]
theorem burgersGaussianInit_zero_zero (γ : ℝ) : burgersGaussianInit γ 0 0 = 1 := by
  simp [burgersGaussianInit_def]

/-- Upper bound `burgersGaussianInit γ x y ≤ 1` whenever $0 \le \gamma$. -/
theorem burgersGaussianInit_le_one {γ : ℝ} (hγ : 0 ≤ γ) (x y : ℝ) :
    burgersGaussianInit γ x y ≤ 1 := by
  rw [burgersGaussianInit_def, Real.exp_le_one_iff]
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- `burgersGaussianInit` lies in $(0, 1]$ whenever $0 \le \gamma$. -/
theorem burgersGaussianInit_mem_Ioc {γ : ℝ} (hγ : 0 ≤ γ) (x y : ℝ) :
    burgersGaussianInit γ x y ∈ Set.Ioc 0 1 :=
  ⟨burgersGaussianInit_pos γ x y, burgersGaussianInit_le_one hγ x y⟩

/-- Strict decay `burgersGaussianInit γ x y < 1` away from the origin when $0 < \gamma$. -/
theorem burgersGaussianInit_lt_one_of_ne_zero {γ : ℝ} (hγ : 0 < γ) {x y : ℝ}
    (hxy : (x, y) ≠ (0, 0)) :
    burgersGaussianInit γ x y < 1 := by
  rw [burgersGaussianInit_def, Real.exp_lt_one_iff]
  have hsum : 0 < x ^ 2 + y ^ 2 := by
    by_contra hle
    push Not at hle
    have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact hxy (Prod.ext (sq_eq_zero_iff.mp hx) (sq_eq_zero_iff.mp hy))
  nlinarith

/-- With $\gamma = -\log(10^{-16})$, `burgersGaussianInit` drops to $10^{-16}$ on $x^2+y^2=1$. -/
theorem burgersGaussianInit_unit_circle {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    burgersGaussianInit burgersGaussianGamma x y = (10 : ℝ) ^ (-16 : ℤ) := by
  rw [burgersGaussianInit_def, hxy, mul_one, burgersGaussianGamma_def, neg_neg,
    Real.exp_log (by positivity)]

/-- Joint $C^\infty$ smoothness of `burgersGaussianInit` on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_burgersGaussianInit (γ : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ burgersGaussianInit γ p.1 p.2) := by
  have hquad : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ -γ * (p.1 ^ 2 + p.2 ^ 2)) :=
    contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  simpa only [burgersGaussianInit_def] using hquad.exp

/-- Exact 2D Burgers conservation-flux identity: for any $u : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ differentiable in each spatial coordinate at $(x, y)$,
$$u(x, y)\,\bigl(\partial_x u(x, y) + \partial_y u(x, y)\bigr) =
  \partial_x \!\left(\frac{u^2}{2}\right)(x, y) +
  \partial_y \!\left(\frac{u^2}{2}\right)(x, y).$$ -/
theorem burgers2D_conservation_flux {u : ℝ → ℝ → ℝ} {x y : ℝ}
    (hx : DifferentiableAt ℝ (fun x' ↦ u x' y) x)
    (hy : DifferentiableAt ℝ (fun y' ↦ u x y') y) :
    u x y * (deriv (fun x' ↦ u x' y) x + deriv (fun y' ↦ u x y') y) =
      deriv (fun x' ↦ (u x' y) ^ 2 / 2) x + deriv (fun y' ↦ (u x y') ^ 2 / 2) y := by
  have hxsq :
      HasDerivAt (fun x' ↦ (u x' y) ^ 2 / 2) (u x y * deriv (fun x' ↦ u x' y) x) x := by
    convert (hx.hasDerivAt.pow 2).div_const 2 using 1; ring
  have hysq :
      HasDerivAt (fun y' ↦ (u x y') ^ 2 / 2) (u x y * deriv (fun y' ↦ u x y') y) y := by
    convert (hy.hasDerivAt.pow 2).div_const 2 using 1; ring
  rw [hxsq.deriv, hysq.deriv, mul_add]

/-- Pointwise PDE residual $u_t + u(u_x + u_y)$ for 2D inviscid Burgers at $(x, y, t)$. -/
noncomputable def burgers2DResidual (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun s ↦ u x y s) t +
    u x y t * (deriv (fun x' ↦ u x' y t) x + deriv (fun y' ↦ u x y' t) y)

theorem burgers2DResidual_def (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    burgers2DResidual u x y t =
      deriv (fun s ↦ u x y s) t +
        u x y t * (deriv (fun x' ↦ u x' y t) x + deriv (fun y' ↦ u x y' t) y) := rfl

/-- Conservation-law form of `burgers2DResidual`: $u_t + (u^2/2)_x + (u^2/2)_y$. -/
theorem burgers2DResidual_eq_conservation {u : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hx : DifferentiableAt ℝ (fun x' ↦ u x' y t) x)
    (hy : DifferentiableAt ℝ (fun y' ↦ u x y' t) y) :
    burgers2DResidual u x y t =
      deriv (fun s ↦ u x y s) t +
        deriv (fun x' ↦ (u x' y t) ^ 2 / 2) x +
        deriv (fun y' ↦ (u x y' t) ^ 2 / 2) y := by
  rw [burgers2DResidual_def, burgers2D_conservation_flux (u := fun x' y' ↦ u x' y' t) hx hy,
    add_assoc]

/-- Method-of-characteristics invariance for 2D inviscid Burgers: if $u$ is jointly
differentiable at $(x(t), y(t), t)$ and satisfies $x'(t) = u(x(t), y(t), t)$,
$y'(t) = u(x(t), y(t), t)$ with `burgers2DResidual = 0`, then
$\frac{d}{dt} u(x(t), y(t), t) = 0$. -/
theorem burgers2D_characteristic_deriv_eq_zero {u : ℝ → ℝ → ℝ → ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) (x t, y t, t))
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (hcharX : deriv x t = u (x t) (y t) t) (hcharY : deriv y t = u (x t) (y t) t)
    (hpde : burgers2DResidual u (x t) (y t) t = 0) :
    deriv (fun s ↦ u (x s) (y s) s) t = 0 := by
  have hpath : HasDerivAt (fun s ↦ (x s, y s, s)) (deriv x t, deriv y t, (1 : ℝ)) t :=
    hx.hasDerivAt.prodMk (hy.hasDerivAt.prodMk (hasDerivAt_id t))
  have hchain := hu.hasFDerivAt.comp_hasDerivAt t hpath
  change HasDerivAt (fun s ↦ u (x s) (y s) s)
    (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) (x t, y t, t)
      (deriv x t, deriv y t, (1 : ℝ))) t at hchain
  have hpx : deriv (fun x' ↦ u x' (y t) t) (x t) =
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) (x t, y t, t) (1, 0, 0) := by
    have hline : HasDerivAt (fun x' ↦ (x', y t, t)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) (x t) :=
      (hasDerivAt_id (x t)).prodMk
        ((hasDerivAt_const (x t) (y t)).prodMk (hasDerivAt_const (x t) t))
    exact (hu.hasFDerivAt.comp_hasDerivAt (x t) hline).deriv
  have hpy : deriv (fun y' ↦ u (x t) y' t) (y t) =
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) (x t, y t, t) (0, 1, 0) := by
    have hline : HasDerivAt (fun y' ↦ (x t, y', t)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) (y t) :=
      (hasDerivAt_const (y t) (x t)).prodMk
        ((hasDerivAt_id (y t)).prodMk (hasDerivAt_const (y t) t))
    exact (hu.hasFDerivAt.comp_hasDerivAt (y t) hline).deriv
  have hpt : deriv (fun s ↦ u (x t) (y t) s) t =
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) (x t, y t, t) (0, 0, 1) := by
    have hline : HasDerivAt (fun s ↦ (x t, y t, s)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t (x t)).prodMk
        ((hasDerivAt_const t (y t)).prodMk (hasDerivAt_id t))
    exact (hu.hasFDerivAt.comp_hasDerivAt t hline).deriv
  have hdecomp :
      (deriv x t, deriv y t, (1 : ℝ)) =
        deriv x t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          deriv y t • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          (1 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hchain.deriv, hdecomp, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, one_mul, ← hpx, ← hpy, ← hpt, hcharX, hcharY]
  rw [burgers2DResidual_def] at hpde
  linarith

/-- Time-dependent radius $r(t) = \frac{1}{2} \sin^2(v t \cdot \pi / 2)$ for moving observer
Scenario I. -/
noncomputable def burgersQuarterRadius (v t : ℝ) : ℝ :=
  (1 / 2) * Real.sin (v * t * Real.pi / 2) ^ 2

theorem burgersQuarterRadius_def (v t : ℝ) :
    burgersQuarterRadius v t = (1 / 2) * Real.sin (v * t * Real.pi / 2) ^ 2 := rfl

/-- Bounds $0 \le r(t) \le \frac{1}{2}$ on the Scenario I quarter-circle radius. -/
theorem burgersQuarterRadius_nonneg_le_half (v t : ℝ) :
    0 ≤ burgersQuarterRadius v t ∧ burgersQuarterRadius v t ≤ 1 / 2 := by
  rw [burgersQuarterRadius_def]
  have hsq0 : 0 ≤ Real.sin (v * t * Real.pi / 2) ^ 2 := sq_nonneg _
  have hsq1 : Real.sin (v * t * Real.pi / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  constructor <;> linarith

/-- Strict positivity $0 < r(t)$ whenever $\sin(v t \pi / 2) \ne 0$. -/
theorem burgersQuarterRadius_pos {v t : ℝ} (hsin : Real.sin (v * t * Real.pi / 2) ≠ 0) :
    0 < burgersQuarterRadius v t := by
  rw [burgersQuarterRadius_def]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero hsin)

/-- First moving quarter-circle observer trajectory centered at $(1, -1/2)$:
$$(1, -1/2) + r(t)\bigl(\cos(\theta + \pi/2), \sin(\theta + \pi/2)\bigr).$$ -/
noncomputable def burgersQuarterObs1 (v t θ : ℝ) : ℝ × ℝ :=
  (1 + burgersQuarterRadius v t * Real.cos (θ + Real.pi / 2),
    -1 / 2 + burgersQuarterRadius v t * Real.sin (θ + Real.pi / 2))

theorem burgersQuarterObs1_def (v t θ : ℝ) :
    burgersQuarterObs1 v t θ =
      (1 + burgersQuarterRadius v t * Real.cos (θ + Real.pi / 2),
        -1 / 2 + burgersQuarterRadius v t * Real.sin (θ + Real.pi / 2)) := rfl

/-- Second moving quarter-circle observer trajectory centered at $(-1/2, 1)$:
$$(-1/2, 1) + r(t)\bigl(\cos(\theta - \pi/2), \sin(\theta - \pi/2)\bigr).$$ -/
noncomputable def burgersQuarterObs2 (v t θ : ℝ) : ℝ × ℝ :=
  (-1 / 2 + burgersQuarterRadius v t * Real.cos (θ - Real.pi / 2),
    1 + burgersQuarterRadius v t * Real.sin (θ - Real.pi / 2))

theorem burgersQuarterObs2_def (v t θ : ℝ) :
    burgersQuarterObs2 v t θ =
      (-1 / 2 + burgersQuarterRadius v t * Real.cos (θ - Real.pi / 2),
        1 + burgersQuarterRadius v t * Real.sin (θ - Real.pi / 2)) := rfl

/-- Simplified coordinate form of `burgersQuarterObs1` via $\pi/2$ phase shifts. -/
theorem burgersQuarterObs1_eq (v t θ : ℝ) :
    burgersQuarterObs1 v t θ =
      (1 - burgersQuarterRadius v t * Real.sin θ,
        -1 / 2 + burgersQuarterRadius v t * Real.cos θ) := by
  rw [burgersQuarterObs1_def, Real.cos_add, Real.sin_add, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  ext <;> ring

/-- Simplified coordinate form of `burgersQuarterObs2` via $-\pi/2$ phase shifts. -/
theorem burgersQuarterObs2_eq (v t θ : ℝ) :
    burgersQuarterObs2 v t θ =
      (-1 / 2 + burgersQuarterRadius v t * Real.sin θ,
        1 - burgersQuarterRadius v t * Real.cos θ) := by
  rw [burgersQuarterObs2_def, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  ext <;> ring

/-- Reflection symmetry swapping coordinates and replacing $\theta$ by $\pi/2 - \theta$ maps
`burgersQuarterObs2` to `burgersQuarterObs1`. -/
theorem burgersQuarterObs1_reflect (v t θ : ℝ) :
    burgersQuarterObs1 v t (Real.pi / 2 - θ) = (burgersQuarterObs2 v t θ).swap := by
  rw [burgersQuarterObs1_eq, burgersQuarterObs2_eq, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_two_sub]
  rfl

/-- Helper: bounds on $r(t) \sin\theta$ and $r(t) \cos\theta$ for $\theta \in (0, \pi/2)$. -/
private theorem burgersQuarter_trig_bounds (v t : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.sin θ ∧ 0 < Real.cos θ ∧
      0 ≤ burgersQuarterRadius v t * Real.sin θ ∧
      burgersQuarterRadius v t * Real.sin θ ≤ 1 / 2 ∧
      0 ≤ burgersQuarterRadius v t * Real.cos θ ∧
      burgersQuarterRadius v t * Real.cos θ ≤ 1 / 2 := by
  obtain ⟨hr0, hr1⟩ := burgersQuarterRadius_nonneg_le_half v t
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_trans hθ.2 (half_lt_self Real.pi_pos))
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) hθ.1, hθ.2⟩
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  exact ⟨hsin_pos, hcos_pos, mul_nonneg hr0 hsin_pos.le, by nlinarith,
    mul_nonneg hr0 hcos_pos.le, by nlinarith⟩

/-- `burgersQuarterObs1` lies in $[-1/2, 1]^2$ for all $v, t$ and $\theta \in (0, \pi/2)$. -/
theorem burgersQuarterObs1_mem_closure {v t θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    burgersQuarterObs1 v t θ ∈ Set.Icc (-1 / 2 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) 1 := by
  obtain ⟨_, _, hrs0, hrs1, hrc0, hrc1⟩ := burgersQuarter_trig_bounds v t hθ
  rw [burgersQuarterObs1_eq, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `burgersQuarterObs2` lies in $[-1/2, 1]^2$ for all $v, t$ and $\theta \in (0, \pi/2)$. -/
theorem burgersQuarterObs2_mem_closure {v t θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    burgersQuarterObs2 v t θ ∈ Set.Icc (-1 / 2 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) 1 := by
  obtain ⟨_, _, hrs0, hrs1, hrc0, hrc1⟩ := burgersQuarter_trig_bounds v t hθ
  rw [burgersQuarterObs2_eq, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `burgersQuarterObs1` lies strictly inside `burgersDomain` whenever $\theta \in (0, \pi/2)$
and $\sin(v t \pi / 2) \ne 0$. -/
theorem burgersQuarterObs1_mem_domain {v t θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hsin : Real.sin (v * t * Real.pi / 2) ≠ 0) :
    burgersQuarterObs1 v t θ ∈ burgersDomain := by
  obtain ⟨hsin_pos, hcos_pos, _, hrs1, _, hrc1⟩ := burgersQuarter_trig_bounds v t hθ
  have hr_pos := burgersQuarterRadius_pos hsin
  have hrs_pos : 0 < burgersQuarterRadius v t * Real.sin θ := mul_pos hr_pos hsin_pos
  have hrc_pos : 0 < burgersQuarterRadius v t * Real.cos θ := mul_pos hr_pos hcos_pos
  rw [burgersQuarterObs1_eq, mem_burgersDomain_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `burgersQuarterObs2` lies strictly inside `burgersDomain` whenever $\theta \in (0, \pi/2)$
and $\sin(v t \pi / 2) \ne 0$. -/
theorem burgersQuarterObs2_mem_domain {v t θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hsin : Real.sin (v * t * Real.pi / 2) ≠ 0) :
    burgersQuarterObs2 v t θ ∈ burgersDomain := by
  obtain ⟨hsin_pos, hcos_pos, _, hrs1, _, hrc1⟩ := burgersQuarter_trig_bounds v t hθ
  have hr_pos := burgersQuarterRadius_pos hsin
  have hrs_pos : 0 < burgersQuarterRadius v t * Real.sin θ := mul_pos hr_pos hsin_pos
  have hrc_pos : 0 < burgersQuarterRadius v t * Real.cos θ := mul_pos hr_pos hcos_pos
  rw [burgersQuarterObs2_eq, mem_burgersDomain_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- First counter-orbiting circle observer trajectory in moving observer Scenario II:
$$(x_0, y_0) + r_0(\cos(v t), \sin(v t)) + r_1(\cos\theta, \sin\theta).$$ -/
noncomputable def burgersCircleObs1 (x₀ y₀ r₀ r₁ v t θ : ℝ) : ℝ × ℝ :=
  (x₀ + r₀ * Real.cos (v * t) + r₁ * Real.cos θ,
    y₀ + r₀ * Real.sin (v * t) + r₁ * Real.sin θ)

theorem burgersCircleObs1_def (x₀ y₀ r₀ r₁ v t θ : ℝ) :
    burgersCircleObs1 x₀ y₀ r₀ r₁ v t θ =
      (x₀ + r₀ * Real.cos (v * t) + r₁ * Real.cos θ,
        y₀ + r₀ * Real.sin (v * t) + r₁ * Real.sin θ) := rfl

/-- Second counter-orbiting circle observer trajectory in moving observer Scenario II:
$$(x_0, y_0) + r_0(\cos(v t + \pi), \sin(v t + \pi)) + r_1(\cos\theta, \sin\theta).$$ -/
noncomputable def burgersCircleObs2 (x₀ y₀ r₀ r₁ v t θ : ℝ) : ℝ × ℝ :=
  (x₀ + r₀ * Real.cos (v * t + Real.pi) + r₁ * Real.cos θ,
    y₀ + r₀ * Real.sin (v * t + Real.pi) + r₁ * Real.sin θ)

theorem burgersCircleObs2_def (x₀ y₀ r₀ r₁ v t θ : ℝ) :
    burgersCircleObs2 x₀ y₀ r₀ r₁ v t θ =
      (x₀ + r₀ * Real.cos (v * t + Real.pi) + r₁ * Real.cos θ,
        y₀ + r₀ * Real.sin (v * t + Real.pi) + r₁ * Real.sin θ) := rfl

/-- Antiphase representation of `burgersCircleObs2`. -/
theorem burgersCircleObs2_eq (x₀ y₀ r₀ r₁ v t θ : ℝ) :
    burgersCircleObs2 x₀ y₀ r₀ r₁ v t θ =
      (x₀ - r₀ * Real.cos (v * t) + r₁ * Real.cos θ,
        y₀ - r₀ * Real.sin (v * t) + r₁ * Real.sin θ) := by
  rw [burgersCircleObs2_def, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi]
  ext <;> ring

/-- General coordinate envelope for both Scenario II circle observers: every point lies in
$[x_0 - (|r_0| + |r_1|),\, x_0 + |r_0| + |r_1|] \times
[y_0 - (|r_0| + |r_1|),\, y_0 + |r_0| + |r_1|]$. -/
theorem burgersCircleObs_mem_box_general (x₀ y₀ r₀ r₁ v t θ : ℝ) :
    burgersCircleObs1 x₀ y₀ r₀ r₁ v t θ ∈
        Set.Icc (x₀ - (|r₀| + |r₁|)) (x₀ + (|r₀| + |r₁|)) ×ˢ
          Set.Icc (y₀ - (|r₀| + |r₁|)) (y₀ + (|r₀| + |r₁|)) ∧
      burgersCircleObs2 x₀ y₀ r₀ r₁ v t θ ∈
        Set.Icc (x₀ - (|r₀| + |r₁|)) (x₀ + (|r₀| + |r₁|)) ×ˢ
          Set.Icc (y₀ - (|r₀| + |r₁|)) (y₀ + (|r₀| + |r₁|)) := by
  have hc1 : |r₀ * Real.cos (v * t)| ≤ |r₀| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r₀) (Real.abs_cos_le_one _)
  have hs1 : |r₀ * Real.sin (v * t)| ≤ |r₀| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r₀) (Real.abs_sin_le_one _)
  have hc2 : |r₁ * Real.cos θ| ≤ |r₁| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r₁) (Real.abs_cos_le_one _)
  have hs2 : |r₁ * Real.sin θ| ≤ |r₁| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r₁) (Real.abs_sin_le_one _)
  obtain ⟨hc1l, hc1u⟩ := abs_le.mp hc1
  obtain ⟨hs1l, hs1u⟩ := abs_le.mp hs1
  obtain ⟨hc2l, hc2u⟩ := abs_le.mp hc2
  obtain ⟨hs2l, hs2u⟩ := abs_le.mp hs2
  rw [burgersCircleObs1_def, burgersCircleObs2_eq]
  refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- For the benchmark parameters $(x_0, y_0, r_0, r_1) = (1/4, 1/4, 3/8, 13/40)$, both moving
circle observers stay inside the compact sub-box $[-9/20, 19/20]^2$ for all $v, t, \theta$. -/
theorem burgersCircleObs_mem_benchmark_box (v t θ : ℝ) :
    burgersCircleObs1 (1 / 4) (1 / 4) (3 / 8) (13 / 40) v t θ ∈
        Set.Icc (-9 / 20 : ℝ) (19 / 20) ×ˢ Set.Icc (-9 / 20 : ℝ) (19 / 20) ∧
      burgersCircleObs2 (1 / 4) (1 / 4) (3 / 8) (13 / 40) v t θ ∈
        Set.Icc (-9 / 20 : ℝ) (19 / 20) ×ˢ Set.Icc (-9 / 20 : ℝ) (19 / 20) := by
  have h := burgersCircleObs_mem_box_general (1 / 4) (1 / 4) (3 / 8) (13 / 40) v t θ
  have hnorm : |(3 / 8 : ℝ)| + |(13 / 40 : ℝ)| = 7 / 10 := by norm_num
  have hl : (1 / 4 : ℝ) - 7 / 10 = -9 / 20 := by norm_num
  have hr : (1 / 4 : ℝ) + 7 / 10 = 19 / 20 := by norm_num
  rwa [hnorm, hl, hr] at h

/-- For $(x_0, y_0, r_0, r_1) = (1/4, 1/4, 3/8, 13/40)$, both moving circle observers remain
strictly inside `burgersDomain = (-1/2, 1) × (-1/2, 1)` for all $v, t, \theta \in \mathbb{R}$. -/
theorem burgersCircleObs_mem_domain (v t θ : ℝ) :
    burgersCircleObs1 (1 / 4) (1 / 4) (3 / 8) (13 / 40) v t θ ∈ burgersDomain ∧
      burgersCircleObs2 (1 / 4) (1 / 4) (3 / 8) (13 / 40) v t θ ∈ burgersDomain := by
  obtain ⟨h1, h2⟩ := burgersCircleObs_mem_benchmark_box v t θ
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at h1 h2
  rw [mem_burgersDomain_iff, mem_burgersDomain_iff]
  exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2], by linarith [h1.2.1], by linarith [h1.2.2]⟩,
    ⟨by linarith [h2.1.1], by linarith [h2.1.2], by linarith [h2.2.1], by linarith [h2.2.2]⟩⟩

/-- Midpoint identity for Scenario II: for fixed $(t, \theta)$, the midpoint of
`burgersCircleObs1` and `burgersCircleObs2` is $(x_0 + r_1\cos\theta, y_0 + r_1\sin\theta)$. -/
theorem burgersCircleObs_midpoint (x₀ y₀ r₀ r₁ v t θ : ℝ) :
    (((burgersCircleObs1 x₀ y₀ r₀ r₁ v t θ).1 +
        (burgersCircleObs2 x₀ y₀ r₀ r₁ v t θ).1) / 2,
      ((burgersCircleObs1 x₀ y₀ r₀ r₁ v t θ).2 +
        (burgersCircleObs2 x₀ y₀ r₀ r₁ v t θ).2) / 2) =
      (x₀ + r₁ * Real.cos θ, y₀ + r₁ * Real.sin θ) := by
  rw [burgersCircleObs1_def, burgersCircleObs2_eq]
  ext <;> ring

/-- Constant Euclidean separation $2|r_0|$ between the two rotating circle centers ($r_1 = 0$). -/
theorem burgersCircleObs_centers_dist (x₀ y₀ r₀ v t : ℝ) :
    let c₁ := burgersCircleObs1 x₀ y₀ r₀ 0 v t 0
    let c₂ := burgersCircleObs2 x₀ y₀ r₀ 0 v t 0
    Real.sqrt ((c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2) = 2 * |r₀| := by
  intro c₁ c₂
  have hsq : (c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2 = (2 * r₀) ^ 2 := by
    simp only [c₁, c₂, burgersCircleObs1_def, burgersCircleObs2_eq]
    calc
      (x₀ + r₀ * Real.cos (v * t) + 0 * Real.cos 0 -
          (x₀ - r₀ * Real.cos (v * t) + 0 * Real.cos 0)) ^ 2 +
        (y₀ + r₀ * Real.sin (v * t) + 0 * Real.sin 0 -
          (y₀ - r₀ * Real.sin (v * t) + 0 * Real.sin 0)) ^ 2
        = (2 * r₀) ^ 2 * (Real.cos (v * t) ^ 2 + Real.sin (v * t) ^ 2) := by ring
      _ = (2 * r₀) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos zero_lt_two]

/-! ### 2. 2D Shallow Water Equations, Non-Dimensional Scaling, and Combined Metric Tensor -/

/-- Pointwise $u$-momentum residual for the 2D shallow water equations. -/
noncomputable def sweUResidual (g f ν c_b : ℝ) (u v h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun s ↦ u x y s) t -
    ((-deriv (fun y' ↦ u x y' t) y + f) * v x y t -
      deriv (fun x' ↦ (1 / 2 : ℝ) * (u x' y t) ^ 2 + g * h x' y t) x +
      ν * (deriv (fun x' ↦ deriv (fun x'' ↦ u x'' y t) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ u x y'' t) y') y) -
      c_b * u x y t)

/-- Pointwise $v$-momentum residual for the 2D shallow water equations. -/
noncomputable def sweVResidual (g f ν c_b : ℝ) (u v h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun s ↦ v x y s) t -
    (-(deriv (fun x' ↦ v x' y t) x + f) * u x y t -
      deriv (fun y' ↦ (1 / 2 : ℝ) * (v x y' t) ^ 2 + g * h x y' t) y +
      ν * (deriv (fun x' ↦ deriv (fun x'' ↦ v x'' y t) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ v x y'' t) y') y) -
      c_b * v x y t)

/-- Pointwise continuity residual for the 2D shallow water equations with orography `h_b`. -/
noncomputable def sweHResidual (h_b u v h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun s ↦ h x y s) t +
    deriv (fun x' ↦ (h x' y t + h_b x' y t) * u x' y t) x +
    deriv (fun y' ↦ (h x y' t + h_b x y' t) * v x y' t) y

/-- Predicate asserting that `(u, v, h)` solves the 2D shallow water system on `Ω × T`. -/
def IsSWESolution (g f ν c_b : ℝ) (h_b u v h : ℝ → ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (T : Set ℝ) : Prop :=
  ∀ x y t, (x, y) ∈ Ω → t ∈ T →
    sweUResidual g f ν c_b u v h x y t = 0 ∧
      sweVResidual g f ν c_b u v h x y t = 0 ∧
      sweHResidual h_b u v h x y t = 0

theorem isSWESolution_def (g f ν c_b : ℝ) (h_b u v h : ℝ → ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (T : Set ℝ) :
    IsSWESolution g f ν c_b h_b u v h Ω T =
      (∀ x y t, (x, y) ∈ Ω → t ∈ T →
        sweUResidual g f ν c_b u v h x y t = 0 ∧
          sweVResidual g f ν c_b u v h x y t = 0 ∧
          sweHResidual h_b u v h x y t = 0) := rfl

@[simp, grind =]
theorem isSWESolution_iff (g f ν c_b : ℝ) (h_b u v h : ℝ → ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (T : Set ℝ) :
    IsSWESolution g f ν c_b h_b u v h Ω T ↔
      ∀ x y t, (x, y) ∈ Ω → t ∈ T →
        sweUResidual g f ν c_b u v h x y t = 0 ∧
          sweVResidual g f ν c_b u v h x y t = 0 ∧
          sweHResidual h_b u v h x y t = 0 := Iff.rfl

/-- Steady lake-at-rest equilibrium `(u, v, h) = (0, 0, h₀)` satisfies `IsSWESolution` for flat
orography `h_b = 0` on any spatial and temporal domains. -/
theorem isSWESolution_lake_at_rest (g f ν c_b h₀ : ℝ) (Ω : Set (ℝ × ℝ)) (T : Set ℝ) :
    IsSWESolution g f ν c_b (fun _ _ _ ↦ 0)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ h₀) Ω T := by
  intro x y t _ _
  simp [sweUResidual, sweVResidual, sweHResidual]

/-- Product-rule expansion of the flat-orography continuity divergence
$\partial_x(h u) + \partial_y(h v) = (u h_x + h u_x) + (v h_y + h v_y)$. -/
theorem sweHResidual_flat_eq {u v h : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hx : DifferentiableAt ℝ (fun x' ↦ h x' y t) x)
    (ux : DifferentiableAt ℝ (fun x' ↦ u x' y t) x)
    (hy : DifferentiableAt ℝ (fun y' ↦ h x y' t) y)
    (vy : DifferentiableAt ℝ (fun y' ↦ v x y' t) y) :
    sweHResidual (fun _ _ _ ↦ 0) u v h x y t =
      deriv (fun s ↦ h x y s) t +
        (deriv (fun x' ↦ h x' y t) x * u x y t + h x y t * deriv (fun x' ↦ u x' y t) x) +
        (deriv (fun y' ↦ h x y' t) y * v x y t + h x y t * deriv (fun y' ↦ v x y' t) y) := by
  have hmx :
      deriv (fun x' ↦ h x' y t * u x' y t) x =
        deriv (fun x' ↦ h x' y t) x * u x y t + h x y t * deriv (fun x' ↦ u x' y t) x :=
    (hx.hasDerivAt.mul ux.hasDerivAt).deriv
  have hmy :
      deriv (fun y' ↦ h x y' t * v x y' t) y =
        deriv (fun y' ↦ h x y' t) y * v x y t + h x y t * deriv (fun y' ↦ v x y' t) y :=
    (hy.hasDerivAt.mul vy.hasDerivAt).deriv
  simp only [sweHResidual, add_zero, hmx, hmy]

/-- Non-dimensional SWE wave-height transformation $\tilde h = h / 10^4$. -/
noncomputable def sweTildeH (h : ℝ) : ℝ := h / (10 ^ 4 : ℝ)

/-- Non-dimensional SWE $x$-momentum transformation $\tilde u = u \cdot h / 10^6$. -/
noncomputable def sweTildeU (h u : ℝ) : ℝ := u * h / (10 ^ 6 : ℝ)

/-- Non-dimensional SWE $y$-momentum transformation $\tilde v = v \cdot h / 10^6$. -/
noncomputable def sweTildeV (h v : ℝ) : ℝ := v * h / (10 ^ 6 : ℝ)

/-- Mechanical energy head $g \tilde h + \frac{1}{2}(\tilde u^2 + \tilde v^2) / \tilde h^2$
used to form the second SWE metric tensor. -/
noncomputable def sweMechHead (g h_tilde u_tilde v_tilde : ℝ) : ℝ :=
  g * h_tilde + (1 / 2) * (u_tilde ^ 2 + v_tilde ^ 2) / h_tilde ^ 2

theorem sweTildeH_def (h : ℝ) : sweTildeH h = h / (10 ^ 4 : ℝ) := rfl
theorem sweTildeU_def (h u : ℝ) : sweTildeU h u = u * h / (10 ^ 6 : ℝ) := rfl
theorem sweTildeV_def (h v : ℝ) : sweTildeV h v = v * h / (10 ^ 6 : ℝ) := rfl

theorem sweMechHead_def (g h_tilde u_tilde v_tilde : ℝ) :
    sweMechHead g h_tilde u_tilde v_tilde =
      g * h_tilde + (1 / 2) * (u_tilde ^ 2 + v_tilde ^ 2) / h_tilde ^ 2 := rfl

/-- Exact non-dimensional scaling identity for the SWE mechanical energy head: for all $h \ne 0$,
$$g \tilde h + \frac{1}{2}\frac{\tilde u^2 + \tilde v^2}{\tilde h^2} =
  (10^4)^{-1}\left(g h + \frac{1}{2}(u^2 + v^2)\right).$$ -/
theorem sweMechHead_nondim_eq {g h u v : ℝ} (hh : h ≠ 0) :
    sweMechHead g (sweTildeH h) (sweTildeU h u) (sweTildeV h v) =
      (10 ^ 4 : ℝ)⁻¹ * (g * h + (1 / 2) * (u ^ 2 + v ^ 2)) := by
  rw [sweMechHead_def, sweTildeH_def, sweTildeU_def, sweTildeV_def]
  field_simp [hh]

/-- Velocity recovery from non-dimensional variables $(\tilde h, \tilde u, \tilde v)$ when
$h \ne 0$: $u = 10^2 \tilde u / \tilde h$ and $v = 10^2 \tilde v / \tilde h$. -/
theorem swe_velocity_recovery {h u v : ℝ} (hh : h ≠ 0) :
    10 ^ 2 * (sweTildeU h u / sweTildeH h) = u ∧
      10 ^ 2 * (sweTildeV h v / sweTildeH h) = v := by
  rw [sweTildeH_def, sweTildeU_def, sweTildeV_def]
  constructor <;> field_simp [hh]

/-- Positivity of `sweMechHead` for $g > 0$ and $\tilde h > 0$. -/
theorem sweMechHead_pos {g h_tilde : ℝ} (hg : 0 < g) (hh : 0 < h_tilde) (u_tilde v_tilde : ℝ) :
    0 < sweMechHead g h_tilde u_tilde v_tilde := by
  rw [sweMechHead_def]
  have h1 : 0 < g * h_tilde := mul_pos hg hh
  have h2 : 0 ≤ (1 / 2 : ℝ) * (u_tilde ^ 2 + v_tilde ^ 2) / h_tilde ^ 2 := by positivity
  linarith

/-- Combined SWE mesh density function
$$\mathbb{M} = \mathbb{M}(\tilde h) \cap
  \mathbb{M}\!\left(g\tilde h + \frac{1}{2}(\tilde u^2 + \tilde v^2)/\tilde h^2\right)$$
intersecting the regularized Hessian metric tensors (`hessianMetricTensor`) of the non-dimensional
wave height and mechanical energy head. -/
noncomputable def sweCombinedMetric {d : ℕ} (α₁ α₂ : ℝ)
    (H_tildeH H_mechHead : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  metricIntersect (hessianMetricTensor α₁ H_tildeH) (hessianMetricTensor α₂ H_mechHead)

theorem sweCombinedMetric_def {d : ℕ} (α₁ α₂ : ℝ)
    (H_tildeH H_mechHead : Matrix (Fin d) (Fin d) ℝ) :
    sweCombinedMetric α₁ α₂ H_tildeH H_mechHead =
      metricIntersect (hessianMetricTensor α₁ H_tildeH) (hessianMetricTensor α₂ H_mechHead) :=
  by rfl

/-- Pointwise 2D shallow-water combined metric tensor at $x \in \mathbb{R}^2$ built directly from
the spatial Fréchet Hessians of `y ↦ sweTildeH (h y)` and
`y ↦ sweMechHead g (sweTildeH (h y)) (sweTildeU (u y) (h y)) (sweTildeV (v y) (h y))`. -/
noncomputable def sweStateCombinedMetric2D (g α₁ α₂ : ℝ)
    (h u v : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  sweCombinedMetric α₁ α₂
    (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (fun y ↦ sweTildeH (h y))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (fun y ↦
        sweMechHead g (sweTildeH (h y)) (sweTildeU (u y) (h y)) (sweTildeV (v y) (h y)))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))

theorem sweStateCombinedMetric2D_def (g α₁ α₂ : ℝ)
    (h u v : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sweStateCombinedMetric2D g α₁ α₂ h u v x =
      sweCombinedMetric α₁ α₂
        (Matrix.of fun i j ↦
          fderiv ℝ (fderiv ℝ (fun y ↦ sweTildeH (h y))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (Matrix.of fun i j ↦
          fderiv ℝ (fderiv ℝ (fun y ↦
            sweMechHead g (sweTildeH (h y)) (sweTildeU (u y) (h y)) (sweTildeV (v y) (h y)))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
  by rfl

/-- For $\alpha_1 > 0$ and $\alpha_2 > 0$, `sweCombinedMetric α₁ α₂ H₁ H₂` is symmetric positive
definite. -/
theorem posDef_sweCombinedMetric {d : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (H₁ H₂ : Matrix (Fin d) (Fin d) ℝ) :
    (sweCombinedMetric α₁ α₂ H₁ H₂).PosDef :=
  posDef_metricIntersect (posDef_hessianMetricTensor hα₁ H₁) (posDef_hessianMetricTensor hα₂ H₂)

/-- For $\alpha_1 > 0$ and $\alpha_2 > 0$, `sweCombinedMetric α₁ α₂ H₁ H₂` is symmetric. -/
theorem isSymm_sweCombinedMetric {d : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (H₁ H₂ : Matrix (Fin d) (Fin d) ℝ) :
    (sweCombinedMetric α₁ α₂ H₁ H₂).IsSymm :=
  isSymm_metricIntersect (posDef_hessianMetricTensor hα₁ H₁) (posDef_hessianMetricTensor hα₂ H₂)

/-- Symmetry of `sweCombinedMetric` under swapping `(α₁, H₁)` and `(α₂, H₂)`. -/
theorem sweCombinedMetric_comm {d : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (H₁ H₂ : Matrix (Fin d) (Fin d) ℝ) :
    sweCombinedMetric α₁ α₂ H₁ H₂ = sweCombinedMetric α₂ α₁ H₂ H₁ :=
  metricIntersect_comm (posDef_hessianMetricTensor hα₁ H₁) (posDef_hessianMetricTensor hα₂ H₂)

/-- Idempotence of `sweCombinedMetric` when the wave-height and mechanical-head Hessian metrics
coincide. -/
@[simp]
theorem sweCombinedMetric_self {d : ℕ} {α₁ : ℝ} (hα₁ : 0 < α₁) (H₁ : Matrix (Fin d) (Fin d) ℝ) :
    sweCombinedMetric α₁ α₁ H₁ H₁ = hessianMetricTensor α₁ H₁ :=
  metricIntersect_self (posDef_hessianMetricTensor hα₁ H₁)

/-- Loewner dominance of `sweCombinedMetric` over both component Hessian metric tensors. -/
theorem posSemidef_sweCombinedMetric_sub {d : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (H₁ H₂ : Matrix (Fin d) (Fin d) ℝ) :
    (sweCombinedMetric α₁ α₂ H₁ H₂ - hessianMetricTensor α₁ H₁).PosSemidef ∧
      (sweCombinedMetric α₁ α₂ H₁ H₂ - hessianMetricTensor α₂ H₂).PosSemidef :=
  ⟨posSemidef_metricIntersect_sub_left
      (posDef_hessianMetricTensor hα₁ H₁) (posDef_hessianMetricTensor hα₂ H₂),
    posSemidef_metricIntersect_sub_right
      (posDef_hessianMetricTensor hα₁ H₁) (posDef_hessianMetricTensor hα₂ H₂)⟩

/-- Determinant dominance and unit lower bound $\det(\mathbb{M}) \ge 1$ for `sweCombinedMetric`. -/
theorem det_le_det_sweCombinedMetric {d : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (H₁ H₂ : Matrix (Fin d) (Fin d) ℝ) :
    (hessianMetricTensor α₁ H₁).det ≤ (sweCombinedMetric α₁ α₂ H₁ H₂).det ∧
      (hessianMetricTensor α₂ H₂).det ≤ (sweCombinedMetric α₁ α₂ H₁ H₂).det ∧
      1 ≤ (sweCombinedMetric α₁ α₂ H₁ H₂).det := by
  have h₁ := det_le_det_metricIntersect_left
    (posDef_hessianMetricTensor hα₁ H₁) (posDef_hessianMetricTensor hα₂ H₂)
  have h₂ := det_le_det_metricIntersect_right
    (posDef_hessianMetricTensor hα₁ H₁) (posDef_hessianMetricTensor hα₂ H₂)
  exact ⟨h₁, h₂, (one_le_det_hessianMetricTensor hα₁ H₁).trans h₁⟩

/-- For $\alpha_1 > 0$ and $\alpha_2 > 0$, `sweStateCombinedMetric2D` is SPD with determinant at
least $1$ at every spatial point $x \in \mathbb{R}^2$. -/
theorem posDef_sweStateCombinedMetric2D {α₁ α₂ : ℝ} (g : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (h u v : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (sweStateCombinedMetric2D g α₁ α₂ h u v x).PosDef ∧
      1 ≤ (sweStateCombinedMetric2D g α₁ α₂ h u v x).det :=
  ⟨posDef_sweCombinedMetric hα₁ hα₂ _ _, (det_le_det_sweCombinedMetric hα₁ hα₂ _ _).2.2⟩

/-! ### 3. Coupled 1D Kuramoto--Sivashinsky Equations, Viscosity, and Backward Euler -/

/-- Odd reflection on $\mathbb{R}$ extending a function defined on $[0, \infty)$:
`oddReflect u x = u x` for $0 \le x$ and `-u (-x)` for $x < 0$. -/
noncomputable def oddReflect (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then u x else -u (-x)

theorem oddReflect_def (u : ℝ → ℝ) (x : ℝ) :
    oddReflect u x = if 0 ≤ x then u x else -u (-x) := rfl

/-- Evaluation of `oddReflect u` on $x \ge 0$. -/
theorem oddReflect_of_nonneg {u : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) : oddReflect u x = u x := by
  rw [oddReflect_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `oddReflect u` on $x < 0$. -/
theorem oddReflect_of_neg {u : ℝ → ℝ} {x : ℝ} (hx : x < 0) : oddReflect u x = -u (-x) := by
  rw [oddReflect_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

@[simp]
theorem oddReflect_zero {u : ℝ → ℝ} (hu0 : u 0 = 0) : oddReflect u 0 = 0 := by
  rw [oddReflect_of_nonneg le_rfl, hu0]

/-- Odd symmetry `oddReflect u (-x) = -oddReflect u x` for all $x \in \mathbb{R}$ when
$u(0) = 0$. -/
theorem oddReflect_neg {u : ℝ → ℝ} (hu0 : u 0 = 0) (x : ℝ) :
    oddReflect u (-x) = -oddReflect u x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [oddReflect_of_neg hx, oddReflect_of_nonneg (neg_nonneg.mpr hx.le), neg_neg]
  · simp [hu0]
  · rw [oddReflect_of_nonneg hx.le, oddReflect_of_neg (neg_lt_zero.mpr hx), neg_neg]

/-- When $u(0) = 0$ and $u$ has right derivative $d$ on $[0, \infty)$ at $0$, `oddReflect u` is
two-sided differentiable at $0$ with derivative $d$. -/
theorem hasDerivAt_oddReflect_zero {u : ℝ → ℝ} {d : ℝ} (hu0 : u 0 = 0)
    (hd : HasDerivWithinAt u d (Set.Ici 0) 0) :
    HasDerivAt (oddReflect u) d 0 := by
  have hIci : HasDerivWithinAt (oddReflect u) d (Set.Ici 0) 0 :=
    hd.congr (fun _ hy ↦ oddReflect_of_nonneg hy) (oddReflect_of_nonneg le_rfl)
  have hIic : HasDerivWithinAt (oddReflect u) d (Set.Iic 0) 0 := by
    have hneg_map : Set.MapsTo Neg.neg (Set.Iic (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
      fun _ hy ↦ neg_nonneg.mpr hy
    have hneg : HasDerivWithinAt Neg.neg (-1) (Set.Iic (0 : ℝ)) 0 :=
      (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
    have hd0 : HasDerivWithinAt u d (Set.Ici 0) (-0) := by simpa using hd
    have hcomp0 : HasDerivWithinAt (-u ∘ Neg.neg) (-(d * -1)) (Set.Iic (0 : ℝ)) 0 :=
      (hd0.comp 0 hneg hneg_map).neg
    have hcomp : HasDerivWithinAt (fun y ↦ -u (-y)) d (Set.Iic (0 : ℝ)) 0 :=
      (hcomp0.congr_deriv (by ring)).congr (fun _ _ ↦ rfl) rfl
    refine hcomp.congr (fun y hy ↦ ?_) (by simp [hu0])
    rcases eq_or_lt_of_le hy with rfl | hy_lt
    · simp [hu0]
    · exact oddReflect_of_neg hy_lt
  rw [← hasDerivWithinAt_univ, show (Set.univ : Set ℝ) = Set.Ici 0 ∪ Set.Iic 0 from
    (Set.Ici_union_Iic).symm]
  exact hIci.union hIic

/-- Storm-tracker space-time fourth-order viscosity
$$\mu_2(x, t) = \mu_{\min} + (\mu_{\max} - \mu_{\min})
  \bigl(1 - |\sin(\pi (x + \omega \sin(2\pi t)))|\bigr)^2.$$ -/
noncomputable def stormTrackerViscosity (μ_min μ_max ω x t : ℝ) : ℝ :=
  μ_min + (μ_max - μ_min) *
    (1 - |Real.sin (Real.pi * (x + ω * Real.sin (2 * Real.pi * t)))|) ^ 2

theorem stormTrackerViscosity_def (μ_min μ_max ω x t : ℝ) :
    stormTrackerViscosity μ_min μ_max ω x t =
      μ_min + (μ_max - μ_min) *
        (1 - |Real.sin (Real.pi * (x + ω * Real.sin (2 * Real.pi * t)))|) ^ 2 := rfl

/-- Verbatim storm-tracker viscosity expression printed in the source manuscript, containing
$(\mu_{\max} - \mu_{\max})$ in place of $(\mu_{\max} - \mu_{\min})$. -/
noncomputable def stormTrackerViscosityPaperLiteral (μ_min μ_max ω x t : ℝ) : ℝ :=
  μ_min + (μ_max - μ_max) *
    (1 - |Real.sin (Real.pi * (x + ω * Real.sin (2 * Real.pi * t)))|) ^ 2

theorem stormTrackerViscosityPaperLiteral_def (μ_min μ_max ω x t : ℝ) :
    stormTrackerViscosityPaperLiteral μ_min μ_max ω x t =
      μ_min + (μ_max - μ_max) *
        (1 - |Real.sin (Real.pi * (x + ω * Real.sin (2 * Real.pi * t)))|) ^ 2 := rfl

/-- The verbatim printed storm-tracker expression collapses identically to $\mu_{\min}$. -/
@[simp]
theorem stormTrackerViscosityPaperLiteral_eq_const (μ_min μ_max ω x t : ℝ) :
    stormTrackerViscosityPaperLiteral μ_min μ_max ω x t = μ_min := by
  rw [stormTrackerViscosityPaperLiteral_def, sub_self, zero_mul, add_zero]

/-- Range enclosure $\mu_{\min} \le \mu_2(x, t) \le \mu_{\max}$ whenever
$\mu_{\min} \le \mu_{\max}$. -/
theorem stormTrackerViscosity_bounds {μ_min μ_max : ℝ} (hμ : μ_min ≤ μ_max) (ω x t : ℝ) :
    μ_min ≤ stormTrackerViscosity μ_min μ_max ω x t ∧
      stormTrackerViscosity μ_min μ_max ω x t ≤ μ_max := by
  rw [stormTrackerViscosity_def]
  have hs0 : 0 ≤ |Real.sin (Real.pi * (x + ω * Real.sin (2 * Real.pi * t)))| := abs_nonneg _
  have hs1 : |Real.sin (Real.pi * (x + ω * Real.sin (2 * Real.pi * t)))| ≤ 1 :=
    Real.abs_sin_le_one _
  have hb0 : 0 ≤ 1 - |Real.sin (Real.pi * (x + ω * Real.sin (2 * Real.pi * t)))| := by linarith
  have hb1 : 1 - |Real.sin (Real.pi * (x + ω * Real.sin (2 * Real.pi * t)))| ≤ 1 := by linarith
  have hsq0 : 0 ≤ (1 - |Real.sin (Real.pi * (x + ω * Real.sin (2 * Real.pi * t)))|) ^ 2 :=
    sq_nonneg _
  have hsq1 : (1 - |Real.sin (Real.pi * (x + ω * Real.sin (2 * Real.pi * t)))|) ^ 2 ≤ 1 := by
    nlinarith
  have hd : 0 ≤ μ_max - μ_min := sub_nonneg.mpr hμ
  constructor <;> nlinarith

/-- Strict positivity of `stormTrackerViscosity` whenever $0 < \mu_{\min} \le \mu_{\max}$. -/
theorem stormTrackerViscosity_pos {μ_min μ_max : ℝ} (hpos : 0 < μ_min) (hμ : μ_min ≤ μ_max)
    (ω x t : ℝ) :
    0 < stormTrackerViscosity μ_min μ_max ω x t :=
  lt_of_lt_of_le hpos (stormTrackerViscosity_bounds hμ ω x t).1

/-- Attainment of the upper viscosity bound $\mu_{\max}$ at $(x, t) = (0, 0)$. -/
@[simp]
theorem stormTrackerViscosity_zero_zero (μ_min μ_max ω : ℝ) :
    stormTrackerViscosity μ_min μ_max ω 0 0 = μ_max := by
  simp [stormTrackerViscosity_def]

/-- Attainment of the lower viscosity bound $\mu_{\min}$ at $(x, t) = (1/2, 0)$. -/
theorem stormTrackerViscosity_half_zero (μ_min μ_max ω : ℝ) :
    stormTrackerViscosity μ_min μ_max ω (1 / 2) 0 = μ_min := by
  rw [stormTrackerViscosity_def]
  have harg : Real.pi * (1 / 2 + ω * Real.sin (2 * Real.pi * 0)) = Real.pi / 2 := by simp; ring
  rw [harg, Real.sin_pi_div_two]
  norm_num

/-- Spatial periodicity `x ↦ x + 1` and temporal periodicity `t ↦ t + 1` of
`stormTrackerViscosity`. -/
theorem stormTrackerViscosity_periodic (μ_min μ_max ω x t : ℝ) :
    stormTrackerViscosity μ_min μ_max ω (x + 1) t = stormTrackerViscosity μ_min μ_max ω x t ∧
      stormTrackerViscosity μ_min μ_max ω x (t + 1) =
        stormTrackerViscosity μ_min μ_max ω x t := by
  have hx :
      |Real.sin (Real.pi * (x + 1 + ω * Real.sin (2 * Real.pi * t)))| =
        |Real.sin (Real.pi * (x + ω * Real.sin (2 * Real.pi * t)))| := by
    have harg : Real.pi * (x + 1 + ω * Real.sin (2 * Real.pi * t)) =
        Real.pi * (x + ω * Real.sin (2 * Real.pi * t)) + Real.pi := by ring
    rw [harg, Real.sin_add_pi, abs_neg]
  have ht : Real.sin (2 * Real.pi * (t + 1)) = Real.sin (2 * Real.pi * t) := by
    have harg : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    rw [harg, Real.sin_add, Real.sin_two_pi, Real.cos_two_pi]; ring
  exact ⟨by rw [stormTrackerViscosity_def, hx, ← stormTrackerViscosity_def],
    by rw [stormTrackerViscosity_def, ht, ← stormTrackerViscosity_def]⟩

/-- Non-constancy of `stormTrackerViscosity` in both $x$ and $t$ at
$(\mu_{\min}, \mu_{\max}, \omega) = (2.5 \cdot 10^{-3}, 5 \cdot 10^{-2}, 1/5)$, contrasted with
`stormTrackerViscosityPaperLiteral`. -/
theorem stormTrackerViscosity_nonconstant_space_time :
    stormTrackerViscosity (2.5e-3) (5e-2) (1 / 5) 0 0 ≠
        stormTrackerViscosity (2.5e-3) (5e-2) (1 / 5) (1 / 2) 0 ∧
      stormTrackerViscosity (2.5e-3) (5e-2) (1 / 5) 0 0 ≠
        stormTrackerViscosity (2.5e-3) (5e-2) (1 / 5) 0 (1 / 4) ∧
      stormTrackerViscosityPaperLiteral (2.5e-3) (5e-2) (1 / 5) 0 0 ≠
        stormTrackerViscosity (2.5e-3) (5e-2) (1 / 5) 0 0 := by
  have h00 : stormTrackerViscosity (2.5e-3) (5e-2) (1 / 5) 0 0 = 5e-2 :=
    stormTrackerViscosity_zero_zero _ _ _
  have hh0 : stormTrackerViscosity (2.5e-3) (5e-2) (1 / 5) (1 / 2) 0 = 2.5e-3 :=
    stormTrackerViscosity_half_zero _ _ _
  have ht : stormTrackerViscosity (2.5e-3) (5e-2) (1 / 5) 0 (1 / 4) < 5e-2 := by
    rw [stormTrackerViscosity_def]
    have harg :
        Real.pi * (0 + (1 / 5 : ℝ) * Real.sin (2 * Real.pi * (1 / 4 : ℝ))) = Real.pi / 5 := by
      have h2 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
      rw [h2, Real.sin_pi_div_two]; ring
    rw [harg]
    have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by norm_num))
        (div_lt_self Real.pi_pos (by norm_num))
    have hsin_le : Real.sin (Real.pi / 5) ≤ 1 := Real.sin_le_one _
    rw [abs_of_pos hsin_pos]
    have hsq_lt : (1 - Real.sin (Real.pi / 5)) ^ 2 < 1 := by nlinarith
    nlinarith
  have hlit : stormTrackerViscosityPaperLiteral (2.5e-3) (5e-2) (1 / 5) 0 0 = 2.5e-3 :=
    stormTrackerViscosityPaperLiteral_eq_const _ _ _ _ _
  exact ⟨by rw [h00, hh0]; norm_num, by rw [h00]; exact ne_of_gt ht,
    by rw [hlit, h00]; norm_num⟩

/-- Linearly implicit advection splitting approximation
$u_n (u_x)_{n+1} + u_{n+1} (u_x)_n - u_n (u_x)_n$ of $(u u_x)_{n+1}$. -/
def advectionLinearSplit (u_n ux_n u_next ux_next : ℝ) : ℝ :=
  u_n * ux_next + u_next * ux_n - u_n * ux_n

theorem advectionLinearSplit_def (u_n ux_n u_next ux_next : ℝ) :
    advectionLinearSplit u_n ux_n u_next ux_next = u_n * ux_next + u_next * ux_n - u_n * ux_n :=
  rfl

/-- Exact quadratic error identity for `advectionLinearSplit`:
$$u_{n+1} (u_x)_{n+1} - \bigl(u_n (u_x)_{n+1} + u_{n+1} (u_x)_n - u_n (u_x)_n\bigr) =
  (u_{n+1} - u_n) \bigl((u_x)_{n+1} - (u_x)_n\bigr).$$ -/
theorem advectionLinearSplit_error (u_n ux_n u_next ux_next : ℝ) :
    u_next * ux_next - advectionLinearSplit u_n ux_n u_next ux_next =
      (u_next - u_n) * (ux_next - ux_n) := by
  rw [advectionLinearSplit_def]; ring

/-- Exactness of `advectionLinearSplit` when $u_{n+1} = u_n$ or $(u_x)_{n+1} = (u_x)_n$. -/
theorem advectionLinearSplit_eq_of_eq {u_n ux_n u_next ux_next : ℝ}
    (h : u_next = u_n ∨ ux_next = ux_n) :
    advectionLinearSplit u_n ux_n u_next ux_next = u_next * ux_next := by
  have herr := advectionLinearSplit_error u_n ux_n u_next ux_next
  rcases h with rfl | rfl <;> linarith

/-- Second-order increment bound $|u_{n+1} (u_x)_{n+1} - \mathrm{split}| \le C_1 C_2 \Delta t^2$
when $|u_{n+1} - u_n| \le C_1 \Delta t$ and $|(u_x)_{n+1} - (u_x)_n| \le C_2 \Delta t$. -/
theorem abs_advectionLinearSplit_error_le {u_n ux_n u_next ux_next C₁ C₂ Δt : ℝ}
    (h1 : |u_next - u_n| ≤ C₁ * Δt) (h2 : |ux_next - ux_n| ≤ C₂ * Δt) :
    |u_next * ux_next - advectionLinearSplit u_n ux_n u_next ux_next| ≤ C₁ * C₂ * Δt ^ 2 := by
  rw [advectionLinearSplit_error, abs_mul]
  calc
    |u_next - u_n| * |ux_next - ux_n| ≤ (C₁ * Δt) * (C₂ * Δt) :=
      mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
    _ = C₁ * C₂ * Δt ^ 2 := by ring

/-- Left-hand side of the rescaled linearly implicit backward Euler step for the $u$-component of
the coupled Kuramoto--Sivashinsky system. -/
noncomputable def kseBackwardEulerLhsU
    (L₁ μ₁ c₁ Δt u_n ux_n u_next ux_next uxx_next uxxxx_next v_next : ℝ) : ℝ :=
  u_next + Δt * ((1 / L₁) * (u_n * ux_next + u_next * ux_n) +
    (1 / L₁ ^ 2) * uxx_next + (μ₁ / L₁ ^ 4) * uxxxx_next + c₁ * (u_next - v_next))

/-- Left-hand side of the rescaled linearly implicit backward Euler step for the $v$-component of
the coupled Kuramoto--Sivashinsky system. -/
noncomputable def kseBackwardEulerLhsV
    (L₂ μ₂ c₂ Δt v_n vx_n v_next vx_next vxx_next vxxxx_next u_next : ℝ) : ℝ :=
  v_next + Δt * ((1 / L₂) * (v_n * vx_next + v_next * vx_n) +
    (1 / L₂ ^ 2) * vxx_next + (μ₂ / L₂ ^ 4) * vxxxx_next + c₂ * (v_next - u_next))

/-- Right-hand side of the rescaled linearly implicit backward Euler step for either KSE
component. -/
noncomputable def kseBackwardEulerRhs (L Δt u_n ux_n : ℝ) : ℝ :=
  u_n + (Δt / L) * (u_n * ux_n)

theorem kseBackwardEulerLhsU_def
    (L₁ μ₁ c₁ Δt u_n ux_n u_next ux_next uxx_next uxxxx_next v_next : ℝ) :
    kseBackwardEulerLhsU L₁ μ₁ c₁ Δt u_n ux_n u_next ux_next uxx_next uxxxx_next v_next =
      u_next + Δt * ((1 / L₁) * (u_n * ux_next + u_next * ux_n) +
        (1 / L₁ ^ 2) * uxx_next + (μ₁ / L₁ ^ 4) * uxxxx_next + c₁ * (u_next - v_next)) := rfl

theorem kseBackwardEulerLhsV_def
    (L₂ μ₂ c₂ Δt v_n vx_n v_next vx_next vxx_next vxxxx_next u_next : ℝ) :
    kseBackwardEulerLhsV L₂ μ₂ c₂ Δt v_n vx_n v_next vx_next vxx_next vxxxx_next u_next =
      v_next + Δt * ((1 / L₂) * (v_n * vx_next + v_next * vx_n) +
        (1 / L₂ ^ 2) * vxx_next + (μ₂ / L₂ ^ 4) * vxxxx_next + c₂ * (v_next - u_next)) := rfl

theorem kseBackwardEulerRhs_def (L Δt u_n ux_n : ℝ) :
    kseBackwardEulerRhs L Δt u_n ux_n = u_n + (Δt / L) * (u_n * ux_n) := rfl

/-- Equivalence of the $u$-component linearly implicit backward Euler equation with its
explicit `advectionLinearSplit` time-difference form. -/
theorem kseBackwardEulerU_iff_split
    (L₁ μ₁ c₁ Δt u_n ux_n u_next ux_next uxx_next uxxxx_next v_next : ℝ) :
    kseBackwardEulerLhsU L₁ μ₁ c₁ Δt u_n ux_n u_next ux_next uxx_next uxxxx_next v_next =
        kseBackwardEulerRhs L₁ Δt u_n ux_n ↔
      (u_next - u_n) + Δt * ((1 / L₁) * advectionLinearSplit u_n ux_n u_next ux_next +
        (1 / L₁ ^ 2) * uxx_next + (μ₁ / L₁ ^ 4) * uxxxx_next - c₁ * (v_next - u_next)) = 0 := by
  rw [kseBackwardEulerLhsU_def, kseBackwardEulerRhs_def, advectionLinearSplit_def]
  have hid :
      (u_next - u_n) + Δt * ((1 / L₁) * (u_n * ux_next + u_next * ux_n - u_n * ux_n) +
        (1 / L₁ ^ 2) * uxx_next + (μ₁ / L₁ ^ 4) * uxxxx_next - c₁ * (v_next - u_next)) =
      (u_next + Δt * ((1 / L₁) * (u_n * ux_next + u_next * ux_n) +
        (1 / L₁ ^ 2) * uxx_next + (μ₁ / L₁ ^ 4) * uxxxx_next + c₁ * (u_next - v_next))) -
      (u_n + (Δt / L₁) * (u_n * ux_n)) := by ring
  rw [hid, sub_eq_zero]

/-- Equivalence of the $v$-component linearly implicit backward Euler equation with its
explicit `advectionLinearSplit` time-difference form. -/
theorem kseBackwardEulerV_iff_split
    (L₂ μ₂ c₂ Δt v_n vx_n v_next vx_next vxx_next vxxxx_next u_next : ℝ) :
    kseBackwardEulerLhsV L₂ μ₂ c₂ Δt v_n vx_n v_next vx_next vxx_next vxxxx_next u_next =
        kseBackwardEulerRhs L₂ Δt v_n vx_n ↔
      (v_next - v_n) + Δt * ((1 / L₂) * advectionLinearSplit v_n vx_n v_next vx_next +
        (1 / L₂ ^ 2) * vxx_next + (μ₂ / L₂ ^ 4) * vxxxx_next - c₂ * (u_next - v_next)) = 0 := by
  rw [kseBackwardEulerLhsV_def, kseBackwardEulerRhs_def, advectionLinearSplit_def]
  have hid :
      (v_next - v_n) + Δt * ((1 / L₂) * (v_n * vx_next + v_next * vx_n - v_n * vx_n) +
        (1 / L₂ ^ 2) * vxx_next + (μ₂ / L₂ ^ 4) * vxxxx_next - c₂ * (u_next - v_next)) =
      (v_next + Δt * ((1 / L₂) * (v_n * vx_next + v_next * vx_n) +
        (1 / L₂ ^ 2) * vxx_next + (μ₂ / L₂ ^ 4) * vxxxx_next + c₂ * (v_next - u_next))) -
      (v_n + (Δt / L₂) * (v_n * vx_n)) := by ring
  rw [hid, sub_eq_zero]

/-- Helper: scalar multiplication commutes with `iteratedDeriv k` on `C^k` functions. -/
private theorem iteratedDeriv_const_mul_of_contDiff :
    ∀ (k : ℕ) (c : ℝ) {g : ℝ → ℝ}, ContDiff ℝ k g →
      ∀ ξ : ℝ, iteratedDeriv k (fun η ↦ c * g η) ξ = c * iteratedDeriv k g ξ
  | 0, _, _, _, _ => by simp
  | k + 1, c, g, hg, ξ => by
      have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_cast)
      have hderiv_eq : deriv (fun η ↦ c * g η) = fun η ↦ c * deriv g η := by
        ext η; exact ((hg_diff η).hasDerivAt.const_mul c).deriv
      have hg' : ContDiff ℝ k (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
      rw [iteratedDeriv_succ', hderiv_eq,
        iteratedDeriv_const_mul_of_contDiff k c hg' ξ, iteratedDeriv_succ']

private theorem iteratedDeriv_comp_mul_left :
    ∀ (k : ℕ) (L : ℝ) {u : ℝ → ℝ}, ContDiff ℝ k u →
      ∀ ξ : ℝ, iteratedDeriv k (fun η ↦ u (L * η)) ξ = L ^ k * iteratedDeriv k u (L * ξ)
  | 0, _, _, _, _ => by simp
  | k + 1, L, u, hu, ξ => by
      have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_cast)
      have hderiv_eq : deriv (fun η ↦ u (L * η)) = fun η ↦ L * deriv u (L * η) := by
        ext η; exact (((hu_diff (L * η)).hasDerivAt.comp η
          ((hasDerivAt_id η).const_mul L)).deriv).trans (by ring)
      have hu' : ContDiff ℝ k (deriv u) := (contDiff_succ_iff_deriv.mp hu).2.2
      have hcomp_cd : ContDiff ℝ k (fun η ↦ deriv u (L * η)) :=
        hu'.comp (contDiff_const.mul contDiff_id)
      rw [iteratedDeriv_succ', hderiv_eq, iteratedDeriv_const_mul_of_contDiff k L hcomp_cd ξ,
        iteratedDeriv_comp_mul_left k L hu' ξ, iteratedDeriv_succ']
      ring

/-- Spatial rescaling formula on `ContDiff ℝ 4` functions for $x = L \xi$ ($L \ne 0$):
$\partial_x^k u(L \xi) = L^{-k} \partial_\xi^k (u \circ (L \cdot))(\xi)$ for all $k \le 4$. -/
theorem iteratedDeriv_rescaled {L : ℝ} (hL : L ≠ 0) {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    {k : ℕ} (hk : k ≤ 4) (ξ : ℝ) :
    iteratedDeriv k u (L * ξ) = (L ^ k)⁻¹ * iteratedDeriv k (fun η ↦ u (L * η)) ξ := by
  have huk : ContDiff ℝ k u := hu.of_le (by exact_mod_cast hk)
  rw [iteratedDeriv_comp_mul_left k L huk ξ, inv_mul_cancel_left₀ (pow_ne_zero k hL)]

private theorem spatial_rescaling_derivatives {L : ℝ} (hL : L ≠ 0) {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (ξ : ℝ) :
    deriv u (L * ξ) = L⁻¹ * deriv (fun η ↦ u (L * η)) ξ ∧
      iteratedDeriv 2 u (L * ξ) = (L ^ 2)⁻¹ * iteratedDeriv 2 (fun η ↦ u (L * η)) ξ ∧
      iteratedDeriv 4 u (L * ξ) = (L ^ 4)⁻¹ * iteratedDeriv 4 (fun η ↦ u (L * η)) ξ :=
  ⟨by simpa only [iteratedDeriv_one, pow_one] using
      iteratedDeriv_rescaled hL hu (k := 1) (by norm_num) ξ,
    iteratedDeriv_rescaled hL hu (k := 2) (by norm_num) ξ,
    iteratedDeriv_rescaled hL hu (k := 4) le_rfl ξ⟩

/-- Coupled 1D Kuramoto--Sivashinsky PDE system on $(0, L_1) \times (0, L_2)$ coupled at matching
normalized spatial coordinate $\xi = x_1 / L_1 = x_2 / L_2 \in (0, 1)$, with normalized
storm-tracker viscosity $\mu_2(x / L_2, t)$ and homogeneous Dirichlet and second-derivative
boundary conditions at $0$ and $L_i$. -/
def IsCoupledKSESolution (L₁ L₂ μ₁ c₁ c₂ : ℝ) (μ₂ : ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, 0 < x → x < L₁ →
    deriv (fun s ↦ u x s) t + u x t * deriv (fun x' ↦ u x' t) x +
      iteratedDeriv 2 (fun x' ↦ u x' t) x + μ₁ * iteratedDeriv 4 (fun x' ↦ u x' t) x =
      c₁ * (v (L₂ / L₁ * x) t - u x t)) ∧
  (∀ x t, 0 < x → x < L₂ →
    deriv (fun s ↦ v x s) t + v x t * deriv (fun x' ↦ v x' t) x +
      iteratedDeriv 2 (fun x' ↦ v x' t) x + μ₂ (x / L₂) t * iteratedDeriv 4 (fun x' ↦ v x' t) x =
      c₂ * (u (L₁ / L₂ * x) t - v x t)) ∧
  (∀ t, u 0 t = 0 ∧ u L₁ t = 0 ∧ v 0 t = 0 ∧ v L₂ t = 0 ∧
    iteratedDeriv 2 (fun x' ↦ u x' t) 0 = 0 ∧ iteratedDeriv 2 (fun x' ↦ u x' t) L₁ = 0 ∧
    iteratedDeriv 2 (fun x' ↦ v x' t) 0 = 0 ∧ iteratedDeriv 2 (fun x' ↦ v x' t) L₂ = 0)

theorem isCoupledKSESolution_def (L₁ L₂ μ₁ c₁ c₂ : ℝ) (μ₂ : ℝ → ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    IsCoupledKSESolution L₁ L₂ μ₁ c₁ c₂ μ₂ u v =
      ((∀ x t, 0 < x → x < L₁ →
        deriv (fun s ↦ u x s) t + u x t * deriv (fun x' ↦ u x' t) x +
          iteratedDeriv 2 (fun x' ↦ u x' t) x + μ₁ * iteratedDeriv 4 (fun x' ↦ u x' t) x =
          c₁ * (v (L₂ / L₁ * x) t - u x t)) ∧
      (∀ x t, 0 < x → x < L₂ →
        deriv (fun s ↦ v x s) t + v x t * deriv (fun x' ↦ v x' t) x +
          iteratedDeriv 2 (fun x' ↦ v x' t) x +
            μ₂ (x / L₂) t * iteratedDeriv 4 (fun x' ↦ v x' t) x =
          c₂ * (u (L₁ / L₂ * x) t - v x t)) ∧
      (∀ t, u 0 t = 0 ∧ u L₁ t = 0 ∧ v 0 t = 0 ∧ v L₂ t = 0 ∧
        iteratedDeriv 2 (fun x' ↦ u x' t) 0 = 0 ∧ iteratedDeriv 2 (fun x' ↦ u x' t) L₁ = 0 ∧
        iteratedDeriv 2 (fun x' ↦ v x' t) 0 = 0 ∧ iteratedDeriv 2 (fun x' ↦ v x' t) L₂ = 0)) := rfl

/-- Rescaled unit-interval form of the coupled Kuramoto--Sivashinsky PDEs on $\xi \in (0, 1)$ for
$C^4$ solutions on $(0, L_1) \times (0, L_2)$ with $L_1, L_2 > 0$, matching the linearly implicit
backward Euler operator equations and dimensionless viscosity $\mu_2(\xi, t)$. -/
theorem isCoupledKSESolution_rescaled {L₁ L₂ μ₁ c₁ c₂ : ℝ} {μ₂ : ℝ → ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hu : ∀ t, ContDiff ℝ 4 (fun x ↦ u x t)) (hv : ∀ t, ContDiff ℝ 4 (fun x ↦ v x t))
    (hsol : IsCoupledKSESolution L₁ L₂ μ₁ c₁ c₂ μ₂ u v) (ξ t : ℝ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    let u_tilde := fun η s ↦ u (L₁ * η) s
    let v_tilde := fun η s ↦ v (L₂ * η) s
    deriv (fun s ↦ u_tilde ξ s) t +
        (1 / L₁) * (u_tilde ξ t * deriv (fun η ↦ u_tilde η t) ξ) +
        (1 / L₁ ^ 2) * iteratedDeriv 2 (fun η ↦ u_tilde η t) ξ +
        (μ₁ / L₁ ^ 4) * iteratedDeriv 4 (fun η ↦ u_tilde η t) ξ =
        c₁ * (v_tilde ξ t - u_tilde ξ t) ∧
      deriv (fun s ↦ v_tilde ξ s) t +
        (1 / L₂) * (v_tilde ξ t * deriv (fun η ↦ v_tilde η t) ξ) +
        (1 / L₂ ^ 2) * iteratedDeriv 2 (fun η ↦ v_tilde η t) ξ +
        (μ₂ ξ t / L₂ ^ 4) * iteratedDeriv 4 (fun η ↦ v_tilde η t) ξ =
        c₂ * (u_tilde ξ t - v_tilde ξ t) := by
  intro u_tilde v_tilde
  obtain ⟨hu_pde, hv_pde, _⟩ := hsol
  obtain ⟨du1, du2, du4⟩ := spatial_rescaling_derivatives hL₁.ne' (hu t) ξ
  obtain ⟨dv1, dv2, dv4⟩ := spatial_rescaling_derivatives hL₂.ne' (hv t) ξ
  have hu_eq := hu_pde (L₁ * ξ) t (mul_pos hL₁ hξ0) (by nlinarith)
  have hv_eq := hv_pde (L₂ * ξ) t (mul_pos hL₂ hξ0) (by nlinarith)
  have hc1 : L₂ / L₁ * (L₁ * ξ) = L₂ * ξ := by field_simp [hL₁.ne']
  have hc2 : L₁ / L₂ * (L₂ * ξ) = L₁ * ξ := by field_simp [hL₂.ne']
  have hμ : (L₂ * ξ) / L₂ = ξ := mul_div_cancel_left₀ ξ hL₂.ne'
  rw [du1, du2, du4, hc1] at hu_eq
  rw [dv1, dv2, dv4, hc2, hμ] at hv_eq
  exact ⟨by convert hu_eq using 1; ring, by convert hv_eq using 1; ring⟩

/-- The identically zero pair `(0, 0)` is a stationary solution of `IsCoupledKSESolution`. -/
theorem isCoupledKSESolution_zero (L₁ L₂ μ₁ c₁ c₂ : ℝ) (μ₂ : ℝ → ℝ → ℝ) :
    IsCoupledKSESolution L₁ L₂ μ₁ c₁ c₂ μ₂ (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- Moving-observation trajectory $x_k^o(t) = x_k^o(0) + \frac{1}{4}\sin(\omega \pi t)$ on the
rescaled unit-interval KSE domain $[0, 1]$. -/
noncomputable def kseMovingObs (x₀ ω t : ℝ) : ℝ :=
  x₀ + (1 / 4) * Real.sin (ω * Real.pi * t)

theorem kseMovingObs_def (x₀ ω t : ℝ) :
    kseMovingObs x₀ ω t = x₀ + (1 / 4) * Real.sin (ω * Real.pi * t) := rfl

/-- Every KSE moving observer initialized in $[1/4, 3/4]$ remains inside the rescaled spatial
domain $[0, 1]$ for all frequencies $\omega$ and times $t$. -/
theorem kseMovingObs_mem_unitInterval {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4))
    (ω t : ℝ) :
    kseMovingObs x₀ ω t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [kseMovingObs_def]
  rw [Set.mem_Icc] at hx₀ ⊢
  have hs1 : -1 ≤ Real.sin (ω * Real.pi * t) := Real.neg_one_le_sin _
  have hs2 : Real.sin (ω * Real.pi * t) ≤ 1 := Real.sin_le_one _
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Appendix B: Nonuniform Finite Differences for KS Equations -/

/-- Nonuniform backward first-order finite difference $(u^j - u^{j-1}) / (x^j - x^{j-1})$. -/
noncomputable def nonuniformDiff1 (x u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (u j - u (j - 1)) / (x j - x (j - 1))

theorem nonuniformDiff1_def (x u : ℤ → ℝ) (j : ℤ) :
    nonuniformDiff1 x u j = (u j - u (j - 1)) / (x j - x (j - 1)) := rfl

/-- Nonuniform three-point second-order finite difference
$$\frac{2}{x^{j+1} - x^{j-1}}
  \left(\frac{u^{j+1} - u^j}{x^{j+1} - x^j} - \frac{u^j - u^{j-1}}{x^j - x^{j-1}}\right).$$ -/
noncomputable def nonuniformDiff2 (x u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (2 / (x (j + 1) - x (j - 1))) *
    ((u (j + 1) - u j) / (x (j + 1) - x j) - (u j - u (j - 1)) / (x j - x (j - 1)))

theorem nonuniformDiff2_def (x u : ℤ → ℝ) (j : ℤ) :
    nonuniformDiff2 x u j =
      (2 / (x (j + 1) - x (j - 1))) *
        ((u (j + 1) - u j) / (x (j + 1) - x j) - (u j - u (j - 1)) / (x j - x (j - 1))) := rfl

/-- Iterated fourth-order nonuniform finite difference:
`nonuniformDiff2 x (nonuniformDiff2 x u) j`. -/
noncomputable def nonuniformDiff4Iter (x u : ℤ → ℝ) (j : ℤ) : ℝ :=
  nonuniformDiff2 x (nonuniformDiff2 x u) j

theorem nonuniformDiff4Iter_def (x u : ℤ → ℝ) (j : ℤ) :
    nonuniformDiff4Iter x u j = nonuniformDiff2 x (nonuniformDiff2 x u) j := rfl

/-- Expanded four-term five-point nonuniform finite-difference stencil for $u_{xxxx}^j$. -/
noncomputable def nonuniformDiff4Expanded (x u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (2 / (x (j + 1) - x (j - 1))) * (
    (2 / ((x (j + 2) - x j) * (x (j + 1) - x j))) *
      ((u (j + 2) - u (j + 1)) / (x (j + 2) - x (j + 1)) - (u (j + 1) - u j) / (x (j + 1) - x j))
    - (2 / ((x (j + 1) - x (j - 1)) * (x (j + 1) - x j))) *
      ((u (j + 1) - u j) / (x (j + 1) - x j) - (u j - u (j - 1)) / (x j - x (j - 1)))
    - (2 / ((x (j + 1) - x (j - 1)) * (x j - x (j - 1)))) *
      ((u (j + 1) - u j) / (x (j + 1) - x j) - (u j - u (j - 1)) / (x j - x (j - 1)))
    + (2 / ((x j - x (j - 2)) * (x j - x (j - 1)))) *
      ((u j - u (j - 1)) / (x j - x (j - 1)) - (u (j - 1) - u (j - 2)) / (x (j - 1) - x (j - 2))))

theorem nonuniformDiff4Expanded_def (x u : ℤ → ℝ) (j : ℤ) :
    nonuniformDiff4Expanded x u j = (2 / (x (j + 1) - x (j - 1))) * (
      (2 / ((x (j + 2) - x j) * (x (j + 1) - x j))) *
        ((u (j + 2) - u (j + 1)) / (x (j + 2) - x (j + 1)) - (u (j + 1) - u j) / (x (j + 1) - x j))
      - (2 / ((x (j + 1) - x (j - 1)) * (x (j + 1) - x j))) *
        ((u (j + 1) - u j) / (x (j + 1) - x j) - (u j - u (j - 1)) / (x j - x (j - 1)))
      - (2 / ((x (j + 1) - x (j - 1)) * (x j - x (j - 1)))) *
        ((u (j + 1) - u j) / (x (j + 1) - x j) - (u j - u (j - 1)) / (x j - x (j - 1)))
      + (2 / ((x j - x (j - 2)) * (x j - x (j - 1)))) * ((u j - u (j - 1)) / (x j - x (j - 1)) -
        (u (j - 1) - u (j - 2)) / (x (j - 1) - x (j - 2)))) := rfl

/-- Unconditional algebraic identity between `nonuniformDiff4Iter` and
`nonuniformDiff4Expanded` for all `x u : ℤ → ℝ` and `j : ℤ`. -/
theorem nonuniformDiff4Iter_eq_expanded (x u : ℤ → ℝ) (j : ℤ) :
    nonuniformDiff4Iter x u j = nonuniformDiff4Expanded x u j := by
  have hi1 : (j + 1 : ℤ) + 1 = j + 2 := by omega
  have hi2 : (j + 1 : ℤ) - 1 = j := by omega
  have hi3 : (j - 1 : ℤ) + 1 = j := by omega
  have hi4 : (j - 1 : ℤ) - 1 = j - 2 := by omega
  rw [nonuniformDiff4Iter_def, nonuniformDiff2_def, nonuniformDiff2_def,
    nonuniformDiff2_def, nonuniformDiff2_def, nonuniformDiff4Expanded_def,
    hi1, hi2, hi3, hi4]
  simp only [sub_div, mul_div_right_comm, div_div]
  ring

/-- Helper: strict positivity of local stencil step sizes on a strictly increasing grid. -/
private theorem grid_steps_pos {x : ℤ → ℝ} (hx : StrictMono x) (j : ℤ) :
    0 < x j - x (j - 1) ∧ 0 < x (j + 1) - x j ∧ 0 < x (j + 1) - x (j - 1) :=
  ⟨sub_pos.mpr (hx (by omega)), sub_pos.mpr (hx (by omega)), sub_pos.mpr (hx (by omega))⟩

/-- Exactness of `nonuniformDiff1` on affine functions $a x + b$ for any strictly increasing
nonuniform grid. -/
theorem nonuniformDiff1_affine {x : ℤ → ℝ} (hx : StrictMono x) (a b : ℝ) (j : ℤ) :
    nonuniformDiff1 x (fun k ↦ a * x k + b) j = a := by
  have hpos := (grid_steps_pos hx j).1
  rw [nonuniformDiff1_def]; field_simp [hpos.ne']; ring

/-- Analytic derivative identification for `nonuniformDiff1` on affine functions. -/
theorem nonuniformDiff1_affine_eq_deriv {x : ℤ → ℝ} (hx : StrictMono x) (a b : ℝ) (j : ℤ) :
    nonuniformDiff1 x (fun k ↦ a * x k + b) j = deriv (fun s ↦ a * s + b) (x j) := by
  let P : Polynomial ℝ := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hfn : (fun s : ℝ ↦ a * s + b) = fun s ↦ P.eval s := by ext s; simp [P]
  rw [nonuniformDiff1_affine hx a b j, hfn, ← iteratedDeriv_one,
    NumericalAnalysis.iteratedDeriv_polynomial_eval P 1 (x j)]
  simp [P]

/-- Exactness of `nonuniformDiff2` on quadratic polynomials $a x^2 + b x + c$ for any strictly
increasing nonuniform grid. -/
theorem nonuniformDiff2_quadratic {x : ℤ → ℝ} (hx : StrictMono x) (a b c : ℝ) (j : ℤ) :
    nonuniformDiff2 x (fun k ↦ a * (x k) ^ 2 + b * x k + c) j = 2 * a := by
  obtain ⟨hL, hR, hS⟩ := grid_steps_pos hx j
  rw [nonuniformDiff2_def]; field_simp [hL.ne', hR.ne', hS.ne']; ring

/-- Analytic second-derivative identification for `nonuniformDiff2` on quadratics. -/
theorem nonuniformDiff2_quadratic_eq_deriv2 {x : ℤ → ℝ} (hx : StrictMono x)
    (a b c : ℝ) (j : ℤ) :
    nonuniformDiff2 x (fun k ↦ a * (x k) ^ 2 + b * x k + c) j =
      deriv (fun t ↦ deriv (fun s ↦ a * s ^ 2 + b * s + c) t) (x j) := by
  let P : Polynomial ℝ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hfn : (fun s : ℝ ↦ a * s ^ 2 + b * s + c) = fun s ↦ P.eval s := by ext s; simp [P]
  rw [nonuniformDiff2_quadratic hx a b c j, hfn,
    show (fun t ↦ deriv (fun s ↦ P.eval s) t) = deriv (fun s ↦ P.eval s) from rfl,
    ← iteratedDeriv_one, ← iteratedDeriv_succ',
    NumericalAnalysis.iteratedDeriv_polynomial_eval P 2 (x j)]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, P,
    Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow,
    Polynomial.derivative_C_mul_X, Polynomial.derivative_C, Polynomial.eval_mul,
    Polynomial.eval_C, add_zero]
  norm_num; ring

/-- Exact evaluation of `nonuniformDiff2` on $u(x) = x^3$ for any strictly increasing nonuniform
grid: $2(x^{j+1} + x^j + x^{j-1})$. -/
theorem nonuniformDiff2_cubic {x : ℤ → ℝ} (hx : StrictMono x) (j : ℤ) :
    nonuniformDiff2 x (fun k ↦ (x k) ^ 3) j = 2 * (x (j + 1) + x j + x (j - 1)) := by
  obtain ⟨hL, hR, hS⟩ := grid_steps_pos hx j
  rw [nonuniformDiff2_def]; field_simp [hL.ne', hR.ne', hS.ne']; ring

/-- Annihilation of all quadratic polynomials $a x^2 + b x + c$ by `nonuniformDiff4Expanded` on
every strictly increasing nonuniform grid. -/
theorem nonuniformDiff4Expanded_quadratic {x : ℤ → ℝ} (hx : StrictMono x) (a b c : ℝ) (j : ℤ) :
    nonuniformDiff4Expanded x (fun k ↦ a * (x k) ^ 2 + b * x k + c) j = 0 := by
  rw [← nonuniformDiff4Iter_eq_expanded, nonuniformDiff4Iter_def]
  have hconst : nonuniformDiff2 x (fun k ↦ a * (x k) ^ 2 + b * x k + c) = fun _ ↦ 2 * a := by
    ext k; exact nonuniformDiff2_quadratic hx a b c k
  rw [hconst, nonuniformDiff2_def]; ring

/-- On a general nonuniform grid, `nonuniformDiff4Expanded` need not vanish on $x^3$. -/
theorem nonuniformDiff4Expanded_cubic_nonuniform_ne_zero :
    let x : ℤ → ℝ := fun k ↦ if k ≤ 1 then (k : ℝ) else 2 * (k : ℝ)
    StrictMono x ∧ nonuniformDiff4Expanded x (fun k ↦ (x k) ^ 3) 0 ≠ 0 := by
  let x : ℤ → ℝ := fun k ↦ if k ≤ 1 then (k : ℝ) else 2 * (k : ℝ)
  have hx : StrictMono x := by
    intro a b hab
    dsimp [x]
    split_ifs with ha hb hb
    · exact_mod_cast hab
    · have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
      linarith
    · omega
    · have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      linarith
  refine ⟨hx, ?_⟩
  rw [← nonuniformDiff4Iter_eq_expanded, nonuniformDiff4Iter_def]
  have hq : nonuniformDiff2 x (fun k ↦ (x k) ^ 3) = fun k ↦ 2 * (x (k + 1) + x k + x (k - 1)) := by
    ext k; exact nonuniformDiff2_cubic hx k
  rw [hq, nonuniformDiff2_def]
  norm_num [x]

/-- Uniform-grid specialization of `nonuniformDiff1` for $x_k = x_0 + k h$ ($h \ne 0$). -/
theorem nonuniformDiff1_uniform (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ) (j : ℤ) :
    nonuniformDiff1 (fun k ↦ x₀ + (k : ℝ) * h) u j = (u j - u (j - 1)) / h := by
  rw [nonuniformDiff1_def]
  have hden : x₀ + (j : ℝ) * h - (x₀ + ((j - 1 : ℤ) : ℝ) * h) = h := by push_cast; ring
  rw [hden, div_eq_div_iff hh hh]

/-- Uniform-grid specialization of `nonuniformDiff2` for $x_k = x_0 + k h$ ($h \ne 0$). -/
theorem nonuniformDiff2_uniform (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ) (j : ℤ) :
    nonuniformDiff2 (fun k ↦ x₀ + (k : ℝ) * h) u j =
      (u (j + 1) - 2 * u j + u (j - 1)) / h ^ 2 := by
  rw [nonuniformDiff2_def]
  push_cast
  have hd1 : x₀ + ((j : ℝ) + 1) * h - (x₀ + ((j : ℝ) - 1) * h) = 2 * h := by ring
  have hd2 : x₀ + ((j : ℝ) + 1) * h - (x₀ + (j : ℝ) * h) = h := by ring
  have hd3 : x₀ + (j : ℝ) * h - (x₀ + ((j : ℝ) - 1) * h) = h := by ring
  rw [hd1, hd2, hd3]
  field_simp [hh]; ring

/-- Uniform-grid specialization of `nonuniformDiff4Expanded` for $x_k = x_0 + k h$ ($h \ne 0$):
recovers $(u_{j+2} - 4 u_{j+1} + 6 u_j - 4 u_{j-1} + u_{j-2}) / h^4$. -/
theorem nonuniformDiff4Expanded_uniform (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ) (j : ℤ) :
    nonuniformDiff4Expanded (fun k ↦ x₀ + (k : ℝ) * h) u j =
      (u (j + 2) - 4 * u (j + 1) + 6 * u j - 4 * u (j - 1) + u (j - 2)) / h ^ 4 := by
  rw [← nonuniformDiff4Iter_eq_expanded, nonuniformDiff4Iter_def]
  have hinner :
      nonuniformDiff2 (fun k ↦ x₀ + (k : ℝ) * h) u =
        fun k ↦ (u (k + 1) - 2 * u k + u (k - 1)) / h ^ 2 := by
    ext k; exact nonuniformDiff2_uniform x₀ hh u k
  rw [hinner, nonuniformDiff2_uniform x₀ hh]
  have hi1 : (j + 1 : ℤ) + 1 = j + 2 := by omega
  have hi2 : (j + 1 : ℤ) - 1 = j := by omega
  have hi3 : (j - 1 : ℤ) + 1 = j := by omega
  have hi4 : (j - 1 : ℤ) - 1 = j - 2 := by omega
  rw [hi1, hi2, hi3, hi4]
  field_simp [hh]; ring

/-- Exactness of `nonuniformDiff4Expanded` on all polynomials of degree $\le 5$ on any uniform
grid $x_k = x_0 + k h$ ($h \ne 0$), reproducing $120 a_5 x_j + 24 a_4$. -/
theorem nonuniformDiff4Expanded_quintic_uniform (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) (j : ℤ) :
    let x : ℤ → ℝ := fun k ↦ x₀ + (k : ℝ) * h
    let p : ℝ → ℝ := fun s ↦
      a₅ * s ^ 5 + a₄ * s ^ 4 + a₃ * s ^ 3 + a₂ * s ^ 2 + a₁ * s + a₀
    nonuniformDiff4Expanded x (fun k ↦ p (x k)) j = 120 * a₅ * x j + 24 * a₄ := by
  intro x p
  rw [nonuniformDiff4Expanded_uniform x₀ hh]
  dsimp only [p, x]
  push_cast
  field_simp [hh]; ring

private theorem iteratedDeriv_four_quintic (a₅ a₄ a₃ a₂ a₁ a₀ s : ℝ) :
    iteratedDeriv 4
      (fun t : ℝ ↦ a₅ * t ^ 5 + a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) s =
      120 * a₅ * s + 24 * a₄ := by
  let P : Polynomial ℝ := Polynomial.C a₅ * Polynomial.X ^ 5 + Polynomial.C a₄ * Polynomial.X ^ 4 +
    Polynomial.C a₃ * Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
    Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
  have hfn : (fun t : ℝ ↦ a₅ * t ^ 5 + a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) =
      fun t ↦ P.eval t := by ext t; simp [P]
  rw [hfn, NumericalAnalysis.iteratedDeriv_polynomial_eval P 4 s]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, P,
    Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow,
    Polynomial.derivative_C_mul_X, Polynomial.derivative_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, add_zero]
  norm_num; ring

/-- On a uniform grid $x_k = x_0 + k h$ ($h \ne 0$), `nonuniformDiff4Expanded` equals the exact
analytic fourth derivative of any quintic polynomial. -/
theorem nonuniformDiff4Expanded_quintic_uniform_eq_iteratedDeriv (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) (j : ℤ) :
    let x : ℤ → ℝ := fun k ↦ x₀ + (k : ℝ) * h
    let p : ℝ → ℝ := fun s ↦
      a₅ * s ^ 5 + a₄ * s ^ 4 + a₃ * s ^ 3 + a₂ * s ^ 2 + a₁ * s + a₀
    nonuniformDiff4Expanded x (fun k ↦ p (x k)) j = iteratedDeriv 4 p (x j) := by
  intro x p
  rw [nonuniformDiff4Expanded_quintic_uniform x₀ hh, iteratedDeriv_four_quintic]

/-- Bridge identifying `nonuniformDiff2 x (f ∘ x) j` on any strictly increasing grid with
`NumericalAnalysis.varCentralDiff2` at left step `x j - x (j - 1)` and right step
`x (j + 1) - x j`. -/
theorem nonuniformDiff2_eq_varCentralDiff2 {x : ℤ → ℝ} (hx : StrictMono x) (f : ℝ → ℝ)
    (j : ℤ) :
    nonuniformDiff2 x (f ∘ x) j =
      PaperLib.NumericalAnalysis.varCentralDiff2 (x j - x (j - 1)) (x (j + 1) - x j) f (x j) := by
  obtain ⟨hL, hR, hS⟩ := grid_steps_pos hx j
  have hsum : (x j - x (j - 1)) + (x (j + 1) - x j) = x (j + 1) - x (j - 1) := by ring
  have hxL : x j - (x j - x (j - 1)) = x (j - 1) := by ring
  have hxR : x j + (x (j + 1) - x j) = x (j + 1) := by ring
  rw [nonuniformDiff2_def, PaperLib.NumericalAnalysis.varCentralDiff2_def,
    PaperLib.NumericalAnalysis.varDiff2Left_def, PaperLib.NumericalAnalysis.varDiff2Center_def,
    PaperLib.NumericalAnalysis.varDiff2Right_def, hxL, hxR, hsum]
  simp only [Function.comp_apply]
  field_simp [hL.ne', hR.ne', hS.ne']; ring

/-- Nonuniform first-order Taylor truncation error bound for `nonuniformDiff1`: for any strictly
increasing grid `x`, $C^2$ function $f$, and bound $|f''| \le M_2$ on $[x^{j-1}, x^j]$,
$$|\mathrm{nonuniformDiff1}\,x\,(f \circ x)\,j - f'(x^j)| \le
  \frac{M_2}{2}\,(x^j - x^{j-1}).$$ -/
theorem nonuniformDiff1_taylor_le {x : ℤ → ℝ} (hx : StrictMono x) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {M₂ : ℝ} (j : ℤ)
    (hM : ∀ ξ ∈ Set.Icc (x (j - 1)) (x j), |iteratedDeriv 2 f ξ| ≤ M₂) :
    |nonuniformDiff1 x (f ∘ x) j - deriv f (x j)| ≤ M₂ / 2 * (x j - x (j - 1)) := by
  have hL : 0 < x j - x (j - 1) := (grid_steps_pos hx j).1
  have hne : x j ≠ x (j - 1) := by linarith
  have hf_on : ContDiffOn ℝ 2 f (Set.uIcc (x j) (x (j - 1))) := hf.contDiffOn
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne hf_on
  have hξ_mem : ξ ∈ Set.Icc (x (j - 1)) (x j) := by
    rw [Set.uIoo_of_ge (sub_nonneg.mp hL.le)] at hξ
    exact Set.Ioo_subset_Icc_self hξ
  have hpoly : taylorWithinEval f 1 (Set.uIcc (x j) (x (j - 1))) (x j) (x (j - 1)) =
      f (x j) + deriv f (x j) * (x (j - 1) - x j) := by
    rw [taylor_within_apply]
    have hi1 : iteratedDerivWithin 1 f (Set.uIcc (x j) (x (j - 1))) (x j) = deriv f (x j) := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hne)
          (hf.contDiffAt.of_le (by norm_num)) Set.left_mem_uIcc,
        ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [hi1]; ring
  rw [hpoly] at hrem
  have hfac2 : ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac2] at hrem
  have hdiff : nonuniformDiff1 x (f ∘ x) j - deriv f (x j) =
      -(iteratedDeriv 2 f ξ / 2 * (x j - x (j - 1))) := by
    rw [nonuniformDiff1_def]
    simp only [Function.comp_apply]
    have hf_val : f (x (j - 1)) = f (x j) + deriv f (x j) * (x (j - 1) - x j) +
        iteratedDeriv 2 f ξ * (x (j - 1) - x j) ^ 2 / 2 := by linarith
    rw [hf_val]; field_simp [hL.ne']; ring
  rw [hdiff, abs_neg, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hL]
  gcongr
  exact hM ξ hξ_mem

/-- Nonuniform Taylor truncation error bound for `nonuniformDiff2` via
`NumericalAnalysis.abs_varCentralDiff2_sub_deriv2_le_three`: for any strictly increasing grid
`x`, $C^3$ function $f$, and bound $|f'''| \le M_3$ on $[x^{j-1}, x^{j+1}]$,
$$|\mathrm{nonuniformDiff2}\,x\,(f \circ x)\,j - f''(x^j)| \le
  \frac{M_3}{3}\,(x^{j+1} - x^{j-1}).$$ -/
theorem nonuniformDiff2_taylor_le {x : ℤ → ℝ} (hx : StrictMono x) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) {M₃ : ℝ} (j : ℤ)
    (hM : ∀ ξ ∈ Set.Icc (x (j - 1)) (x (j + 1)), |iteratedDeriv 3 f ξ| ≤ M₃) :
    |nonuniformDiff2 x (f ∘ x) j - iteratedDeriv 2 f (x j)| ≤
      (M₃ / 3) * (x (j + 1) - x (j - 1)) := by
  obtain ⟨hLpos, hRpos, _⟩ := grid_steps_pos hx j
  set hL := x j - x (j - 1)
  set hR := x (j + 1) - x j
  have hxL : x j - hL = x (j - 1) := by ring
  have hxR : x j + hR = x (j + 1) := by ring
  have hsum : hL + hR = x (j + 1) - x (j - 1) := by ring
  have hbound := PaperLib.NumericalAnalysis.abs_varCentralDiff2_sub_deriv2_le_three hLpos hRpos
    (by rw [hxL, hxR]; exact hf.contDiffOn)
    (fun t ht ↦ by rw [hxL, hxR] at ht; exact hM t (Set.Ioo_subset_Icc_self ht))
  rw [nonuniformDiff2_eq_varCentralDiff2 hx f j]
  have hM0 : 0 ≤ M₃ :=
    le_trans (abs_nonneg (iteratedDeriv 3 f (x j))) (hM (x j) ⟨by linarith, by linarith⟩)
  have hstep : (hL ^ 2 + hR ^ 2) / (3 * (hL + hR)) ≤ (hL + hR) / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hLpos hRpos]
  calc
    |PaperLib.NumericalAnalysis.varCentralDiff2 hL hR f (x j) - iteratedDeriv 2 f (x j)|
      ≤ ((hL ^ 2 + hR ^ 2) / (3 * (hL + hR))) * M₃ := hbound
    _ ≤ ((hL + hR) / 3) * M₃ := mul_le_mul_of_nonneg_right hstep hM0
    _ = (M₃ / 3) * (x (j + 1) - x (j - 1)) := by rw [hsum]; ring

end Papers.arxiv_2502_09754
