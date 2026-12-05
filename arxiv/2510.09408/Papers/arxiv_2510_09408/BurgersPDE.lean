module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idris Dag, Serkan Uğurluoğlu, Nihat Adar,
   "A time-space B-spline integrator for the Burgers' equation", arXiv:2510.09408,
   https://arxiv.org/abs/2510.09408. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Max

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Viscous Burgers' Equation, Discrete Error Norms, and Exact Analytic Test Solutions

Formalizes the one-dimensional viscous Burgers' equation together with its initial and boundary
conditions (Section 1), the discrete $L_\infty$ and $L_2$ error norms (Section 2.1), and the two
exact analytical benchmark solutions used in the numerical experiments (Section 2.1, Test Problems
(a) and (b)) of *A time-space B-spline integrator for the Burgers' equation* (`arXiv:2510.09408`):

1. **Viscous Burgers' equation and IBVP conditions**: `burgersResidual`,
   `IsClassicalBurgersSolutionOn`, `burgersResidual_eq_zero`, `SatisfiesBurgersBoundary`, and
   `SatisfiesBurgersIC`.
2. **Discrete grid error norms**: `discreteLInfNorm`, `discreteL2Norm`, and
   `unweightedDiscreteL2Norm`, with nonnegativity, definiteness (`_eq_zero_iff`), triangle
   inequalities, and $L_\infty$–$L_2$ norm comparison inequalities.
3. **Shock-like exact solution (Test Problem (a))**: `shockT0`, `shockSolution`,
   `shockColeHopfPotential`, the heat equation $\varphi_t = \nu \varphi_{xx}$ and Cole–Hopf
   identity $u = -2\nu \varphi_x / \varphi$, explicit space/time derivatives, classical PDE
   verification on $\mathbb{R} \times (0, \infty)$ (and $[0, 1] \times [1, \infty)$), left
   boundary vanishing $u(0, t) = 0$, and strict positivity for $x > 0, t > 0$ (in particular
   $u(1, t) > 0$).
4. **Travelling front wave solution (Test Problem (b))**: `frontEta`, `frontSolution`, classical PDE
   verification on $\mathbb{R} \times \mathbb{R}$ for $\nu \neq 0$, travelling-wave shift
   identity, strict range bounds $(\mu - \alpha, \mu + \alpha)$ for $\alpha > 0$, far-field
   limits as $x \to \pm\infty$, and specialization to the benchmark parameters $\alpha = 0.4$,
   $\mu = 0.6$.

## Main declarations

* `burgersResidual`, `IsClassicalBurgersSolutionOn`, `burgersResidual_eq_zero`,
  `SatisfiesBurgersBoundary`, `SatisfiesBurgersIC`
* `discreteLInfNorm`, `discreteL2Norm`, `unweightedDiscreteL2Norm`
* `shockT0`, `shockSolution`, `shockColeHopfPotential`, `shockColeHopfPotential_heat_eq`,
  `shockSolution_eq_coleHopf`, `isClassicalBurgersSolutionOn_shockSolution`,
  `shockSolution_zero_left`, `shockSolution_pos`
* `frontEta`, `frontSolution`, `isClassicalBurgersSolutionOn_frontSolution`,
  `frontSolution_travelling`, `frontSolution_gt_and_lt`,
  `tendsto_frontSolution_atTop`, `tendsto_frontSolution_atBot`

## Source correspondence

* `spatimequadraticcubicbsplineburiterative.tex`:
  Section 1 (equations `(1)`–`(3)`) and Section 2.1 (discrete norms and Test Problems (a)–(b),
  equations `(15)`–`(16)`).

## Formalization Notes

* Section 2.1 writes $|U - U_N|_2 = \sqrt{\sum |U_i^j - (U_N)_i^j|}$ without squaring the
  pointwise differences or multiplying by the mesh step $h$; we formalize both the standard
  step-weighted `discreteL2Norm` and the unweighted `unweightedDiscreteL2Norm` with squared terms.
* Section 2.1(a) sets homogeneous boundary data $u(1, t) = 0$ numerically for equation `(15)`,
  whereas the exact formula satisfies `0 < shockSolution ν 1 t` for all $\nu > 0$ and $t > 0$
  (`shockSolution_one_pos`).
* Section 2.1(b) sets $u(0, t) = 1$ and $u(1, t) = 0.2$ numerically for equation `(16)`, whereas the
  exact travelling front satisfies $0.2 < u(x, t) < 1$ strictly for all $x, t \in \mathbb{R}$ when
  $\alpha = 0.4, \mu = 0.6$ (`frontSolution_benchmark_mem_Ioo`), attaining $1$ and $0.2$ as the
  spatial limits $x \to -\infty$ and $x \to +\infty$ (`tendsto_frontSolution_benchmark_atBot`,
  `tendsto_frontSolution_benchmark_atTop`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2510_09408

/-! ### 1. One-Dimensional Viscous Burgers' Equation and IBVP Conditions -/

section BurgersPDE

/-- Pointwise residual
$\partial_t u(x, t) + u(x, t)\,\partial_x u(x, t) - \nu\,\partial_{xx} u(x, t)$
of the one-dimensional viscous Burgers' equation with viscosity parameter $\nu \in \mathbb{R}$. -/
def burgersResidual (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ ↦ u x τ) t + u x t * deriv (fun ξ ↦ u ξ t) x -
    ν * deriv (deriv (fun ξ ↦ u ξ t)) x

/-- Definitional expansion of `burgersResidual`. -/
theorem burgersResidual_def (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersResidual ν u x t =
      deriv (fun τ ↦ u x τ) t + u x t * deriv (fun ξ ↦ u ξ t) x -
        ν * deriv (deriv (fun ξ ↦ u ξ t)) x := rfl

/-- Pointwise evaluation of `burgersResidual`. -/
@[simp, grind =]
theorem burgersResidual_apply (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersResidual ν u x t =
      deriv (fun τ ↦ u x τ) t + u x t * deriv (fun ξ ↦ u ξ t) x -
        ν * deriv (deriv (fun ξ ↦ u ξ t)) x := rfl

/-- A space-time function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a classical solution
of the viscous Burgers' equation with viscosity $\nu$ on $X \times T$ if at every $(x, t) \in
X \times T$, the partial derivatives $u_t$, $u_x$, and $u_{xx}$ exist and satisfy
$u_t + u\,u_x - \nu\,u_{xx} = 0$. -/
def IsClassicalBurgersSolutionOn (ν : ℝ) (u : ℝ → ℝ → ℝ) (X T : Set ℝ) : Prop :=
  ∀ x ∈ X, ∀ t ∈ T, ∃ ut ux uxx : ℝ,
    HasDerivAt (fun τ ↦ u x τ) ut t ∧
    HasDerivAt (fun ξ ↦ u ξ t) ux x ∧
    HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) uxx x ∧
    ut + u x t * ux - ν * uxx = 0

/-- Definitional equality for `IsClassicalBurgersSolutionOn`. -/
theorem isClassicalBurgersSolutionOn_def (ν : ℝ) (u : ℝ → ℝ → ℝ) (X T : Set ℝ) :
    IsClassicalBurgersSolutionOn ν u X T =
      (∀ x ∈ X, ∀ t ∈ T, ∃ ut ux uxx : ℝ,
        HasDerivAt (fun τ ↦ u x τ) ut t ∧
        HasDerivAt (fun ξ ↦ u ξ t) ux x ∧
        HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) uxx x ∧
        ut + u x t * ux - ν * uxx = 0) := rfl

/-- Logical characterization of `IsClassicalBurgersSolutionOn`. -/
@[grind =]
theorem isClassicalBurgersSolutionOn_iff (ν : ℝ) (u : ℝ → ℝ → ℝ) (X T : Set ℝ) :
    IsClassicalBurgersSolutionOn ν u X T ↔
      ∀ x ∈ X, ∀ t ∈ T, ∃ ut ux uxx : ℝ,
        HasDerivAt (fun τ ↦ u x τ) ut t ∧
        HasDerivAt (fun ξ ↦ u ξ t) ux x ∧
        HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) uxx x ∧
        ut + u x t * ux - ν * uxx = 0 := Iff.rfl

/-- Any classical Burgers solution has zero pointwise residual `burgersResidual` on $X \times T$. -/
theorem burgersResidual_eq_zero {ν : ℝ} {u : ℝ → ℝ → ℝ} {X T : Set ℝ}
    (hu : IsClassicalBurgersSolutionOn ν u X T) {x t : ℝ} (hx : x ∈ X) (ht : t ∈ T) :
    burgersResidual ν u x t = 0 := by
  obtain ⟨ut, ux, uxx, hut, hux, huxx, hpde⟩ := hu x hx t ht
  rw [burgersResidual_def, hut.deriv, hux.deriv]
  have hderiv2 : deriv (deriv (fun ξ ↦ u ξ t)) x = uxx := huxx.deriv
  rw [hderiv2]
  exact hpde

/-- Restriction of a classical Burgers solution to a smaller space-time subset. -/
theorem IsClassicalBurgersSolutionOn.mono {ν : ℝ} {u : ℝ → ℝ → ℝ} {X X' T T' : Set ℝ}
    (hu : IsClassicalBurgersSolutionOn ν u X T) (hX : X' ⊆ X) (hT : T' ⊆ T) :
    IsClassicalBurgersSolutionOn ν u X' T' :=
  fun x hx t ht ↦ hu x (hX hx) t (hT ht)

/-- Boundary conditions at the endpoints $a$ and $b$ over times $t \in T$ prescribing both
boundary values $u(a, t) = u_0(t)$, $u(b, t) = u_m(t)$ and boundary spatial derivatives
$u_x(a, t) = u_0'(t)$, $u_x(b, t) = u_m'(t)$. -/
def SatisfiesBurgersBoundary (u : ℝ → ℝ → ℝ) (a b : ℝ) (T : Set ℝ)
    (u₀ u₀' uₘ uₘ' : ℝ → ℝ) : Prop :=
  ∀ t ∈ T,
    u a t = u₀ t ∧ HasDerivAt (fun ξ ↦ u ξ t) (u₀' t) a ∧
    u b t = uₘ t ∧ HasDerivAt (fun ξ ↦ u ξ t) (uₘ' t) b

/-- Definitional equality for `SatisfiesBurgersBoundary`. -/
theorem satisfiesBurgersBoundary_def (u : ℝ → ℝ → ℝ) (a b : ℝ) (T : Set ℝ)
    (u₀ u₀' uₘ uₘ' : ℝ → ℝ) :
    SatisfiesBurgersBoundary u a b T u₀ u₀' uₘ uₘ' =
      (∀ t ∈ T,
        u a t = u₀ t ∧ HasDerivAt (fun ξ ↦ u ξ t) (u₀' t) a ∧
        u b t = uₘ t ∧ HasDerivAt (fun ξ ↦ u ξ t) (uₘ' t) b) := rfl

/-- Logical characterization of `SatisfiesBurgersBoundary`. -/
@[grind =]
theorem satisfiesBurgersBoundary_iff (u : ℝ → ℝ → ℝ) (a b : ℝ) (T : Set ℝ)
    (u₀ u₀' uₘ uₘ' : ℝ → ℝ) :
    SatisfiesBurgersBoundary u a b T u₀ u₀' uₘ uₘ' ↔
      ∀ t ∈ T,
        u a t = u₀ t ∧ HasDerivAt (fun ξ ↦ u ξ t) (u₀' t) a ∧
        u b t = uₘ t ∧ HasDerivAt (fun ξ ↦ u ξ t) (uₘ' t) b := Iff.rfl

/-- Initial condition $u(x, 0) = f(x)$ for all $x \in X$. -/
def SatisfiesBurgersIC (u : ℝ → ℝ → ℝ) (X : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ X, u x 0 = f x

/-- Definitional equality for `SatisfiesBurgersIC`. -/
theorem satisfiesBurgersIC_def (u : ℝ → ℝ → ℝ) (X : Set ℝ) (f : ℝ → ℝ) :
    SatisfiesBurgersIC u X f = (∀ x ∈ X, u x 0 = f x) := rfl

/-- Logical characterization of `SatisfiesBurgersIC`. -/
@[grind =]
theorem satisfiesBurgersIC_iff (u : ℝ → ℝ → ℝ) (X : Set ℝ) (f : ℝ → ℝ) :
    SatisfiesBurgersIC u X f ↔ ∀ x ∈ X, u x 0 = f x := Iff.rfl

end BurgersPDE

/-! ### 2. Discrete $L_\infty$ and $L_2$ Grid Error Norms -/

section DiscreteErrorNorms

/-- Discrete $L_\infty$ error norm $\max_i |u_i - (u_N)_i|$ on a nonempty uniform grid of
$m + 1$ nodes. -/
def discreteLInfNorm {m : ℕ} (u uN : Fin (m + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |u i - uN i|

/-- Definitional expansion of `discreteLInfNorm`. -/
theorem discreteLInfNorm_def {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    discreteLInfNorm u uN = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |u i - uN i| := rfl

/-- Pointwise evaluation of `discreteLInfNorm`. -/
@[simp, grind =]
theorem discreteLInfNorm_apply {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    discreteLInfNorm u uN = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |u i - uN i| := rfl

/-- Discrete $L_2$ error norm $\sqrt{h \sum_{i=0}^{m} (u_i - (u_N)_i)^2}$ weighted by spatial
mesh step $h$. -/
def discreteL2Norm {m : ℕ} (h : ℝ) (u uN : Fin (m + 1) → ℝ) : ℝ :=
  Real.sqrt (h * ∑ i : Fin (m + 1), (u i - uN i) ^ 2)

/-- Definitional expansion of `discreteL2Norm`. -/
theorem discreteL2Norm_def {m : ℕ} (h : ℝ) (u uN : Fin (m + 1) → ℝ) :
    discreteL2Norm h u uN = Real.sqrt (h * ∑ i : Fin (m + 1), (u i - uN i) ^ 2) := rfl

/-- Pointwise evaluation of `discreteL2Norm`. -/
@[simp, grind =]
theorem discreteL2Norm_apply {m : ℕ} (h : ℝ) (u uN : Fin (m + 1) → ℝ) :
    discreteL2Norm h u uN = Real.sqrt (h * ∑ i : Fin (m + 1), (u i - uN i) ^ 2) := rfl

/-- Unweighted discrete $\ell^2$ error norm $\sqrt{\sum_{i=0}^{m} (u_i - (u_N)_i)^2}$. -/
def unweightedDiscreteL2Norm {m : ℕ} (u uN : Fin (m + 1) → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin (m + 1), (u i - uN i) ^ 2)

/-- Definitional expansion of `unweightedDiscreteL2Norm`. -/
theorem unweightedDiscreteL2Norm_def {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    unweightedDiscreteL2Norm u uN = Real.sqrt (∑ i : Fin (m + 1), (u i - uN i) ^ 2) := rfl

/-- Pointwise evaluation of `unweightedDiscreteL2Norm`. -/
@[simp, grind =]
theorem unweightedDiscreteL2Norm_apply {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    unweightedDiscreteL2Norm u uN = Real.sqrt (∑ i : Fin (m + 1), (u i - uN i) ^ 2) := rfl

/-- Nonnegativity of `discreteLInfNorm`. -/
theorem discreteLInfNorm_nonneg {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    0 ≤ discreteLInfNorm u uN :=
  (abs_nonneg (u 0 - uN 0)).trans
    (Finset.le_sup' (fun i : Fin (m + 1) ↦ |u i - uN i|) (Finset.mem_univ 0))

/-- Nonnegativity of `discreteL2Norm`. -/
theorem discreteL2Norm_nonneg {m : ℕ} (h : ℝ) (u uN : Fin (m + 1) → ℝ) :
    0 ≤ discreteL2Norm h u uN :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `unweightedDiscreteL2Norm`. -/
theorem unweightedDiscreteL2Norm_nonneg {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    0 ≤ unweightedDiscreteL2Norm u uN :=
  Real.sqrt_nonneg _

/-- Reflexivity of `discreteLInfNorm`. -/
theorem discreteLInfNorm_self {m : ℕ} (u : Fin (m + 1) → ℝ) :
    discreteLInfNorm u u = 0 := by
  rw [discreteLInfNorm_def]
  refine le_antisymm ?_ (discreteLInfNorm_nonneg u u)
  exact Finset.sup'_le _ _ fun i _ ↦ by simp

/-- Reflexivity of `discreteL2Norm`. -/
theorem discreteL2Norm_self {m : ℕ} (h : ℝ) (u : Fin (m + 1) → ℝ) :
    discreteL2Norm h u u = 0 := by
  simp

/-- Reflexivity of `unweightedDiscreteL2Norm`. -/
theorem unweightedDiscreteL2Norm_self {m : ℕ} (u : Fin (m + 1) → ℝ) :
    unweightedDiscreteL2Norm u u = 0 := by
  simp

/-- Symmetry of `discreteLInfNorm`. -/
theorem discreteLInfNorm_comm {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    discreteLInfNorm u uN = discreteLInfNorm uN u := by
  simp only [discreteLInfNorm_def]
  congr 1
  ext i
  exact abs_sub_comm _ _

/-- Symmetry of `discreteL2Norm`. -/
theorem discreteL2Norm_comm {m : ℕ} (h : ℝ) (u uN : Fin (m + 1) → ℝ) :
    discreteL2Norm h u uN = discreteL2Norm h uN u := by
  simp only [discreteL2Norm_def]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Symmetry of `unweightedDiscreteL2Norm`. -/
theorem unweightedDiscreteL2Norm_comm {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    unweightedDiscreteL2Norm u uN = unweightedDiscreteL2Norm uN u := by
  simp only [unweightedDiscreteL2Norm_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Every nodal error `|u i - uN i|` is bounded above by `discreteLInfNorm u uN`. -/
theorem abs_sub_le_discreteLInfNorm {m : ℕ} (u uN : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    |u i - uN i| ≤ discreteLInfNorm u uN :=
  Finset.le_sup' (fun j : Fin (m + 1) ↦ |u j - uN j|) (Finset.mem_univ i)

/-- Definiteness of `discreteLInfNorm`: it vanishes if and only if `u = uN`. -/
theorem discreteLInfNorm_eq_zero_iff {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    discreteLInfNorm u uN = 0 ↔ u = uN := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; exact discreteLInfNorm_self u⟩
  have hi : |u i - uN i| ≤ 0 := h ▸ abs_sub_le_discreteLInfNorm u uN i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)

/-- Relation between step-weighted `discreteL2Norm` and `unweightedDiscreteL2Norm` for `0 ≤ h`. -/
theorem discreteL2Norm_eq_sqrt_mul_unweighted {m : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (u uN : Fin (m + 1) → ℝ) :
    discreteL2Norm h u uN = Real.sqrt h * unweightedDiscreteL2Norm u uN := by
  rw [discreteL2Norm_def, unweightedDiscreteL2Norm_def, Real.sqrt_mul hh]

/-- Definiteness of `unweightedDiscreteL2Norm`: it vanishes if and only if `u = uN`. -/
theorem unweightedDiscreteL2Norm_eq_zero_iff {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    unweightedDiscreteL2Norm u uN = 0 ↔ u = uN := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; exact unweightedDiscreteL2Norm_self u⟩
  have hnonneg : 0 ≤ ∑ j : Fin (m + 1), (u j - uN j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum : ∑ j : Fin (m + 1), (u j - uN j) ^ 2 = 0 :=
    (Real.sqrt_eq_zero hnonneg).mp h
  have hi : (u i - uN i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- Definiteness of `discreteL2Norm` for a positive step size `0 < h`: it vanishes if and only if
`u = uN`. -/
theorem discreteL2Norm_eq_zero_iff {m : ℕ} {h : ℝ} (hh : 0 < h) (u uN : Fin (m + 1) → ℝ) :
    discreteL2Norm h u uN = 0 ↔ u = uN := by
  rw [discreteL2Norm_eq_sqrt_mul_unweighted hh.le, mul_eq_zero, Real.sqrt_eq_zero hh.le,
    or_iff_right hh.ne', unweightedDiscreteL2Norm_eq_zero_iff]

/-- Triangle inequality for `discreteLInfNorm`. -/
theorem discreteLInfNorm_triangle {m : ℕ} (u v w : Fin (m + 1) → ℝ) :
    discreteLInfNorm u w ≤ discreteLInfNorm u v + discreteLInfNorm v w := by
  rw [discreteLInfNorm_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  calc
    |u i - w i| ≤ |u i - v i| + |v i - w i| := abs_sub_le _ _ _
    _ ≤ discreteLInfNorm u v + discreteLInfNorm v w :=
      add_le_add (abs_sub_le_discreteLInfNorm u v i) (abs_sub_le_discreteLInfNorm v w i)

/-- Triangle inequality for `unweightedDiscreteL2Norm`. -/
theorem unweightedDiscreteL2Norm_triangle {m : ℕ} (u v w : Fin (m + 1) → ℝ) :
    unweightedDiscreteL2Norm u w ≤ unweightedDiscreteL2Norm u v + unweightedDiscreteL2Norm v w := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (m + 1)))
    (fun i ↦ u i - v i) (fun i ↦ v i - w i)
  have hsum : ∑ i : Fin (m + 1), (u i - w i) ^ 2 =
      ∑ i : Fin (m + 1), (u i - v i) ^ 2 + 2 * ∑ i : Fin (m + 1), (u i - v i) * (v i - w i) +
        ∑ i : Fin (m + 1), (v i - w i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq : unweightedDiscreteL2Norm u w ^ 2 ≤
      (unweightedDiscreteL2Norm u v + unweightedDiscreteL2Norm v w) ^ 2 := by
    rw [unweightedDiscreteL2Norm_def, unweightedDiscreteL2Norm_def, unweightedDiscreteL2Norm_def]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), add_sq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hsum]
    linarith
  have hnonneg : 0 ≤ unweightedDiscreteL2Norm u v + unweightedDiscreteL2Norm v w :=
    add_nonneg (unweightedDiscreteL2Norm_nonneg u v) (unweightedDiscreteL2Norm_nonneg v w)
  nlinarith [unweightedDiscreteL2Norm_nonneg u w]

/-- Triangle inequality for `discreteL2Norm` for any nonnegative step size `0 ≤ h`. -/
theorem discreteL2Norm_triangle {m : ℕ} {h : ℝ} (hh : 0 ≤ h) (u v w : Fin (m + 1) → ℝ) :
    discreteL2Norm h u w ≤ discreteL2Norm h u v + discreteL2Norm h v w := by
  rw [discreteL2Norm_eq_sqrt_mul_unweighted hh, discreteL2Norm_eq_sqrt_mul_unweighted hh,
    discreteL2Norm_eq_sqrt_mul_unweighted hh, ← mul_add]
  exact mul_le_mul_of_nonneg_left (unweightedDiscreteL2Norm_triangle u v w) (Real.sqrt_nonneg h)

/-- Comparison bound: `discreteLInfNorm` is at most `unweightedDiscreteL2Norm`. -/
theorem discreteLInfNorm_le_unweightedDiscreteL2Norm {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    discreteLInfNorm u uN ≤ unweightedDiscreteL2Norm u uN := by
  rw [discreteLInfNorm_def, unweightedDiscreteL2Norm_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hle : (u i - uN i) ^ 2 ≤ ∑ j : Fin (m + 1), (u j - uN j) ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ (u j - uN j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

/-- Comparison bound: for `0 < h`, `discreteLInfNorm u uN ≤ discreteL2Norm h u uN / √h`. -/
theorem discreteLInfNorm_le_discreteL2Norm_div_sqrt {m : ℕ} {h : ℝ} (hh : 0 < h)
    (u uN : Fin (m + 1) → ℝ) :
    discreteLInfNorm u uN ≤ discreteL2Norm h u uN / Real.sqrt h := by
  rw [discreteL2Norm_eq_sqrt_mul_unweighted hh.le,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hh).ne']
  exact discreteLInfNorm_le_unweightedDiscreteL2Norm u uN

/-- Comparison bound: `unweightedDiscreteL2Norm u uN ≤ √(m + 1) * discreteLInfNorm u uN`. -/
theorem unweightedDiscreteL2Norm_le_sqrt_mul_discreteLInfNorm {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    unweightedDiscreteL2Norm u uN ≤ Real.sqrt ((m : ℝ) + 1) * discreteLInfNorm u uN := by
  have hM : 0 ≤ discreteLInfNorm u uN := discreteLInfNorm_nonneg u uN
  have hsum : ∑ i : Fin (m + 1), (u i - uN i) ^ 2 ≤
      ((m : ℝ) + 1) * discreteLInfNorm u uN ^ 2 := by
    calc
      ∑ i : Fin (m + 1), (u i - uN i) ^ 2
          ≤ ∑ _i : Fin (m + 1), discreteLInfNorm u uN ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_discreteLInfNorm u uN i) 2
      _ = ((m : ℝ) + 1) * discreteLInfNorm u uN ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
  rw [unweightedDiscreteL2Norm_def]
  calc
    Real.sqrt (∑ i : Fin (m + 1), (u i - uN i) ^ 2)
        ≤ Real.sqrt (((m : ℝ) + 1) * discreteLInfNorm u uN ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt ((m : ℝ) + 1) * discreteLInfNorm u uN := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM]

/-- Comparison bound: for `0 ≤ h`,
`discreteL2Norm h u uN ≤ √(h * (m + 1)) * discreteLInfNorm u uN`. -/
theorem discreteL2Norm_le_sqrt_mul_discreteLInfNorm {m : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (u uN : Fin (m + 1) → ℝ) :
    discreteL2Norm h u uN ≤ Real.sqrt (h * ((m : ℝ) + 1)) * discreteLInfNorm u uN := by
  rw [discreteL2Norm_eq_sqrt_mul_unweighted hh, Real.sqrt_mul hh, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (unweightedDiscreteL2Norm_le_sqrt_mul_discreteLInfNorm u uN) (Real.sqrt_nonneg h)

end DiscreteErrorNorms

/-! ### 3. Test Problem (a): Exact Shock-Like Solution and Cole–Hopf Reduction -/

section ShockSolution

/-- Characteristic time scale $t_0(\nu) = \exp(1 / (8\nu))$ for the shock-like Burgers
solution. -/
def shockT0 (ν : ℝ) : ℝ :=
  Real.exp (1 / (8 * ν))

/-- Definitional expansion of `shockT0`. -/
theorem shockT0_def (ν : ℝ) : shockT0 ν = Real.exp (1 / (8 * ν)) := rfl

/-- Pointwise evaluation of `shockT0`. -/
@[simp, grind =]
theorem shockT0_apply (ν : ℝ) : shockT0 ν = Real.exp (1 / (8 * ν)) := rfl

/-- Positivity of `shockT0`. -/
theorem shockT0_pos (ν : ℝ) : 0 < shockT0 ν :=
  Real.exp_pos _

/-- Exact shock-like solution
$u(x, t) = \frac{x / t}{1 + \sqrt{t / t_0(\nu)} \exp(x^2 / (4\nu t))}$
for the viscous Burgers' equation. -/
def shockSolution (ν x t : ℝ) : ℝ :=
  (x / t) / (1 + Real.sqrt (t / shockT0 ν) * Real.exp (x ^ 2 / (4 * ν * t)))

/-- Definitional expansion of `shockSolution`. -/
theorem shockSolution_def (ν x t : ℝ) :
    shockSolution ν x t =
      (x / t) / (1 + Real.sqrt (t / shockT0 ν) * Real.exp (x ^ 2 / (4 * ν * t))) := rfl

/-- Pointwise evaluation of `shockSolution`. -/
@[simp, grind =]
theorem shockSolution_apply (ν x t : ℝ) :
    shockSolution ν x t =
      (x / t) / (1 + Real.sqrt (t / shockT0 ν) * Real.exp (x ^ 2 / (4 * ν * t))) := rfl

/-- Positivity of the denominator in `shockSolution` for all `ν, x, t : ℝ`. -/
theorem shockDenom_pos (ν x t : ℝ) :
    0 < 1 + Real.sqrt (t / shockT0 ν) * Real.exp (x ^ 2 / (4 * ν * t)) := by
  have hsqrt : 0 ≤ Real.sqrt (t / shockT0 ν) := Real.sqrt_nonneg _
  have hexp : 0 < Real.exp (x ^ 2 / (4 * ν * t)) := Real.exp_pos _
  have hmul : 0 ≤ Real.sqrt (t / shockT0 ν) * Real.exp (x ^ 2 / (4 * ν * t)) :=
    mul_nonneg hsqrt hexp.le
  linarith

/-- Associated Cole–Hopf heat potential
$\varphi(x, t) = 1 + \sqrt{t_0(\nu) / t}\,\exp(-x^2 / (4\nu t))$. -/
def shockColeHopfPotential (ν x t : ℝ) : ℝ :=
  1 + Real.sqrt (shockT0 ν / t) * Real.exp (-x ^ 2 / (4 * ν * t))

/-- Definitional expansion of `shockColeHopfPotential`. -/
theorem shockColeHopfPotential_def (ν x t : ℝ) :
    shockColeHopfPotential ν x t =
      1 + Real.sqrt (shockT0 ν / t) * Real.exp (-x ^ 2 / (4 * ν * t)) := rfl

/-- Pointwise evaluation of `shockColeHopfPotential`. -/
@[simp, grind =]
theorem shockColeHopfPotential_apply (ν x t : ℝ) :
    shockColeHopfPotential ν x t =
      1 + Real.sqrt (shockT0 ν / t) * Real.exp (-x ^ 2 / (4 * ν * t)) := rfl

/-- Positivity of `shockColeHopfPotential`. -/
theorem shockColeHopfPotential_pos (ν x t : ℝ) :
    0 < shockColeHopfPotential ν x t := by
  have hsqrt : 0 ≤ Real.sqrt (shockT0 ν / t) := Real.sqrt_nonneg _
  have hexp : 0 < Real.exp (-x ^ 2 / (4 * ν * t)) := Real.exp_pos _
  have hmul : 0 ≤ Real.sqrt (shockT0 ν / t) * Real.exp (-x ^ 2 / (4 * ν * t)) :=
    mul_nonneg hsqrt hexp.le
  rw [shockColeHopfPotential_def]
  linarith

private noncomputable def shockKernel (ν x t : ℝ) : ℝ :=
  Real.sqrt (shockT0 ν / t) * Real.exp (-x ^ 2 / (4 * ν * t))

private lemma hasDerivAt_shockKernel_t {ν x t : ℝ} (hν : ν ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun τ ↦ shockKernel ν x τ)
      ((-1 / (2 * t) + x ^ 2 / (4 * ν * t ^ 2)) * shockKernel ν x t) t := by
  have hdiv : HasDerivAt (fun τ ↦ shockT0 ν / τ) (-shockT0 ν / t ^ 2) t := by
    have heq : (fun τ ↦ shockT0 ν / τ) = fun τ ↦ shockT0 ν * τ⁻¹ := by
      ext τ; rw [div_eq_mul_inv]
    rw [heq]
    refine ((hasDerivAt_inv ht.ne').const_mul (shockT0 ν)).congr_deriv ?_
    ring
  have hqpos : 0 < shockT0 ν / t := div_pos (shockT0_pos ν) ht
  have hsqrt_raw : HasDerivAt (fun τ ↦ Real.sqrt (shockT0 ν / τ))
      ((1 / (2 * Real.sqrt (shockT0 ν / t))) * (-shockT0 ν / t ^ 2)) t := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hdiv.sqrt hqpos.ne'
  have hsqrt_val : (1 / (2 * Real.sqrt (shockT0 ν / t))) * (-shockT0 ν / t ^ 2) =
      -(Real.sqrt (shockT0 ν / t)) / (2 * t) := by
    have hsq : Real.sqrt (shockT0 ν / t) ^ 2 = shockT0 ν / t := Real.sq_sqrt hqpos.le
    have hsne : Real.sqrt (shockT0 ν / t) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
    have hsq2 : Real.sqrt (shockT0 ν / t) ^ 2 * t = shockT0 ν := by
      rw [hsq, div_mul_cancel₀ _ ht.ne']
    field_simp [hsne, ht.ne']
    linarith [hsq2]
  have hsqrt : HasDerivAt (fun τ ↦ Real.sqrt (shockT0 ν / τ))
      (-(Real.sqrt (shockT0 ν / t)) / (2 * t)) t :=
    hsqrt_raw.congr_deriv hsqrt_val
  have harg : HasDerivAt (fun τ ↦ -x ^ 2 / (4 * ν * τ))
      (x ^ 2 / (4 * ν * t ^ 2)) t := by
    have heq : (fun τ ↦ -x ^ 2 / (4 * ν * τ)) = fun τ ↦ (-x ^ 2 / (4 * ν)) * τ⁻¹ := by
      ext τ; ring
    rw [heq]
    refine ((hasDerivAt_inv ht.ne').const_mul (-x ^ 2 / (4 * ν))).congr_deriv ?_
    field_simp [hν, ht.ne']
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-x ^ 2 / (4 * ν * τ)))
      (Real.exp (-x ^ 2 / (4 * ν * t)) * (x ^ 2 / (4 * ν * t ^ 2))) t :=
    harg.exp
  refine (hsqrt.mul hexp).congr_deriv ?_
  change (-(Real.sqrt (shockT0 ν / t)) / (2 * t)) * Real.exp (-x ^ 2 / (4 * ν * t)) +
      Real.sqrt (shockT0 ν / t) *
        (Real.exp (-x ^ 2 / (4 * ν * t)) * (x ^ 2 / (4 * ν * t ^ 2))) =
    (-1 / (2 * t) + x ^ 2 / (4 * ν * t ^ 2)) * shockKernel ν x t
  simp only [shockKernel]
  ring

private lemma hasDerivAt_shockKernel_x {ν x t : ℝ} (hν : ν ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun ξ ↦ shockKernel ν ξ t)
      (-(x / (2 * ν * t)) * shockKernel ν x t) x := by
  have harg : HasDerivAt (fun ξ ↦ -ξ ^ 2 / (4 * ν * t)) (-(x / (2 * ν * t))) x := by
    have heq : (fun ξ ↦ -ξ ^ 2 / (4 * ν * t)) = fun ξ ↦ (-1 / (4 * ν * t)) * ξ ^ 2 := by
      ext ξ; ring
    rw [heq]
    refine (((hasDerivAt_pow 2 x).const_mul (-1 / (4 * ν * t)))).congr_deriv ?_
    field_simp [hν, ht]
    ring
  have hexp : HasDerivAt (fun ξ ↦ Real.exp (-ξ ^ 2 / (4 * ν * t)))
      (Real.exp (-x ^ 2 / (4 * ν * t)) * (-(x / (2 * ν * t)))) x :=
    harg.exp
  refine (hexp.const_mul (Real.sqrt (shockT0 ν / t))).congr_deriv ?_
  simp only [shockKernel]
  ring

/-- Time derivative of `shockColeHopfPotential`. -/
theorem hasDerivAt_shockColeHopfPotential_t {ν x t : ℝ} (hν : ν ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun τ ↦ shockColeHopfPotential ν x τ)
      ((-1 / (2 * t) + x ^ 2 / (4 * ν * t ^ 2)) *
        Real.sqrt (shockT0 ν / t) * Real.exp (-x ^ 2 / (4 * ν * t))) t := by
  have heq : (fun τ ↦ shockColeHopfPotential ν x τ) = fun τ ↦ 1 + shockKernel ν x τ := rfl
  rw [heq]
  refine ((hasDerivAt_shockKernel_t hν ht).const_add 1).congr_deriv ?_
  simp only [shockKernel]
  ring

/-- First spatial derivative of `shockColeHopfPotential`. -/
theorem hasDerivAt_shockColeHopfPotential_x {ν x t : ℝ} (hν : ν ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun ξ ↦ shockColeHopfPotential ν ξ t)
      (-(x / (2 * ν * t)) *
        Real.sqrt (shockT0 ν / t) * Real.exp (-x ^ 2 / (4 * ν * t))) x := by
  have heq : (fun ξ ↦ shockColeHopfPotential ν ξ t) = fun ξ ↦ 1 + shockKernel ν ξ t := rfl
  rw [heq]
  refine ((hasDerivAt_shockKernel_x hν ht).const_add 1).congr_deriv ?_
  simp only [shockKernel]
  ring

/-- Second spatial derivative of `shockColeHopfPotential`. -/
theorem hasDerivAt_deriv_shockColeHopfPotential_x {ν x t : ℝ} (hν : ν ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (deriv (fun ξ ↦ shockColeHopfPotential ν ξ t))
      ((-1 / (2 * ν * t) + x ^ 2 / (4 * ν ^ 2 * t ^ 2)) *
        Real.sqrt (shockT0 ν / t) * Real.exp (-x ^ 2 / (4 * ν * t))) x := by
  have heq : deriv (fun ξ ↦ shockColeHopfPotential ν ξ t) =
      fun ξ ↦ -(ξ / (2 * ν * t)) * shockKernel ν ξ t := by
    ext ξ
    rw [(hasDerivAt_shockColeHopfPotential_x hν ht).deriv]
    simp only [shockKernel]
    ring
  rw [heq]
  have hlin : HasDerivAt (fun ξ ↦ -(ξ / (2 * ν * t))) (-(1 / (2 * ν * t))) x := by
    have hlin' : (fun ξ ↦ -(ξ / (2 * ν * t))) = fun ξ ↦ (-1 / (2 * ν * t)) * ξ := by
      ext ξ; ring
    rw [hlin']
    refine ((hasDerivAt_id x).const_mul (-1 / (2 * ν * t))).congr_deriv ?_
    ring
  refine (hlin.mul (hasDerivAt_shockKernel_x hν ht)).congr_deriv ?_
  simp only [shockKernel]
  field_simp [hν, ht]
  ring

/-- The Cole–Hopf potential `shockColeHopfPotential` solves the one-dimensional heat equation
$\varphi_t = \nu\,\varphi_{xx}$ for $\nu \neq 0$ and $t > 0$. -/
theorem shockColeHopfPotential_heat_eq {ν x t : ℝ} (hν : ν ≠ 0) (ht : 0 < t) :
    deriv (fun τ ↦ shockColeHopfPotential ν x τ) t =
      ν * deriv (deriv (fun ξ ↦ shockColeHopfPotential ν ξ t)) x := by
  rw [(hasDerivAt_shockColeHopfPotential_t hν ht).deriv,
    (hasDerivAt_deriv_shockColeHopfPotential_x hν ht.ne').deriv]
  field_simp [hν, ht.ne']

/-- Cole–Hopf representation of `shockSolution`: for $\nu \neq 0$ and $t > 0$,
$u(x, t) = -2\nu\,\partial_x\varphi(x, t) / \varphi(x, t)$. -/
theorem shockSolution_eq_coleHopf {ν x t : ℝ} (hν : ν ≠ 0) (ht : 0 < t) :
    shockSolution ν x t =
      -2 * ν * deriv (fun ξ ↦ shockColeHopfPotential ν ξ t) x /
        shockColeHopfPotential ν x t := by
  rw [(hasDerivAt_shockColeHopfPotential_x hν ht.ne').deriv,
    shockSolution_def, shockColeHopfPotential_def]
  have ht0 : 0 < shockT0 ν := shockT0_pos ν
  have hsq1 : Real.sqrt (shockT0 ν / t) * Real.sqrt (t / shockT0 ν) = 1 := by
    rw [← Real.sqrt_mul (div_pos ht0 ht).le]
    have h1 : (shockT0 ν / t) * (t / shockT0 ν) = 1 := by
      field_simp [ht0.ne', ht.ne']
    rw [h1, Real.sqrt_one]
  have hsqrt_ne : Real.sqrt (t / shockT0 ν) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos ht ht0)).ne'
  have hsqrt_inv : Real.sqrt (shockT0 ν / t) = (Real.sqrt (t / shockT0 ν))⁻¹ :=
    eq_inv_of_mul_eq_one_left hsq1
  have hexp_inv : Real.exp (-x ^ 2 / (4 * ν * t)) =
      (Real.exp (x ^ 2 / (4 * ν * t)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hden1 : 1 + Real.sqrt (t / shockT0 ν) * Real.exp (x ^ 2 / (4 * ν * t)) ≠ 0 := by
    have hnonneg : 0 ≤ Real.sqrt (t / shockT0 ν) * Real.exp (x ^ 2 / (4 * ν * t)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    linarith
  rw [hsqrt_inv, hexp_inv]
  have hexp_ne : Real.exp (x ^ 2 / (4 * ν * t)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hν, ht.ne', hsqrt_ne, hexp_ne, hden1]
  ring

private lemma hasDerivAt_shockColeHopfDx_t {ν x t : ℝ} (hν : ν ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun τ ↦ deriv (fun ξ ↦ shockColeHopfPotential ν ξ τ) x)
      ((x / (2 * ν * t)) * (3 / (2 * t) - x ^ 2 / (4 * ν * t ^ 2)) * shockKernel ν x t) t := by
  have heq : (fun τ ↦ deriv (fun ξ ↦ shockColeHopfPotential ν ξ τ) x) =ᶠ[𝓝 t]
      fun τ ↦ -(x / (2 * ν * τ)) * shockKernel ν x τ := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    rw [(hasDerivAt_shockColeHopfPotential_x hν hτ.ne').deriv]
    simp only [shockKernel]
    ring
  have hcoeff : HasDerivAt (fun τ ↦ -(x / (2 * ν * τ))) (x / (2 * ν * t ^ 2)) t := by
    have h1 : (fun τ ↦ -(x / (2 * ν * τ))) = fun τ ↦ (-x / (2 * ν)) * τ⁻¹ := by
      ext τ; ring
    rw [h1]
    refine ((hasDerivAt_inv ht.ne').const_mul (-x / (2 * ν))).congr_deriv ?_
    field_simp [hν, ht.ne']
  refine ((hcoeff.mul (hasDerivAt_shockKernel_t hν ht)).congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hν, ht.ne']
  ring

private lemma hasDerivAt_shockColeHopfDxx_x {ν x t : ℝ} (hν : ν ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (deriv (deriv (fun ξ ↦ shockColeHopfPotential ν ξ t)))
      ((x / (2 * ν ^ 2 * t)) * (3 / (2 * t) - x ^ 2 / (4 * ν * t ^ 2)) *
        shockKernel ν x t) x := by
  have heq : deriv (deriv (fun ξ ↦ shockColeHopfPotential ν ξ t)) =
      fun ξ ↦ (-1 / (2 * ν * t) + ξ ^ 2 / (4 * ν ^ 2 * t ^ 2)) * shockKernel ν ξ t := by
    ext ξ
    rw [(hasDerivAt_deriv_shockColeHopfPotential_x hν ht).deriv]
    simp only [shockKernel]
    ring
  rw [heq]
  have hpoly : HasDerivAt (fun ξ ↦ -1 / (2 * ν * t) + ξ ^ 2 / (4 * ν ^ 2 * t ^ 2))
      (x / (2 * ν ^ 2 * t ^ 2)) x := by
    have heq2 : (fun ξ ↦ -1 / (2 * ν * t) + ξ ^ 2 / (4 * ν ^ 2 * t ^ 2)) =
        fun ξ ↦ -1 / (2 * ν * t) + (1 / (4 * ν ^ 2 * t ^ 2)) * ξ ^ 2 := by
      ext ξ; ring
    rw [heq2]
    refine (((hasDerivAt_pow 2 x).const_mul (1 / (4 * ν ^ 2 * t ^ 2))).const_add
      (-1 / (2 * ν * t))).congr_deriv ?_
    field_simp [hν, ht]
    ring
  refine (hpoly.mul (hasDerivAt_shockKernel_x hν ht)).congr_deriv ?_
  field_simp [hν, ht]
  ring

/-- Pointwise time derivative of `shockSolution` for `ν ≠ 0` and `0 < t`. -/
theorem hasDerivAt_shockSolution_t {ν x t : ℝ} (hν : ν ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun τ ↦ shockSolution ν x τ)
      (-2 * ν *
        (deriv (fun τ ↦ deriv (fun ξ ↦ shockColeHopfPotential ν ξ τ) x) t *
            shockColeHopfPotential ν x t -
          deriv (fun ξ ↦ shockColeHopfPotential ν ξ t) x *
            deriv (fun τ ↦ shockColeHopfPotential ν x τ) t) /
        shockColeHopfPotential ν x t ^ 2) t := by
  have heq : (fun τ ↦ shockSolution ν x τ) =ᶠ[𝓝 t]
      fun τ ↦ -2 * ν * deriv (fun ξ ↦ shockColeHopfPotential ν ξ τ) x /
        shockColeHopfPotential ν x τ := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact shockSolution_eq_coleHopf hν hτ
  have hφ_ne : shockColeHopfPotential ν x t ≠ 0 := by
    rw [shockColeHopfPotential_def]
    have hnonneg : 0 ≤ Real.sqrt (shockT0 ν / t) * Real.exp (-x ^ 2 / (4 * ν * t)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    linarith
  have hφ_t := hasDerivAt_shockColeHopfPotential_t (x := x) hν ht
  have hφ_xt := hasDerivAt_shockColeHopfDx_t (x := x) hν ht
  have hnum := hφ_xt.const_mul (-2 * ν)
  refine ((hnum.div hφ_t hφ_ne).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hφ_xt.deriv, hφ_t.deriv]
  ring

/-- Pointwise first spatial derivative of `shockSolution` for `ν ≠ 0` and `0 < t`. -/
theorem hasDerivAt_shockSolution_x {ν x t : ℝ} (hν : ν ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun ξ ↦ shockSolution ν ξ t)
      (-2 * ν *
        (deriv (deriv (fun ξ ↦ shockColeHopfPotential ν ξ t)) x *
            shockColeHopfPotential ν x t -
          deriv (fun ξ ↦ shockColeHopfPotential ν ξ t) x ^ 2) /
        shockColeHopfPotential ν x t ^ 2) x := by
  have heq : (fun ξ ↦ shockSolution ν ξ t) =
      fun ξ ↦ -2 * ν * deriv (fun ζ ↦ shockColeHopfPotential ν ζ t) ξ /
        shockColeHopfPotential ν ξ t :=
    funext fun ξ ↦ shockSolution_eq_coleHopf hν ht
  rw [heq]
  have hφ_ne : shockColeHopfPotential ν x t ≠ 0 := by
    rw [shockColeHopfPotential_def]
    have hnonneg : 0 ≤ Real.sqrt (shockT0 ν / t) * Real.exp (-x ^ 2 / (4 * ν * t)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    linarith
  have hφ_x := hasDerivAt_shockColeHopfPotential_x (x := x) hν ht.ne'
  have hφ_xx := hasDerivAt_deriv_shockColeHopfPotential_x (x := x) hν ht.ne'
  have h1 := (hφ_xx.const_mul (-2 * ν)).div hφ_x hφ_ne
  refine h1.congr_deriv ?_
  rw [hφ_xx.deriv, hφ_x.deriv]
  ring

/-- Pointwise second spatial derivative of `shockSolution` for `ν ≠ 0` and `0 < t`. -/
theorem hasDerivAt_deriv_shockSolution_x {ν x t : ℝ} (hν : ν ≠ 0) (ht : 0 < t) :
    HasDerivAt (deriv (fun ξ ↦ shockSolution ν ξ t))
      (-2 * ν *
        (deriv (deriv (deriv (fun ξ ↦ shockColeHopfPotential ν ξ t))) x *
            shockColeHopfPotential ν x t ^ 2 -
          3 * deriv (fun ξ ↦ shockColeHopfPotential ν ξ t) x *
            deriv (deriv (fun ξ ↦ shockColeHopfPotential ν ξ t)) x *
            shockColeHopfPotential ν x t +
          2 * deriv (fun ξ ↦ shockColeHopfPotential ν ξ t) x ^ 3) /
        shockColeHopfPotential ν x t ^ 3) x := by
  have heq : deriv (fun ξ ↦ shockSolution ν ξ t) =
      fun ξ ↦ -2 * ν *
        (deriv (deriv (fun ζ ↦ shockColeHopfPotential ν ζ t)) ξ *
            shockColeHopfPotential ν ξ t -
          deriv (fun ζ ↦ shockColeHopfPotential ν ζ t) ξ ^ 2) /
        shockColeHopfPotential ν ξ t ^ 2 :=
    funext fun ξ ↦ (hasDerivAt_shockSolution_x hν ht).deriv
  rw [heq]
  have hφ_ne : shockColeHopfPotential ν x t ≠ 0 := by
    rw [shockColeHopfPotential_def]
    have hnonneg : 0 ≤ Real.sqrt (shockT0 ν / t) * Real.exp (-x ^ 2 / (4 * ν * t)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    linarith
  have hφ_x := hasDerivAt_shockColeHopfPotential_x (x := x) hν ht.ne'
  have hφ_xx := hasDerivAt_deriv_shockColeHopfPotential_x (x := x) hν ht.ne'
  have hφ_xxx := hasDerivAt_shockColeHopfDxx_x (x := x) hν ht.ne'
  have hdx_sq : HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ shockColeHopfPotential ν ζ t) ξ ^ 2)
      (2 * deriv (fun ζ ↦ shockColeHopfPotential ν ζ t) x *
        deriv (deriv (fun ζ ↦ shockColeHopfPotential ν ζ t)) x) x := by
    have hpow := hφ_xx.pow 2
    refine hpow.congr_deriv ?_
    rw [hφ_xx.deriv]
    ring
  have hnum_raw : HasDerivAt
      (fun ξ ↦ deriv (deriv (fun ζ ↦ shockColeHopfPotential ν ζ t)) ξ *
          shockColeHopfPotential ν ξ t -
        deriv (fun ζ ↦ shockColeHopfPotential ν ζ t) ξ ^ 2)
      (deriv (deriv (deriv (fun ζ ↦ shockColeHopfPotential ν ζ t))) x *
          shockColeHopfPotential ν x t +
        deriv (deriv (fun ζ ↦ shockColeHopfPotential ν ζ t)) x *
          deriv (fun ζ ↦ shockColeHopfPotential ν ζ t) x -
        2 * deriv (fun ζ ↦ shockColeHopfPotential ν ζ t) x *
          deriv (deriv (fun ζ ↦ shockColeHopfPotential ν ζ t)) x) x := by
    have hprod : HasDerivAt
        (fun ξ ↦ deriv (deriv (fun ζ ↦ shockColeHopfPotential ν ζ t)) ξ *
          shockColeHopfPotential ν ξ t)
        (deriv (deriv (deriv (fun ζ ↦ shockColeHopfPotential ν ζ t))) x *
            shockColeHopfPotential ν x t +
          deriv (deriv (fun ζ ↦ shockColeHopfPotential ν ζ t)) x *
            deriv (fun ζ ↦ shockColeHopfPotential ν ζ t) x) x := by
      exact hφ_xxx.differentiableAt.hasDerivAt.mul hφ_x.differentiableAt.hasDerivAt
    exact hprod.sub hdx_sq
  have hnum := hnum_raw.const_mul (-2 * ν)
  have hden : HasDerivAt (fun ξ ↦ shockColeHopfPotential ν ξ t ^ 2)
      (2 * shockColeHopfPotential ν x t * deriv (fun ζ ↦ shockColeHopfPotential ν ζ t) x) x := by
    have hpow := hφ_x.pow 2
    refine hpow.congr_deriv ?_
    rw [hφ_x.deriv]
    ring
  refine (hnum.div hden (pow_ne_zero 2 hφ_ne)).congr_deriv ?_
  field_simp [hφ_ne]
  ring

/-- **Main theorem for Test Problem (a)**: for any positive viscosity $\nu > 0$, `shockSolution ν`
is a classical solution of the viscous Burgers' equation on $\mathbb{R} \times (0, \infty)$. -/
theorem isClassicalBurgersSolutionOn_shockSolution {ν : ℝ} (hν : 0 < ν) :
    IsClassicalBurgersSolutionOn ν (shockSolution ν) Set.univ (Set.Ioi 0) := by
  intro x _ t ht
  have hut := hasDerivAt_shockSolution_t (x := x) hν.ne' ht
  have hux := hasDerivAt_shockSolution_x (x := x) hν.ne' ht
  have huxx := hasDerivAt_deriv_shockSolution_x (x := x) hν.ne' ht
  refine ⟨_, _, _, hut, hux, huxx, ?_⟩
  have hφ_ne : shockColeHopfPotential ν x t ≠ 0 :=
    (shockColeHopfPotential_pos ν x t).ne'
  have hφ_t : deriv (fun τ ↦ shockColeHopfPotential ν x τ) t =
      (-1 / (2 * t) + x ^ 2 / (4 * ν * t ^ 2)) * shockKernel ν x t := by
    rw [(hasDerivAt_shockColeHopfPotential_t hν.ne' ht).deriv]
    simp only [shockKernel]
    ring
  have hφ_xt : deriv (fun τ ↦ deriv (fun ξ ↦ shockColeHopfPotential ν ξ τ) x) t =
      (x / (2 * ν * t)) * (3 / (2 * t) - x ^ 2 / (4 * ν * t ^ 2)) * shockKernel ν x t :=
    (hasDerivAt_shockColeHopfDx_t hν.ne' ht).deriv
  have hφ_x : deriv (fun ξ ↦ shockColeHopfPotential ν ξ t) x =
      -(x / (2 * ν * t)) * shockKernel ν x t := by
    rw [(hasDerivAt_shockColeHopfPotential_x hν.ne' ht.ne').deriv]
    simp only [shockKernel]
    ring
  have hφ_xx : deriv (deriv (fun ξ ↦ shockColeHopfPotential ν ξ t)) x =
      (-1 / (2 * ν * t) + x ^ 2 / (4 * ν ^ 2 * t ^ 2)) * shockKernel ν x t := by
    rw [(hasDerivAt_deriv_shockColeHopfPotential_x hν.ne' ht.ne').deriv]
    simp only [shockKernel]
    ring
  have hφ_xxx : deriv (deriv (deriv (fun ξ ↦ shockColeHopfPotential ν ξ t))) x =
      (x / (2 * ν ^ 2 * t)) * (3 / (2 * t) - x ^ 2 / (4 * ν * t ^ 2)) * shockKernel ν x t :=
    (hasDerivAt_shockColeHopfDxx_x hν.ne' ht.ne').deriv
  rw [shockSolution_eq_coleHopf hν.ne' ht, hφ_t, hφ_xt, hφ_x, hφ_xx, hφ_xxx]
  field_simp [hν.ne', ht.ne', hφ_ne]
  ring

/-- Restriction of `isClassicalBurgersSolutionOn_shockSolution` to the spatial domain `[0, 1]`
and time domain `[1, ∞)` used in the paper's numerical experiment. -/
theorem isClassicalBurgersSolutionOn_shockSolution_Icc_Ici {ν : ℝ} (hν : 0 < ν) :
    IsClassicalBurgersSolutionOn ν (shockSolution ν) (Set.Icc 0 1) (Set.Ici 1) :=
  (isClassicalBurgersSolutionOn_shockSolution hν).mono (Set.subset_univ _)
    fun _ ht ↦ lt_of_lt_of_le zero_lt_one ht

/-- Exact left boundary value `shockSolution ν 0 t = 0`. -/
theorem shockSolution_zero_left (ν t : ℝ) : shockSolution ν 0 t = 0 := by
  simp

/-- Strict positivity of `shockSolution ν x t` for `0 < x` and `0 < t` (in particular for
all `ν > 0`). -/
theorem shockSolution_pos (ν : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    0 < shockSolution ν x t := by
  rw [shockSolution_def]
  exact div_pos (div_pos hx ht) (shockDenom_pos ν x t)

/-- Strict positivity at the right boundary `x = 1`: `0 < shockSolution ν 1 t` for all `0 < t`
(and any `ν`, in particular `0 < ν`). -/
theorem shockSolution_one_pos (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < shockSolution ν 1 t :=
  shockSolution_pos ν zero_lt_one ht

end ShockSolution

/-! ### 4. Test Problem (b): Exact Travelling Front Wave Solution -/

section FrontSolution

/-- Similarity variable $\eta = \alpha (x - \mu t - \gamma) / \nu$ for the travelling front
wave solution. -/
def frontEta (ν α μ γ x t : ℝ) : ℝ :=
  α * (x - μ * t - γ) / ν

/-- Definitional expansion of `frontEta`. -/
theorem frontEta_def (ν α μ γ x t : ℝ) :
    frontEta ν α μ γ x t = α * (x - μ * t - γ) / ν := rfl

/-- Pointwise evaluation of `frontEta`. -/
@[simp, grind =]
theorem frontEta_apply (ν α μ γ x t : ℝ) :
    frontEta ν α μ γ x t = α * (x - μ * t - γ) / ν := rfl

/-- Exact travelling front wave solution
$u(x, t) = \frac{\alpha + \mu + (\mu - \alpha)\exp(\eta)}{1 + \exp(\eta)}$
for the viscous Burgers' equation. -/
def frontSolution (ν α μ γ x t : ℝ) : ℝ :=
  (α + μ + (μ - α) * Real.exp (frontEta ν α μ γ x t)) /
    (1 + Real.exp (frontEta ν α μ γ x t))

/-- Definitional expansion of `frontSolution`. -/
theorem frontSolution_def (ν α μ γ x t : ℝ) :
    frontSolution ν α μ γ x t =
      (α + μ + (μ - α) * Real.exp (frontEta ν α μ γ x t)) /
        (1 + Real.exp (frontEta ν α μ γ x t)) := rfl

/-- Pointwise evaluation of `frontSolution`. -/
@[simp, grind =]
theorem frontSolution_apply (ν α μ γ x t : ℝ) :
    frontSolution ν α μ γ x t =
      (α + μ + (μ - α) * Real.exp (frontEta ν α μ γ x t)) /
        (1 + Real.exp (frontEta ν α μ γ x t)) := rfl

/-- Positivity of the denominator `1 + Real.exp (frontEta ν α μ γ x t)`. -/
theorem frontDenom_pos (ν α μ γ x t : ℝ) :
    0 < 1 + Real.exp (frontEta ν α μ γ x t) :=
  add_pos zero_lt_one (Real.exp_pos _)

/-- Algebraic decomposition `frontSolution ν α μ γ x t = μ - α + 2 * α / (1 + exp η)`. -/
theorem frontSolution_eq_sub_add_div (ν α μ γ x t : ℝ) :
    frontSolution ν α μ γ x t =
      μ - α + 2 * α / (1 + Real.exp (frontEta ν α μ γ x t)) := by
  have hden : 1 + Real.exp (frontEta ν α μ γ x t) ≠ 0 := (frontDenom_pos ν α μ γ x t).ne'
  rw [frontSolution_def]
  field_simp [hden]
  ring

private lemma hasDerivAt_frontEta_t (ν α μ γ x t : ℝ) :
    HasDerivAt (fun τ ↦ frontEta ν α μ γ x τ) (-α * μ / ν) t := by
  have heq : (fun τ ↦ frontEta ν α μ γ x τ) =
      fun τ ↦ α * (x - γ) / ν + (-α * μ / ν) * τ := by
    ext τ
    simp only [frontEta_def]
    ring
  rw [heq]
  simpa using ((hasDerivAt_id t).const_mul (-α * μ / ν)).const_add (α * (x - γ) / ν)

private lemma hasDerivAt_frontEta_x (ν α μ γ x t : ℝ) :
    HasDerivAt (fun ξ ↦ frontEta ν α μ γ ξ t) (α / ν) x := by
  have heq : (fun ξ ↦ frontEta ν α μ γ ξ t) =
      fun ξ ↦ (α / ν) * ξ - α * (μ * t + γ) / ν := by
    ext ξ
    simp only [frontEta_def]
    ring
  rw [heq]
  simpa using ((hasDerivAt_id x).const_mul (α / ν)).sub_const (α * (μ * t + γ) / ν)

/-- Pointwise time derivative of `frontSolution`. -/
theorem hasDerivAt_frontSolution_t (ν α μ γ x t : ℝ) :
    HasDerivAt (fun τ ↦ frontSolution ν α μ γ x τ)
      (2 * α ^ 2 * μ / ν * Real.exp (frontEta ν α μ γ x t) /
        (1 + Real.exp (frontEta ν α μ γ x t)) ^ 2) t := by
  have heq : (fun τ ↦ frontSolution ν α μ γ x τ) =
      fun τ ↦ μ - α + 2 * α * (1 + Real.exp (frontEta ν α μ γ x τ))⁻¹ := by
    ext τ
    rw [frontSolution_eq_sub_add_div, div_eq_mul_inv]
  rw [heq]
  have hden_ne : 1 + Real.exp (frontEta ν α μ γ x t) ≠ 0 := (frontDenom_pos ν α μ γ x t).ne'
  have hden : HasDerivAt (fun τ ↦ 1 + Real.exp (frontEta ν α μ γ x τ))
      (Real.exp (frontEta ν α μ γ x t) * (-α * μ / ν)) t :=
    ((hasDerivAt_frontEta_t ν α μ γ x t).exp).const_add 1
  have hinv := (hden.inv hden_ne).const_mul (2 * α)
  refine (hinv.const_add (μ - α)).congr_deriv ?_
  field_simp [hden_ne]

/-- Pointwise first spatial derivative of `frontSolution`. -/
theorem hasDerivAt_frontSolution_x (ν α μ γ x t : ℝ) :
    HasDerivAt (fun ξ ↦ frontSolution ν α μ γ ξ t)
      (-2 * α ^ 2 / ν * Real.exp (frontEta ν α μ γ x t) /
        (1 + Real.exp (frontEta ν α μ γ x t)) ^ 2) x := by
  have heq : (fun ξ ↦ frontSolution ν α μ γ ξ t) =
      fun ξ ↦ μ - α + 2 * α * (1 + Real.exp (frontEta ν α μ γ ξ t))⁻¹ := by
    ext ξ
    rw [frontSolution_eq_sub_add_div, div_eq_mul_inv]
  rw [heq]
  have hden_ne : 1 + Real.exp (frontEta ν α μ γ x t) ≠ 0 := (frontDenom_pos ν α μ γ x t).ne'
  have hden : HasDerivAt (fun ξ ↦ 1 + Real.exp (frontEta ν α μ γ ξ t))
      (Real.exp (frontEta ν α μ γ x t) * (α / ν)) x :=
    ((hasDerivAt_frontEta_x ν α μ γ x t).exp).const_add 1
  have hinv := (hden.inv hden_ne).const_mul (2 * α)
  refine (hinv.const_add (μ - α)).congr_deriv ?_
  field_simp [hden_ne]

/-- Pointwise second spatial derivative of `frontSolution`. -/
theorem hasDerivAt_deriv_frontSolution_x (ν α μ γ x t : ℝ) :
    HasDerivAt (deriv (fun ξ ↦ frontSolution ν α μ γ ξ t))
      (-2 * α ^ 3 / ν ^ 2 * Real.exp (frontEta ν α μ γ x t) *
        (1 - Real.exp (frontEta ν α μ γ x t)) /
        (1 + Real.exp (frontEta ν α μ γ x t)) ^ 3) x := by
  have heq : deriv (fun ξ ↦ frontSolution ν α μ γ ξ t) =
      fun ξ ↦ -2 * α ^ 2 / ν * Real.exp (frontEta ν α μ γ ξ t) /
        (1 + Real.exp (frontEta ν α μ γ ξ t)) ^ 2 := by
    ext ξ
    exact (hasDerivAt_frontSolution_x ν α μ γ ξ t).deriv
  rw [heq]
  have hden_ne : 1 + Real.exp (frontEta ν α μ γ x t) ≠ 0 := (frontDenom_pos ν α μ γ x t).ne'
  have hexp : HasDerivAt (fun ξ ↦ Real.exp (frontEta ν α μ γ ξ t))
      (Real.exp (frontEta ν α μ γ x t) * (α / ν)) x :=
    (hasDerivAt_frontEta_x ν α μ γ x t).exp
  have hnum : HasDerivAt (fun ξ ↦ -2 * α ^ 2 / ν * Real.exp (frontEta ν α μ γ ξ t))
      (-2 * α ^ 2 / ν * (Real.exp (frontEta ν α μ γ x t) * (α / ν))) x :=
    hexp.const_mul (-2 * α ^ 2 / ν)
  have hden : HasDerivAt (fun ξ ↦ (1 + Real.exp (frontEta ν α μ γ ξ t)) ^ 2)
      (2 * (1 + Real.exp (frontEta ν α μ γ x t)) ^ 1 *
        (Real.exp (frontEta ν α μ γ x t) * (α / ν))) x :=
    (hexp.const_add 1).pow 2
  refine (hnum.div hden (pow_ne_zero 2 hden_ne)).congr_deriv ?_
  field_simp [hden_ne]
  ring

/-- **Main theorem for Test Problem (b)**: for any nonzero viscosity $\nu \neq 0$ and arbitrary
parameters $\alpha, \mu, \gamma \in \mathbb{R}$, `frontSolution ν α μ γ` is a classical solution
of the viscous Burgers' equation on $\mathbb{R} \times \mathbb{R}$. -/
theorem isClassicalBurgersSolutionOn_frontSolution {ν : ℝ} (hν : ν ≠ 0) (α μ γ : ℝ) :
    IsClassicalBurgersSolutionOn ν (frontSolution ν α μ γ) Set.univ Set.univ := by
  intro x _ t _
  have hut := hasDerivAt_frontSolution_t ν α μ γ x t
  have hux := hasDerivAt_frontSolution_x ν α μ γ x t
  have huxx := hasDerivAt_deriv_frontSolution_x ν α μ γ x t
  refine ⟨_, _, _, hut, hux, huxx, ?_⟩
  have hden_ne : 1 + Real.exp (frontEta ν α μ γ x t) ≠ 0 := (frontDenom_pos ν α μ γ x t).ne'
  rw [frontSolution_eq_sub_add_div]
  field_simp [hν, hden_ne]
  ring

/-- Travelling-wave shift invariance of `frontSolution`:
`frontSolution ν α μ γ x t = μ + frontSolution ν α 0 0 (x - μ * t - γ) 0`. -/
theorem frontSolution_travelling (ν α μ γ x t : ℝ) :
    frontSolution ν α μ γ x t = μ + frontSolution ν α 0 0 (x - μ * t - γ) 0 := by
  have hden : 1 + Real.exp (frontEta ν α μ γ x t) ≠ 0 := (frontDenom_pos ν α μ γ x t).ne'
  have heta : frontEta ν α 0 0 (x - μ * t - γ) 0 = frontEta ν α μ γ x t := by
    simp only [frontEta_def]
    ring
  rw [frontSolution_def, frontSolution_def, heta]
  field_simp [hden]
  ring

/-- Travelling-wave profile invariance around the wave mean velocity `μ`:
`frontSolution ν α μ γ x t - μ = frontSolution ν α 0 0 (x - μ * t - γ) 0`. -/
theorem frontSolution_sub_travelling (ν α μ γ x t : ℝ) :
    frontSolution ν α μ γ x t - μ = frontSolution ν α 0 0 (x - μ * t - γ) 0 := by
  linarith [frontSolution_travelling ν α μ γ x t]

/-- Strict range bounds: for `0 < α`, `frontSolution ν α μ γ x t` lies strictly inside the open
interval `(μ - α, μ + α)` for all `x, t : ℝ`. -/
theorem frontSolution_gt_and_lt {α : ℝ} (hα : 0 < α) (ν μ γ x t : ℝ) :
    μ - α < frontSolution ν α μ γ x t ∧ frontSolution ν α μ γ x t < μ + α := by
  rw [frontSolution_eq_sub_add_div]
  have hexp : 0 < Real.exp (frontEta ν α μ γ x t) := Real.exp_pos _
  have hden_gt : 1 < 1 + Real.exp (frontEta ν α μ γ x t) := by linarith
  have hdiv_pos : 0 < 2 * α / (1 + Real.exp (frontEta ν α μ γ x t)) :=
    div_pos (by linarith) (by linarith)
  have hdiv_lt : 2 * α / (1 + Real.exp (frontEta ν α μ γ x t)) < 2 * α := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Specialization of `frontSolution_gt_and_lt` to the paper's benchmark parameters `α = 2 / 5`
(`0.4`) and `μ = 3 / 5` (`0.6`), showing `frontSolution` takes values strictly inside `(1 / 5, 1)`
at all points `(x, t)` (in particular at `x = 0` and `x = 1`). -/
theorem frontSolution_benchmark_mem_Ioo (ν γ x t : ℝ) :
    (1 / 5 : ℝ) < frontSolution ν (2 / 5) (3 / 5) γ x t ∧
      frontSolution ν (2 / 5) (3 / 5) γ x t < 1 := by
  have h := frontSolution_gt_and_lt (by norm_num : (0 : ℝ) < 2 / 5) ν (3 / 5) γ x t
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Right far-field limit: when `0 < α / ν`, `frontSolution ν α μ γ x t → μ - α` as
`x → +∞`. -/
theorem tendsto_frontSolution_atTop {ν α : ℝ} (hαν : 0 < α / ν) (μ γ t : ℝ) :
    Tendsto (fun x ↦ frontSolution ν α μ γ x t) atTop (𝓝 (μ - α)) := by
  have heq : (fun x ↦ frontSolution ν α μ γ x t) =
      fun x ↦ μ - α + 2 * α / (1 + Real.exp (frontEta ν α μ γ x t)) :=
    funext fun x ↦ frontSolution_eq_sub_add_div ν α μ γ x t
  rw [heq]
  have heta : Tendsto (fun x ↦ frontEta ν α μ γ x t) atTop atTop := by
    have hlin : (fun x ↦ frontEta ν α μ γ x t) =
        fun x ↦ (α / ν) * x + (-(α / ν) * (μ * t + γ)) := by
      ext x
      simp only [frontEta_def]
      ring
    rw [hlin]
    exact (Tendsto.const_mul_atTop hαν tendsto_id).atTop_add tendsto_const_nhds
  have hexp : Tendsto (fun x ↦ 1 + Real.exp (frontEta ν α μ γ x t)) atTop atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp heta)
  have hfrac : Tendsto (fun x ↦ 2 * α / (1 + Real.exp (frontEta ν α μ γ x t))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hexp
  simpa using tendsto_const_nhds.add hfrac

/-- Left far-field limit: when `0 < α / ν`, `frontSolution ν α μ γ x t → μ + α` as
`x → -∞`. -/
theorem tendsto_frontSolution_atBot {ν α : ℝ} (hαν : 0 < α / ν) (μ γ t : ℝ) :
    Tendsto (fun x ↦ frontSolution ν α μ γ x t) atBot (𝓝 (μ + α)) := by
  have heq : (fun x ↦ frontSolution ν α μ γ x t) =
      fun x ↦ μ - α + 2 * α / (1 + Real.exp (frontEta ν α μ γ x t)) :=
    funext fun x ↦ frontSolution_eq_sub_add_div ν α μ γ x t
  rw [heq]
  have heta : Tendsto (fun x ↦ frontEta ν α μ γ x t) atBot atBot := by
    have hlin : (fun x ↦ frontEta ν α μ γ x t) =
        fun x ↦ (α / ν) * x + (-(α / ν) * (μ * t + γ)) := by
      ext x
      simp only [frontEta_def]
      ring
    rw [hlin]
    exact (Tendsto.const_mul_atBot hαν tendsto_id).atBot_add tendsto_const_nhds
  have hexp : Tendsto (fun x ↦ 1 + Real.exp (frontEta ν α μ γ x t)) atBot (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp heta)
  have hfrac : Tendsto (fun x ↦ 2 * α / (1 + Real.exp (frontEta ν α μ γ x t)))
      atBot (𝓝 (2 * α / (1 + 0))) :=
    tendsto_const_nhds.div hexp (by norm_num)
  have hsum : Tendsto (fun x ↦ (μ - α) + 2 * α / (1 + Real.exp (frontEta ν α μ γ x t)))
      atBot (𝓝 ((μ - α) + 2 * α / (1 + 0))) :=
    tendsto_const_nhds.add hfrac
  convert hsum using 2
  ring

/-- Right far-field limit for the benchmark parameters `α = 2 / 5`, `μ = 3 / 5`, and `0 < ν`:
`frontSolution ν (2 / 5) (3 / 5) γ x t → 1 / 5` as `x → +∞`. -/
theorem tendsto_frontSolution_benchmark_atTop {ν : ℝ} (hν : 0 < ν) (γ t : ℝ) :
    Tendsto (fun x ↦ frontSolution ν (2 / 5) (3 / 5) γ x t) atTop (𝓝 (1 / 5)) := by
  have h := tendsto_frontSolution_atTop (α := (2 / 5 : ℝ)) (div_pos (by norm_num) hν) (3 / 5) γ t
  have heq : (3 / 5 : ℝ) - 2 / 5 = 1 / 5 := by norm_num
  rwa [heq] at h

/-- Left far-field limit for the benchmark parameters `α = 2 / 5`, `μ = 3 / 5`, and `0 < ν`:
`frontSolution ν (2 / 5) (3 / 5) γ x t → 1` as `x → -∞`. -/
theorem tendsto_frontSolution_benchmark_atBot {ν : ℝ} (hν : 0 < ν) (γ t : ℝ) :
    Tendsto (fun x ↦ frontSolution ν (2 / 5) (3 / 5) γ x t) atBot (𝓝 1) := by
  have h := tendsto_frontSolution_atBot (α := (2 / 5 : ℝ)) (div_pos (by norm_num) hν) (3 / 5) γ t
  have heq : (3 / 5 : ℝ) + 2 / 5 = 1 := by norm_num
  rwa [heq] at h

end FrontSolution

end Papers.arxiv_2510_09408
