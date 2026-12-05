module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankita Yadav, Amit K. Verma,
   "Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of Nonlinear Singular BVPs
   Arising in a Chemical Reaction", arXiv:2506.14814, https://arxiv.org/abs/2506.14814. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2506_14814.Preliminaries
public import Papers.arxiv_2506_14814.Quasilinearization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact

/-!
# Benchmark Singular BVPs, Exact Profiles, A Priori Bounds, and Boundary-Layer Asymptotics

This module formalizes in Lean with standard axioms all six benchmark differential-equation
problems studied in the numerical validation section of Yadav and Verma (`arXiv:2506.14814v1`),
covering second-order Lane–Emden and Poisson–Boltzmann singular BVPs, a singular shallow
membrane-cap BVP without closed-form solution, two third-order nonlinear Emden–Fowler singular
initial/boundary value problems, and a linear singular-perturbation boundary-layer problem.

For each benchmark with an analytic solution, we define the differential operator or nonlinearity,
establish smoothness (`ContDiff` / `ContDiffOn`), derive explicit closed-form first, second, and
third derivatives, verify every differential equation and boundary condition, establish sharp
uniform bounds on the second derivatives over `[0, 1]`, and instantiate the Bellman–Kalaba
quasilinearization theorems from `Papers.arxiv_2506_14814.Quasilinearization` on the concrete
profiles. For the shallow membrane cap, where no closed-form solution is known, we prove the sharp
a priori maximum/minimum principle `1 / 2 ≤ s(t) ≤ 1` for every classical positive solution on
`[0, 1]`. Finally, for the linear singular-perturbation problem, we bridge to the Dirichlet
singular BVP framework, verify the benchmark parameter values `ε = 1 / 32, 1 / 64, 1 / 128`, and
prove both outer convergence `s_ε(t) → t` for `t > 0` and the boundary-layer derivative blow-up
`s_ε'(0) → -∞` with `s_ε(0) = 1 ≠ 0` as `ε → 0+`.

## Main declarations

* `Papers.arxiv_2506_14814.laneEmdenFiveNonlinearity`,
  `Papers.arxiv_2506_14814.laneEmdenFiveSol`,
  `Papers.arxiv_2506_14814.isRobinSingularBVPSol_laneEmdenFiveSol`,
  `Papers.arxiv_2506_14814.quasilinearization_laneEmdenFiveSol`: Lane–Emden index-5 stellar
  structure BVP, exact profile, uniform second-derivative bound, and quasilinearization theorem.
* `Papers.arxiv_2506_14814.three_sub_two_sqrt_two_pos`,
  `Papers.arxiv_2506_14814.four_sub_two_sqrt_two_pos`,
  `Papers.arxiv_2506_14814.four_sub_two_sqrt_two_sq`,
  `Papers.arxiv_2506_14814.cylindricalExplosionSol`,
  `Papers.arxiv_2506_14814.isRobinSingularBVPSol_cylindricalExplosionSol`,
  `Papers.arxiv_2506_14814.quasilinearization_cylindricalExplosionSol`: cylindrical
  thermal-explosion BVP with `δ = 1`, exact profile, uniform second-derivative bound, and
  quasilinearization theorem.
* `Papers.arxiv_2506_14814.shallowMembraneNonlinearity`,
  `Papers.arxiv_2506_14814.IsShallowMembraneBVPSol`,
  `Papers.arxiv_2506_14814.quasilinearRHS_shallowMembrane`,
  `Papers.arxiv_2506_14814.shallowMembraneBVPSol_mem_Icc`: shallow membrane-cap BVP, explicit
  quasilinearization forcing, and sharp a priori bounds `1 / 2 ≤ s(t) ≤ 1` on `[0, 1]`.
* `Papers.arxiv_2506_14814.efteFirstKindOp`,
  `Papers.arxiv_2506_14814.IsEFTEFirstKindSol`,
  `Papers.arxiv_2506_14814.efteFirstKindSol`,
  `Papers.arxiv_2506_14814.isEFTEFirstKindSol_efteFirstKindSol`: third-order nonlinear
  Emden–Fowler equation of the first kind and verification of `log (1 + t ^ 3)`.
* `Papers.arxiv_2506_14814.efteSecondKindOp`,
  `Papers.arxiv_2506_14814.IsEFTESecondKindSol`,
  `Papers.arxiv_2506_14814.efteSecondKindSol`,
  `Papers.arxiv_2506_14814.isEFTESecondKindSol_efteSecondKindSol`: third-order nonlinear
  Emden–Fowler equation of the second kind and verification of `t ^ 3 * exp t`.
* `Papers.arxiv_2506_14814.singularPerturbOp`,
  `Papers.arxiv_2506_14814.IsSingularPerturbBVPSol`,
  `Papers.arxiv_2506_14814.singularPerturbSol`,
  `Papers.arxiv_2506_14814.isDirichletSingularBVPSol_singularPerturbSol`,
  `Papers.arxiv_2506_14814.quasilinearization_singularPerturbSol`,
  `Papers.arxiv_2506_14814.tendsto_singularPerturbSol_outer`,
  `Papers.arxiv_2506_14814.tendsto_deriv_singularPerturbSol_zero`: linear singular-perturbation
  BVP, Dirichlet bridge, benchmark parameter specializations, and boundary-layer asymptotics.

## Source correspondence

* Ankita Yadav and Amit K. Verma, *Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of
  Nonlinear Singular BVPs Arising in a Chemical Reaction*, `arXiv:2506.14814v1`
  (`NonOWCM_AY_2025.tex`):
  - Section 5:
    - `\label{EX1_P3}`: Lane–Emden index-5 stellar structure BVP (`α = 2`, `g(t, s) = s^5`).
    - `\label{EX2_P3}`: cylindrical thermal-explosion singular BVP (`α = 1`, `g(t, s) = exp s`).
    - `\label{EX3_P3}`: shallow membrane-cap BVP (`α = 3`, `g(t, s) = 1 / (8 s^2) - 1 / 2`).
    - `\label{EX4_P3}`: third-order nonlinear Emden–Fowler equation of the first kind.
    - `\label{EX5_P3}`: third-order nonlinear Emden–Fowler equation of the second kind.
    - `\label{EX8_P3}`: linear singular-perturbation BVP for `ε = 1 / 32, 1 / 64, 1 / 128`.

## Formalization Notes

None.
-/

public section

open scoped Topology

namespace Papers.arxiv_2506_14814

private theorem iteratedDeriv_two_eq_deriv_deriv (s : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 2 s t = deriv (deriv s) t := by
  change iteratedDeriv (1 + 1) s t = deriv (deriv s) t; rw [iteratedDeriv_succ, iteratedDeriv_one]

private theorem iteratedDeriv_three_eq_deriv_iteratedDeriv_two (s : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 3 s t = deriv (iteratedDeriv 2 s) t := by
  change iteratedDeriv (2 + 1) s t = deriv (iteratedDeriv 2 s) t
  rw [iteratedDeriv_succ]

/-! ### Stellar-Structure Lane–Emden Index-5 Singular BVP -/

/-- Index-5 Lane–Emden autonomous nonlinearity `g(t, u) = u ^ 5` governing polytropic stellar
structure models. -/
@[expose] def laneEmdenFiveNonlinearity : ℝ → ℝ → ℝ :=
  fun _ u ↦ u ^ 5

/-- Function-level unfolding equation for `laneEmdenFiveNonlinearity`. -/
theorem laneEmdenFiveNonlinearity_def :
    laneEmdenFiveNonlinearity = fun _ u ↦ u ^ 5 := rfl

/-- Pointwise evaluation of `laneEmdenFiveNonlinearity`. -/
@[simp, grind =]
theorem laneEmdenFiveNonlinearity_apply (t u : ℝ) :
    laneEmdenFiveNonlinearity t u = u ^ 5 := rfl

/-- Exact closed-form profile `s(t) = √(3 / (3 + t ^ 2))` of the index-5 Lane–Emden singular
boundary value problem on `[0, 1]`. -/
@[expose] noncomputable def laneEmdenFiveSol (t : ℝ) : ℝ :=
  Real.sqrt (3 / (3 + t ^ 2))

/-- Function-level unfolding equation for `laneEmdenFiveSol`. -/
theorem laneEmdenFiveSol_def :
    laneEmdenFiveSol = fun t ↦ Real.sqrt (3 / (3 + t ^ 2)) := rfl

/-- Pointwise evaluation of `laneEmdenFiveSol`. -/
@[simp, grind =]
theorem laneEmdenFiveSol_apply (t : ℝ) :
    laneEmdenFiveSol t = Real.sqrt (3 / (3 + t ^ 2)) := rfl

/-- The Lane–Emden profile `laneEmdenFiveSol` is strictly positive everywhere on `ℝ`. -/
theorem laneEmdenFiveSol_pos (t : ℝ) : 0 < laneEmdenFiveSol t := by
  rw [laneEmdenFiveSol_apply]
  positivity

/-- The Lane–Emden profile `laneEmdenFiveSol` is bounded above by `1` everywhere on `ℝ`. -/
theorem laneEmdenFiveSol_le_one (t : ℝ) : laneEmdenFiveSol t ≤ 1 := by
  rw [laneEmdenFiveSol_apply, Real.sqrt_le_one, div_le_one (by positivity)]
  linarith [sq_nonneg t]

/-- Exact squared value `(laneEmdenFiveSol t) ^ 2 = 3 / (3 + t ^ 2)`. -/
theorem laneEmdenFiveSol_sq (t : ℝ) : laneEmdenFiveSol t ^ 2 = 3 / (3 + t ^ 2) := by
  rw [laneEmdenFiveSol_apply]
  exact Real.sq_sqrt (by positivity)

/-- Boundary value of `laneEmdenFiveSol` at `t = 0`. -/
theorem laneEmdenFiveSol_zero : laneEmdenFiveSol 0 = 1 := by
  rw [laneEmdenFiveSol_apply]; norm_num

/-- Boundary value of `laneEmdenFiveSol` at `t = 1`. -/
theorem laneEmdenFiveSol_one : laneEmdenFiveSol 1 = Real.sqrt (3 / 4) := by
  rw [laneEmdenFiveSol_apply]; norm_num

/-- Smoothness of `laneEmdenFiveSol` of order `2` (in fact `C^∞`) on `ℝ`. -/
theorem contDiff_laneEmdenFiveSol : ContDiff ℝ 2 laneEmdenFiveSol := by
  have htop : ContDiff ℝ ⊤ laneEmdenFiveSol := by
    rw [laneEmdenFiveSol_def]
    refine (contDiff_const.div (contDiff_const.add (contDiff_id.pow 2))
      fun x ↦ ne_of_gt (by positivity)).sqrt fun x ↦ div_ne_zero (by norm_num) (by positivity)
  exact htop.of_le (by simp)

/-- Closed-form first derivative `deriv laneEmdenFiveSol t`. -/
theorem deriv_laneEmdenFiveSol (t : ℝ) :
    deriv laneEmdenFiveSol t = -(t * laneEmdenFiveSol t / (3 + t ^ 2)) := by
  have hden_ne : 3 + t ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun x : ℝ ↦ 3 + x ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add (3 : ℝ)).congr_deriv (by ring)
  have hquot : HasDerivAt (fun x : ℝ ↦ 3 / (3 + x ^ 2))
      ((0 * (3 + t ^ 2) - 3 * (2 * t)) / (3 + t ^ 2) ^ 2) t :=
    (hasDerivAt_const t (3 : ℝ)).div hden hden_ne
  have hsqrt : HasDerivAt laneEmdenFiveSol
      (((0 * (3 + t ^ 2) - 3 * (2 * t)) / (3 + t ^ 2) ^ 2) /
        (2 * Real.sqrt (3 / (3 + t ^ 2)))) t := by
    rw [laneEmdenFiveSol_def]
    exact hquot.sqrt (div_ne_zero (by norm_num) (by positivity))
  have hs_ne : laneEmdenFiveSol t ≠ 0 := ne_of_gt (laneEmdenFiveSol_pos t)
  have hsq' : (3 + t ^ 2) * laneEmdenFiveSol t ^ 2 = 3 := by
    rw [laneEmdenFiveSol_sq, mul_div_cancel₀ _ hden_ne]
  rw [hsqrt.deriv, ← laneEmdenFiveSol_apply]
  field_simp [hden_ne, hs_ne]
  linear_combination (2 * t) * hsq'

/-- Symmetry/Neumann condition `(laneEmdenFiveSol)'(0) = 0` at the singular endpoint. -/
@[simp]
theorem deriv_laneEmdenFiveSol_zero : deriv laneEmdenFiveSol 0 = 0 := by
  rw [deriv_laneEmdenFiveSol]; simp

/-- Closed-form second derivative `iteratedDeriv 2 laneEmdenFiveSol t`. -/
theorem iteratedDeriv_two_laneEmdenFiveSol (t : ℝ) :
    iteratedDeriv 2 laneEmdenFiveSol t =
      (2 * t ^ 2 - 3) * laneEmdenFiveSol t / (3 + t ^ 2) ^ 2 := by
  have hden_ne : 3 + t ^ 2 ≠ 0 := by positivity
  have hs1 : DifferentiableAt ℝ laneEmdenFiveSol t :=
    contDiff_laneEmdenFiveSol.differentiable (by simp) t
  have hnum : HasDerivAt (fun x : ℝ ↦ x * laneEmdenFiveSol x)
      (1 * laneEmdenFiveSol t + t * deriv laneEmdenFiveSol t) t :=
    (hasDerivAt_id t).mul hs1.hasDerivAt
  have hden : HasDerivAt (fun x : ℝ ↦ 3 + x ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add (3 : ℝ)).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun x : ℝ ↦ -(x * laneEmdenFiveSol x / (3 + x ^ 2)))
      (-(((1 * laneEmdenFiveSol t + t * deriv laneEmdenFiveSol t) * (3 + t ^ 2) -
        t * laneEmdenFiveSol t * (2 * t)) / (3 + t ^ 2) ^ 2)) t :=
    (hnum.div hden hden_ne).neg
  have heq : deriv laneEmdenFiveSol = fun x ↦ -(x * laneEmdenFiveSol x / (3 + x ^ 2)) :=
    funext deriv_laneEmdenFiveSol
  rw [iteratedDeriv_two_eq_deriv_deriv, heq, hdiv.deriv, deriv_laneEmdenFiveSol]
  field_simp [hden_ne]
  ring

/-- Uniform second-derivative bound `|s''(t)| ≤ 1` (in fact `≤ 1 / 3`) on `[0, 1]` for
`laneEmdenFiveSol`. -/
theorem abs_iteratedDeriv_two_laneEmdenFiveSol_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDeriv 2 laneEmdenFiveSol t| ≤ 1 := by
  rw [iteratedDeriv_two_laneEmdenFiveSol, abs_div, abs_mul,
    abs_of_pos (laneEmdenFiveSol_pos t), abs_of_pos (by positivity : 0 < (3 + t ^ 2) ^ 2)]
  have htsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hnum_abs : |2 * t ^ 2 - 3| ≤ 3 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hnum_le : |2 * t ^ 2 - 3| * laneEmdenFiveSol t ≤ 3 := by
    nlinarith [abs_nonneg (2 * t ^ 2 - 3), laneEmdenFiveSol_pos t, laneEmdenFiveSol_le_one t]
  have hden_ge : (9 : ℝ) ≤ (3 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
  exact (div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge).trans (by norm_num)

/-- Verification that `laneEmdenFiveSol` is a classical solution of the index-5 Lane–Emden
Robin singular BVP on `[0, 1]`. -/
theorem isRobinSingularBVPSol_laneEmdenFiveSol :
    IsRobinSingularBVPSol 2 laneEmdenFiveNonlinearity 0 (Real.sqrt (3 / 4)) 1 0
      laneEmdenFiveSol := by
  have hd0 : Differentiable ℝ laneEmdenFiveSol :=
    contDiff_laneEmdenFiveSol.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv laneEmdenFiveSol) := by
    simpa only [iteratedDeriv_one] using contDiff_laneEmdenFiveSol.differentiable_iteratedDeriv' 1
  rw [IsRobinSingularBVPSol_iff]
  refine ⟨contDiff_laneEmdenFiveSol.continuous.continuousOn, hd0 0,
    fun t _ ↦ ⟨hd0 t, hd1 t⟩, ?_, deriv_laneEmdenFiveSol_zero, ?_⟩
  · intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have hden_ne : 3 + t ^ 2 ≠ 0 := by positivity
    have hpow5 : laneEmdenFiveSol t ^ 5 = (laneEmdenFiveSol t ^ 2) ^ 2 * laneEmdenFiveSol t := by
      ring
    rw [singularBVPOp_apply, iteratedDeriv_two_laneEmdenFiveSol, deriv_laneEmdenFiveSol,
      laneEmdenFiveNonlinearity_apply, hpow5, laneEmdenFiveSol_sq]
    field_simp [ht0, hden_ne]
    ring
  · rw [laneEmdenFiveSol_one]; ring

/-- Explicit quasilinearized right-hand side for the index-5 Lane–Emden nonlinearity. -/
theorem quasilinearRHS_laneEmdenFive (sPrev sNext : ℝ → ℝ) (t : ℝ) :
    quasilinearRHS laneEmdenFiveNonlinearity sPrev sNext t =
      4 * sPrev t ^ 5 - 5 * sPrev t ^ 4 * sNext t := by
  have hd : HasDerivAt (laneEmdenFiveNonlinearity t) (5 * sPrev t ^ 4) (sPrev t) := by
    rw [laneEmdenFiveNonlinearity_def]; simpa using (hasDerivAt_pow 5 (sPrev t))
  rw [quasilinearRHS_apply, laneEmdenFiveNonlinearity_apply, hd.deriv]
  ring

/-- Concrete instantiation of the Neumann–Robin quasilinearization theorem on `laneEmdenFiveSol`. -/
theorem quasilinearization_laneEmdenFiveSol :
    IsRobinQuasilinearSeq 2 laneEmdenFiveNonlinearity 0 (Real.sqrt (3 / 4)) 1 0
        (fun _ ↦ laneEmdenFiveSol) ∧
      (∀ c : ℝ, ContinuousOn
        (fun t ↦ quasilinearRHS laneEmdenFiveNonlinearity (fun _ ↦ c) (fun _ ↦ c) t)
        (Set.Icc 0 1)) ∧
      (∀ sSeq : ℕ → ℝ → ℝ,
        IsRobinQuasilinearSeq 2 laneEmdenFiveNonlinearity 0 (Real.sqrt (3 / 4)) 1 0 sSeq →
        ∀ r : ℕ,
          (deriv (fun τ ↦ laneEmdenFiveSol τ - sSeq (r + 1) τ) 0 = 0 ∧
            1 * (laneEmdenFiveSol 1 - sSeq (r + 1) 1) +
              0 * deriv (fun τ ↦ laneEmdenFiveSol τ - sSeq (r + 1) τ) 1 = 0) ∧
          (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ ξ ∈ Set.uIcc (sSeq r t) (sSeq (r + 1) t),
            singularBVPOp 2 laneEmdenFiveNonlinearity (sSeq (r + 1)) t =
              (1 / 2) * (sSeq (r + 1) t - sSeq r t) ^ 2 *
                iteratedDeriv 2 (laneEmdenFiveNonlinearity t) ξ) ∧
          (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ η ∈ Set.uIcc (sSeq r t) (laneEmdenFiveSol t),
            (iteratedDeriv 2 laneEmdenFiveSol t - iteratedDeriv 2 (sSeq (r + 1)) t) +
              ((2 : ℝ) / t) * deriv (fun τ ↦ laneEmdenFiveSol τ - sSeq (r + 1) τ) t +
              deriv (laneEmdenFiveNonlinearity t) (sSeq r t) *
                (laneEmdenFiveSol t - sSeq (r + 1) t) =
                -(1 / 2) * (laneEmdenFiveSol t - sSeq r t) ^ 2 *
                  iteratedDeriv 2 (laneEmdenFiveNonlinearity t) η) ∧
          (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ η ∈ Set.uIcc (sSeq r t) (laneEmdenFiveSol t),
            iteratedDeriv 2 (fun τ ↦ laneEmdenFiveSol τ - sSeq (r + 1) τ) t +
              ((2 : ℝ) / t) * deriv (fun τ ↦ laneEmdenFiveSol τ - sSeq (r + 1) τ) t +
              deriv (laneEmdenFiveNonlinearity t) (sSeq r t) *
                (laneEmdenFiveSol t - sSeq (r + 1) t) =
                -(1 / 2) * (laneEmdenFiveSol t - sSeq r t) ^ 2 *
                  iteratedDeriv 2 (laneEmdenFiveNonlinearity t) η)) :=
  quasilinearization_robin
    (fun _ ↦ continuousOn_const)
    (fun _ _ ↦ contDiff_id.pow 5)
    isRobinSingularBVPSol_laneEmdenFiveSol

/-! ### Cylindrical Thermal-Explosion Singular BVP -/

/-- Strict positivity `0 < 3 - 2 * √2`. -/
theorem three_sub_two_sqrt_two_pos : 0 < 3 - 2 * Real.sqrt 2 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith [show 2 * Real.sqrt 2 < 3 by nlinarith [Real.sqrt_nonneg 2]]

/-- Strict positivity `0 < 4 - 2 * √2`. -/
theorem four_sub_two_sqrt_two_pos : 0 < 4 - 2 * Real.sqrt 2 := by
  linarith [three_sub_two_sqrt_two_pos]

/-- Exact quadratic identity `(4 - 2 * √2) ^ 2 = 8 * (3 - 2 * √2)`. -/
theorem four_sub_two_sqrt_two_sq :
    (4 - 2 * Real.sqrt 2) ^ 2 = 8 * (3 - 2 * Real.sqrt 2) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination 4 * hsq

/-- Exact closed-form solution
`s(t) = 2 * log ((4 - 2 √2) / ((3 - 2 √2) * t ^ 2 + 1))` of the cylindrical thermal-explosion
Poisson–Boltzmann singular BVP with `κ = 1` and `δ = 1`. -/
@[expose] noncomputable def cylindricalExplosionSol (t : ℝ) : ℝ :=
  2 * Real.log ((4 - 2 * Real.sqrt 2) / ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1))

/-- Function-level unfolding equation for `cylindricalExplosionSol`. -/
theorem cylindricalExplosionSol_def :
    cylindricalExplosionSol =
      fun t ↦ 2 * Real.log ((4 - 2 * Real.sqrt 2) / ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1)) :=
  rfl

/-- Pointwise evaluation of `cylindricalExplosionSol`. -/
@[simp, grind =]
theorem cylindricalExplosionSol_apply (t : ℝ) :
    cylindricalExplosionSol t =
      2 * Real.log ((4 - 2 * Real.sqrt 2) / ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1)) :=
  rfl

/-- Centerline value `cylindricalExplosionSol 0 = 2 * log (4 - 2 * √2)`. -/
theorem cylindricalExplosionSol_zero :
    cylindricalExplosionSol 0 = 2 * Real.log (4 - 2 * Real.sqrt 2) := by
  rw [cylindricalExplosionSol_apply]; norm_num

/-- Boundary value `cylindricalExplosionSol 1 = 0`. -/
theorem cylindricalExplosionSol_one : cylindricalExplosionSol 1 = 0 := by
  rw [cylindricalExplosionSol_apply]
  have heq : (3 - 2 * Real.sqrt 2) * (1 : ℝ) ^ 2 + 1 = 4 - 2 * Real.sqrt 2 := by ring
  rw [heq, div_self (ne_of_gt four_sub_two_sqrt_two_pos), Real.log_one, mul_zero]

private theorem cylindricalExplosionDen_pos (t : ℝ) :
    0 < (3 - 2 * Real.sqrt 2) * t ^ 2 + 1 := by
  have ha := three_sub_two_sqrt_two_pos
  positivity

/-- Smoothness of `cylindricalExplosionSol` of order `2` (in fact `C^∞`) on `ℝ`. -/
theorem contDiff_cylindricalExplosionSol : ContDiff ℝ 2 cylindricalExplosionSol := by
  have htop : ContDiff ℝ ⊤ cylindricalExplosionSol := by
    rw [cylindricalExplosionSol_def]
    refine contDiff_const.mul ((contDiff_const.div
      ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const) fun x ↦
        ne_of_gt (cylindricalExplosionDen_pos x)).log fun x ↦ ?_)
    exact ne_of_gt (div_pos four_sub_two_sqrt_two_pos (cylindricalExplosionDen_pos x))
  exact htop.of_le (by simp)

/-- Closed-form first derivative `deriv cylindricalExplosionSol t`. -/
theorem deriv_cylindricalExplosionSol (t : ℝ) :
    deriv cylindricalExplosionSol t =
      -4 * (3 - 2 * Real.sqrt 2) * t / ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1) := by
  have hden_ne : (3 - 2 * Real.sqrt 2) * t ^ 2 + 1 ≠ 0 :=
    ne_of_gt (cylindricalExplosionDen_pos t)
  have hrew : cylindricalExplosionSol =
      fun x : ℝ ↦ 2 * Real.log (4 - 2 * Real.sqrt 2) -
        2 * Real.log ((3 - 2 * Real.sqrt 2) * x ^ 2 + 1) := by
    ext x
    rw [cylindricalExplosionSol_apply, Real.log_div (ne_of_gt four_sub_two_sqrt_two_pos)
      (ne_of_gt (cylindricalExplosionDen_pos x))]
    ring
  have hpoly : HasDerivAt (fun x : ℝ ↦ (3 - 2 * Real.sqrt 2) * x ^ 2 + 1)
      (2 * (3 - 2 * Real.sqrt 2) * t) t := by
    simpa using (((hasDerivAt_pow 2 t).const_mul (3 - 2 * Real.sqrt 2)).add_const 1).congr_deriv
      (by ring)
  have hd : HasDerivAt (fun x : ℝ ↦ 2 * Real.log (4 - 2 * Real.sqrt 2) -
      2 * Real.log ((3 - 2 * Real.sqrt 2) * x ^ 2 + 1))
      (0 - 2 * (2 * (3 - 2 * Real.sqrt 2) * t / ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1))) t :=
    (hasDerivAt_const t _).sub ((hpoly.log hden_ne).const_mul 2)
  rw [hrew, hd.deriv]
  ring

/-- Symmetry/Neumann condition `(cylindricalExplosionSol)'(0) = 0`. -/
@[simp]
theorem deriv_cylindricalExplosionSol_zero : deriv cylindricalExplosionSol 0 = 0 := by
  rw [deriv_cylindricalExplosionSol]; norm_num

/-- Closed-form second derivative `iteratedDeriv 2 cylindricalExplosionSol t`. -/
theorem iteratedDeriv_two_cylindricalExplosionSol (t : ℝ) :
    iteratedDeriv 2 cylindricalExplosionSol t =
      4 * (3 - 2 * Real.sqrt 2) * ((3 - 2 * Real.sqrt 2) * t ^ 2 - 1) /
        ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1) ^ 2 := by
  have hden_ne : (3 - 2 * Real.sqrt 2) * t ^ 2 + 1 ≠ 0 :=
    ne_of_gt (cylindricalExplosionDen_pos t)
  have heq : deriv cylindricalExplosionSol =
      fun x : ℝ ↦ -4 * (3 - 2 * Real.sqrt 2) * x / ((3 - 2 * Real.sqrt 2) * x ^ 2 + 1) :=
    funext deriv_cylindricalExplosionSol
  have hnum : HasDerivAt (fun x : ℝ ↦ -4 * (3 - 2 * Real.sqrt 2) * x)
      (-4 * (3 - 2 * Real.sqrt 2)) t := by
    simpa using (hasDerivAt_id t).const_mul (-4 * (3 - 2 * Real.sqrt 2))
  have hden : HasDerivAt (fun x : ℝ ↦ (3 - 2 * Real.sqrt 2) * x ^ 2 + 1)
      (2 * (3 - 2 * Real.sqrt 2) * t) t := by
    simpa using (((hasDerivAt_pow 2 t).const_mul (3 - 2 * Real.sqrt 2)).add_const 1).congr_deriv
      (by ring)
  have hdiv : HasDerivAt (fun x : ℝ ↦ -4 * (3 - 2 * Real.sqrt 2) * x /
      ((3 - 2 * Real.sqrt 2) * x ^ 2 + 1))
      ((-4 * (3 - 2 * Real.sqrt 2) * ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1) -
        (-4 * (3 - 2 * Real.sqrt 2) * t) * (2 * (3 - 2 * Real.sqrt 2) * t)) /
        ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1) ^ 2) t :=
    hnum.div hden hden_ne
  rw [iteratedDeriv_two_eq_deriv_deriv, heq, hdiv.deriv]
  ring

/-- Sharp uniform bound `|s''(t)| ≤ 4 * (3 - 2 * √2)` on `[0, 1]` for
`cylindricalExplosionSol`. -/
theorem abs_iteratedDeriv_two_cylindricalExplosionSol_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDeriv 2 cylindricalExplosionSol t| ≤ 4 * (3 - 2 * Real.sqrt 2) := by
  have ha_pos := three_sub_two_sqrt_two_pos
  have ha_lt_one : 3 - 2 * Real.sqrt 2 < 1 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have htsq_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hprod_nonneg : 0 ≤ (3 - 2 * Real.sqrt 2) * t ^ 2 := mul_nonneg ha_pos.le (sq_nonneg t)
  have hprod_le : (3 - 2 * Real.sqrt 2) * t ^ 2 ≤ 1 := by nlinarith
  have hfac_abs : |(3 - 2 * Real.sqrt 2) * t ^ 2 - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hden_ge : (1 : ℝ) ≤ ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1) ^ 2 := by nlinarith
  rw [iteratedDeriv_two_cylindricalExplosionSol, abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < 4 * (3 - 2 * Real.sqrt 2)),
    abs_of_pos (by positivity : 0 < ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1) ^ 2)]
  calc
    4 * (3 - 2 * Real.sqrt 2) * |(3 - 2 * Real.sqrt 2) * t ^ 2 - 1| /
        ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1) ^ 2
      ≤ (4 * (3 - 2 * Real.sqrt 2) * 1) / 1 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hfac_abs (by positivity))
          zero_lt_one hden_ge
    _ = 4 * (3 - 2 * Real.sqrt 2) := by ring

/-- Uniform rational bound `|s''(t)| ≤ 1` on `[0, 1]` for `cylindricalExplosionSol`. -/
theorem abs_iteratedDeriv_two_cylindricalExplosionSol_le_one {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDeriv 2 cylindricalExplosionSol t| ≤ 1 := by
  have hsq : (11 / 4 : ℝ) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlt : 11 / 4 < 2 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  exact (abs_iteratedDeriv_two_cylindricalExplosionSol_le ht).trans (by linarith)

/-- Verification that `cylindricalExplosionSol` solves the cylindrical thermal-explosion
Poisson–Boltzmann singular BVP `IsRobinSingularBVPSol 1 (fun _ u ↦ exp u) 0 0 1 0`. -/
theorem isRobinSingularBVPSol_cylindricalExplosionSol :
    IsRobinSingularBVPSol 1 (fun _ u ↦ Real.exp u) 0 0 1 0 cylindricalExplosionSol := by
  have hd0 : Differentiable ℝ cylindricalExplosionSol :=
    contDiff_cylindricalExplosionSol.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv cylindricalExplosionSol) := by
    simpa only [iteratedDeriv_one] using
      contDiff_cylindricalExplosionSol.differentiable_iteratedDeriv' 1
  rw [IsRobinSingularBVPSol_iff]
  refine ⟨contDiff_cylindricalExplosionSol.continuous.continuousOn, hd0 0,
    fun t _ ↦ ⟨hd0 t, hd1 t⟩, ?_, deriv_cylindricalExplosionSol_zero, ?_⟩
  · intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have hden_pos : 0 < (3 - 2 * Real.sqrt 2) * t ^ 2 + 1 := cylindricalExplosionDen_pos t
    have hden_ne : (3 - 2 * Real.sqrt 2) * t ^ 2 + 1 ≠ 0 := ne_of_gt hden_pos
    have hquot_pos : 0 < (4 - 2 * Real.sqrt 2) / ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1) :=
      div_pos four_sub_two_sqrt_two_pos hden_pos
    have hexp : Real.exp (cylindricalExplosionSol t) =
        ((4 - 2 * Real.sqrt 2) / ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1)) ^ 2 := by
      rw [cylindricalExplosionSol_apply]
      have h2 : (2 : ℝ) * Real.log ((4 - 2 * Real.sqrt 2) / ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1)) =
          ((2 : ℕ) : ℝ) *
            Real.log ((4 - 2 * Real.sqrt 2) / ((3 - 2 * Real.sqrt 2) * t ^ 2 + 1)) := by norm_num
      rw [h2, Real.exp_nat_mul, Real.exp_log hquot_pos]
    rw [singularBVPOp_apply, iteratedDeriv_two_cylindricalExplosionSol,
      deriv_cylindricalExplosionSol, hexp]
    field_simp [ht0, hden_ne]
    linear_combination four_sub_two_sqrt_two_sq
  · rw [cylindricalExplosionSol_one]; ring

/-- Concrete instantiation of `quasilinearization_robin` on `cylindricalExplosionSol`. -/
theorem quasilinearization_cylindricalExplosionSol :
    IsRobinQuasilinearSeq 1 (fun _ u ↦ Real.exp u) 0 0 1 0 (fun _ ↦ cylindricalExplosionSol) ∧
      (∀ c : ℝ, ContinuousOn
        (fun t ↦ quasilinearRHS (fun _ u ↦ Real.exp u) (fun _ ↦ c) (fun _ ↦ c) t)
        (Set.Icc 0 1)) ∧
      (∀ sSeq : ℕ → ℝ → ℝ,
        IsRobinQuasilinearSeq 1 (fun _ u ↦ Real.exp u) 0 0 1 0 sSeq → ∀ r : ℕ,
          (deriv (fun τ ↦ cylindricalExplosionSol τ - sSeq (r + 1) τ) 0 = 0 ∧
            1 * (cylindricalExplosionSol 1 - sSeq (r + 1) 1) +
              0 * deriv (fun τ ↦ cylindricalExplosionSol τ - sSeq (r + 1) τ) 1 = 0) ∧
          (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ ξ ∈ Set.uIcc (sSeq r t) (sSeq (r + 1) t),
            singularBVPOp 1 (fun _ u ↦ Real.exp u) (sSeq (r + 1)) t =
              (1 / 2) * (sSeq (r + 1) t - sSeq r t) ^ 2 *
                iteratedDeriv 2 (fun u : ℝ ↦ Real.exp u) ξ) ∧
          (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ η ∈ Set.uIcc (sSeq r t) (cylindricalExplosionSol t),
            (iteratedDeriv 2 cylindricalExplosionSol t - iteratedDeriv 2 (sSeq (r + 1)) t) +
              ((1 : ℝ) / t) * deriv (fun τ ↦ cylindricalExplosionSol τ - sSeq (r + 1) τ) t +
              deriv (fun u : ℝ ↦ Real.exp u) (sSeq r t) *
                (cylindricalExplosionSol t - sSeq (r + 1) t) =
                -(1 / 2) * (cylindricalExplosionSol t - sSeq r t) ^ 2 *
                  iteratedDeriv 2 (fun u : ℝ ↦ Real.exp u) η) ∧
          (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ η ∈ Set.uIcc (sSeq r t) (cylindricalExplosionSol t),
            iteratedDeriv 2 (fun τ ↦ cylindricalExplosionSol τ - sSeq (r + 1) τ) t +
              ((1 : ℝ) / t) * deriv (fun τ ↦ cylindricalExplosionSol τ - sSeq (r + 1) τ) t +
              deriv (fun u : ℝ ↦ Real.exp u) (sSeq r t) *
                (cylindricalExplosionSol t - sSeq (r + 1) t) =
                -(1 / 2) * (cylindricalExplosionSol t - sSeq r t) ^ 2 *
                  iteratedDeriv 2 (fun u : ℝ ↦ Real.exp u) η)) :=
  quasilinearization_robin
    (fun _ ↦ continuousOn_const)
    (fun _ _ ↦ Real.contDiff_exp)
    isRobinSingularBVPSol_cylindricalExplosionSol

/-! ### Shallow-Membrane-Cap Nonlinear Singular BVP -/

/-- Shallow-membrane-cap stress nonlinearity `g(t, u) = 1 / (8 * u ^ 2) - 1 / 2`. -/
@[expose] noncomputable def shallowMembraneNonlinearity : ℝ → ℝ → ℝ :=
  fun _ u ↦ 1 / (8 * u ^ 2) - 1 / 2

/-- Function-level unfolding equation for `shallowMembraneNonlinearity`. -/
theorem shallowMembraneNonlinearity_def :
    shallowMembraneNonlinearity = fun _ u ↦ 1 / (8 * u ^ 2) - 1 / 2 := rfl

/-- Pointwise evaluation of `shallowMembraneNonlinearity`. -/
@[simp, grind =]
theorem shallowMembraneNonlinearity_apply (t u : ℝ) :
    shallowMembraneNonlinearity t u = 1 / (8 * u ^ 2) - 1 / 2 := rfl

/-- Classical positive-stress solution predicate for the shallow-membrane-cap nonlinear singular
BVP `s''(t) + (3 / t) * s'(t) + 1 / (8 * s(t) ^ 2) - 1 / 2 = 0` on `(0, 1]` with `s'(0) = 0` and
`s(1) = 1`, requiring strict positivity `0 < s(t)` throughout `[0, 1]`. -/
@[expose] def IsShallowMembraneBVPSol (s : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < s t) ∧
    IsRobinSingularBVPSol 3 shallowMembraneNonlinearity 0 1 1 0 s

/-- Unfolding equation for `IsShallowMembraneBVPSol`. -/
theorem IsShallowMembraneBVPSol_def (s : ℝ → ℝ) :
    IsShallowMembraneBVPSol s =
      ((∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < s t) ∧
        IsRobinSingularBVPSol 3 shallowMembraneNonlinearity 0 1 1 0 s) := rfl

/-- Logical characterization of `IsShallowMembraneBVPSol`. -/
@[simp, grind =]
theorem IsShallowMembraneBVPSol_iff (s : ℝ → ℝ) :
    IsShallowMembraneBVPSol s ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < s t) ∧
        IsRobinSingularBVPSol 3 shallowMembraneNonlinearity 0 1 1 0 s := Iff.rfl

/-- State derivative of `shallowMembraneNonlinearity` away from `u = 0`. -/
theorem deriv_shallowMembraneNonlinearity (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    deriv (shallowMembraneNonlinearity t) u = -1 / (4 * u ^ 3) := by
  have hden : HasDerivAt (fun x : ℝ ↦ 8 * x ^ 2) (16 * u) u := by
    simpa using ((hasDerivAt_pow 2 u).const_mul (8 : ℝ)).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun x : ℝ ↦ 1 / (8 * x ^ 2) - 1 / 2)
      ((0 * (8 * u ^ 2) - 1 * (16 * u)) / (8 * u ^ 2) ^ 2 - 0) u :=
    ((hasDerivAt_const u (1 : ℝ)).div hden (by positivity)).sub (hasDerivAt_const u (1 / 2))
  rw [shallowMembraneNonlinearity_def]
  refine (hdiv.congr_deriv ?_).deriv
  field_simp [hu]
  ring

/-- Explicit quasilinearized right-hand side for the shallow-membrane-cap nonlinearity at any
positive previous iterate `sPrev t > 0`. -/
theorem quasilinearRHS_shallowMembrane {sPrev sNext : ℝ → ℝ} {t : ℝ} (hs : 0 < sPrev t) :
    quasilinearRHS shallowMembraneNonlinearity sPrev sNext t =
      1 / 2 - 3 / (8 * sPrev t ^ 2) + sNext t / (4 * sPrev t ^ 3) := by
  have hs0 : sPrev t ≠ 0 := ne_of_gt hs
  rw [quasilinearRHS_apply, shallowMembraneNonlinearity_apply,
    deriv_shallowMembraneNonlinearity t hs0]
  field_simp [hs0]
  ring

private theorem lt_of_hasDerivAt_neg_Ioo {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x ∧ f' x < 0) :
    f b < f a := by
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ :=
    exists_hasDerivAt_eq_slope f f' hab hcont fun x hx ↦ (hderiv x hx).1
  have hneg : (f b - f a) / (b - a) < 0 := hξ_slope ▸ (hderiv ξ hξ_mem).2
  rw [div_lt_iff₀ (sub_pos.mpr hab)] at hneg
  linarith

private theorem not_deriv_ge_div_cube {f : ℝ → ℝ} {t₀ c L : ℝ} (ht₀ : 0 < t₀) (hc : 0 < c)
    (hf_diff : ∀ x ∈ Set.Ioc (0 : ℝ) t₀, DifferentiableAt ℝ f x)
    (hf_bd : ∀ x ∈ Set.Ioo (0 : ℝ) t₀, L ≤ f x)
    (hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) t₀, c / x ^ 3 ≤ deriv f x) : False := by
  let B : ℝ := |f t₀ - L| + c / (2 * t₀ ^ 2) + 1
  have hB_pos : 0 < B := by positivity
  let x : ℝ := min (t₀ / 2) (Real.sqrt (c / (4 * B)))
  have hx_pos : 0 < x := lt_min (by linarith) (Real.sqrt_pos.mpr (by positivity))
  have hx_lt : x < t₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx_le_sqrt : x ≤ Real.sqrt (c / (4 * B)) := min_le_right _ _
  let h : ℝ → ℝ := fun u ↦ f u + c / (2 * u ^ 2)
  have hh_cont : ContinuousOn h (Set.Icc x t₀) := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le hx_pos hu.1
    have hu_ioc : u ∈ Set.Ioc (0 : ℝ) t₀ := ⟨hu_pos, hu.2⟩
    exact ((hf_diff u hu_ioc).continuousAt.add (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_id.pow 2)) (by simp [hu_pos.ne']))).continuousWithinAt
  have hh_deriv : ∀ u ∈ Set.Ioo x t₀, HasDerivAt h (deriv f u - c / u ^ 3) u := fun u hu ↦ by
    have hu_pos : 0 < u := lt_trans hx_pos hu.1
    have hden : HasDerivAt (fun v : ℝ ↦ 2 * v ^ 2) (4 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).const_mul (2 : ℝ)).congr_deriv (by ring)
    have hquot : HasDerivAt (fun v : ℝ ↦ c / (2 * v ^ 2)) (-c / u ^ 3) u := by
      refine ((hasDerivAt_const u c).div hden (by positivity)).congr_deriv ?_
      field_simp [ne_of_gt hu_pos]; ring
    exact ((hf_diff u ⟨hu_pos, le_of_lt hu.2⟩).hasDerivAt.add hquot).congr_deriv (by ring)
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ :=
    exists_hasDerivAt_eq_slope h (fun u ↦ deriv f u - c / u ^ 3) hx_lt hh_cont hh_deriv
  have hslope_nonneg : 0 ≤ (h t₀ - h x) / (t₀ - x) :=
    hξ_slope ▸ sub_nonneg.mpr (hf_deriv ξ ⟨lt_trans hx_pos hξ_mem.1, hξ_mem.2⟩)
  have hdiff_nonneg : 0 ≤ h t₀ - h x := by
    have hmul := mul_nonneg hslope_nonneg (sub_pos.mpr hx_lt).le
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hx_lt.ne')] at hmul
  have hh_le : h x ≤ h t₀ := by linarith
  have hfx_bd : L ≤ f x := hf_bd x ⟨hx_pos, hx_lt⟩
  have hupper : c / (2 * x ^ 2) < B := by
    dsimp [h] at hh_le
    have hle1 : c / (2 * x ^ 2) ≤ f t₀ - L + c / (2 * t₀ ^ 2) := by linarith
    dsimp [B]
    linarith [le_abs_self (f t₀ - L)]
  have hx_sq : x ^ 2 ≤ c / (4 * B) := by
    have h1 : x ^ 2 ≤ (Real.sqrt (c / (4 * B))) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hmul_le : 2 * B * (2 * x ^ 2) ≤ c := by
    have h1 : 4 * B * x ^ 2 ≤ 4 * B * (c / (4 * B)) :=
      mul_le_mul_of_nonneg_left hx_sq (by positivity)
    have h2 : 4 * B * (c / (4 * B)) = c := by field_simp [ne_of_gt hB_pos]
    linarith
  have hlower : 2 * B ≤ c / (2 * x ^ 2) :=
    (le_div_iff₀ (by positivity : 0 < 2 * x ^ 2)).mpr hmul_le
  linarith

private theorem shallowMembrane_flux_hasDerivAt {s : ℝ → ℝ} (hs : IsShallowMembraneBVPSol s)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ t ^ 3 * deriv s t) (x ^ 3 * (1 / 2 - 1 / (8 * s x ^ 2))) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hmul : HasDerivAt (fun t : ℝ ↦ t ^ 3 * deriv s t)
      (3 * x ^ 2 * deriv s x + x ^ 3 * deriv (deriv s) x) x :=
    (hasDerivAt_pow 3 x).mul (hs.2.2.2.1 x hx).2.hasDerivAt
  have hode := hs.2.2.2.2.1 x hx
  rw [singularBVPOp_apply, iteratedDeriv_two_eq_deriv_deriv, shallowMembraneNonlinearity_apply]
    at hode
  have hode' : deriv (deriv s) x = -((3 / x) * deriv s x + (1 / (8 * s x ^ 2) - 1 / 2)) := by
    linarith
  refine hmul.congr_deriv ?_
  rw [hode']
  field_simp [hx0]
  ring

private theorem shallowMembrane_extremum_absurd {f F' : ℝ → ℝ} {t₀ δ L : ℝ}
    (ht₀ : t₀ ∈ Set.Ico (0 : ℝ) 1) (hδ_pos : 0 < δ) (hδ_le : t₀ + δ ≤ 1)
    (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf_diff : ∀ x ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x)
    (hf_min : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t₀ ≤ f t)
    (hf_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, L ≤ f x)
    (hF_deriv : ∀ x ∈ Set.Ioc t₀ (t₀ + δ),
      HasDerivAt (fun t ↦ t ^ 3 * deriv f t) (F' x) x ∧ F' x < 0) : False := by
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · rw [zero_add] at hδ_le hF_deriv
    have hF_cont : ∀ u v, 0 < u → v ≤ δ →
        ContinuousOn (fun t ↦ t ^ 3 * deriv f t) (Set.Icc u v) := fun u _ hu hv x hx ↦
      (hF_deriv x ⟨lt_of_lt_of_le hu hx.1, hx.2.trans hv⟩).1.continuousAt.continuousWithinAt
    have hflux_anti : ∀ u v, 0 < u → u < v → v ≤ δ →
        v ^ 3 * deriv f v < u ^ 3 * deriv f u := fun u v hu huv hv ↦
      lt_of_hasDerivAt_neg_Ioo huv (hF_cont u v hu hv) fun x hx ↦
        hF_deriv x ⟨lt_trans hu hx.1, hx.2.le.trans hv⟩
    by_cases hneg : ∀ x ∈ Set.Ioc (0 : ℝ) δ, x ^ 3 * deriv f x < 0
    · have hf_lt : f δ < f 0 := lt_of_hasDerivAt_neg_Ioo hδ_pos
        (hf_cont.mono fun x hx ↦ ⟨hx.1, hx.2.trans hδ_le⟩) fun x hx ↦
          ⟨(hf_diff x ⟨hx.1, hx.2.le.trans hδ_le⟩).1.hasDerivAt,
            by nlinarith [pow_pos hx.1 3, hneg x ⟨hx.1, hx.2.le⟩]⟩
      linarith [hf_min δ ⟨hδ_pos.le, hδ_le⟩]
    · push Not at hneg
      obtain ⟨t₁, ht₁_mem, ht₁_nonneg⟩ := hneg
      let t₂ : ℝ := t₁ / 2
      have ht₂_pos : 0 < t₂ := by dsimp [t₂]; linarith [ht₁_mem.1]
      have ht₂_lt1 : t₂ < t₁ := by dsimp [t₂]; linarith [ht₁_mem.1]
      have ht₂_leδ : t₂ ≤ δ := ht₂_lt1.le.trans ht₁_mem.2
      have ht₂_le1 : t₂ ≤ 1 := ht₂_leδ.trans hδ_le
      let c : ℝ := t₂ ^ 3 * deriv f t₂
      have hc_pos : 0 < c :=
        lt_of_le_of_lt ht₁_nonneg (hflux_anti t₂ t₁ ht₂_pos ht₂_lt1 ht₁_mem.2)
      refine not_deriv_ge_div_cube (L := L) ht₂_pos hc_pos
        (fun x hx ↦ (hf_diff x ⟨hx.1, hx.2.trans ht₂_le1⟩).1)
        (fun x hx ↦ hf_bd x ⟨hx.1.le, hx.2.le.trans ht₂_le1⟩) fun x hx ↦ ?_
      have hF_ge : c ≤ x ^ 3 * deriv f x := (hflux_anti x t₂ hx.1 hx.2 ht₂_leδ).le
      exact (div_le_iff₀ (pow_pos hx.1 3)).mpr (by linarith)
  · have hmin_loc : IsLocalMin f t₀ :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht₀_pos ht₀.2) fun y hy ↦
        hf_min y (Set.Ioo_subset_Icc_self hy)
    have hderiv0 : deriv f t₀ = 0 := hmin_loc.deriv_eq_zero
    have hF_neg : ∀ x ∈ Set.Ioo t₀ (t₀ + δ), x ^ 3 * deriv f x < 0 := fun x hx ↦ by
      have hF_cont : ContinuousOn (fun t ↦ t ^ 3 * deriv f t) (Set.Icc t₀ x) := fun u hu ↦ by
        rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
        · exact ((continuousAt_id.pow 3).mul
            (hf_diff t₀ ⟨ht₀_pos, ht₀.2.le⟩).2.continuousAt).continuousWithinAt
        · exact (hF_deriv u ⟨hu_gt, hu.2.trans hx.2.le⟩).1.continuousAt.continuousWithinAt
      have hlt_x := lt_of_hasDerivAt_neg_Ioo hx.1 hF_cont fun u hu ↦
        hF_deriv u ⟨hu.1, hu.2.le.trans hx.2.le⟩
      simpa [hderiv0] using hlt_x
    have hf_lt : f (t₀ + δ) < f t₀ := lt_of_hasDerivAt_neg_Ioo (by linarith : t₀ < t₀ + δ)
      (hf_cont.mono fun x hx ↦ ⟨ht₀.1.trans hx.1, hx.2.trans hδ_le⟩) fun x hx ↦
        ⟨(hf_diff x ⟨lt_trans ht₀_pos hx.1, hx.2.le.trans hδ_le⟩).1.hasDerivAt,
          by nlinarith [pow_pos (lt_trans ht₀_pos hx.1) 3, hF_neg x hx]⟩
    linarith [hf_min (t₀ + δ) ⟨by linarith [ht₀.1], hδ_le⟩]

private theorem shallowMembrane_sub_nbhd {s : ℝ → ℝ} (hs : IsShallowMembraneBVPSol s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ico (0 : ℝ) 1) {P : ℝ → Prop}
    (hopen : IsOpen {y : ℝ | P y}) (hPt₀ : P (s t₀)) :
    ∃ δ > 0, t₀ + δ ≤ 1 ∧ ∀ x ∈ Set.Icc t₀ (t₀ + δ), P (s x) := by
  have hev : ∀ᶠ x in 𝓝[Set.Icc (0 : ℝ) 1] t₀, P (s x) :=
    (hs.2.1 t₀ (Set.Ico_subset_Icc_self ht₀)) (hopen.mem_nhds hPt₀)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨min (r / 2) (1 - t₀), lt_min (by linarith) (by linarith [ht₀.2]),
    by linarith [min_le_right (r / 2) (1 - t₀)], fun x hx ↦ ?_⟩
  have hx_dist : dist x t₀ < r := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [min_le_left (r / 2) (1 - t₀), hx.2]
  exact hr ⟨hx_dist, ht₀.1.trans hx.1, hx.2.trans (by linarith [min_le_right (r / 2) (1 - t₀)])⟩

/-- Sharp a priori maximum and minimum principle for the shallow membrane cap: every classical
positive solution `s` of the shallow-membrane singular BVP satisfies `1 / 2 ≤ s(t) ≤ 1` for all
`t ∈ [0, 1]`. -/
theorem shallowMembraneBVPSol_mem_Icc {s : ℝ → ℝ} (hs : IsShallowMembraneBVPSol s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ s t ∧ s t ≤ 1 := by
  have hs1 : s 1 = 1 := by linarith [hs.2.2.2.2.2]
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  constructor
  · obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn hne hs.2.1
    have hmin : ∀ τ ∈ Set.Icc (0 : ℝ) 1, s t₀ ≤ s τ := isMinOn_iff.mp ht₀_min
    suffices hge : 1 / 2 ≤ s t₀ from hge.trans (hmin t ht)
    by_contra hlt
    push Not at hlt
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_mem.2 (fun h ↦ by subst h; linarith)
    obtain ⟨δ, hδ_pos, hδ_le, hsub⟩ :=
      shallowMembrane_sub_nbhd hs ⟨ht₀_mem.1, ht₀_lt1⟩ isOpen_Iio hlt
    refine shallowMembrane_extremum_absurd
      (F' := fun x ↦ x ^ 3 * (1 / 2 - 1 / (8 * s x ^ 2)))
      ⟨ht₀_mem.1, ht₀_lt1⟩ hδ_pos hδ_le hs.2.1
      hs.2.2.2.1 hmin (fun x hx ↦ (hs.1 x hx).le) fun x hx ↦ ?_
    have hx_ioc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt ht₀_mem.1 hx.1, hx.2.trans hδ_le⟩
    have hsx_pos : 0 < s x := hs.1 x (Set.Ioc_subset_Icc_self hx_ioc)
    have hsx_lt : s x < 1 / 2 := hsub x ⟨hx.1.le, hx.2⟩
    have hsq_lt : 8 * s x ^ 2 < 2 := by nlinarith
    have hinv_gt : 1 / 2 < 1 / (8 * s x ^ 2) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨shallowMembrane_flux_hasDerivAt hs hx_ioc,
      mul_neg_of_pos_of_neg (pow_pos hx_ioc.1 3) (by linarith)⟩
  · obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn hne hs.2.1
    have hmax : ∀ τ ∈ Set.Icc (0 : ℝ) 1, s τ ≤ s t₁ := isMaxOn_iff.mp ht₁_max
    suffices hle : s t₁ ≤ 1 from (hmax t ht).trans hle
    by_contra hgt
    push Not at hgt
    have ht₁_lt1 : t₁ < 1 := lt_of_le_of_ne ht₁_mem.2 (fun h ↦ by subst h; linarith)
    obtain ⟨δ, hδ_pos, hδ_le, hsub⟩ :=
      shallowMembrane_sub_nbhd hs ⟨ht₁_mem.1, ht₁_lt1⟩ isOpen_Ioi (by linarith : (1 / 2 : ℝ) < s t₁)
    have hd_neg_eq : deriv (fun y ↦ -s y) = fun y ↦ -deriv s y := funext fun _ ↦ deriv.fun_neg
    refine shallowMembrane_extremum_absurd (f := fun y ↦ -s y)
      (F' := fun x ↦ -(x ^ 3 * (1 / 2 - 1 / (8 * s x ^ 2)))) (L := -s t₁)
      ⟨ht₁_mem.1, ht₁_lt1⟩ hδ_pos hδ_le hs.2.1.neg
      (fun x hx ↦ ⟨(hs.2.2.2.1 x hx).1.neg, by rw [hd_neg_eq]; exact (hs.2.2.2.1 x hx).2.neg⟩)
      (fun τ hτ ↦ by linarith [hmax τ hτ]) (fun x hx ↦ by linarith [hmax x hx]) fun x hx ↦ ?_
    have hx_ioc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt ht₁_mem.1 hx.1, hx.2.trans hδ_le⟩
    have hsx_gt : 1 / 2 < s x := hsub x ⟨hx.1.le, hx.2⟩
    have hsq_gt : 2 < 8 * s x ^ 2 := by nlinarith
    have hinv_lt : 1 / (8 * s x ^ 2) < 1 / 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hrew : (fun t ↦ t ^ 3 * deriv (fun y ↦ -s y) t) = fun t ↦ -(t ^ 3 * deriv s t) := by
      ext y; rw [hd_neg_eq]; ring
    rw [hrew]
    exact ⟨(shallowMembrane_flux_hasDerivAt hs hx_ioc).neg,
      neg_lt_zero.mpr (mul_pos (pow_pos hx_ioc.1 3) (by linarith))⟩

/-! ### Third-Order Nonlinear Emden–Fowler Equation of the First Kind -/

/-- Third-order Emden–Fowler differential residual operator of the first kind:
`s'''(t) + (6 / t) s''(t) + (6 / t ^ 2) s'(t) - 6 (10 + 2 t ^ 3 + t ^ 6) exp (-3 s(t))`. -/
@[expose] noncomputable def efteFirstKindOp (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 3 s t + (6 / t) * iteratedDeriv 2 s t + (6 / t ^ 2) * deriv s t -
    6 * (10 + 2 * t ^ 3 + t ^ 6) * Real.exp (-3 * s t)

/-- Function-level unfolding equation for `efteFirstKindOp`. -/
theorem efteFirstKindOp_def (s : ℝ → ℝ) :
    efteFirstKindOp s = fun t ↦
      iteratedDeriv 3 s t + (6 / t) * iteratedDeriv 2 s t + (6 / t ^ 2) * deriv s t -
        6 * (10 + 2 * t ^ 3 + t ^ 6) * Real.exp (-3 * s t) := rfl

/-- Pointwise evaluation of `efteFirstKindOp`. -/
@[simp, grind =]
theorem efteFirstKindOp_apply (s : ℝ → ℝ) (t : ℝ) :
    efteFirstKindOp s t =
      iteratedDeriv 3 s t + (6 / t) * iteratedDeriv 2 s t + (6 / t ^ 2) * deriv s t -
        6 * (10 + 2 * t ^ 3 + t ^ 6) * Real.exp (-3 * s t) := rfl

/-- Classical solution predicate for the third-order nonlinear Emden–Fowler equation of the first
kind on `[0, 1]` subject to `s(0) = 0`, `s'(0) = 0`, and `s''(0) = 0`. -/
@[expose] def IsEFTEFirstKindSol (s : ℝ → ℝ) : Prop :=
  ContinuousOn s (Set.Icc 0 1) ∧
    (DifferentiableAt ℝ s 0 ∧ DifferentiableAt ℝ (deriv s) 0) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1,
      DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t ∧
        DifferentiableAt ℝ (iteratedDeriv 2 s) t) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, efteFirstKindOp s t = 0) ∧
    s 0 = 0 ∧ deriv s 0 = 0 ∧ iteratedDeriv 2 s 0 = 0

/-- Unfolding equation for `IsEFTEFirstKindSol`. -/
theorem IsEFTEFirstKindSol_def (s : ℝ → ℝ) :
    IsEFTEFirstKindSol s =
      (ContinuousOn s (Set.Icc 0 1) ∧
        (DifferentiableAt ℝ s 0 ∧ DifferentiableAt ℝ (deriv s) 0) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t ∧
            DifferentiableAt ℝ (iteratedDeriv 2 s) t) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, efteFirstKindOp s t = 0) ∧
        s 0 = 0 ∧ deriv s 0 = 0 ∧ iteratedDeriv 2 s 0 = 0) := rfl

/-- Logical characterization of `IsEFTEFirstKindSol`. -/
@[simp, grind =]
theorem IsEFTEFirstKindSol_iff (s : ℝ → ℝ) :
    IsEFTEFirstKindSol s ↔
      ContinuousOn s (Set.Icc 0 1) ∧
        (DifferentiableAt ℝ s 0 ∧ DifferentiableAt ℝ (deriv s) 0) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t ∧
            DifferentiableAt ℝ (iteratedDeriv 2 s) t) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, efteFirstKindOp s t = 0) ∧
        s 0 = 0 ∧ deriv s 0 = 0 ∧ iteratedDeriv 2 s 0 = 0 := Iff.rfl

/-- Exact logarithmic profile `s(t) = log (1 + t ^ 3)` of the third-order nonlinear Emden–Fowler
equation of the first kind. -/
@[expose] noncomputable def efteFirstKindSol (t : ℝ) : ℝ :=
  Real.log (1 + t ^ 3)

/-- Function-level unfolding equation for `efteFirstKindSol`. -/
theorem efteFirstKindSol_def :
    efteFirstKindSol = fun t ↦ Real.log (1 + t ^ 3) := rfl

/-- Pointwise evaluation of `efteFirstKindSol`. -/
@[simp, grind =]
theorem efteFirstKindSol_apply (t : ℝ) :
    efteFirstKindSol t = Real.log (1 + t ^ 3) := rfl

/-- Initial value `efteFirstKindSol 0 = 0`. -/
theorem efteFirstKindSol_zero : efteFirstKindSol 0 = 0 := by
  rw [efteFirstKindSol_apply]; norm_num

private theorem one_add_cube_pos {t : ℝ} (ht : t ∈ Set.Ioi (-1 : ℝ)) : 0 < 1 + t ^ 3 := by
  have hfac : 1 + t ^ 3 = (t + 1) * ((t - 1 / 2) ^ 2 + 3 / 4) := by ring
  rw [hfac]
  exact mul_pos (by linarith [Set.mem_Ioi.mp ht]) (by positivity)

/-- Infinite smoothness of `efteFirstKindSol` on `(-1, ∞)`. -/
theorem contDiffOn_efteFirstKindSol_Ioi :
    ContDiffOn ℝ ⊤ efteFirstKindSol (Set.Ioi (-1 : ℝ)) := by
  rw [efteFirstKindSol_def]
  exact (contDiffOn_const.add (contDiffOn_id.pow 3)).log
    fun t ht ↦ ne_of_gt (one_add_cube_pos ht)

/-- Third-order continuous differentiability of `efteFirstKindSol` on `[0, 1]`. -/
theorem contDiffOn_efteFirstKindSol_Icc :
    ContDiffOn ℝ 3 efteFirstKindSol (Set.Icc (0 : ℝ) 1) := by
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioi (-1 : ℝ) :=
    fun _ ht ↦ lt_of_lt_of_le (by norm_num) ht.1
  exact (contDiffOn_efteFirstKindSol_Ioi.mono hsub).of_le (by simp)

/-- Closed-form first derivative `deriv efteFirstKindSol t` on `(-1, ∞)`. -/
theorem deriv_efteFirstKindSol {t : ℝ} (ht : t ∈ Set.Ioi (-1 : ℝ)) :
    deriv efteFirstKindSol t = 3 * t ^ 2 / (1 + t ^ 3) := by
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 3) (3 * t ^ 2) t := by
    simpa using ((hasDerivAt_pow 3 t).const_add (1 : ℝ)).congr_deriv (by ring)
  rw [efteFirstKindSol_def]
  exact (hpoly.log (ne_of_gt (one_add_cube_pos ht))).deriv

private theorem hasDerivAt_deriv_efteFirstKindSol {t : ℝ} (ht : t ∈ Set.Ioi (-1 : ℝ)) :
    HasDerivAt (deriv efteFirstKindSol) ((6 * t - 3 * t ^ 4) / (1 + t ^ 3) ^ 2) t := by
  have hev : deriv efteFirstKindSol =ᶠ[𝓝 t] fun x : ℝ ↦ 3 * x ^ 2 / (1 + x ^ 3) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun _ hx ↦ deriv_efteFirstKindSol hx
  have hnum : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 3) (3 * t ^ 2) t := by
    simpa using ((hasDerivAt_pow 3 t).const_add (1 : ℝ)).congr_deriv (by ring)
  exact ((hnum.div hden (ne_of_gt (one_add_cube_pos ht))).congr_of_eventuallyEq hev).congr_deriv
    (by ring)

/-- Closed-form second derivative `iteratedDeriv 2 efteFirstKindSol t` on `(-1, ∞)`. -/
theorem iteratedDeriv_two_efteFirstKindSol {t : ℝ} (ht : t ∈ Set.Ioi (-1 : ℝ)) :
    iteratedDeriv 2 efteFirstKindSol t = (6 * t - 3 * t ^ 4) / (1 + t ^ 3) ^ 2 := by
  rw [iteratedDeriv_two_eq_deriv_deriv, (hasDerivAt_deriv_efteFirstKindSol ht).deriv]

private theorem hasDerivAt_iteratedDeriv_two_efteFirstKindSol {t : ℝ}
    (ht : t ∈ Set.Ioi (-1 : ℝ)) :
    HasDerivAt (iteratedDeriv 2 efteFirstKindSol)
      (6 * (1 - 7 * t ^ 3 + t ^ 6) / (1 + t ^ 3) ^ 3) t := by
  have hne : 1 + t ^ 3 ≠ 0 := ne_of_gt (one_add_cube_pos ht)
  have hev : iteratedDeriv 2 efteFirstKindSol =ᶠ[𝓝 t]
      fun x : ℝ ↦ (6 * x - 3 * x ^ 4) / (1 + x ^ 3) ^ 2 :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun _ hx ↦
      iteratedDeriv_two_efteFirstKindSol hx
  have hnum : HasDerivAt (fun x : ℝ ↦ 6 * x - 3 * x ^ 4) (6 - 12 * t ^ 3) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 6 * x) 6 t := by
      simpa using (hasDerivAt_id t).const_mul (6 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 4) (12 * t ^ 3) t := by
      simpa using ((hasDerivAt_pow 4 t).const_mul (3 : ℝ)).congr_deriv (by ring)
    exact h1.sub h2
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 3) (3 * t ^ 2) t := by
    simpa using ((hasDerivAt_pow 3 t).const_add (1 : ℝ)).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 3) ^ 2) (2 * (1 + t ^ 3) * (3 * t ^ 2)) t := by
    have hcomp := (hasDerivAt_pow 2 (1 + t ^ 3)).comp t hbase
    change HasDerivAt (fun x : ℝ ↦ (1 + x ^ 3) ^ 2) _ t at hcomp
    exact hcomp.congr_deriv (by ring)
  refine ((hnum.div hden (pow_ne_zero 2 hne)).congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hne]; ring

/-- Closed-form third derivative `iteratedDeriv 3 efteFirstKindSol t` on `(-1, ∞)`. -/
theorem iteratedDeriv_three_efteFirstKindSol {t : ℝ} (ht : t ∈ Set.Ioi (-1 : ℝ)) :
    iteratedDeriv 3 efteFirstKindSol t = 6 * (1 - 7 * t ^ 3 + t ^ 6) / (1 + t ^ 3) ^ 3 := by
  rw [iteratedDeriv_three_eq_deriv_iteratedDeriv_two,
    (hasDerivAt_iteratedDeriv_two_efteFirstKindSol ht).deriv]

/-- Verification that `efteFirstKindSol` solves the third-order nonlinear Emden–Fowler equation of
the first kind on `[0, 1]`. -/
theorem isEFTEFirstKindSol_efteFirstKindSol : IsEFTEFirstKindSol efteFirstKindSol := by
  have h0_ioi : (0 : ℝ) ∈ Set.Ioi (-1 : ℝ) := by norm_num
  have hdiff_s : ∀ {t : ℝ}, t ∈ Set.Ioi (-1 : ℝ) → DifferentiableAt ℝ efteFirstKindSol t := by
    intro t ht
    exact ((contDiffOn_efteFirstKindSol_Ioi t ht).differentiableWithinAt (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds ht)
  rw [IsEFTEFirstKindSol_iff]
  refine ⟨contDiffOn_efteFirstKindSol_Icc.continuousOn,
    ⟨hdiff_s h0_ioi, (hasDerivAt_deriv_efteFirstKindSol h0_ioi).differentiableAt⟩, ?_, ?_,
    efteFirstKindSol_zero, ?_, ?_⟩
  · intro t ht
    have ht_ioi : t ∈ Set.Ioi (-1 : ℝ) := lt_trans (by norm_num) ht.1
    exact ⟨hdiff_s ht_ioi, (hasDerivAt_deriv_efteFirstKindSol ht_ioi).differentiableAt,
      (hasDerivAt_iteratedDeriv_two_efteFirstKindSol ht_ioi).differentiableAt⟩
  · intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht_ioi : t ∈ Set.Ioi (-1 : ℝ) := lt_trans (by norm_num) ht.1
    have hpos : 0 < 1 + t ^ 3 := one_add_cube_pos ht_ioi
    have hne : 1 + t ^ 3 ≠ 0 := ne_of_gt hpos
    have hexp : Real.exp (-3 * efteFirstKindSol t) = 1 / (1 + t ^ 3) ^ 3 := by
      rw [efteFirstKindSol_apply]
      have hneg : -3 * Real.log (1 + t ^ 3) = -(((3 : ℕ) : ℝ) * Real.log (1 + t ^ 3)) := by
        ring
      rw [hneg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos, one_div]
    rw [efteFirstKindOp_apply, iteratedDeriv_three_efteFirstKindSol ht_ioi,
      iteratedDeriv_two_efteFirstKindSol ht_ioi, deriv_efteFirstKindSol ht_ioi, hexp]
    field_simp [ht0, hne]; ring
  · rw [deriv_efteFirstKindSol h0_ioi]; norm_num
  · rw [iteratedDeriv_two_efteFirstKindSol h0_ioi]; norm_num

/-! ### Third-Order Nonlinear Emden–Fowler Equation of the Second Kind -/

/-- Third-order Emden–Fowler differential residual operator of the second kind:
`s'''(t) - (2 / t) s''(t) - (s(t)^2 + s(t) - t^6 e^(2t) + 7 t^2 e^t + 6 t e^t - 6 e^t)`. -/
@[expose] noncomputable def efteSecondKindOp (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 3 s t - (2 / t) * iteratedDeriv 2 s t -
    ((s t) ^ 2 + s t - t ^ 6 * Real.exp (2 * t) + 7 * t ^ 2 * Real.exp t +
      6 * t * Real.exp t - 6 * Real.exp t)

/-- Function-level unfolding equation for `efteSecondKindOp`. -/
theorem efteSecondKindOp_def (s : ℝ → ℝ) :
    efteSecondKindOp s = fun t ↦
      iteratedDeriv 3 s t - (2 / t) * iteratedDeriv 2 s t -
        ((s t) ^ 2 + s t - t ^ 6 * Real.exp (2 * t) + 7 * t ^ 2 * Real.exp t +
          6 * t * Real.exp t - 6 * Real.exp t) := rfl

/-- Pointwise evaluation of `efteSecondKindOp`. -/
@[simp, grind =]
theorem efteSecondKindOp_apply (s : ℝ → ℝ) (t : ℝ) :
    efteSecondKindOp s t =
      iteratedDeriv 3 s t - (2 / t) * iteratedDeriv 2 s t -
        ((s t) ^ 2 + s t - t ^ 6 * Real.exp (2 * t) + 7 * t ^ 2 * Real.exp t +
          6 * t * Real.exp t - 6 * Real.exp t) := rfl

/-- Classical solution predicate for the third-order nonlinear Emden–Fowler equation of the second
kind on `[0, 1]` subject to `s(0) = 0`, `s'(0) = 0`, and `s(1) = e`. -/
@[expose] def IsEFTESecondKindSol (s : ℝ → ℝ) : Prop :=
  ContinuousOn s (Set.Icc 0 1) ∧
    DifferentiableAt ℝ s 0 ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1,
      DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t ∧
        DifferentiableAt ℝ (iteratedDeriv 2 s) t) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, efteSecondKindOp s t = 0) ∧
    s 0 = 0 ∧ deriv s 0 = 0 ∧ s 1 = Real.exp 1

/-- Unfolding equation for `IsEFTESecondKindSol`. -/
theorem IsEFTESecondKindSol_def (s : ℝ → ℝ) :
    IsEFTESecondKindSol s =
      (ContinuousOn s (Set.Icc 0 1) ∧
        DifferentiableAt ℝ s 0 ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t ∧
            DifferentiableAt ℝ (iteratedDeriv 2 s) t) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, efteSecondKindOp s t = 0) ∧
        s 0 = 0 ∧ deriv s 0 = 0 ∧ s 1 = Real.exp 1) := rfl

/-- Logical characterization of `IsEFTESecondKindSol`. -/
@[simp, grind =]
theorem IsEFTESecondKindSol_iff (s : ℝ → ℝ) :
    IsEFTESecondKindSol s ↔
      ContinuousOn s (Set.Icc 0 1) ∧
        DifferentiableAt ℝ s 0 ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1,
          DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t ∧
            DifferentiableAt ℝ (iteratedDeriv 2 s) t) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, efteSecondKindOp s t = 0) ∧
        s 0 = 0 ∧ deriv s 0 = 0 ∧ s 1 = Real.exp 1 := Iff.rfl

/-- Exact solution profile `s(t) = t ^ 3 * exp t` of the third-order nonlinear Emden–Fowler
equation of the second kind. -/
@[expose] noncomputable def efteSecondKindSol (t : ℝ) : ℝ :=
  t ^ 3 * Real.exp t

/-- Function-level unfolding equation for `efteSecondKindSol`. -/
theorem efteSecondKindSol_def :
    efteSecondKindSol = fun t ↦ t ^ 3 * Real.exp t := rfl

/-- Pointwise evaluation of `efteSecondKindSol`. -/
@[simp, grind =]
theorem efteSecondKindSol_apply (t : ℝ) :
    efteSecondKindSol t = t ^ 3 * Real.exp t := rfl

/-- Boundary value `efteSecondKindSol 0 = 0`. -/
theorem efteSecondKindSol_zero : efteSecondKindSol 0 = 0 := by
  rw [efteSecondKindSol_apply]; norm_num

/-- Boundary value `efteSecondKindSol 1 = exp 1`. -/
theorem efteSecondKindSol_one : efteSecondKindSol 1 = Real.exp 1 := by
  rw [efteSecondKindSol_apply]; norm_num

/-- Infinite smoothness of `efteSecondKindSol` on `ℝ`. -/
theorem contDiff_efteSecondKindSol : ContDiff ℝ ⊤ efteSecondKindSol := by
  rw [efteSecondKindSol_def]
  exact (contDiff_id.pow 3).mul Real.contDiff_exp

/-- Closed-form first derivative `deriv efteSecondKindSol t`. -/
theorem deriv_efteSecondKindSol (t : ℝ) :
    deriv efteSecondKindSol t = (t ^ 3 + 3 * t ^ 2) * Real.exp t := by
  have hmul : HasDerivAt (fun x : ℝ ↦ x ^ 3 * Real.exp x)
      (3 * t ^ 2 * Real.exp t + t ^ 3 * Real.exp t) t :=
    (hasDerivAt_pow 3 t).mul (Real.hasDerivAt_exp t)
  rw [efteSecondKindSol_def, hmul.deriv]
  ring

/-- Closed-form second derivative `iteratedDeriv 2 efteSecondKindSol t`. -/
theorem iteratedDeriv_two_efteSecondKindSol (t : ℝ) :
    iteratedDeriv 2 efteSecondKindSol t = (t ^ 3 + 6 * t ^ 2 + 6 * t) * Real.exp t := by
  have heq : deriv efteSecondKindSol = fun x : ℝ ↦ (x ^ 3 + 3 * x ^ 2) * Real.exp x :=
    funext deriv_efteSecondKindSol
  have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 3 + 3 * x ^ 2) (3 * t ^ 2 + 6 * t) t :=
    (hasDerivAt_pow 3 t).add (((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).congr_deriv (by ring))
  have hmul : HasDerivAt (fun x : ℝ ↦ (x ^ 3 + 3 * x ^ 2) * Real.exp x)
      ((3 * t ^ 2 + 6 * t) * Real.exp t + (t ^ 3 + 3 * t ^ 2) * Real.exp t) t :=
    hpoly.mul (Real.hasDerivAt_exp t)
  rw [iteratedDeriv_two_eq_deriv_deriv, heq, hmul.deriv]
  ring

/-- Closed-form third derivative `iteratedDeriv 3 efteSecondKindSol t`. -/
theorem iteratedDeriv_three_efteSecondKindSol (t : ℝ) :
    iteratedDeriv 3 efteSecondKindSol t = (t ^ 3 + 9 * t ^ 2 + 18 * t + 6) * Real.exp t := by
  have heq : iteratedDeriv 2 efteSecondKindSol =
      fun x : ℝ ↦ (x ^ 3 + 6 * x ^ 2 + 6 * x) * Real.exp x :=
    funext iteratedDeriv_two_efteSecondKindSol
  have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 3 + 6 * x ^ 2 + 6 * x)
      (3 * t ^ 2 + 12 * t + 6) t :=
    ((hasDerivAt_pow 3 t).add
      (((hasDerivAt_pow 2 t).const_mul (6 : ℝ)).congr_deriv (by ring))).add
      (by simpa using (hasDerivAt_id t).const_mul (6 : ℝ))
  have hmul : HasDerivAt (fun x : ℝ ↦ (x ^ 3 + 6 * x ^ 2 + 6 * x) * Real.exp x)
      ((3 * t ^ 2 + 12 * t + 6) * Real.exp t + (t ^ 3 + 6 * t ^ 2 + 6 * t) * Real.exp t) t :=
    hpoly.mul (Real.hasDerivAt_exp t)
  rw [iteratedDeriv_three_eq_deriv_iteratedDeriv_two, heq, hmul.deriv]
  ring

/-- Verification that `efteSecondKindSol` solves the third-order nonlinear Emden–Fowler equation of
the second kind on `[0, 1]`. -/
theorem isEFTESecondKindSol_efteSecondKindSol : IsEFTESecondKindSol efteSecondKindSol := by
  have hc3 : ContDiff ℝ 3 efteSecondKindSol := contDiff_efteSecondKindSol.of_le le_top
  have hd0 : Differentiable ℝ efteSecondKindSol := hc3.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv efteSecondKindSol) := by
    simpa only [iteratedDeriv_one] using (hc3.of_le (by norm_num)).differentiable_iteratedDeriv' 1
  have hd2 : Differentiable ℝ (iteratedDeriv 2 efteSecondKindSol) :=
    hc3.differentiable_iteratedDeriv' 2
  rw [IsEFTESecondKindSol_iff]
  refine ⟨contDiff_efteSecondKindSol.continuous.continuousOn, hd0 0,
    fun t _ ↦ ⟨hd0 t, hd1 t, hd2 t⟩, ?_, efteSecondKindSol_zero, ?_, efteSecondKindSol_one⟩
  · intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [efteSecondKindOp_apply, iteratedDeriv_three_efteSecondKindSol,
      iteratedDeriv_two_efteSecondKindSol, efteSecondKindSol_apply, hexp2]
    field_simp [ht0]; ring
  · rw [deriv_efteSecondKindSol]; norm_num

/-! ### Linear Singular-Perturbation Boundary-Layer BVP -/

/-- Linear singular-perturbation differential residual operator `-ε s''(t) + s(t) - t`. -/
@[expose] noncomputable def singularPerturbOp (ε : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  -ε * iteratedDeriv 2 s t + s t - t

/-- Function-level unfolding equation for `singularPerturbOp`. -/
theorem singularPerturbOp_def (ε : ℝ) (s : ℝ → ℝ) :
    singularPerturbOp ε s = fun t ↦ -ε * iteratedDeriv 2 s t + s t - t := rfl

/-- Pointwise evaluation of `singularPerturbOp`. -/
@[simp, grind =]
theorem singularPerturbOp_apply (ε : ℝ) (s : ℝ → ℝ) (t : ℝ) :
    singularPerturbOp ε s t = -ε * iteratedDeriv 2 s t + s t - t := rfl

/-- Classical solution predicate for the linear singular-perturbation boundary value problem
`-ε s''(t) + s(t) = t` on `[0, 1]` with `ε > 0`, `s(0) = 1`, and `s(1) = 1 + exp (-1 / √ε)`. -/
@[expose] def IsSingularPerturbBVPSol (ε : ℝ) (s : ℝ → ℝ) : Prop :=
  0 < ε ∧
    ContinuousOn s (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, singularPerturbOp ε s t = 0) ∧
    s 0 = 1 ∧ s 1 = 1 + Real.exp (-1 / Real.sqrt ε)

/-- Unfolding equation for `IsSingularPerturbBVPSol`. -/
theorem IsSingularPerturbBVPSol_def (ε : ℝ) (s : ℝ → ℝ) :
    IsSingularPerturbBVPSol ε s =
      (0 < ε ∧
        ContinuousOn s (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, singularPerturbOp ε s t = 0) ∧
        s 0 = 1 ∧ s 1 = 1 + Real.exp (-1 / Real.sqrt ε)) := rfl

/-- Logical characterization of `IsSingularPerturbBVPSol`. -/
@[simp, grind =]
theorem IsSingularPerturbBVPSol_iff (ε : ℝ) (s : ℝ → ℝ) :
    IsSingularPerturbBVPSol ε s ↔
      0 < ε ∧
        ContinuousOn s (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, singularPerturbOp ε s t = 0) ∧
        s 0 = 1 ∧ s 1 = 1 + Real.exp (-1 / Real.sqrt ε) := Iff.rfl

/-- Exact boundary-layer profile `s_ε(t) = t + exp (-t / √ε)` of the linear singular-perturbation
BVP. -/
@[expose] noncomputable def singularPerturbSol (ε t : ℝ) : ℝ :=
  t + Real.exp (-t / Real.sqrt ε)

/-- Function-level unfolding equation for `singularPerturbSol`. -/
theorem singularPerturbSol_def (ε : ℝ) :
    singularPerturbSol ε = fun t ↦ t + Real.exp (-t / Real.sqrt ε) := rfl

/-- Pointwise evaluation of `singularPerturbSol`. -/
@[simp, grind =]
theorem singularPerturbSol_apply (ε t : ℝ) :
    singularPerturbSol ε t = t + Real.exp (-t / Real.sqrt ε) := rfl

/-- Boundary value `singularPerturbSol ε 0 = 1` for every `ε : ℝ`. -/
theorem singularPerturbSol_zero (ε : ℝ) : singularPerturbSol ε 0 = 1 := by
  rw [singularPerturbSol_apply]; norm_num

/-- Boundary value `singularPerturbSol ε 1 = 1 + exp (-1 / √ε)` for every `ε : ℝ`. -/
@[simp]
theorem singularPerturbSol_one (ε : ℝ) :
    singularPerturbSol ε 1 = 1 + Real.exp (-1 / Real.sqrt ε) := by
  rw [singularPerturbSol_apply]

/-- Infinite smoothness of `singularPerturbSol ε` on `ℝ`. -/
theorem contDiff_singularPerturbSol (ε : ℝ) : ContDiff ℝ ⊤ (singularPerturbSol ε) := by
  rw [singularPerturbSol_def]
  exact contDiff_id.add (contDiff_id.neg.div_const (Real.sqrt ε)).exp

/-- Closed-form first derivative `deriv (singularPerturbSol ε) t` for every `ε t : ℝ`. -/
theorem deriv_singularPerturbSol (ε t : ℝ) :
    deriv (singularPerturbSol ε) t = 1 - Real.exp (-t / Real.sqrt ε) / Real.sqrt ε := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -x / Real.sqrt ε) (-1 / Real.sqrt ε) t := by
    simpa using ((hasDerivAt_id t).neg.div_const (Real.sqrt ε)).congr_deriv (by ring)
  have hsum : HasDerivAt (fun x : ℝ ↦ x + Real.exp (-x / Real.sqrt ε))
      (1 + Real.exp (-t / Real.sqrt ε) * (-1 / Real.sqrt ε)) t :=
    (hasDerivAt_id t).add hlin.exp
  rw [singularPerturbSol_def, hsum.deriv]
  ring

/-- Closed-form second derivative `iteratedDeriv 2 (singularPerturbSol ε) t` for `ε > 0`. -/
theorem iteratedDeriv_two_singularPerturbSol {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    iteratedDeriv 2 (singularPerturbSol ε) t = Real.exp (-t / Real.sqrt ε) / ε := by
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have heq : deriv (singularPerturbSol ε) =
      fun x : ℝ ↦ 1 - Real.exp (-x / Real.sqrt ε) / Real.sqrt ε :=
    funext (deriv_singularPerturbSol ε)
  have hlin : HasDerivAt (fun x : ℝ ↦ -x / Real.sqrt ε) (-1 / Real.sqrt ε) t := by
    simpa using ((hasDerivAt_id t).neg.div_const (Real.sqrt ε)).congr_deriv (by ring)
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x / Real.sqrt ε) / Real.sqrt ε)
      (0 - Real.exp (-t / Real.sqrt ε) * (-1 / Real.sqrt ε) / Real.sqrt ε) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hlin.exp.div_const (Real.sqrt ε))
  rw [iteratedDeriv_two_eq_deriv_deriv, heq, hd.deriv]
  calc
    0 - Real.exp (-t / Real.sqrt ε) * (-1 / Real.sqrt ε) / Real.sqrt ε
      = Real.exp (-t / Real.sqrt ε) / Real.sqrt ε ^ 2 := by ring
    _ = Real.exp (-t / Real.sqrt ε) / ε := by rw [hsq]

/-- Verification that `singularPerturbSol ε` solves the linear singular-perturbation BVP for
every `ε > 0`. -/
theorem isSingularPerturbBVPSol_singularPerturbSol {ε : ℝ} (hε : 0 < ε) :
    IsSingularPerturbBVPSol ε (singularPerturbSol ε) := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hc2 : ContDiff ℝ 2 (singularPerturbSol ε) := (contDiff_singularPerturbSol ε).of_le le_top
  have hd0 : Differentiable ℝ (singularPerturbSol ε) := hc2.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv (singularPerturbSol ε)) := by
    simpa only [iteratedDeriv_one] using hc2.differentiable_iteratedDeriv' 1
  rw [IsSingularPerturbBVPSol_iff]
  refine ⟨hε, (contDiff_singularPerturbSol ε).continuous.continuousOn,
    fun t _ ↦ ⟨hd0 t, hd1 t⟩, ?_, singularPerturbSol_zero ε, singularPerturbSol_one ε⟩
  intro t _
  rw [singularPerturbOp_apply, iteratedDeriv_two_singularPerturbSol hε, singularPerturbSol_apply]
  have hmul : -ε * (Real.exp (-t / Real.sqrt ε) / ε) = -Real.exp (-t / Real.sqrt ε) := by
    field_simp [hε0]
  linarith

/-- Bridge from `IsSingularPerturbBVPSol` to the Dirichlet singular BVP framework
`IsDirichletSingularBVPSol` with shape factor `α = 0` and forcing `g(t, u) = (t - u) / ε`. -/
theorem isSingularPerturbBVPSol_imp_isDirichletSingularBVPSol {ε : ℝ} {s : ℝ → ℝ}
    (hs : IsSingularPerturbBVPSol ε s) :
    IsDirichletSingularBVPSol 0 (fun t u ↦ (t - u) / ε) 1 (1 + Real.exp (-1 / Real.sqrt ε)) s := by
  rw [IsSingularPerturbBVPSol_iff] at hs
  rcases hs with ⟨hε, hcont, hdiff, hode, hs0, hs1⟩
  have hε0 : ε ≠ 0 := ne_of_gt hε
  rw [IsDirichletSingularBVPSol_iff]
  refine ⟨hcont, fun t ht ↦ hdiff t (Set.Ioc_subset_Icc_self ht), ?_, hs0, hs1⟩
  intro t ht
  have hres := hode t (Set.Ioc_subset_Icc_self ht)
  rw [singularPerturbOp_apply] at hres
  rw [singularBVPOp_apply, zero_div, zero_mul, add_zero]
  field_simp [hε0]
  linarith

/-- Specialization of the Dirichlet singular BVP bridge to `singularPerturbSol ε`. -/
theorem isDirichletSingularBVPSol_singularPerturbSol {ε : ℝ} (hε : 0 < ε) :
    IsDirichletSingularBVPSol 0 (fun t u ↦ (t - u) / ε) 1 (1 + Real.exp (-1 / Real.sqrt ε))
      (singularPerturbSol ε) :=
  isSingularPerturbBVPSol_imp_isDirichletSingularBVPSol
    (isSingularPerturbBVPSol_singularPerturbSol hε)

/-- One-step exactness of the Dirichlet quasilinearization scheme on the linear
singular-perturbation problem for any previous iterate `sPrev`. -/
theorem isDirichletQuasilinearStep_singularPerturb (ε : ℝ) (sPrev sNext : ℝ → ℝ) :
    IsDirichletQuasilinearStep 0 (fun t u ↦ (t - u) / ε) 1 (1 + Real.exp (-1 / Real.sqrt ε))
        sPrev sNext ↔
      IsDirichletSingularBVPSol 0 (fun t u ↦ (t - u) / ε) 1 (1 + Real.exp (-1 / Real.sqrt ε))
        sNext := by
  have hlin : (fun t u : ℝ ↦ (t - u) / ε) = fun t u ↦ (-1 / ε) * u + t / ε := by ext t u; ring
  rw [hlin]
  exact isDirichletQuasilinearStep_affine_iff 0 (fun _ ↦ -1 / ε) (fun t ↦ t / ε) 1
    (1 + Real.exp (-1 / Real.sqrt ε)) sPrev sNext

/-- Concrete instantiation of `quasilinearization_dirichlet` on `singularPerturbSol ε` for
`ε > 0`. -/
theorem quasilinearization_singularPerturbSol {ε : ℝ} (hε : 0 < ε) :
    IsDirichletQuasilinearSeq 0 (fun t u ↦ (t - u) / ε) 1 (1 + Real.exp (-1 / Real.sqrt ε))
        (fun _ ↦ singularPerturbSol ε) ∧
      (∀ c : ℝ, ContinuousOn
        (fun t ↦ quasilinearRHS (fun τ u ↦ (τ - u) / ε) (fun _ ↦ c) (fun _ ↦ c) t)
        (Set.Icc 0 1)) ∧
      (∀ sSeq : ℕ → ℝ → ℝ,
        IsDirichletQuasilinearSeq 0 (fun t u ↦ (t - u) / ε) 1
            (1 + Real.exp (-1 / Real.sqrt ε)) sSeq →
        ∀ r : ℕ,
          ((singularPerturbSol ε - sSeq (r + 1)) 0 = 0 ∧
            (singularPerturbSol ε - sSeq (r + 1)) 1 = 0) ∧
          (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ ξ ∈ Set.uIcc (sSeq r t) (sSeq (r + 1) t),
            singularBVPOp 0 (fun τ u ↦ (τ - u) / ε) (sSeq (r + 1)) t =
              (1 / 2) * (sSeq (r + 1) t - sSeq r t) ^ 2 *
                iteratedDeriv 2 (fun u : ℝ ↦ (t - u) / ε) ξ) ∧
          (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ η ∈ Set.uIcc (sSeq r t) (singularPerturbSol ε t),
            (iteratedDeriv 2 (singularPerturbSol ε) t - iteratedDeriv 2 (sSeq (r + 1)) t) +
              ((0 : ℝ) / t) * deriv (fun τ ↦ singularPerturbSol ε τ - sSeq (r + 1) τ) t +
              deriv (fun u : ℝ ↦ (t - u) / ε) (sSeq r t) *
                (singularPerturbSol ε t - sSeq (r + 1) t) =
                -(1 / 2) * (singularPerturbSol ε t - sSeq r t) ^ 2 *
                  iteratedDeriv 2 (fun u : ℝ ↦ (t - u) / ε) η) ∧
          (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ η ∈ Set.uIcc (sSeq r t) (singularPerturbSol ε t),
            iteratedDeriv 2 (fun τ ↦ singularPerturbSol ε τ - sSeq (r + 1) τ) t +
              ((0 : ℝ) / t) * deriv (fun τ ↦ singularPerturbSol ε τ - sSeq (r + 1) τ) t +
              deriv (fun u : ℝ ↦ (t - u) / ε) (sSeq r t) *
                (singularPerturbSol ε t - sSeq (r + 1) t) =
                -(1 / 2) * (singularPerturbSol ε t - sSeq r t) ^ 2 *
                  iteratedDeriv 2 (fun u : ℝ ↦ (t - u) / ε) η)) :=
  quasilinearization_dirichlet
    (fun _ ↦ (continuous_id.sub continuous_const).div_const ε |>.continuousOn)
    (fun _ _ ↦ (contDiff_const.sub contDiff_id).div_const ε)
    (isDirichletSingularBVPSol_singularPerturbSol hε)

/-- Specialization of `singularPerturbSol` to the benchmark perturbation parameter `ε = 1 / 32`. -/
theorem isSingularPerturbBVPSol_singularPerturbSol_one_div_32 :
    IsSingularPerturbBVPSol (1 / 32) (singularPerturbSol (1 / 32)) :=
  isSingularPerturbBVPSol_singularPerturbSol (by norm_num)

/-- Specialization of `singularPerturbSol` to the benchmark perturbation parameter `ε = 1 / 64`. -/
theorem isSingularPerturbBVPSol_singularPerturbSol_one_div_64 :
    IsSingularPerturbBVPSol (1 / 64) (singularPerturbSol (1 / 64)) :=
  isSingularPerturbBVPSol_singularPerturbSol (by norm_num)

/-- Simplified formula `singularPerturbSol (1 / 64) t = t + exp (-8 * t)`. -/
theorem singularPerturbSol_one_div_64_apply (t : ℝ) :
    singularPerturbSol (1 / 64) t = t + Real.exp (-8 * t) := by
  have hsq : (1 / 8 : ℝ) ^ 2 = 1 / 64 := by norm_num
  have hsqrt : Real.sqrt (1 / 64 : ℝ) = 1 / 8 := by rw [← hsq, Real.sqrt_sq (by norm_num)]
  rw [singularPerturbSol_apply, hsqrt]; ring_nf

/-- Specialization of `singularPerturbSol` to the benchmark perturbation parameter
`ε = 1 / 128`. -/
theorem isSingularPerturbBVPSol_singularPerturbSol_one_div_128 :
    IsSingularPerturbBVPSol (1 / 128) (singularPerturbSol (1 / 128)) :=
  isSingularPerturbBVPSol_singularPerturbSol (by norm_num)

private theorem tendsto_inv_sqrt_atTop :
    Filter.Tendsto (fun ε : ℝ ↦ (Real.sqrt ε)⁻¹) (𝓝[>] (0 : ℝ)) Filter.atTop := by
  have hsqrt0 : Filter.Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.sqrt_zero] using
      ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
  have hsqrt_gt : Filter.Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hsqrt0, Filter.Eventually.mono eventually_mem_nhdsWithin fun _ h ↦ Real.sqrt_pos.mpr h⟩
  exact tendsto_inv_nhdsGT_zero.comp hsqrt_gt

/-- Outer boundary-layer limit: for every strictly positive `t > 0`, `singularPerturbSol ε t → t`
as `ε → 0+`. -/
theorem tendsto_singularPerturbSol_outer {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun ε ↦ singularPerturbSol ε t) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
  have harg : Filter.Tendsto (fun ε : ℝ ↦ -t / Real.sqrt ε) (𝓝[>] (0 : ℝ)) Filter.atBot := by
    simpa only [div_eq_mul_inv] using
      tendsto_inv_sqrt_atTop.const_mul_atTop_of_neg (by linarith)
  simpa only [singularPerturbSol_apply, Function.comp_apply, add_zero] using
    tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp harg)

/-- Boundary-layer slope blow-up at the left endpoint: `deriv (singularPerturbSol ε) 0 → -∞`
as `ε → 0+`. -/
theorem tendsto_deriv_singularPerturbSol_zero :
    Filter.Tendsto (fun ε ↦ deriv (singularPerturbSol ε) 0) (𝓝[>] (0 : ℝ)) Filter.atBot := by
  have heq : (fun ε : ℝ ↦ deriv (singularPerturbSol ε) 0) =
      fun ε : ℝ ↦ 1 + -(Real.sqrt ε)⁻¹ := funext fun ε ↦ by
    rw [deriv_singularPerturbSol ε, neg_zero, zero_div, Real.exp_zero, one_div]; ring
  have hneg : Filter.Tendsto (fun ε : ℝ ↦ -(Real.sqrt ε)⁻¹) (𝓝[>] (0 : ℝ)) Filter.atBot :=
    Filter.tendsto_neg_atBot_iff.mpr (by simpa using tendsto_inv_sqrt_atTop)
  rw [heq]
  exact Filter.tendsto_atBot_add_const_left (𝓝[>] (0 : ℝ)) 1 hneg

/-- Combined boundary-layer asymptotic theorem as `ε → 0+`: away from `t = 0` the solution
converges pointwise to the reduced outer profile `s₀(t) = t`, whereas at `t = 0` it maintains the
unit boundary jump `s_ε(0) = 1 ≠ 0` and its initial slope diverges to `-∞`. -/
theorem singularPerturbSol_boundary_layer :
    (∀ t : ℝ, 0 < t →
        Filter.Tendsto (fun ε ↦ singularPerturbSol ε t) (𝓝[>] (0 : ℝ)) (𝓝 t)) ∧
      (∀ ε : ℝ, singularPerturbSol ε 0 = 1) ∧
      Filter.Tendsto (fun ε ↦ deriv (singularPerturbSol ε) 0) (𝓝[>] (0 : ℝ)) Filter.atBot :=
  ⟨fun _ ht ↦ tendsto_singularPerturbSol_outer ht, singularPerturbSol_zero,
    tendsto_deriv_singularPerturbSol_zero⟩

end Papers.arxiv_2506_14814
