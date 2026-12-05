module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timir Karmakar, Amrita Mandal, "Intelligent
   backpropagated neural networks application on Couette-Poiseuille flow of variable viscosity
   in a composite porous channel filled with an anisotropic porous layer", arXiv:2510.08745
   (v1), https://arxiv.org/abs/2510.08745v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Linearizing Iterative Approximation Scheme

Formalization of the linearizing iterative approximation scheme for steady unidirectional
Couette-Poiseuille flow in a composite channel consisting of a lower anisotropic
Brinkman-Forchheimer-Darcy porous layer (`0 \le y \le \lambda`) and an upper variable-viscosity
Newtonian fluid layer (`\lambda \le y \le 1`), following Section 5 and Figure 1 of Karmakar and
Mandal (`arXiv:2510.08745v1`).

## Main declarations
- `iterLinearPorousOp`, `iterFluidProfile`, `iterPorousProfile`, `iterFluidProfile_ode`,
  `iterPorousProfile_ode`: Linearized auxiliary porous operator `M u'' - \epsilon^2 a u - P u + 1`,
  closed-form fluid and porous profiles, and exact ODE proofs.
- `iterBoundaryConds`, `iterDet`, `iterF₁`, `iterF₂`, `iterE₁`, `iterE₂`,
  `existsUnique_iter_coefficients`, `iterDet_pos`: Coupled wall and Ochoa-Tapia interface
  conditions, closed-form coefficient formulas, unique solvability, and determinant positivity.
- `iterFluidInit`, `iterPorousInit`, `iterPorousInit_eq_iterPorousProfile_zero`: `P = 0` initial
  guess profiles `u_{f_0}`, `u_{p_0}` and identification with `iterPorousProfile` at `P = 0`.
- `iterPorousMap`, `iterFluidMap`, `iterPorousMap_ode`, `iterFluidMap_ode`,
  `iterMap_boundaryConds`: Frozen-velocity iteration maps `\Phi`, `\Omega` (`P = F b \epsilon u`),
  frozen-`u` ODE and boundary/interface satisfaction, and `C^\infty` regularity in `u`.
- `iterIterate`, `iter_contraction_convergence`: Fixed-point iteration `u_{n+1}(y) = T(y, u_n(y))`,
  Banach contraction convergence on `[0, 1]`, `q^n` error bounds, and `< 10^{-5}` stopping bound.
- `fig1_iterative_nonvacuity_witness`: Verification of strict determinant positivity, smoothness in
  `u`, coupled boundary/interface conditions, and linearized ODEs on the Figure 1 parameters.

## Source correspondence
- `\label{approximate1}`: `iterLinearPorousOp`, `iterLinearPorousOp_def`,
  `iterLinearPorousOp_apply`.
- `\label{approximate2}`: `iterFluidProfile`, `iterFluidProfile_def`, `iterFluidProfile_apply`,
  `deriv_iterFluidProfile`, `iterFluidProfile_ode`.
- `\label{approximate3}`: `iterPorousProfile`, `iterPorousProfile_def`, `iterPorousProfile_apply`,
  `deriv_iterPorousProfile`, `deriv_deriv_iterPorousProfile`, `iterPorousProfile_ode`,
  `iterBoundaryConds`, `iterBoundaryConds_def`, `iterDet`, `iterDet_def`, `iterF₁`, `iterF₁_def`,
  `iterF₂`, `iterF₂_def`, `iterE₁`, `iterE₁_def`, `iterE₂`, `iterE₂_def`.
- `\label{approximate4}`–`\label{approximate5}`: `iterFluidInit`, `iterFluidInit_def`,
  `iterPorousInit`, `iterPorousInit_def`, `iterFluidInit_eq_iterFluidProfile`,
  `iterPorousInit_eq_iterPorousProfile_zero`.
- `\label{approximate6}`: `iterPorousMap`, `iterPorousMap_def`, `iterFluidMap`,
  `iterFluidMap_def`, `iterIterate`, `iter_contraction_convergence`,
  `fig1_iterative_nonvacuity_witness`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped ContDiff

namespace Papers.arxiv_2510_08745

/-! ### Linearized Auxiliary Equation and Closed-Form Profiles -/

/-- Linearized auxiliary differential operator in the anisotropic porous layer:
`M u''(y) - ε ^ 2 a u(y) - P u(y) + 1`. -/
noncomputable def iterLinearPorousOp (M a ε P : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  M * deriv (deriv u) y - ε ^ 2 * a * u y - P * u y + 1

/-- Definitional unfolding lemma for `iterLinearPorousOp`. -/
theorem iterLinearPorousOp_def (M a ε P : ℝ) (u : ℝ → ℝ) (y : ℝ) :
    iterLinearPorousOp M a ε P u y =
      M * deriv (deriv u) y - ε ^ 2 * a * u y - P * u y + 1 := rfl

/-- Evaluation lemma for `iterLinearPorousOp`. -/
@[simp, grind =]
theorem iterLinearPorousOp_apply (M a ε P : ℝ) (u : ℝ → ℝ) (y : ℝ) :
    iterLinearPorousOp M a ε P u y =
      M * deriv (deriv u) y - ε ^ 2 * a * u y - P * u y + 1 := rfl

/-- Closed-form velocity profile in the variable-viscosity fluid layer (`λ ≤ y ≤ 1`):
`-Q y / f - (ln(f (y - λ) + 1) / f) (Q λ - E₁ - Q / f) + E₂`. -/
noncomputable def iterFluidProfile (Q f lam E₁ E₂ y : ℝ) : ℝ :=
  -Q * y / f - (Real.log (f * (y - lam) + 1) / f) * (Q * lam - E₁ - Q / f) + E₂

/-- Definitional unfolding lemma for `iterFluidProfile`. -/
theorem iterFluidProfile_def (Q f lam E₁ E₂ y : ℝ) :
    iterFluidProfile Q f lam E₁ E₂ y =
      -Q * y / f - (Real.log (f * (y - lam) + 1) / f) * (Q * lam - E₁ - Q / f) + E₂ := rfl

/-- Evaluation lemma for `iterFluidProfile`. -/
@[simp, grind =]
theorem iterFluidProfile_apply (Q f lam E₁ E₂ y : ℝ) :
    iterFluidProfile Q f lam E₁ E₂ y =
      -Q * y / f - (Real.log (f * (y - lam) + 1) / f) * (Q * lam - E₁ - Q / f) + E₂ := rfl

private lemma hasDerivAt_iterFluidProfile {Q f lam E₁ E₂ y : ℝ}
    (hf : f ≠ 0) (hy : 0 < f * (y - lam) + 1) :
    HasDerivAt (iterFluidProfile Q f lam E₁ E₂)
      (-Q / f - (Q * lam - E₁ - Q / f) / (f * (y - lam) + 1)) y := by
  have h1 := ((hasDerivAt_id' y).const_mul (-Q)).div_const f
  have hlog := ((((hasDerivAt_id' y).sub_const lam).const_mul f |>.add_const 1).log
    hy.ne').div_const f
  refine ((h1.sub (hlog.mul_const (Q * lam - E₁ - Q / f))).add_const E₂).congr_deriv ?_
  field_simp [hf, hy.ne']

/-- First derivative of `iterFluidProfile` on `0 < f (y - λ) + 1`. -/
theorem deriv_iterFluidProfile {Q f lam E₁ E₂ y : ℝ}
    (hf : f ≠ 0) (hy : 0 < f * (y - lam) + 1) :
    deriv (iterFluidProfile Q f lam E₁ E₂) y =
      -Q / f - (Q * lam - E₁ - Q / f) / (f * (y - lam) + 1) :=
  (hasDerivAt_iterFluidProfile hf hy).deriv

/-- Interface derivative `u_f'(λ) = E₁ - Q λ` of `iterFluidProfile` when `f ≠ 0`. -/
theorem deriv_iterFluidProfile_at_lam {Q f lam E₁ E₂ : ℝ} (hf : f ≠ 0) :
    deriv (iterFluidProfile Q f lam E₁ E₂) lam = E₁ - Q * lam := by
  have hy : 0 < f * (lam - lam) + 1 := by ring_nf; exact one_pos
  rw [deriv_iterFluidProfile hf hy, show f * (lam - lam) + 1 = 1 by ring, div_one]
  ring

/-- Exact ODE verification for `iterFluidProfile`:
`d/dy ((1 + f (y - λ)) du_f/dy) + Q = 0` when `f ≠ 0` and `0 < f (y - λ) + 1`. -/
theorem iterFluidProfile_ode {Q f lam E₁ E₂ y : ℝ}
    (hf : f ≠ 0) (hy : 0 < f * (y - lam) + 1) :
    deriv (fun t ↦ (1 + f * (t - lam)) * deriv (iterFluidProfile Q f lam E₁ E₂) t) y + Q = 0 := by
  have hopen : IsOpen {t : ℝ | 0 < f * (t - lam) + 1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t ↦ (1 + f * (t - lam)) * deriv (iterFluidProfile Q f lam E₁ E₂) t) =ᶠ[nhds y]
      (fun t ↦ E₁ - Q * t) := by
    filter_upwards [hopen.mem_nhds hy] with t ht
    rw [deriv_iterFluidProfile hf ht, show 1 + f * (t - lam) = f * (t - lam) + 1 by ring]
    have hne : f * (t - lam) + 1 ≠ 0 := ht.ne'
    field_simp [hf, hne]; ring
  rw [(((hasDerivAt_id' y).const_mul Q).const_sub E₁ |>.congr_of_eventuallyEq hev).deriv]
  ring

/-- Closed-form velocity profile in the linearized porous layer (`0 ≤ y ≤ λ`):
`F₂ exp (sqrt ((a ε ^ 2 + P) / M) y) + F₁ exp (-sqrt ((a ε ^ 2 + P) / M) y) + 1 / (a ε ^ 2 + P)`. -/
noncomputable def iterPorousProfile (M a ε P F₁ F₂ y : ℝ) : ℝ :=
  F₂ * Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * y) +
    F₁ * Real.exp (-Real.sqrt ((a * ε ^ 2 + P) / M) * y) + 1 / (a * ε ^ 2 + P)

/-- Definitional unfolding lemma for `iterPorousProfile`. -/
theorem iterPorousProfile_def (M a ε P F₁ F₂ y : ℝ) :
    iterPorousProfile M a ε P F₁ F₂ y =
      F₂ * Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * y) +
        F₁ * Real.exp (-Real.sqrt ((a * ε ^ 2 + P) / M) * y) + 1 / (a * ε ^ 2 + P) := rfl

/-- Evaluation lemma for `iterPorousProfile`. -/
@[simp, grind =]
theorem iterPorousProfile_apply (M a ε P F₁ F₂ y : ℝ) :
    iterPorousProfile M a ε P F₁ F₂ y =
      F₂ * Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * y) +
        F₁ * Real.exp (-Real.sqrt ((a * ε ^ 2 + P) / M) * y) + 1 / (a * ε ^ 2 + P) := rfl

private lemma hasDerivAt_iterPorousProfile (M a ε P F₁ F₂ y : ℝ) :
    HasDerivAt (iterPorousProfile M a ε P F₁ F₂)
      (F₂ * Real.sqrt ((a * ε ^ 2 + P) / M) *
          Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * y) -
        F₁ * Real.sqrt ((a * ε ^ 2 + P) / M) *
          Real.exp (-Real.sqrt ((a * ε ^ 2 + P) / M) * y)) y := by
  set κ : ℝ := Real.sqrt ((a * ε ^ 2 + P) / M)
  have h1 := ((hasDerivAt_id' y).const_mul κ).exp.const_mul F₂
  have h2 := ((hasDerivAt_id' y).const_mul (-κ)).exp.const_mul F₁
  have hfn : (fun t : ℝ ↦ F₂ * Real.exp (κ * t) + F₁ * Real.exp (-κ * t) +
      1 / (a * ε ^ 2 + P)) = iterPorousProfile M a ε P F₁ F₂ := by ext t; rfl
  rw [← hfn]
  refine ((h1.add h2).add_const (1 / (a * ε ^ 2 + P))).congr_deriv ?_
  ring

/-- First derivative of `iterPorousProfile` with respect to `y`. -/
theorem deriv_iterPorousProfile (M a ε P F₁ F₂ y : ℝ) :
    deriv (iterPorousProfile M a ε P F₁ F₂) y =
      F₂ * Real.sqrt ((a * ε ^ 2 + P) / M) *
          Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * y) -
        F₁ * Real.sqrt ((a * ε ^ 2 + P) / M) *
          Real.exp (-Real.sqrt ((a * ε ^ 2 + P) / M) * y) :=
  (hasDerivAt_iterPorousProfile M a ε P F₁ F₂ y).deriv

private lemma hasDerivAt_deriv_iterPorousProfile (M a ε P F₁ F₂ y : ℝ) :
    HasDerivAt (deriv (iterPorousProfile M a ε P F₁ F₂))
      (F₂ * Real.sqrt ((a * ε ^ 2 + P) / M) ^ 2 *
          Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * y) +
        F₁ * Real.sqrt ((a * ε ^ 2 + P) / M) ^ 2 *
          Real.exp (-Real.sqrt ((a * ε ^ 2 + P) / M) * y)) y := by
  set κ : ℝ := Real.sqrt ((a * ε ^ 2 + P) / M)
  have hfn : deriv (iterPorousProfile M a ε P F₁ F₂) = fun t : ℝ ↦
      F₂ * κ * Real.exp (κ * t) - F₁ * κ * Real.exp (-κ * t) := by
    ext t; exact deriv_iterPorousProfile M a ε P F₁ F₂ t
  rw [hfn]
  have h1 := ((hasDerivAt_id' y).const_mul κ).exp.const_mul (F₂ * κ)
  have h2 := ((hasDerivAt_id' y).const_mul (-κ)).exp.const_mul (F₁ * κ)
  refine (h1.sub h2).congr_deriv ?_
  ring

/-- Second derivative of `iterPorousProfile` with respect to `y`. -/
theorem deriv_deriv_iterPorousProfile (M a ε P F₁ F₂ y : ℝ) :
    deriv (deriv (iterPorousProfile M a ε P F₁ F₂)) y =
      F₂ * Real.sqrt ((a * ε ^ 2 + P) / M) ^ 2 *
          Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * y) +
        F₁ * Real.sqrt ((a * ε ^ 2 + P) / M) ^ 2 *
          Real.exp (-Real.sqrt ((a * ε ^ 2 + P) / M) * y) :=
  (hasDerivAt_deriv_iterPorousProfile M a ε P F₁ F₂ y).deriv

/-- Exact ODE verification for `iterPorousProfile`:
`iterLinearPorousOp M a ε P (iterPorousProfile M a ε P F₁ F₂) y = 0` when `0 < M` and
`0 < a ε ^ 2 + P`. -/
theorem iterPorousProfile_ode {M a ε P F₁ F₂ : ℝ}
    (hM : 0 < M) (hA : 0 < a * ε ^ 2 + P) (y : ℝ) :
    iterLinearPorousOp M a ε P (iterPorousProfile M a ε P F₁ F₂) y = 0 := by
  rw [iterLinearPorousOp_def, deriv_deriv_iterPorousProfile, iterPorousProfile_def,
    Real.sq_sqrt (div_pos hA hM).le]
  field_simp [hM.ne', hA.ne']
  ring

/-! ### Coupled Boundary/Interface Conditions and Unique Coefficient Solver -/

/-- Coupled lower-wall no-slip, interface velocity continuity, Ochoa-Tapia stress jump, and
upper-plate velocity boundary conditions for the linearized iterative system. -/
noncomputable def iterBoundaryConds
    (Q f lam M a ε β b U P F₁ F₂ E₁ E₂ : ℝ) : Prop :=
  let u_p := iterPorousProfile M a ε P F₁ F₂
  let u_f := iterFluidProfile Q f lam E₁ E₂
  u_p 0 = 0 ∧
  u_f lam = u_p lam ∧
  M * deriv u_p lam - deriv u_f lam = ε * β * b * u_p lam ∧
  u_f 1 = U

/-- Definitional unfolding lemma for `iterBoundaryConds`. -/
theorem iterBoundaryConds_def (Q f lam M a ε β b U P F₁ F₂ E₁ E₂ : ℝ) :
    iterBoundaryConds Q f lam M a ε β b U P F₁ F₂ E₁ E₂ =
      (iterPorousProfile M a ε P F₁ F₂ 0 = 0 ∧
       iterFluidProfile Q f lam E₁ E₂ lam = iterPorousProfile M a ε P F₁ F₂ lam ∧
       M * deriv (iterPorousProfile M a ε P F₁ F₂) lam -
         deriv (iterFluidProfile Q f lam E₁ E₂) lam =
         ε * β * b * iterPorousProfile M a ε P F₁ F₂ lam ∧
       iterFluidProfile Q f lam E₁ E₂ 1 = U) := rfl

/-- Evaluation lemma for `iterBoundaryConds`. -/
@[simp, grind =]
theorem iterBoundaryConds_iff (Q f lam M a ε β b U P F₁ F₂ E₁ E₂ : ℝ) :
    iterBoundaryConds Q f lam M a ε β b U P F₁ F₂ E₁ E₂ ↔
      (iterPorousProfile M a ε P F₁ F₂ 0 = 0 ∧
       iterFluidProfile Q f lam E₁ E₂ lam = iterPorousProfile M a ε P F₁ F₂ lam ∧
       M * deriv (iterPorousProfile M a ε P F₁ F₂) lam -
         deriv (iterFluidProfile Q f lam E₁ E₂) lam =
         ε * β * b * iterPorousProfile M a ε P F₁ F₂ lam ∧
       iterFluidProfile Q f lam E₁ E₂ 1 = U) := Iff.rfl

/-- Determinant denominator governing unique solvability of the coupled linear system. -/
noncomputable def iterDet (M a ε β b f lam P : ℝ) : ℝ :=
  let κ := Real.sqrt ((a * ε ^ 2 + P) / M)
  let L := Real.log (f * (1 - lam) + 1)
  M * κ * (Real.exp (κ * lam) + Real.exp (-κ * lam)) +
    (f / L - ε * β * b) * (Real.exp (κ * lam) - Real.exp (-κ * lam))

/-- Definitional unfolding lemma for `iterDet`. -/
theorem iterDet_def (M a ε β b f lam P : ℝ) :
    iterDet M a ε β b f lam P =
      M * Real.sqrt ((a * ε ^ 2 + P) / M) *
          (Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * lam) +
            Real.exp (-Real.sqrt ((a * ε ^ 2 + P) / M) * lam)) +
        (f / Real.log (f * (1 - lam) + 1) - ε * β * b) *
          (Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * lam) -
            Real.exp (-Real.sqrt ((a * ε ^ 2 + P) / M) * lam)) := rfl

/-- Closed-form integration constant `F₁` in the linearized porous velocity profile. -/
noncomputable def iterF₁ (Q f lam M a ε β b U P : ℝ) : ℝ :=
  let A := a * ε ^ 2 + P
  let κ := Real.sqrt (A / M)
  let Ep := Real.exp (κ * lam)
  let L := Real.log (f * (1 - lam) + 1)
  ((f / L - ε * β * b) * (1 - Ep) / A - M * κ * Ep / A -
    (f * U + Q * (1 - lam)) / L + Q / f) / iterDet M a ε β b f lam P

/-- Definitional unfolding lemma for `iterF₁`. -/
theorem iterF₁_def (Q f lam M a ε β b U P : ℝ) :
    iterF₁ Q f lam M a ε β b U P =
      ((f / Real.log (f * (1 - lam) + 1) - ε * β * b) *
          (1 - Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * lam)) / (a * ε ^ 2 + P) -
        M * Real.sqrt ((a * ε ^ 2 + P) / M) *
          Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * lam) / (a * ε ^ 2 + P) -
        (f * U + Q * (1 - lam)) / Real.log (f * (1 - lam) + 1) + Q / f) /
        iterDet M a ε β b f lam P := rfl

/-- Closed-form integration constant `F₂` in the linearized porous velocity profile. -/
noncomputable def iterF₂ (Q f lam M a ε β b U P : ℝ) : ℝ :=
  -iterF₁ Q f lam M a ε β b U P - 1 / (a * ε ^ 2 + P)

/-- Definitional unfolding lemma for `iterF₂`. -/
theorem iterF₂_def (Q f lam M a ε β b U P : ℝ) :
    iterF₂ Q f lam M a ε β b U P =
      -iterF₁ Q f lam M a ε β b U P - 1 / (a * ε ^ 2 + P) := rfl

/-- Closed-form integration constant `E₂` in the linearized fluid velocity profile. -/
noncomputable def iterE₂ (Q f lam M a ε β b U P : ℝ) : ℝ :=
  iterPorousProfile M a ε P
    (iterF₁ Q f lam M a ε β b U P) (iterF₂ Q f lam M a ε β b U P) lam + Q * lam / f

/-- Definitional unfolding lemma for `iterE₂`. -/
theorem iterE₂_def (Q f lam M a ε β b U P : ℝ) :
    iterE₂ Q f lam M a ε β b U P =
      iterPorousProfile M a ε P
        (iterF₁ Q f lam M a ε β b U P) (iterF₂ Q f lam M a ε β b U P) lam + Q * lam / f := rfl

/-- Closed-form integration constant `E₁` in the linearized fluid velocity profile. -/
noncomputable def iterE₁ (Q f lam M a ε β b U P : ℝ) : ℝ :=
  let L := Real.log (f * (1 - lam) + 1)
  let upLam := iterPorousProfile M a ε P
    (iterF₁ Q f lam M a ε β b U P) (iterF₂ Q f lam M a ε β b U P) lam
  (f / L) * (U - upLam + Q * (1 - lam) / f) + Q * lam - Q / f

/-- Definitional unfolding lemma for `iterE₁`. -/
theorem iterE₁_def (Q f lam M a ε β b U P : ℝ) :
    iterE₁ Q f lam M a ε β b U P =
      (f / Real.log (f * (1 - lam) + 1)) *
          (U - iterPorousProfile M a ε P
            (iterF₁ Q f lam M a ε β b U P) (iterF₂ Q f lam M a ε β b U P) lam +
            Q * (1 - lam) / f) +
        Q * lam - Q / f := rfl

private lemma iterBoundaryConds_jump_alg
    (Q f lam M a ε β b U P F₁ : ℝ)
    (hA : a * ε ^ 2 + P ≠ 0) (hf : f ≠ 0) (hlog : Real.log (f * (1 - lam) + 1) ≠ 0) :
    let A := a * ε ^ 2 + P
    let κ := Real.sqrt (A / M)
    let Ep := Real.exp (κ * lam)
    let Em := Real.exp (-κ * lam)
    let L := Real.log (f * (1 - lam) + 1)
    let upLam := (-F₁ - 1 / A) * Ep + F₁ * Em + 1 / A
    M * ((-F₁ - 1 / A) * κ * Ep - F₁ * κ * Em) -
        ((f / L) * (U - upLam + Q * (1 - lam) / f) + Q * lam - Q / f - Q * lam) -
        ε * β * b * upLam =
      -(iterDet M a ε β b f lam P * F₁ -
        ((f / L - ε * β * b) * (1 - Ep) / A - M * κ * Ep / A -
          (f * U + Q * (1 - lam)) / L + Q / f)) := by
  dsimp only
  rw [iterDet_def]
  field_simp [hA, hf, hlog]
  ring

private lemma iterBoundaryConds_iff_triangular
    {Q f lam M a ε β b U P F₁ F₂ E₁ E₂ : ℝ}
    (hA : a * ε ^ 2 + P ≠ 0) (hf : f ≠ 0) (hlog : Real.log (f * (1 - lam) + 1) ≠ 0) :
    iterBoundaryConds Q f lam M a ε β b U P F₁ F₂ E₁ E₂ ↔
      (F₂ = -F₁ - 1 / (a * ε ^ 2 + P) ∧
       E₂ = iterPorousProfile M a ε P F₁ F₂ lam + Q * lam / f ∧
       E₁ = (f / Real.log (f * (1 - lam) + 1)) *
         (U - iterPorousProfile M a ε P F₁ F₂ lam + Q * (1 - lam) / f) + Q * lam - Q / f ∧
       iterDet M a ε β b f lam P * F₁ =
         ((f / Real.log (f * (1 - lam) + 1) - ε * β * b) *
            (1 - Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * lam)) / (a * ε ^ 2 + P) -
          M * Real.sqrt ((a * ε ^ 2 + P) / M) *
            Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * lam) / (a * ε ^ 2 + P) -
          (f * U + Q * (1 - lam)) / Real.log (f * (1 - lam) + 1) + Q / f)) := by
  rw [iterBoundaryConds_iff]
  have h0_iff :
      iterPorousProfile M a ε P F₁ F₂ 0 = 0 ↔ F₂ = -F₁ - 1 / (a * ε ^ 2 + P) := by
    rw [iterPorousProfile_def, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one]
    constructor <;> intro h <;> linarith
  have hlam_iff :
      iterFluidProfile Q f lam E₁ E₂ lam = iterPorousProfile M a ε P F₁ F₂ lam ↔
        E₂ = iterPorousProfile M a ε P F₁ F₂ lam + Q * lam / f := by
    rw [iterFluidProfile_def, show f * (lam - lam) + 1 = 1 by ring, Real.log_one, zero_div,
      zero_mul, sub_zero]
    constructor <;> intro h
    · rw [← h]; ring
    · rw [h]; ring
  have h1_of :
      E₂ = iterPorousProfile M a ε P F₁ F₂ lam + Q * lam / f →
      (iterFluidProfile Q f lam E₁ E₂ 1 = U ↔
        E₁ = (f / Real.log (f * (1 - lam) + 1)) *
          (U - iterPorousProfile M a ε P F₁ F₂ lam + Q * (1 - lam) / f) + Q * lam - Q / f) := by
    intro hE₂
    rw [iterFluidProfile_def, hE₂]
    set L : ℝ := Real.log (f * (1 - lam) + 1)
    constructor <;> intro h
    · calc
        E₁ = E₁ - (f / L) * (-Q * 1 / f - (L / f) * (Q * lam - E₁ - Q / f) +
            (iterPorousProfile M a ε P F₁ F₂ lam + Q * lam / f) - U) := by
          rw [h, sub_self, mul_zero, sub_zero]
        _ = (f / L) * (U - iterPorousProfile M a ε P F₁ F₂ lam + Q * (1 - lam) / f) +
            Q * lam - Q / f := by
          field_simp [hf, hlog]; ring
    · rw [h]; field_simp [hf, hlog]; ring
  have hjump_of :
      F₂ = -F₁ - 1 / (a * ε ^ 2 + P) →
      E₁ = (f / Real.log (f * (1 - lam) + 1)) *
        (U - iterPorousProfile M a ε P F₁ F₂ lam + Q * (1 - lam) / f) + Q * lam - Q / f →
      (M * deriv (iterPorousProfile M a ε P F₁ F₂) lam -
          deriv (iterFluidProfile Q f lam E₁ E₂) lam =
        ε * β * b * iterPorousProfile M a ε P F₁ F₂ lam ↔
        iterDet M a ε β b f lam P * F₁ =
          ((f / Real.log (f * (1 - lam) + 1) - ε * β * b) *
             (1 - Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * lam)) / (a * ε ^ 2 + P) -
           M * Real.sqrt ((a * ε ^ 2 + P) / M) *
             Real.exp (Real.sqrt ((a * ε ^ 2 + P) / M) * lam) / (a * ε ^ 2 + P) -
           (f * U + Q * (1 - lam)) / Real.log (f * (1 - lam) + 1) + Q / f)) := by
    intro hF₂ hE₁
    rw [deriv_iterPorousProfile, deriv_iterFluidProfile_at_lam hf, hE₁, hF₂]
    simp only [iterPorousProfile_def]
    have halg := iterBoundaryConds_jump_alg Q f lam M a ε β b U P F₁ hA hf hlog
    dsimp only at halg
    constructor <;> intro h <;> linarith
  tauto

/-- Verification that `(iterF₁, iterF₂, iterE₁, iterE₂)` satisfies `iterBoundaryConds`. -/
theorem iterBoundaryConds_iterCoeffs {Q f lam M a ε β b U P : ℝ}
    (hA : a * ε ^ 2 + P ≠ 0) (hf : f ≠ 0)
    (hlog : Real.log (f * (1 - lam) + 1) ≠ 0) (hdet : iterDet M a ε β b f lam P ≠ 0) :
    iterBoundaryConds Q f lam M a ε β b U P
      (iterF₁ Q f lam M a ε β b U P) (iterF₂ Q f lam M a ε β b U P)
      (iterE₁ Q f lam M a ε β b U P) (iterE₂ Q f lam M a ε β b U P) := by
  rw [iterBoundaryConds_iff_triangular hA hf hlog]
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [iterF₁_def]
  exact mul_div_cancel₀ _ hdet

/-- Existence and uniqueness of `(F₁, F₂, E₁, E₂)` solving `iterBoundaryConds`. -/
theorem existsUnique_iter_coefficients {Q f lam M a ε β b U P : ℝ}
    (hA : a * ε ^ 2 + P ≠ 0) (hf : f ≠ 0)
    (hlog : Real.log (f * (1 - lam) + 1) ≠ 0) (hdet : iterDet M a ε β b f lam P ≠ 0) :
    ∃! c : ℝ × ℝ × ℝ × ℝ,
      let (F₁, F₂, E₁, E₂) := c
      iterBoundaryConds Q f lam M a ε β b U P F₁ F₂ E₁ E₂ := by
  refine ⟨(iterF₁ Q f lam M a ε β b U P, iterF₂ Q f lam M a ε β b U P,
      iterE₁ Q f lam M a ε β b U P, iterE₂ Q f lam M a ε β b U P),
    iterBoundaryConds_iterCoeffs hA hf hlog hdet, ?_⟩
  rintro ⟨F₁, F₂, E₁, E₂⟩ hbc
  dsimp only at hbc
  rw [iterBoundaryConds_iff_triangular hA hf hlog] at hbc
  rcases hbc with ⟨hF₂, hE₂, hE₁, hF₁_eq⟩
  have hF₁ : F₁ = iterF₁ Q f lam M a ε β b U P := by
    rw [iterF₁_def, ← hF₁_eq, mul_div_cancel_left₀ F₁ hdet]
  subst hF₁; subst hF₂; subst hE₂; subst hE₁; rfl

/-- Strict positivity of `iterDet M a ε β b f lam P` under `0 < M`, `0 < a ε ^ 2 + P`,
`0 < λ < 1`, `0 < f`, and `ε β b ≤ M sqrt ((a ε ^ 2 + P) / M) + f / ln(f (1 - λ) + 1)`. -/
theorem iterDet_pos {M a ε β b f lam P : ℝ}
    (hM : 0 < M) (hA : 0 < a * ε ^ 2 + P)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hf : 0 < f)
    (hineq : ε * β * b ≤ M * Real.sqrt ((a * ε ^ 2 + P) / M) +
      f / Real.log (f * (1 - lam) + 1)) :
    0 < iterDet M a ε β b f lam P := by
  rw [iterDet_def]
  set κ : ℝ := Real.sqrt ((a * ε ^ 2 + P) / M)
  set L : ℝ := Real.log (f * (1 - lam) + 1)
  have hκ : 0 < κ := Real.sqrt_pos.2 (div_pos hA hM)
  have hEp : 1 < Real.exp (κ * lam) := Real.one_lt_exp_iff.2 (mul_pos hκ hlam0)
  have hEm_pos : 0 < Real.exp (-κ * lam) := Real.exp_pos (-κ * lam)
  have hEm_lt : Real.exp (-κ * lam) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hsinh_pos : 0 < Real.exp (κ * lam) - Real.exp (-κ * lam) := by linarith
  have h1 :
      M * κ * (Real.exp (κ * lam) - Real.exp (-κ * lam)) <
        M * κ * (Real.exp (κ * lam) + Real.exp (-κ * lam)) :=
    mul_lt_mul_of_pos_left (by linarith) (mul_pos hM hκ)
  have h2 :
      0 ≤ (M * κ + (f / L - ε * β * b)) * (Real.exp (κ * lam) - Real.exp (-κ * lam)) :=
    mul_nonneg (by linarith) hsinh_pos.le
  have hL_pos : 0 < L := Real.log_pos (by nlinarith)
  linarith [hL_pos]

/-- Initial guess velocity profile `u_{f_0}` in the variable-viscosity fluid layer (`P = 0`). -/
noncomputable def iterFluidInit (Q f lam D₁ D₂ y : ℝ) : ℝ :=
  -Q * y / f - (Real.log (f * (y - lam) + 1) / f) * (Q * lam - D₁ - Q / f) + D₂

/-- Definitional unfolding lemma for `iterFluidInit`. -/
theorem iterFluidInit_def (Q f lam D₁ D₂ y : ℝ) :
    iterFluidInit Q f lam D₁ D₂ y =
      -Q * y / f - (Real.log (f * (y - lam) + 1) / f) * (Q * lam - D₁ - Q / f) + D₂ := rfl

/-- Evaluation lemma for `iterFluidInit`. -/
@[simp, grind =]
theorem iterFluidInit_apply (Q f lam D₁ D₂ y : ℝ) :
    iterFluidInit Q f lam D₁ D₂ y =
      -Q * y / f - (Real.log (f * (y - lam) + 1) / f) * (Q * lam - D₁ - Q / f) + D₂ := rfl

/-- Identification of `iterFluidInit` with `iterFluidProfile`. -/
theorem iterFluidInit_eq_iterFluidProfile (Q f lam D₁ D₂ y : ℝ) :
    iterFluidInit Q f lam D₁ D₂ y = iterFluidProfile Q f lam D₁ D₂ y := rfl

/-- Initial guess velocity profile `u_{p_0}` in the porous layer (`P = 0`):
`C₁ exp (y sqrt (a / (M Da))) + C₂ exp (-y sqrt (a / (M Da))) + Da / a`. -/
noncomputable def iterPorousInit (M a Da C₁ C₂ y : ℝ) : ℝ :=
  C₁ * Real.exp (y * Real.sqrt (a / (M * Da))) +
    C₂ * Real.exp (-y * Real.sqrt (a / (M * Da))) + Da / a

/-- Definitional unfolding lemma for `iterPorousInit`. -/
theorem iterPorousInit_def (M a Da C₁ C₂ y : ℝ) :
    iterPorousInit M a Da C₁ C₂ y =
      C₁ * Real.exp (y * Real.sqrt (a / (M * Da))) +
        C₂ * Real.exp (-y * Real.sqrt (a / (M * Da))) + Da / a := rfl

/-- Evaluation lemma for `iterPorousInit`. -/
@[simp, grind =]
theorem iterPorousInit_apply (M a Da C₁ C₂ y : ℝ) :
    iterPorousInit M a Da C₁ C₂ y =
      C₁ * Real.exp (y * Real.sqrt (a / (M * Da))) +
        C₂ * Real.exp (-y * Real.sqrt (a / (M * Da))) + Da / a := rfl

/-- Identification of `iterPorousInit` with `iterPorousProfile` at `P = 0` and
`ε = 1 / sqrt Da` (with swapped constants `C₂, C₁`). -/
theorem iterPorousInit_eq_iterPorousProfile_zero {M a Da : ℝ}
    (hDa : 0 < Da) (ha : 0 < a) (hM : 0 < M) (C₁ C₂ y : ℝ) :
    iterPorousInit M a Da C₁ C₂ y =
      iterPorousProfile M a (1 / Real.sqrt Da) 0 C₂ C₁ y := by
  rw [iterPorousInit_def, iterPorousProfile_def]
  have hsq : (1 / Real.sqrt Da) ^ 2 = 1 / Da := by
    rw [div_pow, one_pow, Real.sq_sqrt hDa.le]
  have h1 : (a * (1 / Real.sqrt Da) ^ 2 + 0) / M = a / (M * Da) := by
    rw [hsq, add_zero]; field_simp [hDa.ne', hM.ne']
  have h2 : 1 / (a * (1 / Real.sqrt Da) ^ 2 + 0) = Da / a := by
    rw [hsq, add_zero]; field_simp [hDa.ne', ha.ne']
  rw [h1, h2]; ring_nf

/-! ### Iteration Maps `Φ` and `Ω`, Smoothness, and Frozen-Velocity Properties -/

/-- Porous-layer iteration map `Φ(u)(y)` obtained by substituting `P = F b ε u` into
`iterPorousProfile` with the coupled coefficients `iterF₁`, `iterF₂`. -/
noncomputable def iterPorousMap (Q f lam M a ε β b F U y u : ℝ) : ℝ :=
  let P := F * b * ε * u
  iterPorousProfile M a ε P
    (iterF₁ Q f lam M a ε β b U P) (iterF₂ Q f lam M a ε β b U P) y

/-- Definitional unfolding lemma for `iterPorousMap`. -/
theorem iterPorousMap_def (Q f lam M a ε β b F U y u : ℝ) :
    iterPorousMap Q f lam M a ε β b F U y u =
      iterPorousProfile M a ε (F * b * ε * u)
        (iterF₁ Q f lam M a ε β b U (F * b * ε * u))
        (iterF₂ Q f lam M a ε β b U (F * b * ε * u)) y := rfl

/-- Evaluation lemma for `iterPorousMap`. -/
@[simp, grind =]
theorem iterPorousMap_apply (Q f lam M a ε β b F U y u : ℝ) :
    iterPorousMap Q f lam M a ε β b F U y u =
      iterPorousProfile M a ε (F * b * ε * u)
        (iterF₁ Q f lam M a ε β b U (F * b * ε * u))
        (iterF₂ Q f lam M a ε β b U (F * b * ε * u)) y := rfl

/-- Fluid-layer iteration map `Ω(u)(y)` obtained by substituting `P = F b ε u` into
`iterFluidProfile` with the coupled coefficients `iterE₁`, `iterE₂`. -/
noncomputable def iterFluidMap (Q f lam M a ε β b F U y u : ℝ) : ℝ :=
  let P := F * b * ε * u
  iterFluidProfile Q f lam
    (iterE₁ Q f lam M a ε β b U P) (iterE₂ Q f lam M a ε β b U P) y

/-- Definitional unfolding lemma for `iterFluidMap`. -/
theorem iterFluidMap_def (Q f lam M a ε β b F U y u : ℝ) :
    iterFluidMap Q f lam M a ε β b F U y u =
      iterFluidProfile Q f lam
        (iterE₁ Q f lam M a ε β b U (F * b * ε * u))
        (iterE₂ Q f lam M a ε β b U (F * b * ε * u)) y := rfl

/-- Evaluation lemma for `iterFluidMap`. -/
@[simp, grind =]
theorem iterFluidMap_apply (Q f lam M a ε β b F U y u : ℝ) :
    iterFluidMap Q f lam M a ε β b F U y u =
      iterFluidProfile Q f lam
        (iterE₁ Q f lam M a ε β b U (F * b * ε * u))
        (iterE₂ Q f lam M a ε β b U (F * b * ε * u)) y := rfl

/-- At every frozen `u` with `0 < M` and `0 < a ε ^ 2 + F b ε u`, `iterPorousMap` solves
the linearized auxiliary porous ODE `iterLinearPorousOp M a ε (F b ε u) u_p y = 0`. -/
theorem iterPorousMap_ode {Q f lam M a ε β b F U u : ℝ}
    (hM : 0 < M) (hA : 0 < a * ε ^ 2 + F * b * ε * u) (y : ℝ) :
    iterLinearPorousOp M a ε (F * b * ε * u)
      (fun t ↦ iterPorousMap Q f lam M a ε β b F U t u) y = 0 :=
  iterPorousProfile_ode hM hA y

/-- At every frozen `u`, `iterFluidMap` solves the variable-viscosity fluid ODE
`d/dy ((1 + f (y - λ)) du_f/dy) + Q = 0` whenever `f ≠ 0` and `0 < f (y - λ) + 1`. -/
theorem iterFluidMap_ode {Q f lam M a ε β b F U u y : ℝ}
    (hf : f ≠ 0) (hy : 0 < f * (y - lam) + 1) :
    deriv (fun t ↦ (1 + f * (t - lam)) *
      deriv (fun s ↦ iterFluidMap Q f lam M a ε β b F U s u) t) y + Q = 0 :=
  iterFluidProfile_ode hf hy

/-- At every frozen `u` with `a ε ^ 2 + F b ε u ≠ 0`, `f ≠ 0`, `ln(f (1 - λ) + 1) ≠ 0`,
and `iterDet ≠ 0`, `(iterPorousMap, iterFluidMap)` satisfies all four coupled wall and
Ochoa-Tapia interface conditions. -/
theorem iterMap_boundaryConds {Q f lam M a ε β b F U u : ℝ}
    (hA : a * ε ^ 2 + F * b * ε * u ≠ 0) (hf : f ≠ 0)
    (hlog : Real.log (f * (1 - lam) + 1) ≠ 0)
    (hdet : iterDet M a ε β b f lam (F * b * ε * u) ≠ 0) :
    let u_p := fun t ↦ iterPorousMap Q f lam M a ε β b F U t u
    let u_f := fun t ↦ iterFluidMap Q f lam M a ε β b F U t u
    u_p 0 = 0 ∧
    u_f lam = u_p lam ∧
    M * deriv u_p lam - deriv u_f lam = ε * β * b * u_p lam ∧
    u_f 1 = U :=
  iterBoundaryConds_iterCoeffs hA hf hlog hdet

private lemma contDiffAt_iterKappa {M a ε b F u : ℝ}
    (hM : 0 < M) (hA : 0 < a * ε ^ 2 + F * b * ε * u) :
    ContDiffAt ℝ ⊤ (fun v : ℝ ↦ Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M)) u :=
  ((by fun_prop : ContDiffAt ℝ ⊤ (fun v : ℝ ↦ a * ε ^ 2 + F * b * ε * v) u).div_const M).sqrt
    (div_ne_zero hA.ne' hM.ne')

private lemma contDiffAt_iterExp {M a ε b F : ℝ} (c u : ℝ)
    (hM : 0 < M) (hA : 0 < a * ε ^ 2 + F * b * ε * u) :
    ContDiffAt ℝ ⊤
      (fun v : ℝ ↦ Real.exp (c * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M))) u :=
  (contDiffAt_const.mul (contDiffAt_iterKappa hM hA)).exp

private lemma contDiffAt_iterDet {M a ε β b f lam F u : ℝ}
    (hM : 0 < M) (hA : 0 < a * ε ^ 2 + F * b * ε * u) :
    ContDiffAt ℝ ⊤ (fun v ↦ iterDet M a ε β b f lam (F * b * ε * v)) u := by
  have hκ := contDiffAt_iterKappa hM hA
  have hEp := contDiffAt_iterExp (a := a) (b := b) (F := F) lam u hM hA
  have hEm := contDiffAt_iterExp (a := a) (b := b) (F := F) (-lam) u hM hA
  have hfn : (fun v : ℝ ↦ iterDet M a ε β b f lam (F * b * ε * v)) = fun v : ℝ ↦
      M * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M) *
        (Real.exp (lam * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M)) +
          Real.exp (-lam * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M))) +
      (f / Real.log (f * (1 - lam) + 1) - ε * β * b) *
        (Real.exp (lam * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M)) -
          Real.exp (-lam * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M))) := by
    ext v; rw [iterDet_def]; ring_nf
  rw [hfn]
  exact ((contDiffAt_const.mul hκ).mul (hEp.add hEm)).add (contDiffAt_const.mul (hEp.sub hEm))

private lemma contDiffAt_iterF₁ {Q f lam M a ε β b F U u : ℝ}
    (hM : 0 < M) (hA : 0 < a * ε ^ 2 + F * b * ε * u)
    (hdet : iterDet M a ε β b f lam (F * b * ε * u) ≠ 0) :
    ContDiffAt ℝ ⊤ (fun v ↦ iterF₁ Q f lam M a ε β b U (F * b * ε * v)) u := by
  have hA_cont : ContDiffAt ℝ ⊤ (fun v : ℝ ↦ a * ε ^ 2 + F * b * ε * v) u := by fun_prop
  have hκ := contDiffAt_iterKappa hM hA
  have hEp := contDiffAt_iterExp (a := a) (b := b) (F := F) lam u hM hA
  have hnum : ContDiffAt ℝ ⊤ (fun v : ℝ ↦
      (f / Real.log (f * (1 - lam) + 1) - ε * β * b) *
        (1 - Real.exp (lam * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M))) /
        (a * ε ^ 2 + F * b * ε * v) -
      M * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M) *
        Real.exp (lam * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M)) /
        (a * ε ^ 2 + F * b * ε * v) -
      (f * U + Q * (1 - lam)) / Real.log (f * (1 - lam) + 1) + Q / f) u :=
    ((((contDiffAt_const.mul (contDiffAt_const.sub hEp)).div hA_cont hA.ne').sub
      (((contDiffAt_const.mul hκ).mul hEp).div hA_cont hA.ne')).sub
      contDiffAt_const).add contDiffAt_const
  have hfn : (fun v : ℝ ↦ iterF₁ Q f lam M a ε β b U (F * b * ε * v)) = fun v : ℝ ↦
      ((f / Real.log (f * (1 - lam) + 1) - ε * β * b) *
          (1 - Real.exp (lam * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M))) /
          (a * ε ^ 2 + F * b * ε * v) -
        M * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M) *
          Real.exp (lam * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M)) /
          (a * ε ^ 2 + F * b * ε * v) -
        (f * U + Q * (1 - lam)) / Real.log (f * (1 - lam) + 1) + Q / f) /
        iterDet M a ε β b f lam (F * b * ε * v) := by
    ext v; rw [iterF₁_def]; ring_nf
  rw [hfn]
  exact hnum.div (contDiffAt_iterDet hM hA) hdet

/-- Smoothness (`C ^ ∞` analyticity in `u`) of `iterPorousMap` at any point `u` where
`0 < M`, `0 < a ε ^ 2 + F b ε u`, and `iterDet ≠ 0`. -/
theorem contDiffAt_iterPorousMap {Q f lam M a ε β b F U y u : ℝ}
    (hM : 0 < M) (hA : 0 < a * ε ^ 2 + F * b * ε * u)
    (hdet : iterDet M a ε β b f lam (F * b * ε * u) ≠ 0) :
    ContDiffAt ℝ ⊤ (fun v ↦ iterPorousMap Q f lam M a ε β b F U y v) u := by
  have hA_cont : ContDiffAt ℝ ⊤ (fun v : ℝ ↦ a * ε ^ 2 + F * b * ε * v) u := by fun_prop
  have hF₁ := contDiffAt_iterF₁ (Q := Q) (U := U) hM hA hdet
  have hF₂ : ContDiffAt ℝ ⊤ (fun v : ℝ ↦ iterF₂ Q f lam M a ε β b U (F * b * ε * v)) u := by
    have hfn : (fun v : ℝ ↦ iterF₂ Q f lam M a ε β b U (F * b * ε * v)) = fun v : ℝ ↦
        -iterF₁ Q f lam M a ε β b U (F * b * ε * v) - 1 / (a * ε ^ 2 + F * b * ε * v) := by
      ext v; exact iterF₂_def Q f lam M a ε β b U (F * b * ε * v)
    rw [hfn]
    exact hF₁.neg.sub (contDiffAt_const.div hA_cont hA.ne')
  have hEp := contDiffAt_iterExp (a := a) (b := b) (F := F) y u hM hA
  have hEm := contDiffAt_iterExp (a := a) (b := b) (F := F) (-y) u hM hA
  have hfn : (fun v : ℝ ↦ iterPorousMap Q f lam M a ε β b F U y v) = fun v : ℝ ↦
      iterF₂ Q f lam M a ε β b U (F * b * ε * v) *
        Real.exp (y * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M)) +
      iterF₁ Q f lam M a ε β b U (F * b * ε * v) *
        Real.exp (-y * Real.sqrt ((a * ε ^ 2 + F * b * ε * v) / M)) +
      1 / (a * ε ^ 2 + F * b * ε * v) := by
    ext v; rw [iterPorousMap_def, iterPorousProfile_def]; ring_nf
  rw [hfn]
  exact ((hF₂.mul hEp).add (hF₁.mul hEm)).add (contDiffAt_const.div hA_cont hA.ne')

/-- Smoothness (`C ^ ∞` analyticity in `u`) of `iterFluidMap` at any point `u` where
`0 < M`, `0 < a ε ^ 2 + F b ε u`, and `iterDet ≠ 0`. -/
theorem contDiffAt_iterFluidMap {Q f lam M a ε β b F U y u : ℝ}
    (hM : 0 < M) (hA : 0 < a * ε ^ 2 + F * b * ε * u)
    (hdet : iterDet M a ε β b f lam (F * b * ε * u) ≠ 0) :
    ContDiffAt ℝ ⊤ (fun v ↦ iterFluidMap Q f lam M a ε β b F U y v) u := by
  have hlam := contDiffAt_iterPorousMap (Q := Q) (U := U) (y := lam) hM hA hdet
  have hE₂ : ContDiffAt ℝ ⊤ (fun v : ℝ ↦ iterE₂ Q f lam M a ε β b U (F * b * ε * v)) u := by
    have hfn : (fun v : ℝ ↦ iterE₂ Q f lam M a ε β b U (F * b * ε * v)) = fun v : ℝ ↦
        iterPorousMap Q f lam M a ε β b F U lam v + Q * lam / f := by
      ext v; rw [iterE₂_def, iterPorousMap_def]
    rw [hfn]
    exact hlam.add contDiffAt_const
  have hE₁ : ContDiffAt ℝ ⊤ (fun v : ℝ ↦ iterE₁ Q f lam M a ε β b U (F * b * ε * v)) u := by
    have hfn : (fun v : ℝ ↦ iterE₁ Q f lam M a ε β b U (F * b * ε * v)) = fun v : ℝ ↦
        (f / Real.log (f * (1 - lam) + 1)) *
          (U - iterPorousMap Q f lam M a ε β b F U lam v + Q * (1 - lam) / f) +
          Q * lam - Q / f := by
      ext v; rw [iterE₁_def, iterPorousMap_def]
    rw [hfn]
    exact ((contDiffAt_const.mul ((contDiffAt_const.sub hlam).add contDiffAt_const)).add
      contDiffAt_const).sub contDiffAt_const
  have hfn : (fun v : ℝ ↦ iterFluidMap Q f lam M a ε β b F U y v) = fun v : ℝ ↦
      -Q * y / f - (Real.log (f * (y - lam) + 1) / f) *
        (Q * lam - iterE₁ Q f lam M a ε β b U (F * b * ε * v) - Q / f) +
        iterE₂ Q f lam M a ε β b U (F * b * ε * v) := by
    ext v; rw [iterFluidMap_def, iterFluidProfile_def]
  rw [hfn]
  exact (contDiffAt_const.sub
    (contDiffAt_const.mul ((contDiffAt_const.sub hE₁).sub contDiffAt_const))).add hE₂

/-! ### Fixed-Point Iteration and Banach Contraction Convergence -/

/-- Pointwise fixed-point iteration `u_{n+1}(y) = T y (u_n(y))` starting from `u₀ : ℝ → ℝ`. -/
def iterIterate (T : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, y => u₀ y
  | n + 1, y => T y (iterIterate T u₀ n y)

/-- Base-case evaluation lemma for `iterIterate`. -/
@[simp, grind =]
theorem iterIterate_zero (T : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (y : ℝ) :
    iterIterate T u₀ 0 y = u₀ y := rfl

/-- Inductive-step evaluation lemma for `iterIterate`. -/
@[simp, grind =]
theorem iterIterate_succ (T : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    iterIterate T u₀ (n + 1) y = T y (iterIterate T u₀ n y) := rfl

/-- Identification of `iterIterate T u₀ n y` with `(T y)^[n] (u₀ y)`. -/
theorem iterIterate_eq_iterate (T : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    iterIterate T u₀ n y = (T y)^[n] (u₀ y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterIterate_succ, Function.iterate_succ_apply', ih]

private lemma abs_sub_le_of_deriv_Icc {g : ℝ → ℝ} {q a b : ℝ} (hab : a < b)
    (hdiff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, |deriv g u| ≤ q)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |g b - g a| ≤ q * (b - a) := by
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.1 hb.2
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hab
    (hdiff.continuousOn.mono hsub) (hdiff.mono (Set.Ioo_subset_Icc_self.trans hsub))
  have hderiv_c : |deriv g c| ≤ q := hderiv c (hsub (Set.Ioo_subset_Icc_self hc))
  have hba : 0 < b - a := sub_pos.2 hab
  rwa [hslope, abs_div, abs_of_pos hba, div_le_iff₀ hba] at hderiv_c

private lemma lipschitzOnWith_Icc_of_deriv {g : ℝ → ℝ} {q : ℝ} (hq0 : 0 ≤ q)
    (hdiff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, |deriv g u| ≤ q) :
    LipschitzOnWith (⟨q, hq0⟩ : NNReal) g (Set.Icc (0 : ℝ) 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm x y, abs_of_pos (sub_pos.2 hlt), abs_sub_comm (g x) (g y)]
    exact abs_sub_le_of_deriv_Icc hlt hdiff hderiv hx hy
  · simp
  · rw [abs_of_pos (sub_pos.2 hgt)]
    exact abs_sub_le_of_deriv_Icc hgt hdiff hderiv hy hx

private lemma iter_contraction_convergence_core
    {I : Set ℝ} {T : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hmaps : ∀ y ∈ I, ∀ u ∈ Set.Icc (0 : ℝ) 1, T y u ∈ Set.Icc 0 1)
    (hlip : ∀ y ∈ I, LipschitzOnWith (⟨q, hq0⟩ : NNReal) (T y) (Set.Icc 0 1))
    (hu₀ : ∀ y ∈ I, u₀ y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ uStar : ℝ → ℝ,
      (∀ y ∈ I, uStar y ∈ Set.Icc (0 : ℝ) 1 ∧ T y (uStar y) = uStar y ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, T y v = v → v = uStar y) ∧
      (∀ y ∈ I, ∀ n : ℕ,
        |iterIterate T u₀ n y - uStar y| ≤ q ^ n * |u₀ y - uStar y| ∧
        |iterIterate T u₀ n y - uStar y| ≤ q ^ n ∧
        |iterIterate T u₀ (n + 1) y - uStar y| ≤
          (q / (1 - q)) * |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| ∧
        (q ≤ 1 / 2 →
          |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| < (10 : ℝ) ^ (-5 : ℤ) →
          |iterIterate T u₀ (n + 1) y - uStar y| < (10 : ℝ) ^ (-5 : ℤ))) := by
  classical
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  have : Nonempty ↥S := ⟨⟨0, Set.left_mem_Icc.2 zero_le_one⟩⟩
  have : CompleteSpace ↥S := isClosed_Icc.isComplete.completeSpace_coe
  have hq_nn : (⟨q, hq0⟩ : NNReal) < 1 := hq1
  let step : ∀ y ∈ I, ↥S → ↥S := fun y hy u ↦ ⟨T y u.1, hmaps y hy u.1 u.2⟩
  have hcontract : ∀ (y : ℝ) (hy : y ∈ I),
      ContractingWith (⟨q, hq0⟩ : NNReal) (step y hy) :=
    fun y hy ↦ ⟨hq_nn, fun (u v : ↥S) ↦ hlip y hy u.2 v.2⟩
  let uStar : ℝ → ℝ := fun y ↦
    if hy : y ∈ I then ((hcontract y hy).fixedPoint (step y hy)).1 else 0
  have huStar_spec : ∀ (y : ℝ) (hy : y ∈ I),
      uStar y ∈ S ∧ T y (uStar y) = uStar y ∧ ∀ v ∈ S, T y v = v → v = uStar y := by
    intro y hy
    have huStar_eq : uStar y = ((hcontract y hy).fixedPoint (step y hy)).1 := by
      simp only [uStar, hy, ↓reduceDIte]
    have huStar_mem : uStar y ∈ S := by
      rw [huStar_eq]; exact ((hcontract y hy).fixedPoint (step y hy)).2
    have hfp : T y (uStar y) = uStar y := by
      rw [huStar_eq]; exact Subtype.ext_iff.1 (hcontract y hy).fixedPoint_isFixedPt
    refine ⟨huStar_mem, hfp, fun v hv hTv ↦ ?_⟩
    rw [huStar_eq]
    exact congrArg Subtype.val
      ((hcontract y hy).fixedPoint_unique (x := ⟨v, hv⟩) (Subtype.ext hTv))
  refine ⟨uStar, huStar_spec, fun y hy ↦ ?_⟩
  rcases huStar_spec y hy with ⟨huStar_mem, hfp, _⟩
  have hmem : ∀ m : ℕ, iterIterate T u₀ m y ∈ S := fun m ↦ by
    induction m with | zero => exact hu₀ y hy | succ m ihm => exact hmaps y hy _ ihm
  have hstep : ∀ m : ℕ,
      |iterIterate T u₀ (m + 1) y - uStar y| ≤ q * |iterIterate T u₀ m y - uStar y| := fun m ↦ by
    rw [iterIterate_succ, ← Real.dist_eq, ← Real.dist_eq]
    calc dist (T y (iterIterate T u₀ m y)) (uStar y)
        = dist (T y (iterIterate T u₀ m y)) (T y (uStar y)) := by rw [hfp]
      _ ≤ q * dist (iterIterate T u₀ m y) (uStar y) :=
        (hlip y hy).dist_le_mul (iterIterate T u₀ m y) (hmem m) (uStar y) huStar_mem
  have hgeom : ∀ m : ℕ, |iterIterate T u₀ m y - uStar y| ≤ q ^ m * |u₀ y - uStar y| := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      calc |iterIterate T u₀ (m + 1) y - uStar y|
          ≤ q * |iterIterate T u₀ m y - uStar y| := hstep m
        _ ≤ q * (q ^ m * |u₀ y - uStar y|) := mul_le_mul_of_nonneg_left ihm hq0
        _ = q ^ (m + 1) * |u₀ y - uStar y| := by ring
  intro n
  have hgeom_n := hgeom n
  have hdiff_le : |u₀ y - uStar y| ≤ 1 := by
    rcases hu₀ y hy with ⟨_, _⟩; rcases huStar_mem with ⟨_, _⟩
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hunif_n : |iterIterate T u₀ n y - uStar y| ≤ q ^ n :=
    hgeom_n.trans (mul_le_of_le_one_right (pow_nonneg hq0 n) hdiff_le)
  have hapost_n : |iterIterate T u₀ (n + 1) y - uStar y| ≤
      (q / (1 - q)) * |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| := by
    have htri : |iterIterate T u₀ n y - uStar y| ≤
        |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| +
          |iterIterate T u₀ (n + 1) y - uStar y| := by
      rw [abs_sub_comm (iterIterate T u₀ (n + 1) y) (iterIterate T u₀ n y)]
      exact abs_sub_le (iterIterate T u₀ n y) (iterIterate T u₀ (n + 1) y) (uStar y)
    have hstep_n := hstep n
    have h1q : 0 < 1 - q := sub_pos.2 hq1
    rw [div_mul_eq_mul_div, le_div_iff₀ h1q]
    nlinarith
  refine ⟨hgeom_n, hunif_n, hapost_n, fun _ hstop ↦ ?_⟩
  have hq_div_le : q / (1 - q) ≤ 1 := (div_le_one (sub_pos.2 hq1)).2 (by linarith)
  calc |iterIterate T u₀ (n + 1) y - uStar y|
      ≤ (q / (1 - q)) * |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| := hapost_n
    _ ≤ 1 * |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| :=
      mul_le_mul_of_nonneg_right hq_div_le (abs_nonneg _)
    _ = |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| := one_mul _
    _ < (10 : ℝ) ^ (-5 : ℤ) := hstop

/-- Banach contraction convergence theorem for `u_{n+1}(y) = T y (u_n(y))` on `[0, 1]`:
proves existence and uniqueness of `uStar y ∈ [0, 1]`, geometric convergence
`|u_n(y) - uStar(y)| ≤ q ^ n |u₀(y) - uStar(y)|`, uniform bound `|u_n(y) - uStar(y)| ≤ q ^ n`,
and the a posteriori stopping bound `< 10 ^ (-5)` when `q ≤ 1 / 2`. -/
theorem iter_contraction_convergence
    {I : Set ℝ} {T : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hmaps : ∀ y ∈ I, ∀ u ∈ Set.Icc (0 : ℝ) 1, T y u ∈ Set.Icc 0 1)
    (hdiff : ∀ y ∈ I, DifferentiableOn ℝ (T y) (Set.Icc 0 1))
    (hderiv : ∀ y ∈ I, ∀ u ∈ Set.Icc (0 : ℝ) 1, |deriv (T y) u| ≤ q)
    (hu₀ : ∀ y ∈ I, u₀ y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ uStar : ℝ → ℝ,
      (∀ y ∈ I, uStar y ∈ Set.Icc (0 : ℝ) 1 ∧ T y (uStar y) = uStar y ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, T y v = v → v = uStar y) ∧
      (∀ y ∈ I, ∀ n : ℕ,
        |iterIterate T u₀ n y - uStar y| ≤ q ^ n * |u₀ y - uStar y| ∧
        |iterIterate T u₀ n y - uStar y| ≤ q ^ n ∧
        |iterIterate T u₀ (n + 1) y - uStar y| ≤
          (q / (1 - q)) * |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| ∧
        (q ≤ 1 / 2 →
          |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| < (10 : ℝ) ^ (-5 : ℤ) →
          |iterIterate T u₀ (n + 1) y - uStar y| < (10 : ℝ) ^ (-5 : ℤ))) :=
  iter_contraction_convergence_core hq0 hq1 hmaps
    (fun y hy ↦ lipschitzOnWith_Icc_of_deriv hq0 (hdiff y hy) (hderiv y hy)) hu₀

/-- Variant of `iter_contraction_convergence` using explicit `HasDerivAt` derivatives. -/
theorem iter_contraction_convergence_of_hasDerivAt
    {I : Set ℝ} {T dT : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hmaps : ∀ y ∈ I, ∀ u ∈ Set.Icc (0 : ℝ) 1, T y u ∈ Set.Icc 0 1)
    (hderiv : ∀ y ∈ I, ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (T y) (dT y u) u)
    (hbound : ∀ y ∈ I, ∀ u ∈ Set.Icc (0 : ℝ) 1, |dT y u| ≤ q)
    (hu₀ : ∀ y ∈ I, u₀ y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ uStar : ℝ → ℝ,
      (∀ y ∈ I, uStar y ∈ Set.Icc (0 : ℝ) 1 ∧ T y (uStar y) = uStar y ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, T y v = v → v = uStar y) ∧
      (∀ y ∈ I, ∀ n : ℕ,
        |iterIterate T u₀ n y - uStar y| ≤ q ^ n * |u₀ y - uStar y| ∧
        |iterIterate T u₀ n y - uStar y| ≤ q ^ n ∧
        |iterIterate T u₀ (n + 1) y - uStar y| ≤
          (q / (1 - q)) * |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| ∧
        (q ≤ 1 / 2 →
          |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| < (10 : ℝ) ^ (-5 : ℤ) →
          |iterIterate T u₀ (n + 1) y - uStar y| < (10 : ℝ) ^ (-5 : ℤ))) :=
  iter_contraction_convergence hq0 hq1 hmaps
    (fun y hy u hu ↦ (hderiv y hy u hu).differentiableAt.differentiableWithinAt)
    (fun y hy u hu ↦ by rw [(hderiv y hy u hu).deriv]; exact hbound y hy u hu)
    hu₀

/-! ### Figure 1 Benchmark Non-Vacuity Witness -/

/-- Non-vacuity witness on the Figure 1 benchmark parameter set
(`Q = 1, M = 1, f = 1, β = 1 / 2, K = 1, φ = 0, λ = 1 / 2, F = 10, Da = 1 / 100, U = 1`,
giving `a = 1, b = 1, ε = 10`): verifies strict positivity of `iterDet` for all `u ∈ [0, 1]`,
`C ^ ∞` smoothness in `u` of `iterPorousMap` and `iterFluidMap` on `[0, 1]`, coupled wall and
Ochoa-Tapia interface conditions, and linearized porous and fluid ODEs. -/
theorem fig1_iterative_nonvacuity_witness :
    let Q : ℝ := 1
    let M : ℝ := 1
    let f : ℝ := 1
    let β : ℝ := 1 / 2
    let K : ℝ := 1
    let φ : ℝ := 0
    let lam : ℝ := 1 / 2
    let F : ℝ := 10
    let Da : ℝ := 1 / 100
    let U : ℝ := 1
    let a : ℝ := Real.sin φ ^ 2 + K * Real.cos φ ^ 2
    let b : ℝ := Real.sin φ ^ 2 + Real.sqrt K * Real.cos φ ^ 2
    let ε : ℝ := 1 / Real.sqrt Da
    (a = 1 ∧ b = 1 ∧ ε = 10) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < iterDet M a ε β b f lam (F * b * ε * u)) ∧
    (∀ y : ℝ, ContDiffOn ℝ ⊤
      (fun u ↦ iterPorousMap Q f lam M a ε β b F U y u) (Set.Icc (0 : ℝ) 1)) ∧
    (∀ y : ℝ, ContDiffOn ℝ ⊤
      (fun u ↦ iterFluidMap Q f lam M a ε β b F U y u) (Set.Icc (0 : ℝ) 1)) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      let u_p := fun t ↦ iterPorousMap Q f lam M a ε β b F U t u
      let u_f := fun t ↦ iterFluidMap Q f lam M a ε β b F U t u
      u_p 0 = 0 ∧
      u_f lam = u_p lam ∧
      M * deriv u_p lam - deriv u_f lam = ε * β * b * u_p lam ∧
      u_f 1 = U ∧
      (∀ y : ℝ, iterLinearPorousOp M a ε (F * b * ε * u) u_p y = 0) ∧
      (∀ y ∈ Set.Icc lam 1,
        deriv (fun t ↦ (1 + f * (t - lam)) * deriv u_f t) y + Q = 0)) := by
  dsimp only
  have ha : Real.sin 0 ^ 2 + (1 : ℝ) * Real.cos 0 ^ 2 = 1 := by
    rw [Real.sin_zero, Real.cos_zero]; norm_num
  have hb : Real.sin 0 ^ 2 + Real.sqrt 1 * Real.cos 0 ^ 2 = 1 := by
    rw [Real.sin_zero, Real.cos_zero, Real.sqrt_one]; norm_num
  have hε : (1 : ℝ) / Real.sqrt (1 / 100) = 10 := by
    have hsq : Real.sqrt ((1 : ℝ) / 100) = 1 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]; norm_num
    rw [hsq]; norm_num
  rw [ha, hb, hε]
  have hA_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) < 1 * 10 ^ 2 + 10 * 1 * 10 * u := fun u hu ↦ by
    linarith [hu.1]
  have hL_pos : (0 : ℝ) < Real.log ((1 : ℝ) * (1 - 1 / 2) + 1) := by
    rw [show (1 : ℝ) * (1 - 1 / 2) + 1 = 3 / 2 by norm_num]
    exact Real.log_pos (by norm_num)
  have hdet_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < iterDet 1 1 10 (1 / 2) 1 1 (1 / 2) (10 * 1 * 10 * u) := by
    intro u hu
    refine iterDet_pos one_pos (hA_pos u hu) (by norm_num) (by norm_num) one_pos ?_
    have h100 : (10 : ℝ) ≤ Real.sqrt ((1 * 10 ^ 2 + 10 * 1 * 10 * u) / 1) := by
      have hge : (10 : ℝ) ^ 2 ≤ (1 * 10 ^ 2 + 10 * 1 * 10 * u) / 1 := by linarith [hu.1]
      exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)).symm.trans_le (Real.sqrt_le_sqrt hge)
    have hdiv_pos : 0 < (1 : ℝ) / Real.log ((1 : ℝ) * (1 - 1 / 2) + 1) :=
      div_pos one_pos hL_pos
    linarith
  refine ⟨⟨rfl, rfl, rfl⟩, hdet_pos, ?_, ?_, ?_⟩
  · intro y u hu
    exact (contDiffAt_iterPorousMap one_pos (hA_pos u hu)
      (hdet_pos u hu).ne').contDiffWithinAt
  · intro y u hu
    exact (contDiffAt_iterFluidMap one_pos (hA_pos u hu)
      (hdet_pos u hu).ne').contDiffWithinAt
  · intro u hu
    obtain ⟨h0, hlam, hjump, h1⟩ := iterMap_boundaryConds (Q := 1) (U := 1)
      (hA_pos u hu).ne' one_ne_zero hL_pos.ne' (hdet_pos u hu).ne'
    refine ⟨h0, hlam, hjump, h1, fun y ↦ iterPorousMap_ode one_pos (hA_pos u hu) y,
      fun y hy ↦ iterFluidMap_ode one_ne_zero (by linarith [hy.1] : 0 < (1 : ℝ) * (y - 1 / 2) + 1)⟩

end Papers.arxiv_2510_08745
