module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, E. P. Yukalova, D. Sornette,
   "Self-Similar Bridge between Regular and Critical Regions", arXiv:2503.23386 (v1),
   https://arxiv.org/abs/2503.23386v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Self-Similar Approximation Theory and Factor Approximants

Formalization of the first half of Section 2 ("Self-Similar Approximation Theory", Steps 1–6 and
Equations `\label{A1}`–`\label{A3}`) of V. I. Yukalov, E. P. Yukalova, and D. Sornette,
*Self-Similar Bridge between Regular and Critical Regions* (`arXiv:2503.23386v1`).

## Main declarations

- `fractalTransform`, `fractalTransform_zero`, `fractalTransform_succ`, `fractalTransform_pos`,
  `fractalTransform_pos_of_nonneg`: the fractal transformation implanting control exponents and
  scale parameters, with positivity and recursive properties.
- `IsApproxCascade`, `isApproxCascade_iff`, `isApproxCascade_iterate_succ`,
  `isApproxCascade_iterate`, `isApproxCascade_fixed`: discrete-time approximation cascade semigroup
  law, iteration formula, and fixed-point invariance.
- `IsApproxFlow`, `isApproxFlow_iff`, `cascadeOfFlow`, `cascadeOfFlow_def`, `cascadeOfFlow_apply`,
  `isApproxCascade_cascadeOfFlow`, `lie_ode_of_isApproxFlow`, `scalingFlow`, `scalingFlow_apply`,
  `isApproxFlow_scalingFlow`, `hasDerivAt_scalingFlow`, `scalingFlow_ode_unique`,
  `scalingFlow_fixed_iff`: continuous-time approximation flow semigroup, cascade embedding, Lie
  generator differential equation, and explicit scaling-flow instantiation.
- `truncatedExpansionPoly`, `truncatedExpansion`, `truncatedExpansion_def`,
  `truncatedExpansion_apply`, `truncatedExpansion_eq_sum`, `coeff_truncatedExpansionPoly`,
  `iteratedDeriv_truncatedExpansion_zero`: truncated small-variable polynomial expansion and its
  Maclaurin coefficients.
- `factorCount`, `factorCount_two_mul`, `factorCount_two_mul_add_one`, `factorApproximant`,
  `factorApproximant_def`, `factorApproximant_apply`, `factorApproximant_zero_arg`,
  `factorApproximant_one`, `factorApproximantOrder`, `factorApproximantOrder_def`,
  `factorApproximantOrder_apply`, `contDiffOn_factorApproximant`,
  `contDiffAt_factorApproximant_zero`, `continuousAt_iteratedDeriv_factorApproximant_zero`,
  `trainingCondition_iff`, `iteratedDeriv_factorApproximantOrder_eq_truncatedExpansion`:
  self-similar factor approximants, smoothness at the origin, and equivalence between limiting
  and pointwise Maclaurin training conditions.

## Source correspondence

- Steps 1–6 (fractal transform, approximation cascade, approximation flow, and Lie differential
  equation): `fractalTransform`, `IsApproxCascade`, `isApproxCascade_iterate`,
  `isApproxCascade_fixed`, `IsApproxFlow`, `cascadeOfFlow`, `isApproxCascade_cascadeOfFlow`,
  `lie_ode_of_isApproxFlow`, `scalingFlow`.
- Equation `\label{A1}`: `truncatedExpansionPoly`, `truncatedExpansion`,
  `truncatedExpansion_eq_sum`, `coeff_truncatedExpansionPoly`,
  `iteratedDeriv_truncatedExpansion_zero`.
- Equation `\label{A2}`: `factorCount`, `factorApproximant`, `factorApproximantOrder`.
- Equation `\label{A3}`: `contDiffAt_factorApproximant_zero`, `trainingCondition_iff`,
  `iteratedDeriv_factorApproximantOrder_eq_truncatedExpansion`.

## Formalization Notes

In Equation `\label{A2}` (`self_sim_bridge_Arxiv.tex`, lines 275–281), the piecewise definition of
`N_k` lists `k = 3, 4, ...` rather than `k = 3, 5, ...` for the odd branch `(k + 1) / 2`;
`factorCount` uses `k / 2` for even `k` and `(k + 1) / 2` for odd `k`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2503_23386

/-! ### Fractal Transform, Approximation Cascade, Flow Semigroup, and Lie ODE -/

/-- The `k`-factor fractal transformation implanting scale parameters `b` and exponents `n`. -/
noncomputable def fractalTransform (k : ℕ) (b n : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range k, x ^ (-n j) * (1 + b j * x)

/-- At order zero, the fractal transformation reduces to `1`. -/
@[simp]
theorem fractalTransform_zero (b n : ℕ → ℝ) (x : ℝ) :
    fractalTransform 0 b n x = 1 := by
  simp [fractalTransform]

/-- Recursive step of the fractal transformation from order `k` to `k + 1`. -/
theorem fractalTransform_succ (k : ℕ) (b n : ℕ → ℝ) (x : ℝ) :
    fractalTransform (k + 1) b n x =
      fractalTransform k b n x * (x ^ (-n k) * (1 + b k * x)) := by
  simp [fractalTransform, Finset.prod_range_succ]

/-- Positivity of the fractal transformation for positive `x` when every linear factor
`1 + b j * x` is strictly positive. -/
theorem fractalTransform_pos {k : ℕ} {b n : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (hb : ∀ j < k, 0 < 1 + b j * x) : 0 < fractalTransform k b n x := by
  refine Finset.prod_pos fun j hj ↦ ?_
  exact mul_pos (Real.rpow_pos_of_pos hx (-n j)) (hb j (Finset.mem_range.mp hj))

/-- Positivity of the fractal transformation for positive `x` and nonnegative parameters `b`. -/
theorem fractalTransform_pos_of_nonneg {k : ℕ} {b n : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (hb : ∀ j < k, 0 ≤ b j) : 0 < fractalTransform k b n x :=
  fractalTransform_pos hx fun j hj ↦ add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (hb j hj) hx.le)

/-- Discrete-time approximation cascade semigroup property on function space. -/
def IsApproxCascade (y : ℕ → (ℝ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ k p f x, y (k + p) f x = y k (y p f) x

/-- Characterization of `IsApproxCascade`. -/
@[simp]
theorem isApproxCascade_iff (y : ℕ → (ℝ → ℝ) → (ℝ → ℝ)) :
    IsApproxCascade y ↔ ∀ k p f x, y (k + p) f x = y k (y p f) x :=
  Iff.rfl

/-- Every positive step of an approximation cascade is the corresponding iterate of `y 1`. -/
theorem isApproxCascade_iterate_succ {y : ℕ → (ℝ → ℝ) → (ℝ → ℝ)} (hy : IsApproxCascade y)
    (k : ℕ) (f : ℝ → ℝ) : y (k + 1) f = (y 1)^[k + 1] f := by
  induction k with
  | zero =>
    ext x
    rfl
  | succ k ih =>
    ext x
    rw [show k + 1 + 1 = 1 + (k + 1) by omega, hy 1 (k + 1) f x, ih,
      ← Function.iterate_succ_apply' (y 1) (k + 1) f, add_comm 1 (k + 1)]

/-- If `y 0` acts as the identity, then every step `y k` of an approximation cascade equals the
`k`-th iterate of `y 1`. -/
theorem isApproxCascade_iterate {y : ℕ → (ℝ → ℝ) → (ℝ → ℝ)} (hy : IsApproxCascade y)
    (h0 : ∀ f x, y 0 f x = f x) (k : ℕ) (f : ℝ → ℝ) : y k f = (y 1)^[k] f := by
  cases k with
  | zero =>
    ext x
    exact h0 f x
  | succ k =>
    exact isApproxCascade_iterate_succ hy k f

/-- Fixed-point invariance along an approximation cascade: any fixed point of `y 1` is preserved
by `y k` for all `k : ℕ`. -/
theorem isApproxCascade_fixed {y : ℕ → (ℝ → ℝ) → (ℝ → ℝ)} (hy : IsApproxCascade y)
    {f : ℝ → ℝ} (hf : y 1 f = f) (k : ℕ) : y k f = f := by
  induction k with
  | zero =>
    ext x
    calc
      y 0 f x = y 0 (y 1 f) x := by rw [hf]
      _ = y (0 + 1) f x := (hy 0 1 f x).symm
      _ = y 1 f x := by simp
      _ = f x := by rw [hf]
  | succ k ih =>
    ext x
    calc
      y (k + 1) f x = y (1 + k) f x := by rw [add_comm]
      _ = y 1 (y k f) x := hy 1 k f x
      _ = y 1 f x := by rw [ih]
      _ = f x := by rw [hf]

/-- Continuous-time approximation flow semigroup law. -/
def IsApproxFlow (Y : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, Y 0 x = x) ∧ (∀ t t' x, Y (t + t') x = Y t (Y t' x))

/-- Characterization of `IsApproxFlow`. -/
@[simp]
theorem isApproxFlow_iff (Y : ℝ → ℝ → ℝ) :
    IsApproxFlow Y ↔ (∀ x, Y 0 x = x) ∧ (∀ t t' x, Y (t + t') x = Y t (Y t' x)) :=
  Iff.rfl

/-- Discrete cascade obtained by restricting a continuous-time flow `Y` to `k : ℕ`. -/
def cascadeOfFlow {α : Type*} (Y : ℝ → α → α) (k : ℕ) (f : α) : α :=
  Y (k : ℝ) f

/-- Definitional equality for `cascadeOfFlow`. -/
theorem cascadeOfFlow_def {α : Type*} (Y : ℝ → α → α) (k : ℕ) (f : α) :
    cascadeOfFlow Y k f = Y (k : ℝ) f :=
  rfl

/-- Evaluation formula for `cascadeOfFlow`. -/
@[simp, grind =]
theorem cascadeOfFlow_apply {α : Type*} (Y : ℝ → α → α) (k : ℕ) (f : α) :
    cascadeOfFlow Y k f = Y (k : ℝ) f :=
  rfl

/-- Every continuous-time function-space flow satisfying `Y (t + t') f = Y t (Y t' f)` embeds a
discrete-time approximation cascade `cascadeOfFlow Y`. -/
theorem isApproxCascade_cascadeOfFlow {Y : ℝ → (ℝ → ℝ) → (ℝ → ℝ)}
    (hsemi : ∀ t t' f x, Y (t + t') f x = Y t (Y t' f) x) :
    IsApproxCascade (cascadeOfFlow Y) := by
  intro k p f x
  simp only [cascadeOfFlow_apply, Nat.cast_add]
  exact hsemi (k : ℝ) (p : ℝ) f x

/-- Lie generator differential equation: if `Y` is an approximation flow with infinitesimal
generator `G` at `t = 0`, then `s ↦ Y s x` satisfies `d/ds Y s x = G (Y t x)` at every `t`. -/
theorem lie_ode_of_isApproxFlow {Y : ℝ → ℝ → ℝ} {G : ℝ → ℝ} (hY : IsApproxFlow Y)
    (hG : ∀ u, HasDerivAt (fun s ↦ Y s u) (G u) 0) (t x : ℝ) :
    HasDerivAt (fun s ↦ Y s x) (G (Y t x)) t := by
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hcomp : HasDerivAt (fun s ↦ Y (s - t) (Y t x)) (G (Y t x) * 1) t :=
    (hG (Y t x)).comp_of_eq t hshift (sub_self t).symm
  have heq : (fun s : ℝ ↦ Y (s - t) (Y t x)) = fun s : ℝ ↦ Y s x := by
    ext s
    rw [← hY.2 (s - t) t x, sub_add_cancel]
  rw [heq, mul_one] at hcomp
  exact hcomp

/-- Explicit linear scaling flow `Y(t, x) = x * exp(r * t)` generated by `G(u) = r * u`. -/
noncomputable def scalingFlow (r t x : ℝ) : ℝ :=
  x * Real.exp (r * t)

/-- Evaluation formula for `scalingFlow`. -/
@[simp]
theorem scalingFlow_apply (r t x : ℝ) :
    scalingFlow r t x = x * Real.exp (r * t) := by
  rw [scalingFlow]

/-- `scalingFlow r` satisfies the continuous-time approximation flow semigroup laws. -/
theorem isApproxFlow_scalingFlow (r : ℝ) : IsApproxFlow (scalingFlow r) := by
  refine ⟨fun x ↦ by simp [scalingFlow], fun t t' x ↦ ?_⟩
  simp only [scalingFlow]
  rw [mul_add, add_comm (r * t) (r * t'), Real.exp_add]
  ring

/-- `scalingFlow r` satisfies the Lie generator ODE
`d/ds (scalingFlow r s x) = r * scalingFlow r t x`. -/
theorem hasDerivAt_scalingFlow (r t x : ℝ) :
    HasDerivAt (fun s ↦ scalingFlow r s x) (r * scalingFlow r t x) t := by
  refine lie_ode_of_isApproxFlow (isApproxFlow_scalingFlow r) (fun u ↦ ?_) t x
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (Real.exp (r * 0) * r) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul r |>.exp
  have hmul : HasDerivAt (fun s : ℝ ↦ u * Real.exp (r * s)) (u * (Real.exp (r * 0) * r)) 0 :=
    hexp.const_mul u
  convert hmul using 1
  · simp [scalingFlow]
  · simp only [mul_zero, Real.exp_zero]
    ring

/-- Uniqueness of solutions to the linear Lie ODE `f'(t) = r * f(t)` with `f(0) = x`. -/
theorem scalingFlow_ode_unique {f : ℝ → ℝ} {r x : ℝ} (h0 : f 0 = x)
    (hderiv : ∀ t, HasDerivAt f (r * f t) t) (t : ℝ) :
    f t = scalingFlow r t x := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (-r * s)
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * u)) (Real.exp (-r * s) * (-r)) s := by
      simpa using (hasDerivAt_id s).const_mul (-r) |>.exp
    have hprod := (hderiv s).mul hexp
    convert hprod using 1
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  simp only [g, mul_zero, Real.exp_zero, mul_one, h0] at hconst
  calc
    f t = f t * Real.exp (-r * t) * Real.exp (r * t) := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ = x * Real.exp (r * t) := by rw [hconst]

/-- For nonzero rate `r` and nonzero time `t`, `x = 0` is the unique fixed point of
`scalingFlow r t`. -/
theorem scalingFlow_fixed_iff {r t x : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) :
    scalingFlow r t x = x ↔ x = 0 := by
  simp only [scalingFlow]
  constructor
  · intro h
    by_contra hx
    have hexp1 : Real.exp (r * t) = 1 := mul_left_cancel₀ hx (by simpa [mul_comm] using h)
    rw [Real.exp_eq_one_iff] at hexp1
    exact (mul_ne_zero hr ht) hexp1
  · rintro rfl
    simp

/-! ### Truncated Small-Variable Expansion -/

/-- The `k`-th order truncated small-variable expansion as a polynomial over `ℝ`. -/
noncomputable def truncatedExpansionPoly (k : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range (k + 1), Polynomial.C (a n) * Polynomial.X ^ n

/-- Evaluation of the `k`-th order truncated small-variable expansion at `x : ℝ`. -/
noncomputable def truncatedExpansion (k : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  (truncatedExpansionPoly k a).eval x

/-- Definitional equality for `truncatedExpansion`. -/
theorem truncatedExpansion_def (k : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    truncatedExpansion k a x = (truncatedExpansionPoly k a).eval x :=
  rfl

/-- Evaluation formula for `truncatedExpansion`. -/
@[simp]
theorem truncatedExpansion_apply (k : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    truncatedExpansion k a x = (truncatedExpansionPoly k a).eval x :=
  rfl

/-- Explicit finite sum formula for `truncatedExpansion`. -/
theorem truncatedExpansion_eq_sum (k : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    truncatedExpansion k a x = ∑ n ∈ Finset.range (k + 1), a n * x ^ n := by
  change (∑ n ∈ Finset.range (k + 1), Polynomial.C (a n) * Polynomial.X ^ n).eval₂
      (RingHom.id ℝ) x = _
  rw [← Polynomial.eval₂AddMonoidHom_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp

/-- Coefficient extraction for `truncatedExpansionPoly`. -/
@[simp]
theorem coeff_truncatedExpansionPoly (k : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    (truncatedExpansionPoly k a).coeff n = if n ≤ k then a n else 0 := by
  simp only [truncatedExpansionPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- The `m`-th iterated derivative of `truncatedExpansion k a` at `0` equals `m! * a m` for
`m ≤ k` and `0` for `m > k`. -/
theorem iteratedDeriv_truncatedExpansion_zero (k m : ℕ) (a : ℕ → ℝ) :
    iteratedDeriv m (truncatedExpansion k a) 0 =
      if m ≤ k then (m.factorial : ℝ) * a m else 0 := by
  have hfun : truncatedExpansion k a = fun x : ℝ ↦ ∑ n ∈ Finset.range (k + 1), a n * x ^ n := by
    ext x
    exact truncatedExpansion_eq_sum k a x
  rw [hfun]
  rw [iteratedDeriv_fun_sum fun n _ ↦ (contDiff_const.mul (contDiff_id.pow n)).contDiffAt]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff, mul_comm]

/-! ### Self-Similar Factor Approximant and Smooth Training Conditions -/

/-- Number of factors `N_k` in the order-`k` self-similar factor approximant: `k / 2` for even
`k` and `(k + 1) / 2` for odd `k`. -/
def factorCount (k : ℕ) : ℕ :=
  if Even k then k / 2 else (k + 1) / 2

/-- For even order `2 * m`, `factorCount (2 * m) = m`. -/
@[simp]
theorem factorCount_two_mul (m : ℕ) : factorCount (2 * m) = m := by
  simp [factorCount]

/-- For odd order `2 * m + 1`, `factorCount (2 * m + 1) = m + 1`. -/
@[simp]
theorem factorCount_two_mul_add_one (m : ℕ) : factorCount (2 * m + 1) = m + 1 := by
  have hnot : ¬ Even (2 * m + 1) := by simp
  rw [factorCount, ite_eq_right_iff.mpr fun he ↦ absurd he hnot]
  omega

/-- Self-similar factor approximant with `N` factors `a₀ * ∏ j < N, (1 + A j * x) ^ (n j)`. -/
noncomputable def factorApproximant (N : ℕ) (a₀ : ℝ) (A n : ℕ → ℝ) (x : ℝ) : ℝ :=
  a₀ * ∏ j ∈ Finset.range N, (1 + A j * x) ^ (n j)

/-- Definitional equality for `factorApproximant`. -/
theorem factorApproximant_def (N : ℕ) (a₀ : ℝ) (A n : ℕ → ℝ) (x : ℝ) :
    factorApproximant N a₀ A n x = a₀ * ∏ j ∈ Finset.range N, (1 + A j * x) ^ (n j) :=
  rfl

/-- Evaluation formula for `factorApproximant`. -/
@[simp]
theorem factorApproximant_apply (N : ℕ) (a₀ : ℝ) (A n : ℕ → ℝ) (x : ℝ) :
    factorApproximant N a₀ A n x = a₀ * ∏ j ∈ Finset.range N, (1 + A j * x) ^ (n j) :=
  rfl

/-- Order-`k` self-similar factor approximant using `factorCount k` factors. -/
noncomputable def factorApproximantOrder (k : ℕ) (a₀ : ℝ) (A n : ℕ → ℝ) (x : ℝ) : ℝ :=
  factorApproximant (factorCount k) a₀ A n x

/-- Definitional equality for `factorApproximantOrder`. -/
theorem factorApproximantOrder_def (k : ℕ) (a₀ : ℝ) (A n : ℕ → ℝ) (x : ℝ) :
    factorApproximantOrder k a₀ A n x = factorApproximant (factorCount k) a₀ A n x :=
  rfl

/-- Evaluation formula for `factorApproximantOrder`. -/
@[simp]
theorem factorApproximantOrder_apply (k : ℕ) (a₀ : ℝ) (A n : ℕ → ℝ) (x : ℝ) :
    factorApproximantOrder k a₀ A n x = factorApproximant (factorCount k) a₀ A n x :=
  rfl

/-- Value of `factorApproximant` at `x = 0`. -/
theorem factorApproximant_zero_arg (N : ℕ) (a₀ : ℝ) (A n : ℕ → ℝ) :
    factorApproximant N a₀ A n 0 = a₀ := by
  simp [factorApproximant]

/-- Single-factor specialization `factorApproximant 1 a₀ A n x = a₀ * (1 + A 0 * x) ^ (n 0)`. -/
theorem factorApproximant_one (a₀ : ℝ) (A n : ℕ → ℝ) (x : ℝ) :
    factorApproximant 1 a₀ A n x = a₀ * (1 + A 0 * x) ^ (n 0) := by
  simp [factorApproximant]

/-- Smoothness (`C^∞`) of `factorApproximant` on the open region where every factor
`1 + A j * x` is strictly positive. -/
theorem contDiffOn_factorApproximant (N : ℕ) (a₀ : ℝ) (A n : ℕ → ℝ) :
    ContDiffOn ℝ ⊤ (factorApproximant N a₀ A n)
      {x : ℝ | ∀ j < N, 0 < 1 + A j * x} := by
  refine contDiffOn_const.mul (contDiffOn_prod fun j hj ↦ ?_)
  refine ContDiffOn.rpow_const_of_ne
    (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) ?_
  intro x hx
  exact (hx j (Finset.mem_range.mp hj)).ne'

/-- Smoothness (`C^∞`) of `factorApproximant` at `x = 0`. -/
theorem contDiffAt_factorApproximant_zero (N : ℕ) (a₀ : ℝ) (A n : ℕ → ℝ) :
    ContDiffAt ℝ ⊤ (factorApproximant N a₀ A n) 0 := by
  refine contDiffAt_const.mul (contDiffAt_prod fun j _ ↦ ?_)
  refine ContDiffAt.rpow_const_of_ne
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) ?_
  simp

/-- Continuity at `0` of the `m`-th iterated derivative of `factorApproximant`. -/
theorem continuousAt_iteratedDeriv_factorApproximant_zero (N m : ℕ) (a₀ : ℝ)
    (A n : ℕ → ℝ) : ContinuousAt (iteratedDeriv m (factorApproximant N a₀ A n)) 0 := by
  let U : Set ℝ := {x : ℝ | ∀ j < N, 0 < 1 + A j * x}
  have hU_eq : U = ⋂ j ∈ Finset.range N, {x : ℝ | 0 < 1 + A j * x} := by
    ext x
    simp [U]
  have hU_open : IsOpen U := by
    rw [hU_eq]
    refine isOpen_biInter_finset fun j _ ↦ ?_
    exact isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have h0U : (0 : ℝ) ∈ U := fun j _ ↦ by norm_num
  have hcontOn : ContinuousOn (iteratedDerivWithin m (factorApproximant N a₀ A n) U) U :=
    (contDiffOn_factorApproximant N a₀ A n).continuousOn_iteratedDerivWithin
      (le_top) hU_open.uniqueDiffOn
  have hcongr : ContinuousOn (iteratedDeriv m (factorApproximant N a₀ A n)) U :=
    hcontOn.congr (fun x hx ↦ (iteratedDerivWithin_of_isOpen hU_open hx).symm)
  exact hcongr.continuousAt (hU_open.mem_nhds h0U)

/-- Equivalence between the limiting Maclaurin training condition at `x → 0` and direct
evaluation of the `m`-th Taylor coefficient at `x = 0`. -/
theorem trainingCondition_iff (N m : ℕ) (a₀ : ℝ) (A n : ℕ → ℝ) (c : ℝ) :
    Filter.Tendsto
        (fun x ↦ iteratedDeriv m (factorApproximant N a₀ A n) x / (m.factorial : ℝ))
        (𝓝 0) (𝓝 c) ↔
      iteratedDeriv m (factorApproximant N a₀ A n) 0 / (m.factorial : ℝ) = c := by
  have hcont : ContinuousAt
      (fun x ↦ iteratedDeriv m (factorApproximant N a₀ A n) x / (m.factorial : ℝ)) 0 :=
    (continuousAt_iteratedDeriv_factorApproximant_zero N m a₀ A n).div_const _
  constructor
  · intro ht
    exact tendsto_nhds_unique hcont.tendsto ht
  · rintro rfl
    exact hcont.tendsto

/-- Equivalence between the limiting Maclaurin training condition `\label{A3}` on
`factorApproximantOrder k a₀ A n` and pointwise Maclaurin derivative agreement with
`truncatedExpansion k a` at `x = 0`. -/
theorem iteratedDeriv_factorApproximantOrder_eq_truncatedExpansion
    (k : ℕ) (a₀ : ℝ) (A n a : ℕ → ℝ) (ha₀ : a 0 = a₀)
    (htrain : ∀ m ∈ Finset.Icc 1 k,
      Filter.Tendsto
        (fun x ↦ iteratedDeriv m (factorApproximantOrder k a₀ A n) x / (m.factorial : ℝ))
        (𝓝 0) (𝓝 (a m))) :
    ∀ m ≤ k, iteratedDeriv m (factorApproximantOrder k a₀ A n) 0 =
      iteratedDeriv m (truncatedExpansion k a) 0 := by
  intro m hmk
  rw [iteratedDeriv_truncatedExpansion_zero]
  simp only [hmk, ↓reduceIte]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [ha₀]
  · have hm_mem : m ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hm_pos, hmk⟩
    have hcond := (trainingCondition_iff (factorCount k) m a₀ A n (a m)).mp (htrain m hm_mem)
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    change iteratedDeriv m (factorApproximantOrder k a₀ A n) 0 / (m.factorial : ℝ) = a m at hcond
    rw [← hcond]
    field_simp

end Papers.arxiv_2503_23386
