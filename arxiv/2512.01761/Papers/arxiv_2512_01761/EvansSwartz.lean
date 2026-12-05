module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Solal Martin, Emilie Chouzenoux,
Víctor Elvira, "A novel sequential method for building upper and lower bounds of moments
of distributions", arXiv:2512.01761 (v2), https://arxiv.org/abs/2512.01761. Original paper
copyright (c) 2025-2026 Solal Martin, Emilie Chouzenoux, Víctor Elvira, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Evans–Swartz Polynomial Envelope Integral Bounds

Formalization of Section 6.4 of Solal Martin, Emilie Chouzenoux, and
Víctor Elvira, *A novel sequential method for building upper and lower bounds of moments of
distributions* (`arXiv:2512.01761v2`) under standard Lean axioms, establishing the
polynomial-envelope quadrature bounds of Evans and Swartz used as the state-of-the-art benchmark
for deterministic integral enclosures:

1. **Single-panel polynomial envelopes and integral bounds**: `evansSecantPoly`,
   `evansTangentPoly`, `evansSecantBound`, `evansTangentBound`, and within-interval counterparts
   `evansSecantWithinBound` and `evansTangentWithinBound` on $[a, b]$.
2. **Arbitrary-order concave and convex enclosures**: pointwise polynomial bounds on $[a, b]$ and
   integral bounds for all orders $d \ge 0$ under concavity or convexity of $f^{(d)}$, plus strict
   enclosures under strict concavity or strict convexity.
3. **Closed-form specializations for $d = 0, 1, 2$**: explicit formulas for the three degrees
   evaluated in the numerical comparisons.
4. **Compound $m$-subinterval piecewise bounds, precision control, and convergence**: uniform grid
   nodes `evansNode`, compound rules `compoundEvansSecant`, `compoundEvansTangent`,
   `compoundEvansLower`, and `compoundEvansUpper`, exact telescoping gap formulas,
   $O(m^{-(d + 1)})$ and sharp $O(m^{-(d + 2)})$ enclosure-width bounds, and convergence to
   $\int_a^b f(x)\,dx$ as $m \to \infty$.
5. **Concrete Gaussian and exponential benchmark witnesses**: strict enclosures for
   $x \mapsto \exp(-x^2 / 2)$ on $[0, 1]$ and $[1, 2]$, and for $\exp$ on $[0, 1]$ at all orders.

## Main declarations

- Single-panel envelopes and integral bounds: `evansSecantPoly`, `evansTangentPoly`,
  `evansTangentPoly_eq_taylorWithinEval`, `evansSecantPoly_eq_taylorWithinEval_add`,
  `evansSecantBound`, `evansTangentBound`, `evansSecantWithinBound`, `evansTangentWithinBound`,
  `evansSecantWithinBound_eq_evansSecantBound`, `evansTangentWithinBound_eq_evansTangentBound`.
- Single-panel enclosure theorems: `evansSwartz_pointwise_bounds_of_concaveOn`,
  `evansSwartz_pointwise_bounds_of_convexOn`,
  `evansSwartz_within_integral_bounds_of_concaveOn`,
  `evansSwartz_within_integral_bounds_of_convexOn`,
  `evansSwartz_integral_bounds_of_concaveOn`, `evansSwartz_integral_bounds_of_convexOn`,
  `evansSwartz_strict_integral_bounds_of_strictConcaveOn`,
  `evansSwartz_strict_integral_bounds_of_strictConvexOn`.
- Specializations ($d = 0, 1, 2$): `evansSecantBound_zero`, `evansTangentBound_zero`,
  `evansSecantBound_one`, `evansTangentBound_one`, `evansSecantBound_two`,
  `evansTangentBound_two`.
- Compound $m$-panel rules and convergence: `evansNode`, `compoundEvansSecant`,
  `compoundEvansTangent`, `compoundEvansLower`, `compoundEvansUpper`,
  `compoundEvansTangent_sub_compoundEvansSecant`, `compoundEvans_integral_bounds_of_piecewise`,
  `compoundEvans_integral_bounds_of_concaveOn`, `compoundEvans_integral_bounds_of_convexOn`,
  `compoundEvans_gap_le_inv_pow_succ_of_concaveOn`, `compoundEvans_gap_le_of_concaveOn`,
  `tendsto_compoundEvansLower_of_concaveOn`, `tendsto_compoundEvansUpper_of_concaveOn`.
- Benchmark witnesses: `evansSwartz_gaussian_benchmark_zero_one`,
  `evansSwartz_gaussian_benchmark_one_two`, `evansSwartz_exp_strict_bounds`.

## Source correspondence

- `arXiv:2512.01761v2`, Section 6.4 (`06b_description_experiments.tex`):
  - Lemma 5 (Evans–Swartz concave and convex integral bounds for $d \ge 0$):
    `evansSecantBound`, `evansTangentBound`, `evansSwartz_integral_bounds_of_concaveOn`,
    `evansSwartz_integral_bounds_of_convexOn`,
    `evansSwartz_within_integral_bounds_of_concaveOn`,
    `evansSwartz_within_integral_bounds_of_convexOn`.
  - Piecewise $m$-subinterval compound approximation and $d = 0, 1, 2$ specializations:
    `evansSecantBound_zero`, `evansTangentBound_zero`, `evansSecantBound_one`,
    `evansTangentBound_one`, `evansSecantBound_two`, `evansTangentBound_two`,
    `compoundEvansLower`, `compoundEvansUpper`, `compoundEvans_integral_bounds_of_concaveOn`,
    `compoundEvans_integral_bounds_of_convexOn`,
    `compoundEvans_gap_le_inv_pow_succ_of_concaveOn`, `compoundEvans_gap_le_of_concaveOn`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_01761

open scoped BigOperators ContDiff
open Filter MeasureTheory Set

/-! ### 1. Single-Panel Polynomial Envelopes and Integral Bounds -/

/-- Degree-$(d + 1)$ Evans–Swartz secant Taylor polynomial of $f$ on $[a, b]$, replacing the
$(d + 1)$-st derivative at $a$ with the secant slope of $f^{(d)}$ across $[a, b]$. -/
def evansSecantPoly (d : ℕ) (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d + 1), iteratedDeriv k f a / (k.factorial : ℝ) * (x - a) ^ k) +
  (iteratedDeriv d f b - iteratedDeriv d f a) / (b - a) *
    ((x - a) ^ (d + 1) / ((d + 1).factorial : ℝ))

/-- Degree-$(d + 1)$ Evans–Swartz tangent Taylor polynomial of $f$ at $a$. -/
def evansTangentPoly (d : ℕ) (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 2), iteratedDeriv k f a / (k.factorial : ℝ) * (x - a) ^ k

private def evansSecantWithinPoly (d : ℕ) (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d + 1),
    iteratedDerivWithin k f (Icc a b) a / (k.factorial : ℝ) * (x - a) ^ k) +
  (iteratedDerivWithin d f (Icc a b) b - iteratedDerivWithin d f (Icc a b) a) / (b - a) *
    ((x - a) ^ (d + 1) / ((d + 1).factorial : ℝ))

private def evansTangentWithinPoly (d : ℕ) (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 2),
    iteratedDerivWithin k f (Icc a b) a / (k.factorial : ℝ) * (x - a) ^ k

/-- Order-$d$ Evans–Swartz secant integral bound for $\int_a^b f(x)\,dx$:
$\sum_{k=0}^{d} \frac{f^{(k)}(a)}{(k+1)!} (b - a)^{k+1}
+ \frac{f^{(d)}(b) - f^{(d)}(a)}{b - a} \frac{(b - a)^{d+2}}{(d+2)!}$. -/
def evansSecantBound (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d + 1),
    iteratedDeriv k f a / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1)) +
  (iteratedDeriv d f b - iteratedDeriv d f a) / (b - a) *
    ((b - a) ^ (d + 2) / ((d + 2).factorial : ℝ))

/-- Order-$d$ Evans–Swartz tangent integral bound for $\int_a^b f(x)\,dx$:
$\sum_{k=0}^{d+1} \frac{f^{(k)}(a)}{(k+1)!} (b - a)^{k+1}$. -/
def evansTangentBound (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 2),
    iteratedDeriv k f a / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1)

/-- Within-interval counterpart of `evansSecantBound` using `iteratedDerivWithin` on
`Set.Icc a b`. -/
def evansSecantWithinBound (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d + 1),
    iteratedDerivWithin k f (Icc a b) a / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1)) +
  (iteratedDerivWithin d f (Icc a b) b - iteratedDerivWithin d f (Icc a b) a) /
    (b - a) * ((b - a) ^ (d + 2) / ((d + 2).factorial : ℝ))

/-- Within-interval counterpart of `evansTangentBound` using `iteratedDerivWithin` on
`Set.Icc a b`. -/
def evansTangentWithinBound (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 2),
    iteratedDerivWithin k f (Icc a b) a / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1)

theorem evansSecantPoly_def (d : ℕ) (f : ℝ → ℝ) (a b x : ℝ) :
    evansSecantPoly d f a b x =
      (∑ k ∈ Finset.range (d + 1), iteratedDeriv k f a / (k.factorial : ℝ) * (x - a) ^ k) +
      (iteratedDeriv d f b - iteratedDeriv d f a) / (b - a) *
        ((x - a) ^ (d + 1) / ((d + 1).factorial : ℝ)) := rfl

theorem evansTangentPoly_def (d : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    evansTangentPoly d f a x =
      ∑ k ∈ Finset.range (d + 2), iteratedDeriv k f a / (k.factorial : ℝ) * (x - a) ^ k := rfl

/-- `evansTangentPoly d f a x` coincides with Mathlib's
`taylorWithinEval f (d + 1) Set.univ a x`. -/
theorem evansTangentPoly_eq_taylorWithinEval (d : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    evansTangentPoly d f a x = taylorWithinEval f (d + 1) Set.univ a x := by
  rw [evansTangentPoly_def, taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_univ, smul_eq_mul]; ring

/-- `evansSecantPoly d f a b x` equals `taylorWithinEval f d Set.univ a x` plus the
$(d + 1)$-st degree secant correction term. -/
theorem evansSecantPoly_eq_taylorWithinEval_add (d : ℕ) (f : ℝ → ℝ) (a b x : ℝ) :
    evansSecantPoly d f a b x =
      taylorWithinEval f d Set.univ a x +
        (iteratedDeriv d f b - iteratedDeriv d f a) / (b - a) *
          ((x - a) ^ (d + 1) / ((d + 1).factorial : ℝ)) := by
  rw [evansSecantPoly_def, taylor_within_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_univ, smul_eq_mul]; ring

theorem evansSecantBound_def (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantBound d f a b =
      (∑ k ∈ Finset.range (d + 1),
        iteratedDeriv k f a / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1)) +
      (iteratedDeriv d f b - iteratedDeriv d f a) / (b - a) *
        ((b - a) ^ (d + 2) / ((d + 2).factorial : ℝ)) := rfl

theorem evansTangentBound_def (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    evansTangentBound d f a b =
      ∑ k ∈ Finset.range (d + 2),
        iteratedDeriv k f a / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1) := rfl

theorem evansSecantWithinBound_def (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantWithinBound d f a b =
      (∑ k ∈ Finset.range (d + 1),
        iteratedDerivWithin k f (Icc a b) a / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1)) +
      (iteratedDerivWithin d f (Icc a b) b - iteratedDerivWithin d f (Icc a b) a) /
        (b - a) * ((b - a) ^ (d + 2) / ((d + 2).factorial : ℝ)) := rfl

theorem evansTangentWithinBound_def (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    evansTangentWithinBound d f a b =
      ∑ k ∈ Finset.range (d + 2),
        iteratedDerivWithin k f (Icc a b) a / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1) := rfl

@[simp, grind =] theorem evansSecantPoly_left (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantPoly d f a b a = f a := by rw [evansSecantPoly_def, Finset.sum_range_succ']; simp

@[simp, grind =] theorem evansTangentPoly_left (d : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    evansTangentPoly d f a a = f a := by rw [evansTangentPoly_def, Finset.sum_range_succ']; simp

@[simp, grind =] theorem evansSecantBound_self (d : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    evansSecantBound d f a a = 0 := by simp [evansSecantBound_def]

@[simp, grind =] theorem evansTangentBound_self (d : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    evansTangentBound d f a a = 0 := by simp [evansTangentBound_def]

@[simp, grind =] theorem evansSecantWithinBound_self (d : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    evansSecantWithinBound d f a a = 0 := by simp [evansSecantWithinBound_def]

@[simp, grind =] theorem evansTangentWithinBound_self (d : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    evansTangentWithinBound d f a a = 0 := by simp [evansTangentWithinBound_def]

@[simp] theorem evansSecantPoly_neg (d : ℕ) (f : ℝ → ℝ) (a b x : ℝ) :
    evansSecantPoly d (fun t ↦ -f t) a b x = -evansSecantPoly d f a b x := by
  simp only [evansSecantPoly_def, iteratedDeriv_fun_neg, neg_div, neg_mul, Finset.sum_neg_distrib]
  ring

@[simp] theorem evansTangentPoly_neg (d : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    evansTangentPoly d (fun t ↦ -f t) a x = -evansTangentPoly d f a x := by
  simp only [evansTangentPoly_def, iteratedDeriv_fun_neg, neg_div, neg_mul, Finset.sum_neg_distrib]

@[simp] theorem evansSecantBound_neg (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantBound d (fun t ↦ -f t) a b = -evansSecantBound d f a b := by
  simp only [evansSecantBound_def, iteratedDeriv_fun_neg, neg_div, neg_mul, Finset.sum_neg_distrib]
  ring

@[simp] theorem evansTangentBound_neg (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    evansTangentBound d (fun t ↦ -f t) a b = -evansTangentBound d f a b := by
  simp only [evansTangentBound_def, iteratedDeriv_fun_neg, neg_div, neg_mul, Finset.sum_neg_distrib]

@[simp] theorem evansSecantWithinBound_neg (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantWithinBound d (fun t ↦ -f t) a b = -evansSecantWithinBound d f a b := by
  simp only [evansSecantWithinBound_def, iteratedDerivWithin_fun_neg, neg_div, neg_mul,
    Finset.sum_neg_distrib]
  ring

@[simp] theorem evansTangentWithinBound_neg (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    evansTangentWithinBound d (fun t ↦ -f t) a b = -evansTangentWithinBound d f a b := by
  simp only [evansTangentWithinBound_def, iteratedDerivWithin_fun_neg, neg_div, neg_mul,
    Finset.sum_neg_distrib]

/-- Division-free form of `evansSecantBound` obtained by cancelling $b - a$ against
$(b - a)^{d + 2}$ (valid unconditionally, including at $a = b$). -/
theorem evansSecantBound_eq_sum_add (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantBound d f a b =
      (∑ k ∈ Finset.range (d + 1),
        iteratedDeriv k f a / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1)) +
      (iteratedDeriv d f b - iteratedDeriv d f a) *
        ((b - a) ^ (d + 1) / ((d + 2).factorial : ℝ)) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [evansSecantBound_def, pow_succ (b - a) (d + 1)]
    congr 1; field_simp [sub_ne_zero.mpr hab.symm]

/-- Division-free form of `evansSecantWithinBound` obtained by cancelling $b - a$
against $(b - a)^{d + 2}$. -/
theorem evansSecantWithinBound_eq_sum_add (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantWithinBound d f a b =
      (∑ k ∈ Finset.range (d + 1),
        iteratedDerivWithin k f (Icc a b) a / ((k + 1).factorial : ℝ) * (b - a) ^ (k + 1)) +
      (iteratedDerivWithin d f (Icc a b) b - iteratedDerivWithin d f (Icc a b) a) *
        ((b - a) ^ (d + 1) / ((d + 2).factorial : ℝ)) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [evansSecantWithinBound_def, pow_succ (b - a) (d + 1)]
    congr 1; field_simp [sub_ne_zero.mpr hab.symm]

/-- Exact single-panel difference between the tangent and secant Evans–Swartz bounds. -/
theorem evansTangentBound_sub_evansSecantBound (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    evansTangentBound d f a b - evansSecantBound d f a b =
      (iteratedDeriv (d + 1) f a * (b - a) - (iteratedDeriv d f b - iteratedDeriv d f a)) *
        ((b - a) ^ (d + 1) / ((d + 2).factorial : ℝ)) := by
  rw [evansTangentBound_def, Finset.sum_range_succ, evansSecantBound_eq_sum_add]; ring

/-- Slope-difference form of `evansTangentBound_sub_evansSecantBound` when $a \ne b$. -/
theorem evansTangentBound_sub_evansSecantBound_of_ne (d : ℕ) (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    evansTangentBound d f a b - evansSecantBound d f a b =
      (iteratedDeriv (d + 1) f a - (iteratedDeriv d f b - iteratedDeriv d f a) / (b - a)) *
        ((b - a) ^ (d + 2) / ((d + 2).factorial : ℝ)) := by
  rw [evansTangentBound_sub_evansSecantBound, pow_succ (b - a) (d + 1)]
  field_simp [sub_ne_zero.mpr hab.symm]

/-- Continuity of `evansSecantPoly`. -/
theorem continuous_evansSecantPoly (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    Continuous (evansSecantPoly d f a b) := by unfold evansSecantPoly; fun_prop

/-- Continuity of `evansTangentPoly`. -/
theorem continuous_evansTangentPoly (d : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    Continuous (evansTangentPoly d f a) := by unfold evansTangentPoly; fun_prop

private lemma continuous_evansSecantWithinPoly (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    Continuous (evansSecantWithinPoly d f a b) := by unfold evansSecantWithinPoly; fun_prop

private lemma continuous_evansTangentWithinPoly (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    Continuous (evansTangentWithinPoly d f a b) := by unfold evansTangentWithinPoly; fun_prop

private lemma integral_sub_pow_div_factorial (a x : ℝ) (k : ℕ) :
    (∫ t in a..x, (t - a) ^ k / (k.factorial : ℝ)) =
      (x - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hderiv : ∀ t ∈ uIcc a x,
      HasDerivAt (fun u ↦ (u - a) ^ (k + 1) / ((k + 1).factorial : ℝ))
        ((t - a) ^ k / (k.factorial : ℝ)) t := by
    intro t _
    have hp := (((hasDerivAt_id' t).sub_const a).pow (k + 1)).div_const ((k + 1).factorial : ℝ)
    refine hp.congr_deriv ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hk1]
  have hint : IntervalIntegrable (fun t ↦ (t - a) ^ k / (k.factorial : ℝ)) volume a x :=
    (by fun_prop : Continuous (fun t ↦ (t - a) ^ k / (k.factorial : ℝ))).intervalIntegrable a x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp

private lemma integral_finsetSum_sub_pow (c : ℕ → ℝ) (n : ℕ) (a x : ℝ) :
    (∫ t in a..x, ∑ k ∈ Finset.range n, c k / (k.factorial : ℝ) * (t - a) ^ k) =
      ∑ k ∈ Finset.range n, c k / ((k + 1).factorial : ℝ) * (x - a) ^ (k + 1) := by
  rw [intervalIntegral.integral_finsetSum
      (fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable a x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrew : (fun t ↦ c k / (k.factorial : ℝ) * (t - a) ^ k) =
      fun t ↦ c k * ((t - a) ^ k / (k.factorial : ℝ)) := by ext t; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_sub_pow_div_factorial]; ring

/-- Integrating `evansSecantPoly` across $[a, b]$ yields
`evansSecantBound`. -/
theorem integral_evansSecantPoly (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, evansSecantPoly d f a b x) = evansSecantBound d f a b := by
  simp_rw [evansSecantPoly_def, evansSecantBound_def]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable a b)
      ((by fun_prop : Continuous _).intervalIntegrable a b),
    integral_finsetSum_sub_pow (fun k ↦ iteratedDeriv k f a) (d + 1) a b,
    intervalIntegral.integral_const_mul, integral_sub_pow_div_factorial]

/-- Integrating `evansTangentPoly` across $[a, b]$ yields
`evansTangentBound`. -/
theorem integral_evansTangentPoly (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, evansTangentPoly d f a x) = evansTangentBound d f a b := by
  simp_rw [evansTangentPoly_def, evansTangentBound_def]
  exact integral_finsetSum_sub_pow (fun k ↦ iteratedDeriv k f a) (d + 2) a b

private lemma integral_evansSecantWithinPoly (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, evansSecantWithinPoly d f a b x) = evansSecantWithinBound d f a b := by
  simp_rw [evansSecantWithinPoly, evansSecantWithinBound_def]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable a b)
      ((by fun_prop : Continuous _).intervalIntegrable a b),
    integral_finsetSum_sub_pow (fun k ↦ iteratedDerivWithin k f (Icc a b) a) (d + 1) a b,
    intervalIntegral.integral_const_mul, integral_sub_pow_div_factorial]

private lemma integral_evansTangentWithinPoly (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, evansTangentWithinPoly d f a b x) = evansTangentWithinBound d f a b := by
  simp_rw [evansTangentWithinPoly, evansTangentWithinBound_def]
  exact integral_finsetSum_sub_pow (fun k ↦ iteratedDerivWithin k f (Icc a b) a) (d + 2) a b

/-! ### 2. Agreement Between Within-Interval and Global Bounds -/

private lemma iteratedDerivWithin_Icc_eq_of_le {d k : ℕ} {f : ℝ → ℝ} {a b y : ℝ}
    (hab : a < b) (hf : ContDiff ℝ d f) (hk : k ≤ d) (hy : y ∈ Icc a b) :
    iteratedDerivWithin k f (Icc a b) y = iteratedDeriv k f y :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    ((hf.of_le (Nat.cast_le.mpr hk)).contDiffAt) hy

private lemma iteratedDerivWithin_Icc_succ_left {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ d f) (hdiff : DifferentiableAt ℝ (iteratedDeriv d f) a) :
    iteratedDerivWithin (d + 1) f (Icc a b) a = iteratedDeriv (d + 1) f a := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hcongr : EqOn (iteratedDerivWithin d f (Icc a b)) (iteratedDeriv d f) (Icc a b) :=
    fun y hy ↦ iteratedDerivWithin_Icc_eq_of_le hab hf le_rfl hy
  rw [iteratedDerivWithin_succ, iteratedDeriv_succ, derivWithin_congr hcongr (hcongr ha)]
  exact hdiff.derivWithin (uniqueDiffOn_Icc hab a ha)

private lemma evansSecantWithinPoly_eq_evansSecantPoly {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ d f) (x : ℝ) :
    evansSecantWithinPoly d f a b x = evansSecantPoly d f a b x := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  rw [evansSecantWithinPoly, evansSecantPoly_def]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [iteratedDerivWithin_Icc_eq_of_le hab hf (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ha]
  · rw [iteratedDerivWithin_Icc_eq_of_le hab hf le_rfl hb,
      iteratedDerivWithin_Icc_eq_of_le hab hf le_rfl ha]

private lemma evansTangentWithinPoly_eq_evansTangentPoly {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ d f) (hdiff : DifferentiableAt ℝ (iteratedDeriv d f) a)
    (x : ℝ) :
    evansTangentWithinPoly d f a b x = evansTangentPoly d f a x := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  rw [evansTangentWithinPoly, evansTangentPoly_def,
    Finset.sum_range_succ _ (d + 1), Finset.sum_range_succ _ (d + 1),
    iteratedDerivWithin_Icc_succ_left hab hf hdiff]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDerivWithin_Icc_eq_of_le hab hf (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ha]

/-- For $a \le b$ and $f \in C^d(\mathbb{R})$, `evansSecantWithinBound` equals
`evansSecantBound`. -/
theorem evansSecantWithinBound_eq_evansSecantBound {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContDiff ℝ d f) :
    evansSecantWithinBound d f a b = evansSecantBound d f a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [← integral_evansSecantWithinPoly, ← integral_evansSecantPoly]
    exact intervalIntegral.integral_congr fun x _ ↦
      evansSecantWithinPoly_eq_evansSecantPoly hlt hf x

/-- Specialization of `evansSecantWithinBound_eq_evansSecantBound` to $f \in C^{d + 1}(\mathbb{R})$
and $a < b$. -/
theorem evansSecantWithinBound_eq_evansSecantBound_of_contDiff {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ (d + 1 : ℕ) f) :
    evansSecantWithinBound d f a b = evansSecantBound d f a b :=
  evansSecantWithinBound_eq_evansSecantBound hab.le (hf.of_le (Nat.cast_le.mpr (Nat.le_succ d)))

/-- For $a \le b$, $f \in C^d(\mathbb{R})$, and $f^{(d)}$ differentiable at $a$,
`evansTangentWithinBound` equals `evansTangentBound`. -/
theorem evansTangentWithinBound_eq_evansTangentBound {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContDiff ℝ d f) (hdiff : DifferentiableAt ℝ (iteratedDeriv d f) a) :
    evansTangentWithinBound d f a b = evansTangentBound d f a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [← integral_evansTangentWithinPoly, ← integral_evansTangentPoly]
    exact intervalIntegral.integral_congr fun x _ ↦
      evansTangentWithinPoly_eq_evansTangentPoly hlt hf hdiff x

/-- Specialization of `evansTangentWithinBound_eq_evansTangentBound` to
$f \in C^{d + 1}(\mathbb{R})$ and $a < b$. -/
theorem evansTangentWithinBound_eq_evansTangentBound_of_contDiff {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ (d + 1 : ℕ) f) :
    evansTangentWithinBound d f a b = evansTangentBound d f a b :=
  evansTangentWithinBound_eq_evansTangentBound hab.le (hf.of_le (Nat.cast_le.mpr (Nat.le_succ d)))
    ((hf.differentiable_iteratedDeriv' d) a)

/-! ### 3. Arbitrary-Order Concave and Convex Single-Panel Enclosures -/

private lemma differentiableAt_iteratedDeriv_neg {d : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (h : DifferentiableAt ℝ (iteratedDeriv d f) x) :
    DifferentiableAt ℝ (iteratedDeriv d (fun t ↦ -f t)) x := by
  have heq : iteratedDeriv d (fun t ↦ -f t) = fun t ↦ -iteratedDeriv d f t := by
    ext t; exact iteratedDeriv_fun_neg d f t
  exact heq ▸ h.neg

private lemma concaveOn_iteratedDeriv_neg {d : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (h : ConvexOn ℝ s (iteratedDeriv d f)) :
    ConcaveOn ℝ s (iteratedDeriv d (fun t ↦ -f t)) := by
  have heq : iteratedDeriv d (fun t ↦ -f t) = fun t ↦ -iteratedDeriv d f t := by
    ext t; exact iteratedDeriv_fun_neg d f t
  exact heq ▸ h.neg

private lemma secant_le_of_concaveOn {g : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hconc : ConcaveOn ℝ (Icc a b) g) (hx : x ∈ Icc a b) :
    g a + (g b - g a) / (b - a) * (x - a) ≤ g x := by
  have hb_sub : 0 < b - a := sub_pos.mpr hab
  set θ : ℝ := (x - a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) hb_sub.le
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hb_sub).mpr (by linarith [hx.2]))
  have hcomb := hconc.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
    hθ1 hθ0 (sub_add_cancel 1 θ)
  have hpt : (1 - θ) • a + θ • b = x := by simp only [smul_eq_mul, θ]; field_simp [hb_sub.ne']; ring
  have hval : (1 - θ) • g a + θ • g b = g a + (g b - g a) / (b - a) * (x - a) := by
    simp only [smul_eq_mul, θ]; ring
  rwa [hpt, hval] at hcomb

private lemma le_tangentWithin_of_concaveOn {g : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hconc : ConcaveOn ℝ (Icc a b) g)
    (hdiff : DifferentiableWithinAt ℝ g (Icc a b) a) (hx : x ∈ Icc a b) :
    g x ≤ g a + derivWithin g (Icc a b) a * (x - a) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  · have hsl := hconc.slope_le_derivWithin (left_mem_Icc.mpr hab.le) hx hax hdiff
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hax)] at hsl; linarith

private lemma add_integral_evansSecantWithinPoly_deriv {d : ℕ} {f : ℝ → ℝ} {a b x : ℝ} :
    f a + (∫ t in a..x, evansSecantWithinPoly d (derivWithin f (Icc a b)) a b t) =
      evansSecantWithinPoly (d + 1) f a b x := by
  simp_rw [evansSecantWithinPoly]
  rw [Finset.sum_range_succ' _ (d + 1),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable a x)
      ((by fun_prop : Continuous _).intervalIntegrable a x),
    integral_finsetSum_sub_pow
      (fun k ↦ iteratedDerivWithin k (derivWithin f (Icc a b)) (Icc a b) a) (d + 1) a x,
    intervalIntegral.integral_const_mul, integral_sub_pow_div_factorial]
  simp only [iteratedDerivWithin_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    mul_one, ← iteratedDerivWithin_succ']
  ring

private lemma add_integral_evansTangentWithinPoly_deriv {d : ℕ} {f : ℝ → ℝ} {a b x : ℝ} :
    f a + (∫ t in a..x, evansTangentWithinPoly d (derivWithin f (Icc a b)) a b t) =
      evansTangentWithinPoly (d + 1) f a b x := by
  simp_rw [evansTangentWithinPoly]
  rw [Finset.sum_range_succ' _ (d + 2),
    integral_finsetSum_sub_pow
      (fun k ↦ iteratedDerivWithin k (derivWithin f (Icc a b)) (Icc a b) a) (d + 2) a x]
  simp only [iteratedDerivWithin_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    mul_one, ← iteratedDerivWithin_succ']
  ring

private lemma integral_derivWithin_Icc_eq_sub {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContDiffOn ℝ (1 : ℕ) f (Icc a b)) (hx : x ∈ Icc a b) :
    (∫ t in a..x, derivWithin f (Icc a b) t) = f x - f a := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  · have hab : a < b := hax.trans_le hx.2
    have hcont_df : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
      hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    have hderiv : ∀ t ∈ Ioo a x, HasDerivAt f (derivWithin f (Icc a b) t) t := fun t ht ↦
      (hf.differentiableOn one_ne_zero t ⟨ht.1.le, (ht.2.trans_le hx.2).le⟩).hasDerivWithinAt
        |>.hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hf.continuousOn.mono (Icc_subset_Icc_right hx.2)) hderiv
      ((hcont_df.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)

private lemma evansSwartz_within_pointwise_of_concaveOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ d f (Icc a b))
    (hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin d f (Icc a b)) (Icc a b) a)
    (hconc : ConcaveOn ℝ (Icc a b) (iteratedDerivWithin d f (Icc a b))) :
    ∀ x ∈ Icc a b,
      evansSecantWithinPoly d f a b x ≤ f x ∧ f x ≤ evansTangentWithinPoly d f a b x := by
  induction d generalizing f with
  | zero =>
    simp only [iteratedDerivWithin_zero] at hdiff hconc
    intro x hx
    have hsec : evansSecantWithinPoly 0 f a b x = f a + (f b - f a) / (b - a) * (x - a) := by
      simp only [evansSecantWithinPoly, Finset.range_one, Finset.sum_singleton,
        iteratedDerivWithin_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
        zero_add, pow_one, Nat.factorial_one]
    have htan : evansTangentWithinPoly 0 f a b x =
        f a + derivWithin f (Icc a b) a * (x - a) := by
      rw [evansTangentWithinPoly, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      simp only [iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, div_one, pow_zero, pow_one, mul_one]
    rw [hsec, htan]
    exact ⟨secant_le_of_concaveOn hab hconc hx, le_tangentWithin_of_concaveOn hab hconc hdiff hx⟩
  | succ d ih =>
    have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have hg_cd : ContDiffOn ℝ d (derivWithin f (Icc a b)) (Icc a b) :=
      hf.derivWithin hud (by norm_cast)
    have hg_diff :
        DifferentiableWithinAt ℝ (iteratedDerivWithin d (derivWithin f (Icc a b)) (Icc a b))
          (Icc a b) a := by rwa [← iteratedDerivWithin_succ']
    have hg_conc :
        ConcaveOn ℝ (Icc a b) (iteratedDerivWithin d (derivWithin f (Icc a b)) (Icc a b)) := by
      rwa [← iteratedDerivWithin_succ']
    have hih := ih hg_cd hg_diff hg_conc
    have hf1 : ContDiffOn ℝ (1 : ℕ) f (Icc a b) :=
      hf.of_le (Nat.cast_le.mpr (Nat.succ_pos d))
    have hg_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
      hf1.continuousOn_derivWithin hud le_rfl
    intro x hx
    have hint_g : IntervalIntegrable (derivWithin f (Icc a b)) volume a x :=
      (hg_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have hftc := integral_derivWithin_Icc_eq_sub hf1 hx
    have hlo := intervalIntegral.integral_mono_on hx.1
      ((continuous_evansSecantWithinPoly d _ a b).intervalIntegrable a x) hint_g
      fun t ht ↦ (hih t ⟨ht.1, ht.2.trans hx.2⟩).1
    have hhi := intervalIntegral.integral_mono_on hx.1 hint_g
      ((continuous_evansTangentWithinPoly d _ a b).intervalIntegrable a x)
      fun t ht ↦ (hih t ⟨ht.1, ht.2.trans hx.2⟩).2
    rw [← add_integral_evansSecantWithinPoly_deriv, ← add_integral_evansTangentWithinPoly_deriv]
    exact ⟨by linarith, by linarith⟩

/-- Pointwise Evans–Swartz polynomial bounds for $f \in C^d(\mathbb{R})$ when $f^{(d)}$ is concave
on $[a, b]$ and differentiable at $a$. -/
theorem evansSwartz_pointwise_bounds_of_concaveOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ d f) (hdiff : DifferentiableAt ℝ (iteratedDeriv d f) a)
    (hconc : ConcaveOn ℝ (Icc a b) (iteratedDeriv d f)) :
    ∀ x ∈ Icc a b,
      evansSecantPoly d f a b x ≤ f x ∧ f x ≤ evansTangentPoly d f a x := by
  have hcongr : EqOn (iteratedDerivWithin d f (Icc a b)) (iteratedDeriv d f) (Icc a b) :=
    fun y hy ↦ iteratedDerivWithin_Icc_eq_of_le hab hf le_rfl hy
  have hdiff_w : DifferentiableWithinAt ℝ (iteratedDerivWithin d f (Icc a b)) (Icc a b) a :=
    hdiff.differentiableWithinAt.congr hcongr (hcongr (left_mem_Icc.mpr hab.le))
  have hconc_w : ConcaveOn ℝ (Icc a b) (iteratedDerivWithin d f (Icc a b)) :=
    ⟨convex_Icc a b, fun x hx y hy u v hu hv huv ↦ by
      rw [hcongr hx, hcongr hy, hcongr ((convex_Icc a b) hx hy hu hv huv)]
      exact hconc.2 hx hy hu hv huv⟩
  intro x hx
  have hw := evansSwartz_within_pointwise_of_concaveOn hab hf.contDiffOn hdiff_w hconc_w x hx
  rwa [evansSecantWithinPoly_eq_evansSecantPoly hab hf x,
    evansTangentWithinPoly_eq_evansTangentPoly hab hf hdiff x] at hw

/-- Pointwise Evans–Swartz polynomial bounds for $f \in C^d(\mathbb{R})$ when $f^{(d)}$ is convex
on $[a, b]$ and differentiable at $a$. -/
theorem evansSwartz_pointwise_bounds_of_convexOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ d f) (hdiff : DifferentiableAt ℝ (iteratedDeriv d f) a)
    (hconv : ConvexOn ℝ (Icc a b) (iteratedDeriv d f)) :
    ∀ x ∈ Icc a b,
      evansTangentPoly d f a x ≤ f x ∧ f x ≤ evansSecantPoly d f a b x := by
  intro x hx
  have hneg := evansSwartz_pointwise_bounds_of_concaveOn hab hf.neg
    (differentiableAt_iteratedDeriv_neg hdiff) (concaveOn_iteratedDeriv_neg hconv) x hx
  rw [evansSecantPoly_neg, evansTangentPoly_neg] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-- Within-interval Evans–Swartz integral bounds under concavity of $f^{(d)}$ on $[a, b]$. -/
theorem evansSwartz_within_integral_bounds_of_concaveOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ d f (Icc a b))
    (hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin d f (Icc a b)) (Icc a b) a)
    (hconc : ConcaveOn ℝ (Icc a b) (iteratedDerivWithin d f (Icc a b))) :
    evansSecantWithinBound d f a b ≤ ∫ x in a..b, f x ∧
      (∫ x in a..b, f x) ≤ evansTangentWithinBound d f a b := by
  have hpt := evansSwartz_within_pointwise_of_concaveOn hab hf hdiff hconc
  have hint_f : IntervalIntegrable f volume a b := hf.continuousOn.intervalIntegrable_of_Icc hab.le
  rw [← integral_evansSecantWithinPoly, ← integral_evansTangentWithinPoly]
  exact ⟨intervalIntegral.integral_mono_on hab.le
      ((continuous_evansSecantWithinPoly d f a b).intervalIntegrable a b) hint_f
      fun x hx ↦ (hpt x hx).1,
    intervalIntegral.integral_mono_on hab.le hint_f
      ((continuous_evansTangentWithinPoly d f a b).intervalIntegrable a b)
      fun x hx ↦ (hpt x hx).2⟩

/-- Within-interval Evans–Swartz integral bounds under convexity of $f^{(d)}$ on $[a, b]$. -/
theorem evansSwartz_within_integral_bounds_of_convexOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ d f (Icc a b))
    (hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin d f (Icc a b)) (Icc a b) a)
    (hconv : ConvexOn ℝ (Icc a b) (iteratedDerivWithin d f (Icc a b))) :
    evansTangentWithinBound d f a b ≤ ∫ x in a..b, f x ∧
      (∫ x in a..b, f x) ≤ evansSecantWithinBound d f a b := by
  have heq : iteratedDerivWithin d (fun t ↦ -f t) (Icc a b) =
      fun t ↦ -iteratedDerivWithin d f (Icc a b) t := by
    ext t; exact iteratedDerivWithin_fun_neg f
  have hneg := evansSwartz_within_integral_bounds_of_concaveOn hab hf.neg
    (heq ▸ hdiff.neg) (heq ▸ hconv.neg)
  rw [evansSecantWithinBound_neg, evansTangentWithinBound_neg,
    intervalIntegral.integral_neg] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-- **Evans–Swartz integral bounds (concave case)**: for $a < b$, $f \in C^d(\mathbb{R})$, and
$f^{(d)}$ concave on $[a, b]$ and differentiable at $a$,
$\mathrm{evansSecantBound}(d, f, a, b) \le \int_a^b f(x)\,dx
\le \mathrm{evansTangentBound}(d, f, a, b)$. -/
theorem evansSwartz_integral_bounds_of_concaveOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ d f) (hdiff : DifferentiableAt ℝ (iteratedDeriv d f) a)
    (hconc : ConcaveOn ℝ (Icc a b) (iteratedDeriv d f)) :
    evansSecantBound d f a b ≤ ∫ x in a..b, f x ∧
      (∫ x in a..b, f x) ≤ evansTangentBound d f a b := by
  have hpt := evansSwartz_pointwise_bounds_of_concaveOn hab hf hdiff hconc
  have hint_f : IntervalIntegrable f volume a b := hf.continuous.intervalIntegrable a b
  rw [← integral_evansSecantPoly, ← integral_evansTangentPoly]
  exact ⟨intervalIntegral.integral_mono_on hab.le
      ((continuous_evansSecantPoly d f a b).intervalIntegrable a b) hint_f fun x hx ↦ (hpt x hx).1,
    intervalIntegral.integral_mono_on hab.le hint_f
      ((continuous_evansTangentPoly d f a).intervalIntegrable a b) fun x hx ↦ (hpt x hx).2⟩

/-- **Evans–Swartz integral bounds (convex case)**: for $a < b$, $f \in C^d(\mathbb{R})$, and
$f^{(d)}$ convex on $[a, b]$ and differentiable at $a$,
$\mathrm{evansTangentBound}(d, f, a, b) \le \int_a^b f(x)\,dx
\le \mathrm{evansSecantBound}(d, f, a, b)$. -/
theorem evansSwartz_integral_bounds_of_convexOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ d f) (hdiff : DifferentiableAt ℝ (iteratedDeriv d f) a)
    (hconv : ConvexOn ℝ (Icc a b) (iteratedDeriv d f)) :
    evansTangentBound d f a b ≤ ∫ x in a..b, f x ∧
      (∫ x in a..b, f x) ≤ evansSecantBound d f a b := by
  have hneg := evansSwartz_integral_bounds_of_concaveOn hab hf.neg
    (differentiableAt_iteratedDeriv_neg hdiff) (concaveOn_iteratedDeriv_neg hconv)
  rw [evansSecantBound_neg, evansTangentBound_neg, intervalIntegral.integral_neg] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-! ### 4. Strict Single-Panel Enclosures Under Strict Concavity or Convexity -/

private lemma exists_strict_within_pointwise_of_strictConcaveOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ d f (Icc a b))
    (hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin d f (Icc a b)) (Icc a b) a)
    (hstrict : StrictConcaveOn ℝ (Icc a b) (iteratedDerivWithin d f (Icc a b))) :
    ∃ c ∈ Ioo a b,
      evansSecantWithinPoly d f a b c < f c ∧ f c < evansTangentWithinPoly d f a b c := by
  induction d generalizing f with
  | zero =>
    simp only [iteratedDerivWithin_zero] at hdiff hstrict
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · have hb_sub : 0 < b - a := sub_pos.mpr hab
      have hcomb := hstrict.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.ne
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      have hpt : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 := by
        simp only [smul_eq_mul]; ring
      have hsec : evansSecantWithinPoly 0 f a b ((a + b) / 2) =
          (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f b := by
        simp only [evansSecantWithinPoly, Finset.range_one, Finset.sum_singleton,
          iteratedDerivWithin_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
          zero_add, pow_one, Nat.factorial_one, smul_eq_mul]
        field_simp [hb_sub.ne']; ring
      rwa [hpt, ← hsec] at hcomb
    · have hax : a < (a + b) / 2 := by linarith
      have hsl := hstrict.slope_lt_derivWithin (left_mem_Icc.mpr hab.le) ⟨by linarith, by linarith⟩
        hax hdiff
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hax)] at hsl
      have htan : evansTangentWithinPoly 0 f a b ((a + b) / 2) =
          f a + derivWithin f (Icc a b) a * ((a + b) / 2 - a) := by
        rw [evansTangentWithinPoly, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
        simp only [iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.factorial_zero,
          Nat.factorial_one, Nat.cast_one, div_one, pow_zero, pow_one, mul_one]
      linarith
  | succ d ih =>
    have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have hg_cd : ContDiffOn ℝ d (derivWithin f (Icc a b)) (Icc a b) :=
      hf.derivWithin hud (by norm_cast)
    have hg_diff :
        DifferentiableWithinAt ℝ (iteratedDerivWithin d (derivWithin f (Icc a b)) (Icc a b))
          (Icc a b) a := by rwa [← iteratedDerivWithin_succ']
    have hg_strict :
        StrictConcaveOn ℝ (Icc a b)
          (iteratedDerivWithin d (derivWithin f (Icc a b)) (Icc a b)) := by
      rwa [← iteratedDerivWithin_succ']
    obtain ⟨c, hc_mem, hc_lo, hc_hi⟩ := ih hg_cd hg_diff hg_strict
    have hpt_g := evansSwartz_within_pointwise_of_concaveOn hab hg_cd hg_diff hg_strict.concaveOn
    have hx_Ioo : (c + b) / 2 ∈ Ioo a b :=
      ⟨by linarith [hc_mem.1, hc_mem.2], by linarith [hc_mem.2]⟩
    have hc_ax : c ∈ Icc a ((c + b) / 2) := ⟨hc_mem.1.le, by linarith [hc_mem.2]⟩
    have hf1 : ContDiffOn ℝ (1 : ℕ) f (Icc a b) :=
      hf.of_le (Nat.cast_le.mpr (Nat.succ_pos d))
    have hg_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc a ((c + b) / 2)) :=
      (hf1.continuousOn_derivWithin hud le_rfl).mono (Icc_subset_Icc_right hx_Ioo.2.le)
    have hftc := integral_derivWithin_Icc_eq_sub hf1 (Ioo_subset_Icc_self hx_Ioo)
    have hlt_lo := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hx_Ioo.1 (continuous_evansSecantWithinPoly d _ a b).continuousOn hg_cont
      (fun t ht ↦ (hpt_g t ⟨ht.1.le, ht.2.trans hx_Ioo.2.le⟩).1) ⟨c, hc_ax, hc_lo⟩
    have hlt_hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hx_Ioo.1 hg_cont (continuous_evansTangentWithinPoly d _ a b).continuousOn
      (fun t ht ↦ (hpt_g t ⟨ht.1.le, ht.2.trans hx_Ioo.2.le⟩).2) ⟨c, hc_ax, hc_hi⟩
    exact ⟨(c + b) / 2, hx_Ioo,
      by rw [← add_integral_evansSecantWithinPoly_deriv]; linarith,
      by rw [← add_integral_evansTangentWithinPoly_deriv]; linarith⟩

/-- Strict within-interval Evans–Swartz integral bounds when $f^{(d)}$ is strictly concave on
$[a, b]$. -/
theorem evansSwartz_within_strict_integral_bounds_of_strictConcaveOn
    {d : ℕ} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ d f (Icc a b))
    (hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin d f (Icc a b)) (Icc a b) a)
    (hstrict : StrictConcaveOn ℝ (Icc a b) (iteratedDerivWithin d f (Icc a b))) :
    evansSecantWithinBound d f a b < ∫ x in a..b, f x ∧
      (∫ x in a..b, f x) < evansTangentWithinBound d f a b := by
  have hpt := evansSwartz_within_pointwise_of_concaveOn hab hf hdiff hstrict.concaveOn
  obtain ⟨c, hc_mem, hc_lo, hc_hi⟩ :=
    exists_strict_within_pointwise_of_strictConcaveOn hab hf hdiff hstrict
  rw [← integral_evansSecantWithinPoly, ← integral_evansTangentWithinPoly]
  exact ⟨intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (continuous_evansSecantWithinPoly d f a b).continuousOn hf.continuousOn
      (fun x hx ↦ (hpt x (Ioc_subset_Icc_self hx)).1) ⟨c, Ioo_subset_Icc_self hc_mem, hc_lo⟩,
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      hf.continuousOn (continuous_evansTangentWithinPoly d f a b).continuousOn
      (fun x hx ↦ (hpt x (Ioc_subset_Icc_self hx)).2) ⟨c, Ioo_subset_Icc_self hc_mem, hc_hi⟩⟩

/-- Strict Evans–Swartz integral bounds when $f \in C^d(\mathbb{R})$ and $f^{(d)}$ is strictly
concave on $[a, b]$ and differentiable at $a$. -/
theorem evansSwartz_strict_integral_bounds_of_strictConcaveOn
    {d : ℕ} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiff ℝ d f)
    (hdiff : DifferentiableAt ℝ (iteratedDeriv d f) a)
    (hstrict : StrictConcaveOn ℝ (Icc a b) (iteratedDeriv d f)) :
    evansSecantBound d f a b < ∫ x in a..b, f x ∧
      (∫ x in a..b, f x) < evansTangentBound d f a b := by
  have hcongr : EqOn (iteratedDerivWithin d f (Icc a b)) (iteratedDeriv d f) (Icc a b) :=
    fun y hy ↦ iteratedDerivWithin_Icc_eq_of_le hab hf le_rfl hy
  have hdiff_w : DifferentiableWithinAt ℝ (iteratedDerivWithin d f (Icc a b)) (Icc a b) a :=
    hdiff.differentiableWithinAt.congr hcongr (hcongr (left_mem_Icc.mpr hab.le))
  have hstrict_w : StrictConcaveOn ℝ (Icc a b) (iteratedDerivWithin d f (Icc a b)) :=
    ⟨convex_Icc a b, fun x hx y hy hxy u v hu hv huv ↦ by
      rw [hcongr hx, hcongr hy, hcongr ((convex_Icc a b) hx hy hu.le hv.le huv)]
      exact hstrict.2 hx hy hxy hu hv huv⟩
  have hw := evansSwartz_within_strict_integral_bounds_of_strictConcaveOn hab hf.contDiffOn
    hdiff_w hstrict_w
  rwa [evansSecantWithinBound_eq_evansSecantBound hab.le hf,
    evansTangentWithinBound_eq_evansTangentBound hab.le hf hdiff] at hw

/-- Strict Evans–Swartz integral bounds when $f \in C^d(\mathbb{R})$ and $f^{(d)}$ is strictly
convex on $[a, b]$ and differentiable at $a$. -/
theorem evansSwartz_strict_integral_bounds_of_strictConvexOn
    {d : ℕ} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiff ℝ d f)
    (hdiff : DifferentiableAt ℝ (iteratedDeriv d f) a)
    (hstrict : StrictConvexOn ℝ (Icc a b) (iteratedDeriv d f)) :
    evansTangentBound d f a b < ∫ x in a..b, f x ∧
      (∫ x in a..b, f x) < evansSecantBound d f a b := by
  have heq : iteratedDeriv d (fun t ↦ -f t) = fun t ↦ -iteratedDeriv d f t := by
    ext t; exact iteratedDeriv_fun_neg d f t
  have hneg := evansSwartz_strict_integral_bounds_of_strictConcaveOn hab hf.neg
    (differentiableAt_iteratedDeriv_neg hdiff) (heq ▸ hstrict.neg)
  rw [evansSecantBound_neg, evansTangentBound_neg, intervalIntegral.integral_neg] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-! ### 5. Low-Degree Closed-Form Specializations ($d = 0, 1, 2$) -/

/-- At order $d = 0$, `evansSecantBound` reduces unconditionally to the single-panel
trapezoidal rule $\frac{b - a}{2} (f(a) + f(b))$. -/
@[simp, grind =] theorem evansSecantBound_zero (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantBound 0 f a b = (b - a) / 2 * (f a + f b) := by
  rw [evansSecantBound_eq_sum_add, Finset.range_one, Finset.sum_singleton]
  simp only [iteratedDeriv_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul, div_one, mul_one]; ring

/-- At order $d = 0$, `evansSecantWithinBound` reduces unconditionally to the
single-panel trapezoidal rule $\frac{b - a}{2} (f(a) + f(b))$. -/
@[simp, grind =] theorem evansSecantWithinBound_zero (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantWithinBound 0 f a b = (b - a) / 2 * (f a + f b) := by
  rw [evansSecantWithinBound_eq_sum_add, Finset.range_one, Finset.sum_singleton]
  simp only [iteratedDerivWithin_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul, div_one, mul_one]
  ring

/-- At order $d = 0$, `evansTangentBound` reduces to the left-endpoint tangent rule
$f(a)(b - a) + \frac{f'(a)}{2} (b - a)^2$. -/
@[simp, grind =] theorem evansTangentBound_zero (f : ℝ → ℝ) (a b : ℝ) :
    evansTangentBound 0 f a b = f a * (b - a) + deriv f a / 2 * (b - a) ^ 2 := by
  rw [evansTangentBound_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    div_one, mul_one]; ring

/-- At order $d = 0$, `evansTangentWithinBound` reduces to
$f(a)(b - a) + \frac{1}{2} (\mathrm{derivWithin}\, f\, [a, b]\, a)(b - a)^2$. -/
@[simp, grind =] theorem evansTangentWithinBound_zero (f : ℝ → ℝ) (a b : ℝ) :
    evansTangentWithinBound 0 f a b =
      f a * (b - a) + derivWithin f (Icc a b) a / 2 * (b - a) ^ 2 := by
  rw [evansTangentWithinBound_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, div_one, mul_one]; ring

/-- Closed-form expression for `evansSecantBound` at order $d = 1$. -/
theorem evansSecantBound_one (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantBound 1 f a b =
      f a * (b - a) + deriv f a / 2 * (b - a) ^ 2 +
        (deriv f b - deriv f a) * (b - a) ^ 2 / 6 := by
  rw [evansSecantBound_eq_sum_add, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    div_one, mul_one]; ring

/-- Combined-weight expression for `evansSecantBound` at order $d = 1$. -/
theorem evansSecantBound_one_weights (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantBound 1 f a b =
      f a * (b - a) + (2 * deriv f a + deriv f b) * (b - a) ^ 2 / 6 := by
  rw [evansSecantBound_one]; ring

/-- Closed-form expression for `evansTangentBound` at order $d = 1$. -/
theorem evansTangentBound_one (f : ℝ → ℝ) (a b : ℝ) :
    evansTangentBound 1 f a b =
      f a * (b - a) + deriv f a / 2 * (b - a) ^ 2 + iteratedDeriv 2 f a / 6 * (b - a) ^ 3 := by
  rw [evansTangentBound_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    div_one, mul_one]; ring

/-- Closed-form expression for `evansSecantBound` at order $d = 2$. -/
theorem evansSecantBound_two (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantBound 2 f a b =
      f a * (b - a) + deriv f a / 2 * (b - a) ^ 2 + iteratedDeriv 2 f a / 6 * (b - a) ^ 3 +
        (iteratedDeriv 2 f b - iteratedDeriv 2 f a) * (b - a) ^ 3 / 24 := by
  rw [evansSecantBound_eq_sum_add, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton]
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    div_one, mul_one]; ring

/-- Combined-weight expression for `evansSecantBound` at order $d = 2$. -/
theorem evansSecantBound_two_weights (f : ℝ → ℝ) (a b : ℝ) :
    evansSecantBound 2 f a b =
      f a * (b - a) + deriv f a / 2 * (b - a) ^ 2 +
        (3 * iteratedDeriv 2 f a + iteratedDeriv 2 f b) * (b - a) ^ 3 / 24 := by
  rw [evansSecantBound_two]; ring

/-- Closed-form expression for `evansTangentBound` at order $d = 2$. -/
theorem evansTangentBound_two (f : ℝ → ℝ) (a b : ℝ) :
    evansTangentBound 2 f a b =
      f a * (b - a) + deriv f a / 2 * (b - a) ^ 2 + iteratedDeriv 2 f a / 6 * (b - a) ^ 3 +
        iteratedDeriv 3 f a / 24 * (b - a) ^ 4 := by
  rw [evansTangentBound_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton]
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    div_one, mul_one]; ring

/-- Trapezoidal-tangent integral enclosure ($d = 0$) for a concave function on $[a, b]$. -/
theorem evansSwartz_zero_integral_bounds_of_concaveOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : Continuous f) (hdiff : DifferentiableAt ℝ f a)
    (hconc : ConcaveOn ℝ (Icc a b) f) :
    (b - a) / 2 * (f a + f b) ≤ ∫ x in a..b, f x ∧
      (∫ x in a..b, f x) ≤ f a * (b - a) + deriv f a / 2 * (b - a) ^ 2 := by
  simpa using evansSwartz_integral_bounds_of_concaveOn (d := 0) hab (contDiff_zero.mpr hf)
    (by simpa using hdiff) (by simpa using hconc)

/-- Tangent-trapezoidal integral enclosure ($d = 0$) for a convex function on $[a, b]$. -/
theorem evansSwartz_zero_integral_bounds_of_convexOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : Continuous f) (hdiff : DifferentiableAt ℝ f a)
    (hconv : ConvexOn ℝ (Icc a b) f) :
    f a * (b - a) + deriv f a / 2 * (b - a) ^ 2 ≤ ∫ x in a..b, f x ∧
      (∫ x in a..b, f x) ≤ (b - a) / 2 * (f a + f b) := by
  simpa using evansSwartz_integral_bounds_of_convexOn (d := 0) hab (contDiff_zero.mpr hf)
    (by simpa using hdiff) (by simpa using hconv)

/-! ### 6. Compound $m$-Subinterval Piecewise Bounds and Precision Control -/

/-- The $j$-th grid node $a + j (b - a) / m$ of the uniform $m$-subinterval partition of
$[a, b]$. -/
def evansNode (a b : ℝ) (m j : ℕ) : ℝ := a + (j : ℝ) * (b - a) / (m : ℝ)

theorem evansNode_def (a b : ℝ) (m j : ℕ) :
    evansNode a b m j = a + (j : ℝ) * (b - a) / (m : ℝ) := rfl

@[simp, grind =] theorem evansNode_zero (a b : ℝ) (m : ℕ) : evansNode a b m 0 = a := by
  simp [evansNode_def]

@[simp, grind =] theorem evansNode_same (a : ℝ) (m j : ℕ) : evansNode a a m j = a := by
  simp [evansNode_def]

/-- For $m \ge 1$, the $m$-th node of the $m$-panel partition equals $b$. -/
theorem evansNode_last (a b : ℝ) {m : ℕ} (hm : 1 ≤ m) : evansNode a b m m = b := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [evansNode_def, mul_div_cancel_left₀ _ hm0]; ring

/-- Uniform subinterval width $x_{j + 1} - x_j = (b - a) / m$. -/
theorem evansNode_succ_sub (a b : ℝ) (m j : ℕ) :
    evansNode a b m (j + 1) - evansNode a b m j = (b - a) / (m : ℝ) := by
  rw [evansNode_def, evansNode_def, Nat.cast_add, Nat.cast_one]; ring

/-- Strict monotonicity of consecutive partition nodes when $a < b$ and $m \ge 1$. -/
theorem evansNode_lt_succ {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 1 ≤ m) (j : ℕ) :
    evansNode a b m j < evansNode a b m (j + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hstep : 0 < (b - a) / (m : ℝ) := div_pos (sub_pos.mpr hab) hm_pos
  linarith [evansNode_succ_sub a b m j]

/-- Every partition node $x_j$ with $j \le m$ lies in $[a, b]$ when $a \le b$ and $m \ge 1$. -/
theorem evansNode_mem_Icc {a b : ℝ} {m j : ℕ} (hab : a ≤ b) (hm : 1 ≤ m) (hj : j ≤ m) :
    evansNode a b m j ∈ Icc a b := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h0 : 0 ≤ (j : ℝ) * (b - a) / (m : ℝ) := by positivity
  have hle : (j : ℝ) * (b - a) / (m : ℝ) ≤ b - a := by
    rw [div_le_iff₀ hm_pos, mul_comm (b - a)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hba
  rw [evansNode_def]; exact ⟨by linarith, by linarith⟩

/-- Each subinterval $[x_j, x_{j + 1}]$ ($j < m$) is contained in $[a, b]$ when $a \le b$. -/
theorem Icc_evansNode_subset_Icc {a b : ℝ} {m j : ℕ} (hab : a ≤ b) (hj : j < m) :
    Icc (evansNode a b m j) (evansNode a b m (j + 1)) ⊆ Icc a b := by
  have hm : 1 ≤ m := by omega
  exact Icc_subset_Icc (evansNode_mem_Icc hab hm (Nat.le_of_lt hj)).1
    (evansNode_mem_Icc hab hm (Nat.succ_le_of_lt hj)).2

/-- Compound $m$-subinterval Evans–Swartz secant rule on $[a, b]$. -/
def compoundEvansSecant (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, evansSecantBound d f (evansNode a b m j) (evansNode a b m (j + 1))

/-- Compound $m$-subinterval Evans–Swartz tangent rule on $[a, b]$. -/
def compoundEvansTangent (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, evansTangentBound d f (evansNode a b m j) (evansNode a b m (j + 1))

/-- Compound $m$-subinterval Evans–Swartz piecewise lower bound on $[a, b]$. -/
def compoundEvansLower (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m,
    min (evansSecantBound d f (evansNode a b m j) (evansNode a b m (j + 1)))
        (evansTangentBound d f (evansNode a b m j) (evansNode a b m (j + 1)))

/-- Compound $m$-subinterval Evans–Swartz piecewise upper bound on $[a, b]$. -/
def compoundEvansUpper (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m,
    max (evansSecantBound d f (evansNode a b m j) (evansNode a b m (j + 1)))
        (evansTangentBound d f (evansNode a b m j) (evansNode a b m (j + 1)))

theorem compoundEvansSecant_def (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    compoundEvansSecant d f a b m =
      ∑ j ∈ Finset.range m,
        evansSecantBound d f (evansNode a b m j) (evansNode a b m (j + 1)) := rfl

theorem compoundEvansTangent_def (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    compoundEvansTangent d f a b m =
      ∑ j ∈ Finset.range m,
        evansTangentBound d f (evansNode a b m j) (evansNode a b m (j + 1)) := rfl

theorem compoundEvansLower_def (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    compoundEvansLower d f a b m =
      ∑ j ∈ Finset.range m,
        min (evansSecantBound d f (evansNode a b m j) (evansNode a b m (j + 1)))
            (evansTangentBound d f (evansNode a b m j) (evansNode a b m (j + 1))) := rfl

theorem compoundEvansUpper_def (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    compoundEvansUpper d f a b m =
      ∑ j ∈ Finset.range m,
        max (evansSecantBound d f (evansNode a b m j) (evansNode a b m (j + 1)))
            (evansTangentBound d f (evansNode a b m j) (evansNode a b m (j + 1))) := rfl

@[simp, grind =] theorem compoundEvansSecant_zero_panels (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    compoundEvansSecant d f a b 0 = 0 := by simp [compoundEvansSecant_def]

@[simp, grind =] theorem compoundEvansTangent_zero_panels (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    compoundEvansTangent d f a b 0 = 0 := by simp [compoundEvansTangent_def]

@[simp, grind =] theorem compoundEvansLower_zero_panels (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    compoundEvansLower d f a b 0 = 0 := by simp [compoundEvansLower_def]

@[simp, grind =] theorem compoundEvansUpper_zero_panels (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    compoundEvansUpper d f a b 0 = 0 := by simp [compoundEvansUpper_def]

@[simp, grind =] theorem compoundEvansSecant_one_panel (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    compoundEvansSecant d f a b 1 = evansSecantBound d f a b := by
  rw [compoundEvansSecant_def, Finset.range_one, Finset.sum_singleton, evansNode_zero,
    evansNode_last a b le_rfl]

@[simp, grind =] theorem compoundEvansTangent_one_panel (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    compoundEvansTangent d f a b 1 = evansTangentBound d f a b := by
  rw [compoundEvansTangent_def, Finset.range_one, Finset.sum_singleton, evansNode_zero,
    evansNode_last a b le_rfl]

@[simp, grind =] theorem compoundEvansLower_one_panel (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    compoundEvansLower d f a b 1 = min (evansSecantBound d f a b) (evansTangentBound d f a b) := by
  rw [compoundEvansLower_def, Finset.range_one, Finset.sum_singleton, evansNode_zero,
    evansNode_last a b le_rfl]

@[simp, grind =] theorem compoundEvansUpper_one_panel (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    compoundEvansUpper d f a b 1 = max (evansSecantBound d f a b) (evansTangentBound d f a b) := by
  rw [compoundEvansUpper_def, Finset.range_one, Finset.sum_singleton, evansNode_zero,
    evansNode_last a b le_rfl]

@[simp] theorem compoundEvansSecant_neg (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    compoundEvansSecant d (fun t ↦ -f t) a b m = -compoundEvansSecant d f a b m := by
  simp [compoundEvansSecant_def, Finset.sum_neg_distrib]

@[simp] theorem compoundEvansTangent_neg (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    compoundEvansTangent d (fun t ↦ -f t) a b m = -compoundEvansTangent d f a b m := by
  simp [compoundEvansTangent_def, Finset.sum_neg_distrib]

@[simp] theorem compoundEvansLower_neg (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    compoundEvansLower d (fun t ↦ -f t) a b m = -compoundEvansUpper d f a b m := by
  simp only [compoundEvansLower_def, compoundEvansUpper_def, evansSecantBound_neg,
    evansTangentBound_neg, min_neg_neg, Finset.sum_neg_distrib]

@[simp] theorem compoundEvansUpper_neg (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    compoundEvansUpper d (fun t ↦ -f t) a b m = -compoundEvansLower d f a b m := by
  simp only [compoundEvansLower_def, compoundEvansUpper_def, evansSecantBound_neg,
    evansTangentBound_neg, max_neg_neg, Finset.sum_neg_distrib]

/-- Exact panelwise gap decomposition for `compoundEvansUpper - compoundEvansLower`. -/
theorem compoundEvansUpper_sub_compoundEvansLower (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    compoundEvansUpper d f a b m - compoundEvansLower d f a b m =
      ∑ j ∈ Finset.range m,
        |evansTangentBound d f (evansNode a b m j) (evansNode a b m (j + 1)) -
          evansSecantBound d f (evansNode a b m j) (evansNode a b m (j + 1))| := by
  rw [compoundEvansUpper_def, compoundEvansLower_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [max_sub_min_eq_abs, abs_sub_comm]

/-- Exact telescoping identity for `compoundEvansTangent - compoundEvansSecant` on $m \ge 1$
subintervals: the $f^{(d)}$ endpoint differences telescope to $f^{(d)}(b) - f^{(d)}(a)$. -/
theorem compoundEvansTangent_sub_compoundEvansSecant (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    compoundEvansTangent d f a b m - compoundEvansSecant d f a b m =
      ((b - a) ^ (d + 1) / ((m : ℝ) ^ (d + 1) * ((d + 2).factorial : ℝ))) *
        (((b - a) / (m : ℝ)) *
            (∑ j ∈ Finset.range m, iteratedDeriv (d + 1) f (evansNode a b m j)) -
          (iteratedDeriv d f b - iteratedDeriv d f a)) := by
  rw [compoundEvansTangent_def, compoundEvansSecant_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range m,
      evansTangentBound d f (evansNode a b m j) (evansNode a b m (j + 1)) -
        evansSecantBound d f (evansNode a b m j) (evansNode a b m (j + 1)) =
      ((b - a) ^ (d + 1) / ((m : ℝ) ^ (d + 1) * ((d + 2).factorial : ℝ))) *
        (iteratedDeriv (d + 1) f (evansNode a b m j) * ((b - a) / (m : ℝ)) -
          (iteratedDeriv d f (evansNode a b m (j + 1)) -
            iteratedDeriv d f (evansNode a b m j))) := by
    intro j _
    rw [evansTangentBound_sub_evansSecantBound, evansNode_succ_sub, div_pow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_range_sub (fun j ↦ iteratedDeriv d f (evansNode a b m j)) m,
    evansNode_zero, evansNode_last a b hm]
  ring

/-- Piecewise compound Evans–Swartz integral enclosure: if $f \in C^d(\mathbb{R})$ and on each of
the $m \ge 1$ uniform subintervals $[x_j, x_{j + 1}]$ the derivative $f^{(d)}$ is differentiable
at $x_j$ and is either concave or convex on $[x_j, x_{j + 1}]$, then `compoundEvansLower` and
`compoundEvansUpper` bracket $\int_a^b f(x)\,dx$. -/
theorem compoundEvans_integral_bounds_of_piecewise {d : ℕ} {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (hf : ContDiff ℝ d f)
    (hdiff : ∀ j < m, DifferentiableAt ℝ (iteratedDeriv d f) (evansNode a b m j))
    (hcurv : ∀ j < m,
      ConcaveOn ℝ (Icc (evansNode a b m j) (evansNode a b m (j + 1))) (iteratedDeriv d f) ∨
        ConvexOn ℝ (Icc (evansNode a b m j) (evansNode a b m (j + 1))) (iteratedDeriv d f)) :
    compoundEvansLower d f a b m ≤ ∫ x in a..b, f x ∧
      (∫ x in a..b, f x) ≤ compoundEvansUpper d f a b m := by
  have hsplit : (∫ x in a..b, f x) =
      ∑ j ∈ Finset.range m, ∫ x in evansNode a b m j..evansNode a b m (j + 1), f x := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun j ↦ evansNode a b m j) (n := m)
      (fun j _ ↦ hf.continuous.intervalIntegrable _ _)
    rw [evansNode_zero, evansNode_last a b hm] at hsum
    exact hsum.symm
  rw [hsplit, compoundEvansLower_def, compoundEvansUpper_def]
  have hpanel : ∀ j ∈ Finset.range m,
      min (evansSecantBound d f (evansNode a b m j) (evansNode a b m (j + 1)))
          (evansTangentBound d f (evansNode a b m j) (evansNode a b m (j + 1))) ≤
        (∫ x in evansNode a b m j..evansNode a b m (j + 1), f x) ∧
      (∫ x in evansNode a b m j..evansNode a b m (j + 1), f x) ≤
        max (evansSecantBound d f (evansNode a b m j) (evansNode a b m (j + 1)))
          (evansTangentBound d f (evansNode a b m j) (evansNode a b m (j + 1))) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hlt := evansNode_lt_succ hab hm j
    rcases hcurv j hj_lt with hconc | hconv
    · obtain ⟨hlo, hhi⟩ := evansSwartz_integral_bounds_of_concaveOn hlt hf (hdiff j hj_lt) hconc
      exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_right _ _)⟩
    · obtain ⟨hlo, hhi⟩ := evansSwartz_integral_bounds_of_convexOn hlt hf (hdiff j hj_lt) hconv
      exact ⟨(min_le_right _ _).trans hlo, hhi.trans (le_max_left _ _)⟩
  exact ⟨Finset.sum_le_sum fun j hj ↦ (hpanel j hj).1,
    Finset.sum_le_sum fun j hj ↦ (hpanel j hj).2⟩

/-- When $f^{(d)}$ is concave on $[a, b]$, `compoundEvansLower` coincides with
`compoundEvansSecant` and `compoundEvansUpper` coincides with `compoundEvansTangent`. -/
theorem compoundEvansLower_Upper_eq_of_concaveOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (hf : ContDiff ℝ d f)
    (hdiff : ∀ x ∈ Ico a b, DifferentiableAt ℝ (iteratedDeriv d f) x)
    (hconc : ConcaveOn ℝ (Icc a b) (iteratedDeriv d f)) :
    compoundEvansLower d f a b m = compoundEvansSecant d f a b m ∧
      compoundEvansUpper d f a b m = compoundEvansTangent d f a b m := by
  have hle : ∀ j ∈ Finset.range m,
      evansSecantBound d f (evansNode a b m j) (evansNode a b m (j + 1)) ≤
        evansTangentBound d f (evansNode a b m j) (evansNode a b m (j + 1)) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hlt := evansNode_lt_succ hab hm j
    have hxj : evansNode a b m j ∈ Ico a b :=
      ⟨(evansNode_mem_Icc hab.le hm (Nat.le_of_lt hj_lt)).1,
        hlt.trans_le (evansNode_mem_Icc hab.le hm (Nat.succ_le_of_lt hj_lt)).2⟩
    obtain ⟨hlo, hhi⟩ := evansSwartz_integral_bounds_of_concaveOn hlt hf (hdiff _ hxj)
      (hconc.subset (Icc_evansNode_subset_Icc hab.le hj_lt) (convex_Icc _ _))
    exact hlo.trans hhi
  exact ⟨Finset.sum_congr rfl fun j hj ↦ min_eq_left (hle j hj),
    Finset.sum_congr rfl fun j hj ↦ max_eq_right (hle j hj)⟩

/-- When $f^{(d)}$ is convex on $[a, b]$, `compoundEvansLower` coincides with
`compoundEvansTangent` and `compoundEvansUpper` coincides with `compoundEvansSecant`. -/
theorem compoundEvansLower_Upper_eq_of_convexOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (hf : ContDiff ℝ d f)
    (hdiff : ∀ x ∈ Ico a b, DifferentiableAt ℝ (iteratedDeriv d f) x)
    (hconv : ConvexOn ℝ (Icc a b) (iteratedDeriv d f)) :
    compoundEvansLower d f a b m = compoundEvansTangent d f a b m ∧
      compoundEvansUpper d f a b m = compoundEvansSecant d f a b m := by
  obtain ⟨hlo, hhi⟩ := compoundEvansLower_Upper_eq_of_concaveOn hab hm hf.neg
    (fun x hx ↦ differentiableAt_iteratedDeriv_neg (hdiff x hx))
    (concaveOn_iteratedDeriv_neg hconv)
  rw [compoundEvansLower_neg, compoundEvansSecant_neg] at hlo
  rw [compoundEvansUpper_neg, compoundEvansTangent_neg] at hhi
  exact ⟨by linarith, by linarith⟩

/-- Compound $m$-subinterval Evans–Swartz integral enclosure when $f^{(d)}$ is concave on
$[a, b]$. -/
theorem compoundEvans_integral_bounds_of_concaveOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (hf : ContDiff ℝ d f)
    (hdiff : ∀ x ∈ Ico a b, DifferentiableAt ℝ (iteratedDeriv d f) x)
    (hconc : ConcaveOn ℝ (Icc a b) (iteratedDeriv d f)) :
    compoundEvansSecant d f a b m ≤ ∫ x in a..b, f x ∧
      (∫ x in a..b, f x) ≤ compoundEvansTangent d f a b m := by
  obtain ⟨heq_lo, heq_hi⟩ := compoundEvansLower_Upper_eq_of_concaveOn hab hm hf hdiff hconc
  rw [← heq_lo, ← heq_hi]
  refine compoundEvans_integral_bounds_of_piecewise hab hm hf ?_ ?_
  · intro j hj
    exact hdiff _ ⟨(evansNode_mem_Icc hab.le hm (Nat.le_of_lt hj)).1,
      (evansNode_lt_succ hab hm j).trans_le (evansNode_mem_Icc hab.le hm (Nat.succ_le_of_lt hj)).2⟩
  · exact fun j hj ↦ Or.inl (hconc.subset (Icc_evansNode_subset_Icc hab.le hj) (convex_Icc _ _))

/-- Compound $m$-subinterval Evans–Swartz integral enclosure when $f^{(d)}$ is convex on
$[a, b]$. -/
theorem compoundEvans_integral_bounds_of_convexOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (hf : ContDiff ℝ d f)
    (hdiff : ∀ x ∈ Ico a b, DifferentiableAt ℝ (iteratedDeriv d f) x)
    (hconv : ConvexOn ℝ (Icc a b) (iteratedDeriv d f)) :
    compoundEvansTangent d f a b m ≤ ∫ x in a..b, f x ∧
      (∫ x in a..b, f x) ≤ compoundEvansSecant d f a b m := by
  obtain ⟨heq_lo, heq_hi⟩ := compoundEvansLower_Upper_eq_of_convexOn hab hm hf hdiff hconv
  rw [← heq_lo, ← heq_hi]
  refine compoundEvans_integral_bounds_of_piecewise hab hm hf ?_ ?_
  · intro j hj
    exact hdiff _ ⟨(evansNode_mem_Icc hab.le hm (Nat.le_of_lt hj)).1,
      (evansNode_lt_succ hab hm j).trans_le (evansNode_mem_Icc hab.le hm (Nat.succ_le_of_lt hj)).2⟩
  · exact fun j hj ↦ Or.inr (hconv.subset (Icc_evansNode_subset_Icc hab.le hj) (convex_Icc _ _))

/-- $O(1 / m^{d + 1})$ enclosure-width contraction for the $m$-panel compound Evans–Swartz bounds
under concavity of $f^{(d)}$ on $[a, b]$ (requiring differentiability of $f^{(d)}$ only on
$[a, b)$). -/
theorem compoundEvans_gap_le_inv_pow_succ_of_concaveOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (hf : ContDiff ℝ d f)
    (hdiff : ∀ x ∈ Ico a b, DifferentiableAt ℝ (iteratedDeriv d f) x)
    (hconc : ConcaveOn ℝ (Icc a b) (iteratedDeriv d f)) :
    compoundEvansUpper d f a b m - compoundEvansLower d f a b m ≤
      (evansTangentBound d f a b - evansSecantBound d f a b) / (m : ℝ) ^ (d + 1) := by
  obtain ⟨heq_lo, heq_hi⟩ := compoundEvansLower_Upper_eq_of_concaveOn hab hm hf hdiff hconc
  rw [heq_lo, heq_hi, compoundEvansTangent_sub_compoundEvansSecant d f a b hm,
    evansTangentBound_sub_evansSecantBound]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hb_sub : 0 < b - a := sub_pos.mpr hab
  have hfac_pos : 0 < (b - a) ^ (d + 1) / ((m : ℝ) ^ (d + 1) * ((d + 2).factorial : ℝ)) := by
    positivity
  have hderiv_le : ∀ j ∈ Finset.range m,
      iteratedDeriv (d + 1) f (evansNode a b m j) ≤ iteratedDeriv (d + 1) f a := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
    · simp
    · have hxj_mem : evansNode a b m j ∈ Icc a b :=
        evansNode_mem_Icc hab.le hm (Nat.le_of_lt hj_lt)
      have hax : a < evansNode a b m j := by
        rw [evansNode_def]; have : 0 < (j : ℝ) * (b - a) / (m : ℝ) := by positivity
        linarith
      have hxj_Ico : evansNode a b m j ∈ Ico a b :=
        ⟨hxj_mem.1, (evansNode_lt_succ hab hm j).trans_le
          (evansNode_mem_Icc hab.le hm (Nat.succ_le_of_lt hj_lt)).2⟩
      rw [iteratedDeriv_succ]
      exact (hconc.deriv_le_slope (left_mem_Icc.mpr hab.le) hxj_mem hax (hdiff _ hxj_Ico)).trans
        (hconc.slope_le_deriv (left_mem_Icc.mpr hab.le) hxj_mem hax (hdiff a ⟨le_rfl, hab⟩))
  have hsum_le : ∑ j ∈ Finset.range m, iteratedDeriv (d + 1) f (evansNode a b m j) ≤
      (m : ℝ) * iteratedDeriv (d + 1) f a := by
    refine (Finset.sum_le_sum hderiv_le).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (div_pos hb_sub hm_pos).le
  have hsimp : ((b - a) / (m : ℝ)) * ((m : ℝ) * iteratedDeriv (d + 1) f a) =
      iteratedDeriv (d + 1) f a * (b - a) := by field_simp [hm_pos.ne']
  have hstep := mul_le_mul_of_nonneg_left
    (show ((b - a) / (m : ℝ)) *
          (∑ j ∈ Finset.range m, iteratedDeriv (d + 1) f (evansNode a b m j)) -
        (iteratedDeriv d f b - iteratedDeriv d f a) ≤
      iteratedDeriv (d + 1) f a * (b - a) - (iteratedDeriv d f b - iteratedDeriv d f a) by linarith)
    hfac_pos.le
  refine hstep.trans_eq (by ring)

/-- $O(1 / m^{d + 1})$ enclosure-width contraction for the $m$-panel compound Evans–Swartz bounds
under convexity of $f^{(d)}$ on $[a, b]$. -/
theorem compoundEvans_gap_le_inv_pow_succ_of_convexOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (hf : ContDiff ℝ d f)
    (hdiff : ∀ x ∈ Ico a b, DifferentiableAt ℝ (iteratedDeriv d f) x)
    (hconv : ConvexOn ℝ (Icc a b) (iteratedDeriv d f)) :
    compoundEvansUpper d f a b m - compoundEvansLower d f a b m ≤
      (evansSecantBound d f a b - evansTangentBound d f a b) / (m : ℝ) ^ (d + 1) := by
  have hneg := compoundEvans_gap_le_inv_pow_succ_of_concaveOn hab hm hf.neg
    (fun x hx ↦ differentiableAt_iteratedDeriv_neg (hdiff x hx))
    (concaveOn_iteratedDeriv_neg hconv)
  rw [compoundEvansUpper_neg, compoundEvansLower_neg, evansTangentBound_neg,
    evansSecantBound_neg] at hneg
  have hrew : (-evansTangentBound d f a b - -evansSecantBound d f a b) / (m : ℝ) ^ (d + 1) =
      (evansSecantBound d f a b - evansTangentBound d f a b) / (m : ℝ) ^ (d + 1) := by ring
  rw [hrew] at hneg
  linarith

/-- Sharp $O(1 / m^{d + 2})$ enclosure-width bound for the $m$-panel compound Evans–Swartz bounds
when $f^{(d)}$ is concave and differentiable on the closed interval $[a, b]$. -/
theorem compoundEvans_gap_le_of_concaveOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (hf : ContDiff ℝ d f)
    (hdiff : ∀ x ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv d f) x)
    (hconc : ConcaveOn ℝ (Icc a b) (iteratedDeriv d f)) :
    compoundEvansUpper d f a b m - compoundEvansLower d f a b m ≤
      (iteratedDeriv (d + 1) f a - iteratedDeriv (d + 1) f b) / ((d + 2).factorial : ℝ) *
        ((b - a) ^ (d + 2) / (m : ℝ) ^ (d + 2)) := by
  obtain ⟨heq_lo, heq_hi⟩ := compoundEvansLower_Upper_eq_of_concaveOn hab hm hf
    (fun x hx ↦ hdiff x (Ico_subset_Icc_self hx)) hconc
  rw [heq_lo, heq_hi, compoundEvansTangent_def, compoundEvansSecant_def, ← Finset.sum_sub_distrib]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < (b - a) / (m : ℝ) := div_pos (sub_pos.mpr hab) hm_pos
  have hpanel : ∀ j ∈ Finset.range m,
      evansTangentBound d f (evansNode a b m j) (evansNode a b m (j + 1)) -
        evansSecantBound d f (evansNode a b m j) (evansNode a b m (j + 1)) ≤
      (iteratedDeriv (d + 1) f (evansNode a b m j) -
          iteratedDeriv (d + 1) f (evansNode a b m (j + 1))) *
        (((b - a) / (m : ℝ)) ^ (d + 2) / ((d + 2).factorial : ℝ)) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hlt := evansNode_lt_succ hab hm j
    have hxj : evansNode a b m j ∈ Icc a b := evansNode_mem_Icc hab.le hm (Nat.le_of_lt hj_lt)
    have hxj1 : evansNode a b m (j + 1) ∈ Icc a b :=
      evansNode_mem_Icc hab.le hm (Nat.succ_le_of_lt hj_lt)
    have hsl := hconc.deriv_le_slope hxj hxj1 hlt (hdiff _ hxj1)
    rw [slope_def_field, evansNode_succ_sub, le_div_iff₀ hh_pos, ← iteratedDeriv_succ] at hsl
    rw [evansTangentBound_sub_evansSecantBound, evansNode_succ_sub]
    have hfac_nonneg : 0 ≤ ((b - a) / (m : ℝ)) ^ (d + 1) / ((d + 2).factorial : ℝ) := by
      positivity
    have hstep :
        iteratedDeriv (d + 1) f (evansNode a b m j) * ((b - a) / (m : ℝ)) -
            (iteratedDeriv d f (evansNode a b m (j + 1)) -
              iteratedDeriv d f (evansNode a b m j)) ≤
          (iteratedDeriv (d + 1) f (evansNode a b m j) -
            iteratedDeriv (d + 1) f (evansNode a b m (j + 1))) * ((b - a) / (m : ℝ)) := by linarith
    refine (mul_le_mul_of_nonneg_right hstep hfac_nonneg).trans_eq ?_
    rw [pow_succ ((b - a) / (m : ℝ)) (d + 1)]; ring
  refine (Finset.sum_le_sum hpanel).trans_eq ?_
  rw [← Finset.sum_mul,
    Finset.sum_range_sub' (fun j ↦ iteratedDeriv (d + 1) f (evansNode a b m j)) m,
    evansNode_zero, evansNode_last a b hm, div_pow]
  ring

/-- Sharp $O(1 / m^{d + 2})$ enclosure-width bound for the $m$-panel compound Evans–Swartz bounds
when $f^{(d)}$ is convex and differentiable on the closed interval $[a, b]$. -/
theorem compoundEvans_gap_le_of_convexOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (hf : ContDiff ℝ d f)
    (hdiff : ∀ x ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv d f) x)
    (hconv : ConvexOn ℝ (Icc a b) (iteratedDeriv d f)) :
    compoundEvansUpper d f a b m - compoundEvansLower d f a b m ≤
      (iteratedDeriv (d + 1) f b - iteratedDeriv (d + 1) f a) / ((d + 2).factorial : ℝ) *
        ((b - a) ^ (d + 2) / (m : ℝ) ^ (d + 2)) := by
  have hneg := compoundEvans_gap_le_of_concaveOn hab hm hf.neg
    (fun x hx ↦ differentiableAt_iteratedDeriv_neg (hdiff x hx))
    (concaveOn_iteratedDeriv_neg hconv)
  rw [compoundEvansUpper_neg, compoundEvansLower_neg, iteratedDeriv_fun_neg,
    iteratedDeriv_fun_neg] at hneg
  have hrew :
      (-iteratedDeriv (d + 1) f a - -iteratedDeriv (d + 1) f b) / ((d + 2).factorial : ℝ) *
          ((b - a) ^ (d + 2) / (m : ℝ) ^ (d + 2)) =
        (iteratedDeriv (d + 1) f b - iteratedDeriv (d + 1) f a) / ((d + 2).factorial : ℝ) *
          ((b - a) ^ (d + 2) / (m : ℝ) ^ (d + 2)) := by ring
  rw [hrew] at hneg
  linarith

private lemma tendsto_const_div_nat_pow_succ (C : ℝ) (d : ℕ) :
    Tendsto (fun m : ℕ ↦ C / (m : ℝ) ^ (d + 1)) atTop (nhds 0) := by
  have hpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (d + 1)) atTop atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero d)).comp tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hpow)

/-- Convergence of `compoundEvansLower` to $\int_a^b f(x)\,dx$ as $m \to \infty$ when $f^{(d)}$ is
concave on $[a, b]$ and differentiable on $[a, b)$. -/
theorem tendsto_compoundEvansLower_of_concaveOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ d f)
    (hdiff : ∀ x ∈ Ico a b, DifferentiableAt ℝ (iteratedDeriv d f) x)
    (hconc : ConcaveOn ℝ (Icc a b) (iteratedDeriv d f)) :
    Tendsto (compoundEvansLower d f a b) atTop (nhds (∫ x in a..b, f x)) := by
  set C : ℝ := evansTangentBound d f a b - evansSecantBound d f a b
  refine tendsto_sub_nhds_zero_iff.mp
    (squeeze_zero_norm' (a := fun m : ℕ ↦ C / (m : ℝ) ^ (d + 1)) ?_
      (tendsto_const_div_nat_pow_succ C d))
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨heq_lo, heq_hi⟩ := compoundEvansLower_Upper_eq_of_concaveOn hab hm hf hdiff hconc
  obtain ⟨hlo, hhi⟩ := compoundEvans_integral_bounds_of_concaveOn hab hm hf hdiff hconc
  have hgap := compoundEvans_gap_le_inv_pow_succ_of_concaveOn hab hm hf hdiff hconc
  rw [heq_lo] at hgap ⊢; rw [heq_hi] at hgap
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub]; linarith

/-- Convergence of `compoundEvansUpper` to $\int_a^b f(x)\,dx$ as $m \to \infty$ when $f^{(d)}$ is
concave on $[a, b]$ and differentiable on $[a, b)$. -/
theorem tendsto_compoundEvansUpper_of_concaveOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ d f)
    (hdiff : ∀ x ∈ Ico a b, DifferentiableAt ℝ (iteratedDeriv d f) x)
    (hconc : ConcaveOn ℝ (Icc a b) (iteratedDeriv d f)) :
    Tendsto (compoundEvansUpper d f a b) atTop (nhds (∫ x in a..b, f x)) := by
  set C : ℝ := evansTangentBound d f a b - evansSecantBound d f a b
  refine tendsto_sub_nhds_zero_iff.mp
    (squeeze_zero_norm' (a := fun m : ℕ ↦ C / (m : ℝ) ^ (d + 1)) ?_
      (tendsto_const_div_nat_pow_succ C d))
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨heq_lo, heq_hi⟩ := compoundEvansLower_Upper_eq_of_concaveOn hab hm hf hdiff hconc
  obtain ⟨hlo, hhi⟩ := compoundEvans_integral_bounds_of_concaveOn hab hm hf hdiff hconc
  have hgap := compoundEvans_gap_le_inv_pow_succ_of_concaveOn hab hm hf hdiff hconc
  rw [heq_lo] at hgap; rw [heq_hi] at hgap ⊢
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hhi)]; linarith

/-- Convergence of `compoundEvansLower` to $\int_a^b f(x)\,dx$ as $m \to \infty$ when $f^{(d)}$ is
convex on $[a, b]$ and differentiable on $[a, b)$. -/
theorem tendsto_compoundEvansLower_of_convexOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ d f)
    (hdiff : ∀ x ∈ Ico a b, DifferentiableAt ℝ (iteratedDeriv d f) x)
    (hconv : ConvexOn ℝ (Icc a b) (iteratedDeriv d f)) :
    Tendsto (compoundEvansLower d f a b) atTop (nhds (∫ x in a..b, f x)) := by
  have h := (tendsto_compoundEvansUpper_of_concaveOn hab hf.neg
    (fun x hx ↦ differentiableAt_iteratedDeriv_neg (hdiff x hx))
    (concaveOn_iteratedDeriv_neg hconv)).neg
  simpa [compoundEvansUpper_neg, intervalIntegral.integral_neg] using h

/-- Convergence of `compoundEvansUpper` to $\int_a^b f(x)\,dx$ as $m \to \infty$ when $f^{(d)}$ is
convex on $[a, b]$ and differentiable on $[a, b)$. -/
theorem tendsto_compoundEvansUpper_of_convexOn {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiff ℝ d f)
    (hdiff : ∀ x ∈ Ico a b, DifferentiableAt ℝ (iteratedDeriv d f) x)
    (hconv : ConvexOn ℝ (Icc a b) (iteratedDeriv d f)) :
    Tendsto (compoundEvansUpper d f a b) atTop (nhds (∫ x in a..b, f x)) := by
  have h := (tendsto_compoundEvansLower_of_concaveOn hab hf.neg
    (fun x hx ↦ differentiableAt_iteratedDeriv_neg (hdiff x hx))
    (concaveOn_iteratedDeriv_neg hconv)).neg
  simpa [compoundEvansLower_neg, intervalIntegral.integral_neg] using h

/-! ### 7. Concrete Gaussian and Exponential Benchmark Witnesses -/

private lemma deriv_exp_neg_half_sq :
    deriv (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) = fun x ↦ -x * Real.exp (-x ^ 2 / 2) := by
  ext x
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    have hp := (((hasDerivAt_id' x).pow 2).neg).div_const (2 : ℝ)
    exact hp.congr_deriv (by ring)
  exact (h1.exp.congr_deriv (by ring)).deriv

private lemma deriv2_exp_neg_half_sq (x : ℝ) :
    deriv^[2] (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) x =
      (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, deriv_exp_neg_half_sq]
  have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id' x).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
    have hd : DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) x := by fun_prop
    have := hd.hasDerivAt; rwa [deriv_exp_neg_half_sq] at this
  exact ((h1.mul h2).congr_deriv (by ring)).deriv

/-- The standard Gaussian kernel $x \mapsto \exp(-x^2 / 2)$ is strictly concave on $[0, 1]$. -/
theorem strictConcaveOn_exp_neg_half_sq_Icc_zero_one :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x ↦ Real.exp (-x ^ 2 / 2)) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) (by fun_prop) ?_
  rw [interior_Icc]; intro x hx; rw [deriv2_exp_neg_half_sq]
  exact mul_neg_of_neg_of_pos (by nlinarith [hx.1, hx.2]) (Real.exp_pos _)

/-- The standard Gaussian kernel $x \mapsto \exp(-x^2 / 2)$ is strictly convex on $[1, 2]$. -/
theorem strictConvexOn_exp_neg_half_sq_Icc_one_two :
    StrictConvexOn ℝ (Icc (1 : ℝ) 2) (fun x ↦ Real.exp (-x ^ 2 / 2)) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 1 2) (by fun_prop) ?_
  rw [interior_Icc]; intro x hx; rw [deriv2_exp_neg_half_sq]
  exact mul_pos (by nlinarith [hx.1, hx.2]) (Real.exp_pos _)

/-- Concrete non-vacuous benchmark witness on $[0, 1]$ ($d = 0$, concave Gaussian regime):
$(1 + e^{-1/2}) / 2 = \mathrm{evansSecantBound}(0, f, 0, 1) < \int_0^1 e^{-x^2/2}\,dx
< \mathrm{evansTangentBound}(0, f, 0, 1) = 1$. -/
theorem evansSwartz_gaussian_benchmark_zero_one :
    evansSecantBound 0 (fun x ↦ Real.exp (-x ^ 2 / 2)) 0 1 = (1 + Real.exp (-1 / 2)) / 2 ∧
      evansTangentBound 0 (fun x ↦ Real.exp (-x ^ 2 / 2)) 0 1 = 1 ∧
      evansSecantBound 0 (fun x ↦ Real.exp (-x ^ 2 / 2)) 0 1 <
        (∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2 / 2)) ∧
      (∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2 / 2)) <
        evansTangentBound 0 (fun x ↦ Real.exp (-x ^ 2 / 2)) 0 1 := by
  have hsec : evansSecantBound 0 (fun x ↦ Real.exp (-x ^ 2 / 2)) 0 1 =
      (1 + Real.exp (-1 / 2)) / 2 := by rw [evansSecantBound_zero]; norm_num; ring
  have htan : evansTangentBound 0 (fun x ↦ Real.exp (-x ^ 2 / 2)) 0 1 = 1 := by
    rw [evansTangentBound_zero]
    have hd0 : deriv (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) 0 = 0 := by
      rw [deriv_exp_neg_half_sq]; simp
    rw [hd0]; norm_num
  have hstrict := evansSwartz_strict_integral_bounds_of_strictConcaveOn (d := 0)
    (f := fun x ↦ Real.exp (-x ^ 2 / 2)) (by norm_num : (0 : ℝ) < 1) (by fun_prop)
    (by simpa using (by fun_prop : DifferentiableAt ℝ (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) 0))
    (by simpa using strictConcaveOn_exp_neg_half_sq_Icc_zero_one)
  exact ⟨hsec, htan, hstrict.1, hstrict.2⟩

/-- Concrete non-vacuous benchmark witness on $[1, 2]$ ($d = 0$, convex Gaussian tail regime):
the inequalities strictly reverse beyond the Gaussian inflection point $x = 1$. -/
theorem evansSwartz_gaussian_benchmark_one_two :
    evansTangentBound 0 (fun x ↦ Real.exp (-x ^ 2 / 2)) 1 2 <
        (∫ x in (1 : ℝ)..2, Real.exp (-x ^ 2 / 2)) ∧
      (∫ x in (1 : ℝ)..2, Real.exp (-x ^ 2 / 2)) <
        evansSecantBound 0 (fun x ↦ Real.exp (-x ^ 2 / 2)) 1 2 :=
  evansSwartz_strict_integral_bounds_of_strictConvexOn (d := 0)
    (f := fun x ↦ Real.exp (-x ^ 2 / 2)) (by norm_num : (1 : ℝ) < 2) (by fun_prop)
    (by simpa using (by fun_prop : DifferentiableAt ℝ (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) 1))
    (by simpa using strictConvexOn_exp_neg_half_sq_Icc_one_two)

/-- Concrete arbitrary-order benchmark witness: for every order $d \in \mathbb{N}$,
$\mathrm{evansTangentBound}(d, \exp, 0, 1) < e - 1 = \int_0^1 e^x\,dx
< \mathrm{evansSecantBound}(d, \exp, 0, 1)$. -/
theorem evansSwartz_exp_strict_bounds (d : ℕ) :
    evansTangentBound d Real.exp 0 1 < Real.exp 1 - 1 ∧
      Real.exp 1 - 1 < evansSecantBound d Real.exp 0 1 := by
  have hit : iteratedDeriv d Real.exp = Real.exp := by
    rw [iteratedDeriv_eq_iterate]
    induction d with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Real.deriv_exp]
  have hstrict_exp : StrictConvexOn ℝ (Icc (0 : ℝ) 1) Real.exp := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1) Real.continuous_exp.continuousOn ?_
    intro x _
    rw [Function.iterate_succ_apply', Function.iterate_one, Real.deriv_exp, Real.deriv_exp]
    exact Real.exp_pos x
  have hbounds := evansSwartz_strict_integral_bounds_of_strictConvexOn (d := d) (f := Real.exp)
    (by norm_num : (0 : ℝ) < 1) Real.contDiff_exp
    (by rw [hit]; exact Real.differentiable_exp 0) (by rwa [hit])
  have hint : (∫ x in (0 : ℝ)..1, Real.exp x) = Real.exp 1 - 1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.exp) (f' := Real.exp)
      (fun x _ ↦ Real.hasDerivAt_exp x) (Real.continuous_exp.intervalIntegrable 0 1)
    simpa using hftc
  rwa [hint] at hbounds

end Papers.arxiv_2512_01761
end
