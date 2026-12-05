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

public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.GlueHalfLine

/-!
# Time and Space B-Spline Basis Functions

Formalizes the uniform temporal and spatial grids, quadratic temporal B-splines, cubic spatial
B-splines, and space-time B-spline expansions from Section 2 of *A time-space B-spline integrator
for the Burgers' equation* (`arXiv:2510.09408`):

1. **Uniform grid points**: `gridPoint`, translation identities, monotonicity, and strict
   monotonicity.
2. **Quadratic B-spline in time**: `refQuadBSpline`, `refQuadBSplineDeriv`, `quadBSpline`,
   equivalence with the four-branch piecewise formula and with `2 * BSpline.zBasis _ 2`, compact
   support, global `C^1` regularity, nodal values and derivatives, and `timeSplineApprox`
   evaluation and derivative at time grid points.
3. **Cubic B-spline in space**: `refCubicBSpline`, `refCubicBSplineDeriv`,
   `refCubicBSplineSecondDeriv`, `cubicBSpline`, equivalence with the five-branch piecewise formula
   and with `6 * BSpline.zBasis _ 3`, compact support, global `C^2` regularity, nodal values and
   first/second derivatives, and `spaceSplineApprox` evaluation and derivatives at space grid
   points.
4. **Space-time B-spline approximation**: `spaceTimeSplineApprox` together with its nodal
   evaluations, temporal derivative, and first and second spatial derivatives at interior
   collocation points.

## Main declarations

* `gridPoint`, `monotone_gridPoint`, `strictMono_gridPoint`
* `refQuadBSpline`, `refQuadBSplineDeriv`, `quadBSpline`, `quadBSpline_eq_piecewise`,
  `quadBSpline_eq_two_mul_zBasis`, `contDiff_one_quadBSpline`, `hasDerivAt_quadBSpline`,
  `deriv_quadBSpline`, `quadBSpline_gridPoint`, `deriv_quadBSpline_gridPoint`
* `timeSplineApprox`, `timeSplineApprox_grid`, `hasDerivAt_timeSplineApprox_grid`,
  `contDiff_one_timeSplineApprox`
* `refCubicBSpline`, `refCubicBSplineDeriv`, `refCubicBSplineSecondDeriv`, `cubicBSpline`,
  `cubicBSpline_eq_piecewise`, `cubicBSpline_eq_six_mul_zBasis`, `contDiff_two_cubicBSpline`,
  `hasDerivAt_cubicBSpline`, `hasDerivAt_cubicBSplineDeriv`, `cubicBSpline_gridPoint`,
  `deriv_cubicBSpline_gridPoint`, `deriv_deriv_cubicBSpline_gridPoint`
* `spaceSplineApprox`, `spaceSplineApprox_grid`, `hasDerivAt_spaceSplineApprox_grid`,
  `hasDerivAt_deriv_spaceSplineApprox_grid`, `contDiff_two_spaceSplineApprox`
* `spaceTimeSplineApprox`, `spaceTimeSplineApprox_grid`,
  `hasDerivAt_spaceTimeSplineApprox_t_grid`, `hasDerivAt_spaceTimeSplineApprox_x_grid`,
  `hasDerivAt_deriv_spaceTimeSplineApprox_x_grid`

## Source correspondence

`spatimequadraticcubicbsplineburiterative.tex`, Section 2:
* Eq. (4) and Table 1: `quadBSpline`, `quadBSpline_eq_piecewise`, `quadBSpline_gridPoint`,
  `deriv_quadBSpline_gridPoint`.
* Eqs. (5)-(6): `timeSplineApprox`, `timeSplineApprox_grid`, `hasDerivAt_timeSplineApprox_grid`.
* Eq. (7) and Table 2: `cubicBSpline`, `cubicBSpline_eq_piecewise`, `cubicBSpline_gridPoint`,
  `deriv_cubicBSpline_gridPoint`, `deriv_deriv_cubicBSpline_gridPoint`.
* Eqs. (8), (8a), (9), (11): `spaceSplineApprox`, `spaceTimeSplineApprox`,
  `spaceSplineApprox_grid`, `hasDerivAt_spaceSplineApprox_grid`,
  `hasDerivAt_deriv_spaceSplineApprox_grid`, `spaceTimeSplineApprox_grid`,
  `hasDerivAt_spaceTimeSplineApprox_t_grid`, `hasDerivAt_spaceTimeSplineApprox_x_grid`,
  `hasDerivAt_deriv_spaceTimeSplineApprox_x_grid`.

## Formalization Notes

* Eq. (4) states a `1 / \Delta t` prefactor and writes `t^{i+2}` in the third branch; the
  normalized quadratic B-spline formula proved in `quadBSpline_eq_piecewise` uses `1 / \Delta t^2`
  and `t^{j+2}`.
* Table 1 shifts the column headers by one index (`t^{j-2}, ..., t^{j+1}` instead of
  `t^{j-1}, ..., t^{j+2}`) and reverses the signs of `(B^j)'`; the values matching eq. (4) and
  yielding eq. (6) are `0, 1, 1, 0` and derivatives `0, 2 / \Delta t, -2 / \Delta t, 0`.
* Eq. (7) writes `x_{i-1} - x` in the third branch `[x_i, x_{i+1}]` instead of `x_{i+1} - x`;
  `cubicBSpline_eq_piecewise` uses `x_{i+1} - x`.
* Table 2 reverses the signs of `B_i'`; the values matching eq. (7) and yielding eq. (11) are
  `0, 3 / h, 0, -3 / h, 0`. Eq. (8a) also writes `\sigma_{i-1}^{j-1}` in place of `\sigma_{i-1}^j`.
-/

@[expose] public section

namespace Papers.arxiv_2510_09408

/-! ### 1. Uniform Grid Points -/

/-- Uniform grid point `x₀ + i * h` indexed by `i : ℤ`. -/
noncomputable def gridPoint (x₀ h : ℝ) (i : ℤ) : ℝ := x₀ + (i : ℝ) * h

/-- Definitional equality for `gridPoint`. -/
theorem gridPoint_def (x₀ h : ℝ) : gridPoint x₀ h = fun i : ℤ ↦ x₀ + (i : ℝ) * h := rfl

/-- Pointwise evaluation of `gridPoint`. -/
@[simp, grind =]
theorem gridPoint_apply (x₀ h : ℝ) (i : ℤ) : gridPoint x₀ h i = x₀ + (i : ℝ) * h := rfl

/-- Evaluation of `gridPoint` at index `0`. -/
theorem gridPoint_zero (x₀ h : ℝ) : gridPoint x₀ h 0 = x₀ := by simp

/-- Step relation `gridPoint x₀ h (i + 1) = gridPoint x₀ h i + h`. -/
theorem gridPoint_succ (x₀ h : ℝ) (i : ℤ) : gridPoint x₀ h (i + 1) = gridPoint x₀ h i + h := by
  simp only [gridPoint_apply, Int.cast_add, Int.cast_one]
  ring

/-- Predecessor relation `gridPoint x₀ h (i - 1) = gridPoint x₀ h i - h`. -/
theorem gridPoint_pred (x₀ h : ℝ) (i : ℤ) : gridPoint x₀ h (i - 1) = gridPoint x₀ h i - h := by
  simp only [gridPoint_apply, Int.cast_sub, Int.cast_one]
  ring

/-- Shift relation `gridPoint x₀ h (i + k) = gridPoint x₀ h i + k * h`. -/
theorem gridPoint_add (x₀ h : ℝ) (i k : ℤ) :
    gridPoint x₀ h (i + k) = gridPoint x₀ h i + (k : ℝ) * h := by
  simp only [gridPoint_apply, Int.cast_add]
  ring

/-- Difference formula `gridPoint x₀ h i - gridPoint x₀ h j = (i - j) * h`. -/
theorem gridPoint_sub (x₀ h : ℝ) (i j : ℤ) :
    gridPoint x₀ h i - gridPoint x₀ h j = ((i - j : ℤ) : ℝ) * h := by
  simp only [gridPoint_apply, Int.cast_sub]
  ring

/-- Nonnegativity of step size makes `gridPoint x₀ h` monotone. -/
theorem monotone_gridPoint {x₀ h : ℝ} (hh : 0 ≤ h) : Monotone (gridPoint x₀ h) := by
  intro i j hij
  simp only [gridPoint_apply]
  gcongr

/-- Positivity of step size makes `gridPoint x₀ h` strictly monotone. -/
theorem strictMono_gridPoint {x₀ h : ℝ} (hh : 0 < h) : StrictMono (gridPoint x₀ h) := by
  intro i j hij
  simp only [gridPoint_apply]
  gcongr

/-! ### Private Gluing and Interval Helpers -/

private theorem hasDerivAt_if_le (a : ℝ) {f g f' g' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (h₀ : f a = g a) (h₁ : f' a = g' a) (s : ℝ) :
    HasDerivAt (fun x ↦ if a ≤ x then f x else g x) (if a ≤ s then f' s else g' s) s := by
  have h0 : HasDerivAt (fun t ↦ if 0 ≤ t then f (t + a) else g (t + a))
      (if 0 ≤ s - a then f' (s - a + a) else g' (s - a + a)) (s - a) :=
    TauCeti.hasDerivAt_if_nonneg
      (fun t ↦ by simpa using (hf (t + a)).comp t ((hasDerivAt_id t).add_const a))
      (fun t ↦ by simpa using (hg (t + a)).comp t ((hasDerivAt_id t).add_const a))
      (by simpa using h₀) (by simpa using h₁) (s - a)
  convert h0.comp s ((hasDerivAt_id s).sub_const a) using 1
  · ext x; simp
  · simp

private theorem iteratedDeriv_comp_add_const (n : ℕ) (f : ℝ → ℝ) (a t : ℝ) :
    iteratedDeriv n (fun x ↦ f (x + a)) t = iteratedDeriv n f (t + a) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun x ↦ f (x + a)) = fun x ↦ iteratedDeriv n f (x + a) :=
      funext (ih ·)
    rw [hfun, deriv_comp_add_const]

private theorem contDiff_if_le (a : ℝ) {n : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (h : ∀ i ≤ n, iteratedDeriv i f a = iteratedDeriv i g a) :
    ContDiff ℝ n (fun s ↦ if a ≤ s then f s else g s) := by
  have hf' : ContDiff ℝ n (fun t ↦ f (t + a)) := hf.comp (contDiff_id.add contDiff_const)
  have hg' : ContDiff ℝ n (fun t ↦ g (t + a)) := hg.comp (contDiff_id.add contDiff_const)
  have hglued : ContDiff ℝ n (fun t ↦ if 0 ≤ t then f (t + a) else g (t + a)) :=
    ContDiff.if_nonneg hf' hg' fun i hi ↦ by
      simpa [iteratedDeriv_comp_add_const] using h i hi
  convert hglued.comp (contDiff_id.sub (contDiff_const (c := a))) using 1
  ext x; simp

private lemma iteratedDeriv_le_one_eq {a : ℝ} {f f' g g' : ℝ → ℝ}
    (hf1 : ∀ x, HasDerivAt f (f' x) x) (hg1 : ∀ x, HasDerivAt g (g' x) x)
    (h0 : f a = g a) (h1 : f' a = g' a) :
    ∀ i ≤ 1, iteratedDeriv i f a = iteratedDeriv i g a := by
  intro i hi
  interval_cases i
  · simpa using h0
  · rw [iteratedDeriv_one, iteratedDeriv_one, (hf1 a).deriv, (hg1 a).deriv]; exact h1

private theorem iteratedDeriv_two_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (hf1 : ∀ x, HasDerivAt f (f' x) x) (hf2 : ∀ x, HasDerivAt f' (f'' x) x) (x : ℝ) :
    iteratedDeriv 2 f x = f'' x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv f = f' := funext fun y ↦ (hf1 y).deriv
  rw [hfun]
  exact (hf2 x).deriv

private theorem iteratedDeriv_le_two_eq {a : ℝ} {f f' f'' g g' g'' : ℝ → ℝ}
    (hf1 : ∀ x, HasDerivAt f (f' x) x) (hf2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hg1 : ∀ x, HasDerivAt g (g' x) x) (hg2 : ∀ x, HasDerivAt g' (g'' x) x)
    (h0 : f a = g a) (h1 : f' a = g' a) (h2 : f'' a = g'' a) :
    ∀ i ≤ 2, iteratedDeriv i f a = iteratedDeriv i g a := by
  intro i hi
  interval_cases i
  · simpa using h0
  · rw [iteratedDeriv_one, iteratedDeriv_one, (hf1 a).deriv, (hg1 a).deriv]; exact h1
  · rw [iteratedDeriv_two_of_hasDerivAt hf1 hf2, iteratedDeriv_two_of_hasDerivAt hg1 hg2]
    exact h2

private theorem iteratedDeriv_if_le_apply_left {n : ℕ} (a : ℝ) {f g : ℝ → ℝ} (c : ℝ)
    (hfg : ∀ x, x < a → f x = g x) (hsub : c < a) :
    iteratedDeriv n f c = iteratedDeriv n g c := by
  have hev : f =ᶠ[nhds c] g := by
    filter_upwards [IsOpen.mem_nhds isOpen_Iio hsub] with x hx
    exact hfg x hx
  exact Filter.EventuallyEq.iteratedDeriv_eq n hev

private lemma gridPoint_le_iff_le_div {x₀ h : ℝ} (hh : 0 < h) (k m : ℤ) (t : ℝ) :
    gridPoint x₀ h k ≤ t ↔ ((k - m : ℤ) : ℝ) ≤ (t - gridPoint x₀ h m) / h := by
  rw [le_div_iff₀ hh, ← gridPoint_sub]
  constructor <;> intro hle <;> linarith

private lemma le_gridPoint_iff_div_le {x₀ h : ℝ} (hh : 0 < h) (k m : ℤ) (t : ℝ) :
    t ≤ gridPoint x₀ h k ↔ (t - gridPoint x₀ h m) / h ≤ ((k - m : ℤ) : ℝ) := by
  rw [div_le_iff₀ hh, ← gridPoint_sub]
  constructor <;> intro hle <;> linarith

private lemma lt_gridPoint_iff_div_lt {x₀ h : ℝ} (hh : 0 < h) (k m : ℤ) (t : ℝ) :
    t < gridPoint x₀ h k ↔ (t - gridPoint x₀ h m) / h < ((k - m : ℤ) : ℝ) := by
  rw [div_lt_iff₀ hh, ← gridPoint_sub]
  constructor <;> intro hlt <;> linarith

private lemma zBasis_zero_gridPoint {x₀ h : ℝ} (hh : 0 < h) (k m : ℤ) (t : ℝ) :
    BSpline.zBasis (gridPoint x₀ h) 0 k t =
      if ((k - 1 - m : ℤ) : ℝ) ≤ (t - gridPoint x₀ h m) / h ∧
          (t - gridPoint x₀ h m) / h < ((k - m : ℤ) : ℝ) then 1 else 0 := by
  rw [BSpline.zBasis_zero]
  simp only [gridPoint_le_iff_le_div hh (k - 1) m t, lt_gridPoint_iff_div_lt hh k m t]

/-! ### 2. Quadratic B-Spline in Time -/

/-- Reference quadratic B-spline on `[0, 3]` with unit knot spacing. -/
noncomputable def refQuadBSpline (s : ℝ) : ℝ :=
  if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then 0 else (3 - s) ^ 2
    else (3 - s) ^ 2 - 3 * (2 - s) ^ 2 else s ^ 2 else 0

/-- Definitional equality for `refQuadBSpline`. -/
theorem refQuadBSpline_def :
    refQuadBSpline = fun s : ℝ ↦
      if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then 0 else (3 - s) ^ 2
        else (3 - s) ^ 2 - 3 * (2 - s) ^ 2 else s ^ 2 else 0 := rfl

/-- Pointwise evaluation of `refQuadBSpline`. -/
@[simp, grind =]
theorem refQuadBSpline_apply (s : ℝ) :
    refQuadBSpline s =
      if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then 0 else (3 - s) ^ 2
        else (3 - s) ^ 2 - 3 * (2 - s) ^ 2 else s ^ 2 else 0 := rfl

/-- Derivative of the reference quadratic B-spline `refQuadBSpline`. -/
noncomputable def refQuadBSplineDeriv (s : ℝ) : ℝ :=
  if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then 0 else -2 * (3 - s)
    else -2 * (3 - s) + 6 * (2 - s) else 2 * s else 0

/-- Definitional equality for `refQuadBSplineDeriv`. -/
theorem refQuadBSplineDeriv_def :
    refQuadBSplineDeriv = fun s : ℝ ↦
      if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then 0 else -2 * (3 - s)
        else -2 * (3 - s) + 6 * (2 - s) else 2 * s else 0 := rfl

/-- Pointwise evaluation of `refQuadBSplineDeriv`. -/
@[simp, grind =]
theorem refQuadBSplineDeriv_apply (s : ℝ) :
    refQuadBSplineDeriv s =
      if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then 0 else -2 * (3 - s)
        else -2 * (3 - s) + 6 * (2 - s) else 2 * s else 0 := rfl

private lemma hasDerivAt_quad_p1 (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s :=
  ((hasDerivAt_id s).fun_pow 2).congr_deriv (by simp)

private lemma hasDerivAt_quad_p2 (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (3 - x) ^ 2 - 3 * (2 - x) ^ 2) (-2 * (3 - s) + 6 * (2 - s)) s := by
  have h1 := ((hasDerivAt_id s).const_sub 3).fun_pow 2
  have h2 := (((hasDerivAt_id s).const_sub 2).fun_pow 2).const_mul 3
  exact (h1.sub h2).congr_deriv (by simp [id]; ring)

private lemma hasDerivAt_quad_p3 (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (3 - x) ^ 2) (-2 * (3 - s)) s :=
  (((hasDerivAt_id s).const_sub 3).fun_pow 2).congr_deriv (by simp)

/-- Global derivative of `refQuadBSpline`. -/
theorem hasDerivAt_refQuadBSpline (s : ℝ) :
    HasDerivAt refQuadBSpline (refQuadBSplineDeriv s) s := by
  let q3 : ℝ → ℝ := fun x ↦ if 3 ≤ x then 0 else (3 - x) ^ 2
  let q3' : ℝ → ℝ := fun x ↦ if 3 ≤ x then 0 else -2 * (3 - x)
  have hq3 : ∀ x, HasDerivAt q3 (q3' x) x :=
    hasDerivAt_if_le 3 (fun x ↦ hasDerivAt_const x 0) hasDerivAt_quad_p3 (by norm_num) (by norm_num)
  let q2 : ℝ → ℝ := fun x ↦ if 2 ≤ x then q3 x else (3 - x) ^ 2 - 3 * (2 - x) ^ 2
  let q2' : ℝ → ℝ := fun x ↦ if 2 ≤ x then q3' x else -2 * (3 - x) + 6 * (2 - x)
  have hq2 : ∀ x, HasDerivAt q2 (q2' x) x :=
    hasDerivAt_if_le 2 hq3 hasDerivAt_quad_p2 (by simp [q3]; norm_num) (by simp [q3']; norm_num)
  let q1 : ℝ → ℝ := fun x ↦ if 1 ≤ x then q2 x else x ^ 2
  let q1' : ℝ → ℝ := fun x ↦ if 1 ≤ x then q2' x else 2 * x
  have hq1 : ∀ x, HasDerivAt q1 (q1' x) x :=
    hasDerivAt_if_le 1 hq2 hasDerivAt_quad_p1 (by simp [q2, q3]; norm_num)
      (by simp [q2', q3']; norm_num)
  exact hasDerivAt_if_le 0 hq1 (fun x ↦ hasDerivAt_const x 0) (by simp [q1]) (by simp [q1']) s

/-- Global `C^1` regularity of `refQuadBSpline`. -/
theorem contDiff_one_refQuadBSpline : ContDiff ℝ 1 refQuadBSpline := by
  have hp1 : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  have hp2 : ContDiff ℝ 1 (fun x : ℝ ↦ (3 - x) ^ 2 - 3 * (2 - x) ^ 2) :=
    ((contDiff_const.sub contDiff_id).pow 2).sub
      (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2))
  have hp3 : ContDiff ℝ 1 (fun x : ℝ ↦ (3 - x) ^ 2) := (contDiff_const.sub contDiff_id).pow 2
  let q3 : ℝ → ℝ := fun x ↦ if 3 ≤ x then 0 else (3 - x) ^ 2
  have hq3 : ContDiff ℝ 1 q3 := contDiff_if_le 3 contDiff_const hp3 <|
    iteratedDeriv_le_one_eq (fun x ↦ hasDerivAt_const x 0) hasDerivAt_quad_p3
      (by norm_num) (by norm_num)
  let q2 : ℝ → ℝ := fun x ↦ if 2 ≤ x then q3 x else (3 - x) ^ 2 - 3 * (2 - x) ^ 2
  have hq2 : ContDiff ℝ 1 q2 := contDiff_if_le 2 hq3 hp2 fun i hi ↦ by
    rw [iteratedDeriv_if_le_apply_left 3 2 (fun x hx ↦ ite_eq_right (by linarith)) (by norm_num)]
    exact iteratedDeriv_le_one_eq hasDerivAt_quad_p3 hasDerivAt_quad_p2
      (by norm_num) (by norm_num) i hi
  let q1 : ℝ → ℝ := fun x ↦ if 1 ≤ x then q2 x else x ^ 2
  have hq1 : ContDiff ℝ 1 q1 := contDiff_if_le 1 hq2 hp1 fun i hi ↦ by
    rw [iteratedDeriv_if_le_apply_left 2 1 (fun x hx ↦ ite_eq_right (by linarith)) (by norm_num)]
    exact iteratedDeriv_le_one_eq hasDerivAt_quad_p2 hasDerivAt_quad_p1
      (by norm_num) (by norm_num) i hi
  exact contDiff_if_le 0 hq1 contDiff_const fun i hi ↦ by
    rw [iteratedDeriv_if_le_apply_left 1 0 (fun x hx ↦ ite_eq_right (by linarith)) (by norm_num)]
    exact iteratedDeriv_le_one_eq hasDerivAt_quad_p1 (fun x ↦ hasDerivAt_const x 0)
      (by norm_num) (by norm_num) i hi

/-- `refQuadBSpline` vanishes for `s ≤ 0`. -/
theorem refQuadBSpline_eq_zero_of_le {s : ℝ} (hs : s ≤ 0) : refQuadBSpline s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · rw [refQuadBSpline_apply, ite_eq_right hlt.not_ge]
  · simp [refQuadBSpline_apply]

/-- `refQuadBSpline` vanishes for `3 ≤ s`. -/
theorem refQuadBSpline_eq_zero_of_three_le {s : ℝ} (hs : 3 ≤ s) : refQuadBSpline s = 0 := by
  rw [refQuadBSpline_apply]
  split_ifs <;> first | rfl | linarith

/-- `refQuadBSplineDeriv` vanishes for `s ≤ 0`. -/
theorem refQuadBSplineDeriv_eq_zero_of_le {s : ℝ} (hs : s ≤ 0) : refQuadBSplineDeriv s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · rw [refQuadBSplineDeriv_apply, ite_eq_right hlt.not_ge]
  · simp [refQuadBSplineDeriv_apply]

/-- `refQuadBSplineDeriv` vanishes for `3 ≤ s`. -/
theorem refQuadBSplineDeriv_eq_zero_of_three_le {s : ℝ} (hs : 3 ≤ s) :
    refQuadBSplineDeriv s = 0 := by
  rw [refQuadBSplineDeriv_apply]
  split_ifs <;> first | rfl | linarith

/-- Global nonnegativity of `refQuadBSpline`. -/
theorem refQuadBSpline_nonneg (s : ℝ) : 0 ≤ refQuadBSpline s := by
  simp only [refQuadBSpline_apply]
  split_ifs with h0 h1 h2 h3
  · exact le_rfl
  · positivity
  · nlinarith [sq_nonneg (s - 3 / 2)]
  · positivity
  · exact le_rfl

/-- Global upper bound `refQuadBSpline s ≤ 2`. -/
theorem refQuadBSpline_le_two (s : ℝ) : refQuadBSpline s ≤ 2 := by
  simp only [refQuadBSpline_apply]
  split_ifs with h0 h1 h2 h3
  · norm_num
  · nlinarith
  · nlinarith [sq_nonneg (s - 3 / 2)]
  · nlinarith
  · norm_num

/-- Quadratic B-spline `B^j(t)` in time on a uniform grid with origin `t₀` and step `dt`. -/
noncomputable def quadBSpline (t₀ dt : ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  if dt ≤ 0 then 0 else refQuadBSpline ((t - gridPoint t₀ dt (j - 1)) / dt)

/-- Definitional equality for `quadBSpline`. -/
theorem quadBSpline_def (t₀ dt : ℝ) (j : ℤ) :
    quadBSpline t₀ dt j =
      fun t ↦ if dt ≤ 0 then 0 else refQuadBSpline ((t - gridPoint t₀ dt (j - 1)) / dt) := rfl

/-- Pointwise evaluation of `quadBSpline`. -/
@[simp, grind =]
theorem quadBSpline_apply (t₀ dt : ℝ) (j : ℤ) (t : ℝ) :
    quadBSpline t₀ dt j t =
      if dt ≤ 0 then 0 else refQuadBSpline ((t - gridPoint t₀ dt (j - 1)) / dt) := rfl

/-- Equivalence of `quadBSpline` with the normalized four-branch piecewise formula. -/
theorem quadBSpline_eq_piecewise {t₀ dt : ℝ} (hdt : 0 < dt) (j : ℤ) (t : ℝ) :
    quadBSpline t₀ dt j t =
      (1 / dt ^ 2) *
        if gridPoint t₀ dt (j - 1) ≤ t ∧ t ≤ gridPoint t₀ dt j then
          (gridPoint t₀ dt (j + 2) - t) ^ 2 - 3 * (gridPoint t₀ dt (j + 1) - t) ^ 2 +
            3 * (gridPoint t₀ dt j - t) ^ 2
        else if gridPoint t₀ dt j ≤ t ∧ t ≤ gridPoint t₀ dt (j + 1) then
          (gridPoint t₀ dt (j + 2) - t) ^ 2 - 3 * (gridPoint t₀ dt (j + 1) - t) ^ 2
        else if gridPoint t₀ dt (j + 1) ≤ t ∧ t ≤ gridPoint t₀ dt (j + 2) then
          (gridPoint t₀ dt (j + 2) - t) ^ 2
        else 0 := by
  have hdt0 : dt ≠ 0 := hdt.ne'
  rw [quadBSpline_apply, ite_eq_right hdt.not_ge]
  set s : ℝ := (t - gridPoint t₀ dt (j - 1)) / dt
  have ht_eq : t = gridPoint t₀ dt (j - 1) + s * dt := by simp only [s]; field_simp; ring
  have hknots : ∀ k : ℤ, gridPoint t₀ dt k = gridPoint t₀ dt (j - 1) + ((k - j + 1 : ℤ) : ℝ) * dt :=
    fun k ↦ by simp only [gridPoint_apply]; push_cast; ring
  have hjm1 : gridPoint t₀ dt (j - 1) ≤ t ↔ 0 ≤ s := by
    rw [gridPoint_le_iff_le_div hdt (j - 1) (j - 1)]; norm_num [s]
  have hj0 : gridPoint t₀ dt j ≤ t ↔ 1 ≤ s := by
    rw [gridPoint_le_iff_le_div hdt j (j - 1)]; norm_num [s]
  have hj0_le : t ≤ gridPoint t₀ dt j ↔ s ≤ 1 := by
    rw [le_gridPoint_iff_div_le hdt j (j - 1)]; norm_num [s]
  have hj1 : gridPoint t₀ dt (j + 1) ≤ t ↔ 2 ≤ s := by
    rw [gridPoint_le_iff_le_div hdt (j + 1) (j - 1)]; norm_num [s]
  have hj1_le : t ≤ gridPoint t₀ dt (j + 1) ↔ s ≤ 2 := by
    rw [le_gridPoint_iff_div_le hdt (j + 1) (j - 1)]; norm_num [s]
  have hj2_le : t ≤ gridPoint t₀ dt (j + 2) ↔ s ≤ 3 := by
    rw [le_gridPoint_iff_div_le hdt (j + 2) (j - 1)]; norm_num [s]
  simp only [hjm1, hj0_le, hj0, hj1_le, hj1, hj2_le]
  rw [show gridPoint t₀ dt j - t = (1 - s) * dt by rw [ht_eq, hknots j]; push_cast; ring,
    show gridPoint t₀ dt (j + 1) - t = (2 - s) * dt by rw [ht_eq, hknots (j + 1)]; push_cast; ring,
    show gridPoint t₀ dt (j + 2) - t = (3 - s) * dt by rw [ht_eq, hknots (j + 2)]; push_cast; ring,
    refQuadBSpline_apply]
  rcases lt_or_ge s 0 with hs0 | hs0
  · rw [ite_eq_right hs0.not_ge]; split_ifs <;> linarith
  · rcases lt_or_ge s 1 with hs1 | hs1
    · rw [ite_eq_left hs0, ite_eq_right hs1.not_ge, ite_eq_left ⟨hs0, hs1.le⟩]
      field_simp; ring
    · rcases eq_or_lt_of_le hs1 with hs1eq | hs1'
      · rw [← hs1eq]; norm_num; field_simp; ring
      · rcases lt_or_ge s 2 with hs2 | hs2
        · rw [ite_eq_left hs0, ite_eq_left hs1, ite_eq_right hs2.not_ge,
            ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨hs1, hs2.le⟩]
          field_simp
        · rcases eq_or_lt_of_le hs2 with hs2eq | hs2'
          · rw [← hs2eq]; norm_num; field_simp
          · rcases lt_or_ge s 3 with hs3 | hs3
            · rw [ite_eq_left hs0, ite_eq_left hs1, ite_eq_left hs2, ite_eq_right hs3.not_ge,
                ite_eq_right (fun h ↦ by linarith [h.2]),
                ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨hs2, hs3.le⟩]
              field_simp
            · rcases eq_or_lt_of_le hs3 with hs3eq | hs3'
              · rw [← hs3eq]; norm_num
              · rw [ite_eq_left hs0, ite_eq_left hs1, ite_eq_left hs2, ite_eq_left hs3,
                  ite_eq_right (fun h ↦ by linarith [h.2]),
                  ite_eq_right (fun h ↦ by linarith [h.2]),
                  ite_eq_right (fun h ↦ by linarith [h.2]), mul_zero]

/-- Relation between `quadBSpline` and the degree-`2` Cox–de Boor `BSpline.zBasis`:
`quadBSpline t₀ dt j t = 2 * BSpline.zBasis (gridPoint t₀ dt) 2 j t`. -/
theorem quadBSpline_eq_two_mul_zBasis {t₀ dt : ℝ} (hdt : 0 < dt) (j : ℤ) (t : ℝ) :
    quadBSpline t₀ dt j t = 2 * BSpline.zBasis (gridPoint t₀ dt) 2 j t := by
  have hdt0 : dt ≠ 0 := hdt.ne'
  rw [quadBSpline_apply, ite_eq_right hdt.not_ge]
  rw [BSpline.zBasis_succ, BSpline.zBasis_succ, BSpline.zBasis_succ,
    zBasis_zero_gridPoint hdt j (j - 1) t,
    zBasis_zero_gridPoint hdt (j + 1) (j - 1) t,
    zBasis_zero_gridPoint hdt (j + 1 + 1) (j - 1) t]
  set s : ℝ := (t - gridPoint t₀ dt (j - 1)) / dt
  have ht_eq : t = gridPoint t₀ dt (j - 1) + s * dt := by simp only [s]; field_simp; ring
  have hknots : ∀ k : ℤ, gridPoint t₀ dt k = gridPoint t₀ dt (j - 1) + ((k - j + 1 : ℤ) : ℝ) * dt :=
    fun k ↦ by simp only [gridPoint_apply]; push_cast; ring
  have d_sub : ∀ a b : ℤ, gridPoint t₀ dt a - gridPoint t₀ dt b = ((a - b : ℤ) : ℝ) * dt :=
    gridPoint_sub t₀ dt
  rw [show t - gridPoint t₀ dt (j - 1) = s * dt by rw [ht_eq]; ring,
    show t - gridPoint t₀ dt (j + 1 - 1) = (s - 1) * dt by
      rw [ht_eq, hknots (j + 1 - 1)]; push_cast; ring,
    show gridPoint t₀ dt (j + (1 : ℕ) + 1) - t = (3 - s) * dt by
      rw [ht_eq, hknots (j + (1 : ℕ) + 1)]; push_cast; ring,
    show gridPoint t₀ dt (j + (0 : ℕ) + 1) - t = (2 - s) * dt by
      rw [ht_eq, hknots (j + (0 : ℕ) + 1)]; push_cast; ring,
    show gridPoint t₀ dt (j + 1 + (0 : ℕ) + 1) - t = (3 - s) * dt by
      rw [ht_eq, hknots (j + 1 + (0 : ℕ) + 1)]; push_cast; ring,
    d_sub (j + (1 : ℕ)) (j - 1), d_sub (j + (0 : ℕ)) (j - 1),
    d_sub (j + (0 : ℕ) + 1) j, d_sub (j + (1 : ℕ) + 1) j,
    d_sub (j + 1 + (0 : ℕ)) (j + 1 - 1), d_sub (j + 1 + (0 : ℕ) + 1) (j + 1)]
  norm_num only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_zero, Int.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  rw [show (j : ℝ) - 1 - ((j : ℝ) - 1) = 0 by ring,
    show (j : ℝ) - ((j : ℝ) - 1) = 1 by ring,
    show (j : ℝ) + 1 - 1 - ((j : ℝ) - 1) = 1 by ring,
    show (j : ℝ) + 1 - ((j : ℝ) - 1) = 2 by ring,
    show (j : ℝ) + 1 + 1 - 1 - ((j : ℝ) - 1) = 2 by ring,
    show (j : ℝ) + 1 + 1 - ((j : ℝ) - 1) = 3 by ring, refQuadBSpline_apply]
  rcases lt_or_ge s 0 with hs0 | hs0
  · rw [ite_eq_right hs0.not_ge]
    rw [ite_eq_right (fun h ↦ by linarith [h.1]), ite_eq_right (fun h ↦ by linarith [h.1]),
      ite_eq_right (fun h ↦ by linarith [h.1])]; ring
  · rcases lt_or_ge s 1 with hs1 | hs1
    · rw [ite_eq_left hs0, ite_eq_right hs1.not_ge,
        ite_eq_left ⟨hs0, hs1⟩, ite_eq_right (fun h ↦ by linarith [h.1]),
        ite_eq_right (fun h ↦ by linarith [h.1])]
      field_simp; ring
    · rcases lt_or_ge s 2 with hs2 | hs2
      · rw [ite_eq_left hs0, ite_eq_left hs1, ite_eq_right hs2.not_ge,
          ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨hs1, hs2⟩,
          ite_eq_right (fun h ↦ by linarith [h.1])]
        field_simp; ring
      · rcases lt_or_ge s 3 with hs3 | hs3
        · rw [ite_eq_left hs0, ite_eq_left hs1, ite_eq_left hs2, ite_eq_right hs3.not_ge,
            ite_eq_right (fun h ↦ by linarith [h.2]),
            ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨hs2, hs3⟩]
          field_simp; ring
        · rw [ite_eq_left hs0, ite_eq_left hs1, ite_eq_left hs2, ite_eq_left hs3,
            ite_eq_right (fun h ↦ by linarith [h.2]),
            ite_eq_right (fun h ↦ by linarith [h.2]),
            ite_eq_right (fun h ↦ by linarith [h.2])]
          ring

/-- `quadBSpline t₀ dt j t = 0` for `t ≤ gridPoint t₀ dt (j - 1)`. -/
theorem quadBSpline_eq_zero_of_le_left {t₀ dt : ℝ} (j : ℤ) {t : ℝ}
    (ht : t ≤ gridPoint t₀ dt (j - 1)) : quadBSpline t₀ dt j t = 0 := by
  rw [quadBSpline_apply]
  split_ifs with hdt
  · rfl
  · push Not at hdt
    exact refQuadBSpline_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hdt.le)

/-- `quadBSpline t₀ dt j t = 0` for `gridPoint t₀ dt (j + 2) ≤ t`. -/
theorem quadBSpline_eq_zero_of_right_le {t₀ dt : ℝ} (j : ℤ) {t : ℝ}
    (ht : gridPoint t₀ dt (j + 2) ≤ t) : quadBSpline t₀ dt j t = 0 := by
  rw [quadBSpline_apply]
  split_ifs with hdt
  · rfl
  · push Not at hdt
    refine refQuadBSpline_eq_zero_of_three_le ?_
    rw [le_div_iff₀ hdt]
    have hdiff : gridPoint t₀ dt (j + 2) - gridPoint t₀ dt (j - 1) = 3 * dt := by
      rw [gridPoint_sub]; norm_num
    linarith

/-- Global nonnegativity of `quadBSpline`. -/
theorem quadBSpline_nonneg (t₀ dt : ℝ) (j : ℤ) (t : ℝ) : 0 ≤ quadBSpline t₀ dt j t := by
  rw [quadBSpline_apply]
  split_ifs
  · exact le_rfl
  · exact refQuadBSpline_nonneg _

/-- Global `C^1` regularity of `quadBSpline t₀ dt j`. -/
theorem contDiff_one_quadBSpline (t₀ dt : ℝ) (j : ℤ) : ContDiff ℝ 1 (quadBSpline t₀ dt j) := by
  by_cases hdt : dt ≤ 0
  · have hfun : quadBSpline t₀ dt j = fun _ ↦ 0 := funext fun t ↦ by simp [hdt]
    rw [hfun]
    exact contDiff_const
  · have hfun : quadBSpline t₀ dt j =
        fun t ↦ refQuadBSpline ((t - gridPoint t₀ dt (j - 1)) / dt) :=
      funext fun t ↦ by simp [hdt]
    rw [hfun]
    exact contDiff_one_refQuadBSpline.comp ((contDiff_id.sub contDiff_const).div_const dt)

/-- Explicit derivative of `quadBSpline t₀ dt j` for `0 < dt`. -/
theorem hasDerivAt_quadBSpline {t₀ dt : ℝ} (hdt : 0 < dt) (j : ℤ) (t : ℝ) :
    HasDerivAt (quadBSpline t₀ dt j)
      (refQuadBSplineDeriv ((t - gridPoint t₀ dt (j - 1)) / dt) / dt) t := by
  have hfun : quadBSpline t₀ dt j =
      fun τ ↦ refQuadBSpline ((τ - gridPoint t₀ dt (j - 1)) / dt) :=
    funext fun τ ↦ by simp [hdt.not_ge]
  rw [hfun]
  have hd := (hasDerivAt_refQuadBSpline ((t - gridPoint t₀ dt (j - 1)) / dt)).comp t
    (((hasDerivAt_id t).sub_const (gridPoint t₀ dt (j - 1))).div_const dt)
  rw [show refQuadBSplineDeriv ((t - gridPoint t₀ dt (j - 1)) / dt) / dt =
      refQuadBSplineDeriv ((t - gridPoint t₀ dt (j - 1)) / dt) * (1 / dt) by ring]
  exact hd

/-- Pointwise `deriv` formula for `quadBSpline t₀ dt j` when `0 < dt`. -/
theorem deriv_quadBSpline {t₀ dt : ℝ} (hdt : 0 < dt) (j : ℤ) (t : ℝ) :
    deriv (quadBSpline t₀ dt j) t =
      refQuadBSplineDeriv ((t - gridPoint t₀ dt (j - 1)) / dt) / dt :=
  (hasDerivAt_quadBSpline hdt j t).deriv

/-- Repaired nodal values of `quadBSpline` at all grid points `gridPoint t₀ dt k`. -/
theorem quadBSpline_gridPoint {t₀ dt : ℝ} (hdt : 0 < dt) (j k : ℤ) :
    quadBSpline t₀ dt j (gridPoint t₀ dt k) = if k = j ∨ k = j + 1 then 1 else 0 := by
  have hdt0 : dt ≠ 0 := hdt.ne'
  rw [quadBSpline_apply, ite_eq_right hdt.not_ge, gridPoint_sub]
  rw [show ((k - (j - 1) : ℤ) : ℝ) * dt / dt = ((k - j + 1 : ℤ) : ℝ) by
    field_simp; push_cast; ring]
  rcases lt_or_ge k j with hlt | hge
  · rw [ite_eq_right (by omega)]
    exact refQuadBSpline_eq_zero_of_le (by exact_mod_cast (by omega : k - j + 1 ≤ 0))
  · by_cases hk0 : k = j
    · rw [hk0, ite_eq_left (Or.inl rfl), show j - j + 1 = 1 by omega]
      simp [refQuadBSpline_apply]; norm_num
    · by_cases hk1 : k = j + 1
      · rw [hk1, ite_eq_left (Or.inr rfl), show j + 1 - j + 1 = 2 by omega]
        simp [refQuadBSpline_apply]; norm_num
      · rw [ite_eq_right (by omega)]
        exact refQuadBSpline_eq_zero_of_three_le (by exact_mod_cast (by omega : 3 ≤ k - j + 1))

/-- Repaired nodal derivatives of `quadBSpline` at all grid points `gridPoint t₀ dt k`. -/
theorem deriv_quadBSpline_gridPoint {t₀ dt : ℝ} (hdt : 0 < dt) (j k : ℤ) :
    deriv (quadBSpline t₀ dt j) (gridPoint t₀ dt k) =
      if k = j then 2 / dt else if k = j + 1 then -2 / dt else 0 := by
  have hdt0 : dt ≠ 0 := hdt.ne'
  rw [deriv_quadBSpline hdt, gridPoint_sub]
  rw [show ((k - (j - 1) : ℤ) : ℝ) * dt / dt = ((k - j + 1 : ℤ) : ℝ) by
    field_simp; push_cast; ring]
  rcases lt_or_ge k j with hlt | hge
  · rw [ite_eq_right hlt.ne, ite_eq_right (by omega),
      refQuadBSplineDeriv_eq_zero_of_le (by exact_mod_cast (by omega : k - j + 1 ≤ 0)), zero_div]
  · by_cases hk0 : k = j
    · rw [hk0, ite_eq_left rfl, show j - j + 1 = 1 by omega]
      simp [refQuadBSplineDeriv_apply]; ring
    · by_cases hk1 : k = j + 1
      · rw [hk1, ite_eq_right (by omega), ite_eq_left rfl, show j + 1 - j + 1 = 2 by omega]
        simp [refQuadBSplineDeriv_apply]; norm_num
      · rw [ite_eq_right hk0, ite_eq_right hk1,
          refQuadBSplineDeriv_eq_zero_of_three_le (by exact_mod_cast (by omega : 3 ≤ k - j + 1)),
          zero_div]

/-- `HasDerivAt` version of `deriv_quadBSpline_gridPoint` at `gridPoint t₀ dt k`. -/
theorem hasDerivAt_quadBSpline_gridPoint {t₀ dt : ℝ} (hdt : 0 < dt) (j k : ℤ) :
    HasDerivAt (quadBSpline t₀ dt j)
      (if k = j then 2 / dt else if k = j + 1 then -2 / dt else 0) (gridPoint t₀ dt k) := by
  rw [← deriv_quadBSpline_gridPoint hdt j k]
  exact (hasDerivAt_quadBSpline hdt j (gridPoint t₀ dt k)).differentiableAt.hasDerivAt

/-- Time-domain quadratic B-spline expansion `U(x, t) = ∑ j ∈ [-1, n], δ j x * B^j(t)`. -/
noncomputable def timeSplineApprox (t₀ dt : ℝ) (n : ℕ) (δ : ℤ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (-1 : ℤ) (n : ℤ), δ j x * quadBSpline t₀ dt j t

/-- Definitional equality for `timeSplineApprox`. -/
theorem timeSplineApprox_def (t₀ dt : ℝ) (n : ℕ) (δ : ℤ → ℝ → ℝ) (x : ℝ) :
    timeSplineApprox t₀ dt n δ x =
      fun t ↦ ∑ j ∈ Finset.Icc (-1 : ℤ) (n : ℤ), δ j x * quadBSpline t₀ dt j t := rfl

/-- Pointwise evaluation of `timeSplineApprox`. -/
@[simp, grind =]
theorem timeSplineApprox_apply (t₀ dt : ℝ) (n : ℕ) (δ : ℤ → ℝ → ℝ) (x t : ℝ) :
    timeSplineApprox t₀ dt n δ x t =
      ∑ j ∈ Finset.Icc (-1 : ℤ) (n : ℤ), δ j x * quadBSpline t₀ dt j t := rfl

/-- Global `C^1` regularity of `timeSplineApprox` in time. -/
theorem contDiff_one_timeSplineApprox (t₀ dt : ℝ) (n : ℕ) (δ : ℤ → ℝ → ℝ) (x : ℝ) :
    ContDiff ℝ 1 (timeSplineApprox t₀ dt n δ x) := by
  simpa [timeSplineApprox_def] using
    ContDiff.sum (s := Finset.Icc (-1 : ℤ) (n : ℤ))
      (f := fun j t ↦ δ j x * quadBSpline t₀ dt j t) fun j _ ↦
        contDiff_const.mul (contDiff_one_quadBSpline t₀ dt j)

/-- Nodal evaluation `U(x, t^k) = δ (k - 1) x + δ k x` for `k ∈ [0, n]`. -/
theorem timeSplineApprox_grid {t₀ dt : ℝ} (hdt : 0 < dt) {n : ℕ} (δ : ℤ → ℝ → ℝ) (x : ℝ)
    {k : ℤ} (hk : k ∈ Finset.Icc (0 : ℤ) (n : ℤ)) :
    timeSplineApprox t₀ dt n δ x (gridPoint t₀ dt k) = δ (k - 1) x + δ k x := by
  rw [Finset.mem_Icc] at hk
  rw [timeSplineApprox_apply]
  have h1 : k - 1 ∈ Finset.Icc (-1 : ℤ) (n : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2 : k ∈ Finset.Icc (-1 : ℤ) (n : ℤ) := Finset.mem_Icc.mpr ⟨by omega, hk.2⟩
  have hsum : ∑ j ∈ Finset.Icc (-1 : ℤ) (n : ℤ),
      δ j x * quadBSpline t₀ dt j (gridPoint t₀ dt k) =
      ∑ j ∈ ({k - 1, k} : Finset ℤ), δ j x * quadBSpline t₀ dt j (gridPoint t₀ dt k) := by
    symm
    refine Finset.sum_subset (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩)
      fun j _ hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [quadBSpline_gridPoint hdt j k, ite_eq_right (by omega), mul_zero]
  rw [hsum, Finset.sum_pair (by omega), quadBSpline_gridPoint hdt (k - 1) k,
    quadBSpline_gridPoint hdt k k, ite_eq_left (Or.inr (by omega)), ite_eq_left (Or.inl rfl)]
  ring

/-- Nodal time derivative `U_t(x, t^k) = (2 / dt) * (-δ (k - 1) x + δ k x)` for `k ∈ [0, n]`. -/
theorem hasDerivAt_timeSplineApprox_grid {t₀ dt : ℝ} (hdt : 0 < dt) {n : ℕ} (δ : ℤ → ℝ → ℝ)
    (x : ℝ) {k : ℤ} (hk : k ∈ Finset.Icc (0 : ℤ) (n : ℤ)) :
    HasDerivAt (timeSplineApprox t₀ dt n δ x) ((2 / dt) * (-δ (k - 1) x + δ k x))
      (gridPoint t₀ dt k) := by
  rw [Finset.mem_Icc] at hk
  have hd : HasDerivAt (timeSplineApprox t₀ dt n δ x)
      (∑ j ∈ Finset.Icc (-1 : ℤ) (n : ℤ),
        δ j x * (if k = j then 2 / dt else if k = j + 1 then -2 / dt else 0))
      (gridPoint t₀ dt k) := by
    rw [timeSplineApprox_def]
    exact HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_quadBSpline_gridPoint hdt j k).const_mul (δ j x)
  convert hd using 1
  have h1 : k - 1 ∈ Finset.Icc (-1 : ℤ) (n : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2 : k ∈ Finset.Icc (-1 : ℤ) (n : ℤ) := Finset.mem_Icc.mpr ⟨by omega, hk.2⟩
  symm
  have hsum : ∑ j ∈ Finset.Icc (-1 : ℤ) (n : ℤ),
      δ j x * (if k = j then 2 / dt else if k = j + 1 then -2 / dt else 0) =
      ∑ j ∈ ({k - 1, k} : Finset ℤ),
        δ j x * (if k = j then 2 / dt else if k = j + 1 then -2 / dt else 0) := by
    symm
    refine Finset.sum_subset (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩)
      fun j _ hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
  rw [hsum, Finset.sum_pair (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left rfl]
  ring

/-! ### 3. Cubic B-Spline in Space -/

/-- Reference cubic B-spline on `[0, 4]` with unit knot spacing. -/
noncomputable def refCubicBSpline (s : ℝ) : ℝ :=
  if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then if 4 ≤ s then 0 else (4 - s) ^ 3
    else 1 + 3 * (3 - s) + 3 * (3 - s) ^ 2 - 3 * (3 - s) ^ 3
    else 1 + 3 * (s - 1) + 3 * (s - 1) ^ 2 - 3 * (s - 1) ^ 3 else s ^ 3 else 0

/-- Definitional equality for `refCubicBSpline`. -/
theorem refCubicBSpline_def :
    refCubicBSpline = fun s : ℝ ↦
      if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then if 4 ≤ s then 0 else (4 - s) ^ 3
        else 1 + 3 * (3 - s) + 3 * (3 - s) ^ 2 - 3 * (3 - s) ^ 3
        else 1 + 3 * (s - 1) + 3 * (s - 1) ^ 2 - 3 * (s - 1) ^ 3 else s ^ 3 else 0 := rfl

/-- Pointwise evaluation of `refCubicBSpline`. -/
@[simp, grind =]
theorem refCubicBSpline_apply (s : ℝ) :
    refCubicBSpline s =
      if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then if 4 ≤ s then 0 else (4 - s) ^ 3
        else 1 + 3 * (3 - s) + 3 * (3 - s) ^ 2 - 3 * (3 - s) ^ 3
        else 1 + 3 * (s - 1) + 3 * (s - 1) ^ 2 - 3 * (s - 1) ^ 3 else s ^ 3 else 0 := rfl

/-- First derivative of the reference cubic B-spline `refCubicBSpline`. -/
noncomputable def refCubicBSplineDeriv (s : ℝ) : ℝ :=
  if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then if 4 ≤ s then 0 else -3 * (4 - s) ^ 2
    else -3 - 6 * (3 - s) + 9 * (3 - s) ^ 2
    else 3 + 6 * (s - 1) - 9 * (s - 1) ^ 2 else 3 * s ^ 2 else 0

/-- Definitional equality for `refCubicBSplineDeriv`. -/
theorem refCubicBSplineDeriv_def :
    refCubicBSplineDeriv = fun s : ℝ ↦
      if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then if 4 ≤ s then 0 else -3 * (4 - s) ^ 2
        else -3 - 6 * (3 - s) + 9 * (3 - s) ^ 2
        else 3 + 6 * (s - 1) - 9 * (s - 1) ^ 2 else 3 * s ^ 2 else 0 := rfl

/-- Pointwise evaluation of `refCubicBSplineDeriv`. -/
@[simp, grind =]
theorem refCubicBSplineDeriv_apply (s : ℝ) :
    refCubicBSplineDeriv s =
      if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then if 4 ≤ s then 0 else -3 * (4 - s) ^ 2
        else -3 - 6 * (3 - s) + 9 * (3 - s) ^ 2
        else 3 + 6 * (s - 1) - 9 * (s - 1) ^ 2 else 3 * s ^ 2 else 0 := rfl

/-- Second derivative of the reference cubic B-spline `refCubicBSpline`. -/
noncomputable def refCubicBSplineSecondDeriv (s : ℝ) : ℝ :=
  if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then if 4 ≤ s then 0 else 6 * (4 - s)
    else 6 - 18 * (3 - s) else 6 - 18 * (s - 1) else 6 * s else 0

/-- Definitional equality for `refCubicBSplineSecondDeriv`. -/
theorem refCubicBSplineSecondDeriv_def :
    refCubicBSplineSecondDeriv = fun s : ℝ ↦
      if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then if 4 ≤ s then 0 else 6 * (4 - s)
        else 6 - 18 * (3 - s) else 6 - 18 * (s - 1) else 6 * s else 0 := rfl

/-- Pointwise evaluation of `refCubicBSplineSecondDeriv`. -/
@[simp, grind =]
theorem refCubicBSplineSecondDeriv_apply (s : ℝ) :
    refCubicBSplineSecondDeriv s =
      if 0 ≤ s then if 1 ≤ s then if 2 ≤ s then if 3 ≤ s then if 4 ≤ s then 0 else 6 * (4 - s)
        else 6 - 18 * (3 - s) else 6 - 18 * (s - 1) else 6 * s else 0 := rfl

private lemma hasDerivAt_cub_p1 (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * s ^ 2) s :=
  ((hasDerivAt_id s).fun_pow 3).congr_deriv (by simp)

private lemma hasDerivAt_cub_p2 (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 + 3 * (x - 1) + 3 * (x - 1) ^ 2 - 3 * (x - 1) ^ 3)
      (3 + 6 * (s - 1) - 9 * (s - 1) ^ 2) s := by
  have h1 := (((hasDerivAt_id s).sub_const 1).const_mul 3).const_add 1
  have h2 := (((hasDerivAt_id s).sub_const 1).fun_pow 2).const_mul 3
  have h3 := (((hasDerivAt_id s).sub_const 1).fun_pow 3).const_mul 3
  exact ((h1.add h2).sub h3).congr_deriv (by simp [id]; ring)

private lemma hasDerivAt_cub_p3 (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 + 3 * (3 - x) + 3 * (3 - x) ^ 2 - 3 * (3 - x) ^ 3)
      (-3 - 6 * (3 - s) + 9 * (3 - s) ^ 2) s := by
  have h1 := (((hasDerivAt_id s).const_sub 3).const_mul 3).const_add 1
  have h2 := (((hasDerivAt_id s).const_sub 3).fun_pow 2).const_mul 3
  have h3 := (((hasDerivAt_id s).const_sub 3).fun_pow 3).const_mul 3
  exact ((h1.add h2).sub h3).congr_deriv (by simp [id]; ring)

private lemma hasDerivAt_cub_p4 (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (4 - x) ^ 3) (-3 * (4 - s) ^ 2) s :=
  (((hasDerivAt_id s).const_sub 4).fun_pow 3).congr_deriv (by simp)

private lemma hasDerivAt_cub_p1' (s : ℝ) : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * s) s :=
  (((hasDerivAt_id s).fun_pow 2).const_mul 3).congr_deriv (by simp [id]; ring)

private lemma hasDerivAt_cub_p2' (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 3 + 6 * (x - 1) - 9 * (x - 1) ^ 2) (6 - 18 * (s - 1)) s := by
  have h1 := (((hasDerivAt_id s).sub_const 1).const_mul 6).const_add 3
  have h2 := (((hasDerivAt_id s).sub_const 1).fun_pow 2).const_mul 9
  exact (h1.sub h2).congr_deriv (by simp [id]; ring)

private lemma hasDerivAt_cub_p3' (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -3 - 6 * (3 - x) + 9 * (3 - x) ^ 2) (6 - 18 * (3 - s)) s := by
  have h1 := (((hasDerivAt_id s).const_sub 3).const_mul 6).const_sub (-3)
  have h2 := (((hasDerivAt_id s).const_sub 3).fun_pow 2).const_mul 9
  exact (h1.add h2).congr_deriv (by simp [id]; ring)

private lemma hasDerivAt_cub_p4' (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -3 * (4 - x) ^ 2) (6 * (4 - s)) s :=
  ((((hasDerivAt_id s).const_sub 4).fun_pow 2).const_mul (-3)).congr_deriv (by simp [id]; ring)

/-- Global first derivative of `refCubicBSpline`. -/
theorem hasDerivAt_refCubicBSpline (s : ℝ) :
    HasDerivAt refCubicBSpline (refCubicBSplineDeriv s) s := by
  let c4 : ℝ → ℝ := fun x ↦ if 4 ≤ x then 0 else (4 - x) ^ 3
  let c4' : ℝ → ℝ := fun x ↦ if 4 ≤ x then 0 else -3 * (4 - x) ^ 2
  have hc4 : ∀ x, HasDerivAt c4 (c4' x) x :=
    hasDerivAt_if_le 4 (fun x ↦ hasDerivAt_const x 0) hasDerivAt_cub_p4 (by norm_num) (by norm_num)
  let c3 : ℝ → ℝ := fun x ↦ if 3 ≤ x then c4 x else
    1 + 3 * (3 - x) + 3 * (3 - x) ^ 2 - 3 * (3 - x) ^ 3
  let c3' : ℝ → ℝ := fun x ↦ if 3 ≤ x then c4' x else -3 - 6 * (3 - x) + 9 * (3 - x) ^ 2
  have hc3 : ∀ x, HasDerivAt c3 (c3' x) x :=
    hasDerivAt_if_le 3 hc4 hasDerivAt_cub_p3 (by simp [c4]; norm_num) (by simp [c4']; norm_num)
  let c2 : ℝ → ℝ := fun x ↦ if 2 ≤ x then c3 x else
    1 + 3 * (x - 1) + 3 * (x - 1) ^ 2 - 3 * (x - 1) ^ 3
  let c2' : ℝ → ℝ := fun x ↦ if 2 ≤ x then c3' x else 3 + 6 * (x - 1) - 9 * (x - 1) ^ 2
  have hc2 : ∀ x, HasDerivAt c2 (c2' x) x :=
    hasDerivAt_if_le 2 hc3 hasDerivAt_cub_p2 (by simp [c3, c4]; norm_num)
      (by simp [c3', c4']; norm_num)
  let c1 : ℝ → ℝ := fun x ↦ if 1 ≤ x then c2 x else x ^ 3
  let c1' : ℝ → ℝ := fun x ↦ if 1 ≤ x then c2' x else 3 * x ^ 2
  have hc1 : ∀ x, HasDerivAt c1 (c1' x) x :=
    hasDerivAt_if_le 1 hc2 hasDerivAt_cub_p1 (by simp [c2, c3, c4]) (by simp [c2', c3', c4'])
  exact hasDerivAt_if_le 0 hc1 (fun x ↦ hasDerivAt_const x 0)
    (by simp [c1]) (by simp [c1']) s

/-- Global derivative of `refCubicBSplineDeriv`. -/
theorem hasDerivAt_refCubicBSplineDeriv (s : ℝ) :
    HasDerivAt refCubicBSplineDeriv (refCubicBSplineSecondDeriv s) s := by
  let d4 : ℝ → ℝ := fun x ↦ if 4 ≤ x then 0 else -3 * (4 - x) ^ 2
  let d4' : ℝ → ℝ := fun x ↦ if 4 ≤ x then 0 else 6 * (4 - x)
  have hd4 : ∀ x, HasDerivAt d4 (d4' x) x :=
    hasDerivAt_if_le 4 (fun x ↦ hasDerivAt_const x 0) hasDerivAt_cub_p4' (by norm_num) (by norm_num)
  let d3 : ℝ → ℝ := fun x ↦ if 3 ≤ x then d4 x else -3 - 6 * (3 - x) + 9 * (3 - x) ^ 2
  let d3' : ℝ → ℝ := fun x ↦ if 3 ≤ x then d4' x else 6 - 18 * (3 - x)
  have hd3 : ∀ x, HasDerivAt d3 (d3' x) x :=
    hasDerivAt_if_le 3 hd4 hasDerivAt_cub_p3' (by simp [d4]; norm_num) (by simp [d4']; norm_num)
  let d2 : ℝ → ℝ := fun x ↦ if 2 ≤ x then d3 x else 3 + 6 * (x - 1) - 9 * (x - 1) ^ 2
  let d2' : ℝ → ℝ := fun x ↦ if 2 ≤ x then d3' x else 6 - 18 * (x - 1)
  have hd2 : ∀ x, HasDerivAt d2 (d2' x) x :=
    hasDerivAt_if_le 2 hd3 hasDerivAt_cub_p2' (by simp [d3, d4]; norm_num)
      (by simp [d3', d4']; norm_num)
  let d1 : ℝ → ℝ := fun x ↦ if 1 ≤ x then d2 x else 3 * x ^ 2
  let d1' : ℝ → ℝ := fun x ↦ if 1 ≤ x then d2' x else 6 * x
  have hd1 : ∀ x, HasDerivAt d1 (d1' x) x :=
    hasDerivAt_if_le 1 hd2 hasDerivAt_cub_p1' (by simp [d2, d3, d4]) (by simp [d2', d3', d4'])
  exact hasDerivAt_if_le 0 hd1 (fun x ↦ hasDerivAt_const x 0)
    (by simp [d1]) (by simp [d1']) s

/-- Global `C^2` regularity of `refCubicBSpline`. -/
theorem contDiff_two_refCubicBSpline : ContDiff ℝ 2 refCubicBSpline := by
  have hp1 : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 3) := contDiff_id.pow 3
  have hp2 : ContDiff ℝ 2 (fun x : ℝ ↦ 1 + 3 * (x - 1) + 3 * (x - 1) ^ 2 - 3 * (x - 1) ^ 3) :=
    (((contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))).sub
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 3)))
  have hp3 : ContDiff ℝ 2 (fun x : ℝ ↦ 1 + 3 * (3 - x) + 3 * (3 - x) ^ 2 - 3 * (3 - x) ^ 3) :=
    (((contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))).add
      (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2))).sub
      (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 3)))
  have hp4 : ContDiff ℝ 2 (fun x : ℝ ↦ (4 - x) ^ 3) := (contDiff_const.sub contDiff_id).pow 3
  let c4 : ℝ → ℝ := fun x ↦ if 4 ≤ x then 0 else (4 - x) ^ 3
  have hc4 : ContDiff ℝ 2 c4 := contDiff_if_le 4 contDiff_const hp4 <|
    iteratedDeriv_le_two_eq (fun x ↦ hasDerivAt_const x 0) (fun x ↦ hasDerivAt_const x 0)
      hasDerivAt_cub_p4 hasDerivAt_cub_p4' (by norm_num) (by norm_num) (by norm_num)
  let c3 : ℝ → ℝ := fun x ↦ if 3 ≤ x then c4 x else
    1 + 3 * (3 - x) + 3 * (3 - x) ^ 2 - 3 * (3 - x) ^ 3
  have hc3 : ContDiff ℝ 2 c3 := contDiff_if_le 3 hc4 hp3 fun i hi ↦ by
    rw [iteratedDeriv_if_le_apply_left 4 3 (fun x hx ↦ ite_eq_right (by linarith)) (by norm_num)]
    exact iteratedDeriv_le_two_eq hasDerivAt_cub_p4 hasDerivAt_cub_p4' hasDerivAt_cub_p3
      hasDerivAt_cub_p3' (by norm_num) (by norm_num) (by norm_num) i hi
  let c2 : ℝ → ℝ := fun x ↦ if 2 ≤ x then c3 x else
    1 + 3 * (x - 1) + 3 * (x - 1) ^ 2 - 3 * (x - 1) ^ 3
  have hc2 : ContDiff ℝ 2 c2 := contDiff_if_le 2 hc3 hp2 fun i hi ↦ by
    rw [iteratedDeriv_if_le_apply_left 3 2 (fun x hx ↦ ite_eq_right (by linarith)) (by norm_num)]
    exact iteratedDeriv_le_two_eq hasDerivAt_cub_p3 hasDerivAt_cub_p3' hasDerivAt_cub_p2
      hasDerivAt_cub_p2' (by norm_num) (by norm_num) (by norm_num) i hi
  let c1 : ℝ → ℝ := fun x ↦ if 1 ≤ x then c2 x else x ^ 3
  have hc1 : ContDiff ℝ 2 c1 := contDiff_if_le 1 hc2 hp1 fun i hi ↦ by
    rw [iteratedDeriv_if_le_apply_left 2 1 (fun x hx ↦ ite_eq_right (by linarith)) (by norm_num)]
    exact iteratedDeriv_le_two_eq hasDerivAt_cub_p2 hasDerivAt_cub_p2' hasDerivAt_cub_p1
      hasDerivAt_cub_p1' (by norm_num) (by norm_num) (by norm_num) i hi
  exact contDiff_if_le 0 hc1 contDiff_const fun i hi ↦ by
    rw [iteratedDeriv_if_le_apply_left 1 0 (fun x hx ↦ ite_eq_right (by linarith)) (by norm_num)]
    exact iteratedDeriv_le_two_eq hasDerivAt_cub_p1 hasDerivAt_cub_p1'
      (fun x ↦ hasDerivAt_const x 0) (fun x ↦ hasDerivAt_const x 0)
      (by norm_num) (by norm_num) (by norm_num) i hi

/-- `refCubicBSpline` vanishes for `s ≤ 0`. -/
theorem refCubicBSpline_eq_zero_of_le {s : ℝ} (hs : s ≤ 0) : refCubicBSpline s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · rw [refCubicBSpline_apply, ite_eq_right hlt.not_ge]
  · simp [refCubicBSpline_apply]

/-- `refCubicBSpline` vanishes for `4 ≤ s`. -/
theorem refCubicBSpline_eq_zero_of_four_le {s : ℝ} (hs : 4 ≤ s) : refCubicBSpline s = 0 := by
  rw [refCubicBSpline_apply]
  split_ifs <;> first | rfl | linarith

/-- `refCubicBSplineDeriv` vanishes for `s ≤ 0`. -/
theorem refCubicBSplineDeriv_eq_zero_of_le {s : ℝ} (hs : s ≤ 0) : refCubicBSplineDeriv s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · rw [refCubicBSplineDeriv_apply, ite_eq_right hlt.not_ge]
  · simp [refCubicBSplineDeriv_apply]

/-- `refCubicBSplineDeriv` vanishes for `4 ≤ s`. -/
theorem refCubicBSplineDeriv_eq_zero_of_four_le {s : ℝ} (hs : 4 ≤ s) :
    refCubicBSplineDeriv s = 0 := by
  rw [refCubicBSplineDeriv_apply]
  split_ifs <;> first | rfl | linarith

/-- `refCubicBSplineSecondDeriv` vanishes for `s ≤ 0`. -/
theorem refCubicBSplineSecondDeriv_eq_zero_of_le {s : ℝ} (hs : s ≤ 0) :
    refCubicBSplineSecondDeriv s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · rw [refCubicBSplineSecondDeriv_apply, ite_eq_right hlt.not_ge]
  · simp [refCubicBSplineSecondDeriv_apply]

/-- `refCubicBSplineSecondDeriv` vanishes for `4 ≤ s`. -/
theorem refCubicBSplineSecondDeriv_eq_zero_of_four_le {s : ℝ} (hs : 4 ≤ s) :
    refCubicBSplineSecondDeriv s = 0 := by
  rw [refCubicBSplineSecondDeriv_apply]
  split_ifs <;> first | rfl | linarith

/-- Global nonnegativity of `refCubicBSpline`. -/
theorem refCubicBSpline_nonneg (s : ℝ) : 0 ≤ refCubicBSpline s := by
  simp only [refCubicBSpline_apply]
  split_ifs with h0 h1 h2 h3 h4
  · exact le_rfl
  · have : 0 ≤ 4 - s := by linarith
    positivity
  · have : 0 ≤ 3 - s := by linarith
    have : 3 - s ≤ 1 := by linarith
    nlinarith [sq_nonneg (3 - s)]
  · have : 0 ≤ s - 1 := by linarith
    have : s - 1 ≤ 1 := by linarith
    nlinarith [sq_nonneg (s - 1)]
  · positivity
  · exact le_rfl

/-- Cubic B-spline `B_i(x)` in space on a uniform grid with origin `x₀` and step `h`. -/
noncomputable def cubicBSpline (x₀ h : ℝ) (i : ℤ) (x : ℝ) : ℝ :=
  if h ≤ 0 then 0 else refCubicBSpline ((x - gridPoint x₀ h (i - 2)) / h)

/-- Definitional equality for `cubicBSpline`. -/
theorem cubicBSpline_def (x₀ h : ℝ) (i : ℤ) :
    cubicBSpline x₀ h i =
      fun x ↦ if h ≤ 0 then 0 else refCubicBSpline ((x - gridPoint x₀ h (i - 2)) / h) := rfl

/-- Pointwise evaluation of `cubicBSpline`. -/
@[simp, grind =]
theorem cubicBSpline_apply (x₀ h : ℝ) (i : ℤ) (x : ℝ) :
    cubicBSpline x₀ h i x =
      if h ≤ 0 then 0 else refCubicBSpline ((x - gridPoint x₀ h (i - 2)) / h) := rfl

/-- Equivalence of `cubicBSpline` with the repaired five-branch piecewise formula. -/
theorem cubicBSpline_eq_piecewise {x₀ h : ℝ} (hh : 0 < h) (i : ℤ) (x : ℝ) :
    cubicBSpline x₀ h i x =
      (1 / h ^ 3) *
        if gridPoint x₀ h (i - 2) ≤ x ∧ x ≤ gridPoint x₀ h (i - 1) then
          (x - gridPoint x₀ h (i - 2)) ^ 3
        else if gridPoint x₀ h (i - 1) ≤ x ∧ x ≤ gridPoint x₀ h i then
          h ^ 3 + 3 * h ^ 2 * (x - gridPoint x₀ h (i - 1)) +
            3 * h * (x - gridPoint x₀ h (i - 1)) ^ 2 - 3 * (x - gridPoint x₀ h (i - 1)) ^ 3
        else if gridPoint x₀ h i ≤ x ∧ x ≤ gridPoint x₀ h (i + 1) then
          h ^ 3 + 3 * h ^ 2 * (gridPoint x₀ h (i + 1) - x) +
            3 * h * (gridPoint x₀ h (i + 1) - x) ^ 2 - 3 * (gridPoint x₀ h (i + 1) - x) ^ 3
        else if gridPoint x₀ h (i + 1) ≤ x ∧ x ≤ gridPoint x₀ h (i + 2) then
          (gridPoint x₀ h (i + 2) - x) ^ 3
        else 0 := by
  have hh0 : h ≠ 0 := hh.ne'
  rw [cubicBSpline_apply, ite_eq_right hh.not_ge]
  set s : ℝ := (x - gridPoint x₀ h (i - 2)) / h
  have hx_eq : x = gridPoint x₀ h (i - 2) + s * h := by simp only [s]; field_simp; ring
  have hknots : ∀ k : ℤ, gridPoint x₀ h k = gridPoint x₀ h (i - 2) + ((k - i + 2 : ℤ) : ℝ) * h :=
    fun k ↦ by simp only [gridPoint_apply]; push_cast; ring
  have hm2 : gridPoint x₀ h (i - 2) ≤ x ↔ 0 ≤ s := by
    rw [gridPoint_le_iff_le_div hh (i - 2) (i - 2)]; norm_num [s]
  have hm1_r : x ≤ gridPoint x₀ h (i - 1) ↔ s ≤ 1 := by
    rw [le_gridPoint_iff_div_le hh (i - 1) (i - 2)]; norm_num [s]
  have hm1_l : gridPoint x₀ h (i - 1) ≤ x ↔ 1 ≤ s := by
    rw [gridPoint_le_iff_le_div hh (i - 1) (i - 2)]; norm_num [s]
  have h0_r : x ≤ gridPoint x₀ h i ↔ s ≤ 2 := by
    rw [le_gridPoint_iff_div_le hh i (i - 2)]; norm_num [s]
  have h0_l : gridPoint x₀ h i ≤ x ↔ 2 ≤ s := by
    rw [gridPoint_le_iff_le_div hh i (i - 2)]; norm_num [s]
  have hp1_r : x ≤ gridPoint x₀ h (i + 1) ↔ s ≤ 3 := by
    rw [le_gridPoint_iff_div_le hh (i + 1) (i - 2)]; norm_num [s]
  have hp1_l : gridPoint x₀ h (i + 1) ≤ x ↔ 3 ≤ s := by
    rw [gridPoint_le_iff_le_div hh (i + 1) (i - 2)]; norm_num [s]
  have hp2_r : x ≤ gridPoint x₀ h (i + 2) ↔ s ≤ 4 := by
    rw [le_gridPoint_iff_div_le hh (i + 2) (i - 2)]; norm_num [s]
  simp only [hm2, hm1_r, hm1_l, h0_r, h0_l, hp1_r, hp1_l, hp2_r]
  rw [show x - gridPoint x₀ h (i - 2) = s * h by rw [hx_eq]; ring,
    show x - gridPoint x₀ h (i - 1) = (s - 1) * h by rw [hx_eq, hknots (i - 1)]; push_cast; ring,
    show gridPoint x₀ h (i + 1) - x = (3 - s) * h by rw [hx_eq, hknots (i + 1)]; push_cast; ring,
    show gridPoint x₀ h (i + 2) - x = (4 - s) * h by rw [hx_eq, hknots (i + 2)]; push_cast; ring,
    refCubicBSpline_apply]
  rcases lt_or_ge s 0 with hs0 | hs0
  · rw [ite_eq_right hs0.not_ge]; split_ifs <;> linarith
  · rcases lt_or_ge s 1 with hs1 | hs1
    · rw [ite_eq_left hs0, ite_eq_right hs1.not_ge, ite_eq_left ⟨hs0, hs1.le⟩]
      field_simp
    · rcases eq_or_lt_of_le hs1 with hs1eq | hs1'
      · rw [← hs1eq]; norm_num; field_simp
      · rcases lt_or_ge s 2 with hs2 | hs2
        · rw [ite_eq_left hs0, ite_eq_left hs1, ite_eq_right hs2.not_ge,
            ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨hs1, hs2.le⟩]
          field_simp
        · rcases eq_or_lt_of_le hs2 with hs2eq | hs2'
          · rw [← hs2eq]; norm_num; field_simp; ring
          · rcases lt_or_ge s 3 with hs3 | hs3
            · rw [ite_eq_left hs0, ite_eq_left hs1, ite_eq_left hs2, ite_eq_right hs3.not_ge,
                ite_eq_right (fun h ↦ by linarith [h.2]),
                ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨hs2, hs3.le⟩]
              field_simp
            · rcases eq_or_lt_of_le hs3 with hs3eq | hs3'
              · rw [← hs3eq]; norm_num; field_simp
              · rcases lt_or_ge s 4 with hs4 | hs4
                · rw [ite_eq_left hs0, ite_eq_left hs1, ite_eq_left hs2, ite_eq_left hs3,
                    ite_eq_right hs4.not_ge, ite_eq_right (fun h ↦ by linarith [h.2]),
                    ite_eq_right (fun h ↦ by linarith [h.2]),
                    ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨hs3, hs4.le⟩]
                  field_simp
                · rcases eq_or_lt_of_le hs4 with hs4eq | hs4'
                  · rw [← hs4eq]; norm_num
                  · rw [ite_eq_left hs0, ite_eq_left hs1, ite_eq_left hs2, ite_eq_left hs3,
                      ite_eq_left hs4, ite_eq_right (fun h ↦ by linarith [h.2]),
                      ite_eq_right (fun h ↦ by linarith [h.2]),
                      ite_eq_right (fun h ↦ by linarith [h.2]),
                      ite_eq_right (fun h ↦ by linarith [h.2]), mul_zero]

/-- Relation between `cubicBSpline` and the degree-`3` Cox–de Boor `BSpline.zBasis`:
`cubicBSpline x₀ h i x = 6 * BSpline.zBasis (gridPoint x₀ h) 3 (i - 1) x`. -/
theorem cubicBSpline_eq_six_mul_zBasis {x₀ h : ℝ} (hh : 0 < h) (i : ℤ) (x : ℝ) :
    cubicBSpline x₀ h i x = 6 * BSpline.zBasis (gridPoint x₀ h) 3 (i - 1) x := by
  have hh0 : h ≠ 0 := hh.ne'
  rw [BSpline.zBasis_succ]
  have hz1 : BSpline.zBasis (gridPoint x₀ h) 2 (i - 1) x = quadBSpline x₀ h (i - 1) x / 2 := by
    rw [quadBSpline_eq_two_mul_zBasis hh (i - 1) x]; ring
  have hz2 : BSpline.zBasis (gridPoint x₀ h) 2 i x = quadBSpline x₀ h i x / 2 := by
    rw [quadBSpline_eq_two_mul_zBasis hh i x]; ring
  rw [show i - 1 + 1 = i by omega, hz1, hz2,
    cubicBSpline_apply, quadBSpline_apply, quadBSpline_apply,
    ite_eq_right hh.not_ge, ite_eq_right hh.not_ge, ite_eq_right hh.not_ge]
  set s : ℝ := (x - gridPoint x₀ h (i - 2)) / h
  have hx_eq : x = gridPoint x₀ h (i - 2) + s * h := by simp only [s]; field_simp; ring
  have hknots : ∀ k : ℤ, gridPoint x₀ h k = gridPoint x₀ h (i - 2) + ((k - i + 2 : ℤ) : ℝ) * h :=
    fun k ↦ by simp only [gridPoint_apply]; push_cast; ring
  rw [show (x - gridPoint x₀ h (i - 1 - 1)) / h = s by simp [show i - 1 - 1 = i - 2 by omega, s],
    show (x - gridPoint x₀ h (i - 1)) / h = s - 1 by
      rw [hx_eq, hknots (i - 1)]; push_cast; field_simp; ring,
    show x - gridPoint x₀ h (i - 1 - 1) = s * h by
      rw [show i - 1 - 1 = i - 2 by omega, hx_eq]; ring,
    show gridPoint x₀ h (i - 1 + (2 : ℕ) + 1) - x = (4 - s) * h by
      rw [hx_eq, hknots (i - 1 + (2 : ℕ) + 1)]; push_cast; ring,
    show gridPoint x₀ h (i - 1 + (2 : ℕ)) - gridPoint x₀ h (i - 1 - 1) = 3 * h by
      rw [gridPoint_sub]; push_cast; ring,
    show gridPoint x₀ h (i - 1 + (2 : ℕ) + 1) - gridPoint x₀ h (i - 1) = 3 * h by
      rw [gridPoint_sub]; push_cast; ring]
  simp only [refCubicBSpline_apply, refQuadBSpline_apply]
  rcases lt_or_ge s 0 with hs0 | hs0
  · simp [hs0.not_ge, (by linarith : ¬ 0 ≤ s - 1)]
  · rcases lt_or_ge s 1 with hs1 | hs1
    · simp [hs0, hs1.not_ge, (by linarith : ¬ 0 ≤ s - 1)]; field_simp; ring
    · rcases lt_or_ge s 2 with hs2 | hs2
      · simp [hs0, hs1, hs2.not_ge, (by linarith : 0 ≤ s - 1), (by linarith : ¬ 1 ≤ s - 1)]
        field_simp; ring
      · rcases lt_or_ge s 3 with hs3 | hs3
        · simp [hs0, hs1, hs2, hs3.not_ge, (by linarith : 0 ≤ s - 1), (by linarith : 1 ≤ s - 1),
            (by linarith : ¬ 2 ≤ s - 1)]
          field_simp; ring
        · rcases lt_or_ge s 4 with hs4 | hs4
          · simp [hs0, hs1, hs2, hs3, hs4.not_ge, (by linarith : 0 ≤ s - 1),
              (by linarith : 1 ≤ s - 1), (by linarith : 2 ≤ s - 1), (by linarith : ¬ 3 ≤ s - 1)]
            field_simp; ring
          · simp [hs0, hs1, hs2, hs3, hs4, (by linarith : 0 ≤ s - 1), (by linarith : 1 ≤ s - 1),
              (by linarith : 2 ≤ s - 1), (by linarith : 3 ≤ s - 1)]

/-- `cubicBSpline x₀ h i x = 0` for `x ≤ gridPoint x₀ h (i - 2)`. -/
theorem cubicBSpline_eq_zero_of_le_left {x₀ h : ℝ} (i : ℤ) {x : ℝ}
    (hx : x ≤ gridPoint x₀ h (i - 2)) : cubicBSpline x₀ h i x = 0 := by
  rw [cubicBSpline_apply]
  split_ifs with hh
  · rfl
  · push Not at hh
    exact refCubicBSpline_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hh.le)

/-- `cubicBSpline x₀ h i x = 0` for `gridPoint x₀ h (i + 2) ≤ x`. -/
theorem cubicBSpline_eq_zero_of_right_le {x₀ h : ℝ} (i : ℤ) {x : ℝ}
    (hx : gridPoint x₀ h (i + 2) ≤ x) : cubicBSpline x₀ h i x = 0 := by
  rw [cubicBSpline_apply]
  split_ifs with hh
  · rfl
  · push Not at hh
    refine refCubicBSpline_eq_zero_of_four_le ?_
    rw [le_div_iff₀ hh]
    have hdiff : gridPoint x₀ h (i + 2) - gridPoint x₀ h (i - 2) = 4 * h := by
      rw [gridPoint_sub]; norm_num
    linarith

/-- Global nonnegativity of `cubicBSpline`. -/
theorem cubicBSpline_nonneg (x₀ h : ℝ) (i : ℤ) (x : ℝ) : 0 ≤ cubicBSpline x₀ h i x := by
  rw [cubicBSpline_apply]
  split_ifs
  · exact le_rfl
  · exact refCubicBSpline_nonneg _

/-- Global `C^2` regularity of `cubicBSpline x₀ h i`. -/
theorem contDiff_two_cubicBSpline (x₀ h : ℝ) (i : ℤ) : ContDiff ℝ 2 (cubicBSpline x₀ h i) := by
  by_cases hh : h ≤ 0
  · have hfun : cubicBSpline x₀ h i = fun _ ↦ 0 := funext fun x ↦ by simp [hh]
    rw [hfun]
    exact contDiff_const
  · have hfun : cubicBSpline x₀ h i =
        fun x ↦ refCubicBSpline ((x - gridPoint x₀ h (i - 2)) / h) :=
      funext fun x ↦ by simp [hh]
    rw [hfun]
    exact contDiff_two_refCubicBSpline.comp ((contDiff_id.sub contDiff_const).div_const h)

/-- Explicit first derivative of `cubicBSpline x₀ h i` for `0 < h`. -/
theorem hasDerivAt_cubicBSpline {x₀ h : ℝ} (hh : 0 < h) (i : ℤ) (x : ℝ) :
    HasDerivAt (cubicBSpline x₀ h i)
      (refCubicBSplineDeriv ((x - gridPoint x₀ h (i - 2)) / h) / h) x := by
  have hfun : cubicBSpline x₀ h i =
      fun ξ ↦ refCubicBSpline ((ξ - gridPoint x₀ h (i - 2)) / h) :=
    funext fun ξ ↦ by simp [hh.not_ge]
  rw [hfun]
  have hd := (hasDerivAt_refCubicBSpline ((x - gridPoint x₀ h (i - 2)) / h)).comp x
    (((hasDerivAt_id x).sub_const (gridPoint x₀ h (i - 2))).div_const h)
  rw [show refCubicBSplineDeriv ((x - gridPoint x₀ h (i - 2)) / h) / h =
      refCubicBSplineDeriv ((x - gridPoint x₀ h (i - 2)) / h) * (1 / h) by ring]
  exact hd

/-- Pointwise `deriv` formula for `cubicBSpline x₀ h i` when `0 < h`. -/
theorem deriv_cubicBSpline {x₀ h : ℝ} (hh : 0 < h) (i : ℤ) (x : ℝ) :
    deriv (cubicBSpline x₀ h i) x =
      refCubicBSplineDeriv ((x - gridPoint x₀ h (i - 2)) / h) / h :=
  (hasDerivAt_cubicBSpline hh i x).deriv

/-- Explicit second derivative of `cubicBSpline x₀ h i` for `0 < h`. -/
theorem hasDerivAt_cubicBSplineDeriv {x₀ h : ℝ} (hh : 0 < h) (i : ℤ) (x : ℝ) :
    HasDerivAt (deriv (cubicBSpline x₀ h i))
      (refCubicBSplineSecondDeriv ((x - gridPoint x₀ h (i - 2)) / h) / h ^ 2) x := by
  have hfun : deriv (cubicBSpline x₀ h i) =
      fun ξ ↦ refCubicBSplineDeriv ((ξ - gridPoint x₀ h (i - 2)) / h) / h :=
    funext (deriv_cubicBSpline hh i)
  rw [hfun]
  have hd := ((hasDerivAt_refCubicBSplineDeriv ((x - gridPoint x₀ h (i - 2)) / h)).comp x
    (((hasDerivAt_id x).sub_const (gridPoint x₀ h (i - 2))).div_const h)).div_const h
  rw [show refCubicBSplineSecondDeriv ((x - gridPoint x₀ h (i - 2)) / h) / h ^ 2 =
      refCubicBSplineSecondDeriv ((x - gridPoint x₀ h (i - 2)) / h) * (1 / h) / h by ring]
  exact hd

/-- Pointwise second `deriv` formula for `cubicBSpline x₀ h i` when `0 < h`. -/
theorem deriv_deriv_cubicBSpline {x₀ h : ℝ} (hh : 0 < h) (i : ℤ) (x : ℝ) :
    deriv (deriv (cubicBSpline x₀ h i)) x =
      refCubicBSplineSecondDeriv ((x - gridPoint x₀ h (i - 2)) / h) / h ^ 2 :=
  (hasDerivAt_cubicBSplineDeriv hh i x).deriv

/-- Nodal values of `cubicBSpline` at all grid points `gridPoint x₀ h k`. -/
theorem cubicBSpline_gridPoint {x₀ h : ℝ} (hh : 0 < h) (i k : ℤ) :
    cubicBSpline x₀ h i (gridPoint x₀ h k) =
      if k = i - 1 ∨ k = i + 1 then 1 else if k = i then 4 else 0 := by
  have hh0 : h ≠ 0 := hh.ne'
  rw [cubicBSpline_apply, ite_eq_right hh.not_ge, gridPoint_sub,
    show ((k - (i - 2) : ℤ) : ℝ) * h / h = ((k - i + 2 : ℤ) : ℝ) by field_simp; push_cast; ring]
  rcases lt_or_ge k (i - 1) with hlt | hge
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact refCubicBSpline_eq_zero_of_le (by exact_mod_cast (by omega : k - i + 2 ≤ 0))
  · by_cases hk1 : k = i - 1
    · rw [hk1, ite_eq_left (Or.inl rfl), show i - 1 - i + 2 = 1 by omega]
      simp [refCubicBSpline_apply]
    · by_cases hk2 : k = i
      · rw [hk2, ite_eq_right (by omega), ite_eq_left rfl, show i - i + 2 = 2 by omega]
        simp [refCubicBSpline_apply]; norm_num
      · by_cases hk3 : k = i + 1
        · rw [hk3, ite_eq_left (Or.inr rfl), show i + 1 - i + 2 = 3 by omega]
          simp [refCubicBSpline_apply]; norm_num
        · rw [ite_eq_right (by omega), ite_eq_right hk2]
          exact refCubicBSpline_eq_zero_of_four_le (by exact_mod_cast (by omega : 4 ≤ k - i + 2))

/-- Repaired nodal first derivatives of `cubicBSpline` at all grid points `gridPoint x₀ h k`. -/
theorem deriv_cubicBSpline_gridPoint {x₀ h : ℝ} (hh : 0 < h) (i k : ℤ) :
    deriv (cubicBSpline x₀ h i) (gridPoint x₀ h k) =
      if k = i - 1 then 3 / h else if k = i + 1 then -3 / h else 0 := by
  have hh0 : h ≠ 0 := hh.ne'
  rw [deriv_cubicBSpline hh, gridPoint_sub,
    show ((k - (i - 2) : ℤ) : ℝ) * h / h = ((k - i + 2 : ℤ) : ℝ) by field_simp; push_cast; ring]
  rcases lt_or_ge k (i - 1) with hlt | hge
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      refCubicBSplineDeriv_eq_zero_of_le (by exact_mod_cast (by omega : k - i + 2 ≤ 0)), zero_div]
  · by_cases hk1 : k = i - 1
    · rw [hk1, ite_eq_left rfl, show i - 1 - i + 2 = 1 by omega]
      simp [refCubicBSplineDeriv_apply]
    · by_cases hk2 : k = i
      · rw [hk2, ite_eq_right (by omega), ite_eq_right (by omega), show i - i + 2 = 2 by omega]
        simp [refCubicBSplineDeriv_apply]; norm_num
      · by_cases hk3 : k = i + 1
        · rw [hk3, ite_eq_right (by omega), ite_eq_left rfl, show i + 1 - i + 2 = 3 by omega]
          simp [refCubicBSplineDeriv_apply]; norm_num
        · rw [ite_eq_right hk1, ite_eq_right hk3,
            refCubicBSplineDeriv_eq_zero_of_four_le (by exact_mod_cast (by omega : 4 ≤ k - i + 2)),
            zero_div]

/-- `HasDerivAt` version of `deriv_cubicBSpline_gridPoint`. -/
theorem hasDerivAt_cubicBSpline_gridPoint {x₀ h : ℝ} (hh : 0 < h) (i k : ℤ) :
    HasDerivAt (cubicBSpline x₀ h i)
      (if k = i - 1 then 3 / h else if k = i + 1 then -3 / h else 0) (gridPoint x₀ h k) := by
  rw [← deriv_cubicBSpline_gridPoint hh i k]
  exact (hasDerivAt_cubicBSpline hh i (gridPoint x₀ h k)).differentiableAt.hasDerivAt

/-- Nodal second derivatives of `cubicBSpline` at all grid points `gridPoint x₀ h k`. -/
theorem deriv_deriv_cubicBSpline_gridPoint {x₀ h : ℝ} (hh : 0 < h) (i k : ℤ) :
    deriv (deriv (cubicBSpline x₀ h i)) (gridPoint x₀ h k) =
      if k = i - 1 ∨ k = i + 1 then 6 / h ^ 2 else if k = i then -12 / h ^ 2 else 0 := by
  have hh0 : h ≠ 0 := hh.ne'
  rw [deriv_deriv_cubicBSpline hh, gridPoint_sub,
    show ((k - (i - 2) : ℤ) : ℝ) * h / h = ((k - i + 2 : ℤ) : ℝ) by field_simp; push_cast; ring]
  rcases lt_or_ge k (i - 1) with hlt | hge
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      refCubicBSplineSecondDeriv_eq_zero_of_le (by exact_mod_cast (by omega : k - i + 2 ≤ 0)),
      zero_div]
  · by_cases hk1 : k = i - 1
    · rw [hk1, ite_eq_left (Or.inl rfl), show i - 1 - i + 2 = 1 by omega]
      simp [refCubicBSplineSecondDeriv_apply]
    · by_cases hk2 : k = i
      · rw [hk2, ite_eq_right (by omega), ite_eq_left rfl, show i - i + 2 = 2 by omega]
        simp [refCubicBSplineSecondDeriv_apply]; norm_num
      · by_cases hk3 : k = i + 1
        · rw [hk3, ite_eq_left (Or.inr rfl), show i + 1 - i + 2 = 3 by omega]
          simp [refCubicBSplineSecondDeriv_apply]; norm_num
        · rw [ite_eq_right (by omega), ite_eq_right hk2,
            refCubicBSplineSecondDeriv_eq_zero_of_four_le
              (by exact_mod_cast (by omega : 4 ≤ k - i + 2)), zero_div]

/-- `HasDerivAt` version of `deriv_deriv_cubicBSpline_gridPoint`. -/
theorem hasDerivAt_deriv_cubicBSpline_gridPoint {x₀ h : ℝ} (hh : 0 < h) (i k : ℤ) :
    HasDerivAt (deriv (cubicBSpline x₀ h i))
      (if k = i - 1 ∨ k = i + 1 then 6 / h ^ 2 else if k = i then -12 / h ^ 2 else 0)
      (gridPoint x₀ h k) := by
  rw [← deriv_deriv_cubicBSpline_gridPoint hh i k]
  exact (hasDerivAt_cubicBSplineDeriv hh i (gridPoint x₀ h k)).differentiableAt.hasDerivAt

/-- Spatial cubic B-spline expansion `∑ i ∈ [-1, m + 1], σ i * B_i(x)`. -/
noncomputable def spaceSplineApprox (x₀ h : ℝ) (m : ℕ) (σ : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1), σ i * cubicBSpline x₀ h i x

/-- Definitional equality for `spaceSplineApprox`. -/
theorem spaceSplineApprox_def (x₀ h : ℝ) (m : ℕ) (σ : ℤ → ℝ) :
    spaceSplineApprox x₀ h m σ =
      fun x ↦ ∑ i ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1), σ i * cubicBSpline x₀ h i x := rfl

/-- Pointwise evaluation of `spaceSplineApprox`. -/
@[simp, grind =]
theorem spaceSplineApprox_apply (x₀ h : ℝ) (m : ℕ) (σ : ℤ → ℝ) (x : ℝ) :
    spaceSplineApprox x₀ h m σ x =
      ∑ i ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1), σ i * cubicBSpline x₀ h i x := rfl

/-- Global `C^2` regularity of `spaceSplineApprox`. -/
theorem contDiff_two_spaceSplineApprox (x₀ h : ℝ) (m : ℕ) (σ : ℤ → ℝ) :
    ContDiff ℝ 2 (spaceSplineApprox x₀ h m σ) := by
  simpa [spaceSplineApprox_def] using
    ContDiff.sum (s := Finset.Icc (-1 : ℤ) ((m : ℤ) + 1))
      (f := fun i x ↦ σ i * cubicBSpline x₀ h i x) fun i _ ↦
        contDiff_const.mul (contDiff_two_cubicBSpline x₀ h i)

/-- Explicit global derivative formula for `spaceSplineApprox`. -/
theorem hasDerivAt_spaceSplineApprox {x₀ h : ℝ} (hh : 0 < h) (m : ℕ) (σ : ℤ → ℝ) (x : ℝ) :
    HasDerivAt (spaceSplineApprox x₀ h m σ)
      (∑ i ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1), σ i * deriv (cubicBSpline x₀ h i) x) x := by
  rw [spaceSplineApprox_def]
  exact HasDerivAt.fun_sum fun i _ ↦
    ((hasDerivAt_cubicBSpline hh i x).differentiableAt.hasDerivAt).const_mul (σ i)

/-- Explicit global second derivative formula for `spaceSplineApprox`. -/
theorem hasDerivAt_deriv_spaceSplineApprox {x₀ h : ℝ} (hh : 0 < h) (m : ℕ) (σ : ℤ → ℝ) (x : ℝ) :
    HasDerivAt (deriv (spaceSplineApprox x₀ h m σ))
      (∑ i ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1), σ i * deriv (deriv (cubicBSpline x₀ h i)) x)
      x := by
  have hfun : deriv (spaceSplineApprox x₀ h m σ) =
      fun ξ ↦ ∑ i ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1), σ i * deriv (cubicBSpline x₀ h i) ξ :=
    funext fun ξ ↦ (hasDerivAt_spaceSplineApprox hh m σ ξ).deriv
  rw [hfun]
  exact HasDerivAt.fun_sum fun i _ ↦
    ((hasDerivAt_cubicBSplineDeriv hh i x).differentiableAt.hasDerivAt).const_mul (σ i)

/-- Nodal evaluation of `spaceSplineApprox` at `gridPoint x₀ h k` for `k ∈ [0, m]`. -/
theorem spaceSplineApprox_grid {x₀ h : ℝ} (hh : 0 < h) {m : ℕ} (σ : ℤ → ℝ)
    {k : ℤ} (hk : k ∈ Finset.Icc (0 : ℤ) (m : ℤ)) :
    spaceSplineApprox x₀ h m σ (gridPoint x₀ h k) = σ (k - 1) + 4 * σ k + σ (k + 1) := by
  rw [Finset.mem_Icc] at hk
  rw [spaceSplineApprox_apply]
  have hm1 : k - 1 ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h0 : k ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hp1 : k + 1 ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsub : ({k - 1, k, k + 1} : Finset ℤ) ⊆ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have hsum : ∑ i ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1),
      σ i * cubicBSpline x₀ h i (gridPoint x₀ h k) =
      ∑ i ∈ ({k - 1, k, k + 1} : Finset ℤ), σ i * cubicBSpline x₀ h i (gridPoint x₀ h k) := by
    symm
    refine Finset.sum_subset hsub fun i _ hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [cubicBSpline_gridPoint hh i k, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
  rw [hsum, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega),
    cubicBSpline_gridPoint hh (k - 1) k, cubicBSpline_gridPoint hh k k,
    cubicBSpline_gridPoint hh (k + 1) k,
    ite_eq_left (Or.inr (by omega)), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (Or.inl (by omega))]
  ring

/-- Nodal first derivative of `spaceSplineApprox` at `gridPoint x₀ h k` for `k ∈ [0, m]`. -/
theorem hasDerivAt_spaceSplineApprox_grid {x₀ h : ℝ} (hh : 0 < h) {m : ℕ} (σ : ℤ → ℝ)
    {k : ℤ} (hk : k ∈ Finset.Icc (0 : ℤ) (m : ℤ)) :
    HasDerivAt (spaceSplineApprox x₀ h m σ) ((3 / h) * (-σ (k - 1) + σ (k + 1)))
      (gridPoint x₀ h k) := by
  rw [Finset.mem_Icc] at hk
  have hd := hasDerivAt_spaceSplineApprox (x₀ := x₀) hh m σ (gridPoint x₀ h k)
  convert hd using 1
  have hm1 : k - 1 ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hp1 : k + 1 ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsub : ({k - 1, k + 1} : Finset ℤ) ⊆ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) :=
    Finset.insert_subset_iff.mpr ⟨hm1, Finset.singleton_subset_iff.mpr hp1⟩
  symm
  have hsum : ∑ i ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1),
      σ i * deriv (cubicBSpline x₀ h i) (gridPoint x₀ h k) =
      ∑ i ∈ ({k - 1, k + 1} : Finset ℤ), σ i * deriv (cubicBSpline x₀ h i) (gridPoint x₀ h k) := by
    symm
    refine Finset.sum_subset hsub fun i _ hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [deriv_cubicBSpline_gridPoint hh i k, ite_eq_right (by omega), ite_eq_right (by omega),
      mul_zero]
  rw [hsum, Finset.sum_pair (by omega),
    deriv_cubicBSpline_gridPoint hh (k - 1) k, deriv_cubicBSpline_gridPoint hh (k + 1) k,
    ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  ring

/-- Nodal second derivative of `spaceSplineApprox` at `gridPoint x₀ h k` for `k ∈ [0, m]`. -/
theorem hasDerivAt_deriv_spaceSplineApprox_grid {x₀ h : ℝ} (hh : 0 < h) {m : ℕ} (σ : ℤ → ℝ)
    {k : ℤ} (hk : k ∈ Finset.Icc (0 : ℤ) (m : ℤ)) :
    HasDerivAt (deriv (spaceSplineApprox x₀ h m σ))
      ((6 / h ^ 2) * (σ (k - 1) - 2 * σ k + σ (k + 1))) (gridPoint x₀ h k) := by
  rw [Finset.mem_Icc] at hk
  have hd := hasDerivAt_deriv_spaceSplineApprox (x₀ := x₀) hh m σ (gridPoint x₀ h k)
  convert hd using 1
  have hm1 : k - 1 ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h0 : k ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hp1 : k + 1 ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsub : ({k - 1, k, k + 1} : Finset ℤ) ⊆ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  symm
  have hsum : ∑ i ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1),
      σ i * deriv (deriv (cubicBSpline x₀ h i)) (gridPoint x₀ h k) =
      ∑ i ∈ ({k - 1, k, k + 1} : Finset ℤ),
        σ i * deriv (deriv (cubicBSpline x₀ h i)) (gridPoint x₀ h k) := by
    symm
    refine Finset.sum_subset hsub fun i _ hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [deriv_deriv_cubicBSpline_gridPoint hh i k, ite_eq_right (by omega),
      ite_eq_right (by omega), mul_zero]
  rw [hsum, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega),
    deriv_deriv_cubicBSpline_gridPoint hh (k - 1) k,
    deriv_deriv_cubicBSpline_gridPoint hh k k,
    deriv_deriv_cubicBSpline_gridPoint hh (k + 1) k,
    ite_eq_left (Or.inr (by omega)), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (Or.inl (by omega))]
  ring

/-! ### 4. Full Space-Time B-Spline Approximation -/

/-- Full space-time B-spline approximation `U(x, t)` expanded in temporal quadratic and spatial
cubic B-splines with coefficients `σ : ℤ → ℤ → ℝ`. -/
noncomputable def spaceTimeSplineApprox (t₀ dt : ℝ) (n : ℕ) (x₀ h : ℝ) (m : ℕ)
    (σ : ℤ → ℤ → ℝ) (x t : ℝ) : ℝ :=
  timeSplineApprox t₀ dt n (fun j ξ ↦ spaceSplineApprox x₀ h m (σ j) ξ) x t

/-- Definitional equality for `spaceTimeSplineApprox`. -/
theorem spaceTimeSplineApprox_def (t₀ dt : ℝ) (n : ℕ) (x₀ h : ℝ) (m : ℕ) (σ : ℤ → ℤ → ℝ) :
    spaceTimeSplineApprox t₀ dt n x₀ h m σ =
      fun x t ↦ timeSplineApprox t₀ dt n (fun j ξ ↦ spaceSplineApprox x₀ h m (σ j) ξ) x t := rfl

/-- Pointwise evaluation of `spaceTimeSplineApprox`. -/
@[simp, grind =]
theorem spaceTimeSplineApprox_apply (t₀ dt : ℝ) (n : ℕ) (x₀ h : ℝ) (m : ℕ)
    (σ : ℤ → ℤ → ℝ) (x t : ℝ) :
    spaceTimeSplineApprox t₀ dt n x₀ h m σ x t =
      timeSplineApprox t₀ dt n (fun j ξ ↦ spaceSplineApprox x₀ h m (σ j) ξ) x t := rfl

/-- Evaluation of `spaceTimeSplineApprox` at time grid point `gridPoint t₀ dt j`. -/
theorem spaceTimeSplineApprox_time_grid {t₀ dt : ℝ} (hdt : 0 < dt) {n : ℕ} (x₀ h : ℝ) (m : ℕ)
    (σ : ℤ → ℤ → ℝ) (x : ℝ) {j : ℤ} (hj : j ∈ Finset.Icc (0 : ℤ) (n : ℤ)) :
    spaceTimeSplineApprox t₀ dt n x₀ h m σ x (gridPoint t₀ dt j) =
      spaceSplineApprox x₀ h m (σ (j - 1)) x + spaceSplineApprox x₀ h m (σ j) x :=
  timeSplineApprox_grid hdt (fun k ξ ↦ spaceSplineApprox x₀ h m (σ k) ξ) x hj

/-- Nodal evaluation of `spaceTimeSplineApprox` at `(gridPoint x₀ h i, gridPoint t₀ dt j)`. -/
theorem spaceTimeSplineApprox_grid {t₀ dt : ℝ} (hdt : 0 < dt) {n : ℕ}
    {x₀ h : ℝ} (hh : 0 < h) {m : ℕ} (σ : ℤ → ℤ → ℝ)
    {i j : ℤ} (hi : i ∈ Finset.Icc (0 : ℤ) (m : ℤ)) (hj : j ∈ Finset.Icc (0 : ℤ) (n : ℤ)) :
    spaceTimeSplineApprox t₀ dt n x₀ h m σ (gridPoint x₀ h i) (gridPoint t₀ dt j) =
      (σ (j - 1) (i - 1) + 4 * σ (j - 1) i + σ (j - 1) (i + 1)) +
        (σ j (i - 1) + 4 * σ j i + σ j (i + 1)) := by
  rw [spaceTimeSplineApprox_time_grid hdt x₀ h m σ (gridPoint x₀ h i) hj,
    spaceSplineApprox_grid hh (σ (j - 1)) hi, spaceSplineApprox_grid hh (σ j) hi]

/-- Temporal derivative of `spaceTimeSplineApprox` at `(gridPoint x₀ h i, gridPoint t₀ dt j)`. -/
theorem hasDerivAt_spaceTimeSplineApprox_t_grid {t₀ dt : ℝ} (hdt : 0 < dt) {n : ℕ}
    {x₀ h : ℝ} (hh : 0 < h) {m : ℕ} (σ : ℤ → ℤ → ℝ)
    {i j : ℤ} (hi : i ∈ Finset.Icc (0 : ℤ) (m : ℤ)) (hj : j ∈ Finset.Icc (0 : ℤ) (n : ℤ)) :
    HasDerivAt (fun τ ↦ spaceTimeSplineApprox t₀ dt n x₀ h m σ (gridPoint x₀ h i) τ)
      ((2 / dt) *
        (-(σ (j - 1) (i - 1) + 4 * σ (j - 1) i + σ (j - 1) (i + 1)) +
          (σ j (i - 1) + 4 * σ j i + σ j (i + 1))))
      (gridPoint t₀ dt j) := by
  have hdt0 := hasDerivAt_timeSplineApprox_grid (t₀ := t₀) hdt
    (fun k ξ ↦ spaceSplineApprox x₀ h m (σ k) ξ) (gridPoint x₀ h i) hj
  simpa only [spaceTimeSplineApprox_apply, spaceSplineApprox_grid hh (σ (j - 1)) hi,
    spaceSplineApprox_grid hh (σ j) hi] using hdt0

/-- Spatial derivative of `spaceTimeSplineApprox` at `(gridPoint x₀ h i, gridPoint t₀ dt j)`. -/
theorem hasDerivAt_spaceTimeSplineApprox_x_grid {t₀ dt : ℝ} (hdt : 0 < dt) {n : ℕ}
    {x₀ h : ℝ} (hh : 0 < h) {m : ℕ} (σ : ℤ → ℤ → ℝ)
    {i j : ℤ} (hi : i ∈ Finset.Icc (0 : ℤ) (m : ℤ)) (hj : j ∈ Finset.Icc (0 : ℤ) (n : ℤ)) :
    HasDerivAt (fun ξ ↦ spaceTimeSplineApprox t₀ dt n x₀ h m σ ξ (gridPoint t₀ dt j))
      ((3 / h) * (-σ (j - 1) (i - 1) + σ (j - 1) (i + 1)) +
        (3 / h) * (-σ j (i - 1) + σ j (i + 1)))
      (gridPoint x₀ h i) := by
  have hfun : (fun ξ ↦ spaceTimeSplineApprox t₀ dt n x₀ h m σ ξ (gridPoint t₀ dt j)) =
      fun ξ ↦ spaceSplineApprox x₀ h m (σ (j - 1)) ξ + spaceSplineApprox x₀ h m (σ j) ξ :=
    funext fun ξ ↦ spaceTimeSplineApprox_time_grid hdt x₀ h m σ ξ hj
  rw [hfun]
  exact (hasDerivAt_spaceSplineApprox_grid hh (σ (j - 1)) hi).add
    (hasDerivAt_spaceSplineApprox_grid hh (σ j) hi)

/-- Second spatial derivative of `spaceTimeSplineApprox` at
`(gridPoint x₀ h i, gridPoint t₀ dt j)`. -/
theorem hasDerivAt_deriv_spaceTimeSplineApprox_x_grid {t₀ dt : ℝ} (hdt : 0 < dt) {n : ℕ}
    {x₀ h : ℝ} (hh : 0 < h) {m : ℕ} (σ : ℤ → ℤ → ℝ)
    {i j : ℤ} (hi : i ∈ Finset.Icc (0 : ℤ) (m : ℤ)) (hj : j ∈ Finset.Icc (0 : ℤ) (n : ℤ)) :
    HasDerivAt
      (deriv (fun ξ ↦ spaceTimeSplineApprox t₀ dt n x₀ h m σ ξ (gridPoint t₀ dt j)))
      ((6 / h ^ 2) * (σ (j - 1) (i - 1) - 2 * σ (j - 1) i + σ (j - 1) (i + 1)) +
        (6 / h ^ 2) * (σ j (i - 1) - 2 * σ j i + σ j (i + 1)))
      (gridPoint x₀ h i) := by
  have hfun : (fun ξ ↦ spaceTimeSplineApprox t₀ dt n x₀ h m σ ξ (gridPoint t₀ dt j)) =
      fun ξ ↦ spaceSplineApprox x₀ h m (σ (j - 1)) ξ + spaceSplineApprox x₀ h m (σ j) ξ :=
    funext fun ξ ↦ spaceTimeSplineApprox_time_grid hdt x₀ h m σ ξ hj
  have hderiv_fun :
      deriv (fun ξ ↦ spaceTimeSplineApprox t₀ dt n x₀ h m σ ξ (gridPoint t₀ dt j)) =
      fun ξ ↦ deriv (spaceSplineApprox x₀ h m (σ (j - 1))) ξ +
        deriv (spaceSplineApprox x₀ h m (σ j)) ξ := by
    rw [hfun]
    ext ξ
    have h1 := (hasDerivAt_spaceSplineApprox (x₀ := x₀) hh m (σ (j - 1)) ξ).differentiableAt
    have h2 := (hasDerivAt_spaceSplineApprox (x₀ := x₀) hh m (σ j) ξ).differentiableAt
    exact deriv_add h1 h2
  rw [hderiv_fun]
  exact (hasDerivAt_deriv_spaceSplineApprox_grid hh (σ (j - 1)) hi).add
    (hasDerivAt_deriv_spaceSplineApprox_grid hh (σ j) hi)

end Papers.arxiv_2510_09408
