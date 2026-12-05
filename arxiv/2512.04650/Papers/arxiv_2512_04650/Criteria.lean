module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halina Wiśniewska, "Weierstrass functions
   and a generalization of the additive-multiplicative Weierstrass inequality",
   arXiv:2512.04650 (v1), https://arxiv.org/abs/2512.04650. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2512_04650.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Main Criteria for Weierstrass Functions

Differential criteria for left-Weierstrass, right-Weierstrass, and submultiplicative functions on
the intervals `(0, 1]` and `[1, ∞)`, formalizing the differential criteria in Section 2 of
Halina Wiśniewska, *"Weierstrass functions and a generalization of the additive-multiplicative
Weierstrass inequality"* (`arXiv:2512.04650v1`).

## Main declarations

* `Papers.arxiv_2512_04650.weierstrassDerivOp`,
  `Papers.arxiv_2512_04650.weierstrassDerivOp_def`,
  `Papers.arxiv_2512_04650.weierstrassDerivOp_apply`,
  `Papers.arxiv_2512_04650.weierstrassDerivOp_eq_mul_deriv`,
  `Papers.arxiv_2512_04650.weierstrassDerivOp_eq_mul_of_hasDerivWithinAt`,
  `Papers.arxiv_2512_04650.weierstrassSecondOp`,
  `Papers.arxiv_2512_04650.weierstrassSecondOp_def`,
  `Papers.arxiv_2512_04650.weierstrassSecondOp_apply`,
  `Papers.arxiv_2512_04650.submultLogOp`,
  `Papers.arxiv_2512_04650.submultLogOp_def`,
  `Papers.arxiv_2512_04650.submultLogOp_apply`:
  differential operators `H_f(x) = x f'(x)`, `G_f(x) = f'(x) (1/x + f''(x)/f'(x))`, and
  `K_f(x) = x f'(x) / f(x)` formulated via `derivWithin` on `J`.
* `Papers.arxiv_2512_04650.isLeftWeierstrass_of_monotoneOn_mul_hasDerivAt`,
  `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_of_strictMonoOn_mul_hasDerivAt`,
  `Papers.arxiv_2512_04650.isRightWeierstrass_of_antitoneOn_mul_hasDerivAt`,
  `Papers.arxiv_2512_04650.strict_isRightWeierstrass_of_strictAntiOn_mul_hasDerivAt`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp`,
  `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_of_strictMonoOn_weierstrassDerivOp`,
  `Papers.arxiv_2512_04650.isRightWeierstrass_of_antitoneOn_weierstrassDerivOp`,
  `Papers.arxiv_2512_04650.strict_isRightWeierstrass_of_strictAntiOn_weierstrassDerivOp`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp_on`,
  `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_of_strictMonoOn_weierstrassDerivOp_on`,
  `Papers.arxiv_2512_04650.isRightWeierstrass_of_antitoneOn_weierstrassDerivOp_on`,
  `Papers.arxiv_2512_04650.strict_isRightWeierstrass_of_strictAntiOn_weierstrassDerivOp_on`:
  first-derivative monotonicity criteria for `l`- and `r`-Weierstrass functions (explicit
  `HasDerivAt`, `ContDiffOn ℝ 1` on `interior J`, and `ContDiffOn ℝ 1` on `J` forms, with
  `x ≠ 1` and `y ≠ 1` guards on strictness).
* `Papers.arxiv_2512_04650.isSubmultiplicativeOn_of_antitoneOn_mul_div`,
  `Papers.arxiv_2512_04650.isSubmultiplicativeOn_of_antitoneOn_submultLogOp`:
  logarithmic-derivative criterion for submultiplicativity via antitonicity of `K_f`.
* `Papers.arxiv_2512_04650.monotoneOn_weierstrassDerivOp_of_nonneg`,
  `Papers.arxiv_2512_04650.antitoneOn_weierstrassDerivOp_of_nonpos`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_of_deriv_div_add_deriv2_nonneg`,
  `Papers.arxiv_2512_04650.isRightWeierstrass_of_deriv_div_add_deriv2_nonpos`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_of_hasDerivAt_second_nonneg`,
  `Papers.arxiv_2512_04650.isRightWeierstrass_of_hasDerivAt_second_nonpos`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_of_weierstrassSecondOp_nonneg_of_ne`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_of_weierstrassSecondOp_nonneg`,
  `Papers.arxiv_2512_04650.isRightWeierstrass_of_weierstrassSecondOp_nonpos_of_ne`,
  `Papers.arxiv_2512_04650.isRightWeierstrass_of_weierstrassSecondOp_nonpos`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_sq_Ici_one`,
  `Papers.arxiv_2512_04650.isRightWeierstrass_two_sub_inv_Ici_one`:
  second-derivative `C^2` criteria (both division-free and exact `G_f` forms without nonvanishing
  assumptions) and concrete non-vacuity witnesses.

## Source correspondence

* `WeierstrassaInequality.tex` (Section 2, `arXiv:2512.04650v1`):
  * Theorem 2:
    `Papers.arxiv_2512_04650.weierstrassDerivOp`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_of_monotoneOn_mul_hasDerivAt`,
    `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_of_strictMonoOn_mul_hasDerivAt`,
    `Papers.arxiv_2512_04650.isRightWeierstrass_of_antitoneOn_mul_hasDerivAt`,
    `Papers.arxiv_2512_04650.strict_isRightWeierstrass_of_strictAntiOn_mul_hasDerivAt`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp`,
    `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_of_strictMonoOn_weierstrassDerivOp`,
    `Papers.arxiv_2512_04650.isRightWeierstrass_of_antitoneOn_weierstrassDerivOp`,
    `Papers.arxiv_2512_04650.strict_isRightWeierstrass_of_strictAntiOn_weierstrassDerivOp`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp_on`,
    `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_of_strictMonoOn_weierstrassDerivOp_on`,
    `Papers.arxiv_2512_04650.isRightWeierstrass_of_antitoneOn_weierstrassDerivOp_on`,
    `Papers.arxiv_2512_04650.strict_isRightWeierstrass_of_strictAntiOn_weierstrassDerivOp_on`.
  * Logarithmic-derivative submultiplicativity criterion:
    `Papers.arxiv_2512_04650.submultLogOp`,
    `Papers.arxiv_2512_04650.isSubmultiplicativeOn_of_antitoneOn_mul_div`,
    `Papers.arxiv_2512_04650.isSubmultiplicativeOn_of_antitoneOn_submultLogOp`.
  * Corollary 1:
    `Papers.arxiv_2512_04650.weierstrassSecondOp`,
    `Papers.arxiv_2512_04650.monotoneOn_weierstrassDerivOp_of_nonneg`,
    `Papers.arxiv_2512_04650.antitoneOn_weierstrassDerivOp_of_nonpos`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_of_deriv_div_add_deriv2_nonneg`,
    `Papers.arxiv_2512_04650.isRightWeierstrass_of_deriv_div_add_deriv2_nonpos`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_of_hasDerivAt_second_nonneg`,
    `Papers.arxiv_2512_04650.isRightWeierstrass_of_hasDerivAt_second_nonpos`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_of_weierstrassSecondOp_nonneg_of_ne`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_of_weierstrassSecondOp_nonneg`,
    `Papers.arxiv_2512_04650.isRightWeierstrass_of_weierstrassSecondOp_nonpos_of_ne`,
    `Papers.arxiv_2512_04650.isRightWeierstrass_of_weierstrassSecondOp_nonpos`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_sq_Ici_one`,
    `Papers.arxiv_2512_04650.isRightWeierstrass_two_sub_inv_Ici_one`.

## Formalization notes

* In `arXiv:2512.04650v1` Theorem 2, the strictness conclusion holds for
  `x ≠ 1` and `y ≠ 1` (at `x = 1` or `y = 1`, the normalization `f 1 = 1` yields
  `f (x * y) = f x + f y - 1`).
* See `Papers/arxiv_2512_04650/README.md` (`## Formalization Notes`) for details and
  counterexamples.
-/

public section

namespace Papers.arxiv_2512_04650

section DifferentialOperators

/-- Differential operator `H_f(x) = x * derivWithin f J x` on a subset `J : Set ℝ`. -/
@[expose] noncomputable def weierstrassDerivOp (f : ℝ → ℝ) (J : Set ℝ) (x : ℝ) : ℝ :=
  x * derivWithin f J x

/-- Definitional equality for `Papers.arxiv_2512_04650.weierstrassDerivOp`. -/
theorem weierstrassDerivOp_def (f : ℝ → ℝ) (J : Set ℝ) :
    weierstrassDerivOp f J = fun x ↦ x * derivWithin f J x :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2512_04650.weierstrassDerivOp`. -/
@[simp, grind =]
theorem weierstrassDerivOp_apply (f : ℝ → ℝ) (J : Set ℝ) (x : ℝ) :
    weierstrassDerivOp f J x = x * derivWithin f J x :=
  rfl

/-- On the interior of `J`, `weierstrassDerivOp f J x` coincides with `x * deriv f x`. -/
theorem weierstrassDerivOp_eq_mul_deriv {f : ℝ → ℝ} {J : Set ℝ} {x : ℝ}
    (hx : x ∈ interior J) :
    weierstrassDerivOp f J x = x * deriv f x := by
  rw [weierstrassDerivOp_apply, derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]

/-- At a point of unique differentiability within `J`, `weierstrassDerivOp f J x` equals `x * f'`
for any `HasDerivWithinAt f f' J x`. -/
theorem weierstrassDerivOp_eq_mul_of_hasDerivWithinAt {f : ℝ → ℝ} {J : Set ℝ} {f' x : ℝ}
    (hf : HasDerivWithinAt f f' J x) (hx : UniqueDiffWithinAt ℝ J x) :
    weierstrassDerivOp f J x = x * f' := by
  rw [weierstrassDerivOp_apply, hf.derivWithin hx]

/-- Second-order differential operator
`G_f(x) = f'(x) * (1 / x + f''(x) / f'(x))` formulated via `derivWithin` on `J`. -/
@[expose] noncomputable def weierstrassSecondOp (f : ℝ → ℝ) (J : Set ℝ) (x : ℝ) : ℝ :=
  derivWithin f J x * (1 / x + derivWithin (derivWithin f J) J x / derivWithin f J x)

/-- Definitional equality for `Papers.arxiv_2512_04650.weierstrassSecondOp`. -/
theorem weierstrassSecondOp_def (f : ℝ → ℝ) (J : Set ℝ) :
    weierstrassSecondOp f J = fun x ↦
      derivWithin f J x * (1 / x + derivWithin (derivWithin f J) J x / derivWithin f J x) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2512_04650.weierstrassSecondOp`. -/
@[simp, grind =]
theorem weierstrassSecondOp_apply (f : ℝ → ℝ) (J : Set ℝ) (x : ℝ) :
    weierstrassSecondOp f J x =
      derivWithin f J x * (1 / x + derivWithin (derivWithin f J) J x / derivWithin f J x) :=
  rfl

/-- Logarithmic-derivative operator `K_f(x) = x * f'(x) / f(x)` formulated via `derivWithin` on
`J`. -/
@[expose] noncomputable def submultLogOp (f : ℝ → ℝ) (J : Set ℝ) (x : ℝ) : ℝ :=
  x * derivWithin f J x / f x

/-- Definitional equality for `Papers.arxiv_2512_04650.submultLogOp`. -/
theorem submultLogOp_def (f : ℝ → ℝ) (J : Set ℝ) :
    submultLogOp f J = fun x ↦ x * derivWithin f J x / f x :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2512_04650.submultLogOp`. -/
@[simp, grind =]
theorem submultLogOp_apply (f : ℝ → ℝ) (J : Set ℝ) (x : ℝ) :
    submultLogOp f J x = x * derivWithin f J x / f x :=
  rfl

end DifferentialOperators

section IntervalHelpers

private lemma IsWeierstrassInterval.convex {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    Convex ℝ J := by
  rw [isWeierstrassInterval_iff] at hJ
  rcases hJ with rfl | rfl
  · exact convex_Ioc (0 : ℝ) 1
  · exact convex_Ici (1 : ℝ)

private lemma IsWeierstrassInterval.uniqueDiffOn {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    UniqueDiffOn ℝ J := by
  rw [isWeierstrassInterval_iff] at hJ
  rcases hJ with rfl | rfl
  · exact uniqueDiffOn_Ioc (0 : ℝ) 1
  · exact uniqueDiffOn_Ici (1 : ℝ)

private lemma contDiffOn_one_hasDerivAt_derivWithin {J : Set ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f J) {x : ℝ} (hx : x ∈ interior J) :
    HasDerivAt f (derivWithin f J x) x :=
  (hf.differentiableOn_one x (interior_subset hx)).hasDerivWithinAt.hasDerivAt
    (mem_interior_iff_mem_nhds.mp hx)

private lemma mul_mem_interior_Ioc {t y : ℝ}
    (ht : t ∈ interior (Set.Ioc (0 : ℝ) 1)) (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hy1 : y ≠ 1) :
    t * y ∈ interior (Set.Ioc (0 : ℝ) 1) ∧ t * y < t := by
  rw [interior_Ioc] at ht ⊢
  have hy_lt : y < 1 := lt_of_le_of_ne hy.2 hy1
  have hty_lt_t : t * y < t := mul_lt_of_lt_one_right ht.1 hy_lt
  exact ⟨⟨mul_pos ht.1 hy.1, hty_lt_t.trans ht.2⟩, hty_lt_t⟩

private lemma mul_mem_interior_Ici {t y : ℝ}
    (ht : t ∈ interior (Set.Ici (1 : ℝ))) (hy : y ∈ Set.Ici (1 : ℝ)) (hy1 : y ≠ 1) :
    t * y ∈ interior (Set.Ici (1 : ℝ)) ∧ t < t * y := by
  rw [interior_Ici] at ht ⊢
  have hy_gt : 1 < y := lt_of_le_of_ne hy (Ne.symm hy1)
  exact ⟨one_lt_mul_of_lt_of_le ht hy_gt.le, lt_mul_of_one_lt_right (zero_lt_one.trans ht) hy_gt⟩

end IntervalHelpers

section MonotonicityCriteria

private lemma phi_continuousOn {J : Set ℝ} (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ}
    (hcont : ContinuousOn f J) {y : ℝ} (hy : y ∈ J) :
    ContinuousOn (fun t ↦ f (t * y) - f t - f y + 1) J := by
  have hcomp : ContinuousOn (fun t ↦ f (t * y)) J :=
    hcont.comp (continuous_id.mul continuous_const).continuousOn fun t ht ↦ hJ.mul_mem ht hy
  exact ((hcomp.sub hcont).sub continuousOn_const).add continuousOn_const

private lemma phi_hasDerivAt {J : Set ℝ} (hJ : IsWeierstrassInterval J) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ interior J, HasDerivAt f (f' x) x)
    {t y : ℝ} (ht : t ∈ interior J) (hy : y ∈ J) (hy1 : y ≠ 1) :
    HasDerivAt (fun s ↦ f (s * y) - f s - f y + 1) (y * f' (t * y) - f' t) t := by
  have hty : t * y ∈ interior J := by
    rcases (isWeierstrassInterval_iff J).mp hJ with rfl | rfl
    · exact (mul_mem_interior_Ioc ht hy hy1).1
    · exact (mul_mem_interior_Ici ht hy hy1).1
  have h1 : HasDerivAt (fun s ↦ f (s * y)) (f' (t * y) * y) t :=
    (hderiv (t * y) hty).comp t (hasDerivAt_mul_const y)
  rw [mul_comm] at h1
  exact (((h1.fun_sub (hderiv t ht)).fun_sub (hasDerivAt_const t (f y))).fun_add
    (hasDerivAt_const t 1)).congr_deriv (by ring)

private lemma add_sub_one_le_of_monotoneOn_mul_hasDerivAt {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f f' : ℝ → ℝ} (h1 : f 1 = 1)
    (hcont : ContinuousOn f J) (hderiv : ∀ x ∈ interior J, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn (fun x ↦ x * f' x) (interior J)) :
    ∀ x ∈ J, ∀ y ∈ J, f x + f y - 1 ≤ f (x * y) := by
  intro x hx y hy
  by_cases hx1 : x = 1
  · subst hx1; simp [h1]
  by_cases hy1 : y = 1
  · subst hy1; simp [h1]
  let φ : ℝ → ℝ := fun t ↦ f (t * y) - f t - f y + 1
  have hφ1 : φ 1 = 0 := by simp [φ, h1]
  have hφ_cont : ContinuousOn φ J := phi_continuousOn hJ hcont hy
  have hderivφ : ∀ t ∈ interior J, HasDerivAt φ (y * f' (t * y) - f' t) t :=
    fun t ht ↦ phi_hasDerivAt hJ hderiv ht hy hy1
  rcases (isWeierstrassInterval_iff J).mp hJ with rfl | rfl
  · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hIcc : Set.Icc x 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht ↦
      ⟨lt_of_lt_of_le hx.1 ht.1, ht.2⟩
    have hIoo : Set.Ioo x 1 ⊆ interior (Set.Ioc (0 : ℝ) 1) := by
      rw [interior_Ioc]
      exact fun t ht ↦ ⟨lt_trans hx.1 ht.1, ht.2⟩
    have hφ_anti : AntitoneOn φ (Set.Icc x 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x 1)
        (hφ_cont.mono hIcc) (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hderivφ t (hIoo ht)).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht_int : t ∈ interior (Set.Ioc (0 : ℝ) 1) := hIoo ht
      obtain ⟨hty_int, hty_lt⟩ := mul_mem_interior_Ioc ht_int hy hy1
      have ht_pos : 0 < t := hJ.pos_of_mem (interior_subset ht_int)
      have hH : (t * y) * f' (t * y) ≤ t * f' t := hmono hty_int ht_int hty_lt.le
      have hmul : t * (y * f' (t * y) - f' t) ≤ 0 := by
        calc
          t * (y * f' (t * y) - f' t) = (t * y) * f' (t * y) - t * f' t := by ring
          _ ≤ 0 := sub_nonpos.mpr hH
      exact nonpos_of_mul_nonpos_right hmul ht_pos
    have hle := hφ_anti (Set.left_mem_Icc.mpr hx_lt.le) (Set.right_mem_Icc.mpr hx_lt.le) hx_lt.le
    rw [hφ1] at hle
    linarith [show φ x = f (x * y) - f x - f y + 1 from rfl]
  · have hx_gt : 1 < x := lt_of_le_of_ne hx (Ne.symm hx1)
    have hIcc : Set.Icc 1 x ⊆ Set.Ici (1 : ℝ) := fun t ht ↦ ht.1
    have hIoo : Set.Ioo 1 x ⊆ interior (Set.Ici (1 : ℝ)) := by
      rw [interior_Ici]
      exact fun t ht ↦ ht.1
    have hφ_mono : MonotoneOn φ (Set.Icc 1 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 x)
        (hφ_cont.mono hIcc) (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hderivφ t (hIoo ht)).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht_int : t ∈ interior (Set.Ici (1 : ℝ)) := hIoo ht
      obtain ⟨hty_int, hty_gt⟩ := mul_mem_interior_Ici ht_int hy hy1
      have ht_pos : 0 < t := hJ.pos_of_mem (interior_subset ht_int)
      have hH : t * f' t ≤ (t * y) * f' (t * y) := hmono ht_int hty_int hty_gt.le
      have hmul : 0 ≤ t * (y * f' (t * y) - f' t) := by
        calc
          0 ≤ (t * y) * f' (t * y) - t * f' t := sub_nonneg.mpr hH
          _ = t * (y * f' (t * y) - f' t) := by ring
      exact nonneg_of_mul_nonneg_right hmul ht_pos
    have hle := hφ_mono (Set.left_mem_Icc.mpr hx_gt.le) (Set.right_mem_Icc.mpr hx_gt.le) hx_gt.le
    rw [hφ1] at hle
    linarith [show φ x = f (x * y) - f x - f y + 1 from rfl]

/-- Sufficient first-derivative monotonicity criterion for a left-Weierstrass (`l`-Weierstrass)
function on a Weierstrass interval `J` using an explicit derivative function `f'`. -/
theorem isLeftWeierstrass_of_monotoneOn_mul_hasDerivAt {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f f' : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hcont : ContinuousOn f J) (hderiv : ∀ x ∈ interior J, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn (fun x ↦ x * f' x) (interior J)) :
    IsLeftWeierstrass f J :=
  ⟨hpos, h1, add_sub_one_le_of_monotoneOn_mul_hasDerivAt hJ h1 hcont hderiv hmono⟩

/-- Strict first-derivative monotonicity criterion for the strict `l`-Weierstrass inequality
`f x + f y - 1 < f (x * y)` for `x, y ∈ J` with `x ≠ 1` and `y ≠ 1` (using an explicit
derivative `f'`). -/
theorem strict_isLeftWeierstrass_of_strictMonoOn_mul_hasDerivAt {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f f' : ℝ → ℝ} (h1 : f 1 = 1)
    (hcont : ContinuousOn f J) (hderiv : ∀ x ∈ interior J, HasDerivAt f (f' x) x)
    (hmono : StrictMonoOn (fun x ↦ x * f' x) (interior J)) :
    ∀ x ∈ J, x ≠ 1 → ∀ y ∈ J, y ≠ 1 → f x + f y - 1 < f (x * y) := by
  intro x hx hx1 y hy hy1
  let φ : ℝ → ℝ := fun t ↦ f (t * y) - f t - f y + 1
  have hφ1 : φ 1 = 0 := by simp [φ, h1]
  have hφ_cont : ContinuousOn φ J := phi_continuousOn hJ hcont hy
  have hderivφ : ∀ t ∈ interior J, HasDerivAt φ (y * f' (t * y) - f' t) t :=
    fun t ht ↦ phi_hasDerivAt hJ hderiv ht hy hy1
  rcases (isWeierstrassInterval_iff J).mp hJ with rfl | rfl
  · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hIcc : Set.Icc x 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht ↦
      ⟨lt_of_lt_of_le hx.1 ht.1, ht.2⟩
    have hIoo : Set.Ioo x 1 ⊆ interior (Set.Ioc (0 : ℝ) 1) := by
      rw [interior_Ioc]
      exact fun t ht ↦ ⟨lt_trans hx.1 ht.1, ht.2⟩
    have hφ_anti : StrictAntiOn φ (Set.Icc x 1) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc x 1)
        (hφ_cont.mono hIcc) (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hderivφ t (hIoo ht)).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht_int : t ∈ interior (Set.Ioc (0 : ℝ) 1) := hIoo ht
      obtain ⟨hty_int, hty_lt⟩ := mul_mem_interior_Ioc ht_int hy hy1
      have ht_pos : 0 < t := hJ.pos_of_mem (interior_subset ht_int)
      have hH : (t * y) * f' (t * y) < t * f' t := hmono hty_int ht_int hty_lt
      have hmul : t * (y * f' (t * y) - f' t) < 0 := by
        calc
          t * (y * f' (t * y) - f' t) = (t * y) * f' (t * y) - t * f' t := by ring
          _ < 0 := sub_neg.mpr hH
      exact neg_of_mul_neg_right hmul ht_pos.le
    have hlt := hφ_anti (Set.left_mem_Icc.mpr hx_lt.le) (Set.right_mem_Icc.mpr hx_lt.le) hx_lt
    rw [hφ1] at hlt
    linarith [show φ x = f (x * y) - f x - f y + 1 from rfl]
  · have hx_gt : 1 < x := lt_of_le_of_ne hx (Ne.symm hx1)
    have hIcc : Set.Icc 1 x ⊆ Set.Ici (1 : ℝ) := fun t ht ↦ ht.1
    have hIoo : Set.Ioo 1 x ⊆ interior (Set.Ici (1 : ℝ)) := by
      rw [interior_Ici]
      exact fun t ht ↦ ht.1
    have hφ_mono : StrictMonoOn φ (Set.Icc 1 x) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 1 x)
        (hφ_cont.mono hIcc) (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hderivφ t (hIoo ht)).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht_int : t ∈ interior (Set.Ici (1 : ℝ)) := hIoo ht
      obtain ⟨hty_int, hty_gt⟩ := mul_mem_interior_Ici ht_int hy hy1
      have ht_pos : 0 < t := hJ.pos_of_mem (interior_subset ht_int)
      have hH : t * f' t < (t * y) * f' (t * y) := hmono ht_int hty_int hty_gt
      have hmul : 0 < t * (y * f' (t * y) - f' t) := by
        calc
          0 < (t * y) * f' (t * y) - t * f' t := sub_pos.mpr hH
          _ = t * (y * f' (t * y) - f' t) := by ring
      exact pos_of_mul_pos_right hmul ht_pos.le
    have hlt := hφ_mono (Set.left_mem_Icc.mpr hx_gt.le) (Set.right_mem_Icc.mpr hx_gt.le) hx_gt
    rw [hφ1] at hlt
    linarith [show φ x = f (x * y) - f x - f y + 1 from rfl]

private lemma le_add_sub_one_of_antitoneOn_mul_hasDerivAt {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f f' : ℝ → ℝ} (h1 : f 1 = 1)
    (hcont : ContinuousOn f J) (hderiv : ∀ x ∈ interior J, HasDerivAt f (f' x) x)
    (hanti : AntitoneOn (fun x ↦ x * f' x) (interior J)) :
    ∀ x ∈ J, ∀ y ∈ J, f (x * y) ≤ f x + f y - 1 := by
  have hmono : MonotoneOn (fun x ↦ x * (-f' x)) (interior J) := by
    simpa only [mul_neg] using hanti.neg
  have h := add_sub_one_le_of_monotoneOn_mul_hasDerivAt hJ (f := fun t ↦ 2 - f t)
    (f' := fun t ↦ -f' t) (by norm_num [h1]) (continuousOn_const.sub hcont)
    (fun x hx ↦ ((hasDerivAt_const x (2 : ℝ)).fun_sub (hderiv x hx)).congr_deriv (by ring)) hmono
  intro x hx y hy
  linarith [h x hx y hy]

/-- Sufficient first-derivative antitonicity criterion for a right-Weierstrass (`r`-Weierstrass)
function on a Weierstrass interval `J` using an explicit derivative function `f'`. -/
theorem isRightWeierstrass_of_antitoneOn_mul_hasDerivAt {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f f' : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hcont : ContinuousOn f J) (hderiv : ∀ x ∈ interior J, HasDerivAt f (f' x) x)
    (hanti : AntitoneOn (fun x ↦ x * f' x) (interior J)) :
    IsRightWeierstrass f J :=
  ⟨hpos, h1, le_add_sub_one_of_antitoneOn_mul_hasDerivAt hJ h1 hcont hderiv hanti⟩

/-- Strict first-derivative antitonicity criterion for the strict `r`-Weierstrass inequality
`f (x * y) < f x + f y - 1` for `x, y ∈ J` with `x ≠ 1` and `y ≠ 1` (using an explicit
derivative `f'`). -/
theorem strict_isRightWeierstrass_of_strictAntiOn_mul_hasDerivAt {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f f' : ℝ → ℝ} (h1 : f 1 = 1)
    (hcont : ContinuousOn f J) (hderiv : ∀ x ∈ interior J, HasDerivAt f (f' x) x)
    (hanti : StrictAntiOn (fun x ↦ x * f' x) (interior J)) :
    ∀ x ∈ J, x ≠ 1 → ∀ y ∈ J, y ≠ 1 → f (x * y) < f x + f y - 1 := by
  have hmono : StrictMonoOn (fun x ↦ x * (-f' x)) (interior J) := by
    simpa only [mul_neg] using hanti.neg
  have h := strict_isLeftWeierstrass_of_strictMonoOn_mul_hasDerivAt hJ (f := fun t ↦ 2 - f t)
    (f' := fun t ↦ -f' t) (by norm_num [h1]) (continuousOn_const.sub hcont)
    (fun x hx ↦ ((hasDerivAt_const x (2 : ℝ)).fun_sub (hderiv x hx)).congr_deriv (by ring)) hmono
  intro x hx hx1 y hy hy1
  linarith [h x hx hx1 y hy hy1]

/-- Sufficient `C^1` monotonicity criterion for a left-Weierstrass (`l`-Weierstrass) function on a
Weierstrass interval `J` in terms of `weierstrassDerivOp` on `interior J`. -/
theorem isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 1 f J) (hmono : MonotoneOn (weierstrassDerivOp f J) (interior J)) :
    IsLeftWeierstrass f J :=
  isLeftWeierstrass_of_monotoneOn_mul_hasDerivAt hJ hpos h1 hf.continuousOn
    (fun _ hx ↦ contDiffOn_one_hasDerivAt_derivWithin hf hx) hmono

/-- Strict `C^1` monotonicity criterion for the strict `l`-Weierstrass inequality
`f x + f y - 1 < f (x * y)` for `x, y ∈ J` with `x ≠ 1` and `y ≠ 1` in terms of
`weierstrassDerivOp` on `interior J`. -/
theorem strict_isLeftWeierstrass_of_strictMonoOn_weierstrassDerivOp {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 1 f J) (hmono : StrictMonoOn (weierstrassDerivOp f J) (interior J)) :
    ∀ x ∈ J, x ≠ 1 → ∀ y ∈ J, y ≠ 1 → f x + f y - 1 < f (x * y) :=
  strict_isLeftWeierstrass_of_strictMonoOn_mul_hasDerivAt hJ h1 hf.continuousOn
    (fun _ hx ↦ contDiffOn_one_hasDerivAt_derivWithin hf hx) hmono

/-- Sufficient `C^1` antitonicity criterion for a right-Weierstrass (`r`-Weierstrass) function on
a Weierstrass interval `J` in terms of `weierstrassDerivOp` on `interior J`. -/
theorem isRightWeierstrass_of_antitoneOn_weierstrassDerivOp {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 1 f J) (hanti : AntitoneOn (weierstrassDerivOp f J) (interior J)) :
    IsRightWeierstrass f J :=
  isRightWeierstrass_of_antitoneOn_mul_hasDerivAt hJ hpos h1 hf.continuousOn
    (fun _ hx ↦ contDiffOn_one_hasDerivAt_derivWithin hf hx) hanti

/-- Strict `C^1` antitonicity criterion for the strict `r`-Weierstrass inequality
`f (x * y) < f x + f y - 1` for `x, y ∈ J` with `x ≠ 1` and `y ≠ 1` in terms of
`weierstrassDerivOp` on `interior J`. -/
theorem strict_isRightWeierstrass_of_strictAntiOn_weierstrassDerivOp {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 1 f J) (hanti : StrictAntiOn (weierstrassDerivOp f J) (interior J)) :
    ∀ x ∈ J, x ≠ 1 → ∀ y ∈ J, y ≠ 1 → f (x * y) < f x + f y - 1 :=
  strict_isRightWeierstrass_of_strictAntiOn_mul_hasDerivAt hJ h1 hf.continuousOn
    (fun _ hx ↦ contDiffOn_one_hasDerivAt_derivWithin hf hx) hanti

/-- Sufficient `C^1` monotonicity criterion for a left-Weierstrass (`l`-Weierstrass) function on a
Weierstrass interval `J` in terms of `weierstrassDerivOp` on `J`. -/
theorem isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp_on {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 1 f J) (hmono : MonotoneOn (weierstrassDerivOp f J) J) :
    IsLeftWeierstrass f J :=
  isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp hJ hpos h1 hf (hmono.mono interior_subset)

/-- Strict `C^1` monotonicity criterion for the strict `l`-Weierstrass inequality
`f x + f y - 1 < f (x * y)` for `x, y ∈ J` with `x ≠ 1` and `y ≠ 1` in terms of
`weierstrassDerivOp` on `J`. -/
theorem strict_isLeftWeierstrass_of_strictMonoOn_weierstrassDerivOp_on {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 1 f J) (hmono : StrictMonoOn (weierstrassDerivOp f J) J) :
    ∀ x ∈ J, x ≠ 1 → ∀ y ∈ J, y ≠ 1 → f x + f y - 1 < f (x * y) :=
  strict_isLeftWeierstrass_of_strictMonoOn_weierstrassDerivOp hJ h1 hf
    (hmono.mono interior_subset)

/-- Sufficient `C^1` antitonicity criterion for a right-Weierstrass (`r`-Weierstrass) function on
a Weierstrass interval `J` in terms of `weierstrassDerivOp` on `J`. -/
theorem isRightWeierstrass_of_antitoneOn_weierstrassDerivOp_on {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 1 f J) (hanti : AntitoneOn (weierstrassDerivOp f J) J) :
    IsRightWeierstrass f J :=
  isRightWeierstrass_of_antitoneOn_weierstrassDerivOp hJ hpos h1 hf (hanti.mono interior_subset)

/-- Strict `C^1` antitonicity criterion for the strict `r`-Weierstrass inequality
`f (x * y) < f x + f y - 1` for `x, y ∈ J` with `x ≠ 1` and `y ≠ 1` in terms of
`weierstrassDerivOp` on `J`. -/
theorem strict_isRightWeierstrass_of_strictAntiOn_weierstrassDerivOp_on {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 1 f J) (hanti : StrictAntiOn (weierstrassDerivOp f J) J) :
    ∀ x ∈ J, x ≠ 1 → ∀ y ∈ J, y ≠ 1 → f (x * y) < f x + f y - 1 :=
  strict_isRightWeierstrass_of_strictAntiOn_weierstrassDerivOp hJ h1 hf
    (hanti.mono interior_subset)

end MonotonicityCriteria

section SubmultiplicativityCriterion

/-- Logarithmic-derivative criterion for submultiplicativity: if `f` is positive on a Weierstrass
interval `J` with `f 1 = 1`, continuous on `J`, differentiable on `interior J` with derivative
`f'`, and `x ↦ x * f' x / f x` is antitone on `interior J`, then `f` is submultiplicative on `J`.
-/
theorem isSubmultiplicativeOn_of_antitoneOn_mul_div {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f f' : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hcont : ContinuousOn f J) (hderiv : ∀ x ∈ interior J, HasDerivAt f (f' x) x)
    (hanti : AntitoneOn (fun x ↦ x * f' x / f x) (interior J)) :
    IsSubmultiplicativeOn f J := by
  let g : ℝ → ℝ := fun t ↦ 1 + Real.log (f t)
  have hg1 : g 1 = 1 := by simp [g, h1]
  have hgcont : ContinuousOn g J :=
    continuousOn_const.add (hcont.log fun t ht ↦ (hpos t ht).ne')
  have hgderiv : ∀ t ∈ interior J, HasDerivAt g (f' t / f t) t := by
    intro t ht
    exact ((hderiv t ht).log (hpos t (interior_subset ht)).ne').const_add 1
  have hganti : AntitoneOn (fun t ↦ t * (f' t / f t)) (interior J) := by
    simpa only [mul_div_assoc'] using hanti
  have hineq := le_add_sub_one_of_antitoneOn_mul_hasDerivAt hJ hg1 hgcont hgderiv hganti
  intro x hx y hy
  have hlog := hineq x hx y hy
  have hlog' : Real.log (f (x * y)) ≤ Real.log (f x * f y) := by
    rw [Real.log_mul (hpos x hx).ne' (hpos y hy).ne']
    linarith [show g (x * y) = 1 + Real.log (f (x * y)) from rfl,
      show g x = 1 + Real.log (f x) from rfl, show g y = 1 + Real.log (f y) from rfl]
  exact (Real.log_le_log_iff (hpos (x * y) (hJ.mul_mem hx hy))
    (mul_pos (hpos x hx) (hpos y hy))).mp hlog'

/-- `C^1` logarithmic-derivative criterion for submultiplicativity on a Weierstrass interval `J`
via `submultLogOp f J`. -/
theorem isSubmultiplicativeOn_of_antitoneOn_submultLogOp {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 1 f J) (hanti : AntitoneOn (submultLogOp f J) (interior J)) :
    IsSubmultiplicativeOn f J :=
  isSubmultiplicativeOn_of_antitoneOn_mul_div hJ hpos h1 hf.continuousOn
    (fun _ hx ↦ contDiffOn_one_hasDerivAt_derivWithin hf hx) hanti

end SubmultiplicativityCriterion

section SecondDerivativeCriteria

open scoped Topology

private lemma weierstrassDerivOp_continuousOn_and_hasDerivWithinAt {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f J) :
    ContinuousOn (weierstrassDerivOp f J) J ∧
      ∀ x ∈ interior J, HasDerivWithinAt (weierstrassDerivOp f J)
        (derivWithin f J x + x * derivWithin (derivWithin f J) J x) (interior J) x := by
  have hf' : ContDiffOn ℝ 1 (derivWithin f J) J :=
    hf.derivWithin hJ.uniqueDiffOn (by norm_num)
  have hcont : ContinuousOn (weierstrassDerivOp f J) J := by
    simpa only [weierstrassDerivOp_def, id_eq] using continuousOn_id.fun_mul hf'.continuousOn
  refine ⟨hcont, fun x hx ↦ ?_⟩
  have hx' : HasDerivAt (derivWithin f J) (derivWithin (derivWithin f J) J x) x :=
    contDiffOn_one_hasDerivAt_derivWithin hf' hx
  have hmul : HasDerivAt (fun t ↦ t * derivWithin f J t)
      (1 * derivWithin f J x + x * derivWithin (derivWithin f J) J x) x :=
    (hasDerivAt_id x).mul hx'
  rw [one_mul] at hmul
  exact hmul.hasDerivWithinAt

/-- Division-free second-derivative criterion showing that `weierstrassDerivOp f J` is monotone on
`J` whenever `f` is `C^2` on `J` and `0 ≤ derivWithin f J x / x + derivWithin (derivWithin f J) J x`
on `interior J`. -/
theorem monotoneOn_weierstrassDerivOp_of_nonneg {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f J)
    (hnonneg : ∀ x ∈ interior J, 0 ≤ derivWithin f J x / x + derivWithin (derivWithin f J) J x) :
    MonotoneOn (weierstrassDerivOp f J) J := by
  obtain ⟨hcont, hderiv⟩ := weierstrassDerivOp_continuousOn_and_hasDerivWithinAt hJ hf
  refine monotoneOn_of_hasDerivWithinAt_nonneg hJ.convex hcont hderiv fun x hx ↦ ?_
  have hxpos : 0 < x := hJ.pos_of_mem (interior_subset hx)
  have hfactor : derivWithin f J x + x * derivWithin (derivWithin f J) J x =
      x * (derivWithin f J x / x + derivWithin (derivWithin f J) J x) := by
    field_simp [hxpos.ne']
  rw [hfactor]
  exact mul_nonneg hxpos.le (hnonneg x hx)

/-- Division-free second-derivative criterion showing that `weierstrassDerivOp f J` is antitone on
`J` whenever `f` is `C^2` on `J` and `derivWithin f J x / x + derivWithin (derivWithin f J) J x ≤ 0`
on `interior J`. -/
theorem antitoneOn_weierstrassDerivOp_of_nonpos {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f J)
    (hnonpos : ∀ x ∈ interior J, derivWithin f J x / x + derivWithin (derivWithin f J) J x ≤ 0) :
    AntitoneOn (weierstrassDerivOp f J) J := by
  obtain ⟨hcont, hderiv⟩ := weierstrassDerivOp_continuousOn_and_hasDerivWithinAt hJ hf
  refine antitoneOn_of_hasDerivWithinAt_nonpos hJ.convex hcont hderiv fun x hx ↦ ?_
  have hxpos : 0 < x := hJ.pos_of_mem (interior_subset hx)
  have hfactor : derivWithin f J x + x * derivWithin (derivWithin f J) J x =
      x * (derivWithin f J x / x + derivWithin (derivWithin f J) J x) := by
    field_simp [hxpos.ne']
  rw [hfactor]
  exact mul_nonpos_of_nonneg_of_nonpos hxpos.le (hnonpos x hx)

/-- Division-free `C^2` criterion for a left-Weierstrass (`l`-Weierstrass) function on `J`. -/
theorem isLeftWeierstrass_of_deriv_div_add_deriv2_nonneg {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 2 f J)
    (hnonneg : ∀ x ∈ interior J, 0 ≤ derivWithin f J x / x + derivWithin (derivWithin f J) J x) :
    IsLeftWeierstrass f J :=
  isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp hJ hpos h1 (hf.of_le (by norm_num))
    ((monotoneOn_weierstrassDerivOp_of_nonneg hJ hf hnonneg).mono interior_subset)

/-- Division-free `C^2` criterion for a right-Weierstrass (`r`-Weierstrass) function on `J`. -/
theorem isRightWeierstrass_of_deriv_div_add_deriv2_nonpos {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 2 f J)
    (hnonpos : ∀ x ∈ interior J, derivWithin f J x / x + derivWithin (derivWithin f J) J x ≤ 0) :
    IsRightWeierstrass f J :=
  isRightWeierstrass_of_antitoneOn_weierstrassDerivOp hJ hpos h1 (hf.of_le (by norm_num))
    ((antitoneOn_weierstrassDerivOp_of_nonpos hJ hf hnonpos).mono interior_subset)

/-- Explicit second-derivative criterion for a left-Weierstrass (`l`-Weierstrass) function on `J`
with given first and second derivatives `f'` and `f''` on `interior J`. -/
theorem isLeftWeierstrass_of_hasDerivAt_second_nonneg {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f f' f'' : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hcont : ContinuousOn f J) (hf' : ∀ x ∈ interior J, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ interior J, HasDerivAt f' (f'' x) x)
    (hnonneg : ∀ x ∈ interior J, 0 ≤ f' x / x + f'' x) :
    IsLeftWeierstrass f J := by
  have hcont' : ContinuousOn (fun x ↦ x * f' x) (interior J) :=
    continuousOn_id.mul fun x hx ↦ (hf'' x hx).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (interior J),
      HasDerivWithinAt (fun t ↦ t * f' t) (f' x + x * f'' x) (interior (interior J)) x := by
    intro x hx
    rw [interior_interior] at hx
    have hmul := (hasDerivAt_id x).mul (hf'' x hx)
    rw [one_mul] at hmul
    exact hmul.hasDerivWithinAt
  have hmono : MonotoneOn (fun x ↦ x * f' x) (interior J) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg hJ.convex.interior hcont' hderiv fun x hx ↦ ?_
    rw [interior_interior] at hx
    have hxpos : 0 < x := hJ.pos_of_mem (interior_subset hx)
    have hfactor : f' x + x * f'' x = x * (f' x / x + f'' x) := by field_simp [hxpos.ne']
    rw [hfactor]
    exact mul_nonneg hxpos.le (hnonneg x hx)
  exact isLeftWeierstrass_of_monotoneOn_mul_hasDerivAt hJ hpos h1 hcont hf' hmono

/-- Explicit second-derivative criterion for a right-Weierstrass (`r`-Weierstrass) function on `J`
with given first and second derivatives `f'` and `f''` on `interior J`. -/
theorem isRightWeierstrass_of_hasDerivAt_second_nonpos {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f f' f'' : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hcont : ContinuousOn f J) (hf' : ∀ x ∈ interior J, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ interior J, HasDerivAt f' (f'' x) x)
    (hnonpos : ∀ x ∈ interior J, f' x / x + f'' x ≤ 0) :
    IsRightWeierstrass f J := by
  have hcont' : ContinuousOn (fun x ↦ x * f' x) (interior J) :=
    continuousOn_id.mul fun x hx ↦ (hf'' x hx).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (interior J),
      HasDerivWithinAt (fun t ↦ t * f' t) (f' x + x * f'' x) (interior (interior J)) x := by
    intro x hx
    rw [interior_interior] at hx
    have hmul := (hasDerivAt_id x).mul (hf'' x hx)
    rw [one_mul] at hmul
    exact hmul.hasDerivWithinAt
  have hanti : AntitoneOn (fun x ↦ x * f' x) (interior J) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos hJ.convex.interior hcont' hderiv fun x hx ↦ ?_
    rw [interior_interior] at hx
    have hxpos : 0 < x := hJ.pos_of_mem (interior_subset hx)
    have hfactor : f' x + x * f'' x = x * (f' x / x + f'' x) := by field_simp [hxpos.ne']
    rw [hfactor]
    exact mul_nonpos_of_nonneg_of_nonpos hxpos.le (hnonpos x hx)
  exact isRightWeierstrass_of_antitoneOn_mul_hasDerivAt hJ hpos h1 hcont hf' hanti

private lemma weierstrassSecondOp_eq_div_add_deriv2 {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ interior J) (hne : derivWithin f J x ≠ 0) :
    weierstrassSecondOp f J x = derivWithin f J x / x + derivWithin (derivWithin f J) J x := by
  have hxpos : 0 < x := hJ.pos_of_mem (interior_subset hx)
  rw [weierstrassSecondOp_apply]
  field_simp [hxpos.ne', hne]

private lemma deriv_div_add_deriv2_nonneg_of_weierstrassSecondOp_nonneg {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f J)
    (hG : ∀ x ∈ interior J, derivWithin f J x ≠ 0 → 0 ≤ weierstrassSecondOp f J x) :
    ∀ x ∈ interior J, 0 ≤ derivWithin f J x / x + derivWithin (derivWithin f J) J x := by
  let f' : ℝ → ℝ := derivWithin f J
  let f'' : ℝ → ℝ := derivWithin f' J
  let g : ℝ → ℝ := fun x ↦ f' x / x + f'' x
  have hf' : ContDiffOn ℝ 1 f' J := hf.derivWithin hJ.uniqueDiffOn (by norm_num)
  have hf'' : ContDiffOn ℝ 0 f'' J := hf'.derivWithin hJ.uniqueDiffOn (by norm_num)
  intro x₀ hx₀
  by_cases hx₀_eq : f' x₀ = 0
  · by_contra hle
    push Not at hle
    have hx₀_pos : 0 < x₀ := hJ.pos_of_mem (interior_subset hx₀)
    have hf''₀ : f'' x₀ < 0 := by
      have hg₀ : g x₀ = f'' x₀ := by simp [g, hx₀_eq]
      exact hg₀ ▸ hle
    have hJ_nhds : J ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp hx₀
    have hf'_cont : ContinuousAt f' x₀ :=
      (hf'.continuousOn x₀ (interior_subset hx₀)).continuousAt hJ_nhds
    have hf''_cont : ContinuousAt f'' x₀ :=
      (hf''.continuousOn x₀ (interior_subset hx₀)).continuousAt hJ_nhds
    have hg_cont : ContinuousAt g x₀ :=
      (hf'_cont.div continuousAt_id hx₀_pos.ne').add hf''_cont
    have hderiv_f' : HasDerivAt f' (f'' x₀) x₀ := contDiffOn_one_hasDerivAt_derivWithin hf' hx₀
    have htend_add : Filter.Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝[>] 0) (𝓝 x₀) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ x₀ + t) 0 := continuousAt_const.add continuousAt_id
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) < t := self_mem_nhdsWithin
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ + t ∈ interior J :=
      htend_add.eventually (isOpen_interior.mem_nhds hx₀)
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, g (x₀ + t) < 0 :=
      htend_add.eventually (hg_cont.eventually (Iio_mem_nhds hle))
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f' (x₀ + t) - f' x₀) < 0 := by
      simpa [smul_eq_mul] using hderiv_f'.tendsto_slope_zero_right.eventually (Iio_mem_nhds hf''₀)
    obtain ⟨t, ht_pos, ht_int, ht_g, ht_slope⟩ := (h0.and (h1.and (h2.and h3))).exists
    have hy_neg : f' (x₀ + t) < 0 := by
      rw [hx₀_eq, sub_zero] at ht_slope
      exact neg_of_mul_neg_right ht_slope (inv_pos.mpr ht_pos).le
    have hGy := hG (x₀ + t) ht_int hy_neg.ne
    rw [weierstrassSecondOp_eq_div_add_deriv2 hJ ht_int hy_neg.ne] at hGy
    exact absurd hGy (not_le.mpr ht_g)
  · have hx₀_ne : derivWithin f J x₀ ≠ 0 := hx₀_eq
    rw [← weierstrassSecondOp_eq_div_add_deriv2 hJ hx₀ hx₀_ne]
    exact hG x₀ hx₀ hx₀_ne

/-- Exact `G_f` (`weierstrassSecondOp`) criterion for a left-Weierstrass (`l`-Weierstrass)
function on `J`, requiring `0 ≤ G_f(x)` only at points of `interior J` where `f'(x) ≠ 0`. -/
theorem isLeftWeierstrass_of_weierstrassSecondOp_nonneg_of_ne {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 2 f J)
    (hG : ∀ x ∈ interior J, derivWithin f J x ≠ 0 → 0 ≤ weierstrassSecondOp f J x) :
    IsLeftWeierstrass f J :=
  isLeftWeierstrass_of_deriv_div_add_deriv2_nonneg hJ hpos h1 hf
    (deriv_div_add_deriv2_nonneg_of_weierstrassSecondOp_nonneg hJ hf hG)

/-- Exact `G_f` (`weierstrassSecondOp`) criterion for a left-Weierstrass (`l`-Weierstrass)
function on `J`. -/
theorem isLeftWeierstrass_of_weierstrassSecondOp_nonneg {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 2 f J)
    (hG : ∀ x ∈ interior J, 0 ≤ weierstrassSecondOp f J x) :
    IsLeftWeierstrass f J :=
  isLeftWeierstrass_of_weierstrassSecondOp_nonneg_of_ne hJ hpos h1 hf fun x hx _ ↦ hG x hx

private lemma derivWithin_neg_interior {J : Set ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ interior J) :
    derivWithin (-f) J x = -derivWithin f J x ∧
      derivWithin (derivWithin (-f) J) J x = -derivWithin (derivWithin f J) J x := by
  have hJ_nhds : J ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hd1 : derivWithin (-f) J x = -derivWithin f J x := by
    rw [derivWithin_of_mem_nhds hJ_nhds, derivWithin_of_mem_nhds hJ_nhds]
    exact deriv.neg
  have hev : derivWithin (-f) J =ᶠ[𝓝 x] fun y ↦ -derivWithin f J y := by
    refine Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx) fun y hy ↦ ?_
    have hy_nhds : J ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
    rw [derivWithin_of_mem_nhds hy_nhds, derivWithin_of_mem_nhds hy_nhds]
    exact deriv.neg
  have hd2 : derivWithin (derivWithin (-f) J) J x = -derivWithin (derivWithin f J) J x := by
    rw [derivWithin_of_mem_nhds hJ_nhds, derivWithin_of_mem_nhds hJ_nhds, hev.deriv_eq]
    exact deriv.neg
  exact ⟨hd1, hd2⟩

/-- Exact `G_f` (`weierstrassSecondOp`) criterion for a right-Weierstrass (`r`-Weierstrass)
function on `J`, requiring `G_f(x) ≤ 0` only at points of `interior J` where `f'(x) ≠ 0`. -/
theorem isRightWeierstrass_of_weierstrassSecondOp_nonpos_of_ne {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 2 f J)
    (hG : ∀ x ∈ interior J, derivWithin f J x ≠ 0 → weierstrassSecondOp f J x ≤ 0) :
    IsRightWeierstrass f J := by
  have hf_neg : ContDiffOn ℝ 2 (-f) J := hf.neg
  have hG_neg :
      ∀ x ∈ interior J, derivWithin (-f) J x ≠ 0 → 0 ≤ weierstrassSecondOp (-f) J x := by
    intro x hx hne
    obtain ⟨hd1, hd2⟩ := derivWithin_neg_interior hx
    have hne' : derivWithin f J x ≠ 0 := by
      intro h0
      apply hne
      rw [hd1, h0, neg_zero]
    have hsecond : weierstrassSecondOp (-f) J x = -weierstrassSecondOp f J x := by
      simp only [weierstrassSecondOp_apply, hd1, hd2, neg_div_neg_eq, neg_mul]
    rw [hsecond]
    exact neg_nonneg.mpr (hG x hx hne')
  have hnonneg := deriv_div_add_deriv2_nonneg_of_weierstrassSecondOp_nonneg hJ hf_neg hG_neg
  refine isRightWeierstrass_of_deriv_div_add_deriv2_nonpos hJ hpos h1 hf fun x hx ↦ ?_
  obtain ⟨hd1, hd2⟩ := derivWithin_neg_interior hx
  have hsum := hnonneg x hx
  rw [hd1, hd2, neg_div, ← neg_add, neg_nonneg] at hsum
  exact hsum

/-- Exact `G_f` (`weierstrassSecondOp`) criterion for a right-Weierstrass (`r`-Weierstrass)
function on `J`. -/
theorem isRightWeierstrass_of_weierstrassSecondOp_nonpos {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {f : ℝ → ℝ} (hpos : ∀ x ∈ J, 0 < f x) (h1 : f 1 = 1)
    (hf : ContDiffOn ℝ 2 f J)
    (hG : ∀ x ∈ interior J, weierstrassSecondOp f J x ≤ 0) :
    IsRightWeierstrass f J :=
  isRightWeierstrass_of_weierstrassSecondOp_nonpos_of_ne hJ hpos h1 hf fun x hx _ ↦ hG x hx

/-- Concrete witness: `x ↦ x ^ 2` is left-Weierstrass on `[1, ∞)` via
`isLeftWeierstrass_of_weierstrassSecondOp_nonneg`. -/
theorem isLeftWeierstrass_sq_Ici_one :
    IsLeftWeierstrass (fun x : ℝ ↦ x ^ 2) (Set.Ici 1) := by
  refine isLeftWeierstrass_of_weierstrassSecondOp_nonneg isWeierstrassInterval_Ici_one
    (fun x (hx : 1 ≤ x) ↦ sq_pos_of_pos (zero_lt_one.trans_le hx)) (by norm_num)
    (contDiff_id.pow 2).contDiffOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_pos : (0 : ℝ) < x := zero_lt_one.trans hx
  have hd1 : ∀ y ∈ Set.Ioi (1 : ℝ),
      derivWithin (fun t : ℝ ↦ t ^ 2) (Set.Ici 1) y = 2 * y := by
    intro y hy
    have hy_nhds : Set.Ici (1 : ℝ) ∈ 𝓝 y :=
      mem_interior_iff_mem_nhds.mp (by rw [interior_Ici]; exact hy)
    rw [derivWithin_of_mem_nhds hy_nhds]
    simp [(hasDerivAt_pow 2 y).deriv]
  have hd2 :
      derivWithin (derivWithin (fun t : ℝ ↦ t ^ 2) (Set.Ici 1)) (Set.Ici 1) x = 2 := by
    have hx_nhds : Set.Ici (1 : ℝ) ∈ 𝓝 x :=
      mem_interior_iff_mem_nhds.mp (by rw [interior_Ici]; exact hx)
    have hev : derivWithin (fun t : ℝ ↦ t ^ 2) (Set.Ici 1) =ᶠ[𝓝 x] fun y : ℝ ↦ 2 * y :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hd1
    rw [derivWithin_of_mem_nhds hx_nhds, hev.deriv_eq]
    simp
  rw [weierstrassSecondOp_apply, hd1 x hx, hd2]
  have hval : 2 * x * (1 / x + 2 / (2 * x)) = 4 := by
    field_simp [hx_pos.ne']
    norm_num
  linarith

/-- Concrete witness: `x ↦ 2 - x⁻¹` is right-Weierstrass on `[1, ∞)` via
`isRightWeierstrass_of_weierstrassSecondOp_nonpos`. -/
theorem isRightWeierstrass_two_sub_inv_Ici_one :
    IsRightWeierstrass (fun x : ℝ ↦ 2 - x⁻¹) (Set.Ici 1) := by
  refine isRightWeierstrass_of_weierstrassSecondOp_nonpos isWeierstrassInterval_Ici_one
    (fun x (hx : 1 ≤ x) ↦ ?_) (by norm_num) ?_ fun x hx ↦ ?_
  · have hinv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    linarith
  · exact contDiffOn_const.sub
      (contDiffOn_id.inv fun x (hx : 1 ≤ x) ↦ (zero_lt_one.trans_le hx).ne')
  · rw [interior_Ici] at hx
    have hx_pos : (0 : ℝ) < x := zero_lt_one.trans hx
    have hd1 : ∀ y ∈ Set.Ioi (1 : ℝ),
        derivWithin (fun t : ℝ ↦ 2 - t⁻¹) (Set.Ici 1) y = (y ^ 2)⁻¹ := by
      intro y hy
      have hy_pos : (0 : ℝ) < y := zero_lt_one.trans hy
      have hy_nhds : Set.Ici (1 : ℝ) ∈ 𝓝 y :=
        mem_interior_iff_mem_nhds.mp (by rw [interior_Ici]; exact hy)
      rw [derivWithin_of_mem_nhds hy_nhds]
      simp [((hasDerivAt_const y (2 : ℝ)).fun_sub (hasDerivAt_inv hy_pos.ne')).deriv]
    have hd2 : derivWithin (derivWithin (fun t : ℝ ↦ 2 - t⁻¹) (Set.Ici 1)) (Set.Ici 1) x =
        -(2 * x) / (x ^ 2) ^ 2 := by
      have hx_nhds : Set.Ici (1 : ℝ) ∈ 𝓝 x :=
        mem_interior_iff_mem_nhds.mp (by rw [interior_Ici]; exact hx)
      have hev : derivWithin (fun t : ℝ ↦ 2 - t⁻¹) (Set.Ici 1) =ᶠ[𝓝 x]
          fun y : ℝ ↦ (y ^ 2)⁻¹ :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hd1
      rw [derivWithin_of_mem_nhds hx_nhds, hev.deriv_eq]
      have hsq_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
      simpa using ((hasDerivAt_pow 2 x).fun_inv hsq_ne).deriv
    rw [weierstrassSecondOp_apply, hd1 x hx, hd2]
    have hval : (x ^ 2)⁻¹ * (1 / x + -(2 * x) / (x ^ 2) ^ 2 / (x ^ 2)⁻¹) = -(x ^ 3)⁻¹ := by
      field_simp [hx_pos.ne']
      ring
    rw [hval]
    exact neg_nonpos.mpr (inv_nonneg.mpr (pow_nonneg hx_pos.le 3))

end SecondDerivativeCriteria

end Papers.arxiv_2512_04650
