module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Antesh Upadhyay, Sang Bin Moon, and Abolfazl Hashemi, "Optimization via First-Order Switching
   Methods: Skew-Symmetric Dynamics and Optimistic Discretization", arXiv:2505.09146v1 (2025-05-14),
   https://arxiv.org/abs/2505.09146. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import TauCeti.Analysis.Calculus.Gradient

/-!
# Foundations for First-Order Switching Optimization Methods

Core problem predicates, switching indicators, smooth blending functions (`scaledSigmoid` and
`trimmedHinge`), blended switching vector fields, `1`-based iterate recursion, and basic
Lipschitz-gradient and inner-product identities for constrained first-order optimization.

## Main declarations

* `Papers.arxiv_2505_09146.IsConstrainedOpt`, `Papers.arxiv_2505_09146.isConstrainedOpt_def`,
  `Papers.arxiv_2505_09146.isConstrainedOpt_iff`,
  `Papers.arxiv_2505_09146.IsConstrainedOpt.feasible`,
  `Papers.arxiv_2505_09146.IsConstrainedOpt.le_of_feasible`: constrained optimality predicate
  `g wStar ≤ 0` and `∀ w, g w ≤ 0 → f wStar ≤ f w`.
* `Papers.arxiv_2505_09146.IsEpsSolution`, `Papers.arxiv_2505_09146.isEpsSolution_def`,
  `Papers.arxiv_2505_09146.isEpsSolution_iff`,
  `Papers.arxiv_2505_09146.IsEpsSolution.obj_sub_le`,
  `Papers.arxiv_2505_09146.IsEpsSolution.con_le`: approximate `eps`-solution predicate
  `f wHat - f wStar ≤ eps ∧ g wHat ≤ eps`.
* `Papers.arxiv_2505_09146.posIndicator`, `Papers.arxiv_2505_09146.posIndicator_def`,
  `Papers.arxiv_2505_09146.posIndicator_of_pos`,
  `Papers.arxiv_2505_09146.posIndicator_of_nonpos`,
  `Papers.arxiv_2505_09146.posIndicator_nonneg`,
  `Papers.arxiv_2505_09146.posIndicator_le_one`: binary positive indicator on `ℝ`.
* `Papers.arxiv_2505_09146.scaledSigmoid`, `Papers.arxiv_2505_09146.scaledSigmoid_def`,
  `Papers.arxiv_2505_09146.scaledSigmoid_apply`,
  `Papers.arxiv_2505_09146.scaledSigmoid_eq_inv_one_add_exp`,
  `Papers.arxiv_2505_09146.scaledSigmoid_pos`, `Papers.arxiv_2505_09146.scaledSigmoid_lt_one`,
  `Papers.arxiv_2505_09146.scaledSigmoid_nonneg`,
  `Papers.arxiv_2505_09146.scaledSigmoid_le_one`,
  `Papers.arxiv_2505_09146.one_sub_scaledSigmoid_pos`,
  `Papers.arxiv_2505_09146.hasDerivAt_scaledSigmoid`,
  `Papers.arxiv_2505_09146.deriv_scaledSigmoid`,
  `Papers.arxiv_2505_09146.deriv_scaledSigmoid_pos`,
  `Papers.arxiv_2505_09146.deriv_scaledSigmoid_le_div_four`,
  `Papers.arxiv_2505_09146.lipschitzWith_scaledSigmoid`,
  `Papers.arxiv_2505_09146.abs_scaledSigmoid_sub_le`: temperature-scaled sigmoid
  `x ↦ Real.sigmoid (β * x)`.
* `Papers.arxiv_2505_09146.trimmedHinge`, `Papers.arxiv_2505_09146.trimmedHinge_def`,
  `Papers.arxiv_2505_09146.trimmedHinge_eq_min_max`,
  `Papers.arxiv_2505_09146.trimmedHinge_nonneg`, `Papers.arxiv_2505_09146.trimmedHinge_le_one`,
  `Papers.arxiv_2505_09146.one_sub_trimmedHinge_nonneg`,
  `Papers.arxiv_2505_09146.trimmedHinge_of_nonneg`,
  `Papers.arxiv_2505_09146.trimmedHinge_lt_one_of_neg`,
  `Papers.arxiv_2505_09146.one_sub_trimmedHinge_pos_of_neg`,
  `Papers.arxiv_2505_09146.sub_inv_lt_of_trimmedHinge_pos`,
  `Papers.arxiv_2505_09146.trimmedHinge_mul_sub_ge`,
  `Papers.arxiv_2505_09146.abs_trimmedHinge_sub_le`,
  `Papers.arxiv_2505_09146.lipschitzWith_trimmedHinge`: trimmed-hinge interval projection
  `Set.projIcc 0 1 zero_le_one (1 + β * x)`.
* `Papers.arxiv_2505_09146.switchingField`, `Papers.arxiv_2505_09146.switchingField_def`,
  `Papers.arxiv_2505_09146.switchingField_apply`,
  `Papers.arxiv_2505_09146.norm_switchingField_le`,
  `Papers.arxiv_2505_09146.norm_switchingField_sq_le`,
  `Papers.arxiv_2505_09146.inner_switchingField_sub_ge_at`,
  `Papers.arxiv_2505_09146.inner_switchingField_sub_ge`: blended switching vector field
  `σ (g w - eps) • ∇ g w + (1 - σ (g w - eps)) • ∇ f w`.
* `Papers.arxiv_2505_09146.iterFromOne`, `Papers.arxiv_2505_09146.iterFromOne_zero`,
  `Papers.arxiv_2505_09146.iterFromOne_one`, `Papers.arxiv_2505_09146.iterFromOne_succ`:
  `1`-based iterate recursion matching `[T] = {1, ..., T}`.
* `Papers.arxiv_2505_09146.lipschitzWith_iff_norm_gradient_le`: equivalence of global
  `G`-Lipschitzness and uniform gradient bound `‖∇ f x‖ ≤ G` for differentiable real potentials on
  real Hilbert spaces.
* `Papers.arxiv_2505_09146.inner_eq_norm_add_sq_sub`,
  `Papers.arxiv_2505_09146.inner_step_eq_norm_sq_sub`,
  `Papers.arxiv_2505_09146.inner_step_eq_norm_sq_sub_div`: polarization and one-step telescoping
  identities.
* `Papers.arxiv_2505_09146.norm_grad_sq_le_two_mul_sub_of_bddBelow`,
  `Papers.arxiv_2505_09146.norm_grad_sq_le_two_mul_sub_of_isMin`: self-bounding gradient
  inequalities for `L`-smooth potentials bounded below or possessing a global minimizer.
* `Papers.arxiv_2505_09146.constrained_switching_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with an active constraint.

## Source correspondence

From `main.tex`:

* Problem (P): `Papers.arxiv_2505_09146.IsConstrainedOpt`.
* Definition 1, Eq. (1): `Papers.arxiv_2505_09146.IsEpsSolution`.
* Eq. (2): `Papers.arxiv_2505_09146.posIndicator`.
* Section 2 (`G`-Lipschitzness):
  `Papers.arxiv_2505_09146.lipschitzWith_iff_norm_gradient_le`.
* Eq. (20): `Papers.arxiv_2505_09146.scaledSigmoid`,
  `Papers.arxiv_2505_09146.switchingField`.
* Eq. (SSGM): `Papers.arxiv_2505_09146.trimmedHinge`,
  `Papers.arxiv_2505_09146.switchingField`.
* Lemma 1: `Papers.arxiv_2505_09146.inner_eq_norm_add_sq_sub`,
  `Papers.arxiv_2505_09146.inner_step_eq_norm_sq_sub`,
  `Papers.arxiv_2505_09146.inner_step_eq_norm_sq_sub_div`.
* Lemma 2: `Papers.arxiv_2505_09146.norm_grad_sq_le_two_mul_sub_of_bddBelow`,
  `Papers.arxiv_2505_09146.norm_grad_sq_le_two_mul_sub_of_isMin`.
-/

@[expose] public section

open PaperLib.Optimization.FirstOrder
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2505_09146

/-! ### Constrained optimization problem and `ε`-solutions -/

section ProblemDefs

variable {H : Type*}

/-- Feasibility and global constrained optimality of `wStar` for minimizing `f` subject to
`g w ≤ 0`. -/
def IsConstrainedOpt (f g : H → ℝ) (wStar : H) : Prop :=
  g wStar ≤ 0 ∧ ∀ w : H, g w ≤ 0 → f wStar ≤ f w

/-- Definitional equation for `Papers.arxiv_2505_09146.IsConstrainedOpt`. -/
theorem isConstrainedOpt_def (f g : H → ℝ) (wStar : H) :
    IsConstrainedOpt f g wStar = (g wStar ≤ 0 ∧ ∀ w : H, g w ≤ 0 → f wStar ≤ f w) :=
  rfl

/-- Characterization of `Papers.arxiv_2505_09146.IsConstrainedOpt` as feasibility `g wStar ≤ 0`
and optimality among all feasible points. -/
@[simp, grind =]
theorem isConstrainedOpt_iff {f g : H → ℝ} {wStar : H} :
    IsConstrainedOpt f g wStar ↔ g wStar ≤ 0 ∧ ∀ w : H, g w ≤ 0 → f wStar ≤ f w :=
  Iff.rfl

/-- Feasibility of a constrained optimum: `g wStar ≤ 0`. -/
theorem IsConstrainedOpt.feasible {f g : H → ℝ} {wStar : H} (h : IsConstrainedOpt f g wStar) :
    g wStar ≤ 0 :=
  h.1

/-- Objective optimality at a constrained optimum over every feasible point `w`. -/
theorem IsConstrainedOpt.le_of_feasible {f g : H → ℝ} {wStar : H}
    (h : IsConstrainedOpt f g wStar) {w : H} (hw : g w ≤ 0) : f wStar ≤ f w :=
  h.2 w hw

/-- Approximate `eps`-solution predicate relative to a reference point `wStar`: both the
objective suboptimality gap `f wHat - f wStar` and the constraint violation `g wHat` are at most
`eps`. -/
def IsEpsSolution (f g : H → ℝ) (wStar : H) (eps : ℝ) (wHat : H) : Prop :=
  f wHat - f wStar ≤ eps ∧ g wHat ≤ eps

/-- Definitional equation for `Papers.arxiv_2505_09146.IsEpsSolution`. -/
theorem isEpsSolution_def (f g : H → ℝ) (wStar : H) (eps : ℝ) (wHat : H) :
    IsEpsSolution f g wStar eps wHat = (f wHat - f wStar ≤ eps ∧ g wHat ≤ eps) :=
  rfl

/-- Characterization of `Papers.arxiv_2505_09146.IsEpsSolution` via objective gap and constraint
violation bounds. -/
@[simp, grind =]
theorem isEpsSolution_iff {f g : H → ℝ} {wStar : H} {eps : ℝ} {wHat : H} :
    IsEpsSolution f g wStar eps wHat ↔ f wHat - f wStar ≤ eps ∧ g wHat ≤ eps :=
  Iff.rfl

/-- Objective suboptimality bound of an `eps`-solution: `f wHat - f wStar ≤ eps`. -/
theorem IsEpsSolution.obj_sub_le {f g : H → ℝ} {wStar : H} {eps : ℝ} {wHat : H}
    (h : IsEpsSolution f g wStar eps wHat) : f wHat - f wStar ≤ eps :=
  h.1

/-- Constraint violation bound of an `eps`-solution: `g wHat ≤ eps`. -/
theorem IsEpsSolution.con_le {f g : H → ℝ} {wStar : H} {eps : ℝ} {wHat : H}
    (h : IsEpsSolution f g wStar eps wHat) : g wHat ≤ eps :=
  h.2

end ProblemDefs

/-! ### Binary positive indicator -/

section Indicator

/-- Binary indicator of strict positivity on `ℝ`: `1` if `0 < x` and `0` if `x ≤ 0`. -/
noncomputable def posIndicator (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

/-- Definitional equation for `Papers.arxiv_2505_09146.posIndicator`. -/
theorem posIndicator_def (x : ℝ) : posIndicator x = if 0 < x then 1 else 0 :=
  rfl

/-- Value of `Papers.arxiv_2505_09146.posIndicator` on strictly positive inputs. -/
@[simp, grind =]
theorem posIndicator_of_pos {x : ℝ} (hx : 0 < x) : posIndicator x = 1 := by
  rw [posIndicator_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

/-- Value of `Papers.arxiv_2505_09146.posIndicator` on nonpositive inputs. -/
@[simp, grind =]
theorem posIndicator_of_nonpos {x : ℝ} (hx : x ≤ 0) : posIndicator x = 0 := by
  rw [posIndicator_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_lt.mpr hx)

/-- Nonnegativity of `Papers.arxiv_2505_09146.posIndicator`. -/
theorem posIndicator_nonneg (x : ℝ) : 0 ≤ posIndicator x := by
  rw [posIndicator_def]
  split_ifs <;> norm_num

/-- Upper bound `posIndicator x ≤ 1`. -/
theorem posIndicator_le_one (x : ℝ) : posIndicator x ≤ 1 := by
  rw [posIndicator_def]
  split_ifs <;> norm_num

end Indicator

/-! ### Temperature-scaled sigmoid smoothing -/

section ScaledSigmoid

/-- Temperature-scaled sigmoid `x ↦ Real.sigmoid (β * x)` with inverse-temperature parameter
`β : ℝ`. -/
noncomputable def scaledSigmoid (β x : ℝ) : ℝ :=
  Real.sigmoid (β * x)

/-- Function-level definitional equation for `Papers.arxiv_2505_09146.scaledSigmoid`. -/
theorem scaledSigmoid_def (β : ℝ) : scaledSigmoid β = fun x ↦ Real.sigmoid (β * x) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_09146.scaledSigmoid`. -/
@[simp, grind =]
theorem scaledSigmoid_apply (β x : ℝ) : scaledSigmoid β x = Real.sigmoid (β * x) :=
  rfl

/-- Explicit exponential form `(1 + Real.exp (-β * x))⁻¹` of
`Papers.arxiv_2505_09146.scaledSigmoid`. -/
theorem scaledSigmoid_eq_inv_one_add_exp (β x : ℝ) :
    scaledSigmoid β x = (1 + Real.exp (-β * x))⁻¹ := by
  rw [scaledSigmoid_apply, Real.sigmoid_def, neg_mul]

/-- Strict positivity of `Papers.arxiv_2505_09146.scaledSigmoid` for all `β, x : ℝ`. -/
theorem scaledSigmoid_pos (β x : ℝ) : 0 < scaledSigmoid β x :=
  Real.sigmoid_pos (β * x)

/-- Strict upper bound `scaledSigmoid β x < 1` for all `β, x : ℝ`. -/
theorem scaledSigmoid_lt_one (β x : ℝ) : scaledSigmoid β x < 1 :=
  Real.sigmoid_lt_one (β * x)

/-- Nonnegativity of `Papers.arxiv_2505_09146.scaledSigmoid`. -/
theorem scaledSigmoid_nonneg (β x : ℝ) : 0 ≤ scaledSigmoid β x :=
  (scaledSigmoid_pos β x).le

/-- Upper bound `scaledSigmoid β x ≤ 1`. -/
theorem scaledSigmoid_le_one (β x : ℝ) : scaledSigmoid β x ≤ 1 :=
  (scaledSigmoid_lt_one β x).le

/-- Strict positivity of `1 - scaledSigmoid β x` for all `β, x : ℝ`. -/
theorem one_sub_scaledSigmoid_pos (β x : ℝ) : 0 < 1 - scaledSigmoid β x :=
  sub_pos.mpr (scaledSigmoid_lt_one β x)

/-- Derivative of `x ↦ scaledSigmoid β x` at `x`:
`β * scaledSigmoid β x * (1 - scaledSigmoid β x)`. -/
theorem hasDerivAt_scaledSigmoid (β x : ℝ) :
    HasDerivAt (scaledSigmoid β) (β * scaledSigmoid β x * (1 - scaledSigmoid β x)) x := by
  have hmul : HasDerivAt (fun t : ℝ ↦ β * t) β x := by
    simpa using (hasDerivAt_id x).const_mul β
  have hcomp : HasDerivAt (scaledSigmoid β)
      (Real.sigmoid (β * x) * (1 - Real.sigmoid (β * x)) * β) x :=
    (Real.hasDerivAt_sigmoid (β * x)).comp x hmul
  refine hcomp.congr_deriv ?_
  rw [scaledSigmoid_apply]
  ring

/-- Value of `deriv (scaledSigmoid β) x` at any `x : ℝ`. -/
theorem deriv_scaledSigmoid (β x : ℝ) :
    deriv (scaledSigmoid β) x = β * scaledSigmoid β x * (1 - scaledSigmoid β x) :=
  (hasDerivAt_scaledSigmoid β x).deriv

/-- For `0 < β`, the derivative of `scaledSigmoid β` is strictly positive everywhere. -/
theorem deriv_scaledSigmoid_pos {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    0 < deriv (scaledSigmoid β) x := by
  rw [deriv_scaledSigmoid]
  exact mul_pos (mul_pos hβ (scaledSigmoid_pos β x)) (one_sub_scaledSigmoid_pos β x)

/-- For `0 ≤ β`, the derivative expression `β * scaledSigmoid β x * (1 - scaledSigmoid β x)`
is bounded above by `β / 4`. -/
theorem deriv_scaledSigmoid_le_div_four {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    β * scaledSigmoid β x * (1 - scaledSigmoid β x) ≤ β / 4 := by
  have hquad : scaledSigmoid β x * (1 - scaledSigmoid β x) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (scaledSigmoid β x - 1 / 2)]
  have hmul := mul_le_mul_of_nonneg_left hquad hβ
  linarith

/-- For `0 ≤ β`, `scaledSigmoid β` is globally `(β / 4)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_scaledSigmoid {β : ℝ} (hβ : 0 ≤ β) :
    LipschitzWith (Real.toNNReal (β / 4)) (scaledSigmoid β) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hasDerivAt_scaledSigmoid β x).differentiableAt)
    fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal (β / 4) (by positivity),
    ← norm_deriv_eq_norm_fderiv, deriv_scaledSigmoid, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg hβ (scaledSigmoid_nonneg β x))
      (one_sub_scaledSigmoid_pos β x).le)]
  exact deriv_scaledSigmoid_le_div_four hβ x

/-- For `0 ≤ β`, `|scaledSigmoid β x - scaledSigmoid β y| ≤ β * |x - y|` for all `x, y : ℝ`. -/
theorem abs_scaledSigmoid_sub_le {β : ℝ} (hβ : 0 ≤ β) (x y : ℝ) :
    |scaledSigmoid β x - scaledSigmoid β y| ≤ β * |x - y| := by
  have hdist := (lipschitzWith_scaledSigmoid hβ).dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal (β / 4) (by positivity)] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (x - y)))

end ScaledSigmoid

/-! ### Trimmed-hinge smoothing -/

section TrimmedHinge

/-- Trimmed-hinge smoothing function `Proj_{[0, 1]}(1 + β * x) = min 1 (max 0 (1 + β * x))`. -/
noncomputable def trimmedHinge (β x : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (1 + β * x) : ℝ)

/-- Definitional equation for `Papers.arxiv_2505_09146.trimmedHinge`. -/
theorem trimmedHinge_def (β x : ℝ) :
    trimmedHinge β x = (Set.projIcc (0 : ℝ) 1 zero_le_one (1 + β * x) : ℝ) :=
  rfl

/-- Equivalence of `Papers.arxiv_2505_09146.trimmedHinge β x` with `min 1 (max 0 (1 + β * x))`. -/
theorem trimmedHinge_eq_min_max (β x : ℝ) :
    trimmedHinge β x = min 1 (max 0 (1 + β * x)) := by
  rw [trimmedHinge_def, Set.coe_projIcc]
  rcases le_total (1 + β * x) 0 with h0 | h0
  · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0, min_eq_right zero_le_one]
  · rcases le_total (1 + β * x) 1 with h1 | h1
    · rw [min_eq_right h1, max_eq_right h0, min_eq_right h1]
    · rw [min_eq_left h1, max_eq_right zero_le_one, max_eq_right h0, min_eq_left h1]

/-- Nonnegativity of `Papers.arxiv_2505_09146.trimmedHinge`. -/
theorem trimmedHinge_nonneg (β x : ℝ) : 0 ≤ trimmedHinge β x :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (1 + β * x)).2.1

/-- Upper bound `trimmedHinge β x ≤ 1`. -/
theorem trimmedHinge_le_one (β x : ℝ) : trimmedHinge β x ≤ 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (1 + β * x)).2.2

/-- Nonnegativity of `1 - trimmedHinge β x`. -/
theorem one_sub_trimmedHinge_nonneg (β x : ℝ) : 0 ≤ 1 - trimmedHinge β x :=
  sub_nonneg.mpr (trimmedHinge_le_one β x)

/-- On nonnegative inputs `0 ≤ x` with `0 ≤ β`, `trimmedHinge β x = 1`. -/
theorem trimmedHinge_of_nonneg {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) :
    trimmedHinge β x = 1 := by
  rw [trimmedHinge_def, Set.projIcc_of_right_le zero_le_one (le_add_of_nonneg_right
    (mul_nonneg hβ hx))]

/-- On strictly negative inputs `x < 0` with `0 < β`, `trimmedHinge β x < 1`. -/
theorem trimmedHinge_lt_one_of_neg {β x : ℝ} (hβ : 0 < β) (hx : x < 0) :
    trimmedHinge β x < 1 := by
  rw [trimmedHinge_eq_min_max]
  exact min_lt_of_right_lt (max_lt zero_lt_one (by nlinarith))

/-- On strictly negative inputs `x < 0` with `0 < β`, `0 < 1 - trimmedHinge β x`. -/
theorem one_sub_trimmedHinge_pos_of_neg {β x : ℝ} (hβ : 0 < β) (hx : x < 0) :
    0 < 1 - trimmedHinge β x :=
  sub_pos.mpr (trimmedHinge_lt_one_of_neg hβ hx)

/-- Strict positivity `0 < trimmedHinge β x` with `0 < β` implies `-(1 / β) < x`. -/
theorem sub_inv_lt_of_trimmedHinge_pos {β x : ℝ} (hβ : 0 < β) (hx : 0 < trimmedHinge β x) :
    -(1 / β) < x := by
  rw [trimmedHinge_eq_min_max, lt_min_iff, lt_max_iff] at hx
  rcases hx.2 with hzero | hpos
  · exact absurd hzero (lt_irrefl 0)
  · rw [neg_lt_iff_pos_add']
    have hmul : 0 < β * (1 / β + x) := by
      have hβ0 : β ≠ 0 := hβ.ne'
      have hrew : β * (1 / β + x) = 1 + β * x := by
        field_simp
      linarith
    exact pos_of_mul_pos_right hmul hβ.le

/-- Key trimmed-hinge constraint lower bound: if `0 < β` and `g wStar ≤ 0`, then
`(eps - 1 / β) * trimmedHinge β (g w - eps) ≤ trimmedHinge β (g w - eps) * (g w - g wStar)`. -/
theorem trimmedHinge_mul_sub_ge {H : Type*} {g : H → ℝ} {w wStar : H} {β eps : ℝ}
    (hβ : 0 < β) (hgstar : g wStar ≤ 0) :
    (eps - 1 / β) * trimmedHinge β (g w - eps) ≤
      trimmedHinge β (g w - eps) * (g w - g wStar) := by
  rcases (trimmedHinge_nonneg β (g w - eps)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, zero_mul]
  · have hlt : -(1 / β) < g w - eps := sub_inv_lt_of_trimmedHinge_pos hβ hpos
    have hgap : eps - 1 / β ≤ g w - g wStar := by linarith
    rw [mul_comm (trimmedHinge β (g w - eps)) (g w - g wStar)]
    exact mul_le_mul_of_nonneg_right hgap hpos.le

/-- For `0 ≤ β`, `trimmedHinge β` satisfies `|trimmedHinge β x - trimmedHinge β y| ≤ β * |x - y|`
for all `x, y : ℝ`. -/
theorem abs_trimmedHinge_sub_le {β : ℝ} (hβ : 0 ≤ β) (x y : ℝ) :
    |trimmedHinge β x - trimmedHinge β y| ≤ β * |x - y| := by
  have hproj := Set.abs_projIcc_sub_projIcc (c := 1 + β * x) (d := 1 + β * y) zero_le_one
  have hrew : (1 + β * x) - (1 + β * y) = β * (x - y) := by ring
  rw [trimmedHinge_def, trimmedHinge_def]
  refine hproj.trans_eq ?_
  rw [hrew, abs_mul, abs_of_nonneg hβ]

/-- For `0 ≤ β`, `trimmedHinge β` is globally `β`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_trimmedHinge {β : ℝ} (hβ : 0 ≤ β) :
    LipschitzWith (Real.toNNReal β) (trimmedHinge β) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal β hβ]
  exact abs_trimmedHinge_sub_le hβ x y

end TrimmedHinge

/-! ### Blended switching vector field -/

section SwitchingField

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Blended switching vector field combining `∇ g w` and `∇ f w` via a scalar weight function `σ`
evaluated on the constraint residual `g w - eps`. -/
noncomputable def switchingField (σ : ℝ → ℝ) (eps : ℝ) (f g : H → ℝ) (w : H) : H :=
  σ (g w - eps) • ∇ g w + (1 - σ (g w - eps)) • ∇ f w

/-- Function-level definitional equation for `Papers.arxiv_2505_09146.switchingField`. -/
theorem switchingField_def (σ : ℝ → ℝ) (eps : ℝ) (f g : H → ℝ) :
    switchingField σ eps f g =
      fun w ↦ σ (g w - eps) • ∇ g w + (1 - σ (g w - eps)) • ∇ f w :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_09146.switchingField`. -/
@[simp, grind =]
theorem switchingField_apply (σ : ℝ → ℝ) (eps : ℝ) (f g : H → ℝ) (w : H) :
    switchingField σ eps f g w =
      σ (g w - eps) • ∇ g w + (1 - σ (g w - eps)) • ∇ f w :=
  rfl

/-- Uniform gradient norm bound for `Papers.arxiv_2505_09146.switchingField` when
`σ (g w - eps) ∈ [0, 1]`. -/
theorem norm_switchingField_le {σ : ℝ → ℝ} {eps : ℝ} {f g : H → ℝ} {w : H} {G : ℝ}
    (hσ0 : 0 ≤ σ (g w - eps)) (hσ1 : σ (g w - eps) ≤ 1)
    (hf : ‖∇ f w‖ ≤ G) (hg : ‖∇ g w‖ ≤ G) :
    ‖switchingField σ eps f g w‖ ≤ G := by
  rw [switchingField_apply]
  have h1 : 0 ≤ 1 - σ (g w - eps) := sub_nonneg.mpr hσ1
  calc
    ‖σ (g w - eps) • ∇ g w + (1 - σ (g w - eps)) • ∇ f w‖
      ≤ ‖σ (g w - eps) • ∇ g w‖ + ‖(1 - σ (g w - eps)) • ∇ f w‖ := norm_add_le _ _
    _ = σ (g w - eps) * ‖∇ g w‖ + (1 - σ (g w - eps)) * ‖∇ f w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hσ0, Real.norm_of_nonneg h1]
    _ ≤ σ (g w - eps) * G + (1 - σ (g w - eps)) * G := by gcongr
    _ = G := by ring

/-- Convexity bound for the squared norm of `Papers.arxiv_2505_09146.switchingField` when
`σ (g w - eps) ∈ [0, 1]`. -/
theorem norm_switchingField_sq_le {σ : ℝ → ℝ} {eps : ℝ} {f g : H → ℝ} {w : H}
    (hσ0 : 0 ≤ σ (g w - eps)) (hσ1 : σ (g w - eps) ≤ 1) :
    ‖switchingField σ eps f g w‖ ^ 2 ≤
      σ (g w - eps) * ‖∇ g w‖ ^ 2 + (1 - σ (g w - eps)) * ‖∇ f w‖ ^ 2 := by
  rw [switchingField_apply]
  have h1 : 0 ≤ 1 - σ (g w - eps) := sub_nonneg.mpr hσ1
  have htri : ‖σ (g w - eps) • ∇ g w + (1 - σ (g w - eps)) • ∇ f w‖ ≤
      σ (g w - eps) * ‖∇ g w‖ + (1 - σ (g w - eps)) * ‖∇ f w‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hσ0, Real.norm_of_nonneg h1]
  have hsq : ‖σ (g w - eps) • ∇ g w + (1 - σ (g w - eps)) • ∇ f w‖ ^ 2 ≤
      (σ (g w - eps) * ‖∇ g w‖ + (1 - σ (g w - eps)) * ‖∇ f w‖) ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (add_nonneg (mul_nonneg hσ0 (norm_nonneg _))
      (mul_nonneg h1 (norm_nonneg _))) |>.mpr htri
  nlinarith [mul_nonneg hσ0 h1, sq_nonneg (‖∇ g w‖ - ‖∇ f w‖)]

/-- Variational suboptimality lower bound for `⟪switchingField σ eps f g w, w - wStar⟫_ℝ` when
`f` and `g` are convex and differentiable at `w`, and `σ (g w - eps) ∈ [0, 1]`. -/
theorem inner_switchingField_sub_ge_at {σ : ℝ → ℝ} {eps : ℝ} {f g : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    {w : H} (hf_diff : DifferentiableAt ℝ f w) (hg_diff : DifferentiableAt ℝ g w)
    (hσ0 : 0 ≤ σ (g w - eps)) (hσ1 : σ (g w - eps) ≤ 1) (wStar : H) :
    σ (g w - eps) * (g w - g wStar) + (1 - σ (g w - eps)) * (f w - f wStar) ≤
      ⟪switchingField σ eps f g w, w - wStar⟫_ℝ := by
  have hf_grad : HasFDerivAt f (innerSL ℝ (∇ f w)) w :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hf_diff.hasGradientAt
  have hg_grad : HasFDerivAt g (innerSL ℝ (∇ g w)) w :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hg_diff.hasGradientAt
  have hftan := hf_conv.add_inner_le_of_hasFDerivAt hf_grad wStar
  have hgtan := hg_conv.add_inner_le_of_hasFDerivAt hg_grad wStar
  rw [show wStar - w = -(w - wStar) by abel, inner_neg_right] at hftan hgtan
  have hfsub : f w - f wStar ≤ ⟪∇ f w, w - wStar⟫_ℝ := by linarith
  have hgsub : g w - g wStar ≤ ⟪∇ g w, w - wStar⟫_ℝ := by linarith
  have h1 : 0 ≤ 1 - σ (g w - eps) := sub_nonneg.mpr hσ1
  rw [switchingField_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left hgsub hσ0) (mul_le_mul_of_nonneg_left hfsub h1)

/-- Variational suboptimality lower bound for `⟪switchingField σ eps f g w, w - wStar⟫_ℝ` when
`f` and `g` are convex and globally differentiable, and `σ (g w - eps) ∈ [0, 1]`. -/
theorem inner_switchingField_sub_ge {σ : ℝ → ℝ} {eps : ℝ} {f g : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    {w : H} (hσ0 : 0 ≤ σ (g w - eps)) (hσ1 : σ (g w - eps) ≤ 1) (wStar : H) :
    σ (g w - eps) * (g w - g wStar) + (1 - σ (g w - eps)) * (f w - f wStar) ≤
      ⟪switchingField σ eps f g w, w - wStar⟫_ℝ :=
  inner_switchingField_sub_ge_at hf_conv hg_conv (hf_diff w) (hg_diff w) hσ0 hσ1 wStar

end SwitchingField

/-! ### `1`-based iterate recursion -/

section IterFromOne

/-- `1`-based iterate recursion matching `[T] = {1, ..., T}` with initial iterate `w₁` at index
`1` (and index `0` as dummy base). -/
def iterFromOne {α : Type*} (step : ℕ → α → α) (w₁ : α) : ℕ → α
  | 0 => w₁
  | 1 => w₁
  | n + 2 => step (n + 1) (iterFromOne step w₁ (n + 1))

/-- Value of `Papers.arxiv_2505_09146.iterFromOne` at index `0`. -/
theorem iterFromOne_zero {α : Type*} (step : ℕ → α → α) (w₁ : α) :
    iterFromOne step w₁ 0 = w₁ :=
  rfl

/-- Initial iterate `Papers.arxiv_2505_09146.iterFromOne step w₁ 1 = w₁`. -/
@[simp, grind =]
theorem iterFromOne_one {α : Type*} (step : ℕ → α → α) (w₁ : α) :
    iterFromOne step w₁ 1 = w₁ :=
  rfl

/-- Step recurrence `iterFromOne step w₁ (t + 1) = step t (iterFromOne step w₁ t)` for `1 ≤ t`. -/
theorem iterFromOne_succ {α : Type*} (step : ℕ → α → α) (w₁ : α) {t : ℕ} (ht : 1 ≤ t) :
    iterFromOne step w₁ (t + 1) = step t (iterFromOne step w₁ t) := by
  cases t with
  | zero => exact absurd ht (by norm_num)
  | succ n => rfl

end IterFromOne

/-! ### Lipschitz gradient bounds, polarization, and smoothness self-bounding -/

section AnalyticBridges

/-- Equivalence between global `G`-Lipschitzness of a differentiable real function `f` on a real
Hilbert space and the uniform gradient bound `∀ x, ‖∇ f x‖ ≤ G` (for `0 ≤ G`). -/
theorem lipschitzWith_iff_norm_gradient_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {G : ℝ}
    (hf : Differentiable ℝ f) (hG : 0 ≤ G) :
    LipschitzWith (Real.toNNReal G) f ↔ ∀ x : H, ‖∇ f x‖ ≤ G := by
  constructor
  · intro hlip x
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    simpa only [Real.coe_toNNReal G hG] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip
  · intro hgrad
    refine lipschitzWith_of_nnNorm_fderiv_le hf fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal G hG,
      ← TauCeti.norm_gradient_eq_norm_fderiv]
    exact hgrad x

/-- Polarization identity `⟪a, b⟫_ℝ = (‖a + b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2) / 2` in a real inner
product space. -/
theorem inner_eq_norm_add_sq_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) : ⟪a, b⟫_ℝ = (‖a + b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2) / 2 := by
  rw [norm_add_sq_real]
  ring

/-- One-step inner-product telescoping identity: if `wNext = wCurr - η • u`, then
`η * ⟪u, wCurr - wStar⟫_ℝ = (‖wCurr - wStar‖ ^ 2 - ‖wNext - wStar‖ ^ 2) / 2 + η ^ 2 * ‖u‖ ^ 2 / 2`.
-/
theorem inner_step_eq_norm_sq_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {wNext wCurr wStar u : H} {η : ℝ} (hstep : wNext = wCurr - η • u) :
    η * ⟪u, wCurr - wStar⟫_ℝ =
      (‖wCurr - wStar‖ ^ 2 - ‖wNext - wStar‖ ^ 2) / 2 + η ^ 2 * ‖u‖ ^ 2 / 2 := by
  rw [hstep, show wCurr - η • u - wStar = (wCurr - wStar) - η • u by abel,
    norm_sub_sq_real (wCurr - wStar) (η • u), real_inner_smul_right,
    real_inner_comm (wCurr - wStar) u, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Divided one-step inner-product telescoping identity for `η ≠ 0`: if `wNext = wCurr - η • u`,
then
`⟪u, wCurr - wStar⟫_ℝ = (‖wCurr - wStar‖ ^ 2 - ‖wNext - wStar‖ ^ 2) / (2 * η) + η * ‖u‖ ^ 2 / 2`.
-/
theorem inner_step_eq_norm_sq_sub_div {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {wNext wCurr wStar u : H} {η : ℝ} (hη : η ≠ 0) (hstep : wNext = wCurr - η • u) :
    ⟪u, wCurr - wStar⟫_ℝ =
      (‖wCurr - wStar‖ ^ 2 - ‖wNext - wStar‖ ^ 2) / (2 * η) + η * ‖u‖ ^ 2 / 2 := by
  have hmul := inner_step_eq_norm_sq_sub (wStar := wStar) hstep
  have hdiv : (η * ⟪u, wCurr - wStar⟫_ℝ) / η =
      ((‖wCurr - wStar‖ ^ 2 - ‖wNext - wStar‖ ^ 2) / 2 + η ^ 2 * ‖u‖ ^ 2 / 2) / η :=
    congrArg (· / η) hmul
  rw [mul_div_cancel_left₀ _ hη] at hdiv
  refine hdiv.trans ?_
  field_simp

/-- Self-bounding gradient inequality for an `L`-smooth potential bounded below on a real
Hilbert space: `‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - ⨅ y, f y)`. -/
theorem norm_grad_sq_le_two_mul_sub_of_bddBelow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {f : H → ℝ}
    (h : TauCeti.HasLipschitzGrad L f (∇ f)) (hbdd : BddBelow (Set.range f)) (x : H) :
    ‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - ⨅ y, f y) := by
  rcases h.nonneg.eq_or_lt with hL0 | hLpos
  · have hgrad0 : ‖∇ f x‖ = 0 := by
      by_contra hne
      have hn : 0 < ‖∇ f x‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
      set t : ℝ := (f x - (⨅ y, f y) + 1) / ‖∇ f x‖ ^ 2
      have hdesc := h.apply_le_add_inner_add_div_norm_sq x (x - t • ∇ f x)
      have hinf : ⨅ y, f y ≤ f (x - t • ∇ f x) := ciInf_le hbdd _
      rw [← hL0, zero_div, zero_mul, add_zero, sub_sub_cancel_left, inner_neg_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq] at hdesc
      have ht : t * ‖∇ f x‖ ^ 2 = f x - (⨅ y, f y) + 1 := div_mul_cancel₀ _ hn.ne'
      linarith
    simp [hgrad0, ← hL0]
  · have hdesc := h.apply_le_add_inner_add_div_norm_sq x (x - L⁻¹ • ∇ f x)
    have hinf : ⨅ y, f y ≤ f (x - L⁻¹ • ∇ f x) := ciInf_le hbdd _
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le), mul_pow] at hdesc
    have hle : ⨅ y, f y ≤ f x + -(L⁻¹ * ‖∇ f x‖ ^ 2) + L / 2 * ((L⁻¹) ^ 2 * ‖∇ f x‖ ^ 2) :=
      hinf.trans hdesc
    have hmul := mul_le_mul_of_nonneg_left hle (mul_pos two_pos hLpos).le
    have hL_ne : L ≠ 0 := hLpos.ne'
    have hrhs : 2 * L * (f x + -(L⁻¹ * ‖∇ f x‖ ^ 2) + L / 2 * ((L⁻¹) ^ 2 * ‖∇ f x‖ ^ 2)) =
        2 * L * f x - ‖∇ f x‖ ^ 2 := by
      field_simp
      ring
    linarith

/-- Self-bounding gradient inequality for an `L`-smooth potential possessing a global minimizer
`xStar`: `‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - f xStar)`. -/
theorem norm_grad_sq_le_two_mul_sub_of_isMin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {f : H → ℝ}
    (h : TauCeti.HasLipschitzGrad L f (∇ f)) {xStar : H}
    (hmin : IsMinOn f Set.univ xStar) (x : H) :
    ‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - f xStar) :=
  h.norm_grad_sq_le_two_mul_sub_of_isMin hmin x

end AnalyticBridges

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with active linear constraint
`g w = 1 - ⟪e₀, w⟫_ℝ ≤ 0` and quadratic objective `f w = (1 / 2) * ‖w‖ ^ 2`, jointly
instantiating `IsConstrainedOpt`, `IsEpsSolution`, `TauCeti.HasLipschitzGrad`, `trimmedHinge`,
`scaledSigmoid`, and `switchingField`. -/
theorem constrained_switching_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ 1 - ⟪e₀, w⟫_ℝ
    let wStar : EuclideanSpace ℝ (Fin 2) := e₀
    let wHat : EuclideanSpace ℝ (Fin 2) := (3 / 4 : ℝ) • e₀
    IsConstrainedOpt f g wStar ∧
      IsEpsSolution f g wStar (1 / 2 : ℝ) wHat ∧
      TauCeti.HasLipschitzGrad 1 f (∇ f) ∧
      TauCeti.HasLipschitzGrad 0 g (∇ g) ∧
      trimmedHinge 2 (g wHat - 1 / 2) = 1 / 2 ∧
      (0 < scaledSigmoid 2 (g wHat - 1 / 2) ∧ scaledSigmoid 2 (g wHat - 1 / 2) < 1) ∧
      switchingField (trimmedHinge 2) (1 / 2) f g wHat ≠ 0 ∧
      switchingField (scaledSigmoid 2) (1 / 2) f g wHat ≠ 0 := by
  intro e₀ f g wStar wHat
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by
    nlinarith [norm_nonneg e₀]
  have hf_fderiv : ∀ w : EuclideanSpace ℝ (Fin 2), HasFDerivAt f (innerSL ℝ w) w :=
    hasFDerivAt_half_norm_sq
  have hf_grad : ∀ w : EuclideanSpace ℝ (Fin 2), ∇ f w = w := fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hf_fderiv w)).gradient
  have hg_fderiv : ∀ w : EuclideanSpace ℝ (Fin 2), HasFDerivAt g (innerSL ℝ (-e₀)) w := by
    intro w
    have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 0 w :=
      hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) w
    have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, x⟫_ℝ) (innerSL ℝ e₀) w :=
      (innerSL ℝ e₀).hasFDerivAt
    convert hconst.sub hlin using 1
    ext v
    simp
  have hg_grad : ∀ w : EuclideanSpace ℝ (Fin 2), ∇ g w = -e₀ := fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hg_fderiv w)).gradient
  have hg_hat : g wHat = 1 / 4 := by
    dsimp only [g, wHat]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, he₀_sq]
    norm_num
  have hopt : IsConstrainedOpt f g wStar := by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · dsimp only [g, wStar]
      rw [real_inner_self_eq_norm_sq, he₀_sq, sub_self]
    · have hge : 1 ≤ ⟪e₀, w⟫_ℝ := by
        dsimp only [g] at hw
        linarith
      have hnorm : 1 ≤ ‖w‖ := by
        have hcs := real_inner_le_norm e₀ w
        rw [he₀_norm, one_mul] at hcs
        exact hge.trans hcs
      dsimp only [f, wStar]
      rw [he₀_sq, mul_one]
      nlinarith [sq_le_sq₀ zero_le_one (norm_nonneg w) |>.mpr hnorm]
  have heps : IsEpsSolution f g wStar (1 / 2 : ℝ) wHat := by
    refine ⟨?_, by rw [hg_hat]; norm_num⟩
    dsimp only [f, wStar, wHat]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, he₀_sq]
    norm_num
  have hfsmooth : TauCeti.HasLipschitzGrad 1 f (∇ f) := by
    refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
    · rw [hf_grad w]
      exact hf_fderiv w
    · rw [hf_grad x, hf_grad y, one_mul]
  have hgsmooth : TauCeti.HasLipschitzGrad 0 g (∇ g) := by
    refine ⟨le_rfl, fun w ↦ ?_, fun x y ↦ ?_⟩
    · rw [hg_grad w]
      exact hg_fderiv w
    · rw [hg_grad x, hg_grad y, sub_self, norm_zero, zero_mul]
  have htrim : trimmedHinge 2 (g wHat - 1 / 2) = 1 / 2 := by
    rw [hg_hat, trimmedHinge_eq_min_max]
    norm_num
  have hsig : 0 < scaledSigmoid 2 (g wHat - 1 / 2) ∧ scaledSigmoid 2 (g wHat - 1 / 2) < 1 :=
    ⟨scaledSigmoid_pos 2 _, scaledSigmoid_lt_one 2 _⟩
  have hne_trim : switchingField (trimmedHinge 2) (1 / 2) f g wHat ≠ 0 := by
    rw [switchingField_apply, htrim, hg_grad wHat, hf_grad wHat]
    dsimp only [wHat]
    rw [smul_neg, smul_smul, ← neg_smul, ← add_smul]
    intro hzero
    have hnorm := congrArg norm hzero
    rw [norm_smul, he₀_norm, norm_zero, mul_one] at hnorm
    norm_num at hnorm
  have hne_sig : switchingField (scaledSigmoid 2) (1 / 2) f g wHat ≠ 0 := by
    rw [switchingField_apply, hg_grad wHat, hf_grad wHat]
    dsimp only [wHat]
    rw [smul_neg, smul_smul, ← neg_smul, ← add_smul]
    intro hzero
    have hnorm := congrArg norm hzero
    rw [norm_smul, he₀_norm, norm_zero, mul_one, norm_eq_zero] at hnorm
    have hexp : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hsig_eq : scaledSigmoid 2 (g wHat - 1 / 2) = (1 + Real.exp (1 / 2))⁻¹ := by
      rw [hg_hat, scaledSigmoid_eq_inv_one_add_exp]
      ring_nf
    have hlt : scaledSigmoid 2 (g wHat - 1 / 2) < 3 / 7 := by
      rw [hsig_eq, inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith
    linarith
  exact ⟨hopt, heps, hfsmooth, hgsmooth, htrim, hsig, hne_trim, hne_sig⟩

end Witness

end Papers.arxiv_2505_09146

end
