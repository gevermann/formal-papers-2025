module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alankrita Bhatt, Or Ordentlich, Oron Sabag,
   "Optimal Online Bookmaking for Binary Games", arXiv:2501.06923v1,
   https://arxiv.org/abs/2501.06923v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2501_06923.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Sub-Optimal Blackwell-Inspired Online Bookmaking Strategy

Section 5 of Alankrita Bhatt, Or Ordentlich, and Oron Sabag, *Optimal Online Bookmaking for Binary
Games* (`arXiv:2501.06923`, `Bookmaking_TIT.tex` lines 833–1162): the Blackwell-inspired binary
bookmaking algorithm, partition of $[0, \infty)^2$, exact projection onto $\mathcal{S}(\Delta)$,
$O(T^{-1/4})$ rate bound, and source discrepancy witnesses.

## Main declarations

- **Geometry & norms**: `blackwellOne`, `blackwellLambda1`, `blackwellLambda1Perp`,
  `blackwellLambda2`, `blackwellLambda2Perp`, `blackwellLambda1Simplex`, `blackwellLambda2Simplex`,
  `linfNorm`, `linfNorm_le_norm`, `norm_sq_le_two_mul_linfNorm_sq`, `linfNorm_add_le`.
- **Regions & projection**: `blackwellS`, `blackwellA1`, `blackwellA2`, `blackwellA3`,
  `blackwellA1Minus`, `blackwellA1Plus`, `blackwellA2Minus`, `blackwellA2Plus`,
  `blackwell_regions_cover`, `blackwellProj`, `blackwellProj_mem_S`, `blackwellProj_variational`,
  `blackwellProj_dist_le`, `linfNorm_le_of_mem_blackwellS`.
- **Algorithm & rate bounds**: `blackwellRoundAction`, `blackwellRoundAction_weights_ge`,
  `blackwellRoundAction_min_pos`, `bookmakingRealVec`, `blackwellAvgVec`, `blackwellHouseStrategy`,
  `accumLoss_blackwellHouseStrategy_eq_ofReal`, `gameLoss_blackwellHouseStrategy_eq_ofReal`,
  `toReal_gameLoss_blackwellHouseStrategy`, `blackwell_loss_bound`, `blackwell_prefix_loss_bound`,
  `blackwellRateDelta`, `blackwell_rate_bound`.
- **Discrepancy witnesses**: `unnormalized_blackwellProj_counterexample`,
  `blackwellRateDelta_false_at_one`, `two_le_one_add_blackwellRateDelta`,
  `blackwell_regions_not_disjoint_of_two_le`.

## Source correspondence

In `Bookmaking_TIT.tex` (Section `\label{sec:Blackwell}`, lines 833–1162):
`\label{eq:lambda1}`–`\label{eq:lambda2}` (`blackwellLambda1`..`blackwellLambda2Perp`),
`\label{eq:BlackwellRegions}` (`blackwellS`..`blackwellA3`),
`\label{eq:phitdef}`–`\label{eq:BlackwellUpdateRule}` (`blackwellAvgVec`, `blackwellRoundAction`,
`blackwellHouseStrategy`), `\label{th:blackwell}` (`blackwell_loss_bound`,
`blackwell_prefix_loss_bound`, `blackwellRateDelta`, `blackwell_rate_bound`), and
`\label{eq:BlackwellRegionsRefinement}`–`\label{eq:projectionexplicit}`
(`blackwellA1Minus`..`blackwellA2Plus`, `blackwellProj`).

## Formalization notes

1. Lines 1008, 1010, 1029–1031, 1037–1038 treat $\lambda_i^\perp$ as unit vectors, omitting
   $\|\lambda_i^\perp\|^2 = 1 + (\Delta - 1)^2$ and thresholding at $-1$ instead of
   $-\|\lambda_i^\perp\|^2$ (`unnormalized_blackwellProj_counterexample` at $\Delta = 3/2$).
2. Lines 983–990 set $\Delta = 1 + \delta_T \in (1, 2)$, which holds iff $T > 32$ ($\delta_2$
   divides by zero, $1 + 2\delta_1 < 0$ by `blackwellRateDelta_false_at_one`, and
   $2 \le 1 + \delta_T$ for $3 \le T \le 32$ by `two_le_one_add_blackwellRateDelta`).
3. Line 1142 states $\Delta \in (1, 2]$, whereas $\mathcal{A}_1(\Delta)$ and $\mathcal{A}_2(\Delta)$
   overlap for all $\Delta \ge 2$ (`blackwell_regions_not_disjoint_of_two_le`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.«arxiv_2501_06923»

section BlackwellGeometry

/-- The all-ones target point $(1, 1)^\top$ in `EuclideanSpace ℝ (Fin 2)`. -/
def blackwellOne : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
lemma blackwellOne_def : blackwellOne = WithLp.toLp 2 ![(1 : ℝ), 1] := rfl
@[simp, grind =] lemma blackwellOne_apply (i : Fin 2) : blackwellOne i = 1 := by fin_cases i <;> rfl
/-- Upper-boundary normal vector $\lambda_1(\Delta) = (1 - 1/\Delta, 1/\Delta)^\top$. -/
def blackwellLambda1 (Δ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - 1 / Δ, 1 / Δ]
lemma blackwellLambda1_def (Δ : ℝ) : blackwellLambda1 Δ = WithLp.toLp 2 ![1 - 1 / Δ, 1 / Δ] := rfl
@[simp, grind =] lemma blackwellLambda1_zero (Δ : ℝ) : blackwellLambda1 Δ 0 = 1 - 1 / Δ := rfl
@[simp, grind =] lemma blackwellLambda1_one (Δ : ℝ) : blackwellLambda1 Δ 1 = 1 / Δ := rfl
/-- Upper-face orthogonal direction $\lambda_1^\perp(\Delta) = (1, 1 - \Delta)^\top$. -/
def blackwellLambda1Perp (Δ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 - Δ]
lemma blackwellLambda1Perp_def (Δ : ℝ) : blackwellLambda1Perp Δ = WithLp.toLp 2 ![1, 1 - Δ] := rfl
@[simp, grind =] lemma blackwellLambda1Perp_zero (Δ : ℝ) : blackwellLambda1Perp Δ 0 = 1 := rfl
@[simp, grind =] lemma blackwellLambda1Perp_one (Δ : ℝ) : blackwellLambda1Perp Δ 1 = 1 - Δ := rfl
/-- Lower-boundary normal vector $\lambda_2(\Delta) = (1/\Delta, 1 - 1/\Delta)^\top$. -/
def blackwellLambda2 (Δ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Δ, 1 - 1 / Δ]
lemma blackwellLambda2_def (Δ : ℝ) : blackwellLambda2 Δ = WithLp.toLp 2 ![1 / Δ, 1 - 1 / Δ] := rfl
@[simp, grind =] lemma blackwellLambda2_zero (Δ : ℝ) : blackwellLambda2 Δ 0 = 1 / Δ := rfl
@[simp, grind =] lemma blackwellLambda2_one (Δ : ℝ) : blackwellLambda2 Δ 1 = 1 - 1 / Δ := rfl
/-- Lower-face orthogonal direction $\lambda_2^\perp(\Delta) = (1 - \Delta, 1)^\top$. -/
def blackwellLambda2Perp (Δ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - Δ, 1]
lemma blackwellLambda2Perp_def (Δ : ℝ) : blackwellLambda2Perp Δ = WithLp.toLp 2 ![1 - Δ, 1] := rfl
@[simp, grind =] lemma blackwellLambda2Perp_zero (Δ : ℝ) : blackwellLambda2Perp Δ 0 = 1 - Δ := rfl
@[simp, grind =] lemma blackwellLambda2Perp_one (Δ : ℝ) : blackwellLambda2Perp Δ 1 = 1 := rfl
private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
lemma norm_sq_blackwellLambda1Perp (Δ : ℝ) : ‖blackwellLambda1Perp Δ‖ ^ 2 = 1 + (Δ - 1) ^ 2 := by
  rw [norm_sq_fin2, blackwellLambda1Perp_zero, blackwellLambda1Perp_one]; ring
lemma norm_sq_blackwellLambda2Perp (Δ : ℝ) : ‖blackwellLambda2Perp Δ‖ ^ 2 = 1 + (Δ - 1) ^ 2 := by
  rw [norm_sq_fin2, blackwellLambda2Perp_zero, blackwellLambda2Perp_one]; ring
lemma norm_sq_blackwellLambda1Perp_pos (Δ : ℝ) : 0 < ‖blackwellLambda1Perp Δ‖ ^ 2 := by
  rw [norm_sq_blackwellLambda1Perp]; positivity
lemma norm_sq_blackwellLambda2Perp_pos (Δ : ℝ) : 0 < ‖blackwellLambda2Perp Δ‖ ^ 2 := by
  rw [norm_sq_blackwellLambda2Perp]; positivity
/-- The distribution $\lambda_1(\Delta) \in \Delta_2$ when `1 < Δ`. -/
def blackwellLambda1Simplex (Δ : ℝ) (hΔ₁ : 1 < Δ) : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.duple 0 1 (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hΔ₁)).mpr hΔ₁.le))
    (div_nonneg zero_le_one (zero_lt_one.trans hΔ₁).le) (sub_add_cancel _ _)
lemma blackwellLambda1Simplex_def (Δ : ℝ) (hΔ₁ : 1 < Δ) : blackwellLambda1Simplex Δ hΔ₁ =
    Convexity.StdSimplex.duple 0 1 (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hΔ₁)).mpr
      hΔ₁.le)) (div_nonneg zero_le_one (zero_lt_one.trans hΔ₁).le) (sub_add_cancel _ _) := rfl
@[simp, grind =] lemma blackwellLambda1Simplex_weights_zero (Δ : ℝ) (hΔ₁ : 1 < Δ) :
    (blackwellLambda1Simplex Δ hΔ₁).weights 0 = 1 - 1 / Δ := by simp [blackwellLambda1Simplex_def]
@[simp, grind =] lemma blackwellLambda1Simplex_weights_one (Δ : ℝ) (hΔ₁ : 1 < Δ) :
    (blackwellLambda1Simplex Δ hΔ₁).weights 1 = 1 / Δ := by simp [blackwellLambda1Simplex_def]
/-- The distribution $\lambda_2(\Delta) \in \Delta_2$ when `1 < Δ`. -/
def blackwellLambda2Simplex (Δ : ℝ) (hΔ₁ : 1 < Δ) : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.duple 0 1 (div_nonneg zero_le_one (zero_lt_one.trans hΔ₁).le)
    (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hΔ₁)).mpr hΔ₁.le)) (add_sub_cancel _ _)
lemma blackwellLambda2Simplex_def (Δ : ℝ) (hΔ₁ : 1 < Δ) : blackwellLambda2Simplex Δ hΔ₁ =
    Convexity.StdSimplex.duple 0 1 (div_nonneg zero_le_one (zero_lt_one.trans hΔ₁).le)
      (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hΔ₁)).mpr hΔ₁.le))
      (add_sub_cancel _ _) := rfl
@[simp, grind =] lemma blackwellLambda2Simplex_weights_zero (Δ : ℝ) (hΔ₁ : 1 < Δ) :
    (blackwellLambda2Simplex Δ hΔ₁).weights 0 = 1 / Δ := by simp [blackwellLambda2Simplex_def]
@[simp, grind =] lemma blackwellLambda2Simplex_weights_one (Δ : ℝ) (hΔ₁ : 1 < Δ) :
    (blackwellLambda2Simplex Δ hΔ₁).weights 1 = 1 - 1 / Δ := by simp [blackwellLambda2Simplex_def]
/-- The $\ell_\infty$ norm $\|x\|_\infty = \max(|x_0|, |x_1|)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def linfNorm (x : EuclideanSpace ℝ (Fin 2)) : ℝ := max |x 0| |x 1|
lemma linfNorm_def (x : EuclideanSpace ℝ (Fin 2)) : linfNorm x = max |x 0| |x 1| := rfl
lemma linfNorm_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ linfNorm x :=
  le_max_of_le_left (abs_nonneg (x 0))
lemma linfNorm_le_iff (x : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    linfNorm x ≤ c ↔ |x 0| ≤ c ∧ |x 1| ≤ c := by rw [linfNorm_def, max_le_iff]
@[simp] lemma linfNorm_neg (x : EuclideanSpace ℝ (Fin 2)) : linfNorm (-x) = linfNorm x := by
  simp [linfNorm_def]
/-- The $\ell_\infty$ norm is bounded above by the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
lemma linfNorm_le_norm (x : EuclideanSpace ℝ (Fin 2)) : linfNorm x ≤ ‖x‖ := by
  rw [linfNorm_le_iff]; refine ⟨?_, ?_⟩ <;> refine le_of_pow_le_pow_left₀ two_ne_zero
      (norm_nonneg x) ?_ <;> rw [norm_sq_fin2, sq_abs]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)
/-- In dimension $2$, the squared Euclidean norm is at most twice the squared $\ell_\infty$ norm. -/
lemma norm_sq_le_two_mul_linfNorm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 ≤ 2 * (linfNorm x) ^ 2 := by
  have hsq : ∀ i : Fin 2, x i ^ 2 ≤ (linfNorm x) ^ 2 := fun i ↦ by
    rw [← sq_abs (x i)]; refine sq_le_sq' (by linarith [linfNorm_nonneg x, abs_nonneg (x i)]) ?_
    fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  rw [norm_sq_fin2]; linarith [hsq 0, hsq 1]
/-- Triangle inequality for `linfNorm` on `EuclideanSpace ℝ (Fin 2)`. -/
lemma linfNorm_add_le (x y : EuclideanSpace ℝ (Fin 2)) :
    linfNorm (x + y) ≤ linfNorm x + linfNorm y := by
  rw [linfNorm_le_iff]
  exact ⟨(abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)),
    (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))⟩
/-- Target wedge $\mathcal{S}(\Delta) \subseteq [0, \infty)^2$. -/
def blackwellS (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧
  ⟪x - blackwellOne, blackwellLambda1 Δ⟫_ℝ ≤ 0 ∧ ⟪x - blackwellOne, blackwellLambda2 Δ⟫_ℝ ≤ 0}
/-- Upper boundary region $\mathcal{A}_1(\Delta) \subseteq [0, \infty)^2$. -/
def blackwellA1 (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧
  0 < ⟪x - blackwellOne, blackwellLambda1 Δ⟫_ℝ ∧ ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ ≤ 0}
/-- Lower boundary region $\mathcal{A}_2(\Delta) \subseteq [0, \infty)^2$. -/
def blackwellA2 (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧
  0 < ⟪x - blackwellOne, blackwellLambda2 Δ⟫_ℝ ∧ ⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ ≤ 0}
/-- Corner cone $\mathcal{A}_3(\Delta) \subseteq [0, \infty)^2$ projecting to $(1, 1)^\top$. -/
def blackwellA3 (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧
  0 < ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ ∧
  0 < ⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ}
/-- Outer sub-region $\mathcal{A}_1^-(\Delta)$ projecting to $(0, \Delta)^\top$. -/
def blackwellA1Minus (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ blackwellA1 Δ | ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ < -‖blackwellLambda1Perp Δ‖ ^ 2}
/-- Inner sub-region $\mathcal{A}_1^+(\Delta)$ projecting orthogonally onto the upper face. -/
def blackwellA1Plus (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ blackwellA1 Δ | -‖blackwellLambda1Perp Δ‖ ^ 2 ≤ ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ}
/-- Outer sub-region $\mathcal{A}_2^-(\Delta)$ projecting to $(\Delta, 0)^\top$. -/
def blackwellA2Minus (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ blackwellA2 Δ | ⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ < -‖blackwellLambda2Perp Δ‖ ^ 2}
/-- Inner sub-region $\mathcal{A}_2^+(\Delta)$ projecting orthogonally onto the lower face. -/
def blackwellA2Plus (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ blackwellA2 Δ | -‖blackwellLambda2Perp Δ‖ ^ 2 ≤ ⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ}
@[simp, grind =] lemma mem_blackwellS_iff {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ blackwellS Δ ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ ⟪x - blackwellOne, blackwellLambda1 Δ⟫_ℝ ≤ 0 ∧
      ⟪x - blackwellOne, blackwellLambda2 Δ⟫_ℝ ≤ 0 := Iff.rfl
@[simp, grind =] lemma mem_blackwellA1_iff {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ blackwellA1 Δ ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 < ⟪x - blackwellOne, blackwellLambda1 Δ⟫_ℝ ∧
      ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ ≤ 0 := Iff.rfl
@[simp, grind =] lemma mem_blackwellA2_iff {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ blackwellA2 Δ ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 < ⟪x - blackwellOne, blackwellLambda2 Δ⟫_ℝ ∧
      ⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ ≤ 0 := Iff.rfl
@[simp, grind =] lemma mem_blackwellA3_iff {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ blackwellA3 Δ ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 < ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ ∧
      0 < ⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ := Iff.rfl
@[simp, grind =] lemma mem_blackwellA1Minus_iff {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ blackwellA1Minus Δ ↔ x ∈ blackwellA1 Δ ∧
      ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ < -‖blackwellLambda1Perp Δ‖ ^ 2 := Iff.rfl
@[simp, grind =] lemma mem_blackwellA1Plus_iff {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ blackwellA1Plus Δ ↔ x ∈ blackwellA1 Δ ∧
      -‖blackwellLambda1Perp Δ‖ ^ 2 ≤ ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ := Iff.rfl
@[simp, grind =] lemma mem_blackwellA2Minus_iff {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ blackwellA2Minus Δ ↔ x ∈ blackwellA2 Δ ∧
      ⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ < -‖blackwellLambda2Perp Δ‖ ^ 2 := Iff.rfl
@[simp, grind =] lemma mem_blackwellA2Plus_iff {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ blackwellA2Plus Δ ↔ x ∈ blackwellA2 Δ ∧
      -‖blackwellLambda2Perp Δ‖ ^ 2 ≤ ⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ := Iff.rfl
lemma blackwellA1Plus_eq_diff (Δ : ℝ) : blackwellA1Plus Δ = blackwellA1 Δ \ blackwellA1Minus Δ := by
  ext x; simp only [mem_blackwellA1Plus_iff, Set.mem_sdiff, mem_blackwellA1Minus_iff, not_and,
    not_lt]; exact ⟨fun h ↦ ⟨h.1, fun _ ↦ h.2⟩, fun h ↦ ⟨h.1, h.2 h.1⟩⟩
lemma blackwellA2Plus_eq_diff (Δ : ℝ) : blackwellA2Plus Δ = blackwellA2 Δ \ blackwellA2Minus Δ := by
  ext x; simp only [mem_blackwellA2Plus_iff, Set.mem_sdiff, mem_blackwellA2Minus_iff, not_and,
    not_lt]; exact ⟨fun h ↦ ⟨h.1, fun _ ↦ h.2⟩, fun h ↦ ⟨h.1, h.2 h.1⟩⟩
private lemma inner_lambda1_eq (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x - blackwellOne, blackwellLambda1 Δ⟫_ℝ =
      (1 - 1 / Δ) * (x 0 - 1) + (1 / Δ) * (x 1 - 1) := by rw [inner_fin2]; simp; ring
private lemma inner_lambda2_eq (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x - blackwellOne, blackwellLambda2 Δ⟫_ℝ =
      (1 / Δ) * (x 0 - 1) + (1 - 1 / Δ) * (x 1 - 1) := by rw [inner_fin2]; simp; ring
private lemma inner_lambda1Perp_eq (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ = (x 0 - 1) + (1 - Δ) * (x 1 - 1) := by
  rw [inner_fin2]; simp; ring
private lemma inner_lambda2Perp_eq (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ = (1 - Δ) * (x 0 - 1) + (x 1 - 1) := by
  rw [inner_fin2]; simp; ring
lemma blackwellS_disjoint_A1 (Δ : ℝ) : Disjoint (blackwellS Δ) (blackwellA1 Δ) :=
  Set.disjoint_left.mpr fun _ hs ha ↦ not_lt_of_ge hs.2.2.1 ha.2.2.1
lemma blackwellS_disjoint_A2 (Δ : ℝ) : Disjoint (blackwellS Δ) (blackwellA2 Δ) :=
  Set.disjoint_left.mpr fun _ hs ha ↦ not_lt_of_ge hs.2.2.2 ha.2.2.1
lemma blackwellA1_disjoint_A3 (Δ : ℝ) : Disjoint (blackwellA1 Δ) (blackwellA3 Δ) :=
  Set.disjoint_left.mpr fun _ ha1 ha3 ↦ not_lt_of_ge ha1.2.2.2 ha3.2.2.1
lemma blackwellA2_disjoint_A3 (Δ : ℝ) : Disjoint (blackwellA2 Δ) (blackwellA3 Δ) :=
  Set.disjoint_left.mpr fun _ ha2 ha3 ↦ not_lt_of_ge ha2.2.2.2 ha3.2.2.2
lemma blackwellS_disjoint_A3 {Δ : ℝ} (hΔ₂ : Δ < 2) : Disjoint (blackwellS Δ) (blackwellA3 Δ) := by
  refine Set.disjoint_left.mpr fun x hs ha3 ↦ ?_
  have h1 := add_le_add hs.2.2.1 hs.2.2.2; rw [inner_lambda1_eq, inner_lambda2_eq] at h1
  have h2 := add_lt_add ha3.2.2.1 ha3.2.2.2; rw [inner_lambda1Perp_eq, inner_lambda2Perp_eq] at h2
  nlinarith [sub_pos.mpr hΔ₂]
lemma blackwellA1_disjoint_A2 {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2) :
    Disjoint (blackwellA1 Δ) (blackwellA2 Δ) := by
  refine Set.disjoint_left.mpr fun x ha1 ha2 ↦ ?_
  have hΔ0 : Δ ≠ 0 := (zero_lt_one.trans hΔ₁).ne'; have hα0 := sub_pos.mpr hΔ₁
  have hl1 : 0 < (Δ - 1) * (x 0 - 1) + (x 1 - 1) := by
    have h := mul_pos (zero_lt_one.trans hΔ₁) ha1.2.2.1; rw [inner_lambda1_eq] at h
    convert h using 1; field_simp
  have hp1 : x 0 - 1 ≤ (Δ - 1) * (x 1 - 1) := by linarith [inner_lambda1Perp_eq Δ x ▸ ha1.2.2.2]
  have hp2 : x 1 - 1 ≤ (Δ - 1) * (x 0 - 1) := by linarith [inner_lambda2Perp_eq Δ x ▸ ha2.2.2.2]
  have h1α : 0 < 1 - (Δ - 1) ^ 2 := by nlinarith [sub_pos.mpr hΔ₂]
  have hx0 := nonpos_of_mul_nonpos_right (by nlinarith : (1 - (Δ - 1) ^ 2) * (x 0 - 1) ≤ 0) h1α
  have hx1 := nonpos_of_mul_nonpos_right (by nlinarith : (1 - (Δ - 1) ^ 2) * (x 1 - 1) ≤ 0) h1α
  nlinarith
/-- For $1 < \Delta < 2$, $\mathcal{S}, \mathcal{A}_1, \mathcal{A}_2, \mathcal{A}_3$ cover
$[0, \infty)^2$. -/
theorem blackwell_regions_cover {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (x : EuclideanSpace ℝ (Fin 2)) (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    x ∈ blackwellS Δ ∨ x ∈ blackwellA1 Δ ∨ x ∈ blackwellA2 Δ ∨ x ∈ blackwellA3 Δ := by
  have hΔpos := zero_lt_one.trans hΔ₁; have hΔ0 : Δ ≠ 0 := hΔpos.ne'
  have hα0 := sub_pos.mpr hΔ₁; have h1α : 0 < 1 - (Δ - 1) ^ 2 := by nlinarith [sub_pos.mpr hΔ₂]
  have h1 : ⟪x - blackwellOne, blackwellLambda1 Δ⟫_ℝ =
      ((Δ - 1) * (x 0 - 1) + (x 1 - 1)) / Δ := by rw [inner_lambda1_eq]; field_simp
  have h2 : ⟪x - blackwellOne, blackwellLambda2 Δ⟫_ℝ =
      ((x 0 - 1) + (Δ - 1) * (x 1 - 1)) / Δ := by rw [inner_lambda2_eq]; field_simp
  by_cases hs1 : ⟪x - blackwellOne, blackwellLambda1 Δ⟫_ℝ ≤ 0
  · by_cases hs2 : ⟪x - blackwellOne, blackwellLambda2 Δ⟫_ℝ ≤ 0
    · exact Or.inl ⟨hx0, hx1, hs1, hs2⟩
    · refine Or.inr (Or.inr (Or.inl ⟨hx0, hx1, lt_of_not_ge hs2, ?_⟩))
      rw [h1] at hs1; rw [h2] at hs2; rw [inner_lambda2Perp_eq]
      have hn1 : (Δ - 1) * (x 0 - 1) + (x 1 - 1) ≤ 0 :=
        by_contra fun h ↦ hs1.not_gt (div_pos (not_le.mp h) hΔpos)
      have hn2 : 0 < (x 0 - 1) + (Δ - 1) * (x 1 - 1) :=
        by_contra fun h ↦ hs2 (div_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hΔpos.le)
      have hx0_gt := pos_of_mul_pos_right (by nlinarith : 0 < (1 - (Δ - 1) ^ 2) * (x 0 - 1)) h1α.le
      nlinarith
  · have hs1' := lt_of_not_ge hs1
    by_cases hle1 : ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ ≤ 0
    · exact Or.inr (Or.inl ⟨hx0, hx1, hs1', hle1⟩)
    · have hgt1 := lt_of_not_ge hle1
      by_cases hle2 : ⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ ≤ 0
      · refine Or.inr (Or.inr (Or.inl ⟨hx0, hx1, ?_, hle2⟩))
        rw [h1] at hs1'; rw [inner_lambda1Perp_eq] at hgt1; rw [h2]
        have hn1 : 0 < (Δ - 1) * (x 0 - 1) + (x 1 - 1) :=
          by_contra fun h ↦ hs1'.not_ge (div_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hΔpos.le)
        have hx0_gt := pos_of_mul_pos_right
          (by nlinarith : 0 < (1 + (Δ - 1) ^ 2) * (x 0 - 1)) (by positivity)
        exact div_pos (by rw [show (x 0 - 1) + (Δ - 1) * (x 1 - 1) = (Δ - 1) * ((Δ - 1) *
          (x 0 - 1) + (x 1 - 1)) + (1 - (Δ - 1) ^ 2) * (x 0 - 1) by ring]; nlinarith) hΔpos
      · exact Or.inr (Or.inr (Or.inr ⟨hx0, hx1, hgt1, lt_of_not_ge hle2⟩))
/-- Orthogonal projection $\pi_{\mathcal{S}(\Delta)}(x)$ onto $\mathcal{S}(\Delta)$ with
normalized projection denominators $\|\lambda_1^\perp\|^2$ and $\|\lambda_2^\perp\|^2$. -/
def blackwellProj (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := by
  classical
  exact if x ∈ blackwellA1Minus Δ then WithLp.toLp 2 ![0, Δ]
    else if x ∈ blackwellA1Plus Δ then blackwellOne +
      (⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ / ‖blackwellLambda1Perp Δ‖ ^ 2) •
        blackwellLambda1Perp Δ
    else if x ∈ blackwellA2Plus Δ then blackwellOne +
      (⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ / ‖blackwellLambda2Perp Δ‖ ^ 2) •
        blackwellLambda2Perp Δ
    else if x ∈ blackwellA2Minus Δ then WithLp.toLp 2 ![Δ, 0]
    else if x ∈ blackwellA3 Δ then blackwellOne
    else x
private lemma not_mem_A1_parts {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (h : x ∉ blackwellA1 Δ) :
    x ∉ blackwellA1Minus Δ ∧ x ∉ blackwellA1Plus Δ := ⟨fun a ↦ h a.1, fun a ↦ h a.1⟩
private lemma not_mem_A2_parts {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (h : x ∉ blackwellA2 Δ) :
    x ∉ blackwellA2Minus Δ ∧ x ∉ blackwellA2Plus Δ := ⟨fun a ↦ h a.1, fun a ↦ h a.1⟩
lemma blackwellProj_of_mem_A1Minus {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ blackwellA1Minus Δ) : blackwellProj Δ x = WithLp.toLp 2 ![0, Δ] := by
  rw [blackwellProj]; split_ifs; rfl
lemma blackwellProj_of_mem_A1Plus {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ blackwellA1Plus Δ) : blackwellProj Δ x = blackwellOne +
      (⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ / ‖blackwellLambda1Perp Δ‖ ^ 2) •
        blackwellLambda1Perp Δ := by
  have h1m : x ∉ blackwellA1Minus Δ := fun h ↦ not_lt_of_ge hx.2 h.2
  rw [blackwellProj]; split_ifs; rfl
lemma blackwellProj_of_mem_A2Plus {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ blackwellA2Plus Δ) : blackwellProj Δ x =
      blackwellOne + (⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ /
        ‖blackwellLambda2Perp Δ‖ ^ 2) • blackwellLambda2Perp Δ := by
  have ⟨h1m, h1p⟩ := not_mem_A1_parts ((blackwellA1_disjoint_A2 hΔ₁ hΔ₂).symm.notMem_of_mem_left
    hx.1); rw [blackwellProj]; split_ifs; rfl
lemma blackwellProj_of_mem_A2Minus {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ blackwellA2Minus Δ) :
    blackwellProj Δ x = WithLp.toLp 2 ![Δ, 0] := by
  have ⟨h1m, h1p⟩ := not_mem_A1_parts ((blackwellA1_disjoint_A2 hΔ₁ hΔ₂).symm.notMem_of_mem_left
    hx.1); have h2p : x ∉ blackwellA2Plus Δ := fun h ↦ not_lt_of_ge h.2 hx.2
  rw [blackwellProj]; split_ifs; rfl
lemma blackwellProj_of_mem_A3 {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ blackwellA3 Δ) : blackwellProj Δ x = blackwellOne := by
  have ⟨h1m, h1p⟩ := not_mem_A1_parts ((blackwellA1_disjoint_A3 Δ).symm.notMem_of_mem_left hx)
  have ⟨h2m, h2p⟩ := not_mem_A2_parts ((blackwellA2_disjoint_A3 Δ).symm.notMem_of_mem_left hx)
  rw [blackwellProj]; split_ifs; rfl
lemma blackwellProj_of_mem_S {Δ : ℝ} (hΔ₂ : Δ < 2) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ blackwellS Δ) : blackwellProj Δ x = x := by
  have ⟨h1m, h1p⟩ := not_mem_A1_parts ((blackwellS_disjoint_A1 Δ).notMem_of_mem_left hx)
  have ⟨h2m, h2p⟩ := not_mem_A2_parts ((blackwellS_disjoint_A2 Δ).notMem_of_mem_left hx)
  have h3 : x ∉ blackwellA3 Δ := (blackwellS_disjoint_A3 hΔ₂).notMem_of_mem_left hx
  rw [blackwellProj]; split_ifs; rfl
private def blackwellSwap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, x 0]
@[simp] private lemma blackwellSwap_zero (x : EuclideanSpace ℝ (Fin 2)) :
    blackwellSwap x 0 = x 1 := rfl
@[simp] private lemma blackwellSwap_one (x : EuclideanSpace ℝ (Fin 2)) :
    blackwellSwap x 1 = x 0 := rfl
private lemma blackwellSwap_swap (x : EuclideanSpace ℝ (Fin 2)) :
    blackwellSwap (blackwellSwap x) = x := by ext i; fin_cases i <;> rfl
private lemma inner_blackwellSwap (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪blackwellSwap x, blackwellSwap y⟫_ℝ = ⟪x, y⟫_ℝ := by rw [inner_fin2, inner_fin2]; simp; ring
private lemma blackwellSwap_mem_S_iff {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    blackwellSwap x ∈ blackwellS Δ ↔ x ∈ blackwellS Δ := by
  simp only [mem_blackwellS_iff, blackwellSwap_zero, blackwellSwap_one, inner_lambda1_eq,
    inner_lambda2_eq]
  constructor <;> rintro ⟨h0, h1, ha, hb⟩ <;> exact ⟨h1, h0, by linarith, by linarith⟩
private lemma blackwellSwap_mem_A1_iff {Δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    blackwellSwap x ∈ blackwellA1 Δ ↔ x ∈ blackwellA2 Δ := by
  simp only [mem_blackwellA1_iff, mem_blackwellA2_iff, blackwellSwap_zero, blackwellSwap_one,
    inner_lambda1_eq, inner_lambda2_eq, inner_lambda1Perp_eq, inner_lambda2Perp_eq]
  constructor <;> rintro ⟨h0, h1, ha, hb⟩ <;> exact ⟨h1, h0, by linarith, by linarith⟩
private lemma blackwellProj_swap_of_mem_A2 {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ blackwellA2 Δ) :
    blackwellProj Δ x = blackwellSwap (blackwellProj Δ (blackwellSwap x)) := by
  have hx' := blackwellSwap_mem_A1_iff.mpr hx
  have heq : ⟪blackwellSwap x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ =
      ⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ := by
    rw [inner_lambda1Perp_eq, inner_lambda2Perp_eq]; simp; ring
  have hnsq : ‖blackwellLambda1Perp Δ‖ ^ 2 = ‖blackwellLambda2Perp Δ‖ ^ 2 := by
    rw [norm_sq_blackwellLambda1Perp, norm_sq_blackwellLambda2Perp]
  by_cases hm : ⟪x - blackwellOne, blackwellLambda2Perp Δ⟫_ℝ < -‖blackwellLambda2Perp Δ‖ ^ 2
  · rw [blackwellProj_of_mem_A2Minus hΔ₁ hΔ₂ ⟨hx, hm⟩,
      blackwellProj_of_mem_A1Minus ⟨hx', by rw [heq, hnsq]; exact hm⟩]; ext i; fin_cases i <;> rfl
  · rw [blackwellProj_of_mem_A2Plus hΔ₁ hΔ₂ ⟨hx, le_of_not_gt hm⟩,
      blackwellProj_of_mem_A1Plus ⟨hx', by rw [heq, hnsq]; exact le_of_not_gt hm⟩, heq, hnsq]
    ext i; fin_cases i <;> simp

private lemma blackwellProj_mem_S_of_mem_A1 {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (ha1 : x ∈ blackwellA1 Δ) :
    blackwellProj Δ x ∈ blackwellS Δ := by
  have hΔ0 : Δ ≠ 0 := (zero_lt_one.trans hΔ₁).ne'
  by_cases hm : ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ < -‖blackwellLambda1Perp Δ‖ ^ 2
  · rw [blackwellProj_of_mem_A1Minus ⟨ha1, hm⟩, mem_blackwellS_iff]
    refine ⟨le_rfl, (zero_lt_one.trans hΔ₁).le, ?_, ?_⟩
    · rw [inner_lambda1_eq]; simp; field_simp; ring_nf; rfl
    · rw [inner_lambda2_eq]; simp; field_simp; nlinarith [sub_pos.mpr hΔ₂]
  · have hp : x ∈ blackwellA1Plus Δ := ⟨ha1, le_of_not_gt hm⟩
    rw [blackwellProj_of_mem_A1Plus hp, mem_blackwellS_iff]
    set t := ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ / ‖blackwellLambda1Perp Δ‖ ^ 2
    have ht_ge : -1 ≤ t :=
      (le_div_iff₀ (norm_sq_blackwellLambda1Perp_pos Δ)).mpr (by linarith [hp.2])
    have ht_le : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha1.2.2.2
      (norm_sq_blackwellLambda1Perp_pos Δ).le
    have hlam2 : 1 / Δ * t + (1 - 1 / Δ) * (t * (1 - Δ)) = t * (2 - Δ) := by field_simp; ring
    refine ⟨by simp; linarith, by simp; nlinarith [sub_pos.mpr hΔ₁], ?_, ?_⟩
    · rw [inner_lambda1_eq]; simp; field_simp; ring_nf; rfl
    · rw [inner_lambda2_eq]; simp only [Fin.isValue, one_div, PiLp.add_apply, blackwellOne_apply,
        PiLp.smul_apply, blackwellLambda1Perp_zero, smul_eq_mul, mul_one, add_sub_cancel_left,
        blackwellLambda1Perp_one]
      rw [← one_div, hlam2]; nlinarith [sub_pos.mpr hΔ₂]
/-- For $1 < \Delta < 2$ and $x \in [0, \infty)^2$, `blackwellProj Δ x` lies in
$\mathcal{S}(\Delta)$. -/
theorem blackwellProj_mem_S {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    blackwellProj Δ x ∈ blackwellS Δ := by
  rcases blackwell_regions_cover hΔ₁ hΔ₂ x hx0 hx1 with hs | ha1 | ha2 | ha3
  · rwa [blackwellProj_of_mem_S hΔ₂ hs]
  · exact blackwellProj_mem_S_of_mem_A1 hΔ₁ hΔ₂ ha1
  · rw [blackwellProj_swap_of_mem_A2 hΔ₁ hΔ₂ ha2, blackwellSwap_mem_S_iff]
    exact blackwellProj_mem_S_of_mem_A1 hΔ₁ hΔ₂ (blackwellSwap_mem_A1_iff.mpr ha2)
  · rw [blackwellProj_of_mem_A3 ha3, mem_blackwellS_iff]; simp
private lemma blackwellProj_variational_of_mem_A1 {Δ : ℝ} (hΔ₁ : 1 < Δ)
    {x s : EuclideanSpace ℝ (Fin 2)} (ha1 : x ∈ blackwellA1 Δ) (hs : s ∈ blackwellS Δ) :
    ⟪x - blackwellProj Δ x, s - blackwellProj Δ x⟫_ℝ ≤ 0 := by
  have hΔ0 : Δ ≠ 0 := (zero_lt_one.trans hΔ₁).ne'
  by_cases hm : ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ < -‖blackwellLambda1Perp Δ‖ ^ 2
  · rw [blackwellProj_of_mem_A1Minus ⟨ha1, hm⟩]
    have hid : ⟪x - WithLp.toLp 2 ![0, Δ], s - WithLp.toLp 2 ![0, Δ]⟫_ℝ =
        Δ * (x 1 - Δ) * ⟪s - blackwellOne, blackwellLambda1 Δ⟫_ℝ +
          (⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ + ‖blackwellLambda1Perp Δ‖ ^ 2) * s 0 := by
      rw [inner_fin2, inner_lambda1_eq, inner_lambda1Perp_eq, norm_sq_blackwellLambda1Perp]
      simp; field_simp; ring
    have hlin : (Δ - 1) * (x 1 - Δ) = x 0 - (⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ +
        ‖blackwellLambda1Perp Δ‖ ^ 2) := by
      rw [inner_lambda1Perp_eq, norm_sq_blackwellLambda1Perp]; ring
    have hx1_pos := pos_of_mul_pos_right (by linarith [ha1.1] : 0 < (Δ - 1) * (x 1 - Δ))
      (sub_pos.mpr hΔ₁).le
    rw [hid]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (zero_lt_one.trans hΔ₁).le hx1_pos.le) hs.2.2.1)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1)
  · rw [blackwellProj_of_mem_A1Plus ⟨ha1, le_of_not_gt hm⟩]
    set t := ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ / ‖blackwellLambda1Perp Δ‖ ^ 2
    have hid : ⟪x - (blackwellOne + t • blackwellLambda1Perp Δ), s - (blackwellOne + t •
          blackwellLambda1Perp Δ)⟫_ℝ = (Δ ^ 2 / (1 + (Δ - 1) ^ 2)) *
          ⟪x - blackwellOne, blackwellLambda1 Δ⟫_ℝ * ⟪s - blackwellOne, blackwellLambda1 Δ⟫_ℝ := by
      rw [inner_fin2, inner_lambda1_eq, inner_lambda1_eq, show t =
        ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ / ‖blackwellLambda1Perp Δ‖ ^ 2 from rfl,
        inner_lambda1Perp_eq, norm_sq_blackwellLambda1Perp]
      have hden : 1 + (Δ - 1) ^ 2 ≠ 0 := by positivity
      simp; field_simp; ring
    rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity) ha1.2.2.1.le) hs.2.2.1
/-- Variational inequality characterizing `blackwellProj Δ x` as the Euclidean projection onto
$\mathcal{S}(\Delta)$ for $1 < \Delta < 2$ and $x \in [0, \infty)^2$. -/
theorem blackwellProj_variational {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    {s : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ blackwellS Δ) :
    ⟪x - blackwellProj Δ x, s - blackwellProj Δ x⟫_ℝ ≤ 0 := by
  have hΔ0 : Δ ≠ 0 := (zero_lt_one.trans hΔ₁).ne'
  rcases blackwell_regions_cover hΔ₁ hΔ₂ x hx0 hx1 with hS | ha1 | ha2 | ha3
  · rw [blackwellProj_of_mem_S hΔ₂ hS]; simp
  · exact blackwellProj_variational_of_mem_A1 hΔ₁ ha1 hs
  · rw [blackwellProj_swap_of_mem_A2 hΔ₁ hΔ₂ ha2, ← inner_blackwellSwap]
    have hsw : ∀ z : EuclideanSpace ℝ (Fin 2), blackwellSwap (z - blackwellSwap (blackwellProj Δ
        (blackwellSwap x))) = blackwellSwap z - blackwellProj Δ (blackwellSwap x) :=
      fun z ↦ by ext i; fin_cases i <;> simp
    rw [hsw x, hsw s]; exact blackwellProj_variational_of_mem_A1 hΔ₁
      (blackwellSwap_mem_A1_iff.mpr ha2) (blackwellSwap_mem_S_iff.mpr hs)
  · rw [blackwellProj_of_mem_A3 ha3]
    have hid : (2 - Δ) * ⟪x - blackwellOne, s - blackwellOne⟫_ℝ = ⟪x - blackwellOne,
        blackwellLambda2Perp Δ⟫_ℝ * ⟪s - blackwellOne, blackwellLambda1 Δ⟫_ℝ + ⟪x - blackwellOne,
        blackwellLambda1Perp Δ⟫_ℝ * ⟪s - blackwellOne, blackwellLambda2 Δ⟫_ℝ := by
      rw [inner_fin2, inner_lambda1_eq, inner_lambda2_eq, inner_lambda1Perp_eq,
        inner_lambda2Perp_eq]; simp; field_simp; ring
    exact nonpos_of_mul_nonpos_right
      (by rw [hid]; nlinarith [ha3.2.2.1, ha3.2.2.2, hs.2.2.1, hs.2.2.2]) (sub_pos.mpr hΔ₂)
/-- `blackwellProj Δ x` minimizes Euclidean distance to $\mathcal{S}(\Delta)$ among all
$s \in \mathcal{S}(\Delta)$. -/
theorem blackwellProj_dist_le {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    {s : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ blackwellS Δ) : ‖x - blackwellProj Δ x‖ ≤ ‖x - s‖ := by
  have hvar := blackwellProj_variational hΔ₁ hΔ₂ hx0 hx1 hs
  have hsq : ‖x - blackwellProj Δ x‖ ^ 2 ≤ ‖x - s‖ ^ 2 := by
    rw [show x - s = (x - blackwellProj Δ x) + (blackwellProj Δ x - s) by abel, norm_add_sq_real]
    have hneg : 0 ≤ ⟪x - blackwellProj Δ x, blackwellProj Δ x - s⟫_ℝ := by
      rw [show blackwellProj Δ x - s = -(s - blackwellProj Δ x) by abel, inner_neg_right]; linarith
    linarith [sq_nonneg ‖blackwellProj Δ x - s‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg (x - s)) hsq
/-- Every point $x \in \mathcal{S}(\Delta)$ satisfies $\|x\|_\infty \le \Delta$ when `1 < Δ`. -/
theorem linfNorm_le_of_mem_blackwellS {Δ : ℝ} (hΔ₁ : 1 < Δ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ blackwellS Δ) : linfNorm x ≤ Δ := by
  have hΔpos := zero_lt_one.trans hΔ₁; have hΔ0 : Δ ≠ 0 := hΔpos.ne'
  have h1 : (Δ - 1) * x 0 + x 1 ≤ Δ := by
    have h := mul_nonpos_of_nonneg_of_nonpos hΔpos.le hx.2.2.1; rw [inner_lambda1_eq] at h
    linarith [show Δ * ((1 - 1 / Δ) * (x 0 - 1) + 1 / Δ * (x 1 - 1)) =
      (Δ - 1) * x 0 + x 1 - Δ by field_simp; ring]
  have h2 : x 0 + (Δ - 1) * x 1 ≤ Δ := by
    have h := mul_nonpos_of_nonneg_of_nonpos hΔpos.le hx.2.2.2; rw [inner_lambda2_eq] at h
    linarith [show Δ * (1 / Δ * (x 0 - 1) + (1 - 1 / Δ) * (x 1 - 1)) =
      x 0 + (Δ - 1) * x 1 - Δ by field_simp; ring]
  rw [linfNorm_le_iff]
  exact ⟨(abs_of_nonneg hx.1).trans_le (by nlinarith [hx.2.1, sub_pos.mpr hΔ₁]),
    (abs_of_nonneg hx.2.1).trans_le (by nlinarith [hx.1, sub_pos.mpr hΔ₁])⟩
end BlackwellGeometry

section BlackwellStrategyAndTheorem

/-- For $1 < \Delta < 2$, every point in $\mathcal{A}_3(\Delta)$ has both coordinates $> 1$. -/
lemma blackwellA3_coords_gt_one {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ blackwellA3 Δ) : 1 < x 0 ∧ 1 < x 1 := by
  have hα0 := sub_pos.mpr hΔ₁; have hα1 : Δ - 1 < 1 := by linarith
  have hp1 : 0 < (x 0 - 1) - (Δ - 1) * (x 1 - 1) := by
    linarith [inner_lambda1Perp_eq Δ x ▸ hx.2.2.1]
  have hp2 : 0 < (x 1 - 1) - (Δ - 1) * (x 0 - 1) := by
    linarith [inner_lambda2Perp_eq Δ x ▸ hx.2.2.2]
  have h1α : 0 < 1 - (Δ - 1) ^ 2 := by nlinarith
  have hu := pos_of_mul_pos_right (by nlinarith : 0 < (1 - (Δ - 1) ^ 2) * (x 0 - 1)) h1α.le
  have hv := pos_of_mul_pos_right (by nlinarith : 0 < (1 - (Δ - 1) ^ 2) * (x 1 - 1)) h1α.le
  exact ⟨by linarith, by linarith⟩
/-- One-step house distribution chosen by the Blackwell-inspired update rule at average loss `x`. -/
def blackwellRoundAction (Δ : ℝ) (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (x : EuclideanSpace ℝ (Fin 2)) : Convexity.StdSimplex ℝ (Fin 2) := by
  classical
  exact if x ∈ blackwellA1 Δ then blackwellLambda1Simplex Δ hΔ₁
    else if x ∈ blackwellA2 Δ then blackwellLambda2Simplex Δ hΔ₁
    else if hx3 : x ∈ blackwellA3 Δ then
      let hgt := blackwellA3_coords_gt_one hΔ₁ hΔ₂ hx3
      Convexity.StdSimplex.duple (s := (x 0 - 1) / ((x 0 - 1) + (x 1 - 1)))
        (t := (x 1 - 1) / ((x 0 - 1) + (x 1 - 1))) 0 1 (div_nonneg (sub_nonneg.mpr hgt.1.le)
        (by linarith)) (div_nonneg (sub_nonneg.mpr hgt.2.le) (by linarith))
        (by have hs : (x 0 - 1) + (x 1 - 1) ≠ 0 := by linarith
            field_simp)
    else Convexity.StdSimplex.duple (s := (1 : ℝ) / 2) (t := (1 : ℝ) / 2) 0 1
      (by norm_num) (by norm_num) (by norm_num)
lemma blackwellRoundAction_of_mem_A1 {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ blackwellA1 Δ) :
    blackwellRoundAction Δ hΔ₁ hΔ₂ x = blackwellLambda1Simplex Δ hΔ₁ := by
  rw [blackwellRoundAction]; split_ifs; rfl
lemma blackwellRoundAction_of_mem_A2 {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ blackwellA2 Δ) :
    blackwellRoundAction Δ hΔ₁ hΔ₂ x = blackwellLambda2Simplex Δ hΔ₁ := by
  have h1 : x ∉ blackwellA1 Δ := (blackwellA1_disjoint_A2 hΔ₁ hΔ₂).symm.notMem_of_mem_left hx
  rw [blackwellRoundAction]; split_ifs; rfl
lemma blackwellRoundAction_of_mem_A3 {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ blackwellA3 Δ) (i : Fin 2) :
    (blackwellRoundAction Δ hΔ₁ hΔ₂ x).weights i = (x i - 1) / ((x 0 - 1) + (x 1 - 1)) := by
  have h1 : x ∉ blackwellA1 Δ := (blackwellA1_disjoint_A3 Δ).symm.notMem_of_mem_left hx
  have h2 : x ∉ blackwellA2 Δ := (blackwellA2_disjoint_A3 Δ).symm.notMem_of_mem_left hx
  rw [blackwellRoundAction]; split_ifs; fin_cases i <;> simp
lemma blackwellRoundAction_of_mem_S {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ blackwellS Δ) :
    blackwellRoundAction Δ hΔ₁ hΔ₂ x = Convexity.StdSimplex.duple (s := (1 : ℝ) / 2)
      (t := (1 : ℝ) / 2) 0 1 (by norm_num) (by norm_num) (by norm_num) := by
  have h1 : x ∉ blackwellA1 Δ := (blackwellS_disjoint_A1 Δ).notMem_of_mem_left hx
  have h2 : x ∉ blackwellA2 Δ := (blackwellS_disjoint_A2 Δ).notMem_of_mem_left hx
  have h3 : x ∉ blackwellA3 Δ := (blackwellS_disjoint_A3 hΔ₂).notMem_of_mem_left hx
  rw [blackwellRoundAction]; split_ifs; rfl
/-- Every round distribution chosen by `blackwellRoundAction` has both weights at least
$(\Delta - 1)/\Delta$. -/
lemma blackwellRoundAction_weights_ge {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (x : EuclideanSpace ℝ (Fin 2)) : (Δ - 1) / Δ ≤ min ((blackwellRoundAction Δ hΔ₁ hΔ₂ x).weights
      0) ((blackwellRoundAction Δ hΔ₁ hΔ₂ x).weights 1) := by
  have hΔpos := zero_lt_one.trans hΔ₁
  have hhalf : (Δ - 1) / Δ ≤ (1 : ℝ) / 2 := (div_le_div_iff₀ hΔpos two_pos).mpr (by linarith)
  have hcomp : (Δ - 1) / Δ ≤ 1 / Δ := (div_le_div_iff_of_pos_right hΔpos).mpr (by linarith)
  have hlam : (Δ - 1) / Δ = 1 - 1 / Δ := by field_simp
  classical
  by_cases ha1 : x ∈ blackwellA1 Δ
  · rw [blackwellRoundAction_of_mem_A1 hΔ₁ hΔ₂ ha1, blackwellLambda1Simplex_weights_zero,
      blackwellLambda1Simplex_weights_one, le_min_iff]; exact ⟨hlam.le, hcomp⟩
  · by_cases ha2 : x ∈ blackwellA2 Δ
    · rw [blackwellRoundAction_of_mem_A2 hΔ₁ hΔ₂ ha2, blackwellLambda2Simplex_weights_zero,
        blackwellLambda2Simplex_weights_one, le_min_iff]; exact ⟨hcomp, hlam.le⟩
    · by_cases ha3 : x ∈ blackwellA3 Δ
      · have hs : 0 < (x 0 - 1) + (x 1 - 1) := by
          linarith [blackwellA3_coords_gt_one hΔ₁ hΔ₂ ha3]
        rw [blackwellRoundAction_of_mem_A3 hΔ₁ hΔ₂ ha3 0,
          blackwellRoundAction_of_mem_A3 hΔ₁ hΔ₂ ha3 1, le_min_iff]
        have hp1 : 0 < (x 0 - 1) - (Δ - 1) * (x 1 - 1) := by
          linarith [inner_lambda1Perp_eq Δ x ▸ ha3.2.2.1]
        have hp2 : 0 < (x 1 - 1) - (Δ - 1) * (x 0 - 1) := by
          linarith [inner_lambda2Perp_eq Δ x ▸ ha3.2.2.2]
        constructor <;> rw [div_le_div_iff₀ hΔpos hs] <;> nlinarith
      · rw [blackwellRoundAction]; split_ifs; simpa [one_div] using hhalf
/-- Both weights of `blackwellRoundAction Δ hΔ₁ hΔ₂ x` are strictly positive. -/
lemma blackwellRoundAction_min_pos {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 < min ((blackwellRoundAction Δ hΔ₁ hΔ₂ x).weights 0)
      ((blackwellRoundAction Δ hΔ₁ hΔ₂ x).weights 1) := lt_of_lt_of_le
  (div_pos (sub_pos.mpr hΔ₁) (zero_lt_one.trans hΔ₁)) (blackwellRoundAction_weights_ge hΔ₁ hΔ₂ x)
private lemma blackwellRoundAction_weight_pos {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    0 < (blackwellRoundAction Δ hΔ₁ hΔ₂ x).weights i := by
  have hm := blackwellRoundAction_min_pos hΔ₁ hΔ₂ x
  fin_cases i <;> [exact hm.trans_le (min_le_left _ _); exact hm.trans_le (min_le_right _ _)]

/-- Real-valued single-round loss vector $(q(0)/r(0), q(1)/r(1))^\top$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def bookmakingRealVec (r q : Convexity.StdSimplex ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![q.weights 0 / r.weights 0, q.weights 1 / r.weights 1]
lemma bookmakingRealVec_def (r q : Convexity.StdSimplex ℝ (Fin 2)) :
    bookmakingRealVec r q = WithLp.toLp 2 ![q.weights 0 / r.weights 0, q.weights 1 / r.weights 1] :=
  rfl
@[simp, grind =] lemma bookmakingRealVec_apply (r q : Convexity.StdSimplex ℝ (Fin 2))
    (i : Fin 2) : bookmakingRealVec r q i = q.weights i / r.weights i := by fin_cases i <;> rfl
lemma bookmakingLossVec_eq_ofReal_bookmakingRealVec {r q : Convexity.StdSimplex ℝ (Fin 2)}
    (hr : ∀ i : Fin 2, 0 < r.weights i) (i : Fin 2) :
    bookmakingLossVec r q i = ENNReal.ofReal (bookmakingRealVec r q i) := by
  rw [bookmakingLossVec_of_pos (hr i), bookmakingRealVec_apply]
/-- Sequential empirical average loss vector $\bar{\varphi}_t(q^t) \in \mathbb{R}^2$ generated by
`blackwellRoundAction` against gambler bet prefix `q`. -/
def blackwellAvgVec (Δ : ℝ) (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2) :
    (t : ℕ) → (Fin t → Convexity.StdSimplex ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | t + 1, q =>
    let prev := blackwellAvgVec Δ hΔ₁ hΔ₂ t (takeSeq (Nat.le_succ t) q)
    ((t : ℝ) / ((t : ℝ) + 1)) • prev + ((1 : ℝ) / ((t : ℝ) + 1)) •
      bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ prev) (q (Fin.last t))
@[simp] lemma blackwellAvgVec_zero (Δ : ℝ) (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (q : Fin 0 → Convexity.StdSimplex ℝ (Fin 2)) : blackwellAvgVec Δ hΔ₁ hΔ₂ 0 q = 0 := rfl
lemma blackwellAvgVec_succ (Δ : ℝ) (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2) (t : ℕ)
    (q : Fin (t + 1) → Convexity.StdSimplex ℝ (Fin 2)) :
    blackwellAvgVec Δ hΔ₁ hΔ₂ (t + 1) q = ((t : ℝ) / ((t : ℝ) + 1)) •
        blackwellAvgVec Δ hΔ₁ hΔ₂ t (takeSeq (Nat.le_succ t) q) + ((1 : ℝ) / ((t : ℝ) + 1)) •
        bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂
          (blackwellAvgVec Δ hΔ₁ hΔ₂ t (takeSeq (Nat.le_succ t) q))) (q (Fin.last t)) := rfl
lemma blackwellAvgVec_nonneg (Δ : ℝ) (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2) :
    ∀ (t : ℕ) (q : Fin t → Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 2),
      0 ≤ blackwellAvgVec Δ hΔ₁ hΔ₂ t q i
  | 0, _, _ => by simp
  | t + 1, q, i => by
    rw [blackwellAvgVec_succ]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hprev := blackwellAvgVec_nonneg Δ hΔ₁ hΔ₂ t (takeSeq (Nat.le_succ t) q) i
    have hf : 0 ≤ bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ (blackwellAvgVec Δ hΔ₁ hΔ₂ t
        (takeSeq (Nat.le_succ t) q))) (q (Fin.last t)) i := by
      rw [bookmakingRealVec_apply]; exact div_nonneg ((q (Fin.last t)).weights_nonneg i)
        ((blackwellRoundAction Δ hΔ₁ hΔ₂ _).weights_nonneg i)
    positivity
/-- Causal $T$-round house strategy induced by the Blackwell-inspired update rule. -/
def blackwellHouseStrategy (Δ : ℝ) (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2) (T : ℕ) : HouseStrategy 2 T :=
  fun t qHist ↦ blackwellRoundAction Δ hΔ₁ hΔ₂ (blackwellAvgVec Δ hΔ₁ hΔ₂ t.1 qHist)
lemma blackwellHouseStrategy_def (Δ : ℝ) (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2) (T : ℕ) :
    blackwellHouseStrategy Δ hΔ₁ hΔ₂ T =
      fun t qHist ↦ blackwellRoundAction Δ hΔ₁ hΔ₂ (blackwellAvgVec Δ hΔ₁ hΔ₂ t.1 qHist) := rfl
@[simp, grind =] lemma blackwellHouseStrategy_apply (Δ : ℝ) (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (T : ℕ) (t : Fin T) (qHist : Fin t.1 → Convexity.StdSimplex ℝ (Fin 2)) :
    blackwellHouseStrategy Δ hΔ₁ hΔ₂ T t qHist =
      blackwellRoundAction Δ hΔ₁ hΔ₂ (blackwellAvgVec Δ hΔ₁ hΔ₂ t.1 qHist) := rfl
lemma blackwellHouseStrategy_takeSeq_round {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {T t : ℕ} (ht : t ≤ T) (q : Fin T → Convexity.StdSimplex ℝ (Fin 2)) (j : Fin t) :
    blackwellHouseStrategy Δ hΔ₁ hΔ₂ t j (seqPrefix (takeSeq ht q) j) =
      blackwellHouseStrategy Δ hΔ₁ hΔ₂ T (Fin.castLE ht j) (seqPrefix q (Fin.castLE ht j)) := by
  rw [blackwellHouseStrategy_apply, blackwellHouseStrategy_apply, takeSeq_seqPrefix]; rfl
lemma accumLoss_blackwellHouseStrategy_prefix {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {T t : ℕ} (ht : t ≤ T) (q : Fin T → Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 2) :
    accumLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) (takeSeq ht q) i =
      ∑ j : Fin t, bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ T (Fin.castLE ht j)
        (seqPrefix q (Fin.castLE ht j))) (q (Fin.castLE ht j)) i := by
  rw [accumLoss_def]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [blackwellHouseStrategy_takeSeq_round, takeSeq_apply]
private lemma mul_blackwellAvgVec_eq_sum (Δ : ℝ) (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2) :
    ∀ (t : ℕ) (q : Fin t → Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 2),
      (t : ℝ) * blackwellAvgVec Δ hΔ₁ hΔ₂ t q i = ∑ j : Fin t, bookmakingRealVec
        (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t j (seqPrefix q j)) (q j) i
  | 0, _, _ => by simp
  | t + 1, q, i => by
    have htne : (t : ℝ) + 1 ≠ 0 := by positivity
    rw [blackwellAvgVec_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, show ((t + 1 : ℕ) : ℝ) * (((t : ℝ) / ((t : ℝ) + 1)) *
        blackwellAvgVec Δ hΔ₁ hΔ₂ t (takeSeq (Nat.le_succ t) q) i + ((1 : ℝ) / ((t : ℝ) + 1)) *
        bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ (blackwellAvgVec Δ hΔ₁ hΔ₂ t
          (takeSeq (Nat.le_succ t) q))) (q (Fin.last t)) i) = (t : ℝ) * blackwellAvgVec Δ hΔ₁
        hΔ₂ t (takeSeq (Nat.le_succ t) q) i + bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂
        (blackwellAvgVec Δ hΔ₁ hΔ₂ t (takeSeq (Nat.le_succ t) q))) (q (Fin.last t)) i by
        push_cast; field_simp,
      mul_blackwellAvgVec_eq_sum Δ hΔ₁ hΔ₂ t (takeSeq (Nat.le_succ t) q) i,
      Fin.sum_univ_castSucc]; congr 1
/-- Exact `ENNReal.ofReal` identity for coordinate accumulated loss of `blackwellHouseStrategy`. -/
lemma accumLoss_blackwellHouseStrategy_eq_ofReal {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (t : ℕ) (q : Fin t → Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 2) :
    accumLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) q i =
      ENNReal.ofReal ((t : ℝ) * blackwellAvgVec Δ hΔ₁ hΔ₂ t q i) := by
  rw [accumLoss_def, mul_blackwellAvgVec_eq_sum, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by
    rw [bookmakingRealVec_apply]; exact div_nonneg ((q j).weights_nonneg i)
      (Convexity.StdSimplex.weights_nonneg _)]
  exact Finset.sum_congr rfl fun j _ ↦ bookmakingLossVec_eq_ofReal_bookmakingRealVec
    (fun k ↦ blackwellRoundAction_weight_pos hΔ₁ hΔ₂ _ k) i
lemma accumLoss_blackwellHouseStrategy_ne_top {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (t : ℕ) (q : Fin t → Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 2) :
    accumLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) q i ≠ ⊤ := by
  rw [accumLoss_blackwellHouseStrategy_eq_ofReal]; exact ENNReal.ofReal_ne_top
lemma toReal_accumLoss_blackwellHouseStrategy {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (t : ℕ) (q : Fin t → Convexity.StdSimplex ℝ (Fin 2)) (i : Fin 2) :
    (accumLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) q i).toReal =
      (t : ℝ) * blackwellAvgVec Δ hΔ₁ hΔ₂ t q i := by
  rw [accumLoss_blackwellHouseStrategy_eq_ofReal, ENNReal.toReal_ofReal
    (mul_nonneg (Nat.cast_nonneg t) (blackwellAvgVec_nonneg Δ hΔ₁ hΔ₂ t q i))]
/-- Exact `ENNReal.ofReal` formula for the `t`-round game loss of `blackwellHouseStrategy` in
terms of `linfNorm (blackwellAvgVec ...)`. -/
lemma gameLoss_blackwellHouseStrategy_eq_ofReal {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (t : ℕ) (q : Fin t → Convexity.StdSimplex ℝ (Fin 2)) :
    gameLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) q =
      ENNReal.ofReal ((t : ℝ) * linfNorm (blackwellAvgVec Δ hΔ₁ hΔ₂ t q)) := by
  have hsup : gameLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) q =
      max (accumLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) q 0)
        (accumLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) q 1) := by
    rw [gameLoss_def]; refine le_antisymm (iSup_le fun i ↦ ?_) (max_le
      (le_iSup (fun i ↦ accumLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) q i) 0)
      (le_iSup (fun i ↦ accumLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) q i) 1))
    fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  rw [hsup, accumLoss_blackwellHouseStrategy_eq_ofReal, accumLoss_blackwellHouseStrategy_eq_ofReal,
    ← ENNReal.ofReal_max, linfNorm_def, abs_of_nonneg (blackwellAvgVec_nonneg Δ hΔ₁ hΔ₂ t q 0),
    abs_of_nonneg (blackwellAvgVec_nonneg Δ hΔ₁ hΔ₂ t q 1), mul_max_of_nonneg _ _
    (Nat.cast_nonneg t)]
lemma gameLoss_blackwellHouseStrategy_ne_top {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (t : ℕ) (q : Fin t → Convexity.StdSimplex ℝ (Fin 2)) :
    gameLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) q ≠ ⊤ := by
  rw [gameLoss_blackwellHouseStrategy_eq_ofReal]; exact ENNReal.ofReal_ne_top
/-- Real-valued game loss of `blackwellHouseStrategy` equals
`t * linfNorm (blackwellAvgVec ...)`. -/
lemma toReal_gameLoss_blackwellHouseStrategy {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    (t : ℕ) (q : Fin t → Convexity.StdSimplex ℝ (Fin 2)) :
    (gameLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) q).toReal =
      (t : ℝ) * linfNorm (blackwellAvgVec Δ hΔ₁ hΔ₂ t q) := by
  rw [gameLoss_blackwellHouseStrategy_eq_ofReal,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg t) (linfNorm_nonneg _))]
private lemma blackwell_step_inner_A1 {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ blackwellA1 Δ) (q' : Convexity.StdSimplex ℝ (Fin 2)) :
    ⟪x - blackwellProj Δ x,
      bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ x) q' - blackwellProj Δ x⟫_ℝ ≤ 0 := by
  have hΔ0 : Δ ≠ 0 := (zero_lt_one.trans hΔ₁).ne'; have hΔ1 : Δ - 1 ≠ 0 := (sub_pos.mpr hΔ₁).ne'
  have hq1 : q'.weights 1 = 1 - q'.weights 0 := by linarith [q'.total_fin_two]
  rw [blackwellRoundAction_of_mem_A1 hΔ₁ hΔ₂ hx]
  by_cases hm : ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ < -‖blackwellLambda1Perp Δ‖ ^ 2
  · rw [blackwellProj_of_mem_A1Minus ⟨hx, hm⟩]
    have hid : ⟪x - WithLp.toLp 2 ![0, Δ], bookmakingRealVec (blackwellLambda1Simplex Δ hΔ₁) q' -
        WithLp.toLp 2 ![0, Δ]⟫_ℝ = (Δ / (Δ - 1)) * q'.weights 0 *
          (⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ + ‖blackwellLambda1Perp Δ‖ ^ 2) := by
      rw [inner_fin2, inner_lambda1Perp_eq, norm_sq_blackwellLambda1Perp]; simp [hq1]; field_simp
      ring
    rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (div_nonneg
      (zero_lt_one.trans hΔ₁).le (sub_pos.mpr hΔ₁).le) (q'.weights_nonneg 0)) (by linarith)
  · rw [blackwellProj_of_mem_A1Plus ⟨hx, le_of_not_gt hm⟩]
    set t := ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ / ‖blackwellLambda1Perp Δ‖ ^ 2
    have hid : ⟪x - (blackwellOne + t • blackwellLambda1Perp Δ),
        bookmakingRealVec (blackwellLambda1Simplex Δ hΔ₁) q' -
          (blackwellOne + t • blackwellLambda1Perp Δ)⟫_ℝ = 0 := by
      rw [inner_fin2, show t = ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ /
        ‖blackwellLambda1Perp Δ‖ ^ 2 from rfl, inner_lambda1Perp_eq, norm_sq_blackwellLambda1Perp]
      have hden : 1 + (Δ - 1) ^ 2 ≠ 0 := by positivity
      simp [hq1]; field_simp; ring
    rw [hid]
private lemma blackwell_step_inner_nonpos {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (q' : Convexity.StdSimplex ℝ (Fin 2)) : ⟪x - blackwellProj Δ x,
      bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ x) q' - blackwellProj Δ x⟫_ℝ ≤ 0 := by
  rcases blackwell_regions_cover hΔ₁ hΔ₂ x hx0 hx1 with hs | ha1 | ha2 | ha3
  · rw [blackwellProj_of_mem_S hΔ₂ hs]; simp
  · exact blackwell_step_inner_A1 hΔ₁ hΔ₂ ha1 q'
  · set qSw : Convexity.StdSimplex ℝ (Fin 2) := Convexity.StdSimplex.duple (s := q'.weights 1)
      (t := q'.weights 0) 0 1 (q'.weights_nonneg 1) (q'.weights_nonneg 0)
      (by linarith [q'.total_fin_two])
    have hact := blackwellRoundAction_of_mem_A1 hΔ₁ hΔ₂ (blackwellSwap_mem_A1_iff.mpr ha2)
    have hf_sw : blackwellSwap (bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ x) q') =
        bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ (blackwellSwap x)) qSw := by
      rw [blackwellRoundAction_of_mem_A2 hΔ₁ hΔ₂ ha2, hact]; ext i; fin_cases i <;> simp [qSw]
    have hsw1 : blackwellSwap (x - blackwellProj Δ x) = blackwellSwap x - blackwellProj Δ
        (blackwellSwap x) := by
      rw [blackwellProj_swap_of_mem_A2 hΔ₁ hΔ₂ ha2]; ext i; fin_cases i <;> simp
    have hsw2 : blackwellSwap (bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ x) q' -
          blackwellProj Δ x) = bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂
            (blackwellSwap x)) qSw - blackwellProj Δ (blackwellSwap x) := by
      rw [show blackwellSwap (bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ x) q' -
        blackwellProj Δ x) = blackwellSwap (bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ x)
        q') - blackwellSwap (blackwellProj Δ x) from by ext i; fin_cases i <;> simp, hf_sw,
        blackwellProj_swap_of_mem_A2 hΔ₁ hΔ₂ ha2, blackwellSwap_swap]
    rw [← inner_blackwellSwap, hsw1, hsw2]
    exact blackwell_step_inner_A1 hΔ₁ hΔ₂ (blackwellSwap_mem_A1_iff.mpr ha2) qSw
  · rw [blackwellProj_of_mem_A3 ha3]
    have hgt := blackwellA3_coords_gt_one hΔ₁ hΔ₂ ha3
    have hs : (x 0 - 1) + (x 1 - 1) ≠ 0 := by linarith
    have hx01 : x 0 - 1 ≠ 0 := by linarith
    have hx11 : x 1 - 1 ≠ 0 := by linarith
    rw [inner_fin2]; simp only [PiLp.sub_apply, blackwellOne_apply, bookmakingRealVec_apply,
      blackwellRoundAction_of_mem_A3 hΔ₁ hΔ₂ ha3 0, blackwellRoundAction_of_mem_A3 hΔ₁ hΔ₂ ha3 1]
    rw [show (x 0 - 1) * (q'.weights 0 / ((x 0 - 1) / ((x 0 - 1) + (x 1 - 1))) - 1) +
        (x 1 - 1) * (q'.weights 1 / ((x 1 - 1) / ((x 0 - 1) + (x 1 - 1))) - 1) =
        ((x 0 - 1) + (x 1 - 1)) * (q'.weights 0 + q'.weights 1 - 1) by field_simp; ring,
      q'.total_fin_two, sub_self, mul_zero]
private lemma norm_sq_bookmakingRealVec_sub_proj_le {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    (q' : Convexity.StdSimplex ℝ (Fin 2)) :
    ‖bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ x) q' - blackwellProj Δ x‖ ^ 2 ≤
      2 * Δ ^ 4 / (Δ - 1) ^ 2 := by
  set f := bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ x) q'; set p := blackwellProj Δ x
  have hΔpos := zero_lt_one.trans hΔ₁; have hΔ1 := sub_pos.mpr hΔ₁
  have hp_le := linfNorm_le_of_mem_blackwellS hΔ₁ (blackwellProj_mem_S hΔ₁ hΔ₂ hx0 hx1)
  have hf_le : linfNorm f ≤ Δ / (Δ - 1) := by
    rw [linfNorm_le_iff]; have hge := blackwellRoundAction_weights_ge hΔ₁ hΔ₂ x
    have hcoord : ∀ i : Fin 2, |f i| ≤ Δ / (Δ - 1) := fun i ↦ by
      have hwi : (Δ - 1) / Δ ≤ (blackwellRoundAction Δ hΔ₁ hΔ₂ x).weights i := by
        fin_cases i <;> [exact hge.trans (min_le_left _ _); exact hge.trans (min_le_right _ _)]
      have hwpos := lt_of_lt_of_le (div_pos hΔ1 hΔpos) hwi
      have hfnn : 0 ≤ f i := by
        rw [bookmakingRealVec_apply]; exact div_nonneg (q'.weights_nonneg i) hwpos.le
      rw [abs_of_nonneg hfnn, bookmakingRealVec_apply]
      exact (div_le_div₀ zero_le_one (q'.weights_apply_le_one i) (div_pos hΔ1 hΔpos) hwi).trans_eq
        (by field_simp)
    exact ⟨hcoord 0, hcoord 1⟩
  have hsub_le : linfNorm (f - p) ≤ Δ ^ 2 / (Δ - 1) := by
    calc linfNorm (f - p) = linfNorm (f + (-p)) := by rw [sub_eq_add_neg]
      _ ≤ linfNorm f + linfNorm (-p) := linfNorm_add_le f (-p)
      _ ≤ Δ / (Δ - 1) + Δ := by rw [linfNorm_neg]; exact add_le_add hf_le hp_le
      _ = Δ ^ 2 / (Δ - 1) := by field_simp; ring
  have hsq := pow_le_pow_left₀ (linfNorm_nonneg (f - p)) hsub_le 2
  calc ‖f - p‖ ^ 2 ≤ 2 * (linfNorm (f - p)) ^ 2 := norm_sq_le_two_mul_linfNorm_sq (f - p)
    _ ≤ 2 * (Δ ^ 2 / (Δ - 1)) ^ 2 := by linarith
    _ = 2 * Δ ^ 4 / (Δ - 1) ^ 2 := by field_simp
private lemma blackwell_proj_dist_sq_bound {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2) :
    ∀ (t : ℕ) (q : Fin t → Convexity.StdSimplex ℝ (Fin 2)), (t : ℝ) ^ 2 * ‖blackwellAvgVec Δ
        hΔ₁ hΔ₂ t q - blackwellProj Δ (blackwellAvgVec Δ hΔ₁ hΔ₂ t q)‖ ^ 2 ≤
      (t : ℝ) * (2 * Δ ^ 4 / (Δ - 1) ^ 2)
  | 0, _ => by simp
  | t + 1, q => by
    set qPrev := takeSeq (Nat.le_succ t) q; set φPrev := blackwellAvgVec Δ hΔ₁ hΔ₂ t qPrev
    set ηPrev := blackwellProj Δ φPrev; set φSucc := blackwellAvgVec Δ hΔ₁ hΔ₂ (t + 1) q
    set ηSucc := blackwellProj Δ φSucc
    set f := bookmakingRealVec (blackwellRoundAction Δ hΔ₁ hΔ₂ φPrev) (q (Fin.last t))
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have hprev0 := blackwellAvgVec_nonneg Δ hΔ₁ hΔ₂ t qPrev 0
    have hprev1 := blackwellAvgVec_nonneg Δ hΔ₁ hΔ₂ t qPrev 1
    have hsq_dist := pow_le_pow_left₀ (norm_nonneg (φSucc - ηSucc)) (blackwellProj_dist_le hΔ₁ hΔ₂
      (blackwellAvgVec_nonneg Δ hΔ₁ hΔ₂ (t + 1) q 0)
      (blackwellAvgVec_nonneg Δ hΔ₁ hΔ₂ (t + 1) q 1)
      (blackwellProj_mem_S hΔ₁ hΔ₂ hprev0 hprev1)) 2
    have hcomb : ((t : ℝ) + 1) • (φSucc - ηPrev) = (t : ℝ) • (φPrev - ηPrev) + (f - ηPrev) := by
      rw [show φSucc = ((t : ℝ) / ((t : ℝ) + 1)) • φPrev + ((1 : ℝ) / ((t : ℝ) + 1)) • f from
        blackwellAvgVec_succ Δ hΔ₁ hΔ₂ t q]; ext i; simp; field_simp; ring
    have hnorm_eq : ((t : ℝ) + 1) ^ 2 * ‖φSucc - ηPrev‖ ^ 2 = (t : ℝ) ^ 2 * ‖φPrev - ηPrev‖ ^ 2 +
        2 * ⟪(t : ℝ) • (φPrev - ηPrev), f - ηPrev⟫_ℝ + ‖f - ηPrev‖ ^ 2 := by
      rw [← mul_pow, ← Real.norm_of_nonneg (by positivity : 0 ≤ (t : ℝ) + 1), ← norm_smul, hcomb,
        norm_add_sq_real, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg t), mul_pow]
    have hinner : ⟪(t : ℝ) • (φPrev - ηPrev), f - ηPrev⟫_ℝ ≤ 0 := by
      rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg t)
        (blackwell_step_inner_nonpos hΔ₁ hΔ₂ hprev0 hprev1 (q (Fin.last t)))
    have hf_bd := norm_sq_bookmakingRealVec_sub_proj_le hΔ₁ hΔ₂ hprev0 hprev1 (q (Fin.last t))
    have hih := blackwell_proj_dist_sq_bound hΔ₁ hΔ₂ t qPrev
    push_cast
    calc ((t : ℝ) + 1) ^ 2 * ‖φSucc - ηSucc‖ ^ 2
        ≤ ((t : ℝ) + 1) ^ 2 * ‖φSucc - ηPrev‖ ^ 2 := mul_le_mul_of_nonneg_left hsq_dist
          (by positivity)
      _ ≤ (t : ℝ) * (2 * Δ ^ 4 / (Δ - 1) ^ 2) + 0 + (2 * Δ ^ 4 / (Δ - 1) ^ 2) := by
          rw [hnorm_eq]; linarith
      _ = ((t : ℝ) + 1) * (2 * Δ ^ 4 / (Δ - 1) ^ 2) := by ring
/-- **Blackwell-inspired house loss bound**: for $1 < \Delta < 2$ and $0 < T$, the amortized
game loss satisfies $\frac{1}{T}\|\varphi_T(\phi^{\mathrm{BW}}, q)\|_\infty \le
\Delta + \sqrt{2/T}\,\frac{\Delta^2}{\Delta - 1}$. -/
theorem blackwell_loss_bound {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2) {T : ℕ} (hT : 0 < T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin 2)) :
    (T : ℝ)⁻¹ * (gameLoss bookmakingLossVec (blackwellHouseStrategy Δ hΔ₁ hΔ₂ T) q).toReal ≤
      Δ + Real.sqrt (2 / T) * Δ ^ 2 / (Δ - 1) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have hΔ1 := sub_pos.mpr hΔ₁
  set φ := blackwellAvgVec Δ hΔ₁ hΔ₂ T q; set η := blackwellProj Δ φ
  rw [toReal_gameLoss_blackwellHouseStrategy, ← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul]
  have hdist_sq : ‖φ - η‖ ^ 2 ≤ (Real.sqrt (2 / T) * Δ ^ 2 / (Δ - 1)) ^ 2 := by
    have hdiv := (div_le_div_iff_of_pos_right (sq_pos_of_pos hTpos)).mpr
      (blackwell_proj_dist_sq_bound hΔ₁ hΔ₂ T q)
    rw [show (T : ℝ) ^ 2 * ‖φ - η‖ ^ 2 / (T : ℝ) ^ 2 = ‖φ - η‖ ^ 2 by field_simp,
      show (T : ℝ) * (2 * Δ ^ 4 / (Δ - 1) ^ 2) / (T : ℝ) ^ 2 = (2 / (T : ℝ)) *
        (Δ ^ 2 / (Δ - 1)) ^ 2 by field_simp,
      ← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / T)] at hdiv
    simpa [mul_pow, div_pow, mul_div_assoc'] using hdiv
  have hdist := le_of_pow_le_pow_left₀ two_ne_zero (by positivity : 0 ≤ Real.sqrt (2 / T) * Δ ^ 2 /
    (Δ - 1)) hdist_sq
  have hη := linfNorm_le_of_mem_blackwellS hΔ₁ (blackwellProj_mem_S hΔ₁ hΔ₂
    (blackwellAvgVec_nonneg Δ hΔ₁ hΔ₂ T q 0) (blackwellAvgVec_nonneg Δ hΔ₁ hΔ₂ T q 1))
  calc linfNorm φ = linfNorm ((φ - η) + η) := by congr 1; abel
    _ ≤ linfNorm (φ - η) + linfNorm η := linfNorm_add_le (φ - η) η
    _ ≤ ‖φ - η‖ + Δ := add_le_add (linfNorm_le_norm (φ - η)) hη
    _ ≤ Δ + Real.sqrt (2 / T) * Δ ^ 2 / (Δ - 1) := by linarith
/-- **Prefix Blackwell-inspired loss bound**: for $1 < \Delta < 2$ and $0 < t \le T$, the
horizon-independent strategy attains the same bound on $q^t$. -/
theorem blackwell_prefix_loss_bound {Δ : ℝ} (hΔ₁ : 1 < Δ) (hΔ₂ : Δ < 2)
    {T t : ℕ} (ht0 : 0 < t) (ht : t ≤ T) (q : Fin T → Convexity.StdSimplex ℝ (Fin 2)) :
    (t : ℝ)⁻¹ * (gameLoss bookmakingLossVec
        (blackwellHouseStrategy Δ hΔ₁ hΔ₂ t) (takeSeq ht q)).toReal ≤
      Δ + Real.sqrt (2 / t) * Δ ^ 2 / (Δ - 1) := blackwell_loss_bound hΔ₁ hΔ₂ ht0 (takeSeq ht q)
/-- Horizon-tuned offset $\delta_T = \frac{(2/T)^{1/4}}{1 - (2/T)^{1/4}}$ for
$\Delta = 1 + \delta_T$. -/
def blackwellRateDelta (T : ℕ) : ℝ :=
  (2 / (T : ℝ)) ^ ((1 : ℝ) / 4) / (1 - (2 / (T : ℝ)) ^ ((1 : ℝ) / 4))
lemma blackwellRateDelta_def (T : ℕ) : blackwellRateDelta T =
    (2 / (T : ℝ)) ^ ((1 : ℝ) / 4) / (1 - (2 / (T : ℝ)) ^ ((1 : ℝ) / 4)) := rfl
private lemma rpow_quarter_bounds {T : ℕ} (hT : 32 < T) :
    0 < (2 / (T : ℝ)) ^ ((1 : ℝ) / 4) ∧ (2 / (T : ℝ)) ^ ((1 : ℝ) / 4) < 1 / 2 := by
  have hT32 : (32 : ℝ) < T := by exact_mod_cast hT
  have h2T : 0 < 2 / (T : ℝ) := by positivity
  set u := (2 / (T : ℝ)) ^ ((1 : ℝ) / 4)
  have hu4 : u ^ 4 = 2 / (T : ℝ) := by
    rw [← Real.rpow_natCast u 4, ← Real.rpow_mul h2T.le]; norm_num
  have hlt : 2 / (T : ℝ) < 1 / 16 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact ⟨Real.rpow_pos_of_pos h2T _, lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by
    rw [hu4]; linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num])⟩
lemma one_lt_one_add_blackwellRateDelta {T : ℕ} (hT : 32 < T) : 1 < 1 + blackwellRateDelta T := by
  obtain ⟨hu0, _⟩ := rpow_quarter_bounds hT
  rw [lt_add_iff_pos_right, blackwellRateDelta_def]; exact div_pos hu0 (by linarith)
lemma one_add_blackwellRateDelta_lt_two {T : ℕ} (hT : 32 < T) : 1 + blackwellRateDelta T < 2 := by
  obtain ⟨_, hu12⟩ := rpow_quarter_bounds hT; rw [blackwellRateDelta_def]
  have hlt1 : (2 / (T : ℝ)) ^ ((1 : ℝ) / 4) / (1 - (2 / (T : ℝ)) ^ ((1 : ℝ) / 4)) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  linarith
/-- **$O(T^{-1/4})$ convergence rate of the Blackwell-inspired strategy**: for $T > 32$ and
$\Delta = 1 + \delta_T \in (1, 2)$, the amortized game loss is at most $1 + 2\delta_T$. -/
theorem blackwell_rate_bound {T : ℕ} (hT : 32 < T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin 2)) :
    (T : ℝ)⁻¹ * (gameLoss bookmakingLossVec (blackwellHouseStrategy (1 + blackwellRateDelta T)
      (one_lt_one_add_blackwellRateDelta hT) (one_add_blackwellRateDelta_lt_two hT) T) q).toReal ≤
      1 + 2 * blackwellRateDelta T := by
  have hT0 : 0 < T := by omega
  have hbd := blackwell_loss_bound (one_lt_one_add_blackwellRateDelta hT)
    (one_add_blackwellRateDelta_lt_two hT) hT0 q
  obtain ⟨hu0, hu12⟩ := rpow_quarter_bounds hT
  set u := (2 / (T : ℝ)) ^ ((1 : ℝ) / 4) with hu_def
  have h2T : 2 / (T : ℝ) = u ^ 4 := by
    rw [← Real.rpow_natCast u 4, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / T)]; norm_num
  have hsqrt : Real.sqrt (2 / T) = u ^ 2 := by
    rw [h2T, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg u)]
  have heq : (1 + blackwellRateDelta T) + Real.sqrt (2 / T) * (1 + blackwellRateDelta T) ^ 2 /
      ((1 + blackwellRateDelta T) - 1) = 1 + 2 * blackwellRateDelta T := by
    rw [hsqrt, blackwellRateDelta_def, ← hu_def]
    have h1u : 1 - u ≠ 0 := by linarith
    have hu_ne : u ≠ 0 := hu0.ne'
    rw [show 1 + u / (1 - u) = 1 / (1 - u) by field_simp; ring,
      show 1 / (1 - u) - 1 = u / (1 - u) by field_simp; ring]
    calc 1 / (1 - u) + u ^ 2 * (1 / (1 - u)) ^ 2 / (u / (1 - u))
        = 1 / (1 - u) + u / (1 - u) := by field_simp
      _ = 1 + 2 * (u / (1 - u)) := by field_simp; ring
  exact hbd.trans_eq heq
end BlackwellStrategyAndTheorem
section ErrataWitnesses
/-- Discrepancy witness for the unnormalized projection formula and $[-1, 0]$ threshold at
$\Delta = 3/2$ and $x = (1, 2)^\top \in \mathcal{A}_1(\Delta)$. -/
theorem unnormalized_blackwellProj_counterexample :
    let Δ : ℝ := (3 : ℝ) / 2
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
    x ∈ blackwellA1 Δ ∧ ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ ∈ Set.Icc (-1 : ℝ) 0 ∧
      ‖x - blackwellProj Δ x‖ < ‖x - (blackwellOne +
        ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ • blackwellLambda1Perp Δ)‖ ∧
      ⟪WithLp.toLp 2 ![(0 : ℝ), Δ] - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ < -1 := by
  intro Δ x
  have h1 : ⟪x - blackwellOne, blackwellLambda1 Δ⟫_ℝ = 2 / 3 := by
    rw [inner_lambda1_eq]; simp [Δ, x]; norm_num
  have h1p : ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ = -(1 / 2 : ℝ) := by
    rw [inner_lambda1Perp_eq]; simp [Δ, x]; norm_num
  have hxA1 : x ∈ blackwellA1 Δ := by
    rw [mem_blackwellA1_iff, h1, h1p]; exact ⟨by simp [x], by simp [x], by norm_num, by norm_num⟩
  have hnsq : ‖blackwellLambda1Perp Δ‖ ^ 2 = 5 / 4 := by
    rw [norm_sq_blackwellLambda1Perp]; norm_num [Δ]
  have htrue : ‖x - blackwellProj Δ x‖ ^ 2 = 4 / 5 := by
    rw [blackwellProj_of_mem_A1Plus ⟨hxA1, by rw [h1p, hnsq]; norm_num⟩, h1p, hnsq, norm_sq_fin2]
    simp [x, Δ]; norm_num
  have hunnorm : ‖x - (blackwellOne +
      ⟪x - blackwellOne, blackwellLambda1Perp Δ⟫_ℝ • blackwellLambda1Perp Δ)‖ ^ 2 = 13 / 16 := by
    rw [h1p, norm_sq_fin2]; simp [x, Δ]; norm_num
  refine ⟨hxA1, by rw [h1p]; norm_num, lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    (by rw [htrue, hunnorm]; norm_num), by rw [inner_lambda1Perp_eq]; simp [Δ]; norm_num⟩
/-- At $T = 1$, the horizon-tuned rate bound $1 + 2\delta_1$ is strictly negative. -/
theorem blackwellRateDelta_false_at_one : 1 + 2 * blackwellRateDelta 1 < 0 := by
  rw [blackwellRateDelta_def, Nat.cast_one, div_one]
  set a : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)
  have ha : 1 < a := Real.one_lt_rpow one_lt_two (by norm_num)
  have hne : 1 - a ≠ 0 := by linarith
  rw [show 1 + 2 * (a / (1 - a)) = (1 + a) / (1 - a) by field_simp; ring]
  exact div_neg_of_pos_of_neg (by linarith) (by linarith)
/-- For $3 \le T \le 32$, $\Delta = 1 + \delta_T \ge 2$, falling outside $(1, 2)$. -/
theorem two_le_one_add_blackwellRateDelta {T : ℕ} (hT3 : 3 ≤ T) (hT32 : T ≤ 32) :
    2 ≤ 1 + blackwellRateDelta T := by
  have hTpos : (0 : ℝ) < T := by positivity
  have h2T_pos : 0 < 2 / (T : ℝ) := by positivity
  have h2T_ge : (1 : ℝ) / 16 ≤ 2 / (T : ℝ) := by
    have hTle : (T : ℝ) ≤ 32 := by exact_mod_cast hT32
    rw [div_le_div_iff₀ (by norm_num) hTpos]; linarith
  have h2T_lt1 : 2 / (T : ℝ) < 1 := by
    have hT3' : (3 : ℝ) ≤ T := by exact_mod_cast hT3
    rw [div_lt_one hTpos]; linarith
  set u := (2 / (T : ℝ)) ^ ((1 : ℝ) / 4)
  have hu4 : u ^ 4 = 2 / (T : ℝ) := by
    rw [← Real.rpow_natCast u 4, ← Real.rpow_mul h2T_pos.le]; norm_num
  have hu_ge : 1 / 2 ≤ u := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (Real.rpow_nonneg h2T_pos.le _) ?_
    rw [hu4]; linarith [show ((1 / 2 : ℝ) ^ 4) = 1 / 16 by norm_num]
  have hu_lt1 : u < 1 := by
    refine lt_of_pow_lt_pow_left₀ 4 zero_le_one ?_
    rw [hu4, one_pow]; exact h2T_lt1
  have h1u : 0 < 1 - u := sub_pos.mpr hu_lt1
  have hfrac : 1 ≤ u / (1 - u) := (one_le_div h1u).mpr (by linarith)
  rw [blackwellRateDelta_def]; change 2 ≤ 1 + u / (1 - u); linarith
/-- For $\Delta \ge 2$, $\mathcal{A}_1(\Delta)$ and $\mathcal{A}_2(\Delta)$ overlap at
$(2, 2)^\top$. -/
theorem blackwell_regions_not_disjoint_of_two_le {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    WithLp.toLp 2 ![(2 : ℝ), 2] ∈ blackwellA1 Δ ∩ blackwellA2 Δ := by
  have hΔpos : 0 < Δ := by linarith
  rw [Set.mem_inter_iff, mem_blackwellA1_iff, mem_blackwellA2_iff, inner_lambda1_eq,
    inner_lambda1Perp_eq, inner_lambda2_eq, inner_lambda2Perp_eq]
  simp only [Nat.ofNat_nonneg, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨⟨by norm_num, by norm_num, by nlinarith, by linarith⟩,
    ⟨by norm_num, by norm_num, by nlinarith, by linarith⟩⟩
end ErrataWitnesses

end Papers.«arxiv_2501_06923»
