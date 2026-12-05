module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Tour-Savadkoohi, Jafar Fathali,
   "Inverse single facility location problem in the plane with variable coordinates",
   arXiv:2503.07016, https://arxiv.org/abs/2503.07016v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07016.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Inverse Minisum Single Facility Location in the Plane

This module formalizes Sections 4 and 5.1 of Tour-Savadkoohi and Fathali (`arXiv:2503.07016v1`),
covering the continuous inverse minisum single facility location problem (MSFLP / Fermat–Weber
problem) in the plane under squared Euclidean, Euclidean, and rectilinear distances:

1. **Center of gravity method (`minisumSqEuclidean`)**: Exact parallel-axis variance decomposition
   showing that when `0 < ∑ i, w i`, the center of gravity `((∑ w_i a_i)/(∑ w_i),
   (∑ w_i b_i)/(∑ w_i))` is the unique global minimizer of the forward squared-Euclidean minisum
   objective.
2. **Linear programming reformulation of subproblems `(A_3^{(t)})` and `(A_4^{(t)})`**: Proof
   that under the squared Euclidean norm, the quadratic cut constraint `\eqref{minisum-constse}`
   reduces to the linear inequality `\eqref{minisum-constse1}` in the shift variables `(r, s)`.
3. **Universal feasibility vs. variable-weight convex-hull obstruction**: Proof that the inverse
   minisum problem with variable coordinates is always feasible for any target point
   `xBar : EuclideanSpace ℝ (Fin 2)` (by collocating all clients at `xBar`), contrasting with the
   variable-weight model where any target point outside `convexHull ℝ (Set.range P)` is
   infeasible.
4. **Exact analysis of Example 4.1**: Verification of the 4-point planar instance
   of Table 1, including its initial center of gravity `(-1 / 6, 5 / 6)`, initial rectilinear
   median `(1, 0)`, and the exact global minimum cost `√2 / 3 + 1` under the squared Euclidean
   norm.

## Main declarations

- **Center of gravity**: `totalWeight`, `centerOfGravity`, `centerOfGravity_eq_planePt`,
  `minisumSqEuclidean_eq_centerOfGravity_add`, `isForwardOptimal_centerOfGravity`,
  `isForwardOptimal_minisumSqEuclidean_iff_eq_centerOfGravity`.
- **Linear cut reformulation**: `minisumSqEuclidean_le_iff_expanded`,
  `minisumSqEuclidean_le_iff_affine_shift`.
- **Feasibility and convex-hull separation**: `minisumObj_isInverseFeasible_const`,
  `minisumSqEuclidean_isConfigInverseFeasible`, `minisumEuclidean_isConfigInverseFeasible`,
  `minisumRectilinear_isConfigInverseFeasible`,
  `not_isForwardOptimal_minisumEuclidean_of_notMem_convexHull`,
  `not_isForwardOptimal_minisumSqEuclidean_of_notMem_convexHull`,
  `not_isForwardOptimal_minisumRectilinear_of_notMem_box`.
- **Example 4.1**: `ex1Points`, `ex1Weights`, `ex1CPlus`, `ex1CMinus`, `ex1XBar`,
  `ex1_totalWeight`, `ex1_centerOfGravity`, `ex1OptConfig`, `ex1OptConfig_centerOfGravity`,
  `ex1OptConfig_minConfigCost`, `ex1OptConfig_isConfigInverseOptimal`,
  `ex1_isForwardOptimal_rectilinear`.

## Source correspondence

Anchored to `inverse-singl-cont-6-3-25.tex` (`arXiv:2503.07016v1`):

- , center of gravity formula (lines 264–267): `totalWeight`,
  `centerOfGravity`, `centerOfGravity_eq_planePt`,
  `minisumSqEuclidean_eq_centerOfGravity_add`, `isForwardOptimal_centerOfGravity`,
  `isForwardOptimal_minisumSqEuclidean_iff_eq_centerOfGravity`.
- `\eqref{minisum-constse}`, `\eqref{minisum-constse1}` (lines 277–298):
  `minisumSqEuclidean_le_iff_expanded`, `minisumSqEuclidean_le_iff_affine_shift`.
- , Table `\ref{inst1}`, Table `\ref{result-SE-4points}`,
  Table `\ref{result-B-4points}`, Table `\ref{result-L1-4points}` (lines 302–586):
  `ex1Points`, `ex1Weights`, `ex1CPlus`, `ex1CMinus`, `ex1XBar`, `ex1_totalWeight`,
  `ex1_centerOfGravity`, `ex1OptConfig`, `ex1OptConfig_centerOfGravity`,
  `ex1OptConfig_minConfigCost`, `ex1OptConfig_isConfigInverseOptimal`,
  `ex1_isForwardOptimal_rectilinear`.
- Section 5.1 (under , line 1113): `minisumObj_isInverseFeasible_const`,
  `minisumSqEuclidean_isConfigInverseFeasible`, `minisumEuclidean_isConfigInverseFeasible`,
  `minisumRectilinear_isConfigInverseFeasible`,
  `not_isForwardOptimal_minisumEuclidean_of_notMem_convexHull`,
  `not_isForwardOptimal_minisumSqEuclidean_of_notMem_convexHull`,
  `not_isForwardOptimal_minisumRectilinear_of_notMem_box`.

## Formalization Notes

None in this module. In Example 4.1, Table `\ref{result-B-4points}` (line 324) left the exact
optimal squared-Euclidean cost as `C^* = ??`; `ex1OptConfig_minConfigCost` and
`ex1OptConfig_isConfigInverseOptimal` establish that the exact global minimum cost is
`√2 / 3 + 1` (achieved at `P_{1B} = (4 / 3, 0)` and `P_{4B} = (0, 1 / 2)`).
-/

public section

namespace Papers.arxiv_2503_07016

/-! ### 1. Center of Gravity Method for Squared Euclidean MSFLP -/

section CenterOfGravity

variable {n : ℕ}

/-- Total client weight `∑ i, w i`. -/
def totalWeight (w : Fin n → ℝ) : ℝ := ∑ i : Fin n, w i

/-- Definitional unfolding of `totalWeight`. -/
theorem totalWeight_def (w : Fin n → ℝ) : totalWeight w = ∑ i : Fin n, w i := by rfl

/-- Center of gravity `(∑ i, w i • P i) / (∑ i, w i)` of weighted planar client points. -/
noncomputable def centerOfGravity (w : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (totalWeight w)⁻¹ • ∑ i : Fin n, w i • P i

/-- Definitional unfolding of `centerOfGravity`. -/
theorem centerOfGravity_def (w : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    centerOfGravity w P = (totalWeight w)⁻¹ • ∑ i : Fin n, w i • P i := by rfl

/-- First coordinate `(∑ i, w i * P i 0) / (∑ i, w i)` of `centerOfGravity`. -/
theorem centerOfGravity_zero (w : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    centerOfGravity w P 0 = (∑ i : Fin n, w i * P i 0) / totalWeight w := by
  simp [centerOfGravity_def, plane_sum_apply, div_eq_inv_mul]

/-- Second coordinate `(∑ i, w i * P i 1) / (∑ i, w i)` of `centerOfGravity`. -/
theorem centerOfGravity_one (w : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    centerOfGravity w P 1 = (∑ i : Fin n, w i * P i 1) / totalWeight w := by
  simp [centerOfGravity_def, plane_sum_apply, div_eq_inv_mul]

/-- Explicit `planePt` formula for `centerOfGravity`. -/
theorem centerOfGravity_eq_planePt (w : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    centerOfGravity w P =
      planePt ((∑ i : Fin n, w i * P i 0) / totalWeight w)
        ((∑ i : Fin n, w i * P i 1) / totalWeight w) := by
  refine plane_ext ?_ ?_
  · simp [centerOfGravity_zero]
  · simp [centerOfGravity_one]

/-- Parallel-axis variance identity: whenever `totalWeight w ≠ 0`, `minisumSqEuclidean x w P`
equals its value at `centerOfGravity w P` plus `totalWeight w * sqEuclideanDist x
(centerOfGravity w P)`. -/
theorem minisumSqEuclidean_eq_centerOfGravity_add {w : Fin n → ℝ} (hw : totalWeight w ≠ 0)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    minisumSqEuclidean x w P =
      minisumSqEuclidean (centerOfGravity w P) w P +
        totalWeight w * sqEuclideanDist x (centerOfGravity w P) := by
  set xStar := centerOfGravity w P
  have hx0 : ∑ i : Fin n, w i * (xStar 0 - P i 0) = 0 := by
    have hmul : totalWeight w * xStar 0 = ∑ i : Fin n, w i * P i 0 := by
      rw [centerOfGravity_zero, mul_div_cancel₀ _ hw]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← totalWeight_def]
    linarith
  have hx1 : ∑ i : Fin n, w i * (xStar 1 - P i 1) = 0 := by
    have hmul : totalWeight w * xStar 1 = ∑ i : Fin n, w i * P i 1 := by
      rw [centerOfGravity_one, mul_div_cancel₀ _ hw]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← totalWeight_def]
    linarith
  rw [minisumSqEuclidean_eq_coords, minisumSqEuclidean_eq_coords, sqEuclideanDist_eq_coords]
  have hcoord0 : ∑ i : Fin n, w i * (x 0 - P i 0) ^ 2 =
      ∑ i : Fin n, w i * (xStar 0 - P i 0) ^ 2 + totalWeight w * (x 0 - xStar 0) ^ 2 := by
    have hstep : ∑ i : Fin n, w i * (x 0 - P i 0) ^ 2 =
        (∑ i : Fin n, w i * (xStar 0 - P i 0) ^ 2) +
          2 * (x 0 - xStar 0) * (∑ i : Fin n, w i * (xStar 0 - P i 0)) +
          (∑ i : Fin n, w i) * (x 0 - xStar 0) ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hstep, hx0, totalWeight_def]
    ring
  have hcoord1 : ∑ i : Fin n, w i * (x 1 - P i 1) ^ 2 =
      ∑ i : Fin n, w i * (xStar 1 - P i 1) ^ 2 + totalWeight w * (x 1 - xStar 1) ^ 2 := by
    have hstep : ∑ i : Fin n, w i * (x 1 - P i 1) ^ 2 =
        (∑ i : Fin n, w i * (xStar 1 - P i 1) ^ 2) +
          2 * (x 1 - xStar 1) * (∑ i : Fin n, w i * (xStar 1 - P i 1)) +
          (∑ i : Fin n, w i) * (x 1 - xStar 1) ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hstep, hx1, totalWeight_def]
    ring
  have hsplit : ∀ (y : EuclideanSpace ℝ (Fin 2)),
      ∑ i : Fin n, w i * ((y 0 - P i 0) ^ 2 + (y 1 - P i 1) ^ 2) =
        (∑ i : Fin n, w i * (y 0 - P i 0) ^ 2) + (∑ i : Fin n, w i * (y 1 - P i 1) ^ 2) := by
    intro y
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit x, hsplit xStar, hcoord0, hcoord1]
  ring

/-- When `0 ≤ totalWeight w` and `totalWeight w ≠ 0`, `centerOfGravity w P` is globally optimal for
the forward squared-Euclidean minisum problem. -/
theorem isForwardOptimal_centerOfGravity {w : Fin n → ℝ} (hw : 0 < totalWeight w)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsForwardOptimal minisumSqEuclidean w P (centerOfGravity w P) := by
  rw [isForwardOptimal_iff]
  intro x
  rw [minisumSqEuclidean_eq_centerOfGravity_add hw.ne' P x]
  linarith [mul_nonneg hw.le (sqEuclideanDist_nonneg x (centerOfGravity w P))]

/-- Under `0 < totalWeight w`, a point `xBar` is globally optimal for `minisumSqEuclidean w P` if
and only if `xBar = centerOfGravity w P`. -/
theorem isForwardOptimal_minisumSqEuclidean_iff_eq_centerOfGravity {w : Fin n → ℝ}
    (hw : 0 < totalWeight w) (P : Fin n → EuclideanSpace ℝ (Fin 2))
    (xBar : EuclideanSpace ℝ (Fin 2)) :
    IsForwardOptimal minisumSqEuclidean w P xBar ↔ xBar = centerOfGravity w P := by
  refine ⟨fun hopt ↦ ?_, fun heq ↦ heq ▸ isForwardOptimal_centerOfGravity hw P⟩
  have hle := (isForwardOptimal_iff.mp hopt) (centerOfGravity w P)
  rw [minisumSqEuclidean_eq_centerOfGravity_add hw.ne' P xBar] at hle
  have hprod : totalWeight w * sqEuclideanDist xBar (centerOfGravity w P) ≤ 0 := by linarith
  have hdist0 : sqEuclideanDist xBar (centerOfGravity w P) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hprod hw) (sqEuclideanDist_nonneg _ _)
  exact sqEuclideanDist_eq_zero_iff.mp hdist0

end CenterOfGravity

/-! ### 2. Linear Programming Reformulation of Squared Euclidean Cuts -/

section Linearization

variable {n : ℕ}

/-- Expanded linear cut constraint for squared Euclidean minisum comparison: quadratic
`Phat i j ^ 2` terms cancel identically. -/
theorem minisumSqEuclidean_le_iff_expanded (xBar xt : EuclideanSpace ℝ (Fin 2))
    (w : Fin n → ℝ) (Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumSqEuclidean xBar w Phat ≤ minisumSqEuclidean xt w Phat ↔
      ∑ i : Fin n, w i * (xBar 0 ^ 2 - 2 * xBar 0 * Phat i 0 +
        xBar 1 ^ 2 - 2 * xBar 1 * Phat i 1 -
        xt 0 ^ 2 + 2 * xt 0 * Phat i 0 - xt 1 ^ 2 + 2 * xt 1 * Phat i 1) ≤ 0 := by
  rw [minisumSqEuclidean_le_iff_coords]
  refine Iff.of_eq (congrArg (· ≤ 0) (Finset.sum_congr rfl fun i _ ↦ ?_))
  ring

/-- Explicit linear inequality in `(r, s)` equivalent to the squared-Euclidean cut constraint at
`Phat = modifiedPoints P r s`, proving that subproblems `(A_3^{(t)})` and `(A_4^{(t)})` are
linear programs. -/
theorem minisumSqEuclidean_le_iff_affine_shift (xBar xt : EuclideanSpace ℝ (Fin 2))
    (w : Fin n → ℝ) (P r s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumSqEuclidean xBar w (modifiedPoints P r s) ≤
        minisumSqEuclidean xt w (modifiedPoints P r s) ↔
      2 * ((xt 0 - xBar 0) * ∑ i : Fin n, w i * (r i 0 - s i 0) +
        (xt 1 - xBar 1) * ∑ i : Fin n, w i * (r i 1 - s i 1)) ≤
        ∑ i : Fin n, w i * ((xt 0 - P i 0) ^ 2 + (xt 1 - P i 1) ^ 2 -
          (xBar 0 - P i 0) ^ 2 - (xBar 1 - P i 1) ^ 2) := by
  rw [minisumSqEuclidean_le_iff_coords]
  have hid : ∑ i : Fin n, w i *
      ((xBar 0 - modifiedPoints P r s i 0) ^ 2 + (xBar 1 - modifiedPoints P r s i 1) ^ 2 -
        (xt 0 - modifiedPoints P r s i 0) ^ 2 - (xt 1 - modifiedPoints P r s i 1) ^ 2) =
      2 * ((xt 0 - xBar 0) * ∑ i : Fin n, w i * (r i 0 - s i 0) +
        (xt 1 - xBar 1) * ∑ i : Fin n, w i * (r i 1 - s i 1)) -
        ∑ i : Fin n, w i * ((xt 0 - P i 0) ^ 2 + (xt 1 - P i 1) ^ 2 -
          (xBar 0 - P i 0) ^ 2 - (xBar 1 - P i 1) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      modifiedPoints_coord]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hid, sub_nonpos]

end Linearization

/-! ### 3. Universal Feasibility vs. Variable-Weight Convex-Hull Obstruction -/

section FeasibilityAndConvexHull

variable {n : ℕ}

/-- For any client configuration `P`, nonnegative weights `w`, target point `xBar`, and
nonnegative distance kernel `d` vanishing on the diagonal, collocating all clients at
`fun _ ↦ xBar` via `(posShift, negShift)` is feasible for the variable-coordinate inverse
minisum problem. -/
theorem minisumObj_isInverseFeasible_const
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd0 : ∀ x, d x x = 0) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (xBar : EuclideanSpace ℝ (Fin 2)) :
    IsInverseFeasible (minisumObj d) w P xBar (fun _ ↦ xBar)
      (posShift P (fun _ ↦ xBar)) (negShift P (fun _ ↦ xBar)) := by
  refine IsInverseFeasible.posShift_negShift (isForwardOptimal_iff.mpr fun x ↦ ?_)
  have hzero : minisumObj d xBar w (fun _ ↦ xBar) = 0 := by
    simp [minisumObj_apply, hd0]
  rw [hzero]
  exact minisumObj_nonneg hd_nonneg hw x (fun _ ↦ xBar)

private lemma minisumObj_isInverseFeasible_eq
    {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → (Fin n → ℝ) → (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hf : f = minisumObj d)
    (hd0 : ∀ x, d x x = 0) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (xBar : EuclideanSpace ℝ (Fin 2)) :
    IsInverseFeasible f w P xBar (fun _ ↦ xBar)
      (posShift P (fun _ ↦ xBar)) (negShift P (fun _ ↦ xBar)) := by
  subst hf
  exact minisumObj_isInverseFeasible_const hd0 hd_nonneg hw P xBar

/-- Every target point `xBar` is configuration-feasible for the variable-coordinate inverse
minisum problem under the squared Euclidean norm. -/
theorem minisumSqEuclidean_isConfigInverseFeasible {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (xBar : EuclideanSpace ℝ (Fin 2)) :
    IsConfigInverseFeasible minisumSqEuclidean w P xBar (fun _ ↦ xBar) :=
  isConfigInverseFeasible_iff_exists.mpr ⟨_, _, minisumObj_isInverseFeasible_eq
    (funext fun x ↦ funext fun w' ↦ funext fun P' ↦ minisumSqEuclidean_def x w' P')
    sqEuclideanDist_self sqEuclideanDist_nonneg hw P xBar⟩

/-- Every target point `xBar` is configuration-feasible for the variable-coordinate inverse
minisum problem under the Euclidean norm. -/
theorem minisumEuclidean_isConfigInverseFeasible {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (xBar : EuclideanSpace ℝ (Fin 2)) :
    IsConfigInverseFeasible minisumEuclidean w P xBar (fun _ ↦ xBar) :=
  isConfigInverseFeasible_iff_exists.mpr ⟨_, _, minisumObj_isInverseFeasible_eq
    (funext fun x ↦ funext fun w' ↦ funext fun P' ↦ minisumEuclidean_def x w' P')
    dist_self (fun _ _ ↦ dist_nonneg) hw P xBar⟩

/-- Every target point `xBar` is configuration-feasible for the variable-coordinate inverse
minisum problem under the rectilinear norm. -/
theorem minisumRectilinear_isConfigInverseFeasible {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (xBar : EuclideanSpace ℝ (Fin 2)) :
    IsConfigInverseFeasible minisumRectilinear w P xBar (fun _ ↦ xBar) :=
  isConfigInverseFeasible_iff_exists.mpr ⟨_, _, minisumObj_isInverseFeasible_eq
    (funext fun x ↦ funext fun w' ↦ funext fun P' ↦ minisumRectilinear_def x w' P')
    rectilinearDist_self rectilinearDist_nonneg hw P xBar⟩

private lemma exists_strict_descent_dir_of_notMem_convexHull
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) {xBar : EuclideanSpace ℝ (Fin 2)}
    (hx : xBar ∉ convexHull ℝ (Set.range P)) :
    ∃ v : EuclideanSpace ℝ (Fin 2), ∀ i : Fin n, 0 < inner ℝ v (P i - xBar) := by
  have hclosed : IsClosed (convexHull ℝ (Set.range P)) :=
    (Set.finite_range P).isClosed_convexHull ℝ
  obtain ⟨f, _, hfx, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hx
  let v : EuclideanSpace ℝ (Fin 2) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
  refine ⟨v, fun i ↦ ?_⟩
  have hmem : P i ∈ convexHull ℝ (Set.range P) := subset_convexHull ℝ _ ⟨i, rfl⟩
  have hlt : f xBar < f (P i) := hfx.trans (hfu (P i) hmem)
  have hinner : inner ℝ v (P i - xBar) = f (P i) - f xBar := by
    rw [inner_sub_right, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  linarith

/-- Variable-weight convex-hull obstruction in the planar Fermat–Weber problem: if `xBar` does
not lie in `convexHull ℝ (Set.range P)`, then for EVERY nonnegative weight vector `w` with
`0 < totalWeight w`, `xBar` is NOT forward-optimal for `minisumEuclidean`. -/
theorem not_isForwardOptimal_minisumEuclidean_of_notMem_convexHull
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) {xBar : EuclideanSpace ℝ (Fin 2)}
    (hx : xBar ∉ convexHull ℝ (Set.range P)) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwsum : 0 < totalWeight w) :
    ¬ IsForwardOptimal minisumEuclidean w P xBar := by
  obtain ⟨v, hv⟩ := exists_strict_descent_dir_of_notMem_convexHull P hx
  have hv_ne : v ≠ 0 := by
    rintro rfl
    have hn : 0 < n := by
      by_contra h0
      simp only [not_lt, Nat.le_zero] at h0
      subst h0
      simp [totalWeight_def] at hwsum
    simpa using hv ⟨0, hn⟩
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hex : ∀ i : Fin n,
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ dist (xBar + t • v) (P i) < dist xBar (P i) := by
    intro i
    let t : ℝ := min (1 / 2) (inner ℝ v (P i - xBar) / ‖v‖ ^ 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (hv i) hv2)
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨t, ht_pos, ht_lt1, ?_⟩
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm]
    have hdiff : xBar + t • v - P i = (xBar - P i) + t • v := by abel
    rw [hdiff, @norm_add_sq_real]
    have hneg : inner ℝ (xBar - P i) v = -inner ℝ v (P i - xBar) := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    rw [inner_smul_right, hneg, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
    have hle : t * ‖v‖ ^ 2 ≤ inner ℝ v (P i - xBar) :=
      (le_div_iff₀ hv2).mp (min_le_right _ _)
    nlinarith [hv i]
  choose t ht_pos _ ht_lt using hex
  have hfin : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [totalWeight_def, hemp] at hwsum
  let tMin := Finset.univ.inf' hfin t
  have htMin_pos : 0 < tMin := (Finset.lt_inf'_iff hfin).mpr fun i _ ↦ ht_pos i
  have hstep_lt : ∀ i : Fin n, dist (xBar + tMin • v) (P i) < dist xBar (P i) := by
    intro i
    have htMin_le : tMin ≤ t i := Finset.inf'_le t (Finset.mem_univ i)
    rcases eq_or_lt_of_le htMin_le with heq | hlt
    · rw [heq]
      exact ht_lt i
    · have hconv : xBar + tMin • v =
          (1 - tMin / t i) • xBar + (tMin / t i) • (xBar + t i • v) := by
        have hti : t i ≠ 0 := (ht_pos i).ne'
        rw [smul_add, smul_smul, div_mul_cancel₀ _ hti]
        module
      have ha : 0 ≤ 1 - tMin / t i := sub_nonneg.mpr ((div_le_one (ht_pos i)).mpr htMin_le)
      have hb : 0 < tMin / t i := div_pos htMin_pos (ht_pos i)
      have hab : (1 - tMin / t i) + tMin / t i = 1 := sub_add_cancel _ _
      calc dist (xBar + tMin • v) (P i)
          = ‖((1 - tMin / t i) • xBar + (tMin / t i) • (xBar + t i • v)) - P i‖ := by
              rw [hconv, dist_eq_norm]
        _ = ‖(1 - tMin / t i) • (xBar - P i) + (tMin / t i) • ((xBar + t i • v) - P i)‖ := by
              congr 1
              rw [← hab]
              module
        _ ≤ ‖(1 - tMin / t i) • (xBar - P i)‖ + ‖(tMin / t i) • ((xBar + t i • v) - P i)‖ :=
              norm_add_le _ _
        _ = (1 - tMin / t i) * dist xBar (P i) + (tMin / t i) * dist (xBar + t i • v) (P i) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb.le,
                dist_eq_norm, dist_eq_norm]
        _ < (1 - tMin / t i) * dist xBar (P i) + (tMin / t i) * dist xBar (P i) := by
              linarith [mul_lt_mul_of_pos_left (ht_lt i) hb]
        _ = dist xBar (P i) := by ring
  intro hopt
  have hle := (isForwardOptimal_iff.mp hopt) (xBar + tMin • v)
  rw [minisumEuclidean_apply, minisumEuclidean_apply] at hle
  have hstrict : ∑ i : Fin n, w i * dist (xBar + tMin • v) (P i) <
      ∑ i : Fin n, w i * dist xBar (P i) := by
    refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hstep_lt i).le (hw i)) ?_
    have hpos_i : ∃ i ∈ Finset.univ, 0 < w i := by
      by_contra hall
      push Not at hall
      have hzero : totalWeight w ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i (Finset.mem_univ i)
      linarith
    obtain ⟨i₀, hi₀, hwi₀⟩ := hpos_i
    exact ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hstep_lt i₀) hwi₀⟩
  linarith

/-- Variable-weight convex-hull obstruction under the squared Euclidean norm: if `xBar` does not
lie in `convexHull ℝ (Set.range P)` and `w` is nonnegative with `0 < totalWeight w`, then `xBar` is
NOT forward-optimal for `minisumSqEuclidean`. -/
theorem not_isForwardOptimal_minisumSqEuclidean_of_notMem_convexHull
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) {xBar : EuclideanSpace ℝ (Fin 2)}
    (hx : xBar ∉ convexHull ℝ (Set.range P)) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hwsum : 0 < totalWeight w) :
    ¬ IsForwardOptimal minisumSqEuclidean w P xBar := by
  rw [isForwardOptimal_minisumSqEuclidean_iff_eq_centerOfGravity hwsum]
  intro heq
  apply hx
  rw [heq, centerOfGravity_def]
  have hcm : (Finset.univ : Finset (Fin n)).centerMass w P ∈ convexHull ℝ (Set.range P) :=
    Finset.centerMass_mem_convexHull _ (fun i _ ↦ hw i) hwsum fun i _ ↦ ⟨i, rfl⟩
  simpa only [Finset.centerMass, totalWeight_def] using hcm

/-- Variable-weight bounding-box obstruction under the rectilinear norm: if `xBar` lies outside
the coordinatewise bounding box `[inf (P · 0), sup (P · 0)] × [inf (P · 1), sup (P · 1)]`
(contained in the complement of `convexHull`), and `w` is nonnegative with `0 < totalWeight w`,
then `xBar` is NOT forward-optimal for `minisumRectilinear`. -/
theorem not_isForwardOptimal_minisumRectilinear_of_notMem_box
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) {xBar : EuclideanSpace ℝ (Fin 2)}
    (hx : (∀ i : Fin n, P i 0 < xBar 0) ∨ (∀ i : Fin n, xBar 0 < P i 0) ∨
      (∀ i : Fin n, P i 1 < xBar 1) ∨ (∀ i : Fin n, xBar 1 < P i 1))
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hwsum : 0 < totalWeight w) :
    ¬ IsForwardOptimal minisumRectilinear w P xBar := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [totalWeight_def, hemp] at hwsum
  have hpos_i : ∃ i₀ : Fin n, 0 < w i₀ := by
    by_contra hall
    push Not at hall
    have hzero : totalWeight w ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  obtain ⟨i₀, hwi₀⟩ := hpos_i
  intro hopt
  have strict_drop : ∀ (y : EuclideanSpace ℝ (Fin 2)),
      (∀ i, rectilinearDist y (P i) < rectilinearDist xBar (P i)) → False := by
    intro y hy
    have hle := (isForwardOptimal_iff.mp hopt) y
    rw [minisumRectilinear_apply, minisumRectilinear_apply] at hle
    have hstrict : ∑ i : Fin n, w i * rectilinearDist y (P i) <
        ∑ i : Fin n, w i * rectilinearDist xBar (P i) :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hy i).le (hw i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hy i₀) hwi₀⟩
    linarith
  rcases hx with hgt0 | hlt0 | hgt1 | hlt1
  · let M := Finset.univ.sup' hne (fun i : Fin n ↦ P i 0)
    have hM_ge : ∀ i, P i 0 ≤ M :=
      fun i ↦ Finset.le_sup' (fun i : Fin n ↦ P i 0) (Finset.mem_univ i)
    obtain ⟨j, _, hjM⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin n ↦ P i 0)
    have hM_lt : M < xBar 0 := by
      change (Finset.univ.sup' hne fun i : Fin n ↦ P i 0) < xBar 0
      rw [hjM]
      exact hgt0 j
    refine strict_drop (planePt M (xBar 1)) fun i ↦ ?_
    rw [rectilinearDist_def, rectilinearDist_def, planePt_zero, planePt_one]
    rw [abs_of_nonneg (sub_nonneg.mpr (hM_ge i)), abs_of_pos (sub_pos.mpr (hgt0 i))]
    linarith
  · let m := Finset.univ.inf' hne (fun i : Fin n ↦ P i 0)
    have hm_le : ∀ i, m ≤ P i 0 :=
      fun i ↦ Finset.inf'_le (fun i : Fin n ↦ P i 0) (Finset.mem_univ i)
    obtain ⟨j, _, hjm⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin n ↦ P i 0)
    have hm_gt : xBar 0 < m := by
      change xBar 0 < Finset.univ.inf' hne fun i : Fin n ↦ P i 0
      rw [hjm]
      exact hlt0 j
    refine strict_drop (planePt m (xBar 1)) fun i ↦ ?_
    rw [rectilinearDist_def, rectilinearDist_def, planePt_zero, planePt_one]
    rw [abs_of_nonpos (sub_nonpos.mpr (hm_le i)), abs_of_neg (sub_neg.mpr (hlt0 i))]
    linarith
  · let M := Finset.univ.sup' hne (fun i : Fin n ↦ P i 1)
    have hM_ge : ∀ i, P i 1 ≤ M :=
      fun i ↦ Finset.le_sup' (fun i : Fin n ↦ P i 1) (Finset.mem_univ i)
    obtain ⟨j, _, hjM⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin n ↦ P i 1)
    have hM_lt : M < xBar 1 := by
      change (Finset.univ.sup' hne fun i : Fin n ↦ P i 1) < xBar 1
      rw [hjM]
      exact hgt1 j
    refine strict_drop (planePt (xBar 0) M) fun i ↦ ?_
    rw [rectilinearDist_def, rectilinearDist_def, planePt_zero, planePt_one]
    rw [abs_of_nonneg (sub_nonneg.mpr (hM_ge i)), abs_of_pos (sub_pos.mpr (hgt1 i))]
    linarith
  · let m := Finset.univ.inf' hne (fun i : Fin n ↦ P i 1)
    have hm_le : ∀ i, m ≤ P i 1 :=
      fun i ↦ Finset.inf'_le (fun i : Fin n ↦ P i 1) (Finset.mem_univ i)
    obtain ⟨j, _, hjm⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin n ↦ P i 1)
    have hm_gt : xBar 1 < m := by
      change xBar 1 < Finset.univ.inf' hne fun i : Fin n ↦ P i 1
      rw [hjm]
      exact hlt1 j
    refine strict_drop (planePt (xBar 0) m) fun i ↦ ?_
    rw [rectilinearDist_def, rectilinearDist_def, planePt_zero, planePt_one]
    rw [abs_of_nonpos (sub_nonpos.mpr (hm_le i)), abs_of_neg (sub_neg.mpr (hlt1 i))]
    linarith

end FeasibilityAndConvexHull

/-! ### 4. Complete Analysis of Example 4.1 (, Table `\ref{inst1}`) -/

section Example41

/-- Four-point initial client configuration `(1, 0), (-5, 3), (7, 2), (0, -1/2)` in the plane. -/
noncomputable def ex1Points : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => planePt 1 0
  | 1 => planePt (-5) 3
  | 2 => planePt 7 2
  | 3 => planePt 0 (-1 / 2)

/-- Client weights `(6, 3, 1, 2)` (total weight `12`) for the four-point planar instance. -/
def ex1Weights : Fin 4 → ℝ
  | 0 => 6
  | 1 => 3
  | 2 => 1
  | 3 => 2

/-- Unit positive shift costs `cPlus` for the four-point planar instance. -/
noncomputable def ex1CPlus : Fin 4 → Fin 2 → ℝ
  | 0, 0 => √2
  | 0, 1 => 5
  | 1, 0 => 7
  | 1, 1 => 3
  | 2, 0 => 1
  | 2, 1 => 2
  | 3, 0 => 2
  | 3, 1 => 1

/-- Unit negative shift costs `cMinus` for the four-point planar instance. -/
def ex1CMinus : Fin 4 → Fin 2 → ℝ
  | 0, 0 => 1
  | 0, 1 => 6
  | 1, 0 => 4
  | 1, 1 => 2
  | 2, 0 => 4
  | 2, 1 => 4
  | 3, 0 => 4
  | 3, 1 => 1

/-- Target facility location `xBar = (0, 1)` for the four-point planar instance. -/
noncomputable def ex1XBar : EuclideanSpace ℝ (Fin 2) := planePt 0 1

/-- Exact global-minimum configuration for the four-point squared-Euclidean inverse instance:
`P₀` moves to `(4/3, 0)` and `P₃` moves to `(0, 1/2)`. -/
noncomputable def ex1OptConfig : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => planePt (4 / 3) 0
  | 1 => planePt (-5) 3
  | 2 => planePt 7 2
  | 3 => planePt 0 (1 / 2)

/-- Total client weight of the four-point planar instance equals `12`. -/
theorem ex1_totalWeight : totalWeight ex1Weights = 12 := by
  rw [totalWeight_def, Fin.sum_univ_four]
  norm_num [ex1Weights]

/-- Initial center of gravity for the four-point planar instance equals `(-1 / 6, 5 / 6)`. -/
theorem ex1_centerOfGravity :
    centerOfGravity ex1Weights ex1Points = planePt (-1 / 6) (5 / 6) := by
  rw [centerOfGravity_eq_planePt, ex1_totalWeight, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [ex1Weights, ex1Points, planePt_zero, planePt_one]
  norm_num

/-- Center of gravity of `ex1OptConfig` equals the target `ex1XBar = (0, 1)`. -/
theorem ex1OptConfig_centerOfGravity :
    centerOfGravity ex1Weights ex1OptConfig = ex1XBar := by
  rw [centerOfGravity_eq_planePt, ex1_totalWeight, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [ex1Weights, ex1OptConfig, ex1XBar, planePt_zero, planePt_one]
  norm_num

/-- Exact minimum configuration cost of `ex1OptConfig` from `ex1Points` equals `√2 / 3 + 1`
(numerically `≈ 1.4714045...`). -/
theorem ex1OptConfig_minConfigCost :
    minConfigCost ex1CPlus ex1CMinus ex1Points ex1OptConfig = √2 / 3 + 1 := by
  rw [minConfigCost_eq_sum, Fin.sum_univ_four]
  simp only [ex1CPlus, ex1CMinus, ex1Points, ex1OptConfig, planePt_zero, planePt_one]
  norm_num
  ring

private lemma ex1CPlus_nonneg (i : Fin 4) (j : Fin 2) : 0 ≤ ex1CPlus i j := by
  fin_cases i <;> fin_cases j <;> simp only [ex1CPlus] <;> positivity

private lemma ex1CMinus_nonneg (i : Fin 4) (j : Fin 2) : 0 ≤ ex1CMinus i j := by
  fin_cases i <;> fin_cases j <;> norm_num [ex1CMinus]

/-- Exact global optimality of `ex1OptConfig` for the squared-Euclidean inverse minisum problem of
the four-point planar instance, achieving optimal cost `√2 / 3 + 1`. -/
theorem ex1OptConfig_isConfigInverseOptimal :
    IsConfigInverseOptimal minisumSqEuclidean ex1CPlus ex1CMinus ex1Weights ex1Points ex1XBar
      ex1OptConfig := by
  rw [isConfigInverseOptimal_iff_minConfigCost
    (fun i j ↦ add_nonneg (ex1CPlus_nonneg i j) (ex1CMinus_nonneg i j))]
  refine ⟨?_, fun P' hP' ↦ ?_⟩
  · rw [isForwardOptimal_minisumSqEuclidean_iff_eq_centerOfGravity (by norm_num [ex1_totalWeight])]
    exact ex1OptConfig_centerOfGravity.symm
  · have hcog : ex1XBar = centerOfGravity ex1Weights P' :=
      (isForwardOptimal_minisumSqEuclidean_iff_eq_centerOfGravity
        (by norm_num [ex1_totalWeight]) P' ex1XBar).mp hP'
    have hx0 : ∑ i : Fin 4, ex1Weights i * P' i 0 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcog
      rw [ex1XBar, planePt_zero, centerOfGravity_zero, ex1_totalWeight] at h
      linarith
    have hx1 : ∑ i : Fin 4, ex1Weights i * P' i 1 = 12 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcog
      rw [ex1XBar, planePt_one, centerOfGravity_one, ex1_totalWeight] at h
      linarith
    have hsum_dx :
        6 * (P' 0 0 - 1) + 3 * (P' 1 0 - (-5)) + 1 * (P' 2 0 - 7) + 2 * (P' 3 0 - 0) = 2 := by
      rw [Fin.sum_univ_four] at hx0
      simp only [ex1Weights] at hx0
      linarith
    have hsum_dy :
        6 * (P' 0 1 - 0) + 3 * (P' 1 1 - 3) + 1 * (P' 2 1 - 2) + 2 * (P' 3 1 - (-1 / 2)) = 2 := by
      rw [Fin.sum_univ_four] at hx1
      simp only [ex1Weights] at hx1
      linarith
    have hsq6 : √2 / 6 ≤ 1 := by
      have hsq : √2 ≤ 6 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      linarith
    have hsq_pos : 0 ≤ √2 / 6 := div_nonneg (Real.sqrt_nonneg 2) (by norm_num)
    have hbound0 : √2 / 3 ≤
        √2 * max (P' 0 0 - 1) 0 + 7 * max (P' 1 0 - (-5)) 0 +
          1 * max (P' 2 0 - 7) 0 + 2 * max (P' 3 0 - 0) 0 := by
      have ha : √2 * (P' 0 0 - 1) ≤ √2 * max (P' 0 0 - 1) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg 2)
      have hb1 : (√2 / 6) * (3 * (P' 1 0 - (-5))) ≤ (√2 / 6) * (3 * max (P' 1 0 - (-5)) 0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
          hsq_pos
      have hb : (√2 / 6) * (3 * (P' 1 0 - (-5))) ≤ 7 * max (P' 1 0 - (-5)) 0 := by
        have hpos : 0 ≤ max (P' 1 0 - (-5)) 0 := le_max_right _ _
        nlinarith [hb1, hsq6]
      have hc1 : (√2 / 6) * (1 * (P' 2 0 - 7)) ≤ (√2 / 6) * max (P' 2 0 - 7) 0 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_left (le_max_left _ _) hsq_pos
      have hc : (√2 / 6) * (1 * (P' 2 0 - 7)) ≤ 1 * max (P' 2 0 - 7) 0 := by
        have hpos : 0 ≤ max (P' 2 0 - 7) 0 := le_max_right _ _
        nlinarith [hc1, hsq6]
      have hd1 : (√2 / 6) * (2 * (P' 3 0 - 0)) ≤ (√2 / 6) * (2 * max (P' 3 0 - 0) 0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
          hsq_pos
      have hd : (√2 / 6) * (2 * (P' 3 0 - 0)) ≤ 2 * max (P' 3 0 - 0) 0 := by
        have hpos : 0 ≤ max (P' 3 0 - 0) 0 := le_max_right _ _
        nlinarith [hd1, hsq6]
      nlinarith
    have hbound1 : 1 ≤
        5 * max (P' 0 1 - 0) 0 + 3 * max (P' 1 1 - 3) 0 +
          2 * max (P' 2 1 - 2) 0 + 1 * max (P' 3 1 - (-1 / 2)) 0 := by
      have h0 : P' 0 1 - 0 ≤ max (P' 0 1 - 0) 0 := le_max_left _ _
      have h1 : P' 1 1 - 3 ≤ max (P' 1 1 - 3) 0 := le_max_left _ _
      have h2 : P' 2 1 - 2 ≤ max (P' 2 1 - 2) 0 := le_max_left _ _
      have h3 : P' 3 1 - (-1 / 2) ≤ max (P' 3 1 - (-1 / 2)) 0 := le_max_left _ _
      have ha : (1 / 2 : ℝ) * (6 * (P' 0 1 - 0)) ≤ 5 * max (P' 0 1 - 0) 0 := by
        have hpos : 0 ≤ max (P' 0 1 - 0) 0 := le_max_right _ _
        linarith
      have hb : (1 / 2 : ℝ) * (3 * (P' 1 1 - 3)) ≤ 3 * max (P' 1 1 - 3) 0 := by
        have hpos : 0 ≤ max (P' 1 1 - 3) 0 := le_max_right _ _
        linarith
      have hc : (1 / 2 : ℝ) * (1 * (P' 2 1 - 2)) ≤ 2 * max (P' 2 1 - 2) 0 := by
        have hpos : 0 ≤ max (P' 2 1 - 2) 0 := le_max_right _ _
        linarith
      have hd : (1 / 2 : ℝ) * (2 * (P' 3 1 - (-1 / 2))) ≤ 1 * max (P' 3 1 - (-1 / 2)) 0 := by
        have hpos : 0 ≤ max (P' 3 1 - (-1 / 2)) 0 := le_max_right _ _
        linarith
      linarith
    rw [ex1OptConfig_minConfigCost, minConfigCost_eq_sum, Fin.sum_univ_four]
    simp only [ex1CPlus, ex1CMinus, ex1Points, planePt_zero, planePt_one]
    have hm00 : 0 ≤ 1 * max (1 - P' 0 0) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
    have hm01 : 0 ≤ 6 * max (0 - P' 0 1) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
    have hm10 : 0 ≤ 4 * max (-5 - P' 1 0) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
    have hm11 : 0 ≤ 2 * max (3 - P' 1 1) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
    have hm20 : 0 ≤ 4 * max (7 - P' 2 0) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
    have hm21 : 0 ≤ 4 * max (2 - P' 2 1) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
    have hm30 : 0 ≤ 4 * max (0 - P' 3 0) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
    have hm31 : 0 ≤ 1 * max (-1 / 2 - P' 3 1) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
    linarith

/-- Initial forward optimal solution of the four-point planar instance under the rectilinear norm
is `planePt 1 0`. -/
theorem ex1_isForwardOptimal_rectilinear :
    IsForwardOptimal minisumRectilinear ex1Weights ex1Points (planePt 1 0) := by
  rw [isForwardOptimal_iff]
  intro x
  rw [minisumRectilinear_eq_coords, minisumRectilinear_eq_coords]
  simp only [Fin.sum_univ_four, ex1Weights, ex1Points, planePt_zero, planePt_one, sub_zero]
  norm_num
  have hx : 26 ≤ 6 * |x 0 - 1| + 3 * |x 0 + 5| + |x 0 - 7| + 2 * |x 0| := by
    have h1a : -(x 0 - 1) ≤ |x 0 - 1| := neg_le_abs _
    have h1b : x 0 - 1 ≤ |x 0 - 1| := le_abs_self _
    have h5b : x 0 + 5 ≤ |x 0 + 5| := le_abs_self _
    have h7a : -(x 0 - 7) ≤ |x 0 - 7| := neg_le_abs _
    have h0b : x 0 ≤ |x 0| := le_abs_self _
    linarith [h1a, h1b, h5b, h7a, h0b]
  have hy : 12 ≤ 6 * |x 1| + 3 * |x 1 - 3| + |x 1 - 2| + 2 * |x 1 + 1 / 2| := by
    have h0a : -x 1 ≤ |x 1| := neg_le_abs _
    have h0b : x 1 ≤ |x 1| := le_abs_self _
    have h3a : -(x 1 - 3) ≤ |x 1 - 3| := neg_le_abs _
    have h2a : -(x 1 - 2) ≤ |x 1 - 2| := neg_le_abs _
    have hhb : x 1 + 1 / 2 ≤ |x 1 + 1 / 2| := le_abs_self _
    linarith [h0a, h0b, h3a, h2a, hhb]
  linarith

end Example41

end Papers.arxiv_2503_07016
