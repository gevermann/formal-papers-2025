module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, Filip Chudy, "Fast subdivision
   of Bézier curves", arXiv:2509.15691 (v3), https://arxiv.org/abs/2509.15691. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BezierCurve
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Polynomial.Bernstein
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Bézier Curves, de Casteljau Algorithm, and Curve Subdivision

Formalization under standard Lean axioms of the foundational definitions and results on
Bernstein basis polynomials, polynomial Bézier curves in Euclidean space, the de Casteljau
evaluation and subdivision table, and left/right Bézier curve subdivision (with the de Casteljau
straight-line arithmetic circuits formalized in `Papers/arxiv_2509_15691/DeCasteljauCircuit.lean`):

1. **Bernstein basis polynomials**:
   `bernsteinBasis`, `bernsteinBasis_def`, `bernsteinBasis_apply`, `bernsteinBasis_eq_zero_of_lt`,
   `bernsteinBasis_eval_zero`, `bernsteinBasis_eval_one`, `bernsteinBasis_one_sub`,
   `bernsteinBasis_nonneg`, `bernsteinBasis_pos`, `sum_bernsteinBasis`,
   `bernsteinBasis_recurrence`, and `bernsteinBasis_recurrence_pos`.
2. **Polynomial Bézier curves**:
   `bezierCurve`, `bezierCurve_def`, `bezierCurve_apply`, `bezierCurve_coord`,
   `continuous_bezierCurve`, `bezierCurve_zero`, and `bezierCurve_one`.
3. **The de Casteljau algorithm**:
   `deCasteljauPoint`, `deCasteljauPoint_zero`, `deCasteljauPoint_succ`,
   `deCasteljauPoint_eq_sum`, and `deCasteljauPoint_top_eq_bezierCurve`.
4. **Left and right Bézier curve subdivision**:
   `leftSubdivisionControlPoints`, `leftSubdivisionControlPoints_def`,
   `leftSubdivisionControlPoints_apply`, `leftSubdivisionCurve`, `leftSubdivisionCurve_def`,
   `leftSubdivisionCurve_apply`, `leftSubdivisionCurve_eq`, `image_leftSubdivisionCurve_Icc`,
   `leftSubdivisionControlPoints_eq_deCasteljau`, `rightSubdivisionControlPoints`,
   `rightSubdivisionControlPoints_def`, `rightSubdivisionControlPoints_apply`,
   `rightSubdivisionCurve`, `rightSubdivisionCurve_def`, `rightSubdivisionCurve_apply`,
   `rightSubdivisionControlPoints_eq_deCasteljau`,
   `rightSubdivisionControlPoints_eq_leftSubdivision_rev`, `rightSubdivisionCurve_eq`, and
   `image_rightSubdivisionCurve_Icc`.

## Main declarations

- `Papers.arxiv_2509_15691.bernsteinBasis`,
  `Papers.arxiv_2509_15691.bernsteinBasis_def`,
  `Papers.arxiv_2509_15691.bernsteinBasis_apply`,
  `Papers.arxiv_2509_15691.bernsteinBasis_eq_zero_of_lt`,
  `Papers.arxiv_2509_15691.bernsteinBasis_eval_zero`,
  `Papers.arxiv_2509_15691.bernsteinBasis_eval_one`,
  `Papers.arxiv_2509_15691.bernsteinBasis_one_sub`,
  `Papers.arxiv_2509_15691.bernsteinBasis_nonneg`,
  `Papers.arxiv_2509_15691.bernsteinBasis_pos`,
  `Papers.arxiv_2509_15691.sum_bernsteinBasis`,
  `Papers.arxiv_2509_15691.bernsteinBasis_recurrence`,
  `Papers.arxiv_2509_15691.bernsteinBasis_recurrence_pos`
- `Papers.arxiv_2509_15691.bezierCurve`,
  `Papers.arxiv_2509_15691.bezierCurve_def`,
  `Papers.arxiv_2509_15691.bezierCurve_apply`,
  `Papers.arxiv_2509_15691.bezierCurve_coord`,
  `Papers.arxiv_2509_15691.continuous_bezierCurve`,
  `Papers.arxiv_2509_15691.bezierCurve_zero`,
  `Papers.arxiv_2509_15691.bezierCurve_one`
- `Papers.arxiv_2509_15691.deCasteljauPoint`,
  `Papers.arxiv_2509_15691.deCasteljauPoint_zero`,
  `Papers.arxiv_2509_15691.deCasteljauPoint_succ`,
  `Papers.arxiv_2509_15691.deCasteljauPoint_eq_sum`,
  `Papers.arxiv_2509_15691.deCasteljauPoint_top_eq_bezierCurve`
- `Papers.arxiv_2509_15691.leftSubdivisionControlPoints`,
  `Papers.arxiv_2509_15691.leftSubdivisionControlPoints_def`,
  `Papers.arxiv_2509_15691.leftSubdivisionControlPoints_apply`,
  `Papers.arxiv_2509_15691.leftSubdivisionCurve`,
  `Papers.arxiv_2509_15691.leftSubdivisionCurve_def`,
  `Papers.arxiv_2509_15691.leftSubdivisionCurve_apply`,
  `Papers.arxiv_2509_15691.leftSubdivisionCurve_eq`,
  `Papers.arxiv_2509_15691.image_leftSubdivisionCurve_Icc`,
  `Papers.arxiv_2509_15691.leftSubdivisionControlPoints_eq_deCasteljau`,
  `Papers.arxiv_2509_15691.rightSubdivisionControlPoints`,
  `Papers.arxiv_2509_15691.rightSubdivisionControlPoints_def`,
  `Papers.arxiv_2509_15691.rightSubdivisionControlPoints_apply`,
  `Papers.arxiv_2509_15691.rightSubdivisionCurve`,
  `Papers.arxiv_2509_15691.rightSubdivisionCurve_def`,
  `Papers.arxiv_2509_15691.rightSubdivisionCurve_apply`,
  `Papers.arxiv_2509_15691.rightSubdivisionControlPoints_eq_deCasteljau`,
  `Papers.arxiv_2509_15691.rightSubdivisionControlPoints_eq_leftSubdivision_rev`,
  `Papers.arxiv_2509_15691.rightSubdivisionCurve_eq`,
  `Papers.arxiv_2509_15691.image_rightSubdivisionCurve_Icc`

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Section 1, Eqs. (1.1)–(1.2):
  `bernsteinBasis`, `bezierCurve`, and their basic algebraic and analytic properties.
- Section 1, Eq. (1.3), Table 1.1:
  `deCasteljauPoint`, `deCasteljauPoint_eq_sum`, `deCasteljauPoint_top_eq_bezierCurve`.
- Section 2, Eqs. (2.1)–(2.2), Problem 2.1, and Section 4, Remark 4.2:
  `leftSubdivisionControlPoints`, `leftSubdivisionCurve`, `leftSubdivisionCurve_eq`,
  `image_leftSubdivisionCurve_Icc`, `leftSubdivisionControlPoints_eq_deCasteljau`,
  `rightSubdivisionControlPoints`, `rightSubdivisionCurve`,
  `rightSubdivisionControlPoints_eq_deCasteljau`,
  `rightSubdivisionControlPoints_eq_leftSubdivision_rev`, `rightSubdivisionCurve_eq`, and
  `image_rightSubdivisionCurve_Icc`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15691

/-! ### Bernstein Basis Polynomials -/

/-- The `i`-th Bernstein basis polynomial $B_i^n(t) = \binom{n}{i} t^i (1 - t)^{n - i}$ of degree
`n` evaluated at `t : ℝ` (vanishing when `n < i`). -/
public noncomputable abbrev bernsteinBasis : ℕ → ℕ → ℝ → ℝ :=
  NumericalAnalysis.bezierBasis

/-- Definitional unfolding of `bernsteinBasis`. -/
theorem bernsteinBasis_def (n i : ℕ) (t : ℝ) :
    bernsteinBasis n i t = (bernsteinPolynomial ℝ n i).eval t :=
  congrFun (NumericalAnalysis.bezierBasis_def n i) t

/-- Explicit binomial product expansion of `bernsteinBasis n i t`. -/
@[grind =]
theorem bernsteinBasis_apply (n i : ℕ) (t : ℝ) :
    bernsteinBasis n i t = (n.choose i : ℝ) * t ^ i * (1 - t) ^ (n - i) :=
  NumericalAnalysis.bezierBasis_apply n i t

/-- Vanishing of `bernsteinBasis n i t` when the index `i` exceeds the degree `n`. -/
@[grind =]
theorem bernsteinBasis_eq_zero_of_lt {n i : ℕ} (h : n < i) (t : ℝ) :
    bernsteinBasis n i t = 0 :=
  NumericalAnalysis.bezierBasis_eq_zero_of_lt h t

/-- Evaluation of `bernsteinBasis n i` at `t = 0`. -/
@[grind =]
theorem bernsteinBasis_eval_zero (n i : ℕ) :
    bernsteinBasis n i 0 = if i = 0 then 1 else 0 := by
  rw [bernsteinBasis_def, bernsteinPolynomial.eval_at_0]

/-- Evaluation of `bernsteinBasis n i` at `t = 1`. -/
@[grind =]
theorem bernsteinBasis_eval_one (n i : ℕ) :
    bernsteinBasis n i 1 = if i = n then 1 else 0 := by
  rw [bernsteinBasis_def, bernsteinPolynomial.eval_at_1]

/-- Reflection symmetry $B_{n - i}^n(1 - t) = B_i^n(t)$ for `i ≤ n`. -/
theorem bernsteinBasis_one_sub {n i : ℕ} (hin : i ≤ n) (t : ℝ) :
    bernsteinBasis n (n - i) (1 - t) = bernsteinBasis n i t := by
  rw [bernsteinBasis_def, bernsteinBasis_def]
  exact Polynomial.bernsteinPolynomial_eval_one_sub hin t

/-- Nonnegativity of `bernsteinBasis n i t` on `[0, 1]`. -/
theorem bernsteinBasis_nonneg {n i : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bernsteinBasis n i t :=
  NumericalAnalysis.bezierBasis_nonneg ht0 ht1

/-- Strict positivity of `bernsteinBasis n i t` on `(0, 1)` when `i ≤ n`. -/
theorem bernsteinBasis_pos {n i : ℕ} (hin : i ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < bernsteinBasis n i t := by
  rw [bernsteinBasis_def]
  exact Polynomial.bernsteinPolynomial_eval_pos hin ht0 ht1

/-- Partition-of-unity identity $\sum_{i = 0}^{n} B_i^n(t) = 1$. -/
theorem sum_bernsteinBasis (n : ℕ) (t : ℝ) :
    ∑ i : Fin (n + 1), bernsteinBasis n i.val t = 1 :=
  NumericalAnalysis.sum_bezierBasis n t

/-- Degree-reduction recurrence for Bernstein basis polynomials for `1 ≤ n`,
with the `k = 0` lower boundary guarded against natural-number subtraction truncation. -/
theorem bernsteinBasis_recurrence {n k : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    bernsteinBasis n k t =
      t * (if k = 0 then 0 else bernsteinBasis (n - 1) (k - 1) t) +
        (1 - t) * bernsteinBasis (n - 1) k t := by
  have hp := congrArg (Polynomial.eval t) (Polynomial.bernsteinInt_eq_pascal ℝ hn (k : ℤ))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.bernsteinInt_natCast] at hp
  rw [bernsteinBasis_def n k t, bernsteinBasis_def (n - 1) k t, hp, add_comm]
  congr 1
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [show (0 : ℤ) - 1 = -1 by norm_num]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), Nat.succ_sub_one,
      bernsteinBasis_def (n - 1) m t, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
      Polynomial.bernsteinInt_natCast]

/-- Unguarded degree-reduction recurrence for `bernsteinBasis n k t` when `1 ≤ n` and `1 ≤ k`. -/
theorem bernsteinBasis_recurrence_pos {n k : ℕ} (hn : 1 ≤ n) (hk0 : 1 ≤ k) (t : ℝ) :
    bernsteinBasis n k t =
      t * bernsteinBasis (n - 1) (k - 1) t + (1 - t) * bernsteinBasis (n - 1) k t := by
  rw [bernsteinBasis_recurrence hn t, ite_eq_right_iff.mpr (by omega)]

/-! ### Polynomial Bézier Curves -/

/-- A degree-`n` polynomial Bézier curve in `EuclideanSpace ℝ (Fin d)` determined by control points
`W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)`. -/
public noncomputable abbrev bezierCurve {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  NumericalAnalysis.bezierEval n W t

/-- Function-level definitional unfolding of `bezierCurve`. -/
theorem bezierCurve_def {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    bezierCurve n W = fun t ↦ ∑ i : Fin (n + 1), bernsteinBasis n i.val t • W i :=
  NumericalAnalysis.bezierEval_def n W

/-- Pointwise definitional unfolding of `bezierCurve n W t`. -/
theorem bezierCurve_apply {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    bezierCurve n W t = ∑ i : Fin (n + 1), bernsteinBasis n i.val t • W i :=
  NumericalAnalysis.bezierEval_apply n W t

/-- Coordinatewise expansion of `bezierCurve n W t` in `EuclideanSpace ℝ (Fin d)`. -/
theorem bezierCurve_coord {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) (j : Fin d) :
    (bezierCurve n W t) j = ∑ i : Fin (n + 1), bernsteinBasis n i.val t * W i j := by
  rw [bezierCurve_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]

/-- Continuity of a polynomial Bézier curve everywhere on `ℝ`. -/
theorem continuous_bezierCurve {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    Continuous (bezierCurve n W) := by
  rw [bezierCurve_def]
  simp_rw [bernsteinBasis_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (bernsteinPolynomial ℝ n i.val).continuous.smul continuous_const

/-- Endpoint interpolation at `t = 0`: `bezierCurve n W 0 = W 0`. -/
@[grind =]
theorem bezierCurve_zero {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    bezierCurve n W 0 = W 0 :=
  NumericalAnalysis.bezierEval_zero n W

/-- Endpoint interpolation at `t = 1`: `bezierCurve n W 1 = W ⟨n, Nat.lt_succ_self n⟩`. -/
@[grind =]
theorem bezierCurve_one {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    bezierCurve n W 1 = W ⟨n, Nat.lt_succ_self n⟩ :=
  NumericalAnalysis.bezierEval_one n W

/-! ### The de Casteljau Algorithm -/

/-- Recursive entries $W_i^{(k)}$ of the de Casteljau table at parameter `c : ℝ` for control
points `W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def deCasteljauPoint {d : ℕ} {n : ℕ}
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    (k : ℕ) → Fin (n + 1 - k) → EuclideanSpace ℝ (Fin d)
  | 0, i => W ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (n + 1) 0)⟩
  | k + 1, i =>
    (1 - c) • deCasteljauPoint W c k ⟨i.val, by omega⟩ +
      c • deCasteljauPoint W c k ⟨i.val + 1, by omega⟩

/-- Zeroth column of the de Casteljau table equals the input control points `W`. -/
@[simp, grind =]
theorem deCasteljauPoint_zero {d : ℕ} {n : ℕ}
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (c : ℝ) (i : Fin (n + 1)) :
    deCasteljauPoint W c 0 i = W i :=
  rfl

/-- Affine recurrence step from column `k` to column `k + 1` of the de Casteljau table. -/
@[simp, grind =]
theorem deCasteljauPoint_succ {d : ℕ} {n : ℕ}
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (k : ℕ) (i : Fin (n + 1 - (k + 1))) :
    deCasteljauPoint W c (k + 1) i =
      (1 - c) • deCasteljauPoint W c k ⟨i.val, by omega⟩ +
        c • deCasteljauPoint W c k ⟨i.val + 1, by omega⟩ :=
  rfl

/-- Explicit Bernstein representation of every entry `deCasteljauPoint W c k i` for `k ≤ n` and
`i : Fin (n + 1 - k)`. -/
theorem deCasteljauPoint_eq_sum {d : ℕ} {n : ℕ}
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {k : ℕ} (hk : k ≤ n) (i : Fin (n + 1 - k)) :
    deCasteljauPoint W c k i =
      ∑ j : Fin (k + 1), bernsteinBasis k j.val c • W ⟨i.val + j.val, by omega⟩ := by
  induction k with
  | zero =>
    rw [deCasteljauPoint_zero, Fin.sum_univ_one]
    simp
  | succ k ih =>
    rw [deCasteljauPoint_succ, ih (by omega) ⟨i.val, by omega⟩,
      ih (by omega) ⟨i.val + 1, by omega⟩, Finset.smul_sum, Finset.smul_sum]
    simp_rw [smul_smul]
    have hsplit :
        (∑ m : Fin (k + 2), bernsteinBasis (k + 1) m.val c • W ⟨i.val + m.val, by omega⟩) =
          (∑ m : Fin (k + 2),
            (c * (if m.val = 0 then 0 else bernsteinBasis k (m.val - 1) c)) •
              W ⟨i.val + m.val, by omega⟩) +
          (∑ m : Fin (k + 2),
            ((1 - c) * bernsteinBasis k m.val c) • W ⟨i.val + m.val, by omega⟩) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← add_smul, bernsteinBasis_recurrence (by omega : 1 ≤ k + 1) c]
      rfl
    have hfirst :
        (∑ m : Fin (k + 2),
          (c * (if m.val = 0 then 0 else bernsteinBasis k (m.val - 1) c)) •
            W ⟨i.val + m.val, by omega⟩) =
          ∑ j : Fin (k + 1),
            (c * bernsteinBasis k j.val c) • W ⟨(i.val + 1) + j.val, by omega⟩ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, mul_zero, zero_smul, zero_add,
        Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      exact Fin.ext (Nat.add_right_comm i.val j.val 1)
    have hsecond :
        (∑ m : Fin (k + 2),
          ((1 - c) * bernsteinBasis k m.val c) • W ⟨i.val + m.val, by omega⟩) =
          ∑ j : Fin (k + 1),
            ((1 - c) * bernsteinBasis k j.val c) • W ⟨i.val + j.val, by omega⟩ := by
      rw [Fin.sum_univ_castSucc]
      have hz : bernsteinBasis k (Fin.last (k + 1)).val c = 0 :=
        bernsteinBasis_eq_zero_of_lt (Nat.lt_succ_self k) c
      have hlast :
          ((1 - c) * bernsteinBasis k (Fin.last (k + 1)).val c) •
            W ⟨i.val + (Fin.last (k + 1)).val, by omega⟩ = 0 := by
        rw [hz, mul_zero, zero_smul]
      rw [hlast, add_zero]
      rfl
    rw [hsplit, hfirst, hsecond, add_comm]

/-- The apex entry $W_0^{(n)}$ of the de Casteljau table equals the Bézier curve value
`bezierCurve n W c`. -/
theorem deCasteljauPoint_top_eq_bezierCurve {d : ℕ} {n : ℕ}
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    deCasteljauPoint W c n ⟨0, by omega⟩ = bezierCurve n W c := by
  rw [deCasteljauPoint_eq_sum W c le_rfl ⟨0, by omega⟩, bezierCurve_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  exact Fin.ext (Nat.zero_add j.val)

/-! ### Left and Right Bézier Curve Subdivision -/

/-- Control points $V_k(c) = \sum_{i = 0}^{k} B_i^k(c)\, W_i$ (`0 ≤ k ≤ n`) of the left
subdivision segment of a degree-`n` Bézier curve at parameter `c : ℝ`. -/
noncomputable def leftSubdivisionControlPoints {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin (k.val + 1),
    bernsteinBasis k.val i.val c •
      W ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
        (Nat.lt_succ_iff.mp k.isLt))⟩

/-- Definitional unfolding of `leftSubdivisionControlPoints`. -/
theorem leftSubdivisionControlPoints_def {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    leftSubdivisionControlPoints n c W = fun k ↦
      ∑ i : Fin (k.val + 1),
        bernsteinBasis k.val i.val c •
          W ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
            (Nat.lt_succ_iff.mp k.isLt))⟩ :=
  rfl

/-- Pointwise expansion of `leftSubdivisionControlPoints n c W k`. -/
theorem leftSubdivisionControlPoints_apply {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    leftSubdivisionControlPoints n c W k =
      ∑ i : Fin (k.val + 1),
        bernsteinBasis k.val i.val c •
          W ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
            (Nat.lt_succ_iff.mp k.isLt))⟩ :=
  rfl

/-- Left subdivision Bézier curve $P_n^L(t) = \sum_{k = 0}^{n} B_k^n(t)\, V_k(c)$. -/
noncomputable def leftSubdivisionCurve {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  bezierCurve n (leftSubdivisionControlPoints n c W) t

/-- Function-level definitional unfolding of `leftSubdivisionCurve`. -/
theorem leftSubdivisionCurve_def {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    leftSubdivisionCurve n c W = bezierCurve n (leftSubdivisionControlPoints n c W) :=
  rfl

/-- Pointwise definitional unfolding of `leftSubdivisionCurve n c W t`. -/
theorem leftSubdivisionCurve_apply {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    leftSubdivisionCurve n c W t = bezierCurve n (leftSubdivisionControlPoints n c W) t :=
  rfl

private theorem bernsteinBasis_subdivision_sum {n i : ℕ} (hin : i ≤ n) (c t : ℝ) :
    (∑ m : Fin (n - i + 1),
      bernsteinBasis n (i + m.val) t * bernsteinBasis (i + m.val) i c) =
      bernsteinBasis n i (c * t) := by
  have hterm : ∀ m : Fin (n - i + 1),
      bernsteinBasis n (i + m.val) t * bernsteinBasis (i + m.val) i c =
        ((n.choose i : ℝ) * (c * t) ^ i) *
          (((n - i).choose m.val : ℝ) * (t * (1 - c)) ^ m.val * (1 - t) ^ (n - i - m.val)) := by
    intro m
    have hm : m.val ≤ n - i := Nat.lt_succ_iff.mp m.isLt
    have him : i + m.val ≤ n := by omega
    have hch : (n.choose (i + m.val) * (i + m.val).choose i : ℝ) =
        (n.choose i * (n - i).choose m.val : ℝ) := by
      exact_mod_cast (by
        simpa [Nat.add_sub_cancel_left] using
          (Nat.choose_mul (Nat.le_add_right i m.val) :
            n.choose (i + m.val) * (i + m.val).choose i =
              n.choose i * (n - i).choose (i + m.val - i)))
    simp only [bernsteinBasis_apply]
    have hexp1 : i + m.val - i = m.val := Nat.add_sub_cancel_left i m.val
    have hexp2 : n - (i + m.val) = n - i - m.val := by omega
    rw [hexp1, hexp2, pow_add t i m.val, mul_pow c t i]
    calc
      (n.choose (i + m.val) : ℝ) * (t ^ i * t ^ m.val) * (1 - t) ^ (n - i - m.val) *
          (((i + m.val).choose i : ℝ) * c ^ i * (1 - c) ^ m.val)
        = (n.choose (i + m.val) * (i + m.val).choose i : ℝ) *
            (c ^ i * t ^ i * ((t ^ m.val * (1 - c) ^ m.val) * (1 - t) ^ (n - i - m.val))) := by
          ring
      _ = (n.choose i * (n - i).choose m.val : ℝ) *
            (c ^ i * t ^ i * ((t * (1 - c)) ^ m.val * (1 - t) ^ (n - i - m.val))) := by
          rw [hch, mul_pow t (1 - c) m.val]
      _ = ((n.choose i : ℝ) * (c ^ i * t ^ i)) *
            (((n - i).choose m.val : ℝ) * (t * (1 - c)) ^ m.val * (1 - t) ^ (n - i - m.val)) := by
          ring
  simp_rw [hterm, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
      ((n - i).choose m : ℝ) * (t * (1 - c)) ^ m * (1 - t) ^ (n - i - m))]
  have hbin :
      (∑ m ∈ Finset.range (n - i + 1),
        ((n - i).choose m : ℝ) * (t * (1 - c)) ^ m * (1 - t) ^ (n - i - m)) =
        (t * (1 - c) + (1 - t)) ^ (n - i) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hbin, show t * (1 - c) + (1 - t) = 1 - c * t by ring, bernsteinBasis_apply, mul_assoc]

private theorem sum_bezier_double_swap {E : Type*} [AddCommMonoid E] (n : ℕ)
    (F : (k : ℕ) → (i : ℕ) → i ≤ k → k ≤ n → E) :
    (∑ k : Fin (n + 1), ∑ i : Fin (k.val + 1),
      F k.val i.val (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp k.isLt)) =
      ∑ i : Fin (n + 1), ∑ m : Fin (n - i.val + 1),
        F (i.val + m.val) i.val (Nat.le_add_right i.val m.val)
          (by have := Nat.lt_succ_iff.mp m.isLt; omega) := by
  trans ∑ p ∈ Finset.univ.sigma (fun k : Fin (n + 1) ↦ (Finset.univ : Finset (Fin (k.val + 1)))),
      F p.1.val p.2.val (Nat.lt_succ_iff.mp p.2.isLt) (Nat.lt_succ_iff.mp p.1.isLt)
  · exact Finset.sum_sigma' Finset.univ
      (fun k : Fin (n + 1) ↦ (Finset.univ : Finset (Fin (k.val + 1))))
      (fun (k : Fin (n + 1)) (i : Fin (k.val + 1)) ↦
        F k.val i.val (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp k.isLt))
  trans ∑ q ∈
      Finset.univ.sigma (fun i : Fin (n + 1) ↦ (Finset.univ : Finset (Fin (n - i.val + 1)))),
      F (q.1.val + q.2.val) q.1.val (Nat.le_add_right q.1.val q.2.val)
        (by have := Nat.lt_succ_iff.mp q.2.isLt; omega)
  · refine Finset.sum_bij
      (fun p _ ↦
        ⟨⟨p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩,
          ⟨p.1.val - p.2.val, by dsimp only; have := p.1.isLt; have := p.2.isLt; omega⟩⟩)
      (fun _ _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q _ ↦ ?_)
      (fun p _ ↦ ?_)
    · have hi : p₁.2.val = p₂.2.val := congrArg (fun x ↦ x.1.val) h
      have hsub : p₁.1.val - p₁.2.val = p₂.1.val - p₂.2.val := congrArg (fun x ↦ x.2.val) h
      have hk : p₁.1.val = p₂.1.val := by
        have hp₁ : p₁.2.val ≤ p₁.1.val := Nat.lt_succ_iff.mp p₁.2.isLt
        have hp₂ : p₂.2.val ≤ p₂.1.val := Nat.lt_succ_iff.mp p₂.2.isLt
        omega
      obtain ⟨k₁, i₁⟩ := p₁
      obtain ⟨k₂, i₂⟩ := p₂
      obtain rfl : k₁ = k₂ := Fin.ext hk
      obtain rfl : i₁ = i₂ := Fin.ext hi
      rfl
    · refine ⟨⟨⟨q.1.val + q.2.val, by have := q.1.isLt; have := q.2.isLt; omega⟩,
        ⟨q.1.val, Nat.le_add_right q.1.val q.2.val |> Nat.lt_succ_of_le⟩⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      ext <;> simp
    · obtain ⟨k, i⟩ := p
      have hik : i.val ≤ k.val := Nat.lt_succ_iff.mp i.isLt
      congr 1
      exact (Nat.add_sub_cancel' hik).symm
  · exact (Finset.sum_sigma' Finset.univ
      (fun i : Fin (n + 1) ↦ (Finset.univ : Finset (Fin (n - i.val + 1))))
      (fun (i : Fin (n + 1)) (m : Fin (n - i.val + 1)) ↦
        F (i.val + m.val) i.val (Nat.le_add_right i.val m.val)
          (by have := Nat.lt_succ_iff.mp m.isLt; omega))).symm

/-- Reparameterization identity for the left subdivision curve: for all `t : ℝ`,
`leftSubdivisionCurve n c W t = bezierCurve n W (c * t)`. -/
theorem leftSubdivisionCurve_eq {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    leftSubdivisionCurve n c W t = bezierCurve n W (c * t) := by
  rw [leftSubdivisionCurve_apply, bezierCurve_apply]
  simp_rw [leftSubdivisionControlPoints_apply, Finset.smul_sum, smul_smul]
  rw [sum_bezier_double_swap n (fun k i hi hk ↦
    (bernsteinBasis n k t * bernsteinBasis k i c) • W ⟨i, Nat.lt_succ_of_le (le_trans hi hk)⟩),
    bezierCurve_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hWi : ∀ (h : i.val < n + 1), (⟨i.val, h⟩ : Fin (n + 1)) = i := fun _ ↦ Fin.ext rfl
  simp_rw [hWi]
  rw [← Finset.sum_smul, bernsteinBasis_subdivision_sum (Nat.lt_succ_iff.mp i.isLt) c t]

/-- Geometric segment identity for left subdivision: for `c ∈ Set.Ioo (0 : ℝ) 1`, the image of
`[0, 1]` under `leftSubdivisionCurve n c W` equals the image of `[0, c]` under `bezierCurve n W`.
-/
theorem image_leftSubdivisionCurve_Icc {d : ℕ} (n : ℕ) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    leftSubdivisionCurve n c W '' Set.Icc 0 1 = bezierCurve n W '' Set.Icc 0 c := by
  have hfun : leftSubdivisionCurve n c W = bezierCurve n W ∘ (fun t : ℝ ↦ c * t) :=
    funext (leftSubdivisionCurve_eq n c W)
  rw [hfun, Set.image_comp]
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨mul_nonneg hc.1.le ht0, mul_le_of_le_one_right hc.1.le ht1⟩
  · rintro ⟨hu0, huc⟩
    exact ⟨u / c, ⟨div_nonneg hu0 hc.1.le, (div_le_one hc.1).mpr huc⟩,
      mul_div_cancel₀ u hc.1.ne'⟩

/-- The left subdivision control points `V_k(c)` lie along the main diagonal $W_0^{(k)}(c)$ of
the de Casteljau table. -/
theorem leftSubdivisionControlPoints_eq_deCasteljau {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    leftSubdivisionControlPoints n c W k = deCasteljauPoint W c k.val ⟨0, by omega⟩ := by
  rw [leftSubdivisionControlPoints_apply,
    deCasteljauPoint_eq_sum W c (Nat.lt_succ_iff.mp k.isLt) ⟨0, by omega⟩]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  exact Fin.ext (Nat.zero_add i.val).symm

/-- Control points $R_k(c) = \sum_{j = 0}^{n - k} B_j^{n - k}(c)\, W_{k + j}$ (`0 ≤ k ≤ n`) of
the right subdivision segment of a degree-`n` Bézier curve at parameter `c : ℝ`. -/
noncomputable def rightSubdivisionControlPoints {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin (n - k.val + 1),
    bernsteinBasis (n - k.val) j.val c • W ⟨k.val + j.val, by omega⟩

/-- Function-level definitional unfolding of `rightSubdivisionControlPoints`. -/
theorem rightSubdivisionControlPoints_def {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    rightSubdivisionControlPoints n c W = fun k ↦
      ∑ j : Fin (n - k.val + 1),
        bernsteinBasis (n - k.val) j.val c • W ⟨k.val + j.val, by omega⟩ :=
  rfl

/-- Pointwise expansion of `rightSubdivisionControlPoints n c W k`. -/
theorem rightSubdivisionControlPoints_apply {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    rightSubdivisionControlPoints n c W k =
      ∑ j : Fin (n - k.val + 1),
        bernsteinBasis (n - k.val) j.val c • W ⟨k.val + j.val, by omega⟩ :=
  rfl

/-- Right subdivision Bézier curve $P_n^R(t) = \sum_{k = 0}^{n} B_k^n(t)\, R_k(c)$. -/
noncomputable def rightSubdivisionCurve {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  bezierCurve n (rightSubdivisionControlPoints n c W) t

/-- Function-level definitional unfolding of `rightSubdivisionCurve`. -/
theorem rightSubdivisionCurve_def {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    rightSubdivisionCurve n c W = bezierCurve n (rightSubdivisionControlPoints n c W) :=
  rfl

/-- Pointwise definitional unfolding of `rightSubdivisionCurve n c W t`. -/
theorem rightSubdivisionCurve_apply {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    rightSubdivisionCurve n c W t = bezierCurve n (rightSubdivisionControlPoints n c W) t :=
  rfl

/-- The right subdivision control points $R_k(c)$ comprise the bottom row $W_k^{(n - k)}(c)$ of
the de Casteljau table. -/
theorem rightSubdivisionControlPoints_eq_deCasteljau {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    rightSubdivisionControlPoints n c W k =
      deCasteljauPoint W c (n - k.val) ⟨k.val, by omega⟩ := by
  rw [rightSubdivisionControlPoints_apply,
    deCasteljauPoint_eq_sum W c (Nat.sub_le n k.val) ⟨k.val, by omega⟩]

private theorem sum_fin_succ_rev {E : Type*} [AddCommMonoid E] (n : ℕ) (f : Fin (n + 1) → E) :
    (∑ i : Fin (n + 1), f ⟨n - i.val, by omega⟩) = ∑ i : Fin (n + 1), f i := by
  refine Finset.sum_bij (fun i _ ↦ ⟨n - i.val, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ ?_)
    (fun b _ ↦ ⟨⟨n - b.val, by omega⟩, Finset.mem_univ _, ?_⟩)
    (fun _ _ ↦ rfl)
  · have ha : a.val ≤ n := Nat.lt_succ_iff.mp a.isLt
    have hb : b.val ≤ n := Nat.lt_succ_iff.mp b.isLt
    have hab : n - a.val = n - b.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · exact Fin.ext (Nat.sub_sub_self (Nat.lt_succ_iff.mp b.isLt))

/-- Reduction of right subdivision control points at `c` to left subdivision control points at
`1 - c` for the reversed control polygon `fun j ↦ W ⟨n - j.val, by omega⟩`. -/
theorem rightSubdivisionControlPoints_eq_leftSubdivision_rev {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    rightSubdivisionControlPoints n c W k =
      leftSubdivisionControlPoints n (1 - c) (fun j ↦ W ⟨n - j.val, by omega⟩)
        ⟨n - k.val, by omega⟩ := by
  rw [rightSubdivisionControlPoints_apply, leftSubdivisionControlPoints_apply]
  have hrev :
      (∑ i : Fin ((⟨n - k.val, by omega⟩ : Fin (n + 1)).val + 1),
        bernsteinBasis (⟨n - k.val, by omega⟩ : Fin (n + 1)).val i.val (1 - c) •
          W ⟨n - i.val, by omega⟩) =
        ∑ i : Fin (n - k.val + 1),
          bernsteinBasis (n - k.val) (n - k.val - i.val) (1 - c) •
            W ⟨n - (n - k.val - i.val), by omega⟩ := by
    symm
    exact sum_fin_succ_rev (n - k.val) (fun i ↦
      bernsteinBasis (n - k.val) i.val (1 - c) • W ⟨n - i.val, by omega⟩)
  rw [hrev]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hik : i.val ≤ n - k.val := Nat.lt_succ_iff.mp i.isLt
  have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  rw [bernsteinBasis_one_sub hik c]
  congr 2
  exact Fin.ext (by dsimp only; omega)

private theorem bezierCurve_rev {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    bezierCurve n (fun j ↦ W ⟨n - j.val, by omega⟩) (1 - t) = bezierCurve n W t := by
  rw [bezierCurve_apply, bezierCurve_apply,
    ← sum_fin_succ_rev n (fun j ↦ bernsteinBasis n j.val (1 - t) • W ⟨n - j.val, by omega⟩)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  rw [bernsteinBasis_one_sub hj t]
  congr 2
  exact Fin.ext (Nat.sub_sub_self hj)

/-- Reparameterization identity for the right subdivision curve: for all `t : ℝ`,
`rightSubdivisionCurve n c W t = bezierCurve n W (c + (1 - c) * t)`. -/
theorem rightSubdivisionCurve_eq {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    rightSubdivisionCurve n c W t = bezierCurve n W (c + (1 - c) * t) := by
  let Wrev : Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ W ⟨n - j.val, by omega⟩
  have h1 : rightSubdivisionCurve n c W t = leftSubdivisionCurve n (1 - c) Wrev (1 - t) := by
    rw [rightSubdivisionCurve_apply, bezierCurve_apply, leftSubdivisionCurve_apply,
      bezierCurve_apply, ← sum_fin_succ_rev n (fun k ↦
        bernsteinBasis n k.val (1 - t) • leftSubdivisionControlPoints n (1 - c) Wrev k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
    rw [bernsteinBasis_one_sub hk t,
      rightSubdivisionControlPoints_eq_leftSubdivision_rev n c W k]
  rw [h1, leftSubdivisionCurve_eq, show (1 - c) * (1 - t) = 1 - (c + (1 - c) * t) by ring,
    bezierCurve_rev]

/-- Geometric segment identity for right subdivision: for `c ∈ Set.Ioo (0 : ℝ) 1`, the image of
`[0, 1]` under `rightSubdivisionCurve n c W` equals the image of `[c, 1]` under `bezierCurve n W`.
-/
theorem image_rightSubdivisionCurve_Icc {d : ℕ} (n : ℕ) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    rightSubdivisionCurve n c W '' Set.Icc 0 1 = bezierCurve n W '' Set.Icc c 1 := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc.2
  have hfun : rightSubdivisionCurve n c W = bezierCurve n W ∘ (fun t : ℝ ↦ c + (1 - c) * t) :=
    funext (rightSubdivisionCurve_eq n c W)
  rw [hfun, Set.image_comp]
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hcu, hu1⟩
    refine ⟨(u - c) / (1 - c),
      ⟨div_nonneg (sub_nonneg.mpr hcu) h1c.le, (div_le_one h1c).mpr (by linarith)⟩, ?_⟩
    rw [mul_div_cancel₀ _ h1c.ne', add_sub_cancel]

end Papers.arxiv_2509_15691
