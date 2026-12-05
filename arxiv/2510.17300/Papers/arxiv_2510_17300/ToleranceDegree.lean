module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mao Shi, "Counterexamples to a Conjecture
   on First Derivative Bounds of Rational Bézier Curves", arXiv:2510.17300,
   https://arxiv.org/abs/2510.17300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17300.Defs
public import Papers.arxiv_2510_17300.Counterexample
public import PaperLib.NumericalAnalysis.Approximation.ControlPolygon

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Control Polygon Approximation Bounds, Minimal Elevation Degree, and Numerical Examples

Formalizes Section 3.3 (Theorems 4, 5, 6, 7, and Remark) and the remaining numerical validation
results of Section 4 (Examples 2 and 3) from Mao Shi, *"Counterexamples to a Conjecture on First
Derivative Bounds of Rational Bézier Curves"* (`arXiv:2510.17300v1`):

1. **Control polygon distance bounds (Theorems 4, 5, 6)**: the Nairn--Peters--Lutterkort uniform
   bound between a polynomial Bézier curve and its control polygon, its degree-elevated
   contraction from degree `n` to `m > n`, the rational polygon constant `C`, and the uniform
   distance bound between a rational Bézier curve and its degree-`m` rational control polygon.
2. **Minimal elevation degree for a prescribed tolerance (Theorem 7, repair, and erratum)**: the
   even candidate `m_even`, the quadratic root `m*` and odd candidate `m_odd`, the paper's
   combined degree `m = min { m_even, m_odd }`, the repaired formula enforcing `m_even > n`,
   the threshold-clamped elevation order `clampedElevationOrder`, and a concrete counterexample
   at `n = 4, d = 1` demonstrating that `m_even` and `min { m_even, m_odd }` need not exceed `n`.
3. **Numerical validation Examples 2 and 3**: the symmetric geometric weight family
   `w_i = (11/10)^|i - ⌊n/2⌋|` with sinusoidal control points `(i, (1/20) sin(π i / n))`, proving
   positivity, exact weight variation `M = 11/10` for all `n ≥ 2`, and threshold clamping at
   `E = 800`, together with the constant elevation order `e = 800` in Example 3.

## Main declarations

* `Papers.«arxiv-2510.17300».bezier_controlPolygon_distance_bound`,
  `Papers.«arxiv-2510.17300».bezier_elevated_controlPolygon_distance_bound`: Theorems 4 and 5
  (`Vec3.1` and `Vec7.1`) for polynomial Bézier curves in `ℝ^d`.
* `Papers.«arxiv-2510.17300».rationalPolygonConst`,
  `Papers.«arxiv-2510.17300».rationalPolygonConst_nonneg`,
  `Papers.«arxiv-2510.17300».rational_elevated_controlPolygon_distance_bound`: rational
  approximation constant `C` and Theorem 6.
* `Papers.«arxiv-2510.17300».minElevationA`, `Papers.«arxiv-2510.17300».minElevationEvenDegree`,
  `Papers.«arxiv-2510.17300».minElevationStar`, `Papers.«arxiv-2510.17300».minElevationOddDegree`,
  `Papers.«arxiv-2510.17300».minElevationDegree`,
  `Papers.«arxiv-2510.17300».minElevationEvenDegreeRepaired`,
  `Papers.«arxiv-2510.17300».minElevationDegreeRepaired`,
  `Papers.«arxiv-2510.17300».clampedElevationOrder`,
  `Papers.«arxiv-2510.17300».even_candidate_tolerance_bound`,
  `Papers.«arxiv-2510.17300».odd_candidate_tolerance_bound`,
  `Papers.«arxiv-2510.17300».minElevationDegree_tolerance_bound`,
  `Papers.«arxiv-2510.17300».minElevationDegreeRepaired_tolerance_bound`,
  `Papers.«arxiv-2510.17300».minElevationDegree_le_self_counterexample`: Theorem 7, parity
  candidate bounds, repaired formula, and counterexample to `m > n`.
* `Papers.«arxiv-2510.17300».example2Weights`, `Papers.«arxiv-2510.17300».example2Ctrl`,
  `Papers.«arxiv-2510.17300».example2Weights_pos`,
  `Papers.«arxiv-2510.17300».weightVariation_example2`,
  `Papers.«arxiv-2510.17300».example2_clamped_elevation_le_threshold`,
  `Papers.«arxiv-2510.17300».example3_clamped_elevation_constant`: Section 4 Examples 2 and 3.

## Source correspondence

`Zhengshigao.tex` (`arXiv:2510.17300v1`):
* Section 3.3, Theorem 4 (`\label{Vec3.1}`, lines 337--349):
  `Papers.«arxiv-2510.17300».bezier_controlPolygon_distance_bound`.
* Section 3.3, Theorem 5 (`\label{Vec7.1}`, lines 350--397):
  `Papers.«arxiv-2510.17300».bezier_elevated_controlPolygon_distance_bound`.
* Section 3.3, Theorem 6 (lines 399--441) and constant `C` (line 446):
  `Papers.«arxiv-2510.17300».rationalPolygonConst`,
  `Papers.«arxiv-2510.17300».rational_elevated_controlPolygon_distance_bound`.
* Section 3.3, Theorem 7 (lines 443--510) and Remark (line 513):
  `Papers.«arxiv-2510.17300».minElevationA`, `Papers.«arxiv-2510.17300».minElevationEvenDegree`,
  `Papers.«arxiv-2510.17300».minElevationStar`, `Papers.«arxiv-2510.17300».minElevationOddDegree`,
  `Papers.«arxiv-2510.17300».minElevationDegree`,
  `Papers.«arxiv-2510.17300».minElevationEvenDegreeRepaired`,
  `Papers.«arxiv-2510.17300».minElevationDegreeRepaired`,
  `Papers.«arxiv-2510.17300».clampedElevationOrder`,
  `Papers.«arxiv-2510.17300».even_candidate_tolerance_bound`,
  `Papers.«arxiv-2510.17300».odd_candidate_tolerance_bound`,
  `Papers.«arxiv-2510.17300».minElevationDegree_tolerance_bound`,
  `Papers.«arxiv-2510.17300».minElevationDegreeRepaired_tolerance_bound`.
* Section 4, Example 2 (lines 543--603) and Example 3 (lines 605--667):
  `Papers.«arxiv-2510.17300».example2Weights`, `Papers.«arxiv-2510.17300».example2Ctrl`,
  `Papers.«arxiv-2510.17300».example2Weights_pos`,
  `Papers.«arxiv-2510.17300».weightVariation_example2`,
  `Papers.«arxiv-2510.17300».example2_clamped_elevation_le_threshold`,
  `Papers.«arxiv-2510.17300».example3_clamped_elevation_constant`.
-/

public section

namespace Papers.arxiv_2510_17300

/-! ### Section 3.3: Control Polygon Distance Bounds (Theorems 4, 5, and 6) -/

/-- **Theorem 4 (`Vec3.1`)**: Uniform distance bound between a degree-`n` polynomial Bézier curve
in `ℝ^d` and its control polygon on `[0, 1]`. -/
theorem bezier_controlPolygon_distance_bound {n d : ℕ}
    (b : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖NumericalAnalysis.bezierEval n b t - NumericalAnalysis.controlPolygon n b t‖ ≤
      NumericalAnalysis.nairnConstant n * NumericalAnalysis.maxSecondDiff n b :=
  NumericalAnalysis.norm_bezierEval_sub_controlPolygon_le n b ht0 ht1

/-- **Theorem 5 (`Vec7.1`)**: Uniform distance bound between a degree-`n` polynomial Bézier curve
in `ℝ^d` and its degree-elevated control polygon of degree `m > n` on `[0, 1]`. -/
theorem bezier_elevated_controlPolygon_distance_bound {n m d : ℕ} (hnm : n < m)
    (b : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖NumericalAnalysis.bezierEval n b t -
      NumericalAnalysis.controlPolygon m (NumericalAnalysis.degreeElevateTo hnm.le b) t‖ ≤
      (((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
        NumericalAnalysis.nairnConstant m * NumericalAnalysis.maxSecondDiff n b :=
  NumericalAnalysis.norm_bezierEval_sub_degreeElevateTo_controlPolygon_le hnm.le b ht0 ht1

/-- The rational control-polygon approximation constant
`C = (max_{0 < i < n} ‖Δ₂(w r)_i‖ + max_{0 < i < n} |Δ₂ w_i| · max_{0 ≤ j ≤ n} ‖r_j‖) / min_k w_k`
from `Zhengshigao.tex` (line 446). -/
noncomputable def rationalPolygonConst {n d : ℕ} (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (NumericalAnalysis.maxSecondDiff n (fun j ↦ w j • r j) +
    NumericalAnalysis.maxSecondDiff n w *
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖)) /
    Finset.univ.inf' Finset.univ_nonempty w

theorem rationalPolygonConst_def {n d : ℕ} (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    rationalPolygonConst w r =
      (NumericalAnalysis.maxSecondDiff n (fun j ↦ w j • r j) +
        NumericalAnalysis.maxSecondDiff n w *
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖)) /
        Finset.univ.inf' Finset.univ_nonempty w := by
  unfold rationalPolygonConst; rfl

@[simp]
theorem rationalPolygonConst_apply {n d : ℕ} (w : Fin (n + 1) → ℝ)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    rationalPolygonConst w r =
      (NumericalAnalysis.maxSecondDiff n (fun j ↦ w j • r j) +
        NumericalAnalysis.maxSecondDiff n w *
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖)) /
        Finset.univ.inf' Finset.univ_nonempty w := by
  unfold rationalPolygonConst; rfl

/-- Nonnegativity of `rationalPolygonConst w r` for positive weights `w_j > 0`. -/
theorem rationalPolygonConst_nonneg {n d : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ rationalPolygonConst w r := by
  rw [rationalPolygonConst_apply]
  have hwmin : 0 < Finset.univ.inf' Finset.univ_nonempty w :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hw j
  have hrmax : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖) :=
    (norm_nonneg (r 0)).trans (Finset.le_sup' (fun j ↦ ‖r j‖) (Finset.mem_univ 0))
  have h1 := NumericalAnalysis.maxSecondDiff_nonneg n (fun j ↦ w j • r j)
  have h2 := NumericalAnalysis.maxSecondDiff_nonneg n w
  positivity

/-- **Theorem 6**: Uniform distance bound between a degree-`n` rational Bézier curve in `ℝ^d`
with positive weights and its degree-elevated rational control polygon of degree `m > n` on
`[0, 1]`. -/
theorem rational_elevated_controlPolygon_distance_bound {n m d : ℕ} (hnm : n < m)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖NumericalAnalysis.rationalBezierEval n w r t -
      NumericalAnalysis.rationalControlPolygon hnm.le w r t‖ ≤
      (((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
        NumericalAnalysis.nairnConstant m * rationalPolygonConst w r := by
  rw [rationalPolygonConst_apply]
  exact NumericalAnalysis.norm_rationalBezierEval_sub_rationalControlPolygon_le hnm hw r ht0 ht1

/-! ### Section 3.3: Minimal Elevation Degree for a Prescribed Tolerance (Theorem 7) -/

/-- Auxiliary parameter `A = n(n - 1) / (8T)` from Theorem 7 (`Zhengshigao.tex` line 455). -/
noncomputable def minElevationA (n : ℕ) (T : ℝ) : ℝ :=
  ((n * (n - 1) : ℕ) : ℝ) / (8 * T)

theorem minElevationA_def (n : ℕ) (T : ℝ) :
    minElevationA n T = ((n * (n - 1) : ℕ) : ℝ) / (8 * T) := by
  unfold minElevationA; rfl

@[simp]
theorem minElevationA_apply (n : ℕ) (T : ℝ) :
    minElevationA n T = ((n * (n - 1) : ℕ) : ℝ) / (8 * T) := by
  unfold minElevationA; rfl

/-- Even candidate target degree `m_even = 2 ⌈(A + 1) / 2⌉` from Theorem 7
(`Zhengshigao.tex` line 454). -/
noncomputable def minElevationEvenDegree (n : ℕ) (T : ℝ) : ℕ :=
  2 * ⌈(minElevationA n T + 1) / 2⌉₊

theorem minElevationEvenDegree_def (n : ℕ) (T : ℝ) :
    minElevationEvenDegree n T = 2 * ⌈(minElevationA n T + 1) / 2⌉₊ := by
  unfold minElevationEvenDegree; rfl

@[simp]
theorem minElevationEvenDegree_apply (n : ℕ) (T : ℝ) :
    minElevationEvenDegree n T = 2 * ⌈(minElevationA n T + 1) / 2⌉₊ := by
  unfold minElevationEvenDegree; rfl

/-- Positive quadratic root
`m* = (n(n - 1) + √(n²(n - 1)² + 32 T n(n - 1))) / (16 T)`
from Theorem 7 (`Zhengshigao.tex` line 460). -/
noncomputable def minElevationStar (n : ℕ) (T : ℝ) : ℝ :=
  (((n * (n - 1) : ℕ) : ℝ) +
    Real.sqrt (((n * (n - 1) : ℕ) : ℝ) ^ 2 + 32 * T * ((n * (n - 1) : ℕ) : ℝ))) / (16 * T)

theorem minElevationStar_def (n : ℕ) (T : ℝ) :
    minElevationStar n T =
      (((n * (n - 1) : ℕ) : ℝ) +
        Real.sqrt (((n * (n - 1) : ℕ) : ℝ) ^ 2 + 32 * T * ((n * (n - 1) : ℕ) : ℝ))) /
        (16 * T) := by
  unfold minElevationStar; rfl

@[simp]
theorem minElevationStar_apply (n : ℕ) (T : ℝ) :
    minElevationStar n T =
      (((n * (n - 1) : ℕ) : ℝ) +
        Real.sqrt (((n * (n - 1) : ℕ) : ℝ) ^ 2 + 32 * T * ((n * (n - 1) : ℕ) : ℝ))) /
        (16 * T) := by
  unfold minElevationStar; rfl

/-- Odd candidate target degree `m_odd = 2 ⌈(max {n + 1, m*} - 1) / 2⌉ + 1` from Theorem 7
(`Zhengshigao.tex` line 459). -/
noncomputable def minElevationOddDegree (n : ℕ) (T : ℝ) : ℕ :=
  2 * ⌈(max ((n + 1 : ℕ) : ℝ) (minElevationStar n T) - 1) / 2⌉₊ + 1

theorem minElevationOddDegree_def (n : ℕ) (T : ℝ) :
    minElevationOddDegree n T =
      2 * ⌈(max ((n + 1 : ℕ) : ℝ) (minElevationStar n T) - 1) / 2⌉₊ + 1 := by
  unfold minElevationOddDegree; rfl

@[simp]
theorem minElevationOddDegree_apply (n : ℕ) (T : ℝ) :
    minElevationOddDegree n T =
      2 * ⌈(max ((n + 1 : ℕ) : ℝ) (minElevationStar n T) - 1) / 2⌉₊ + 1 := by
  unfold minElevationOddDegree; rfl

/-- The paper's minimal target degree `m = min { m_even, m_odd }` from Theorem 7
(`Zhengshigao.tex` line 450). -/
noncomputable def minElevationDegree (n : ℕ) (T : ℝ) : ℕ :=
  min (minElevationEvenDegree n T) (minElevationOddDegree n T)

theorem minElevationDegree_def (n : ℕ) (T : ℝ) :
    minElevationDegree n T = min (minElevationEvenDegree n T) (minElevationOddDegree n T) := by
  unfold minElevationDegree; rfl

@[simp]
theorem minElevationDegree_apply (n : ℕ) (T : ℝ) :
    minElevationDegree n T = min (minElevationEvenDegree n T) (minElevationOddDegree n T) := by
  unfold minElevationDegree; rfl

/-- Repaired even candidate target degree `2 ⌈max {n + 1, A + 1} / 2⌉` ensuring `m_even > n`
for every degree `n` and parameter `T`. -/
noncomputable def minElevationEvenDegreeRepaired (n : ℕ) (T : ℝ) : ℕ :=
  2 * ⌈max ((n + 1 : ℕ) : ℝ) (minElevationA n T + 1) / 2⌉₊

theorem minElevationEvenDegreeRepaired_def (n : ℕ) (T : ℝ) :
    minElevationEvenDegreeRepaired n T =
      2 * ⌈max ((n + 1 : ℕ) : ℝ) (minElevationA n T + 1) / 2⌉₊ := by
  unfold minElevationEvenDegreeRepaired; rfl

@[simp]
theorem minElevationEvenDegreeRepaired_apply (n : ℕ) (T : ℝ) :
    minElevationEvenDegreeRepaired n T =
      2 * ⌈max ((n + 1 : ℕ) : ℝ) (minElevationA n T + 1) / 2⌉₊ := by
  unfold minElevationEvenDegreeRepaired; rfl

/-- Repaired minimal target degree
`min { minElevationEvenDegreeRepaired n T, minElevationOddDegree n T }` that unconditionally
satisfies `n < m` for all `n` and `T`. -/
noncomputable def minElevationDegreeRepaired (n : ℕ) (T : ℝ) : ℕ :=
  min (minElevationEvenDegreeRepaired n T) (minElevationOddDegree n T)

theorem minElevationDegreeRepaired_def (n : ℕ) (T : ℝ) :
    minElevationDegreeRepaired n T =
      min (minElevationEvenDegreeRepaired n T) (minElevationOddDegree n T) := by
  unfold minElevationDegreeRepaired; rfl

@[simp]
theorem minElevationDegreeRepaired_apply (n : ℕ) (T : ℝ) :
    minElevationDegreeRepaired n T =
      min (minElevationEvenDegreeRepaired n T) (minElevationOddDegree n T) := by
  unfold minElevationDegreeRepaired; rfl

/-- Threshold-clamped degree elevation order `e = min(E, m - n)` from the Remark in Section 3.3
(`Zhengshigao.tex` line 513): when `m - n ≥ E`, set `e = E`, otherwise `e = m - n`. -/
def clampedElevationOrder (n m E : ℕ) : ℕ :=
  if E ≤ m - n then E else m - n

theorem clampedElevationOrder_def (n m E : ℕ) :
    clampedElevationOrder n m E = if E ≤ m - n then E else m - n := by
  unfold clampedElevationOrder; rfl

@[simp]
theorem clampedElevationOrder_apply (n m E : ℕ) :
    clampedElevationOrder n m E = if E ≤ m - n then E else m - n := by
  unfold clampedElevationOrder; rfl

/-- The clamped elevation order never exceeds the preset threshold `E`. -/
theorem clampedElevationOrder_le_threshold (n m E : ℕ) :
    clampedElevationOrder n m E ≤ E := by
  rw [clampedElevationOrder_apply]
  split_ifs with h
  · exact le_rfl
  · omega

/-- The clamped elevation order never exceeds the unconstrained elevation step count `m - n`. -/
theorem clampedElevationOrder_le_sub (n m E : ℕ) :
    clampedElevationOrder n m E ≤ m - n := by
  rw [clampedElevationOrder_apply]
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Parity of `minElevationEvenDegree n T`. -/
theorem even_minElevationEvenDegree (n : ℕ) (T : ℝ) :
    Even (minElevationEvenDegree n T) := by
  rw [minElevationEvenDegree_apply]
  exact even_two_mul _

/-- Parity of `minElevationEvenDegreeRepaired n T`. -/
theorem even_minElevationEvenDegreeRepaired (n : ℕ) (T : ℝ) :
    Even (minElevationEvenDegreeRepaired n T) := by
  rw [minElevationEvenDegreeRepaired_apply]
  exact even_two_mul _

/-- Parity of `minElevationOddDegree n T`. -/
theorem odd_minElevationOddDegree (n : ℕ) (T : ℝ) :
    Odd (minElevationOddDegree n T) := by
  rw [minElevationOddDegree_apply]
  exact odd_two_mul_add_one _

/-- Strict inequality `n < minElevationEvenDegreeRepaired n T` for all `n` and `T`. -/
theorem lt_minElevationEvenDegreeRepaired (n : ℕ) (T : ℝ) :
    n < minElevationEvenDegreeRepaired n T := by
  have h1 : ((n + 1 : ℕ) : ℝ) / 2 ≤
      max ((n + 1 : ℕ) : ℝ) (minElevationA n T + 1) / 2 :=
    div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
  have h2 : ((n + 1 : ℕ) : ℝ) / 2 ≤
      (⌈max ((n + 1 : ℕ) : ℝ) (minElevationA n T + 1) / 2⌉₊ : ℝ) :=
    h1.trans (Nat.le_ceil _)
  have h3 : ((n + 1 : ℕ) : ℝ) ≤
      ((2 * ⌈max ((n + 1 : ℕ) : ℝ) (minElevationA n T + 1) / 2⌉₊ : ℕ) : ℝ) := by
    push_cast at h2 ⊢; linarith
  have h4 : n + 1 ≤ minElevationEvenDegreeRepaired n T := by
    rw [minElevationEvenDegreeRepaired_apply]
    exact Nat.cast_le.mp h3
  omega

/-- Strict inequality `n < minElevationOddDegree n T` for all `n` and `T`. -/
theorem lt_minElevationOddDegree (n : ℕ) (T : ℝ) :
    n < minElevationOddDegree n T := by
  have h1 : (((n + 1 : ℕ) : ℝ) - 1) / 2 ≤
      (max ((n + 1 : ℕ) : ℝ) (minElevationStar n T) - 1) / 2 :=
    div_le_div_of_nonneg_right (sub_le_sub_right (le_max_left _ _) 1) (by norm_num)
  have h2 : (((n + 1 : ℕ) : ℝ) - 1) / 2 ≤
      (⌈(max ((n + 1 : ℕ) : ℝ) (minElevationStar n T) - 1) / 2⌉₊ : ℝ) :=
    h1.trans (Nat.le_ceil _)
  have h3 : ((n + 1 : ℕ) : ℝ) ≤
      ((2 * ⌈(max ((n + 1 : ℕ) : ℝ) (minElevationStar n T) - 1) / 2⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast at h2 ⊢; linarith
  have h4 : n + 1 ≤ minElevationOddDegree n T := by
    rw [minElevationOddDegree_apply]
    exact Nat.cast_le.mp h3
  omega

/-- Strict inequality `n < minElevationDegreeRepaired n T` for all `n` and `T`. -/
theorem lt_minElevationDegreeRepaired (n : ℕ) (T : ℝ) :
    n < minElevationDegreeRepaired n T := by
  rw [minElevationDegreeRepaired_apply]
  exact lt_min (lt_minElevationEvenDegreeRepaired n T) (lt_minElevationOddDegree n T)

private lemma minElevationEvenDegree_le_repaired (n : ℕ) (T : ℝ) :
    minElevationEvenDegree n T ≤ minElevationEvenDegreeRepaired n T := by
  rw [minElevationEvenDegree_apply, minElevationEvenDegreeRepaired_apply]
  refine Nat.mul_le_mul_left 2 (Nat.ceil_mono ?_)
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)

/-- Even-degree tolerance bound (`Zhengshigao.tex` lines 484--492): for any even `m ≥ 2` with
`minElevationEvenDegree n T ≤ m` and `0 < T`, `(n(n - 1) / (m(m - 1))) · N_∞(m) ≤ T`. -/
theorem even_candidate_tolerance_bound {n m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {T : ℝ} (hT : 0 < T) (hle : minElevationEvenDegree n T ≤ m) :
    (((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
      NumericalAnalysis.nairnConstant m ≤ T := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hceil : (minElevationA n T + 1) / 2 ≤
      (⌈(minElevationA n T + 1) / 2⌉₊ : ℝ) := Nat.le_ceil _
  have hm_cast : ((2 * ⌈(minElevationA n T + 1) / 2⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by
    rw [minElevationEvenDegree_apply] at hle
    exact_mod_cast hle
  have hA_le : minElevationA n T ≤ (m : ℝ) - 1 := by
    push_cast at hm_cast; linarith
  rw [minElevationA_apply, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * T)] at hA_le
  rw [NumericalAnalysis.nairnConstant_even hm_even]
  have hm_sub : (((m * (m - 1) : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hm_sub]
  have hident : (((n * (n - 1) : ℕ) : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) * ((m : ℝ) / 8) =
      ((n * (n - 1) : ℕ) : ℝ) / (8 * ((m : ℝ) - 1)) := by
    field_simp [hm_pos.ne', hm1_pos.ne']
  rw [hident, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * ((m : ℝ) - 1))]
  nlinarith

private lemma minElevationStar_quadratic_props (n : ℕ) {T : ℝ} (hT : 0 < T) :
    let N : ℝ := ((n * (n - 1) : ℕ) : ℝ)
    let s : ℝ := minElevationStar n T
    N ≤ 16 * T * s ∧ 8 * T * s ^ 2 - N * s - N = 0 := by
  intro N s
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hdisc : 0 ≤ N ^ 2 + 32 * T * N := by positivity
  have hs_def : 16 * T * s - N = Real.sqrt (N ^ 2 + 32 * T * N) := by
    dsimp [s, N]
    rw [minElevationStar_apply]
    field_simp [hT.ne']
    ring
  have h16Ts : N ≤ 16 * T * s := by
    have hsqrt : 0 ≤ Real.sqrt (N ^ 2 + 32 * T * N) := Real.sqrt_nonneg _
    linarith
  have hsq : (16 * T * s - N) ^ 2 = N ^ 2 + 32 * T * N := by
    rw [hs_def, Real.sq_sqrt hdisc]
  have h32 : 32 * T * (8 * T * s ^ 2 - N * s - N) = 0 := by linarith
  exact ⟨h16Ts, (mul_eq_zero.mp h32).resolve_left (by positivity)⟩

private lemma minElevationStar_le_of_odd_le {n m : ℕ} {T : ℝ}
    (hle : minElevationOddDegree n T ≤ m) :
    minElevationStar n T ≤ (m : ℝ) := by
  have h1 : (max ((n + 1 : ℕ) : ℝ) (minElevationStar n T) - 1) / 2 ≤
      (⌈(max ((n + 1 : ℕ) : ℝ) (minElevationStar n T) - 1) / 2⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((2 * ⌈(max ((n + 1 : ℕ) : ℝ) (minElevationStar n T) - 1) / 2⌉₊ + 1 : ℕ) : ℝ) ≤
      (m : ℝ) := by
    rw [minElevationOddDegree_apply] at hle
    exact_mod_cast hle
  push_cast at h1 h2
  exact (le_max_right _ _).trans (by linarith)

private lemma quad_nonneg_of_root_le {T N s x : ℝ} (hT : 0 < T)
    (h16Ts : N ≤ 16 * T * s) (hsx : s ≤ x)
    (hquad_s : 8 * T * s ^ 2 - N * s - N = 0) :
    0 ≤ 8 * T * x ^ 2 - N * x - N := by
  have hdiff : 8 * T * x ^ 2 - N * x - N - (8 * T * s ^ 2 - N * s - N) =
      (x - s) * (8 * T * (x + s) - N) := by ring
  have hfac1 : 0 ≤ x - s := sub_nonneg.mpr hsx
  have hfac2 : 0 ≤ 8 * T * (x + s) - N := by nlinarith
  have hprod : 0 ≤ (x - s) * (8 * T * (x + s) - N) := mul_nonneg hfac1 hfac2
  linarith

/-- Odd-degree tolerance bound (`Zhengshigao.tex` lines 494--507): for any odd `m ≥ 3` with
`minElevationOddDegree n T ≤ m` and `0 < T`, `(n(n - 1) / (m(m - 1))) · N_∞(m) ≤ T`. -/
theorem odd_candidate_tolerance_bound {n m : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m)
    {T : ℝ} (hT : 0 < T) (hle : minElevationOddDegree n T ≤ m) :
    (((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
      NumericalAnalysis.nairnConstant m ≤ T := by
  obtain ⟨h16Ts, hquad_s⟩ := minElevationStar_quadratic_props n hT
  have hs_le_m : minElevationStar n T ≤ (m : ℝ) := minElevationStar_le_of_odd_le hle
  have hquad_m : 0 ≤ 8 * T * (m : ℝ) ^ 2 - ((n * (n - 1) : ℕ) : ℝ) * (m : ℝ) -
      ((n * (n - 1) : ℕ) : ℝ) :=
    quad_nonneg_of_root_le hT h16Ts hs_le_m hquad_s
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [NumericalAnalysis.nairnConstant_odd hm_odd]
  have hm_sub : (((m * (m - 1) : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hm_sub]
  have hident : (((n * (n - 1) : ℕ) : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) *
      (((m : ℝ) ^ 2 - 1) / (8 * (m : ℝ))) =
      ((n * (n - 1) : ℕ) : ℝ) * ((m : ℝ) + 1) / (8 * (m : ℝ) ^ 2) := by
    have hsq : (m : ℝ) ^ 2 - 1 = ((m : ℝ) - 1) * ((m : ℝ) + 1) := by ring
    rw [hsq]
    field_simp [hm_pos.ne', hm1_pos.ne']
  rw [hident, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ) ^ 2)]
  linarith

private lemma tolerance_factor_le_of_repaired_le {n m : ℕ} (hnm : n < m)
    {T : ℝ} (hT : 0 < T) (hm_eq : m = minElevationDegreeRepaired n T) :
    (((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
      NumericalAnalysis.nairnConstant m ≤ T := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hT.le]
  · subst hm_eq
    rw [minElevationDegreeRepaired_apply] at hnm ⊢
    rcases min_cases (minElevationEvenDegreeRepaired n T) (minElevationOddDegree n T) with
      ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hnm ⊢
      have hev : Even (minElevationEvenDegreeRepaired n T) :=
        even_minElevationEvenDegreeRepaired n T
      have hge2 : 2 ≤ minElevationEvenDegreeRepaired n T := by
        rcases hev with ⟨q, hq⟩; omega
      exact even_candidate_tolerance_bound hge2 hev hT (minElevationEvenDegree_le_repaired n T)
    · rw [hmin] at hnm ⊢
      have hodd : Odd (minElevationOddDegree n T) := odd_minElevationOddDegree n T
      have hge3 : 3 ≤ minElevationOddDegree n T := by
        rcases hodd with ⟨q, hq⟩; omega
      exact odd_candidate_tolerance_bound hge3 hodd hT le_rfl

/-- **Theorem 7 (Exact paper formula under `n < minElevationEvenDegree n (ε / C)`)**:
When `n < minElevationEvenDegree n (ε / C)`, setting `m = minElevationDegree n (ε / C)` yields
`n < m` and guarantees that the degree-`m` rational control polygon approximates `r(t)` within
tolerance `ε` uniformly on `[0, 1]`. -/
theorem minElevationDegree_tolerance_bound {n d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (hC : 0 < rationalPolygonConst w r)
    (heven : n < minElevationEvenDegree n (ε / rationalPolygonConst w r)) :
    let m := minElevationDegree n (ε / rationalPolygonConst w r)
    ∃ hm : n < m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖NumericalAnalysis.rationalBezierEval n w r t -
        NumericalAnalysis.rationalControlPolygon hm.le w r t‖ ≤ ε := by
  intro m
  set C := rationalPolygonConst w r
  set T := ε / C
  have hT : 0 < T := div_pos hε hC
  have hm : n < m := by
    dsimp [m, T, C]
    rw [minElevationDegree_apply]
    exact lt_min heven (lt_minElevationOddDegree n _)
  refine ⟨hm, fun t ht ↦ ?_⟩
  have hdist := rational_elevated_controlPolygon_distance_bound hm hw r ht.1 ht.2
  have hfac : (((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
      NumericalAnalysis.nairnConstant m ≤ T := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hT.le]
    · have hm_def : m = min (minElevationEvenDegree n T) (minElevationOddDegree n T) := by
        dsimp [m, T, C]; rw [minElevationDegree_apply]
      rcases min_cases (minElevationEvenDegree n T) (minElevationOddDegree n T) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have hm_eq : m = minElevationEvenDegree n T := hm_def.trans hmin
        rw [hm_eq] at hm ⊢
        have hev : Even (minElevationEvenDegree n T) := even_minElevationEvenDegree n T
        have hge2 : 2 ≤ minElevationEvenDegree n T := by
          rcases hev with ⟨q, hq⟩; omega
        exact even_candidate_tolerance_bound hge2 hev hT le_rfl
      · have hm_eq : m = minElevationOddDegree n T := hm_def.trans hmin
        rw [hm_eq] at hm ⊢
        have hodd : Odd (minElevationOddDegree n T) := odd_minElevationOddDegree n T
        have hge3 : 3 ≤ minElevationOddDegree n T := by
          rcases hodd with ⟨q, hq⟩; omega
        exact odd_candidate_tolerance_bound hge3 hodd hT le_rfl
  calc
    ‖NumericalAnalysis.rationalBezierEval n w r t -
        NumericalAnalysis.rationalControlPolygon hm.le w r t‖
      ≤ (((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
          NumericalAnalysis.nairnConstant m * C := hdist
    _ ≤ T * C := mul_le_mul_of_nonneg_right hfac hC.le
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- **Theorem 7 (Repaired, unconditional for all `n`)**:
Setting `m = minElevationDegreeRepaired n (ε / C)` unconditionally satisfies `n < m` and
guarantees that the degree-`m` rational control polygon approximates `r(t)` within tolerance `ε`
uniformly on `[0, 1]` for every degree `n`. -/
theorem minElevationDegreeRepaired_tolerance_bound {n d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (hC : 0 < rationalPolygonConst w r) :
    let m := minElevationDegreeRepaired n (ε / rationalPolygonConst w r)
    ∃ hm : n < m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖NumericalAnalysis.rationalBezierEval n w r t -
        NumericalAnalysis.rationalControlPolygon hm.le w r t‖ ≤ ε := by
  intro m
  set C := rationalPolygonConst w r
  set T := ε / C
  have hT : 0 < T := div_pos hε hC
  have hm : n < m := lt_minElevationDegreeRepaired n T
  refine ⟨hm, fun t ht ↦ ?_⟩
  have hdist := rational_elevated_controlPolygon_distance_bound hm hw r ht.1 ht.2
  have hfac := tolerance_factor_le_of_repaired_le hm hT rfl
  calc
    ‖NumericalAnalysis.rationalBezierEval n w r t -
        NumericalAnalysis.rationalControlPolygon hm.le w r t‖
      ≤ (((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
          NumericalAnalysis.nairnConstant m * C := hdist
    _ ≤ T * C := mul_le_mul_of_nonneg_right hfac hC.le
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- **Erratum witness (`Zhengshigao.tex` lines 450 and 509)**:
At `n = 4, d = 1` with unit weights `w = (1, 1, 1, 1, 1)`, control points `r = (0, 1, 0, 1, 0)`,
and tolerance `ε = 10`, we have `C = 2 > 0`, `T = 5`, `A = 3/10`, and `m_even = 2 ≤ 4`, so
`minElevationDegree 4 (10 / C) ≤ 2 ≤ 4`, refuting the paper's claim that `m > n` holds
automatically without clamping `A + 1` against `n + 1`. -/
theorem minElevationDegree_le_self_counterexample :
    let w : Fin 5 → ℝ := fun _ ↦ 1
    let r : Fin 5 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![0],
        WithLp.toLp 2 ![1], WithLp.toLp 2 ![0]]
    0 < rationalPolygonConst w r ∧
      minElevationDegree 4 (10 / rationalPolygonConst w r) ≤ 4 := by
  intro w r
  have hinf : Finset.univ.inf' Finset.univ_nonempty w = 1 := by
    refine le_antisymm (Finset.inf'_le w (Finset.mem_univ 0))
      ((Finset.le_inf'_iff Finset.univ_nonempty w).mpr fun j _ ↦ le_rfl)
  have hsd_w : NumericalAnalysis.maxSecondDiff 4 w = 0 := by
    refine le_antisymm ?_ (NumericalAnalysis.maxSecondDiff_nonneg 4 w)
    rw [NumericalAnalysis.maxSecondDiff_le_iff w le_rfl]
    intro i hi
    rw [Finset.mem_Ioo] at hi
    rw [NumericalAnalysis.secondDiff_of_mem hi.1 hi.2]
    dsimp [w]
    norm_num
  have hwr_eq : (fun j ↦ w j • r j) = r := by
    ext j k
    simp [w]
  have hsd1 : ‖NumericalAnalysis.secondDiff r 1‖ = 2 := by
    rw [NumericalAnalysis.secondDiff_of_mem (by decide) (by decide)]
    change ‖r 0 - (2 : ℝ) • r 1 + r 2‖ = 2
    have hsq : ‖r 0 - (2 : ℝ) • r 1 + r 2‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [r]
      norm_num
    nlinarith [norm_nonneg (r 0 - (2 : ℝ) • r 1 + r 2)]
  have hsd2 : ‖NumericalAnalysis.secondDiff r 2‖ = 2 := by
    rw [NumericalAnalysis.secondDiff_of_mem (by decide) (by decide)]
    change ‖r 1 - (2 : ℝ) • r 2 + r 3‖ = 2
    have hsq : ‖r 1 - (2 : ℝ) • r 2 + r 3‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [r]
      norm_num
    nlinarith [norm_nonneg (r 1 - (2 : ℝ) • r 2 + r 3)]
  have hsd3 : ‖NumericalAnalysis.secondDiff r 3‖ = 2 := by
    rw [NumericalAnalysis.secondDiff_of_mem (by decide) (by decide)]
    change ‖r 2 - (2 : ℝ) • r 3 + r 4‖ = 2
    have hsq : ‖r 2 - (2 : ℝ) • r 3 + r 4‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [r]
      norm_num
    nlinarith [norm_nonneg (r 2 - (2 : ℝ) • r 3 + r 4)]
  have hsd_r : NumericalAnalysis.maxSecondDiff 4 r = 2 := by
    refine le_antisymm ?_ ?_
    · rw [NumericalAnalysis.maxSecondDiff_le_iff r (by norm_num)]
      intro i hi
      rw [Finset.mem_Ioo] at hi
      rcases show i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl
      · exact hsd1.le
      · exact hsd2.le
      · exact hsd3.le
    · exact hsd1.symm.trans_le (NumericalAnalysis.norm_secondDiff_le_maxSecondDiff r 1)
  have hC_eq : rationalPolygonConst w r = 2 := by
    rw [rationalPolygonConst_apply, hwr_eq, hsd_r, hsd_w, hinf]
    ring
  refine ⟨by rw [hC_eq]; norm_num, ?_⟩
  rw [hC_eq, minElevationDegree_apply]
  refine (Nat.min_le_left _ _).trans ?_
  rw [minElevationEvenDegree_apply, minElevationA_apply]
  have hceil : ⌈((((4 * (4 - 1) : ℕ) : ℝ) / (8 * ((10 : ℝ) / 2)) + 1) / 2)⌉₊ ≤ 1 :=
    Nat.ceil_le.mpr (by norm_num)
  omega

/-! ### Section 4: Numerical Validation Examples 2 and 3 -/

/-- Weight sequence `ω_i = (11/10)^|i - ⌊n/2⌋|` of the degree-`n` test family in Section 4,
Example 2 (`Zhengshigao.tex` line 546). -/
noncomputable def example2Weights (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  (11 / 10 : ℝ) ^ Int.natAbs ((i : ℤ) - ((n / 2 : ℕ) : ℤ))

theorem example2Weights_def (n : ℕ) :
    example2Weights n = fun i : Fin (n + 1) ↦
      (11 / 10 : ℝ) ^ Int.natAbs ((i : ℤ) - ((n / 2 : ℕ) : ℤ)) := by
  unfold example2Weights; rfl

@[simp]
theorem example2Weights_apply (n : ℕ) (i : Fin (n + 1)) :
    example2Weights n i = (11 / 10 : ℝ) ^ Int.natAbs ((i : ℤ) - ((n / 2 : ℕ) : ℤ)) := by
  unfold example2Weights; rfl

/-- Positivity of all weights in `example2Weights n`. -/
theorem example2Weights_pos (n : ℕ) (i : Fin (n + 1)) : 0 < example2Weights n i := by
  rw [example2Weights_apply]
  positivity

/-- Control points `r_i = (i, (1/20) sin(π i / n)) ∈ ℝ²` (`0 ≤ i ≤ n`) of Section 4,
Example 2 (`Zhengshigao.tex` line 547). -/
noncomputable def example2Ctrl (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(i : ℝ), (1 / 20 : ℝ) * Real.sin (Real.pi * (i : ℝ) / (n : ℝ))]

theorem example2Ctrl_def (n : ℕ) :
    example2Ctrl n = fun i : Fin (n + 1) ↦
      WithLp.toLp 2 ![(i : ℝ), (1 / 20 : ℝ) * Real.sin (Real.pi * (i : ℝ) / (n : ℝ))] := by
  unfold example2Ctrl; rfl

@[simp]
theorem example2Ctrl_apply (n : ℕ) (i : Fin (n + 1)) :
    example2Ctrl n i =
      WithLp.toLp 2 ![(i : ℝ), (1 / 20 : ℝ) * Real.sin (Real.pi * (i : ℝ) / (n : ℝ))] := by
  unfold example2Ctrl; rfl

/-- For every degree `n ≥ 2`, the adjacent weight-ratio variation of `example2Weights n` equals
`11 / 10`. -/
theorem weightVariation_example2 {n : ℕ} (hn : 2 ≤ n) :
    weightVariation (by omega : 0 < n) (example2Weights n) = 11 / 10 := by
  refine le_antisymm ?_ ?_
  · rw [weightVariation_le_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [example2Weights_apply, Fin.val_castSucc, Fin.val_succ]
      set d : ℤ := ((i : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ)
      have hd1 : (((i : ℕ) + 1 : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ) = d + 1 := by
        dsimp [d]; ring
      rw [hd1]
      rcases le_or_gt 0 d with hd_nonneg | hd_neg
      · have habs : Int.natAbs (d + 1) = Int.natAbs d + 1 := by omega
        rw [habs, pow_succ]
        have hpos : (0 : ℝ) < (11 / 10 : ℝ) ^ Int.natAbs d := by positivity
        field_simp [hpos.ne']
        norm_num
      · have habs : Int.natAbs d = Int.natAbs (d + 1) + 1 := by omega
        rw [habs, pow_succ]
        have hpos : (0 : ℝ) < (11 / 10 : ℝ) ^ Int.natAbs (d + 1) := by positivity
        field_simp [hpos.ne']
        norm_num
    · simp only [example2Weights_apply, Fin.val_castSucc, Fin.val_succ]
      set d : ℤ := ((i : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ)
      have hd1 : (((i : ℕ) + 1 : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ) = d + 1 := by
        dsimp [d]; ring
      rw [hd1]
      rcases le_or_gt 0 d with hd_nonneg | hd_neg
      · have habs : Int.natAbs (d + 1) = Int.natAbs d + 1 := by omega
        rw [habs, pow_succ]
        have hpos : (0 : ℝ) < (11 / 10 : ℝ) ^ Int.natAbs d := by positivity
        field_simp [hpos.ne']
        norm_num
      · have habs : Int.natAbs d = Int.natAbs (d + 1) + 1 := by omega
        rw [habs, pow_succ]
        have hpos : (0 : ℝ) < (11 / 10 : ℝ) ^ Int.natAbs (d + 1) := by positivity
        field_simp [hpos.ne']
        norm_num
  · have hhalf : n / 2 < n := by omega
    have h0 := succ_div_le_weightVariation (by omega : 0 < n) (example2Weights n)
      ⟨n / 2, hhalf⟩
    simp only [example2Weights_apply, Fin.val_castSucc, Fin.val_succ] at h0
    have habs0 : Int.natAbs (((n / 2 : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ)) = 0 := by simp
    have habs1 : Int.natAbs (((n / 2 + 1 : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ)) = 1 := by
      push_cast; simp
    rw [habs0, habs1] at h0
    norm_num at h0
    exact h0

/-- In Section 4, Example 2 (`ε = 1/100`, threshold `E = 800`), the threshold-clamped degree
elevation order never exceeds `800` and equals `m - n` whenever `m - n ≤ 800`. -/
theorem example2_clamped_elevation_le_threshold (n : ℕ) :
    let m := minElevationDegreeRepaired n
      ((1 / 100 : ℝ) / rationalPolygonConst (example2Weights n) (example2Ctrl n))
    clampedElevationOrder n m 800 ≤ 800 ∧
      (m - n ≤ 800 → clampedElevationOrder n m 800 = m - n) := by
  intro m
  refine ⟨clampedElevationOrder_le_threshold n m 800, fun hle ↦ ?_⟩
  rw [clampedElevationOrder_apply]
  split_ifs with h
  · omega
  · rfl

/-- In Section 4, Example 3 (`Zhengshigao.tex` line 611), taking target degree `m = n + 800` with
threshold `E = 800` produces the constant elevation order `e = 800`. -/
theorem example3_clamped_elevation_constant (n : ℕ) :
    clampedElevationOrder n (n + 800) 800 = 800 := by
  rw [clampedElevationOrder_apply, Nat.add_sub_cancel_left]
  simp

end Papers.arxiv_2510_17300
