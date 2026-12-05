module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dakang Cen, Wenlong Zhang, Junbin Zhong, "A randomized progressive iterative regularization method
for data fitting problems", arXiv:2506.03526 (2025), https://arxiv.org/abs/2506.03526. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2506_03526.SelfConsistent

/-!
# Chord-Length Parametrizations, Cubic B-Spline Knots, and Difference Operators (Section 7)

This module formalizes the curve/surface parametrizations, cubic B-spline knot vectors, initial
control-point assignments, Dirichlet second-order finite-difference operator properties, and
numerical benchmark formulas from Section 7 of Cen, Zhang, and Zhong, *A randomized progressive
iterative regularization method for data fitting problems* (`arXiv:2506.03526`):

1. **Chord-length parametrizations and cubic B-spline knots (Sections 7.1–7.2)**:
   `pointDist`, `pointDist_eq_dist` (bridging to `dist` on `EuclideanSpace ℝ (Fin d)`),
   `chordLengthParams`, `surfaceChordParamsU`, `surfaceChordParamsV`, `cubicBSplineKnots`,
   boundary/interior/monotonicity results (`cubicBSplineKnots_interior`,
   `cubicBSplineKnots_monotone`), partition-of-unity compatibility (`sum_cubicBSplineBasis_eq_one`,
   `sum_cubicBSplineClampedBasis_eq_one`), and initial control points (`initCurveCtrlPts`,
   `initSurfaceCtrlPts`).
2. **Dirichlet second-order difference operator `Γ` (Sections 7.1–7.2)**:
   exact sum-of-squares quadratic form identity `neg_dotProduct_dirichletDiff2_mulVec` and negative
   definiteness `posDef_neg_dirichletDiff2` proved via `Matrix.poissonTridiag`, together with
   invertibility `isUnit_dirichletDiff2` and `injective_mulVec_dirichletDiff2`.
3. **Numerical benchmark curves, Boy's surface, and fitting errors (Examples 7.1–7.3)**:
   `roseCurvePolar`, `blobCurvePolar`, `boySurface`, `curveFittingError`, `surfaceFittingError`,
   and the joint intended-domain witness `exists_nontrivial_selfConsistent_witness`.

## Main declarations

- `Papers.arxiv_2506_03526.pointDist`, `Papers.arxiv_2506_03526.pointDist_eq_dist`
- `Papers.arxiv_2506_03526.chordLengthParams`,
  `Papers.arxiv_2506_03526.surfaceChordParamsU`,
  `Papers.arxiv_2506_03526.surfaceChordParamsV`
- `Papers.arxiv_2506_03526.cubicBSplineKnots`,
  `Papers.arxiv_2506_03526.cubicBSplineKnots_interior`,
  `Papers.arxiv_2506_03526.cubicBSplineKnots_monotone`,
  `Papers.arxiv_2506_03526.sum_cubicBSplineClampedBasis_eq_one`
- `Papers.arxiv_2506_03526.initCurveCtrlPts`,
  `Papers.arxiv_2506_03526.initSurfaceCtrlPts`
- `Papers.arxiv_2506_03526.neg_dotProduct_dirichletDiff2_mulVec`,
  `Papers.arxiv_2506_03526.posDef_neg_dirichletDiff2`,
  `Papers.arxiv_2506_03526.isUnit_dirichletDiff2`,
  `Papers.arxiv_2506_03526.injective_mulVec_dirichletDiff2`
- `Papers.arxiv_2506_03526.roseCurvePolar`, `Papers.arxiv_2506_03526.blobCurvePolar`,
  `Papers.arxiv_2506_03526.boySurface`
- `Papers.arxiv_2506_03526.curveFittingError`,
  `Papers.arxiv_2506_03526.surfaceFittingError`,
  `Papers.arxiv_2506_03526.exists_nontrivial_selfConsistent_witness`

## Source correspondence

- `2025_data_fitting_01.tex`, Section 7 (`\label{section7.1}`,
  Examples 7.1–7.3).

## Formalization Notes

- `dirichletDiff2` (`Γ = C · tridiag(1, -2, 1)`, `C > 0`) is negative definite
  (`posDef_neg_dirichletDiff2`) rather than positive definite as stated in Section 5; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_03526

open Real
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Chord-length parametrizations, cubic B-spline knots, and initial control points -/

section Parametrization

/-- Euclidean distance between two points in `Fin d → ℝ`. -/
noncomputable def pointDist {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ c : Fin d, (u c - v c) ^ 2)

/-- Definitional formula for `pointDist`. -/
theorem pointDist_def {d : ℕ} (u v : Fin d → ℝ) :
    pointDist u v = Real.sqrt (∑ c : Fin d, (u c - v c) ^ 2) := by rfl

/-- Nonnegativity of `pointDist`. -/
theorem pointDist_nonneg {d : ℕ} (u v : Fin d → ℝ) : 0 ≤ pointDist u v :=
  Real.sqrt_nonneg _

/-- Bridge connecting `pointDist u v` to `dist (WithLp.toLp 2 u) (WithLp.toLp 2 v)` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem pointDist_eq_dist {d : ℕ} (u v : Fin d → ℝ) :
    pointDist u v = dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  rw [pointDist_def, EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- Normalized accumulated chord-length parametrization `{x_j}_{j=0}^m` for a polyline
`q : Fin (m + 1) → Fin d → ℝ`. -/
noncomputable def chordLengthParams {m d : ℕ} (q : Fin (m + 1) → Fin d → ℝ) :
    Fin (m + 1) → ℝ :=
  let total := ∑ s : Fin m, pointDist (q s.succ) (q s.castSucc)
  fun j ↦ (∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < (j : ℕ)),
    pointDist (q s.succ) (q s.castSucc)) / total

/-- Definitional formula for `chordLengthParams`. -/
theorem chordLengthParams_def {m d : ℕ} (q : Fin (m + 1) → Fin d → ℝ) (j : Fin (m + 1)) :
    chordLengthParams q j =
      (∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < (j : ℕ)),
        pointDist (q s.succ) (q s.castSucc)) /
      (∑ s : Fin m, pointDist (q s.succ) (q s.castSucc)) := by rfl

/-- Initial chord parameter satisfies `x_0 = 0`. -/
theorem chordLengthParams_zero {m d : ℕ} (q : Fin (m + 1) → Fin d → ℝ) :
    chordLengthParams q 0 = 0 := by
  simp [chordLengthParams_def]

/-- Final chord parameter satisfies `x_m = 1` whenever the polygonal chord length is positive. -/
theorem chordLengthParams_last {m d : ℕ} (q : Fin (m + 1) → Fin d → ℝ)
    (htot : 0 < ∑ s : Fin m, pointDist (q s.succ) (q s.castSucc)) :
    chordLengthParams q (Fin.last m) = 1 := by
  rw [chordLengthParams_def]
  have hfilt : Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < (Fin.last m : ℕ)) = Finset.univ := by
    ext s; simp
  rw [hfilt, div_self htot.ne']

/-- Step recurrence `x_{j+1} = x_j + ‖q_{j+1} - q_j‖ / total` for `chordLengthParams`. -/
theorem chordLengthParams_succ {m d : ℕ} (q : Fin (m + 1) → Fin d → ℝ) (j : Fin m) :
    chordLengthParams q j.succ =
      chordLengthParams q j.castSucc +
        pointDist (q j.succ) (q j.castSucc) /
          (∑ s : Fin m, pointDist (q s.succ) (q s.castSucc)) := by
  rw [chordLengthParams_def, chordLengthParams_def]
  have hfilt : Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < (j.succ : ℕ)) =
      insert j (Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < (j.castSucc : ℕ))) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hjnot : j ∉ Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < (j.castSucc : ℕ)) := by
    simp
  rw [hfilt, Finset.sum_insert hjnot, add_comm (pointDist (q j.succ) (q j.castSucc)), add_div]

/-- Monotonicity of the normalized accumulated chord-length parametrization. -/
theorem chordLengthParams_monotone {m d : ℕ} (q : Fin (m + 1) → Fin d → ℝ) :
    Monotone (chordLengthParams q) := by
  intro i j hij
  rw [chordLengthParams_def, chordLengthParams_def]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ pointDist_nonneg _ _)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ pointDist_nonneg _ _)
  intro s hs
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, lt_of_lt_of_le hs.2 hij⟩

/-- Surface chord-length parametrization in the `u`-direction for a grid `Q`. -/
noncomputable def surfaceChordParamsU {m p d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ) :
    Fin (m + 1) → ℝ :=
  let total := ∑ s : Fin m, ∑ t : Fin (p + 1), pointDist (Q s.succ t) (Q s.castSucc t)
  fun h ↦ (∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < (h : ℕ)),
    ∑ t : Fin (p + 1), pointDist (Q s.succ t) (Q s.castSucc t)) / total

/-- Definitional formula for `surfaceChordParamsU`. -/
theorem surfaceChordParamsU_def {m p d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ)
    (h : Fin (m + 1)) :
    surfaceChordParamsU Q h =
      (∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < (h : ℕ)),
        ∑ t : Fin (p + 1), pointDist (Q s.succ t) (Q s.castSucc t)) /
      (∑ s : Fin m, ∑ t : Fin (p + 1), pointDist (Q s.succ t) (Q s.castSucc t)) := by rfl

/-- Initial `u`-direction surface chord parameter satisfies `x_0 = 0`. -/
theorem surfaceChordParamsU_zero {m p d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ) :
    surfaceChordParamsU Q 0 = 0 := by
  simp [surfaceChordParamsU_def]

/-- Final `u`-direction surface chord parameter satisfies `x_m = 1` when the total chord sum is
positive. -/
theorem surfaceChordParamsU_last {m p d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ)
    (htot : 0 < ∑ s : Fin m, ∑ t : Fin (p + 1), pointDist (Q s.succ t) (Q s.castSucc t)) :
    surfaceChordParamsU Q (Fin.last m) = 1 := by
  rw [surfaceChordParamsU_def]
  have hfilt : Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < (Fin.last m : ℕ)) = Finset.univ := by
    ext s; simp
  rw [hfilt, div_self htot.ne']

/-- Step recurrence for `surfaceChordParamsU`. -/
theorem surfaceChordParamsU_succ {m p d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ)
    (h : Fin m) :
    surfaceChordParamsU Q h.succ =
      surfaceChordParamsU Q h.castSucc +
        (∑ t : Fin (p + 1), pointDist (Q h.succ t) (Q h.castSucc t)) /
          (∑ s : Fin m, ∑ t : Fin (p + 1), pointDist (Q s.succ t) (Q s.castSucc t)) := by
  rw [surfaceChordParamsU_def, surfaceChordParamsU_def]
  have hfilt : Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < (h.succ : ℕ)) =
      insert h (Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < (h.castSucc : ℕ))) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnot : h ∉ Finset.univ.filter (fun s : Fin m ↦ (s : ℕ) < (h.castSucc : ℕ)) := by simp
  rw [hfilt, Finset.sum_insert hnot, add_comm (∑ t : Fin (p + 1), _), add_div]

/-- Monotonicity of the `u`-direction surface chord-length parametrization. -/
theorem surfaceChordParamsU_monotone {m p d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ) :
    Monotone (surfaceChordParamsU Q) := by
  intro i j hij
  rw [surfaceChordParamsU_def, surfaceChordParamsU_def]
  refine div_le_div_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pointDist_nonneg _ _)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pointDist_nonneg _ _)
  intro s hs
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, lt_of_lt_of_le hs.2 hij⟩

/-- Surface chord-length parametrization in the `v`-direction for a grid `Q`. -/
noncomputable def surfaceChordParamsV {m p d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ) :
    Fin (p + 1) → ℝ :=
  let total := ∑ t : Fin p, ∑ s : Fin (m + 1), pointDist (Q s t.succ) (Q s t.castSucc)
  fun l ↦ (∑ t ∈ Finset.univ.filter (fun t : Fin p ↦ (t : ℕ) < (l : ℕ)),
    ∑ s : Fin (m + 1), pointDist (Q s t.succ) (Q s t.castSucc)) / total

/-- Definitional formula for `surfaceChordParamsV`. -/
theorem surfaceChordParamsV_def {m p d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ)
    (l : Fin (p + 1)) :
    surfaceChordParamsV Q l =
      (∑ t ∈ Finset.univ.filter (fun t : Fin p ↦ (t : ℕ) < (l : ℕ)),
        ∑ s : Fin (m + 1), pointDist (Q s t.succ) (Q s t.castSucc)) /
      (∑ t : Fin p, ∑ s : Fin (m + 1), pointDist (Q s t.succ) (Q s t.castSucc)) := by rfl

/-- Initial `v`-direction surface chord parameter satisfies `y_0 = 0`. -/
theorem surfaceChordParamsV_zero {m p d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ) :
    surfaceChordParamsV Q 0 = 0 := by
  simp [surfaceChordParamsV_def]

/-- Final `v`-direction surface chord parameter satisfies `y_p = 1` when the total chord sum is
positive. -/
theorem surfaceChordParamsV_last {m p d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ)
    (htot : 0 < ∑ t : Fin p, ∑ s : Fin (m + 1), pointDist (Q s t.succ) (Q s t.castSucc)) :
    surfaceChordParamsV Q (Fin.last p) = 1 := by
  rw [surfaceChordParamsV_def]
  have hfilt : Finset.univ.filter (fun t : Fin p ↦ (t : ℕ) < (Fin.last p : ℕ)) = Finset.univ := by
    ext t; simp
  rw [hfilt, div_self htot.ne']

/-- Step recurrence for `surfaceChordParamsV`. -/
theorem surfaceChordParamsV_succ {m p d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ)
    (l : Fin p) :
    surfaceChordParamsV Q l.succ =
      surfaceChordParamsV Q l.castSucc +
        (∑ s : Fin (m + 1), pointDist (Q s l.succ) (Q s l.castSucc)) /
          (∑ t : Fin p, ∑ s : Fin (m + 1), pointDist (Q s t.succ) (Q s t.castSucc)) := by
  rw [surfaceChordParamsV_def, surfaceChordParamsV_def]
  have hfilt : Finset.univ.filter (fun t : Fin p ↦ (t : ℕ) < (l.succ : ℕ)) =
      insert l (Finset.univ.filter (fun t : Fin p ↦ (t : ℕ) < (l.castSucc : ℕ))) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnot : l ∉ Finset.univ.filter (fun t : Fin p ↦ (t : ℕ) < (l.castSucc : ℕ)) := by simp
  rw [hfilt, Finset.sum_insert hnot, add_comm (∑ s : Fin (m + 1), _), add_div]

/-- Monotonicity of the `v`-direction surface chord-length parametrization. -/
theorem surfaceChordParamsV_monotone {m p d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ) :
    Monotone (surfaceChordParamsV Q) := by
  intro i j hij
  rw [surfaceChordParamsV_def, surfaceChordParamsV_def]
  refine div_le_div_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pointDist_nonneg _ _)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pointDist_nonneg _ _)
  intro t ht
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, lt_of_lt_of_le ht.2 hij⟩

/-- Clamped cubic B-spline knot vector `{0,0,0,0, xbar_4, ..., xbar_{n₁}, 1,1,1,1}` constructed by
averaging/interpolating parameter sequence `x : Fin (m + 1) → ℝ`. -/
noncomputable def cubicBSplineKnots {m : ℕ} (x : Fin (m + 1) → ℝ) (n₁ : ℕ) : ℕ → ℝ :=
  let d : ℝ := (m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)
  fun idx ↦
    if idx ≤ 3 then 0
    else if idx ≤ n₁ then
      let j : ℕ := idx - 3
      let i : ℕ := Nat.floor ((j : ℝ) * d)
      let α : ℝ := (j : ℝ) * d - (i : ℝ)
      (1 - α) * x ⟨min (i - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ +
        α * x ⟨min i m, Nat.lt_succ_of_le (min_le_right _ _)⟩
    else 1

/-- Definitional formula for `cubicBSplineKnots`. -/
theorem cubicBSplineKnots_def {m : ℕ} (x : Fin (m + 1) → ℝ) (n₁ idx : ℕ) :
    cubicBSplineKnots x n₁ idx =
      let d : ℝ := (m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)
      if idx ≤ 3 then 0
      else if idx ≤ n₁ then
        let j : ℕ := idx - 3
        let i : ℕ := Nat.floor ((j : ℝ) * d)
        let α : ℝ := (j : ℝ) * d - (i : ℝ)
        (1 - α) * x ⟨min (i - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ +
          α * x ⟨min i m, Nat.lt_succ_of_le (min_le_right _ _)⟩
      else 1 := by rfl

/-- Boundary knots of `cubicBSplineKnots` at `idx ≤ 3` equal `0`. -/
theorem cubicBSplineKnots_left {m : ℕ} (x : Fin (m + 1) → ℝ) (n₁ idx : ℕ) (h : idx ≤ 3) :
    cubicBSplineKnots x n₁ idx = 0 := by
  simp [cubicBSplineKnots_def, h]

/-- Boundary knots of `cubicBSplineKnots` at `idx > n₁` (`3 < idx`) equal `1`. -/
theorem cubicBSplineKnots_right {m : ℕ} (x : Fin (m + 1) → ℝ) (n₁ idx : ℕ) (h1 : 3 < idx)
    (h2 : n₁ < idx) : cubicBSplineKnots x n₁ idx = 1 := by
  simp [cubicBSplineKnots_def, not_le.mpr h1, not_le.mpr h2]

/-- Interior knot index bounds: whenever `n₁ - 3 ≤ m` and `4 ≤ idx ≤ n₁`, the floor index
`i = ⌊(idx - 3) * (m + 1) / (n₁ - 2)⌋` satisfies `1 ≤ i ∧ i ≤ m` (so neither `i - 1` nor `i` is
clamped). -/
theorem cubicBSplineKnots_interior {m n₁ idx : ℕ} (hm : n₁ - 3 ≤ m)
    (h1 : 4 ≤ idx) (h2 : idx ≤ n₁) :
    let d : ℝ := (m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)
    let j : ℕ := idx - 3
    let i : ℕ := Nat.floor ((j : ℝ) * d)
    1 ≤ i ∧ i ≤ m := by
  intro d j i
  have hn1_ge : 4 ≤ n₁ := h1.trans h2
  have hn1_pos : (0 : ℝ) < ((n₁ - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n₁ - 2)
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have h1_le_d : 1 ≤ d := by
    dsimp only [d]
    rw [one_le_div hn1_pos]
    exact_mod_cast (by omega : n₁ - 2 ≤ m + 1)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ idx - 3)
  have hlow : 1 ≤ (j : ℝ) * d := by
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (j : ℝ) * d := mul_le_mul hj1 h1_le_d zero_le_one (by positivity)
  have hi1 : 1 ≤ i := (Nat.one_le_floor_iff _).mpr hlow
  have hj_lt : (j : ℝ) < ((n₁ - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : idx - 3 < n₁ - 2)
  have hj_div_lt : (j : ℝ) / ((n₁ - 2 : ℕ) : ℝ) < 1 := (div_lt_one hn1_pos).mpr hj_lt
  have hup : (j : ℝ) * d < (m + 1 : ℝ) := by
    calc (j : ℝ) * d = ((j : ℝ) / ((n₁ - 2 : ℕ) : ℝ)) * (m + 1 : ℝ) := by
          dsimp only [d]; ring
      _ < 1 * (m + 1 : ℝ) := mul_lt_mul_of_pos_right hj_div_lt hm_pos
      _ = (m + 1 : ℝ) := one_mul _
  have hi_le : (i : ℝ) ≤ (j : ℝ) * d := Nat.floor_le (by positivity)
  have him_lt : i < m + 1 := by
    exact_mod_cast hi_le.trans_lt hup
  exact ⟨hi1, Nat.le_of_lt_succ him_lt⟩

/-- Unclamped interior knot formula `(1 - α) * x_{i-1} + α * x_i` when `n₁ - 3 ≤ m` and
`4 ≤ idx ≤ n₁`. -/
theorem cubicBSplineKnots_interior_eq {m n₁ idx : ℕ} (hm : n₁ - 3 ≤ m)
    (h1 : 4 ≤ idx) (h2 : idx ≤ n₁) (x : Fin (m + 1) → ℝ) :
    let d : ℝ := (m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)
    let j : ℕ := idx - 3
    let i : ℕ := Nat.floor ((j : ℝ) * d)
    let α : ℝ := (j : ℝ) * d - (i : ℝ)
    cubicBSplineKnots x n₁ idx =
      (1 - α) * x ⟨i - 1,
          Nat.lt_succ_of_le ((Nat.sub_le _ 1).trans (cubicBSplineKnots_interior hm h1 h2).2)⟩ +
        α * x ⟨i, Nat.lt_succ_of_le (cubicBSplineKnots_interior hm h1 h2).2⟩ := by
  intro d j i α
  have hi_le : i ≤ m := (cubicBSplineKnots_interior hm h1 h2).2
  have hi1_le : i - 1 ≤ m := (Nat.sub_le i 1).trans hi_le
  rw [cubicBSplineKnots_def]
  simp only [show ¬ idx ≤ 3 by omega, h2, ↓reduceIte]
  simp only [d, j, i, α, min_eq_left hi1_le, min_eq_left hi_le]

private lemma linear_interp_mono {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : Monotone x)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    let f : ℝ → ℝ := fun t ↦
      let i := Nat.floor t
      let α := t - (i : ℝ)
      (1 - α) * x ⟨min (i - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ +
        α * x ⟨min i m, Nat.lt_succ_of_le (min_le_right _ _)⟩
    f t₁ ≤ f t₂ := by
  intro f
  set i₁ := Nat.floor t₁
  set i₂ := Nat.floor t₂
  have hi_le : i₁ ≤ i₂ := Nat.floor_mono hle
  have hα₁0 : 0 ≤ t₁ - (i₁ : ℝ) := sub_nonneg.mpr (Nat.floor_le ht₁)
  have hα₁1 : t₁ - (i₁ : ℝ) ≤ 1 := by
    have := Nat.lt_floor_add_one t₁
    linarith
  have hα₂0 : 0 ≤ t₂ - (i₂ : ℝ) := sub_nonneg.mpr (Nat.floor_le (ht₁.trans hle))
  have hα₂1 : t₂ - (i₂ : ℝ) ≤ 1 := by
    have := Nat.lt_floor_add_one t₂
    linarith
  have hstep1 : x ⟨min (i₁ - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ ≤
      x ⟨min i₁ m, Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
    hx (Fin.mk_le_mk.mpr (min_le_min_right m (Nat.sub_le i₁ 1)))
  have hstep2 : x ⟨min (i₂ - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ ≤
      x ⟨min i₂ m, Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
    hx (Fin.mk_le_mk.mpr (min_le_min_right m (Nat.sub_le i₂ 1)))
  rcases eq_or_lt_of_le hi_le with heq | hlt
  · dsimp only [f]
    change (1 - (t₁ - (i₁ : ℝ))) * x ⟨min (i₁ - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ +
        (t₁ - (i₁ : ℝ)) * x ⟨min i₁ m, Nat.lt_succ_of_le (min_le_right _ _)⟩ ≤
      (1 - (t₂ - (i₂ : ℝ))) * x ⟨min (i₂ - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ +
        (t₂ - (i₂ : ℝ)) * x ⟨min i₂ m, Nat.lt_succ_of_le (min_le_right _ _)⟩
    rw [heq]
    have hdiff : t₁ - (i₂ : ℝ) ≤ t₂ - (i₂ : ℝ) := sub_le_sub_right hle _
    nlinarith
  · have hi1_le : i₁ ≤ i₂ - 1 := Nat.le_sub_one_of_lt hlt
    have hmid : x ⟨min i₁ m, Nat.lt_succ_of_le (min_le_right _ _)⟩ ≤
        x ⟨min (i₂ - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
      hx (Fin.mk_le_mk.mpr (min_le_min_right m hi1_le))
    dsimp only [f]
    have hL : (1 - (t₁ - (i₁ : ℝ))) * x ⟨min (i₁ - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ +
        (t₁ - (i₁ : ℝ)) * x ⟨min i₁ m, Nat.lt_succ_of_le (min_le_right _ _)⟩ ≤
        x ⟨min i₁ m, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by nlinarith
    have hR : x ⟨min (i₂ - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ ≤
        (1 - (t₂ - (i₂ : ℝ))) * x ⟨min (i₂ - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ +
        (t₂ - (i₂ : ℝ)) * x ⟨min i₂ m, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by nlinarith
    exact (hL.trans hmid).trans hR

/-- Monotonicity of `cubicBSplineKnots` when `x` is monotone with values in `[0, 1]`. -/
theorem cubicBSplineKnots_monotone {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : Monotone x)
    (hx0 : 0 ≤ x 0) (hx1 : x (Fin.last m) ≤ 1) (n₁ : ℕ) :
    Monotone (cubicBSplineKnots x n₁) := by
  intro a b hab
  simp only [cubicBSplineKnots_def]
  have hx_nonneg : ∀ k : Fin (m + 1), 0 ≤ x k := fun k ↦ hx0.trans (hx (Fin.zero_le k))
  have hx_le_one : ∀ k : Fin (m + 1), x k ≤ 1 := fun k ↦ (hx (Fin.le_last k)).trans hx1
  have hd_nonneg : 0 ≤ ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)) := by positivity
  split_ifs with ha3 hb3 hbn1 han1 hb3' hbn1'
  · exact le_rfl
  · have ht : 0 ≤ ((b - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) hd_nonneg
    have hα0 : 0 ≤ ((b - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)) -
        (Nat.floor (((b - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ))) : ℝ) :=
      sub_nonneg.mpr (Nat.floor_le ht)
    have hα1 : ((b - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)) -
        (Nat.floor (((b - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ))) : ℝ) ≤ 1 := by
      have := Nat.lt_floor_add_one (((b - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)))
      linarith
    exact add_nonneg (mul_nonneg (by linarith) (hx_nonneg _)) (mul_nonneg hα0 (hx_nonneg _))
  · exact zero_le_one
  · omega
  · have ht₁ : 0 ≤ ((a - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) hd_nonneg
    have hle : ((a - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)) ≤
        ((b - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hab 3)) hd_nonneg
    exact linear_interp_mono hx ht₁ hle
  · have ht : 0 ≤ ((a - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) hd_nonneg
    have hα0 : 0 ≤ ((a - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)) -
        (Nat.floor (((a - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ))) : ℝ) :=
      sub_nonneg.mpr (Nat.floor_le ht)
    have hα1 : ((a - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)) -
        (Nat.floor (((a - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ))) : ℝ) ≤ 1 := by
      have := Nat.lt_floor_add_one (((a - 3 : ℕ) : ℝ) * ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)))
      linarith
    have h1 := hx_le_one ⟨min (Nat.floor (((a - 3 : ℕ) : ℝ) *
      ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ))) - 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have h2 := hx_le_one ⟨min (Nat.floor (((a - 3 : ℕ) : ℝ) *
      ((m + 1 : ℝ) / ((n₁ - 2 : ℕ) : ℝ)))) m, Nat.lt_succ_of_le (min_le_right _ _)⟩
    nlinarith
  · omega
  · omega
  · exact le_rfl

/-- Partition of unity for the cubic B-spline basis (`p = 3`) over `cubicBSplineKnots x n₁` on
`[0, 1)` whenever `3 ≤ n₁` and `x` is monotone with values in `[0, 1]`. -/
theorem sum_cubicBSplineBasis_eq_one {m n₁ : ℕ} (hn₁ : 3 ≤ n₁) {x : Fin (m + 1) → ℝ}
    (hx : Monotone x) (hx0 : 0 ≤ x 0) (hx1 : x (Fin.last m) ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∑ i : Fin (n₁ + 1), BSpline.basis (cubicBSplineKnots x n₁) 3 i t = 1 := by
  have hmono := cubicBSplineKnots_monotone hx hx0 hx1 n₁
  have hleft : cubicBSplineKnots x n₁ 3 = 0 := cubicBSplineKnots_left x n₁ 3 le_rfl
  have hright : cubicBSplineKnots x n₁ (n₁ + 1) = 1 :=
    cubicBSplineKnots_right x n₁ (n₁ + 1) (by omega) (Nat.lt_succ_self n₁)
  exact BSpline.sum_basis_fin_eq_one hmono hn₁ (by rwa [hleft, hright])

/-- Closed-interval partition of unity on `[0, 1]` for the clamped cubic B-spline basis over
`cubicBSplineKnots x n₁` whenever `3 ≤ n₁` and `x` is monotone with values in `[0, 1]`. -/
theorem sum_cubicBSplineClampedBasis_eq_one {m n₁ : ℕ} (hn₁ : 3 ≤ n₁) {x : Fin (m + 1) → ℝ}
    (hx : Monotone x) (hx0 : 0 ≤ x 0) (hx1 : x (Fin.last m) ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin (n₁ + 1), BSpline.clampedBasis (cubicBSplineKnots x n₁) 3 n₁ i t = 1 := by
  have hmono := cubicBSplineKnots_monotone hx hx0 hx1 n₁
  have hleft : cubicBSplineKnots x n₁ 3 = 0 := cubicBSplineKnots_left x n₁ 3 le_rfl
  have hright : cubicBSplineKnots x n₁ (n₁ + 1) = 1 :=
    cubicBSplineKnots_right x n₁ (n₁ + 1) (by omega) (Nat.lt_succ_self n₁)
  exact BSpline.sum_clampedBasis_fin_eq_one hmono hn₁
    (by rw [hleft, hright]; exact zero_lt_one) (by rwa [hleft, hright])

/-- Initial curve control points `p_i^(0) = q_{⌊m * i / n₁⌋}`. -/
def initCurveCtrlPts {m n₁ d : ℕ} (q : Fin (m + 1) → Fin d → ℝ) :
    Fin (n₁ + 1) → Fin d → ℝ :=
  fun i ↦ q ⟨(m * (i : ℕ)) / n₁, Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
    rw [mul_comm]
    exact Nat.mul_le_mul_right m (Nat.le_of_lt_succ i.isLt)))⟩

/-- Definitional formula for `initCurveCtrlPts`. -/
theorem initCurveCtrlPts_def {m n₁ d : ℕ} (q : Fin (m + 1) → Fin d → ℝ) (i : Fin (n₁ + 1)) :
    initCurveCtrlPts (n₁ := n₁) q i =
      q ⟨(m * (i : ℕ)) / n₁, Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
        rw [mul_comm]
        exact Nat.mul_le_mul_right m (Nat.le_of_lt_succ i.isLt)))⟩ := by rfl

/-- Initial curve control point `p_0^(0) = q_0`. -/
@[simp]
theorem initCurveCtrlPts_zero {m n₁ d : ℕ} (q : Fin (m + 1) → Fin d → ℝ) :
    initCurveCtrlPts (n₁ := n₁) q 0 = q 0 := by
  simp [initCurveCtrlPts_def]

/-- Final initial curve control point `p_{n₁}^(0) = q_m` when `0 < n₁`. -/
@[simp]
theorem initCurveCtrlPts_last {m n₁ d : ℕ} (hn₁ : 0 < n₁) (q : Fin (m + 1) → Fin d → ℝ) :
    initCurveCtrlPts (n₁ := n₁) q (Fin.last n₁) = q (Fin.last m) := by
  simp only [initCurveCtrlPts_def]
  congr 1
  exact Fin.ext (Nat.mul_div_cancel m hn₁)

/-- Initial surface control points `P_{i j}^(0) = Q_{⌊m * i / n₁⌋, ⌊p * j / n₂⌋}`. -/
def initSurfaceCtrlPts {m p n₁ n₂ d : ℕ} (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ) :
    Fin (n₁ + 1) → Fin (n₂ + 1) → Fin d → ℝ :=
  fun i j ↦ Q
    ⟨(m * (i : ℕ)) / n₁, Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
      rw [mul_comm]
      exact Nat.mul_le_mul_right m (Nat.le_of_lt_succ i.isLt)))⟩
    ⟨(p * (j : ℕ)) / n₂, Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
      rw [mul_comm]
      exact Nat.mul_le_mul_right p (Nat.le_of_lt_succ j.isLt)))⟩

/-- Definitional formula for `initSurfaceCtrlPts`. -/
theorem initSurfaceCtrlPts_def {m p n₁ n₂ d : ℕ}
    (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ) (i : Fin (n₁ + 1)) (j : Fin (n₂ + 1)) :
    initSurfaceCtrlPts (n₁ := n₁) (n₂ := n₂) Q i j =
      Q ⟨(m * (i : ℕ)) / n₁, Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
          rw [mul_comm]
          exact Nat.mul_le_mul_right m (Nat.le_of_lt_succ i.isLt)))⟩
        ⟨(p * (j : ℕ)) / n₂, Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
          rw [mul_comm]
          exact Nat.mul_le_mul_right p (Nat.le_of_lt_succ j.isLt)))⟩ := by rfl

/-- Corner initial surface control point `P_{0,0}^(0) = Q_{0,0}`. -/
@[simp]
theorem initSurfaceCtrlPts_zero_zero {m p n₁ n₂ d : ℕ}
    (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ) :
    initSurfaceCtrlPts (n₁ := n₁) (n₂ := n₂) Q 0 0 = Q 0 0 := by
  simp [initSurfaceCtrlPts_def]

/-- Corner initial surface control point `P_{n₁, n₂}^(0) = Q_{m, p}` when `0 < n₁`, `0 < n₂`. -/
@[simp]
theorem initSurfaceCtrlPts_last_last {m p n₁ n₂ d : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (Q : Fin (m + 1) → Fin (p + 1) → Fin d → ℝ) :
    initSurfaceCtrlPts (n₁ := n₁) (n₂ := n₂) Q (Fin.last n₁) (Fin.last n₂) =
      Q (Fin.last m) (Fin.last p) := by
  simp only [initSurfaceCtrlPts_def]
  congr 1
  · exact Fin.ext (Nat.mul_div_cancel m hn₁)
  · exact Fin.ext (Nat.mul_div_cancel p hn₂)

end Parametrization

/-! ### 2. Dirichlet second-order difference operator properties -/

section DifferenceMatrix

/-- Exact sum-of-squares quadratic form identity for `-dirichletDiff2 (n + 1) C`. -/
theorem neg_dotProduct_dirichletDiff2_mulVec (n : ℕ) (C : ℝ) (x : Fin (n + 1) → ℝ) :
    -(x ⬝ᵥ (dirichletDiff2 (n + 1) C *ᵥ x)) =
      C * (x 0 ^ 2 + (∑ i : Fin n, (x i.castSucc - x i.succ) ^ 2) + x (Fin.last n) ^ 2) := by
  rw [← dotProduct_neg, ← Matrix.neg_mulVec, neg_dirichletDiff2, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec_poissonTridiag_succ]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For `C > 0`, `-dirichletDiff2 (n + 1) C` is strictly positive definite (`PosDef`). -/
theorem posDef_neg_dirichletDiff2 (n : ℕ) {C : ℝ} (hC : 0 < C) :
    (-dirichletDiff2 (n + 1) C).PosDef := by
  rw [neg_dirichletDiff2]
  exact (Matrix.posDef_poissonTridiag (n + 1)).smul hC

/-- For `C > 0`, `dirichletDiff2 (n + 1) C` is nonsingular (`IsUnit`). -/
theorem isUnit_dirichletDiff2 (n : ℕ) {C : ℝ} (hC : 0 < C) :
    IsUnit (dirichletDiff2 (n + 1) C) := by
  have hneg : IsUnit (-dirichletDiff2 (n + 1) C) := (posDef_neg_dirichletDiff2 n hC).isUnit
  simpa using hneg.neg

/-- For `C > 0`, `(dirichletDiff2 (n + 1) C).mulVec` is injective. -/
theorem injective_mulVec_dirichletDiff2 (n : ℕ) {C : ℝ} (hC : 0 < C) :
    Function.Injective (dirichletDiff2 (n + 1) C).mulVec := by
  have hneg := posDef_neg_dirichletDiff2 n hC
  intro x y hxy
  have hdiff : (-dirichletDiff2 (n + 1) C) *ᵥ (x - y) = 0 := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_sub, hxy, sub_self, neg_zero]
  by_contra hne
  have hpos := hneg.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [hdiff, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end DifferenceMatrix

/-! ### 3. Benchmark curve/surface parametrizations, fitting errors, and witness -/

section NumericalExamples

/-- Rose-type polar curve `(sin (θ / 4) * cos θ, sin (θ / 4) * sin θ)`. -/
noncomputable def roseCurvePolar (θ : ℝ) : Fin 2 → ℝ :=
  ![Real.sin (θ / 4) * Real.cos θ, Real.sin (θ / 4) * Real.sin θ]

/-- Definitional formula for `roseCurvePolar`. -/
theorem roseCurvePolar_def (θ : ℝ) :
    roseCurvePolar θ = ![Real.sin (θ / 4) * Real.cos θ, Real.sin (θ / 4) * Real.sin θ] := by rfl

/-- Squared Euclidean radius of `roseCurvePolar θ` equals `(sin (θ / 4)) ^ 2`. -/
theorem roseCurvePolar_norm_sq (θ : ℝ) :
    ∑ c : Fin 2, (roseCurvePolar θ c) ^ 2 = (Real.sin (θ / 4)) ^ 2 := by
  simp only [roseCurvePolar_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (Real.sin (θ / 4) * Real.cos θ) ^ 2 + (Real.sin (θ / 4) * Real.sin θ) ^ 2
      = (Real.sin (θ / 4)) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = (Real.sin (θ / 4)) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Blob-shaped polar curve with radial function `1 + 2 cos (2θ + 1/2) + 2 cos (3θ + 1/2)`. -/
noncomputable def blobCurvePolar (θ : ℝ) : Fin 2 → ℝ :=
  let r := 1 + 2 * Real.cos (2 * θ + 1 / 2) + 2 * Real.cos (3 * θ + 1 / 2)
  ![r * Real.cos θ, r * Real.sin θ]

/-- Definitional formula for `blobCurvePolar`. -/
theorem blobCurvePolar_def (θ : ℝ) :
    blobCurvePolar θ =
      let r := 1 + 2 * Real.cos (2 * θ + 1 / 2) + 2 * Real.cos (3 * θ + 1 / 2)
      ![r * Real.cos θ, r * Real.sin θ] := by rfl

/-- Squared Euclidean radius of `blobCurvePolar θ`. -/
theorem blobCurvePolar_norm_sq (θ : ℝ) :
    ∑ c : Fin 2, (blobCurvePolar θ c) ^ 2 =
      (1 + 2 * Real.cos (2 * θ + 1 / 2) + 2 * Real.cos (3 * θ + 1 / 2)) ^ 2 := by
  simp only [blobCurvePolar_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  set r := 1 + 2 * Real.cos (2 * θ + 1 / 2) + 2 * Real.cos (3 * θ + 1 / 2)
  calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Parametric Boy's surface `(x, y, z)(t, s)` on `[-π, π] × [-π, π]`. -/
noncomputable def boySurface (t s : ℝ) : Fin 3 → ℝ :=
  let denom := Real.sqrt 2 - Real.sin (2 * t) * Real.sin (3 * s)
  ![(2 / 3) * (Real.cos t * Real.cos (2 * t) + Real.sqrt 2 * Real.sin t * Real.cos s) *
      Real.cos t / denom,
    (2 / 3) * (Real.cos t * Real.sin (2 * t) - Real.sqrt 2 * Real.sin t * Real.sin s) *
      Real.cos t / denom,
    Real.sqrt 2 * Real.cos t * Real.cos t / denom]

/-- Definitional formula for `boySurface`. -/
theorem boySurface_def (t s : ℝ) :
    boySurface t s =
      let denom := Real.sqrt 2 - Real.sin (2 * t) * Real.sin (3 * s)
      ![(2 / 3) * (Real.cos t * Real.cos (2 * t) + Real.sqrt 2 * Real.sin t * Real.cos s) *
          Real.cos t / denom,
        (2 / 3) * (Real.cos t * Real.sin (2 * t) - Real.sqrt 2 * Real.sin t * Real.sin s) *
          Real.cos t / denom,
        Real.sqrt 2 * Real.cos t * Real.cos t / denom] := by rfl

/-- The denominator `√2 - sin(2t) sin(3s)` of `boySurface` is strictly positive everywhere. -/
theorem boySurface_denom_pos (t s : ℝ) :
    0 < Real.sqrt 2 - Real.sin (2 * t) * Real.sin (3 * s) := by
  have h1 : |Real.sin (2 * t) * Real.sin (3 * s)| ≤ 1 := by
    rw [abs_mul]
    calc |Real.sin (2 * t)| * |Real.sin (3 * s)|
        ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _)
          zero_le_one
      _ = 1 := one_mul 1
  have hle : Real.sin (2 * t) * Real.sin (3 * s) ≤ 1 := (abs_le.mp h1).2
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

/-- Well-definedness of `boySurface` at `(0, 0)` as `(2 / (3 √2), 0, 1)`. -/
theorem boySurface_zero_zero :
    boySurface 0 0 = ![2 / (3 * Real.sqrt 2), 0, 1] := by
  ext c
  fin_cases c <;> simp [boySurface_def]; ring

/-- Relative curve fitting error `‖A p* - A p̄‖₂² / ‖A p̄‖₂²`. -/
noncomputable def curveFittingError {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (pStar pExact : Fin n → ℝ) : ℝ :=
  (∑ i : Fin m, ((A *ᵥ pStar - A *ᵥ pExact) i) ^ 2) / (∑ i : Fin m, ((A *ᵥ pExact) i) ^ 2)

/-- Definitional formula for `curveFittingError`. -/
theorem curveFittingError_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (pStar pExact : Fin n → ℝ) :
    curveFittingError A pStar pExact =
      (∑ i : Fin m, ((A *ᵥ pStar - A *ᵥ pExact) i) ^ 2) /
        (∑ i : Fin m, ((A *ᵥ pExact) i) ^ 2) := by rfl

/-- Nonnegativity of `curveFittingError`. -/
theorem curveFittingError_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (pStar pExact : Fin n → ℝ) : 0 ≤ curveFittingError A pStar pExact :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact-recovery zero property of `curveFittingError`. -/
@[simp]
theorem curveFittingError_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (pExact : Fin n → ℝ) : curveFittingError A pExact pExact = 0 := by
  simp [curveFittingError_def]

/-- Relative surface fitting error `‖A P* Bᵀ - A P̄ Bᵀ‖_F² / ‖A P̄ Bᵀ‖_F²`. -/
noncomputable def surfaceFittingError {m p n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin p) (Fin n₂) ℝ) (PStar PExact : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  ‖A * PStar * Bᵀ - A * PExact * Bᵀ‖ ^ 2 / ‖A * PExact * Bᵀ‖ ^ 2

/-- Definitional formula for `surfaceFittingError`. -/
theorem surfaceFittingError_def {m p n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin p) (Fin n₂) ℝ) (PStar PExact : Matrix (Fin n₁) (Fin n₂) ℝ) :
    surfaceFittingError A B PStar PExact =
      ‖A * PStar * Bᵀ - A * PExact * Bᵀ‖ ^ 2 / ‖A * PExact * Bᵀ‖ ^ 2 := by rfl

/-- Nonnegativity of `surfaceFittingError`. -/
theorem surfaceFittingError_nonneg {m p n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin p) (Fin n₂) ℝ) (PStar PExact : Matrix (Fin n₁) (Fin n₂) ℝ) :
    0 ≤ surfaceFittingError A B PStar PExact :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Exact-recovery zero property of `surfaceFittingError`. -/
@[simp]
theorem surfaceFittingError_self {m p n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin p) (Fin n₂) ℝ) (PExact : Matrix (Fin n₁) (Fin n₂) ℝ) :
    surfaceFittingError A B PExact PExact = 0 := by
  simp [surfaceFittingError_def]

/-- Concrete intended-domain witness verifying the curve/surface self-consistent iterations,
chord-length parametrizations, cubic B-spline knots, partition of unity, `dirichletDiff2`
regularity, benchmark curve/surface formulas, and relative fitting errors. -/
theorem exists_nontrivial_selfConsistent_witness :
    let q : Fin 5 → Fin 2 → ℝ := fun i ↦ ![(i : ℝ), ((i : ℝ) ^ 2) / 4]
    let Q : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j ↦ ![(i : ℝ), (j : ℝ), 0]
    let x := chordLengthParams q
    let u := surfaceChordParamsU Q
    let v := surfaceChordParamsV Q
    let Γ := dirichletDiff2 4 1600
    let cSeq := selfConsistentCurveIter (1 : Matrix (Fin 4) (Fin 4) ℝ) Γ ![1, 2, 3, 4] 4
    let sSeq := selfConsistentSurfaceIter (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (dirichletDiff2 2 1) (dirichletDiff2 2 1)
      (Matrix.of ![![1, 0], ![0, 1]]) 2 2 4
    (-Γ).PosDef ∧ IsUnit Γ ∧ x 0 = 0 ∧ x (Fin.last 4) = 1 ∧ Monotone x ∧
      u 0 = 0 ∧ u (Fin.last 2) = 1 ∧ Monotone u ∧
      v 0 = 0 ∧ v (Fin.last 2) = 1 ∧ Monotone v ∧
      Monotone (cubicBSplineKnots x 3) ∧
      (∑ i : Fin 4, BSpline.clampedBasis (cubicBSplineKnots x 3) 3 3 i (1 / 2) = 1) ∧
      initCurveCtrlPts (n₁ := 3) q 0 = q 0 ∧
      initSurfaceCtrlPts (n₁ := 2) (n₂ := 2) Q 0 0 = Q 0 0 ∧
      0 < selfConsistentInitParam 4 4 ∧
      0 ≤ runSelfConsistentSeq cSeq (1 / 100) 2 ∧
      0 ≤ sSeq 1 ∧
      0 < Real.sqrt 2 - Real.sin (2 * 1) * Real.sin (3 * 1) ∧
      ∑ c : Fin 2, (roseCurvePolar 0 c) ^ 2 = 0 ∧
      0 ≤ ∑ c : Fin 2, (blobCurvePolar 0 c) ^ 2 ∧
      curveFittingError (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![1, 0] = 0 ∧
      surfaceFittingError
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by
  intro q Q x u v Γ cSeq sSeq
  have htot : 0 < ∑ s : Fin 4, pointDist (q s.succ) (q s.castSucc) := by
    refine Finset.sum_pos' (fun _ _ ↦ pointDist_nonneg _ _) ⟨0, Finset.mem_univ 0, ?_⟩
    rw [pointDist_def]
    refine Real.sqrt_pos.mpr ?_
    have h1 : (q (0 : Fin 4).succ 0 - q (0 : Fin 4).castSucc 0) ^ 2 = 1 := by simp [q]
    have h2 : 0 ≤ (q (0 : Fin 4).succ 1 - q (0 : Fin 4).castSucc 1) ^ 2 := sq_nonneg _
    rw [Fin.sum_univ_two, h1]
    linarith
  have htotU : 0 < ∑ s : Fin 2, ∑ t : Fin 3, pointDist (Q s.succ t) (Q s.castSucc t) := by
    refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pointDist_nonneg _ _)
      ⟨0, Finset.mem_univ 0, Finset.sum_pos' (fun _ _ ↦ pointDist_nonneg _ _)
        ⟨0, Finset.mem_univ 0, ?_⟩⟩
    rw [pointDist_def]
    refine Real.sqrt_pos.mpr ?_
    simp [Q, Fin.sum_univ_three]
  have htotV : 0 < ∑ t : Fin 2, ∑ s : Fin 3, pointDist (Q s t.succ) (Q s t.castSucc) := by
    refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pointDist_nonneg _ _)
      ⟨0, Finset.mem_univ 0, Finset.sum_pos' (fun _ _ ↦ pointDist_nonneg _ _)
        ⟨0, Finset.mem_univ 0, ?_⟩⟩
    rw [pointDist_def]
    refine Real.sqrt_pos.mpr ?_
    simp [Q, Fin.sum_univ_three]
  have hx0 : x 0 = 0 := chordLengthParams_zero q
  have hx1 : x (Fin.last 4) = 1 := chordLengthParams_last q htot
  have hxm : Monotone x := chordLengthParams_monotone q
  have hrun : 0 ≤ runSelfConsistentSeq cSeq (1 / 100) 2 := by
    by_cases h0 : selfConsistentStop (cSeq 0) (cSeq 1) (1 / 100)
    · rw [runSelfConsistentSeq_eq_of_first_stop cSeq (1 / 100) (by decide : 0 < 2)
        (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim) h0]
      exact selfConsistentCurveIter_nonneg _ _ _ _ _
    · by_cases h1 : selfConsistentStop (cSeq 1) (cSeq 2) (1 / 100)
      · rw [runSelfConsistentSeq_eq_of_first_stop cSeq (1 / 100) (by decide : 1 < 2)
          (fun i hi ↦ by rcases (by omega : i = 0) with rfl; exact h0) h1]
        exact selfConsistentCurveIter_nonneg _ _ _ _ _
      · rw [runSelfConsistentSeq_eq_last_of_no_stop cSeq (1 / 100) 2
          (fun i hi ↦ by
            have : i = 0 ∨ i = 1 := by omega
            rcases this with rfl | rfl <;> assumption)]
        exact selfConsistentCurveIter_nonneg _ _ _ _ _
  refine ⟨posDef_neg_dirichletDiff2 3 (by norm_num), isUnit_dirichletDiff2 3 (by norm_num),
    hx0, hx1, hxm,
    surfaceChordParamsU_zero Q, surfaceChordParamsU_last Q htotU, surfaceChordParamsU_monotone Q,
    surfaceChordParamsV_zero Q, surfaceChordParamsV_last Q htotV, surfaceChordParamsV_monotone Q,
    cubicBSplineKnots_monotone hxm hx0.ge hx1.le 3,
    sum_cubicBSplineClampedBasis_eq_one le_rfl hxm hx0.ge hx1.le (by norm_num),
    initCurveCtrlPts_zero q,
    initSurfaceCtrlPts_zero_zero Q,
    selfConsistentInitParam_pos (by norm_num) 4,
    hrun,
    selfConsistentSurfaceIter_nonneg _ _ _ _ _ _ _ _ 1,
    boySurface_denom_pos 1 1,
    by rw [roseCurvePolar_norm_sq]; simp,
    by rw [blobCurvePolar_norm_sq]; exact sq_nonneg _,
    curveFittingError_self _ _,
    surfaceFittingError_self _ _ _⟩

end NumericalExamples

end Papers.arxiv_2506_03526
