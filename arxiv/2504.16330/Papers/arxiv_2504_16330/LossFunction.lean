module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Soobin Choi, Valentina Cepeda, Andres Gomez, and Shaoning Han, "Rank-one convexification for
quadratic optimization problems with step function penalties", arXiv:2504.16330 (v1),
https://arxiv.org/abs/2504.16330. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_16330/README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2504_16330.Defs

/-!
# One-Dimensional Regularization Loss Function for Robust SVMs

This module formalizes the one-dimensional minimization defining the induced misclassification
loss function `φ(x; d, λ)` in Section 6.3 of `arXiv:2504.16330v1`, proving its explicit
piecewise quadratic-constant closed form together with attainment, boundedness, monotonicity,
continuity, and non-convexity on `ℝ`.

## Main declarations

* `Papers.arxiv_2504_16330.svmLossObj`: extended-real objective
  `φ_obj(x, d, λ, z) = λ z - d x^2 + d (x)_+^2 / z + d (x)_-^2` using `quadDiv`.
* `Papers.arxiv_2504_16330.svmLossFormula`: closed-form piecewise function equal to `0` on
  `(-∞, 0]`, `2 √(λ d) x - d x^2` on `(0, √(λ / d)]`, and `λ` on `(√(λ / d), ∞)`.
* `Papers.arxiv_2504_16330.svmLoss`: optimal value `⨅ z ∈ [0, 1], svmLossObj x d lam z` in
  `EReal`.
* `Papers.arxiv_2504_16330.svmLossMinimizer`: explicit minimizer
  `z*(x; d, λ) ∈ [0, 1]` equal to `0` for `x ≤ 0` and `min (√(d / λ) x) 1` for `x > 0`.
* `Papers.arxiv_2504_16330.svmLossFormula_le_of_pos`,
  `Papers.arxiv_2504_16330.exists_minimizer_svmLoss`: real-valued lower bound and explicit
  attainment on `z ∈ [0, 1]` (with `z > 0` when `x > 0`).
* `Papers.arxiv_2504_16330.isLeast_svmLossObj_image`,
  `Papers.arxiv_2504_16330.svmLoss_eq_svmLossFormula`: extended-real least-element
  characterization and closed-form evaluation of `svmLoss`.
* `Papers.arxiv_2504_16330.svmLossFormula_nonneg`,
  `Papers.arxiv_2504_16330.svmLossFormula_le_lam`,
  `Papers.arxiv_2504_16330.svmLossFormula_monotone`,
  `Papers.arxiv_2504_16330.continuous_svmLossFormula`,
  `Papers.arxiv_2504_16330.not_convexOn_svmLossFormula`: analytic properties of
  `svmLossFormula`.

## Source correspondence

Corresponds to Section 6.3 (`eq:1dDecomp`, `eq:maxminPenaltySep`, and `prop:loss`) of
`arXiv:2504.16330v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_16330

/-! ### Objective function, closed-form expression, and minimizer -/

/-- Extended-real objective `φ_obj(x, d, λ, z) = λ z - d x^2 + d (x)_+^2 / z + d (x)_-^2`
for the one-dimensional SVM loss minimization over `z ∈ [0, 1]`, obeying `0 / 0 = 0` and
`a / 0 = ⊤` for `a > 0`. -/
noncomputable def svmLossObj (x d lam z : ℝ) : EReal :=
  ((lam * z - d * x ^ 2 + d * (negPart x) ^ 2 : ℝ) : EReal) +
    ((ENNReal.ofReal d * quadDiv (posPart x) z : ENNReal) : EReal)

/-- Definitional formula for `svmLossObj`. -/
lemma svmLossObj_def (x d lam z : ℝ) :
    svmLossObj x d lam z =
      ((lam * z - d * x ^ 2 + d * (negPart x) ^ 2 : ℝ) : EReal) +
        ((ENNReal.ofReal d * quadDiv (posPart x) z : ENNReal) : EReal) := rfl

lemma svmLossObj_of_nonpos {x : ℝ} (hx : x ≤ 0) (d lam z : ℝ) :
    svmLossObj x d lam z = ((lam * z : ℝ) : EReal) := by
  rw [svmLossObj_def, posPart_of_nonpos hx, negPart_of_nonpos hx, quadDiv_zero_left, mul_zero,
    EReal.coe_ennreal_zero, add_zero]
  have hreal : lam * z - d * x ^ 2 + d * x ^ 2 = lam * z := by ring
  rw [hreal]

@[simp]
lemma svmLossObj_zero_left (d lam z : ℝ) :
    svmLossObj 0 d lam z = ((lam * z : ℝ) : EReal) :=
  svmLossObj_of_nonpos le_rfl d lam z

lemma svmLossObj_of_pos_nonpos {x d z : ℝ} (hx : 0 < x) (hd : 0 < d) (hz : z ≤ 0) (lam : ℝ) :
    svmLossObj x d lam z = ⊤ := by
  rw [svmLossObj_def, posPart_of_nonneg hx.le]
  have htop : quadDiv x z = ⊤ := (quadDiv_eq_top_iff x z).mpr ⟨hx.ne', hz⟩
  have hd0 : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.mpr hd).ne'
  rw [htop, ENNReal.mul_top hd0, EReal.coe_ennreal_top, EReal.coe_add_top]

lemma svmLossObj_of_pos_zero {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (lam : ℝ) :
    svmLossObj x d lam 0 = ⊤ :=
  svmLossObj_of_pos_nonpos hx hd le_rfl lam

lemma svmLossObj_of_pos_pos {x d z : ℝ} (hx : 0 < x) (hd : 0 ≤ d) (hz : 0 < z) (lam : ℝ) :
    svmLossObj x d lam z = ((lam * z - d * x ^ 2 + d * (x ^ 2 / z) : ℝ) : EReal) := by
  rw [svmLossObj_def, posPart_of_nonneg hx.le, negPart_of_nonneg hx.le, quadDiv_of_pos x hz,
    ← ENNReal.ofReal_mul hd]
  have hnonneg : 0 ≤ d * (x ^ 2 / z) := mul_nonneg hd (div_nonneg (sq_nonneg x) hz.le)
  rw [EReal.coe_ennreal_ofReal, max_eq_left hnonneg, ← EReal.coe_add]
  have hreal : lam * z - d * x ^ 2 + d * (0 : ℝ) ^ 2 + d * (x ^ 2 / z) =
      lam * z - d * x ^ 2 + d * (x ^ 2 / z) := by ring
  rw [hreal]

lemma svmLossObj_one_of_nonneg {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (lam : ℝ) :
    svmLossObj x d lam 1 = (lam : EReal) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · rw [svmLossObj_of_pos_pos hxpos hd zero_lt_one lam]
    have hreal : lam * 1 - d * x ^ 2 + d * (x ^ 2 / 1) = lam := by ring
    rw [hreal]

/-- Closed-form piecewise loss function `φ(x; d, λ)` equal to `0` if `x ≤ 0`,
`2 √(λ d) x - d x^2` if `0 < x ≤ √(λ / d)`, and `λ` if `x > √(λ / d)`. -/
noncomputable def svmLossFormula (x d lam : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ Real.sqrt (lam / d) then 2 * Real.sqrt (lam * d) * x - d * x ^ 2
  else lam

/-- Definitional formula for `svmLossFormula`. -/
lemma svmLossFormula_def (x d lam : ℝ) :
    svmLossFormula x d lam =
      if x ≤ 0 then 0
      else if x ≤ Real.sqrt (lam / d) then 2 * Real.sqrt (lam * d) * x - d * x ^ 2
      else lam := rfl

lemma svmLossFormula_of_nonpos {x : ℝ} (hx : x ≤ 0) (d lam : ℝ) :
    svmLossFormula x d lam = 0 := by
  rw [svmLossFormula_def, ite_eq_left hx]

@[simp]
lemma svmLossFormula_zero (d lam : ℝ) : svmLossFormula 0 d lam = 0 :=
  svmLossFormula_of_nonpos le_rfl d lam

lemma svmLossFormula_of_pos_le {x d lam : ℝ} (hx0 : 0 < x) (hx : x ≤ Real.sqrt (lam / d)) :
    svmLossFormula x d lam = 2 * Real.sqrt (lam * d) * x - d * x ^ 2 := by
  rw [svmLossFormula_def, ite_eq_right hx0.not_ge, ite_eq_left hx]

lemma svmLossFormula_of_nonneg_le {x d lam : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.sqrt (lam / d)) :
    svmLossFormula x d lam = 2 * Real.sqrt (lam * d) * x - d * x ^ 2 := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp
  · exact svmLossFormula_of_pos_le hxpos hx

lemma svmLossFormula_of_gt {x d lam : ℝ} (hx : Real.sqrt (lam / d) < x) :
    svmLossFormula x d lam = lam := by
  have hxpos : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) hx
  rw [svmLossFormula_def, ite_eq_right hxpos.not_ge, ite_eq_right hx.not_ge]

private lemma quad_at_sqrt_div {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    2 * Real.sqrt (lam * d) * Real.sqrt (lam / d) - d * (Real.sqrt (lam / d)) ^ 2 = lam := by
  have h1 : Real.sqrt (lam * d) * Real.sqrt (lam / d) = lam := by
    rw [← Real.sqrt_mul (mul_nonneg hlam.le hd.le)]
    have hmul : lam * d * (lam / d) = lam ^ 2 := by
      have hd0 : d ≠ 0 := hd.ne'
      field_simp
    rw [hmul, Real.sqrt_sq hlam.le]
  have h2 : (Real.sqrt (lam / d)) ^ 2 = lam / d :=
    Real.sq_sqrt (div_nonneg hlam.le hd.le)
  rw [mul_assoc, h1, h2]
  have hd0 : d ≠ 0 := hd.ne'
  field_simp
  ring

lemma svmLossFormula_sqrt {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    svmLossFormula (Real.sqrt (lam / d)) d lam = lam := by
  rw [svmLossFormula_of_nonneg_le (Real.sqrt_nonneg _) le_rfl]
  exact quad_at_sqrt_div hd hlam

/-- Optimal value `φ(x; d, λ) = inf_{z ∈ [0, 1]} φ_obj(x, d, λ, z)` of the one-dimensional
relaxation problem in `EReal`. -/
noncomputable def svmLoss (x d lam : ℝ) : EReal :=
  ⨅ z ∈ Set.Icc (0 : ℝ) 1, svmLossObj x d lam z

/-- Definitional formula for `svmLoss`. -/
lemma svmLoss_def (x d lam : ℝ) :
    svmLoss x d lam = ⨅ z ∈ Set.Icc (0 : ℝ) 1, svmLossObj x d lam z := rfl

/-- Explicit minimizer `z*(x; d, λ) ∈ [0, 1]` equal to `0` for `x ≤ 0` and
`min (√(d / λ) x) 1` for `x > 0`. -/
noncomputable def svmLossMinimizer (x d lam : ℝ) : ℝ :=
  if x ≤ 0 then 0 else min (Real.sqrt (d / lam) * x) 1

/-- Definitional formula for `svmLossMinimizer`. -/
lemma svmLossMinimizer_def (x d lam : ℝ) :
    svmLossMinimizer x d lam = if x ≤ 0 then 0 else min (Real.sqrt (d / lam) * x) 1 := rfl

lemma svmLossMinimizer_of_nonpos {x : ℝ} (hx : x ≤ 0) (d lam : ℝ) :
    svmLossMinimizer x d lam = 0 := by
  rw [svmLossMinimizer_def, ite_eq_left hx]

@[simp]
lemma svmLossMinimizer_zero (d lam : ℝ) : svmLossMinimizer 0 d lam = 0 :=
  svmLossMinimizer_of_nonpos le_rfl d lam

lemma svmLossMinimizer_mem_Icc (x d lam : ℝ) :
    svmLossMinimizer x d lam ∈ Set.Icc (0 : ℝ) 1 := by
  rw [svmLossMinimizer_def]
  split_ifs with hx
  · exact ⟨le_rfl, zero_le_one⟩
  · have hxpos : 0 < x := lt_of_not_ge hx
    have hnonneg : 0 ≤ Real.sqrt (d / lam) * x := mul_nonneg (Real.sqrt_nonneg _) hxpos.le
    exact ⟨le_min hnonneg zero_le_one, min_le_right _ _⟩

lemma svmLossMinimizer_pos_of_pos {x d lam : ℝ} (hx : 0 < x) (hd : 0 < d) (hlam : 0 < lam) :
    0 < svmLossMinimizer x d lam := by
  rw [svmLossMinimizer_def, ite_eq_right hx.not_ge]
  have hsqrt : 0 < Real.sqrt (d / lam) := Real.sqrt_pos.mpr (div_pos hd hlam)
  exact lt_min (mul_pos hsqrt hx) zero_lt_one

/-! ### Algebraic optimality and closed-form characterization -/

private lemma sqrt_mul_sqrt_div_eq_one {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    Real.sqrt (d / lam) * Real.sqrt (lam / d) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg hd.le hlam.le)]
  have hmul : d / lam * (lam / d) = 1 := by
    have hd0 : d ≠ 0 := hd.ne'
    have hlam0 : lam ≠ 0 := hlam.ne'
    field_simp
  rw [hmul, Real.sqrt_one]

private lemma obj_at_minimizer_eq {x d lam : ℝ} (hx : 0 < x) (hd : 0 < d) (hlam : 0 < lam) :
    lam * (Real.sqrt (d / lam) * x) - d * x ^ 2 + d * (x ^ 2 / (Real.sqrt (d / lam) * x)) =
      2 * Real.sqrt (lam * d) * x - d * x ^ 2 := by
  rw [Real.sqrt_div hd.le, Real.sqrt_mul hlam.le]
  set sl : ℝ := Real.sqrt lam
  set sd : ℝ := Real.sqrt d
  have hsl0 : sl ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hsd0 : sd ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hsl2 : sl ^ 2 = lam := Real.sq_sqrt hlam.le
  have hsd2 : sd ^ 2 = d := Real.sq_sqrt hd.le
  rw [← hsl2, ← hsd2]
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  ring

private lemma quad_le_obj_of_pos {x d lam z : ℝ} (hd : 0 ≤ d) (hlam : 0 ≤ lam) (hz : 0 < z) :
    2 * Real.sqrt (lam * d) * x - d * x ^ 2 ≤ lam * z - d * x ^ 2 + d * (x ^ 2 / z) := by
  set sl : ℝ := Real.sqrt lam
  set sd : ℝ := Real.sqrt d
  set sz : ℝ := Real.sqrt z
  have hsz0 : sz ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hsl2 : sl ^ 2 = lam := Real.sq_sqrt hlam
  have hsd2 : sd ^ 2 = d := Real.sq_sqrt hd
  have hsz2 : sz ^ 2 = z := Real.sq_sqrt hz.le
  have hmul : Real.sqrt (lam * d) = sl * sd := Real.sqrt_mul hlam d
  have hsq : 0 ≤ (sl * sz - sd * x / sz) ^ 2 := sq_nonneg _
  have hid :
      (lam * z - d * x ^ 2 + d * (x ^ 2 / z)) - (2 * Real.sqrt (lam * d) * x - d * x ^ 2) =
        (sl * sz - sd * x / sz) ^ 2 := by
    rw [hmul, ← hsl2, ← hsd2, ← hsz2]
    field_simp
    ring
  linarith

private lemma mul_sqrt_div_eq {d lam : ℝ} (hd : 0 < d) (hlam : 0 ≤ lam) :
    d * Real.sqrt (lam / d) = Real.sqrt (lam * d) := by
  rw [Real.sqrt_div hlam, Real.sqrt_mul hlam]
  set sd : ℝ := Real.sqrt d
  have hsd0 : sd ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hsd2 : sd ^ 2 = d := Real.sq_sqrt hd.le
  rw [← hsd2]
  field_simp

/-- Attainment of the piecewise closed-form value at `svmLossMinimizer x d lam` for `d, λ > 0`. -/
lemma svmLossObj_svmLossMinimizer {x d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    svmLossObj x d lam (svmLossMinimizer x d lam) = (svmLossFormula x d lam : EReal) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [svmLossMinimizer_of_nonpos hx, svmLossFormula_of_nonpos hx, svmLossObj_of_nonpos hx]
    simp
  · rcases le_or_gt x (Real.sqrt (lam / d)) with hle | hgt
    · have hprod : Real.sqrt (d / lam) * x ≤ 1 := by
        calc
          Real.sqrt (d / lam) * x ≤ Real.sqrt (d / lam) * Real.sqrt (lam / d) :=
            mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
          _ = 1 := sqrt_mul_sqrt_div_eq_one hd hlam
      have hmin : svmLossMinimizer x d lam = Real.sqrt (d / lam) * x := by
        rw [svmLossMinimizer_def, ite_eq_right hx.not_ge, min_eq_left hprod]
      have hzpos : 0 < Real.sqrt (d / lam) * x :=
        mul_pos (Real.sqrt_pos.mpr (div_pos hd hlam)) hx
      rw [hmin, svmLossObj_of_pos_pos hx hd.le hzpos, svmLossFormula_of_pos_le hx hle,
        obj_at_minimizer_eq hx hd hlam]
    · have hprod : 1 ≤ Real.sqrt (d / lam) * x := by
        have hsqrt : 0 < Real.sqrt (d / lam) := Real.sqrt_pos.mpr (div_pos hd hlam)
        calc
          (1 : ℝ) = Real.sqrt (d / lam) * Real.sqrt (lam / d) :=
            (sqrt_mul_sqrt_div_eq_one hd hlam).symm
          _ ≤ Real.sqrt (d / lam) * x := mul_le_mul_of_nonneg_left hgt.le hsqrt.le
      have hmin : svmLossMinimizer x d lam = 1 := by
        rw [svmLossMinimizer_def, ite_eq_right hx.not_ge, min_eq_right hprod]
      rw [hmin, svmLossObj_one_of_nonneg hx.le hd.le, svmLossFormula_of_gt hgt]

/-- Purely real-valued lower bound on `(0, 1]` for `x ≥ 0` and `d, λ > 0`:
`φ(x; d, λ) ≤ λ z - d x^2 + d (x^2 / z)`. -/
theorem svmLossFormula_le_of_pos {x d lam z : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hx : 0 ≤ x) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    svmLossFormula x d lam ≤ lam * z - d * x ^ 2 + d * (x ^ 2 / z) := by
  rcases le_or_gt x (Real.sqrt (lam / d)) with hle | hgt
  · rw [svmLossFormula_of_nonneg_le hx hle]
    exact quad_le_obj_of_pos hd.le hlam.le hz0
  · rw [svmLossFormula_of_gt hgt]
    have hsq_lt : lam / d < x ^ 2 := by
      have hsq : Real.sqrt (lam / d) ^ 2 < x ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (lam / d)]) hgt
      rwa [Real.sq_sqrt (div_nonneg hlam.le hd.le)] at hsq
    have hlam_lt_dx2 : lam < d * x ^ 2 := by
      have h := (div_lt_iff₀ hd).mp hsq_lt
      linarith
    have hlamz_le : lam * z ≤ lam := mul_le_of_le_one_right hlam.le hz1
    have hnum1 : 0 ≤ 1 - z := sub_nonneg.mpr hz1
    have hnum2 : 0 ≤ d * x ^ 2 - lam * z := by linarith
    have hdiff : 0 ≤ (1 - z) * (d * x ^ 2 - lam * z) / z :=
      div_nonneg (mul_nonneg hnum1 hnum2) hz0.le
    have hid :
        (lam * z - d * x ^ 2 + d * (x ^ 2 / z)) - lam =
          (1 - z) * (d * x ^ 2 - lam * z) / z := by
      have hz0' : z ≠ 0 := hz0.ne'
      field_simp
      ring
    linarith

/-- Explicit attainment of the optimal loss value in `ℝ` (as well as `EReal`), returning a
minimizer `z ∈ [0, 1]` with `z = 0` for `x ≤ 0` and `z > 0` for `x > 0`. -/
theorem exists_minimizer_svmLoss {x d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    ∃ z ∈ Set.Icc (0 : ℝ) 1,
      svmLossObj x d lam z = (svmLossFormula x d lam : EReal) ∧
      (x ≤ 0 → z = 0 ∧ lam * z - d * x ^ 2 + d * (negPart x) ^ 2 = svmLossFormula x d lam) ∧
      (0 < x → 0 < z ∧ lam * z - d * x ^ 2 + d * (x ^ 2 / z) = svmLossFormula x d lam) := by
  refine ⟨svmLossMinimizer x d lam, svmLossMinimizer_mem_Icc x d lam,
    svmLossObj_svmLossMinimizer hd hlam, ?_, ?_⟩
  · intro hx
    have hz0 : svmLossMinimizer x d lam = 0 := svmLossMinimizer_of_nonpos hx d lam
    refine ⟨hz0, ?_⟩
    rw [hz0, negPart_of_nonpos hx, svmLossFormula_of_nonpos hx]
    ring
  · intro hx
    have hzpos : 0 < svmLossMinimizer x d lam := svmLossMinimizer_pos_of_pos hx hd hlam
    refine ⟨hzpos, ?_⟩
    have heq := svmLossObj_svmLossMinimizer (x := x) hd hlam
    rw [svmLossObj_of_pos_pos hx hd.le hzpos] at heq
    exact EReal.coe_injective heq

/-- For `d, λ > 0`, `svmLossFormula x d lam` is the least element of the image
`svmLossObj x d lam '' Set.Icc 0 1` in `EReal`. -/
theorem isLeast_svmLossObj_image {x d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    IsLeast (svmLossObj x d lam '' Set.Icc (0 : ℝ) 1) (svmLossFormula x d lam : EReal) := by
  refine ⟨⟨svmLossMinimizer x d lam, svmLossMinimizer_mem_Icc x d lam,
    svmLossObj_svmLossMinimizer hd hlam⟩, ?_⟩
  rintro y ⟨z, ⟨hz0, hz1⟩, rfl⟩
  rcases le_or_gt x 0 with hx | hx
  · rw [svmLossFormula_of_nonpos hx, svmLossObj_of_nonpos hx]
    exact EReal.coe_le_coe_iff.mpr (mul_nonneg hlam.le hz0)
  · rcases hz0.eq_or_lt with rfl | hzpos
    · rw [svmLossObj_of_pos_zero hx hd lam]
      exact le_top
    · rw [svmLossObj_of_pos_pos hx hd.le hzpos, EReal.coe_le_coe_iff]
      exact svmLossFormula_le_of_pos hd hlam hx.le hzpos hz1

/-- Closed-form characterization of the one-dimensional SVM loss `svmLoss x d lam` for
`d, λ > 0`. -/
theorem svmLoss_eq_svmLossFormula {x d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    svmLoss x d lam = (svmLossFormula x d lam : EReal) := by
  have hleast := isLeast_svmLossObj_image (x := x) hd hlam
  refine le_antisymm ?_ ?_
  · rcases hleast.1 with ⟨z, hz, hval⟩
    rw [svmLoss_def, ← hval]
    exact iInf₂_le z hz
  · rw [svmLoss_def]
    exact le_iInf₂ fun z hz ↦ hleast.2 ⟨z, hz, rfl⟩

/-! ### Analytic properties of `svmLossFormula` -/

/-- Upper bound `φ(x; d, λ) ≤ λ` for `d, λ > 0`. -/
theorem svmLossFormula_le_lam {x d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    svmLossFormula x d lam ≤ lam := by
  rcases le_or_gt x 0 with hx | hx
  · rw [svmLossFormula_of_nonpos hx]
    exact hlam.le
  · rcases le_or_gt x (Real.sqrt (lam / d)) with hle | hgt
    · rw [svmLossFormula_of_pos_le hx hle]
      rw [Real.sqrt_mul hlam.le d]
      set sl : ℝ := Real.sqrt lam
      set sd : ℝ := Real.sqrt d
      have hsq : 0 ≤ (sl - sd * x) ^ 2 := sq_nonneg _
      have hsl : sl ^ 2 = lam := Real.sq_sqrt hlam.le
      have hsd : sd ^ 2 = d := Real.sq_sqrt hd.le
      have hid : lam - (2 * (sl * sd) * x - d * x ^ 2) = (sl - sd * x) ^ 2 := by
        rw [← hsl, ← hsd]
        ring
      linarith
    · rw [svmLossFormula_of_gt hgt]

/-- Nonnegativity `0 ≤ φ(x; d, λ)` for `d, λ > 0`. -/
theorem svmLossFormula_nonneg {x d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    0 ≤ svmLossFormula x d lam := by
  rcases le_or_gt x 0 with hx | hx
  · rw [svmLossFormula_of_nonpos hx]
  · rcases le_or_gt x (Real.sqrt (lam / d)) with hle | hgt
    · rw [svmLossFormula_of_pos_le hx hle]
      have hdx : d * x ≤ Real.sqrt (lam * d) := by
        calc
          d * x ≤ d * Real.sqrt (lam / d) := mul_le_mul_of_nonneg_left hle hd.le
          _ = Real.sqrt (lam * d) := mul_sqrt_div_eq hd hlam.le
      have hpos : 0 ≤ 2 * Real.sqrt (lam * d) - d * x := by
        linarith [Real.sqrt_nonneg (lam * d)]
      have hmul := mul_nonneg hx.le hpos
      linarith
    · rw [svmLossFormula_of_gt hgt]
      exact hlam.le

/-- Monotonicity of `x ↦ φ(x; d, λ)` for `d, λ > 0`. -/
theorem svmLossFormula_monotone {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    Monotone (fun x ↦ svmLossFormula x d lam) := by
  intro x y hxy
  dsimp only
  rcases le_or_gt y 0 with hy | hy
  · have hx : x ≤ 0 := hxy.trans hy
    rw [svmLossFormula_of_nonpos hx, svmLossFormula_of_nonpos hy]
  · rcases le_or_gt x 0 with hx | hx
    · rw [svmLossFormula_of_nonpos hx]
      exact svmLossFormula_nonneg hd hlam
    · rcases le_or_gt y (Real.sqrt (lam / d)) with hy_le | hy_gt
      · have hx_le : x ≤ Real.sqrt (lam / d) := hxy.trans hy_le
        rw [svmLossFormula_of_pos_le hx hx_le, svmLossFormula_of_pos_le hy hy_le]
        have hsum : d * (x + y) ≤ 2 * Real.sqrt (lam * d) := by
          have hxy_le : x + y ≤ 2 * Real.sqrt (lam / d) := by linarith
          calc
            d * (x + y) ≤ d * (2 * Real.sqrt (lam / d)) :=
              mul_le_mul_of_nonneg_left hxy_le hd.le
            _ = 2 * (d * Real.sqrt (lam / d)) := by ring
            _ = 2 * Real.sqrt (lam * d) := by rw [mul_sqrt_div_eq hd hlam.le]
        have hdiff :
            (2 * Real.sqrt (lam * d) * y - d * y ^ 2) -
              (2 * Real.sqrt (lam * d) * x - d * x ^ 2) =
              (y - x) * (2 * Real.sqrt (lam * d) - d * (x + y)) := by ring
        have hnonneg : 0 ≤ (y - x) * (2 * Real.sqrt (lam * d) - d * (x + y)) :=
          mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hsum)
        linarith
      · rw [svmLossFormula_of_gt hy_gt]
        exact svmLossFormula_le_lam hd hlam

/-- Clamped quadratic representation of `svmLossFormula` on `ℝ` for `d, λ > 0`. -/
theorem svmLossFormula_eq_quad_clamp {x d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    svmLossFormula x d lam =
      2 * Real.sqrt (lam * d) * min (max x 0) (Real.sqrt (lam / d)) -
        d * (min (max x 0) (Real.sqrt (lam / d))) ^ 2 := by
  rcases le_or_gt x 0 with hx | hx
  · have hmax : max x 0 = 0 := max_eq_right hx
    have hmin : min (0 : ℝ) (Real.sqrt (lam / d)) = 0 := min_eq_left (Real.sqrt_nonneg _)
    rw [svmLossFormula_of_nonpos hx, hmax, hmin]
    ring
  · rcases le_or_gt x (Real.sqrt (lam / d)) with hle | hgt
    · have hmax : max x 0 = x := max_eq_left hx.le
      have hmin : min x (Real.sqrt (lam / d)) = x := min_eq_left hle
      rw [svmLossFormula_of_pos_le hx hle, hmax, hmin]
    · have hmax : max x 0 = x := max_eq_left hx.le
      have hmin : min x (Real.sqrt (lam / d)) = Real.sqrt (lam / d) := min_eq_right hgt.le
      rw [svmLossFormula_of_gt hgt, hmax, hmin, quad_at_sqrt_div hd hlam]

/-- Continuity of `x ↦ φ(x; d, λ)` on `ℝ` for `d, λ > 0`. -/
theorem continuous_svmLossFormula {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    Continuous (fun x ↦ svmLossFormula x d lam) := by
  have hclamp :
      (fun x ↦ svmLossFormula x d lam) =
        fun x ↦ 2 * Real.sqrt (lam * d) * min (max x 0) (Real.sqrt (lam / d)) -
          d * (min (max x 0) (Real.sqrt (lam / d))) ^ 2 := by
    ext x
    exact svmLossFormula_eq_quad_clamp hd hlam
  rw [hclamp]
  fun_prop

/-- Non-convexity of `x ↦ φ(x; d, λ)` on `ℝ` for `d, λ > 0`, witnessed by the points
`0`, `√(λ / d)`, and `2 √(λ / d)`. -/
theorem not_convexOn_svmLossFormula {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    ¬ ConvexOn ℝ Set.univ (fun x ↦ svmLossFormula x d lam) := by
  intro hconv
  rcases hconv with ⟨-, hconv⟩
  set s : ℝ := Real.sqrt (lam / d)
  have hspos : 0 < s := Real.sqrt_pos.mpr (div_pos hlam hd)
  have h2s : s < 2 * s := by linarith
  have hineq := hconv (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * s))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 * s) = s := by
    simp only [smul_eq_mul]
    ring
  dsimp only at hineq
  rw [hmid, svmLossFormula_zero, svmLossFormula_of_gt h2s] at hineq
  simp only [s, svmLossFormula_sqrt hd hlam, smul_eq_mul] at hineq
  linarith

end Papers.arxiv_2504_16330
