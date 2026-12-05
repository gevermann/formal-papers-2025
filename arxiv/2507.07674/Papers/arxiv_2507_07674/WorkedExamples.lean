module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw and Md Abu Talhamainuddin Ansary,
"An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems", arXiv:2507.07674 (v1), https://arxiv.org/abs/2507.07674. Original paper copyright (c)
2025 Barsha Shaw and Md Abu Talhamainuddin Ansary, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_07674.FractionalTaylor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 2 Worked Examples (`arxiv-2507.07674`)

This module formalizes the worked scalar optimization examples from Section 2 of Barsha Shaw and
Md Abu Talhamainuddin Ansary, *An Adaptive Order Caputo Fractional Gradient Descent Method for
Multi-objective Optimization Problems* (`arXiv:2507.07674v1`):

- **Section 2, Example 2 (lines 137–143)**: `exampleTwoObj`
  `f₁(x) = x₀² + 4 x₁² - 2 x₀ x₁ - 3 x₀ + 4 x₁`, strict convexity
  (`strictConvexOn_exampleTwoObj`), exact classical critical point `(4 / 3, -1 / 6)` and optimal
  value `-7 / 3` (`gradient_exampleTwoObj_eq_zero_iff`, `exampleTwoObj_critical_val`,
  `exampleTwoObj_isMinOn`), and verification of the coordinate discrepancy in the quoted point
  `(1.333, -1.664)` (`exampleTwoObj_paper_point_erratum`).
- **Section 2, Example 3 (lines 145–148)**: `exampleThreeObj`
  `f(x) = max (5 x₀ + x₁) (x₀² + x₁²)`, global convexity (`convexOn_exampleThreeObj`), branch tie
  at `(3, 3)` (`exampleThreeObj_tie_at_three_three`), non-differentiability at `(3, 3)`
  (`not_differentiableAt_exampleThreeObj_three_three`), and unique global minimizer `(0, 0)`
  (`exampleThreeObj_isMinOn_zero`).

## Main declarations

- `Papers.arxiv_2507_07674.exampleTwoObj`,
  `Papers.arxiv_2507_07674.exampleTwoObj_def`,
  `Papers.arxiv_2507_07674.strictConvexOn_exampleTwoObj`,
  `Papers.arxiv_2507_07674.gradient_exampleTwoObj_eq_zero_iff`,
  `Papers.arxiv_2507_07674.exampleTwoObj_critical_val`,
  `Papers.arxiv_2507_07674.exampleTwoObj_isMinOn`,
  `Papers.arxiv_2507_07674.exampleTwoObj_paper_point_erratum`.
- `Papers.arxiv_2507_07674.exampleThreeObj`,
  `Papers.arxiv_2507_07674.exampleThreeObj_def`,
  `Papers.arxiv_2507_07674.convexOn_exampleThreeObj`,
  `Papers.arxiv_2507_07674.exampleThreeObj_tie_at_three_three`,
  `Papers.arxiv_2507_07674.not_differentiableAt_exampleThreeObj_three_three`,
  `Papers.arxiv_2507_07674.exampleThreeObj_isMinOn_zero`.

## Source correspondence

Anchored to `AOCFGD.tex` (`arXiv:2507.07674v1`):

- Section 2, Example 2 (lines 137–143): `exampleTwoObj`, `strictConvexOn_exampleTwoObj`,
  `gradient_exampleTwoObj_eq_zero_iff`, `exampleTwoObj_critical_val`, `exampleTwoObj_isMinOn`,
  `exampleTwoObj_paper_point_erratum`.
- Section 2, Example 3 (lines 145–148): `exampleThreeObj`, `convexOn_exampleThreeObj`,
  `exampleThreeObj_tie_at_three_three`, `not_differentiableAt_exampleThreeObj_three_three`,
  `exampleThreeObj_isMinOn_zero`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Filter Matrix Topology
open scoped Matrix RealInnerProductSpace

section Helpers

private lemma toEuclideanLin_apply_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    H.toEuclideanLin v i = ∑ j, H i j * v j := by
  rw [Matrix.toLpLin_apply]; rfl

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

end Helpers

/-! ### Section 2, Example 2 (`AOCFGD.tex` lines 137–143) -/

section ExampleTwo

/-- Concrete two-variable quadratic objective:
`f₁(x) = x₀² + 4 x₁² - 2 x₀ x₁ - 3 x₀ + 4 x₁`. -/
noncomputable def exampleTwoObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + 4 * (x 1) ^ 2 - 2 * (x 0) * (x 1) - 3 * (x 0) + 4 * (x 1)

/-- Definitional equality for `exampleTwoObj`. -/
theorem exampleTwoObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    exampleTwoObj x =
      (x 0) ^ 2 + 4 * (x 1) ^ 2 - 2 * (x 0) * (x 1) - 3 * (x 0) + 4 * (x 1) := rfl

private lemma exampleTwoObj_eq_quadraticTaylorObj :
    exampleTwoObj =
      quadraticTaylorObj 0 0 (WithLp.toLp 2 ![-3, 4])
        (Matrix.of ![![(2 : ℝ), -2], ![-2, 8]]) := by
  ext x
  rw [exampleTwoObj_def, quadraticTaylorObj_def, sub_zero, zero_add,
    inner_fin2, inner_fin2, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
  ring

/-- Strict convexity of `exampleTwoObj` on `Set.univ` (via explicit positive-definite completion
of squares `f₁(x) = (x₀ - x₁ - 3/2)² + 3 (x₁ + 1/6)² - 7/3`). -/
theorem strictConvexOn_exampleTwoObj : StrictConvexOn ℝ Set.univ exampleTwoObj := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hne_coord : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
    by_contra h
    push Not at h
    apply hxy
    ext i
    fin_cases i <;> [exact h.1; exact h.2]
  have hdiff_pos : 0 < ((x 0 - y 0) - (x 1 - y 1)) ^ 2 + 3 * (x 1 - y 1) ^ 2 := by
    rcases hne_coord with h0 | h1
    · by_cases h1' : x 1 = y 1
      · have : x 0 - y 0 - (x 1 - y 1) ≠ 0 := fun h ↦ h0 (by linarith)
        positivity
      · have : x 1 - y 1 ≠ 0 := sub_ne_zero.mpr h1'
        positivity
    · have : x 1 - y 1 ≠ 0 := sub_ne_zero.mpr h1
      positivity
  have hid : a * exampleTwoObj x + b * exampleTwoObj y - exampleTwoObj (a • x + b • y) =
      a * b * (((x 0 - y 0) - (x 1 - y 1)) ^ 2 + 3 * (x 1 - y 1) ^ 2) := by
    have ha_eq : a = 1 - b := by linarith
    rw [exampleTwoObj_def, exampleTwoObj_def, exampleTwoObj_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [ha_eq]
    ring
  simp only [smul_eq_mul]
  nlinarith [mul_pos (mul_pos ha hb) hdiff_pos]

/-- Unique classical critical point `(4 / 3, -1 / 6)` of `exampleTwoObj`. -/
theorem gradient_exampleTwoObj_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    gradient exampleTwoObj x = 0 ↔ x = WithLp.toLp 2 ![4 / 3, -1 / 6] := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -2], ![-2, 8]]
  have hH : H.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  rw [exampleTwoObj_eq_quadraticTaylorObj, gradient_quadraticTaylorObj hH]
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [PiLp.add_apply, PiLp.zero_apply, sub_zero, toEuclideanLin_apply_coord,
      Fin.sum_univ_two] at h0 h1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, H] at h0 h1
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Fin.isValue, Matrix.cons_val_zero]; linarith
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · rintro rfl
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [PiLp.add_apply, PiLp.zero_apply, sub_zero, toEuclideanLin_apply_coord, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, H]
      norm_num
    · rw [PiLp.add_apply, PiLp.zero_apply, sub_zero, toEuclideanLin_apply_coord, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, H]
      norm_num

/-- Optimal value `exampleTwoObj (4 / 3, -1 / 6) = -7 / 3` (`≈ -2.3333`). -/
theorem exampleTwoObj_critical_val :
    exampleTwoObj (WithLp.toLp 2 ![4 / 3, -1 / 6]) = -7 / 3 := by
  rw [exampleTwoObj_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Global optimality of `(4 / 3, -1 / 6)` for `exampleTwoObj` via exact sum-of-squares
factorization `exampleTwoObj x = (x₀ - x₁ - 3/2)² + 3 (x₁ + 1/6)² - 7/3`. -/
theorem exampleTwoObj_isMinOn :
    IsMinOn exampleTwoObj Set.univ (WithLp.toLp 2 ![4 / 3, -1 / 6]) := by
  intro x _
  change exampleTwoObj (WithLp.toLp 2 ![4 / 3, -1 / 6]) ≤ exampleTwoObj x
  rw [exampleTwoObj_critical_val, exampleTwoObj_def]
  have hsq : (x 0) ^ 2 + 4 * (x 1) ^ 2 - 2 * (x 0) * (x 1) - 3 * (x 0) + 4 * (x 1) + 7 / 3 =
      (x 0 - x 1 - 3 / 2) ^ 2 + 3 * (x 1 + 1 / 6) ^ 2 := by ring
  linarith [sq_nonneg (x 0 - x 1 - 3 / 2), sq_nonneg (x 1 + 1 / 6)]

/-- Verification that the candidate point `(1.333, -1.664)` is neither critical nor optimal for
`exampleTwoObj` (`f₁(1.333, -1.664) > 6`). -/
theorem exampleTwoObj_paper_point_erratum :
    let xPaper : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1333 / 1000, -1664 / 1000]
    (6 : ℝ) < exampleTwoObj xPaper ∧ gradient exampleTwoObj xPaper ≠ 0 := by
  intro xPaper
  constructor
  · rw [exampleTwoObj_def]
    simp only [xPaper, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro h
    rw [gradient_exampleTwoObj_eq_zero_iff] at h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [xPaper, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    norm_num at h1

end ExampleTwo

/-! ### Section 2, Example 3 (`AOCFGD.tex` lines 145–148) -/

section ExampleThree

/-- Nonsmooth convex objective `f(x) = max (5 x₀ + x₁) (x₀² + x₁²)`. -/
noncomputable def exampleThreeObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (5 * x 0 + x 1) ((x 0) ^ 2 + (x 1) ^ 2)

/-- Definitional equality for `exampleThreeObj`. -/
theorem exampleThreeObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    exampleThreeObj x = max (5 * x 0 + x 1) ((x 0) ^ 2 + (x 1) ^ 2) := rfl

/-- Global convexity of `exampleThreeObj` on `Set.univ`. -/
theorem convexOn_exampleThreeObj : ConvexOn ℝ Set.univ exampleThreeObj := by
  have hlin : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 5 * x 0 + x 1) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hsq : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 + (x 1) ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : (a * x 0 + b * y 0) ^ 2 ≤ a * (x 0) ^ 2 + b * (y 0) ^ 2 := by
      have hid : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
          a * b * (x 0 - y 0) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        rw [ha']; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]
    have h1 : (a * x 1 + b * y 1) ^ 2 ≤ a * (x 1) ^ 2 + b * (y 1) ^ 2 := by
      have hid : a * (x 1) ^ 2 + b * (y 1) ^ 2 - (a * x 1 + b * y 1) ^ 2 =
          a * b * (x 1 - y 1) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        rw [ha']; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]
    linarith
  exact hlin.sup hsq

/-- Both branches of `exampleThreeObj` tie at `(3, 3)` with value `18`. -/
theorem exampleThreeObj_tie_at_three_three :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
    5 * x₀ 0 + x₀ 1 = 18 ∧ (x₀ 0) ^ 2 + (x₀ 1) ^ 2 = 18 ∧ exampleThreeObj x₀ = 18 := by
  intro x₀
  simp [exampleThreeObj_def, x₀]
  norm_num

/-- Nonsmoothness of `exampleThreeObj` at `(3, 3)`: the directional slopes along `(1, 0)` are
`5` from the left and `6` from the right, so `exampleThreeObj` is not differentiable at `(3, 3)`. -/
theorem not_differentiableAt_exampleThreeObj_three_three :
    ¬ DifferentiableAt ℝ exampleThreeObj (WithLp.toLp 2 ![3, 3]) := by
  intro hdiff
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hline : HasDerivAt (fun t : ℝ ↦ exampleThreeObj (x₀ + t • e₀))
      (fderiv ℝ exampleThreeObj x₀ e₀) 0 := by
    have haff : HasDerivAt (fun t : ℝ ↦ x₀ + t • e₀) e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add x₀
    have hf : HasFDerivAt exampleThreeObj (fderiv ℝ exampleThreeObj x₀) (x₀ + (0 : ℝ) • e₀) := by
      simpa using hdiff.hasFDerivAt
    exact hf.comp_hasDerivAt (0 : ℝ) haff
  have hval : ∀ t : ℝ, exampleThreeObj (x₀ + t • e₀) = max (18 + 5 * t) (18 + 6 * t + t ^ 2) := by
    intro t
    rw [exampleThreeObj_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x₀, e₀, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1 <;> ring
  have hleft_eq : (fun t : ℝ ↦ exampleThreeObj (x₀ + t • e₀)) =ᶠ[𝓝[≤] 0]
      (fun t : ℝ ↦ 18 + 5 * t) := by
    filter_upwards [inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos))] with t ht
    rw [hval t]
    have hle : 18 + 6 * t + t ^ 2 ≤ 18 + 5 * t := by
      have : t * (t + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht.1 (by linarith [ht.2.1])
      linarith
    exact max_eq_left hle
  have hright_eq : (fun t : ℝ ↦ exampleThreeObj (x₀ + t • e₀)) =ᶠ[𝓝[≥] 0]
      (fun t : ℝ ↦ 18 + 6 * t + t ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hval t]
    have hle : 18 + 5 * t ≤ 18 + 6 * t + t ^ 2 := by
      have hnn : 0 ≤ t + t ^ 2 := add_nonneg ht (sq_nonneg t)
      linarith
    exact max_eq_right hle
  have hd_left : HasDerivWithinAt (fun t : ℝ ↦ 18 + 5 * t) 5 (Set.Iic 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul 5).const_add 18
    simpa using h.hasDerivWithinAt
  have hd_right : HasDerivWithinAt (fun t : ℝ ↦ 18 + 6 * t + t ^ 2) 6 (Set.Ici 0) 0 := by
    have hr : HasDerivAt (fun t : ℝ ↦ 18 + 6 * t + t ^ 2)
        (0 + 6 * 1 + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      ((hasDerivAt_const 0 18).add ((hasDerivAt_id' 0).const_mul 6)).add (hasDerivAt_pow 2 0)
    have hr' : (0 : ℝ) + 6 * 1 + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) = 6 := by norm_num
    rw [hr'] at hr
    exact hr.hasDerivWithinAt
  have hbase : exampleThreeObj (x₀ + (0 : ℝ) • e₀) = 18 := by
    rw [hval 0]; norm_num
  have h5_left : derivWithin (fun t : ℝ ↦ exampleThreeObj (x₀ + t • e₀)) (Set.Iic 0) 0 =
      fderiv ℝ exampleThreeObj x₀ e₀ :=
    (hline.hasDerivWithinAt.mono (Set.subset_univ _)).derivWithin (uniqueDiffWithinAt_Iic 0)
  have h5_right : derivWithin (fun t : ℝ ↦ exampleThreeObj (x₀ + t • e₀)) (Set.Iic 0) 0 = 5 := by
    rw [hleft_eq.derivWithin_eq (by rw [hbase]; norm_num)]
    exact hd_left.derivWithin (uniqueDiffWithinAt_Iic 0)
  have h6_left : derivWithin (fun t : ℝ ↦ exampleThreeObj (x₀ + t • e₀)) (Set.Ici 0) 0 =
      fderiv ℝ exampleThreeObj x₀ e₀ :=
    (hline.hasDerivWithinAt.mono (Set.subset_univ _)).derivWithin (uniqueDiffWithinAt_Ici 0)
  have h6_right : derivWithin (fun t : ℝ ↦ exampleThreeObj (x₀ + t • e₀)) (Set.Ici 0) 0 = 6 := by
    rw [hright_eq.derivWithin_eq (by rw [hbase]; norm_num)]
    exact hd_right.derivWithin (uniqueDiffWithinAt_Ici 0)
  linarith

/-- Unique global minimizer `(0, 0)` of `exampleThreeObj` with optimal value `0`. -/
theorem exampleThreeObj_isMinOn_zero :
    IsMinOn exampleThreeObj Set.univ 0 ∧ exampleThreeObj 0 = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), exampleThreeObj x = 0 → x = 0 := by
  have h0 : exampleThreeObj 0 = 0 := by simp [exampleThreeObj_def]
  refine ⟨fun x _ ↦ ?_, h0, fun x hx ↦ ?_⟩
  · change exampleThreeObj 0 ≤ exampleThreeObj x
    rw [h0, exampleThreeObj_def]
    exact le_max_of_le_right (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [exampleThreeObj_def] at hx
    have hle : (x 0) ^ 2 + (x 1) ^ 2 ≤ 0 := hx ▸ le_max_right _ _
    have hsq0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hsq1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    fin_cases i <;> [exact hsq0; exact hsq1]

end ExampleThree

end Papers.arxiv_2507_07674
