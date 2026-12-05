module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Ye and Yisheng Song,
   "Positive Definiteness and Stability of Interval Tensors", arXiv:2509.11540 (v1),
   https://arxiv.org/abs/2509.11540v1. Original paper copyright (c) 2025 Li Ye and Yisheng Song,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2509_11540.FourthOrderThreeDim

/-!
# Single-Tensor Quartic Positive Definiteness Criteria and Counterexamples

Single-tensor positive (semi-)definiteness criteria (Corollaries 5.1–5.4 of Section 5) for
symmetric 4th-order, 3-dimensional real cubic tensors (`CubicTensor 4 3 ℝ`), together with
explicit counterexamples and sharp repairs for Corollary 5.3 and Corollary 5.4(b). All
paper-specific definitions and theorems reside in `namespace Papers.arxiv_2509_11540`.

## Main declarations

* Corollaries 5.1 and 5.2:
  `Papers.arxiv_2509_11540.isPosSemidef_of_quartic_one`,
  `Papers.arxiv_2509_11540.isPosDef_of_quartic_one`,
  `Papers.arxiv_2509_11540.isPosSemidef_of_quartic_two`,
  `Papers.arxiv_2509_11540.isPosDef_of_quartic_two`.
* Corollary 5.3 counterexamples and sharp repairs:
  `Papers.arxiv_2509_11540.quarticCor4Counterexample`,
  `Papers.arxiv_2509_11540.not_isPosDef_quarticCor4Counterexample`,
  `Papers.arxiv_2509_11540.quarticCor4BoundaryCounterexample`,
  `Papers.arxiv_2509_11540.not_isPosDef_quarticCor4BoundaryCounterexample`,
  `Papers.arxiv_2509_11540.isPosSemidef_of_quartic_three`,
  `Papers.arxiv_2509_11540.isPosDef_of_quartic_three`.
* Corollary 5.4 branch `(a)`, branch `(b)` counterexamples, and sharp repair:
  `Papers.arxiv_2509_11540.isPosDef_of_quartic_four_a`,
  `Papers.arxiv_2509_11540.quarticCor5bUnconstrainedCounterexample`,
  `Papers.arxiv_2509_11540.not_isPosDef_quarticCor5bUnconstrainedCounterexample`,
  `Papers.arxiv_2509_11540.quarticCor5bSwappedCounterexample`,
  `Papers.arxiv_2509_11540.not_isPosDef_quarticCor5bSwappedCounterexample`,
  `Papers.arxiv_2509_11540.isPosDef_of_quartic_four`.

## Source correspondence

* `Positive-Definite-Interval_0914.tex` (`arXiv:2509.11540v1`),
  Section 5, Corollaries 5.1–5.4:
  - Corollary 5.1: `Papers.arxiv_2509_11540.isPosSemidef_of_quartic_one`,
    `Papers.arxiv_2509_11540.isPosDef_of_quartic_one`.
  - Corollary 5.2: `Papers.arxiv_2509_11540.isPosSemidef_of_quartic_two`,
    `Papers.arxiv_2509_11540.isPosDef_of_quartic_two`.
  - Corollary 5.3: `Papers.arxiv_2509_11540.isPosSemidef_of_quartic_three`,
    `Papers.arxiv_2509_11540.isPosDef_of_quartic_three`,
    `Papers.arxiv_2509_11540.quarticCor4Counterexample`,
    `Papers.arxiv_2509_11540.quarticCor4BoundaryCounterexample`.
  - Corollary 5.4: `Papers.arxiv_2509_11540.isPosDef_of_quartic_four_a`,
    `Papers.arxiv_2509_11540.isPosDef_of_quartic_four`,
    `Papers.arxiv_2509_11540.quarticCor5bUnconstrainedCounterexample`,
    `Papers.arxiv_2509_11540.quarticCor5bSwappedCounterexample`.
  (See `README.md#formalization-notes` for details on the Corollary 5.3 and Corollary 5.4(b)
  counterexamples and sharp repairs.)
-/

@[expose] public section

namespace Papers.arxiv_2509_11540

open scoped Matrix
open CubicTensor

/-! ### Section 1: First and second single-tensor quartic criteria (Corollaries 5.1 and 5.2) -/

/-- First single-tensor positive semidefiniteness criterion for a symmetric 4th-order,
3-dimensional cubic tensor `A`: if `0 ≤ A ![i, i, i, i]`, all `A ![i, i, i, j] = 0` (`i ≠ j`),
`A ![0, 1, 1, 2] = A ![0, 1, 2, 2] = 0`, `0 ≤ A ![i, i, j, j]` (`i ≠ j`), and `A ![0, 0, 1, 1]`,
`A ![0, 0, 2, 2]` dominate `|A ![0, 0, 1, 2]|`, then `A` is positive semidefinite. -/
theorem isPosSemidef_of_quartic_one {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric)
    (hdiag : ∀ i : Fin 3, 0 ≤ A ![i, i, i, i])
    (hiiij : ∀ i j : Fin 3, i ≠ j → A ![i, i, i, j] = 0)
    (h0112 : A ![0, 1, 1, 2] = 0) (h0122 : A ![0, 1, 2, 2] = 0)
    (hiijj : ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j, j])
    (h0011 : |A ![0, 0, 1, 2]| ≤ A ![0, 0, 1, 1])
    (h0022 : |A ![0, 0, 1, 2]| ≤ A ![0, 0, 2, 2]) : A.IsPosSemidef := by
  rw [isPosSemidef_iff_forall_homogForm_nonneg (by decide)]; intro x
  rw [homogForm_four_three_eq hA, hiiij 0 1 (by decide),
    (ijjj_eq_jjji hA 0 1).trans (hiiij 1 0 (by decide)), hiiij 1 2 (by decide),
    (ijjj_eq_jjji hA 1 2).trans (hiiij 2 1 (by decide)), hiiij 0 2 (by decide),
    (ijjj_eq_jjji hA 0 2).trans (hiiij 2 0 (by decide)), h0112, h0122]
  linarith [mul_nonneg (hdiag 0) (sq_nonneg (x 0 ^ 2)), mul_nonneg (hdiag 1) (sq_nonneg (x 1 ^ 2)),
    mul_nonneg (hdiag 2) (sq_nonneg (x 2 ^ 2)),
    mul_nonneg (hiijj 1 2 (by decide)) (sq_nonneg (x 1 * x 2)),
    cross_0012_nonneg h0011 h0022 (x 0) (x 1) (x 2)]

/-- First single-tensor positive definiteness criterion for a symmetric 4th-order, 3-dimensional
cubic tensor `A`: strengthening `0 ≤ A ![i, i, i, i]` to strict diagonal positivity
`0 < A ![i, i, i, i]` yields positive definiteness. -/
theorem isPosDef_of_quartic_one {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric)
    (hdiag : ∀ i : Fin 3, 0 < A ![i, i, i, i])
    (hiiij : ∀ i j : Fin 3, i ≠ j → A ![i, i, i, j] = 0)
    (h0112 : A ![0, 1, 1, 2] = 0) (h0122 : A ![0, 1, 2, 2] = 0)
    (hiijj : ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j, j])
    (h0011 : |A ![0, 0, 1, 2]| ≤ A ![0, 0, 1, 1])
    (h0022 : |A ![0, 0, 1, 2]| ≤ A ![0, 0, 2, 2]) : A.IsPosDef := by
  rw [isPosDef_iff]; intro x hx
  rw [homogForm_four_three_eq hA, hiiij 0 1 (by decide),
    (ijjj_eq_jjji hA 0 1).trans (hiiij 1 0 (by decide)), hiiij 1 2 (by decide),
    (ijjj_eq_jjji hA 1 2).trans (hiiij 2 1 (by decide)), hiiij 0 2 (by decide),
    (ijjj_eq_jjji hA 0 2).trans (hiiij 2 0 (by decide)), h0112, h0122]
  linarith [diag_quartic_pos (hdiag 0) (hdiag 1) (hdiag 2) hx,
    mul_nonneg (hiijj 1 2 (by decide)) (sq_nonneg (x 1 * x 2)),
    cross_0012_nonneg h0011 h0022 (x 0) (x 1) (x 2)]

/-- Second single-tensor positive semidefiniteness criterion for a symmetric 4th-order,
3-dimensional cubic tensor `A`, with branches `(a)` (`A ![0, 0, 1, 2] = 0`) and `(b)` (joint bounds
against `|A ![1, 2, 2, 2]|` and `|A ![0, 0, 1, 2]|`). -/
theorem isPosSemidef_of_quartic_two {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric)
    (hd0 : 0 ≤ A ![0, 0, 0, 0]) (hd1 : 0 ≤ A ![1, 1, 1, 1]) (hd2 : 1 ≤ A ![2, 2, 2, 2])
    (h0001 : A ![0, 0, 0, 1] = 0) (h0111 : A ![0, 1, 1, 1] = 0)
    (h1112 : A ![1, 1, 1, 2] = 0) (h0222 : A ![0, 2, 2, 2] = 0) (h0002 : A ![0, 0, 0, 2] = 0)
    (hiijj : ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j, j])
    (h0112 : A ![0, 1, 1, 2] = 0) (h0122 : A ![0, 1, 2, 2] = 0)
    (h2222 : |A ![1, 2, 2, 2]| ≤ A ![2, 2, 2, 2])
    (h1122 : (2 / 3 : ℝ) * |A ![1, 2, 2, 2]| ≤ A ![1, 1, 2, 2])
    (hcond : A ![0, 0, 1, 2] = 0 ∨
      (|A ![1, 2, 2, 2]| ≤ A ![0, 0, 1, 1] ∧ |A ![1, 2, 2, 2]| ≤ A ![0, 0, 2, 2] ∧
        |A ![0, 0, 1, 2]| ≤ A ![2, 2, 2, 2] ∧ |A ![0, 0, 1, 2]| ≤ A ![0, 0, 1, 1] ∧
        |A ![0, 0, 1, 2]| ≤ A ![0, 0, 2, 2] ∧ (2 / 3 : ℝ) * |A ![0, 0, 1, 2]| ≤ A ![1, 1, 2, 2])) :
    A.IsPosSemidef := by
  rw [isPosSemidef_iff_forall_homogForm_nonneg (by decide)]; intro x
  rw [homogForm_four_three_eq hA, h0001, h0111, h1112, h0002, h0222, h0112, h0122]
  have hp0 := mul_nonneg hd0 (sq_nonneg (x 0 ^ 2))
  have hp1 := mul_nonneg hd1 (sq_nonneg (x 1 ^ 2))
  have hcub : 0 ≤ A ![2, 2, 2, 2] * x 2 ^ 4 + 4 * A ![1, 2, 2, 2] * x 1 * x 2 ^ 3 +
      6 * A ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2 := by
    by_cases hc : A ![1, 2, 2, 2] = 0
    · rw [hc]; linarith [mul_nonneg (zero_le_one.trans hd2) (sq_nonneg (x 2 ^ 2)),
        mul_nonneg (hiijj 1 2 (by decide)) (sq_nonneg (x 1 * x 2))]
    · exact cubic_1222_nonneg h2222 h1122 (x 1) (x 2)
  rcases hcond with h0012 | ⟨_, _, _, h0011, h0022, _⟩
  · rw [h0012]; linarith [mul_nonneg (hiijj 0 1 (by decide)) (sq_nonneg (x 0 * x 1)),
      mul_nonneg (hiijj 0 2 (by decide)) (sq_nonneg (x 0 * x 2))]
  · linarith [cross_0012_nonneg h0011 h0022 (x 0) (x 1) (x 2)]

/-- Second single-tensor positive definiteness criterion for a symmetric 4th-order, 3-dimensional
cubic tensor `A`: under `0 < A ![0, 0, 0, 0]`, `0 < A ![1, 1, 1, 1]`, and `1 ≤ A ![2, 2, 2, 2]`,
either branch `(a)` or branch `(b)` implies `A.IsPosDef`. -/
theorem isPosDef_of_quartic_two {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric)
    (hd0 : 0 < A ![0, 0, 0, 0]) (hd1 : 0 < A ![1, 1, 1, 1]) (hd2 : 1 ≤ A ![2, 2, 2, 2])
    (h0001 : A ![0, 0, 0, 1] = 0) (h0111 : A ![0, 1, 1, 1] = 0)
    (h1112 : A ![1, 1, 1, 2] = 0) (h0222 : A ![0, 2, 2, 2] = 0) (h0002 : A ![0, 0, 0, 2] = 0)
    (hiijj : ∀ i j : Fin 3, i ≠ j → 0 ≤ A ![i, i, j, j])
    (h0112 : A ![0, 1, 1, 2] = 0) (h0122 : A ![0, 1, 2, 2] = 0)
    (h2222 : |A ![1, 2, 2, 2]| ≤ A ![2, 2, 2, 2])
    (h1122 : (2 / 3 : ℝ) * |A ![1, 2, 2, 2]| ≤ A ![1, 1, 2, 2])
    (hcond : A ![0, 0, 1, 2] = 0 ∨
      (|A ![1, 2, 2, 2]| ≤ A ![0, 0, 1, 1] ∧ |A ![1, 2, 2, 2]| ≤ A ![0, 0, 2, 2] ∧
        |A ![0, 0, 1, 2]| ≤ A ![2, 2, 2, 2] ∧ |A ![0, 0, 1, 2]| ≤ A ![0, 0, 1, 1] ∧
        |A ![0, 0, 1, 2]| ≤ A ![0, 0, 2, 2] ∧ (2 / 3 : ℝ) * |A ![0, 0, 1, 2]| ≤ A ![1, 1, 2, 2])) :
    A.IsPosDef := by
  rw [isPosDef_iff]; intro x hx
  by_cases hx01 : x 0 = 0 ∧ x 1 = 0
  · have hx2 : x 2 ≠ 0 := fun hx2 ↦
      hx (funext fun i ↦ by fin_cases i <;> simp [hx01.1, hx01.2, hx2])
    rw [homogForm_four_three_eq hA, hx01.1, hx01.2]
    have hx2_pos : 0 < (x 2 ^ 2) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero 2 hx2)
    linarith [mul_le_mul_of_nonneg_right hd2 hx2_pos.le]
  · rw [homogForm_four_three_eq hA, h0001, h0111, h1112, h0002, h0222, h0112, h0122]
    have hd01_pos : 0 < A ![0, 0, 0, 0] * x 0 ^ 4 + A ![1, 1, 1, 1] * x 1 ^ 4 := by
      rcases not_and_or.mp hx01 with hx0 | hx1
      · linarith [mul_pos hd0 (sq_pos_of_ne_zero (pow_ne_zero 2 hx0)),
          mul_nonneg hd1.le (sq_nonneg (x 1 ^ 2))]
      · linarith [mul_pos hd1 (sq_pos_of_ne_zero (pow_ne_zero 2 hx1)),
          mul_nonneg hd0.le (sq_nonneg (x 0 ^ 2))]
    have hcub := cubic_1222_nonneg h2222 h1122 (x 1) (x 2)
    rcases hcond with h0012 | ⟨_, _, _, h0011, h0022, _⟩
    · rw [h0012]; linarith [mul_nonneg (hiijj 0 1 (by decide)) (sq_nonneg (x 0 * x 1)),
        mul_nonneg (hiijj 0 2 (by decide)) (sq_nonneg (x 0 * x 2))]
    · linarith [cross_0012_nonneg h0011 h0022 (x 0) (x 1) (x 2)]

/-! ### Section 2: Third single-tensor criterion, counterexamples, and sharp repairs -/

private lemma eq_zero_of_add_three_nonneg_aux {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := ⟨by linarith, by linarith, by linarith⟩

private lemma neg_bound_mul_abs {p M : ℝ} (hp : |p| ≤ M) (y : ℝ) : -M * |y| ≤ p * y := by
  have h1 : -|p * y| ≤ p * y := neg_abs_le (p * y)
  have h2 : |p * y| ≤ M * |y| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hp (abs_nonneg y)
  linarith

private lemma abs_vec_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : (fun i ↦ |x i|) ≠ 0 := fun h ↦
  hx (funext fun i ↦ abs_eq_zero.mp (congrFun h i))

private lemma abs_pow_four (a : ℝ) : |a| ^ 4 = a ^ 4 := by
  calc |a| ^ 4 = (|a| ^ 2) ^ 2 := by ring
    _ = a ^ 4 := by rw [sq_abs]; ring

private lemma countModeIdx_vec4 (a b c d i : Fin 3) :
    countModeIdx ![a, b, c, d] i = (if a = i then 1 else 0) + (if b = i then 1 else 0) +
      (if c = i then 1 else 0) + (if d = i then 1 else 0) := by
  rw [countModeIdx_def, Fin.sum_univ_four]; rfl

/-- Counterexample symmetric 4th-order, 3-dimensional tensor with diagonal entries `1`,
`![1, 2, 2, 2]` orbit equal to `10`, and `[i, i, j, j]` orbits equal to `10`, showing that omitting
diagonal dominance of `![1, 1, 1, 1]` and `![2, 2, 2, 2]` over `|A ![1, 2, 2, 2]|` allows negative
values of the homogeneous quartic form (`-63` at `![0, -1, 2]`). -/
def quarticCor4Counterexample : CubicTensor 4 3 ℝ :=
  mkSymmetricFourThree 1 1 1 0 0 0 10 0 0 0 0 0 10 10 10

theorem quarticCor4Counterexample_def :
    quarticCor4Counterexample = mkSymmetricFourThree 1 1 1 0 0 0 10 0 0 0 0 0 10 10 10 := rfl

/-- `quarticCor4Counterexample` is symmetric. -/
theorem isSymmetric_quarticCor4Counterexample : quarticCor4Counterexample.IsSymmetric :=
  isSymmetric_mkSymmetricFourThree 1 1 1 0 0 0 10 0 0 0 0 0 10 10 10

/-- `quarticCor4Counterexample` satisfies both branches `(a)` and `(b)` when diagonal dominance over
`|A ![1, 2, 2, 2]|` is omitted. -/
theorem quarticCor4Counterexample_satisfies_omitted_diag_hypotheses :
    let A := quarticCor4Counterexample
    0 < A ![0, 0, 0, 0] ∧ 1 ≤ A ![1, 1, 1, 1] ∧ 1 ≤ A ![2, 2, 2, 2] ∧
      A ![0, 0, 0, 1] = 0 ∧ A ![0, 1, 1, 1] = 0 ∧ A ![0, 2, 2, 2] = 0 ∧ A ![0, 0, 0, 2] = 0 ∧
      ((∀ i j : Fin 3, i ≠ j → |A ![1, 2, 2, 2]| ≤ A ![i, i, j, j] ∧
          |A ![1, 1, 1, 2]| ≤ A ![i, i, j, j] ∧ |A ![0, 0, 1, 2]| ≤ A ![i, i, j, j]) ∧
        A ![0, 1, 1, 2] = 0 ∧ A ![0, 1, 2, 2] = 0) ∧
      ((2 / 3 : ℝ) * |A ![1, 2, 2, 2]| ≤ A ![0, 0, 1, 1] ∧
        (2 / 3 : ℝ) * |A ![0, 1, 1, 2]| ≤ A ![0, 0, 1, 1] ∧
        |A ![1, 2, 2, 2]| ≤ A ![0, 0, 2, 2] ∧ |A ![0, 1, 1, 2]| ≤ A ![0, 0, 2, 2] ∧
        |A ![1, 2, 2, 2]| ≤ A ![1, 1, 2, 2] ∧ |A ![0, 1, 1, 2]| ≤ A ![1, 1, 2, 2] ∧
        A ![0, 0, 1, 2] = 0 ∧ A ![0, 1, 2, 2] = 0 ∧ A ![1, 1, 1, 2] = 0) := by
  dsimp only [quarticCor4Counterexample_def]
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, ⟨fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [countModeIdx_vec4], rfl, rfl⟩, ?_⟩
  all_goals norm_num [countModeIdx_vec4]

/-- At `![0, -1, 2]`, `quarticCor4Counterexample.homogForm` evaluates to `-63`. -/
theorem homogForm_quarticCor4Counterexample_eval :
    quarticCor4Counterexample.homogForm ![0, -1, 2] = -63 := by
  rw [homogForm_four_three_eq isSymmetric_quarticCor4Counterexample]
  norm_num [quarticCor4Counterexample_def, countModeIdx_vec4]

/-- `quarticCor4Counterexample` is not positive semidefinite. -/
theorem not_isPosSemidef_quarticCor4Counterexample : ¬ quarticCor4Counterexample.IsPosSemidef := by
  rw [isPosSemidef_iff_forall_homogForm_nonneg (by decide)]; intro h
  linarith [h ![0, -1, 2], homogForm_quarticCor4Counterexample_eval]

/-- `quarticCor4Counterexample` is not positive definite. -/
theorem not_isPosDef_quarticCor4Counterexample : ¬ quarticCor4Counterexample.IsPosDef := fun h ↦
  not_isPosSemidef_quarticCor4Counterexample (h.isPosSemidef (by decide))

/-- Boundary counterexample symmetric 4th-order, 3-dimensional tensor with diagonal entries `1`,
`![1, 1, 1, 2]` and `![1, 2, 2, 2]` orbits equal to `1`, and `[i, i, j, j]` orbits equal to `1`,
which satisfies weak diagonal dominance yet vanishes at the nonzero vector `![0, 1, -1]`. -/
def quarticCor4BoundaryCounterexample : CubicTensor 4 3 ℝ :=
  mkSymmetricFourThree 1 1 1 0 0 1 1 0 0 0 0 0 1 1 1

theorem quarticCor4BoundaryCounterexample_def :
    quarticCor4BoundaryCounterexample = mkSymmetricFourThree 1 1 1 0 0 1 1 0 0 0 0 0 1 1 1 := rfl

/-- `quarticCor4BoundaryCounterexample` is symmetric. -/
theorem isSymmetric_quarticCor4BoundaryCounterexample :
    quarticCor4BoundaryCounterexample.IsSymmetric :=
  isSymmetric_mkSymmetricFourThree 1 1 1 0 0 1 1 0 0 0 0 0 1 1 1

/-- `quarticCor4BoundaryCounterexample` satisfies weak diagonal and off-diagonal dominance in
branch `(a)`. -/
theorem quarticCor4BoundaryCounterexample_satisfies_weak_hypotheses :
    let A := quarticCor4BoundaryCounterexample
    0 < A ![0, 0, 0, 0] ∧ 1 ≤ A ![1, 1, 1, 1] ∧ 1 ≤ A ![2, 2, 2, 2] ∧
      A ![0, 0, 0, 1] = 0 ∧ A ![0, 1, 1, 1] = 0 ∧ A ![0, 2, 2, 2] = 0 ∧ A ![0, 0, 0, 2] = 0 ∧
      |A ![1, 2, 2, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![1, 2, 2, 2]| ≤ A ![2, 2, 2, 2] ∧
      |A ![1, 1, 1, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![1, 1, 1, 2]| ≤ A ![2, 2, 2, 2] ∧
      (∀ i j : Fin 3, i ≠ j → |A ![1, 2, 2, 2]| ≤ A ![i, i, j, j] ∧
        |A ![1, 1, 1, 2]| ≤ A ![i, i, j, j] ∧ |A ![0, 0, 1, 2]| ≤ A ![i, i, j, j]) ∧
      A ![0, 1, 1, 2] = 0 ∧ A ![0, 1, 2, 2] = 0 := by
  dsimp only [quarticCor4BoundaryCounterexample_def]
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [countModeIdx_vec4], rfl, rfl⟩
  all_goals norm_num [countModeIdx_vec4]

/-- At `![0, 1, -1]`, `quarticCor4BoundaryCounterexample.homogForm` vanishes. -/
theorem homogForm_quarticCor4BoundaryCounterexample_eval :
    quarticCor4BoundaryCounterexample.homogForm ![0, 1, -1] = 0 := by
  rw [homogForm_four_three_eq isSymmetric_quarticCor4BoundaryCounterexample]
  norm_num [quarticCor4BoundaryCounterexample_def, countModeIdx_vec4]

/-- `quarticCor4BoundaryCounterexample` is not strictly positive definite. -/
theorem not_isPosDef_quarticCor4BoundaryCounterexample :
    ¬ quarticCor4BoundaryCounterexample.IsPosDef := by
  rw [isPosDef_iff]; intro h
  have hne : (![0, 1, -1] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 1; norm_num at h1
  have hpos := h ![0, 1, -1] hne
  rw [homogForm_quarticCor4BoundaryCounterexample_eval] at hpos; linarith

private lemma binary_quartic_three_a_bound (p q d1 d2 c12 x1 x2 : ℝ) :
    (d1 - max |p| |q|) * x1 ^ 4 + (d2 - max |p| |q|) * x2 ^ 4 +
      6 * (c12 - max |p| |q|) * x1 ^ 2 * x2 ^ 2 + max |p| |q| * (|x1| - |x2|) ^ 4 ≤
      d1 * x1 ^ 4 + d2 * x2 ^ 4 + 4 * (p * x1 ^ 3 * x2 + q * x1 * x2 ^ 3) +
        6 * c12 * x1 ^ 2 * x2 ^ 2 := by
  let M := max |p| |q|
  have hp : -M * (|x1| ^ 3 * |x2|) ≤ p * x1 ^ 3 * x2 := by
    have h := neg_bound_mul_abs (le_max_left |p| |q|) (x1 ^ 3 * x2)
    rw [abs_mul, abs_pow] at h; linarith
  have hq : -M * (|x1| * |x2| ^ 3) ≤ q * x1 * x2 ^ 3 := by
    have h := neg_bound_mul_abs (le_max_right |p| |q|) (x1 * x2 ^ 3)
    rw [abs_mul, abs_pow] at h; linarith
  have hid : M * (|x1| - |x2|) ^ 4 =
      M * (x1 ^ 4 + x2 ^ 4 + 6 * x1 ^ 2 * x2 ^ 2 -
        4 * (|x1| ^ 3 * |x2| + |x1| * |x2| ^ 3)) := by
    calc M * (|x1| - |x2|) ^ 4 =
        M * (|x1| ^ 4 + |x2| ^ 4 + 6 * |x1| ^ 2 * |x2| ^ 2 -
          4 * (|x1| ^ 3 * |x2| + |x1| * |x2| ^ 3)) := by ring
      _ = _ := by rw [abs_pow_four, abs_pow_four, sq_abs, sq_abs]
  linarith

private lemma quartic_three_b_bound (q r d1 d2 c01 c02 c12 x0 x1 x2 : ℝ) :
    (d1 - max |q| |r|) * x1 ^ 4 + (d2 - max |q| |r|) * x2 ^ 4 +
      (6 * c01 - 4 * max |q| |r|) * x0 ^ 2 * x1 ^ 2 +
      6 * (c02 - max |q| |r|) * x0 ^ 2 * x2 ^ 2 +
      6 * (c12 - max |q| |r|) * x1 ^ 2 * x2 ^ 2 +
      max |q| |r| * ((|x1| ^ 2 - 2 * |x0| * |x2|) ^ 2 +
        (|x2| ^ 2 - 2 * |x1| * |x2| + 2 * |x0| * |x1|) ^ 2 +
        2 * (|x0| * |x2| - |x1| * |x2|) ^ 2) ≤
      d1 * x1 ^ 4 + d2 * x2 ^ 4 + 4 * q * x1 * x2 ^ 3 + 12 * r * x0 * x1 ^ 2 * x2 +
        6 * (c01 * x0 ^ 2 * x1 ^ 2 + c02 * x0 ^ 2 * x2 ^ 2 + c12 * x1 ^ 2 * x2 ^ 2) := by
  let M := max |q| |r|
  have hq : -M * (|x1| * |x2| ^ 3) ≤ q * x1 * x2 ^ 3 := by
    have h := neg_bound_mul_abs (le_max_left |q| |r|) (x1 * x2 ^ 3)
    rw [abs_mul, abs_pow] at h; linarith
  have hr : -M * (|x0| * x1 ^ 2 * |x2|) ≤ r * x0 * x1 ^ 2 * x2 := by
    have h := neg_bound_mul_abs (le_max_right |q| |r|) (x0 * x1 ^ 2 * x2)
    rw [abs_mul, abs_mul, abs_pow, sq_abs] at h; linarith
  have hid : (|x1| ^ 2 - 2 * |x0| * |x2|) ^ 2 +
      (|x2| ^ 2 - 2 * |x1| * |x2| + 2 * |x0| * |x1|) ^ 2 +
      2 * (|x0| * |x2| - |x1| * |x2|) ^ 2 =
      x1 ^ 4 + x2 ^ 4 - 4 * (|x1| * |x2| ^ 3) - 12 * (|x0| * x1 ^ 2 * |x2|) +
        4 * x0 ^ 2 * x1 ^ 2 + 6 * x0 ^ 2 * x2 ^ 2 + 6 * x1 ^ 2 * x2 ^ 2 := by
    calc (|x1| ^ 2 - 2 * |x0| * |x2|) ^ 2 +
          (|x2| ^ 2 - 2 * |x1| * |x2| + 2 * |x0| * |x1|) ^ 2 +
          2 * (|x0| * |x2| - |x1| * |x2|) ^ 2 =
        |x1| ^ 4 + |x2| ^ 4 - 4 * (|x1| * |x2| ^ 3) - 12 * (|x0| * |x1| ^ 2 * |x2|) +
          4 * |x0| ^ 2 * |x1| ^ 2 + 6 * |x0| ^ 2 * |x2| ^ 2 + 6 * |x1| ^ 2 * |x2| ^ 2 := by ring
      _ = _ := by rw [abs_pow_four, abs_pow_four, sq_abs, sq_abs, sq_abs]
  rw [hid]; linarith

private lemma off_x0_quartic_three_nonneg (A : CubicTensor 4 3 ℝ)
    (hcond :
      (|A ![1, 2, 2, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![1, 2, 2, 2]| ≤ A ![2, 2, 2, 2] ∧
        |A ![1, 1, 1, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![1, 1, 1, 2]| ≤ A ![2, 2, 2, 2] ∧
        (∀ i j : Fin 3, i ≠ j →
          |A ![1, 2, 2, 2]| ≤ A ![i, i, j, j] ∧ |A ![1, 1, 1, 2]| ≤ A ![i, i, j, j] ∧
            |A ![0, 0, 1, 2]| ≤ A ![i, i, j, j]) ∧
        A ![0, 1, 1, 2] = 0 ∧ A ![0, 1, 2, 2] = 0) ∨
      (|A ![1, 2, 2, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![1, 2, 2, 2]| ≤ A ![2, 2, 2, 2] ∧
        |A ![0, 1, 1, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![0, 1, 1, 2]| ≤ A ![2, 2, 2, 2] ∧
        (2 / 3 : ℝ) * |A ![1, 2, 2, 2]| ≤ A ![0, 0, 1, 1] ∧
        (2 / 3 : ℝ) * |A ![0, 1, 1, 2]| ≤ A ![0, 0, 1, 1] ∧
        |A ![1, 2, 2, 2]| ≤ A ![0, 0, 2, 2] ∧ |A ![0, 1, 1, 2]| ≤ A ![0, 0, 2, 2] ∧
        |A ![1, 2, 2, 2]| ≤ A ![1, 1, 2, 2] ∧ |A ![0, 1, 1, 2]| ≤ A ![1, 1, 2, 2] ∧
        A ![0, 0, 1, 2] = 0 ∧ A ![0, 1, 2, 2] = 0 ∧ A ![1, 1, 1, 2] = 0))
    (x : Fin 3 → ℝ) :
    0 ≤ A ![1, 1, 1, 1] * x 1 ^ 4 + A ![2, 2, 2, 2] * x 2 ^ 4 +
      4 * (A ![1, 1, 1, 2] * x 1 ^ 3 * x 2 + A ![1, 2, 2, 2] * x 1 * x 2 ^ 3) +
      12 * (A ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 + A ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
        A ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) +
      6 * (A ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + A ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
        A ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) := by
  rcases hcond with ⟨hq1, hq2, hp1, hp2, hiijj, h0112, h0122⟩ |
    ⟨hq1, hq2, hr1, hr2, h01q, h01r, h02q, h02r, h12q, h12r, h0012, h0122, h1112⟩
  · rw [h0112, h0122]
    let M := max |A ![1, 1, 1, 2]| |A ![1, 2, 2, 2]|
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    have hMd1 : M ≤ A ![1, 1, 1, 1] := max_le hp1 hq1
    have hMd2 : M ≤ A ![2, 2, 2, 2] := max_le hp2 hq2
    have hMc12 : M ≤ A ![1, 1, 2, 2] :=
      max_le (hiijj 1 2 (by decide)).2.1 (hiijj 1 2 (by decide)).1
    have hbin := binary_quartic_three_a_bound (A ![1, 1, 1, 2]) (A ![1, 2, 2, 2])
      (A ![1, 1, 1, 1]) (A ![2, 2, 2, 2]) (A ![1, 1, 2, 2]) (x 1) (x 2)
    have hcr := cross_0012_nonneg (hiijj 0 1 (by decide)).2.2 (hiijj 0 2 (by decide)).2.2
      (x 0) (x 1) (x 2)
    have hrem1 := mul_nonneg (by linarith : 0 ≤ A ![1, 1, 1, 1] - M) (sq_nonneg (x 1 ^ 2))
    have hrem2 := mul_nonneg (by linarith : 0 ≤ A ![2, 2, 2, 2] - M) (sq_nonneg (x 2 ^ 2))
    have hrem12 := mul_nonneg (by linarith : 0 ≤ A ![1, 1, 2, 2] - M) (sq_nonneg (x 1 * x 2))
    have hpow4 : 0 ≤ M * ((|x 1| - |x 2|) ^ 2) ^ 2 := mul_nonneg hM0 (sq_nonneg _)
    linarith
  · rw [h0012, h0122, h1112]
    let M := max |A ![1, 2, 2, 2]| |A ![0, 1, 1, 2]|
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    have hMd1 : M ≤ A ![1, 1, 1, 1] := max_le hq1 hr1
    have hMd2 : M ≤ A ![2, 2, 2, 2] := max_le hq2 hr2
    have hMc01 : (2 / 3 : ℝ) * M ≤ A ![0, 0, 1, 1] := by
      rcases max_choice |A ![1, 2, 2, 2]| |A ![0, 1, 1, 2]| with hM | hM <;>
        linarith [show M = max |A ![1, 2, 2, 2]| |A ![0, 1, 1, 2]| from rfl]
    have hMc02 : M ≤ A ![0, 0, 2, 2] := max_le h02q h02r
    have hMc12 : M ≤ A ![1, 1, 2, 2] := max_le h12q h12r
    have hb := quartic_three_b_bound (A ![1, 2, 2, 2]) (A ![0, 1, 1, 2]) (A ![1, 1, 1, 1])
      (A ![2, 2, 2, 2]) (A ![0, 0, 1, 1]) (A ![0, 0, 2, 2]) (A ![1, 1, 2, 2]) (x 0) (x 1) (x 2)
    have hrem1 := mul_nonneg (by linarith : 0 ≤ A ![1, 1, 1, 1] - M) (sq_nonneg (x 1 ^ 2))
    have hrem2 := mul_nonneg (by linarith : 0 ≤ A ![2, 2, 2, 2] - M) (sq_nonneg (x 2 ^ 2))
    have hrem01 := mul_nonneg (by linarith : 0 ≤ 6 * A ![0, 0, 1, 1] - 4 * M)
      (sq_nonneg (x 0 * x 1))
    have hrem02 := mul_nonneg (by linarith : 0 ≤ A ![0, 0, 2, 2] - M) (sq_nonneg (x 0 * x 2))
    have hrem12 := mul_nonneg (by linarith : 0 ≤ A ![1, 1, 2, 2] - M) (sq_nonneg (x 1 * x 2))
    have hsos : 0 ≤ M * ((|x 1| ^ 2 - 2 * |x 0| * |x 2|) ^ 2 +
        (|x 2| ^ 2 - 2 * |x 1| * |x 2| + 2 * |x 0| * |x 1|) ^ 2 +
        2 * (|x 0| * |x 2| - |x 1| * |x 2|) ^ 2) := mul_nonneg hM0 (by positivity)
    linarith

/-- Repaired third single-tensor positive semidefiniteness criterion for a symmetric 4th-order,
3-dimensional cubic tensor `A`, incorporating diagonal dominance of `A ![1, 1, 1, 1]` and
`A ![2, 2, 2, 2]` over `|A ![1, 2, 2, 2]|` and `|A ![1, 1, 1, 2]|` in `(a)` and over
`|A ![1, 2, 2, 2]|` and `|A ![0, 1, 1, 2]|` in `(b)`. -/
theorem isPosSemidef_of_quartic_three {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric)
    (hd0 : 0 ≤ A ![0, 0, 0, 0]) (hd1 : 1 ≤ A ![1, 1, 1, 1]) (hd2 : 1 ≤ A ![2, 2, 2, 2])
    (h0001 : A ![0, 0, 0, 1] = 0) (h0111 : A ![0, 1, 1, 1] = 0)
    (h0222 : A ![0, 2, 2, 2] = 0) (h0002 : A ![0, 0, 0, 2] = 0)
    (hcond :
      (|A ![1, 2, 2, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![1, 2, 2, 2]| ≤ A ![2, 2, 2, 2] ∧
        |A ![1, 1, 1, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![1, 1, 1, 2]| ≤ A ![2, 2, 2, 2] ∧
        (∀ i j : Fin 3, i ≠ j →
          |A ![1, 2, 2, 2]| ≤ A ![i, i, j, j] ∧ |A ![1, 1, 1, 2]| ≤ A ![i, i, j, j] ∧
            |A ![0, 0, 1, 2]| ≤ A ![i, i, j, j]) ∧
        A ![0, 1, 1, 2] = 0 ∧ A ![0, 1, 2, 2] = 0) ∨
      (|A ![1, 2, 2, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![1, 2, 2, 2]| ≤ A ![2, 2, 2, 2] ∧
        |A ![0, 1, 1, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![0, 1, 1, 2]| ≤ A ![2, 2, 2, 2] ∧
        (2 / 3 : ℝ) * |A ![1, 2, 2, 2]| ≤ A ![0, 0, 1, 1] ∧
        (2 / 3 : ℝ) * |A ![0, 1, 1, 2]| ≤ A ![0, 0, 1, 1] ∧
        |A ![1, 2, 2, 2]| ≤ A ![0, 0, 2, 2] ∧ |A ![0, 1, 1, 2]| ≤ A ![0, 0, 2, 2] ∧
        |A ![1, 2, 2, 2]| ≤ A ![1, 1, 2, 2] ∧ |A ![0, 1, 1, 2]| ≤ A ![1, 1, 2, 2] ∧
        A ![0, 0, 1, 2] = 0 ∧ A ![0, 1, 2, 2] = 0 ∧ A ![1, 1, 1, 2] = 0)) :
    A.IsPosSemidef := by
  rw [isPosSemidef_iff_forall_homogForm_nonneg (by decide)]; intro x
  rw [homogForm_four_three_eq hA, h0001, h0111, h0002, h0222]
  by_cases hx12 : x 1 = 0 ∧ x 2 = 0
  · have hp0 := mul_nonneg hd0 (sq_nonneg (x 0 ^ 2))
    have hp1 := mul_nonneg (zero_le_one.trans hd1) (sq_nonneg (x 1 ^ 2))
    have hp2 := mul_nonneg (zero_le_one.trans hd2) (sq_nonneg (x 2 ^ 2))
    rw [hx12.1, hx12.2] at *; linarith
  · linarith [mul_nonneg hd0 (sq_nonneg (x 0 ^ 2)), off_x0_quartic_three_nonneg A hcond x]

/-- Repaired sharp third single-tensor positive definiteness criterion for a symmetric 4th-order,
3-dimensional cubic tensor `A`: under `0 < A ![0, 0, 0, 0]`, `1 ≤ A ![1, 1, 1, 1]`, and
`1 ≤ A ![2, 2, 2, 2]`, `A.IsPosDef` holds under branch `(a)` when at least one of `A ![1, 1, 1, 1]`,
`A ![2, 2, 2, 2]`, or `A ![1, 1, 2, 2]` strictly exceeds `max |A ![1, 2, 2, 2]| |A ![1, 1, 1, 2]|`,
and under branch `(b)` with weak diagonal dominance. -/
theorem isPosDef_of_quartic_three {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric)
    (hd0 : 0 < A ![0, 0, 0, 0]) (hd1 : 1 ≤ A ![1, 1, 1, 1]) (hd2 : 1 ≤ A ![2, 2, 2, 2])
    (h0001 : A ![0, 0, 0, 1] = 0) (h0111 : A ![0, 1, 1, 1] = 0)
    (h0222 : A ![0, 2, 2, 2] = 0) (h0002 : A ![0, 0, 0, 2] = 0)
    (hcond :
      (|A ![1, 2, 2, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![1, 2, 2, 2]| ≤ A ![2, 2, 2, 2] ∧
        |A ![1, 1, 1, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![1, 1, 1, 2]| ≤ A ![2, 2, 2, 2] ∧
        (max |A ![1, 2, 2, 2]| |A ![1, 1, 1, 2]| < A ![1, 1, 1, 1] ∨
          max |A ![1, 2, 2, 2]| |A ![1, 1, 1, 2]| < A ![2, 2, 2, 2] ∨
          max |A ![1, 2, 2, 2]| |A ![1, 1, 1, 2]| < A ![1, 1, 2, 2]) ∧
        (∀ i j : Fin 3, i ≠ j →
          |A ![1, 2, 2, 2]| ≤ A ![i, i, j, j] ∧ |A ![1, 1, 1, 2]| ≤ A ![i, i, j, j] ∧
            |A ![0, 0, 1, 2]| ≤ A ![i, i, j, j]) ∧
        A ![0, 1, 1, 2] = 0 ∧ A ![0, 1, 2, 2] = 0) ∨
      (|A ![1, 2, 2, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![1, 2, 2, 2]| ≤ A ![2, 2, 2, 2] ∧
        |A ![0, 1, 1, 2]| ≤ A ![1, 1, 1, 1] ∧ |A ![0, 1, 1, 2]| ≤ A ![2, 2, 2, 2] ∧
        (2 / 3 : ℝ) * |A ![1, 2, 2, 2]| ≤ A ![0, 0, 1, 1] ∧
        (2 / 3 : ℝ) * |A ![0, 1, 1, 2]| ≤ A ![0, 0, 1, 1] ∧
        |A ![1, 2, 2, 2]| ≤ A ![0, 0, 2, 2] ∧ |A ![0, 1, 1, 2]| ≤ A ![0, 0, 2, 2] ∧
        |A ![1, 2, 2, 2]| ≤ A ![1, 1, 2, 2] ∧ |A ![0, 1, 1, 2]| ≤ A ![1, 1, 2, 2] ∧
        A ![0, 0, 1, 2] = 0 ∧ A ![0, 1, 2, 2] = 0 ∧ A ![1, 1, 1, 2] = 0)) :
    A.IsPosDef := by
  rw [isPosDef_iff]; intro x hx
  by_cases hx0 : x 0 ≠ 0
  · rw [homogForm_four_three_eq hA, h0001, h0111, h0002, h0222]
    have hoff := off_x0_quartic_three_nonneg A (by
      rcases hcond with ⟨h1, h2, h3, h4, _, h5, h6, h7⟩ | hb
      · exact Or.inl ⟨h1, h2, h3, h4, h5, h6, h7⟩
      · exact Or.inr hb) x
    linarith [mul_pos hd0 (sq_pos_of_ne_zero (pow_ne_zero 2 hx0))]
  · push Not at hx0
    have hx12 : x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra hno; push Not at hno
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hno.1, hno.2])
    rw [homogForm_four_three_eq hA, hx0, h0001, h0111, h0002, h0222]
    rcases hcond with ⟨hq1, hq2, hp1, hp2, hstrict, hiijj, h0112, h0122⟩ |
      ⟨hq1, hq2, _, _, _, _, _, _, h12q, _, h0012, h0122, h1112⟩
    · rw [h0112, h0122]
      let M := max |A ![1, 1, 1, 2]| |A ![1, 2, 2, 2]|
      have hMc12 : M ≤ A ![1, 1, 2, 2] :=
        max_le (hiijj 1 2 (by decide)).2.1 (hiijj 1 2 (by decide)).1
      have hbin := binary_quartic_three_a_bound (A ![1, 1, 1, 2]) (A ![1, 2, 2, 2])
        (A ![1, 1, 1, 1]) (A ![2, 2, 2, 2]) (A ![1, 1, 2, 2]) (x 1) (x 2)
      have hrem1 := mul_nonneg (sub_nonneg.mpr (max_le hp1 hq1)) (sq_nonneg (x 1 ^ 2))
      have hrem2 := mul_nonneg (sub_nonneg.mpr (max_le hp2 hq2)) (sq_nonneg (x 2 ^ 2))
      have hrem12 := mul_nonneg (sub_nonneg.mpr hMc12) (sq_nonneg (x 1 * x 2))
      rw [max_comm |A ![1, 2, 2, 2]| |A ![1, 1, 1, 2]|] at hstrict
      by_cases hM0 : M = 0
      · have hp_zero : A ![1, 1, 1, 2] = 0 := abs_eq_zero.mp (by
          linarith [abs_nonneg (A ![1, 1, 1, 2]), le_max_left |A ![1, 1, 1, 2]| |A ![1, 2, 2, 2]|,
            show M = max |A ![1, 1, 1, 2]| |A ![1, 2, 2, 2]| from rfl])
        have hq_zero : A ![1, 2, 2, 2] = 0 := abs_eq_zero.mp (by
          linarith [abs_nonneg (A ![1, 2, 2, 2]), le_max_right |A ![1, 1, 1, 2]| |A ![1, 2, 2, 2]|,
            show M = max |A ![1, 1, 1, 2]| |A ![1, 2, 2, 2]| from rfl])
        rw [hp_zero, hq_zero]
        have hc12_nn : 0 ≤ A ![1, 1, 2, 2] * (x 1 * x 2) ^ 2 :=
          mul_nonneg (by linarith [hMc12]) (sq_nonneg _)
        rcases hx12 with hx1 | hx2
        · linarith [mul_pos (by linarith : 0 < A ![1, 1, 1, 1])
            (sq_pos_of_ne_zero (pow_ne_zero 2 hx1)),
            mul_nonneg (by linarith : 0 ≤ A ![2, 2, 2, 2]) (sq_nonneg (x 2 ^ 2))]
        · linarith [mul_pos (by linarith : 0 < A ![2, 2, 2, 2])
            (sq_pos_of_ne_zero (pow_ne_zero 2 hx2)),
            mul_nonneg (by linarith : 0 ≤ A ![1, 1, 1, 1]) (sq_nonneg (x 1 ^ 2))]
      · have hM_pos : 0 < M := lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _))
          (Ne.symm hM0)
        by_cases habs : |x 1| = |x 2|
        · have hx1 : x 1 ≠ 0 := by
            rcases hx12 with h1 | h2
            · exact h1
            · intro h1; rw [h1, abs_zero] at habs; exact h2 (abs_eq_zero.mp habs.symm)
          have hx2 : x 2 ≠ 0 := fun h2 ↦
            hx1 (by rw [h2, abs_zero] at habs; exact abs_eq_zero.mp habs)
          have hp4 := mul_nonneg hM_pos.le (sq_nonneg ((|x 1| - |x 2|) ^ 2))
          rcases hstrict with hs1 | hs2 | hs12
          · linarith [mul_pos (sub_pos.mpr hs1) (sq_pos_of_ne_zero (pow_ne_zero 2 hx1))]
          · linarith [mul_pos (sub_pos.mpr hs2) (sq_pos_of_ne_zero (pow_ne_zero 2 hx2))]
          · linarith [mul_pos (sub_pos.mpr hs12) (sq_pos_of_ne_zero (mul_ne_zero hx1 hx2))]
        · have hp4 : 0 < M * ((|x 1| - |x 2|) ^ 2) ^ 2 :=
            mul_pos hM_pos (sq_pos_of_ne_zero (sq_pos_of_ne_zero (sub_ne_zero.mpr habs)).ne')
          linarith
    · rw [h0012, h0122, h1112]
      have hcub := cubic_1222_nonneg hq2
        (by linarith [h12q, abs_nonneg (A ![1, 2, 2, 2])] :
          (2 / 3 : ℝ) * |A ![1, 2, 2, 2]| ≤ A ![1, 1, 2, 2]) (x 1) (x 2)
      by_cases hx1 : x 1 ≠ 0
      · linarith [mul_pos (by linarith : 0 < A ![1, 1, 1, 1])
          (sq_pos_of_ne_zero (pow_ne_zero 2 hx1))]
      · push Not at hx1; rw [hx1]
        have hx2 : x 2 ≠ 0 := hx12.resolve_left (not_not.mpr hx1)
        linarith [mul_pos (by linarith : 0 < A ![2, 2, 2, 2])
          (sq_pos_of_ne_zero (pow_ne_zero 2 hx2))]

/-! ### Section 3: Fourth single-tensor criterion, counterexamples, and sharp repair -/

/-- Branch `(a)` of the fourth single-tensor positive definiteness criterion for a symmetric
4th-order, 3-dimensional cubic tensor `A`: under `1 ≤ A ![i, i, i, i]`, vanishing `![0, 1, 1, 1]`,
`![1, 2, 2, 2]`, `![0, 0, 0, 2]`, and `[i, i, j, k]` (`i, j, k` distinct) entries, and diagonal /
`(2 / 3)`-off-diagonal dominance over `|A ![0, 0, 0, 1]|`, `|A ![1, 1, 1, 2]|`, and
`|A ![0, 2, 2, 2]|`, `A` is strictly positive definite. -/
theorem isPosDef_of_quartic_four_a {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric)
    (hdiag : ∀ i : Fin 3, 1 ≤ A ![i, i, i, i])
    (h0111 : A ![0, 1, 1, 1] = 0) (h1222 : A ![1, 2, 2, 2] = 0) (h0002 : A ![0, 0, 0, 2] = 0)
    (hdom_diag : ∀ i : Fin 3,
      |A ![0, 0, 0, 1]| ≤ A ![i, i, i, i] ∧ |A ![1, 1, 1, 2]| ≤ A ![i, i, i, i] ∧
        |A ![0, 2, 2, 2]| ≤ A ![i, i, i, i])
    (hdom_iijj : ∀ i j : Fin 3, i ≠ j →
      (2 / 3 : ℝ) * |A ![0, 0, 0, 1]| ≤ A ![i, i, j, j] ∧
        (2 / 3 : ℝ) * |A ![1, 1, 1, 2]| ≤ A ![i, i, j, j] ∧
        (2 / 3 : ℝ) * |A ![0, 2, 2, 2]| ≤ A ![i, i, j, j])
    (hiijk : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → A ![i, i, j, k] = 0) :
    A.IsPosDef := by
  rw [isPosDef_iff]; intro x hx
  rw [homogForm_four_three_eq hA, h0111, h1222, h0002, hiijk 0 1 2 (by decide) (by decide)
    (by decide), (apply_0112_eq_1102 hA).trans (hiijk 1 0 2 (by decide) (by decide) (by decide)),
    (apply_0122_eq_2201 hA).trans (hiijk 2 0 1 (by decide) (by decide) (by decide))]
  let M := max (max |A ![0, 0, 0, 1]| |A ![1, 1, 1, 2]|) |A ![0, 2, 2, 2]|
  have hpM : |A ![0, 0, 0, 1]| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hqM : |A ![1, 1, 1, 2]| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hrM : |A ![0, 2, 2, 2]| ≤ M := le_max_right _ _
  have hc_bound {i j : Fin 3} (hij : i ≠ j) : (2 / 3 : ℝ) * M ≤ A ![i, i, j, j] := by
    have h := hdom_iijj i j hij
    rcases max_choice (max |A ![0, 0, 0, 1]| |A ![1, 1, 1, 2]|) |A ![0, 2, 2, 2]| with h1 | h2
    · rcases max_choice |A ![0, 0, 0, 1]| |A ![1, 1, 1, 2]| with h3 | h4 <;>
        linarith [show M = max (max |A ![0, 0, 0, 1]| |A ![1, 1, 1, 2]|) |A ![0, 2, 2, 2]| from rfl]
    · linarith [show M = max (max |A ![0, 0, 0, 1]| |A ![1, 1, 1, 2]|) |A ![0, 2, 2, 2]| from rfl]
  have hc01 := hc_bound (i := 0) (j := 1) (by decide)
  have hc02 := hc_bound (i := 0) (j := 2) (by decide)
  have hc12 := hc_bound (i := 1) (j := 2) (by decide)
  by_cases hM0 : M = 0
  · have hp0 : A ![0, 0, 0, 1] = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (A ![0, 0, 0, 1])])
    have hq0 : A ![1, 1, 1, 2] = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (A ![1, 1, 1, 2])])
    have hr0 : A ![0, 2, 2, 2] = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (A ![0, 2, 2, 2])])
    rw [hp0, hq0, hr0]
    linarith [diag_quartic_pos (lt_of_lt_of_le zero_lt_one (hdiag 0))
      (lt_of_lt_of_le zero_lt_one (hdiag 1)) (lt_of_lt_of_le zero_lt_one (hdiag 2)) hx,
      mul_nonneg (by linarith : 0 ≤ A ![0, 0, 1, 1]) (sq_nonneg (x 0 * x 1)),
      mul_nonneg (by linarith : 0 ≤ A ![0, 0, 2, 2]) (sq_nonneg (x 0 * x 2)),
      mul_nonneg (by linarith : 0 ≤ A ![1, 1, 2, 2]) (sq_nonneg (x 1 * x 2))]
  · have hM_pos : 0 < M := lt_of_le_of_ne ((abs_nonneg _).trans hpM) (Ne.symm hM0)
    have hpos := mul_pos hM_pos
      (quartic_pos_four_a (one_pow 2) (one_pow 2) (one_pow 2) (by norm_num) (abs_vec_ne_zero hx))
    have hp : -M * (|x 0| ^ 3 * |x 1|) ≤ A ![0, 0, 0, 1] * x 0 ^ 3 * x 1 := by
      have h := neg_bound_mul_abs hpM (x 0 ^ 3 * x 1); rw [abs_mul, abs_pow] at h; linarith
    have hq : -M * (|x 1| ^ 3 * |x 2|) ≤ A ![1, 1, 1, 2] * x 1 ^ 3 * x 2 := by
      have h := neg_bound_mul_abs hqM (x 1 ^ 3 * x 2); rw [abs_mul, abs_pow] at h; linarith
    have hr : -M * (|x 0| * |x 2| ^ 3) ≤ A ![0, 2, 2, 2] * x 0 * x 2 ^ 3 := by
      have h := neg_bound_mul_abs hrM (x 0 * x 2 ^ 3); rw [abs_mul, abs_pow] at h; linarith
    have hd_ge (i : Fin 3) : M ≤ A ![i, i, i, i] :=
      max_le (max_le (hdom_diag i).1 (hdom_diag i).2.1) (hdom_diag i).2.2
    rw [abs_pow_four, abs_pow_four, abs_pow_four, sq_abs, sq_abs, sq_abs] at hpos
    linarith [mul_nonneg (sub_nonneg.mpr (hd_ge 0)) (sq_nonneg (x 0 ^ 2)),
      mul_nonneg (sub_nonneg.mpr (hd_ge 1)) (sq_nonneg (x 1 ^ 2)),
      mul_nonneg (sub_nonneg.mpr (hd_ge 2)) (sq_nonneg (x 2 ^ 2)),
      mul_nonneg (by linarith : 0 ≤ 6 * A ![0, 0, 1, 1] - 4 * M) (sq_nonneg (x 0 * x 1)),
      mul_nonneg (by linarith : 0 ≤ 6 * A ![0, 0, 2, 2] - 4 * M) (sq_nonneg (x 0 * x 2)),
      mul_nonneg (by linarith : 0 ≤ 6 * A ![1, 1, 2, 2] - 4 * M) (sq_nonneg (x 1 * x 2))]

/-- Counterexample symmetric 4th-order, 3-dimensional tensor for the fourth single-tensor criterion
with diagonal entries `1`, unconstrained `![0, 2, 2, 2]` orbit equal to `10`, and `[i, i, j, j]`
orbits equal to `1`, which evaluates to `-32` at `![1, 0, -1]`. -/
def quarticCor5bUnconstrainedCounterexample : CubicTensor 4 3 ℝ :=
  mkSymmetricFourThree 1 1 1 0 0 0 0 0 10 0 0 0 1 1 1

theorem quarticCor5bUnconstrainedCounterexample_def :
    quarticCor5bUnconstrainedCounterexample =
      mkSymmetricFourThree 1 1 1 0 0 0 0 0 10 0 0 0 1 1 1 := rfl

/-- `quarticCor5bUnconstrainedCounterexample` is symmetric. -/
theorem isSymmetric_quarticCor5bUnconstrainedCounterexample :
    quarticCor5bUnconstrainedCounterexample.IsSymmetric :=
  isSymmetric_mkSymmetricFourThree 1 1 1 0 0 0 0 0 10 0 0 0 1 1 1

/-- `quarticCor5bUnconstrainedCounterexample` satisfies the literal unamended hypotheses of branch
`(b)` where `A ![0, 2, 2, 2] = 0` is omitted. -/
theorem quarticCor5bUnconstrainedCounterexample_satisfies_literal_hypotheses :
    let A := quarticCor5bUnconstrainedCounterexample
    (∀ i : Fin 3, 1 ≤ A ![i, i, i, i]) ∧
      A ![0, 1, 1, 1] = 0 ∧ A ![1, 2, 2, 2] = 0 ∧ A ![0, 0, 0, 2] = 0 ∧
      (∀ i : Fin 3, |A ![0, 0, 0, 1]| ≤ A ![i, i, i, i] ∧ |A ![1, 1, 1, 2]| ≤ A ![i, i, i, i] ∧
        |A ![0, 0, 1, 2]| ≤ A ![i, i, i, i]) ∧
      (∀ i j : Fin 3, i ≠ j → |A ![0, 0, 0, 1]| ≤ A ![i, i, j, j] ∧
        |A ![1, 1, 1, 2]| ≤ A ![i, i, j, j] ∧ |A ![0, 0, 1, 2]| ≤ A ![i, i, j, j]) ∧
      A ![0, 1, 2, 2] = 0 ∧ A ![0, 1, 1, 2] = 0 := by
  dsimp only [quarticCor5bUnconstrainedCounterexample_def]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [countModeIdx_vec4], rfl, rfl, rfl,
    fun i ↦ by fin_cases i <;> norm_num [countModeIdx_vec4], fun i j hij ↦ ?_, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [countModeIdx_vec4]

/-- At `![1, 0, -1]`, `quarticCor5bUnconstrainedCounterexample.homogForm` evaluates to `-32`. -/
theorem homogForm_quarticCor5bUnconstrainedCounterexample_eval :
    quarticCor5bUnconstrainedCounterexample.homogForm ![1, 0, -1] = -32 := by
  rw [homogForm_four_three_eq isSymmetric_quarticCor5bUnconstrainedCounterexample]
  norm_num [quarticCor5bUnconstrainedCounterexample_def, countModeIdx_vec4]

/-- `quarticCor5bUnconstrainedCounterexample` is not positive definite. -/
theorem not_isPosDef_quarticCor5bUnconstrainedCounterexample :
    ¬ quarticCor5bUnconstrainedCounterexample.IsPosDef := by
  rw [isPosDef_iff]; intro h
  have hne : (![1, 0, -1] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 0; norm_num at h1
  linarith [h ![1, 0, -1] hne, homogForm_quarticCor5bUnconstrainedCounterexample_eval]

/-- Swapped-orbit counterexample for the fourth single-tensor criterion: even with
`A ![0, 2, 2, 2] = 0` imposed, swapping the nonzero `[i, i, j, k]` orbit from `![0, 1, 2, 2]` to
`![0, 0, 1, 2] = -1` alongside `![0, 0, 0, 1] = ![1, 1, 1, 2] = -1` and unit diagonal /
`[i, i, j, j]` entries yields `-15` at `![2, 2, 1]`. -/
def quarticCor5bSwappedCounterexample : CubicTensor 4 3 ℝ :=
  mkSymmetricFourThree 1 1 1 (-1) 0 (-1) 0 0 0 (-1) 0 0 1 1 1

theorem quarticCor5bSwappedCounterexample_def :
    quarticCor5bSwappedCounterexample =
      mkSymmetricFourThree 1 1 1 (-1) 0 (-1) 0 0 0 (-1) 0 0 1 1 1 := rfl

/-- `quarticCor5bSwappedCounterexample` is symmetric. -/
theorem isSymmetric_quarticCor5bSwappedCounterexample :
    quarticCor5bSwappedCounterexample.IsSymmetric :=
  isSymmetric_mkSymmetricFourThree 1 1 1 (-1) 0 (-1) 0 0 0 (-1) 0 0 1 1 1

/-- `quarticCor5bSwappedCounterexample` satisfies `A ![0, 2, 2, 2] = 0` together with all swapped
`![0, 0, 1, 2]`/`![0, 1, 2, 2]` bounds of the printed branch `(b)`. -/
theorem quarticCor5bSwappedCounterexample_satisfies_swapped_hypotheses :
    let A := quarticCor5bSwappedCounterexample
    (∀ i : Fin 3, 1 ≤ A ![i, i, i, i]) ∧
      A ![0, 1, 1, 1] = 0 ∧ A ![1, 2, 2, 2] = 0 ∧ A ![0, 0, 0, 2] = 0 ∧ A ![0, 2, 2, 2] = 0 ∧
      (∀ i : Fin 3, |A ![0, 0, 0, 1]| ≤ A ![i, i, i, i] ∧ |A ![1, 1, 1, 2]| ≤ A ![i, i, i, i] ∧
        |A ![0, 0, 1, 2]| ≤ A ![i, i, i, i]) ∧
      (∀ i j : Fin 3, i ≠ j → |A ![0, 0, 0, 1]| ≤ A ![i, i, j, j] ∧
        |A ![1, 1, 1, 2]| ≤ A ![i, i, j, j] ∧ |A ![0, 0, 1, 2]| ≤ A ![i, i, j, j]) ∧
      A ![0, 1, 2, 2] = 0 ∧ A ![0, 1, 1, 2] = 0 := by
  dsimp only [quarticCor5bSwappedCounterexample_def]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [countModeIdx_vec4], rfl, rfl, rfl, rfl,
    fun i ↦ by fin_cases i <;> norm_num [countModeIdx_vec4], fun i j hij ↦ ?_, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [countModeIdx_vec4]

/-- At `![2, 2, 1]`, `quarticCor5bSwappedCounterexample.homogForm` evaluates to `-15`. -/
theorem homogForm_quarticCor5bSwappedCounterexample_eval :
    quarticCor5bSwappedCounterexample.homogForm ![2, 2, 1] = -15 := by
  rw [homogForm_four_three_eq isSymmetric_quarticCor5bSwappedCounterexample]
  norm_num [quarticCor5bSwappedCounterexample_def, countModeIdx_vec4]

/-- `quarticCor5bSwappedCounterexample` is not positive definite. -/
theorem not_isPosDef_quarticCor5bSwappedCounterexample :
    ¬ quarticCor5bSwappedCounterexample.IsPosDef := by
  rw [isPosDef_iff]; intro h
  have hne : (![2, 2, 1] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 0; norm_num at h1
  linarith [h ![2, 2, 1] hne, homogForm_quarticCor5bSwappedCounterexample_eval]

/-- Repaired fourth single-tensor positive definiteness criterion for a symmetric 4th-order,
3-dimensional cubic tensor `A`, combining branch `(a)` and the repaired branch `(b)` aligned with
`IsSymmetricTensor.isIntervalPosDef_of_quartic_four` (`A ![0, 2, 2, 2] = A ![0, 0, 1, 2] =
A ![0, 1, 1, 2] = 0` and diagonal/`[i, i, j, j]` dominance over `|A ![0, 1, 2, 2]|`). -/
theorem isPosDef_of_quartic_four {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric)
    (hdiag : ∀ i : Fin 3, 1 ≤ A ![i, i, i, i])
    (h0111 : A ![0, 1, 1, 1] = 0) (h1222 : A ![1, 2, 2, 2] = 0) (h0002 : A ![0, 0, 0, 2] = 0)
    (hcond :
      ((∀ i : Fin 3, |A ![0, 0, 0, 1]| ≤ A ![i, i, i, i] ∧ |A ![1, 1, 1, 2]| ≤ A ![i, i, i, i] ∧
          |A ![0, 2, 2, 2]| ≤ A ![i, i, i, i]) ∧
        (∀ i j : Fin 3, i ≠ j → (2 / 3 : ℝ) * |A ![0, 0, 0, 1]| ≤ A ![i, i, j, j] ∧
          (2 / 3 : ℝ) * |A ![1, 1, 1, 2]| ≤ A ![i, i, j, j] ∧
          (2 / 3 : ℝ) * |A ![0, 2, 2, 2]| ≤ A ![i, i, j, j]) ∧
        ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → A ![i, i, j, k] = 0) ∨
      ((∀ i : Fin 3, |A ![0, 0, 0, 1]| ≤ A ![i, i, i, i] ∧ |A ![1, 1, 1, 2]| ≤ A ![i, i, i, i] ∧
          |A ![0, 1, 2, 2]| ≤ A ![i, i, i, i]) ∧
        (∀ i j : Fin 3, i ≠ j → |A ![0, 0, 0, 1]| ≤ A ![i, i, j, j] ∧
          |A ![1, 1, 1, 2]| ≤ A ![i, i, j, j] ∧ |A ![0, 1, 2, 2]| ≤ A ![i, i, j, j]) ∧
        A ![0, 2, 2, 2] = 0 ∧ A ![0, 0, 1, 2] = 0 ∧ A ![0, 1, 1, 2] = 0)) :
    A.IsPosDef := by
  rcases hcond with ⟨hd, hc, hiijk⟩ | ⟨hdom_diag, hdom_iijj, h0222, h0012, h0112⟩
  · exact isPosDef_of_quartic_four_a hA hdiag h0111 h1222 h0002 hd hc hiijk
  · rw [isPosDef_iff]; intro x hx
    rw [homogForm_four_three_eq hA, h0111, h1222, h0002, h0222, h0012, h0112]
    let M := max (max |A ![0, 0, 0, 1]| |A ![1, 1, 1, 2]|) |A ![0, 1, 2, 2]|
    have hpM : |A ![0, 0, 0, 1]| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hqM : |A ![1, 1, 1, 2]| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hrM : |A ![0, 1, 2, 2]| ≤ M := le_max_right _ _
    have hc_bound {i j : Fin 3} (hij : i ≠ j) : M ≤ A ![i, i, j, j] :=
      max_le (max_le (hdom_iijj i j hij).1 (hdom_iijj i j hij).2.1) (hdom_iijj i j hij).2.2
    have hc01 := hc_bound (i := 0) (j := 1) (by decide)
    have hc02 := hc_bound (i := 0) (j := 2) (by decide)
    have hc12 := hc_bound (i := 1) (j := 2) (by decide)
    by_cases hM0 : M = 0
    · have hp0 : A ![0, 0, 0, 1] = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (A ![0, 0, 0, 1])])
      have hq0 : A ![1, 1, 1, 2] = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (A ![1, 1, 1, 2])])
      have hr0 : A ![0, 1, 2, 2] = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (A ![0, 1, 2, 2])])
      rw [hp0, hq0, hr0]
      linarith [diag_quartic_pos (lt_of_lt_of_le zero_lt_one (hdiag 0))
        (lt_of_lt_of_le zero_lt_one (hdiag 1)) (lt_of_lt_of_le zero_lt_one (hdiag 2)) hx,
        mul_nonneg (by linarith : 0 ≤ A ![0, 0, 1, 1]) (sq_nonneg (x 0 * x 1)),
        mul_nonneg (by linarith : 0 ≤ A ![0, 0, 2, 2]) (sq_nonneg (x 0 * x 2)),
        mul_nonneg (by linarith : 0 ≤ A ![1, 1, 2, 2]) (sq_nonneg (x 1 * x 2))]
    · have hM_pos : 0 < M := lt_of_le_of_ne ((abs_nonneg _).trans hpM) (Ne.symm hM0)
      have hpos := mul_pos hM_pos (quartic_pos_four_b (one_pow 2) (one_pow 2) (abs_vec_ne_zero hx))
      have hp : -M * (|x 0| ^ 3 * |x 1|) ≤ A ![0, 0, 0, 1] * x 0 ^ 3 * x 1 := by
        have h := neg_bound_mul_abs hpM (x 0 ^ 3 * x 1); rw [abs_mul, abs_pow] at h; linarith
      have hq : -M * (|x 1| ^ 3 * |x 2|) ≤ A ![1, 1, 1, 2] * x 1 ^ 3 * x 2 := by
        have h := neg_bound_mul_abs hqM (x 1 ^ 3 * x 2); rw [abs_mul, abs_pow] at h; linarith
      have hr : -M * (|x 0| * |x 1| * x 2 ^ 2) ≤ A ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2 := by
        have h := neg_bound_mul_abs hrM (x 0 * x 1 * x 2 ^ 2)
        rw [abs_mul, abs_mul, abs_pow, sq_abs] at h; linarith
      have hd_ge (i : Fin 3) : M ≤ A ![i, i, i, i] :=
        max_le (max_le (hdom_diag i).1 (hdom_diag i).2.1) (hdom_diag i).2.2
      rw [abs_pow_four, abs_pow_four, abs_pow_four, sq_abs, sq_abs, sq_abs] at hpos
      linarith [mul_nonneg (sub_nonneg.mpr (hd_ge 0)) (sq_nonneg (x 0 ^ 2)),
        mul_nonneg (sub_nonneg.mpr (hd_ge 1)) (sq_nonneg (x 1 ^ 2)),
        mul_nonneg (sub_nonneg.mpr (hd_ge 2)) (sq_nonneg (x 2 ^ 2)),
        mul_nonneg (sub_nonneg.mpr hc01) (sq_nonneg (x 0 * x 1)),
        mul_nonneg (sub_nonneg.mpr hc02) (sq_nonneg (x 0 * x 2)),
        mul_nonneg (sub_nonneg.mpr hc12) (sq_nonneg (x 1 * x 2))]

end Papers.arxiv_2509_11540
