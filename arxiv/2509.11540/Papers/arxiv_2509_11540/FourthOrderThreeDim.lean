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

public import Papers.arxiv_2509_11540.PositiveDefinite

/-!
# Positive Definite 4th-Order 3-Dimensional Interval Tensors

Explicit quartic polynomial expansions, four-sign-vector positive (semi-)definiteness criteria, and
analytic entrywise conditions for symmetric 4th-order, 3-dimensional interval tensors
(`IntervalTensor 4 3`), together with a non-degenerate positive definite interval witness. All
paper-specific definitions and theorems reside in `namespace Papers.arxiv_2509_11540`.

## Main declarations

* Quartic expansion, symmetric constructor, and shared quartic positivity helpers:
  `Papers.arxiv_2509_11540.homogForm_four_three_eq`, `Papers.arxiv_2509_11540.mkSymmetricFourThree`,
  `Papers.arxiv_2509_11540.isSymmetric_mkSymmetricFourThree`,
  `Papers.arxiv_2509_11540.halfSignSet_three_eq`, `Papers.arxiv_2509_11540.diag_quartic_pos`,
  `Papers.arxiv_2509_11540.cross_0012_nonneg`, `Papers.arxiv_2509_11540.cubic_1222_nonneg`,
  `Papers.arxiv_2509_11540.quartic_pos_four_a`, `Papers.arxiv_2509_11540.quartic_pos_four_b`.
* Four-sign-vector criteria and interval quartic theorems on `Fin 3`:
  `Papers.arxiv_2509_11540.isIntervalPosSemidef_four_three_iff`,
  `Papers.arxiv_2509_11540.isIntervalPosDef_four_three_iff`,
  `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosSemidef_of_quartic_one`,
  `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosSemidef_of_quartic_two`,
  `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosSemidef_of_quartic_three`,
  `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosDef_of_quartic_four`,
  `Papers.arxiv_2509_11540.witnessIntervalFourThree`,
  `Papers.arxiv_2509_11540.witnessIntervalFourThree_isIntervalPosDef`.

## Source correspondence

* `Positive-Definite-Interval_0914.tex` (`arXiv:2509.11540v1`),
  Section 5:
  - Opening four-auxiliary-tensor reduction and quartic expansion:
    `Papers.arxiv_2509_11540.homogForm_four_three_eq`,
    `Papers.arxiv_2509_11540.isIntervalPosSemidef_four_three_iff`,
    `Papers.arxiv_2509_11540.isIntervalPosDef_four_three_iff`.
  - Theorems 5.1–5.4:
    `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosSemidef_of_quartic_one`,
    `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosSemidef_of_quartic_two`,
    `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosSemidef_of_quartic_three`,
    `Papers.arxiv_2509_11540.IsSymmetricTensor.isIntervalPosDef_of_quartic_four`.
  - Non-degenerate positive definite witness: `Papers.arxiv_2509_11540.witnessIntervalFourThree`,
    `Papers.arxiv_2509_11540.witnessIntervalFourThree_isIntervalPosDef`
    (see `Papers/arxiv_2509_11540/QuarticCriteria.lean` and `README.md#formalization-notes`
    for the single-tensor Corollary 5.3 and Corollary 5.4(b) counterexamples and sharp repairs).
-/

@[expose] public section

namespace Papers.arxiv_2509_11540

open scoped Matrix
open CubicTensor

/-! ### Section 1: Symmetric 4th-order 3-dimensional quartic expansion and constructor -/

private def canonIdxFourThree (idx : Fin 4 → Fin 3) : Fin 4 → Fin 3 :=
  match countModeIdx idx 0, countModeIdx idx 1 with
  | 4, _ => ![0, 0, 0, 0] | 3, 1 => ![0, 0, 0, 1] | 3, _ => ![0, 0, 0, 2]
  | 2, 2 => ![0, 0, 1, 1] | 2, 1 => ![0, 0, 1, 2] | 2, _ => ![0, 0, 2, 2]
  | 1, 3 => ![0, 1, 1, 1] | 1, 2 => ![0, 1, 1, 2] | 1, 1 => ![0, 1, 2, 2] | 1, _ => ![0, 2, 2, 2]
  | _, 4 => ![1, 1, 1, 1] | _, 3 => ![1, 1, 1, 2] | _, 2 => ![1, 1, 2, 2] | _, 1 => ![1, 2, 2, 2]
  | _, _ => ![2, 2, 2, 2]

private def bubbleStep01 (idx : Fin 4 → Fin 3) : Equiv.Perm (Fin 4) :=
  if idx 1 < idx 0 then Equiv.swap 0 1 else 1
private def bubbleStep12 (idx : Fin 4 → Fin 3) : Equiv.Perm (Fin 4) :=
  if idx 2 < idx 1 then Equiv.swap 1 2 else 1
private def bubbleStep23 (idx : Fin 4 → Fin 3) : Equiv.Perm (Fin 4) :=
  if idx 3 < idx 2 then Equiv.swap 2 3 else 1

private def sortPermFourThree (idx : Fin 4 → Fin 3) : Equiv.Perm (Fin 4) :=
  let π₁ := bubbleStep01 idx; let idx₁ := idx ∘ π₁
  let π₂ := bubbleStep12 idx₁; let idx₂ := idx₁ ∘ π₂
  let π₃ := bubbleStep23 idx₂; let idx₃ := idx₂ ∘ π₃
  let π₄ := bubbleStep01 idx₃; let idx₄ := idx₃ ∘ π₄
  let π₅ := bubbleStep12 idx₄; let idx₅ := idx₄ ∘ π₅
  π₁ * π₂ * π₃ * π₄ * π₅ * bubbleStep01 idx₅

private lemma comp_sortPermFourThree_eq (idx : Fin 4 → Fin 3) :
    idx ∘ sortPermFourThree idx = canonIdxFourThree idx := by
  have h : ∀ a b c d : Fin 3,
      (![a, b, c, d] : Fin 4 → Fin 3) ∘ sortPermFourThree ![a, b, c, d] =
        canonIdxFourThree ![a, b, c, d] := by decide
  have hidx : idx = ![idx 0, idx 1, idx 2, idx 3] := by funext k; fin_cases k <;> rfl
  rw [hidx]; exact h (idx 0) (idx 1) (idx 2) (idx 3)

private lemma apply_eq_canonIdxFourThree {A : CubicTensor 4 3 ℝ}
    (hA : A.IsSymmetric) (idx : Fin 4 → Fin 3) :
    A idx = A (canonIdxFourThree idx) := by
  rw [← comp_sortPermFourThree_eq idx, (isSymmetric_iff A).mp hA (sortPermFourThree idx) idx]

private lemma canonIdxFourThree_ijjj_eq_jjji :
    ∀ i j : Fin 3, canonIdxFourThree ![i, j, j, j] = canonIdxFourThree ![j, j, j, i] := by
  decide

/-- For a symmetric 4th-order, 3-dimensional tensor `A`, `A ![i, j, j, j] = A ![j, j, j, i]`. -/
theorem ijjj_eq_jjji {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric)
    (i j : Fin 3) : A ![i, j, j, j] = A ![j, j, j, i] := by
  rw [apply_eq_canonIdxFourThree hA ![i, j, j, j], canonIdxFourThree_ijjj_eq_jjji i j,
    ← apply_eq_canonIdxFourThree hA ![j, j, j, i]]

/-- For a symmetric 4th-order, 3-dimensional tensor `A`, `A ![0, 1, 1, 2] = A ![1, 1, 0, 2]`. -/
theorem apply_0112_eq_1102 {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric) :
    A ![0, 1, 1, 2] = A ![1, 1, 0, 2] :=
  (apply_eq_canonIdxFourThree hA ![0, 1, 1, 2]).trans
    (apply_eq_canonIdxFourThree hA ![1, 1, 0, 2]).symm

/-- For a symmetric 4th-order, 3-dimensional tensor `A`, `A ![0, 1, 2, 2] = A ![2, 2, 0, 1]`. -/
theorem apply_0122_eq_2201 {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric) :
    A ![0, 1, 2, 2] = A ![2, 2, 0, 1] :=
  (apply_eq_canonIdxFourThree hA ![0, 1, 2, 2]).trans
    (apply_eq_canonIdxFourThree hA ![2, 2, 0, 1]).symm

private lemma sum_fin4_fin3 {R : Type*} [AddCommMonoid R] (f : (Fin 4 → Fin 3) → R) :
    (∑ idx : Fin 4 → Fin 3, f idx) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, f ![i, j, k, l] := by
  rw [← Equiv.sum_comp (Fin.consEquiv _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp (Fin.consEquiv _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Equiv.sum_comp (Fin.consEquiv _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Equiv.sum_comp (Fin.consEquiv _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_unique]
  exact congrArg f (funext fun m ↦ by fin_cases m <;> rfl)

private lemma sum_canon_slice (A : CubicTensor 4 3 ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    (∑ k : Fin 3, ∑ l : Fin 3,
      A (canonIdxFourThree ![i, j, k, l]) * (x i * x j * x k * x l)) =
    x i * x j * (
      A (canonIdxFourThree ![i, j, 0, 0]) * (x 0 * x 0) +
      A (canonIdxFourThree ![i, j, 0, 1]) * (x 0 * x 1 + x 1 * x 0) +
      A (canonIdxFourThree ![i, j, 0, 2]) * (x 0 * x 2 + x 2 * x 0) +
      A (canonIdxFourThree ![i, j, 1, 1]) * (x 1 * x 1) +
      A (canonIdxFourThree ![i, j, 1, 2]) * (x 1 * x 2 + x 2 * x 1) +
      A (canonIdxFourThree ![i, j, 2, 2]) * (x 2 * x 2)) := by
  have hc : ∀ a b c d : Fin 3,
      canonIdxFourThree ![a, b, d, c] = canonIdxFourThree ![a, b, c, d] := by decide
  simp only [Fin.sum_univ_three]; rw [hc i j 0 1, hc i j 0 2, hc i j 1 2]; ring

/-- Explicit 15-monomial expansion of the homogeneous quartic polynomial `A.homogForm x` for a
symmetric 4th-order, 3-dimensional real cubic tensor `A`. -/
theorem homogForm_four_three_eq {A : CubicTensor 4 3 ℝ} (hA : A.IsSymmetric)
    (x : Fin 3 → ℝ) :
    A.homogForm x =
      A ![0, 0, 0, 0] * x 0 ^ 4 + A ![1, 1, 1, 1] * x 1 ^ 4 + A ![2, 2, 2, 2] * x 2 ^ 4 +
      4 * (A ![0, 0, 0, 1] * x 0 ^ 3 * x 1 + A ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
           A ![1, 1, 1, 2] * x 1 ^ 3 * x 2 + A ![1, 2, 2, 2] * x 1 * x 2 ^ 3 +
           A ![0, 0, 0, 2] * x 0 ^ 3 * x 2 + A ![0, 2, 2, 2] * x 0 * x 2 ^ 3) +
      12 * (A ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 + A ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
            A ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2) +
      6 * (A ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + A ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
           A ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2) := by
  have hprod (i j k l : Fin 3) :
      (∏ m : Fin 4, x (![i, j, k, l] m)) = x i * x j * x k * x l := by
    rw [Fin.prod_univ_four]; rfl
  have hcanon : (∑ idx : Fin 4 → Fin 3, A idx * ∏ m : Fin 4, x (idx m)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        A (canonIdxFourThree ![i, j, k, l]) * (x i * x j * x k * x l) := by
    rw [sum_fin4_fin3]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [apply_eq_canonIdxFourThree hA, hprod]
  have houter (f : Fin 3 → Fin 3 → ℝ) :
      (∑ i : Fin 3, ∑ j : Fin 3, f i j) =
        f 0 0 + f 0 1 + f 0 2 + f 1 0 + f 1 1 + f 1 2 + f 2 0 + f 2 1 + f 2 2 := by
    simp only [Fin.sum_univ_three]; ring
  rw [homogForm_def, hcanon, houter]
  simp only [sum_canon_slice]
  change x 0 * x 0 * (A ![0, 0, 0, 0] * (x 0 * x 0) + A ![0, 0, 0, 1] * (x 0 * x 1 + x 1 * x 0) +
      A ![0, 0, 0, 2] * (x 0 * x 2 + x 2 * x 0) + A ![0, 0, 1, 1] * (x 1 * x 1) +
      A ![0, 0, 1, 2] * (x 1 * x 2 + x 2 * x 1) + A ![0, 0, 2, 2] * (x 2 * x 2)) +
    x 0 * x 1 * (A ![0, 0, 0, 1] * (x 0 * x 0) + A ![0, 0, 1, 1] * (x 0 * x 1 + x 1 * x 0) +
      A ![0, 0, 1, 2] * (x 0 * x 2 + x 2 * x 0) + A ![0, 1, 1, 1] * (x 1 * x 1) +
      A ![0, 1, 1, 2] * (x 1 * x 2 + x 2 * x 1) + A ![0, 1, 2, 2] * (x 2 * x 2)) +
    x 0 * x 2 * (A ![0, 0, 0, 2] * (x 0 * x 0) + A ![0, 0, 1, 2] * (x 0 * x 1 + x 1 * x 0) +
      A ![0, 0, 2, 2] * (x 0 * x 2 + x 2 * x 0) + A ![0, 1, 1, 2] * (x 1 * x 1) +
      A ![0, 1, 2, 2] * (x 1 * x 2 + x 2 * x 1) + A ![0, 2, 2, 2] * (x 2 * x 2)) +
    x 1 * x 0 * (A ![0, 0, 0, 1] * (x 0 * x 0) + A ![0, 0, 1, 1] * (x 0 * x 1 + x 1 * x 0) +
      A ![0, 0, 1, 2] * (x 0 * x 2 + x 2 * x 0) + A ![0, 1, 1, 1] * (x 1 * x 1) +
      A ![0, 1, 1, 2] * (x 1 * x 2 + x 2 * x 1) + A ![0, 1, 2, 2] * (x 2 * x 2)) +
    x 1 * x 1 * (A ![0, 0, 1, 1] * (x 0 * x 0) + A ![0, 1, 1, 1] * (x 0 * x 1 + x 1 * x 0) +
      A ![0, 1, 1, 2] * (x 0 * x 2 + x 2 * x 0) + A ![1, 1, 1, 1] * (x 1 * x 1) +
      A ![1, 1, 1, 2] * (x 1 * x 2 + x 2 * x 1) + A ![1, 1, 2, 2] * (x 2 * x 2)) +
    x 1 * x 2 * (A ![0, 0, 1, 2] * (x 0 * x 0) + A ![0, 1, 1, 2] * (x 0 * x 1 + x 1 * x 0) +
      A ![0, 1, 2, 2] * (x 0 * x 2 + x 2 * x 0) + A ![1, 1, 1, 2] * (x 1 * x 1) +
      A ![1, 1, 2, 2] * (x 1 * x 2 + x 2 * x 1) + A ![1, 2, 2, 2] * (x 2 * x 2)) +
    x 2 * x 0 * (A ![0, 0, 0, 2] * (x 0 * x 0) + A ![0, 0, 1, 2] * (x 0 * x 1 + x 1 * x 0) +
      A ![0, 0, 2, 2] * (x 0 * x 2 + x 2 * x 0) + A ![0, 1, 1, 2] * (x 1 * x 1) +
      A ![0, 1, 2, 2] * (x 1 * x 2 + x 2 * x 1) + A ![0, 2, 2, 2] * (x 2 * x 2)) +
    x 2 * x 1 * (A ![0, 0, 1, 2] * (x 0 * x 0) + A ![0, 1, 1, 2] * (x 0 * x 1 + x 1 * x 0) +
      A ![0, 1, 2, 2] * (x 0 * x 2 + x 2 * x 0) + A ![1, 1, 1, 2] * (x 1 * x 1) +
      A ![1, 1, 2, 2] * (x 1 * x 2 + x 2 * x 1) + A ![1, 2, 2, 2] * (x 2 * x 2)) +
    x 2 * x 2 * (A ![0, 0, 2, 2] * (x 0 * x 0) + A ![0, 1, 2, 2] * (x 0 * x 1 + x 1 * x 0) +
      A ![0, 2, 2, 2] * (x 0 * x 2 + x 2 * x 0) + A ![1, 1, 2, 2] * (x 1 * x 1) +
      A ![1, 2, 2, 2] * (x 1 * x 2 + x 2 * x 1) + A ![2, 2, 2, 2] * (x 2 * x 2)) = _
  ring

/-- Construct a symmetric 4th-order, 3-dimensional real cubic tensor from its 15 canonical
multi-index orbit values (`a0000`, `a1111`, `a2222`, `a0001`, `a0111`, `a1112`, `a1222`, `a0002`,
`a0222`, `a0012`, `a0112`, `a0122`, `a0011`, `a0022`, `a1122`). -/
def mkSymmetricFourThree
    (a0000 a1111 a2222 a0001 a0111 a1112 a1222 a0002 a0222 a0012 a0112 a0122
      a0011 a0022 a1122 : ℝ) :
    CubicTensor 4 3 ℝ := fun idx ↦
  match countModeIdx idx 0, countModeIdx idx 1 with
  | 4, _ => a0000 | 3, 1 => a0001 | 3, _ => a0002 | 2, 2 => a0011 | 2, 1 => a0012 | 2, _ => a0022
  | 1, 3 => a0111 | 1, 2 => a0112 | 1, 1 => a0122 | 1, _ => a0222 | _, 4 => a1111 | _, 3 => a1112
  | _, 2 => a1122 | _, 1 => a1222 | _, _ => a2222

theorem mkSymmetricFourThree_def
    (a0000 a1111 a2222 a0001 a0111 a1112 a1222 a0002 a0222 a0012 a0112 a0122
      a0011 a0022 a1122 : ℝ) :
    mkSymmetricFourThree a0000 a1111 a2222 a0001 a0111 a1112 a1222 a0002 a0222 a0012 a0112 a0122
      a0011 a0022 a1122 = fun idx ↦
      match countModeIdx idx 0, countModeIdx idx 1 with
      | 4, _ => a0000 | 3, 1 => a0001 | 3, _ => a0002 | 2, 2 => a0011 | 2, 1 => a0012
      | 2, _ => a0022 | 1, 3 => a0111 | 1, 2 => a0112 | 1, 1 => a0122 | 1, _ => a0222
      | _, 4 => a1111 | _, 3 => a1112 | _, 2 => a1122 | _, 1 => a1222 | _, _ => a2222 := rfl

@[simp, grind =] theorem mkSymmetricFourThree_apply
    (a0000 a1111 a2222 a0001 a0111 a1112 a1222 a0002 a0222 a0012 a0112 a0122
      a0011 a0022 a1122 : ℝ) (idx : Fin 4 → Fin 3) :
    mkSymmetricFourThree a0000 a1111 a2222 a0001 a0111 a1112 a1222 a0002 a0222 a0012 a0112 a0122
      a0011 a0022 a1122 idx =
      match countModeIdx idx 0, countModeIdx idx 1 with
      | 4, _ => a0000 | 3, 1 => a0001 | 3, _ => a0002 | 2, 2 => a0011 | 2, 1 => a0012
      | 2, _ => a0022 | 1, 3 => a0111 | 1, 2 => a0112 | 1, 1 => a0122 | 1, _ => a0222
      | _, 4 => a1111 | _, 3 => a1112 | _, 2 => a1122 | _, 1 => a1222 | _, _ => a2222 := rfl

/-- Every tensor constructed by `mkSymmetricFourThree` is symmetric. -/
theorem isSymmetric_mkSymmetricFourThree
    (a0000 a1111 a2222 a0001 a0111 a1112 a1222 a0002 a0222 a0012 a0112 a0122
      a0011 a0022 a1122 : ℝ) :
    (mkSymmetricFourThree a0000 a1111 a2222 a0001 a0111 a1112 a1222 a0002 a0222 a0012 a0112 a0122
      a0011 a0022 a1122).IsSymmetric := by
  rw [isSymmetric_iff]; intro π idx; simp only [mkSymmetricFourThree_apply, countModeIdx_comp_perm]

/-- Explicit enumeration of `halfSignSet 3` as the four sign vectors with first coordinate `+1`. -/
theorem halfSignSet_three_eq :
    halfSignSet 3 (by decide) = {![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]} := by
  ext z
  simp only [mem_halfSignSet_iff, mem_signSet_iff_eq_one_or_neg_one, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, hz0⟩
    have hz0' : z 0 = 1 := hz0
    rcases hz 1 with h1 | h1 <;> rcases hz 2 with h2 | h2
    · left; funext i; fin_cases i <;> simp [hz0', h1, h2]
    · right; left; funext i; fin_cases i <;> simp [hz0', h1, h2]
    · right; right; left; funext i; fin_cases i <;> simp [hz0', h1, h2]
    · right; right; right; funext i; fin_cases i <;> simp [hz0', h1, h2]
  · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨fun j ↦ ?_, rfl⟩ <;> fin_cases j <;> simp

/-! ### Shared quartic sum-of-squares and positivity helpers -/

private lemma eq_zero_of_add_three_nonneg {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := ⟨by linarith, by linarith, by linarith⟩

/-- Strict positivity of a diagonal 3-variable quartic form `d0 x₀⁴ + d1 x₁⁴ + d2 x₂⁴` at `x ≠ 0`
when `0 < d0`, `0 < d1`, and `0 < d2`. -/
theorem diag_quartic_pos {d0 d1 d2 : ℝ} (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < d0 * x 0 ^ 4 + d1 * x 1 ^ 4 + d2 * x 2 ^ 4 := by
  have hp0 : 0 ≤ d0 * (x 0 ^ 2) ^ 2 := mul_nonneg hd0.le (sq_nonneg _)
  have hp1 : 0 ≤ d1 * (x 1 ^ 2) ^ 2 := mul_nonneg hd1.le (sq_nonneg _)
  have hp2 : 0 ≤ d2 * (x 2 ^ 2) ^ 2 := mul_nonneg hd2.le (sq_nonneg _)
  by_contra hle
  have hsum : d0 * (x 0 ^ 2) ^ 2 + d1 * (x 1 ^ 2) ^ 2 + d2 * (x 2 ^ 2) ^ 2 = 0 := by linarith
  obtain ⟨h0, h1, h2⟩ := eq_zero_of_add_three_nonneg hp0 hp1 hp2 hsum
  have hzero {d a : ℝ} (hd : 0 < d) (h : d * (a ^ 2) ^ 2 = 0) : a = 0 :=
    sq_eq_zero_iff.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hd.ne'))
  exact hx (funext fun i ↦ by
    fin_cases i <;> simp [hzero hd0 h0, hzero hd1 h1, hzero hd2 h2])

/-- Sum-of-squares nonnegativity of `12 d x₀² x₁ x₂ + 6 (c01 x₀² x₁² + c02 x₀² x₂²)` when
`|d| ≤ c01` and `|d| ≤ c02`. -/
theorem cross_0012_nonneg {d c01 c02 : ℝ} (h01 : |d| ≤ c01) (h02 : |d| ≤ c02)
    (x0 x1 x2 : ℝ) :
    0 ≤ 12 * d * x0 ^ 2 * x1 * x2 + 6 * (c01 * x0 ^ 2 * x1 ^ 2 + c02 * x0 ^ 2 * x2 ^ 2) := by
  have h1 := mul_nonneg (by linarith [neg_abs_le d] : 0 ≤ |d| + d) (sq_nonneg (x0 * x1 + x0 * x2))
  have h2 := mul_nonneg (by linarith [le_abs_self d] : 0 ≤ |d| - d) (sq_nonneg (x0 * x1 - x0 * x2))
  have h3 := mul_nonneg (by linarith : 0 ≤ c01 - |d|) (sq_nonneg (x0 * x1))
  have h4 := mul_nonneg (by linarith : 0 ≤ c02 - |d|) (sq_nonneg (x0 * x2))
  linarith

/-- Sum-of-squares nonnegativity of `d2 x₂⁴ + 4 c x₁ x₂³ + 6 c12 x₁² x₂²` when `|c| ≤ d2` and
`(2 / 3) * |c| ≤ c12`. -/
theorem cubic_1222_nonneg {c d2 c12 : ℝ} (hd2 : |c| ≤ d2) (hc12 : (2 / 3 : ℝ) * |c| ≤ c12)
    (x1 x2 : ℝ) :
    0 ≤ d2 * x2 ^ 4 + 4 * c * x1 * x2 ^ 3 + 6 * c12 * x1 ^ 2 * x2 ^ 2 := by
  have h1 := mul_nonneg (by linarith [neg_abs_le c] : 0 ≤ |c| + c)
    (sq_nonneg (x2 ^ 2 + 2 * x1 * x2))
  have h2 := mul_nonneg (by linarith [le_abs_self c] : 0 ≤ |c| - c)
    (sq_nonneg (x2 ^ 2 - 2 * x1 * x2))
  have h3 := mul_nonneg (by linarith : 0 ≤ d2 - |c|) (sq_nonneg (x2 ^ 2))
  have h4 := mul_nonneg (by linarith : 0 ≤ 6 * c12 - 4 * |c|) (sq_nonneg (x1 * x2))
  linarith

private lemma abs_neg_eq_one_of_sq {s : ℝ} (hs : s ^ 2 = 1) : |-s| = 1 := by
  rw [abs_neg]; rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num

private lemma quartic_sos_one {s : ℝ} (hs : s ^ 2 = 1)
    {c01 c02 c12 : ℝ} (hc01 : 1 ≤ c01) (hc02 : 1 ≤ c02) (hc12 : 0 ≤ c12) (x0 x1 x2 : ℝ) :
    0 ≤ -12 * s * x0 ^ 2 * x1 * x2 +
      6 * (c01 * x0 ^ 2 * x1 ^ 2 + c02 * x0 ^ 2 * x2 ^ 2 + c12 * x1 ^ 2 * x2 ^ 2) := by
  have h1 := cross_0012_nonneg (d := -s) (c01 := c01) (c02 := c02)
    (by rw [abs_neg_eq_one_of_sq hs]; exact hc01)
    (by rw [abs_neg_eq_one_of_sq hs]; exact hc02) x0 x1 x2
  linarith [mul_nonneg hc12 (sq_nonneg (x1 * x2))]

private lemma quartic_sos_two_a {s : ℝ} (hs : s ^ 2 = 1)
    {c01 c02 c12 : ℝ} (hc01 : 0 ≤ c01) (hc02 : 0 ≤ c02) (hc12 : (2 / 3 : ℝ) ≤ c12) (x0 x1 x2 : ℝ) :
    0 ≤ x2 ^ 4 - 4 * s * x1 * x2 ^ 3 +
      6 * (c01 * x0 ^ 2 * x1 ^ 2 + c02 * x0 ^ 2 * x2 ^ 2 + c12 * x1 ^ 2 * x2 ^ 2) := by
  have h1 := cubic_1222_nonneg (c := -s) (d2 := 1) (c12 := c12)
    (by rw [abs_neg_eq_one_of_sq hs]) (by rw [abs_neg_eq_one_of_sq hs]; linarith) x1 x2
  linarith [mul_nonneg hc01 (sq_nonneg (x0 * x1)), mul_nonneg hc02 (sq_nonneg (x0 * x2))]

private lemma quartic_sos_two_b {s : ℝ} (hs : s ^ 2 = 1)
    {c01 c02 c12 : ℝ} (hc01 : 1 ≤ c01) (hc02 : 1 ≤ c02) (hc12 : (2 / 3 : ℝ) ≤ c12) (x0 x1 x2 : ℝ) :
    0 ≤ x2 ^ 4 - 4 * s * x1 * x2 ^ 3 - 12 * s * x0 ^ 2 * x1 * x2 +
      6 * (c01 * x0 ^ 2 * x1 ^ 2 + c02 * x0 ^ 2 * x2 ^ 2 + c12 * x1 ^ 2 * x2 ^ 2) := by
  linarith [quartic_sos_two_a hs (le_refl 0) (le_refl 0) hc12 x0 x1 x2,
    quartic_sos_one hs hc01 hc02 (le_refl 0) x0 x1 x2]

private lemma quartic_sos_three_a {s : ℝ} (hs : s ^ 2 = 1)
    {c01 c02 c12 : ℝ} (hc01 : 1 ≤ c01) (hc02 : 1 ≤ c02) (hc12 : 1 ≤ c12) (x0 x1 x2 : ℝ) :
    0 ≤ x1 ^ 4 + x2 ^ 4 - 4 * s * (x1 ^ 3 * x2 + x1 * x2 ^ 3) - 12 * s * x0 ^ 2 * x1 * x2 +
      6 * (c01 * x0 ^ 2 * x1 ^ 2 + c02 * x0 ^ 2 * x2 ^ 2 + c12 * x1 ^ 2 * x2 ^ 2) := by
  have hid : (x1 ^ 2 - 2 * s * x1 * x2 + x2 ^ 2) ^ 2 + 4 * (1 - s ^ 2) * (x1 * x2) ^ 2 =
      x1 ^ 4 + x2 ^ 4 - 4 * s * (x1 ^ 3 * x2 + x1 * x2 ^ 3) + 6 * x1 ^ 2 * x2 ^ 2 := by ring
  have h1 := sq_nonneg (x1 ^ 2 - 2 * s * x1 * x2 + x2 ^ 2)
  rw [hs] at hid
  linarith [quartic_sos_one hs hc01 hc02 (by linarith : 0 ≤ c12 - 1) x0 x1 x2]

private lemma quartic_sos_three_b {s₁ s₂ : ℝ} (hs1 : s₁ ^ 2 = 1) (hs2 : s₂ ^ 2 = 1)
    {c01 c02 c12 : ℝ} (hc01 : (2 / 3 : ℝ) ≤ c01) (hc02 : 1 ≤ c02) (hc12 : 1 ≤ c12)
    (x0 x1 x2 : ℝ) :
    0 ≤ x1 ^ 4 + x2 ^ 4 - 4 * s₁ * x1 * x2 ^ 3 - 12 * s₂ * x0 * x1 ^ 2 * x2 +
      6 * (c01 * x0 ^ 2 * x1 ^ 2 + c02 * x0 ^ 2 * x2 ^ 2 + c12 * x1 ^ 2 * x2 ^ 2) := by
  have hid : x1 ^ 4 + x2 ^ 4 - 4 * s₁ * x1 * x2 ^ 3 - 12 * s₂ * x0 * x1 ^ 2 * x2 +
      6 * (c01 * x0 ^ 2 * x1 ^ 2 + c02 * x0 ^ 2 * x2 ^ 2 + c12 * x1 ^ 2 * x2 ^ 2) =
      (x1 ^ 2 - 2 * s₂ * x0 * x2) ^ 2 +
        (x2 ^ 2 - 2 * s₁ * x1 * x2 + 2 * s₁ * s₂ * x0 * x1) ^ 2 +
        2 * (x0 * x2 - s₁ * s₂ * x1 * x2) ^ 2 + 4 * (1 - s₂ ^ 2) * x0 ^ 2 * x2 ^ 2 +
        (1 - s₁ ^ 2) * (4 * x1 ^ 2 * x2 ^ 2 - 8 * s₂ * x0 * x1 ^ 2 * x2) +
        (1 - s₁ ^ 2 * s₂ ^ 2) * (4 * x0 ^ 2 * x1 ^ 2 + 2 * x1 ^ 2 * x2 ^ 2) +
        6 * ((c01 - 2 / 3) * (x0 * x1) ^ 2) + 6 * ((c02 - 1) * (x0 * x2) ^ 2) +
        6 * ((c12 - 1) * (x1 * x2) ^ 2) := by ring
  rw [hid, hs1, hs2]; norm_num
  linarith [sq_nonneg (x1 ^ 2 - 2 * s₂ * x0 * x2),
    sq_nonneg (x2 ^ 2 - 2 * s₁ * x1 * x2 + 2 * s₁ * s₂ * x0 * x1),
    sq_nonneg (x0 * x2 - s₁ * s₂ * x1 * x2),
    mul_nonneg (by linarith : 0 ≤ c01 - 2 / 3) (sq_nonneg (x0 * x1)),
    mul_nonneg (by linarith : 0 ≤ c02 - 1) (sq_nonneg (x0 * x2)),
    mul_nonneg (by linarith : 0 ≤ c12 - 1) (sq_nonneg (x1 * x2))]

/-- Strict positivity of the cyclic 3-variable quartic sum-of-squares form for branch `(a)` of
Theorem 5.4 and Corollary 5.4 when `s₁² = s₂² = s₃² = 1`, `s₁ s₂ s₃ = 1`, and `x ≠ 0`. -/
theorem quartic_pos_four_a {s₁ s₂ s₃ : ℝ}
    (hs1 : s₁ ^ 2 = 1) (hs2 : s₂ ^ 2 = 1) (hs3 : s₃ ^ 2 = 1) (hs123 : s₁ * s₂ * s₃ = 1)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 -
      4 * (s₁ * x 0 ^ 3 * x 1 + s₂ * x 1 ^ 3 * x 2 + s₃ * x 0 * x 2 ^ 3) +
      4 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) := by
  have hid : x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 -
      4 * (s₁ * x 0 ^ 3 * x 1 + s₂ * x 1 ^ 3 * x 2 + s₃ * x 0 * x 2 ^ 3) +
      4 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) =
      (x 0 ^ 2 - 2 * s₁ * x 0 * x 1) ^ 2 + (x 1 ^ 2 - 2 * s₂ * x 1 * x 2) ^ 2 +
        (x 2 ^ 2 - 2 * s₃ * x 0 * x 2) ^ 2 + 4 * (1 - s₁ ^ 2) * x 0 ^ 2 * x 1 ^ 2 +
        4 * (1 - s₂ ^ 2) * x 1 ^ 2 * x 2 ^ 2 + 4 * (1 - s₃ ^ 2) * x 0 ^ 2 * x 2 ^ 2 := by ring
  rw [hid, hs1, hs2, hs3]
  have ha := sq_nonneg (x 0 ^ 2 - 2 * s₁ * x 0 * x 1)
  have hb := sq_nonneg (x 1 ^ 2 - 2 * s₂ * x 1 * x 2)
  have hc := sq_nonneg (x 2 ^ 2 - 2 * s₃ * x 0 * x 2)
  by_contra hle
  obtain ⟨ha0, hb0, hc0⟩ := eq_zero_of_add_three_nonneg ha hb hc (by linarith)
  have hq0 : x 0 * (x 0 - 2 * s₁ * x 1) = 0 := by linear_combination sq_eq_zero_iff.mp ha0
  have hq1 : x 1 * (x 1 - 2 * s₂ * x 2) = 0 := by linear_combination sq_eq_zero_iff.mp hb0
  have hq2 : x 2 * (x 2 - 2 * s₃ * x 0) = 0 := by linear_combination sq_eq_zero_iff.mp hc0
  have hx0 : x 0 = 0 := by
    rcases mul_eq_zero.mp hq0 with hx0 | h01
    · exact hx0
    · have hx1_eq : x 0 = 2 * s₁ * x 1 := sub_eq_zero.mp h01
      rcases mul_eq_zero.mp hq1 with hx1 | h12
      · rw [hx1] at hx1_eq; linarith
      · have hx2_eq : x 1 = 2 * s₂ * x 2 := sub_eq_zero.mp h12
        rcases mul_eq_zero.mp hq2 with hx2 | h20
        · rw [hx2] at hx2_eq; rw [hx2_eq] at hx1_eq; linarith
        · have hx0_eq : x 2 = 2 * s₃ * x 0 := sub_eq_zero.mp h20
          have h8 : x 0 = 8 * (s₁ * s₂ * s₃) * x 0 := by
            calc x 0 = 2 * s₁ * x 1 := hx1_eq
              _ = 2 * s₁ * (2 * s₂ * (2 * s₃ * x 0)) := by rw [hx2_eq, hx0_eq]
              _ = 8 * (s₁ * s₂ * s₃) * x 0 := by ring
          rw [hs123] at h8; linarith
  have hx2 : x 2 = 0 := by rw [hx0] at hq2; rcases mul_eq_zero.mp hq2 with h | h <;> linarith
  have hx1 : x 1 = 0 := by rw [hx2] at hq1; rcases mul_eq_zero.mp hq1 with h | h <;> linarith
  exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2])

/-- Strict positivity of the 3-variable quartic sum-of-squares form for branch `(b)` of
Theorem 5.4 and Corollary 5.4 when `s₁² = s₂² = 1` and `x ≠ 0`. -/
theorem quartic_pos_four_b {s₁ s₂ : ℝ}
    (hs1 : s₁ ^ 2 = 1) (hs2 : s₂ ^ 2 = 1) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 - 4 * (s₁ * x 0 ^ 3 * x 1 + s₂ * x 1 ^ 3 * x 2) -
      12 * s₁ * x 0 * x 1 * x 2 ^ 2 +
      6 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) := by
  have hid : x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 - 4 * (s₁ * x 0 ^ 3 * x 1 + s₂ * x 1 ^ 3 * x 2) -
      12 * s₁ * x 0 * x 1 * x 2 ^ 2 +
      6 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) =
      (x 0 ^ 2 - 2 * s₁ * x 0 * x 1 + x 2 ^ 2) ^ 2 +
        (x 1 ^ 2 - 2 * s₂ * x 1 * x 2 + 2 * s₁ * s₂ * x 0 * x 2) ^ 2 +
        2 * (x 1 * x 2 - s₁ * s₂ * x 0 * x 1) ^ 2 + 4 * (1 - s₁ ^ 2) * x 0 ^ 2 * x 1 ^ 2 +
        (1 - s₁ ^ 2 * s₂ ^ 2) * (2 * x 0 ^ 2 * x 1 ^ 2 + 4 * x 0 ^ 2 * x 2 ^ 2) +
        4 * (1 - s₂ ^ 2) * x 1 ^ 2 * x 2 ^ 2 + 8 * s₁ * (s₂ ^ 2 - 1) * x 0 * x 1 * x 2 ^ 2 := by
    ring
  rw [hid, hs1, hs2]
  have ha := sq_nonneg (x 0 ^ 2 - 2 * s₁ * x 0 * x 1 + x 2 ^ 2)
  have hb := sq_nonneg (x 1 ^ 2 - 2 * s₂ * x 1 * x 2 + 2 * s₁ * s₂ * x 0 * x 2)
  have hc : 0 ≤ 2 * (x 1 * x 2 - s₁ * s₂ * x 0 * x 1) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  by_contra hle
  obtain ⟨ha0, hb0, hc0⟩ := eq_zero_of_add_three_nonneg ha hb hc (by linarith)
  have hq1 : x 0 ^ 2 - 2 * s₁ * x 0 * x 1 + x 2 ^ 2 = 0 := sq_eq_zero_iff.mp ha0
  have hq2 : x 1 ^ 2 - 2 * s₂ * x 1 * x 2 + 2 * s₁ * s₂ * x 0 * x 2 = 0 := sq_eq_zero_iff.mp hb0
  have hq3 : x 1 * (x 2 - s₁ * s₂ * x 0) = 0 := by
    have hsq : (x 1 * x 2 - s₁ * s₂ * x 0 * x 1) ^ 2 = 0 := by linarith
    linear_combination sq_eq_zero_iff.mp hsq
  by_cases hx1 : x 1 = 0
  · rw [hx1] at hq1
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 2)])
    have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 2)])
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2])
  · have hx2_eq : x 2 = s₁ * s₂ * x 0 := sub_eq_zero.mp ((mul_eq_zero.mp hq3).resolve_left hx1)
    rw [hx2_eq] at hq2
    have hsub : (x 1 - s₁ * x 0) ^ 2 + s₁ ^ 2 * (2 * s₂ ^ 2 - 1) * x 0 ^ 2 =
        (x 1 ^ 2 - 2 * s₂ * x 1 * (s₁ * s₂ * x 0) + 2 * s₁ * s₂ * x 0 * (s₁ * s₂ * x 0)) +
          2 * s₁ * (s₂ ^ 2 - 1) * x 0 * x 1 := by ring
    rw [hq2, hs1, hs2] at hsub
    have hx0 : x 0 = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 1 - s₁ * x 0), sq_nonneg (x 0)])
    have hx1' : x 1 = 0 := by
      rw [hx0] at hsub
      linarith [sq_eq_zero_iff.mp (by linarith : (x 1 - s₁ * 0) ^ 2 = 0)]
    exact hx1 hx1'

/-! ### Section 2: Four-sign-vector criteria and interval quartic theorems on `Fin 3` -/

private lemma neg_sign_four_eq :
    (-![(1 : ℝ), -1, -1] : Fin 3 → ℝ) = ![-1, 1, 1] := by funext i; fin_cases i <;> simp

/-- Four-tensor positive semidefiniteness criterion for 4th-order, 3-dimensional interval tensors:
`I` is positive semidefinite iff `auxTensor I z` is positive semidefinite for each of the four sign
vectors `![1, 1, 1]`, `![1, 1, -1]`, `![1, -1, 1]`, and `![-1, 1, 1]`. -/
theorem isIntervalPosSemidef_four_three_iff (I : IntervalTensor 4 3) :
    IsIntervalPosSemidef I ↔
      ∀ z ∈ ({![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![-1, 1, 1]} : Set (Fin 3 → ℝ)),
        (auxTensor I z).IsPosSemidef := by
  rw [isIntervalPosSemidef_iff_forall_halfSignSet (by decide) (by decide) (by decide) I,
    halfSignSet_three_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rw [show auxTensor I ![-1, 1, 1] = auxTensor I ![1, -1, -1] by
    rw [← neg_sign_four_eq, auxTensor_neg_sign_of_even (by decide) I]]

/-- Four-tensor positive definiteness criterion for 4th-order, 3-dimensional interval tensors:
`I` is positive definite iff `auxTensor I z` is positive definite for each of the four sign vectors
`![1, 1, 1]`, `![1, 1, -1]`, `![1, -1, 1]`, and `![-1, 1, 1]`. -/
theorem isIntervalPosDef_four_three_iff (I : IntervalTensor 4 3) :
    IsIntervalPosDef I ↔
      ∀ z ∈ ({![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![-1, 1, 1]} : Set (Fin 3 → ℝ)),
        (auxTensor I z).IsPosDef := by
  rw [isIntervalPosDef_iff_forall_halfSignSet (by decide) (by decide) (by decide) I,
    halfSignSet_three_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rw [show auxTensor I ![-1, 1, 1] = auxTensor I ![1, -1, -1] by
    rw [← neg_sign_four_eq, auxTensor_neg_sign_of_even (by decide) I]]

private lemma prod_four_vec {R : Type*} [CommMonoid R] (z : Fin 3 → R) (i j k l : Fin 3) :
    (∏ m : Fin 4, z (![i, j, k, l] m)) = z i * z j * z k * z l := by rw [Fin.prod_univ_four]; rfl

private lemma auxTensor_iiii_eq_fst (I : IntervalTensor 4 3) {z : Fin 3 → ℝ}
    (hz : z ∈ signSet 3) (i : Fin 3) : auxTensor I z ![i, i, i, i] = I.fst ![i, i, i, i] :=
  auxTensor_apply_eq_fst_of_prod_eq_one I <| by
    rw [prod_four_vec]; linear_combination (z i * z i + 1) * mul_self_of_mem_signSet hz i

private lemma auxTensor_iijj_eq_fst (I : IntervalTensor 4 3) {z : Fin 3 → ℝ}
    (hz : z ∈ signSet 3) (i j : Fin 3) : auxTensor I z ![i, i, j, j] = I.fst ![i, i, j, j] :=
  auxTensor_apply_eq_fst_of_prod_eq_one I <| by
    rw [prod_four_vec]
    linear_combination (z j * z j) * mul_self_of_mem_signSet hz i + mul_self_of_mem_signSet hz j

private lemma auxTensor_eq_zero_of_endpoints_zero (I : IntervalTensor 4 3) (z : Fin 3 → ℝ)
    {idx : Fin 4 → Fin 3} (hf : I.fst idx = 0) (hs : I.snd idx = 0) : auxTensor I z idx = 0 := by
  rw [auxTensor_apply, center_apply, radius_apply, hf, hs]; ring

private lemma auxTensor_eq_neg_prod_of_pm_one (I : IntervalTensor 4 3) (z : Fin 3 → ℝ)
    {idx : Fin 4 → Fin 3} (hf : I.fst idx = -1) (hs : I.snd idx = 1) :
    auxTensor I z idx = -∏ k : Fin 4, z (idx k) := by
  rw [auxTensor_apply, center_apply, radius_apply, hf, hs]; ring

private lemma prod_iiij_eq {z : Fin 3 → ℝ} (hz : z ∈ signSet 3) (i j : Fin 3) :
    (∏ k : Fin 4, z (![i, i, i, j] k)) = z i * z j := by
  rw [prod_four_vec]; linear_combination (z i * z j) * mul_self_of_mem_signSet hz i
private lemma prod_ijjj_eq {z : Fin 3 → ℝ} (hz : z ∈ signSet 3) (i j : Fin 3) :
    (∏ k : Fin 4, z (![i, j, j, j] k)) = z i * z j := by
  rw [prod_four_vec]; linear_combination (z i * z j) * mul_self_of_mem_signSet hz j
private lemma prod_iijk_eq {z : Fin 3 → ℝ} (hz : z ∈ signSet 3) (i j k : Fin 3) :
    (∏ m : Fin 4, z (![i, i, j, k] m)) = z j * z k := by
  rw [prod_four_vec]; linear_combination (z j * z k) * mul_self_of_mem_signSet hz i
private lemma prod_ijjk_eq {z : Fin 3 → ℝ} (hz : z ∈ signSet 3) (i j k : Fin 3) :
    (∏ m : Fin 4, z (![i, j, j, k] m)) = z i * z k := by
  rw [prod_four_vec]; linear_combination (z i * z k) * mul_self_of_mem_signSet hz j
private lemma prod_ijkk_eq {z : Fin 3 → ℝ} (hz : z ∈ signSet 3) (i j k : Fin 3) :
    (∏ m : Fin 4, z (![i, j, k, k] m)) = z i * z j := by
  rw [prod_four_vec]; linear_combination (z i * z j) * mul_self_of_mem_signSet hz k
private lemma sign_mul_sq_eq_one {z : Fin 3 → ℝ} (hz : z ∈ signSet 3) (i j : Fin 3) :
    (z i * z j) ^ 2 = 1 := by
  linear_combination (z j * z j) * mul_self_of_mem_signSet hz i + mul_self_of_mem_signSet hz j

private lemma IsSymmetricTensor.ijjj_zero_of_iiij_zero {I : IntervalTensor 4 3}
    (hI : IsSymmetricTensor I) {i j : Fin 3}
    (h : I.fst ![j, j, j, i] = 0 ∧ I.snd ![j, j, j, i] = 0) :
    I.fst ![i, j, j, j] = 0 ∧ I.snd ![i, j, j, j] = 0 :=
  ⟨(ijjj_eq_jjji hI.isSymmetric_fst i j).trans h.1, (ijjj_eq_jjji hI.isSymmetric_snd i j).trans h.2⟩
private lemma IsSymmetricTensor.iijk_0112_zero {I : IntervalTensor 4 3} (hI : IsSymmetricTensor I)
    (h1102 : I.fst ![1, 1, 0, 2] = 0 ∧ I.snd ![1, 1, 0, 2] = 0) :
    I.fst ![0, 1, 1, 2] = 0 ∧ I.snd ![0, 1, 1, 2] = 0 :=
  ⟨(apply_0112_eq_1102 hI.isSymmetric_fst).trans h1102.1,
    (apply_0112_eq_1102 hI.isSymmetric_snd).trans h1102.2⟩
private lemma IsSymmetricTensor.iijk_0122_zero {I : IntervalTensor 4 3} (hI : IsSymmetricTensor I)
    (h2201 : I.fst ![2, 2, 0, 1] = 0 ∧ I.snd ![2, 2, 0, 1] = 0) :
    I.fst ![0, 1, 2, 2] = 0 ∧ I.snd ![0, 1, 2, 2] = 0 :=
  ⟨(apply_0122_eq_2201 hI.isSymmetric_fst).trans h2201.1,
    (apply_0122_eq_2201 hI.isSymmetric_snd).trans h2201.2⟩

/-- First sufficient condition for positive semidefiniteness of a symmetric 4th-order,
3-dimensional interval tensor `I`: when the lower diagonal entries vanish, all `[i, i, i, j]`
(`i ≠ j`), `[0, 1, 1, 2]`, and `[0, 1, 2, 2]` intervals are `[0, 0]`, the `[0, 0, 1, 2]` interval
is `[-1, 1]`, `1 ≤ I.fst ![0, 0, 1, 1]`, `1 ≤ I.fst ![0, 0, 2, 2]`, and
`0 ≤ I.fst ![1, 1, 2, 2]`, `I` is positive semidefinite. -/
theorem IsSymmetricTensor.isIntervalPosSemidef_of_quartic_one {I : IntervalTensor 4 3}
    (hI : IsSymmetricTensor I)
    (hd0 : I.fst ![0, 0, 0, 0] = 0) (hd1 : I.fst ![1, 1, 1, 1] = 0) (hd2 : I.fst ![2, 2, 2, 2] = 0)
    (hiiij : ∀ i j : Fin 3, i ≠ j → I.fst ![i, i, i, j] = 0 ∧ I.snd ![i, i, i, j] = 0)
    (hf0012 : I.fst ![0, 0, 1, 2] = -1) (hs0012 : I.snd ![0, 0, 1, 2] = 1)
    (hf0112 : I.fst ![0, 1, 1, 2] = 0) (hs0112 : I.snd ![0, 1, 1, 2] = 0)
    (hf0122 : I.fst ![0, 1, 2, 2] = 0) (hs0122 : I.snd ![0, 1, 2, 2] = 0)
    (h0011 : 1 ≤ I.fst ![0, 0, 1, 1]) (h0022 : 1 ≤ I.fst ![0, 0, 2, 2])
    (h1122 : 0 ≤ I.fst ![1, 1, 2, 2]) : IsIntervalPosSemidef I := by
  rw [isIntervalPosSemidef_iff_forall_auxTensor (by decide) (by decide) (by decide)]
  intro z hz; rw [isPosSemidef_iff_forall_homogForm_nonneg (by decide)]; intro x
  have h0111 := hI.ijjj_zero_of_iiij_zero (hiiij 1 0 (by decide))
  have h1222 := hI.ijjj_zero_of_iiij_zero (hiiij 2 1 (by decide))
  have h0222 := hI.ijjj_zero_of_iiij_zero (hiiij 2 0 (by decide))
  rw [homogForm_four_three_eq (hI.isSymmetric_auxTensor z),
    auxTensor_iiii_eq_fst I hz 0, auxTensor_iiii_eq_fst I hz 1, auxTensor_iiii_eq_fst I hz 2,
    hd0, hd1, hd2,
    auxTensor_eq_zero_of_endpoints_zero I z (hiiij 0 1 (by decide)).1 (hiiij 0 1 (by decide)).2,
    auxTensor_eq_zero_of_endpoints_zero I z h0111.1 h0111.2,
    auxTensor_eq_zero_of_endpoints_zero I z (hiiij 1 2 (by decide)).1 (hiiij 1 2 (by decide)).2,
    auxTensor_eq_zero_of_endpoints_zero I z h1222.1 h1222.2,
    auxTensor_eq_zero_of_endpoints_zero I z (hiiij 0 2 (by decide)).1 (hiiij 0 2 (by decide)).2,
    auxTensor_eq_zero_of_endpoints_zero I z h0222.1 h0222.2,
    auxTensor_eq_neg_prod_of_pm_one I z hf0012 hs0012, prod_iijk_eq hz 0 1 2,
    auxTensor_eq_zero_of_endpoints_zero I z hf0112 hs0112,
    auxTensor_eq_zero_of_endpoints_zero I z hf0122 hs0122,
    auxTensor_iijj_eq_fst I hz 0 1, auxTensor_iijj_eq_fst I hz 0 2, auxTensor_iijj_eq_fst I hz 1 2]
  linarith [quartic_sos_one (sign_mul_sq_eq_one hz 1 2) h0011 h0022 h1122 (x 0) (x 1) (x 2)]

/-- Second sufficient condition for positive semidefiniteness of a symmetric 4th-order,
3-dimensional interval tensor `I`: under `I.fst ![0, 0, 0, 0] = 0`, `I.fst ![1, 1, 1, 1] = 0`,
`I.fst ![2, 2, 2, 2] = 1`, `[1, 2, 2, 2]` equal to `[-1, 1]`, the remaining `[i, i, i, j]`
intervals equal to `[0, 0]`, and either branch `(a)` or branch `(b)` on the `[i, i, j, k]` and
`[i, i, j, j]` entries, `I` is positive semidefinite. -/
theorem IsSymmetricTensor.isIntervalPosSemidef_of_quartic_two {I : IntervalTensor 4 3}
    (hI : IsSymmetricTensor I)
    (hd0 : I.fst ![0, 0, 0, 0] = 0) (hd1 : I.fst ![1, 1, 1, 1] = 0) (hd2 : I.fst ![2, 2, 2, 2] = 1)
    (hf0001 : I.fst ![0, 0, 0, 1] = 0) (hs0001 : I.snd ![0, 0, 0, 1] = 0)
    (hf0002 : I.fst ![0, 0, 0, 2] = 0) (hs0002 : I.snd ![0, 0, 0, 2] = 0)
    (hf0111 : I.fst ![0, 1, 1, 1] = 0) (hs0111 : I.snd ![0, 1, 1, 1] = 0)
    (hf1112 : I.fst ![1, 1, 1, 2] = 0) (hs1112 : I.snd ![1, 1, 1, 2] = 0)
    (hf0222 : I.fst ![0, 2, 2, 2] = 0) (hs0222 : I.snd ![0, 2, 2, 2] = 0)
    (hf1222 : I.fst ![1, 2, 2, 2] = -1) (hs1222 : I.snd ![1, 2, 2, 2] = 1)
    (hcond :
      ((∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
          I.fst ![i, i, j, k] = 0 ∧ I.snd ![i, i, j, k] = 0) ∧
        0 ≤ I.fst ![0, 0, 1, 1] ∧ 0 ≤ I.fst ![0, 0, 2, 2] ∧ (2 / 3 : ℝ) ≤ I.fst ![1, 1, 2, 2]) ∨
      (I.fst ![0, 0, 1, 2] = -1 ∧ I.snd ![0, 0, 1, 2] = 1 ∧
        I.fst ![0, 1, 1, 2] = 0 ∧ I.snd ![0, 1, 1, 2] = 0 ∧
        I.fst ![0, 1, 2, 2] = 0 ∧ I.snd ![0, 1, 2, 2] = 0 ∧
        1 ≤ I.fst ![0, 0, 1, 1] ∧ 1 ≤ I.fst ![0, 0, 2, 2] ∧
        (2 / 3 : ℝ) ≤ I.fst ![1, 1, 2, 2])) : IsIntervalPosSemidef I := by
  rw [isIntervalPosSemidef_iff_forall_auxTensor (by decide) (by decide) (by decide)]
  intro z hz; rw [isPosSemidef_iff_forall_homogForm_nonneg (by decide)]; intro x
  rw [homogForm_four_three_eq (hI.isSymmetric_auxTensor z)]
  rw [auxTensor_iiii_eq_fst I hz 0, auxTensor_iiii_eq_fst I hz 1, auxTensor_iiii_eq_fst I hz 2,
    hd0, hd1, hd2, auxTensor_eq_zero_of_endpoints_zero I z hf0001 hs0001,
    auxTensor_eq_zero_of_endpoints_zero I z hf0111 hs0111,
    auxTensor_eq_zero_of_endpoints_zero I z hf1112 hs1112,
    auxTensor_eq_neg_prod_of_pm_one I z hf1222 hs1222, prod_ijjj_eq hz 1 2,
    auxTensor_eq_zero_of_endpoints_zero I z hf0002 hs0002,
    auxTensor_eq_zero_of_endpoints_zero I z hf0222 hs0222,
    auxTensor_iijj_eq_fst I hz 0 1, auxTensor_iijj_eq_fst I hz 0 2, auxTensor_iijj_eq_fst I hz 1 2]
  rcases hcond with ⟨hiijk, h0011, h0022, h1122⟩ |
    ⟨hf0012, hs0012, hf0112, hs0112, hf0122, hs0122, h0011, h0022, h1122⟩
  · have h0012 := hiijk 0 1 2 (by decide) (by decide) (by decide)
    have h0112 := hI.iijk_0112_zero (hiijk 1 0 2 (by decide) (by decide) (by decide))
    have h0122 := hI.iijk_0122_zero (hiijk 2 0 1 (by decide) (by decide) (by decide))
    rw [auxTensor_eq_zero_of_endpoints_zero I z h0012.1 h0012.2,
      auxTensor_eq_zero_of_endpoints_zero I z h0112.1 h0112.2,
      auxTensor_eq_zero_of_endpoints_zero I z h0122.1 h0122.2]
    linarith [quartic_sos_two_a (sign_mul_sq_eq_one hz 1 2) h0011 h0022 h1122 (x 0) (x 1) (x 2)]
  · rw [auxTensor_eq_neg_prod_of_pm_one I z hf0012 hs0012, prod_iijk_eq hz 0 1 2,
      auxTensor_eq_zero_of_endpoints_zero I z hf0112 hs0112,
      auxTensor_eq_zero_of_endpoints_zero I z hf0122 hs0122]
    linarith [quartic_sos_two_b (sign_mul_sq_eq_one hz 1 2) h0011 h0022 h1122 (x 0) (x 1) (x 2)]

/-- Third sufficient condition for positive semidefiniteness of a symmetric 4th-order,
3-dimensional interval tensor `I`: under `I.fst ![0, 0, 0, 0] = 0`, `I.fst ![1, 1, 1, 1] = 1`,
`I.fst ![2, 2, 2, 2] = 1`, `[0, 0, 0, 1]` and `[0, 0, 0, 2]` equal to `[0, 0]`, and either branch
`(a)` or branch `(b)` on the remaining entries, `I` is positive semidefinite. -/
theorem IsSymmetricTensor.isIntervalPosSemidef_of_quartic_three {I : IntervalTensor 4 3}
    (hI : IsSymmetricTensor I)
    (hd0 : I.fst ![0, 0, 0, 0] = 0) (hd1 : I.fst ![1, 1, 1, 1] = 1) (hd2 : I.fst ![2, 2, 2, 2] = 1)
    (hf0001 : I.fst ![0, 0, 0, 1] = 0) (hs0001 : I.snd ![0, 0, 0, 1] = 0)
    (hf0002 : I.fst ![0, 0, 0, 2] = 0) (hs0002 : I.snd ![0, 0, 0, 2] = 0)
    (hcond :
      (I.fst ![1, 1, 1, 2] = -1 ∧ I.snd ![1, 1, 1, 2] = 1 ∧ I.fst ![1, 2, 2, 2] = -1 ∧
        I.snd ![1, 2, 2, 2] = 1 ∧ I.fst ![0, 0, 1, 2] = -1 ∧ I.snd ![0, 0, 1, 2] = 1 ∧
        I.fst ![0, 1, 1, 1] = 0 ∧ I.snd ![0, 1, 1, 1] = 0 ∧ I.fst ![0, 2, 2, 2] = 0 ∧
        I.snd ![0, 2, 2, 2] = 0 ∧ I.fst ![0, 1, 1, 2] = 0 ∧ I.snd ![0, 1, 1, 2] = 0 ∧
        I.fst ![0, 1, 2, 2] = 0 ∧ I.snd ![0, 1, 2, 2] = 0 ∧
        ∀ i j : Fin 3, i ≠ j → 1 ≤ I.fst ![i, i, j, j]) ∨
      (I.fst ![1, 2, 2, 2] = -1 ∧ I.snd ![1, 2, 2, 2] = 1 ∧ I.fst ![0, 1, 1, 1] = 0 ∧
        I.snd ![0, 1, 1, 1] = 0 ∧ I.fst ![1, 1, 1, 2] = 0 ∧ I.snd ![1, 1, 1, 2] = 0 ∧
        I.fst ![0, 2, 2, 2] = 0 ∧ I.snd ![0, 2, 2, 2] = 0 ∧ I.fst ![0, 1, 1, 2] = -1 ∧
        I.snd ![0, 1, 1, 2] = 1 ∧ I.fst ![0, 0, 1, 2] = 0 ∧ I.snd ![0, 0, 1, 2] = 0 ∧
        I.fst ![0, 1, 2, 2] = 0 ∧ I.snd ![0, 1, 2, 2] = 0 ∧
        1 ≤ I.fst ![0, 0, 2, 2] ∧ 1 ≤ I.fst ![1, 1, 2, 2] ∧ (2 / 3 : ℝ) ≤ I.fst ![0, 0, 1, 1])) :
    IsIntervalPosSemidef I := by
  rw [isIntervalPosSemidef_iff_forall_auxTensor (by decide) (by decide) (by decide)]
  intro z hz; rw [isPosSemidef_iff_forall_homogForm_nonneg (by decide)]; intro x
  rw [homogForm_four_three_eq (hI.isSymmetric_auxTensor z),
    auxTensor_iiii_eq_fst I hz 0, auxTensor_iiii_eq_fst I hz 1, auxTensor_iiii_eq_fst I hz 2,
    hd0, hd1, hd2, auxTensor_eq_zero_of_endpoints_zero I z hf0001 hs0001,
    auxTensor_eq_zero_of_endpoints_zero I z hf0002 hs0002,
    auxTensor_iijj_eq_fst I hz 0 1, auxTensor_iijj_eq_fst I hz 0 2, auxTensor_iijj_eq_fst I hz 1 2]
  rcases hcond with ⟨hf1112, hs1112, hf1222, hs1222, hf0012, hs0012, hf0111, hs0111,
      hf0222, hs0222, hf0112, hs0112, hf0122, hs0122, hiijj⟩ |
    ⟨hf1222, hs1222, hf0111, hs0111, hf1112, hs1112, hf0222, hs0222, hf0112, hs0112,
      hf0012, hs0012, hf0122, hs0122, h0022, h1122, h0011⟩
  · rw [auxTensor_eq_zero_of_endpoints_zero I z hf0111 hs0111,
      auxTensor_eq_neg_prod_of_pm_one I z hf1112 hs1112, prod_iiij_eq hz 1 2,
      auxTensor_eq_neg_prod_of_pm_one I z hf1222 hs1222, prod_ijjj_eq hz 1 2,
      auxTensor_eq_zero_of_endpoints_zero I z hf0222 hs0222,
      auxTensor_eq_neg_prod_of_pm_one I z hf0012 hs0012, prod_iijk_eq hz 0 1 2,
      auxTensor_eq_zero_of_endpoints_zero I z hf0112 hs0112,
      auxTensor_eq_zero_of_endpoints_zero I z hf0122 hs0122]
    linarith [quartic_sos_three_a (sign_mul_sq_eq_one hz 1 2)
      (hiijj 0 1 (by decide)) (hiijj 0 2 (by decide)) (hiijj 1 2 (by decide)) (x 0) (x 1) (x 2)]
  · rw [auxTensor_eq_zero_of_endpoints_zero I z hf0111 hs0111,
      auxTensor_eq_zero_of_endpoints_zero I z hf1112 hs1112,
      auxTensor_eq_neg_prod_of_pm_one I z hf1222 hs1222, prod_ijjj_eq hz 1 2,
      auxTensor_eq_zero_of_endpoints_zero I z hf0222 hs0222,
      auxTensor_eq_zero_of_endpoints_zero I z hf0012 hs0012,
      auxTensor_eq_neg_prod_of_pm_one I z hf0112 hs0112, prod_ijjk_eq hz 0 1 2,
      auxTensor_eq_zero_of_endpoints_zero I z hf0122 hs0122]
    linarith [quartic_sos_three_b (sign_mul_sq_eq_one hz 1 2) (sign_mul_sq_eq_one hz 0 2)
      h0011 h0022 h1122 (x 0) (x 1) (x 2)]

/-- Sufficient condition for positive definiteness of a symmetric 4th-order, 3-dimensional interval
tensor `I`: under `I.fst ![0, 0, 0, 0] = 1`, `I.fst ![1, 1, 1, 1] = 1`, `I.fst ![2, 2, 2, 2] = 1`,
`[0, 1, 1, 1]`, `[1, 2, 2, 2]`, and `[0, 0, 0, 2]` equal to `[0, 0]`, `[0, 0, 0, 1]` and
`[1, 1, 1, 2]` equal to `[-1, 1]`, and either branch `(a)` or branch `(b)`, `I` is positive
definite. -/
theorem IsSymmetricTensor.isIntervalPosDef_of_quartic_four {I : IntervalTensor 4 3}
    (hI : IsSymmetricTensor I)
    (hd0 : I.fst ![0, 0, 0, 0] = 1) (hd1 : I.fst ![1, 1, 1, 1] = 1) (hd2 : I.fst ![2, 2, 2, 2] = 1)
    (hf0111 : I.fst ![0, 1, 1, 1] = 0) (hs0111 : I.snd ![0, 1, 1, 1] = 0)
    (hf1222 : I.fst ![1, 2, 2, 2] = 0) (hs1222 : I.snd ![1, 2, 2, 2] = 0)
    (hf0002 : I.fst ![0, 0, 0, 2] = 0) (hs0002 : I.snd ![0, 0, 0, 2] = 0)
    (hf0001 : I.fst ![0, 0, 0, 1] = -1) (hs0001 : I.snd ![0, 0, 0, 1] = 1)
    (hf1112 : I.fst ![1, 1, 1, 2] = -1) (hs1112 : I.snd ![1, 1, 1, 2] = 1)
    (hcond :
      ((∀ i j : Fin 3, i ≠ j → I.fst ![i, i, j, j] = 2 / 3) ∧
        (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
          I.fst ![i, i, j, k] = 0 ∧ I.snd ![i, i, j, k] = 0) ∧
        I.fst ![0, 2, 2, 2] = -1 ∧ I.snd ![0, 2, 2, 2] = 1) ∨
      ((∀ i j : Fin 3, i ≠ j → I.fst ![i, i, j, j] = 1) ∧
        I.fst ![0, 0, 1, 2] = 0 ∧ I.snd ![0, 0, 1, 2] = 0 ∧ I.fst ![0, 1, 1, 2] = 0 ∧
        I.snd ![0, 1, 1, 2] = 0 ∧ I.fst ![0, 1, 2, 2] = -1 ∧ I.snd ![0, 1, 2, 2] = 1 ∧
        I.fst ![0, 2, 2, 2] = 0 ∧ I.snd ![0, 2, 2, 2] = 0)) : IsIntervalPosDef I := by
  rw [isIntervalPosDef_iff_forall_auxTensor (by decide) (by decide) (by decide)]
  intro z hz; rw [isPosDef_iff]; intro x hx
  rw [homogForm_four_three_eq (hI.isSymmetric_auxTensor z),
    auxTensor_iiii_eq_fst I hz 0, auxTensor_iiii_eq_fst I hz 1, auxTensor_iiii_eq_fst I hz 2,
    hd0, hd1, hd2, auxTensor_eq_neg_prod_of_pm_one I z hf0001 hs0001, prod_iiij_eq hz 0 1,
    auxTensor_eq_zero_of_endpoints_zero I z hf0111 hs0111,
    auxTensor_eq_neg_prod_of_pm_one I z hf1112 hs1112, prod_iiij_eq hz 1 2,
    auxTensor_eq_zero_of_endpoints_zero I z hf1222 hs1222,
    auxTensor_eq_zero_of_endpoints_zero I z hf0002 hs0002,
    auxTensor_iijj_eq_fst I hz 0 1, auxTensor_iijj_eq_fst I hz 0 2, auxTensor_iijj_eq_fst I hz 1 2]
  rcases hcond with ⟨hiijj, hiijk, hf0222, hs0222⟩ |
    ⟨hiijj, hf0012, hs0012, hf0112, hs0112, hf0122, hs0122, hf0222, hs0222⟩
  · have h0012 := hiijk 0 1 2 (by decide) (by decide) (by decide)
    have h0112 := hI.iijk_0112_zero (hiijk 1 0 2 (by decide) (by decide) (by decide))
    have h0122 := hI.iijk_0122_zero (hiijk 2 0 1 (by decide) (by decide) (by decide))
    rw [auxTensor_eq_neg_prod_of_pm_one I z hf0222 hs0222, prod_ijjj_eq hz 0 2,
      auxTensor_eq_zero_of_endpoints_zero I z h0012.1 h0012.2,
      auxTensor_eq_zero_of_endpoints_zero I z h0112.1 h0112.2,
      auxTensor_eq_zero_of_endpoints_zero I z h0122.1 h0122.2,
      hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide)]
    have hs123 : (z 0 * z 1) * (z 1 * z 2) * (z 0 * z 2) = 1 := by
      linear_combination (z 1 * z 1) * (z 2 * z 2) * mul_self_of_mem_signSet hz 0 +
        (z 2 * z 2) * mul_self_of_mem_signSet hz 1 + mul_self_of_mem_signSet hz 2
    linarith [quartic_pos_four_a (sign_mul_sq_eq_one hz 0 1) (sign_mul_sq_eq_one hz 1 2)
      (sign_mul_sq_eq_one hz 0 2) hs123 hx]
  · rw [auxTensor_eq_zero_of_endpoints_zero I z hf0222 hs0222,
      auxTensor_eq_zero_of_endpoints_zero I z hf0012 hs0012,
      auxTensor_eq_zero_of_endpoints_zero I z hf0112 hs0112,
      auxTensor_eq_neg_prod_of_pm_one I z hf0122 hs0122, prod_ijkk_eq hz 0 1 2,
      hiijj 0 1 (by decide), hiijj 0 2 (by decide), hiijj 1 2 (by decide)]
    linarith [quartic_pos_four_b (sign_mul_sq_eq_one hz 0 1) (sign_mul_sq_eq_one hz 1 2) hx]

/-! ### Section 3: Concrete non-degenerate positive definite 4th-order 3D interval witness -/

private lemma countModeIdx_vec4_aux (a b c d i : Fin 3) :
    countModeIdx ![a, b, c, d] i = (if a = i then 1 else 0) + (if b = i then 1 else 0) +
      (if c = i then 1 else 0) + (if d = i then 1 else 0) := by
  rw [countModeIdx_def, Fin.sum_univ_four]; rfl

/-- Non-degenerate symmetric 4th-order, 3-dimensional interval tensor witnessing the strict
positive definiteness hypotheses of `IsSymmetricTensor.isIntervalPosDef_of_quartic_four` (with
`[-1, 1]` intervals on the `![0, 0, 0, 1]`, `![1, 1, 1, 2]`, and `![0, 2, 2, 2]` orbits). -/
noncomputable def witnessIntervalFourThree : IntervalTensor 4 3 :=
  ofCenterRadius (mkSymmetricFourThree 1 1 1 0 0 0 0 0 0 0 0 0 (2 / 3) (2 / 3) (2 / 3))
    (mkSymmetricFourThree 0 0 0 1 0 1 0 0 1 0 0 0 0 0 0)
    (fun idx ↦ by simp only [mkSymmetricFourThree_apply]; split <;> norm_num)

theorem witnessIntervalFourThree_def :
    witnessIntervalFourThree =
      ofCenterRadius (mkSymmetricFourThree 1 1 1 0 0 0 0 0 0 0 0 0 (2 / 3) (2 / 3) (2 / 3))
        (mkSymmetricFourThree 0 0 0 1 0 1 0 0 1 0 0 0 0 0 0)
        (fun idx ↦ by simp only [mkSymmetricFourThree_apply]; split <;> norm_num) := rfl

/-- `witnessIntervalFourThree` is symmetric, strictly non-degenerate (`fst ≠ snd`), and strictly
positive definite on `ℝ^3`. -/
theorem witnessIntervalFourThree_isIntervalPosDef :
    IsSymmetricTensor witnessIntervalFourThree ∧
      witnessIntervalFourThree.fst ≠ witnessIntervalFourThree.snd ∧
      IsIntervalPosDef witnessIntervalFourThree := by
  have hsym : IsSymmetricTensor witnessIntervalFourThree := by
    rw [isSymmetricTensor_def, witnessIntervalFourThree_def, center_ofCenterRadius,
      radius_ofCenterRadius]
    exact ⟨isSymmetric_mkSymmetricFourThree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      isSymmetric_mkSymmetricFourThree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  refine ⟨hsym, fun heq ↦ ?_, ?_⟩
  · have hval := congrFun heq ![0, 0, 0, 1]
    norm_num [witnessIntervalFourThree_def, fst_ofCenterRadius, snd_ofCenterRadius,
      countModeIdx_vec4_aux] at hval
  · refine hsym.isIntervalPosDef_of_quartic_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (Or.inl ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        norm_num [witnessIntervalFourThree_def, fst_ofCenterRadius, countModeIdx_vec4_aux],
      fun i j k hij hik hjk ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp at hij hik hjk ⊢ <;>
        norm_num [witnessIntervalFourThree_def, fst_ofCenterRadius, snd_ofCenterRadius,
          countModeIdx_vec4_aux], ?_, ?_⟩) <;>
      norm_num [witnessIntervalFourThree_def, fst_ofCenterRadius, snd_ofCenterRadius,
        countModeIdx_vec4_aux]

end Papers.arxiv_2509_11540
