module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "Note on a problem of Sárközy
   on multiplicative representation functions", arXiv:2504.09545 (v2),
   https://arxiv.org/abs/2504.09545. Original paper copyright (c) 2025 Yuchen Ding, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2504_09545.Defs

import Papers.arxiv_2504_09545.Necessity
import Papers.arxiv_2504_09545.Sufficiency

/-!
# Main Classification Theorem and Degree `≤ 1` Specialization

Combines the necessity and sufficiency directions for the linear divisor-difference
classification, documents the literal Case I counterexample at `(0, 1, 0, 0)`, specializes
the polynomial problem to degrees `≤ 1`, deduces Sárközy's consecutive-difference problem from
the classification, and records concrete positive and negative witnesses across Cases I–IV.

## Main declarations

- **Main classification theorem**:
  `Papers.arxiv_2504_09545.hasUnboundedLinearDiff_iff_isClassification`,
  `Papers.arxiv_2504_09545.hasUnboundedLinearDiffPos_iff_isClassification`.
- **Literal source statement analysis**:
  `Papers.arxiv_2504_09545.thm2_literal_sufficiency`,
  `Papers.arxiv_2504_09545.erratum_thm2_counterexample`,
  `Papers.arxiv_2504_09545.not_thm2_literal_iff`.
- **Polynomial degree `≤ 1` specialization and deduction of Sárközy's problem**:
  `Papers.arxiv_2504_09545.sarkozy_problem_3_linear`,
  `Papers.arxiv_2504_09545.sarkozy_problem_25_from_thm2`.
- **Positive witnesses across Cases I–IV**:
  `Papers.arxiv_2504_09545.witness_caseI_left`,
  `Papers.arxiv_2504_09545.witness_caseI_right`,
  `Papers.arxiv_2504_09545.witness_caseII_left`,
  `Papers.arxiv_2504_09545.witness_caseII_right`,
  `Papers.arxiv_2504_09545.witness_caseIII`,
  `Papers.arxiv_2504_09545.witness_caseIV_pos`,
  `Papers.arxiv_2504_09545.witness_caseIV_neg_coeff`.
- **Negative witnesses**:
  `Papers.arxiv_2504_09545.counterexample_all_zero`,
  `Papers.arxiv_2504_09545.counterexample_both_nonzero_const`,
  `Papers.arxiv_2504_09545.counterexample_not_dvd`,
  `Papers.arxiv_2504_09545.counterexample_both_not_dvd`,
  `Papers.arxiv_2504_09545.counterexample_proportional`.

## Source correspondence

Corresponds to `Sarkozy-Problem-v2.tex` (`arXiv:2504.09545v2`):

- Problem 1 (lines 106–112): `Papers.arxiv_2504_09545.sarkozy_problem_25_from_thm2`.
- Problem 2 and Theorem 1 (lines 130–155):
  `Papers.arxiv_2504_09545.hasUnboundedLinearDiff_iff_isClassification`,
  `Papers.arxiv_2504_09545.hasUnboundedLinearDiffPos_iff_isClassification`,
  `Papers.arxiv_2504_09545.thm2_literal_sufficiency`,
  `Papers.arxiv_2504_09545.erratum_thm2_counterexample`,
  `Papers.arxiv_2504_09545.not_thm2_literal_iff`.
- Problem 3 and degree `≤ 1` specialization (lines 317–327):
  `Papers.arxiv_2504_09545.sarkozy_problem_3_linear`.
-/

public section

namespace Papers.arxiv_2504_09545

/-! ### Full classification theorem -/

/-- Full classification of linear pairs `(b, c, e, f) : ℤ⁴`: every infinite set `A ⊆ ℕ` has
unbounded divisor-count differences `|d(A, b * n + c) - d(A, e * n + f)|` if and only if
`(b, c, e, f)` satisfies the symmetric classification `IsClassification b c e f`. -/
theorem hasUnboundedLinearDiff_iff_isClassification (b c e f : ℤ) :
    HasUnboundedLinearDiff b c e f ↔ IsClassification b c e f :=
  ⟨hasUnboundedLinearDiff_imp_isClassification, isClassification_imp_hasUnboundedLinearDiff⟩

/-- Positive-integer variant of the full classification: every infinite set `A ⊆ {a : ℕ | 0 < a}`
has unbounded divisor-count differences `|d(A, b * n + c) - d(A, e * n + f)|` if and only if
`(b, c, e, f)` satisfies `IsClassification b c e f`. -/
theorem hasUnboundedLinearDiffPos_iff_isClassification (b c e f : ℤ) :
    HasUnboundedLinearDiffPos b c e f ↔ IsClassification b c e f :=
  (hasUnboundedLinearDiff_iff_pos b c e f).symm.trans
    (hasUnboundedLinearDiff_iff_isClassification b c e f)

/-! ### Literal source classification and counterexample at `(0, 1, 0, 0)` -/

/-- Sufficiency holds for the literal source classification `IsSourceClassification b c e f`. -/
theorem thm2_literal_sufficiency (b c e f : ℤ) (h : IsSourceClassification b c e f) :
    HasUnboundedLinearDiff b c e f :=
  isSourceClassification_imp_hasUnboundedLinearDiff h

/-- The tuple `(0, 1, 0, 0)` satisfies `HasUnboundedLinearDiff 0 1 0 0` (since `d(A, 1) ≤ 1`
while `d(A, 0) = ⊤` for every infinite `A ⊆ ℕ`) yet fails `IsSourceClassification 0 1 0 0`. -/
theorem erratum_thm2_counterexample :
    HasUnboundedLinearDiff 0 1 0 0 ∧ ¬ IsSourceClassification 0 1 0 0 := by
  refine ⟨(hasUnboundedLinearDiff_iff_isClassification 0 1 0 0).mpr ?_, ?_⟩
  · exact isClassification_iff.mpr (Or.inl (isCaseI_iff.mpr (Or.inr ⟨rfl, rfl, rfl, by omega⟩)))
  · intro h
    simp only [isSourceClassification_iff, isSourceCaseI_iff, isCaseII_iff, isCaseIII_iff,
      isCaseIV_iff] at h
    omega

/-- The universal equivalence between `HasUnboundedLinearDiff` and the literal source
classification `IsSourceClassification` is false, as witnessed at `(0, 1, 0, 0)`. -/
theorem not_thm2_literal_iff :
    ¬ (∀ b c e f : ℤ, HasUnboundedLinearDiff b c e f ↔ IsSourceClassification b c e f) := by
  intro h
  exact erratum_thm2_counterexample.2 ((h 0 1 0 0).mp erratum_thm2_counterexample.1)

/-! ### Degree `≤ 1` polynomial specialization and deduction of Sárközy's problem -/

/-- Specialization of the polynomial divisor-difference classification to pairs of integer
polynomials `F, G : Polynomial ℤ` of degree at most `1`: `HasUnboundedPolyDiff F G` holds if
and only if their coefficients `(F.coeff 1, F.coeff 0, G.coeff 1, G.coeff 0)` satisfy
`IsClassification`. -/
theorem sarkozy_problem_3_linear {F G : Polynomial ℤ}
    (hF : F.natDegree ≤ 1) (hG : G.natDegree ≤ 1) :
    HasUnboundedPolyDiff F G ↔
      IsClassification (F.coeff 1) (F.coeff 0) (G.coeff 1) (G.coeff 0) :=
  (hasUnboundedPolyDiff_eq_linear hF hG).trans
    (hasUnboundedLinearDiff_iff_isClassification _ _ _ _)

/-- Affirmative solution to Sárközy's consecutive-difference problem
`HasUnboundedLinearDiff 1 1 1 0` deduced directly from the linear classification via Case IV. -/
theorem sarkozy_problem_25_from_thm2 : HasUnboundedLinearDiff 1 1 1 0 := by
  rw [hasUnboundedLinearDiff_iff_isClassification, isClassification_iff]
  exact Or.inr (Or.inr (Or.inr (isCaseIV_iff.mpr (Or.inl ⟨by omega, by omega, dvd_refl 1⟩))))

/-! ### Positive and negative intended-domain witnesses across Cases I–IV -/

private lemma not_hasUnboundedLinearDiff_of_not_isClassification {b c e f : ℤ}
    (h : ¬ IsClassification b c e f) : ¬ HasUnboundedLinearDiff b c e f :=
  fun hdiff ↦ h ((hasUnboundedLinearDiff_iff_isClassification b c e f).mp hdiff)

/-- Positive Case I witness `(0, 0, 0, 1)`: `d(A, 0) = ⊤` while `d(A, 1) ≤ 1`. -/
theorem witness_caseI_left : HasUnboundedLinearDiff 0 0 0 1 := by
  rw [hasUnboundedLinearDiff_iff_isClassification, isClassification_iff, isCaseI_iff]
  exact Or.inl (Or.inl ⟨rfl, rfl, rfl, by omega⟩)

/-- Positive symmetric Case I witness `(0, 1, 0, 0)`: `d(A, 1) ≤ 1` while `d(A, 0) = ⊤`. -/
theorem witness_caseI_right : HasUnboundedLinearDiff 0 1 0 0 :=
  erratum_thm2_counterexample.1

/-- Positive Case II witness `(0, 0, 2, 1)`: `0` vs nonconstant `2 * n + 1`. -/
theorem witness_caseII_left : HasUnboundedLinearDiff 0 0 2 1 := by
  rw [hasUnboundedLinearDiff_iff_isClassification, isClassification_iff, isCaseII_iff]
  exact Or.inr (Or.inl (Or.inl ⟨rfl, by omega, rfl⟩))

/-- Positive symmetric Case II witness `(3, 1, 0, 0)`: nonconstant `3 * n + 1` vs `0`. -/
theorem witness_caseII_right : HasUnboundedLinearDiff 3 1 0 0 := by
  rw [hasUnboundedLinearDiff_iff_isClassification, isClassification_iff, isCaseII_iff]
  exact Or.inr (Or.inl (Or.inr ⟨by omega, rfl, rfl⟩))

/-- Positive Case III witness `(0, 3, 2, 6)`: nonzero constant `3` vs `2 * n + 6` with `2 ∣ 6`. -/
theorem witness_caseIII : HasUnboundedLinearDiff 0 3 2 6 := by
  rw [hasUnboundedLinearDiff_iff_isClassification, isClassification_iff, isCaseIII_iff]
  exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, by omega, by omega, ⟨3, by omega⟩⟩)))

/-- Positive Case IV witness `(1, 1, 1, 0)` with positive coefficients: `n + 1` vs `n`. -/
theorem witness_caseIV_pos : HasUnboundedLinearDiff 1 1 1 0 :=
  sarkozy_problem_25_from_thm2

/-- Positive Case IV witness `(2, 4, -3, 1)` with a negative linear coefficient `e = -3` and
only one divisibility `2 ∣ 4` (while `-3 ∤ 1`). -/
theorem witness_caseIV_neg_coeff : HasUnboundedLinearDiff 2 4 (-3) 1 := by
  rw [hasUnboundedLinearDiff_iff_isClassification, isClassification_iff, isCaseIV_iff]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ⟨2, by omega⟩⟩)))

/-- Negative witness `(0, 0, 0, 0)`: both linear forms vanish identically, so all differences
are `0`. -/
theorem counterexample_all_zero : ¬ HasUnboundedLinearDiff 0 0 0 0 := by
  refine not_hasUnboundedLinearDiff_of_not_isClassification fun h ↦ ?_
  simp only [isClassification_iff, isCaseI_iff, isCaseII_iff, isCaseIII_iff, isCaseIV_iff] at h
  omega

/-- Negative witness `(0, 2, 0, 3)`: both linear forms are nonzero constants, so differences
are bounded. -/
theorem counterexample_both_nonzero_const : ¬ HasUnboundedLinearDiff 0 2 0 3 := by
  refine not_hasUnboundedLinearDiff_of_not_isClassification fun h ↦ ?_
  simp only [isClassification_iff, isCaseI_iff, isCaseII_iff, isCaseIII_iff, isCaseIV_iff] at h
  omega

/-- Negative witness `(0, 1, 2, 1)`: nonzero constant `1` vs `2 * n + 1`, where `2 ∤ 1` fails
Case III. -/
theorem counterexample_not_dvd : ¬ HasUnboundedLinearDiff 0 1 2 1 := by
  refine not_hasUnboundedLinearDiff_of_not_isClassification fun h ↦ ?_
  simp only [isClassification_iff, isCaseI_iff, isCaseII_iff, isCaseIII_iff, isCaseIV_iff] at h
  omega

/-- Negative witness `(2, 1, 3, 1)`: `2 * n + 1` vs `3 * n + 1`, where `2 ∤ 1` and `3 ∤ 1` both
fail Case IV. -/
theorem counterexample_both_not_dvd : ¬ HasUnboundedLinearDiff 2 1 3 1 := by
  refine not_hasUnboundedLinearDiff_of_not_isClassification fun h ↦ ?_
  simp only [isClassification_iff, isCaseI_iff, isCaseII_iff, isCaseIII_iff, isCaseIV_iff] at h
  omega

/-- Negative witness `(2, 4, 3, 6)`: `2 * n + 4` vs `3 * n + 6`, where `2 ∣ 4` and `3 ∣ 6` hold
but proportionality `2 * 6 = 3 * 4` violates `b * f ≠ e * c`. -/
theorem counterexample_proportional : ¬ HasUnboundedLinearDiff 2 4 3 6 := by
  refine not_hasUnboundedLinearDiff_of_not_isClassification fun h ↦ ?_
  simp only [isClassification_iff, isCaseI_iff, isCaseII_iff, isCaseIII_iff, isCaseIV_iff] at h
  omega

end Papers.arxiv_2504_09545
