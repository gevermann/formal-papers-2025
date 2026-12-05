module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Marchwicki, Błażej Żmija, "Bounded
   ranges of cardinal functions", arXiv:2508.13016, https://arxiv.org/abs/2508.13016. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13016.Defs
import Papers.arxiv_2508_13016.AchievementTopology
import Papers.arxiv_2508_13016.General
import Papers.arxiv_2508_13016.Dyadic
import Papers.arxiv_2508_13016.FiniteCantor
import Papers.arxiv_2508_13016.Cantorval
import Papers.arxiv_2508_13016.IntervalUnions
import Papers.arxiv_2508_13016.IntervalConstructions
import Papers.arxiv_2508_13016.IntervalBounds

/-!
# Classification Summary Table

This module formalizes all proved positive (`∈`) and negative (`∉`) entries across all 33 rows and
6 columns (`I1Class`, `IClass`, `FClass`, `CClass`, `CvClass`, `RClass`) of the Section 10 summary
table in `arXiv:2508.13016v1`, covering every range `M` with `1 ∈ M` and `max M ≤ 6`, together with
`M = {1, 3, 5, 7}`.

## Main declarations

- `summary_row_1` through `summary_row_123456` and `summary_row_1357`: proved class-membership and
  non-membership entries for each of the 33 finite subsets listed in the summary table.

## Source correspondence

- Section 10 summary table (`Bounded-ranges-of-cardinal-functions-FIN.tex`, lines 1682–1758).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2508_13016

public section

private lemma mem_F_C_R {M : Set Cardinal} (hF : M ∈ FClass) :
    M ∈ FClass ∧ M ∈ CClass ∧ M ∈ RClass :=
  ⟨hF, FClass_subset_CClass hF, mem_RClass_iff.mpr (Or.inr (Or.inr (Or.inr hF)))⟩

private lemma notMem_I1_and_I_of_two_notMem {M : Set Cardinal}
    (hB : IsBoundedRange M) (h2 : (2 : Cardinal) ∉ M) :
    M ∉ I1Class ∧ M ∉ IClass := by
  have hnotI : M ∉ IClass := fun hI ↦ h2 (two_mem_of_mem_IClass_of_isBoundedRange hI hB)
  exact ⟨fun hI1 ↦ hnotI (I1Class_subset_IClass hI1), hnotI⟩

private lemma isBoundedRange_of_subset_seven {M : Set Cardinal}
    (h : ∀ c ∈ M, c ≤ (7 : Cardinal)) : IsBoundedRange M :=
  isBoundedRange_iff.mpr ⟨7, h⟩

/-- Classification of `{1}` across `I1Class`, `IClass`, `FClass`, `CClass`, `CvClass`, and
`RClass`. -/
theorem summary_row_1 :
    ({1} : Set Cardinal) ∉ I1Class ∧
      ({1} : Set Cardinal) ∉ IClass ∧
      ({1} : Set Cardinal) ∈ FClass ∧
      ({1} : Set Cardinal) ∈ CClass ∧
      ({1} : Set Cardinal) ∉ CvClass ∧
      ({1} : Set Cardinal) ∈ RClass :=
  ⟨fun h ↦ singleton_one_notMem_IClass (I1Class_subset_IClass h),
    singleton_one_notMem_IClass,
    singleton_one_mem_FClass,
    singleton_one_mem_CClass,
    singleton_one_notMem_CvClass,
    mem_RClass_iff.mpr (Or.inr (Or.inr (Or.inr singleton_one_mem_FClass)))⟩

/-- `{1, 2}` belongs to all six classes `I1Class`, `IClass`, `FClass`, `CClass`, `CvClass`, and
`RClass`. -/
theorem summary_row_12 :
    ({1, 2} : Set Cardinal) ∈ I1Class ∧
      ({1, 2} : Set Cardinal) ∈ IClass ∧
      ({1, 2} : Set Cardinal) ∈ FClass ∧
      ({1, 2} : Set Cardinal) ∈ CClass ∧
      ({1, 2} : Set Cardinal) ∈ CvClass ∧
      ({1, 2} : Set Cardinal) ∈ RClass :=
  ⟨one_two_mem_I1Class,
    I1Class_subset_IClass one_two_mem_I1Class,
    one_two_mem_FClass,
    FClass_subset_CClass one_two_mem_FClass,
    gnSeq_mem_CvClass,
    mem_RClass_iff.mpr (Or.inr (Or.inr (Or.inr one_two_mem_FClass)))⟩

/-- Classification of `{1, 3}`: `∉ I1Class`, `∉ IClass`, and `∈ FClass, CClass, RClass`. -/
theorem summary_row_13 :
    ({1, 3} : Set Cardinal) ∉ I1Class ∧
      ({1, 3} : Set Cardinal) ∉ IClass ∧
      ({1, 3} : Set Cardinal) ∈ FClass ∧
      ({1, 3} : Set Cardinal) ∈ CClass ∧
      ({1, 3} : Set Cardinal) ∈ RClass := by
  have hnot := pair_notMem_IClass_of_three_le (m := 3) (by omega)
  have hFCR := mem_F_C_R one_three_mem_FClass
  exact ⟨fun h ↦ hnot (I1Class_subset_IClass h), hnot, hFCR.1, hFCR.2.1, hFCR.2.2⟩

/-- Classification of `{1, 2, 3}`: `∈ I1Class, IClass, FClass, CClass, RClass`. -/
theorem summary_row_123 :
    ({1, 2, 3} : Set Cardinal) ∈ I1Class ∧
      ({1, 2, 3} : Set Cardinal) ∈ IClass ∧
      ({1, 2, 3} : Set Cardinal) ∈ FClass ∧
      ({1, 2, 3} : Set Cardinal) ∈ CClass ∧
      ({1, 2, 3} : Set Cardinal) ∈ RClass := by
  have hFCR := mem_F_C_R one_two_three_mem_FClass
  exact ⟨one_two_three_mem_I1Class, I1Class_subset_IClass one_two_three_mem_I1Class,
    hFCR.1, hFCR.2.1, hFCR.2.2⟩

/-- Classification of `{1, 4}`: excluded from `I1Class`, `IClass`, and `FClass`. -/
theorem summary_row_14 :
    ({1, 4} : Set Cardinal) ∉ I1Class ∧
      ({1, 4} : Set Cardinal) ∉ IClass ∧
      ({1, 4} : Set Cardinal) ∉ FClass := by
  have hnotI := pair_notMem_IClass_of_three_le (m := 4) (by omega)
  refine ⟨fun h ↦ hnotI (I1Class_subset_IClass h), hnotI, ?_⟩
  refine subset_notMem_FClass_cor (fun hEq ↦ ?_) (Or.inl fun c hc ↦ ?_)
  · have h4 : (4 : Cardinal) ∈ ({1} : Set Cardinal) := hEq ▸ Set.mem_insert_of_mem _ rfl
    norm_num at h4
  · rcases hc with rfl | rfl <;> simp

/-- Classification of `{1, 2, 4}`: `∉ I1Class` and `∈ IClass, FClass, CClass, CvClass, RClass`. -/
theorem summary_row_124 :
    ({1, 2, 4} : Set Cardinal) ∉ I1Class ∧
      ({1, 2, 4} : Set Cardinal) ∈ IClass ∧
      ({1, 2, 4} : Set Cardinal) ∈ FClass ∧
      ({1, 2, 4} : Set Cardinal) ∈ CClass ∧
      ({1, 2, 4} : Set Cardinal) ∈ CvClass ∧
      ({1, 2, 4} : Set Cardinal) ∈ RClass :=
  ⟨one_two_four_notMem_I1Class,
    one_two_four_mem_IClass,
    one_two_four_mem_FClass,
    FClass_subset_CClass one_two_four_mem_FClass,
    one_two_four_mem_CvClass,
    mem_RClass_iff.mpr (Or.inr (Or.inr (Or.inr one_two_four_mem_FClass)))⟩

/-- Classification of `{1, 3, 4}`: `∉ I1Class`, `∉ IClass`, and `∈ FClass, CClass, RClass`. -/
theorem summary_row_134 :
    ({1, 3, 4} : Set Cardinal) ∉ I1Class ∧
      ({1, 3, 4} : Set Cardinal) ∉ IClass ∧
      ({1, 3, 4} : Set Cardinal) ∈ FClass ∧
      ({1, 3, 4} : Set Cardinal) ∈ CClass ∧
      ({1, 3, 4} : Set Cardinal) ∈ RClass := by
  have hnot := notMem_I1_and_I_of_two_notMem (M := {1, 3, 4})
    (isBoundedRange_of_subset_seven (by rintro c (rfl | rfl | rfl) <;> norm_num))
    (by simp)
  have hFCR := mem_F_C_R one_three_four_mem_FClass
  exact ⟨hnot.1, hnot.2, hFCR.1, hFCR.2.1, hFCR.2.2⟩

/-- `{1, 2, 3, 4}` belongs to all six classes `I1Class`, `IClass`, `FClass`, `CClass`, `CvClass`,
and `RClass`. -/
theorem summary_row_1234 :
    ({1, 2, 3, 4} : Set Cardinal) ∈ I1Class ∧
      ({1, 2, 3, 4} : Set Cardinal) ∈ IClass ∧
      ({1, 2, 3, 4} : Set Cardinal) ∈ FClass ∧
      ({1, 2, 3, 4} : Set Cardinal) ∈ CClass ∧
      ({1, 2, 3, 4} : Set Cardinal) ∈ CvClass ∧
      ({1, 2, 3, 4} : Set Cardinal) ∈ RClass :=
  ⟨one_two_three_four_mem_I1Class,
    I1Class_subset_IClass one_two_three_four_mem_I1Class,
    one_two_three_four_mem_FClass,
    FClass_subset_CClass one_two_three_four_mem_FClass,
    one_two_three_four_mem_CvClass,
    mem_RClass_iff.mpr (Or.inr (Or.inr (Or.inr one_two_three_four_mem_FClass)))⟩

/-- Classification of `{1, 5}`: excluded from `I1Class`, `IClass`, and `FClass`. -/
theorem summary_row_15 :
    ({1, 5} : Set Cardinal) ∉ I1Class ∧
      ({1, 5} : Set Cardinal) ∉ IClass ∧
      ({1, 5} : Set Cardinal) ∉ FClass := by
  have hnotI := pair_notMem_IClass_of_three_le (m := 5) (by omega)
  refine ⟨fun h ↦ hnotI (I1Class_subset_IClass h), hnotI, ?_⟩
  refine subset_notMem_FClass_cor (fun hEq ↦ ?_) (Or.inl fun c hc ↦ ?_)
  · have h5 : (5 : Cardinal) ∈ ({1} : Set Cardinal) := hEq ▸ Set.mem_insert_of_mem _ rfl
    norm_num at h5
  · rcases hc with rfl | rfl <;> simp

/-- Classification of `{1, 2, 5}`: excluded from `I1Class`. -/
theorem summary_row_125 : ({1, 2, 5} : Set Cardinal) ∉ I1Class :=
  set_125_notMem_I1Class

/-- Classification of `{1, 3, 5}`: excluded from `I1Class` and `IClass`. -/
theorem summary_row_135 :
    ({1, 3, 5} : Set Cardinal) ∉ I1Class ∧ ({1, 3, 5} : Set Cardinal) ∉ IClass :=
  notMem_I1_and_I_of_two_notMem
    (isBoundedRange_of_subset_seven (by rintro c (rfl | rfl | rfl) <;> norm_num))
    (by simp)

/-- Classification of `{1, 4, 5}`: excluded from `I1Class`, `IClass`, and `FClass`. -/
theorem summary_row_145 :
    ({1, 4, 5} : Set Cardinal) ∉ I1Class ∧
      ({1, 4, 5} : Set Cardinal) ∉ IClass ∧
      ({1, 4, 5} : Set Cardinal) ∉ FClass := by
  have hnot := notMem_I1_and_I_of_two_notMem (M := {1, 4, 5})
    (isBoundedRange_of_subset_seven (by rintro c (rfl | rfl | rfl) <;> norm_num))
    (by simp)
  refine ⟨hnot.1, hnot.2, subset_notMem_FClass_cor (fun hEq ↦ ?_) (Or.inl subset_rfl)⟩
  have h4 : (4 : Cardinal) ∈ ({1} : Set Cardinal) :=
    hEq ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  norm_num at h4

/-- Classification of `{1, 2, 3, 5}`: `∉ I1Class` and `∈ FClass, CClass, RClass`. -/
theorem summary_row_1235 :
    ({1, 2, 3, 5} : Set Cardinal) ∉ I1Class ∧
      ({1, 2, 3, 5} : Set Cardinal) ∈ FClass ∧
      ({1, 2, 3, 5} : Set Cardinal) ∈ CClass ∧
      ({1, 2, 3, 5} : Set Cardinal) ∈ RClass := by
  have hFCR := mem_F_C_R one_two_three_five_mem_FClass
  exact ⟨set_1235_notMem_I1Class, hFCR.1, hFCR.2.1, hFCR.2.2⟩

/-- Classification of `{1, 2, 4, 5}`: `∉ I1Class` and `∈ FClass, CClass, RClass`. -/
theorem summary_row_1245 :
    ({1, 2, 4, 5} : Set Cardinal) ∉ I1Class ∧
      ({1, 2, 4, 5} : Set Cardinal) ∈ FClass ∧
      ({1, 2, 4, 5} : Set Cardinal) ∈ CClass ∧
      ({1, 2, 4, 5} : Set Cardinal) ∈ RClass := by
  have hFCR := mem_F_C_R one_two_four_five_mem_FClass
  exact ⟨set_1245_notMem_I1Class, hFCR.1, hFCR.2.1, hFCR.2.2⟩

/-- Classification of `{1, 3, 4, 5}`: excluded from `I1Class` and `IClass`. -/
theorem summary_row_1345 :
    ({1, 3, 4, 5} : Set Cardinal) ∉ I1Class ∧ ({1, 3, 4, 5} : Set Cardinal) ∉ IClass :=
  notMem_I1_and_I_of_two_notMem
    (isBoundedRange_of_subset_seven (by rintro c (rfl | rfl | rfl | rfl) <;> norm_num))
    (by simp)

/-- Classification of `{1, 2, 3, 4, 5}`: belongs to `I1Class`, `IClass`, and `RClass`. -/
theorem summary_row_12345 :
    ({1, 2, 3, 4, 5} : Set Cardinal) ∈ I1Class ∧
      ({1, 2, 3, 4, 5} : Set Cardinal) ∈ IClass ∧
      ({1, 2, 3, 4, 5} : Set Cardinal) ∈ RClass :=
  ⟨one_two_three_four_five_mem_I1Class,
    I1Class_subset_IClass one_two_three_four_five_mem_I1Class,
    mem_RClass_iff.mpr (Or.inl (I1Class_subset_IClass one_two_three_four_five_mem_I1Class))⟩

/-- Classification of `{1, 6}`: excluded from `I1Class`, `IClass`, and `FClass`. -/
theorem summary_row_16 :
    ({1, 6} : Set Cardinal) ∉ I1Class ∧
      ({1, 6} : Set Cardinal) ∉ IClass ∧
      ({1, 6} : Set Cardinal) ∉ FClass := by
  have hnotI := pair_notMem_IClass_of_three_le (m := 6) (by omega)
  refine ⟨fun h ↦ hnotI (I1Class_subset_IClass h), hnotI, ?_⟩
  refine subset_notMem_FClass_cor (fun hEq ↦ ?_) (Or.inr (Or.inl fun c hc ↦ ?_))
  · have h6 : (6 : Cardinal) ∈ ({1} : Set Cardinal) := hEq ▸ Set.mem_insert_of_mem _ rfl
    norm_num at h6
  · rcases hc with rfl | rfl <;> simp

/-- Classification of `{1, 2, 6}`: excluded from `I1Class`. -/
theorem summary_row_126 : ({1, 2, 6} : Set Cardinal) ∉ I1Class :=
  set_126_notMem_I1Class

/-- Classification of `{1, 3, 6}`: `∉ I1Class`, `∉ IClass`, and `∈ FClass, CClass, RClass`. -/
theorem summary_row_136 :
    ({1, 3, 6} : Set Cardinal) ∉ I1Class ∧
      ({1, 3, 6} : Set Cardinal) ∉ IClass ∧
      ({1, 3, 6} : Set Cardinal) ∈ FClass ∧
      ({1, 3, 6} : Set Cardinal) ∈ CClass ∧
      ({1, 3, 6} : Set Cardinal) ∈ RClass := by
  have hnot := notMem_I1_and_I_of_two_notMem (M := {1, 3, 6})
    (isBoundedRange_of_subset_seven (by rintro c (rfl | rfl | rfl) <;> norm_num))
    (by simp)
  have hFCR := mem_F_C_R one_three_six_mem_FClass
  exact ⟨hnot.1, hnot.2, hFCR.1, hFCR.2.1, hFCR.2.2⟩

/-- Classification of `{1, 4, 6}`: `∉ I1Class`, `∉ IClass`, and `∈ FClass, CClass, RClass`. -/
theorem summary_row_146 :
    ({1, 4, 6} : Set Cardinal) ∉ I1Class ∧
      ({1, 4, 6} : Set Cardinal) ∉ IClass ∧
      ({1, 4, 6} : Set Cardinal) ∈ FClass ∧
      ({1, 4, 6} : Set Cardinal) ∈ CClass ∧
      ({1, 4, 6} : Set Cardinal) ∈ RClass := by
  have hnot := notMem_I1_and_I_of_two_notMem (M := {1, 4, 6})
    (isBoundedRange_of_subset_seven (by rintro c (rfl | rfl | rfl) <;> norm_num))
    (by simp)
  have hFCR := mem_F_C_R one_four_six_mem_FClass
  exact ⟨hnot.1, hnot.2, hFCR.1, hFCR.2.1, hFCR.2.2⟩

/-- Classification of `{1, 5, 6}`: excluded from `I1Class`, `IClass`, and `FClass`. -/
theorem summary_row_156 :
    ({1, 5, 6} : Set Cardinal) ∉ I1Class ∧
      ({1, 5, 6} : Set Cardinal) ∉ IClass ∧
      ({1, 5, 6} : Set Cardinal) ∉ FClass := by
  have hnot := notMem_I1_and_I_of_two_notMem (M := {1, 5, 6})
    (isBoundedRange_of_subset_seven (by rintro c (rfl | rfl | rfl) <;> norm_num))
    (by simp)
  refine ⟨hnot.1, hnot.2, subset_notMem_FClass_cor (fun hEq ↦ ?_) (Or.inr (Or.inl fun c hc ↦ ?_))⟩
  · have h5 : (5 : Cardinal) ∈ ({1} : Set Cardinal) :=
      hEq ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    norm_num at h5
  · rcases hc with rfl | rfl | rfl <;> simp

/-- Classification of `{1, 2, 3, 6}`: `∉ I1Class` and `∈ IClass, FClass, CClass, CvClass,
RClass`. -/
theorem summary_row_1236 :
    ({1, 2, 3, 6} : Set Cardinal) ∉ I1Class ∧
      ({1, 2, 3, 6} : Set Cardinal) ∈ IClass ∧
      ({1, 2, 3, 6} : Set Cardinal) ∈ FClass ∧
      ({1, 2, 3, 6} : Set Cardinal) ∈ CClass ∧
      ({1, 2, 3, 6} : Set Cardinal) ∈ CvClass ∧
      ({1, 2, 3, 6} : Set Cardinal) ∈ RClass :=
  ⟨set_1236_notMem_I1Class,
    one_two_three_six_mem_IClass,
    one_two_three_six_mem_FClass,
    FClass_subset_CClass one_two_three_six_mem_FClass,
    one_two_three_six_mem_CvClass,
    mem_RClass_iff.mpr (Or.inr (Or.inr (Or.inr one_two_three_six_mem_FClass)))⟩

/-- Classification of `{1, 2, 4, 6}`: `∉ I1Class` and `∈ FClass, CClass, RClass`. -/
theorem summary_row_1246 :
    ({1, 2, 4, 6} : Set Cardinal) ∉ I1Class ∧
      ({1, 2, 4, 6} : Set Cardinal) ∈ FClass ∧
      ({1, 2, 4, 6} : Set Cardinal) ∈ CClass ∧
      ({1, 2, 4, 6} : Set Cardinal) ∈ RClass := by
  have hFCR := mem_F_C_R one_two_four_six_mem_FClass
  exact ⟨set_1246_notMem_I1Class, hFCR.1, hFCR.2.1, hFCR.2.2⟩

/-- Classification of `{1, 2, 5, 6}`: excluded from `I1Class`. -/
theorem summary_row_1256 : ({1, 2, 5, 6} : Set Cardinal) ∉ I1Class :=
  set_1256_notMem_I1Class

/-- Classification of `{1, 3, 4, 6}`: `∉ I1Class`, `∉ IClass`, and `∈ FClass, CClass, RClass`. -/
theorem summary_row_1346 :
    ({1, 3, 4, 6} : Set Cardinal) ∉ I1Class ∧
      ({1, 3, 4, 6} : Set Cardinal) ∉ IClass ∧
      ({1, 3, 4, 6} : Set Cardinal) ∈ FClass ∧
      ({1, 3, 4, 6} : Set Cardinal) ∈ CClass ∧
      ({1, 3, 4, 6} : Set Cardinal) ∈ RClass := by
  have hnot := notMem_I1_and_I_of_two_notMem (M := {1, 3, 4, 6})
    (isBoundedRange_of_subset_seven (by rintro c (rfl | rfl | rfl | rfl) <;> norm_num))
    (by simp)
  have hFCR := mem_F_C_R one_three_four_six_mem_FClass
  exact ⟨hnot.1, hnot.2, hFCR.1, hFCR.2.1, hFCR.2.2⟩

/-- Classification of `{1, 3, 5, 6}`: excluded from `I1Class` and `IClass`. -/
theorem summary_row_1356 :
    ({1, 3, 5, 6} : Set Cardinal) ∉ I1Class ∧ ({1, 3, 5, 6} : Set Cardinal) ∉ IClass :=
  notMem_I1_and_I_of_two_notMem
    (isBoundedRange_of_subset_seven (by rintro c (rfl | rfl | rfl | rfl) <;> norm_num))
    (by simp)

/-- Classification of `{1, 4, 5, 6}`: `∉ I1Class`, `∉ IClass`, and `∈ FClass, CClass, RClass`. -/
theorem summary_row_1456 :
    ({1, 4, 5, 6} : Set Cardinal) ∉ I1Class ∧
      ({1, 4, 5, 6} : Set Cardinal) ∉ IClass ∧
      ({1, 4, 5, 6} : Set Cardinal) ∈ FClass ∧
      ({1, 4, 5, 6} : Set Cardinal) ∈ CClass ∧
      ({1, 4, 5, 6} : Set Cardinal) ∈ RClass := by
  have hnot := notMem_I1_and_I_of_two_notMem (M := {1, 4, 5, 6})
    (isBoundedRange_of_subset_seven (by rintro c (rfl | rfl | rfl | rfl) <;> norm_num))
    (by simp)
  have hFCR := mem_F_C_R one_four_five_six_mem_FClass
  exact ⟨hnot.1, hnot.2, hFCR.1, hFCR.2.1, hFCR.2.2⟩

/-- `{1, 2, 3, 4, 6}` belongs to all six classes `I1Class`, `IClass`, `FClass`, `CClass`,
`CvClass`, and `RClass`. -/
theorem summary_row_12346 :
    ({1, 2, 3, 4, 6} : Set Cardinal) ∈ I1Class ∧
      ({1, 2, 3, 4, 6} : Set Cardinal) ∈ IClass ∧
      ({1, 2, 3, 4, 6} : Set Cardinal) ∈ FClass ∧
      ({1, 2, 3, 4, 6} : Set Cardinal) ∈ CClass ∧
      ({1, 2, 3, 4, 6} : Set Cardinal) ∈ CvClass ∧
      ({1, 2, 3, 4, 6} : Set Cardinal) ∈ RClass :=
  ⟨one_two_three_four_six_mem_I1Class,
    one_two_three_four_six_mem_IClass,
    one_two_three_four_six_mem_FClass,
    FClass_subset_CClass one_two_three_four_six_mem_FClass,
    one_two_three_four_six_mem_CvClass,
    mem_RClass_iff.mpr (Or.inr (Or.inr (Or.inr one_two_three_four_six_mem_FClass)))⟩

/-- Classification of `{1, 2, 3, 5, 6}`: excluded from `I1Class`. -/
theorem summary_row_12356 : ({1, 2, 3, 5, 6} : Set Cardinal) ∉ I1Class :=
  set_12356_notMem_I1Class

/-- Classification of `{1, 2, 4, 5, 6}`: `∉ I1Class` and `∈ FClass, CClass, RClass`. -/
theorem summary_row_12456 :
    ({1, 2, 4, 5, 6} : Set Cardinal) ∉ I1Class ∧
      ({1, 2, 4, 5, 6} : Set Cardinal) ∈ FClass ∧
      ({1, 2, 4, 5, 6} : Set Cardinal) ∈ CClass ∧
      ({1, 2, 4, 5, 6} : Set Cardinal) ∈ RClass := by
  have hFCR := mem_F_C_R one_two_four_five_six_mem_FClass
  exact ⟨set_12456_notMem_I1Class, hFCR.1, hFCR.2.1, hFCR.2.2⟩

/-- Classification of `{1, 3, 4, 5, 6}`: `∉ I1Class`, `∉ IClass`, and `∈ FClass, CClass, RClass`. -/
theorem summary_row_13456 :
    ({1, 3, 4, 5, 6} : Set Cardinal) ∉ I1Class ∧
      ({1, 3, 4, 5, 6} : Set Cardinal) ∉ IClass ∧
      ({1, 3, 4, 5, 6} : Set Cardinal) ∈ FClass ∧
      ({1, 3, 4, 5, 6} : Set Cardinal) ∈ CClass ∧
      ({1, 3, 4, 5, 6} : Set Cardinal) ∈ RClass := by
  have hnot := notMem_I1_and_I_of_two_notMem (M := {1, 3, 4, 5, 6})
    (isBoundedRange_of_subset_seven (by rintro c (rfl | rfl | rfl | rfl | rfl) <;> norm_num))
    (by simp)
  have hFCR := mem_F_C_R one_three_four_five_six_mem_FClass
  exact ⟨hnot.1, hnot.2, hFCR.1, hFCR.2.1, hFCR.2.2⟩

/-- `{1, 2, 3, 4, 5, 6}` belongs to all six classes `I1Class`, `IClass`, `FClass`, `CClass`,
`CvClass`, and `RClass`. -/
theorem summary_row_123456 :
    ({1, 2, 3, 4, 5, 6} : Set Cardinal) ∈ I1Class ∧
      ({1, 2, 3, 4, 5, 6} : Set Cardinal) ∈ IClass ∧
      ({1, 2, 3, 4, 5, 6} : Set Cardinal) ∈ FClass ∧
      ({1, 2, 3, 4, 5, 6} : Set Cardinal) ∈ CClass ∧
      ({1, 2, 3, 4, 5, 6} : Set Cardinal) ∈ CvClass ∧
      ({1, 2, 3, 4, 5, 6} : Set Cardinal) ∈ RClass :=
  ⟨one_two_three_four_five_six_mem_I1Class,
    I1Class_subset_IClass one_two_three_four_five_six_mem_I1Class,
    one_two_three_four_five_six_mem_FClass,
    FClass_subset_CClass one_two_three_four_five_six_mem_FClass,
    one_two_three_four_five_six_mem_CvClass,
    mem_RClass_iff.mpr (Or.inr (Or.inr (Or.inr one_two_three_four_five_six_mem_FClass)))⟩

/-- Classification of `{1, 3, 5, 7}`: `∉ I1Class`, `∉ IClass`, and `∈ FClass, CClass, RClass`. -/
theorem summary_row_1357 :
    ({1, 3, 5, 7} : Set Cardinal) ∉ I1Class ∧
      ({1, 3, 5, 7} : Set Cardinal) ∉ IClass ∧
      ({1, 3, 5, 7} : Set Cardinal) ∈ FClass ∧
      ({1, 3, 5, 7} : Set Cardinal) ∈ CClass ∧
      ({1, 3, 5, 7} : Set Cardinal) ∈ RClass := by
  have hnot := notMem_I1_and_I_of_two_notMem (M := {1, 3, 5, 7})
    (isBoundedRange_of_subset_seven (by rintro c (rfl | rfl | rfl | rfl) <;> norm_num))
    (by simp)
  have hFCR := mem_F_C_R one_three_five_seven_mem_FClass
  exact ⟨hnot.1, hnot.2, hFCR.1, hFCR.2.1, hFCR.2.2⟩

end

end Papers.arxiv_2508_13016
