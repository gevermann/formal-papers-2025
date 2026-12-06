module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Hanke and Otmar Scherzer,
   "Addendum on data driven regularization by projection", arXiv:2508.07709 (v1),
   https://arxiv.org/abs/2508.07709. Original paper copyright (c) 2025 Martin Hanke and
   Otmar Scherzer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2508_07709.Appendix
import Mathlib.Tactic.Module

/-!
# Concrete Rank-Sharpness Examples and Affine-Subspace Dichotomy Witness

Concrete low-dimensional examples and dichotomy witness from Martin Hanke and Otmar Scherzer,
*Addendum on data driven regularization by projection* (`arXiv:2508.07709v1`), verified under
standard Lean axioms:

- **Two-sample dichotomy witness (Figure 1, `p = n = 2`, `p' = 1`)**:
  `exists_two_independent_samples_dichotomy_witness` in `EuclideanSpace ℝ (Fin 2)`.
- **Example A.1 (`p = 2`, `p' = 1 = p - 1`)**: `exampleA1Sample` in
  `EuclideanSpace ℝ (Fin 3)` with `x₀ = e₀`, `x₁ = e₁`, and `x₂ = 5 • e₁ - 4 • e₀`.
- **Example A.2 (`p = 2`, `p' = 2 = p` with `sampleMean ≠ 0`)**:
  `exampleA2Sample` in `EuclideanSpace ℝ (Fin 3)` with `x₀ = e₀`, `x₁ = e₁`, and
  `x₂ = 2 • (e₁ + e₀)`.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2508_07709

/-! ### 1. Two-Sample Affine-Subspace Dichotomy Witness (Figure 1) -/

/-- Concrete two-dimensional witness for `two_independent_samples_dichotomy`: two linearly
independent vectors in `EuclideanSpace ℝ (Fin 2)` have non-vanishing sample mean,
`covarianceRank x = 1`, `sampleRank x = 2`, and `empiricalAffineSubspace x` as a proper affine
subset of `colSpan x`. -/
theorem exists_two_independent_samples_dichotomy_witness :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 2),
      sampleMean x ≠ 0 ∧
      LinearIndependent ℝ x ∧
      covarianceRank x = 1 ∧
      sampleRank x = 2 ∧
      (empiricalAffineSubspace x : Set (EuclideanSpace ℝ (Fin 2))) ⊂
        (HilbertQuasimatrix.colSpan x : Set (EuclideanSpace ℝ (Fin 2))) := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2)
    | 0 => EuclideanSpace.single 0 1
    | 1 => EuclideanSpace.single 1 1
  have hx : LinearIndependent ℝ x := (orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [x, EuclideanSpace.inner_single_left]).linearIndependent
  have hmean : sampleMean x ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [sampleMean_def, Fin.sum_univ_two] at hcoord
    simp [x] at hcoord
  obtain ⟨hsamp, hcov, _, hssub⟩ := two_independent_samples_dichotomy hx
  exact ⟨x, hmean, hx, hcov, hsamp, hssub⟩

/-! ### 2. Concrete Rank-Sharpness Examples (Examples A.1 and A.2) -/

section ConcreteExamples

private noncomputable def stdPlanePair : Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1

private lemma orthonormal_stdPlanePair : Orthonormal ℝ stdPlanePair :=
  orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [stdPlanePair, EuclideanSpace.inner_single_left]

private lemma sampleRank_eq_two_of_stdPlanePair {x : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hx0 : x 0 = EuclideanSpace.single 0 1) (hx1 : x 1 = EuclideanSpace.single 1 1)
    (hx2 : x 2 ∈ Submodule.span ℝ (Set.range stdPlanePair)) :
    sampleRank x = 2 := by
  have hspan : HilbertQuasimatrix.colSpan x = Submodule.span ℝ (Set.range stdPlanePair) := by
    rw [HilbertQuasimatrix.colSpan_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact hx0 ▸ Submodule.subset_span ⟨0, rfl⟩
      · exact hx1 ▸ Submodule.subset_span ⟨1, rfl⟩
      · exact hx2
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> exact Submodule.subset_span ⟨_, by first | exact hx0 | exact hx1⟩
  rw [sampleRank_def, hspan,
    finrank_span_eq_card orthonormal_stdPlanePair.linearIndependent, Fintype.card_fin]

/-- Three-vector sample in `EuclideanSpace ℝ (Fin 3)` with `x₀ = e₀`, `x₁ = e₁`, and
`x₂ = 5 • e₁ - 4 • e₀`, attaining `covarianceRank = 1 = sampleRank - 1`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleA1Sample : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1
  | 2 => (5 : ℝ) • EuclideanSpace.single 1 1 - (4 : ℝ) • EuclideanSpace.single 0 1

@[simp, grind =]
theorem exampleA1Sample_zero : exampleA1Sample 0 = EuclideanSpace.single 0 1 := by rfl

@[simp, grind =]
theorem exampleA1Sample_one : exampleA1Sample 1 = EuclideanSpace.single 1 1 := by rfl

theorem exampleA1Sample_two :
    exampleA1Sample 2 = (5 : ℝ) • exampleA1Sample 1 - (4 : ℝ) • exampleA1Sample 0 := by rfl

/-- The sample `exampleA1Sample` spans a two-dimensional subspace (`sampleRank = 2`). -/
theorem sampleRank_exampleA1Sample : sampleRank exampleA1Sample = 2 := by
  refine sampleRank_eq_two_of_stdPlanePair exampleA1Sample_zero exampleA1Sample_one ?_
  rw [exampleA1Sample_two, exampleA1Sample_zero, exampleA1Sample_one]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

/-- The sample mean of `exampleA1Sample` is `2 • x₁ - x₀`. -/
theorem sampleMean_exampleA1Sample :
    sampleMean exampleA1Sample = (2 : ℝ) • exampleA1Sample 1 - exampleA1Sample 0 := by
  ext i
  rw [sampleMean_def, Fin.sum_univ_three, exampleA1Sample_zero, exampleA1Sample_one,
    exampleA1Sample_two, exampleA1Sample_zero, exampleA1Sample_one]
  fin_cases i <;> simp <;> norm_num

/-- First centered vector of `exampleA1Sample`: `x₀ - x̄ = 2 • (x₀ - x₁)`. -/
theorem centeredSample_exampleA1Sample_zero :
    centeredSample exampleA1Sample 0 = (2 : ℝ) • (exampleA1Sample 0 - exampleA1Sample 1) := by
  rw [centeredSample_apply, sampleMean_exampleA1Sample]; module

/-- Second centered vector of `exampleA1Sample`: `x₁ - x̄ = x₀ - x₁`. -/
theorem centeredSample_exampleA1Sample_one :
    centeredSample exampleA1Sample 1 = exampleA1Sample 0 - exampleA1Sample 1 := by
  rw [centeredSample_apply, sampleMean_exampleA1Sample]; module

/-- Third centered vector of `exampleA1Sample`: `x₂ - x̄ = 3 • (x₁ - x₀)`. -/
theorem centeredSample_exampleA1Sample_two :
    centeredSample exampleA1Sample 2 = (3 : ℝ) • (exampleA1Sample 1 - exampleA1Sample 0) := by
  rw [centeredSample_apply, exampleA1Sample_two, sampleMean_exampleA1Sample]; module

/-- All centered vectors of `exampleA1Sample` are collinear, spanning `ℝ ∙ (x₀ - x₁)`. -/
theorem centeredSubspace_exampleA1Sample :
    centeredSubspace exampleA1Sample =
      Submodule.span ℝ {exampleA1Sample 0 - exampleA1Sample 1} := by
  refine le_antisymm ?_ ?_
  · rw [centeredSubspace_eq_span, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · rw [Fin.zero_eta, centeredSample_exampleA1Sample_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Fin.mk_one, centeredSample_exampleA1Sample_one]
      exact Submodule.mem_span_singleton_self _
    · change centeredSample exampleA1Sample 2 ∈ _
      rw [centeredSample_exampleA1Sample_two,
        show (3 : ℝ) • (exampleA1Sample 1 - exampleA1Sample 0) =
          (-3 : ℝ) • (exampleA1Sample 0 - exampleA1Sample 1) by module]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem, ← centeredSample_exampleA1Sample_one]
    exact mem_centeredSubspace_centeredSample exampleA1Sample 1

/-- The sample covariance operator of `exampleA1Sample` has rank `1` (`= sampleRank - 1`). -/
theorem covarianceRank_exampleA1Sample : covarianceRank exampleA1Sample = 1 := by
  have hne : exampleA1Sample 0 - exampleA1Sample 1 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp at h0
  rw [covarianceRank_eq_finrank_centeredSubspace (by decide : 1 ≤ 3),
    centeredSubspace_exampleA1Sample, finrank_span_singleton hne]

/-- In `exampleA1Sample`, `covarianceRank = sampleRank - 1`. -/
theorem covarianceRank_exampleA1Sample_eq_sampleRank_sub_one :
    covarianceRank exampleA1Sample = sampleRank exampleA1Sample - 1 := by
  rw [covarianceRank_exampleA1Sample, sampleRank_exampleA1Sample]

/-- Three-vector sample in `EuclideanSpace ℝ (Fin 3)` with `x₀ = e₀`, `x₁ = e₁`, and
`x₂ = 2 • (e₁ + e₀)`, attaining `covarianceRank = 2 = sampleRank` despite `sampleMean ≠ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleA2Sample : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1
  | 2 => (2 : ℝ) • (EuclideanSpace.single 1 1 + EuclideanSpace.single 0 1)

@[simp, grind =]
theorem exampleA2Sample_zero : exampleA2Sample 0 = EuclideanSpace.single 0 1 := by rfl

@[simp, grind =]
theorem exampleA2Sample_one : exampleA2Sample 1 = EuclideanSpace.single 1 1 := by rfl

theorem exampleA2Sample_two :
    exampleA2Sample 2 = (2 : ℝ) • (exampleA2Sample 1 + exampleA2Sample 0) := by rfl

/-- The sample `exampleA2Sample` spans a two-dimensional subspace (`sampleRank = 2`). -/
theorem sampleRank_exampleA2Sample : sampleRank exampleA2Sample = 2 := by
  refine sampleRank_eq_two_of_stdPlanePair exampleA2Sample_zero exampleA2Sample_one ?_
  rw [exampleA2Sample_two, exampleA2Sample_zero, exampleA2Sample_one]
  exact Submodule.smul_mem _ _
    (Submodule.add_mem _ (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨0, rfl⟩))

/-- The sample mean of `exampleA2Sample` is `x₁ + x₀`. -/
theorem sampleMean_exampleA2Sample :
    sampleMean exampleA2Sample = exampleA2Sample 1 + exampleA2Sample 0 := by
  ext i
  rw [sampleMean_def, Fin.sum_univ_three, exampleA2Sample_zero, exampleA2Sample_one,
    exampleA2Sample_two, exampleA2Sample_zero, exampleA2Sample_one]
  fin_cases i <;> simp <;> norm_num

/-- The sample mean of `exampleA2Sample` is nonzero. -/
theorem sampleMean_exampleA2Sample_ne_zero : sampleMean exampleA2Sample ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
    (sampleMean_exampleA2Sample.symm.trans h)
  simp at h0

/-- First centered vector of `exampleA2Sample`: `x₀ - x̄ = -x₁`. -/
theorem centeredSample_exampleA2Sample_zero :
    centeredSample exampleA2Sample 0 = -exampleA2Sample 1 := by
  rw [centeredSample_apply, sampleMean_exampleA2Sample]; module

/-- Second centered vector of `exampleA2Sample`: `x₁ - x̄ = -x₀`. -/
theorem centeredSample_exampleA2Sample_one :
    centeredSample exampleA2Sample 1 = -exampleA2Sample 0 := by
  rw [centeredSample_apply, sampleMean_exampleA2Sample]; module

/-- The first two centered vectors `x₀ - x̄ = -x₁` and `x₁ - x̄ = -x₀` of `exampleA2Sample` are
linearly independent. -/
theorem linearIndependent_centeredSample_exampleA2Sample_pair :
    LinearIndependent ℝ (fun i : Fin 2 ↦ centeredSample exampleA2Sample i.castSucc) := by
  refine (orthonormal_iff_ite.mpr fun i j ↦ ?_).linearIndependent
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one,
      centeredSample_exampleA2Sample_zero, centeredSample_exampleA2Sample_one] <;>
    simp [EuclideanSpace.inner_single_left]

/-- The sample covariance operator of `exampleA2Sample` has rank `2` (`= sampleRank`). -/
theorem covarianceRank_exampleA2Sample : covarianceRank exampleA2Sample = 2 := by
  have hmem : sampleMean exampleA2Sample ∈ centeredSubspace exampleA2Sample := by
    have hsum : sampleMean exampleA2Sample =
        -centeredSample exampleA2Sample 0 - centeredSample exampleA2Sample 1 := by
      rw [sampleMean_exampleA2Sample, centeredSample_exampleA2Sample_zero,
        centeredSample_exampleA2Sample_one]; module
    rw [hsum]
    exact Submodule.sub_mem _
      (Submodule.neg_mem _ (mem_centeredSubspace_centeredSample exampleA2Sample 0))
      (mem_centeredSubspace_centeredSample exampleA2Sample 1)
  rw [(covarianceRank_eq_sampleRank_iff (by decide : 1 ≤ 3)).mpr hmem, sampleRank_exampleA2Sample]

/-- In `exampleA2Sample`, `covarianceRank = sampleRank` even though `sampleMean ≠ 0`. -/
theorem covarianceRank_exampleA2Sample_eq_sampleRank :
    covarianceRank exampleA2Sample = sampleRank exampleA2Sample := by
  rw [covarianceRank_exampleA2Sample, sampleRank_exampleA2Sample]

end ConcreteExamples

end Papers.arxiv_2508_07709
