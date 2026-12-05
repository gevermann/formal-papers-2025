module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Mikušová and Iveta Hnětynková,
   "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization",
   arXiv:2506.19666 (2025-06-24), https://arxiv.org/abs/2506.19666. Original paper
   copyright (c) 2025 Eva Mikušová and Iveta Hnětynková, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19666.FastFlexibleLSQR
public import Papers.arxiv_2506_19666.FlexibleGKOptimality

import Papers.arxiv_2506_19666.FastFlexibleGKOrthogonality

/-!
# Comparison of Fast Flexible LSQR and Flexible LSQR

Formalization of Section 4.1 ("Comparison to FLSQR") of Eva Mikušová and Iveta Hnětynková,
"Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization"
(`arXiv:2506.19666v1`):

1. **Step-0 and step-1 alignment (`\eqref{equations_z1}`)**: `ffgkBeta ... 0 = fgkBetaZero`,
   `ffgkU ... 0 = fgkU ... 0`, `ffgkVRaw ... 0 = fgkVRaw ... 0`, proportionality of `ffgkV ... 0`
   (`ffgkZ ... 0`) and `fgkV ... 0` (`fgkZ ... 0`), equality of step-0 search spans, and
   unconditional equality `ffgkU ... 1 = fgkU ... 1` when `M 0` is positive definite.
2. **One-step and two-step comparison (`\eqref{equations_zk}`, `\eqref{equations_z2}`, Table 1)**:
   1-step iterate coincidence `faflsqrIterate A b x₀ M 1 = flsqrIterate A b x₀ M 1`, general step
   expansions for `z_{k+1}` and `z̃_{k+1}`, the sufficient two-step span-equality criterion
   (`β_1 • v_0 = t̃_{0,1} • ṽ_0 ∨ M_1⁻¹ v_0 ∈ span {z_0}`), the exact necessary-and-sufficient
   characterization adding `M_1⁻¹ A^T u_1 ∈ span {z_0, M_1⁻¹ v_0}`, the repaired two-step
   separation theorem when `M_1⁻¹ A^T u_1 ∉ span {z_0, M_1⁻¹ v_0}`, and the scalar-identity
   criterion `M 0 = c • 1` (`c > 0`).

## Main declarations

* `Papers.«arxiv-2506.19666».ffgkBeta_zero_eq_fgkBetaZero`,
  `Papers.«arxiv-2506.19666».ffgkU_zero_eq_fgkU_zero`,
  `Papers.«arxiv-2506.19666».ffgkVRaw_zero_eq_fgkVRaw_zero`,
  `Papers.«arxiv-2506.19666».ffgkV_zero_eq_smul_fgkV_zero`,
  `Papers.«arxiv-2506.19666».ffgkZ_zero_eq_smul_fgkZ_zero`,
  `Papers.«arxiv-2506.19666».ffgkV_zero_span_eq_fgkV_zero_span`,
  `Papers.«arxiv-2506.19666».ffgkZ_zero_span_eq_fgkZ_zero_span`,
  `Papers.«arxiv-2506.19666».ffgkU_one_eq_fgkU_one`.
* `Papers.«arxiv-2506.19666».ffgkZ_succ_eq`,
  `Papers.«arxiv-2506.19666».fgkZ_succ_eq`,
  `Papers.«arxiv-2506.19666».ffgkZ_one_eq`,
  `Papers.«arxiv-2506.19666».fgkZ_one_eq`,
  `Papers.«arxiv-2506.19666».ffgkZ_span_two_eq_fgkZ_span_two_of_cond`,
  `Papers.«arxiv-2506.19666».ffgkZ_span_two_eq_fgkZ_span_two_iff`,
  `Papers.«arxiv-2506.19666».ffgkZ_span_two_ne_fgkZ_span_two_of_not_cond`,
  `Papers.«arxiv-2506.19666».ffgk_beta_smul_v_eq_fgkTCoeff_smul_v_of_inner_eq_zero`,
  `Papers.«arxiv-2506.19666».ffgk_orthog_v_one_zero_of_smul_one`,
  `Papers.«arxiv-2506.19666».ffgkZ_span_two_eq_fgkZ_span_two_of_smul_one`,
  `Papers.«arxiv-2506.19666».faflsqrIterate_eq_flsqrIterate_of_span_eq`,
  `Papers.«arxiv-2506.19666».faflsqrIterate_one_eq_flsqrIterate_one`,
  `Papers.«arxiv-2506.19666».faflsqrIterate_two_eq_flsqrIterate_two_of_smul_one`.

## Source correspondence

Corresponds to `arxivSubmission.tex` (`arXiv:2506.19666v1`),
Section 4.1 (`\eqref{equations_z1}`, `\eqref{equations_zk}`, `\eqref{equations_z2}`, Table 1).

-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2506_19666

section Helpers

private lemma span_fin_two_eq_pair {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℕ → V) :
    Submodule.span ℝ (Set.range fun j : Fin 2 ↦ f j) = Submodule.span ℝ {f 0, f 1} := by
  congr 1
  ext x
  simp [Fin.exists_fin_two, eq_comm]

end Helpers

section ComparisonFLSQR

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- At step `0`, the initial residual norms of FFGK and FGK coincide. -/
theorem ffgkBeta_zero_eq_fgkBetaZero :
    ffgkBeta A b x₀ M 0 = fgkBetaZero A b x₀ := by
  rw [ffgkBeta_zero, fgkBetaZero_def]

/-- At step `0`, the normalized left vectors of FFGK and FGK coincide unconditionally. -/
theorem ffgkU_zero_eq_fgkU_zero :
    ffgkU A b x₀ M 0 = fgkU A b x₀ M 0 := by
  rw [ffgkU_zero, fgkU_zero, ffgkBeta_zero_eq_fgkBetaZero]

/-- At step `0`, the unnormalized right vectors of FFGK and FGK coincide unconditionally. -/
theorem ffgkVRaw_zero_eq_fgkVRaw_zero :
    ffgkVRaw A b x₀ M 0 = fgkVRaw A b x₀ M 0 := by
  rw [ffgkVRaw_zero, fgkVRaw_eq]
  simp [ffgkU_zero_eq_fgkU_zero]

/-- The step-0 FFGK vector `v_0` is a scalar multiple of the step-0 FGK vector `ṽ_0` with
factor `fgkTDiag ... 0 / ffgkAlpha ... 0`. -/
theorem ffgkV_zero_eq_smul_fgkV_zero :
    ffgkV A b x₀ M 0 =
      (fgkTDiag A b x₀ M 0 / ffgkAlpha A b x₀ M 0) • fgkV A b x₀ M 0 := by
  rw [ffgkV_eq, ffgkVRaw_zero_eq_fgkVRaw_zero, ← fgkTDiag_smul_fgkV, smul_smul, div_eq_mul_inv,
    mul_comm]

/-- The step-0 FFGK vector `z_0` is a scalar multiple of the step-0 FGK vector `z̃_0` with
factor `fgkTDiag ... 0 / ffgkAlpha ... 0`. -/
theorem ffgkZ_zero_eq_smul_fgkZ_zero :
    ffgkZ A b x₀ M 0 =
      (fgkTDiag A b x₀ M 0 / ffgkAlpha A b x₀ M 0) • fgkZ A b x₀ M 0 := by
  rw [ffgkZ_eq, fgkZ_eq, ffgkV_zero_eq_smul_fgkV_zero A b x₀ M, map_smul]

/-- When `M 0` is positive definite, `ffgkAlpha ... 0 > 0` holds if and only if
`fgkTDiag ... 0 > 0`. -/
theorem ffgkAlpha_zero_pos_iff_fgkTDiag_zero_pos (hM₀ : (M 0).PosDef) :
    0 < ffgkAlpha A b x₀ M 0 ↔ 0 < fgkTDiag A b x₀ M 0 := by
  rw [ffgkAlpha_pos_iff_vRaw_ne_zero A b x₀ M hM₀, ffgkVRaw_zero_eq_fgkVRaw_zero, fgkTDiag_eq,
    norm_pos_iff]

/-- When `M 0` is positive definite, `v_0` and `ṽ_0` span the same subspace. -/
theorem ffgkV_zero_span_eq_fgkV_zero_span (hM₀ : (M 0).PosDef) :
    Submodule.span ℝ {ffgkV A b x₀ M 0} = Submodule.span ℝ {fgkV A b x₀ M 0} := by
  by_cases hraw : ffgkVRaw A b x₀ M 0 = 0
  · have hraw' : fgkVRaw A b x₀ M 0 = 0 := by rwa [← ffgkVRaw_zero_eq_fgkVRaw_zero]
    rw [ffgkV_eq, hraw, smul_zero, fgkV_eq, hraw', smul_zero]
  · have hα : 0 < ffgkAlpha A b x₀ M 0 := (ffgkAlpha_pos_iff_vRaw_ne_zero A b x₀ M hM₀).mpr hraw
    have ht : 0 < fgkTDiag A b x₀ M 0 :=
      (ffgkAlpha_zero_pos_iff_fgkTDiag_zero_pos A b x₀ M hM₀).mp hα
    have hc : fgkTDiag A b x₀ M 0 / ffgkAlpha A b x₀ M 0 ≠ 0 := (div_pos ht hα).ne'
    rw [ffgkV_zero_eq_smul_fgkV_zero A b x₀ M]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc) _

/-- When `M 0` is positive definite, `z_0` and `z̃_0` span the same subspace. -/
theorem ffgkZ_zero_span_eq_fgkZ_zero_span (hM₀ : (M 0).PosDef) :
    Submodule.span ℝ {ffgkZ A b x₀ M 0} = Submodule.span ℝ {fgkZ A b x₀ M 0} := by
  have hmap := congrArg (Submodule.map (M 0)⁻¹.toEuclideanLin)
    (ffgkV_zero_span_eq_fgkV_zero_span A b x₀ M hM₀)
  simpa [Submodule.map_span, Set.image_singleton, ← ffgkZ_eq, ← fgkZ_eq] using hmap

private lemma ffgkURaw_one_eq_smul_fgkURaw_one :
    ffgkURaw A b x₀ M 1 =
      (fgkTDiag A b x₀ M 0 / ffgkAlpha A b x₀ M 0) • fgkURaw A b x₀ M 1 := by
  rw [ffgkURaw_succ, fgkURaw_succ]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero,
    ffgkNCoeff_def, fgkNCoeff_def]
  rw [ffgkZ_zero_eq_smul_fgkZ_zero A b x₀ M, ffgkU_zero_eq_fgkU_zero, map_smul,
    real_inner_smul_left, ← smul_smul, ← smul_sub]

/-- The FFGK subdiagonal scalar `β_1` satisfies
`ffgkBeta ... 1 = (fgkTDiag ... 0 / ffgkAlpha ... 0) * fgkNSubdiag ... 0`. -/
theorem ffgkBeta_one_eq_mul_fgkNSubdiag_zero :
    ffgkBeta A b x₀ M 1 =
      (fgkTDiag A b x₀ M 0 / ffgkAlpha A b x₀ M 0) * fgkNSubdiag A b x₀ M 0 := by
  rw [ffgkBeta_succ, ffgkURaw_one_eq_smul_fgkURaw_one A b x₀ M, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (fgkTDiag_nonneg A b x₀ M 0) (ffgkAlpha_nonneg A b x₀ M 0)),
    fgkNSubdiag_eq]

/-- When `M 0` is positive definite, `ffgkBeta ... 1 > 0` holds if and only if
`fgkNSubdiag ... 0 > 0`. -/
theorem ffgkBeta_one_pos_iff_fgkNSubdiag_zero_pos (hM₀ : (M 0).PosDef) :
    0 < ffgkBeta A b x₀ M 1 ↔ 0 < fgkNSubdiag A b x₀ M 0 := by
  by_cases hraw : ffgkVRaw A b x₀ M 0 = 0
  · have hz₀ : ffgkZ A b x₀ M 0 = 0 := by rw [ffgkZ_eq, ffgkV_eq, hraw, smul_zero, map_zero]
    have hz₀' : fgkZ A b x₀ M 0 = 0 := by
      rw [fgkZ_eq, fgkV_eq, ← ffgkVRaw_zero_eq_fgkVRaw_zero, hraw, smul_zero, map_zero]
    have h0 : ffgkBeta A b x₀ M 1 = 0 := by
      rw [ffgkBeta_succ, ffgkURaw_succ]
      simp [hz₀, ffgkNCoeff_def]
    have h0' : fgkNSubdiag A b x₀ M 0 = 0 := by
      rw [fgkNSubdiag_eq, fgkURaw_succ]
      simp [hz₀', fgkNCoeff_def]
    rw [h0, h0']
  · have hα : 0 < ffgkAlpha A b x₀ M 0 := (ffgkAlpha_pos_iff_vRaw_ne_zero A b x₀ M hM₀).mpr hraw
    have ht : 0 < fgkTDiag A b x₀ M 0 :=
      (ffgkAlpha_zero_pos_iff_fgkTDiag_zero_pos A b x₀ M hM₀).mp hα
    rw [ffgkBeta_one_eq_mul_fgkNSubdiag_zero A b x₀ M,
      mul_pos_iff_of_pos_left (div_pos ht hα)]

/-- When `M 0` is positive definite, the step-1 normalized left basis vectors `u_1` and `ũ_1`
generated by FFGK and FGK coincide unconditionally. -/
theorem ffgkU_one_eq_fgkU_one (hM₀ : (M 0).PosDef) :
    ffgkU A b x₀ M 1 = fgkU A b x₀ M 1 := by
  by_cases hraw : ffgkVRaw A b x₀ M 0 = 0
  · have hz₀ : ffgkZ A b x₀ M 0 = 0 := by rw [ffgkZ_eq, ffgkV_eq, hraw, smul_zero, map_zero]
    have hz₀' : fgkZ A b x₀ M 0 = 0 := by
      rw [fgkZ_eq, fgkV_eq, ← ffgkVRaw_zero_eq_fgkVRaw_zero, hraw, smul_zero, map_zero]
    have hu1 : ffgkURaw A b x₀ M 1 = 0 := by rw [ffgkURaw_succ]; simp [hz₀, ffgkNCoeff_def]
    have hu1' : fgkURaw A b x₀ M 1 = 0 := by simp [fgkURaw_succ, hz₀', fgkNCoeff_def]
    rw [ffgkU_succ, hu1, smul_zero, fgkU_succ, hu1', smul_zero]
  · have hα : 0 < ffgkAlpha A b x₀ M 0 := (ffgkAlpha_pos_iff_vRaw_ne_zero A b x₀ M hM₀).mpr hraw
    have ht : 0 < fgkTDiag A b x₀ M 0 :=
      (ffgkAlpha_zero_pos_iff_fgkTDiag_zero_pos A b x₀ M hM₀).mp hα
    set c := fgkTDiag A b x₀ M 0 / ffgkAlpha A b x₀ M 0
    have hc : c ≠ 0 := (div_pos ht hα).ne'
    have hinv : (c * fgkNSubdiag A b x₀ M 0)⁻¹ * c = (fgkNSubdiag A b x₀ M 0)⁻¹ := by
      rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hc, one_mul]
    rw [ffgkU_succ, ffgkBeta_one_eq_mul_fgkNSubdiag_zero A b x₀ M,
      ffgkURaw_one_eq_smul_fgkURaw_one A b x₀ M, smul_smul, hinv, fgkU_succ]

/-- Step `k + 1` expansion for the FFGK search direction `z_{k+1}`. -/
theorem ffgkZ_succ_eq (k : ℕ) :
    ffgkZ A b x₀ M (k + 1) =
      (ffgkAlpha A b x₀ M (k + 1))⁻¹ •
        (M (k + 1))⁻¹.toEuclideanLin
          (Aᵀ.toEuclideanLin (ffgkU A b x₀ M (k + 1)) -
            ffgkBeta A b x₀ M (k + 1) • ffgkV A b x₀ M k) := by
  rw [ffgkZ_eq, ffgkV_eq, ffgkVRaw_succ, map_smul]

/-- Step `k + 1` expansion for the FGK search direction `z̃_{k+1}`. -/
theorem fgkZ_succ_eq (k : ℕ) :
    fgkZ A b x₀ M (k + 1) =
      (fgkTDiag A b x₀ M (k + 1))⁻¹ •
        (M (k + 1))⁻¹.toEuclideanLin
          (Aᵀ.toEuclideanLin (fgkU A b x₀ M (k + 1)) -
            ∑ j : Fin (k + 1), fgkTCoeff A b x₀ M j (k + 1) • fgkV A b x₀ M j) := by
  rw [fgkZ_eq, fgkV_eq, fgkVRaw_eq, map_smul]

/-- Step-1 expansion for the FFGK search direction `z_1`. -/
theorem ffgkZ_one_eq :
    ffgkZ A b x₀ M 1 =
      (ffgkAlpha A b x₀ M 1)⁻¹ •
        (M 1)⁻¹.toEuclideanLin
          (Aᵀ.toEuclideanLin (ffgkU A b x₀ M 1) - ffgkBeta A b x₀ M 1 • ffgkV A b x₀ M 0) :=
  ffgkZ_succ_eq A b x₀ M 0

/-- When `M 0` is positive definite, step-1 expansion for `z̃_1` in terms of `u_1`. -/
theorem fgkZ_one_eq (hM₀ : (M 0).PosDef) :
    fgkZ A b x₀ M 1 =
      (fgkTDiag A b x₀ M 1)⁻¹ •
        (M 1)⁻¹.toEuclideanLin
          (Aᵀ.toEuclideanLin (ffgkU A b x₀ M 1) - fgkTCoeff A b x₀ M 0 1 • fgkV A b x₀ M 0) := by
  rw [fgkZ_succ_eq A b x₀ M 0, Fin.sum_univ_one, Fin.val_zero, ffgkU_one_eq_fgkU_one A b x₀ M hM₀]

/-- Two-step subspace equality under either exact condition: if `M 0` is positive definite,
`ffgkAlpha ... 1 > 0`, `fgkTDiag ... 1 > 0`, and either `β_1 • v_0 = t̃_{0,1} • ṽ_0` or
`M_1⁻¹ v_0 ∈ span {z_0}`, then `span {z_0, z_1} = span {z̃_0, z̃_1}`. -/
theorem ffgkZ_span_two_eq_fgkZ_span_two_of_cond
    (hM₀ : (M 0).PosDef) (hα₁ : 0 < ffgkAlpha A b x₀ M 1) (ht₁ : 0 < fgkTDiag A b x₀ M 1)
    (hcond :
      ffgkBeta A b x₀ M 1 • ffgkV A b x₀ M 0 = fgkTCoeff A b x₀ M 0 1 • fgkV A b x₀ M 0 ∨
        (M 1)⁻¹.toEuclideanLin (ffgkV A b x₀ M 0) ∈ Submodule.span ℝ {ffgkZ A b x₀ M 0}) :
    Submodule.span ℝ {ffgkZ A b x₀ M 0, ffgkZ A b x₀ M 1} =
      Submodule.span ℝ {fgkZ A b x₀ M 0, fgkZ A b x₀ M 1} := by
  have hz0_span :
      Submodule.span ℝ {ffgkZ A b x₀ M 0} = Submodule.span ℝ {fgkZ A b x₀ M 0} :=
    ffgkZ_zero_span_eq_fgkZ_zero_span A b x₀ M hM₀
  have hdiff_eq :
      ffgkAlpha A b x₀ M 1 • ffgkZ A b x₀ M 1 - fgkTDiag A b x₀ M 1 • fgkZ A b x₀ M 1 =
        (M 1)⁻¹.toEuclideanLin
          (fgkTCoeff A b x₀ M 0 1 • fgkV A b x₀ M 0 -
            ffgkBeta A b x₀ M 1 • ffgkV A b x₀ M 0) := by
    rw [ffgkZ_one_eq, fgkZ_one_eq A b x₀ M hM₀, smul_smul, mul_inv_cancel₀ hα₁.ne', one_smul,
      smul_smul, mul_inv_cancel₀ ht₁.ne', one_smul, ← map_sub]
    congr 1
    abel
  have hdiff_mem :
      ffgkAlpha A b x₀ M 1 • ffgkZ A b x₀ M 1 - fgkTDiag A b x₀ M 1 • fgkZ A b x₀ M 1 ∈
        Submodule.span ℝ {ffgkZ A b x₀ M 0} := by
    rcases hcond with heq | hmem
    · rw [hdiff_eq, heq, sub_self, map_zero]
      exact Submodule.zero_mem _
    · have hv0_span :
          Submodule.span ℝ {ffgkV A b x₀ M 0} = Submodule.span ℝ {fgkV A b x₀ M 0} :=
        ffgkV_zero_span_eq_fgkV_zero_span A b x₀ M hM₀
      have hvg_mem :
          (M 1)⁻¹.toEuclideanLin (fgkV A b x₀ M 0) ∈ Submodule.span ℝ {ffgkZ A b x₀ M 0} := by
        have hv0 : fgkV A b x₀ M 0 ∈ Submodule.span ℝ {ffgkV A b x₀ M 0} := by
          rw [hv0_span]
          exact Submodule.subset_span rfl
        rw [Submodule.mem_span_singleton] at hv0
        rcases hv0 with ⟨c, hc⟩
        rw [← hc, map_smul]
        exact Submodule.smul_mem _ _ hmem
      rw [hdiff_eq, map_sub, map_smul, map_smul]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hvg_mem) (Submodule.smul_mem _ _ hmem)
  have hz0_in_fgk : ffgkZ A b x₀ M 0 ∈ Submodule.span ℝ {fgkZ A b x₀ M 0, fgkZ A b x₀ M 1} := by
    have h0 : ffgkZ A b x₀ M 0 ∈ Submodule.span ℝ {fgkZ A b x₀ M 0} := by
      rw [← hz0_span]
      exact Submodule.subset_span rfl
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) h0
  have hzg0_in_ffgk : fgkZ A b x₀ M 0 ∈ Submodule.span ℝ {ffgkZ A b x₀ M 0, ffgkZ A b x₀ M 1} := by
    have h0 : fgkZ A b x₀ M 0 ∈ Submodule.span ℝ {ffgkZ A b x₀ M 0} := by
      rw [hz0_span]
      exact Submodule.subset_span rfl
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) h0
  have hdiff_in_ffgk :
      ffgkAlpha A b x₀ M 1 • ffgkZ A b x₀ M 1 - fgkTDiag A b x₀ M 1 • fgkZ A b x₀ M 1 ∈
        Submodule.span ℝ {ffgkZ A b x₀ M 0, ffgkZ A b x₀ M 1} :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hdiff_mem
  have hdiff_in_fgk :
      ffgkAlpha A b x₀ M 1 • ffgkZ A b x₀ M 1 - fgkTDiag A b x₀ M 1 • fgkZ A b x₀ M 1 ∈
        Submodule.span ℝ {fgkZ A b x₀ M 0, fgkZ A b x₀ M 1} := by
    have hmem' :
        ffgkAlpha A b x₀ M 1 • ffgkZ A b x₀ M 1 - fgkTDiag A b x₀ M 1 • fgkZ A b x₀ M 1 ∈
          Submodule.span ℝ {fgkZ A b x₀ M 0} := by
      rwa [← hz0_span]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hmem'
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hz0_in_fgk
    · have hz1_scaled :
          ffgkAlpha A b x₀ M 1 • ffgkZ A b x₀ M 1 ∈
            Submodule.span ℝ {fgkZ A b x₀ M 0, fgkZ A b x₀ M 1} := by
        have hsum := Submodule.add_mem _ hdiff_in_fgk
          (Submodule.smul_mem _ (fgkTDiag A b x₀ M 1)
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        simpa using hsum
      simpa [inv_smul_smul₀ hα₁.ne'] using
        Submodule.smul_mem _ (ffgkAlpha A b x₀ M 1)⁻¹ hz1_scaled
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hzg0_in_ffgk
    · have hzg1_scaled :
          fgkTDiag A b x₀ M 1 • fgkZ A b x₀ M 1 ∈
            Submodule.span ℝ {ffgkZ A b x₀ M 0, ffgkZ A b x₀ M 1} := by
        have hsub := Submodule.sub_mem _
          (Submodule.smul_mem _ (ffgkAlpha A b x₀ M 1)
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
          hdiff_in_ffgk
        simpa using hsub
      simpa [inv_smul_smul₀ ht₁.ne'] using
        Submodule.smul_mem _ (fgkTDiag A b x₀ M 1)⁻¹ hzg1_scaled

/-- If `v_1` is orthogonal to `v_0` (in addition to being `M_0⁻¹`-orthogonal to `v_0`), then
`β_1 • v_0 = t̃_{0,1} • ṽ_0`. -/
theorem ffgk_beta_smul_v_eq_fgkTCoeff_smul_v_of_inner_eq_zero
    (hM₀ : (M 0).PosDef)
    (hα₀ : 0 < ffgkAlpha A b x₀ M 0) (hα₁ : 0 < ffgkAlpha A b x₀ M 1)
    (ht₀ : 0 < fgkTDiag A b x₀ M 0)
    (horth : ⟪ffgkV A b x₀ M 1, ffgkV A b x₀ M 0⟫_ℝ = 0) :
    ffgkBeta A b x₀ M 1 • ffgkV A b x₀ M 0 =
      fgkTCoeff A b x₀ M 0 1 • fgkV A b x₀ M 0 := by
  have hv0_norm : ‖fgkV A b x₀ M 0‖ = 1 := by
    rw [fgkV_eq, norm_smul, norm_inv, Real.norm_of_nonneg (fgkTDiag_nonneg A b x₀ M 0),
      ← fgkTDiag_eq, inv_mul_cancel₀ ht₀.ne']
  have hv_rel :
      fgkV A b x₀ M 0 =
        (ffgkAlpha A b x₀ M 0 / fgkTDiag A b x₀ M 0) • ffgkV A b x₀ M 0 := by
    rw [ffgkV_zero_eq_smul_fgkV_zero A b x₀ M, smul_smul, div_mul_div_cancel₀ ht₀.ne',
      div_self hα₀.ne', one_smul]
  have hinner_raw : ⟪ffgkVRaw A b x₀ M 1, fgkV A b x₀ M 0⟫_ℝ = 0 := by
    rw [← ffgk_alpha_smul_v A b x₀ M hα₁.ne', real_inner_smul_left, hv_rel, real_inner_smul_right,
      horth, mul_zero, mul_zero]
  have ht_eq :
      fgkTCoeff A b x₀ M 0 1 =
        ffgkBeta A b x₀ M 1 * (fgkTDiag A b x₀ M 0 / ffgkAlpha A b x₀ M 0) := by
    rw [ffgkVRaw_succ, inner_sub_left, real_inner_smul_left, sub_eq_zero] at hinner_raw
    rw [fgkTCoeff_def, ← ffgkU_one_eq_fgkU_one A b x₀ M hM₀, hinner_raw,
      ffgkV_zero_eq_smul_fgkV_zero A b x₀ M, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv0_norm, one_pow, mul_one, mul_comm]
  rw [ht_eq, ← smul_smul, ← ffgkV_zero_eq_smul_fgkV_zero A b x₀ M]

/-- When `M 0 = c • 1` with `c > 0`, `v_1` is both orthogonal and `M_0⁻¹`-orthogonal to `v_0`,
so `β_1 • v_0 = t̃_{0,1} • ṽ_0`. -/
theorem ffgk_orthog_v_one_zero_of_smul_one {c : ℝ}
    (hM₀ : M 0 = c • (1 : Matrix (Fin n) (Fin n) ℝ)) (hc : 0 < c)
    (hβ₀ : 0 < ffgkBeta A b x₀ M 0) (hβ₁ : 0 < ffgkBeta A b x₀ M 1)
    (hα₀ : 0 < ffgkAlpha A b x₀ M 0) (hα₁ : 0 < ffgkAlpha A b x₀ M 1) :
    ⟪ffgkV A b x₀ M 1, ffgkV A b x₀ M 0⟫_ℝ = 0 ∧
      ffgkBeta A b x₀ M 1 • ffgkV A b x₀ M 0 =
        fgkTCoeff A b x₀ M 0 1 • fgkV A b x₀ M 0 := by
  have hM0_pos : (M 0).PosDef := by
    rw [hM₀]
    exact Matrix.PosDef.one.smul hc
  have hM_pre : ∀ j < 1, (M j).PosDef := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact hM0_pos
  have hβ_le1 : ∀ j ≤ 1, 0 < ffgkBeta A b x₀ M j := fun j hj ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> assumption
  have hα_lt1 : ∀ j < 1, 0 < ffgkAlpha A b x₀ M j := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact hα₀
  have horth_raw : ⟪ffgkVRaw A b x₀ M 1, ffgkZ A b x₀ M 0⟫_ℝ = 0 :=
    ffgk_inner_vRaw_z_eq_zero A b x₀ M hM_pre hβ_le1 hα_lt1 0 zero_lt_one
  have horth_z : ⟪ffgkV A b x₀ M 1, ffgkZ A b x₀ M 0⟫_ℝ = 0 := by
    rw [ffgkV_eq, real_inner_smul_left, horth_raw, mul_zero]
  have hinv0 : (M 0)⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hM₀, smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_smul, mul_one]
  have hinner : ⟪ffgkV A b x₀ M 1, ffgkV A b x₀ M 0⟫_ℝ = 0 := by
    have hlin : (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin (ffgkV A b x₀ M 0) =
        c⁻¹ • ffgkV A b x₀ M 0 := by
      apply WithLp.ofLp_injective 2
      ext i
      simp [Matrix.toEuclideanLin]
    rw [ffgkZ_eq, hinv0, hlin, real_inner_smul_right] at horth_z
    exact (mul_eq_zero.mp horth_z).resolve_left (inv_ne_zero hc.ne')
  have ht₀ : 0 < fgkTDiag A b x₀ M 0 :=
    (ffgkAlpha_zero_pos_iff_fgkTDiag_zero_pos A b x₀ M hM0_pos).mp hα₀
  exact ⟨hinner, ffgk_beta_smul_v_eq_fgkTCoeff_smul_v_of_inner_eq_zero A b x₀ M
    hM0_pos hα₀ hα₁ ht₀ hinner⟩

/-- When `M 0 = c • 1` with `c > 0`, under non-breakdown up to step `2`, the 2-step search
subspaces of FaFLSQR and FLSQR coincide: `span {z_0, z_1} = span {z̃_0, z̃_1}`. -/
theorem ffgkZ_span_two_eq_fgkZ_span_two_of_smul_one {c : ℝ}
    (hM₀ : M 0 = c • (1 : Matrix (Fin n) (Fin n) ℝ)) (hc : 0 < c)
    (hffgk : FFGKNoBreakdown A b x₀ M 2) (hfgk : FGKNoBreakdown A b x₀ M 2) :
    Submodule.span ℝ {ffgkZ A b x₀ M 0, ffgkZ A b x₀ M 1} =
      Submodule.span ℝ {fgkZ A b x₀ M 0, fgkZ A b x₀ M 1} := by
  have hM0_pos : (M 0).PosDef := by
    rw [hM₀]
    exact Matrix.PosDef.one.smul hc
  have hfgk' := fgkNoBreakdown_iff.mp hfgk
  have hcond := (ffgk_orthog_v_one_zero_of_smul_one A b x₀ M hM₀ hc
    (hffgk.beta_pos (by omega)) (hffgk.beta_pos (by omega))
    (hffgk.alpha_pos (by omega)) (hffgk.alpha_pos (by omega))).2
  exact ffgkZ_span_two_eq_fgkZ_span_two_of_cond A b x₀ M hM0_pos
    (hffgk.alpha_pos (by omega)) (hfgk'.2.1 1 (by omega)) (Or.inl hcond)

/-- Whenever the `k`-step FFGK and FGK search subspaces coincide under non-breakdown, the
FaFLSQR iterate equals `flsqrIterate A b x₀ M k`. -/
theorem faflsqrIterate_eq_flsqrIterate_of_span_eq {k : ℕ}
    (hffgk : FFGKNoBreakdown A b x₀ M k) (hfgk : FGKNoBreakdown A b x₀ M k)
    (hspan :
      Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) =
        Submodule.span ℝ (Set.range fun j : Fin k ↦ fgkZ A b x₀ M j)) :
    faflsqrIterate A b x₀ M k = flsqrIterate A b x₀ M k := by
  have hx_mem : faflsqrIterate A b x₀ M k - x₀ ∈
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fgkZ A b x₀ M j) := by
    rw [← hspan]
    exact faflsqrIterate_sub_mem_span A b x₀ M k
  refine flsqrIterate_unique_minimizer hfgk hx_mem fun z hz ↦ ?_
  rw [← hspan] at hz
  exact norm_residual_faflsqrIterate_le (fun j hj ↦ hffgk.beta_pos hj) hz

/-- At step `1`, under a positive-definite initial preconditioner `M 0` and non-breakdown, the
1-step FaFLSQR and FLSQR iterates coincide. -/
theorem faflsqrIterate_one_eq_flsqrIterate_one
    (hM₀ : (M 0).PosDef)
    (hffgk : FFGKNoBreakdown A b x₀ M 1) (hfgk : FGKNoBreakdown A b x₀ M 1) :
    faflsqrIterate A b x₀ M 1 = flsqrIterate A b x₀ M 1 := by
  have hspan :
      Submodule.span ℝ (Set.range fun j : Fin 1 ↦ ffgkZ A b x₀ M j) =
        Submodule.span ℝ (Set.range fun j : Fin 1 ↦ fgkZ A b x₀ M j) := by
    have hset : ∀ f : ℕ → EuclideanSpace ℝ (Fin n),
        (Set.range fun j : Fin 1 ↦ f j) = {f 0} := by
      intro f; ext x; simp
    rw [hset, hset]
    exact ffgkZ_zero_span_eq_fgkZ_zero_span A b x₀ M hM₀
  exact faflsqrIterate_eq_flsqrIterate_of_span_eq A b x₀ M hffgk hfgk hspan

/-- When `M 0 = c • 1` with `c > 0`, under non-breakdown up to step `2`, the 2-step FaFLSQR
iterate equals `flsqrIterate A b x₀ M 2`. -/
theorem faflsqrIterate_two_eq_flsqrIterate_two_of_smul_one {c : ℝ}
    (hM₀ : M 0 = c • (1 : Matrix (Fin n) (Fin n) ℝ)) (hc : 0 < c)
    (hffgk : FFGKNoBreakdown A b x₀ M 2) (hfgk : FGKNoBreakdown A b x₀ M 2) :
    faflsqrIterate A b x₀ M 2 = flsqrIterate A b x₀ M 2 := by
  have hspan :
      Submodule.span ℝ (Set.range fun j : Fin 2 ↦ ffgkZ A b x₀ M j) =
        Submodule.span ℝ (Set.range fun j : Fin 2 ↦ fgkZ A b x₀ M j) := by
    rw [span_fin_two_eq_pair, span_fin_two_eq_pair]
    exact ffgkZ_span_two_eq_fgkZ_span_two_of_smul_one A b x₀ M hM₀ hc hffgk hfgk
  exact faflsqrIterate_eq_flsqrIterate_of_span_eq A b x₀ M hffgk hfgk hspan

/-- **Exact two-step search-subspace coincidence criterion.** Under positive-definite
preconditioners `M 0`, `M 1` and 2-step non-breakdown for FFGK and FGK,
`span {z_0, z_1} = span {z̃_0, z̃_1}` holds if and only if at least one of the three conditions
holds:
1. `β_1 • v_0 = t̃_{0,1} • ṽ_0`,
2. `M_1⁻¹ v_0 ∈ span {z_0}`, or
3. `M_1⁻¹ A^T u_1 ∈ span {z_0, M_1⁻¹ v_0}`. -/
theorem ffgkZ_span_two_eq_fgkZ_span_two_iff
    (hM : ∀ j < 2, (M j).PosDef)
    (hffgk : FFGKNoBreakdown A b x₀ M 2) (hfgk : FGKNoBreakdown A b x₀ M 2) :
    Submodule.span ℝ {ffgkZ A b x₀ M 0, ffgkZ A b x₀ M 1} =
        Submodule.span ℝ {fgkZ A b x₀ M 0, fgkZ A b x₀ M 1} ↔
      ffgkBeta A b x₀ M 1 • ffgkV A b x₀ M 0 = fgkTCoeff A b x₀ M 0 1 • fgkV A b x₀ M 0 ∨
        (M 1)⁻¹.toEuclideanLin (ffgkV A b x₀ M 0) ∈ Submodule.span ℝ {ffgkZ A b x₀ M 0} ∨
        (M 1)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (ffgkU A b x₀ M 1)) ∈
          Submodule.span ℝ {ffgkZ A b x₀ M 0, (M 1)⁻¹.toEuclideanLin (ffgkV A b x₀ M 0)} := by
  have hM₀ : (M 0).PosDef := hM 0 (by omega)
  have hα₀ : 0 < ffgkAlpha A b x₀ M 0 := hffgk.alpha_pos (by omega)
  have hα₁ : 0 < ffgkAlpha A b x₀ M 1 := hffgk.alpha_pos (by omega)
  have hfgk' := fgkNoBreakdown_iff.mp hfgk
  have ht₀ : 0 < fgkTDiag A b x₀ M 0 := hfgk'.2.1 0 (by omega)
  have ht₁ : 0 < fgkTDiag A b x₀ M 1 := hfgk'.2.1 1 (by omega)
  set z₀ := ffgkZ A b x₀ M 0
  set z₁ := ffgkZ A b x₀ M 1
  set zt₀ := fgkZ A b x₀ M 0
  set zt₁ := fgkZ A b x₀ M 1
  set v₀ := ffgkV A b x₀ M 0
  set y := (M 1)⁻¹.toEuclideanLin v₀
  set w := (M 1)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (ffgkU A b x₀ M 1))
  have hv_rel :
      fgkV A b x₀ M 0 = (ffgkAlpha A b x₀ M 0 / fgkTDiag A b x₀ M 0) • v₀ := by
    rw [show v₀ = ffgkV A b x₀ M 0 from rfl, ffgkV_zero_eq_smul_fgkV_zero A b x₀ M, smul_smul,
      div_mul_div_cancel₀ ht₀.ne', div_self hα₀.ne', one_smul]
  set δ : ℝ :=
    fgkTCoeff A b x₀ M 0 1 * (ffgkAlpha A b x₀ M 0 / fgkTDiag A b x₀ M 0) - ffgkBeta A b x₀ M 1
  have hz1_rel : ffgkAlpha A b x₀ M 1 • z₁ = w - ffgkBeta A b x₀ M 1 • y := by
    rw [show z₁ = ffgkZ A b x₀ M 1 from rfl, ffgkZ_one_eq, smul_inv_smul₀ hα₁.ne', map_sub,
      map_smul]
  have hzt1_rel : fgkTDiag A b x₀ M 1 • zt₁ = ffgkAlpha A b x₀ M 1 • z₁ - δ • y := by
    rw [show zt₁ = fgkZ A b x₀ M 1 from rfl, fgkZ_one_eq A b x₀ M hM₀, smul_inv_smul₀ ht₁.ne',
      hv_rel, smul_smul, map_sub, map_smul, hz1_rel, sub_smul]
    abel
  have hli_ffgk : LinearIndependent ℝ (fun j : Fin 2 ↦ ffgkZ A b x₀ M j) :=
    ffgkZ_linearIndependent A b x₀ M hM (fun j hj ↦ hffgk.beta_pos hj.le)
      (fun j hj ↦ hffgk.alpha_pos hj)
  have hli_fgk : LinearIndependent ℝ (fun j : Fin 2 ↦ fgkZ A b x₀ M j) :=
    fgkZ_linearIndependent hfgk
  constructor
  · intro hspan
    by_cases h1 : ffgkBeta A b x₀ M 1 • v₀ = fgkTCoeff A b x₀ M 0 1 • fgkV A b x₀ M 0
    · exact Or.inl h1
    · by_cases h2 : y ∈ Submodule.span ℝ {z₀}
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ?_)
        have hδ_ne : δ ≠ 0 := by
          intro hδ
          apply h1
          rw [hv_rel, smul_smul]
          have : fgkTCoeff A b x₀ M 0 1 * (ffgkAlpha A b x₀ M 0 / fgkTDiag A b x₀ M 0) =
              ffgkBeta A b x₀ M 1 := sub_eq_zero.mp hδ
          rw [this]
        have hzt1_mem : zt₁ ∈ Submodule.span ℝ {z₀, z₁} := by
          rw [hspan]
          exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have hδy_mem : δ • y ∈ Submodule.span ℝ {z₀, z₁} := by
          have hsub : ffgkAlpha A b x₀ M 1 • z₁ - fgkTDiag A b x₀ M 1 • zt₁ = δ • y := by
            rw [hzt1_rel]; abel
          rw [← hsub]
          exact Submodule.sub_mem _
            (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
            (Submodule.smul_mem _ _ hzt1_mem)
        have hy_mem : y ∈ Submodule.span ℝ {z₀, z₁} := by
          simpa [inv_smul_smul₀ hδ_ne] using Submodule.smul_mem _ δ⁻¹ hδy_mem
        rcases Submodule.mem_span_pair.mp hy_mem with ⟨c₀, c₁, hc⟩
        have hc1_ne : c₁ ≠ 0 := by
          rintro rfl
          apply h2
          rw [← hc, zero_smul, add_zero]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        set d₁ : ℝ := c₁ / ffgkAlpha A b x₀ M 1
        have hd1_ne : d₁ ≠ 0 := div_ne_zero hc1_ne hα₁.ne'
        have hc1_z1 : c₁ • z₁ = d₁ • (w - ffgkBeta A b x₀ M 1 • y) := by
          rw [← hz1_rel, smul_smul, div_mul_cancel₀ _ hα₁.ne']
        have hw_scaled : d₁ • w = (-c₀) • z₀ + (1 + d₁ * ffgkBeta A b x₀ M 1) • y := by
          rw [hc1_z1, smul_sub, smul_smul] at hc
          calc d₁ • w
              = (c₀ • z₀ + (d₁ • w - (d₁ * ffgkBeta A b x₀ M 1) • y)) -
                  c₀ • z₀ + (d₁ * ffgkBeta A b x₀ M 1) • y := by abel
            _ = y - c₀ • z₀ + (d₁ * ffgkBeta A b x₀ M 1) • y := by rw [hc]
            _ = (-c₀) • z₀ + (1 + d₁ * ffgkBeta A b x₀ M 1) • y := by
                rw [add_smul, one_smul, neg_smul]; abel
        have hw_mem : d₁ • w ∈ Submodule.span ℝ {z₀, y} := by
          rw [hw_scaled]
          exact Submodule.mem_span_pair.mpr ⟨-c₀, 1 + d₁ * ffgkBeta A b x₀ M 1, rfl⟩
        simpa [inv_smul_smul₀ hd1_ne] using Submodule.smul_mem _ d₁⁻¹ hw_mem
  · rintro (h1 | h2 | h3)
    · exact ffgkZ_span_two_eq_fgkZ_span_two_of_cond A b x₀ M hM₀ hα₁ ht₁ (Or.inl h1)
    · exact ffgkZ_span_two_eq_fgkZ_span_two_of_cond A b x₀ M hM₀ hα₁ ht₁ (Or.inr h2)
    · rcases Submodule.mem_span_pair.mp h3 with ⟨a, c, hw_eq⟩
      have hcb_ne : c - ffgkBeta A b x₀ M 1 ≠ 0 := by
        intro hcb
        have hz1_dep : ffgkAlpha A b x₀ M 1 • z₁ = a • z₀ := by
          rw [hz1_rel, ← hw_eq, sub_eq_zero.mp hcb]
          rw [add_sub_assoc, ← sub_smul, sub_self, zero_smul, add_zero]
        have hz1_eq : (a⁻¹ * ffgkAlpha A b x₀ M 1) • z₁ = z₀ ∨ z₁ = 0 := by
          by_cases ha : a = 0
          · right
            rw [ha, zero_smul] at hz1_dep
            exact (smul_eq_zero.mp hz1_dep).resolve_left hα₁.ne'
          · left
            calc (a⁻¹ * ffgkAlpha A b x₀ M 1) • z₁
                = a⁻¹ • (ffgkAlpha A b x₀ M 1 • z₁) := mul_smul _ _ _
              _ = a⁻¹ • (a • z₀) := by rw [hz1_dep]
              _ = z₀ := inv_smul_smul₀ ha z₀
        have hfin2 := linearIndependent_fin2.mp hli_ffgk
        rcases hz1_eq with hdep | hz10
        · exact hfin2.2 (a⁻¹ * ffgkAlpha A b x₀ M 1) hdep
        · exact hfin2.1 hz10
      have hy_eq :
          (c - ffgkBeta A b x₀ M 1) • y = (-a) • z₀ + ffgkAlpha A b x₀ M 1 • z₁ := by
        rw [hz1_rel, ← hw_eq, sub_smul, neg_smul]
        abel
      have hy_mem : y ∈ Submodule.span ℝ {z₀, z₁} := by
        have hmem : (c - ffgkBeta A b x₀ M 1) • y ∈ Submodule.span ℝ {z₀, z₁} := by
          rw [hy_eq]
          exact Submodule.mem_span_pair.mpr ⟨-a, ffgkAlpha A b x₀ M 1, rfl⟩
        simpa [inv_smul_smul₀ hcb_ne] using
          Submodule.smul_mem _ (c - ffgkBeta A b x₀ M 1)⁻¹ hmem
      have hzt1_mem : zt₁ ∈ Submodule.span ℝ {z₀, z₁} := by
        have hmem : fgkTDiag A b x₀ M 1 • zt₁ ∈ Submodule.span ℝ {z₀, z₁} := by
          rw [hzt1_rel]
          exact Submodule.sub_mem _
            (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
            (Submodule.smul_mem _ _ hy_mem)
        simpa [inv_smul_smul₀ ht₁.ne'] using
          Submodule.smul_mem _ (fgkTDiag A b x₀ M 1)⁻¹ hmem
      have hzt0_mem : zt₀ ∈ Submodule.span ℝ {z₀, z₁} := by
        have h0 : zt₀ ∈ Submodule.span ℝ {z₀} := by
          rw [ffgkZ_zero_span_eq_fgkZ_zero_span A b x₀ M hM₀]
          exact Submodule.subset_span rfl
        exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) h0
      have hle : Submodule.span ℝ {zt₀, zt₁} ≤ Submodule.span ℝ {z₀, z₁} := by
        rw [Submodule.span_le]
        rintro x (rfl | rfl)
        · exact hzt0_mem
        · exact hzt1_mem
      have hdim_ffgk : Module.finrank ℝ (Submodule.span ℝ {z₀, z₁}) = 2 := by
        rw [← span_fin_two_eq_pair]
        simpa using finrank_span_eq_card hli_ffgk
      have hdim_fgk : Module.finrank ℝ (Submodule.span ℝ {zt₀, zt₁}) = 2 := by
        rw [← span_fin_two_eq_pair]
        simpa using finrank_span_eq_card hli_fgk
      exact (Submodule.eq_of_le_of_finrank_eq hle (hdim_fgk.trans hdim_ffgk.symm)).symm

/-- **Repaired two-step search-subspace separation theorem.** Under
positive-definite preconditioners `M 0`, `M 1` and 2-step non-breakdown for FFGK and FGK, when
`M_1⁻¹ A^T u_1 ∉ span {z_0, M_1⁻¹ v_0}` and neither `β_1 • v_0 = t̃_{0,1} • ṽ_0` nor
`M_1⁻¹ v_0 ∈ span {z_0}` holds, the 2-step search subspaces of FaFLSQR and FLSQR are distinct:
`span {z_0, z_1} ≠ span {z̃_0, z̃_1}`. -/
theorem ffgkZ_span_two_ne_fgkZ_span_two_of_not_cond
    (hM : ∀ j < 2, (M j).PosDef)
    (hffgk : FFGKNoBreakdown A b x₀ M 2) (hfgk : FGKNoBreakdown A b x₀ M 2)
    (h1 : ffgkBeta A b x₀ M 1 • ffgkV A b x₀ M 0 ≠ fgkTCoeff A b x₀ M 0 1 • fgkV A b x₀ M 0)
    (h2 : (M 1)⁻¹.toEuclideanLin (ffgkV A b x₀ M 0) ∉ Submodule.span ℝ {ffgkZ A b x₀ M 0})
    (h3 : (M 1)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (ffgkU A b x₀ M 1)) ∉
      Submodule.span ℝ {ffgkZ A b x₀ M 0, (M 1)⁻¹.toEuclideanLin (ffgkV A b x₀ M 0)}) :
    Submodule.span ℝ {ffgkZ A b x₀ M 0, ffgkZ A b x₀ M 1} ≠
      Submodule.span ℝ {fgkZ A b x₀ M 0, fgkZ A b x₀ M 1} := by
  intro heq
  rw [ffgkZ_span_two_eq_fgkZ_span_two_iff A b x₀ M hM hffgk hfgk] at heq
  rcases heq with hc1 | hc2 | hc3
  · exact h1 hc1
  · exact h2 hc2
  · exact h3 hc3

end ComparisonFLSQR

end Papers.arxiv_2506_19666
