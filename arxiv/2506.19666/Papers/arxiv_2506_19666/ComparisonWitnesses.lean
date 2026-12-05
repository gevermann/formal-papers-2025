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

public import Papers.arxiv_2506_19666.ComparisonFLSQR
public import Papers.arxiv_2506_19666.EquivalenceFCGLS

import Mathlib.Analysis.Matrix.PosDef
import Papers.arxiv_2506_19666.FastFlexibleGKOrthogonality

/-!
# Concrete Separation, Equality, and Orthogonality Witnesses (Section 4.1)

Concrete non-degenerate $\mathbb{R}^{3 \times 3}$ examples satisfying all non-breakdown and
positive-definiteness assumptions:

1. **Separation between FaFLSQR/FCGLS and FLSQR**: `exists_fgk_ffgk_span_two_ne_and_iterate_ne`
   exhibits positive-definite diagonal preconditioners $M_0 \neq M_1$ with $M_0$ non-scalar where
   2-step subspaces differ and `fcglsX = faflsqrIterate ≠ flsqrIterate`.
2. **Coincidence with varying preconditioners**:
   `exists_fgk_ffgk_span_two_eq_with_varying_precond` exhibits positive-definite diagonal
   preconditioners with $M_0 = I \neq M_1$ where the 2-step subspaces and iterates coincide.
3. **Failure of $M_2^{-1}$-orthogonality between $v_2$ and $v_1$**:
   `exists_ffgk_v_one_not_orthog_M1_inv_v_zero` witnesses on the same varying-preconditioner
   system that $\langle v_1, M_0^{-1} v_0 \rangle = 0$ holds whereas
   $\langle v_1, M_1^{-1} v_0 \rangle \neq 0$.

## Main declarations

* `Papers.«arxiv-2506.19666».exists_fgk_ffgk_span_two_ne_and_iterate_ne`,
  `Papers.«arxiv-2506.19666».exists_fgk_ffgk_span_two_eq_with_varying_precond`,
  `Papers.«arxiv-2506.19666».exists_ffgk_v_one_not_orthog_M1_inv_v_zero`.

## Source correspondence

Corresponds to `arxivSubmission.tex` (`arXiv:2506.19666v1`),
Section 4.1.

-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2506_19666

section Witnesses

private noncomputable def witnessA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 2
    | 1, 0 => 15 | 1, 1 => 0 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 5 | 2, 2 => 0

private noncomputable def witnessB : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1

private noncomputable def witnessDiagWeights : Fin 3 → ℝ :=
  fun i ↦ match i with | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 4

private noncomputable def witnessDiagMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal witnessDiagWeights

private lemma witnessDiagMat_posDef : witnessDiagMat.PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num [witnessDiagWeights]

private lemma witnessDiagMat_inv :
    witnessDiagMat⁻¹ =
      Matrix.diagonal (fun i : Fin 3 ↦ match i with | 0 => (1 : ℝ) | 1 => 2 | 2 => 4) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [witnessDiagMat, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; fin_cases i <;> norm_num [witnessDiagWeights]
  · rfl

private noncomputable def witnessMNe (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if k = 0 then witnessDiagMat else 1

private noncomputable def witnessMEq (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if k = 0 then 1 else witnessDiagMat

private lemma witnessMNe_posDef (k : ℕ) : (witnessMNe k).PosDef := by
  by_cases hk : k = 0
  · simpa [witnessMNe, hk] using witnessDiagMat_posDef
  · simpa [witnessMNe, hk] using Matrix.PosDef.one

private lemma witnessMEq_posDef (k : ℕ) : (witnessMEq k).PosDef := by
  by_cases hk : k = 0
  · simpa [witnessMEq, hk] using Matrix.PosDef.one
  · simpa [witnessMEq, hk] using witnessDiagMat_posDef

private lemma inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs]

private lemma diag_lin_apply (d : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ((Matrix.diagonal d).toEuclideanLin v) i = d i * v i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

private lemma span_fin_two_eq_pair {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℕ → V) :
    Submodule.span ℝ (Set.range fun j : Fin 2 ↦ f j) = Submodule.span ℝ {f 0, f 1} := by
  congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]

private lemma witnessA_apply (x : EuclideanSpace ℝ (Fin 3)) :
    (witnessA.toEuclideanLin x) 0 = x 0 + 2 * x 1 + 2 * x 2 ∧
      (witnessA.toEuclideanLin x) 1 = 15 * x 0 ∧ (witnessA.toEuclideanLin x) 2 = 5 * x 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, witnessA]

private lemma witnessAT_apply (u : EuclideanSpace ℝ (Fin 3)) :
    (witnessAᵀ.toEuclideanLin u) 0 = u 0 + 15 * u 1 ∧
      (witnessAᵀ.toEuclideanLin u) 1 = 2 * u 0 + 5 * u 2 ∧
      (witnessAᵀ.toEuclideanLin u) 2 = 2 * u 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, witnessA]

private lemma witness_base (M : ℕ → Matrix (Fin 3) (Fin 3) ℝ) :
    ffgkBeta witnessA witnessB 0 M 0 = 1 ∧
      (ffgkU witnessA witnessB 0 M 0) 0 = 1 ∧
      (ffgkU witnessA witnessB 0 M 0) 1 = 0 ∧
      (ffgkU witnessA witnessB 0 M 0) 2 = 0 ∧
      (ffgkVRaw witnessA witnessB 0 M 0) 0 = 1 ∧
      (ffgkVRaw witnessA witnessB 0 M 0) 1 = 2 ∧
      (ffgkVRaw witnessA witnessB 0 M 0) 2 = 2 := by
  have hβ : ffgkBeta witnessA witnessB 0 M 0 = 1 := by
    rw [ffgkBeta_zero, map_zero, sub_zero]; simp [witnessB]
  have hu : ffgkU witnessA witnessB 0 M 0 = witnessB := by
    rw [ffgkU_zero, hβ, map_zero, sub_zero, inv_one, one_smul]
  have hu_c : (ffgkU witnessA witnessB 0 M 0) 0 = 1 ∧
      (ffgkU witnessA witnessB 0 M 0) 1 = 0 ∧ (ffgkU witnessA witnessB 0 M 0) 2 = 0 := by
    rw [hu]; simp [witnessB]
  have hv : (ffgkVRaw witnessA witnessB 0 M 0) 0 = 1 ∧
      (ffgkVRaw witnessA witnessB 0 M 0) 1 = 2 ∧ (ffgkVRaw witnessA witnessB 0 M 0) 2 = 2 := by
    rw [ffgkVRaw_zero, hu]; simpa [witnessB] using witnessAT_apply witnessB
  exact ⟨hβ, hu_c.1, hu_c.2.1, hu_c.2.2, hv.1, hv.2.1, hv.2.2⟩

private lemma witness_diag_step01 {M : ℕ → Matrix (Fin 3) (Fin 3) ℝ} (d : Fin 3 → ℝ)
    (hM0 : (M 0)⁻¹ = Matrix.diagonal d) {α₀ : ℝ} (hα_pos : 0 < α₀)
    (hα_sq : d 0 + 4 * d 1 + 4 * d 2 = α₀ ^ 2) :
    ffgkAlpha witnessA witnessB 0 M 0 = α₀ ∧
      (ffgkV witnessA witnessB 0 M 0) 0 = α₀⁻¹ ∧
      (ffgkV witnessA witnessB 0 M 0) 1 = α₀⁻¹ * 2 ∧
      (ffgkV witnessA witnessB 0 M 0) 2 = α₀⁻¹ * 2 ∧
      (ffgkZ witnessA witnessB 0 M 0) 0 = α₀⁻¹ * d 0 ∧
      (ffgkZ witnessA witnessB 0 M 0) 1 = α₀⁻¹ * (2 * d 1) ∧
      (ffgkZ witnessA witnessB 0 M 0) 2 = α₀⁻¹ * (2 * d 2) ∧
      (ffgkURaw witnessA witnessB 0 M 1) 0 = 0 ∧
      (ffgkURaw witnessA witnessB 0 M 1) 1 = α₀⁻¹ * (15 * d 0) ∧
      (ffgkURaw witnessA witnessB 0 M 1) 2 = α₀⁻¹ * (10 * d 1) := by
  obtain ⟨_, hu0, hu1, hu2, hv0, hv1, hv2⟩ := witness_base M
  have hinner :
      ⟪(M 0)⁻¹.toEuclideanLin (ffgkVRaw witnessA witnessB 0 M 0),
        ffgkVRaw witnessA witnessB 0 M 0⟫_ℝ = α₀ ^ 2 := by
    rw [hM0, inner_fin3, diag_lin_apply, diag_lin_apply, diag_lin_apply, hv0, hv1, hv2]
    linarith [hα_sq]
  have hα : ffgkAlpha witnessA witnessB 0 M 0 = α₀ := by
    rw [ffgkAlpha_eq, hinner, Real.sqrt_sq hα_pos.le]
  have hv_c : (ffgkV witnessA witnessB 0 M 0) 0 = α₀⁻¹ ∧
      (ffgkV witnessA witnessB 0 M 0) 1 = α₀⁻¹ * 2 ∧
      (ffgkV witnessA witnessB 0 M 0) 2 = α₀⁻¹ * 2 := by
    rw [ffgkV_eq, hα]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul, hv0, hv1, hv2, mul_one]
  have hz_c : (ffgkZ witnessA witnessB 0 M 0) 0 = α₀⁻¹ * d 0 ∧
      (ffgkZ witnessA witnessB 0 M 0) 1 = α₀⁻¹ * (2 * d 1) ∧
      (ffgkZ witnessA witnessB 0 M 0) 2 = α₀⁻¹ * (2 * d 2) := by
    rw [ffgkZ_eq, hM0]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [diag_lin_apply, hv_c.1, hv_c.2.1, hv_c.2.2] <;> ring
  have hAz := witnessA_apply (ffgkZ witnessA witnessB 0 M 0)
  have hAz0 : (witnessA.toEuclideanLin (ffgkZ witnessA witnessB 0 M 0)) 0 = α₀ := by
    have hmul : α₀⁻¹ * (d 0 + 4 * d 1 + 4 * d 2) = α₀ := by
      rw [hα_sq]; field_simp [hα_pos.ne']
    rw [hAz.1, hz_c.1, hz_c.2.1, hz_c.2.2]; linarith
  have hAz1 : (witnessA.toEuclideanLin (ffgkZ witnessA witnessB 0 M 0)) 1 = α₀⁻¹ * (15 * d 0) := by
    rw [hAz.2.1, hz_c.1]; ring
  have hAz2 : (witnessA.toEuclideanLin (ffgkZ witnessA witnessB 0 M 0)) 2 = α₀⁻¹ * (10 * d 1) := by
    rw [hAz.2.2, hz_c.2.1]; ring
  have hn : ffgkNCoeff witnessA witnessB 0 M 0 0 = α₀ := by
    rw [ffgkNCoeff_def, inner_fin3, hAz0, hu0, hu1, hu2]; ring
  have hur : (ffgkURaw witnessA witnessB 0 M 1) 0 = 0 ∧
      (ffgkURaw witnessA witnessB 0 M 1) 1 = α₀⁻¹ * (15 * d 0) ∧
      (ffgkURaw witnessA witnessB 0 M 1) 2 = α₀⁻¹ * (10 * d 1) := by
    rw [ffgkURaw_succ, Fin.sum_univ_one, Fin.val_zero, hn]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        hAz0, hAz1, hAz2, hu0, hu1, hu2] <;> ring
  exact ⟨hα, hv_c.1, hv_c.2.1, hv_c.2.2, hz_c.1, hz_c.2.1, hz_c.2.2, hur.1, hur.2.1, hur.2.2⟩

private lemma witness_sub_sum_ne_zero_of_lin {α β : ℝ}
    {u₀ u₁ az : EuclideanSpace ℝ (Fin 3)} (c₀ c₁ : ℝ)
    (hu₀ : α * u₀ 1 - β * u₀ 2 = 0) (hu₁ : α * u₁ 1 - β * u₁ 2 = 0)
    (haz : α * az 1 - β * az 2 ≠ 0) :
    az - (c₀ • u₀ + c₁ • u₁) ≠ 0 := by
  intro h0
  have hsub := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ α * v 1 - β * v 2) h0
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hsub
  apply haz; linear_combination hsub + c₀ * hu₀ + c₁ * hu₁

private lemma witnessMNe_vals :
    ffgkAlpha witnessA witnessB 0 witnessMNe 0 = 5 ∧
      ffgkBeta witnessA witnessB 0 witnessMNe 1 = 5 ∧
      (ffgkZ witnessA witnessB 0 witnessMNe 0) 0 = 1 / 5 ∧
      (ffgkZ witnessA witnessB 0 witnessMNe 0) 1 = 4 / 5 ∧
      (ffgkZ witnessA witnessB 0 witnessMNe 0) 2 = 8 / 5 ∧
      (ffgkVRaw witnessA witnessB 0 witnessMNe 1) 0 = 8 ∧
      (ffgkVRaw witnessA witnessB 0 witnessMNe 1) 1 = 2 ∧
      (ffgkVRaw witnessA witnessB 0 witnessMNe 1) 2 = -2 ∧
      fgkTDiag witnessA witnessB 0 witnessMNe 0 = 3 ∧
      (fgkVRaw witnessA witnessB 0 witnessMNe 1) 0 = 64 / 9 ∧
      (fgkVRaw witnessA witnessB 0 witnessMNe 1) 1 = 2 / 9 ∧
      (fgkVRaw witnessA witnessB 0 witnessMNe 1) 2 = -34 / 9 ∧
      (ffgkU witnessA witnessB 0 witnessMNe 1) 1 = 3 / 5 ∧
      (ffgkU witnessA witnessB 0 witnessMNe 1) 2 = 4 / 5 := by
  have hM0 : (witnessMNe 0)⁻¹ =
      Matrix.diagonal (fun i : Fin 3 ↦ match i with | 0 => (1 : ℝ) | 1 => 2 | 2 => 4) := by
    simpa [witnessMNe] using witnessDiagMat_inv
  obtain ⟨hα0, hv0, hv1, hv2, hz0, hz1, hz2, hur0, hur1, hur2⟩ :=
    witness_diag_step01 _ hM0 (by norm_num : (0 : ℝ) < 5) (by norm_num)
  norm_num at hv0 hv1 hv2 hz0 hz1 hz2 hur0 hur1 hur2
  have hβ1 : ffgkBeta witnessA witnessB 0 witnessMNe 1 = 5 := by
    rw [ffgkBeta_succ]
    have hsq : ‖ffgkURaw witnessA witnessB 0 witnessMNe 1‖ ^ 2 = (5 : ℝ) ^ 2 := by
      rw [norm_sq_fin3, hur0, hur1, hur2]; norm_num
    have hnn := norm_nonneg (ffgkURaw witnessA witnessB 0 witnessMNe 1)
    nlinarith
  have hu1 : (ffgkU witnessA witnessB 0 witnessMNe 1) 0 = 0 ∧
      (ffgkU witnessA witnessB 0 witnessMNe 1) 1 = 3 / 5 ∧
      (ffgkU witnessA witnessB 0 witnessMNe 1) 2 = 4 / 5 := by
    rw [ffgkU_succ, hβ1]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul, hur0, hur1, hur2] <;> norm_num
  have hATu1 := witnessAT_apply (ffgkU witnessA witnessB 0 witnessMNe 1)
  have hvr1 : (ffgkVRaw witnessA witnessB 0 witnessMNe 1) 0 = 8 ∧
      (ffgkVRaw witnessA witnessB 0 witnessMNe 1) 1 = 2 ∧
      (ffgkVRaw witnessA witnessB 0 witnessMNe 1) 2 = -2 := by
    rw [ffgkVRaw_succ, hβ1]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      linarith [hATu1.1, hATu1.2.1, hATu1.2.2, hu1.1, hu1.2.1, hu1.2.2, hv0, hv1, hv2]
  obtain ⟨_, _, _, _, hvw0, hvw1, hvw2⟩ := witness_base witnessMNe
  have ht0 : fgkTDiag witnessA witnessB 0 witnessMNe 0 = 3 := by
    rw [fgkTDiag_eq, ← ffgkVRaw_zero_eq_fgkVRaw_zero]
    have hsq : ‖ffgkVRaw witnessA witnessB 0 witnessMNe 0‖ ^ 2 = (3 : ℝ) ^ 2 := by
      rw [norm_sq_fin3, hvw0, hvw1, hvw2]; norm_num
    have hnn := norm_nonneg (ffgkVRaw witnessA witnessB 0 witnessMNe 0)
    nlinarith
  have hvg0 : (fgkV witnessA witnessB 0 witnessMNe 0) 0 = 1 / 3 ∧
      (fgkV witnessA witnessB 0 witnessMNe 0) 1 = 2 / 3 ∧
      (fgkV witnessA witnessB 0 witnessMNe 0) 2 = 2 / 3 := by
    rw [fgkV_eq, ht0, ← ffgkVRaw_zero_eq_fgkVRaw_zero]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [PiLp.smul_apply, smul_eq_mul, hvw0, hvw1, hvw2] <;> norm_num
  have hgu1 : (fgkU witnessA witnessB 0 witnessMNe 1) 0 = 0 ∧
      (fgkU witnessA witnessB 0 witnessMNe 1) 1 = 3 / 5 ∧
      (fgkU witnessA witnessB 0 witnessMNe 1) 2 = 4 / 5 := by
    rw [← ffgkU_one_eq_fgkU_one witnessA witnessB 0 witnessMNe (witnessMNe_posDef 0)]
    exact hu1
  have hATgu1 := witnessAT_apply (fgkU witnessA witnessB 0 witnessMNe 1)
  have ht01 : fgkTCoeff witnessA witnessB 0 witnessMNe 0 1 = 17 / 3 := by
    rw [fgkTCoeff_def, inner_fin3, hATgu1.1, hATgu1.2.1, hATgu1.2.2,
      hgu1.1, hgu1.2.1, hgu1.2.2, hvg0.1, hvg0.2.1, hvg0.2.2]; norm_num
  have hvg1 : (fgkVRaw witnessA witnessB 0 witnessMNe 1) 0 = 64 / 9 ∧
      (fgkVRaw witnessA witnessB 0 witnessMNe 1) 1 = 2 / 9 ∧
      (fgkVRaw witnessA witnessB 0 witnessMNe 1) 2 = -34 / 9 := by
    rw [fgkVRaw_eq, Fin.sum_univ_one, Fin.val_zero, ht01]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      linarith [hATgu1.1, hATgu1.2.1, hATgu1.2.2, hgu1.1, hgu1.2.1, hgu1.2.2,
        hvg0.1, hvg0.2.1, hvg0.2.2]
  exact ⟨hα0, hβ1, hz0, hz1, hz2, hvr1.1, hvr1.2.1, hvr1.2.2, ht0,
    hvg1.1, hvg1.2.1, hvg1.2.2, hu1.2.1, hu1.2.2⟩

private lemma witnessMNe_noBreakdown :
    FFGKNoBreakdown witnessA witnessB 0 witnessMNe 2 ∧
      FGKNoBreakdown witnessA witnessB 0 witnessMNe 2 := by
  obtain ⟨hα0_eq, hβ1_eq, _, _, _, hv1_0, hv1_1, _, ht0_eq, hvg1_0, hvg1_1, _, hu1_1, hu1_2⟩ :=
    witnessMNe_vals
  obtain ⟨hβ0_eq, _, hu0_1, hu0_2, _, _, _⟩ := witness_base witnessMNe
  have hβ0 : 0 < ffgkBeta witnessA witnessB 0 witnessMNe 0 := by rw [hβ0_eq]; norm_num
  have hβ1 : 0 < ffgkBeta witnessA witnessB 0 witnessMNe 1 := by rw [hβ1_eq]; norm_num
  have hα0 : 0 < ffgkAlpha witnessA witnessB 0 witnessMNe 0 := by rw [hα0_eq]; norm_num
  have hv1_ne : ffgkVRaw witnessA witnessB 0 witnessMNe 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    rw [hv1_0] at hc; norm_num at hc
  have hα1 : 0 < ffgkAlpha witnessA witnessB 0 witnessMNe 1 :=
    (ffgkAlpha_pos_iff_vRaw_ne_zero witnessA witnessB 0 witnessMNe (witnessMNe_posDef 1)).mpr hv1_ne
  have hM1 : (witnessMNe 1)⁻¹ = 1 := by simp [witnessMNe]
  have hu0_orth : 4 * (ffgkU witnessA witnessB 0 witnessMNe 0) 1 -
      3 * (ffgkU witnessA witnessB 0 witnessMNe 0) 2 = 0 := by linarith
  have hu1_orth : 4 * (ffgkU witnessA witnessB 0 witnessMNe 1) 1 -
      3 * (ffgkU witnessA witnessB 0 witnessMNe 1) 2 = 0 := by linarith
  have hβ2 : 0 < ffgkBeta witnessA witnessB 0 witnessMNe 2 := by
    rw [ffgkBeta_succ, norm_pos_iff, ffgkURaw_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    refine witness_sub_sum_ne_zero_of_lin _ _ hu0_orth hu1_orth ?_
    have hz1 : ffgkZ witnessA witnessB 0 witnessMNe 1 =
        (ffgkAlpha witnessA witnessB 0 witnessMNe 1)⁻¹ •
          ffgkVRaw witnessA witnessB 0 witnessMNe 1 := by
      rw [ffgkZ_eq, ffgkV_eq, hM1, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]
    have hAz := witnessA_apply (ffgkZ witnessA witnessB 0 witnessMNe 1)
    rw [hAz.2.1, hAz.2.2, hz1]
    simp only [PiLp.smul_apply, smul_eq_mul, hv1_0, hv1_1]
    have hval : 4 * (15 * ((ffgkAlpha witnessA witnessB 0 witnessMNe 1)⁻¹ * 8)) -
        3 * (5 * ((ffgkAlpha witnessA witnessB 0 witnessMNe 1)⁻¹ * 2)) =
        (ffgkAlpha witnessA witnessB 0 witnessMNe 1)⁻¹ * 450 := by ring
    rw [hval]; exact mul_ne_zero (inv_ne_zero hα1.ne') (by norm_num)
  have hb0 : 0 < fgkBetaZero witnessA witnessB 0 := by
    rw [← ffgkBeta_zero_eq_fgkBetaZero, hβ0_eq]; norm_num
  have ht0 : 0 < fgkTDiag witnessA witnessB 0 witnessMNe 0 := by rw [ht0_eq]; norm_num
  have hn0 : 0 < fgkNSubdiag witnessA witnessB 0 witnessMNe 0 := by
    rw [← ffgkBeta_one_pos_iff_fgkNSubdiag_zero_pos witnessA witnessB 0 witnessMNe
      (witnessMNe_posDef 0)]; exact hβ1
  have hvg1_ne : fgkVRaw witnessA witnessB 0 witnessMNe 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    rw [hvg1_0] at hc; norm_num at hc
  have ht1 : 0 < fgkTDiag witnessA witnessB 0 witnessMNe 1 := by
    rw [fgkTDiag_eq, norm_pos_iff]; exact hvg1_ne
  have hn1 : 0 < fgkNSubdiag witnessA witnessB 0 witnessMNe 1 := by
    rw [fgkNSubdiag_eq, norm_pos_iff, fgkURaw_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      ← ffgkU_zero_eq_fgkU_zero witnessA witnessB 0 witnessMNe,
      ← ffgkU_one_eq_fgkU_one witnessA witnessB 0 witnessMNe (witnessMNe_posDef 0)]
    refine witness_sub_sum_ne_zero_of_lin _ _ hu0_orth hu1_orth ?_
    have hz1 : fgkZ witnessA witnessB 0 witnessMNe 1 =
        (fgkTDiag witnessA witnessB 0 witnessMNe 1)⁻¹ •
          fgkVRaw witnessA witnessB 0 witnessMNe 1 := by
      rw [fgkZ_eq, fgkV_eq, hM1, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]
    have hAz := witnessA_apply (fgkZ witnessA witnessB 0 witnessMNe 1)
    rw [hAz.2.1, hAz.2.2, hz1]
    simp only [PiLp.smul_apply, smul_eq_mul, hvg1_0, hvg1_1]
    have hval : 4 * (15 * ((fgkTDiag witnessA witnessB 0 witnessMNe 1)⁻¹ * (64 / 9))) -
        3 * (5 * ((fgkTDiag witnessA witnessB 0 witnessMNe 1)⁻¹ * (2 / 9))) =
        (fgkTDiag witnessA witnessB 0 witnessMNe 1)⁻¹ * (1270 / 3) := by ring
    rw [hval]; exact mul_ne_zero (inv_ne_zero ht1.ne') (by norm_num)
  refine ⟨ffgkNoBreakdown_iff.mpr ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩,
    fgkNoBreakdown_iff.mpr ⟨hb0, fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> assumption
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption

/-- **Concrete separation witness between FaFLSQR/FCGLS and FLSQR:** there exist
`A : Matrix (Fin 3) (Fin 3) ℝ`, `b x₀ : EuclideanSpace ℝ (Fin 3)`, and varying positive-definite
diagonal preconditioners `M` such that non-breakdown holds for FFGK, FGK, and FCGLS through step
`2`, the 2-step search subspaces `span {z_0, z_1}` and `span {z̃_0, z̃_1}` differ,
`fcglsX A b x₀ M 2 = faflsqrIterate A b x₀ M 2`, and both differ from `flsqrIterate A b x₀ M 2`. -/
theorem exists_fgk_ffgk_span_two_ne_and_iterate_ne :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 3))
      (M : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      FFGKNoBreakdown A b x₀ M 2 ∧
      FGKNoBreakdown A b x₀ M 2 ∧
      FCGLSNoBreakdown A b x₀ M 2 ∧
      (∀ j : ℕ, (M j).PosDef) ∧
      M 0 ≠ M 1 ∧
      Submodule.span ℝ (Set.range fun j : Fin 2 ↦ ffgkZ A b x₀ M j) ≠
        Submodule.span ℝ (Set.range fun j : Fin 2 ↦ fgkZ A b x₀ M j) ∧
      fcglsX A b x₀ M 2 = faflsqrIterate A b x₀ M 2 ∧
      fcglsX A b x₀ M 2 ≠ flsqrIterate A b x₀ M 2 ∧
      faflsqrIterate A b x₀ M 2 ≠ flsqrIterate A b x₀ M 2 := by
  obtain ⟨hffgk, hfgk⟩ := witnessMNe_noBreakdown
  have hM : ∀ j < 2, (witnessMNe j).PosDef := fun j _ ↦ witnessMNe_posDef j
  have hfcgls := fcglsNoBreakdown_of_ffgkNoBreakdown witnessA witnessB 0 witnessMNe hffgk hM
  have hM_ne : witnessMNe 0 ≠ witnessMNe 1 := by
    intro h; have h11 := congrFun (congrFun h 1) 1
    simp [witnessMNe, witnessDiagMat, witnessDiagWeights] at h11
  have hspan_ne :
      Submodule.span ℝ (Set.range fun j : Fin 2 ↦ ffgkZ witnessA witnessB 0 witnessMNe j) ≠
        Submodule.span ℝ (Set.range fun j : Fin 2 ↦ fgkZ witnessA witnessB 0 witnessMNe j) := by
    intro hspan
    have hmem :
        fgkZ witnessA witnessB 0 witnessMNe 1 ∈
          Submodule.span ℝ (Set.range fun j : Fin 2 ↦ ffgkZ witnessA witnessB 0 witnessMNe j) := by
      rw [hspan]; exact Submodule.subset_span ⟨1, rfl⟩
    rw [span_fin_two_eq_pair, Submodule.mem_span_pair] at hmem
    rcases hmem with ⟨a, c, hac⟩
    obtain ⟨_, _, hz0, hz1, hz2, hv1_0, hv1_1, hv1_2, _, hvg1_0, hvg1_1, hvg1_2, _, _⟩ :=
      witnessMNe_vals
    have hM1 : (witnessMNe 1)⁻¹ = 1 := by simp [witnessMNe]
    have hz1_eq : ffgkZ witnessA witnessB 0 witnessMNe 1 =
        (ffgkAlpha witnessA witnessB 0 witnessMNe 1)⁻¹ •
          ffgkVRaw witnessA witnessB 0 witnessMNe 1 := by
      rw [ffgkZ_eq, ffgkV_eq, hM1, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]
    have hlin0 : 4 * (ffgkZ witnessA witnessB 0 witnessMNe 0) 0 -
        11 * (ffgkZ witnessA witnessB 0 witnessMNe 0) 1 +
        5 * (ffgkZ witnessA witnessB 0 witnessMNe 0) 2 = 0 := by linarith
    have hlin1 : 4 * (ffgkZ witnessA witnessB 0 witnessMNe 1) 0 -
        11 * (ffgkZ witnessA witnessB 0 witnessMNe 1) 1 +
        5 * (ffgkZ witnessA witnessB 0 witnessMNe 1) 2 = 0 := by
      rw [hz1_eq]; simp only [PiLp.smul_apply, smul_eq_mul, hv1_0, hv1_1, hv1_2]; ring
    have hlin_comb : 4 * (fgkZ witnessA witnessB 0 witnessMNe 1) 0 -
        11 * (fgkZ witnessA witnessB 0 witnessMNe 1) 1 +
        5 * (fgkZ witnessA witnessB 0 witnessMNe 1) 2 = 0 := by
      rw [← hac]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination a * hlin0 + c * hlin1
    have hzg1 : fgkZ witnessA witnessB 0 witnessMNe 1 =
        (fgkTDiag witnessA witnessB 0 witnessMNe 1)⁻¹ •
          fgkVRaw witnessA witnessB 0 witnessMNe 1 := by
      rw [fgkZ_eq, fgkV_eq, hM1, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]
    rw [hzg1] at hlin_comb
    simp only [PiLp.smul_apply, smul_eq_mul, hvg1_0, hvg1_1, hvg1_2] at hlin_comb
    have hnz : (fgkTDiag witnessA witnessB 0 witnessMNe 1)⁻¹ * (64 / 9) = 0 := by linarith
    have ht1_ne := ((fgkNoBreakdown_iff.mp hfgk).2.1 1 (by omega)).ne'
    exact (mul_ne_zero (inv_ne_zero ht1_ne) (by norm_num)) hnz
  have heq_faflsqr := fcglsX_eq_faflsqrIterate witnessA witnessB 0 witnessMNe hffgk hM
  have hne_flsqr :
      fcglsX witnessA witnessB 0 witnessMNe 2 ≠ flsqrIterate witnessA witnessB 0 witnessMNe 2 :=
    fun heq ↦ hspan_ne ((ffgkZ_span_two_eq_fgkZ_span_two_iff_fcglsX_eq_flsqrIterate
      witnessA witnessB 0 witnessMNe hffgk hfgk hM).mpr heq)
  refine ⟨witnessA, witnessB, 0, witnessMNe, hffgk, hfgk, hfcgls, witnessMNe_posDef, hM_ne,
    hspan_ne, heq_faflsqr, hne_flsqr, ?_⟩
  rwa [← heq_faflsqr]

private lemma witnessMEq_vals :
    ffgkAlpha witnessA witnessB 0 witnessMEq 0 = 3 ∧
      0 < ffgkBeta witnessA witnessB 0 witnessMEq 1 ∧
      (ffgkV witnessA witnessB 0 witnessMEq 0) 0 = 1 / 3 ∧
      (ffgkV witnessA witnessB 0 witnessMEq 0) 1 = 2 / 3 ∧
      (ffgkV witnessA witnessB 0 witnessMEq 0) 2 = 2 / 3 ∧
      (ffgkURaw witnessA witnessB 0 witnessMEq 1) 1 = 5 ∧
      (ffgkURaw witnessA witnessB 0 witnessMEq 1) 2 = 10 / 3 ∧
      (ffgkVRaw witnessA witnessB 0 witnessMEq 1) 0 =
        (ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (1700 / 27) ∧
      (ffgkVRaw witnessA witnessB 0 witnessMEq 1) 1 =
        (ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (-200 / 27) ∧
      (ffgkVRaw witnessA witnessB 0 witnessMEq 1) 2 =
        (ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (-650 / 27) := by
  have hM0 : (witnessMEq 0)⁻¹ = Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) := by
    ext i j; simp [witnessMEq, Matrix.diagonal, Matrix.one_apply]
  obtain ⟨hα0, hv0, hv1, hv2, _, _, _, hur0, hur1, hur2⟩ :=
    witness_diag_step01 _ hM0 (by norm_num : (0 : ℝ) < 3) (by norm_num)
  norm_num at hv0 hv1 hv2 hur0 hur1 hur2
  have hβ1_sq : ffgkBeta witnessA witnessB 0 witnessMEq 1 ^ 2 = 325 / 9 := by
    rw [ffgkBeta_succ, norm_sq_fin3, hur0, hur1, hur2]; norm_num
  have hnn := ffgkBeta_nonneg witnessA witnessB 0 witnessMEq 1
  have hβ1_pos : 0 < ffgkBeta witnessA witnessB 0 witnessMEq 1 := by nlinarith
  have hβ_rel : ffgkBeta witnessA witnessB 0 witnessMEq 1 =
      (ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (325 / 9) := by
    field_simp [hβ1_pos.ne']; linarith [hβ1_sq]
  have hu1 : (ffgkU witnessA witnessB 0 witnessMEq 1) 0 = 0 ∧
      (ffgkU witnessA witnessB 0 witnessMEq 1) 1 =
        (ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * 5 ∧
      (ffgkU witnessA witnessB 0 witnessMEq 1) 2 =
        (ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (10 / 3) := by
    rw [ffgkU_succ]; refine ⟨?_, ?_, ?_⟩ <;>
      simp only [PiLp.smul_apply, smul_eq_mul, hur0, hur1, hur2]; ring
  have hATu1 := witnessAT_apply (ffgkU witnessA witnessB 0 witnessMEq 1)
  have hvr0 : (ffgkVRaw witnessA witnessB 0 witnessMEq 1) 0 =
      (ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (1700 / 27) := by
    rw [ffgkVRaw_succ]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hATu1.1, hu1.1, hu1.2.1, hv0]
    conv_lhs => rhs; lhs; rw [hβ_rel]
    ring
  have hvr1 : (ffgkVRaw witnessA witnessB 0 witnessMEq 1) 1 =
      (ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (-200 / 27) := by
    rw [ffgkVRaw_succ]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hATu1.2.1, hu1.1, hu1.2.2, hv1]
    conv_lhs => rhs; lhs; rw [hβ_rel]
    ring
  have hvr2 : (ffgkVRaw witnessA witnessB 0 witnessMEq 1) 2 =
      (ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (-650 / 27) := by
    rw [ffgkVRaw_succ]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hATu1.2.2, hu1.1, hv2]
    conv_lhs => rhs; lhs; rw [hβ_rel]
    ring
  exact ⟨hα0, hβ1_pos, hv0, hv1, hv2, hur1, hur2, hvr0, hvr1, hvr2⟩

private lemma witnessMEq_noBreakdown :
    FFGKNoBreakdown witnessA witnessB 0 witnessMEq 2 ∧
      FGKNoBreakdown witnessA witnessB 0 witnessMEq 2 := by
  obtain ⟨hα0_eq, hβ1, _, _, _, hur1, hur2, hvr0, hvr1, _⟩ := witnessMEq_vals
  obtain ⟨hβ0_eq, _, hu0_1, hu0_2, _, _, _⟩ := witness_base witnessMEq
  have hβ0 : 0 < ffgkBeta witnessA witnessB 0 witnessMEq 0 := by rw [hβ0_eq]; norm_num
  have hα0 : 0 < ffgkAlpha witnessA witnessB 0 witnessMEq 0 := by rw [hα0_eq]; norm_num
  have hv1_ne : ffgkVRaw witnessA witnessB 0 witnessMEq 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    rw [hvr0] at hc; exact (mul_ne_zero (inv_ne_zero hβ1.ne') (by norm_num)) hc
  have hα1 : 0 < ffgkAlpha witnessA witnessB 0 witnessMEq 1 :=
    (ffgkAlpha_pos_iff_vRaw_ne_zero witnessA witnessB 0 witnessMEq (witnessMEq_posDef 1)).mpr hv1_ne
  have hM1_inv : (witnessMEq 1)⁻¹ =
      Matrix.diagonal (fun i : Fin 3 ↦ match i with | 0 => (1 : ℝ) | 1 => 2 | 2 => 4) := by
    simpa [witnessMEq] using witnessDiagMat_inv
  have hM0_eq : witnessMEq 0 = (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by simp [witnessMEq]
  have hb0 : 0 < fgkBetaZero witnessA witnessB 0 := by
    rw [← ffgkBeta_zero_eq_fgkBetaZero, hβ0_eq]; norm_num
  have ht0 : 0 < fgkTDiag witnessA witnessB 0 witnessMEq 0 :=
    (ffgkAlpha_zero_pos_iff_fgkTDiag_zero_pos witnessA witnessB 0 witnessMEq
      (witnessMEq_posDef 0)).mp hα0
  have hn0 : 0 < fgkNSubdiag witnessA witnessB 0 witnessMEq 0 :=
    (ffgkBeta_one_pos_iff_fgkNSubdiag_zero_pos witnessA witnessB 0 witnessMEq
      (witnessMEq_posDef 0)).mp hβ1
  have hvg1_eq : fgkVRaw witnessA witnessB 0 witnessMEq 1 =
      ffgkVRaw witnessA witnessB 0 witnessMEq 1 := by
    have hcond := (ffgk_orthog_v_one_zero_of_smul_one witnessA witnessB 0 witnessMEq
      hM0_eq one_pos hβ0 hβ1 hα0 hα1).2
    rw [fgkVRaw_eq, Fin.sum_univ_one, Fin.val_zero,
      ← ffgkU_one_eq_fgkU_one witnessA witnessB 0 witnessMEq (witnessMEq_posDef 0), ← hcond,
      ffgkVRaw_succ]
  have ht1 : 0 < fgkTDiag witnessA witnessB 0 witnessMEq 1 := by
    rw [fgkTDiag_eq, hvg1_eq, norm_pos_iff]; exact hv1_ne
  have hA_M1_v1 :
      2 * (witnessA.toEuclideanLin ((witnessMEq 1)⁻¹.toEuclideanLin
          (ffgkVRaw witnessA witnessB 0 witnessMEq 1))) 1 -
        3 * (witnessA.toEuclideanLin ((witnessMEq 1)⁻¹.toEuclideanLin
          (ffgkVRaw witnessA witnessB 0 witnessMEq 1))) 2 =
        (ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (57000 / 27) := by
    set w := (witnessMEq 1)⁻¹.toEuclideanLin (ffgkVRaw witnessA witnessB 0 witnessMEq 1)
    have hw0 : w 0 = (ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (1700 / 27) := by
      simp only [w, hM1_inv, diag_lin_apply, hvr0]; ring
    have hw1 : w 1 = 2 * ((ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (-200 / 27)) := by
      simp only [w, hM1_inv, diag_lin_apply, hvr1]
    have hAw := witnessA_apply w; rw [hAw.2.1, hAw.2.2, hw0, hw1]; ring
  have hu0_orth : 2 * (ffgkU witnessA witnessB 0 witnessMEq 0) 1 -
      3 * (ffgkU witnessA witnessB 0 witnessMEq 0) 2 = 0 := by linarith
  have hu1_orth : 2 * (ffgkU witnessA witnessB 0 witnessMEq 1) 1 -
      3 * (ffgkU witnessA witnessB 0 witnessMEq 1) 2 = 0 := by
    rw [ffgkU_succ]; simp only [PiLp.smul_apply, smul_eq_mul, hur1, hur2]; ring
  have hβ2 : 0 < ffgkBeta witnessA witnessB 0 witnessMEq 2 := by
    rw [ffgkBeta_succ, norm_pos_iff, ffgkURaw_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    refine witness_sub_sum_ne_zero_of_lin _ _ hu0_orth hu1_orth ?_
    rw [ffgkZ_eq, ffgkV_eq, map_smul, map_smul]; simp only [PiLp.smul_apply, smul_eq_mul]
    have hval :
        2 * ((ffgkAlpha witnessA witnessB 0 witnessMEq 1)⁻¹ *
            (witnessA.toEuclideanLin ((witnessMEq 1)⁻¹.toEuclideanLin
              (ffgkVRaw witnessA witnessB 0 witnessMEq 1))) 1) -
          3 * ((ffgkAlpha witnessA witnessB 0 witnessMEq 1)⁻¹ *
            (witnessA.toEuclideanLin ((witnessMEq 1)⁻¹.toEuclideanLin
              (ffgkVRaw witnessA witnessB 0 witnessMEq 1))) 2) =
          (ffgkAlpha witnessA witnessB 0 witnessMEq 1)⁻¹ *
            ((ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (57000 / 27)) := by
      linear_combination (ffgkAlpha witnessA witnessB 0 witnessMEq 1)⁻¹ * hA_M1_v1
    rw [hval]
    exact mul_ne_zero (inv_ne_zero hα1.ne') (mul_ne_zero (inv_ne_zero hβ1.ne') (by norm_num))
  have hn1 : 0 < fgkNSubdiag witnessA witnessB 0 witnessMEq 1 := by
    rw [fgkNSubdiag_eq, norm_pos_iff, fgkURaw_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      ← ffgkU_zero_eq_fgkU_zero witnessA witnessB 0 witnessMEq,
      ← ffgkU_one_eq_fgkU_one witnessA witnessB 0 witnessMEq (witnessMEq_posDef 0)]
    refine witness_sub_sum_ne_zero_of_lin _ _ hu0_orth hu1_orth ?_
    rw [fgkZ_eq, fgkV_eq, hvg1_eq, map_smul, map_smul]; simp only [PiLp.smul_apply, smul_eq_mul]
    have hval :
        2 * ((fgkTDiag witnessA witnessB 0 witnessMEq 1)⁻¹ *
            (witnessA.toEuclideanLin ((witnessMEq 1)⁻¹.toEuclideanLin
              (ffgkVRaw witnessA witnessB 0 witnessMEq 1))) 1) -
          3 * ((fgkTDiag witnessA witnessB 0 witnessMEq 1)⁻¹ *
            (witnessA.toEuclideanLin ((witnessMEq 1)⁻¹.toEuclideanLin
              (ffgkVRaw witnessA witnessB 0 witnessMEq 1))) 2) =
          (fgkTDiag witnessA witnessB 0 witnessMEq 1)⁻¹ *
            ((ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (57000 / 27)) := by
      linear_combination (fgkTDiag witnessA witnessB 0 witnessMEq 1)⁻¹ * hA_M1_v1
    rw [hval]
    exact mul_ne_zero (inv_ne_zero ht1.ne') (mul_ne_zero (inv_ne_zero hβ1.ne') (by norm_num))
  refine ⟨ffgkNoBreakdown_iff.mpr ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩,
    fgkNoBreakdown_iff.mpr ⟨hb0, fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> assumption
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption

/-- **Positive equality witness with varying preconditioners:** there exist
`A : Matrix (Fin 3) (Fin 3) ℝ`, `b x₀ : EuclideanSpace ℝ (Fin 3)`, and varying positive-definite
diagonal preconditioners `M` with `M 0 = 1` and `M 0 ≠ M 1` such that non-breakdown holds for
FFGK, FGK, and FCGLS through step `2`, `span {z_0, z_1} = span {z̃_0, z̃_1}`, and the 2-step
iterates of FCGLS, FaFLSQR, and FLSQR all coincide. -/
theorem exists_fgk_ffgk_span_two_eq_with_varying_precond :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 3))
      (M : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      FFGKNoBreakdown A b x₀ M 2 ∧
      FGKNoBreakdown A b x₀ M 2 ∧
      FCGLSNoBreakdown A b x₀ M 2 ∧
      (∀ j : ℕ, (M j).PosDef) ∧
      M 0 = 1 ∧
      M 0 ≠ M 1 ∧
      Submodule.span ℝ (Set.range fun j : Fin 2 ↦ ffgkZ A b x₀ M j) =
        Submodule.span ℝ (Set.range fun j : Fin 2 ↦ fgkZ A b x₀ M j) ∧
      fcglsX A b x₀ M 2 = faflsqrIterate A b x₀ M 2 ∧
      fcglsX A b x₀ M 2 = flsqrIterate A b x₀ M 2 := by
  obtain ⟨hffgk, hfgk⟩ := witnessMEq_noBreakdown
  have hM : ∀ j < 2, (witnessMEq j).PosDef := fun j _ ↦ witnessMEq_posDef j
  have hfcgls := fcglsNoBreakdown_of_ffgkNoBreakdown witnessA witnessB 0 witnessMEq hffgk hM
  have hM0_eq : witnessMEq 0 = (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by simp [witnessMEq]
  have hM0_one : witnessMEq 0 = 1 := by simp [witnessMEq]
  have hM_ne : witnessMEq 0 ≠ witnessMEq 1 := by
    intro h; have h11 := congrFun (congrFun h 1) 1
    simp [witnessMEq, witnessDiagMat, witnessDiagWeights] at h11
  have hspan :
      Submodule.span ℝ (Set.range fun j : Fin 2 ↦ ffgkZ witnessA witnessB 0 witnessMEq j) =
        Submodule.span ℝ (Set.range fun j : Fin 2 ↦ fgkZ witnessA witnessB 0 witnessMEq j) := by
    rw [span_fin_two_eq_pair, span_fin_two_eq_pair]
    exact ffgkZ_span_two_eq_fgkZ_span_two_of_smul_one witnessA witnessB 0 witnessMEq
      hM0_eq one_pos hffgk hfgk
  have heq_faflsqr := fcglsX_eq_faflsqrIterate witnessA witnessB 0 witnessMEq hffgk hM
  have heq_flsqr :
      fcglsX witnessA witnessB 0 witnessMEq 2 = flsqrIterate witnessA witnessB 0 witnessMEq 2 :=
    (ffgkZ_span_two_eq_fgkZ_span_two_iff_fcglsX_eq_flsqrIterate
      witnessA witnessB 0 witnessMEq hffgk hfgk hM).mp hspan
  exact ⟨witnessA, witnessB, 0, witnessMEq, hffgk, hfgk, hfcgls, witnessMEq_posDef,
    hM0_one, hM_ne, hspan, heq_faflsqr, heq_flsqr⟩

/-- **Counterexample to $M_2^{-1}$-orthogonality between $v_2$ and $v_1$:** there exist
`A : Matrix (Fin 3) (Fin 3) ℝ`, `b x₀ : EuclideanSpace ℝ (Fin 3)`, and varying positive-definite
diagonal preconditioners `M` with `FFGKNoBreakdown A b x₀ M 2` and `M 0 ≠ M 1` such that
`⟪ffgkV A b x₀ M 1, (M 0)⁻¹ (ffgkV A b x₀ M 0)⟫ = 0` holds whereas
`⟪ffgkV A b x₀ M 1, (M 1)⁻¹ (ffgkV A b x₀ M 0)⟫ ≠ 0`. -/
theorem exists_ffgk_v_one_not_orthog_M1_inv_v_zero :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 3))
      (M : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      FFGKNoBreakdown A b x₀ M 2 ∧
      (∀ j : ℕ, (M j).PosDef) ∧
      M 0 ≠ M 1 ∧
      ⟪ffgkV A b x₀ M 1, (M 0)⁻¹.toEuclideanLin (ffgkV A b x₀ M 0)⟫_ℝ = 0 ∧
      ⟪ffgkV A b x₀ M 1, (M 1)⁻¹.toEuclideanLin (ffgkV A b x₀ M 0)⟫_ℝ ≠ 0 := by
  obtain ⟨hffgk, _⟩ := witnessMEq_noBreakdown
  obtain ⟨_, hβ1, hv0, hv1, hv2, _, _, hvr0, hvr1, hvr2⟩ := witnessMEq_vals
  have hM_ne : witnessMEq 0 ≠ witnessMEq 1 := by
    intro h; have h11 := congrFun (congrFun h 1) 1
    simp [witnessMEq, witnessDiagMat, witnessDiagWeights] at h11
  have horth0 :
      ⟪ffgkV witnessA witnessB 0 witnessMEq 1,
        (witnessMEq 0)⁻¹.toEuclideanLin (ffgkV witnessA witnessB 0 witnessMEq 0)⟫_ℝ = 0 :=
    ffgk_orthogonality_v_precond witnessA witnessB 0 witnessMEq
      (fun j _ ↦ witnessMEq_posDef j) (fun j hj ↦ hffgk.beta_pos hj.le)
      (fun j hj ↦ hffgk.alpha_pos hj) zero_lt_one (by omega)
  have hM1_inv : (witnessMEq 1)⁻¹ =
      Matrix.diagonal (fun i : Fin 3 ↦ match i with | 0 => (1 : ℝ) | 1 => 2 | 2 => 4) := by
    simpa [witnessMEq] using witnessDiagMat_inv
  have hinner_raw :
      ⟪ffgkVRaw witnessA witnessB 0 witnessMEq 1,
        (witnessMEq 1)⁻¹.toEuclideanLin (ffgkV witnessA witnessB 0 witnessMEq 0)⟫_ℝ =
        (ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (-4300 / 81) := by
    rw [inner_fin3, hM1_inv, diag_lin_apply, diag_lin_apply, diag_lin_apply,
      hv0, hv1, hv2, hvr0, hvr1, hvr2]
    ring
  have hinner :
      ⟪ffgkV witnessA witnessB 0 witnessMEq 1,
        (witnessMEq 1)⁻¹.toEuclideanLin (ffgkV witnessA witnessB 0 witnessMEq 0)⟫_ℝ =
        (ffgkAlpha witnessA witnessB 0 witnessMEq 1)⁻¹ *
          ((ffgkBeta witnessA witnessB 0 witnessMEq 1)⁻¹ * (-4300 / 81)) := by
    rw [ffgkV_eq, real_inner_smul_left, hinner_raw]
  have hα1 : 0 < ffgkAlpha witnessA witnessB 0 witnessMEq 1 := hffgk.alpha_pos (by omega)
  have hne :
      ⟪ffgkV witnessA witnessB 0 witnessMEq 1,
        (witnessMEq 1)⁻¹.toEuclideanLin (ffgkV witnessA witnessB 0 witnessMEq 0)⟫_ℝ ≠ 0 := by
    rw [hinner]
    exact mul_ne_zero (inv_ne_zero hα1.ne') (mul_ne_zero (inv_ne_zero hβ1.ne') (by norm_num))
  exact ⟨witnessA, witnessB, 0, witnessMEq, hffgk, witnessMEq_posDef, hM_ne, horth0, hne⟩

end Witnesses

end Papers.arxiv_2506_19666
