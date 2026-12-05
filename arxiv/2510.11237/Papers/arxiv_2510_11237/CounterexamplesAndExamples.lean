module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malena Sabaté Landman, Yuji Nakatsukasa,
   "Randomized flexible Krylov methods for $\ell_p$ regularization", arXiv:2510.11237v1,
   https://arxiv.org/abs/2510.11237v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2510_11237.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Non-Vacuity Witnesses, Errata Counterexamples, and Numerical Examples

Concrete non-degenerate witnesses, compiling counterexamples for the errata documented in
`README.md#formalization-notes`, and properties of the Toeplitz predictor correlation
matrix from Section 6.1 of Malena Sabaté Landman and Yuji Nakatsukasa,
*Randomized flexible Krylov methods for $\ell_p$ regularization* (`arXiv:2510.11237`).

## Main declarations

- `Papers.«arxiv-2510.11237».exists_nondegenerate_subspace_embedding_and_majorant`: joint
  non-vacuity witness on non-degenerate `Fin 3` × `Fin 2` matrices satisfying the subspace
  embedding, quadratic majorant descent, smoothed objective descent, and sketched relative
  decrease hypotheses simultaneously.
- `Papers.«arxiv-2510.11237».counterexample_literal_smoothed_majorant_and_monotonicity`:
  counterexample to equation (2.3) (`eq:smoothed`) being majorized by `Q_k^{p,τ}` and to
  monotonicity of the literal expression (Erratum 1).
- `Papers.«arxiv-2510.11237».counterexample_norm_embedding_threshold`: counterexample showing
  that a linear-norm subspace embedding (`IsNormSubspaceEmbedding`) with `ε = 1 / 2` does not
  suffice for the `2 ε / (1 - ε)` relative sketched decrease threshold (Erratum 2).
- `Papers.«arxiv-2510.11237».counterexample_dense_commutation_eq_trick`: counterexample showing
  that equation (5.9) (`eq:trick`) fails for general full-row-rank dense sketching matrices
  `S₂` and diagonal weight matrices `W` (Erratum 3).
- `Papers.«arxiv-2510.11237».counterexample_gcv_pseudoinverse_factor`: counterexample showing
  that including a leading `A_k` factor in `A_k^†(λ)` alters `A_k A_k^†(λ)` even on square
  `2 × 2` matrices (Erratum 4).
- `Papers.«arxiv-2510.11237».toeplitzCorrMatrix`,
  `Papers.«arxiv-2510.11237».toeplitzCorrMatrix_isSymm`,
  `Papers.«arxiv-2510.11237».toeplitzCorrMatrix_diag`, and
  `Papers.«arxiv-2510.11237».toeplitzCorrMatrix_posSemidef_fin_two`: Toeplitz correlation matrix
  $\mathbf{\Sigma}_{i,j} = \rho^{|i - j|}$ from Section 6.1.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2510.11237`), Section 2 (`eq:smoothed`, `eq:majorant`), Section 2.1
  (`G(λ)`), Section 3 (`eq:subspace_embedding`), Section 5.1 (`eq:mono_cond`, `eq:trick`),
  and Section 6.1.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2510_11237

/-! ### Non-Vacuity Joint-Inhabitation Witness -/

section NonVacuity

private def nvA : Matrix (Fin 3) (Fin 2) ℝ := !![2, 0; 0, 1; 0, 0]
private noncomputable def nvPsi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 4, 1]
private noncomputable def nvS1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 4 / 5, 1]
private noncomputable def nvS2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4 / 5, 1]
private def nvB : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
private def nvX0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable def nvX1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]

private lemma nvS1_subspace_embedding :
    nvS1 ≠ 1 ∧ nvS1.IsSubspaceEmbedding ⊤ (9 / 25) := by
  refine ⟨fun h ↦ ?_, by norm_num, by norm_num, fun y _ ↦ ?_⟩
  · have h11 : (4 / 5 : ℝ) = 1 := by
      simpa [nvS1] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) h
    norm_num at h11
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 : (nvS1.toEuclideanLin y).ofLp 0 = y.ofLp 0 := by
      change (nvS1 *ᵥ y.ofLp) 0 = _
      simp [nvS1, Matrix.mulVec_diagonal]
    have h1 : (nvS1.toEuclideanLin y).ofLp 1 = (4 / 5 : ℝ) * y.ofLp 1 := by
      change (nvS1 *ᵥ y.ofLp) 1 = _
      simp [nvS1, Matrix.mulVec_diagonal]
    have h2 : (nvS1.toEuclideanLin y).ofLp 2 = y.ofLp 2 := by
      change (nvS1 *ᵥ y.ofLp) 2 = _
      simp [nvS1, Matrix.mulVec_diagonal]
    rw [h0, h1, h2]
    simp only [Real.norm_eq_abs, sq_abs]
    constructor <;>
      nlinarith [sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1), sq_nonneg (y.ofLp 2)]

private lemma nvS2_subspace_embedding :
    nvS2 ≠ 1 ∧ nvS2.IsSubspaceEmbedding ⊤ (9 / 25) := by
  refine ⟨fun h ↦ ?_, by norm_num, by norm_num, fun y _ ↦ ?_⟩
  · have h00 : (4 / 5 : ℝ) = 1 := by
      simpa [nvS2] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num at h00
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (nvS2.toEuclideanLin y).ofLp 0 = (4 / 5 : ℝ) * y.ofLp 0 := by
      change (nvS2 *ᵥ y.ofLp) 0 = _
      simp [nvS2, Matrix.mulVec_diagonal]
    have h1 : (nvS2.toEuclideanLin y).ofLp 1 = y.ofLp 1 := by
      change (nvS2 *ᵥ y.ofLp) 1 = _
      simp [nvS2, Matrix.mulVec_diagonal]
    rw [h0, h1]
    simp only [Real.norm_eq_abs, sq_abs]
    constructor <;> nlinarith [sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]

private lemma nv_res_x0 : ‖nvA.toEuclideanLin nvX0 - nvB‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hc0 : (nvA.toEuclideanLin nvX0 - nvB).ofLp 0 = 1 := by
    change (nvA *ᵥ nvX0.ofLp - nvB.ofLp) 0 = 1
    simp [nvA, nvX0, nvB]
    norm_num
  have hc1 : (nvA.toEuclideanLin nvX0 - nvB).ofLp 1 = 0 := by
    change (nvA *ᵥ nvX0.ofLp - nvB.ofLp) 1 = 0
    simp [nvA, nvX0, nvB]
  have hc2 : (nvA.toEuclideanLin nvX0 - nvB).ofLp 2 = 0 := by
    change (nvA *ᵥ nvX0.ofLp - nvB.ofLp) 2 = 0
    simp [nvA, nvX0, nvB]
  rw [hc0, hc1, hc2]
  norm_num

private lemma nv_res_x1 : ‖nvA.toEuclideanLin nvX1 - nvB‖ ^ 2 = 0 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hc0 : (nvA.toEuclideanLin nvX1 - nvB).ofLp 0 = 0 := by
    change (nvA *ᵥ nvX1.ofLp - nvB.ofLp) 0 = 0
    simp [nvA, nvX1, nvB]
  have hc1 : (nvA.toEuclideanLin nvX1 - nvB).ofLp 1 = 0 := by
    change (nvA *ᵥ nvX1.ofLp - nvB.ofLp) 1 = 0
    simp [nvA, nvX1, nvB]
  have hc2 : (nvA.toEuclideanLin nvX1 - nvB).ofLp 2 = 0 := by
    change (nvA *ᵥ nvX1.ofLp - nvB.ofLp) 2 = 0
    simp [nvA, nvX1, nvB]
  rw [hc0, hc1, hc2]
  norm_num

private lemma nv_psi_x0_0 : (nvPsi.toEuclideanLin nvX0).ofLp 0 = 3 / 4 := by
  change (nvPsi *ᵥ nvX0.ofLp) 0 = 3 / 4
  simp [nvPsi, nvX0, Matrix.mulVec_diagonal]

private lemma nv_psi_x0_1 : (nvPsi.toEuclideanLin nvX0).ofLp 1 = 0 := by
  change (nvPsi *ᵥ nvX0.ofLp) 1 = 0
  simp [nvPsi, nvX0, Matrix.mulVec_diagonal]

private lemma nv_psi_x1_0 : (nvPsi.toEuclideanLin nvX1).ofLp 0 = 3 / 8 := by
  change (nvPsi *ᵥ nvX1.ofLp) 0 = 3 / 8
  simp [nvPsi, nvX1, Matrix.mulVec_diagonal]
  norm_num

private lemma nv_psi_x1_1 : (nvPsi.toEuclideanLin nvX1).ofLp 1 = 0 := by
  change (nvPsi *ᵥ nvX1.ofLp) 1 = 0
  simp [nvPsi, nvX1, Matrix.mulVec_diagonal]

private lemma nv_weight_pow : ((3 / 4 : ℝ) ^ 2 + 1 ^ 2) ^ (((1 : ℝ) - 2) / 2) = 4 / 5 := by
  have hbase : (3 / 4 : ℝ) ^ 2 + 1 ^ 2 = (5 / 4 : ℝ) ^ 2 := by norm_num
  have hexp : ((1 : ℝ) - 2) / 2 = -((1 : ℝ) / 2) := by norm_num
  rw [hbase, hexp, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by norm_num)]
  norm_num

private lemma nv_weighted_x0 :
    ‖(smoothWeights 1 1 (nvPsi.toEuclideanLin nvX0)).toEuclideanLin
      (nvPsi.toEuclideanLin nvX0)‖ ^ 2 = 9 / 20 := by
  rw [norm_smoothWeights_toEuclideanLin_sq, Fin.sum_univ_two,
    nv_psi_x0_0, nv_psi_x0_1, nv_weight_pow]
  norm_num

private lemma nv_weighted_x1 :
    ‖(smoothWeights 1 1 (nvPsi.toEuclideanLin nvX0)).toEuclideanLin
      (nvPsi.toEuclideanLin nvX1)‖ ^ 2 = 9 / 80 := by
  rw [norm_smoothWeights_toEuclideanLin_sq, Fin.sum_univ_two,
    nv_psi_x0_0, nv_psi_x0_1, nv_psi_x1_0, nv_psi_x1_1, nv_weight_pow]
  norm_num

/-- Concrete non-degenerate joint-inhabitation witness on `Fin 3` × `Fin 2`: there exist
nonzero `A : Matrix (Fin 3) (Fin 2) ℝ`, invertible non-identity `Ψ : Matrix (Fin 2) (Fin 2) ℝ`,
non-identity subspace embeddings `S₁`, `S₂` with `0 < ε₁, ε₂ < 1`, and nonzero vectors `b`, `x₀`,
`x₁` satisfying majorant decrease, smoothed objective decrease, and the relative sketched
decrease condition simultaneously. -/
theorem exists_nondegenerate_subspace_embedding_and_majorant :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (Ψ : Matrix (Fin 2) (Fin 2) ℝ)
      (S₁ : Matrix (Fin 3) (Fin 3) ℝ) (S₂ : Matrix (Fin 2) (Fin 2) ℝ)
      (ε₁ ε₂ : ℝ) (b : EuclideanSpace ℝ (Fin 3)) (x₀ x₁ : EuclideanSpace ℝ (Fin 2)),
      A ≠ 0 ∧ IsUnit Ψ ∧ Ψ ≠ 1 ∧ S₁ ≠ 1 ∧ S₂ ≠ 1 ∧
      0 < ε₁ ∧ ε₁ < 1 ∧ 0 < ε₂ ∧ ε₂ < 1 ∧
      S₁.IsSubspaceEmbedding ⊤ ε₁ ∧ S₂.IsSubspaceEmbedding ⊤ ε₂ ∧
      b ≠ 0 ∧ x₀ ≠ 0 ∧ x₁ ≠ 0 ∧
      quadraticMajorant 1 1 A b Ψ 1 x₀ x₁ < quadraticMajorant 1 1 A b Ψ 1 x₀ x₀ ∧
      smoothedObjective 1 1 A b Ψ 1 x₁ < smoothedObjective 1 1 A b Ψ 1 x₀ ∧
      let sketchedVal := fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
          1 * ‖S₂.toEuclideanLin
            ((smoothWeights 1 1 (Ψ.toEuclideanLin x₀)).toEuclideanLin
              (Ψ.toEuclideanLin x))‖ ^ 2
      2 * max ε₁ ε₂ / (1 - max ε₁ ε₂) ≤
        (sketchedVal x₀ - sketchedVal x₁) / sketchedVal x₁ := by
  refine ⟨nvA, nvPsi, nvS1, nvS2, 9 / 25, 9 / 25, nvB, nvX0, nvX1, ?_, ?_, ?_,
    nvS1_subspace_embedding.1, nvS2_subspace_embedding.1,
    by norm_num, by norm_num, by norm_num, by norm_num,
    nvS1_subspace_embedding.2, nvS2_subspace_embedding.2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 : (2 : ℝ) = 0 := by
      simpa [nvA] using congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) h
    norm_num at h00
  · refine ⟨⟨nvPsi, Matrix.diagonal ![4 / 3, 1], ?_, ?_⟩, rfl⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [nvPsi, Matrix.mul_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [nvPsi, Matrix.mul_apply]
  · intro h
    have h00 : (3 / 4 : ℝ) = 1 := by
      simpa [nvPsi] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num at h00
  · intro h
    have h0 : (1 : ℝ) = 0 := by
      simpa [nvB] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
    norm_num at h0
  · intro h
    have h0 : (1 : ℝ) = 0 := by
      simpa [nvX0] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num at h0
  · intro h
    have h0 : (1 / 2 : ℝ) = 0 := by
      simpa [nvX1] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num at h0
  · rw [quadraticMajorant_def, quadraticMajorant_def,
      nv_res_x0, nv_res_x1, nv_weighted_x0, nv_weighted_x1]
    linarith
  · have hsqrt0 : (((3 / 4 : ℝ) ^ 2 + 1 ^ 2) ^ ((1 : ℝ) / 2)) = 5 / 4 := by
      have hbase : (3 / 4 : ℝ) ^ 2 + 1 ^ 2 = (5 / 4 : ℝ) ^ 2 := by norm_num
      rw [hbase, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
    have hsqrt1 : (((3 / 8 : ℝ) ^ 2 + 1 ^ 2) ^ ((1 : ℝ) / 2)) < 9 / 8 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [smoothedObjective_def, smoothedObjective_def, Fin.sum_univ_two, Fin.sum_univ_two,
      nv_res_x0, nv_res_x1, nv_psi_x0_0, nv_psi_x0_1, nv_psi_x1_0, nv_psi_x1_1, hsqrt0]
    norm_num at hsqrt1 ⊢
    linarith
  · dsimp only
    have hS1_fix : ∀ v : EuclideanSpace ℝ (Fin 3), v.ofLp 1 = 0 →
        ‖nvS1.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      intro v hv1
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]
      have hc0 : (nvS1.toEuclideanLin v).ofLp 0 = v.ofLp 0 := by
        change (nvS1 *ᵥ v.ofLp) 0 = _
        simp [nvS1, Matrix.mulVec_diagonal]
      have hc1 : (nvS1.toEuclideanLin v).ofLp 1 = 0 := by
        change (nvS1 *ᵥ v.ofLp) 1 = 0
        simp [nvS1, Matrix.mulVec_diagonal, hv1]
      have hc2 : (nvS1.toEuclideanLin v).ofLp 2 = v.ofLp 2 := by
        change (nvS1 *ᵥ v.ofLp) 2 = _
        simp [nvS1, Matrix.mulVec_diagonal]
      rw [hc0, hc1, hc2, hv1]
    have hres0_1 : (nvA.toEuclideanLin nvX0 - nvB).ofLp 1 = 0 := by
      change (nvA *ᵥ nvX0.ofLp - nvB.ofLp) 1 = 0
      simp [nvA, nvX0, nvB]
    have hres1_1 : (nvA.toEuclideanLin nvX1 - nvB).ofLp 1 = 0 := by
      change (nvA *ᵥ nvX1.ofLp - nvB.ofLp) 1 = 0
      simp [nvA, nvX1, nvB]
    have hS2_scale : ∀ z : EuclideanSpace ℝ (Fin 2), z.ofLp 1 = 0 →
        ‖nvS2.toEuclideanLin z‖ ^ 2 = (16 / 25) * ‖z‖ ^ 2 := by
      intro z hz1
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      have hc0 : (nvS2.toEuclideanLin z).ofLp 0 = (4 / 5 : ℝ) * z.ofLp 0 := by
        change (nvS2 *ᵥ z.ofLp) 0 = _
        simp [nvS2, Matrix.mulVec_diagonal]
      have hc1 : (nvS2.toEuclideanLin z).ofLp 1 = 0 := by
        change (nvS2 *ᵥ z.ofLp) 1 = 0
        simp [nvS2, Matrix.mulVec_diagonal, hz1]
      rw [hc0, hc1, hz1]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    have hw0_1 :
        ((smoothWeights 1 1 (nvPsi.toEuclideanLin nvX0)).toEuclideanLin
          (nvPsi.toEuclideanLin nvX0)).ofLp 1 = 0 := by
      change (smoothWeights 1 1 (nvPsi.toEuclideanLin nvX0) *ᵥ
        (nvPsi.toEuclideanLin nvX0).ofLp) 1 = 0
      simp [nvPsi, nvX0, Matrix.mulVec]
    have hw1_1 :
        ((smoothWeights 1 1 (nvPsi.toEuclideanLin nvX0)).toEuclideanLin
          (nvPsi.toEuclideanLin nvX1)).ofLp 1 = 0 := by
      change (smoothWeights 1 1 (nvPsi.toEuclideanLin nvX0) *ᵥ
        (nvPsi.toEuclideanLin nvX1).ofLp) 1 = 0
      simp [nvPsi, nvX1, Matrix.mulVec]
    rw [hS1_fix _ hres0_1, hS1_fix _ hres1_1, nv_res_x0, nv_res_x1,
      hS2_scale _ hw0_1, hS2_scale _ hw1_1, nv_weighted_x0, nv_weighted_x1]
    norm_num

end NonVacuity

/-! ### Compiling Counterexamples for Errata -/

section Errata

private lemma fin1_one_toEuclideanLin (x : EuclideanSpace ℝ (Fin 1)) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x = x := by
  ext i
  fin_cases i
  change ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x.ofLp) 0 = x.ofLp 0
  simp

private lemma fin1_norm_sq (u v : EuclideanSpace ℝ (Fin 1)) :
    ‖u - v‖ ^ 2 = (u.ofLp 0 - v.ofLp 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs]

private lemma fin1_smoothWeights_norm_sq (z₀ z : EuclideanSpace ℝ (Fin 1)) :
    ‖(smoothWeights 1 1 z₀).toEuclideanLin z‖ ^ 2 =
      (z.ofLp 0) ^ 2 / Real.sqrt ((z₀.ofLp 0) ^ 2 + 1) := by
  rw [norm_smoothWeights_toEuclideanLin_sq, Fin.sum_univ_one]
  have hpos : 0 < (z₀.ofLp 0) ^ 2 + 1 := by positivity
  have hexp : ((1 : ℝ) - 2) / 2 = -((1 : ℝ) / 2) := by norm_num
  have hone : (1 : ℝ) ^ 2 = 1 := one_pow 2
  rw [hone, hexp, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm]

private lemma fin1_smul_one_norm (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖(c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x‖ = |c| * ‖x‖ := by
  have hvec : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x = c • x := by
    ext i
    fin_cases i
    change ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ x.ofLp) 0 = c * x.ofLp 0
    simp [Matrix.smul_mulVec]
  rw [hvec, norm_smul, Real.norm_eq_abs]

private lemma fin1_smul_one_norm_sq (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖(c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
  rw [fin1_smul_one_norm, mul_pow, sq_abs]

/-- **Erratum 1 counterexample (`eq:smoothed` majorization and monotonicity).**
For `A = Ψ = I₁`, `p = τ = λ = 1`, `x₀ = 1`, `b = 1 + 3 / (4 √2)`, and the exact majorant
minimizer `x₁ = (4 √2 + 3) / (4 √2 + 4)`:
1. No vertical shift `c` makes `‖A x - b‖₂² + ‖W^{1,1}(Ψ x₀) Ψ x‖₂² + c` both agree with
   `literalSmoothedObjective` at `x₀` and upper-bound it at `x = 1/2`.
2. `x₁` minimizes `quadraticMajorant 1 1 A b Ψ 1 x₀` globally and satisfies the exact-sketch
   (`S₁ = S₂ = I₁`, `ε₁ = ε₂ = 0`) relative decrease condition strictly, yet
   `literalSmoothedObjective 1 1 A b Ψ 1 x₀ < literalSmoothedObjective 1 1 A b Ψ 1 x₁`. -/
theorem counterexample_literal_smoothed_majorant_and_monotonicity :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ψ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let b : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 + 3 / (4 * Real.sqrt 2))
    let x₁ : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4))
    (∀ c : ℝ,
      let Q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
        ‖A.toEuclideanLin x - b‖ ^ 2 +
          ‖(smoothWeights 1 1 (Ψ.toEuclideanLin x₀)).toEuclideanLin
            (Ψ.toEuclideanLin x)‖ ^ 2 + c
      ¬ (Q x₀ = literalSmoothedObjective 1 1 A b Ψ 1 x₀ ∧
        ∀ x : EuclideanSpace ℝ (Fin 1), literalSmoothedObjective 1 1 A b Ψ 1 x ≤ Q x)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      quadraticMajorant 1 1 A b Ψ 1 x₀ x₁ ≤ quadraticMajorant 1 1 A b Ψ 1 x₀ x) ∧
    (let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
     let S₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
     let hatQ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
       ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
         1 * ‖S₂.toEuclideanLin
           ((smoothWeights 1 1 (Ψ.toEuclideanLin x₀)).toEuclideanLin
             (Ψ.toEuclideanLin x))‖ ^ 2
     2 * max (0 : ℝ) 0 / (1 - max (0 : ℝ) 0) < (hatQ x₀ - hatQ x₁) / hatQ x₁) ∧
    literalSmoothedObjective 1 1 A b Ψ 1 x₀ < literalSmoothedObjective 1 1 A b Ψ 1 x₁ := by
  intro A Ψ x₀ b x₁
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hQ_eval : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      ‖A.toEuclideanLin x - b‖ ^ 2 +
        ‖(smoothWeights 1 1 (Ψ.toEuclideanLin x₀)).toEuclideanLin
          (Ψ.toEuclideanLin x)‖ ^ 2 + c =
        (x.ofLp 0 - (1 + 3 / (4 * Real.sqrt 2))) ^ 2 +
          (x.ofLp 0) ^ 2 / Real.sqrt 2 + c := by
    intro c x
    simp only [A, Ψ, fin1_one_toEuclideanLin, fin1_norm_sq, fin1_smoothWeights_norm_sq]
    have hx0 : (x₀.ofLp 0) ^ 2 + 1 = 2 := by simp [x₀]; norm_num
    have hb0 : b.ofLp 0 = 1 + 3 / (4 * Real.sqrt 2) := rfl
    rw [hx0, hb0]
  have hlit_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      literalSmoothedObjective 1 1 A b Ψ 1 x =
        (x.ofLp 0 - (1 + 3 / (4 * Real.sqrt 2))) ^ 2 +
          (x.ofLp 0) ^ 2 / Real.sqrt ((x.ofLp 0) ^ 2 + 1) := by
    intro x
    rw [literalSmoothedObjective_def]
    simp only [A, Ψ, fin1_one_toEuclideanLin, fin1_norm_sq, fin1_smoothWeights_norm_sq, one_mul]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c Q ⟨h0, hmaj⟩
    have hc : c = 0 := by
      have h0' := h0
      simp only [Q, hQ_eval, hlit_eval] at h0'
      have hx0 : x₀.ofLp 0 = 1 := rfl
      rw [hx0] at h0'
      norm_num at h0'
      linarith
    let xHalf : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    have hhalf := hmaj xHalf
    simp only [Q, hQ_eval, hlit_eval, hc, add_zero] at hhalf
    have hxh : xHalf.ofLp 0 = 1 / 2 := rfl
    rw [hxh] at hhalf
    have hsq_lt : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1) < Real.sqrt 2 :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq_pos : 0 < Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1) := Real.sqrt_pos.mpr (by norm_num)
    have hdiv_lt :
        (1 / 2 : ℝ) ^ 2 / Real.sqrt 2 < (1 / 2 : ℝ) ^ 2 / Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1) :=
      div_lt_div_of_pos_left (by norm_num) hsq_pos hsq_lt
    linarith
  · intro x
    rw [quadraticMajorant_def, quadraticMajorant_def, one_mul, one_mul]
    have h1 := hQ_eval (quadraticMajorantConst 1 1 Ψ 1 x₀) x₁
    have h2 := hQ_eval (quadraticMajorantConst 1 1 Ψ 1 x₀) x
    dsimp only at h1 h2
    rw [h1, h2]
    have hx1 : x₁.ofLp 0 = (4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4) := rfl
    rw [hx1]
    have hden : 4 * Real.sqrt 2 + 4 ≠ 0 := by linarith
    have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
    have hdiff :
        ((x.ofLp 0 - (1 + 3 / (4 * Real.sqrt 2))) ^ 2 +
            (x.ofLp 0) ^ 2 / Real.sqrt 2 + quadraticMajorantConst 1 1 Ψ 1 x₀) -
          (((4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4) -
              (1 + 3 / (4 * Real.sqrt 2))) ^ 2 +
            ((4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4)) ^ 2 / Real.sqrt 2 +
            quadraticMajorantConst 1 1 Ψ 1 x₀) =
          (1 + 1 / Real.sqrt 2) *
            (x.ofLp 0 - (4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4)) ^ 2 := by
      field_simp [hden, hs2_ne]
      ring
    have hnonneg :
        0 ≤ (1 + 1 / Real.sqrt 2) *
          (x.ofLp 0 - (4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4)) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    linarith
  · dsimp only
    simp only [fin1_one_toEuclideanLin, one_mul]
    have h0 := hQ_eval 0 x₀
    have h1 := hQ_eval 0 x₁
    simp only [add_zero] at h0 h1
    rw [h0, h1]
    have hx0 : x₀.ofLp 0 = 1 := rfl
    have hx1 : x₁.ofLp 0 = (4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4) := rfl
    rw [hx0, hx1]
    have hden : 4 * Real.sqrt 2 + 4 ≠ 0 := by linarith
    have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
    have hhat1_pos :
        0 < ((4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4) -
            (1 + 3 / (4 * Real.sqrt 2))) ^ 2 +
          ((4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4)) ^ 2 / Real.sqrt 2 := by
      positivity
    have hhat_lt :
        ((4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4) -
            (1 + 3 / (4 * Real.sqrt 2))) ^ 2 +
          ((4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4)) ^ 2 / Real.sqrt 2 <
        (1 - (1 + 3 / (4 * Real.sqrt 2))) ^ 2 + 1 ^ 2 / Real.sqrt 2 := by
      have hid :
          ((1 - (1 + 3 / (4 * Real.sqrt 2))) ^ 2 + 1 ^ 2 / Real.sqrt 2) -
            (((4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4) -
                (1 + 3 / (4 * Real.sqrt 2))) ^ 2 +
              ((4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4)) ^ 2 / Real.sqrt 2) =
            (1 + 1 / Real.sqrt 2) *
              (1 - (4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4)) ^ 2 := by
        field_simp [hden, hs2_ne]
        ring
      have hne : (1 : ℝ) - (4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4) ≠ 0 := by
        rw [ne_eq, sub_eq_zero, eq_div_iff hden]
        linarith
      have hpos :
          0 < (1 + 1 / Real.sqrt 2) *
            (1 - (4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4)) ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero hne)
      linarith
    have hzero : 2 * max (0 : ℝ) 0 / (1 - max (0 : ℝ) 0) = 0 := by norm_num
    rw [hzero]
    exact div_pos (sub_pos.mpr hhat_lt) hhat1_pos
  · rw [hlit_eval, hlit_eval]
    have hx0 : x₀.ofLp 0 = 1 := rfl
    have hx1 : x₁.ofLp 0 = (4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4) := rfl
    rw [hx0, hx1]
    have hs2_lo : (141421 / 100000 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hs2_hi : Real.sqrt 2 < (141422 / 100000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hlit0_lt_one :
        (1 - (1 + 3 / (4 * Real.sqrt 2))) ^ 2 + 1 ^ 2 / Real.sqrt (1 ^ 2 + 1) < 1 := by
      have h12 : (1 : ℝ) ^ 2 + 1 = 2 := by norm_num
      rw [h12]
      have hterm1 : (1 - (1 + 3 / (4 * Real.sqrt 2))) ^ 2 = 9 / 32 := by
        have hsub : 1 - (1 + 3 / (4 * Real.sqrt 2)) = -(3 / (4 * Real.sqrt 2)) := by ring
        rw [hsub, neg_sq, div_pow, mul_pow, hs2_sq]
        norm_num
      rw [hterm1]
      have hdiv : 1 ^ 2 / Real.sqrt 2 < 23 / 32 := by
        rw [one_pow, div_lt_div_iff₀ hs2_pos (by norm_num)]
        linarith
      linarith
    set t₁ : ℝ := (4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 + 4)
    have ht1_lo : (89644 / 100000 : ℝ) < t₁ := by
      dsimp [t₁]
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have ht1_hi : t₁ < (89645 / 100000 : ℝ) := by
      dsimp [t₁]
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have ht1_pos : 0 < t₁ := by linarith
    have ht1_sq_lo : (803604 / 1000000 : ℝ) < t₁ ^ 2 := by nlinarith
    have ht1_sq_hi : t₁ ^ 2 < (803623 / 1000000 : ℝ) := by nlinarith
    have hsqrt_t1 : Real.sqrt (t₁ ^ 2 + 1) < (1343 / 1000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hsqrt_t1_pos : 0 < Real.sqrt (t₁ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hpen_lo : (598364 / 1000000 : ℝ) < t₁ ^ 2 / Real.sqrt (t₁ ^ 2 + 1) := by
      rw [lt_div_iff₀ hsqrt_t1_pos]
      nlinarith
    have hres_lo :
        (401803 / 1000000 : ℝ) < (t₁ - (1 + 3 / (4 * Real.sqrt 2))) ^ 2 := by
      have hgap : (63388 / 100000 : ℝ) < (1 + 3 / (4 * Real.sqrt 2)) - t₁ := by
        have hdiff : (1 + 3 / (4 * Real.sqrt 2)) - t₁ =
            (4 * Real.sqrt 2 + 3) / (4 * Real.sqrt 2 * (Real.sqrt 2 + 1)) := by
          dsimp [t₁]
          field_simp [hs2_pos.ne', (show Real.sqrt 2 + 1 ≠ 0 by linarith)]
          ring
        rw [hdiff, lt_div_iff₀ (by positivity)]
        nlinarith
      nlinarith
    linarith

/-- **Erratum 2 counterexample (linear-norm vs. squared-norm subspace embedding threshold).**
With `A = Ψ = I₁`, `p = τ = λ = 1`, `x₀ = b = 3`, `S₁ = (1/2) I₁`, and `S₂ = (3/2) I₁`, both
`S₁` and `S₂` satisfy the linear-norm subspace embedding property (`IsNormSubspaceEmbedding`)
with `ε = 1 / 2`, and the sketched minimizer `x₁ = 3 / (1 + 9 / √10)` satisfies the relative
sketched decrease threshold `2 ε / (1 - ε) = 2`, yet
`smoothedObjective 1 1 A b Ψ 1 x₀ < smoothedObjective 1 1 A b Ψ 1 x₁`. -/
theorem counterexample_norm_embedding_threshold :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ψ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 : ℝ))
    let b : EuclideanSpace ℝ (Fin 1) := x₀
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let S₂ : Matrix (Fin 1) (Fin 1) ℝ := (3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let x₁ : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 (fun _ : Fin 1 ↦ 3 / (1 + 9 / Real.sqrt 10))
    let hatQ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
        1 * ‖S₂.toEuclideanLin
          ((smoothWeights 1 1 (Ψ.toEuclideanLin x₀)).toEuclideanLin
            (Ψ.toEuclideanLin x))‖ ^ 2
    IsNormSubspaceEmbedding S₁ ⊤ (1 / 2) ∧
    IsNormSubspaceEmbedding S₂ ⊤ (1 / 2) ∧
    2 * (1 / 2 : ℝ) / (1 - 1 / 2) ≤ (hatQ x₀ - hatQ x₁) / hatQ x₁ ∧
    smoothedObjective 1 1 A b Ψ 1 x₀ < smoothedObjective 1 1 A b Ψ 1 x₁ := by
  intro A Ψ x₀ b S₁ S₂ x₁ hatQ
  have hs10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isNormSubspaceEmbedding_iff]
    refine ⟨by norm_num, by norm_num, fun x _ ↦ ?_⟩
    simp only [S₁, fin1_smul_one_norm]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    constructor <;> nlinarith [norm_nonneg x]
  · rw [isNormSubspaceEmbedding_iff]
    refine ⟨by norm_num, by norm_num, fun x _ ↦ ?_⟩
    simp only [S₂, fin1_smul_one_norm]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    constructor <;> nlinarith [norm_nonneg x]
  · have hhat_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
        hatQ x = (1 / 4 : ℝ) * (x.ofLp 0 - 3) ^ 2 +
          (9 / 4 : ℝ) * ((x.ofLp 0) ^ 2 / Real.sqrt 10) := by
      intro x
      simp only [hatQ, A, Ψ, S₁, S₂, fin1_one_toEuclideanLin, fin1_smul_one_norm_sq,
        fin1_norm_sq, fin1_smoothWeights_norm_sq, one_mul]
      have hx0 : (x₀.ofLp 0) ^ 2 + 1 = 10 := by simp [x₀]; norm_num
      have hb0 : b.ofLp 0 = 3 := rfl
      rw [hx0, hb0]
      norm_num
    rw [hhat_eval x₀, hhat_eval x₁]
    have hx0 : x₀.ofLp 0 = 3 := rfl
    have hx1 : x₁.ofLp 0 = 3 / (1 + 9 / Real.sqrt 10) := rfl
    rw [hx0, hx1]
    set w : ℝ := 1 / Real.sqrt 10
    have hw_pos : 0 < w := by positivity
    have hden : 1 + 9 * w ≠ 0 := by linarith
    have hhat0 :
        (1 / 4 : ℝ) * (3 - 3) ^ 2 + (9 / 4 : ℝ) * (3 ^ 2 / Real.sqrt 10) =
          (81 / 4 : ℝ) * w := by
      dsimp [w]
      ring
    have hhat1 :
        (1 / 4 : ℝ) * (3 / (1 + 9 / Real.sqrt 10) - 3) ^ 2 +
          (9 / 4 : ℝ) * ((3 / (1 + 9 / Real.sqrt 10)) ^ 2 / Real.sqrt 10) =
          (81 / 4 : ℝ) * w / (1 + 9 * w) := by
      have hrew : 3 / (1 + 9 / Real.sqrt 10) = 3 / (1 + 9 * w) := by
        dsimp [w]
        ring
      have hrew2 : (3 / (1 + 9 * w)) ^ 2 / Real.sqrt 10 =
          (3 / (1 + 9 * w)) ^ 2 * w := by
        dsimp [w]
        ring
      rw [hrew, hrew2]
      field_simp [hden]
      ring
    rw [hhat0, hhat1]
    have hratio :
        ((81 / 4 : ℝ) * w - (81 / 4 : ℝ) * w / (1 + 9 * w)) /
          ((81 / 4 : ℝ) * w / (1 + 9 * w)) = 9 * w := by
      field_simp [hden, hw_pos.ne']
      ring
    rw [hratio]
    have hlhs : 2 * (1 / 2 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
    rw [hlhs]
    dsimp [w]
    rw [mul_one_div, le_div_iff₀ hs10_pos]
    have hs10_lt : Real.sqrt 10 < 9 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · rw [smoothedObjective_def, smoothedObjective_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [A, Ψ, fin1_one_toEuclideanLin, fin1_norm_sq]
    have hx0 : x₀.ofLp 0 = 3 := rfl
    have hx1 : x₁.ofLp 0 = 3 / (1 + 9 / Real.sqrt 10) := rfl
    rw [hx0, hx1]
    have hpow0 : ((3 : ℝ) ^ 2 + 1 ^ 2) ^ ((1 : ℝ) / 2) = Real.sqrt 10 := by
      have hbase : (3 : ℝ) ^ 2 + 1 ^ 2 = 10 := by norm_num
      rw [hbase, ← Real.sqrt_eq_rpow]
    rw [hpow0]
    have hlhs_lt : (3 - 3) ^ 2 + 2 * 1 / 1 * Real.sqrt 10 < 7 := by
      have hs10_lt : Real.sqrt 10 < 7 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    have hs10_lo : (31 / 10 : ℝ) < Real.sqrt 10 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hs10_hi : Real.sqrt 10 < (32 / 10 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    set t₁ : ℝ := 3 / (1 + 9 / Real.sqrt 10)
    have ht1_lo : (768 / 1000 : ℝ) < t₁ := by
      dsimp [t₁]
      have h9 : 9 / Real.sqrt 10 < 2904 / 1000 := by
        rw [div_lt_iff₀ hs10_pos]
        linarith
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have ht1_hi : t₁ < (79 / 100 : ℝ) := by
      dsimp [t₁]
      have h9 : 28125 / 10000 < 9 / Real.sqrt 10 := by
        rw [lt_div_iff₀ hs10_pos]
        linarith
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have ht1_pos : 0 < t₁ := by linarith
    have hsqrt_t1 : (126 / 100 : ℝ) < (t₁ ^ 2 + 1 ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]
      nlinarith
    have hres_gt : (488 / 100 : ℝ) < (t₁ - 3) ^ 2 := by nlinarith
    linarith

/-- **Erratum 3 counterexample (dense sketching commutation in equation (5.9), `eq:trick`).**
For `S₂ = [1, 1] ∈ ℝ^{1 × 2}` and `W = diag(1, 2)`, `S₂ S₂ᵀ = 2 I₁` is invertible (`IsUnit`),
yet `S₂ W ≠ (S₂ W S₂ᵀ (S₂ S₂ᵀ)⁻¹) S₂`. -/
theorem counterexample_dense_commutation_eq_trick :
    let S₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    IsUnit (S₂ * S₂ᵀ) ∧ S₂ * W ≠ (S₂ * W * S₂ᵀ * (S₂ * S₂ᵀ)⁻¹) * S₂ := by
  intro S₂ W
  have hSS : S₂ * S₂ᵀ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [S₂, Matrix.mul_apply]
  have hSS_inv : (S₂ * S₂ᵀ)⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hSS]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  refine ⟨?_, ?_⟩
  · rw [hSS]
    refine ⟨⟨(2 : ℝ) • 1, (2⁻¹ : ℝ) • 1, ?_, ?_⟩, rfl⟩
    · ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply]
    · ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply]
  · intro heq
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 0) heq
    rw [hSS_inv] at h00
    simp [S₂, W, Matrix.mul_apply] at h00
    norm_num at h00

/-- **Erratum 4 counterexample (GCV regularized pseudoinverse factor in Section 2.1).**
For `A_k = 2 I₂` and `λ = 1`, the literal expression
`A_k (A_k^T A_k + λ I₂)^{-1} A_k^T` is conformable as a `2 × 2` matrix, yet
`A_k * (A_k (A_k^T A_k + λ I₂)^{-1} A_k^T) ≠ A_k * A_k.tikhonovMatrix λ` (`8 / 5 ≠ 4 / 5`). -/
theorem counterexample_gcv_pseudoinverse_factor :
    let Ak : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let lam : ℝ := 1
    let AkDagLiteral : Matrix (Fin 2) (Fin 2) ℝ :=
      Ak * (Akᵀ * Ak + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Akᵀ
    Ak * AkDagLiteral ≠ Ak * Ak.tikhonovMatrix lam := by
  intro Ak lam AkDagLiteral
  have hgram : Akᵀ * Ak + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ak, lam] <;> norm_num
  have hinv : (Akᵀ * Ak + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (5⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hgram]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hinv2 : (Akᴴ * Ak + (lam : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (5⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hinv]
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  dsimp only [AkDagLiteral] at h00
  rw [Ak.tikhonovMatrix_def, hinv] at h00
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h00
  rw [hinv2] at h00
  simp [Ak] at h00

end Errata

/-! ### Section 6.1 Toeplitz Predictor Correlation Matrix -/

section NumericalExamples

/-- The $n \times n$ Toeplitz predictor correlation matrix
$\mathbf{\Sigma}_{i,j} = \rho^{|i - j|}$ from Section 6.1 (`arXiv:2510.11237`). -/
@[expose] def toeplitzCorrMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))

/-- Definitional unfolding of `toeplitzCorrMatrix`. -/
theorem toeplitzCorrMatrix_def (n : ℕ) (ρ : ℝ) :
    toeplitzCorrMatrix n ρ =
      Matrix.of fun (i j : Fin n) ↦ ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) :=
  rfl

/-- Entrywise evaluation of `toeplitzCorrMatrix`. -/
@[simp]
theorem toeplitzCorrMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin n) :
    toeplitzCorrMatrix n ρ i j = ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) :=
  rfl

/-- Symmetry of the Toeplitz correlation matrix `toeplitzCorrMatrix n ρ`. -/
theorem toeplitzCorrMatrix_isSymm (n : ℕ) (ρ : ℝ) :
    (toeplitzCorrMatrix n ρ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, toeplitzCorrMatrix_apply]
  congr 1
  rw [← neg_sub, Int.natAbs_neg]

/-- Unit diagonal entries of `toeplitzCorrMatrix n ρ`. -/
theorem toeplitzCorrMatrix_diag (n : ℕ) (ρ : ℝ) (i : Fin n) :
    toeplitzCorrMatrix n ρ i i = 1 := by
  simp [toeplitzCorrMatrix_apply]

/-- Positive semidefiniteness of the $2 \times 2$ Toeplitz correlation matrix for `|ρ| ≤ 1`. -/
theorem toeplitzCorrMatrix_posSemidef_fin_two {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (toeplitzCorrMatrix 2 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(toeplitzCorrMatrix 2 ρ).conjTranspose_eq_transpose_of_trivial.trans
    (toeplitzCorrMatrix_isSymm 2 ρ), fun x ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
    toeplitzCorrMatrix_apply]
  norm_num
  have hρ_sq : ρ ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg ρ, le_abs_self ρ, neg_le_abs ρ]
  nlinarith [sq_nonneg (x 0 + ρ * x 1), sq_nonneg (x 1)]

end NumericalExamples

end Papers.arxiv_2510_11237
