module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derik T. Boonstra, Rakheon Kim, Dean M.
   Young, "Subspace Ordering for Maximum Response Preservation in Sufficient Dimension
   Reduction", arXiv:2510.27593 (v2), https://arxiv.org/abs/2510.27593. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27593.Defs
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Metric Properties of the Subspace Distance $\mathcal{D}(\mathcal{S}_1, \mathcal{S}_2)$

Formalizes the properties of the orthogonal-projector Frobenius subspace distance
$\mathcal{D}(\mathcal{S}_1, \mathcal{S}_2) =
\|\mathbf{P}_{\mathcal{S}_1} - \mathbf{P}_{\mathcal{S}_2}\|_F / \sqrt{2d}$
used in Section 4 (`\eqref{eq:D}`) of Boonstra, Kim, and Young (`arXiv:2510.27593v2`).

Uses `TauCeti.Analysis.Matrix.Frobenius` (`Matrix.frobenius_inner_eq_trace_conjTranspose_mul`) for
the Frobenius norm-trace identity and `orthProjMatrix` from `Defs.lean`.

## Main declarations

- `Papers.arxiv_2510_27593.subspaceDistance_nonneg`
- `Papers.arxiv_2510_27593.subspaceDistance_symm`
- `Papers.arxiv_2510_27593.subspaceDistance_self`
- `Papers.arxiv_2510_27593.subspaceDistance_triangle`
- `Papers.arxiv_2510_27593.subspaceDistance_eq_zero_iff`
- `Papers.arxiv_2510_27593.subspaceDistance_le_one`
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27593

open Real
open scoped BigOperators Matrix RealInnerProductSpace

section SubspaceDistanceProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of the subspace distance $\mathcal{D}(\mathcal{S}_1, \mathcal{S}_2) \ge 0$. -/
theorem subspaceDistance_nonneg (d : ℕ) (S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ ι)) :
    0 ≤ subspaceDistance d S₁ S₂ := by
  rw [subspaceDistance_def]
  dsimp only
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Symmetry of the subspace distance
$\mathcal{D}(\mathcal{S}_1, \mathcal{S}_2) = \mathcal{D}(\mathcal{S}_2, \mathcal{S}_1)$. -/
theorem subspaceDistance_symm (d : ℕ) (S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceDistance d S₁ S₂ = subspaceDistance d S₂ S₁ := by
  rw [subspaceDistance_def, subspaceDistance_def]
  dsimp only
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  rw [norm_sub_rev]

/-- Self-distance vanishes: $\mathcal{D}(\mathcal{S}, \mathcal{S}) = 0$. -/
@[simp]
theorem subspaceDistance_self (d : ℕ) (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceDistance d S S = 0 := by
  rw [subspaceDistance_def]
  dsimp only
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  simp

/-- Triangle inequality for the subspace distance:
$\mathcal{D}(\mathcal{S}_1, \mathcal{S}_3) \le
\mathcal{D}(\mathcal{S}_1, \mathcal{S}_2) + \mathcal{D}(\mathcal{S}_2, \mathcal{S}_3)$. -/
theorem subspaceDistance_triangle (d : ℕ) (S₁ S₂ S₃ : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceDistance d S₁ S₃ ≤ subspaceDistance d S₁ S₂ + subspaceDistance d S₂ S₃ := by
  rw [subspaceDistance_def, subspaceDistance_def, subspaceDistance_def]
  dsimp only
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc ‖orthProjMatrix S₁ - orthProjMatrix S₃‖
    _ = ‖(orthProjMatrix S₁ - orthProjMatrix S₂) + (orthProjMatrix S₂ - orthProjMatrix S₃)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖orthProjMatrix S₁ - orthProjMatrix S₂‖ + ‖orthProjMatrix S₂ - orthProjMatrix S₃‖ :=
        norm_add_le _ _

/-- Definiteness of $\mathcal{D}(\mathcal{S}_1, \mathcal{S}_2)$ for $d > 0$:
$\mathcal{D}(\mathcal{S}_1, \mathcal{S}_2) = 0 \iff \mathcal{S}_1 = \mathcal{S}_2$. -/
theorem subspaceDistance_eq_zero_iff {d : ℕ} (hd : 0 < d)
    (S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceDistance d S₁ S₂ = 0 ↔ S₁ = S₂ := by
  rw [subspaceDistance_def]
  dsimp only
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  have hden : 0 < Real.sqrt (2 * (d : ℝ)) := by positivity
  rw [div_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by rw [h])⟩
  rcases h with hmat | hden0
  · have hlin : S₁.starProjection.toLinearMap = S₂.starProjection.toLinearMap := by
      rw [← Submodule.toEuclideanLin_starProjectionMatrix S₁,
        ← Submodule.toEuclideanLin_starProjectionMatrix S₂]
      exact congrArg Matrix.toEuclideanLin hmat
    ext x
    constructor
    · intro hx
      have h1 : S₁.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
      have h2 : x = S₂.starProjection x := by
        simpa [h1] using LinearMap.congr_fun hlin x
      exact Submodule.starProjection_eq_self_iff.mp h2.symm
    · intro hx
      have h2 : S₂.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
      have h1 : x = S₁.starProjection x := by
        simpa [h2] using (LinearMap.congr_fun hlin x).symm
      exact Submodule.starProjection_eq_self_iff.mp h1.symm
  · exact absurd hden0 hden.ne'

private lemma orthProjMatrix_trace (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (orthProjMatrix S).trace = Module.finrank ℝ S := by
  have hmat : orthProjMatrix S =
      LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
        (EuclideanSpace.basisFun ι ℝ).toBasis S.starProjection.toLinearMap := by
    rw [← Submodule.toEuclideanLin_starProjectionMatrix S,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (LinearMap.toMatrix_toLin _ _ _).symm
  rw [hmat, ← LinearMap.trace_eq_matrix_trace]
  have hproj : LinearMap.IsProj S S.starProjection.toLinearMap :=
    ⟨fun x ↦ Submodule.starProjection_apply_mem S x,
      fun x hx ↦ Submodule.starProjection_eq_self_iff.mpr hx⟩
  exact hproj.trace

/-- When $\dim \mathcal{S}_1 = \dim \mathcal{S}_2 = d > 0$, the subspace distance satisfies
$\mathcal{D}(\mathcal{S}_1, \mathcal{S}_2) \le 1$. -/
theorem subspaceDistance_le_one {d : ℕ} (hd : 0 < d)
    {S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hd₁ : Module.finrank ℝ S₁ = d) (hd₂ : Module.finrank ℝ S₂ = d) :
    subspaceDistance d S₁ S₂ ≤ 1 := by
  rw [subspaceDistance_def]
  dsimp only
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := ι) (n := ι)
  have hden_pos : 0 < Real.sqrt (2 * (d : ℝ)) := by positivity
  rw [div_le_one hden_pos]
  let P₁ : Matrix ι ι ℝ := orthProjMatrix S₁
  let P₂ : Matrix ι ι ℝ := orthProjMatrix S₂
  have hP₁_symm : P₁ᵀ = P₁ := (Submodule.isHermitian_starProjectionMatrix S₁).eq
  have hP₂_symm : P₂ᵀ = P₂ := (Submodule.isHermitian_starProjectionMatrix S₂).eq
  have hP₁_idem : P₁ * P₁ = P₁ := (Submodule.isIdempotentElem_starProjectionMatrix S₁).eq
  have hP₂_idem : P₂ * P₂ = P₂ := (Submodule.isIdempotentElem_starProjectionMatrix S₂).eq
  have hP₁_tr : P₁.trace = d := by rw [orthProjMatrix_trace, hd₁]
  have hP₂_tr : P₂.trace = d := by rw [orthProjMatrix_trace, hd₂]
  have hprod_nonneg : 0 ≤ (P₁ * P₂).trace := by
    have hprod_eq : (P₁ * P₂).trace = ((P₁ * P₂)ᵀ * (P₁ * P₂)).trace := by
      calc (P₁ * P₂).trace = ((P₁ * P₁) * (P₂ * P₂)).trace := by rw [hP₁_idem, hP₂_idem]
        _ = (P₁ * (P₁ * (P₂ * P₂))).trace := by simp only [Matrix.mul_assoc]
        _ = (P₁ * ((P₁ * P₂) * P₂)).trace := by simp only [Matrix.mul_assoc]
        _ = (P₂ * (P₁ * (P₁ * P₂))).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((P₂ * P₁) * (P₁ * P₂)).trace := by simp only [Matrix.mul_assoc]
        _ = ((P₁ * P₂)ᵀ * (P₁ * P₂)).trace := by
            rw [Matrix.transpose_mul, hP₁_symm, hP₂_symm]
    rw [hprod_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial (P₁ * P₂),
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hdiff_sq : ‖P₁ - P₂‖ ^ 2 ≤ 2 * (d : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, hP₁_symm, hP₂_symm,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP₁_idem, hP₂_idem,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hP₁_tr, hP₂_tr,
      Matrix.trace_mul_comm P₂ P₁]
    linarith
  calc ‖P₁ - P₂‖ = Real.sqrt (‖P₁ - P₂‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_le_sqrt hdiff_sq

end SubspaceDistanceProperties

end Papers.arxiv_2510_27593
