module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Alexanderian, Hugo Díaz, Vishwas Rao,
   Arvind K. Saibaba, "Optimal sensor placement under model uncertainty in the weak-constraint
   4D-Var framework", arXiv:2502.00150, https://arxiv.org/abs/2502.00150. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.PivotedQR
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Papers.arxiv_2502_00150.StrongConstraintComparison

import PaperLib.Analysis.Matrix.LogDetLoewner
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Subset Selection and Randomized Adjoint-Free OED for WC4D-Var

This module formalizes Section 5 of Alexanderian, Díaz, Rao,
and Saibaba (`arXiv:2502.00150`), developing Golub–Klema–Stewart (GKS) column subset selection,
time-dependent reshaping, and Randomized Adjoint-Free Optimal Experimental Design (RAF-OED).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix MatrixOrder RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_00150

/-! ### Snapshot Block Partition and Reshaped Matrix `A_R` -/

namespace LinearGaussianAssimilation

variable {nT dS ns : ℕ} (M : LinearGaussianAssimilation nT dS ns)

/-- Snapshot observation block `A_\ell ∈ ℝ^{N_d × n_s}` at time index `\ell` (`0 ≤ \ell ≤ n_T`)
from the column partition `A = [A_0 \cdots A_{n_T}]`. -/
def snapshotObsBlock (l : Fin (nT + 1)) :
    Matrix (Fin (nT + 1) × Fin dS) (Fin ns) ℝ :=
  fun p s ↦ M.precondObsMatrix p (l, s)

theorem snapshotObsBlock_def (l : Fin (nT + 1)) :
    M.snapshotObsBlock l = fun p s ↦ M.precondObsMatrix p (l, s) := by rfl

@[simp]
theorem snapshotObsBlock_apply (l : Fin (nT + 1)) (p : Fin (nT + 1) × Fin dS) (s : Fin ns) :
    M.snapshotObsBlock l p s = M.precondObsMatrix p (l, s) := by rfl

/-- Reshaped observation matrix `A_R = [A_0^\top \cdots A_{n_T}^\top]^\top ∈
ℝ^{((n_T + 1) N_d) × n_s}`. -/
def reshapedObsMatrix :
    Matrix (Fin (nT + 1) × (Fin (nT + 1) × Fin dS)) (Fin ns) ℝ :=
  fun lp s ↦ M.snapshotObsBlock lp.1 lp.2 s

theorem reshapedObsMatrix_def :
    M.reshapedObsMatrix = fun lp s ↦ M.snapshotObsBlock lp.1 lp.2 s := by rfl

@[simp]
theorem reshapedObsMatrix_apply (lp : Fin (nT + 1) × (Fin (nT + 1) × Fin dS)) (s : Fin ns) :
    M.reshapedObsMatrix lp s = M.precondObsMatrix lp.2 (lp.1, s) := by rfl

theorem reshapedObsMatrix_apply_pair (l : Fin (nT + 1)) (p : Fin (nT + 1) × Fin dS) (s : Fin ns) :
    M.reshapedObsMatrix (l, p) s = M.snapshotObsBlock l p s := by rfl

/-- Block selection identity: applying `I_{n_T + 1} ⊗ S` to `A` selects `A_\ell S` on each
snapshot block `\ell`, matching the corresponding block row of `A_R S`
(`5subset.tex` lines 31–37). -/
theorem precondObsMatrix_mul_spatioTemporal_block {k : ℕ} (S : SensorSelection ns k)
    (p : Fin (nT + 1) × Fin dS) (l : Fin (nT + 1)) (j : Fin k) :
    (M.precondObsMatrix * S.spatioTemporalMatrix nT) p (l, j) =
      (M.snapshotObsBlock l * S.toMatrix) p j ∧
    (M.snapshotObsBlock l * S.toMatrix) p j =
      (M.reshapedObsMatrix * S.toMatrix) (l, p) j := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, SensorSelection.spatioTemporalMatrix_def,
      Matrix.kronecker_apply, Matrix.one_apply, snapshotObsBlock_apply]
    rw [Finset.sum_eq_single l]
    · simp
    · intro t _ ht
      simp [ht]
    · intro hnot
      exact absurd (Finset.mem_univ l) hnot
  · simp only [Matrix.mul_apply, reshapedObsMatrix_apply_pair]

/-- Gram identity `A_R^\top A_R = ∑_{\ell=0}^{n_T} A_\ell^\top A_\ell`. -/
theorem reshapedObsMatrix_transpose_mul_self :
    M.reshapedObsMatrixᵀ * M.reshapedObsMatrix =
      ∑ l : Fin (nT + 1), (M.snapshotObsBlock l)ᵀ * M.snapshotObsBlock l := by
  ext s₁ s₂
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, reshapedObsMatrix_apply_pair]

/-- Row-flattened reshaped observation matrix `A_R ∈ ℝ^{((n_T + 1)^2 d_S) × n_s}` for SVD and
pivoted-QR factorizations. -/
def reshapedObsMatrixFin : Matrix (Fin ((nT + 1) * ((nT + 1) * dS))) (Fin ns) ℝ :=
  M.reshapedObsMatrix.submatrix
    ((Equiv.prodCongr (Equiv.refl (Fin (nT + 1))) finProdFinEquiv).trans finProdFinEquiv).symm id

theorem reshapedObsMatrixFin_def :
    M.reshapedObsMatrixFin =
      M.reshapedObsMatrix.submatrix
        ((Equiv.prodCongr (Equiv.refl (Fin (nT + 1))) finProdFinEquiv).trans
          finProdFinEquiv).symm id := by
  rfl

@[simp]
theorem reshapedObsMatrixFin_apply (i : Fin ((nT + 1) * ((nT + 1) * dS))) (s : Fin ns) :
    M.reshapedObsMatrixFin i s =
      M.reshapedObsMatrix
        (((Equiv.prodCongr (Equiv.refl (Fin (nT + 1))) finProdFinEquiv).trans
          finProdFinEquiv).symm i) s := by
  rfl

/-- Flattened preconditioned observation matrix `A ∈ ℝ^{((n_T + 1) d_S) × ((n_T + 1) n_s)}`
indexed over `Fin` for thin SVD factorizations. -/
def precondObsMatrixFin : Matrix (Fin ((nT + 1) * dS)) (Fin ((nT + 1) * ns)) ℝ :=
  M.precondObsMatrix.submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem precondObsMatrixFin_def :
    M.precondObsMatrixFin =
      M.precondObsMatrix.submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  rfl

@[simp]
theorem precondObsMatrixFin_apply (i : Fin ((nT + 1) * dS)) (j : Fin ((nT + 1) * ns)) :
    M.precondObsMatrixFin i j =
      M.precondObsMatrix (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := by
  rfl

end LinearGaussianAssimilation

/-! ### General Singular-Value and Log-Det Subset Selection Bounds -/

section SubspaceBounds

private lemma submatrix_mul_submatrix {α α' β β' γ γ' : Type*}
    [Fintype β] [Fintype β'] (A : Matrix α' β' ℝ) (B : Matrix β' γ' ℝ)
    (e : α ≃ α') (f : β ≃ β') (g : γ ≃ γ') :
    A.submatrix e f * B.submatrix f g = (A * B).submatrix e g := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp f (fun b ↦ A (e i) b * B b (g k))

private lemma submatrix_transpose_equiv {α α' β β' : Type*}
    (A : Matrix α' β' ℝ) (e : α ≃ α') (f : β ≃ β') :
    (A.submatrix e f)ᵀ = Aᵀ.submatrix f e := rfl

private lemma singularValue_submatrix_equiv {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [DecidableEq β] [DecidableEq β']
    (A : Matrix α' β' ℝ) (e : α ≃ α') (f : β ≃ β') (k : ℕ) :
    (A.submatrix e f).singularValue k = A.singularValue k := by
  classical
  let Le : EuclideanSpace ℝ α' ≃ₗᵢ[ℝ] EuclideanSpace ℝ α :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
  let Lf : EuclideanSpace ℝ β ≃ₗᵢ[ℝ] EuclideanSpace ℝ β' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f
  have hlin :
      (A.submatrix e f).toEuclideanLin =
        (Le : EuclideanSpace ℝ α' →ₗ[ℝ] EuclideanSpace ℝ α) ∘ₗ
          (A.toEuclideanLin ∘ₗ (Lf : EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ β')) := by
    ext x i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      Function.comp_apply, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      Equiv.symm_symm, WithLp.ofLp_toLp, Le, Lf]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (Equiv.sum_comp f (fun b ↦ A (e i) b * x.ofLp (f.symm b)))
    simp
  rw [Matrix.singularValue_def, Matrix.singularValue_def, hlin,
    LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

private lemma spectralNorm_submatrix_equiv {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [DecidableEq β] [DecidableEq β']
    (A : Matrix α' β' ℝ) (e : α ≃ α') (f : β ≃ β') :
    Matrix.spectralNorm (A.submatrix e f) = Matrix.spectralNorm A := by
  rw [← Matrix.singularValue_zero_eq_spectralNorm, ← Matrix.singularValue_zero_eq_spectralNorm,
    singularValue_submatrix_equiv]

private lemma isUnit_submatrix_iff {α α' : Type*} [Fintype α] [Fintype α']
    [DecidableEq α] [DecidableEq α'] (A : Matrix α' α' ℝ) (e : α ≃ α') :
    IsUnit (A.submatrix e e) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  change IsUnit (Matrix.reindex e.symm e.symm A).det ↔ IsUnit A.det
  rw [Matrix.det_reindex_self]

private lemma det_one_add_diagonal {K : ℕ} (d : Fin K → ℝ) :
    (1 + Matrix.diagonal d).det = ∏ j : Fin K, (1 + d j) := by
  have h : (1 : Matrix (Fin K) (Fin K) ℝ) + Matrix.diagonal d =
      Matrix.diagonal (fun j ↦ 1 + d j) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h, Matrix.det_diagonal]

private lemma one_le_spectralNorm_inv_of_isOrthonormalCols {n K : ℕ} (hK : 0 < K)
    {V Q : Matrix (Fin n) (Fin K) ℝ} (hV : V.IsOrthonormalCols) (hQ : Q.IsOrthonormalCols)
    (hunit : IsUnit (Vᵀ * Q)) :
    1 ≤ Matrix.spectralNorm (Vᵀ * Q)⁻¹ := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let M : Matrix (Fin K) (Fin K) ℝ := Vᵀ * Q
  have h1_le : (1 : ℝ) ≤ Matrix.spectralNorm (1 : Matrix (Fin K) (Fin K) ℝ) := by
    let e₀ : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single ⟨0, hK⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hmul : (1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin e₀ = e₀ := by
      ext i; simp [Matrix.toEuclideanLin]
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin K) (Fin K) ℝ) e₀
    rw [hmul, he₀, mul_one] at hle
    exact hle
  have hM_le : Matrix.spectralNorm M ≤ 1 := by
    calc Matrix.spectralNorm M
        ≤ Matrix.spectralNorm Vᵀ * Matrix.spectralNorm Q := Matrix.spectralNorm_mul_le _ _
      _ = Matrix.spectralNorm V * Matrix.spectralNorm Q := by rw [Matrix.spectralNorm_transpose]
      _ ≤ 1 * 1 := mul_le_mul hV.spectralNorm_le_one hQ.spectralNorm_le_one
          (Matrix.spectralNorm_nonneg Q) zero_le_one
      _ = 1 := one_mul 1
  have hinv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hunit)
  calc (1 : ℝ) ≤ Matrix.spectralNorm (1 : Matrix (Fin K) (Fin K) ℝ) := h1_le
    _ = Matrix.spectralNorm (M * M⁻¹) := by rw [hinv]
    _ ≤ Matrix.spectralNorm M * Matrix.spectralNorm M⁻¹ := Matrix.spectralNorm_mul_le _ _
    _ ≤ 1 * Matrix.spectralNorm M⁻¹ :=
        mul_le_mul_of_nonneg_right hM_le (Matrix.spectralNorm_nonneg M⁻¹)
    _ = Matrix.spectralNorm M⁻¹ := one_mul _

private lemma posSemidef_submatrix_V_mul_diagonal_le_transpose_mul_self {m n K : ℕ}
    {B : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n (min m n)}
    (hD : D.IsOrderedThinSVD B) (hK : K ≤ min m n) :
    let V_K := D.V.submatrix id (Fin.castLE hK)
    V_K * Matrix.diagonal (fun j : Fin K ↦ D.s (Fin.castLE hK j) ^ 2) * V_Kᵀ ≤ Bᵀ * B := by
  intro V_K
  rcases hD.1 with ⟨hU, hV, hs, hB⟩
  have hU1 : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hBtB : Bᵀ * B = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
    calc Bᵀ * B = (D.U * Matrix.diagonal D.s * D.Vᵀ)ᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ) := by
          rw [hB, Matrix.CompactSVD.eval_def]
      _ = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hU1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [sq]
          · simp [hij]
  let w_tail : Fin (min m n) → ℝ := fun i ↦ if K ≤ (i : ℕ) then D.s i ^ 2 else 0
  have hdiff :
      Bᵀ * B - V_K * Matrix.diagonal (fun j : Fin K ↦ D.s (Fin.castLE hK j) ^ 2) * V_Kᵀ =
        D.V * Matrix.diagonal w_tail * D.Vᵀ := by
    rw [hBtB]
    have hdiag_quad :
        ∀ {r : ℕ} (W : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) (a b : Fin n),
          (W * Matrix.diagonal d * Wᵀ) a b = ∑ i : Fin r, W a i * d i * W b i := by
      intro r W d a b
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ext a b
    rw [Matrix.sub_apply, hdiag_quad, hdiag_quad, hdiag_quad]
    simp only [Matrix.submatrix_apply, id_eq, V_K]
    have hsplit :
        (∑ i : Fin (min m n), D.V a i * D.s i ^ 2 * D.V b i) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ (i : ℕ) < K),
            D.V a i * D.s i ^ 2 * D.V b i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ ¬ (i : ℕ) < K),
            D.V a i * D.s i ^ 2 * D.V b i) := by
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hhead :
        (∑ j : Fin K, D.V a (Fin.castLE hK j) * D.s (Fin.castLE hK j) ^ 2 *
          D.V b (Fin.castLE hK j)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ (i : ℕ) < K),
            D.V a i * D.s i ^ 2 * D.V b i := by
      refine Finset.sum_bij (fun j _ ↦ Fin.castLE hK j) ?_ ?_ ?_ ?_
      · intro j _
        simp [Finset.mem_filter]
      · intro j₁ _ j₂ _ hj
        exact Fin.castLE_injective hK hj
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; rfl
    have htail :
        (∑ i : Fin (min m n), D.V a i * w_tail i * D.V b i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ ¬ (i : ℕ) < K),
            D.V a i * D.s i ^ 2 * D.V b i := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (min m n)))
        (fun i : Fin (min m n) ↦ ¬ (i : ℕ) < K)]
      have hzero :
          (∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ ¬¬ (i : ℕ) < K),
            D.V a i * w_tail i * D.V b i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        simp [w_tail, not_le.mpr hi]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      simp [w_tail, hi]
    have hsum_eq :
        (∑ x : Fin (min m n), (D.V a x * D.s x ^ 2) * D.V b x) -
          ∑ x : Fin K, (D.V a (Fin.castLE hK x) * D.s (Fin.castLE hK x) ^ 2) *
            D.V b (Fin.castLE hK x) =
          ∑ x : Fin (min m n), (D.V a x * w_tail x) * D.V b x := by
      simp_rw [mul_assoc] at hsplit hhead htail ⊢
      linarith [hsplit, hhead, htail]
    exact hsum_eq
  rw [Matrix.le_iff, hdiff]
  have hw_nonneg : ∀ i, 0 ≤ w_tail i := fun i ↦ by
    by_cases hi : K ≤ (i : ℕ)
    · simp [w_tail, hi, sq_nonneg]
    · simp [w_tail, hi]
  have hpsd_diag : (Matrix.diagonal w_tail).PosSemidef := Matrix.PosSemidef.diagonal hw_nonneg
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hpsd_diag.mul_mul_conjTranspose_same D.V

private lemma smul_one_le_mul_transpose_of_isUnit {K : ℕ} (hK : 0 < K)
    {M : Matrix (Fin K) (Fin K) ℝ} (hunit : IsUnit M) :
    let ζ := Matrix.spectralNorm M⁻¹
    (ζ ^ 2)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ) ≤ M * Mᵀ := by
  intro ζ
  have hζ_pos : 0 < ζ := by
    by_contra hle
    have hζ0 : ζ = 0 := le_antisymm (not_lt.mp hle) (Matrix.spectralNorm_nonneg M⁻¹)
    have hinv0 : M⁻¹ = 0 := (Matrix.spectralNorm_eq_zero_iff M⁻¹).mp hζ0
    have h1 : (1 : Matrix (Fin K) (Fin K) ℝ) = 0 := by
      calc (1 : Matrix (Fin K) (Fin K) ℝ) = M * M⁻¹ :=
            (Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hunit)).symm
        _ = 0 := by rw [hinv0, Matrix.mul_zero]
    have hentry := congr_fun (congr_fun h1 ⟨0, hK⟩) ⟨0, hK⟩
    norm_num at hentry
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · have h1 : (M * Mᵀ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    have h2 : ((ζ ^ 2)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ)).IsHermitian :=
      Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)
    exact h1.sub h2
  · let x : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 v
    have hnorm_sq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, x, sq]
    have hM_norm_sq : ‖Mᵀ.toEuclideanLin x‖ ^ 2 = v ⬝ᵥ ((M * Mᵀ) *ᵥ v) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, x]
      calc ∑ i : Fin K, ‖(Mᵀ *ᵥ v) i‖ ^ 2
          = (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) := by
            simp [dotProduct, sq]
        _ = v ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ v)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        _ = v ⬝ᵥ ((M * Mᵀ) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec]
    have hinv_mul : (M⁻¹)ᵀ * Mᵀ = 1 := by
      rw [← Matrix.transpose_mul,
        Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hunit),
        Matrix.transpose_one]
    have hx_le : ‖x‖ ≤ ζ * ‖Mᵀ.toEuclideanLin x‖ := by
      have hx_eq : x = (M⁻¹)ᵀ.toEuclideanLin (Mᵀ.toEuclideanLin x) := by
        have hcomp : (M⁻¹)ᵀ.toEuclideanLin ∘ₗ Mᵀ.toEuclideanLin = LinearMap.id := by
          ext u i
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hinv_mul]
        simpa [LinearMap.comp_apply] using (LinearMap.congr_fun hcomp x).symm
      calc ‖x‖ = ‖(M⁻¹)ᵀ.toEuclideanLin (Mᵀ.toEuclideanLin x)‖ := by conv_lhs => rw [hx_eq]
        _ ≤ Matrix.spectralNorm (M⁻¹)ᵀ * ‖Mᵀ.toEuclideanLin x‖ :=
            Matrix.norm_toEuclideanLin_le_spectralNorm _ _
        _ = ζ * ‖Mᵀ.toEuclideanLin x‖ := by rw [Matrix.spectralNorm_transpose]
    have hsq_le : (ζ ^ 2)⁻¹ * ‖x‖ ^ 2 ≤ ‖Mᵀ.toEuclideanLin x‖ ^ 2 := by
      have hdiv : ζ⁻¹ * ‖x‖ ≤ ‖Mᵀ.toEuclideanLin x‖ := by
        rw [inv_mul_le_iff₀ hζ_pos]
        exact hx_le
      have hsq := mul_self_le_mul_self (by positivity) hdiv
      calc (ζ ^ 2)⁻¹ * ‖x‖ ^ 2 = (ζ⁻¹ * ‖x‖) * (ζ⁻¹ * ‖x‖) := by ring
        _ ≤ ‖Mᵀ.toEuclideanLin x‖ * ‖Mᵀ.toEuclideanLin x‖ := hsq
        _ = ‖Mᵀ.toEuclideanLin x‖ ^ 2 := (sq _).symm
    have hquad :
        star v ⬝ᵥ ((M * Mᵀ - (ζ ^ 2)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ)) *ᵥ v) =
          ‖Mᵀ.toEuclideanLin x‖ ^ 2 - (ζ ^ 2)⁻¹ * ‖x‖ ^ 2 := by
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hM_norm_sq, hnorm_sq]
    rw [hquad, sub_nonneg]
    exact hsq_le

/-- General SVD upper bound on `\log\det(I + (B Q)^\top (B Q))` for any orthonormal-column matrix
`Q ∈ ℝ^{n × K}` (`5subset.tex`, proof of `\label{eqn:eigbound}` and `\label{eqn:eigbound2}`). -/
theorem log_det_one_add_svd_upper {m n K : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD B)
    (hK : K ≤ min m n) {Q : Matrix (Fin n) (Fin K) ℝ} (hQ : Qᵀ * Q = 1) :
    Real.log (1 + (B * Q)ᵀ * (B * Q)).det ≤
      Real.log (1 + Matrix.diagonal (fun j : Fin K ↦ D.s (Fin.castLE hK j) ^ 2)).det := by
  have hKm : K ≤ m := hK.trans (min_le_left m n)
  obtain ⟨E, hE⟩ := Matrix.exists_orderedThinSVD (B * Q)
  let E' : Matrix.CompactSVD m K K := E.castRank (min_eq_right hKm)
  have hE' : E'.IsCompactSVD (B * Q) := hE.1.castRank (min_eq_right hKm)
  rcases hE' with ⟨hEU, hEV, hEs, hBQ_eq⟩
  have hEU1 : E'.Uᵀ * E'.U = 1 := Matrix.isOrthonormalCols_iff.mp hEU
  have hEV1 : E'.Vᵀ * E'.V = 1 := Matrix.isOrthonormalCols_iff.mp hEV
  have hEV1' : E'.V * E'.Vᵀ = 1 := mul_eq_one_comm.mp hEV1
  have hBQ_gram : (B * Q)ᵀ * (B * Q) = E'.V * Matrix.diagonal (fun j ↦ E'.s j ^ 2) * E'.Vᵀ := by
    calc (B * Q)ᵀ * (B * Q)
        = (E'.U * Matrix.diagonal E'.s * E'.Vᵀ)ᵀ * (E'.U * Matrix.diagonal E'.s * E'.Vᵀ) := by
          rw [hBQ_eq, Matrix.CompactSVD.eval_def]
      _ = E'.V * Matrix.diagonal E'.s * (E'.Uᵀ * E'.U) * Matrix.diagonal E'.s * E'.Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = E'.V * (Matrix.diagonal E'.s * Matrix.diagonal E'.s) * E'.Vᵀ := by
          rw [hEU1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = E'.V * Matrix.diagonal (fun j ↦ E'.s j ^ 2) * E'.Vᵀ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [sq]
          · simp [hij]
  have hdet_BQ : (1 + (B * Q)ᵀ * (B * Q)).det = ∏ j : Fin K, (1 + E'.s j ^ 2) := by
    have hconj : 1 + (B * Q)ᵀ * (B * Q) =
        E'.V * (1 + Matrix.diagonal (fun j ↦ E'.s j ^ 2)) * E'.Vᵀ := by
      rw [hBQ_gram, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hEV1']
    have hdetV : E'.V.det * E'.Vᵀ.det = 1 := by
      rw [← Matrix.det_mul, hEV1', Matrix.det_one]
    calc (1 + (B * Q)ᵀ * (B * Q)).det
        = (E'.V * (1 + Matrix.diagonal (fun j ↦ E'.s j ^ 2)) * E'.Vᵀ).det := by rw [hconj]
      _ = (E'.V.det * E'.Vᵀ.det) * (1 + Matrix.diagonal (fun j ↦ E'.s j ^ 2)).det := by
          simp only [Matrix.det_mul]; ring
      _ = (1 + Matrix.diagonal (fun j ↦ E'.s j ^ 2)).det := by rw [hdetV, one_mul]
      _ = ∏ j : Fin K, (1 + E'.s j ^ 2) := det_one_add_diagonal _
  have hQ_norm : ∀ y : EuclideanSpace ℝ (Fin n), ‖Qᵀ.toEuclideanLin y‖ ≤ 1 * ‖y‖ := by
    intro y
    refine (Matrix.norm_toEuclideanLin_le_spectralNorm Qᵀ y).trans ?_
    rw [Matrix.spectralNorm_transpose, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg y)
      ((Matrix.isOrthonormalCols_iff.mpr hQ).spectralNorm_le_one)
  have hsv_le : ∀ j : Fin K, E'.s j ≤ D.s (Fin.castLE hK j) := by
    intro j
    have h1 : E'.s j = (B * Q).singularValue j := by
      dsimp only [E', Matrix.CompactSVD.castRank_s, Function.comp_apply]
      rw [hE.singularValues_eq, Matrix.singularValue_def]
      rfl
    have h2 : (B * Q).singularValue j ≤ B.singularValue j := by
      rw [← Matrix.singularValue_transpose (B * Q), Matrix.transpose_mul,
        ← Matrix.singularValue_transpose B, Matrix.singularValue_def, Matrix.singularValue_def]
      have hcomp : (Qᵀ * Bᵀ).toEuclideanLin = Qᵀ.toEuclideanLin ∘ₗ Bᵀ.toEuclideanLin := by
        ext u i
        simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hcomp]
      simpa only [one_mul] using
        LinearMap.singularValues_comp_le Qᵀ.toEuclideanLin Bᵀ.toEuclideanLin hQ_norm j
    have h3 : B.singularValue j = D.s (Fin.castLE hK j) := by
      rw [Matrix.singularValue_def, hD.singularValues_eq (Fin.castLE hK j)]
      rfl
    rw [h1, ← h3]
    exact h2
  have hprod_le :
      ∏ j : Fin K, (1 + E'.s j ^ 2) ≤
        ∏ j : Fin K, (1 + D.s (Fin.castLE hK j) ^ 2) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    gcongr
    · exact hEs j
    · exact hsv_le j
  have hpos_det : 0 < (1 + (B * Q)ᵀ * (B * Q)).det := by
    rw [hdet_BQ]
    exact Finset.prod_pos fun j _ ↦ by positivity
  rw [hdet_BQ, det_one_add_diagonal]
  exact Real.log_le_log (by rw [← hdet_BQ]; exact hpos_det) hprod_le

/-- General SVD lower bound on `\log\det(I + (B Q)^\top (B Q))` when `V_K^\top Q` is nonsingular
(`5subset.tex`, proof of `\label{eqn:eigbound}` and `\label{eqn:eigbound2}`). -/
theorem log_det_one_add_svd_lower {m n K : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD B)
    (hK : K ≤ min m n) (hK_pos : 0 < K) {Q : Matrix (Fin n) (Fin K) ℝ} (hQ : Qᵀ * Q = 1)
    (hunit : IsUnit ((D.V.submatrix id (Fin.castLE hK))ᵀ * Q)) :
    let ζ := Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hK))ᵀ * Q)⁻¹
    0 < ζ ∧
      Real.log
          (1 + Matrix.diagonal (fun j : Fin K ↦ (D.s (Fin.castLE hK j) / ζ) ^ 2)).det ≤
        Real.log (1 + (B * Q)ᵀ * (B * Q)).det := by
  intro ζ
  let V_K : Matrix (Fin n) (Fin K) ℝ := D.V.submatrix id (Fin.castLE hK)
  have hV_K : V_K.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    have hV1 : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.2.1
    have hij := congr_fun (congr_fun hV1 (Fin.castLE hK i)) (Fin.castLE hK j)
    simpa [V_K, Matrix.mul_apply, Matrix.one_apply] using hij
  have hζ_ge_one : 1 ≤ ζ :=
    one_le_spectralNorm_inv_of_isOrthonormalCols hK_pos hV_K (Matrix.isOrthonormalCols_iff.mpr hQ)
      hunit
  have hζ_pos : 0 < ζ := lt_of_lt_of_le zero_lt_one hζ_ge_one
  refine ⟨hζ_pos, ?_⟩
  let Sig_K : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.diagonal (fun j : Fin K ↦ D.s (Fin.castLE hK j))
  have hSig_sq :
      Sig_K * Sig_K = Matrix.diagonal (fun j : Fin K ↦ D.s (Fin.castLE hK j) ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Sig_K, sq]
    · simp [Sig_K, hij]
  have hBtB_ge : V_K * (Sig_K * Sig_K) * V_Kᵀ ≤ Bᵀ * B := by
    rw [hSig_sq]
    exact posSemidef_submatrix_V_mul_diagonal_le_transpose_mul_self hD hK
  have hQ_conj_le :
      (V_Kᵀ * Q)ᵀ * (Sig_K * Sig_K) * (V_Kᵀ * Q) ≤ (B * Q)ᵀ * (B * Q) := by
    have hdiff :
        (B * Q)ᵀ * (B * Q) - (V_Kᵀ * Q)ᵀ * (Sig_K * Sig_K) * (V_Kᵀ * Q) =
          Qᵀ * (Bᵀ * B - V_K * (Sig_K * Sig_K) * V_Kᵀ) * Q := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    rw [Matrix.le_iff, hdiff]
    have h := (Matrix.le_iff.mp hBtB_ge).conjTranspose_mul_mul_same Q
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hpsd_mid : ((V_Kᵀ * Q)ᵀ * (Sig_K * Sig_K) * (V_Kᵀ * Q)).PosSemidef := by
    have hSig_psd : (Sig_K * Sig_K).PosSemidef := by
      rw [hSig_sq]
      exact Matrix.PosSemidef.diagonal fun _ ↦ sq_nonneg _
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSig_psd.conjTranspose_mul_mul_same (V_Kᵀ * Q)
  have hstep1 :
      Real.log (1 + (V_Kᵀ * Q)ᵀ * (Sig_K * Sig_K) * (V_Kᵀ * Q)).det ≤
        Real.log (1 + (B * Q)ᵀ * (B * Q)).det :=
    hpsd_mid.log_det_one_add_le_log_det_one_add hQ_conj_le
  have hcomm :
      (1 + (V_Kᵀ * Q)ᵀ * (Sig_K * Sig_K) * (V_Kᵀ * Q)).det =
        (1 + Sig_K * ((V_Kᵀ * Q) * (V_Kᵀ * Q)ᵀ) * Sig_K).det := by
    have heq1 :
        (V_Kᵀ * Q)ᵀ * (Sig_K * Sig_K) * (V_Kᵀ * Q) =
          (Sig_K * (V_Kᵀ * Q))ᵀ * (Sig_K * (V_Kᵀ * Q)) := by
      simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Sig_K, Matrix.mul_assoc]
    have heq2 :
        (Sig_K * (V_Kᵀ * Q)) * (Sig_K * (V_Kᵀ * Q))ᵀ =
          Sig_K * ((V_Kᵀ * Q) * (V_Kᵀ * Q)ᵀ) * Sig_K := by
      simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Sig_K, Matrix.mul_assoc]
    rw [heq1, Matrix.det_one_add_mul_comm, heq2]
  have hGram_ge :
      (ζ ^ 2)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ) ≤ (V_Kᵀ * Q) * (V_Kᵀ * Q)ᵀ :=
    smul_one_le_mul_transpose_of_isUnit hK_pos hunit
  have hSig_le :
      Matrix.diagonal (fun j : Fin K ↦ (D.s (Fin.castLE hK j) / ζ) ^ 2) ≤
        Sig_K * ((V_Kᵀ * Q) * (V_Kᵀ * Q)ᵀ) * Sig_K := by
    have hdiag_eq :
        Matrix.diagonal (fun j : Fin K ↦ (D.s (Fin.castLE hK j) / ζ) ^ 2) =
          Sig_K * ((ζ ^ 2)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ)) * Sig_K := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Sig_K, div_eq_mul_inv]
        ring
      · simp [Sig_K, hij]
    have hdiff :
        Sig_K * ((V_Kᵀ * Q) * (V_Kᵀ * Q)ᵀ) * Sig_K -
          Sig_K * ((ζ ^ 2)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ)) * Sig_K =
          Sig_K * ((V_Kᵀ * Q) * (V_Kᵀ * Q)ᵀ - (ζ ^ 2)⁻¹ • 1) * Sig_K := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiag_eq, Matrix.le_iff, hdiff]
    have h := (Matrix.le_iff.mp hGram_ge).conjTranspose_mul_mul_same Sig_K
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Sig_K,
      Matrix.diagonal_transpose] using h
  have hpsd_diag :
      (Matrix.diagonal (fun j : Fin K ↦ (D.s (Fin.castLE hK j) / ζ) ^ 2)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ ↦ sq_nonneg _
  have hstep2 := hpsd_diag.log_det_one_add_le_log_det_one_add hSig_le
  rw [← hcomm] at hstep2
  exact hstep2.trans hstep1

/-- Combined two-sided SVD log-det bounds for orthonormal-column subspace selection
(`5subset.tex`, `\label{eqn:eigbound}` and `\label{eqn:eigbound2}`). -/
theorem log_det_one_add_svd_bounds {m n K : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD B)
    (hK : K ≤ min m n) (hK_pos : 0 < K) {Q : Matrix (Fin n) (Fin K) ℝ} (hQ : Qᵀ * Q = 1)
    (hunit : IsUnit ((D.V.submatrix id (Fin.castLE hK))ᵀ * Q)) :
    let ζ := Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hK))ᵀ * Q)⁻¹
    0 < ζ ∧
      Real.log
          (1 + Matrix.diagonal (fun j : Fin K ↦ (D.s (Fin.castLE hK j) / ζ) ^ 2)).det ≤
        Real.log (1 + (B * Q)ᵀ * (B * Q)).det ∧
      Real.log (1 + (B * Q)ᵀ * (B * Q)).det ≤
        Real.log (1 + Matrix.diagonal (fun j : Fin K ↦ D.s (Fin.castLE hK j) ^ 2)).det := by
  intro ζ
  obtain ⟨hζ_pos, hlo⟩ := log_det_one_add_svd_lower hD hK hK_pos hQ hunit
  exact ⟨hζ_pos, hlo, log_det_one_add_svd_upper hD hK hQ⟩

/-- Variant of `log_det_one_add_svd_bounds` with any upper bound `q ≥ ‖(V_K^\top Q)⁻¹‖_2`. -/
theorem log_det_one_add_svd_bounds_of_le {m n K : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD B)
    (hK : K ≤ min m n) (hK_pos : 0 < K) {Q : Matrix (Fin n) (Fin K) ℝ} (hQ : Qᵀ * Q = 1)
    (hunit : IsUnit ((D.V.submatrix id (Fin.castLE hK))ᵀ * Q)) {q : ℝ}
    (hq : Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hK))ᵀ * Q)⁻¹ ≤ q) :
    0 < q ∧
      Real.log
          (1 + Matrix.diagonal (fun j : Fin K ↦ (D.s (Fin.castLE hK j) / q) ^ 2)).det ≤
        Real.log (1 + (B * Q)ᵀ * (B * Q)).det ∧
      Real.log (1 + (B * Q)ᵀ * (B * Q)).det ≤
        Real.log (1 + Matrix.diagonal (fun j : Fin K ↦ D.s (Fin.castLE hK j) ^ 2)).det := by
  obtain ⟨hζ_pos, hlo, hhi⟩ := log_det_one_add_svd_bounds hD hK hK_pos hQ hunit
  have hq_pos : 0 < q := lt_of_lt_of_le hζ_pos hq
  have hdiag_le :
      Matrix.diagonal (fun j : Fin K ↦ (D.s (Fin.castLE hK j) / q) ^ 2) ≤
        Matrix.diagonal
          (fun j : Fin K ↦
            (D.s (Fin.castLE hK j) /
              Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hK))ᵀ * Q)⁻¹) ^ 2) := by
    rw [Matrix.le_iff]
    have hdiff :
        Matrix.diagonal
            (fun j : Fin K ↦
              (D.s (Fin.castLE hK j) /
                Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hK))ᵀ * Q)⁻¹) ^ 2) -
          Matrix.diagonal (fun j : Fin K ↦ (D.s (Fin.castLE hK j) / q) ^ 2) =
          Matrix.diagonal
            (fun j : Fin K ↦
              (D.s (Fin.castLE hK j) /
                Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hK))ᵀ * Q)⁻¹) ^ 2 -
              (D.s (Fin.castLE hK j) / q) ^ 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiff]
    refine Matrix.PosSemidef.diagonal fun j ↦ sub_nonneg.mpr ?_
    have hs_nonneg : 0 ≤ D.s (Fin.castLE hK j) := hD.1.2.2.1 _
    have hdiv :
        D.s (Fin.castLE hK j) / q ≤
          D.s (Fin.castLE hK j) /
            Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hK))ᵀ * Q)⁻¹ :=
      div_le_div_of_nonneg_left hs_nonneg hζ_pos hq
    exact pow_le_pow_left₀ (div_nonneg hs_nonneg hq_pos.le) hdiv 2
  have hpsd :
      (Matrix.diagonal (fun j : Fin K ↦ (D.s (Fin.castLE hK j) / q) ^ 2)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ ↦ sq_nonneg _
  exact ⟨hq_pos, (hpsd.log_det_one_add_le_log_det_one_add hdiag_le).trans hlo, hhi⟩

/-! ### Golub–Klema–Stewart (GKS) Sensor Selection and Algorithm 1 -/

/-- Column permutation obtained from column-pivoted QR on `V_k^\top` where `V_k` consists of the
first `k` columns of `D.V` (`5subset.tex`, Step 2 of GKS and Step 3 of Algorithm 1). -/
def gksPerm {m ns k : ℕ} (D : Matrix.CompactSVD m ns (min m ns)) (hk : k ≤ min m ns) :
    Equiv.Perm (Fin ns) :=
  (Matrix.exists_colPivoted_qr (D.V.submatrix id (Fin.castLE hk))ᵀ).choose

theorem gksPerm_def {m ns k : ℕ} (D : Matrix.CompactSVD m ns (min m ns)) (hk : k ≤ min m ns) :
    gksPerm D hk = (Matrix.exists_colPivoted_qr (D.V.submatrix id (Fin.castLE hk))ᵀ).choose := by
  rfl

theorem exists_colPivotedQR_gksPerm {m ns k : ℕ} (D : Matrix.CompactSVD m ns (min m ns))
    (hk : k ≤ min m ns) :
    ∃ (Q : Matrix (Fin k) (Fin k) ℝ) (R : Matrix (Fin k) (Fin ns) ℝ),
      (D.V.submatrix id (Fin.castLE hk))ᵀ.IsColPivotedQR (gksPerm D hk) Q R :=
  (Matrix.exists_colPivoted_qr (D.V.submatrix id (Fin.castLE hk))ᵀ).choose_spec

/-- Golub–Klema–Stewart (GKS) sensor placement `S ∈ ℝ^{n_s × k}` constructed from the top `k`
right singular vectors `D.V` via column-pivoted QR on `V_k^\top`
(`5subset.tex`). -/
def gksSelect {m ns k : ℕ} (D : Matrix.CompactSVD m ns (min m ns)) (hk : k ≤ min m ns) :
    SensorSelection ns k :=
  ⟨Matrix.pivotedRowEmbed (hk.trans (min_le_right m ns)) (gksPerm D hk)⟩

theorem gksSelect_def {m ns k : ℕ} (D : Matrix.CompactSVD m ns (min m ns)) (hk : k ≤ min m ns) :
    gksSelect D hk =
      ⟨Matrix.pivotedRowEmbed (hk.trans (min_le_right m ns)) (gksPerm D hk)⟩ := by
  rfl

theorem gksSelect_toMatrix_eq_colSelectMatrix {m ns k : ℕ}
    (D : Matrix.CompactSVD m ns (min m ns)) (hk : k ≤ min m ns) :
    (gksSelect D hk).toMatrix = Matrix.colSelectMatrix (Fin ns) (gksSelect D hk).idx := by
  ext i j
  simp [SensorSelection.toMatrix_apply, Matrix.colSelectMatrix_apply]

/-- Unconditional nonsingularity of `V_k^\top S` for GKS sensor selection whenever `D.V` has
orthonormal columns and `k ≤ min m n_s`. -/
theorem isUnit_submatrix_V_transpose_mul_gksSelect_of_isOrthonormalCols {m ns k : ℕ}
    {D : Matrix.CompactSVD m ns (min m ns)} (hV : D.V.IsOrthonormalCols) (hk : k ≤ min m ns) :
    IsUnit ((D.V.submatrix id (Fin.castLE hk))ᵀ * (gksSelect D hk).toMatrix) := by
  let V_k : Matrix (Fin ns) (Fin k) ℝ := D.V.submatrix id (Fin.castLE hk)
  have hV_k : V_k.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    have hV1 : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hV
    have hij := congr_fun (congr_fun hV1 (Fin.castLE hk i)) (Fin.castLE hk j)
    simpa [V_k, Matrix.mul_apply, Matrix.one_apply] using hij
  have hunit_gram : IsUnit (V_kᴴ * V_k) := by
    have hgram : V_kᴴ * V_k = 1 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isOrthonormalCols_iff.mp hV_k
    rw [hgram]
    exact isUnit_one
  have hrank : V_k.rank = k := by
    simpa using (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card V_k).mp hunit_gram
  obtain ⟨Q, R, hqr⟩ := exists_colPivotedQR_gksPerm D hk
  have hk_ns : k ≤ ns := hk.trans (min_le_right m ns)
  have hgram_pos :=
    hqr.gramDetRowSubmatrix_pivotedRowEmbed_pos_of_rank_eq le_rfl hk_ns hrank
  rw [Matrix.gramDetRowSubmatrix_eq_sq_det] at hgram_pos
  have hrow_eq :
      V_k.rowSubmatrix (gksSelect D hk).idx = (V_kᵀ * (gksSelect D hk).toMatrix)ᵀ := by
    rw [gksSelect_toMatrix_eq_colSelectMatrix, Matrix.mul_colSelectMatrix_transpose,
      Matrix.transpose_transpose]
  have hdet_sq_pos : 0 < (V_kᵀ * (gksSelect D hk).toMatrix).det ^ 2 := by
    rw [← Matrix.det_transpose, ← hrow_eq]
    exact hgram_pos
  have hdet_ne : (V_kᵀ * (gksSelect D hk).toMatrix).det ≠ 0 := by
    intro h0
    rw [h0] at hdet_sq_pos
    norm_num at hdet_sq_pos
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)

/-- Unconditional nonsingularity of `V_k^\top S` for GKS sensor selection from any ordered thin
SVD of an `m × n_s` matrix (`k ≤ min m n_s`). -/
theorem isUnit_submatrix_V_transpose_mul_gksSelect {m ns k : ℕ}
    {B : Matrix (Fin m) (Fin ns) ℝ} {D : Matrix.CompactSVD m ns (min m ns)}
    (hD : D.IsOrderedThinSVD B) (hk : k ≤ min m ns) :
    IsUnit ((D.V.submatrix id (Fin.castLE hk))ᵀ * (gksSelect D hk).toMatrix) :=
  isUnit_submatrix_V_transpose_mul_gksSelect_of_isOrthonormalCols hD.1.2.1 hk

/-- **GKS single-matrix bound (`5subset.tex`, `\label{eqn:eigbound}` with repaired transpose
`B S S^\top B^\top`)**: for any `B ∈ ℝ^{m × n_s}`, ordered thin SVD `D`, and `0 < k ≤ min m n_s`,
the GKS selection `S = gksSelect D hk` satisfies
`\log\det(I + \Sigma_k^2 / q^2) ≤ \log\det(I + B S S^\top B^\top) ≤ \log\det(I + \Sigma_k^2)`
for every `q ≥ ‖(V_k^\top S)⁻¹‖_2` (and in particular for `q = ‖(V_k^\top S)⁻¹‖_2 > 0`). -/
theorem gksSelect_eigbound {m ns k : ℕ} {B : Matrix (Fin m) (Fin ns) ℝ}
    {D : Matrix.CompactSVD m ns (min m ns)} (hD : D.IsOrderedThinSVD B)
    (hk : k ≤ min m ns) (hk_pos : 0 < k) :
    let S := gksSelect D hk
    let ζ := Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hk))ᵀ * S.toMatrix)⁻¹
    0 < ζ ∧
      Real.log
          (1 + Matrix.diagonal (fun j : Fin k ↦ (D.s (Fin.castLE hk j) / ζ) ^ 2)).det ≤
        Real.log (1 + B * S.toMatrix * S.toMatrixᵀ * Bᵀ).det ∧
      Real.log (1 + B * S.toMatrix * S.toMatrixᵀ * Bᵀ).det ≤
        Real.log (1 + Matrix.diagonal (fun j : Fin k ↦ D.s (Fin.castLE hk j) ^ 2)).det := by
  intro S ζ
  have hunit := isUnit_submatrix_V_transpose_mul_gksSelect hD hk
  have hQ : S.toMatrixᵀ * S.toMatrix = 1 := S.transpose_mul_self
  have hdet :
      (1 + B * S.toMatrix * S.toMatrixᵀ * Bᵀ).det =
        (1 + (B * S.toMatrix)ᵀ * (B * S.toMatrix)).det := by
    have h1 : B * S.toMatrix * S.toMatrixᵀ * Bᵀ = (B * S.toMatrix) * (B * S.toMatrix)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.det_one_add_mul_comm]
  rw [hdet]
  exact log_det_one_add_svd_bounds hD hk hk_pos hQ hunit

theorem gksSelect_eigbound_of_le {m ns k : ℕ} {B : Matrix (Fin m) (Fin ns) ℝ}
    {D : Matrix.CompactSVD m ns (min m ns)} (hD : D.IsOrderedThinSVD B)
    (hk : k ≤ min m ns) (hk_pos : 0 < k) {q : ℝ}
    (hq :
      Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hk))ᵀ * (gksSelect D hk).toMatrix)⁻¹ ≤ q) :
    let S := gksSelect D hk
    0 < q ∧
      Real.log
          (1 + Matrix.diagonal (fun j : Fin k ↦ (D.s (Fin.castLE hk j) / q) ^ 2)).det ≤
        Real.log (1 + B * S.toMatrix * S.toMatrixᵀ * Bᵀ).det ∧
      Real.log (1 + B * S.toMatrix * S.toMatrixᵀ * Bᵀ).det ≤
        Real.log (1 + Matrix.diagonal (fun j : Fin k ↦ D.s (Fin.castLE hk j) ^ 2)).det := by
  intro S
  have hunit := isUnit_submatrix_V_transpose_mul_gksSelect hD hk
  have hQ : S.toMatrixᵀ * S.toMatrix = 1 := S.transpose_mul_self
  have hdet :
      (1 + B * S.toMatrix * S.toMatrixᵀ * Bᵀ).det =
        (1 + (B * S.toMatrix)ᵀ * (B * S.toMatrix)).det := by
    have h1 : B * S.toMatrix * S.toMatrixᵀ * Bᵀ = (B * S.toMatrix) * (B * S.toMatrix)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.det_one_add_mul_comm]
  rw [hdet]
  exact log_det_one_add_svd_bounds_of_le hD hk hk_pos hQ hunit hq

end SubspaceBounds

namespace LinearGaussianAssimilation

variable {nT dS ns : ℕ} (M : LinearGaussianAssimilation nT dS ns)

/-- Single-snapshot GKS bound (`\label{eqn:eigbound}`, `5subset.tex` lines 10–20 with repaired
transpose `A_\ell S S^\top A_\ell^\top`) applied to snapshot block `A_\ell`. -/
theorem gksSnapshotObsBlock_eigbound (l : Fin (nT + 1)) {k : ℕ}
    {D : Matrix.CompactSVD ((nT + 1) * dS) ns (min ((nT + 1) * dS) ns)}
    (hD : D.IsOrderedThinSVD ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id))
    (hk : k ≤ min ((nT + 1) * dS) ns) (hk_pos : 0 < k) :
    let S := gksSelect D hk
    let ζ := Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hk))ᵀ * S.toMatrix)⁻¹
    0 < ζ ∧
      Real.log
          (1 + Matrix.diagonal (fun j : Fin k ↦ (D.s (Fin.castLE hk j) / ζ) ^ 2)).det ≤
        Real.log
          (1 + M.snapshotObsBlock l * S.toMatrix * S.toMatrixᵀ * (M.snapshotObsBlock l)ᵀ).det ∧
      Real.log
          (1 + M.snapshotObsBlock l * S.toMatrix * S.toMatrixᵀ * (M.snapshotObsBlock l)ᵀ).det ≤
        Real.log (1 + Matrix.diagonal (fun j : Fin k ↦ D.s (Fin.castLE hk j) ^ 2)).det := by
  intro S ζ
  have hbase := gksSelect_eigbound hD hk hk_pos
  have hdet :
      (1 + (M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix * S.toMatrixᵀ *
          ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id)ᵀ).det =
        (1 + M.snapshotObsBlock l * S.toMatrix * S.toMatrixᵀ * (M.snapshotObsBlock l)ᵀ).det := by
    have hL :
        (1 + (M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix * S.toMatrixᵀ *
            ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id)ᵀ).det =
          (1 + ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix)ᵀ *
            ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix)).det := by
      have hassoc :
          (M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix * S.toMatrixᵀ *
              ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id)ᵀ =
            ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix) *
              ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hassoc, Matrix.det_one_add_mul_comm]
    have hR :
        (1 + M.snapshotObsBlock l * S.toMatrix * S.toMatrixᵀ * (M.snapshotObsBlock l)ᵀ).det =
          (1 + (M.snapshotObsBlock l * S.toMatrix)ᵀ * (M.snapshotObsBlock l * S.toMatrix)).det := by
      have hassoc :
          M.snapshotObsBlock l * S.toMatrix * S.toMatrixᵀ * (M.snapshotObsBlock l)ᵀ =
            (M.snapshotObsBlock l * S.toMatrix) * (M.snapshotObsBlock l * S.toMatrix)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hassoc, Matrix.det_one_add_mul_comm]
    have hmid :
        ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id)ᵀ *
            ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id) =
          (M.snapshotObsBlock l)ᵀ * M.snapshotObsBlock l := by
      ext s₁ s₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact Equiv.sum_comp finProdFinEquiv.symm
        (fun p ↦ M.snapshotObsBlock l p s₁ * M.snapshotObsBlock l p s₂)
    have hprod :
        ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix)ᵀ *
            ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix) =
          (M.snapshotObsBlock l * S.toMatrix)ᵀ * (M.snapshotObsBlock l * S.toMatrix) := by
      calc ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix)ᵀ *
              ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix)
          = S.toMatrixᵀ *
              (((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id)ᵀ *
                (M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id) * S.toMatrix := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = S.toMatrixᵀ * ((M.snapshotObsBlock l)ᵀ * M.snapshotObsBlock l) * S.toMatrix := by
            rw [hmid]
        _ = (M.snapshotObsBlock l * S.toMatrix)ᵀ * (M.snapshotObsBlock l * S.toMatrix) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hL, hR, hprod]
  have hbase' :
      0 < ζ ∧
        Real.log
            (1 + Matrix.diagonal (fun j : Fin k ↦ (D.s (Fin.castLE hk j) / ζ) ^ 2)).det ≤
          Real.log
            (1 + (M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix *
              S.toMatrixᵀ *
              ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id)ᵀ).det ∧
          Real.log
            (1 + (M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id * S.toMatrix *
              S.toMatrixᵀ *
              ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id)ᵀ).det ≤
            Real.log (1 + Matrix.diagonal (fun j : Fin k ↦ D.s (Fin.castLE hk j) ^ 2)).det :=
    hbase
  rw [hdet] at hbase'
  exact hbase'

/-- Monotone relaxation of `gksSnapshotObsBlock_eigbound` for any upper bound
`‖(V_k^\top S)⁻¹‖_2 ≤ q` (`\label{eqn:eigbound}`, `5subset.tex` lines 15–19). -/
theorem gksSnapshotObsBlock_eigbound_of_le (l : Fin (nT + 1)) {k : ℕ}
    {D : Matrix.CompactSVD ((nT + 1) * dS) ns (min ((nT + 1) * dS) ns)}
    (hD : D.IsOrderedThinSVD ((M.snapshotObsBlock l).submatrix finProdFinEquiv.symm id))
    (hk : k ≤ min ((nT + 1) * dS) ns) (hk_pos : 0 < k) {q : ℝ}
    (hq :
      Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hk))ᵀ * (gksSelect D hk).toMatrix)⁻¹ ≤ q) :
    let S := gksSelect D hk
    0 < q ∧
      Real.log
          (1 + Matrix.diagonal (fun j : Fin k ↦ (D.s (Fin.castLE hk j) / q) ^ 2)).det ≤
        Real.log
          (1 + M.snapshotObsBlock l * S.toMatrix * S.toMatrixᵀ * (M.snapshotObsBlock l)ᵀ).det ∧
      Real.log
          (1 + M.snapshotObsBlock l * S.toMatrix * S.toMatrixᵀ * (M.snapshotObsBlock l)ᵀ).det ≤
        Real.log (1 + Matrix.diagonal (fun j : Fin k ↦ D.s (Fin.castLE hk j) ^ 2)).det := by
  intro S
  obtain ⟨hζ_pos, hlo, hhi⟩ := M.gksSnapshotObsBlock_eigbound l hD hk hk_pos
  have hq_pos : 0 < q := lt_of_lt_of_le hζ_pos hq
  have hdiag_le :
      Matrix.diagonal (fun j : Fin k ↦ (D.s (Fin.castLE hk j) / q) ^ 2) ≤
        Matrix.diagonal
          (fun j : Fin k ↦
            (D.s (Fin.castLE hk j) /
              Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hk))ᵀ * S.toMatrix)⁻¹) ^ 2) := by
    rw [Matrix.le_iff]
    have hdiff :
        Matrix.diagonal
            (fun j : Fin k ↦
              (D.s (Fin.castLE hk j) /
                Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hk))ᵀ * S.toMatrix)⁻¹) ^ 2) -
          Matrix.diagonal (fun j : Fin k ↦ (D.s (Fin.castLE hk j) / q) ^ 2) =
          Matrix.diagonal
            (fun j : Fin k ↦
              (D.s (Fin.castLE hk j) /
                Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hk))ᵀ * S.toMatrix)⁻¹) ^ 2 -
              (D.s (Fin.castLE hk j) / q) ^ 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiff]
    refine Matrix.PosSemidef.diagonal fun j ↦ sub_nonneg.mpr ?_
    have hs_nonneg : 0 ≤ D.s (Fin.castLE hk j) := hD.1.2.2.1 _
    have hdiv :
        D.s (Fin.castLE hk j) / q ≤
          D.s (Fin.castLE hk j) /
            Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hk))ᵀ * S.toMatrix)⁻¹ :=
      div_le_div_of_nonneg_left hs_nonneg hζ_pos hq
    exact pow_le_pow_left₀ (div_nonneg hs_nonneg hq_pos.le) hdiv 2
  have hpsd :
      (Matrix.diagonal (fun j : Fin k ↦ (D.s (Fin.castLE hk j) / q) ^ 2)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ ↦ sq_nonneg _
  exact ⟨hq_pos, (hpsd.log_det_one_add_le_log_det_one_add hdiag_le).trans hlo, hhi⟩

/-- **Algorithm 1 (`\label{alg:GKS_sensorPlacement}`, `5subset.tex` lines 55–73)**: GKS sensor
placement applied to the reshaped observation matrix `A_R`. -/
def alg1GksSensorPlacement {k : ℕ}
    (hk : k ≤ min ((nT + 1) * ((nT + 1) * dS)) ns) : SensorSelection ns k :=
  gksSelect (Matrix.canonicalThinSVD M.reshapedObsMatrixFin) hk

theorem alg1GksSensorPlacement_def {k : ℕ}
    (hk : k ≤ min ((nT + 1) * ((nT + 1) * dS)) ns) :
    M.alg1GksSensorPlacement hk =
      gksSelect (Matrix.canonicalThinSVD M.reshapedObsMatrixFin) hk := by
  rfl

theorem isUnit_alg1GksSensorPlacement {k : ℕ}
    (hk : k ≤ min ((nT + 1) * ((nT + 1) * dS)) ns) :
    IsUnit
      (((Matrix.canonicalThinSVD M.reshapedObsMatrixFin).V.submatrix id (Fin.castLE hk))ᵀ *
        (M.alg1GksSensorPlacement hk).toMatrix) :=
  isUnit_submatrix_V_transpose_mul_gksSelect
    (Matrix.isOrderedThinSVD_canonicalThinSVD M.reshapedObsMatrixFin) hk

/-- Reshaped-matrix GKS log-det bound for Algorithm 1. -/
theorem alg1GksSensorPlacement_reshaped_eigbound {k : ℕ}
    (hk : k ≤ min ((nT + 1) * ((nT + 1) * dS)) ns) (hk_pos : 0 < k) :
    let D := Matrix.canonicalThinSVD M.reshapedObsMatrixFin
    let S := M.alg1GksSensorPlacement hk
    let ζ := Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hk))ᵀ * S.toMatrix)⁻¹
    0 < ζ ∧
      Real.log
          (1 + Matrix.diagonal (fun j : Fin k ↦ (D.s (Fin.castLE hk j) / ζ) ^ 2)).det ≤
        Real.log
          (1 + M.reshapedObsMatrix * S.toMatrix * S.toMatrixᵀ * M.reshapedObsMatrixᵀ).det ∧
      Real.log
          (1 + M.reshapedObsMatrix * S.toMatrix * S.toMatrixᵀ * M.reshapedObsMatrixᵀ).det ≤
        Real.log (1 + Matrix.diagonal (fun j : Fin k ↦ D.s (Fin.castLE hk j) ^ 2)).det := by
  intro D S ζ
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD M.reshapedObsMatrixFin
  have hbase := gksSelect_eigbound (D := D) hD hk hk_pos
  have hdet :
      (1 + M.reshapedObsMatrixFin * S.toMatrix * S.toMatrixᵀ * M.reshapedObsMatrixFinᵀ).det =
        (1 + M.reshapedObsMatrix * S.toMatrix * S.toMatrixᵀ * M.reshapedObsMatrixᵀ).det := by
    let e : Fin (nT + 1) × (Fin (nT + 1) × Fin dS) ≃ Fin ((nT + 1) * ((nT + 1) * dS)) :=
      (Equiv.prodCongr (Equiv.refl (Fin (nT + 1))) finProdFinEquiv).trans finProdFinEquiv
    have hmid : M.reshapedObsMatrixFinᵀ * M.reshapedObsMatrixFin =
        M.reshapedObsMatrixᵀ * M.reshapedObsMatrix := by
      ext s₁ s₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, reshapedObsMatrixFin_apply]
      exact Equiv.sum_comp e.symm (fun lp ↦ M.reshapedObsMatrix lp s₁ * M.reshapedObsMatrix lp s₂)
    have hL :
        (1 + M.reshapedObsMatrixFin * S.toMatrix * S.toMatrixᵀ * M.reshapedObsMatrixFinᵀ).det =
          (1 + (M.reshapedObsMatrixFin * S.toMatrix)ᵀ *
            (M.reshapedObsMatrixFin * S.toMatrix)).det := by
      have hassoc :
          M.reshapedObsMatrixFin * S.toMatrix * S.toMatrixᵀ * M.reshapedObsMatrixFinᵀ =
            (M.reshapedObsMatrixFin * S.toMatrix) * (M.reshapedObsMatrixFin * S.toMatrix)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hassoc, Matrix.det_one_add_mul_comm]
    have hR :
        (1 + M.reshapedObsMatrix * S.toMatrix * S.toMatrixᵀ * M.reshapedObsMatrixᵀ).det =
          (1 + (M.reshapedObsMatrix * S.toMatrix)ᵀ * (M.reshapedObsMatrix * S.toMatrix)).det := by
      have hassoc :
          M.reshapedObsMatrix * S.toMatrix * S.toMatrixᵀ * M.reshapedObsMatrixᵀ =
            (M.reshapedObsMatrix * S.toMatrix) * (M.reshapedObsMatrix * S.toMatrix)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hassoc, Matrix.det_one_add_mul_comm]
    have hprod :
        (M.reshapedObsMatrixFin * S.toMatrix)ᵀ * (M.reshapedObsMatrixFin * S.toMatrix) =
          (M.reshapedObsMatrix * S.toMatrix)ᵀ * (M.reshapedObsMatrix * S.toMatrix) := by
      calc (M.reshapedObsMatrixFin * S.toMatrix)ᵀ * (M.reshapedObsMatrixFin * S.toMatrix)
          = S.toMatrixᵀ * (M.reshapedObsMatrixFinᵀ * M.reshapedObsMatrixFin) * S.toMatrix := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = S.toMatrixᵀ * (M.reshapedObsMatrixᵀ * M.reshapedObsMatrix) * S.toMatrix := by
            rw [hmid]
        _ = (M.reshapedObsMatrix * S.toMatrix)ᵀ * (M.reshapedObsMatrix * S.toMatrix) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hL, hR, hprod]
  have hbase' :
      0 < ζ ∧
        Real.log
            (1 + Matrix.diagonal (fun j : Fin k ↦ (D.s (Fin.castLE hk j) / ζ) ^ 2)).det ≤
          Real.log
            (1 + M.reshapedObsMatrixFin * S.toMatrix * S.toMatrixᵀ *
              M.reshapedObsMatrixFinᵀ).det ∧
          Real.log
            (1 + M.reshapedObsMatrixFin * S.toMatrix * S.toMatrixᵀ *
              M.reshapedObsMatrixFinᵀ).det ≤
            Real.log (1 + Matrix.diagonal (fun j : Fin k ↦ D.s (Fin.castLE hk j) ^ 2)).det :=
    hbase
  rw [hdet] at hbase'
  exact hbase'

/-- Existence of a WC4D-Var optimal `k`-sensor selection `S^*_{\mathrm{WC}}` whenever `k ≤ n_s`. -/
theorem exists_wcOptimal_sensorSelection {k : ℕ} (hk : k ≤ ns) :
    ∃ S_wc : SensorSelection ns k,
      ∀ S' : SensorSelection ns k, M.wcCriterionSelected S' ≤ M.wcCriterionSelected S_wc := by
  let S₀ : SensorSelection ns k := ⟨Fin.castLEEmb hk⟩
  have : Nonempty (SensorSelection ns k) := ⟨S₀⟩
  have : Finite (SensorSelection ns k) :=
    Finite.of_injective (fun S : SensorSelection ns k ↦ (S.idx : Fin k → Fin ns))
      (fun _ _ h ↦ SensorSelection.ext (DFunLike.coe_injective h))
  exact Finite.exists_max M.wcCriterionSelected

/-- **Multi-snapshot Proposition (`5subset.tex`, corrected `I ⊗ S`)**:
for `K = (n_T + 1) k ≤ min ((n_T + 1) d_S) ((n_T + 1) n_s)`, `0 < k`, any sensor placement
`S` with `IsUnit (V_K^\top (I ⊗ S))`, `ζ = ‖(V_K^\top (I ⊗ S))⁻¹‖_2`, and any WC-optimal
placement `S^*_{\mathrm{WC}}`, `\log\det(I + \Sigma_K^2 / \zeta^2) ≤ \phi_{\mathrm{EIG}}(S)
≤ \phi_{\mathrm{EIG}}(S^*_{\mathrm{WC}}) ≤ \log\det(I + \Sigma_K^2)`. -/
theorem wcCriterionSelected_svd_bounds {k : ℕ} (hk_pos : 0 < k)
    {D : Matrix.CompactSVD ((nT + 1) * dS) ((nT + 1) * ns)
      (min ((nT + 1) * dS) ((nT + 1) * ns))}
    (hD : D.IsOrderedThinSVD M.precondObsMatrixFin)
    (hK : (nT + 1) * k ≤ min ((nT + 1) * dS) ((nT + 1) * ns))
    (S : SensorSelection ns k)
    (hunit : IsUnit
      ((D.V.submatrix finProdFinEquiv (Fin.castLE hK ∘ finProdFinEquiv))ᵀ *
        S.spatioTemporalMatrix nT))
    {S_wc : SensorSelection ns k}
    (hwc : ∀ S' : SensorSelection ns k, M.wcCriterionSelected S' ≤ M.wcCriterionSelected S_wc) :
    let V_K := D.V.submatrix finProdFinEquiv (Fin.castLE hK ∘ finProdFinEquiv)
    let ζ := Matrix.spectralNorm (V_Kᵀ * S.spatioTemporalMatrix nT)⁻¹
    0 < ζ ∧
      Real.log
          (1 + Matrix.diagonal
            (fun j : Fin ((nT + 1) * k) ↦ (D.s (Fin.castLE hK j) / ζ) ^ 2)).det ≤
        M.wcCriterionSelected S ∧
      M.wcCriterionSelected S ≤ M.wcCriterionSelected S_wc ∧
      M.wcCriterionSelected S_wc ≤
        Real.log
          (1 + Matrix.diagonal
            (fun j : Fin ((nT + 1) * k) ↦ D.s (Fin.castLE hK j) ^ 2)).det := by
  intro V_K ζ
  have hK_pos : 0 < (nT + 1) * k := Nat.mul_pos (Nat.succ_pos nT) hk_pos
  let toFin : ∀ {k' : ℕ}, SensorSelection ns k' →
      Matrix (Fin ((nT + 1) * ns)) (Fin ((nT + 1) * k')) ℝ :=
    fun S' ↦ (S'.spatioTemporalMatrix nT).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  have hQ_ortho : ∀ {k' : ℕ} (S' : SensorSelection ns k'), (toFin S')ᵀ * toFin S' = 1 := by
    intro k' S'
    calc (toFin S')ᵀ * toFin S'
        = (S'.spatioTemporalMatrix nT)ᵀ.submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
            (S'.spatioTemporalMatrix nT).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
          rw [Matrix.transpose_submatrix]
      _ = ((S'.spatioTemporalMatrix nT)ᵀ * S'.spatioTemporalMatrix nT).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm :=
          submatrix_mul_submatrix _ _ _ _ _
      _ = (1 : Matrix (Fin (nT + 1) × Fin k') (Fin (nT + 1) × Fin k') ℝ).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm := by
          rw [S'.spatioTemporalMatrix_transpose_mul_self nT]
      _ = 1 := by
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
  have hwc_eq : ∀ {k' : ℕ} (S' : SensorSelection ns k'),
      M.wcCriterionSelected S' =
        Real.log
          (1 + (M.precondObsMatrixFin * toFin S')ᵀ * (M.precondObsMatrixFin * toFin S')).det := by
    intro k' S'
    rw [M.wcCriterionSelected_def]
    have hmul_sub :
        M.precondObsMatrixFin * toFin S' =
          (M.precondObsMatrix * S'.spatioTemporalMatrix nT).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm := by
      exact submatrix_mul_submatrix _ _ _ _ _
    have hgram_sub :
        (M.precondObsMatrixFin * toFin S')ᵀ * (M.precondObsMatrixFin * toFin S') =
          ((M.precondObsMatrix * S'.spatioTemporalMatrix nT)ᵀ *
            (M.precondObsMatrix * S'.spatioTemporalMatrix nT)).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm := by
      rw [hmul_sub, Matrix.transpose_submatrix]
      exact submatrix_mul_submatrix _ _ _ _ _
    have h1_sub :
        (1 : Matrix (Fin ((nT + 1) * k')) (Fin ((nT + 1) * k')) ℝ) =
          (1 : Matrix (Fin (nT + 1) × Fin k') (Fin (nT + 1) × Fin k') ℝ).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
    have hdet1 :
        (1 + (M.precondObsMatrixFin * toFin S')ᵀ * (M.precondObsMatrixFin * toFin S')).det =
          (1 + (M.precondObsMatrix * S'.spatioTemporalMatrix nT)ᵀ *
            (M.precondObsMatrix * S'.spatioTemporalMatrix nT)).det := by
      rw [hgram_sub, h1_sub]
      change (Matrix.reindex finProdFinEquiv finProdFinEquiv
        (1 + (M.precondObsMatrix * S'.spatioTemporalMatrix nT)ᵀ *
          (M.precondObsMatrix * S'.spatioTemporalMatrix nT))).det = _
      rw [Matrix.det_reindex_self]
    have hdet2 :
        (1 + M.precondObsMatrix * S'.spatioTemporalMatrix nT * (S'.spatioTemporalMatrix nT)ᵀ *
            M.precondObsMatrixᵀ).det =
          (1 + (M.precondObsMatrix * S'.spatioTemporalMatrix nT)ᵀ *
            (M.precondObsMatrix * S'.spatioTemporalMatrix nT)).det := by
      have hassoc :
          M.precondObsMatrix * S'.spatioTemporalMatrix nT * (S'.spatioTemporalMatrix nT)ᵀ *
              M.precondObsMatrixᵀ =
            (M.precondObsMatrix * S'.spatioTemporalMatrix nT) *
              (M.precondObsMatrix * S'.spatioTemporalMatrix nT)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hassoc, Matrix.det_one_add_mul_comm]
    rw [hdet2, ← hdet1]
  have hM_sub :
      (D.V.submatrix id (Fin.castLE hK))ᵀ * toFin S =
        (V_Kᵀ * S.spatioTemporalMatrix nT).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    have hV_eq : D.V.submatrix id (Fin.castLE hK) =
        V_K.submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
      ext i j
      simp only [V_K, Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply, id_eq]
    rw [hV_eq, Matrix.transpose_submatrix]
    exact submatrix_mul_submatrix _ _ _ _ _
  have hunit_fin : IsUnit ((D.V.submatrix id (Fin.castLE hK))ᵀ * toFin S) := by
    rw [hM_sub, isUnit_submatrix_iff]
    exact hunit
  have hζ_eq :
      Matrix.spectralNorm ((D.V.submatrix id (Fin.castLE hK))ᵀ * toFin S)⁻¹ = ζ := by
    have hinv_sub :
        ((D.V.submatrix id (Fin.castLE hK))ᵀ * toFin S)⁻¹ =
          (V_Kᵀ * S.spatioTemporalMatrix nT)⁻¹.submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm := by
      rw [hM_sub]
      apply Matrix.inv_eq_right_inv
      rw [submatrix_mul_submatrix,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
    rw [hinv_sub, spectralNorm_submatrix_equiv]
  obtain ⟨hζ_pos, hlo, _⟩ := log_det_one_add_svd_bounds hD hK hK_pos (hQ_ortho S) hunit_fin
  rw [hζ_eq] at hζ_pos hlo
  have hhi := log_det_one_add_svd_upper hD hK (hQ_ortho S_wc)
  rw [← hwc_eq S] at hlo
  rw [← hwc_eq S_wc] at hhi
  exact ⟨hζ_pos, hlo, hwc S, hhi⟩

/-- Rank characterization `IsUnit (V_K^\top (I ⊗ S)) ↔ (V_K^\top (I ⊗ S)).rank = (n_T + 1) k`
matching the rank hypothesis in `\label{eqn:eigbound2}` (`5subset.tex` line 45). -/
theorem isUnit_submatrix_V_transpose_mul_spatioTemporal_iff_rank {k : ℕ}
    (D : Matrix.CompactSVD ((nT + 1) * dS) ((nT + 1) * ns)
      (min ((nT + 1) * dS) ((nT + 1) * ns)))
    (hK : (nT + 1) * k ≤ min ((nT + 1) * dS) ((nT + 1) * ns))
    (S : SensorSelection ns k) :
    IsUnit
        ((D.V.submatrix finProdFinEquiv (Fin.castLE hK ∘ finProdFinEquiv))ᵀ *
          S.spatioTemporalMatrix nT) ↔
      ((D.V.submatrix finProdFinEquiv (Fin.castLE hK ∘ finProdFinEquiv))ᵀ *
        S.spatioTemporalMatrix nT).rank = (nT + 1) * k := by
  let A :=
    (D.V.submatrix finProdFinEquiv (Fin.castLE hK ∘ finProdFinEquiv))ᵀ * S.spatioTemporalMatrix nT
  change IsUnit A ↔ A.rank = (nT + 1) * k
  constructor
  · intro hunit
    have hunit_conj : IsUnit Aᴴ := (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_conjTranspose]
      simpa using (Matrix.isUnit_iff_isUnit_det A).mp hunit)
    have hmul : IsUnit (Aᴴ * A) := hunit_conj.mul hunit
    have hcard := (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mp hmul
    simpa [Fintype.card_prod, Fintype.card_fin] using hcard
  · intro hrank
    have hcard : A.rank = Fintype.card (Fin (nT + 1) × Fin k) := by
      simpa [Fintype.card_prod, Fintype.card_fin] using hrank
    have hmul := (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mpr hcard
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hmul
    exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_of_mul_isUnit_right hmul)

end LinearGaussianAssimilation

end Papers.arxiv_2502_00150

