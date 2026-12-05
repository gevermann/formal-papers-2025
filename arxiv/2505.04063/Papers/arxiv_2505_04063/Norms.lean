module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiwen Zheng, Yifei Lou, Guoliang Tian,
   Chao Wang, "Tensor robust principal component analysis via the tensor nuclear over Frobenius
   norm", arXiv:2505.04063 (v1), https://arxiv.org/abs/2505.04063, DOI:
   https://doi.org/10.1007/s10915-025-02944-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04063/README.md.
-/

public import Papers.arxiv_2505_04063.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Tensor Norms and Euclidean Bridges (`arXiv:2505.04063v1`)

This module establishes the `toVec` / `ofVec` Frobenius isometries, entrywise `ℓ₁` and `ℓ∞`
inequalities, tensor nuclear and spectral norm properties, and rank–Frobenius bounds on top of
`Matrix.IsOrderedFullTSVD` and `Matrix.schattenNorm`.
-/

public section

namespace Papers.arxiv_2505_04063

open scoped BigOperators InnerProductSpace Matrix
open Matrix

/-! ### Euclidean `toVec` / `ofVec` Bridges and Entrywise Norm Bounds -/

section EuclideanBridges

lemma inner_toVec {n₁ n₂ n₃ : ℕ} (A B : Tensor3 n₁ n₂ n₃) :
    ⟪toVec A, toVec B⟫_ℝ = tFrobInner A B := by
  rw [PiLp.inner_apply, tFrobInner_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [toVec_apply, mul_comm]

lemma inner_ofVec {n₁ n₂ n₃ : ℕ} (u v : Tensor3Vec n₁ n₂ n₃) :
    tFrobInner (ofVec u) (ofVec v) = ⟪u, v⟫_ℝ := by
  simpa only [toVec_ofVec] using (inner_toVec (ofVec u) (ofVec v)).symm

lemma norm_toVec_sq {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    ‖toVec A‖ ^ 2 = tFrobNormSq A := by
  rw [← real_inner_self_eq_norm_sq, inner_toVec, tFrobNormSq_def]

lemma norm_toVec {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    ‖toVec A‖ = tFrobNorm A := by
  rw [tFrobNorm_def, ← norm_toVec_sq, Real.sqrt_sq (norm_nonneg _)]

lemma norm_ofVec {n₁ n₂ n₃ : ℕ} (v : Tensor3Vec n₁ n₂ n₃) :
    tFrobNorm (ofVec v) = ‖v‖ := by
  simpa only [toVec_ofVec] using (norm_toVec (ofVec v)).symm

lemma norm_ofVec_sq {n₁ n₂ n₃ : ℕ} (v : Tensor3Vec n₁ n₂ n₃) :
    tFrobNormSq (ofVec v) = ‖v‖ ^ 2 := by
  simpa only [toVec_ofVec] using (norm_toVec_sq (ofVec v)).symm

lemma tFrobNorm_smul {n₁ n₂ n₃ : ℕ} (c : ℝ) (A : Tensor3 n₁ n₂ n₃) :
    tFrobNorm (c • A) = |c| * tFrobNorm A := by
  rw [← norm_toVec, toVec_smul, norm_smul, Real.norm_eq_abs, norm_toVec]

lemma tFrobNorm_add_le {n₁ n₂ n₃ : ℕ} (A B : Tensor3 n₁ n₂ n₃) :
    tFrobNorm (A + B) ≤ tFrobNorm A + tFrobNorm B := by
  simpa only [← norm_toVec, toVec_add] using norm_add_le (toVec A) (toVec B)

lemma tFrobNorm_neg {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    tFrobNorm (-A) = tFrobNorm A := by
  simpa only [← norm_toVec, toVec_neg] using norm_neg (toVec A)

lemma tFrobNorm_sub_comm {n₁ n₂ n₃ : ℕ} (A B : Tensor3 n₁ n₂ n₃) :
    tFrobNorm (A - B) = tFrobNorm (B - A) := by
  simpa only [← norm_toVec, toVec_sub] using norm_sub_rev (toVec A) (toVec B)

lemma abs_tFrobInner_le_tFrobNorm_mul {n₁ n₂ n₃ : ℕ} (A B : Tensor3 n₁ n₂ n₃) :
    |tFrobInner A B| ≤ tFrobNorm A * tFrobNorm B := by
  simpa only [← inner_toVec, ← norm_toVec] using abs_real_inner_le_norm (toVec A) (toVec B)

lemma abs_apply_le_tFrobNorm {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃)
    (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    |A k i j| ≤ tFrobNorm A := by
  rw [← norm_toVec, ← Real.norm_eq_abs]
  simpa only [toVec_apply] using PiLp.norm_apply_le (toVec A) (k, i, j)

lemma tInfNorm_le_tFrobNorm {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    tInfNorm A ≤ tFrobNorm A :=
  (tInfNorm_le_iff (tFrobNorm_nonneg A)).mpr fun k i j ↦ abs_apply_le_tFrobNorm A k i j

private lemma tInfNorm_smul_le {n₁ n₂ n₃ : ℕ} (c : ℝ) (A : Tensor3 n₁ n₂ n₃) :
    tInfNorm (c • A) ≤ |c| * tInfNorm A := by
  refine (tInfNorm_le_iff (mul_nonneg (abs_nonneg c) (tInfNorm_nonneg A))).mpr fun k i j ↦ ?_
  rw [Real.norm_eq_abs, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using norm_entry_le_tInfNorm A k i j) (abs_nonneg c)

lemma tInfNorm_smul {n₁ n₂ n₃ : ℕ} (c : ℝ) (A : Tensor3 n₁ n₂ n₃) :
    tInfNorm (c • A) = |c| * tInfNorm A := by
  refine le_antisymm (tInfNorm_smul_le c A) ?_
  by_cases hc : c = 0
  · subst hc; simp
  · have h := tInfNorm_smul_le c⁻¹ (c • A)
    rw [inv_smul_smul₀ hc, abs_inv] at h
    calc |c| * tInfNorm A ≤ |c| * (|c|⁻¹ * tInfNorm (c • A)) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg c)
      _ = tInfNorm (c • A) := by
          rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]

lemma tensorL1Norm_eq_sum_abs_toVec {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    tensorL1Norm A = ∑ p : Fin n₃ × Fin n₁ × Fin n₂, |toVec A p| := by
  rw [tensorL1Norm_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [toVec_apply]

lemma tensorL1Norm_nonneg {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) : 0 ≤ tensorL1Norm A := by
  rw [tensorL1Norm_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma tensorL1Norm_zero {n₁ n₂ n₃ : ℕ} : tensorL1Norm (0 : Tensor3 n₁ n₂ n₃) = 0 := by
  simp [tensorL1Norm_def]

lemma tensorL1Norm_neg {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    tensorL1Norm (-A) = tensorL1Norm A := by
  simp [tensorL1Norm_def]

lemma tensorL1Norm_smul {n₁ n₂ n₃ : ℕ} (c : ℝ) (A : Tensor3 n₁ n₂ n₃) :
    tensorL1Norm (c • A) = |c| * tensorL1Norm A := by
  simp [tensorL1Norm_def, abs_mul, Finset.mul_sum]

lemma tensorL1Norm_add_le {n₁ n₂ n₃ : ℕ} (A B : Tensor3 n₁ n₂ n₃) :
    tensorL1Norm (A + B) ≤ tensorL1Norm A + tensorL1Norm B := by
  simp only [tensorL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ abs_add_le (A k i j) (B k i j)

lemma abs_tensorL1Norm_sub_le {n₁ n₂ n₃ : ℕ} (A B : Tensor3 n₁ n₂ n₃) :
    |tensorL1Norm A - tensorL1Norm B| ≤ tensorL1Norm (A - B) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := tensorL1Norm_add_le B (A - B)
    rw [add_sub_cancel] at h; linarith
  · have h := tensorL1Norm_add_le A (B - A)
    rw [add_sub_cancel, show B - A = -(A - B) from by abel, tensorL1Norm_neg] at h
    linarith

lemma tFrobNorm_le_tensorL1Norm {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    tFrobNorm A ≤ tensorL1Norm A := by
  rw [← norm_toVec, tensorL1Norm_eq_sum_abs_toVec]
  have hsq : ‖toVec A‖ ^ 2 ≤ (∑ p : Fin n₃ × Fin n₁ × Fin n₂, |toVec A p|) ^ 2 := by
    rw [norm_toVec_sq, tFrobNormSq_def, tFrobInner_def]
    have hsum : ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, A k i j * A k i j =
        ∑ p : Fin n₃ × Fin n₁ × Fin n₂, |toVec A p| ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [toVec_apply, sq]
    rw [hsum]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun p ↦ |toVec A p|)
      fun _ _ ↦ abs_nonneg _
  have hsum_nn : 0 ≤ ∑ p : Fin n₃ × Fin n₁ × Fin n₂, |toVec A p| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [norm_nonneg (toVec A), hsum_nn]

lemma tensorL1Norm_le_sqrt_mul_tFrobNorm {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    tensorL1Norm A ≤ Real.sqrt ((n₁ : ℝ) * n₂ * n₃) * tFrobNorm A := by
  rw [tensorL1Norm_eq_sum_abs_toVec, ← norm_toVec]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n₃ × Fin n₁ × Fin n₂))
    (fun _ ↦ (1 : ℝ)) (fun p ↦ |toVec A p|)
  have hnormsq : ∑ p : Fin n₃ × Fin n₁ × Fin n₂, |toVec A p| ^ 2 = ‖toVec A‖ ^ 2 := by
    rw [norm_toVec_sq, tFrobNormSq_def, tFrobInner_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [toVec_apply, sq]
  have hcard : (∑ _ : Fin n₃ × Fin n₁ × Fin n₂, (1 : ℝ) ^ 2) = (n₁ : ℝ) * n₂ * n₃ := by
    simp [Fintype.card_prod, Nat.cast_mul]; ring
  rw [hcard, hnormsq, Real.sqrt_sq (norm_nonneg _)] at hcs
  simpa only [one_mul] using hcs

lemma abs_tFrobInner_le_tInfNorm_mul_tensorL1Norm {n₁ n₂ n₃ : ℕ} (A B : Tensor3 n₁ n₂ n₃) :
    |tFrobInner A B| ≤ tInfNorm A * tensorL1Norm B := by
  rw [tFrobInner_def, tensorL1Norm_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using norm_entry_le_tInfNorm A k i j) (abs_nonneg _)

lemma projSupport_add_compl {n₁ n₂ n₃ : ℕ}
    (Ω : Finset (Fin n₃ × Fin n₁ × Fin n₂)) (Z : Tensor3 n₁ n₂ n₃) :
    projSupport Ω Z + projSupport Ωᶜ Z = Z := by
  ext k i j; by_cases h : (k, i, j) ∈ Ω <;> simp [projSupport_apply, h]

lemma tFrobInner_projSupport_compl {n₁ n₂ n₃ : ℕ}
    (Ω : Finset (Fin n₃ × Fin n₁ × Fin n₂)) (A B : Tensor3 n₁ n₂ n₃) :
    tFrobInner (projSupport Ω A) (projSupport Ωᶜ B) = 0 := by
  rw [tFrobInner_def]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦
    Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases h : (k, i, j) ∈ Ω <;> simp [projSupport_apply, h]

lemma tFrobInner_projSupport_left {n₁ n₂ n₃ : ℕ}
    (Ω : Finset (Fin n₃ × Fin n₁ × Fin n₂)) (A B : Tensor3 n₁ n₂ n₃) :
    tFrobInner (projSupport Ω A) B = tFrobInner A (projSupport Ω B) := by
  simp only [tFrobInner_def, projSupport_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

lemma tensorL1Norm_projSupport_add_compl {n₁ n₂ n₃ : ℕ}
    (Ω : Finset (Fin n₃ × Fin n₁ × Fin n₂)) (Z : Tensor3 n₁ n₂ n₃) :
    tensorL1Norm Z = tensorL1Norm (projSupport Ω Z) + tensorL1Norm (projSupport Ωᶜ Z) := by
  simp only [tensorL1Norm_def, projSupport_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (k, i, j) ∈ Ω <;> simp [h]

lemma tensorL1Norm_sub_ge_tensorSign {n₁ n₂ n₃ : ℕ} (A B : Tensor3 n₁ n₂ n₃) :
    tensorL1Norm A - tFrobInner (tensorSign A) B ≤ tensorL1Norm (A - B) := by
  simp only [tensorL1Norm_def, tFrobInner_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [tensorSign_apply, Pi.sub_apply, Matrix.sub_apply]
  split_ifs with h1 h2
  · have := le_abs_self (A k i j - B k i j); rw [abs_of_pos h1]; linarith
  · have := neg_le_abs (A k i j - B k i j); rw [abs_of_neg h2]; linarith
  · have h0 : A k i j = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    simp [h0, abs_nonneg]

end EuclideanBridges

/-! ### Complex Matrix Operator Norm Helpers & Tensor Norms -/

section TensorNorms
open scoped Matrix.Norms.L2Operator

lemma l2_opNorm_le_of_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : EuclideanSpace ℂ (Fin n), ‖A.toEuclideanLin x‖ ≤ r * ‖x‖) : ‖A‖ ≤ r := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hr fun x ↦ h x

lemma norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm A.toEuclideanLin.toContinuousLinearMap x

lemma l2_opNorm_mul_le {m n q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin q) ℂ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine l2_opNorm_le_of_bound (A * B) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x ↦ ?_
  have hmul : (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 A B
  rw [hmul, LinearMap.comp_apply]
  calc ‖A.toEuclideanLin (B.toEuclideanLin x)‖
      ≤ ‖A‖ * ‖B.toEuclideanLin x‖ := norm_toEuclideanLin_le A _
    _ ≤ ‖A‖ * (‖B‖ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B x) (norm_nonneg _)
    _ = (‖A‖ * ‖B‖) * ‖x‖ := by ring

lemma l2_opNorm_le_one_of_conjTranspose_mul_self {m r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℂ} (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  refine l2_opNorm_le_of_bound U zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hinner : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
    have h1 : (1 : Matrix (Fin r) (Fin r) ℂ).toEuclideanLin x = x := by
      ext i
      change (WithLp.toLp 2 ((1 : Matrix (Fin r) (Fin r) ℂ) *ᵥ x.ofLp)) i = x i
      rw [Matrix.one_mulVec]
    calc ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ
        = ⟪x, (Uᴴ * U).toEuclideanLin x⟫_ℂ := by
          rw [Matrix.toLpLin_mul 2 2 2 Uᴴ U, LinearMap.comp_apply,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
          exact (LinearMap.adjoint_inner_right U.toEuclideanLin x (U.toEuclideanLin x)).symm
      _ = ⟪x, x⟫_ℂ := by rw [hU, h1]
  have hre : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg Complex.re hinner
  nlinarith [norm_nonneg (U.toEuclideanLin x), norm_nonneg x]

lemma sum_fin_castLE {M : Type*} [AddCommMonoid M] {n m : ℕ} (hmn : m ≤ n)
    (f : Fin n → M) (hf : ∀ i : Fin n, m ≤ (i : ℕ) → f i = 0) :
    ∑ i : Fin n, f i = ∑ j : Fin m, f (Fin.castLE hmn j) := by
  symm
  calc ∑ j : Fin m, f (Fin.castLE hmn j)
      = ∑ i ∈ Finset.univ.image (Fin.castLE hmn), f i := by
        rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hmn hab]
    _ = ∑ i : Fin n, f i := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        apply hf i
        by_contra hlt
        exact hi (Finset.mem_image.mpr ⟨⟨i, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma singularValues_eq_zero_of_min_le {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) {i : ℕ} (hi : min m n ≤ i) :
    M.toEuclideanLin.singularValues i = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
  refine le_trans (le_min ?_ ?_) hi
  · simpa using Submodule.finrank_le (LinearMap.range M.toEuclideanLin)
  · simpa using LinearMap.finrank_range_le M.toEuclideanLin

lemma tensorNuclearNorm_eq_sum_orderedFullTSVD {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {A : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ n₁ n₃} {S : Tensor3 n₁ n₂ n₃} {V : Tensor3 n₂ n₂ n₃}
    (hSVD : IsOrderedFullTSVD A U S V) :
    tensorNuclearNorm A =
      (n₃ : ℝ)⁻¹ * ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂),
        (tFftReal S ξ (Fin.castLE (Nat.min_le_left n₁ n₂) j)
          (Fin.castLE (Nat.min_le_right n₁ n₂) j)).re := by
  rw [tensorNuclearNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [Matrix.schattenNorm_one, Fintype.card_fin]
  have hsum := sum_fin_castLE (Nat.min_le_right n₁ n₂)
    (fun i : Fin n₂ ↦ (tFftReal A ξ).toEuclideanLin.singularValues i)
    (fun i hi ↦ singularValues_eq_zero_of_min_le _ hi)
  rw [hsum]
  exact Finset.sum_congr rfl fun j _ ↦ (hSVD.fourier_singularValue_eq ξ j).symm

lemma tFrobNormSq_eq_sum_orderedFullTSVD {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {A : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ n₁ n₃} {S : Tensor3 n₁ n₂ n₃} {V : Tensor3 n₂ n₂ n₃}
    (hSVD : IsOrderedFullTSVD A U S V) :
    tFrobNormSq A =
      (n₃ : ℝ)⁻¹ * ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂),
        (tFftReal S ξ (Fin.castLE (Nat.min_le_left n₁ n₂) j)
          (Fin.castLE (Nat.min_le_right n₁ n₂) j)).re ^ 2 := by
  rw [tFrobNormSq_def, tFrobInner_eq_tFftReal]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [← Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, Matrix.schattenNorm_two_sq,
    Fintype.card_fin]
  have hsum := sum_fin_castLE (Nat.min_le_right n₁ n₂)
    (fun i : Fin n₂ ↦ (tFftReal A ξ).toEuclideanLin.singularValues i ^ 2)
    (fun i hi ↦ by simp [singularValues_eq_zero_of_min_le _ hi])
  rw [hsum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Fin.val_castLE, hSVD.fourier_singularValue_eq ξ j]

lemma tensorNuclearNorm_nonneg {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃) :
    0 ≤ tensorNuclearNorm A := by
  rw [tensorNuclearNorm_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Matrix.schattenNorm_nonneg 1 _)

lemma tensorNuclearNorm_zero {n₁ n₂ n₃ : ℕ} [NeZero n₃] :
    tensorNuclearNorm (0 : Tensor3 n₁ n₂ n₃) = 0 := by
  simp [tensorNuclearNorm_def, tFftReal_zero, Matrix.schattenNorm_zero]

lemma tensorNuclearNorm_eq_zero_iff {n₁ n₂ n₃ : ℕ} [NeZero n₃] {A : Tensor3 n₁ n₂ n₃} :
    tensorNuclearNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [tensorNuclearNorm_def, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at h
    have hn : n₃ ≠ 0 := NeZero.ne n₃
    have hsum : ∑ k : Fin n₃, Matrix.schattenNorm 1 (tFftReal A k) = 0 := h.resolve_left hn
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Matrix.schattenNorm_nonneg 1 _)] at hsum
    refine tFftReal_injective (funext fun k ↦ ?_)
    rw [tFftReal_zero]
    exact (Matrix.schattenNorm_eq_zero_iff one_pos).mp (hsum k (Finset.mem_univ k))
  · rintro rfl; exact tensorNuclearNorm_zero

lemma tensorNuclearNorm_smul {n₁ n₂ n₃ : ℕ} [NeZero n₃] (c : ℝ) (A : Tensor3 n₁ n₂ n₃) :
    tensorNuclearNorm (c • A) = |c| * tensorNuclearNorm A := by
  simp only [tensorNuclearNorm_def, tFftReal_smul, Pi.smul_apply,
    Matrix.schattenNorm_smul one_pos, Complex.norm_real, Real.norm_eq_abs, ← Finset.mul_sum]
  ring

lemma tensorNuclearNorm_neg {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃) :
    tensorNuclearNorm (-A) = tensorNuclearNorm A := by
  simpa using tensorNuclearNorm_smul (-1) A

lemma tensorNuclearNorm_add_le {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A B : Tensor3 n₁ n₂ n₃) :
    tensorNuclearNorm (A + B) ≤ tensorNuclearNorm A + tensorNuclearNorm B := by
  simp only [tensorNuclearNorm_def, tFftReal_add, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Matrix.schattenNorm_add_le le_rfl (tFftReal A k) (tFftReal B k)

lemma abs_tensorNuclearNorm_sub_le {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A B : Tensor3 n₁ n₂ n₃) :
    |tensorNuclearNorm A - tensorNuclearNorm B| ≤ tensorNuclearNorm (A - B) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := tensorNuclearNorm_add_le B (A - B)
    rw [add_sub_cancel] at h; linarith
  · have h := tensorNuclearNorm_add_le A (B - A)
    rw [add_sub_cancel, show B - A = -(A - B) from by abel, tensorNuclearNorm_neg] at h
    linarith

lemma tensorNuclearNorm_tTranspose {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃) :
    tensorNuclearNorm (tTranspose A) = tensorNuclearNorm A := by
  simp only [tensorNuclearNorm_def, tFftReal_tTranspose]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ Matrix.schattenNorm_conjTranspose one_pos (tFftReal A k)

lemma tensorNuclearNorm_le_sqrt_tubalRank_mul_tFrobNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Tensor3 n₁ n₂ n₃) :
    tensorNuclearNorm A ≤ Real.sqrt (tubalRank A : ℝ) * tFrobNorm A := by
  obtain ⟨U, S, V, hSVD⟩ := exists_orderedFullTSVD A
  rw [tensorNuclearNorm_eq_sum_orderedFullTSVD hSVD, tFrobNorm_def,
    tFrobNormSq_eq_sum_orderedFullTSVD hSVD]
  let iL := Fin.castLE (Nat.min_le_left n₁ n₂)
  let iR := Fin.castLE (Nat.min_le_right n₁ n₂)
  let σ : Fin n₃ × Fin (min n₁ n₂) → ℝ := fun p ↦ (tFftReal S p.1 (iL p.2) (iR p.2)).re
  let active : Finset (Fin n₃ × Fin (min n₁ n₂)) :=
    Finset.univ.filter fun p ↦ (p.2 : ℕ) < tubalRank A
  have hzero : ∀ p : Fin n₃ × Fin (min n₁ n₂), p ∉ active → σ p = 0 := by
    intro ⟨ξ, j⟩ hp
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
    have hge : (tFftReal A ξ).rank ≤ (j : ℕ) := (rank_tFftReal_le_tubalRank A ξ).trans hp
    have hsv := hSVD.fourier_singularValue_eq ξ j
    have hle : Module.finrank ℂ (tFftReal A ξ).toEuclideanLin.range ≤ (j : ℕ) := by
      rwa [← Matrix.rank_eq_finrank_range_toEuclideanLin]
    rw [← LinearMap.singularValues_eq_zero_iff_le_finrank_range] at hle
    exact hsv.trans hle
  have hsum1 : ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ (ξ, j) = ∑ p ∈ active, σ p := by
    rw [← Fintype.sum_prod_type (fun p : Fin n₃ × Fin (min n₁ n₂) ↦ σ p)]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ hzero p hp).symm
  have hsum2 : ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), σ (ξ, j) ^ 2 = ∑ p ∈ active, σ p ^ 2 := by
    rw [← Fintype.sum_prod_type (fun p : Fin n₃ × Fin (min n₁ n₂) ↦ σ p ^ 2)]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ by simp [hzero p hp]).symm
  rw [hsum1, hsum2]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt active (fun _ ↦ (1 : ℝ)) σ
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcard : active.card ≤ n₃ * tubalRank A := by
    have hsub : active ⊆ Finset.univ ×ˢ
        (Finset.univ.filter fun j : Fin (min n₁ n₂) ↦ (j : ℕ) < tubalRank A) := by
      intro ⟨ξ, j⟩ hp
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [Finset.mem_product, hp]
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt]
    exact Nat.mul_le_mul_left n₃ (min_le_right _ _)
  have hn3pos : (0 : ℝ) < n₃ := Nat.cast_pos.mpr (NeZero.pos n₃)
  have hn3nn : (0 : ℝ) ≤ n₃ := hn3pos.le
  calc (n₃ : ℝ)⁻¹ * ∑ p ∈ active, σ p
      ≤ (n₃ : ℝ)⁻¹ * (Real.sqrt (active.card : ℝ) * Real.sqrt (∑ p ∈ active, σ p ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hn3nn)
    _ ≤ (n₃ : ℝ)⁻¹ * (Real.sqrt ((n₃ : ℝ) * tubalRank A) * Real.sqrt (∑ p ∈ active, σ p ^ 2)) := by
        gcongr; exact_mod_cast hcard
    _ = Real.sqrt (tubalRank A : ℝ) * Real.sqrt ((n₃ : ℝ)⁻¹ * ∑ p ∈ active, σ p ^ 2) := by
        rw [Real.sqrt_mul hn3nn, Real.sqrt_mul (inv_nonneg.mpr hn3nn), Real.sqrt_inv]
        have h1 : (n₃ : ℝ)⁻¹ * Real.sqrt n₃ = (Real.sqrt n₃)⁻¹ := by
          have hs := Real.sqrt_pos.mpr hn3pos
          refine eq_inv_of_mul_eq_one_left ?_
          calc ((n₃ : ℝ)⁻¹ * Real.sqrt n₃) * Real.sqrt n₃
              = (n₃ : ℝ)⁻¹ * (Real.sqrt n₃ * Real.sqrt n₃) := by ring
            _ = (n₃ : ℝ)⁻¹ * n₃ := by rw [Real.mul_self_sqrt hn3nn]
            _ = 1 := inv_mul_cancel₀ hn3pos.ne'
        calc (n₃ : ℝ)⁻¹ * (Real.sqrt n₃ * Real.sqrt (tubalRank A : ℝ) *
              Real.sqrt (∑ p ∈ active, σ p ^ 2))
            = ((n₃ : ℝ)⁻¹ * Real.sqrt n₃) * Real.sqrt (tubalRank A : ℝ) *
              Real.sqrt (∑ p ∈ active, σ p ^ 2) := by ring
          _ = Real.sqrt (tubalRank A : ℝ) *
              ((Real.sqrt n₃)⁻¹ * Real.sqrt (∑ p ∈ active, σ p ^ 2)) := by rw [h1]; ring

lemma tensorNuclearNorm_le_sqrt_min_mul_tFrobNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Tensor3 n₁ n₂ n₃) :
    tensorNuclearNorm A ≤ Real.sqrt (min n₁ n₂ : ℝ) * tFrobNorm A := by
  refine (tensorNuclearNorm_le_sqrt_tubalRank_mul_tFrobNorm A).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (tFrobNorm_nonneg A)
  exact_mod_cast tubalRank_le_min A

lemma tensorSpectralNorm_nonneg {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃) :
    0 ≤ tensorSpectralNorm A := by
  rw [tensorSpectralNorm_def]
  exact Finset.le_sup'_of_le (fun k : Fin n₃ ↦ ‖tFftReal A k‖) (Finset.mem_univ (0 : Fin n₃))
    (norm_nonneg _)

lemma tensorSpectralNorm_zero {n₁ n₂ n₃ : ℕ} [NeZero n₃] :
    tensorSpectralNorm (0 : Tensor3 n₁ n₂ n₃) = 0 := by
  simp [tensorSpectralNorm_def, tFftReal_zero]

lemma norm_tFftReal_le_tensorSpectralNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Tensor3 n₁ n₂ n₃) (ξ : Fin n₃) :
    ‖tFftReal A ξ‖ ≤ tensorSpectralNorm A := by
  rw [tensorSpectralNorm_def]
  exact Finset.le_sup' (fun k : Fin n₃ ↦ ‖tFftReal A k‖) (Finset.mem_univ ξ)

lemma tensorSpectralNorm_le_iff {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {A : Tensor3 n₁ n₂ n₃} {r : ℝ} :
    tensorSpectralNorm A ≤ r ↔ ∀ ξ : Fin n₃, ‖tFftReal A ξ‖ ≤ r := by
  rw [tensorSpectralNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h ξ ↦ h ξ (Finset.mem_univ ξ), fun h ξ _ ↦ h ξ⟩

lemma tensorSpectralNorm_smul {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (c : ℝ) (A : Tensor3 n₁ n₂ n₃) :
    tensorSpectralNorm (c • A) = |c| * tensorSpectralNorm A := by
  refine le_antisymm ?_ ?_
  · rw [tensorSpectralNorm_le_iff]
    intro ξ
    rw [tFftReal_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_tFftReal_le_tensorSpectralNorm A ξ) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [tensorSpectralNorm_zero]
    · rw [← le_div_iff₀' (abs_pos.mpr hc), tensorSpectralNorm_le_iff]
      intro ξ
      rw [le_div_iff₀' (abs_pos.mpr hc)]
      have h := norm_tFftReal_le_tensorSpectralNorm (c • A) ξ
      rwa [tFftReal_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h

lemma tensorSpectralNorm_neg {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃) :
    tensorSpectralNorm (-A) = tensorSpectralNorm A := by
  simpa using tensorSpectralNorm_smul (-1) A

lemma tensorSpectralNorm_add_le {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A B : Tensor3 n₁ n₂ n₃) :
    tensorSpectralNorm (A + B) ≤ tensorSpectralNorm A + tensorSpectralNorm B := by
  rw [tensorSpectralNorm_le_iff]
  intro ξ
  rw [tFftReal_add, Pi.add_apply]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_tFftReal_le_tensorSpectralNorm A ξ) (norm_tFftReal_le_tensorSpectralNorm B ξ))

lemma tensorSpectralNorm_tTranspose {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃) :
    tensorSpectralNorm (tTranspose A) = tensorSpectralNorm A := by
  simp only [tensorSpectralNorm_def, tFftReal_tTranspose, Matrix.l2_opNorm_conjTranspose]

lemma tensorSpectralNorm_tMul_le {n₁ n₂ n₃ n₄ : ℕ} [NeZero n₃]
    (A : Tensor3 n₁ n₂ n₃) (B : Tensor3 n₂ n₄ n₃) :
    tensorSpectralNorm (tMul A B) ≤ tensorSpectralNorm A * tensorSpectralNorm B := by
  rw [tensorSpectralNorm_le_iff]
  intro ξ
  rw [tFftReal_tMul]
  exact (l2_opNorm_mul_le _ _).trans (mul_le_mul (norm_tFftReal_le_tensorSpectralNorm A ξ)
    (norm_tFftReal_le_tensorSpectralNorm B ξ) (norm_nonneg _) (tensorSpectralNorm_nonneg _))

lemma tensorSpectralNorm_tMul_isTOrthonormalCols_le_one {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) :
    tensorSpectralNorm (tMul U (tTranspose V)) ≤ 1 := by
  have hUn : tensorSpectralNorm U ≤ 1 := tensorSpectralNorm_le_iff.mpr fun ξ ↦
    l2_opNorm_le_one_of_conjTranspose_mul_self (isTOrthonormalCols_iff_tFftReal.mp hU ξ)
  have hVn : tensorSpectralNorm (tTranspose V) ≤ 1 := by
    rw [tensorSpectralNorm_tTranspose]
    exact tensorSpectralNorm_le_iff.mpr fun ξ ↦
      l2_opNorm_le_one_of_conjTranspose_mul_self (isTOrthonormalCols_iff_tFftReal.mp hV ξ)
  calc tensorSpectralNorm (tMul U (tTranspose V))
      ≤ tensorSpectralNorm U * tensorSpectralNorm (tTranspose V) :=
        tensorSpectralNorm_tMul_le U (tTranspose V)
    _ ≤ 1 * 1 := mul_le_mul hUn hVn (tensorSpectralNorm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma tInfNorm_le_tensorSpectralNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃) :
    tInfNorm A ≤ tensorSpectralNorm A := by
  refine (tInfNorm_le_iff (tensorSpectralNorm_nonneg A)).mpr fun k i j ↦ ?_
  have hA : A k i j = ((n₃ : ℂ)⁻¹ * ∑ ξ : Fin n₃,
      ZMod.stdAddChar (ZMod.finEquiv n₃ ξ * ZMod.finEquiv n₃ k) * tFftReal A ξ i j).re := by
    conv_lhs => rw [← tIfftReal_tFftReal A]
    rw [tIfftReal_def, tRe_apply, tIfft_entry]
  rw [Real.norm_eq_abs, hA]
  have hn3 : (0 : ℝ) < n₃ := Nat.cast_pos.mpr (NeZero.pos n₃)
  calc |((n₃ : ℂ)⁻¹ * ∑ ξ : Fin n₃,
          ZMod.stdAddChar (ZMod.finEquiv n₃ ξ * ZMod.finEquiv n₃ k) * tFftReal A ξ i j).re|
      ≤ ‖(n₃ : ℂ)⁻¹ * ∑ ξ : Fin n₃,
          ZMod.stdAddChar (ZMod.finEquiv n₃ ξ * ZMod.finEquiv n₃ k) * tFftReal A ξ i j‖ :=
        Complex.abs_re_le_norm _
    _ = (n₃ : ℝ)⁻¹ * ‖∑ ξ : Fin n₃,
          ZMod.stdAddChar (ZMod.finEquiv n₃ ξ * ZMod.finEquiv n₃ k) * tFftReal A ξ i j‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (n₃ : ℝ)⁻¹ * ∑ ξ : Fin n₃,
          ‖ZMod.stdAddChar (ZMod.finEquiv n₃ ξ * ZMod.finEquiv n₃ k) * tFftReal A ξ i j‖ := by
        gcongr; exact norm_sum_le _ _
    _ = (n₃ : ℝ)⁻¹ * ∑ ξ : Fin n₃, ‖tFftReal A ξ i j‖ := by
        congr 1; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
    _ ≤ (n₃ : ℝ)⁻¹ * ∑ _ : Fin n₃, tensorSpectralNorm A := by
        gcongr with ξ
        exact (Matrix.norm_apply_le_l2_opNorm (tFftReal A ξ) i j).trans
          (norm_tFftReal_le_tensorSpectralNorm A ξ)
    _ = tensorSpectralNorm A := by simp [hn3.ne']

lemma tFrobNorm_le_sqrt_min_mul_tensorSpectralNorm {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Tensor3 n₁ n₂ n₃) :
    tFrobNorm A ≤ Real.sqrt (min n₁ n₂ : ℝ) * tensorSpectralNorm A := by
  obtain ⟨U, S, V, hSVD⟩ := exists_orderedFullTSVD A
  rw [tFrobNorm_def, tFrobNormSq_eq_sum_orderedFullTSVD hSVD]
  have hn3 : (0 : ℝ) < n₃ := Nat.cast_pos.mpr (NeZero.pos n₃)
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (tensorSpectralNorm_nonneg _), ?_⟩
  have hsqmin : Real.sqrt (min n₁ n₂ : ℝ) ^ 2 = (min n₁ n₂ : ℝ) := Real.sq_sqrt (by positivity)
  rw [mul_pow, hsqmin]
  have hle : ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂),
      (tFftReal S ξ (Fin.castLE (Nat.min_le_left n₁ n₂) j)
        (Fin.castLE (Nat.min_le_right n₁ n₂) j)).re ^ 2 ≤
      (n₃ : ℝ) * ((min n₁ n₂ : ℝ) * tensorSpectralNorm A ^ 2) := by
    calc ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), _
        ≤ ∑ ξ : Fin n₃, ∑ _j : Fin (min n₁ n₂), tensorSpectralNorm A ^ 2 := by
          refine Finset.sum_le_sum fun ξ _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [hSVD.fourier_singularValue_eq ξ j]
          have hsv_le : (tFftReal A ξ).toEuclideanLin.singularValues j ≤
              tensorSpectralNorm A := by
            have h1 : (tFftReal A ξ).toEuclideanLin.singularValues j ≤ ‖tFftReal A ξ‖ :=
              LinearMap.singularValues_le_of_norm_apply_le (norm_nonneg _)
                (norm_toEuclideanLin_le _) j
            exact h1.trans (norm_tFftReal_le_tensorSpectralNorm A ξ)
          exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _) hsv_le 2
      _ = (n₃ : ℝ) * ((min n₁ n₂ : ℝ) * tensorSpectralNorm A ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc (n₃ : ℝ)⁻¹ * ∑ ξ : Fin n₃, ∑ j : Fin (min n₁ n₂), _
      ≤ (n₃ : ℝ)⁻¹ * ((n₃ : ℝ) * ((min n₁ n₂ : ℝ) * tensorSpectralNorm A ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn3.le)
    _ = (min n₁ n₂ : ℝ) * tensorSpectralNorm A ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hn3.ne', one_mul]

lemma tensorNuclearNorm_unitTensor_le_one {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (i : Fin n₁) (j : Fin n₂) (l : Fin n₃) :
    tensorNuclearNorm (unitTensor i j l) ≤ 1 := by
  have hrk : tubalRank (unitTensor i j l) ≤ 1 := by
    rw [tubalRank_le_iff]
    intro ξ
    have hcols : ∀ j' ≠ j, (tFftReal (unitTensor i j l) ξ).col j' = 0 := by
      intro j' hj'
      ext a
      rw [Matrix.col_apply, tFftReal_def, tFft_entry]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [tComplexOfReal_apply, unitTensor_apply]
      split_ifs with h
      · exact absurd h.2.2 hj'
      · simp
    let v : Fin 1 → Fin n₁ → ℂ := fun _ ↦ (tFftReal (unitTensor i j l) ξ).col j
    have hrange : LinearMap.range (tFftReal (unitTensor i j l) ξ).mulVecLin ≤
        Submodule.span ℂ (Set.range v) := by
      rintro _ ⟨w, rfl⟩
      have hw : (tFftReal (unitTensor i j l) ξ).mulVec w = w j • v 0 := by
        ext a
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, v, Matrix.col_apply]
        rw [Finset.sum_eq_single j]
        · ring
        · intro j' _ hj'
          have := congrFun (hcols j' hj') a
          simp [Matrix.col_apply] at this
          simp [this]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [mulVecLin_apply, hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    calc (tFftReal (unitTensor i j l) ξ).rank
        ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range v)) := Submodule.finrank_mono hrange
      _ ≤ (Set.range v).ncard := finrank_span_le_ncard _ (Set.toFinite _)
      _ ≤ (Set.univ : Set (Fin 1)).ncard := by
          rw [← Set.image_univ]; exact Set.ncard_image_le
      _ = 1 := by simp
  have hfrob : tFrobNorm (unitTensor i j l) = 1 := by
    rw [tFrobNorm_def, tFrobNormSq_def, tFrobInner_def]
    have hsum : ∑ k : Fin n₃, ∑ a : Fin n₁, ∑ b : Fin n₂,
        unitTensor i j l k a b * unitTensor i j l k a b = 1 := by
      rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [unitTensor_apply]
          · intro b _ hb; simp [unitTensor_apply, hb]
          · exact fun hj ↦ absurd (Finset.mem_univ j) hj
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [unitTensor_apply, ha]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
      · intro k _ hk; exact Finset.sum_eq_zero fun a _ ↦
          Finset.sum_eq_zero fun b _ ↦ by simp [unitTensor_apply, hk]
      · exact fun hl ↦ absurd (Finset.mem_univ l) hl
    rw [hsum, Real.sqrt_one]
  calc tensorNuclearNorm (unitTensor i j l)
      ≤ Real.sqrt (tubalRank (unitTensor i j l) : ℝ) * tFrobNorm (unitTensor i j l) :=
        tensorNuclearNorm_le_sqrt_tubalRank_mul_tFrobNorm _
    _ ≤ Real.sqrt 1 * 1 := by rw [hfrob]; gcongr; exact_mod_cast hrk
    _ = 1 := by simp

end TensorNorms

end Papers.arxiv_2505_04063
