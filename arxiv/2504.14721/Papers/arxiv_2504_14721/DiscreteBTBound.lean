module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenghan Mei, Ziqin He, Yidan Mei, Xin Mao,
   Anqi Dong, Ren Wang, Can Chen, "Data-driven model order reduction for T-Product-Based
   dynamical systems", arXiv:2504.14721 (v1), https://arxiv.org/abs/2504.14721. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrete-Time Balanced Truncation $\mathcal{H}_\infty$ Error Bound

This module provides a self-contained formalization of the discrete-time balanced truncation
$\mathcal{H}_\infty$ error bound (Al-Saggaf and Franklin 1987, Proposition 4 of
`arXiv:2504.14721v1`) under standard Lean axioms.

## Main declarations

1. **Complex Schur stability, LTI transfer matrix, and $\ell^2$ operator norm**:
   `IsComplexSchurStable`, `IsComplexSchurStable.isUnit_smul_one_sub`,
   `IsComplexSchurStable.norm_lt_one_of_mulVec_eq`, `isComplexSchurStable_submatrix_equiv`,
   `ltiTransferMatrix`, `ltiTransferMatrix_conj`, `ltiTransferMatrix_submatrix_equiv`,
   `l2OpNorm`, `l2OpNorm_nonneg`, `l2OpNorm_zero`, `l2OpNorm_add_le`, `l2OpNorm_conjTranspose`,
   `l2OpNorm_mul_le`, `l2OpNorm_unitary_mul`, `l2OpNorm_mul_unitary`, `l2OpNorm_diagonal_le`.
2. **Block Schur-complement identity and Lyapunov preservation on the unit circle**:
   `isComplexSchurStable_topLeft_of_lyapunov`, `schurAhat`, `schurBhat`, `schurChat`,
   `isUnit_smul_sub_schurAhat`, `ltiTransferMatrix_sub_topLeft`,
   `posSemidef_schur_lyapunov_ctrl`, `posSemidef_schur_lyapunov_obs`,
   `posSemidef_topLeft_lyapunov_ctrl`, `posSemidef_topLeft_lyapunov_obs`.
3. **Equal-Hankel-singular-value block bound**:
   `one_block_bt_bound`.
4. **Inductive discrete-time balanced truncation $\mathcal{H}_\infty$ error bound**:
   `discrete_bt_error_bound`, `discrete_bt_error_bound_opNorm`.
-/

public section

namespace Papers.arxiv_2504_14721

open scoped BigOperators ComplexOrder Matrix

/-! ### 1. Complex Schur stability, LTI transfer matrix, and $\ell^2$ operator norm -/

/-- A complex square matrix `A` is Schur stable if every element `μ` of its complex spectrum
satisfies `‖μ‖ < 1`. -/
def IsComplexSchurStable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1

/-- Definitional characterization of `IsComplexSchurStable`. -/
theorem isComplexSchurStable_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    IsComplexSchurStable A ↔ ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1 :=
  Iff.rfl

/-- Simplification characterization of `IsComplexSchurStable`. -/
@[simp, grind =]
theorem isComplexSchurStable_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} :
    IsComplexSchurStable A ↔ ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1 :=
  Iff.rfl

/-- For a complex Schur-stable matrix `A`, `z • 1 - A` is invertible whenever `1 ≤ ‖z‖`. -/
theorem IsComplexSchurStable.isUnit_smul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsComplexSchurStable A) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
  by_contra hnu
  have hmem : z ∈ spectrum ℂ A := by
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  exact not_lt_of_ge hz (isComplexSchurStable_iff.mp hA z hmem)

/-- Any eigenvalue of a complex Schur-stable matrix has modulus strictly less than `1`. -/
theorem IsComplexSchurStable.norm_lt_one_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsComplexSchurStable A)
    {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    ‖μ‖ < 1 := by
  refine isComplexSchurStable_iff.mp hA μ ?_
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hunit
  apply hv
  refine Matrix.mulVec_injective_iff_isUnit.mpr hunit ?_
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, heig]

/-- Complex Schur stability is invariant under permutation/equivalence reindexing. -/
theorem isComplexSchurStable_submatrix_equiv {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (A : Matrix ι ι ℂ) :
    IsComplexSchurStable (A.submatrix e e) ↔ IsComplexSchurStable A := by
  have hspec : spectrum ℂ (A.submatrix e e) = spectrum ℂ A :=
    AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e.symm) A
  simp only [isComplexSchurStable_iff, hspec]

/-- The discrete-time LTI transfer matrix `G(z) = C (z I - A)⁻¹ B`. -/
@[expose] noncomputable def ltiTransferMatrix {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix ν ι ℂ) (z : ℂ) : Matrix ν κ ℂ :=
  C * (z • (1 : Matrix ι ι ℂ) - A)⁻¹ * B

/-- Definitional expansion of `ltiTransferMatrix`. -/
theorem ltiTransferMatrix_def {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix ν ι ℂ) (z : ℂ) :
    ltiTransferMatrix A B C z = C * (z • (1 : Matrix ι ι ℂ) - A)⁻¹ * B :=
  rfl

/-- Entrywise evaluation of `ltiTransferMatrix`. -/
@[simp, grind =]
theorem ltiTransferMatrix_apply {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix ν ι ℂ) (z : ℂ) (i : ν) (j : κ) :
    ltiTransferMatrix A B C z i j = (C * (z • (1 : Matrix ι ι ℂ) - A)⁻¹ * B) i j :=
  rfl

/-- Similarity invariance of the LTI transfer matrix under invertible state transformations. -/
theorem ltiTransferMatrix_conj {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix ν ι ℂ)
    {T : Matrix ι ι ℂ} (hT : IsUnit T) (z : ℂ) :
    ltiTransferMatrix (T * A * T⁻¹) (T * B) (C * T⁻¹) z = ltiTransferMatrix A B C z := by
  have hTTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det _).mp hT)
  have hTinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det _).mp hT)
  have hTinv_unit : IsUnit T⁻¹ := ⟨⟨T⁻¹, T, hTinvT, hTTinv⟩, rfl⟩
  have hsub : z • (1 : Matrix ι ι ℂ) - T * A * T⁻¹ = T * (z • 1 - A) * T⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hTTinv]
  have hinv : (T * (z • (1 : Matrix ι ι ℂ) - A) * T⁻¹)⁻¹ =
      T * (z • (1 : Matrix ι ι ℂ) - A)⁻¹ * T⁻¹ := by
    by_cases hM : IsUnit (z • (1 : Matrix ι ι ℂ) - A)
    · have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp hM
      refine Matrix.inv_eq_right_inv ?_
      calc (T * (z • 1 - A) * T⁻¹) * (T * (z • 1 - A)⁻¹ * T⁻¹)
          = T * (z • 1 - A) * (T⁻¹ * T) * (z • 1 - A)⁻¹ * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = T * ((z • 1 - A) * (z • 1 - A)⁻¹) * T⁻¹ := by
            rw [hTinvT, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hMdet, Matrix.mul_one, hTTinv]
    · have hnot : ¬ IsUnit (T * (z • (1 : Matrix ι ι ℂ) - A) * T⁻¹) := by
        intro hu
        apply hM
        have hu1 := hTinv_unit.mul_right_iff.mp hu
        exact hT.mul_left_iff.mp hu1
      have hMdet : ¬ IsUnit (z • (1 : Matrix ι ι ℂ) - A).det :=
        fun hd ↦ hM ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
      have hnotdet : ¬ IsUnit (T * (z • (1 : Matrix ι ι ℂ) - A) * T⁻¹).det :=
        fun hd ↦ hnot ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hMdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hnotdet,
        Matrix.mul_zero, Matrix.zero_mul]
  calc ltiTransferMatrix (T * A * T⁻¹) (T * B) (C * T⁻¹) z
      = (C * T⁻¹) * (T * (z • 1 - A)⁻¹ * T⁻¹) * (T * B) := by
        rw [ltiTransferMatrix_def, hsub, hinv]
    _ = C * (T⁻¹ * T) * (z • 1 - A)⁻¹ * (T⁻¹ * T) * B := by simp only [Matrix.mul_assoc]
    _ = ltiTransferMatrix A B C z := by
        rw [hTinvT, Matrix.mul_one, Matrix.mul_one, ltiTransferMatrix_def]

/-- Reindexing the state space preserves the LTI transfer matrix. -/
theorem ltiTransferMatrix_submatrix_equiv {ι ι' κ ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix ν ι ℂ) (z : ℂ) :
    ltiTransferMatrix (A.submatrix e e) (B.submatrix e id) (C.submatrix id e) z =
      ltiTransferMatrix A B C z := by
  let M : Matrix ι ι ℂ := z • 1 - A
  have hM : z • (1 : Matrix ι' ι' ℂ) - A.submatrix e e = M.submatrix e e := by
    ext i j
    simp [M, Matrix.one_apply, e.injective.eq_iff]
  have hinv : (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
    by_cases hMu : IsUnit M
    · have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp hMu
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hMdet]
      ext i j
      simp [Matrix.one_apply, e.injective.eq_iff]
    · have hnot : ¬ IsUnit (M.submatrix e e) := by
        intro hu
        apply hMu
        have hdet : IsUnit (M.submatrix e e).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
        rw [Matrix.det_submatrix_equiv_self] at hdet
        exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
      have hMudet : ¬ IsUnit M.det := fun hd ↦ hMu ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
      have hnotdet : ¬ IsUnit (M.submatrix e e).det :=
        fun hd ↦ hnot ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hMudet,
        Matrix.nonsing_inv_apply_not_isUnit _ hnotdet]
      ext i j
      simp
  rw [ltiTransferMatrix_def, hM, hinv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, ltiTransferMatrix_def]

/-- The spectral (`ℓ² → ℓ²`) operator norm of a complex matrix, defined as the operator norm of
`A.toEuclideanLin.toContinuousLinearMap`. -/
@[expose] noncomputable def l2OpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖

/-- Definitional expansion of `l2OpNorm`. -/
theorem l2OpNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    l2OpNorm A = ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
  rfl

/-- Simplification characterization of `l2OpNorm`. -/
@[simp, grind =]
theorem l2OpNorm_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    l2OpNorm A = ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
  rfl

/-- Nonnegativity of `l2OpNorm`. -/
theorem l2OpNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ l2OpNorm A :=
  norm_nonneg _

/-- The `ℓ²` operator norm of the zero matrix is `0`. -/
theorem l2OpNorm_zero {m n : ℕ} : l2OpNorm (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  rw [l2OpNorm_def]
  simp

/-- Triangle inequality for `l2OpNorm`. -/
theorem l2OpNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    l2OpNorm (A + B) ≤ l2OpNorm A + l2OpNorm B := by
  rw [l2OpNorm_def, l2OpNorm_def, l2OpNorm_def, map_add, map_add]
  exact norm_add_le _ _

private lemma l2_opNorm_eq_clm_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    @Norm.norm (Matrix (Fin m) (Fin n) ℂ)
      (@SeminormedAddCommGroup.toNorm (Matrix (Fin m) (Fin n) ℂ)
        (@NormedAddCommGroup.toSeminormedAddCommGroup (Matrix (Fin m) (Fin n) ℂ)
          (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := Fin m) (n := Fin n)))) A =
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  rfl

/-- Conjugate transposition preserves `l2OpNorm`. -/
theorem l2OpNorm_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    l2OpNorm Aᴴ = l2OpNorm A := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2OpNorm_def, l2OpNorm_def, ← l2_opNorm_eq_clm_norm, ← l2_opNorm_eq_clm_norm,
    Matrix.l2_opNorm_conjTranspose]

/-- Submultiplicativity of `l2OpNorm`. -/
theorem l2OpNorm_mul_le {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    l2OpNorm (A * B) ≤ l2OpNorm A * l2OpNorm B := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2OpNorm_def, l2OpNorm_def, l2OpNorm_def, ← l2_opNorm_eq_clm_norm, ← l2_opNorm_eq_clm_norm,
    ← l2_opNorm_eq_clm_norm]
  exact Matrix.l2_opNorm_mul A B

/-- Operator-norm bound from a uniform Euclidean vector-multiplication bound. -/
theorem l2OpNorm_le_of_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℂ (Fin n), ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ C * ‖x‖) :
    l2OpNorm A ≤ C := by
  rw [l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h x

/-- Euclidean vector-multiplication bound from `l2OpNorm`. -/
theorem norm_toLp_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ l2OpNorm A * ‖x‖ := by
  rw [l2OpNorm_def]
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    A.toEuclideanLin.toContinuousLinearMap.le_opNorm x

private lemma norm_toLp_unitary_mulVec {k : ℕ} {W : Matrix (Fin k) (Fin k) ℂ}
    (hW : Wᴴ * W = 1) (x : EuclideanSpace ℂ (Fin k)) :
    ‖WithLp.toLp 2 (W *ᵥ x.ofLp)‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.ofReal_inj]
  push_cast
  change (RCLike.ofReal (K := ℂ) ‖WithLp.toLp 2 (W *ᵥ x.ofLp)‖) ^ 2 =
    (RCLike.ofReal (K := ℂ) ‖x‖) ^ 2
  rw [← @inner_self_eq_norm_sq_to_K ℂ, ← @inner_self_eq_norm_sq_to_K ℂ,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm _ (star (WithLp.toLp 2 (W *ᵥ x.ofLp)).ofLp),
    dotProduct_comm x.ofLp (star x.ofLp)]
  change star (W *ᵥ x.ofLp) ⬝ᵥ (W *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hW, Matrix.vecMul_one]

/-- Left multiplication by a unitary matrix preserves `l2OpNorm`. -/
theorem l2OpNorm_unitary_mul {m n : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    (A : Matrix (Fin m) (Fin n) ℂ) :
    l2OpNorm ((U : Matrix (Fin m) (Fin m) ℂ) * A) = l2OpNorm A := by
  have hle : ∀ (W : Matrix.unitaryGroup (Fin m) ℂ) (M : Matrix (Fin m) (Fin n) ℂ),
      l2OpNorm ((W : Matrix (Fin m) (Fin m) ℂ) * M) ≤ l2OpNorm M := by
    intro W M
    have hW : (W : Matrix (Fin m) (Fin m) ℂ)ᴴ * (W : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem W.2
    refine l2OpNorm_le_of_mulVec_le _ (l2OpNorm_nonneg M) fun x ↦ ?_
    rw [← Matrix.mulVec_mulVec]
    exact (norm_toLp_unitary_mulVec hW (WithLp.toLp 2 (M *ᵥ x.ofLp))).le.trans
      (norm_toLp_mulVec_le M x)
  refine le_antisymm (hle U A) ?_
  have hinv : ((U⁻¹ : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *
      (U : Matrix (Fin m) (Fin m) ℂ) * A = A := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul]
  calc l2OpNorm A
      = l2OpNorm (((U⁻¹ : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *
          ((U : Matrix (Fin m) (Fin m) ℂ) * A)) := by
        rw [← Matrix.mul_assoc, hinv]
    _ ≤ l2OpNorm ((U : Matrix (Fin m) (Fin m) ℂ) * A) := hle U⁻¹ _

/-- Right multiplication by a unitary matrix preserves `l2OpNorm`. -/
theorem l2OpNorm_mul_unitary {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (V : Matrix.unitaryGroup (Fin n) ℂ) :
    l2OpNorm (A * (V : Matrix (Fin n) (Fin n) ℂ)) = l2OpNorm A := by
  rw [← l2OpNorm_conjTranspose, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
    ← Unitary.coe_star, l2OpNorm_unitary_mul (star V) Aᴴ, l2OpNorm_conjTranspose]

/-- Operator norm bound for a nonnegative real diagonal matrix. -/
theorem l2OpNorm_diagonal_le {n : ℕ} (d : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd₀ : ∀ i, 0 ≤ d i) (hdC : ∀ i, d i ≤ C) :
    l2OpNorm (Matrix.diagonal fun i ↦ (d i : ℂ)) ≤ C := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2OpNorm_def, ← l2_opNorm_eq_clm_norm, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg hC]
  intro i
  rw [Complex.norm_real, Real.norm_of_nonneg (hd₀ i)]
  exact hdC i

/-! ### 2. Block Schur-complement identity and Lyapunov preservation on the unit circle -/

private lemma star_dotProduct_mulVec_re_eq {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (x : ι → ℂ) :
    ((star x ⬝ᵥ (H *ᵥ x)).re : ℂ) = star x ⬝ᵥ (H *ᵥ x) := by
  have hcomm := hH.star_dotProduct_mulVec_comm x x
  rw [Complex.star_def, Complex.conj_eq_iff_im] at hcomm
  exact Complex.ext rfl hcomm.symm

/-- If a `2 × 2` block matrix `A` is complex Schur stable and satisfies the discrete Lyapunov
inequality `P - Aᴴ P A ⪰ 0` with `P = diag(P₁, P₂)` and `P₁, P₂ ≻ 0`, then the top-left block
`A₁₁` is also complex Schur stable. -/
theorem isComplexSchurStable_topLeft_of_lyapunov {r k : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) (hA : IsComplexSchurStable A)
    {P₁ : Matrix (Fin r) (Fin r) ℂ} {P₂ : Matrix (Fin k) (Fin k) ℂ}
    (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef)
    (hLyap : (Matrix.fromBlocks P₁ 0 0 P₂ -
      Aᴴ * Matrix.fromBlocks P₁ 0 0 P₂ * A).PosSemidef) :
    IsComplexSchurStable A.toBlocks₁₁ := by
  rw [isComplexSchurStable_iff]
  intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    ← Matrix.mulVec_injective_iff_isUnit] at hμ
  have hker : ∃ x : Fin r → ℂ, x ≠ 0 ∧ (μ • 1 - A.toBlocks₁₁) *ᵥ x = 0 := by
    by_contra hall
    push Not at hall
    apply hμ
    intro x y hxy
    have hdiff : (μ • 1 - A.toBlocks₁₁) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    by_contra hne
    exact hall (x - y) (sub_ne_zero.mpr hne) hdiff
  obtain ⟨x, hx, hμx⟩ := hker
  have hA₁₁x : A.toBlocks₁₁ *ᵥ x = μ • x := by
    have hsub : μ • x - A.toBlocks₁₁ *ᵥ x = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hμx
    exact (sub_eq_zero.mp hsub).symm
  let v : Fin r ⊕ Fin k → ℂ := Sum.elim x 0
  have hv : v ≠ 0 := by
    intro hv0
    apply hx
    ext i
    exact congrFun hv0 (Sum.inl i)
  have hAv : A *ᵥ v = Sum.elim (μ • x) (A.toBlocks₂₁ *ᵥ x) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A]
    rw [Matrix.fromBlocks_mulVec]
    simp [v, hA₁₁x]
  let P : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ := Matrix.fromBlocks P₁ 0 0 P₂
  have hquad_nonneg : 0 ≤ (star v ⬝ᵥ ((P - Aᴴ * P * A) *ᵥ v)).re :=
    hLyap.re_dotProduct_nonneg v
  have hPv : star v ⬝ᵥ (P *ᵥ v) = star x ⬝ᵥ (P₁ *ᵥ x) := by
    simp [P, v, dotProduct, Fintype.sum_sum_type, Matrix.mulVec,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁]
  have hAPAv : star v ⬝ᵥ ((Aᴴ * P * A) *ᵥ v) =
      (star μ * μ) * (star x ⬝ᵥ (P₁ *ᵥ x)) +
        star (A.toBlocks₂₁ *ᵥ x) ⬝ᵥ (P₂ *ᵥ (A.toBlocks₂₁ *ᵥ x)) := by
    have hadj : star v ⬝ᵥ ((Aᴴ * P * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (P *ᵥ (A *ᵥ v)) := by
      simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [hadj, hAv]
    have hPv' : P *ᵥ Sum.elim (μ • x) (A.toBlocks₂₁ *ᵥ x) =
        Sum.elim (μ • (P₁ *ᵥ x)) (P₂ *ᵥ (A.toBlocks₂₁ *ᵥ x)) := by
      ext (i | i) <;> simp [P, Matrix.fromBlocks_mulVec, Matrix.mulVec_smul]
    rw [hPv']
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hq₁_eq := star_dotProduct_mulVec_re_eq hP₁.1 x
  have hq₂_eq := star_dotProduct_mulVec_re_eq hP₂.1 (A.toBlocks₂₁ *ᵥ x)
  set q₁ : ℝ := (star x ⬝ᵥ (P₁ *ᵥ x)).re
  set q₂ : ℝ := (star (A.toBlocks₂₁ *ᵥ x) ⬝ᵥ (P₂ *ᵥ (A.toBlocks₂₁ *ᵥ x))).re
  have hq₁_pos : 0 < q₁ := hP₁.re_dotProduct_pos hx
  have hq₂_nonneg : 0 ≤ q₂ := hP₂.posSemidef.re_dotProduct_nonneg _
  have hre_ineq : 0 ≤ (1 - ‖μ‖ ^ 2) * q₁ - q₂ := by
    have hcalc : (star v ⬝ᵥ ((P - Aᴴ * P * A) *ᵥ v)).re = (1 - ‖μ‖ ^ 2) * q₁ - q₂ := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hPv, hAPAv, Complex.add_re,
        ← hq₁_eq, ← hq₂_eq]
      have hconj : star μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      change q₁ - ((star μ * μ * ↑q₁).re + q₂) = (1 - ‖μ‖ ^ 2) * q₁ - q₂
      rw [hconj, Complex.re_ofReal_mul, Complex.ofReal_re]
      ring
    rwa [hcalc] at hquad_nonneg
  by_contra hge
  push Not at hge
  have hnorm_sq : 1 ≤ ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
  have hq₂_zero : q₂ = 0 := by nlinarith
  have hA₂₁x : A.toBlocks₂₁ *ᵥ x = 0 := by
    by_contra hne
    exact absurd hq₂_zero (ne_of_gt (hP₂.re_dotProduct_pos hne))
  have heigA : A *ᵥ v = μ • v := by
    rw [hAv, hA₂₁x]
    ext i
    cases i <;> simp [v]
  exact not_lt_of_ge hge (hA.norm_lt_one_of_mulVec_eq hv heigA)

/-- Schur-complement state matrix `Â(z) = A₂₂ + A₂₁ (z I - A₁₁)⁻¹ A₁₂`. -/
@[expose] noncomputable def schurAhat {r k : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) (z : ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  A.toBlocks₂₂ + A.toBlocks₂₁ * (z • 1 - A.toBlocks₁₁)⁻¹ * A.toBlocks₁₂

/-- Definitional expansion of `schurAhat`. -/
theorem schurAhat_def {r k : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) (z : ℂ) :
    schurAhat A z = A.toBlocks₂₂ + A.toBlocks₂₁ * (z • 1 - A.toBlocks₁₁)⁻¹ * A.toBlocks₁₂ :=
  rfl

/-- Entrywise evaluation of `schurAhat`. -/
@[simp, grind =]
theorem schurAhat_apply {r k : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) (z : ℂ) (i j : Fin k) :
    schurAhat A z i j =
      (A.toBlocks₂₂ + A.toBlocks₂₁ * (z • 1 - A.toBlocks₁₁)⁻¹ * A.toBlocks₁₂) i j :=
  rfl

/-- Schur-complement input matrix `B̂(z) = B₂ + A₂₁ (z I - A₁₁)⁻¹ B₁`. -/
@[expose] noncomputable def schurBhat {r k m : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (B : Matrix (Fin r ⊕ Fin k) (Fin m) ℂ) (z : ℂ) :
    Matrix (Fin k) (Fin m) ℂ :=
  Matrix.of (fun i j ↦ B (Sum.inr i) j) +
    A.toBlocks₂₁ * (z • 1 - A.toBlocks₁₁)⁻¹ * Matrix.of (fun i j ↦ B (Sum.inl i) j)

/-- Definitional expansion of `schurBhat`. -/
theorem schurBhat_def {r k m : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (B : Matrix (Fin r ⊕ Fin k) (Fin m) ℂ) (z : ℂ) :
    schurBhat A B z = Matrix.of (fun i j ↦ B (Sum.inr i) j) +
      A.toBlocks₂₁ * (z • 1 - A.toBlocks₁₁)⁻¹ * Matrix.of (fun i j ↦ B (Sum.inl i) j) :=
  rfl

/-- Entrywise evaluation of `schurBhat`. -/
@[simp, grind =]
theorem schurBhat_apply {r k m : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (B : Matrix (Fin r ⊕ Fin k) (Fin m) ℂ) (z : ℂ) (i : Fin k) (j : Fin m) :
    schurBhat A B z i j = (Matrix.of (fun i' j' ↦ B (Sum.inr i') j') +
      A.toBlocks₂₁ * (z • 1 - A.toBlocks₁₁)⁻¹ *
        Matrix.of (fun i' j' ↦ B (Sum.inl i') j')) i j :=
  rfl

/-- Schur-complement output matrix `Ĉ(z) = C₁ (z I - A₁₁)⁻¹ A₁₂ + C₂`. -/
@[expose] noncomputable def schurChat {r k l : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (C : Matrix (Fin l) (Fin r ⊕ Fin k) ℂ) (z : ℂ) :
    Matrix (Fin l) (Fin k) ℂ :=
  Matrix.of (fun i j ↦ C i (Sum.inl j)) * (z • 1 - A.toBlocks₁₁)⁻¹ * A.toBlocks₁₂ +
    Matrix.of (fun i j ↦ C i (Sum.inr j))

/-- Definitional expansion of `schurChat`. -/
theorem schurChat_def {r k l : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (C : Matrix (Fin l) (Fin r ⊕ Fin k) ℂ) (z : ℂ) :
    schurChat A C z =
      Matrix.of (fun i j ↦ C i (Sum.inl j)) * (z • 1 - A.toBlocks₁₁)⁻¹ * A.toBlocks₁₂ +
        Matrix.of (fun i j ↦ C i (Sum.inr j)) :=
  rfl

/-- Entrywise evaluation of `schurChat`. -/
@[simp, grind =]
theorem schurChat_apply {r k l : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (C : Matrix (Fin l) (Fin r ⊕ Fin k) ℂ) (z : ℂ) (i : Fin l) (j : Fin k) :
    schurChat A C z i j =
      (Matrix.of (fun i' j' ↦ C i' (Sum.inl j')) * (z • 1 - A.toBlocks₁₁)⁻¹ * A.toBlocks₁₂ +
        Matrix.of (fun i' j' ↦ C i' (Sum.inr j'))) i j :=
  rfl

private lemma smul_one_sub_eq_fromBlocks {r k : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) (z : ℂ) :
    z • (1 : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) - A =
      Matrix.fromBlocks (z • 1 - A.toBlocks₁₁) (-A.toBlocks₁₂)
        (-A.toBlocks₂₁) (z • 1 - A.toBlocks₂₂) := by
  ext (i | i) (j | j) <;>
    simp [Matrix.one_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂]

private lemma schur_complement_smul_one_sub {r k : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) (z : ℂ) :
    (z • 1 - A.toBlocks₂₂) - (-A.toBlocks₂₁) * (z • 1 - A.toBlocks₁₁)⁻¹ * (-A.toBlocks₁₂) =
      z • 1 - schurAhat A z := by
  rw [schurAhat_def]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_sub]

/-- Invertibility of `z I - Â(z)` from invertibility of `z I - A` and `z I - A₁₁`. -/
theorem isUnit_smul_sub_schurAhat {r k : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) (z : ℂ)
    (hzA : IsUnit (z • (1 : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) - A))
    (hzA₁₁ : IsUnit (z • (1 : Matrix (Fin r) (Fin r) ℂ) - A.toBlocks₁₁)) :
    IsUnit (z • (1 : Matrix (Fin k) (Fin k) ℂ) - schurAhat A z) := by
  cases hzA₁₁.nonempty_invertible
  rw [smul_one_sub_eq_fromBlocks, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁,
    Matrix.invOf_eq_nonsing_inv, schur_complement_smul_one_sub] at hzA
  exact hzA

/-- Block Schur-complement transfer-matrix error decomposition:
`G(z) - G₁(z) = Ĉ(z) (z I - Â(z))⁻¹ B̂(z)`. -/
theorem ltiTransferMatrix_sub_topLeft {r k m l : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (B : Matrix (Fin r ⊕ Fin k) (Fin m) ℂ)
    (C : Matrix (Fin l) (Fin r ⊕ Fin k) ℂ) (z : ℂ)
    (hzA : IsUnit (z • (1 : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) - A))
    (hzA₁₁ : IsUnit (z • (1 : Matrix (Fin r) (Fin r) ℂ) - A.toBlocks₁₁)) :
    ltiTransferMatrix A B C z -
      ltiTransferMatrix A.toBlocks₁₁
        (Matrix.of fun i j ↦ B (Sum.inl i) j) (Matrix.of fun i j ↦ C i (Sum.inl j)) z =
      schurChat A C z * (z • (1 : Matrix (Fin k) (Fin k) ℂ) - schurAhat A z)⁻¹ *
        schurBhat A B z := by
  have hzS := isUnit_smul_sub_schurAhat A z hzA hzA₁₁
  have hM₁₁det := (Matrix.isUnit_iff_isUnit_det _).mp hzA₁₁
  have hSdet := (Matrix.isUnit_iff_isUnit_det _).mp hzS
  set M₁₁ : Matrix (Fin r) (Fin r) ℂ := z • 1 - A.toBlocks₁₁
  set S : Matrix (Fin k) (Fin k) ℂ := z • 1 - schurAhat A z
  have hM₁₁mul : M₁₁ * M₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv M₁₁ hM₁₁det
  have hSmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hSdef : (z • 1 - A.toBlocks₂₂) - A.toBlocks₂₁ * M₁₁⁻¹ * A.toBlocks₁₂ = S := by
    change (z • 1 - A.toBlocks₂₂) - A.toBlocks₂₁ * M₁₁⁻¹ * A.toBlocks₁₂ = z • 1 - schurAhat A z
    rw [schurAhat_def, sub_sub]
  have hinv_block : (z • (1 : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) - A)⁻¹ =
      Matrix.fromBlocks (M₁₁⁻¹ + M₁₁⁻¹ * A.toBlocks₁₂ * S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹)
        (M₁₁⁻¹ * A.toBlocks₁₂ * S⁻¹) (S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹) S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_one_sub_eq_fromBlocks, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · calc M₁₁ * (M₁₁⁻¹ + M₁₁⁻¹ * A.toBlocks₁₂ * S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹) +
            (-A.toBlocks₁₂) * (S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹)
          = (M₁₁ * M₁₁⁻¹) +
              (M₁₁ * M₁₁⁻¹) * A.toBlocks₁₂ * S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹ -
              A.toBlocks₁₂ * S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹ := by
            rw [Matrix.mul_add, Matrix.neg_mul]
            simp only [Matrix.mul_assoc]
            abel
        _ = 1 := by rw [hM₁₁mul, Matrix.one_mul, add_sub_cancel_right]
    · calc M₁₁ * (M₁₁⁻¹ * A.toBlocks₁₂ * S⁻¹) + (-A.toBlocks₁₂) * S⁻¹
          = (M₁₁ * M₁₁⁻¹) * A.toBlocks₁₂ * S⁻¹ - A.toBlocks₁₂ * S⁻¹ := by
            rw [Matrix.neg_mul]
            simp only [Matrix.mul_assoc]
            abel
        _ = 0 := by rw [hM₁₁mul, Matrix.one_mul, sub_self]
    · calc (-A.toBlocks₂₁) * (M₁₁⁻¹ + M₁₁⁻¹ * A.toBlocks₁₂ * S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹) +
            (z • 1 - A.toBlocks₂₂) * (S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹)
          = (-A.toBlocks₂₁ + ((z • 1 - A.toBlocks₂₂) -
              A.toBlocks₂₁ * M₁₁⁻¹ * A.toBlocks₁₂) * S⁻¹ * A.toBlocks₂₁) * M₁₁⁻¹ := by
            simp only [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul,
              Matrix.mul_assoc]
            abel
        _ = 0 := by
            rw [hSdef, hSmul, Matrix.one_mul, neg_add_cancel, Matrix.zero_mul]
    · calc (-A.toBlocks₂₁) * (M₁₁⁻¹ * A.toBlocks₁₂ * S⁻¹) + (z • 1 - A.toBlocks₂₂) * S⁻¹
          = ((z • 1 - A.toBlocks₂₂) - A.toBlocks₂₁ * M₁₁⁻¹ * A.toBlocks₁₂) * S⁻¹ := by
            simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
            abel
        _ = 1 := by rw [hSdef, hSmul]
  let B₁ : Matrix (Fin r) (Fin m) ℂ := Matrix.of fun i j ↦ B (Sum.inl i) j
  let B₂ : Matrix (Fin k) (Fin m) ℂ := Matrix.of fun i j ↦ B (Sum.inr i) j
  let C₁ : Matrix (Fin l) (Fin r) ℂ := Matrix.of fun i j ↦ C i (Sum.inl j)
  let C₂ : Matrix (Fin l) (Fin k) ℂ := Matrix.of fun i j ↦ C i (Sum.inr j)
  let B_blk : Matrix (Fin r ⊕ Fin k) (Fin m ⊕ Fin 0) ℂ := Matrix.fromBlocks B₁ 0 B₂ 0
  let C_blk : Matrix (Fin l ⊕ Fin 0) (Fin r ⊕ Fin k) ℂ := Matrix.fromBlocks C₁ C₂ 0 0
  have hprod_blk : C_blk *
      Matrix.fromBlocks (M₁₁⁻¹ + M₁₁⁻¹ * A.toBlocks₁₂ * S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹)
        (M₁₁⁻¹ * A.toBlocks₁₂ * S⁻¹) (S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹) S⁻¹ * B_blk =
      Matrix.fromBlocks (C₁ * M₁₁⁻¹ * B₁ +
        (C₁ * M₁₁⁻¹ * A.toBlocks₁₂ + C₂) * S⁻¹ * (B₂ + A.toBlocks₂₁ * M₁₁⁻¹ * B₁)) 0 0 0 := by
    simp only [C_blk, B_blk, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    congr 1
    abel
  have hmul : C * Matrix.fromBlocks (M₁₁⁻¹ + M₁₁⁻¹ * A.toBlocks₁₂ * S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹)
      (M₁₁⁻¹ * A.toBlocks₁₂ * S⁻¹) (S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹) S⁻¹ * B =
      C₁ * M₁₁⁻¹ * B₁ +
        (C₁ * M₁₁⁻¹ * A.toBlocks₁₂ + C₂) * S⁻¹ * (B₂ + A.toBlocks₂₁ * M₁₁⁻¹ * B₁) := by
    ext i j
    have hij := congrFun (congrFun hprod_blk (Sum.inl i)) (Sum.inl j)
    simpa [C_blk, B_blk, Matrix.mul_apply, Fintype.sum_sum_type, C₁, C₂, B₁, B₂] using hij
  rw [ltiTransferMatrix_def, ltiTransferMatrix_def, hinv_block, schurChat_def, schurBhat_def]
  change C * Matrix.fromBlocks (M₁₁⁻¹ + M₁₁⁻¹ * A.toBlocks₁₂ * S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹)
      (M₁₁⁻¹ * A.toBlocks₁₂ * S⁻¹) (S⁻¹ * A.toBlocks₂₁ * M₁₁⁻¹) S⁻¹ * B -
      C₁ * M₁₁⁻¹ * B₁ =
    (C₁ * M₁₁⁻¹ * A.toBlocks₁₂ + C₂) * S⁻¹ * (B₂ + A.toBlocks₂₁ * M₁₁⁻¹ * B₁)
  rw [hmul, add_sub_cancel_left]

private lemma resolvent_mul_self_add_one {r : ℕ} (A₁₁ : Matrix (Fin r) (Fin r) ℂ) {z : ℂ}
    (hzA₁₁ : IsUnit (z • (1 : Matrix (Fin r) (Fin r) ℂ) - A₁₁)) :
    (z • 1 - A₁₁)⁻¹ * A₁₁ + 1 = z • (z • 1 - A₁₁)⁻¹ := by
  have h := Matrix.nonsing_inv_mul (z • 1 - A₁₁) ((Matrix.isUnit_iff_isUnit_det _).mp hzA₁₁)
  rw [Matrix.mul_sub, mul_smul_comm, Matrix.mul_one] at h
  calc (z • 1 - A₁₁)⁻¹ * A₁₁ + 1
      = (z • 1 - A₁₁)⁻¹ * A₁₁ + (z • (z • 1 - A₁₁)⁻¹ - (z • 1 - A₁₁)⁻¹ * A₁₁) := by rw [h]
    _ = z • (z • 1 - A₁₁)⁻¹ := by abel

private lemma self_mul_resolvent_add_one {r : ℕ} (A₁₁ : Matrix (Fin r) (Fin r) ℂ) {z : ℂ}
    (hzA₁₁ : IsUnit (z • (1 : Matrix (Fin r) (Fin r) ℂ) - A₁₁)) :
    A₁₁ * (z • 1 - A₁₁)⁻¹ + 1 = z • (z • 1 - A₁₁)⁻¹ := by
  have h := Matrix.mul_nonsing_inv (z • 1 - A₁₁) ((Matrix.isUnit_iff_isUnit_det _).mp hzA₁₁)
  rw [Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul] at h
  calc A₁₁ * (z • 1 - A₁₁)⁻¹ + 1
      = A₁₁ * (z • 1 - A₁₁)⁻¹ + (z • (z • 1 - A₁₁)⁻¹ - A₁₁ * (z • 1 - A₁₁)⁻¹) := by rw [h]
    _ = z • (z • 1 - A₁₁)⁻¹ := by abel

/-- On the unit circle `‖z‖ = 1`, the Schur-complement system `(Â(z), B̂(z))` inherits the
controllability Lyapunov PSD inequality with Gramian `P₂`. -/
theorem posSemidef_schur_lyapunov_ctrl {r k m : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (B : Matrix (Fin r ⊕ Fin k) (Fin m) ℂ)
    {P₁ : Matrix (Fin r) (Fin r) ℂ} {P₂ : Matrix (Fin k) (Fin k) ℂ}
    {z : ℂ} (hz : ‖z‖ = 1)
    (hzA₁₁ : IsUnit (z • (1 : Matrix (Fin r) (Fin r) ℂ) - A.toBlocks₁₁))
    (hPc : (Matrix.fromBlocks P₁ 0 0 P₂ -
      A * Matrix.fromBlocks P₁ 0 0 P₂ * Aᴴ - B * Bᴴ).PosSemidef) :
    (P₂ - schurAhat A z * P₂ * (schurAhat A z)ᴴ -
      schurBhat A B z * (schurBhat A B z)ᴴ).PosSemidef := by
  let R₁ : Matrix (Fin r) (Fin r) ℂ := (z • 1 - A.toBlocks₁₁)⁻¹
  let X : Matrix (Fin k) (Fin r) ℂ := A.toBlocks₂₁ * R₁
  let J : Matrix (Fin k) (Fin r ⊕ Fin k) ℂ :=
    Matrix.of fun i x ↦ match x with
      | Sum.inl j => X i j
      | Sum.inr j => (1 : Matrix (Fin k) (Fin k) ℂ) i j
  let P : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ := Matrix.fromBlocks P₁ 0 0 P₂
  have hconj := hPc.mul_mul_conjTranspose_same J
  have hJPJ : J * P * Jᴴ = X * P₁ * Xᴴ + P₂ := by
    ext i j
    simp [J, P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
      Matrix.one_apply, add_comm]
  have hJA : J * A = Matrix.of fun i x ↦ match x with
      | Sum.inl j => (z • X) i j
      | Sum.inr j => schurAhat A z i j := by
    have hres : R₁ * A.toBlocks₁₁ + 1 = z • R₁ :=
      resolvent_mul_self_add_one A.toBlocks₁₁ hzA₁₁
    have hX : X * A.toBlocks₁₁ + A.toBlocks₂₁ = z • X := by
      calc X * A.toBlocks₁₁ + A.toBlocks₂₁
          = A.toBlocks₂₁ * (R₁ * A.toBlocks₁₁ + 1) := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
        _ = A.toBlocks₂₁ * (z • R₁) := by rw [hres]
        _ = z • X := by rw [Matrix.mul_smul]
    ext i x
    cases x with
    | inl j =>
      have hij := congrFun (congrFun hX i) j
      simpa [J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁,
        Matrix.add_apply, Matrix.one_apply] using hij
    | inr j =>
      rw [schurAhat_def]
      simp [J, R₁, X, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₂, Matrix.one_apply, add_comm]
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hJAPAJ : (J * A) * P * (J * A)ᴴ =
      X * P₁ * Xᴴ + schurAhat A z * P₂ * (schurAhat A z)ᴴ := by
    have h1 : (J * A) * P * (J * A)ᴴ =
        (z • X) * P₁ * (z • X)ᴴ + schurAhat A z * P₂ * (schurAhat A z)ᴴ := by
      ext i j
      simp only [hJA, P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.add_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    rw [h1, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul, mul_comm (star z) z, hzz, one_smul]
  have hJB : J * B = schurBhat A B z := by
    rw [schurBhat_def]
    ext i j
    simp [J, R₁, X, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, add_comm]
  have hEq : J * (P - A * P * Aᴴ - B * Bᴴ) * Jᴴ =
      P₂ - schurAhat A z * P₂ * (schurAhat A z)ᴴ -
        schurBhat A B z * (schurBhat A B z)ᴴ := by
    have hdistrib : J * (P - A * P * Aᴴ - B * Bᴴ) * Jᴴ =
        J * P * Jᴴ - (J * A) * P * (J * A)ᴴ - (J * B) * (J * B)ᴴ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hdistrib, hJPJ, hJAPAJ, hJB]
    abel
  rwa [hEq] at hconj

/-- On the unit circle `‖z‖ = 1`, the Schur-complement system `(Â(z), Ĉ(z))` inherits the
observability Lyapunov PSD inequality with Gramian `P₂`. -/
theorem posSemidef_schur_lyapunov_obs {r k l : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (C : Matrix (Fin l) (Fin r ⊕ Fin k) ℂ)
    {P₁ : Matrix (Fin r) (Fin r) ℂ} {P₂ : Matrix (Fin k) (Fin k) ℂ}
    {z : ℂ} (hz : ‖z‖ = 1)
    (hzA₁₁ : IsUnit (z • (1 : Matrix (Fin r) (Fin r) ℂ) - A.toBlocks₁₁))
    (hPo : (Matrix.fromBlocks P₁ 0 0 P₂ -
      Aᴴ * Matrix.fromBlocks P₁ 0 0 P₂ * A - Cᴴ * C).PosSemidef) :
    (P₂ - (schurAhat A z)ᴴ * P₂ * schurAhat A z -
      (schurChat A C z)ᴴ * schurChat A C z).PosSemidef := by
  let R₁ : Matrix (Fin r) (Fin r) ℂ := (z • 1 - A.toBlocks₁₁)⁻¹
  let Y : Matrix (Fin r) (Fin k) ℂ := R₁ * A.toBlocks₁₂
  let K : Matrix (Fin r ⊕ Fin k) (Fin k) ℂ :=
    Matrix.of fun x j ↦ match x with
      | Sum.inl i => Y i j
      | Sum.inr i => (1 : Matrix (Fin k) (Fin k) ℂ) i j
  let P : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ := Matrix.fromBlocks P₁ 0 0 P₂
  have hconj := hPo.conjTranspose_mul_mul_same K
  have hKPK : Kᴴ * P * K = Yᴴ * P₁ * Y + P₂ := by
    ext i j
    simp [K, P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
      Matrix.one_apply, add_comm]
  have hAK : A * K = Matrix.of fun x j ↦ match x with
      | Sum.inl i => (z • Y) i j
      | Sum.inr i => schurAhat A z i j := by
    have hres : A.toBlocks₁₁ * R₁ + 1 = z • R₁ :=
      self_mul_resolvent_add_one A.toBlocks₁₁ hzA₁₁
    have hY : A.toBlocks₁₁ * Y + A.toBlocks₁₂ = z • Y := by
      calc A.toBlocks₁₁ * Y + A.toBlocks₁₂
          = (A.toBlocks₁₁ * R₁ + 1) * A.toBlocks₁₂ := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = z • Y := by rw [hres, Matrix.smul_mul]
    ext x j
    cases x with
    | inl i =>
      have hij := congrFun (congrFun hY i) j
      simpa [K, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.one_apply, Matrix.add_apply] using hij
    | inr i =>
      rw [schurAhat_def]
      simp only [K, R₁, Y, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Matrix.add_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
      rw [add_comm]
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
  have hzz : star z * z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hAKPAK : (A * K)ᴴ * P * (A * K) =
      Yᴴ * P₁ * Y + (schurAhat A z)ᴴ * P₂ * schurAhat A z := by
    have h1 : (A * K)ᴴ * P * (A * K) =
        (z • Y)ᴴ * P₁ * (z • Y) + (schurAhat A z)ᴴ * P₂ * schurAhat A z := by
      ext i j
      simp only [hAK, P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.add_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    rw [h1, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul, mul_comm z (star z), hzz, one_smul]
  have hCK : C * K = schurChat A C z := by
    rw [schurChat_def]
    ext i j
    simp only [K, R₁, Y, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Matrix.add_apply]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hEq : Kᴴ * (P - Aᴴ * P * A - Cᴴ * C) * K =
      P₂ - (schurAhat A z)ᴴ * P₂ * schurAhat A z -
        (schurChat A C z)ᴴ * schurChat A C z := by
    have hdistrib : Kᴴ * (P - Aᴴ * P * A - Cᴴ * C) * K =
        Kᴴ * P * K - (A * K)ᴴ * P * (A * K) - (C * K)ᴴ * (C * K) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hdistrib, hKPK, hAKPAK, hCK]
    abel
  rwa [hEq] at hconj

/-- Top-left `(1, 1)` restriction of the controllability Lyapunov PSD inequality when `P₂ ⪰ 0`. -/
theorem posSemidef_topLeft_lyapunov_ctrl {r k m : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (B : Matrix (Fin r ⊕ Fin k) (Fin m) ℂ)
    {P₁ : Matrix (Fin r) (Fin r) ℂ} {P₂ : Matrix (Fin k) (Fin k) ℂ}
    (hP₂ : P₂.PosSemidef)
    (hPc : (Matrix.fromBlocks P₁ 0 0 P₂ -
      A * Matrix.fromBlocks P₁ 0 0 P₂ * Aᴴ - B * Bᴴ).PosSemidef) :
    (P₁ - A.toBlocks₁₁ * P₁ * A.toBlocks₁₁ᴴ -
      Matrix.of (fun i j ↦ B (Sum.inl i) j) *
        (Matrix.of fun i j ↦ B (Sum.inl i) j)ᴴ).PosSemidef := by
  have hsub := hPc.submatrix (Sum.inl : Fin r → Fin r ⊕ Fin k)
  have hterm : (A.toBlocks₁₂ * P₂ * A.toBlocks₁₂ᴴ).PosSemidef :=
    hP₂.mul_mul_conjTranspose_same A.toBlocks₁₂
  have hsum := hsub.add hterm
  have heq : (Matrix.fromBlocks P₁ 0 0 P₂ -
      A * Matrix.fromBlocks P₁ 0 0 P₂ * Aᴴ - B * Bᴴ).submatrix Sum.inl Sum.inl +
        A.toBlocks₁₂ * P₂ * A.toBlocks₁₂ᴴ =
      P₁ - A.toBlocks₁₁ * P₁ * A.toBlocks₁₁ᴴ -
        Matrix.of (fun i j ↦ B (Sum.inl i) j) *
          (Matrix.of fun i j ↦ B (Sum.inl i) j)ᴴ := by
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.conjTranspose_apply]
    ring
  rwa [heq] at hsum

/-- Top-left `(1, 1)` restriction of the observability Lyapunov PSD inequality when `P₂ ⪰ 0`. -/
theorem posSemidef_topLeft_lyapunov_obs {r k l : ℕ}
    (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)
    (C : Matrix (Fin l) (Fin r ⊕ Fin k) ℂ)
    {P₁ : Matrix (Fin r) (Fin r) ℂ} {P₂ : Matrix (Fin k) (Fin k) ℂ}
    (hP₂ : P₂.PosSemidef)
    (hPo : (Matrix.fromBlocks P₁ 0 0 P₂ -
      Aᴴ * Matrix.fromBlocks P₁ 0 0 P₂ * A - Cᴴ * C).PosSemidef) :
    (P₁ - A.toBlocks₁₁ᴴ * P₁ * A.toBlocks₁₁ -
      (Matrix.of fun i j ↦ C i (Sum.inl j))ᴴ *
        Matrix.of (fun i j ↦ C i (Sum.inl j))).PosSemidef := by
  have hsub := hPo.submatrix (Sum.inl : Fin r → Fin r ⊕ Fin k)
  have hterm : (A.toBlocks₂₁ᴴ * P₂ * A.toBlocks₂₁).PosSemidef :=
    hP₂.conjTranspose_mul_mul_same A.toBlocks₂₁
  have hsum := hsub.add hterm
  have heq : (Matrix.fromBlocks P₁ 0 0 P₂ -
      Aᴴ * Matrix.fromBlocks P₁ 0 0 P₂ * A - Cᴴ * C).submatrix Sum.inl Sum.inl +
        A.toBlocks₂₁ᴴ * P₂ * A.toBlocks₂₁ =
      P₁ - A.toBlocks₁₁ᴴ * P₁ * A.toBlocks₁₁ -
        (Matrix.of fun i j ↦ C i (Sum.inl j))ᴴ *
          Matrix.of (fun i j ↦ C i (Sum.inl j)) := by
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁,
      Matrix.conjTranspose_apply]
    ring
  rwa [heq] at hsum

/-! ### 3. Equal-Hankel-singular-value block bound (`one_block_bt_bound`) -/

private lemma norm_toLp_diag_real_mulVec_le {k : ℕ} (d : Fin k → ℝ)
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i ≤ 1) (x : EuclideanSpace ℂ (Fin k)) :
    ‖WithLp.toLp 2 ((Matrix.diagonal fun i ↦ (d i : ℂ)) *ᵥ x.ofLp)‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hd₀ _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : d i ^ 2 ≤ 1 := by nlinarith [hd₀ i, hd₁ i]
  calc (d i * ‖x i‖) ^ 2 = d i ^ 2 * ‖x i‖ ^ 2 := by ring
    _ ≤ 1 * ‖x i‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = ‖x i‖ ^ 2 := one_mul _

private lemma norm_sq_diag_add_compl {k : ℕ} (s d : Fin k → ℝ)
    (hsd : ∀ i, d i ^ 2 + s i ^ 2 = 1) (x : EuclideanSpace ℂ (Fin k)) :
    ‖WithLp.toLp 2 ((Matrix.diagonal fun i ↦ (d i : ℂ)) *ᵥ x.ofLp)‖ ^ 2 +
      ‖WithLp.toLp 2 ((Matrix.diagonal fun i ↦ (s i : ℂ)) *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  calc d i ^ 2 * ‖x i‖ ^ 2 + s i ^ 2 * ‖x i‖ ^ 2
      = (d i ^ 2 + s i ^ 2) * ‖x i‖ ^ 2 := by ring
    _ = ‖x i‖ ^ 2 := by rw [hsd i, one_mul]

private lemma re_star_dotProduct_self_eq_norm_sq {n : ℕ} (v : Fin n → ℂ) :
    (star v ⬝ᵥ v).re = ‖WithLp.toLp 2 v‖ ^ 2 := by
  have h1 : star v ⬝ᵥ v =
      @inner ℂ (EuclideanSpace ℂ (Fin n)) _ (WithLp.toLp 2 v) (WithLp.toLp 2 v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct_comm]
  rw [h1, @inner_self_eq_norm_sq_to_K ℂ (EuclideanSpace ℂ (Fin n)) _ _ _ (WithLp.toLp 2 v)]
  norm_cast

private lemma norm_toLp_mulVec_le_sqrt_of_mul_conjTranspose_le {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) ℂ) {σ : ℝ} (hσ : 0 < σ)
    (hM : (σ • (1 : Matrix (Fin k) (Fin k) ℂ) - M * Mᴴ).PosSemidef)
    (y : EuclideanSpace ℂ (Fin m)) :
    ‖WithLp.toLp 2 (M *ᵥ y.ofLp)‖ ≤ Real.sqrt σ * ‖y‖ := by
  have hAdj : l2OpNorm Mᴴ ≤ Real.sqrt σ := by
    refine l2OpNorm_le_of_mulVec_le Mᴴ (Real.sqrt_nonneg σ) fun w ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg σ) (norm_nonneg w))).mp ?_
    have hq := hM.re_dotProduct_nonneg w.ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, RCLike.re_to_complex] at hq
    have h1 : (star w.ofLp ⬝ᵥ ((σ • (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ w.ofLp)).re =
        σ * ‖w‖ ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, _root_.dotProduct_smul, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        re_star_dotProduct_self_eq_norm_sq, WithLp.toLp_ofLp]
    have h2 : (star w.ofLp ⬝ᵥ ((M * Mᴴ) *ᵥ w.ofLp)).re =
        ‖WithLp.toLp 2 (Mᴴ *ᵥ w.ofLp)‖ ^ 2 := by
      have hsw : star w.ofLp ⬝ᵥ ((M * Mᴴ) *ᵥ w.ofLp) =
          star (Mᴴ *ᵥ w.ofLp) ⬝ᵥ (Mᴴ *ᵥ w.ofLp) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
          Matrix.conjTranspose_conjTranspose]
      rw [hsw, re_star_dotProduct_self_eq_norm_sq]
    change 0 ≤ (star w.ofLp ⬝ᵥ ((σ • (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ w.ofLp)).re -
        (star w.ofLp ⬝ᵥ ((M * Mᴴ) *ᵥ w.ofLp)).re at hq
    rw [h1, h2] at hq
    calc ‖WithLp.toLp 2 (Mᴴ *ᵥ w.ofLp)‖ ^ 2
        ≤ σ * ‖w‖ ^ 2 := sub_nonneg.mp hq
      _ = (Real.sqrt σ * ‖w‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hσ.le]
  calc ‖WithLp.toLp 2 (M *ᵥ y.ofLp)‖
      ≤ l2OpNorm M * ‖y‖ := norm_toLp_mulVec_le M y
    _ = l2OpNorm Mᴴ * ‖y‖ := by rw [l2OpNorm_conjTranspose]
    _ ≤ Real.sqrt σ * ‖y‖ := mul_le_mul_of_nonneg_right hAdj (norm_nonneg y)

private lemma diag_factor_of_lyap_ctrl {k m : ℕ} (s₀ : Fin k → ℝ)
    (Btilde : Matrix (Fin k) (Fin m) ℂ) {σ : ℝ} (hσ : 0 < σ)
    (hBtilde_psd : (σ • (Matrix.diagonal (fun i ↦ (Real.sqrt (1 - s₀ i ^ 2) : ℂ)) *
      Matrix.diagonal (fun i ↦ (Real.sqrt (1 - s₀ i ^ 2) : ℂ))) -
      Btilde * Btildeᴴ).PosSemidef)
    (y : EuclideanSpace ℂ (Fin m)) :
    ∃ u : EuclideanSpace ℂ (Fin k),
      WithLp.toLp 2 ((Matrix.diagonal fun i ↦ (Real.sqrt (1 - s₀ i ^ 2) : ℂ)) *ᵥ u.ofLp) =
        WithLp.toLp 2 (Btilde *ᵥ y.ofLp) ∧
      ‖u‖ ≤ Real.sqrt σ * ‖y‖ := by
  let d : Fin k → ℝ := fun i ↦ Real.sqrt (1 - s₀ i ^ 2)
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  let dinv : Fin k → ℝ := fun i ↦ if d i = 0 then 0 else (d i)⁻¹
  let Dinv : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i ↦ (dinv i : ℂ))
  have hD_Dinv_Btilde : D * (Dinv * Btilde) = Btilde := by
    ext i j
    dsimp only [D, Dinv, dinv]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hdi : d i = 0
    · have hrow : Btilde i j = 0 := by
        have hdiag := hBtilde_psd.diag_nonneg (i := i)
        rw [Matrix.sub_apply, Matrix.smul_apply] at hdiag
        have hlhs : (σ • (D * D)) i i = 0 := by
          simp [D, d, hdi]
        change 0 ≤ (σ • (D * D)) i i - (Btilde * Btildeᴴ) i i at hdiag
        rw [hlhs, zero_sub, RCLike.nonneg_iff, RCLike.re_to_complex, RCLike.im_to_complex] at hdiag
        have hsum_nonpos : ∑ l : Fin m, ‖Btilde i l‖ ^ 2 ≤ 0 := by
          have hre : (Btilde * Btildeᴴ) i i = ((∑ l : Fin m, ‖Btilde i l‖ ^ 2 : ℝ) : ℂ) := by
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
          rw [hre, Complex.neg_re, Complex.ofReal_re] at hdiag
          linarith
        have hterm : ‖Btilde i j‖ ^ 2 ≤ 0 :=
          le_trans (Finset.single_le_sum (f := fun l ↦ ‖Btilde i l‖ ^ 2)
            (fun l _ ↦ sq_nonneg _) (Finset.mem_univ j)) hsum_nonpos
        have hnorm0 : ‖Btilde i j‖ = 0 := by nlinarith [norm_nonneg (Btilde i j)]
        exact norm_eq_zero.mp hnorm0
      simp [hdi, hrow]
    · simp only [hdi, ↓reduceIte, ← mul_assoc]
      have hmul1 : ((d i : ℂ)) * (d i)⁻¹ = 1 := by
        exact_mod_cast mul_inv_cancel₀ hdi
      rw [hmul1, one_mul]
  refine ⟨WithLp.toLp 2 ((Dinv * Btilde) *ᵥ y.ofLp), ?_, ?_⟩
  · congr 1
    rw [WithLp.ofLp_toLp]
    change D *ᵥ ((Dinv * Btilde) *ᵥ y.ofLp) = Btilde *ᵥ y.ofLp
    rw [Matrix.mulVec_mulVec, hD_Dinv_Btilde]
  · refine norm_toLp_mulVec_le_sqrt_of_mul_conjTranspose_le (Dinv * Btilde) hσ ?_ y
    have hconj := hBtilde_psd.conjTranspose_mul_mul_same Dinv
    have hDinv_conj : Dinvᴴ = Dinv := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Dinv]
      · simp [Dinv, hij, Ne.symm hij]
    rw [hDinv_conj] at hconj
    have hrem : (σ • (1 - Dinv * (D * D) * Dinv)).PosSemidef := by
      have hdiag : σ • (1 - Dinv * (D * D) * Dinv) =
          Matrix.diagonal (fun i ↦ ((if d i = 0 then σ else 0 : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
          have hentry : (Dinv * (D * D) * Dinv) i i =
              (((dinv i * (d i * d i) * dinv i : ℝ)) : ℂ) := by
            simp [Dinv, D, Matrix.mul_apply, Matrix.diagonal_apply]
          rw [hentry]
          by_cases hdi : d i = 0
          · simp [dinv, hdi, Complex.real_smul]
          · simp only [dinv, hdi, ↓reduceIte]
            have h1 : (d i)⁻¹ * (d i * d i) * (d i)⁻¹ = 1 := by field_simp [hdi]
            rw [h1]
            simp
        · simp [Dinv, D, hij]
      rw [hdiag]
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      split_ifs <;> simp [hσ.le]
    have hsum := hconj.add hrem
    have heq : Dinv * (σ • (D * D) - Btilde * Btildeᴴ) * Dinv +
        σ • (1 - Dinv * (D * D) * Dinv) =
        σ • 1 - (Dinv * Btilde) * (Dinv * Btilde)ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_sub, Matrix.conjTranspose_mul, hDinv_conj]
      simp only [Matrix.mul_assoc]
      abel
    rwa [heq] at hsum

private lemma norm_diag_mulVec_le_two_mul_of_unitary {k : ℕ} (s₀ : Fin k → ℝ)
    (hs₀_nonneg : ∀ i, 0 ≤ s₀ i) (hs₀_le_one : ∀ i, s₀ i ≤ 1)
    {W₀ : Matrix (Fin k) (Fin k) ℂ} (hW₀ : W₀ᴴ * W₀ = 1)
    (x u : EuclideanSpace ℂ (Fin k))
    (hW₀x : WithLp.toLp 2 (W₀ *ᵥ x.ofLp) =
      WithLp.toLp 2 ((Matrix.diagonal fun i ↦ (s₀ i : ℂ)) *ᵥ x.ofLp) +
        WithLp.toLp 2 ((Matrix.diagonal fun i ↦ (Real.sqrt (1 - s₀ i ^ 2) : ℂ)) *ᵥ u.ofLp)) :
    ‖WithLp.toLp 2 ((Matrix.diagonal fun i ↦ (Real.sqrt (1 - s₀ i ^ 2) : ℂ)) *ᵥ x.ofLp)‖ ≤
      2 * ‖u‖ := by
  let d : Fin k → ℝ := fun i ↦ Real.sqrt (1 - s₀ i ^ 2)
  let S : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i ↦ (s₀ i : ℂ))
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hs_le : ∀ i, 0 ≤ 1 - s₀ i ^ 2 := fun i ↦ by nlinarith [hs₀_nonneg i, hs₀_le_one i]
  have hsd_sq : ∀ i, d i ^ 2 + s₀ i ^ 2 = 1 := fun i ↦ by
    simp only [d, Real.sq_sqrt (hs_le i)]
    ring
  let Sx : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (S *ᵥ x.ofLp)
  let Dx : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (D *ᵥ x.ofLp)
  let Su : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (S *ᵥ u.ofLp)
  let Du : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (D *ᵥ u.ofLp)
  have hnorm_W₀x : ‖Sx + Du‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← hW₀x]
    exact congrArg (· ^ 2) (norm_toLp_unitary_mulVec hW₀ x)
  have hSx_add_Du : ‖Sx + Du‖ ^ 2 = ‖Sx‖ ^ 2 + 2 * (inner ℂ Sx Du).re + ‖Du‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ) Sx Du]
    simp only [RCLike.re_to_complex]
  have hDx_sq : ‖Dx‖ ^ 2 = 2 * (inner ℂ Sx Du).re + ‖Du‖ ^ 2 := by
    have hsum := norm_sq_diag_add_compl s₀ d hsd_sq x
    change ‖Dx‖ ^ 2 + ‖Sx‖ ^ 2 = ‖x‖ ^ 2 at hsum
    linarith [hnorm_W₀x, hSx_add_Du, hsum]
  have hSu_le : ‖Su‖ ≤ ‖u‖ := norm_toLp_diag_real_mulVec_le s₀ hs₀_nonneg hs₀_le_one u
  have hDu_sq : ‖Du‖ ^ 2 = ‖u‖ ^ 2 - ‖Su‖ ^ 2 := by
    have hsum := norm_sq_diag_add_compl s₀ d hsd_sq u
    change ‖Du‖ ^ 2 + ‖Su‖ ^ 2 = ‖u‖ ^ 2 at hsum
    linarith
  have hinner_eq : inner ℂ Sx Du = inner ℂ Dx Su := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (D *ᵥ u.ofLp) ⬝ᵥ star (S *ᵥ x.ofLp) = (S *ᵥ u.ofLp) ⬝ᵥ star (D *ᵥ x.ofLp)
    simp only [dotProduct, S, D, Matrix.mulVec_diagonal, Pi.star_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hinner_le : (inner ℂ Sx Du).re ≤ ‖Dx‖ * ‖Su‖ := by
    rw [hinner_eq]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm Dx Su)
  have h1 : ‖Dx‖ ^ 2 ≤ 2 * ‖Dx‖ * ‖Su‖ + ‖u‖ ^ 2 - ‖Su‖ ^ 2 := by
    linarith [hDx_sq, hinner_le, hDu_sq]
  have h2 : (‖Dx‖ - ‖Su‖) ^ 2 ≤ ‖u‖ ^ 2 := by linarith
  have h3 : ‖Dx‖ - ‖Su‖ ≤ ‖u‖ := by nlinarith [norm_nonneg u]
  change ‖Dx‖ ≤ 2 * ‖u‖
  linarith

private lemma norm_mulVec_le_sqrt_mul_diag_of_psd {k l : ℕ} (d : Fin k → ℝ)
    (Ctilde : Matrix (Fin l) (Fin k) ℂ) {σ : ℝ} (hσ : 0 < σ)
    (hCtilde_psd : (σ • (Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      Matrix.diagonal (fun i ↦ (d i : ℂ))) - Ctildeᴴ * Ctilde).PosSemidef)
    (x : EuclideanSpace ℂ (Fin k)) :
    ‖WithLp.toLp 2 (Ctilde *ᵥ x.ofLp)‖ ≤
      Real.sqrt σ * ‖WithLp.toLp 2 ((Matrix.diagonal fun i ↦ (d i : ℂ)) *ᵥ x.ofLp)‖ := by
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  let Dx : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (D *ᵥ x.ofLp)
  have hD_conj : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg σ) (norm_nonneg Dx))).mp ?_
  have hq := hCtilde_psd.re_dotProduct_nonneg x.ofLp
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, RCLike.re_to_complex] at hq
  have h1 : (star x.ofLp ⬝ᵥ ((σ • (D * D)) *ᵥ x.ofLp)).re = σ * ‖Dx‖ ^ 2 := by
    have hdx : star x.ofLp ⬝ᵥ ((D * D) *ᵥ x.ofLp) = star (D *ᵥ x.ofLp) ⬝ᵥ (D *ᵥ x.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec, hD_conj]
    rw [Matrix.smul_mulVec, _root_.dotProduct_smul, hdx, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_star_dotProduct_self_eq_norm_sq]
  have h2 : (star x.ofLp ⬝ᵥ ((Ctildeᴴ * Ctilde) *ᵥ x.ofLp)).re =
      ‖WithLp.toLp 2 (Ctilde *ᵥ x.ofLp)‖ ^ 2 := by
    have hcx : star x.ofLp ⬝ᵥ ((Ctildeᴴ * Ctilde) *ᵥ x.ofLp) =
        star (Ctilde *ᵥ x.ofLp) ⬝ᵥ (Ctilde *ᵥ x.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [hcx, re_star_dotProduct_self_eq_norm_sq]
  change 0 ≤ (star x.ofLp ⬝ᵥ ((σ • (D * D)) *ᵥ x.ofLp)).re -
      (star x.ofLp ⬝ᵥ ((Ctildeᴴ * Ctilde) *ᵥ x.ofLp)).re at hq
  rw [h1, h2] at hq
  calc ‖WithLp.toLp 2 (Ctilde *ᵥ x.ofLp)‖ ^ 2
      ≤ σ * ‖Dx‖ ^ 2 := sub_nonneg.mp hq
    _ = (Real.sqrt σ * ‖Dx‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hσ.le]

private lemma one_block_bt_bound_of_svd {k m l : ℕ} {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : ‖z‖ = 1)
    (Ahat : Matrix (Fin k) (Fin k) ℂ)
    (Bhat : Matrix (Fin k) (Fin m) ℂ)
    (Chat : Matrix (Fin l) (Fin k) ℂ)
    (Umat Vmat : Matrix (Fin k) (Fin k) ℂ) (s₀ : Fin k → ℝ)
    (hUU : Umat * Umatᴴ = 1) (hUU' : Umatᴴ * Umat = 1)
    (hVV : Vmat * Vmatᴴ = 1) (hVV' : Vmatᴴ * Vmat = 1)
    (hs₀_nonneg : ∀ i : Fin k, 0 ≤ s₀ i)
    (hAhat : Ahat = Umat * Matrix.diagonal (fun i ↦ (s₀ i : ℂ)) * Vmatᴴ)
    (hzA : IsUnit (z • (1 : Matrix (Fin k) (Fin k) ℂ) - Ahat))
    (hPc : (σ • (1 : Matrix (Fin k) (Fin k) ℂ) -
      Ahat * (σ • 1) * Ahatᴴ - Bhat * Bhatᴴ).PosSemidef)
    (hPo : (σ • (1 : Matrix (Fin k) (Fin k) ℂ) -
      Ahatᴴ * (σ • 1) * Ahat - Chatᴴ * Chat).PosSemidef)
    (y : EuclideanSpace ℂ (Fin m)) :
    ‖WithLp.toLp 2 ((Chat * (z • (1 : Matrix (Fin k) (Fin k) ℂ) - Ahat)⁻¹ * Bhat) *ᵥ y.ofLp)‖ ≤
      (2 * σ) * ‖y‖ := by
  let S : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i ↦ (s₀ i : ℂ))
  have hAhatS : Ahat = Umat * S * Vmatᴴ := hAhat
  have hS_conj : Sᴴ = S := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [S]
    · simp [S, hij, Ne.symm hij]
  have hPc₁ : (σ • (1 : Matrix (Fin k) (Fin k) ℂ) - Ahat * (σ • 1) * Ahatᴴ).PosSemidef := by
    have hsum := hPc.add (Matrix.posSemidef_self_mul_conjTranspose Bhat)
    simpa [sub_add_cancel] using hsum
  have hPcU :
      (Umatᴴ * (σ • (1 : Matrix (Fin k) (Fin k) ℂ) - Ahat * (σ • 1) * Ahatᴴ) * Umat).PosSemidef :=
    hPc₁.conjTranspose_mul_mul_same Umat
  have hPcU_eq : Umatᴴ * (σ • (1 : Matrix (Fin k) (Fin k) ℂ) - Ahat * (σ • 1) * Ahatᴴ) * Umat =
      Matrix.diagonal (fun i ↦ ((σ * (1 - s₀ i ^ 2) : ℝ) : ℂ)) := by
    have hA_term : Umatᴴ * (Ahat * (σ • (1 : Matrix (Fin k) (Fin k) ℂ)) * Ahatᴴ) * Umat =
        S * (σ • 1) * S := by
      calc Umatᴴ * (Ahat * (σ • (1 : Matrix (Fin k) (Fin k) ℂ)) * Ahatᴴ) * Umat
          = (Umatᴴ * Umat) * S * (Vmatᴴ * (σ • (1 : Matrix (Fin k) (Fin k) ℂ)) * Vmat) *
              Sᴴ * (Umatᴴ * Umat) := by
            rw [hAhatS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
        _ = S * (σ • 1) * S := by
            rw [hUU', hS_conj, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul,
              Matrix.mul_one, Matrix.smul_mul, hVV']
    have h1 : Umatᴴ * (σ • (1 : Matrix (Fin k) (Fin k) ℂ)) * Umat = σ • 1 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, hA_term]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [S]; ring
    · simp [S, hij]
  rw [hPcU_eq] at hPcU
  have hs_le_one_sq : ∀ i : Fin k, 0 ≤ 1 - s₀ i ^ 2 := by
    intro i
    have hdiag := hPcU.diag_nonneg (i := i)
    rw [Matrix.diagonal_apply_eq, Complex.nonneg_iff] at hdiag
    exact nonneg_of_mul_nonneg_right hdiag.1 hσ
  have hs₀_le_one : ∀ i : Fin k, s₀ i ≤ 1 := fun i ↦ by nlinarith [hs_le_one_sq i, hs₀_nonneg i]
  let d : Fin k → ℝ := fun i ↦ Real.sqrt (1 - s₀ i ^ 2)
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hDD_eq : σ • (D * D) = Matrix.diagonal (fun i ↦ ((σ * (1 - s₀ i ^ 2) : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, d, Matrix.diagonal_mul_diagonal, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, Complex.real_smul]
      exact_mod_cast congrArg (σ * ·) (Real.mul_self_sqrt (hs_le_one_sq i))
    · simp [D, hij]
  let Btilde : Matrix (Fin k) (Fin m) ℂ := Umatᴴ * Bhat
  let Ctilde : Matrix (Fin l) (Fin k) ℂ := Chat * Vmat
  have hBtilde_psd : (σ • (D * D) - Btilde * Btildeᴴ).PosSemidef := by
    have hconj := hPc.conjTranspose_mul_mul_same Umat
    have heq : Umatᴴ * (σ • (1 : Matrix (Fin k) (Fin k) ℂ) - Ahat * (σ • 1) * Ahatᴴ -
        Bhat * Bhatᴴ) * Umat = σ • (D * D) - Btilde * Btildeᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hPcU_eq, ← hDD_eq]
      simp only [Btilde, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rwa [heq] at hconj
  have hCtilde_psd : (σ • (D * D) - Ctildeᴴ * Ctilde).PosSemidef := by
    have hconj := hPo.conjTranspose_mul_mul_same Vmat
    have hPo_eq : Vmatᴴ * (σ • (1 : Matrix (Fin k) (Fin k) ℂ) - Ahatᴴ * (σ • 1) * Ahat) * Vmat =
        σ • (D * D) := by
      have hA_term : Vmatᴴ * (Ahatᴴ * (σ • 1) * Ahat) * Vmat = S * (σ • 1) * S := by
        rw [hAhatS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, smul_mul_assoc, Matrix.mul_one]
        have hassoc : Vmatᴴ * (Vmat * (Sᴴ * Umatᴴ) * (Umat * S * Vmatᴴ)) * Vmat =
            (Vmatᴴ * Vmat) * Sᴴ * (Umatᴴ * Umat) * S * (Vmatᴴ * Vmat) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hVV', hUU', hS_conj, Matrix.one_mul, Matrix.mul_one, mul_smul_comm,
          Matrix.mul_one, smul_mul_assoc]
      have h1 : Vmatᴴ * (σ • (1 : Matrix (Fin k) (Fin k) ℂ)) * Vmat = σ • 1 := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVV']
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, hA_term, hDD_eq]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [S]; ring
      · simp [S, hij]
    have heq : Vmatᴴ * (σ • (1 : Matrix (Fin k) (Fin k) ℂ) - Ahatᴴ * (σ • 1) * Ahat -
        Chatᴴ * Chat) * Vmat = σ • (D * D) - Ctildeᴴ * Ctilde := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hPo_eq]
      simp only [Ctilde, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rwa [heq] at hconj
  obtain ⟨u, hDu_eq, hu_bound⟩ := diag_factor_of_lyap_ctrl s₀ Btilde hσ hBtilde_psd y
  let x : EuclideanSpace ℂ (Fin k) :=
    WithLp.toLp 2 ((Vmatᴴ * (z • 1 - Ahat)⁻¹ * Bhat) *ᵥ y.ofLp)
  let W₀ : Matrix (Fin k) (Fin k) ℂ := z • (Umatᴴ * Vmat)
  have hzz : star z * z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hW₀_unitary : W₀ᴴ * W₀ = 1 := by
    calc W₀ᴴ * W₀
        = (star z • (Vmatᴴ * Umat)) * (z • (Umatᴴ * Vmat)) := by
          simp [W₀, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
      _ = (star z * z) • (Vmatᴴ * (Umat * Umatᴴ) * Vmat) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hzz, one_smul, hUU, Matrix.mul_one, hVV']
  have hzAdet := (Matrix.isUnit_iff_isUnit_det _).mp hzA
  have hW₀x : WithLp.toLp 2 (W₀ *ᵥ x.ofLp) =
      WithLp.toLp 2 (S *ᵥ x.ofLp) + WithLp.toLp 2 (D *ᵥ u.ofLp) := by
    rw [hDu_eq]
    have hW₀_sub_S : W₀ - S = Umatᴴ * (z • 1 - Ahat) * Vmat := by
      symm
      calc Umatᴴ * (z • 1 - Ahat) * Vmat
          = z • (Umatᴴ * Vmat) - (Umatᴴ * Umat) * S * (Vmatᴴ * Vmat) := by
            rw [hAhatS, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
              Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = W₀ - S := by rw [hUU', hVV', Matrix.one_mul, Matrix.mul_one]
    have hvec : (W₀ - S) *ᵥ x.ofLp = Btilde *ᵥ y.ofLp := by
      calc (W₀ - S) *ᵥ x.ofLp
          = (Umatᴴ * (z • 1 - Ahat) * Vmat * (Vmatᴴ * (z • 1 - Ahat)⁻¹ * Bhat)) *ᵥ y.ofLp := by
            rw [hW₀_sub_S]
            dsimp only [x]
            rw [Matrix.mulVec_mulVec]
        _ = (Umatᴴ * ((z • 1 - Ahat) * (z • 1 - Ahat)⁻¹) * Bhat) *ᵥ y.ofLp := by
            have hassoc : Umatᴴ * (z • 1 - Ahat) * Vmat * (Vmatᴴ * (z • 1 - Ahat)⁻¹ * Bhat) =
                Umatᴴ * (z • 1 - Ahat) * (Vmat * Vmatᴴ) * (z • 1 - Ahat)⁻¹ * Bhat := by
              simp only [Matrix.mul_assoc]
            rw [hassoc, hVV, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Btilde *ᵥ y.ofLp := by
            rw [Matrix.mul_nonsing_inv _ hzAdet, Matrix.mul_one]
    ext i
    have hi := congrFun hvec i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, sub_eq_iff_eq_add] at hi
    simpa only [WithLp.ofLp_add, WithLp.ofLp_toLp, Pi.add_apply, add_comm] using hi
  have hDx_bound :=
    norm_diag_mulVec_le_two_mul_of_unitary s₀ hs₀_nonneg hs₀_le_one hW₀_unitary x u hW₀x
  have hCx_bound := norm_mulVec_le_sqrt_mul_diag_of_psd d Ctilde hσ hCtilde_psd x
  have hout_eq : WithLp.toLp 2 ((Chat * (z • 1 - Ahat)⁻¹ * Bhat) *ᵥ y.ofLp) =
      WithLp.toLp 2 (Ctilde *ᵥ x.ofLp) := by
    congr 1
    calc (Chat * (z • 1 - Ahat)⁻¹ * Bhat) *ᵥ y.ofLp
        = (Chat * (Vmat * Vmatᴴ) * (z • 1 - Ahat)⁻¹ * Bhat) *ᵥ y.ofLp := by
          rw [hVV, Matrix.mul_one]
      _ = (Ctilde * (Vmatᴴ * (z • 1 - Ahat)⁻¹ * Bhat)) *ᵥ y.ofLp := by
          simp only [Ctilde, Matrix.mul_assoc]
      _ = Ctilde *ᵥ x.ofLp := by rw [← Matrix.mulVec_mulVec]
  rw [hout_eq]
  calc ‖WithLp.toLp 2 (Ctilde *ᵥ x.ofLp)‖
      ≤ Real.sqrt σ * ‖WithLp.toLp 2 (D *ᵥ x.ofLp)‖ := hCx_bound
    _ ≤ Real.sqrt σ * (2 * ‖u‖) :=
        mul_le_mul_of_nonneg_left hDx_bound (Real.sqrt_nonneg σ)
    _ ≤ Real.sqrt σ * (2 * (Real.sqrt σ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu_bound (by norm_num)) (Real.sqrt_nonneg σ)
    _ = 2 * (Real.sqrt σ * Real.sqrt σ) * ‖y‖ := by ring
    _ = (2 * σ) * ‖y‖ := by rw [Real.mul_self_sqrt hσ.le]

/-- Single equal-Hankel-singular-value block bound (Al-Saggaf and Franklin 1987):
if `‖z‖ = 1`, `IsUnit (z I - Â)`, `σ I - Â (σ I) Âᴴ - B̂ B̂ᴴ ⪰ 0`, and
`σ I - Âᴴ (σ I) Â - Ĉᴴ Ĉ ⪰ 0` with `σ > 0`, then `‖Ĉ (z I - Â)⁻¹ B̂‖₂ ≤ 2 σ`. -/
theorem one_block_bt_bound {k m l : ℕ} {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : ‖z‖ = 1)
    (Ahat : Matrix (Fin k) (Fin k) ℂ)
    (Bhat : Matrix (Fin k) (Fin m) ℂ)
    (Chat : Matrix (Fin l) (Fin k) ℂ)
    (hzA : IsUnit (z • (1 : Matrix (Fin k) (Fin k) ℂ) - Ahat))
    (hPc : (σ • (1 : Matrix (Fin k) (Fin k) ℂ) -
      Ahat * (σ • 1) * Ahatᴴ - Bhat * Bhatᴴ).PosSemidef)
    (hPo : (σ • (1 : Matrix (Fin k) (Fin k) ℂ) -
      Ahatᴴ * (σ • 1) * Ahat - Chatᴴ * Chat).PosSemidef) :
    l2OpNorm (Chat * (z • (1 : Matrix (Fin k) (Fin k) ℂ) - Ahat)⁻¹ * Bhat) ≤ 2 * σ := by
  refine l2OpNorm_le_of_mulVec_le _ (by positivity) fun y ↦ ?_
  obtain ⟨U, V, s, hSVD, _⟩ := Matrix.exists_unitary_full_svd Ahat
  obtain ⟨hs_nonneg, _, hAhat_raw⟩ := (Matrix.isUnitaryFullSVD_def Ahat U s V).mp hSVD
  have hUU : (U : Matrix (Fin k) (Fin k) ℂ) * (U : Matrix (Fin k) (Fin k) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem U.2
  have hUU' : (U : Matrix (Fin k) (Fin k) ℂ)ᴴ * (U : Matrix (Fin k) (Fin k) ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem U.2
  have hVV : (V : Matrix (Fin k) (Fin k) ℂ) * (V : Matrix (Fin k) (Fin k) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem V.2
  have hVV' : (V : Matrix (Fin k) (Fin k) ℂ)ᴴ * (V : Matrix (Fin k) (Fin k) ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem V.2
  let s₀ : Fin k → ℝ := fun i ↦ s ⟨i, Nat.lt_min.2 ⟨i.2, i.2⟩⟩
  have hrect : Matrix.rectDiagMatrix (fun i ↦ (s i : ℂ)) =
      Matrix.diagonal (fun i ↦ (s₀ i : ℂ)) := by
    ext i j
    simp only [Matrix.rectDiagMatrix_apply, Matrix.diagonal_apply, s₀]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [hij, hne]
  have hAhat : Ahat = (U : Matrix (Fin k) (Fin k) ℂ) *
      Matrix.diagonal (fun i ↦ (s₀ i : ℂ)) * (V : Matrix (Fin k) (Fin k) ℂ)ᴴ := by
    change Ahat = (U : Matrix (Fin k) (Fin k) ℂ) *
      Matrix.rectDiagMatrix (fun i ↦ (s i : ℂ)) * (V : Matrix (Fin k) (Fin k) ℂ)ᴴ at hAhat_raw
    rwa [hrect] at hAhat_raw
  exact one_block_bt_bound_of_svd hσ hz Ahat Bhat Chat U.1 V.1 s₀
    hUU hUU' hVV hVV' (fun i ↦ hs_nonneg _) hAhat hzA hPc hPo y

/-! ### 4. Inductive discrete-time balanced truncation $\mathcal{H}_\infty$ error bound -/

/-- Discrete-time balanced truncation $\mathcal{H}_\infty$ error bound (Al-Saggaf and Franklin
1987, Proposition 4 of `arXiv:2504.14721v1`): if `A` is complex Schur stable and satisfies the
balanced controllability and observability Lyapunov inequalities with positive Hankel singular
values `σ : Fin (r + k) → ℝ`, then on the unit circle `‖z‖ = 1` the `r`-state truncation
`(A₁₁, B₁, C₁)` satisfies `‖G(z) - G_r(z)‖₂ ≤ 2 ∑_{j=0}^{k-1} σ_{r+j}`. -/
theorem discrete_bt_error_bound {r k m l : ℕ}
    (A : Matrix (Fin (r + k)) (Fin (r + k)) ℂ)
    (B : Matrix (Fin (r + k)) (Fin m) ℂ)
    (C : Matrix (Fin l) (Fin (r + k)) ℂ)
    (σ : Fin (r + k) → ℝ) (hσ : ∀ i, 0 < σ i)
    (hA : IsComplexSchurStable A)
    (hPc : (Matrix.diagonal (fun i ↦ (σ i : ℂ)) -
      A * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Aᴴ - B * Bᴴ).PosSemidef)
    (hPo : (Matrix.diagonal (fun i ↦ (σ i : ℂ)) -
      Aᴴ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * A - Cᴴ * C).PosSemidef)
    {z : ℂ} (hz : ‖z‖ = 1) :
    l2OpNorm (ltiTransferMatrix A B C z -
      ltiTransferMatrix (A.submatrix (Fin.castAdd k) (Fin.castAdd k))
        (B.submatrix (Fin.castAdd k) id) (C.submatrix id (Fin.castAdd k)) z) ≤
      2 * ∑ j : Fin k, σ (Fin.natAdd r j) := by
  induction k with
  | zero =>
    have hA₀ : A.submatrix (Fin.castAdd 0) (Fin.castAdd 0) = A := by ext i j; rfl
    have hB₀ : B.submatrix (Fin.castAdd 0) id = B := by ext i j; rfl
    have hC₀ : C.submatrix id (Fin.castAdd 0) = C := by ext i j; rfl
    rw [hA₀, hB₀, hC₀, sub_self, l2OpNorm_zero]
    simp
  | succ k ih =>
    let e : Fin (r + k) ⊕ Fin 1 ≃ Fin ((r + k) + 1) := finSumFinEquiv
    let A_blk : Matrix (Fin (r + k) ⊕ Fin 1) (Fin (r + k) ⊕ Fin 1) ℂ := A.submatrix e e
    let B_blk : Matrix (Fin (r + k) ⊕ Fin 1) (Fin m) ℂ := B.submatrix e id
    let C_blk : Matrix (Fin l) (Fin (r + k) ⊕ Fin 1) ℂ := C.submatrix id e
    let A_pre : Matrix (Fin (r + k)) (Fin (r + k)) ℂ := A_blk.toBlocks₁₁
    let B_pre : Matrix (Fin (r + k)) (Fin m) ℂ := Matrix.of fun i j ↦ B_blk (Sum.inl i) j
    let C_pre : Matrix (Fin l) (Fin (r + k)) ℂ := Matrix.of fun i j ↦ C_blk i (Sum.inl j)
    let σ_pre : Fin (r + k) → ℝ := fun i ↦ σ (Fin.castAdd 1 i)
    let σ_last : ℝ := σ (Fin.natAdd (r + k) (0 : Fin 1))
    let P₁ : Matrix (Fin (r + k)) (Fin (r + k)) ℂ :=
      Matrix.diagonal (fun i ↦ (σ_pre i : ℂ))
    let P₂ : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.diagonal (fun j ↦ (σ (Fin.natAdd (r + k) j) : ℂ))
    have hP₁_pos : P₁.PosDef := Matrix.PosDef.diagonal fun i ↦ by
      exact_mod_cast hσ _
    have hP₂_pos : P₂.PosDef := Matrix.PosDef.diagonal fun j ↦ by
      exact_mod_cast hσ _
    have hdiag_blk : (Matrix.diagonal (fun i ↦ (σ i : ℂ))).submatrix e e =
        Matrix.fromBlocks P₁ 0 0 P₂ := by
      ext (i | i) (j | j) <;>
        simp [e, P₁, P₂, σ_pre, Matrix.diagonal_apply, Fin.ext_iff] <;> omega
    have hPc_blk : (Matrix.fromBlocks P₁ 0 0 P₂ -
        A_blk * Matrix.fromBlocks P₁ 0 0 P₂ * A_blkᴴ - B_blk * B_blkᴴ).PosSemidef := by
      have hsub := hPc.submatrix e
      have heq : (Matrix.diagonal (fun i ↦ (σ i : ℂ)) -
          A * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Aᴴ - B * Bᴴ).submatrix e e =
          Matrix.fromBlocks P₁ 0 0 P₂ -
            A_blk * Matrix.fromBlocks P₁ 0 0 P₂ * A_blkᴴ - B_blk * B_blkᴴ := by
        change (Matrix.diagonal (fun i ↦ (σ i : ℂ))).submatrix e e -
            (A * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Aᴴ).submatrix e e -
            (B * Bᴴ).submatrix e e = _
        rw [hdiag_blk, Matrix.submatrix_mul _ _ _ _ _ e.bijective,
          Matrix.submatrix_mul _ _ _ _ _ e.bijective, hdiag_blk,
          Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
        rfl
      rwa [heq] at hsub
    have hPo_blk : (Matrix.fromBlocks P₁ 0 0 P₂ -
        A_blkᴴ * Matrix.fromBlocks P₁ 0 0 P₂ * A_blk - C_blkᴴ * C_blk).PosSemidef := by
      have hsub := hPo.submatrix e
      have heq : (Matrix.diagonal (fun i ↦ (σ i : ℂ)) -
          Aᴴ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * A - Cᴴ * C).submatrix e e =
          Matrix.fromBlocks P₁ 0 0 P₂ -
            A_blkᴴ * Matrix.fromBlocks P₁ 0 0 P₂ * A_blk - C_blkᴴ * C_blk := by
        change (Matrix.diagonal (fun i ↦ (σ i : ℂ))).submatrix e e -
            (Aᴴ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * A).submatrix e e -
            (Cᴴ * C).submatrix e e = _
        rw [hdiag_blk, Matrix.submatrix_mul _ _ _ _ _ e.bijective,
          Matrix.submatrix_mul _ _ _ _ _ e.bijective, hdiag_blk,
          Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
        rfl
      rwa [heq] at hsub
    have hA_blk_stable : IsComplexSchurStable A_blk :=
      (isComplexSchurStable_submatrix_equiv e A).mpr hA
    have hPo_blk₁ : (Matrix.fromBlocks P₁ 0 0 P₂ -
        A_blkᴴ * Matrix.fromBlocks P₁ 0 0 P₂ * A_blk).PosSemidef := by
      simpa [sub_add_cancel] using hPo_blk.add (Matrix.posSemidef_conjTranspose_mul_self C_blk)
    have hA_pre_stable : IsComplexSchurStable A_pre :=
      isComplexSchurStable_topLeft_of_lyapunov A_blk hA_blk_stable hP₁_pos hP₂_pos hPo_blk₁
    have hPc_pre : (Matrix.diagonal (fun i ↦ (σ_pre i : ℂ)) -
        A_pre * Matrix.diagonal (fun i ↦ (σ_pre i : ℂ)) * A_preᴴ - B_pre * B_preᴴ).PosSemidef :=
      posSemidef_topLeft_lyapunov_ctrl A_blk B_blk hP₂_pos.posSemidef hPc_blk
    have hPo_pre : (Matrix.diagonal (fun i ↦ (σ_pre i : ℂ)) -
        A_preᴴ * Matrix.diagonal (fun i ↦ (σ_pre i : ℂ)) * A_pre - C_preᴴ * C_pre).PosSemidef :=
      posSemidef_topLeft_lyapunov_obs A_blk C_blk hP₂_pos.posSemidef hPo_blk
    have hz_ge : 1 ≤ ‖z‖ := le_of_eq hz.symm
    have hzA_blk :
        IsUnit (z • (1 : Matrix (Fin (r + k) ⊕ Fin 1) (Fin (r + k) ⊕ Fin 1) ℂ) - A_blk) :=
      hA_blk_stable.isUnit_smul_one_sub hz_ge
    have hzA_pre : IsUnit (z • (1 : Matrix (Fin (r + k)) (Fin (r + k)) ℂ) - A_pre) :=
      hA_pre_stable.isUnit_smul_one_sub hz_ge
    have hP₂_smul : P₂ = (σ_last : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [P₂, σ_last]
    have hstep_pc := posSemidef_schur_lyapunov_ctrl A_blk B_blk hz hzA_pre hPc_blk
    have hstep_po := posSemidef_schur_lyapunov_obs A_blk C_blk hz hzA_pre hPo_blk
    rw [hP₂_smul] at hstep_pc hstep_po
    have hstep_bound : l2OpNorm (ltiTransferMatrix A_blk B_blk C_blk z -
        ltiTransferMatrix A_pre B_pre C_pre z) ≤ 2 * σ_last := by
      rw [ltiTransferMatrix_sub_topLeft A_blk B_blk C_blk z hzA_blk hzA_pre]
      exact one_block_bt_bound (hσ _) hz (schurAhat A_blk z) (schurBhat A_blk B_blk z)
        (schurChat A_blk C_blk z) (isUnit_smul_sub_schurAhat A_blk z hzA_blk hzA_pre)
        hstep_pc hstep_po
    have hpre_subA : A_pre.submatrix (Fin.castAdd k) (Fin.castAdd k) =
        A.submatrix (Fin.castAdd (k + 1)) (Fin.castAdd (k + 1)) := by
      ext i j; rfl
    have hpre_subB : B_pre.submatrix (Fin.castAdd k) id = B.submatrix (Fin.castAdd (k + 1)) id := by
      ext i j; rfl
    have hpre_subC : C_pre.submatrix id (Fin.castAdd k) = C.submatrix id (Fin.castAdd (k + 1)) := by
      ext i j; rfl
    have hih := ih A_pre B_pre C_pre σ_pre (fun i ↦ hσ _) hA_pre_stable hPc_pre hPo_pre
    rw [hpre_subA, hpre_subB, hpre_subC] at hih
    have hG_eq : ltiTransferMatrix A B C z = ltiTransferMatrix A_blk B_blk C_blk z :=
      (ltiTransferMatrix_submatrix_equiv e A B C z).symm
    have hsplit : ltiTransferMatrix A B C z -
        ltiTransferMatrix (A.submatrix (Fin.castAdd (k + 1)) (Fin.castAdd (k + 1)))
          (B.submatrix (Fin.castAdd (k + 1)) id) (C.submatrix id (Fin.castAdd (k + 1))) z =
        (ltiTransferMatrix A_blk B_blk C_blk z - ltiTransferMatrix A_pre B_pre C_pre z) +
          (ltiTransferMatrix A_pre B_pre C_pre z -
            ltiTransferMatrix (A.submatrix (Fin.castAdd (k + 1)) (Fin.castAdd (k + 1)))
              (B.submatrix (Fin.castAdd (k + 1)) id)
              (C.submatrix id (Fin.castAdd (k + 1))) z) := by
      rw [hG_eq]
      abel
    have hsum_eq : ∑ j : Fin (k + 1), σ (Fin.natAdd r j) =
        (∑ j : Fin k, σ_pre (Fin.natAdd r j)) + σ_last := by
      rw [Fin.sum_univ_castSucc]
      congr 1
    rw [hsplit, hsum_eq]
    calc l2OpNorm ((ltiTransferMatrix A_blk B_blk C_blk z -
            ltiTransferMatrix A_pre B_pre C_pre z) +
          (ltiTransferMatrix A_pre B_pre C_pre z -
            ltiTransferMatrix (A.submatrix (Fin.castAdd (k + 1)) (Fin.castAdd (k + 1)))
              (B.submatrix (Fin.castAdd (k + 1)) id)
              (C.submatrix id (Fin.castAdd (k + 1))) z))
        ≤ l2OpNorm (ltiTransferMatrix A_blk B_blk C_blk z -
            ltiTransferMatrix A_pre B_pre C_pre z) +
          l2OpNorm (ltiTransferMatrix A_pre B_pre C_pre z -
            ltiTransferMatrix (A.submatrix (Fin.castAdd (k + 1)) (Fin.castAdd (k + 1)))
              (B.submatrix (Fin.castAdd (k + 1)) id)
              (C.submatrix id (Fin.castAdd (k + 1))) z) := l2OpNorm_add_le _ _
      _ ≤ 2 * σ_last + 2 * ∑ j : Fin k, σ_pre (Fin.natAdd r j) := add_le_add hstep_bound hih
      _ = 2 * ((∑ j : Fin k, σ_pre (Fin.natAdd r j)) + σ_last) := by ring

/-- Operator-norm form of `discrete_bt_error_bound` stated directly in terms of
`Matrix.toEuclideanLin.toContinuousLinearMap`. -/
theorem discrete_bt_error_bound_opNorm {r k m l : ℕ}
    (A : Matrix (Fin (r + k)) (Fin (r + k)) ℂ)
    (B : Matrix (Fin (r + k)) (Fin m) ℂ)
    (C : Matrix (Fin l) (Fin (r + k)) ℂ)
    (σ : Fin (r + k) → ℝ) (hσ : ∀ i, 0 < σ i)
    (hA : IsComplexSchurStable A)
    (hPc : (Matrix.diagonal (fun i ↦ (σ i : ℂ)) -
      A * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Aᴴ - B * Bᴴ).PosSemidef)
    (hPo : (Matrix.diagonal (fun i ↦ (σ i : ℂ)) -
      Aᴴ * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * A - Cᴴ * C).PosSemidef)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖LinearMap.toContinuousLinearMap
        (ltiTransferMatrix A B C z -
          ltiTransferMatrix (A.submatrix (Fin.castAdd k) (Fin.castAdd k))
            (B.submatrix (Fin.castAdd k) id)
            (C.submatrix id (Fin.castAdd k)) z).toEuclideanLin‖ ≤
      2 * ∑ j : Fin k, σ (Fin.natAdd r j) :=
  discrete_bt_error_bound A B C σ hσ hA hPc hPo hz

end Papers.arxiv_2504_14721
