module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Trifonov, Ivan Oseledets,
   Ekaterina Muravleva, "Spectral Analysis of the Weighted Frobenius Objective",
   arXiv:2509.16783v1, https://arxiv.org/abs/2509.16783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedFrobenius
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Matrix.PosDef
import PaperLib.Analysis.Matrix.OperatorNormFrobenius

/-!
# Frobenius Preconditioning Objectives, SPD Eigendecomposition, and Spectral Decomposition

This module formalizes the unweighted and weighted Frobenius preconditioning objectives, their
identifications with `Matrix.colWeightedFrobeniusNormSq`, the real orthogonal eigendecomposition
and spectral condition-number interface for symmetric positive definite (SPD) matrices, and the
spectral error-energy decomposition from Sections 1–2 of Vladislav Trifonov, Ivan Oseledets, and
Ekaterina Muravleva, *Spectral Analysis of the Weighted Frobenius Objective* (`arXiv:2509.16783v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2509_16783`:

- `unweightedFrobeniusObjective`, `unweightedFrobeniusObjective_def`,
  `unweightedFrobeniusObjective_self`, `unweightedFrobeniusObjective_nonneg`,
  `unweightedFrobeniusObjective_comm`, `unweightedFrobeniusObjective_eq_sum_sq`,
  `unweightedFrobeniusObjective_eq_colWeightedFrobeniusNormSq`:
  the unweighted Frobenius objective `‖P - A‖_F ^ 2`, its entrywise expansion, and its
  identification with `Matrix.colWeightedFrobeniusNormSq 1 (P - A)`.
- `weightedFrobeniusObjective`, `weightedFrobeniusObjective_def`,
  `weightedFrobeniusObjective_self`, `weightedFrobeniusObjective_nonneg`,
  `weightedFrobeniusObjective_eq_sub_one`,
  `weightedFrobeniusObjective_eq_colWeightedFrobeniusNormSq`:
  the weighted Frobenius objective `‖(P - A) * A⁻¹‖_F ^ 2` and its identification with
  `Matrix.colWeightedFrobeniusNormSq (A⁻¹ * A⁻¹) (P - A)` for symmetric `A`.
- `modalErrorEnergy`, `modalErrorEnergy_def`, `modalErrorEnergy_nonneg`,
  `modalErrorEnergy_zero`, `modalErrorEnergy_neg`, `modalErrorEnergy_smul`,
  `sum_modalErrorEnergy_eq_frobenius_norm_sq`:
  column-wise modal error energy `a_j = ∑ i, |(Qᵀ * E * Q) i j| ^ 2` and Parseval identity.
- `exists_orthogonal_diagonal_of_posDef`, `pos_of_orthogonal_diagonal_eq_posDef`,
  `inv_eq_of_orthogonal_diagonal`, `lam_le_maxEigenvalue_of_orthogonal_diagonal`,
  `minEigenvalue_le_lam_of_orthogonal_diagonal`,
  `maxEigenvalue_eq_last_of_orthogonal_diagonal`,
  `minEigenvalue_eq_zero_of_orthogonal_diagonal`,
  `spectralCond_eq_last_div_zero_of_orthogonal_diagonal`:
  SPD orthogonal diagonalization, positivity and inversion in eigen-coordinates, and extremal
  eigenvalue and spectral condition-number identifications.
- `unweightedFrobeniusObjective_eq_sum_modalErrorEnergy`,
  `weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq`,
  `spectral_decomposition_objectives`, `exists_spectral_decomposition_of_posDef`:
  spectral decomposition of the unweighted and weighted Frobenius objectives.

## Source correspondence

- `IEEE-conference-template-062824.tex`:
  - Section 1, Eq. (1) (`IEEE-conference-template-062824.tex:77-80`):
    `unweightedFrobeniusObjective`.
  - Section 1, Eq. (2) (`IEEE-conference-template-062824.tex:84-87`):
    `weightedFrobeniusObjective`.
  - Section 2, Lemma 2.1 ("Spectral decomposition",
    `IEEE-conference-template-062824.tex:99-130`): `modalErrorEnergy`,
    `unweightedFrobeniusObjective_eq_sum_modalErrorEnergy`,
    `weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq`,
    `spectral_decomposition_objectives`, `exists_spectral_decomposition_of_posDef`.
-/

public section

namespace Papers.arxiv_2509_16783

open Matrix

/-! ### 1. Unweighted and Weighted Frobenius Objectives -/

section Objectives

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The unweighted Frobenius approximation objective `‖P - A‖_F ^ 2` between real matrices
`P` and `A`. -/
noncomputable def unweightedFrobeniusObjective {m n : Type*} [Fintype m] [Fintype n]
    (P A : Matrix m n ℝ) : ℝ :=
  ‖P - A‖ ^ 2

/-- Definitional unfolding of `unweightedFrobeniusObjective`. -/
theorem unweightedFrobeniusObjective_def {m n : Type*} [Fintype m] [Fintype n]
    (P A : Matrix m n ℝ) :
    unweightedFrobeniusObjective P A = ‖P - A‖ ^ 2 := by
  rfl

/-- The unweighted Frobenius objective vanishes when `P = A`. -/
@[simp, grind =]
theorem unweightedFrobeniusObjective_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    unweightedFrobeniusObjective A A = 0 := by
  rw [unweightedFrobeniusObjective_def, sub_self, norm_zero, sq, mul_zero]

/-- The unweighted Frobenius objective is always nonnegative. -/
theorem unweightedFrobeniusObjective_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (P A : Matrix m n ℝ) :
    0 ≤ unweightedFrobeniusObjective P A :=
  sq_nonneg _

/-- Symmetry of `unweightedFrobeniusObjective` in its two matrix arguments. -/
theorem unweightedFrobeniusObjective_comm {m n : Type*} [Fintype m] [Fintype n]
    (P A : Matrix m n ℝ) :
    unweightedFrobeniusObjective P A = unweightedFrobeniusObjective A P := by
  rw [unweightedFrobeniusObjective_def, unweightedFrobeniusObjective_def, norm_sub_rev]

/-- Entrywise sum-of-squares formula for `unweightedFrobeniusObjective`. -/
theorem unweightedFrobeniusObjective_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (P A : Matrix m n ℝ) :
    unweightedFrobeniusObjective P A = ∑ i : m, ∑ j : n, (P i j - A i j) ^ 2 := by
  rw [unweightedFrobeniusObjective_def, frobenius_norm_sq_eq_sum_sq]
  rfl

/-- Identification of `unweightedFrobeniusObjective` with the identity-weighted column Frobenius
squared norm `Matrix.colWeightedFrobeniusNormSq 1 (P - A)`. -/
theorem unweightedFrobeniusObjective_eq_colWeightedFrobeniusNormSq {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (P A : Matrix m n ℝ) :
    unweightedFrobeniusObjective P A =
      Matrix.colWeightedFrobeniusNormSq (1 : Matrix n n ℝ) (P - A) := by
  rw [unweightedFrobeniusObjective_eq_sum_sq, Matrix.colWeightedFrobeniusNormSq_one]
  rfl

/-- The right-preconditioned weighted Frobenius approximation objective `‖(P - A) * A⁻¹‖_F ^ 2`
between square real matrices `P` and `A`. -/
noncomputable def weightedFrobeniusObjective {n : Type*} [Fintype n] [DecidableEq n]
    (P A : Matrix n n ℝ) : ℝ :=
  ‖(P - A) * A⁻¹‖ ^ 2

/-- Definitional unfolding of `weightedFrobeniusObjective`. -/
theorem weightedFrobeniusObjective_def {n : Type*} [Fintype n] [DecidableEq n]
    (P A : Matrix n n ℝ) :
    weightedFrobeniusObjective P A = ‖(P - A) * A⁻¹‖ ^ 2 := by
  rfl

/-- The weighted Frobenius objective vanishes when `P = A`. -/
@[simp, grind =]
theorem weightedFrobeniusObjective_self {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    weightedFrobeniusObjective A A = 0 := by
  rw [weightedFrobeniusObjective_def, sub_self, Matrix.zero_mul, norm_zero, sq, mul_zero]

/-- The weighted Frobenius objective is always nonnegative. -/
theorem weightedFrobeniusObjective_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (P A : Matrix n n ℝ) :
    0 ≤ weightedFrobeniusObjective P A :=
  sq_nonneg _

/-- For an invertible matrix `A`, `weightedFrobeniusObjective P A = ‖P * A⁻¹ - 1‖_F ^ 2`. -/
theorem weightedFrobeniusObjective_eq_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℝ} (hA : IsUnit A) :
    weightedFrobeniusObjective P A = ‖P * A⁻¹ - 1‖ ^ 2 := by
  rw [weightedFrobeniusObjective_def, sub_mul,
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]

/-- For a symmetric matrix `A`, `weightedFrobeniusObjective P A` coincides with the column-weighted
Frobenius squared norm `Matrix.colWeightedFrobeniusNormSq (A⁻¹ * A⁻¹) (P - A)`. -/
theorem weightedFrobeniusObjective_eq_colWeightedFrobeniusNormSq {n : Type*} [Fintype n]
    [DecidableEq n] {P A : Matrix n n ℝ} (hA : A.IsSymm) :
    weightedFrobeniusObjective P A =
      Matrix.colWeightedFrobeniusNormSq (A⁻¹ * A⁻¹) (P - A) := by
  have h1 :
      weightedFrobeniusObjective P A =
        Matrix.colWeightedFrobeniusNormSq (1 : Matrix n n ℝ) ((P - A) * A⁻¹) := by
    rw [weightedFrobeniusObjective_def, frobenius_norm_sq_eq_sum_sq,
      Matrix.colWeightedFrobeniusNormSq_one]
  rw [h1, Matrix.colWeightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusInner_def,
    Matrix.colWeightedFrobeniusNormSq_def, Matrix.colWeightedFrobeniusInner_def,
    Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hA.eq]
  simp only [Matrix.mul_assoc]

end Objectives

/-! ### 2. Modal Error Energy and Orthogonal Parseval Identity -/

section ModalErrorEnergy

/-- The `j`-th modal error energy `∑ i, |(Qᵀ * E * Q) i j| ^ 2` of an error matrix `E` in the
coordinate frame defined by the columns of `Q`. -/
noncomputable def modalErrorEnergy {ι : Type*} [Fintype ι] (Q E : Matrix ι ι ℝ) (j : ι) : ℝ :=
  ∑ i : ι, |(Qᵀ * E * Q) i j| ^ 2

/-- Definitional unfolding of `modalErrorEnergy`. -/
theorem modalErrorEnergy_def {ι : Type*} [Fintype ι] (Q E : Matrix ι ι ℝ) (j : ι) :
    modalErrorEnergy Q E j = ∑ i : ι, |(Qᵀ * E * Q) i j| ^ 2 := by
  rfl

/-- Every modal error energy `modalErrorEnergy Q E j` is nonnegative. -/
theorem modalErrorEnergy_nonneg {ι : Type*} [Fintype ι] (Q E : Matrix ι ι ℝ) (j : ι) :
    0 ≤ modalErrorEnergy Q E j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The modal error energy of the zero error matrix vanishes. -/
@[simp, grind =]
theorem modalErrorEnergy_zero {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (j : ι) :
    modalErrorEnergy Q 0 j = 0 := by
  simp [modalErrorEnergy_def]

/-- Negating the error matrix preserves each modal error energy. -/
theorem modalErrorEnergy_neg {ι : Type*} [Fintype ι] (Q E : Matrix ι ι ℝ) (j : ι) :
    modalErrorEnergy Q (-E) j = modalErrorEnergy Q E j := by
  simp [modalErrorEnergy_def]

/-- Scalar multiplication scales each modal error energy by the square of the scalar. -/
theorem modalErrorEnergy_smul {ι : Type*} [Fintype ι] (c : ℝ) (Q E : Matrix ι ι ℝ) (j : ι) :
    modalErrorEnergy Q (c • E) j = c ^ 2 * modalErrorEnergy Q E j := by
  simp only [modalErrorEnergy_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    sq_abs, mul_pow, Finset.mul_sum]

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- Orthogonal Parseval identity: for `Q ∈ Matrix.orthogonalGroup ι ℝ`, the sum of modal error
energies `∑ j, modalErrorEnergy Q E j` equals `‖E‖_F ^ 2`. -/
theorem sum_modalErrorEnergy_eq_frobenius_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (E : Matrix ι ι ℝ) :
    ∑ j : ι, modalErrorEnergy Q E j = ‖E‖ ^ 2 := by
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup ι ℝ := transpose_mem_unitaryGroup_iff.mpr hQ
  have hnorm : ‖Qᵀ * E * Q‖ = ‖E‖ := by
    rw [Matrix.mul_assoc, frobenius_norm_unitary_mul ⟨Qᵀ, hQt⟩ (E * Q),
      frobenius_norm_mul_unitary E ⟨Q, hQ⟩]
  rw [← hnorm, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [modalErrorEnergy_def, sq_abs]

end Frobenius

end ModalErrorEnergy

/-! ### 3. Real SPD Orthogonal Eigendecomposition and Spectral Conditioning -/

section SPDSpectrum

/-- Every real symmetric positive definite matrix `A : Matrix (Fin n) (Fin n) ℝ` admits an
orthogonal eigendecomposition `A = Q * Matrix.diagonal lam * Qᵀ` with monotone strictly positive
eigenvalues `lam : Fin n → ℝ`. -/
theorem exists_orthogonal_diagonal_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ Monotone lam ∧ (∀ j, 0 < lam j) ∧
        A = Q * Matrix.diagonal lam * Qᵀ := by
  let hH : A.IsHermitian := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let τ : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)
  let σ : Fin n ≃ Fin n := τ.trans e
  let Q : Matrix (Fin n) (Fin n) ℝ := U.submatrix id σ
  let lam : Fin n → ℝ := fun j ↦ hH.eigenvalues₀ (τ j)
  have hU_mul : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    calc
      (Q * Qᵀ) i j = ∑ k : Fin n, U i (σ k) * U j (σ k) := by
            simp [Q, Matrix.mul_apply]
      _ = ∑ k' : Fin n, U i k' * U j k' :=
            Fintype.sum_equiv σ _ (fun k' ↦ U i k' * U j k') (fun _ ↦ rfl)
      _ = (U * Uᵀ) i j := by simp [Matrix.mul_apply]
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by rw [hU_mul]
  have hlam_mono : Monotone lam := by
    intro i j hij
    apply hH.eigenvalues₀_antitone
    simpa only [τ, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.le_def,
      Fin.val_cast] using Fin.rev_le_rev.mpr hij
  have hlam_eq : ∀ j : Fin n, lam j = hH.eigenvalues (σ j) := fun j ↦ by
    simp only [lam, σ, Equiv.trans_apply, IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
  have hlam_pos : ∀ j : Fin n, 0 < lam j := fun j ↦ by
    rw [hlam_eq j]
    exact hA.eigenvalues_pos (σ j)
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hH.spectral_theorem
  have hEig : A = Q * Matrix.diagonal lam * Qᵀ := by
    rw [hspec]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Q, Matrix.submatrix_apply, id_eq, hlam_eq]
    symm
    exact Fintype.sum_equiv σ _
      (fun k' ↦ U i k' * hH.eigenvalues k' * U j k') (fun _ ↦ rfl)
  exact ⟨Q, lam, hQ_orth, hlam_mono, hlam_pos, hEig⟩

/-- In any orthogonal eigendecomposition `A = Q * Matrix.diagonal lam * Qᵀ` of an SPD matrix
`A`, every eigenvalue `lam j` is strictly positive. -/
theorem pos_of_orthogonal_diagonal_eq_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q : Matrix ι ι ℝ} (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    {lam : ι → ℝ} (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (j : ι) :
    0 < lam j := by
  have hQ_unit : IsUnit Q :=
    ⟨⟨Q, Qᵀ, (mem_orthogonalGroup_iff ι ℝ).mp hQ, (mem_orthogonalGroup_iff' ι ℝ).mp hQ⟩, rfl⟩
  have hdiag : star Q * A * Q = Matrix.diagonal lam := by
    calc
      star Q * A * Q = Qᵀ * (Q * Matrix.diagonal lam * Qᵀ) * Q := by
            rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hEig]
      _ = (Qᵀ * Q) * Matrix.diagonal lam * (Qᵀ * Q) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by
            rw [(mem_orthogonalGroup_iff' ι ℝ).mp hQ, Matrix.one_mul, Matrix.mul_one]
  have hPD : (Matrix.diagonal lam).PosDef :=
    hdiag ▸ IsUnit.posDef_star_left_conjugate_iff hQ_unit |>.mpr hA
  exact Matrix.posDef_diagonal_iff.mp hPD j

/-- Inverse of an SPD matrix from an orthogonal eigendecomposition:
`A⁻¹ = Q * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Qᵀ`. -/
theorem inv_eq_of_orthogonal_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q : Matrix ι ι ℝ} (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    {lam : ι → ℝ} (hEig : A = Q * Matrix.diagonal lam * Qᵀ) :
    A⁻¹ = Q * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Qᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  have hdiag : Matrix.diagonal lam * Matrix.diagonal (fun j ↦ (lam j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun j ↦ ?_)
    exact mul_inv_cancel₀ (pos_of_orthogonal_diagonal_eq_posDef hA hQ hEig j).ne'
  calc
    A * (Q * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Qᵀ)
        = (Q * Matrix.diagonal lam * Qᵀ) * (Q * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Qᵀ) := by
            rw [hEig]
    _ = Q * (Matrix.diagonal lam * ((Qᵀ * Q) * Matrix.diagonal (fun j ↦ (lam j)⁻¹))) * Qᵀ := by
            simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal lam * Matrix.diagonal (fun j ↦ (lam j)⁻¹)) * Qᵀ := by
            rw [(mem_orthogonalGroup_iff' ι ℝ).mp hQ, Matrix.one_mul]
    _ = Q * Qᵀ := by rw [hdiag, Matrix.mul_one]
    _ = 1 := (mem_orthogonalGroup_iff ι ℝ).mp hQ

private lemma lam_mem_Icc_minEigenvalue_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q : Matrix ι ι ℝ} (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    {lam : ι → ℝ} (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (j : ι) :
    lam j ∈ Set.Icc hA.isHermitian.isSymm.minEigenvalue hA.isHermitian.isSymm.maxEigenvalue := by
  let v : ι → ℝ := fun i ↦ Q i j
  have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' ι ℝ).mp hQ
  have hv_norm : dotProduct v v = 1 := by
    calc
      dotProduct v v = (Qᵀ * Q) j j := by simp [dotProduct, v, Matrix.mul_apply]
      _ = 1 := by rw [hQtQ, Matrix.one_apply_eq]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, dotProduct_zero] at hv_norm
    exact zero_ne_one hv_norm
  have hQtv : Qᵀ *ᵥ v = Pi.single j (1 : ℝ) := by
    ext k
    have hk := congrFun (congrFun hQtQ k) j
    simpa only [mulVec, dotProduct, v, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hk
  have heig_vec : A *ᵥ v = lam j • v := by
    calc
      A *ᵥ v = (Q * Matrix.diagonal lam * Qᵀ) *ᵥ v := by rw [hEig]
      _ = Q *ᵥ (Matrix.diagonal lam *ᵥ (Qᵀ *ᵥ v)) := by
            simp only [← Matrix.mulVec_mulVec]
      _ = Q *ᵥ (Matrix.diagonal lam *ᵥ Pi.single j (1 : ℝ)) := by rw [hQtv]
      _ = Q *ᵥ Pi.single j (lam j) := by rw [Matrix.diagonal_mulVec_single, mul_one]
      _ = lam j • v := by
            ext i
            simp [v, Matrix.mulVec_single, mul_comm]
  exact hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig_vec

/-- Every eigenvalue `lam j` in an orthogonal eigendecomposition of an SPD matrix `A` is bounded
above by `hA.isHermitian.isSymm.maxEigenvalue`. -/
theorem lam_le_maxEigenvalue_of_orthogonal_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q : Matrix ι ι ℝ} (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    {lam : ι → ℝ} (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (j : ι) :
    lam j ≤ hA.isHermitian.isSymm.maxEigenvalue :=
  (lam_mem_Icc_minEigenvalue_maxEigenvalue hA hQ hEig j).2

/-- Every eigenvalue `lam j` in an orthogonal eigendecomposition of an SPD matrix `A` is bounded
below by `hA.isHermitian.isSymm.minEigenvalue`. -/
theorem minEigenvalue_le_lam_of_orthogonal_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q : Matrix ι ι ℝ} (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    {lam : ι → ℝ} (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (j : ι) :
    hA.isHermitian.isSymm.minEigenvalue ≤ lam j :=
  (lam_mem_Icc_minEigenvalue_maxEigenvalue hA hQ hEig j).1

private lemma dotProduct_orthogonal_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    {lam : ι → ℝ} (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (c : ι → ℝ) :
    dotProduct c c = ∑ j : ι, (Qᵀ *ᵥ c) j ^ 2 ∧
      dotProduct c (A *ᵥ c) = ∑ j : ι, lam j * (Qᵀ *ᵥ c) j ^ 2 := by
  have hQQt : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff ι ℝ).mp hQ
  have hdot_y : dotProduct c c = dotProduct (Qᵀ *ᵥ c) (Qᵀ *ᵥ c) := by
    calc
      dotProduct c c = dotProduct c ((Q * Qᵀ) *ᵥ c) := by rw [hQQt, Matrix.one_mulVec]
      _ = dotProduct c (Q *ᵥ (Qᵀ *ᵥ c)) := by rw [← Matrix.mulVec_mulVec]
      _ = dotProduct (Qᵀ *ᵥ c) (Qᵀ *ᵥ c) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  refine ⟨?_, ?_⟩
  · rw [hdot_y]
    simp only [dotProduct, sq]
  · calc
      dotProduct c (A *ᵥ c)
          = dotProduct c (Q *ᵥ (Matrix.diagonal lam *ᵥ (Qᵀ *ᵥ c))) := by
              rw [hEig, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = dotProduct (Qᵀ *ᵥ c) (Matrix.diagonal lam *ᵥ (Qᵀ *ᵥ c)) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ j : ι, lam j * (Qᵀ *ᵥ c) j ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring

/-- In an orthogonal eigendecomposition of an SPD matrix on `Fin (n + 1)` with monotone
eigenvalues `lam`, `hA.isHermitian.isSymm.maxEigenvalue = lam (Fin.last n)`. -/
theorem maxEigenvalue_eq_last_of_orthogonal_diagonal {n : ℕ}
    {A Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.PosDef)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) {lam : Fin (n + 1) → ℝ}
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (hmono : Monotone lam) :
    hA.isHermitian.isSymm.maxEigenvalue = lam (Fin.last n) := by
  refine le_antisymm ?_ (lam_le_maxEigenvalue_of_orthogonal_diagonal hA hQ hEig (Fin.last n))
  refine hA.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
  have ⟨hcc, hcAc⟩ := dotProduct_orthogonal_quad hQ hEig c
  rw [hcc, hcAc, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hmono (Fin.le_last j)) (sq_nonneg _)

/-- In an orthogonal eigendecomposition of an SPD matrix on `Fin (n + 1)` with monotone
eigenvalues `lam`, `hA.isHermitian.isSymm.minEigenvalue = lam 0`. -/
theorem minEigenvalue_eq_zero_of_orthogonal_diagonal {n : ℕ}
    {A Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.PosDef)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) {lam : Fin (n + 1) → ℝ}
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (hmono : Monotone lam) :
    hA.isHermitian.isSymm.minEigenvalue = lam 0 := by
  refine le_antisymm (minEigenvalue_le_lam_of_orthogonal_diagonal hA hQ hEig 0) ?_
  refine hA.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
  have ⟨hcc, hcAc⟩ := dotProduct_orthogonal_quad hQ hEig c
  rw [hcc, hcAc, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hmono (Fin.zero_le j)) (sq_nonneg _)

/-- In an orthogonal eigendecomposition of an SPD matrix on `Fin (n + 1)` with monotone
eigenvalues `lam`, `hA.spectralCond = lam (Fin.last n) / lam 0`. -/
theorem spectralCond_eq_last_div_zero_of_orthogonal_diagonal {n : ℕ}
    {A Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.PosDef)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) {lam : Fin (n + 1) → ℝ}
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (hmono : Monotone lam) :
    hA.spectralCond = lam (Fin.last n) / lam 0 := by
  rw [PosDef.spectralCond_def,
    maxEigenvalue_eq_last_of_orthogonal_diagonal hA hQ hEig hmono,
    minEigenvalue_eq_zero_of_orthogonal_diagonal hA hQ hEig hmono]

end SPDSpectrum

/-! ### 4. Spectral Decomposition of the Frobenius Objectives -/

section SpectralObjectives

open scoped Matrix.Norms.Frobenius

/-- Spectral decomposition of the unweighted Frobenius objective: for any orthogonal matrix
`Q ∈ Matrix.orthogonalGroup ι ℝ`, `unweightedFrobeniusObjective P A` equals the sum of the modal
error energies `modalErrorEnergy Q (P - A) j`. -/
theorem unweightedFrobeniusObjective_eq_sum_modalErrorEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (P A : Matrix ι ι ℝ) :
    unweightedFrobeniusObjective P A = ∑ j : ι, modalErrorEnergy Q (P - A) j := by
  rw [unweightedFrobeniusObjective_def, sum_modalErrorEnergy_eq_frobenius_norm_sq hQ (P - A)]

/-- Spectral decomposition of the weighted Frobenius objective: for an SPD matrix `A` with
orthogonal eigendecomposition `A = Q * Matrix.diagonal lam * Qᵀ`, `weightedFrobeniusObjective P A`
equals `∑ j, modalErrorEnergy Q (P - A) j / lam j ^ 2`. -/
theorem weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A Q : Matrix ι ι ℝ} (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    {lam : ι → ℝ} (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (P : Matrix ι ι ℝ) :
    weightedFrobeniusObjective P A = ∑ j : ι, modalErrorEnergy Q (P - A) j / lam j ^ 2 := by
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup ι ℝ := transpose_mem_unitaryGroup_iff.mpr hQ
  have hinv : A⁻¹ = Q * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Qᵀ :=
    inv_eq_of_orthogonal_diagonal hA hQ hEig
  have hprod :
      (P - A) * A⁻¹ = Q * (Qᵀ * (P - A) * Q * Matrix.diagonal (fun j ↦ (lam j)⁻¹)) * Qᵀ := by
    calc
      (P - A) * A⁻¹
          = (1 * (P - A)) * (Q * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Qᵀ) := by
              rw [Matrix.one_mul, hinv]
      _ = ((Q * Qᵀ) * (P - A)) * (Q * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Qᵀ) := by
              rw [(mem_orthogonalGroup_iff ι ℝ).mp hQ]
      _ = Q * (Qᵀ * (P - A) * Q * Matrix.diagonal (fun j ↦ (lam j)⁻¹)) * Qᵀ := by
              simp only [Matrix.mul_assoc]
  have hnorm :
      ‖(P - A) * A⁻¹‖ = ‖Qᵀ * (P - A) * Q * Matrix.diagonal (fun j ↦ (lam j)⁻¹)‖ := by
    rw [hprod, frobenius_norm_mul_unitary _ ⟨Qᵀ, hQt⟩, frobenius_norm_unitary_mul ⟨Q, hQ⟩]
  rw [weightedFrobeniusObjective_def, hnorm, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [modalErrorEnergy_def, Matrix.mul_diagonal, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq_abs, mul_pow, inv_pow, div_eq_mul_inv]

/-- Joint spectral decomposition of both the unweighted and weighted Frobenius objectives in the
eigenbasis of an SPD matrix `A = Q * Matrix.diagonal lam * Qᵀ`. -/
theorem spectral_decomposition_objectives {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q P : Matrix ι ι ℝ} (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    {lam : ι → ℝ} (hEig : A = Q * Matrix.diagonal lam * Qᵀ) :
    unweightedFrobeniusObjective P A = ∑ j : ι, modalErrorEnergy Q (P - A) j ∧
      weightedFrobeniusObjective P A = ∑ j : ι, modalErrorEnergy Q (P - A) j / lam j ^ 2 :=
  ⟨unweightedFrobeniusObjective_eq_sum_modalErrorEnergy hQ P A,
    weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq hA hQ hEig P⟩

/-- Existence of a real orthogonal eigendecomposition for any SPD matrix
`A : Matrix (Fin n) (Fin n) ℝ` with monotone strictly positive eigenvalues in which both the
unweighted and weighted Frobenius objectives admit their spectral error-energy decompositions
for every matrix `P`. -/
theorem exists_spectral_decomposition_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ Monotone lam ∧ (∀ j, 0 < lam j) ∧
        A = Q * Matrix.diagonal lam * Qᵀ ∧
        ∀ P : Matrix (Fin n) (Fin n) ℝ,
          unweightedFrobeniusObjective P A = ∑ j : Fin n, modalErrorEnergy Q (P - A) j ∧
            weightedFrobeniusObjective P A =
              ∑ j : Fin n, modalErrorEnergy Q (P - A) j / lam j ^ 2 := by
  obtain ⟨Q, lam, hQ, hmono, hpos, hEig⟩ := exists_orthogonal_diagonal_of_posDef hA
  exact ⟨Q, lam, hQ, hmono, hpos, hEig,
    fun P ↦ spectral_decomposition_objectives (P := P) hA hQ hEig⟩

end SpectralObjectives

end Papers.arxiv_2509_16783
