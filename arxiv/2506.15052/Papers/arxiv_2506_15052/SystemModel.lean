module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "MIMO Systems
   Aided by Microwave Linear Analog Computers: Capacity-Achieving Architectures with Reduced
   Circuit Complexity", arXiv:2506.15052 (v2), https://arxiv.org/abs/2506.15052. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Matrix.SymmetricEquation

/-!
# MiLAC-Aided MIMO System Model

This module formalizes Section II of Nerini and Clerckx, *"MIMO Systems Aided by Microwave Linear
Analog Computers: Capacity-Achieving Architectures with Reduced Circuit Complexity"*
(`arXiv:2506.15052v2`).

## Main declarations

* `losslessReciprocalAdmittance`: Purely imaginary symmetric admittance matrix `j * B` of a
  lossless and reciprocal multiport microwave network with real symmetric susceptance `B`.
* `scatteringMatrix`: Cayley transform `(Y₀ • I + Y)⁻¹ * (Y₀ • I - Y)` relating the admittance
  matrix `Y` and reference admittance `Y₀` to the multiport scattering matrix.
* `milacPrecodingMatrix` and `milacCombiningMatrix`: Analog precoding and combining matrices
  extracted from the off-diagonal blocks of `(Y₀⁻¹ • Y + I)⁻¹`.
* `isUnit_real_add_I_mul_of_isSymm`: Invertibility of `Y₀ • I + j * B` for `Y₀ ≠ 0` and real
  symmetric `B`.
* `scatteringMatrix_mem_unitaryGroup` and `scatteringMatrix_transpose`: Unitarity and complex
  symmetry of the scattering matrix of a lossless and reciprocal MiLAC.
* `milacPrecodingMatrix_eq_half_scattering` and `milacCombiningMatrix_eq_half_scattering`:
  Equivalence between the admittance-based and scattering-based representations of the MiLAC
  precoding and combining matrices (`F = (1 / 2) • [Θ_F]_{inr, inl}` and
  `G = (1 / 2) • [Θ_G]_{inr, inl}`).
* `posSemidef_one_sub_four_mul_conjTranspose_mul_self` and
  `posSemidef_one_sub_four_mul_self_mul_conjTranspose`: Passive power constraints
  `I - 4 * Fᴴ * F ≽ 0` and `I - 4 * G * Gᴴ ≽ 0` induced by unitary scattering blocks.
* `milacReceivedSignal`, `achievableRate`, and `mimoCapacity`: Linear input-output model,
  per-stream SINR achievable rate, and water-filling MIMO capacity formula.
* `achievableRate_eq_mimoCapacity_of_scattering`: Proof that aligning the off-diagonal scattering
  blocks with the first `N_S` right and left singular vectors of the channel achieves the MIMO
  capacity expression.
* `unitaryBlockCompletion` and `exists_unitary_scattering_achieving_mimoCapacity`: Constructive
  unitary block completion showing that unitary scattering matrices realizing any target
  isometric precoding and combining blocks exist whenever `N_S ≤ min N_T N_R`.

## Source correspondence

* `\label{eq:system-model}`: `milacReceivedSignal`
* `\label{eq:F(Y)}`: `milacPrecodingMatrix`
* `\label{eq:TF(YF)}` and Eq. (4): `scatteringMatrix`, `milacPrecodingMatrix_eq_half_scattering`,
  `scatteringMatrix_mem_unitaryGroup`, `scatteringMatrix_transpose`
* `\label{eq:G(Y)}`, and Eq. (7): `milacCombiningMatrix`,
  `milacCombiningMatrix_eq_half_scattering`
* `\label{eq:C}`: `achievableRate`
* `\label{eq:Cstar}`: `mimoCapacity`, `achievableRate_eq_mimoCapacity_of_scattering`

## Source notes

None.
-/

public section

namespace Papers.arxiv_2506_15052

open Matrix
open scoped ComplexOrder

section AdmittanceAndScattering

/-- Admittance matrix `j * B` of a lossless and reciprocal multiport microwave network with real
susceptance matrix `B`. -/
@[expose]
def losslessReciprocalAdmittance {n : Type*} (B : Matrix n n ℝ) : Matrix n n ℂ :=
  Complex.I • B.map Complex.ofReal

/-- Definitional equation for `losslessReciprocalAdmittance`. -/
theorem losslessReciprocalAdmittance_def {n : Type*} (B : Matrix n n ℝ) :
    losslessReciprocalAdmittance B = Complex.I • B.map Complex.ofReal :=
  by rfl

/-- Entrywise formula for `losslessReciprocalAdmittance`. -/
@[simp, grind =]
theorem losslessReciprocalAdmittance_apply {n : Type*} (B : Matrix n n ℝ) (i j : n) :
    losslessReciprocalAdmittance B i j = Complex.I * (B i j : ℂ) :=
  by rfl

/-- Transpose of the lossless reciprocal admittance matrix `j * B` in terms of `Bᵀ`. -/
theorem losslessReciprocalAdmittance_transpose {n : Type*} (B : Matrix n n ℝ) :
    (losslessReciprocalAdmittance B)ᵀ = losslessReciprocalAdmittance Bᵀ := by
  ext i j
  simp

/-- Conjugate transpose of the lossless reciprocal admittance matrix `j * B` in terms of `Bᵀ`. -/
theorem losslessReciprocalAdmittance_conjTranspose {n : Type*} (B : Matrix n n ℝ) :
    (losslessReciprocalAdmittance B)ᴴ = -losslessReciprocalAdmittance Bᵀ := by
  ext i j
  simp [mul_comm]

/-- Multiport scattering matrix `Θ = (Y₀ • I + Y)⁻¹ * (Y₀ • I - Y)` associated with reference
admittance `Y₀` and admittance matrix `Y`. -/
@[expose]
noncomputable def scatteringMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (Y₀ : ℝ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y)⁻¹ * ((Y₀ : ℂ) • (1 : Matrix n n ℂ) - Y)

/-- Definitional equation for `scatteringMatrix`. -/
theorem scatteringMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (Y₀ : ℝ) (Y : Matrix n n ℂ) :
    scatteringMatrix Y₀ Y =
      ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y)⁻¹ * ((Y₀ : ℂ) • (1 : Matrix n n ℂ) - Y) :=
  by rfl

/-- Entrywise formula for `scatteringMatrix`. -/
@[simp, grind =]
theorem scatteringMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (Y₀ : ℝ) (Y : Matrix n n ℂ) (i j : n) :
    scatteringMatrix Y₀ Y i j =
      (((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y)⁻¹ * ((Y₀ : ℂ) • (1 : Matrix n n ℂ) - Y)) i j :=
  by rfl

/-- Transmitter-side MiLAC analog precoding matrix `F` extracted from the off-diagonal block of
`(Y₀⁻¹ • Y_F + I)⁻¹`. -/
noncomputable def milacPrecodingMatrix {N_S N_T : ℕ} (Y₀ : ℝ)
    (Y_F : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) :
    Matrix (Fin N_T) (Fin N_S) ℂ :=
  (((Y₀ : ℂ)⁻¹ • Y_F + (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ))⁻¹).submatrix
    Sum.inr Sum.inl

/-- Definitional equation for `milacPrecodingMatrix`. -/
theorem milacPrecodingMatrix_def {N_S N_T : ℕ} (Y₀ : ℝ)
    (Y_F : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) :
    milacPrecodingMatrix Y₀ Y_F =
      (((Y₀ : ℂ)⁻¹ • Y_F + (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ))⁻¹).submatrix
        Sum.inr Sum.inl :=
  by rfl

/-- Entrywise formula for `milacPrecodingMatrix`. -/
@[simp, grind =]
theorem milacPrecodingMatrix_apply {N_S N_T : ℕ} (Y₀ : ℝ)
    (Y_F : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ)
    (i : Fin N_T) (j : Fin N_S) :
    milacPrecodingMatrix Y₀ Y_F i j =
      (((Y₀ : ℂ)⁻¹ • Y_F + (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ))⁻¹)
        (Sum.inr i) (Sum.inl j) :=
  by rfl

/-- Receiver-side MiLAC analog combining matrix `G` extracted from the off-diagonal block of
`(Y₀⁻¹ • Y_G + I)⁻¹`. -/
noncomputable def milacCombiningMatrix {N_R N_S : ℕ} (Y₀ : ℝ)
    (Y_G : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ) :
    Matrix (Fin N_S) (Fin N_R) ℂ :=
  (((Y₀ : ℂ)⁻¹ • Y_G + (1 : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ))⁻¹).submatrix
    Sum.inr Sum.inl

/-- Definitional equation for `milacCombiningMatrix`. -/
theorem milacCombiningMatrix_def {N_R N_S : ℕ} (Y₀ : ℝ)
    (Y_G : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ) :
    milacCombiningMatrix Y₀ Y_G =
      (((Y₀ : ℂ)⁻¹ • Y_G + (1 : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ))⁻¹).submatrix
        Sum.inr Sum.inl :=
  by rfl

/-- Entrywise formula for `milacCombiningMatrix`. -/
@[simp, grind =]
theorem milacCombiningMatrix_apply {N_R N_S : ℕ} (Y₀ : ℝ)
    (Y_G : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ)
    (i : Fin N_S) (j : Fin N_R) :
    milacCombiningMatrix Y₀ Y_G i j =
      (((Y₀ : ℂ)⁻¹ • Y_G + (1 : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ))⁻¹)
        (Sum.inr i) (Sum.inl j) :=
  by rfl

private lemma conjTranspose_map_ofReal_of_isSymm {n : Type*} {B : Matrix n n ℝ} (hB : B.IsSymm) :
    (B.map Complex.ofReal)ᴴ = B.map Complex.ofReal := by
  ext i j
  simp [hB.apply j i]

private lemma re_dotProduct_real_add_I_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (Y₀ : ℝ) {B : Matrix n n ℝ} (hB : B.IsSymm) (v : n → ℂ) :
    (star v ⬝ᵥ (((Y₀ : ℂ) • (1 : Matrix n n ℂ) +
        losslessReciprocalAdmittance B) *ᵥ v)).re =
      Y₀ * ∑ i : n, ‖v i‖ ^ 2 := by
  let R : Matrix n n ℂ := B.map Complex.ofReal
  have hR_herm : Rᴴ = R := conjTranspose_map_ofReal_of_isSymm hB
  let S : ℂ := star v ⬝ᵥ (R *ᵥ v)
  have hS_conj : star S = S := by
    simp only [S, dotProduct, mulVec, star_sum, star_mul', Pi.star_apply, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (R j i) = R i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hR_herm i) j
    rw [hij]
    ring
  have hS_im : S.im = 0 := Complex.conj_eq_iff_im.mp hS_conj
  have hdiag : star v ⬝ᵥ v = ((∑ i : n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hexpand : star v ⬝ᵥ (((Y₀ : ℂ) • (1 : Matrix n n ℂ) +
      losslessReciprocalAdmittance B) *ᵥ v) =
      (Y₀ : ℂ) * (star v ⬝ᵥ v) + Complex.I * S := by
    rw [losslessReciprocalAdmittance_def, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hexpand, hdiag, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, hS_im]
  ring

/-- For nonzero real reference admittance `Y₀` and real symmetric susceptance `B`, the matrix
`Y₀ • I + j * B` is a unit. -/
theorem isUnit_real_add_I_mul_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) {B : Matrix n n ℝ} (hB : B.IsSymm) :
    IsUnit ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + losslessReciprocalAdmittance B) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  let M : Matrix n n ℂ := (Y₀ : ℂ) • (1 : Matrix n n ℂ) + losslessReciprocalAdmittance B
  have hv : M *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hre : Y₀ * ∑ i : n, ‖(x - y) i‖ ^ 2 = 0 := by
    rw [← re_dotProduct_real_add_I_mul_self Y₀ hB (x - y), hv, dotProduct_zero, Complex.zero_re]
  have hsum : ∑ i : n, ‖(x - y) i‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hre).resolve_left hY₀
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hsum
  ext i
  have hi : (x - y) i = 0 := by
    simpa [sq_eq_zero_iff, norm_eq_zero] using hsum i (Finset.mem_univ i)
  exact sub_eq_zero.mp hi

private lemma add_commute_sub {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (Y : Matrix n n ℂ) :
    (c • (1 : Matrix n n ℂ) + Y) * (c • (1 : Matrix n n ℂ) - Y) =
      (c • (1 : Matrix n n ℂ) - Y) * (c • (1 : Matrix n n ℂ) + Y) := by
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, one_mul, mul_one]
  abel_nf

private lemma inv_mul_comm_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A C : Matrix n n ℂ} (hA : IsUnit A) (hAC : A * C = C * A) :
    A⁻¹ * C = C * A⁻¹ := by
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  calc A⁻¹ * C = A⁻¹ * (C * (A * A⁻¹)) := by rw [Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]
    _ = A⁻¹ * ((C * A) * A⁻¹) := by rw [Matrix.mul_assoc]
    _ = A⁻¹ * ((A * C) * A⁻¹) := by rw [hAC]
    _ = (A⁻¹ * A) * (C * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = C * A⁻¹ := by rw [Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul]

/-- Commutative form `(Y₀ • I - Y) * (Y₀ • I + Y)⁻¹` of the scattering matrix whenever
`Y₀ • I + Y` is a unit. -/
theorem scatteringMatrix_eq_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    (Y₀ : ℝ) {Y : Matrix n n ℂ} (hUnit : IsUnit ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y)) :
    scatteringMatrix Y₀ Y =
      ((Y₀ : ℂ) • (1 : Matrix n n ℂ) - Y) * ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y)⁻¹ := by
  rw [scatteringMatrix_def]
  exact inv_mul_comm_of_isUnit hUnit (add_commute_sub (Y₀ : ℂ) Y)

/-- The scattering matrix of a lossless and reciprocal multiport network with nonzero reference
admittance `Y₀` belongs to the unitary group. -/
theorem scatteringMatrix_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) {B : Matrix n n ℝ} (hB : B.IsSymm) :
    scatteringMatrix Y₀ (losslessReciprocalAdmittance B) ∈ Matrix.unitaryGroup n ℂ := by
  rw [scatteringMatrix_def, Matrix.mem_unitaryGroup_iff]
  let Y : Matrix n n ℂ := losslessReciprocalAdmittance B
  let A : Matrix n n ℂ := (Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y
  let C : Matrix n n ℂ := (Y₀ : ℂ) • (1 : Matrix n n ℂ) - Y
  have hY_conj : Yᴴ = -Y := by
    rw [losslessReciprocalAdmittance_conjTranspose, hB.eq]
  have hA_conj : Aᴴ = C := by
    simp only [A, C, conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, hY_conj, sub_eq_add_neg]
  have hC_conj : Cᴴ = A := by
    rw [← hA_conj, conjTranspose_conjTranspose]
  have hA_unit : IsUnit A := isUnit_real_add_I_mul_of_isSymm hY₀ hB
  have hC_unit : IsUnit C := by
    have hneg : IsUnit (((-Y₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) + Y) :=
      isUnit_real_add_I_mul_of_isSymm (neg_ne_zero.mpr hY₀) hB
    have hC_eq : C = -(((-Y₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) + Y) := by
      simp only [C, Complex.ofReal_neg, neg_smul, neg_add, neg_neg, sub_eq_add_neg]
    rw [hC_eq]
    exact hneg.neg
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA_unit
  have hCdet : IsUnit C.det := C.isUnit_iff_isUnit_det.mp hC_unit
  have hAC : A * C = C * A := add_commute_sub (Y₀ : ℂ) Y
  change (A⁻¹ * C) * star (A⁻¹ * C) = 1
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hC_conj,
    Matrix.conjTranspose_nonsing_inv, hA_conj]
  calc (A⁻¹ * C) * (A * C⁻¹) = A⁻¹ * (C * A) * C⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (A * C) * C⁻¹ := by rw [hAC]
    _ = (A⁻¹ * A) * (C * C⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [Matrix.nonsing_inv_mul A hAdet, Matrix.mul_nonsing_inv C hCdet]
    _ = 1 := Matrix.one_mul 1

/-- The scattering matrix of a lossless and reciprocal multiport network with nonzero reference
admittance `Y₀` is complex symmetric (`Θᵀ = Θ`). -/
theorem scatteringMatrix_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) {B : Matrix n n ℝ} (hB : B.IsSymm) :
    (scatteringMatrix Y₀ (losslessReciprocalAdmittance B))ᵀ =
      scatteringMatrix Y₀ (losslessReciprocalAdmittance B) := by
  rw [scatteringMatrix_def]
  let Y : Matrix n n ℂ := losslessReciprocalAdmittance B
  let A : Matrix n n ℂ := (Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y
  let C : Matrix n n ℂ := (Y₀ : ℂ) • (1 : Matrix n n ℂ) - Y
  have hY_trans : Yᵀ = Y := by
    rw [losslessReciprocalAdmittance_transpose, hB.eq]
  have hA_trans : Aᵀ = A := by
    simp only [A, transpose_add, transpose_smul, transpose_one, hY_trans]
  have hC_trans : Cᵀ = C := by
    simp only [C, transpose_sub, transpose_smul, transpose_one, hY_trans]
  have hA_unit : IsUnit A := isUnit_real_add_I_mul_of_isSymm hY₀ hB
  have hAC : A * C = C * A := add_commute_sub (Y₀ : ℂ) Y
  have hAinvC : A⁻¹ * C = C * A⁻¹ := inv_mul_comm_of_isUnit hA_unit hAC
  calc (A⁻¹ * C)ᵀ = Cᵀ * (A⁻¹)ᵀ := Matrix.transpose_mul A⁻¹ C
    _ = C * (Aᵀ)⁻¹ := by rw [hC_trans, Matrix.transpose_nonsing_inv]
    _ = C * A⁻¹ := by rw [hA_trans]
    _ = A⁻¹ * C := hAinvC.symm

private lemma inv_smul_add_one_submatrix {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) {Y : Matrix (α ⊕ β) (α ⊕ β) ℂ}
    (hUnit : IsUnit ((Y₀ : ℂ) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ) + Y)) :
    (((Y₀ : ℂ)⁻¹ • Y + (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ))⁻¹).submatrix Sum.inr Sum.inl =
      (1 / 2 : ℂ) • (scatteringMatrix Y₀ Y).submatrix Sum.inr Sum.inl := by
  let A : Matrix (α ⊕ β) (α ⊕ β) ℂ := (Y₀ : ℂ) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ) + Y
  let C : Matrix (α ⊕ β) (α ⊕ β) ℂ := (Y₀ : ℂ) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ) - Y
  have hY₀c : (Y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY₀
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hUnit
  have hleft : ((Y₀ : ℂ)⁻¹ • Y + (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ)) = (Y₀ : ℂ)⁻¹ • A := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hY₀c, one_smul, add_comm]
  have hmul : ((Y₀ : ℂ)⁻¹ • Y + (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ)) * ((Y₀ : ℂ) • A⁻¹) = 1 := by
    rw [hleft, smul_mul_smul_comm, inv_mul_cancel₀ hY₀c, one_smul,
      Matrix.mul_nonsing_inv A hAdet]
  have hinv_eq : ((Y₀ : ℂ)⁻¹ • Y + (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ))⁻¹ = (Y₀ : ℂ) • A⁻¹ :=
    Matrix.inv_eq_right_inv hmul
  have hscat_add : scatteringMatrix Y₀ Y + 1 = (2 * (Y₀ : ℂ)) • A⁻¹ := by
    rw [scatteringMatrix_def]
    change A⁻¹ * C + 1 = (2 * (Y₀ : ℂ)) • A⁻¹
    calc A⁻¹ * C + 1 = A⁻¹ * C + A⁻¹ * A := by rw [Matrix.nonsing_inv_mul A hAdet]
      _ = A⁻¹ * (C + A) := (Matrix.mul_add A⁻¹ C A).symm
      _ = A⁻¹ * ((2 * (Y₀ : ℂ)) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ)) := by
        congr 1
        simp only [A, C]
        rw [sub_add_add_cancel, ← two_smul ℂ, smul_smul]
      _ = (2 * (Y₀ : ℂ)) • A⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hhalf_eq : ((Y₀ : ℂ)⁻¹ • Y + (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ))⁻¹ =
      (1 / 2 : ℂ) • (scatteringMatrix Y₀ Y + 1) := by
    rw [hinv_eq, hscat_add, smul_smul]
    congr 1
    ring
  ext i j
  simp [hhalf_eq]

/-- Equivalence between the admittance-based and scattering-based representations of the
transmitter-side MiLAC precoding matrix for a lossless and reciprocal network. -/
theorem milacPrecodingMatrix_eq_half_scattering {N_S N_T : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {B : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℝ} (hB : B.IsSymm) :
    milacPrecodingMatrix Y₀ (losslessReciprocalAdmittance B) =
      (1 / 2 : ℂ) •
        (scatteringMatrix Y₀ (losslessReciprocalAdmittance B)).submatrix Sum.inr Sum.inl := by
  rw [milacPrecodingMatrix_def]
  exact inv_smul_add_one_submatrix hY₀ (isUnit_real_add_I_mul_of_isSymm hY₀ hB)

/-- Equivalence between the admittance-based and scattering-based representations of the
receiver-side MiLAC combining matrix for a lossless and reciprocal network. -/
theorem milacCombiningMatrix_eq_half_scattering {N_R N_S : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {B : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℝ} (hB : B.IsSymm) :
    milacCombiningMatrix Y₀ (losslessReciprocalAdmittance B) =
      (1 / 2 : ℂ) •
        (scatteringMatrix Y₀ (losslessReciprocalAdmittance B)).submatrix Sum.inr Sum.inl := by
  rw [milacCombiningMatrix_def]
  exact inv_smul_add_one_submatrix hY₀ (isUnit_real_add_I_mul_of_isSymm hY₀ hB)

/-- Passive power constraint `I - 4 * Fᴴ * F ≽ 0` for any matrix `F` equal to
`(1 / 2) • Θ_{inr,inl}` where `Θ` is unitary on `α ⊕ β`. -/
theorem posSemidef_one_sub_four_mul_conjTranspose_mul_self
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {Θ : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup (α ⊕ β) ℂ)
    {F : Matrix β α ℂ} (hF : F = (1 / 2 : ℂ) • Θ.submatrix Sum.inr Sum.inl) :
    (1 - (4 : ℂ) • (Fᴴ * F)).PosSemidef := by
  let A : Matrix α α ℂ := Θ.submatrix Sum.inl Sum.inl
  have hunit : Θᴴ * Θ = 1 := Matrix.mem_unitaryGroup_iff'.mp hΘ
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  have heq : (1 : Matrix α α ℂ) - (4 : ℂ) • (Fᴴ * F) = Aᴴ * A := by
    ext i j
    have hij := congr_fun (congr_fun hunit (Sum.inl i)) (Sum.inl j)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hij
    simp only [Matrix.one_apply, Sum.inl.injEq, Matrix.conjTranspose_apply, Complex.star_def]
      at hij
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hF, submatrix_apply, Complex.star_def, smul_eq_mul, A]
    have h4 : (4 : ℂ) * ∑ b : β,
        starRingEnd ℂ ((1 / 2 : ℂ) * Θ (Sum.inr b) (Sum.inl i)) *
          ((1 / 2 : ℂ) * Θ (Sum.inr b) (Sum.inl j)) =
        ∑ b : β,
          starRingEnd ℂ (Θ (Sum.inr b) (Sum.inl i)) * Θ (Sum.inr b) (Sum.inl j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [RingHom.map_mul, hhalf]
      ring
    rw [h4, ← hij]
    ring
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self A

/-- Passive power constraint `I - 4 * G * Gᴴ ≽ 0` for any matrix `G` equal to
`(1 / 2) • Θ_{inr,inl}` where `Θ` is unitary on `α ⊕ β`. -/
theorem posSemidef_one_sub_four_mul_self_mul_conjTranspose
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {Θ : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup (α ⊕ β) ℂ)
    {G : Matrix β α ℂ} (hG : G = (1 / 2 : ℂ) • Θ.submatrix Sum.inr Sum.inl) :
    (1 - (4 : ℂ) • (G * Gᴴ)).PosSemidef := by
  let B : Matrix β β ℂ := Θ.submatrix Sum.inr Sum.inr
  have hunit : Θ * Θᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hΘ
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  have heq : (1 : Matrix β β ℂ) - (4 : ℂ) • (G * Gᴴ) = B * Bᴴ := by
    ext i j
    have hij := congr_fun (congr_fun hunit (Sum.inr i)) (Sum.inr j)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hij
    simp only [Matrix.one_apply, Sum.inr.injEq, Matrix.conjTranspose_apply, Complex.star_def]
      at hij
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hG, submatrix_apply, Complex.star_def, smul_eq_mul, B]
    have h4 : (4 : ℂ) * ∑ a : α,
        ((1 / 2 : ℂ) * Θ (Sum.inr i) (Sum.inl a)) *
          starRingEnd ℂ ((1 / 2 : ℂ) * Θ (Sum.inr j) (Sum.inl a)) =
        ∑ a : α,
          Θ (Sum.inr i) (Sum.inl a) * starRingEnd ℂ (Θ (Sum.inr j) (Sum.inl a)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [RingHom.map_mul, hhalf]
      ring
    rw [h4, ← hij]
    ring
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose B

/-- Passive power constraint `I - 4 * Fᴴ * F ≽ 0` for a transmitter-side MiLAC precoding matrix
realized by a lossless and reciprocal multiport network. -/
theorem posSemidef_one_sub_four_mul_conjTranspose_mul_self_milacPrecodingMatrix
    {N_S N_T : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {B : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℝ} (hB : B.IsSymm) :
    let F := milacPrecodingMatrix Y₀ (losslessReciprocalAdmittance B)
    (1 - (4 : ℂ) • (Fᴴ * F)).PosSemidef :=
  posSemidef_one_sub_four_mul_conjTranspose_mul_self
    (scatteringMatrix_mem_unitaryGroup hY₀ hB) (milacPrecodingMatrix_eq_half_scattering hY₀ hB)

/-- Passive power constraint `I - 4 * G * Gᴴ ≽ 0` for a receiver-side MiLAC combining matrix
realized by a lossless and reciprocal multiport network. -/
theorem posSemidef_one_sub_four_mul_self_mul_conjTranspose_milacCombiningMatrix
    {N_R N_S : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {B : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℝ} (hB : B.IsSymm) :
    let G := milacCombiningMatrix Y₀ (losslessReciprocalAdmittance B)
    (1 - (4 : ℂ) • (G * Gᴴ)).PosSemidef :=
  posSemidef_one_sub_four_mul_self_mul_conjTranspose
    (scatteringMatrix_mem_unitaryGroup hY₀ hB) (milacCombiningMatrix_eq_half_scattering hY₀ hB)

end AdmittanceAndScattering

section RateAndCapacity

/-- Detected signal vector at the receiver of a MiLAC-aided MIMO system:
`z = sqrt(P_T) * G * H * F * diag(sqrt(p)) * s + G * n`. -/
noncomputable def milacReceivedSignal {N_S N_T N_R : ℕ}
    (F : Matrix (Fin N_T) (Fin N_S) ℂ) (G : Matrix (Fin N_S) (Fin N_R) ℂ)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (p : Fin N_S → ℝ) (P_T : ℝ)
    (s : Fin N_S → ℂ) (n : Fin N_R → ℂ) : Fin N_S → ℂ :=
  ((Real.sqrt P_T : ℂ) • (G * H * F *
    Matrix.diagonal (fun k ↦ (Real.sqrt (p k) : ℂ)))) *ᵥ s + G *ᵥ n

/-- Definitional equation for `milacReceivedSignal`. -/
theorem milacReceivedSignal_def {N_S N_T N_R : ℕ}
    (F : Matrix (Fin N_T) (Fin N_S) ℂ) (G : Matrix (Fin N_S) (Fin N_R) ℂ)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (p : Fin N_S → ℝ) (P_T : ℝ)
    (s : Fin N_S → ℂ) (n : Fin N_R → ℂ) :
    milacReceivedSignal F G H p P_T s n =
      ((Real.sqrt P_T : ℂ) • (G * H * F *
        Matrix.diagonal (fun k ↦ (Real.sqrt (p k) : ℂ)))) *ᵥ s + G *ᵥ n :=
  by rfl

/-- Entrywise formula for `milacReceivedSignal`. -/
@[simp, grind =]
theorem milacReceivedSignal_apply {N_S N_T N_R : ℕ}
    (F : Matrix (Fin N_T) (Fin N_S) ℂ) (G : Matrix (Fin N_S) (Fin N_R) ℂ)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (p : Fin N_S → ℝ) (P_T : ℝ)
    (s : Fin N_S → ℂ) (n : Fin N_R → ℂ) (i : Fin N_S) :
    milacReceivedSignal F G H p P_T s n i =
      (((Real.sqrt P_T : ℂ) • (G * H * F *
        Matrix.diagonal (fun k ↦ (Real.sqrt (p k) : ℂ)))) *ᵥ s + G *ᵥ n) i :=
  by rfl

/-- Achievable rate (in bits/s/Hz) of a MiLAC-aided MIMO system with precoding matrix `F`,
combining matrix `G`, channel `H`, power allocation `p`, transmit power `P_T`, and noise power
`σ_sq`, treating inter-stream interference as noise. -/
noncomputable def achievableRate {N_S N_T N_R : ℕ}
    (F : Matrix (Fin N_T) (Fin N_S) ℂ) (G : Matrix (Fin N_S) (Fin N_R) ℂ)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (p : Fin N_S → ℝ) (P_T σ_sq : ℝ) : ℝ :=
  ∑ s : Fin N_S, Real.logb 2 (1 + (P_T * p s * ‖(G * H * F) s s‖ ^ 2) /
    (P_T * (∑ t : Fin N_S, if t ≠ s then p t * ‖(G * H * F) s t‖ ^ 2 else 0) +
      (∑ r : Fin N_R, ‖G s r‖ ^ 2) * σ_sq))

/-- Definitional equation for `achievableRate`. -/
theorem achievableRate_def {N_S N_T N_R : ℕ}
    (F : Matrix (Fin N_T) (Fin N_S) ℂ) (G : Matrix (Fin N_S) (Fin N_R) ℂ)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (p : Fin N_S → ℝ) (P_T σ_sq : ℝ) :
    achievableRate F G H p P_T σ_sq =
      ∑ s : Fin N_S, Real.logb 2 (1 + (P_T * p s * ‖(G * H * F) s s‖ ^ 2) /
        (P_T * (∑ t : Fin N_S, if t ≠ s then p t * ‖(G * H * F) s t‖ ^ 2 else 0) +
          (∑ r : Fin N_R, ‖G s r‖ ^ 2) * σ_sq)) :=
  by rfl

/-- MIMO capacity expression `∑ s, log₂(1 + P_T * p_star s * eigvals s / (4 * σ_sq))` achieved
by lossless and reciprocal MiLAC precoding and combining networks. -/
noncomputable def mimoCapacity {N_S : ℕ} (eigvals p_star : Fin N_S → ℝ) (P_T σ_sq : ℝ) : ℝ :=
  ∑ s : Fin N_S, Real.logb 2 (1 + (P_T * p_star s * eigvals s) / (4 * σ_sq))

/-- Definitional equation for `mimoCapacity`. -/
theorem mimoCapacity_def {N_S : ℕ} (eigvals p_star : Fin N_S → ℝ) (P_T σ_sq : ℝ) :
    mimoCapacity eigvals p_star P_T σ_sq =
      ∑ s : Fin N_S, Real.logb 2 (1 + (P_T * p_star s * eigvals s) / (4 * σ_sq)) :=
  by rfl

private lemma submatrix_castLE_conjTranspose_mul {N_S N : ℕ} (hSN : N_S ≤ N)
    (W : Matrix.unitaryGroup (Fin N) ℂ) :
    ((W : Matrix (Fin N) (Fin N) ℂ).submatrix id (Fin.castLE hSN))ᴴ *
        (W : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.of (fun (s : Fin N_S) (i : Fin N) ↦ if Fin.castLE hSN s = i then 1 else 0) := by
  ext s i
  have hunit : (W : Matrix (Fin N) (Fin N) ℂ)ᴴ * (W : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp W.2
  have hsi := congr_fun (congr_fun hunit (Fin.castLE hSN s)) i
  simpa [Matrix.mul_apply, Matrix.one_apply] using hsi

private lemma conjTranspose_mul_submatrix_castLE {N_S N : ℕ} (hSN : N_S ≤ N)
    (W : Matrix.unitaryGroup (Fin N) ℂ) :
    (W : Matrix (Fin N) (Fin N) ℂ)ᴴ *
        ((W : Matrix (Fin N) (Fin N) ℂ).submatrix id (Fin.castLE hSN)) =
      Matrix.of (fun (j : Fin N) (t : Fin N_S) ↦ if j = Fin.castLE hSN t then 1 else 0) := by
  ext j t
  have hunit : (W : Matrix (Fin N) (Fin N) ℂ)ᴴ * (W : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp W.2
  have hjt := congr_fun (congr_fun hunit j) (Fin.castLE hSN t)
  simpa [Matrix.mul_apply, Matrix.one_apply] using hjt

private lemma unitary_col_sum_norm_sq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (hM : Mᴴ * M = 1) (j : Fin N) :
    ∑ r : Fin N, ‖M r j‖ ^ 2 = 1 := by
  have hjj := congr_fun (congr_fun hM j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
  have hre := congr_arg Complex.re hjj
  rw [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- Given a channel `H = U * Σ * Vᴴ` with `N_S ≤ min N_T N_R`, if the off-diagonal blocks of
unitary scattering matrices `Θ_F` and `Θ_G` match the first `N_S` right and left singular vectors
up to unit-modulus stream phase factors `d_F` and `d_G`, then the MiLAC-aided achievable rate
equals the MIMO capacity expression with eigenvalues `σ s ^ 2`. -/
theorem achievableRate_eq_mimoCapacity_of_scattering
    {N_S N_T N_R : ℕ} (hST : N_S ≤ N_T) (hSR : N_S ≤ N_R)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ)
    (U : Matrix.unitaryGroup (Fin N_R) ℂ) (V : Matrix.unitaryGroup (Fin N_T) ℂ)
    (σ : ℕ → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hH : H = (U : Matrix (Fin N_R) (Fin N_R) ℂ) *
      Matrix.of (fun (i : Fin N_R) (j : Fin N_T) ↦
        if (i : ℕ) = (j : ℕ) then (σ i : ℂ) else 0) *
      (V : Matrix (Fin N_T) (Fin N_T) ℂ)ᴴ)
    (d_F d_G : Fin N_S → ℂ) (hd_F : ∀ s, ‖d_F s‖ = 1) (hd_G : ∀ s, ‖d_G s‖ = 1)
    (Θ_F : Matrix.unitaryGroup (Fin N_S ⊕ Fin N_T) ℂ)
    (Θ_G : Matrix.unitaryGroup (Fin N_R ⊕ Fin N_S) ℂ)
    (hΘ_F : (Θ_F : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ).submatrix
      Sum.inr Sum.inl =
        (V : Matrix (Fin N_T) (Fin N_T) ℂ).submatrix id (Fin.castLE hST) *
          Matrix.diagonal d_F)
    (hΘ_G : (Θ_G : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ).submatrix
      Sum.inr Sum.inl =
        Matrix.diagonal d_G *
          ((U : Matrix (Fin N_R) (Fin N_R) ℂ).submatrix id (Fin.castLE hSR))ᴴ)
    {F : Matrix (Fin N_T) (Fin N_S) ℂ} {G : Matrix (Fin N_S) (Fin N_R) ℂ}
    (hF : F = (1 / 2 : ℂ) •
      (Θ_F : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ).submatrix Sum.inr Sum.inl)
    (hG : G = (1 / 2 : ℂ) •
      (Θ_G : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ).submatrix Sum.inr Sum.inl)
    (p : Fin N_S → ℝ) (P_T σ_sq : ℝ) (hσ_sq : 0 < σ_sq) :
    achievableRate F G H p P_T σ_sq = mimoCapacity (fun s ↦ σ s ^ 2) p P_T σ_sq := by
  let U_bar : Matrix (Fin N_R) (Fin N_S) ℂ :=
    (U : Matrix (Fin N_R) (Fin N_R) ℂ).submatrix id (Fin.castLE hSR)
  let V_bar : Matrix (Fin N_T) (Fin N_S) ℂ :=
    (V : Matrix (Fin N_T) (Fin N_T) ℂ).submatrix id (Fin.castLE hST)
  let sigMat : Matrix (Fin N_R) (Fin N_T) ℂ :=
    Matrix.of (fun (i : Fin N_R) (j : Fin N_T) ↦ if (i : ℕ) = (j : ℕ) then (σ i : ℂ) else 0)
  have hF' : F = (1 / 2 : ℂ) • (V_bar * Matrix.diagonal d_F) := by
    rw [hF, hΘ_F]
  have hG' : G = (1 / 2 : ℂ) • (Matrix.diagonal d_G * U_barᴴ) := by
    rw [hG, hΘ_G]
  have hcore : U_barᴴ * (U : Matrix (Fin N_R) (Fin N_R) ℂ) * sigMat *
      ((V : Matrix (Fin N_T) (Fin N_T) ℂ)ᴴ * V_bar) =
      Matrix.diagonal (fun s : Fin N_S ↦ (σ s : ℂ)) := by
    rw [submatrix_castLE_conjTranspose_mul hSR U, conjTranspose_mul_submatrix_castLE hST V]
    ext s t
    simp only [Matrix.mul_apply, Matrix.of_apply, sigMat, Matrix.diagonal_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_castLE]
    rw [Finset.sum_eq_single (Fin.castLE hSR s)]
    · by_cases hst : s = t
      · subst hst
        simp
      · have hne : (s : ℕ) ≠ (t : ℕ) := fun h ↦ hst (Fin.ext h)
        simp [hst, hne]
    · intro x _ hx
      simp [hx.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hGHF : G * H * F =
      (1 / 4 : ℂ) • Matrix.diagonal (fun s : Fin N_S ↦ d_G s * (σ s : ℂ) * d_F s) := by
    rw [hG', hH, hF']
    calc ((1 / 2 : ℂ) • (Matrix.diagonal d_G * U_barᴴ)) *
          ((U : Matrix (Fin N_R) (Fin N_R) ℂ) * sigMat * (V : Matrix (Fin N_T) (Fin N_T) ℂ)ᴴ) *
          ((1 / 2 : ℂ) • (V_bar * Matrix.diagonal d_F))
        = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
            (Matrix.diagonal d_G *
              (U_barᴴ * (U : Matrix (Fin N_R) (Fin N_R) ℂ) * sigMat *
                ((V : Matrix (Fin N_T) (Fin N_T) ℂ)ᴴ * V_bar)) *
              Matrix.diagonal d_F) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = (1 / 4 : ℂ) • Matrix.diagonal (fun s : Fin N_S ↦ d_G s * (σ s : ℂ) * d_F s) := by
          rw [hcore, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          norm_num
  rw [achievableRate_def, mimoCapacity_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hinterf : (∑ t : Fin N_S, if t ≠ s then p t * ‖(G * H * F) s t‖ ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with hts
    · simp [hGHF, hts.symm]
    · rfl
  have hsig : ‖(G * H * F) s s‖ ^ 2 = σ s ^ 2 / 16 := by
    rw [hGHF, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, norm_mul, norm_mul,
      norm_mul, hd_G s, hd_F s, Complex.norm_of_nonneg (hσ s)]
    have hnorm4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [hnorm4]
    ring
  have hnoise : ∑ r : Fin N_R, ‖G s r‖ ^ 2 = 1 / 4 := by
    have hGr : ∀ r : Fin N_R, ‖G s r‖ ^ 2 =
        (1 / 4 : ℝ) * ‖(U : Matrix (Fin N_R) (Fin N_R) ℂ) r (Fin.castLE hSR s)‖ ^ 2 := by
      intro r
      rw [hG', Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, Matrix.conjTranspose_apply]
      dsimp only [U_bar]
      rw [submatrix_apply, id_eq, norm_mul, norm_mul, norm_star, hd_G s]
      have hnorm2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hnorm2]
      ring
    have hUunit : (U : Matrix (Fin N_R) (Fin N_R) ℂ)ᴴ * (U : Matrix (Fin N_R) (Fin N_R) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    simp_rw [hGr, ← Finset.mul_sum,
      unitary_col_sum_norm_sq (U : Matrix (Fin N_R) (Fin N_R) ℂ) hUunit (Fin.castLE hSR s),
      mul_one]
  rw [hinterf, hsig, hnoise, mul_zero, zero_add]
  have hne : σ_sq ≠ 0 := hσ_sq.ne'
  congr 2
  field_simp
  ring

/-- Constructive unitary block completion `[[0, Wᴴ], [W, I - W * Wᴴ]]` of a column-orthonormal
matrix `W : Matrix β α ℂ`. -/
def unitaryBlockCompletion {α β : Type*} [Fintype α] [DecidableEq β]
    (W : Matrix β α ℂ) : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  Matrix.fromBlocks 0 Wᴴ W (1 - W * Wᴴ)

/-- Definitional equation for `unitaryBlockCompletion`. -/
theorem unitaryBlockCompletion_def {α β : Type*} [Fintype α] [DecidableEq β]
    (W : Matrix β α ℂ) :
    unitaryBlockCompletion W = Matrix.fromBlocks 0 Wᴴ W (1 - W * Wᴴ) :=
  by rfl

/-- Lower-left off-diagonal block `(unitaryBlockCompletion W).submatrix Sum.inr Sum.inl`
equals `W`. -/
@[simp, grind =]
theorem unitaryBlockCompletion_submatrix {α β : Type*} [Fintype α] [DecidableEq β]
    (W : Matrix β α ℂ) :
    (unitaryBlockCompletion W).submatrix Sum.inr Sum.inl = W := by
  ext i j
  simp [unitaryBlockCompletion_def]

/-- Whenever `Wᴴ * W = 1`, `unitaryBlockCompletion W` lies in `Matrix.unitaryGroup (α ⊕ β) ℂ`. -/
theorem unitaryBlockCompletion_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {W : Matrix β α ℂ} (hW : Wᴴ * W = 1) :
    unitaryBlockCompletion W ∈ Matrix.unitaryGroup (α ⊕ β) ℂ := by
  rw [unitaryBlockCompletion_def, Matrix.mem_unitaryGroup_iff]
  change fromBlocks 0 Wᴴ W (1 - W * Wᴴ) * star (fromBlocks 0 Wᴴ W (1 - W * Wᴴ)) = 1
  rw [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.fromBlocks_multiply]
  have h12 : (0 : Matrix α α ℂ) * Wᴴ + Wᴴ * (1 - W * Wᴴ) = 0 := by
    rw [Matrix.zero_mul, zero_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW,
      Matrix.one_mul, sub_self]
  have h21 : W * (0 : Matrix α α ℂ) + (1 - W * Wᴴ) * W = 0 := by
    rw [Matrix.mul_zero, zero_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hW,
      Matrix.mul_one, sub_self]
  have h22 : W * Wᴴ + (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W Wᴴ, hW, Matrix.one_mul]
    abel_nf
  rw [hW, h12, h21, h22, Matrix.zero_mul, zero_add, Matrix.fromBlocks_one]

/-- Constructive unitary block completion `[[I - Wᴴ * W, Wᴴ], [W, 0]]` of a row-orthonormal
matrix `W : Matrix β α ℂ`. -/
def rowUnitaryBlockCompletion {α β : Type*} [DecidableEq α] [Fintype β]
    (W : Matrix β α ℂ) : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  Matrix.fromBlocks (1 - Wᴴ * W) Wᴴ W 0

/-- Definitional equation for `rowUnitaryBlockCompletion`. -/
theorem rowUnitaryBlockCompletion_def {α β : Type*} [DecidableEq α] [Fintype β]
    (W : Matrix β α ℂ) :
    rowUnitaryBlockCompletion W = Matrix.fromBlocks (1 - Wᴴ * W) Wᴴ W 0 :=
  by rfl

/-- Lower-left off-diagonal block `(rowUnitaryBlockCompletion W).submatrix Sum.inr Sum.inl`
equals `W`. -/
@[simp, grind =]
theorem rowUnitaryBlockCompletion_submatrix {α β : Type*} [DecidableEq α] [Fintype β]
    (W : Matrix β α ℂ) :
    (rowUnitaryBlockCompletion W).submatrix Sum.inr Sum.inl = W := by
  ext i j
  simp [rowUnitaryBlockCompletion_def]

/-- Whenever `W * Wᴴ = 1`, `rowUnitaryBlockCompletion W` lies in `Matrix.unitaryGroup (α ⊕ β) ℂ`. -/
theorem rowUnitaryBlockCompletion_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {W : Matrix β α ℂ} (hW : W * Wᴴ = 1) :
    rowUnitaryBlockCompletion W ∈ Matrix.unitaryGroup (α ⊕ β) ℂ := by
  rw [rowUnitaryBlockCompletion_def, Matrix.mem_unitaryGroup_iff]
  change fromBlocks (1 - Wᴴ * W) Wᴴ W 0 * star (fromBlocks (1 - Wᴴ * W) Wᴴ W 0) = 1
  rw [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.fromBlocks_multiply]
  have h11 : (1 - Wᴴ * W) * (1 - Wᴴ * W) + Wᴴ * W = 1 := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ W, hW, Matrix.one_mul]
    abel_nf
  have h12 : (1 - Wᴴ * W) * Wᴴ + Wᴴ * (0 : Matrix β β ℂ) = 0 := by
    rw [Matrix.mul_zero, add_zero, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hW,
      Matrix.mul_one, sub_self]
  have h21 : W * (1 - Wᴴ * W) + (0 : Matrix β β ℂ) * W = 0 := by
    rw [Matrix.zero_mul, add_zero, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW,
      Matrix.one_mul, sub_self]
  rw [hW, h11, h12, h21, Matrix.zero_mul, add_zero, Matrix.fromBlocks_one]

private lemma submatrix_castLE_conjTranspose_mul_self {N_S N : ℕ} (hSN : N_S ≤ N)
    (W : Matrix.unitaryGroup (Fin N) ℂ) :
    ((W : Matrix (Fin N) (Fin N) ℂ).submatrix id (Fin.castLE hSN))ᴴ *
        ((W : Matrix (Fin N) (Fin N) ℂ).submatrix id (Fin.castLE hSN)) = 1 := by
  ext s t
  have hunit : (W : Matrix (Fin N) (Fin N) ℂ)ᴴ * (W : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp W.2
  have hst := congr_fun (congr_fun hunit (Fin.castLE hSN s)) (Fin.castLE hSN t)
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hst

/-- Existence of unitary transmitter and receiver scattering matrices achieving the MIMO capacity
expression for any SVD channel `H = U * Σ * Vᴴ` with `N_S ≤ min N_T N_R`. -/
theorem exists_unitary_scattering_achieving_mimoCapacity
    {N_S N_T N_R : ℕ} (hST : N_S ≤ N_T) (hSR : N_S ≤ N_R)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ)
    (U : Matrix.unitaryGroup (Fin N_R) ℂ) (V : Matrix.unitaryGroup (Fin N_T) ℂ)
    (σ : ℕ → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hH : H = (U : Matrix (Fin N_R) (Fin N_R) ℂ) *
      Matrix.of (fun (i : Fin N_R) (j : Fin N_T) ↦
        if (i : ℕ) = (j : ℕ) then (σ i : ℂ) else 0) *
      (V : Matrix (Fin N_T) (Fin N_T) ℂ)ᴴ)
    (p : Fin N_S → ℝ) (P_T σ_sq : ℝ) (hσ_sq : 0 < σ_sq) :
    ∃ (Θ_F : Matrix.unitaryGroup (Fin N_S ⊕ Fin N_T) ℂ)
      (Θ_G : Matrix.unitaryGroup (Fin N_R ⊕ Fin N_S) ℂ),
      achievableRate
        ((1 / 2 : ℂ) •
          (Θ_F : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ).submatrix Sum.inr Sum.inl)
        ((1 / 2 : ℂ) •
          (Θ_G : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ).submatrix Sum.inr Sum.inl)
        H p P_T σ_sq = mimoCapacity (fun s ↦ σ s ^ 2) p P_T σ_sq := by
  let V_bar : Matrix (Fin N_T) (Fin N_S) ℂ :=
    (V : Matrix (Fin N_T) (Fin N_T) ℂ).submatrix id (Fin.castLE hST)
  let U_bar : Matrix (Fin N_R) (Fin N_S) ℂ :=
    (U : Matrix (Fin N_R) (Fin N_R) ℂ).submatrix id (Fin.castLE hSR)
  have hVF : V_barᴴ * V_bar = 1 := submatrix_castLE_conjTranspose_mul_self hST V
  have hUG : U_barᴴ * U_barᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact submatrix_castLE_conjTranspose_mul_self hSR U
  let Θ_F : Matrix.unitaryGroup (Fin N_S ⊕ Fin N_T) ℂ :=
    ⟨unitaryBlockCompletion V_bar, unitaryBlockCompletion_mem_unitaryGroup hVF⟩
  let Θ_G : Matrix.unitaryGroup (Fin N_R ⊕ Fin N_S) ℂ :=
    ⟨rowUnitaryBlockCompletion U_barᴴ, rowUnitaryBlockCompletion_mem_unitaryGroup hUG⟩
  have hrate :
      achievableRate
        ((1 / 2 : ℂ) •
          (Θ_F : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ).submatrix Sum.inr Sum.inl)
        ((1 / 2 : ℂ) •
          (Θ_G : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ).submatrix Sum.inr Sum.inl)
        H p P_T σ_sq = mimoCapacity (fun s ↦ σ s ^ 2) p P_T σ_sq := by
    refine achievableRate_eq_mimoCapacity_of_scattering hST hSR H U V σ hσ hH
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ norm_one) (fun _ ↦ norm_one)
      Θ_F Θ_G ?_ ?_ rfl rfl p P_T σ_sq hσ_sq
    · simp [Θ_F, V_bar]
    · simp [Θ_G, U_bar]
  exact ⟨Θ_F, Θ_G, hrate⟩

/-- Existence of unitary transmitter and receiver scattering matrices achieving the MIMO capacity
expression for an arbitrary complex channel matrix `H : Matrix (Fin N_R) (Fin N_T) ℂ` with
`N_S ≤ min N_T N_R` and `0 < σ_sq` (constructing the channel SVD internally). -/
theorem exists_unitary_scattering_achieving_mimoCapacity_of_channel
    {N_S N_T N_R : ℕ} (hST : N_S ≤ N_T) (hSR : N_S ≤ N_R)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ)
    (p : Fin N_S → ℝ) (P_T σ_sq : ℝ) (hσ_sq : 0 < σ_sq) :
    ∃ (U : Matrix.unitaryGroup (Fin N_R) ℂ) (V : Matrix.unitaryGroup (Fin N_T) ℂ)
      (σ : ℕ → ℝ) (Θ_F : Matrix.unitaryGroup (Fin N_S ⊕ Fin N_T) ℂ)
      (Θ_G : Matrix.unitaryGroup (Fin N_R ⊕ Fin N_S) ℂ),
      (∀ i, 0 ≤ σ i) ∧
      H = (U : Matrix (Fin N_R) (Fin N_R) ℂ) *
        Matrix.of (fun (i : Fin N_R) (j : Fin N_T) ↦
          if (i : ℕ) = (j : ℕ) then (σ i : ℂ) else 0) *
        (V : Matrix (Fin N_T) (Fin N_T) ℂ)ᴴ ∧
      achievableRate
        ((1 / 2 : ℂ) •
          (Θ_F : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ).submatrix Sum.inr Sum.inl)
        ((1 / 2 : ℂ) •
          (Θ_G : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ).submatrix Sum.inr Sum.inl)
        H p P_T σ_sq = mimoCapacity (fun s ↦ σ s ^ 2) p P_T σ_sq := by
  obtain ⟨U, V₀, hH₀⟩ := Matrix.exists_unitary_mul_rectDiagonal_mul_unitary H
  let V : Matrix.unitaryGroup (Fin N_T) ℂ := star V₀
  let σ : ℕ → ℝ := (Matrix.toEuclideanLin H).singularValues
  have hσ : ∀ i, 0 ≤ σ i := fun i ↦ LinearMap.singularValues_nonneg _ i
  have hH : H = (U : Matrix (Fin N_R) (Fin N_R) ℂ) *
      Matrix.of (fun (i : Fin N_R) (j : Fin N_T) ↦
        if (i : ℕ) = (j : ℕ) then (σ i : ℂ) else 0) *
      (V : Matrix (Fin N_T) (Fin N_T) ℂ)ᴴ := by
    have hV : (V : Matrix (Fin N_T) (Fin N_T) ℂ)ᴴ = (V₀ : Matrix (Fin N_T) (Fin N_T) ℂ) := by
      simp [V, Matrix.star_eq_conjTranspose]
    rw [hV]
    exact hH₀
  obtain ⟨Θ_F, Θ_G, hrate⟩ :=
    exists_unitary_scattering_achieving_mimoCapacity hST hSR H U V σ hσ hH p P_T σ_sq hσ_sq
  exact ⟨U, V, σ, Θ_F, Θ_G, hσ, hH, hrate⟩

end RateAndCapacity

end Papers.arxiv_2506_15052
