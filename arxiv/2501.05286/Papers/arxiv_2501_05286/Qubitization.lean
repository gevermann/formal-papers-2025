module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oumarou Oumarou, Pauline J. Ollitrault,
   Cristian L. Cortes, Maximilian Scheurer, Robert M. Parrish, Christian Gogolin, "Molecular
   Properties from Quantum Krylov Subspace Diagonalization", arXiv:2501.05286,
   https://arxiv.org/abs/2501.05286, DOI: https://doi.org/10.1021/acs.jctc.5c00194. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05286.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# LCU Block Encoding, Qubitization, and Pauli Rotation Exponentials

Formalization of Section 3.1 (`main.tex:331-380`) of
*Molecular Properties from Quantum Krylov Subspace Diagonalization* (`arXiv:2501.05286`).

## Main results

* `norm_lcuPrepareState`, `lcuSelect_isHermitian`, `lcuSelect_mul_self`,
  `lcuSelect_mem_unitaryGroup`, `lcu_block_encoding_identity`, `lcu_eigenvalue_mem_Icc`:
  LCU prepare state normalization, self-inverse unitarity of the select operator, exact block
  encoding `⟨0|_a U_H |0⟩_a |ψ⟩_s = ⟨G|_a U |G⟩_a |ψ⟩_s = H |ψ⟩_s`, and spectral bound
  `λ_j ∈ [-1, 1]` (`main.tex:334-364`).
* `ketBraReflection_isHermitian`, `ketBraReflection_mul_self`, `ancillaReflection_isHermitian`,
  `ancillaReflection_mul_self`, `ancillaReflection_mem_unitaryGroup`: properties of the ancilla
  reflection `R_G = (2 |G⟩⟨G| - I_a) ⊗ I_s` (Eq. `eq:reflection`, `main.tex:368`).
* `qubitizationIterate_action_2d`, `qubitizationIterate_subspace_invariant`:
  Low–Chuang Corollary 9 invariant two-dimensional subspaces `B_j = span(|G⟩|λ_j⟩, |G_j^⊥⟩)`
  and exact 2×2 matrix representation of the walk iterate `W = R_G U` (`main.tex:360-377`).
* `pauliZRot_eq_diagonal`, `pauliYRot_eq_matrix`, `ryGate_eq_matrix`,
  `ryGate_two_arccos_eq_qspSignalY`, `counterexample_pauliY_exp_sign`: exact closed forms of
  `exp(i φ σ_Z)`, `exp(i θ σ_Y)`, and `R_Y(α) = exp(-i (α/2) σ_Y)`, plus a compiling witness for
  the sign discrepancy in `main.tex:378`.
* `qubitizationIterate_pow_eigenstate` and `qubitizationIterate_pow_blockEncoding`: exact
  block encoding of Chebyshev polynomials `T_m(H)` by the `m`-th power `W^m` (`main.tex:378`,
  `main.tex:680`).
-/

public section

namespace Papers.arxiv_2501_05286

open Matrix Finset
open scoped Kronecker

/-! ### Pauli Rotation Matrix Exponentials (`main.tex:378`, `main.tex:401`) -/

section PauliExponentials

/-- Explicit entries of `pauliX2`. -/
theorem pauliX2_apply (i j : Fin 2) :
    pauliX2 i j = match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 0 := by
  rw [pauliX2_eq, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit entries of `pauliY2`. -/
theorem pauliY2_apply (i j : Fin 2) :
    pauliY2 i j = match i, j with
      | 0, 0 => 0
      | 0, 1 => -Complex.I
      | 1, 0 => Complex.I
      | 1, 1 => 0 := by
  rw [pauliY2_eq, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit entries of `pauliZ2`. -/
theorem pauliZ2_apply (i j : Fin 2) :
    pauliZ2 i j = match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => -1 := by
  rw [pauliZ2_eq, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `pauliZ2` as a diagonal matrix `diag(1, -1)`. -/
theorem pauliZ2_eq_diagonal :
    pauliZ2 = Matrix.diagonal (fun i : Fin 2 ↦ match i with | 0 => (1 : ℂ) | 1 => (-1 : ℂ)) := by
  ext i j
  rw [pauliZ2_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Closed form `exp(i φ σ_Z) = diag(e^{iφ}, e^{-iφ})`. -/
theorem pauliZRot_eq_diagonal (φ : ℝ) :
    pauliZRot φ = Matrix.diagonal (fun i : Fin 2 ↦ match i with
      | 0 => Complex.exp (Complex.I * (φ : ℂ))
      | 1 => Complex.exp (-(Complex.I * (φ : ℂ)))) := by
  rw [pauliZRot_eq_exp, pauliZ2_eq_diagonal]
  have hsmul :
      (Complex.I * (φ : ℂ)) •
        Matrix.diagonal (fun i : Fin 2 ↦ match i with | 0 => (1 : ℂ) | 1 => (-1 : ℂ)) =
      Matrix.diagonal (fun i : Fin 2 ↦ match i with
        | 0 => Complex.I * (φ : ℂ)
        | 1 => -(Complex.I * (φ : ℂ))) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hsmul, Matrix.exp_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ]

/-- Explicit entries of `pauliZRot φ`. -/
theorem pauliZRot_apply (φ : ℝ) (i j : Fin 2) :
    pauliZRot φ i j = match i, j with
      | 0, 0 => Complex.exp (Complex.I * (φ : ℂ))
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => Complex.exp (-(Complex.I * (φ : ℂ))) := by
  rw [pauliZRot_eq_diagonal]
  fin_cases i <;> fin_cases j <;> simp

/-- Multiplicative law `exp(i φ₁ σ_Z) * exp(i φ₂ σ_Z) = exp(i (φ₁ + φ₂) σ_Z)`. -/
theorem pauliZRot_mul (φ₁ φ₂ : ℝ) :
    pauliZRot φ₁ * pauliZRot φ₂ = pauliZRot (φ₁ + φ₂) := by
  rw [pauliZRot_eq_diagonal, pauliZRot_eq_diagonal, pauliZRot_eq_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [← Complex.exp_add] <;> ring_nf

/-- `pauliZRot 0 = 1`. -/
theorem pauliZRot_zero : pauliZRot 0 = 1 := by
  ext i j
  rw [pauliZRot_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Unitarity of `pauliZRot φ`. -/
theorem pauliZRot_mem_unitaryGroup (φ : ℝ) : pauliZRot φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have hconj1 : starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (-(Complex.I * (φ : ℂ))) := by
    rw [← Complex.exp_conj]; simp
  have hconj2 : starRingEnd ℂ (Complex.exp (-(Complex.I * (φ : ℂ)))) =
      Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [star_eq_conjTranspose, Matrix.conjTranspose_apply, RCLike.star_def, pauliZRot_apply,
    Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [hconj1, hconj2, ← Complex.exp_add]

/-- Helper similarity matrix `S` diagonalizing `pauliY2 = S * pauliZ2 * S⁻¹`. -/
private noncomputable def pauliYDiagMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun (i j : Fin 2) ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => Complex.I
    | 1, 1 => -Complex.I

/-- Inverse of `pauliYDiagMat`. -/
private noncomputable def pauliYDiagMatInv : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • Matrix.of fun (i j : Fin 2) ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => -Complex.I
    | 1, 0 => 1
    | 1, 1 => Complex.I

private lemma pauliYDiagMat_mul_inv : pauliYDiagMat * pauliYDiagMatInv = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliYDiagMat, pauliYDiagMatInv,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
  fin_cases i <;> fin_cases j
  · simp; ring
  · simp
  · simp
  · simp; linear_combination -Complex.I_sq

private lemma pauliYDiagMat_inv_mul : pauliYDiagMatInv * pauliYDiagMat = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliYDiagMat, pauliYDiagMatInv,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
  fin_cases i <;> fin_cases j
  · simp; linear_combination -(1 / 2 : ℂ) * Complex.I_sq
  · simp; linear_combination (1 / 2 : ℂ) * Complex.I_sq
  · simp; linear_combination (1 / 2 : ℂ) * Complex.I_sq
  · simp; linear_combination -(1 / 2 : ℂ) * Complex.I_sq

private lemma pauliY2_eq_conj_pauliZ2 :
    pauliY2 = pauliYDiagMat * pauliZ2 * pauliYDiagMatInv := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliY2_apply, pauliZ2_apply, pauliYDiagMat,
    pauliYDiagMatInv, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf

/-- Exact closed form of `exp(i θ σ_Y)`:
`exp(i θ σ_Y) = [[cos θ, sin θ], [-sin θ, cos θ]]`. -/
theorem pauliYRot_eq_matrix (θ : ℝ) :
    pauliYRot θ = Matrix.of fun (i j : Fin 2) ↦ match i, j with
      | 0, 0 => (Real.cos θ : ℂ)
      | 0, 1 => (Real.sin θ : ℂ)
      | 1, 0 => -(Real.sin θ : ℂ)
      | 1, 1 => (Real.cos θ : ℂ) := by
  let U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨pauliYDiagMat, pauliYDiagMatInv, pauliYDiagMat_mul_inv, pauliYDiagMat_inv_mul⟩
  have hconj : (Complex.I * (θ : ℂ)) • pauliY2 =
      pauliYDiagMat * ((Complex.I * (θ : ℂ)) • pauliZ2) * pauliYDiagMatInv := by
    rw [pauliY2_eq_conj_pauliZ2, Matrix.mul_smul, Matrix.smul_mul]
  rw [pauliYRot_eq_exp, hconj]
  have hexp := Matrix.exp_conj (U : Matrix (Fin 2) (Fin 2) ℂ) ((Complex.I * (θ : ℂ)) • pauliZ2)
    U.isUnit
  have hinv : (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = pauliYDiagMatInv := by
    rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
    rfl
  rw [hinv] at hexp
  have hUval : (U : Matrix (Fin 2) (Fin 2) ℂ) = pauliYDiagMat := rfl
  rw [hUval] at hexp
  rw [hexp, ← pauliZRot_eq_exp]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliYDiagMat, pauliYDiagMatInv, pauliZRot_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hcos : (Real.cos θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1; ring_nf
  have hsin : (Real.sin θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ)))) /
        (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have ha : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
    have hb : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := by ring
    rw [ha, hb]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  fin_cases i <;> fin_cases j <;> simp only [hcos, hsin] <;>
    field_simp [Complex.I_ne_zero] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Exact closed form of the standard quantum `R_Y(α) = exp(-i (α/2) σ_Y)` rotation gate:
`R_Y(α) = [[cos(α/2), -sin(α/2)], [sin(α/2), cos(α/2)]]`. -/
theorem ryGate_eq_matrix (α : ℝ) :
    ryGate α = Matrix.of fun (i j : Fin 2) ↦ match i, j with
      | 0, 0 => (Real.cos (α / 2) : ℂ)
      | 0, 1 => -(Real.sin (α / 2) : ℂ)
      | 1, 0 => (Real.sin (α / 2) : ℂ)
      | 1, 1 => (Real.cos (α / 2) : ℂ) := by
  have harg : (-(Complex.I * ((α / 2 : ℝ) : ℂ))) • pauliY2 =
      (Complex.I * ((-(α / 2) : ℝ) : ℂ)) • pauliY2 := by
    congr 1; push_cast; ring
  rw [ryGate_eq_exp, harg, ← pauliYRot_eq_exp, pauliYRot_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]

/-- For `x ∈ [-1, 1]`, `R_Y(2 arccos x) = qspSignalY x = [[x, -√(1-x²)], [√(1-x²), x]]`
(`main.tex:373-378`). -/
theorem ryGate_two_arccos_eq_qspSignalY {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ryGate (2 * Real.arccos x) = qspSignalY x := by
  rw [ryGate_eq_matrix]
  have hhalf : 2 * Real.arccos x / 2 = Real.arccos x := by ring
  rw [hhalf, Real.cos_arccos hx.1 hx.2, Real.sin_arccos]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qspSignalY_apply]

/-- **Formalization Note 3b Witness** (`main.tex:373-378`): `R_Y(2 arccos λ)` equals
`exp(-i arccos(λ) σ_Y) = [[λ, -√(1-λ²)], [√(1-λ²), λ]]`, whereas `exp(+i arccos(λ) σ_Y)` has
the opposite off-diagonal sign (witnessed at `λ = 0`: `-1 ≠ 1`). -/
theorem counterexample_pauliY_exp_sign :
    ryGate (2 * Real.arccos 0) 0 1 = -1 ∧
    pauliYRot (Real.arccos 0) 0 1 = 1 ∧
    ryGate (2 * Real.arccos 0) ≠ pauliYRot (Real.arccos 0) := by
  have h1 : ryGate (2 * Real.arccos 0) 0 1 = -1 := by
    rw [ryGate_two_arccos_eq_qspSignalY ⟨by norm_num, by norm_num⟩, qspSignalY_apply]
    simp
  have h2 : pauliYRot (Real.arccos 0) 0 1 = 1 := by
    rw [pauliYRot_eq_matrix]
    simp
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
  rw [h1, h2] at this
  norm_num at this

end PauliExponentials

/-! ### LCU Block Encoding (`main.tex:334-364`) -/

section LcuBasic

/-- The LCU prepare state `|G⟩_a = ∑_k √(α_k / λ_LCU) |k⟩_a` is a unit vector when `α_k ≥ 0`
and `λ_LCU > 0` (`main.tex:341-343`). -/
theorem norm_lcuPrepareState {ι : Type*} [Fintype ι] {α : ι → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hlam : 0 < lcuLambda α) :
    ‖lcuPrepareState α‖ = 1 := by
  have hsq : ‖lcuPrepareState α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : ι, ‖(lcuPrepareState α).ofLp k‖ ^ 2 = α k / lcuLambda α := by
      intro k
      rw [lcuPrepareState_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg (hα k) (le_of_lt hlam))]
    simp_rw [hterm]
    rw [← Finset.sum_div, ← lcuLambda_eq_sum, div_self (ne_of_gt hlam)]
  nlinarith [norm_nonneg (lcuPrepareState α)]

/-- `lcuSelect P` is Hermitian when every `P_k` is Hermitian. -/
theorem lcuSelect_isHermitian {ι n : Type*} [DecidableEq ι] {P : ι → Matrix n n ℂ}
    (hP : ∀ k, (P k).IsHermitian) :
    (lcuSelect P).IsHermitian := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.conjTranspose_apply, lcuSelect_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have h := congrArg (fun M : Matrix n n ℂ ↦ M r c) (hP i).eq
    simpa [Matrix.conjTranspose_apply] using h
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- Spectral bound for the normalized LCU Hamiltonian (`main.tex:359`): every real eigenvalue
`λ` of `H = H_LCU / λ_LCU` satisfies `λ ∈ [-1, 1]`. -/
theorem lcu_eigenvalue_mem_Icc {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {α : ι → ℝ} (hα : ∀ k, 0 ≤ α k) (hlam : 0 < lcuLambda α)
    {P : ι → Matrix n n ℂ} (hP : ∀ k, P k ∈ Matrix.unitaryGroup n ℂ)
    {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) {lam : ℝ}
    (heig : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P) v = (lam : ℂ) • v) :
    lam ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnorm_le : |lam| ≤ 1 := by
    have h1 : |lam| = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P) v‖ := by
      rw [heig, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv, mul_one]
    rw [h1, normalizedLcuHam_eq, lcuHam_eq_sum, map_smul, map_sum, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, norm_smul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (le_of_lt hlam))]
    have hsum_le : ‖∑ k : ι, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((α k : ℂ) • P k) v‖ ≤
        lcuLambda α := by
      calc
        ‖∑ k : ι, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((α k : ℂ) • P k) v‖
          ≤ ∑ k : ι, ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((α k : ℂ) • P k) v‖ :=
            norm_sum_le _ _
        _ = ∑ k : ι, α k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_smul, smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hα k),
              (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (P k)).mp (hP k) v, hv,
              mul_one]
        _ = lcuLambda α := (lcuLambda_eq_sum α).symm
    calc
      (lcuLambda α)⁻¹ * ‖∑ k : ι, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((α k : ℂ) • P k) v‖
        ≤ (lcuLambda α)⁻¹ * lcuLambda α :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hlam))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hlam)
  exact abs_le.mp hnorm_le

end LcuBasic

section LcuBlockEncoding

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- Action of the LCU select operator `U` on product basis states `|k⟩_a ⊗ |ψ⟩_s`
(`main.tex:347`). -/
theorem lcuSelect_apply_prodState_ket (P : ι → Matrix n n ℂ) (k : ι) (ψ : EuclideanSpace ℂ n) :
    Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket k) ψ) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket k)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P k) ψ) := by
  ext ⟨i, r⟩
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, lcuSelect_apply,
    Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · by_cases hik : i = k
    · subst hik
      simp only [ite_true, one_mul]
    · simp only [hik, ite_false, zero_mul, Finset.sum_const_zero]
  · intro j _ hjk
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [hjk]
  · simp

/-- General action of `lcuSelect P` on any product state `|φ⟩_a ⊗ |ψ⟩_s`. -/
theorem lcuSelect_apply_prodState (P : ι → Matrix n n ℂ)
    (φ : EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ n) :
    Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) (Cslib.Quantum.prodState φ ψ) =
      ∑ k : ι, φ.ofLp k • Cslib.Quantum.prodState (Cslib.Quantum.ket k)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P k) ψ) := by
  ext ⟨i, r⟩
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, lcuSelect_apply,
    Cslib.Quantum.prodState_apply, Fintype.sum_prod_type, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp only [ite_true, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    · intro k _ hki; simp [Ne.symm hki]
    · simp
  · intro j _ hji
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [Ne.symm hji]
  · simp

/-- `lcuSelect P` is self-inverse (`U² = I`) when every `P_k` satisfies `P_k² = I`
(`main.tex:364`). -/
theorem lcuSelect_mul_self {P : ι → Matrix n n ℂ} (hP2 : ∀ k, P k * P k = 1) :
    lcuSelect P * lcuSelect P = 1 := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.mul_apply, lcuSelect_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [ite_true, true_and]
      have h := congrArg (fun M : Matrix n n ℂ ↦ M r c) (hP2 i)
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    · simp [hij]
  · intro k _ hki
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [Ne.symm hki]
  · simp

/-- `lcuSelect P` is unitary when each `P_k` is a Hermitian involution (`main.tex:364`). -/
theorem lcuSelect_mem_unitaryGroup {P : ι → Matrix n n ℂ}
    (hP : ∀ k, (P k).IsHermitian) (hP2 : ∀ k, P k * P k = 1) :
    lcuSelect P ∈ Matrix.unitaryGroup (ι × n) ℂ :=
  (lcuSelect_isHermitian hP).mem_unitaryGroup_of_mul_self (lcuSelect_mul_self hP2)

private lemma inner_prodState_lcuSelect_prodState {α : ι → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hlam : 0 < lcuLambda α) (P : ι → Matrix n n ℂ) (φ ψ : EuclideanSpace ℂ n) :
    inner ℂ (Cslib.Quantum.prodState (lcuPrepareState α) φ)
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P)
          (Cslib.Quantum.prodState (lcuPrepareState α) ψ)) =
      inner ℂ φ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P) ψ) := by
  rw [lcuSelect_apply_prodState, inner_sum]
  simp only [inner_smul_right, Cslib.Quantum.inner_prodState]
  have hket : ∀ k : ι, inner ℂ (lcuPrepareState α) (Cslib.Quantum.ket k) =
      (Real.sqrt (α k / lcuLambda α) : ℂ) := by
    intro k
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Cslib.Quantum.ket_apply, Pi.star_apply, RCLike.star_def,
      lcuPrepareState_apply, Complex.conj_ofReal]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · simp
  simp_rw [hket, lcuPrepareState_apply]
  have hcoeff : ∀ k : ι,
      (Real.sqrt (α k / lcuLambda α) : ℂ) * (Real.sqrt (α k / lcuLambda α) : ℂ) =
        ((lcuLambda α)⁻¹ : ℂ) * (α k : ℂ) := by
    intro k
    have hreal : Real.sqrt (α k / lcuLambda α) * Real.sqrt (α k / lcuLambda α) =
        (lcuLambda α)⁻¹ * α k := by
      rw [Real.mul_self_sqrt (div_nonneg (hα k) (le_of_lt hlam)), div_eq_inv_mul]
    exact_mod_cast hreal
  simp_rw [← mul_assoc, hcoeff]
  rw [normalizedLcuHam_eq, lcuHam_eq_sum]
  simp only [map_smul, map_sum, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    inner_smul_right, inner_sum, Finset.mul_sum, mul_assoc]

/-- LCU block-encoding identity (`main.tex:351`):
`⟨0|_a U_H |0⟩_a |ψ⟩_s = ⟨G|_a U |G⟩_a |ψ⟩_s = H |ψ⟩_s`, where `H = H_LCU / λ_LCU`. -/
theorem lcu_block_encoding_identity {α : ι → ℝ} (hα : ∀ k, 0 ≤ α k) (hlam : 0 < lcuLambda α)
    (P : ι → Matrix n n ℂ) {G : Matrix ι ι ℂ} (a₀ : ι)
    (hG : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) G (Cslib.Quantum.ket a₀) = lcuPrepareState α)
    (ψ : EuclideanSpace ℂ n) :
    Cslib.Quantum.condState a₀
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuBlockEncoding G P)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ)) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P) ψ ∧
    ∀ φ : EuclideanSpace ℂ n,
      inner ℂ (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ)
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuBlockEncoding G P)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ)) =
        inner ℂ (Cslib.Quantum.prodState (lcuPrepareState α) φ)
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P)
            (Cslib.Quantum.prodState (lcuPrepareState α) ψ)) ∧
      inner ℂ (Cslib.Quantum.prodState (lcuPrepareState α) φ)
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P)
            (Cslib.Quantum.prodState (lcuPrepareState α) ψ)) =
        inner ℂ φ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P) ψ) := by
  have hG_apply : ∀ v : EuclideanSpace ℂ n,
      Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (G ⊗ₖ (1 : Matrix n n ℂ))
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) v) =
        Cslib.Quantum.prodState (lcuPrepareState α) v := by
    intro v
    ext ⟨i, r⟩
    rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.kronecker_mulVec_prodState]
    simp only [Matrix.one_mulVec, Cslib.Quantum.prodState_apply]
    have hi := congrArg (fun x : EuclideanSpace ℂ ι ↦ x.ofLp i) hG
    rw [Matrix.ofLp_toEuclideanCLM] at hi
    rw [hi]
  have hinner_G : ∀ φ : EuclideanSpace ℂ n,
      inner ℂ (Cslib.Quantum.prodState (lcuPrepareState α) φ)
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P)
            (Cslib.Quantum.prodState (lcuPrepareState α) ψ)) =
        inner ℂ φ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P) ψ) :=
    fun φ ↦ inner_prodState_lcuSelect_prodState hα hlam P φ ψ
  have hinner_block : ∀ φ : EuclideanSpace ℂ n,
      inner ℂ (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ)
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuBlockEncoding G P)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ)) =
        inner ℂ (Cslib.Quantum.prodState (lcuPrepareState α) φ)
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P)
            (Cslib.Quantum.prodState (lcuPrepareState α) ψ)) := by
    intro φ
    rw [lcuBlockEncoding_eq, map_mul, map_mul]
    have hstep :
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (Gᴴ ⊗ₖ (1 : Matrix n n ℂ)) *
            Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) *
            Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (G ⊗ₖ (1 : Matrix n n ℂ)))
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ) =
        Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (Gᴴ ⊗ₖ (1 : Matrix n n ℂ))
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P)
            (Cslib.Quantum.prodState (lcuPrepareState α) ψ)) := by
      change Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (Gᴴ ⊗ₖ (1 : Matrix n n ℂ))
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P)
            (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (G ⊗ₖ (1 : Matrix n n ℂ))
              (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ))) = _
      rw [hG_apply ψ]
    rw [hstep, ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM]
    have hadj : (Gᴴ ⊗ₖ (1 : Matrix n n ℂ))ᴴ = G ⊗ₖ (1 : Matrix n n ℂ) := by
      ext ⟨i, r⟩ ⟨j, c⟩
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc, Ne.symm hrc]
    rw [hadj, hG_apply φ]
  refine ⟨?_, fun φ ↦ ⟨hinner_block φ, hinner_G φ⟩⟩
  ext r
  have hr := (hinner_block (Cslib.Quantum.ket r)).trans (hinner_G (Cslib.Quantum.ket r))
  have hket_inner : ∀ v : EuclideanSpace ℂ n, inner ℂ (Cslib.Quantum.ket r) v = v.ofLp r := by
    intro v
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Cslib.Quantum.ket_apply, Pi.star_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hjr; simp [hjr]
    · simp
  have hket_bipartite : ∀ W : EuclideanSpace ℂ (ι × n),
      inner ℂ (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) (Cslib.Quantum.ket r)) W =
        (Cslib.Quantum.condState a₀ W).ofLp r := by
    intro W
    rw [Cslib.Quantum.prodState_ket, Cslib.Quantum.condState_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Cslib.Quantum.ket_apply, Pi.star_apply]
    rw [Finset.sum_eq_single (a₀, r)]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  rw [hket_bipartite, hket_inner] at hr
  exact hr

end LcuBlockEncoding

/-! ### Ancilla Reflection and Qubitization Walk Iterate (`main.tex:360-379`, `main.tex:680`) -/

section ReflectionBasic

/-- `ketBraReflection v` is Hermitian for any vector `v`. -/
theorem ketBraReflection_isHermitian {ι : Type*} [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    (ketBraReflection v).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, ketBraReflection_apply, eq_comm, mul_comm]

/-- `ancillaReflection v` is Hermitian. -/
theorem ancillaReflection_isHermitian {ι n : Type*} [DecidableEq ι] [DecidableEq n]
    (v : EuclideanSpace ℂ ι) :
    (ancillaReflection (n := n) v).IsHermitian := by
  rw [ancillaReflection_eq]
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hv := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) (ketBraReflection_isHermitian v).eq
  simp only [Matrix.conjTranspose_apply] at hv
  by_cases hrc : r = c
  · subst hrc; simp [hv]
  · simp [hrc, Ne.symm hrc]

end ReflectionBasic

section QubitizationWalk

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- Action of `ketBraReflection v` on any vector `w`: `R_v w = 2 ⟨v, w⟩ v - w`. -/
theorem ketBraReflection_mulVec (v w : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (ketBraReflection v) w =
      (2 * inner ℂ v w) • v - w := by
  ext i
  rw [Matrix.ofLp_toEuclideanCLM, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.mulVec, dotProduct, ketBraReflection_apply, sub_mul, Finset.sum_sub_distrib,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- `ketBraReflection v` is an involution (`R_v² = I`) when `‖v‖ = 1`. -/
theorem ketBraReflection_mul_self {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    ketBraReflection v * ketBraReflection v = 1 := by
  apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
  apply ContinuousLinearMap.ext
  intro w
  rw [map_mul, map_one]
  change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (ketBraReflection v)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (ketBraReflection v) w) = w
  rw [ketBraReflection_mulVec, ketBraReflection_mulVec, inner_sub_right, inner_smul_right]
  have hvv : inner ℂ v v = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]; simp
  rw [hvv]
  module

/-- `ancillaReflection v` is self-inverse when `‖v‖ = 1`. -/
theorem ancillaReflection_mul_self {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    ancillaReflection (n := n) v * ancillaReflection (n := n) v = 1 := by
  rw [ancillaReflection_eq, ← Matrix.mul_kronecker_mul, ketBraReflection_mul_self hv,
    Matrix.mul_one, Matrix.one_kronecker_one]

/-- `ancillaReflection v` is unitary when `‖v‖ = 1`. -/
theorem ancillaReflection_mem_unitaryGroup {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    ancillaReflection (n := n) v ∈ Matrix.unitaryGroup (ι × n) ℂ :=
  (ancillaReflection_isHermitian v).mem_unitaryGroup_of_mul_self (ancillaReflection_mul_self hv)

/-- Action of `ancillaReflection v` on `|v⟩_a ⊗ |φ⟩_s` fixes it when `‖v‖ = 1`. -/
theorem ancillaReflection_apply_prodState_self {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1)
    (φ : EuclideanSpace ℂ n) :
    Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (ancillaReflection v)
        (Cslib.Quantum.prodState v φ) =
      Cslib.Quantum.prodState v φ := by
  have hRv : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (ketBraReflection v) v = v := by
    rw [ketBraReflection_mulVec]
    have hvv : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
    rw [hvv]
    module
  ext ⟨i, r⟩
  rw [ancillaReflection_eq, Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.kronecker_mulVec_prodState,
    Matrix.one_mulVec, Cslib.Quantum.prodState_apply]
  have hi := congrArg (fun x : EuclideanSpace ℂ ι ↦ x.ofLp i) hRv
  rw [Matrix.ofLp_toEuclideanCLM] at hi
  dsimp only
  rw [hi]

/-- Action of `ancillaReflection v` on any bipartite state `w` orthogonal to `|v⟩_a ⊗ H_s`
negates it: `R_v w = -w`. -/
theorem ancillaReflection_apply_orth {v : EuclideanSpace ℂ ι} {w : EuclideanSpace ℂ (ι × n)}
    (horth : ∀ φ : EuclideanSpace ℂ n, inner ℂ (Cslib.Quantum.prodState v φ) w = 0) :
    Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (ancillaReflection v) w = -w := by
  ext ⟨i, r⟩
  rw [ancillaReflection_eq, Matrix.ofLp_toEuclideanCLM, Matrix.kronecker_one_mulVec_apply]
  have hcoord : (ketBraReflection v *ᵥ fun a ↦ w.ofLp (a, r)) i =
      2 * v.ofLp i * (inner ℂ (Cslib.Quantum.prodState v (Cslib.Quantum.ket r)) w) -
        w.ofLp (i, r) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.mulVec, dotProduct, ketBraReflection_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Fintype.sum_prod_type, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply,
      Pi.star_apply, star_mul', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · simp only [ite_true, star_one]
      ring
    · intro c _ hcr; simp [hcr]
    · simp
  rw [hcoord, horth (Cslib.Quantum.ket r)]
  simp

/-- Qubitization eigenstate decomposition (`main.tex:361`) and Low–Chuang Corollary 9 invariant
2D subspace action (`main.tex:370-377`): for a unit eigenstate `|λ⟩_s` of `H = H_LCU / λ_LCU`
with `|λ| < 1`, setting `|u₀⟩ = |G⟩_a ⊗ |λ⟩_s` and
`|u₁⟩ = (1 / √(1 - λ²)) (U |u₀⟩ - λ |u₀⟩)`:
1. `|u₀⟩, |u₁⟩` are orthonormal, and `|u₁⟩` is orthogonal to the entire `|G⟩_a ⊗ H_s` subspace;
2. `U |u₀⟩ = λ |u₀⟩ + √(1 - λ²) |u₁⟩` and `U |u₁⟩ = √(1 - λ²) |u₀⟩ - λ |u₁⟩`;
3. `W |u₀⟩ = λ |u₀⟩ - √(1 - λ²) |u₁⟩` and `W |u₁⟩ = √(1 - λ²) |u₀⟩ + λ |u₁⟩` (so in the
   orthonormal basis `(|u₀⟩, -|u₁⟩)` the 2×2 matrix of `W` is `qspSignalY λ = [[λ, -√(1-λ²)],
   [√(1-λ²), λ]]`, `main.tex:373-376`). -/
theorem qubitizationIterate_action_2d {α : ι → ℝ} (hα : ∀ k, 0 ≤ α k) (hlam : 0 < lcuLambda α)
    {P : ι → Matrix n n ℂ} (hP : ∀ k, (P k).IsHermitian) (hP2 : ∀ k, P k * P k = 1)
    {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) {lam : ℝ}
    (heig : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P) v = (lam : ℂ) • v)
    (hlt : |lam| < 1) :
    let u₀ := Cslib.Quantum.prodState (lcuPrepareState α) v
    let s := Real.sqrt (1 - lam ^ 2)
    let u₁ := ((s⁻¹ : ℝ) : ℂ) •
      (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀ - (lam : ℂ) • u₀)
    ‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧ inner ℂ u₀ u₁ = 0 ∧
    (∀ φ : EuclideanSpace ℂ n, inner ℂ (Cslib.Quantum.prodState (lcuPrepareState α) φ) u₁ = 0) ∧
    Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀ =
      (lam : ℂ) • u₀ + (s : ℂ) • u₁ ∧
    Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₁ =
      (s : ℂ) • u₀ - (lam : ℂ) • u₁ ∧
    Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P) u₀ =
      (lam : ℂ) • u₀ - (s : ℂ) • u₁ ∧
    Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P) u₁ =
      (s : ℂ) • u₀ + (lam : ℂ) • u₁ ∧
    Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P) u₀ =
      qspSignalY lam 0 0 • u₀ + qspSignalY lam 1 0 • (-u₁) ∧
    Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P) (-u₁) =
      qspSignalY lam 0 1 • u₀ + qspSignalY lam 1 1 • (-u₁) := by
  intro u₀ s u₁
  have hGnorm : ‖lcuPrepareState α‖ = 1 := norm_lcuPrepareState hα hlam
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [Cslib.Quantum.norm_prodState, hGnorm, hv, mul_one]
  have hs_pos : 0 < s := by
    apply Real.sqrt_pos.mpr
    have hsq : lam ^ 2 < 1 := by nlinarith [abs_lt.mp hlt]
    linarith
  have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs_pos
  have hU_unit : lcuSelect P ∈ Matrix.unitaryGroup (ι × n) ℂ := lcuSelect_mem_unitaryGroup hP hP2
  have hUu₀_norm : ‖Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀‖ = 1 := by
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (lcuSelect P)).mp hU_unit u₀,
      hu₀_norm]
  have hproj : ∀ φ : EuclideanSpace ℂ n,
      inner ℂ (Cslib.Quantum.prodState (lcuPrepareState α) φ)
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀) =
        (lam : ℂ) * inner ℂ φ v := by
    intro φ
    rw [inner_prodState_lcuSelect_prodState hα hlam P φ v, heig, inner_smul_right]
  have horth : ∀ φ : EuclideanSpace ℂ n,
      inner ℂ (Cslib.Quantum.prodState (lcuPrepareState α) φ) u₁ = 0 := by
    intro φ
    simp only [u₁, inner_smul_right, inner_sub_right, hproj φ]
    have hGG : inner ℂ (lcuPrepareState α) (lcuPrepareState α) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hGnorm]; simp
    have hprod : inner ℂ (Cslib.Quantum.prodState (lcuPrepareState α) φ) u₀ = inner ℂ φ v := by
      dsimp only [u₀]
      rw [Cslib.Quantum.inner_prodState, hGG, one_mul]
    rw [hprod, sub_self, mul_zero]
  have hu₀u₁ : inner ℂ u₀ u₁ = 0 := horth v
  have hUu₀ : Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀ =
      (lam : ℂ) • u₀ + (s : ℂ) • u₁ := by
    simp only [u₁, smul_smul]
    have hmul : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hs_pos), Complex.ofReal_one]
    rw [hmul, one_smul, add_sub_cancel]
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hpyth : ‖Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀‖ ^ 2 =
        lam ^ 2 + s ^ 2 * ‖u₁‖ ^ 2 := by
      have h1 : ((‖Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀)
            (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀) := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
      rw [hUu₀] at h1
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hu₀u₁,
        Complex.conj_ofReal, mul_zero, zero_add] at h1
      have hu₁u₀ : inner ℂ u₁ u₀ = 0 := by rw [← inner_conj_symm, hu₀u₁, map_zero]
      rw [hu₁u₀] at h1
      have hu₀0 : inner ℂ u₀ u₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₀_norm]; simp
      have hu₁1 : inner ℂ u₁ u₁ = ((‖u₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
      rw [hu₀0, hu₁1] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, mul_zero, zero_mul, add_zero, mul_one, Complex.add_re,
        Complex.mul_re, Complex.ofReal_im, sub_zero] at hre
      rw [hUu₀]
      linarith [hre]
    rw [hUu₀_norm, one_pow] at hpyth
    have hs_sq : s ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by nlinarith [abs_lt.mp hlt])
    have hs_sq_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    have hnorm_sq : ‖u₁‖ ^ 2 = 1 := by nlinarith
    nlinarith [norm_nonneg u₁]
  have hUu₁ : Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₁ =
      (s : ℂ) • u₀ - (lam : ℂ) • u₁ := by
    have hU2 : Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P)
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀) = u₀ := by
      have h : (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) *
          Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P)) u₀ = u₀ := by
        rw [← map_mul, lcuSelect_mul_self hP2, map_one]; rfl
      exact h
    conv_lhs at hU2 => rw [hUu₀]
    rw [map_add, map_smul, map_smul, hUu₀, smul_add, smul_smul, smul_smul] at hU2
    have hsub : (s : ℂ) • Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₁ =
        u₀ - ((lam : ℂ) * (lam : ℂ)) • u₀ - ((lam : ℂ) * (s : ℂ)) • u₁ := by
      rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
      calc
        (s : ℂ) • Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₁ +
            ((lam : ℂ) * (s : ℂ)) • u₁ + ((lam : ℂ) * (lam : ℂ)) • u₀
          = ((lam : ℂ) * (lam : ℂ)) • u₀ + ((lam : ℂ) * (s : ℂ)) • u₁ +
              (s : ℂ) • Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₁ := by abel
        _ = u₀ := hU2
    have hmul : (s : ℂ) • Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₁ =
        (s : ℂ) • ((s : ℂ) • u₀ - (lam : ℂ) • u₁) := by
      have hs_sq : (s : ℂ) * (s : ℂ) = 1 - (lam : ℂ) * (lam : ℂ) := by
        have hreal : s * s = 1 - lam * lam := by
          rw [Real.mul_self_sqrt (by nlinarith [abs_lt.mp hlt])]; ring
        exact_mod_cast hreal
      calc
        (s : ℂ) • Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₁
          = u₀ - ((lam : ℂ) * (lam : ℂ)) • u₀ - ((lam : ℂ) * (s : ℂ)) • u₁ := hsub
        _ = (1 - (lam : ℂ) * (lam : ℂ)) • u₀ - ((s : ℂ) * (lam : ℂ)) • u₁ := by
            rw [sub_smul, one_smul, mul_comm (lam : ℂ) (s : ℂ)]
        _ = ((s : ℂ) * (s : ℂ)) • u₀ - ((s : ℂ) * (lam : ℂ)) • u₁ := by rw [← hs_sq]
        _ = (s : ℂ) • ((s : ℂ) • u₀ - (lam : ℂ) • u₁) := by module
    exact smul_right_injective _ hs_ne hmul
  have hWu₀ : Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P) u₀ =
      (lam : ℂ) • u₀ - (s : ℂ) • u₁ := by
    rw [qubitizationIterate_eq, map_mul]
    change Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (ancillaReflection (lcuPrepareState α))
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀) = _
    rw [hUu₀, map_add, map_smul, map_smul, ancillaReflection_apply_prodState_self hGnorm,
      ancillaReflection_apply_orth horth, smul_neg, sub_eq_add_neg]
  have hWu₁ : Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P) u₁ =
      (s : ℂ) • u₀ + (lam : ℂ) • u₁ := by
    rw [qubitizationIterate_eq, map_mul]
    change Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (ancillaReflection (lcuPrepareState α))
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₁) = _
    rw [hUu₁, map_sub, map_smul, map_smul, ancillaReflection_apply_prodState_self hGnorm,
      ancillaReflection_apply_orth horth, smul_neg, sub_neg_eq_add]
  refine ⟨hu₀_norm, hu₁_norm, hu₀u₁, horth, hUu₀, hUu₁, hWu₀, hWu₁, ?_, ?_⟩
  · rw [hWu₀, qspSignalY_apply, qspSignalY_apply]
    simp only [smul_neg, sub_eq_add_neg, s]
  · rw [map_neg, hWu₁, qspSignalY_apply, qspSignalY_apply]
    simp only [neg_add, neg_smul, smul_neg, s]

/-- Low–Chuang Corollary 9 (`main.tex:370`): the 2D subspace `B_j = span{|G⟩|λ_j⟩, |G_j^⊥⟩}` is
invariant under the qubitization walk iterate `W = R_G U`. -/
theorem qubitizationIterate_subspace_invariant {α : ι → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hlam : 0 < lcuLambda α) {P : ι → Matrix n n ℂ} (hP : ∀ k, (P k).IsHermitian)
    (hP2 : ∀ k, P k * P k = 1) {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) {lam : ℝ}
    (heig : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P) v = (lam : ℂ) • v)
    (hlt : |lam| < 1) :
    let u₀ := Cslib.Quantum.prodState (lcuPrepareState α) v
    let s := Real.sqrt (1 - lam ^ 2)
    let u₁ := ((s⁻¹ : ℝ) : ℂ) •
      (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀ - (lam : ℂ) • u₀)
    ∀ w ∈ Submodule.span ℂ ({u₀, u₁} : Set (EuclideanSpace ℂ (ι × n))),
      Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P) w ∈
        Submodule.span ℂ ({u₀, u₁} : Set (EuclideanSpace ℂ (ι × n))) := by
  intro u₀ s u₁ w hw
  have hact := qubitizationIterate_action_2d hα hlam hP hP2 hv heig hlt
  have hu₀_mem : u₀ ∈ Submodule.span ℂ ({u₀, u₁} : Set (EuclideanSpace ℂ (ι × n))) :=
    Submodule.subset_span (by simp)
  have hu₁_mem : u₁ ∈ Submodule.span ℂ ({u₀, u₁} : Set (EuclideanSpace ℂ (ι × n))) :=
    Submodule.subset_span (by simp)
  refine Submodule.span_induction (p := fun x _ ↦
      Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P) x ∈
        Submodule.span ℂ ({u₀, u₁} : Set (EuclideanSpace ℂ (ι × n)))) ?_ ?_ ?_ ?_ hw
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx1
    · rw [hact.2.2.2.2.2.2.1]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hu₀_mem) (Submodule.smul_mem _ _ hu₁_mem)
    · rw [Set.mem_singleton_iff.mp hx1, hact.2.2.2.2.2.2.2.1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu₀_mem) (Submodule.smul_mem _ _ hu₁_mem)
  · simp
  · intro x y _ _ hx hy
    rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- Action of `W^m` on an eigenstate `|G⟩_a ⊗ |λ⟩_s` block-encodes the `m`-th Chebyshev
polynomial `T_m(λ)` (`main.tex:378`, `main.tex:680`). -/
theorem qubitizationIterate_pow_eigenstate {α : ι → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hlam : 0 < lcuLambda α) {P : ι → Matrix n n ℂ} (hP : ∀ k, (P k).IsHermitian)
    (hP2 : ∀ k, P k * P k = 1) {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) {lam : ℝ}
    (heig : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P) v = (lam : ℂ) • v)
    (m : ℕ) (φ : EuclideanSpace ℂ n) :
    inner ℂ (Cslib.Quantum.prodState (lcuPrepareState α) φ)
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P ^ m)
          (Cslib.Quantum.prodState (lcuPrepareState α) v)) =
      (((Polynomial.Chebyshev.T ℝ (m : ℤ)).eval lam : ℝ) : ℂ) * inner ℂ φ v := by
  have hPunit : ∀ k, P k ∈ Matrix.unitaryGroup n ℂ :=
    fun k ↦ (hP k).mem_unitaryGroup_of_mul_self (hP2 k)
  have hIcc : lam ∈ Set.Icc (-1 : ℝ) 1 := lcu_eigenvalue_mem_Icc hα hlam hPunit hv heig
  have habs_le : |lam| ≤ 1 := abs_le.mpr hIcc
  have hGnorm : ‖lcuPrepareState α‖ = 1 := norm_lcuPrepareState hα hlam
  by_cases hlt : |lam| < 1
  · have hact := qubitizationIterate_action_2d hα hlam hP hP2 hv heig hlt
    let u₀ := Cslib.Quantum.prodState (lcuPrepareState α) v
    let s := Real.sqrt (1 - lam ^ 2)
    let u₁ := ((s⁻¹ : ℝ) : ℂ) •
      (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀ - (lam : ℂ) • u₀)
    have hpow : ∀ k : ℕ,
        Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P ^ k) u₀ =
          (Real.cos (k * Real.arccos lam) : ℂ) • u₀ -
            (Real.sin (k * Real.arccos lam) : ℂ) • u₁ := by
      intro k
      induction k with
      | zero => simp [pow_zero]
      | succ k ih =>
        rw [pow_succ', map_mul]
        change Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P)
            (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P ^ k) u₀) = _
        rw [ih, map_sub, map_smul, map_smul, hact.2.2.2.2.2.2.1, hact.2.2.2.2.2.2.2.1]
        have hcos : Real.cos (Real.arccos lam) = lam := Real.cos_arccos hIcc.1 hIcc.2
        have hsin : Real.sin (Real.arccos lam) = s := Real.sin_arccos lam
        have hangle : ((k + 1 : ℕ) : ℝ) * Real.arccos lam =
            (k : ℝ) * Real.arccos lam + Real.arccos lam := by push_cast; ring
        rw [hangle, Real.cos_add, Real.sin_add, hcos, hsin]
        simp only [smul_sub, smul_add, smul_smul, Complex.ofReal_sub, Complex.ofReal_add,
          Complex.ofReal_mul]
        module
    rw [hpow m, inner_sub_right, inner_smul_right, inner_smul_right, hact.2.2.2.1 φ, mul_zero,
      sub_zero, Cslib.Quantum.inner_prodState]
    have hGG : inner ℂ (lcuPrepareState α) (lcuPrepareState α) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hGnorm]; simp
    rw [hGG, one_mul]
    have hT : (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval lam = Real.cos (m * Real.arccos lam) := by
      have h := Polynomial.Chebyshev.T_real_cos (n := (m : ℤ)) (θ := Real.arccos lam)
      rw [Real.cos_arccos hIcc.1 hIcc.2] at h
      simpa using h
    rw [hT]
  · have habs_eq : |lam| = 1 := le_antisymm habs_le (not_lt.mp hlt)
    let u₀ := Cslib.Quantum.prodState (lcuPrepareState α) v
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [Cslib.Quantum.norm_prodState, hGnorm, hv, mul_one]
    have hUu₀_norm : ‖Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀‖ = 1 := by
      rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (lcuSelect P)).mp
        (lcuSelect_mem_unitaryGroup hP hP2) u₀, hu₀_norm]
    have hinner_self : inner ℂ u₀ (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀) =
        (lam : ℂ) := by
      rw [inner_prodState_lcuSelect_prodState hα hlam P v v, heig, inner_smul_right]
      have hvv : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
      rw [hvv, mul_one]
    have hUu₀ : Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀ = (lam : ℂ) • u₀ := by
      have hdiff : ‖Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀ -
          (lam : ℂ) • u₀‖ ^ 2 = 0 := by
        have h1 : ((‖Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀ -
            (lam : ℂ) • u₀‖ ^ 2 : ℝ) : ℂ) =
            inner ℂ (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀ - (lam : ℂ) • u₀)
              (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀ - (lam : ℂ) • u₀) := by
          rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal] at h1
        have hsym : inner ℂ (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀) u₀ =
            (lam : ℂ) := by
          rw [← inner_conj_symm, hinner_self, Complex.conj_ofReal]
        have huu : inner ℂ (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀)
            (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hUu₀_norm]; simp
        have h00 : inner ℂ u₀ u₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₀_norm]; simp
        rw [hinner_self, hsym, huu, h00] at h1
        have hlam_sq : lam ^ 2 = 1 := by
          rw [← sq_abs, habs_eq]; norm_num
        have hre := congrArg Complex.re h1
        simp only [Complex.ofReal_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
          Complex.ofReal_im, mul_one, mul_zero, sub_zero] at hre
        nlinarith [hlam_sq, hre]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    have hWu₀ : Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P) u₀ =
        (lam : ℂ) • u₀ := by
      rw [qubitizationIterate_eq, map_mul]
      change Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (ancillaReflection (lcuPrepareState α))
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (lcuSelect P) u₀) = _
      rw [hUu₀, map_smul, ancillaReflection_apply_prodState_self hGnorm]
    have hWpow : ∀ k : ℕ,
        Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P ^ k) u₀ =
          ((lam : ℂ) ^ k) • u₀ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', map_mul]
        change Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P)
            (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P ^ k) u₀) = _
        rw [ih, map_smul, hWu₀, smul_smul, ← pow_succ]
    rw [hWpow m, inner_smul_right, Cslib.Quantum.inner_prodState]
    have hGG : inner ℂ (lcuPrepareState α) (lcuPrepareState α) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hGnorm]; simp
    rw [hGG, one_mul]
    congr 1
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs_eq with rfl | rfl
    · simp [Polynomial.Chebyshev.T_eval_one]
    · simp [Int.negOnePow_def]

/-- Full Chebyshev block-encoding theorem (`main.tex:378`, `main.tex:680`): for any state
`|ψ⟩_s`, the `m`-th power of the qubitization walk iterate block-encodes the `m`-th Chebyshev
polynomial `T_m(H)`:
`⟨G|_a ⟨φ|_s W^m |G⟩_a |ψ⟩_s = ⟨φ | T_m(H) | ψ⟩`. -/
theorem qubitizationIterate_pow_blockEncoding {α : ι → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hlam : 0 < lcuLambda α) {P : ι → Matrix n n ℂ} (hP : ∀ k, (P k).IsHermitian)
    (hP2 : ∀ k, P k * P k = 1) (m : ℕ) (φ ψ : EuclideanSpace ℂ n) :
    inner ℂ (Cslib.Quantum.prodState (lcuPrepareState α) φ)
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (qubitizationIterate α P ^ m)
          (Cslib.Quantum.prodState (lcuPrepareState α) ψ)) =
      inner ℂ φ (chebyshevKrylovState (normalizedLcuHam α P) ψ m) := by
  have hH_herm : (normalizedLcuHam α P).IsHermitian := by
    rw [normalizedLcuHam_eq, lcuHam_eq_sum, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, RCLike.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, (hP k).eq]
  let b := hH_herm.eigenvectorBasis
  have hψ_exp : ψ = ∑ j : n, inner ℂ (b j) ψ • b j := (b.sum_repr' ψ).symm
  have hprod_exp : Cslib.Quantum.prodState (lcuPrepareState α) ψ =
      ∑ j : n, inner ℂ (b j) ψ • Cslib.Quantum.prodState (lcuPrepareState α) (b j) := by
    conv_lhs => rw [hψ_exp]
    ext ⟨a, r⟩
    simp only [Cslib.Quantum.prodState_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have heig_b : ∀ j : n,
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P) (b j) =
        (hH_herm.eigenvalues j : ℂ) • b j := by
    intro j
    ext r
    rw [Matrix.ofLp_toEuclideanCLM]
    have h := congrFun (hH_herm.mulVec_eigenvectorBasis j) r
    simpa [b, Complex.real_smul] using h
  have hcheb_b : ∀ j : n,
      chebyshevKrylovState (normalizedLcuHam α P) (b j) m =
        (((Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (hH_herm.eigenvalues j) : ℝ) : ℂ) • b j := by
    intro j
    have hpoly : ∀ p : Polynomial ℂ,
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Polynomial.aeval (normalizedLcuHam α P) p) (b j) =
          (p.eval (hH_herm.eigenvalues j : ℂ)) • b j := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simp only [map_add, add_apply, Polynomial.eval_add, add_smul, ihp, ihq]
      | monomial k a =>
        have hpow : ∀ r : ℕ,
            Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P ^ r) (b j) =
              ((hH_herm.eigenvalues j : ℂ) ^ r) • b j := by
          intro r
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [pow_succ', map_mul]
            change Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P)
                (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (normalizedLcuHam α P ^ r) (b j)) = _
            rw [ihr, map_smul, heig_b j, smul_smul, pow_succ']
            rw [mul_comm]
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, map_mul, map_smul,
          map_one, one_apply_eq_self, smul_apply, mul_apply_eq_comp, Polynomial.eval_monomial,
          hpow k, smul_smul]
        rw [mul_comm]
    rw [chebyshevKrylovState_eq, polyKrylovState_eq_aeval_apply, hpoly,
      ← Polynomial.Chebyshev.complex_ofReal_eval_T]
  rw [hprod_exp, map_sum, inner_sum]
  conv_rhs => rw [hψ_exp]
  rw [chebyshevKrylovState_eq, polyKrylovState_eq_aeval_apply, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, inner_smul_right, inner_smul_right]
  have hnorm_b : ‖b j‖ = 1 := b.orthonormal.1 j
  rw [qubitizationIterate_pow_eigenstate hα hlam hP hP2 hnorm_b (heig_b j) m φ]
  have hcb := hcheb_b j
  rw [chebyshevKrylovState_eq, polyKrylovState_eq_aeval_apply] at hcb
  rw [hcb, inner_smul_right]

end QubitizationWalk

end Papers.arxiv_2501_05286

end
