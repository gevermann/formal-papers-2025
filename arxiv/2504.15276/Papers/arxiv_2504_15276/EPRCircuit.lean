module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas
   Parekh, James Sud, "Improved Algorithms for Quantum MaxCut via Partially Entangled
   Matchings", arXiv:2504.15276, https://arxiv.org/abs/2504.15276. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15276.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Commuting EPR Circuit Unitaries and Heisenberg Conjugation

This module defines the rotated Pauli operators `P = (X - Y) / √2` and `Q = (X + Y) / √2`, the
commuting two-qubit edge unitaries `exp(i γ P_u P_v)` from Algorithm 1 (`alg:matching_algo_epr`,
`eq:epr_chi`) of `arXiv:2504.15276`, and establishes the Heisenberg conjugation and parity
vanishing identities used to prove King (2023) Lemma 9 in `EPR.lean`.

## Main definitions

* `pauliP`, `pauliQ`: the rotated Pauli matrices `(X - Y) / √2` and `(X + Y) / √2`.
* `eprEdgeGate`, `eprEdgeGateSym2`, `eprEdgeProd`: commuting edge gates and products.
* `zeroKet`, `eprCircuitUnitary`, `eprCircuitKet`: the circuit state `|χ⟩ = U |0⟩^{⊗ n}`.
* `eprFactorA`: the neighbor-cosine factor `A_{ij} = ∏_{k ∈ N(i) \ {j}} cos(2 γ_{ik})`.

## Main results

* `eprEdgeGate_eq_exp`: `eprEdgeGate i j γ = NormedSpace.exp ((I * γ) • (P_i P_j))`.
* `norm_eprCircuitKet`: `‖eprCircuitKet G γ‖ = 1`.
* `trace_mul_pureState_eprCircuitKet`: `Tr(O |χ⟩⟨χ|) = (Uᴴ O U)_{0,0}`.
* `zeroExp_star_Z`: star conjugation `⟨0| (∏_{k ∈ T} U_{jk}ᴴ) Z_j (∏_{k ∈ T} U_{jk}) |0⟩`.
-/

public section

open Matrix Finset Complex
open scoped Kronecker

namespace Papers.arxiv_2504_15276

/-! ### Section 1: Rotated Pauli Operators `P = (X - Y) / √2` and `Q = (X + Y) / √2` -/

section RotatedPaulis

/-- The 1-qubit Hamiltonian `P = (1 / √2) (X - Y)` from Algorithm 1. -/
@[expose] noncomputable def pauliP : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliX - pauliY)

/-- The complementary rotated Pauli `Q = (1 / √2) (X + Y)` satisfying `P Q = i Z`. -/
@[expose] noncomputable def pauliQ : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliX + pauliY)

private theorem inv_sqrt_two_sq_complex :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; rfl

/-- `P` is Hermitian. -/
theorem isHermitian_pauliP : pauliP.IsHermitian := by
  rw [pauliP, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, Complex.star_def,
    Complex.conj_ofReal, isHermitian_pauliX.eq, isHermitian_pauliY.eq]

/-- `Q` is Hermitian. -/
theorem isHermitian_pauliQ : pauliQ.IsHermitian := by
  rw [pauliQ, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, Complex.star_def,
    Complex.conj_ofReal, isHermitian_pauliX.eq, isHermitian_pauliY.eq]

@[simp] theorem pauliP_mul_self : pauliP * pauliP = 1 := by
  rw [pauliP, smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_two_sq_complex]
  rw [sub_mul, mul_sub, mul_sub, pauliX_mul_self, pauliY_mul_self, pauliX_mul_pauliY,
    pauliY_mul_pauliX]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_eq_tauCeti, TauCeti.pauli_apply] <;> ring

@[simp] theorem pauliQ_mul_self : pauliQ * pauliQ = 1 := by
  rw [pauliQ, smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_two_sq_complex]
  rw [add_mul, mul_add, mul_add, pauliX_mul_self, pauliY_mul_self, pauliX_mul_pauliY,
    pauliY_mul_pauliX]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_eq_tauCeti, TauCeti.pauli_apply] <;> ring

theorem pauliP_mul_pauliQ : pauliP * pauliQ = I • pauliZ := by
  rw [pauliP, pauliQ, smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_two_sq_complex]
  rw [sub_mul, mul_add, mul_add, pauliX_mul_self, pauliY_mul_self, pauliX_mul_pauliY,
    pauliY_mul_pauliX]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_eq_tauCeti, TauCeti.pauli_apply] <;> ring

theorem pauliQ_mul_pauliP : pauliQ * pauliP = (-I) • pauliZ := by
  rw [pauliP, pauliQ, smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_two_sq_complex]
  rw [add_mul, mul_sub, mul_sub, pauliX_mul_self, pauliY_mul_self, pauliX_mul_pauliY,
    pauliY_mul_pauliX]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_eq_tauCeti, TauCeti.pauli_apply] <;> ring

theorem pauliP_mul_pauliZ : pauliP * pauliZ = (-I) • pauliQ := by
  rw [pauliP, pauliQ, smul_mul_assoc, sub_mul, pauliX_mul_pauliZ, pauliY_mul_pauliZ, smul_smul]
  ext i j; simp; ring

theorem pauliZ_mul_pauliP : pauliZ * pauliP = I • pauliQ := by
  rw [pauliP, pauliQ, mul_smul_comm, mul_sub, pauliZ_mul_pauliX, pauliZ_mul_pauliY, smul_smul]
  ext i j; simp; ring

theorem pauliQ_mul_pauliZ : pauliQ * pauliZ = I • pauliP := by
  rw [pauliP, pauliQ, smul_mul_assoc, add_mul, pauliX_mul_pauliZ, pauliY_mul_pauliZ, smul_smul]
  ext i j; simp; ring

theorem pauliZ_mul_pauliQ : pauliZ * pauliQ = (-I) • pauliP := by
  rw [pauliP, pauliQ, mul_smul_comm, mul_add, pauliZ_mul_pauliX, pauliZ_mul_pauliY, smul_smul]
  ext i j; simp; ring

/-- Decomposition of `embed2 hij hEPR` in the `{I, Z, P, Q}` basis:
`h^{EPR}_{ij} = (1 / 2)(I + Z_i Z_j + P_i Q_j + Q_i P_j)`. -/
theorem embed2_hEPR_eq_PQ {V : Type*} [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j) :
    embed2 hij hEPR = ((2 : ℂ)⁻¹) • ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) +
      embed1 i pauliZ * embed1 j pauliZ +
      embed1 i pauliP * embed1 j pauliQ +
      embed1 i pauliQ * embed1 j pauliP) := by
  rw [embed2_hEPR_eq hij]
  congr 1
  have hPQ : embed1 i pauliP * embed1 j pauliQ + embed1 i pauliQ * embed1 j pauliP =
      embed1 i pauliX * embed1 j pauliX - embed1 i pauliY * embed1 j pauliY := by
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq, inv_sqrt_two_sq_complex]
    simp only [pauliP, pauliQ, embed1_smul, embed1_add, embed1_sub, smul_mul_assoc, mul_smul_comm,
      sub_mul, add_mul, mul_add, mul_sub]
    ext σ τ; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; rw [hsq]; ring
  rw [add_assoc, hPQ]
  abel

/-- Decomposition of `embed2 hij hQMC` in the `{I, Z, P, Q}` basis:
`h^{QMC}_{ij} = (1 / 2)(I - Z_i Z_j - P_i P_j - Q_i Q_j)`. -/
theorem embed2_hQMC_eq_PQ {V : Type*} [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j) :
    embed2 hij hQMC = ((2 : ℂ)⁻¹) • ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
      embed1 i pauliZ * embed1 j pauliZ -
      embed1 i pauliP * embed1 j pauliP -
      embed1 i pauliQ * embed1 j pauliQ) := by
  rw [embed2_hQMC_eq hij]
  congr 1
  have hPP : embed1 i pauliP * embed1 j pauliP + embed1 i pauliQ * embed1 j pauliQ =
      embed1 i pauliX * embed1 j pauliX + embed1 i pauliY * embed1 j pauliY := by
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq, inv_sqrt_two_sq_complex]
    simp only [pauliP, pauliQ, embed1_smul, embed1_add, embed1_sub, smul_mul_assoc, mul_smul_comm,
      sub_mul, add_mul, mul_add, mul_sub]
    ext σ τ; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; rw [hsq]; ring
  ext σ τ
  have h := congrFun₂ hPP σ τ
  simp only [Matrix.add_apply, Matrix.sub_apply] at h ⊢
  linear_combination h

end RotatedPaulis

/-! ### Section 2: Commuting Edge Gates `exp(i γ P_u P_v)` and Circuit State `|χ⟩` -/

section EPRCircuit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The 2-qubit commuting gate `exp(i γ P_i P_j) = cos(γ) I + i sin(γ) P_i P_j` (`i ≠ j`). -/
@[expose] noncomputable def eprEdgeGate (i j : V) (γ : ℝ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  (Real.cos γ : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) +
    (I * (Real.sin γ : ℂ)) • (embed1 i pauliP * embed1 j pauliP)

/-- Trigonometric expansion of `eprEdgeGate`. -/
theorem eprEdgeGate_eq_cos_sin (i j : V) (γ : ℝ) :
    eprEdgeGate i j γ =
      (Real.cos γ : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) +
        (I * (Real.sin γ : ℂ)) • (embed1 i pauliP * embed1 j pauliP) := rfl

/-- `eprEdgeGate i j γ` is symmetric in `i, j` when `i ≠ j`. -/
theorem eprEdgeGate_swap {i j : V} (hij : i ≠ j) (γ : ℝ) :
    eprEdgeGate i j γ = eprEdgeGate j i γ := by
  unfold eprEdgeGate
  rw [commute_embed1 hij pauliP pauliP]

/-- `P_i P_j` squares to `1` for `i ≠ j`. -/
theorem embed1_pauliP_mul_sq {i j : V} (hij : i ≠ j) :
    (embed1 i pauliP * embed1 j pauliP) * (embed1 i pauliP * embed1 j pauliP) = 1 := by
  calc (embed1 i pauliP * embed1 j pauliP) * (embed1 i pauliP * embed1 j pauliP)
      = embed1 i pauliP * (embed1 j pauliP * embed1 i pauliP) * embed1 j pauliP := by
        simp only [Matrix.mul_assoc]
    _ = embed1 i pauliP * (embed1 i pauliP * embed1 j pauliP) * embed1 j pauliP := by
        rw [commute_embed1 hij.symm pauliP pauliP]
    _ = (embed1 i pauliP * embed1 i pauliP) * (embed1 j pauliP * embed1 j pauliP) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [← embed1_mul, ← embed1_mul, pauliP_mul_self, embed1_one, embed1_one, mul_one]

/-- `P_i P_j` is Hermitian for `i ≠ j`. -/
theorem isHermitian_embed1_pauliP_mul {i j : V} (hij : i ≠ j) :
    (embed1 i pauliP * embed1 j pauliP).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_mul, embed1_conjTranspose, embed1_conjTranspose,
    isHermitian_pauliP.eq, commute_embed1 hij.symm pauliP pauliP]

/-- **Matrix exponential identity**: `eprEdgeGate i j γ = exp(i γ P_i P_j)` (`eq:epr_chi`). -/
theorem eprEdgeGate_eq_exp {i j : V} (hij : i ≠ j) (γ : ℝ) :
    eprEdgeGate i j γ = NormedSpace.exp ((I * (γ : ℂ)) • (embed1 i pauliP * embed1 j pauliP)) := by
  set M : Matrix (V → Fin 2) (V → Fin 2) ℂ := embed1 i pauliP * embed1 j pauliP
  have hM_herm : M.IsHermitian := isHermitian_embed1_pauliP_mul hij
  have hM_sq : M * M = 1 := embed1_pauliP_mul_sq hij
  set U : Matrix (V → Fin 2) (V → Fin 2) ℂ := hM_herm.eigenvectorUnitary.1
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hM_herm.eigenvectorUnitary.2
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hM_herm.eigenvectorUnitary.2
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Uᴴ.det, hdet⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU_mul
  have hspec : M = U * diagonal (fun k => (hM_herm.eigenvalues k : ℂ)) * U⁻¹ := by
    rw [hU_inv]
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hM_herm.spectral_theorem
  have heig : ∀ k, hM_herm.eigenvalues k = 1 ∨ hM_herm.eigenvalues k = -1 := fun k => by
    let v : (V → Fin 2) → ℂ := ⇑(hM_herm.eigenvectorBasis k)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 : ‖hM_herm.eigenvectorBasis k‖ = 1 := hM_herm.eigenvectorBasis.orthonormal.1 k
      have : hM_herm.eigenvectorBasis k = 0 := by
        ext σ; exact congrFun h0 σ
      rw [this, norm_zero] at h1; norm_num at h1
    have hMv : M *ᵥ v = (hM_herm.eigenvalues k : ℂ) • v := by
      simpa [Complex.real_smul] using hM_herm.mulVec_eigenvectorBasis k
    have hMMv : (M * M) *ᵥ v = ((hM_herm.eigenvalues k : ℂ) ^ 2) • v := by
      rw [← mulVec_mulVec, hMv, mulVec_smul, hMv, smul_smul, sq]
    rw [hM_sq, one_mulVec] at hMMv
    have hsqC : (hM_herm.eigenvalues k : ℂ) ^ 2 = 1 := by
      obtain ⟨σ, hσ⟩ : ∃ σ, v σ ≠ 0 := Function.ne_iff.mp hv_ne
      have h := congrFun hMMv σ
      simp only [Pi.smul_apply, smul_eq_mul] at h
      exact mul_right_cancel₀ hσ (by rw [one_mul]; exact h.symm)
    have hsqR : hM_herm.eigenvalues k ^ 2 = 1 := by exact_mod_cast hsqC
    exact sq_eq_one_iff.mp hsqR
  have harg : (I * (γ : ℂ)) • M =
      U * diagonal (fun k => (I * (γ : ℂ)) * (hM_herm.eigenvalues k : ℂ)) * U⁻¹ := by
    conv_lhs => rw [hspec]
    rw [← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext a b; by_cases hab : a = b <;> simp [hab]
  rw [harg, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal]
  have hexp_apply : ∀ (f : (V → Fin 2) → ℂ) (a : V → Fin 2),
      NormedSpace.exp f a = Complex.exp (f a) := fun f a => by
    simp [Complex.exp_eq_exp_ℂ]
  have hdiag : diagonal (NormedSpace.exp (fun k => (I * (γ : ℂ)) * (hM_herm.eigenvalues k : ℂ))) =
      (Real.cos γ : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) +
        (I * (Real.sin γ : ℂ)) • diagonal (fun k => (hM_herm.eigenvalues k : ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [diagonal_apply_eq, hexp_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rcases heig a with ha | ha
      · rw [ha]
        have h1 : I * (γ : ℂ) * ((1 : ℝ) : ℂ) = (γ : ℂ) * I := by push_cast; ring
        rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.ofReal_one, mul_one]; ring
      · rw [ha]
        have h1 : I * (γ : ℂ) * ((-1 : ℝ) : ℂ) = ((-γ : ℝ) : ℂ) * I := by push_cast; ring
        rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
        simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring
    · simp [hab]
  rw [hdiag, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_one, hU_inv, hU_mul, ← hU_inv, ← hspec]
  rfl

/-- Product law `eprEdgeGate i j γ₁ * eprEdgeGate i j γ₂ = eprEdgeGate i j (γ₁ + γ₂)`. -/
theorem eprEdgeGate_mul {i j : V} (hij : i ≠ j) (γ₁ γ₂ : ℝ) :
    eprEdgeGate i j γ₁ * eprEdgeGate i j γ₂ = eprEdgeGate i j (γ₁ + γ₂) := by
  unfold eprEdgeGate
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_one,
    smul_mul_assoc, mul_smul_comm, smul_smul, embed1_pauliP_mul_sq hij]
  have hcos : (Real.cos (γ₁ + γ₂) : ℂ) =
      (Real.cos γ₁ : ℂ) * (Real.cos γ₂ : ℂ) +
        (I * (Real.sin γ₁ : ℂ)) * (I * (Real.sin γ₂ : ℂ)) := by
    rw [Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    have hI : I * I = -1 := Complex.I_mul_I
    linear_combination -((Real.sin γ₁ : ℂ) * (Real.sin γ₂ : ℂ)) * hI
  have hsin : I * (Real.sin (γ₁ + γ₂) : ℂ) =
      (Real.cos γ₁ : ℂ) * (I * (Real.sin γ₂ : ℂ)) +
        (I * (Real.sin γ₁ : ℂ)) * (Real.cos γ₂ : ℂ) := by
    rw [Real.sin_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  rw [hcos, hsin, add_smul, add_smul]
  abel

@[simp] theorem eprEdgeGate_zero (i j : V) : eprEdgeGate i j 0 = 1 := by
  simp [eprEdgeGate]

theorem eprEdgeGate_conjTranspose {i j : V} (hij : i ≠ j) (γ : ℝ) :
    (eprEdgeGate i j γ)ᴴ = eprEdgeGate i j (-γ) := by
  unfold eprEdgeGate
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
    (isHermitian_embed1_pauliP_mul hij).eq]
  simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  congr 2; ring

theorem eprEdgeGate_mem_unitaryGroup {i j : V} (hij : i ≠ j) (γ : ℝ) :
    eprEdgeGate i j γ ∈ unitaryGroup (V → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change eprEdgeGate i j γ * (eprEdgeGate i j γ)ᴴ = 1
  rw [eprEdgeGate_conjTranspose hij, eprEdgeGate_mul hij, add_neg_cancel, eprEdgeGate_zero]

/-- Any two `embed1 u pauliP` commute (even when `u = v`). -/
theorem commute_embed1_pauliP (u v : V) :
    Commute (embed1 u pauliP) (embed1 v pauliP) := by
  by_cases huv : u = v
  · subst huv; exact Commute.refl _
  · exact commute_embed1 huv pauliP pauliP

/-- Every `eprEdgeGate` commutes with every other `eprEdgeGate`. -/
theorem commute_eprEdgeGate (u₁ v₁ u₂ v₂ : V) (γ₁ γ₂ : ℝ) :
    Commute (eprEdgeGate u₁ v₁ γ₁) (eprEdgeGate u₂ v₂ γ₂) := by
  unfold eprEdgeGate
  have hPP : Commute (embed1 u₁ pauliP * embed1 v₁ pauliP)
      (embed1 u₂ pauliP * embed1 v₂ pauliP) :=
    ((commute_embed1_pauliP u₁ u₂).mul_right (commute_embed1_pauliP u₁ v₂)).mul_left
      ((commute_embed1_pauliP v₁ u₂).mul_right (commute_embed1_pauliP v₁ v₂))
  have h1 : Commute ((Real.cos γ₁ : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ))
      ((Real.cos γ₂ : ℂ) • 1 +
        (I * (Real.sin γ₂ : ℂ)) • (embed1 u₂ pauliP * embed1 v₂ pauliP)) :=
    (Commute.one_left _).smul_left _
  have h2 : Commute ((I * (Real.sin γ₁ : ℂ)) • (embed1 u₁ pauliP * embed1 v₁ pauliP))
      ((Real.cos γ₂ : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) :=
    (Commute.one_right _).smul_right _
  have h3 : Commute ((I * (Real.sin γ₁ : ℂ)) • (embed1 u₁ pauliP * embed1 v₁ pauliP))
      ((I * (Real.sin γ₂ : ℂ)) • (embed1 u₂ pauliP * embed1 v₂ pauliP)) :=
    (hPP.smul_left _).smul_right _
  exact h1.add_left (h2.add_right h3)

/-- Symmetrized edge gate `eprEdgeGateSym2 e γ` on unordered pairs `e : Sym2 V`
(equals `1` on diagonal pairs). -/
@[expose] noncomputable def eprEdgeGateSym2 (e : Sym2 V) (γ : ℝ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  Sym2.lift ⟨fun i j => if i ≠ j then eprEdgeGate i j γ else 1, fun i j => by
    dsimp only
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, ite_eq_left hij.symm, eprEdgeGate_swap hij]
    · have heq : i = j := not_not.mp hij
      subst heq; simp⟩ e

@[simp] theorem eprEdgeGateSym2_mk {i j : V} (hij : i ≠ j) (γ : ℝ) :
    eprEdgeGateSym2 s(i, j) γ = eprEdgeGate i j γ := by
  simp [eprEdgeGateSym2, hij]

theorem commute_eprEdgeGateSym2 (e₁ e₂ : Sym2 V) (γ₁ γ₂ : ℝ) :
    Commute (eprEdgeGateSym2 e₁ γ₁) (eprEdgeGateSym2 e₂ γ₂) := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      simp only [eprEdgeGateSym2, Sym2.lift_mk]
      split_ifs
      · exact commute_eprEdgeGate u₁ v₁ u₂ v₂ γ₁ γ₂
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.one_left _

theorem eprEdgeGateSym2_mem_unitaryGroup (e : Sym2 V) (γ : ℝ) :
    eprEdgeGateSym2 e γ ∈ unitaryGroup (V → Fin 2) ℂ := by
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i ≠ j
    · rw [eprEdgeGateSym2_mk hij]; exact eprEdgeGate_mem_unitaryGroup hij γ
    · have heq : i = j := not_not.mp hij
      subst heq
      simp only [eprEdgeGateSym2, Sym2.lift_mk, ne_eq, not_true_eq_false, ↓reduceIte]
      exact Submonoid.one_mem _

/-- Diagonal edge gate `eprEdgeGateSym2 s(a, a) γ = 1`. -/
theorem eprEdgeGateSym2_diag (a : V) (γ : ℝ) : eprEdgeGateSym2 s(a, a) γ = 1 := by
  simp [eprEdgeGateSym2]

/-- Product of commuting edge gates over an arbitrary finset `E` of edges. -/
@[expose] noncomputable def eprEdgeProd (E : Finset (Sym2 V)) (γ : Sym2 V → ℝ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  E.noncommProd (fun e => eprEdgeGateSym2 e (γ e))
    fun e₁ _ e₂ _ _ => commute_eprEdgeGateSym2 e₁ e₂ (γ e₁) (γ e₂)

theorem eprEdgeProd_empty (γ : Sym2 V → ℝ) :
    eprEdgeProd (∅ : Finset (Sym2 V)) γ = 1 :=
  Finset.noncommProd_empty _ _

theorem eprEdgeProd_insert {e : Sym2 V} {E : Finset (Sym2 V)} (he : e ∉ E) (γ : Sym2 V → ℝ) :
    eprEdgeProd (insert e E) γ = eprEdgeGateSym2 e (γ e) * eprEdgeProd E γ :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ he

/-- Noncommutative product representation of `eprEdgeProd`. -/
theorem eprEdgeProd_eq_noncommProd (E : Finset (Sym2 V)) (γ : Sym2 V → ℝ) :
    eprEdgeProd E γ =
      E.noncommProd (fun e => eprEdgeGateSym2 e (γ e))
        fun e₁ _ e₂ _ _ => commute_eprEdgeGateSym2 e₁ e₂ (γ e₁) (γ e₂) := rfl

theorem commute_eprEdgeProd_of_forall {E : Finset (Sym2 V)} {γ : Sym2 V → ℝ}
    {M : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (h : ∀ e ∈ E, Commute (eprEdgeGateSym2 e (γ e)) M) :
    Commute (eprEdgeProd E γ) M := by
  classical
  induction E using Finset.induction_on with
  | empty => rw [eprEdgeProd_empty]; exact Commute.one_left M
  | @insert e E' he ih =>
    rw [eprEdgeProd_insert he]
    exact (h e (mem_insert_self _ _)).mul_left (ih fun e' he' => h e' (mem_insert_of_mem he'))

theorem eprEdgeProd_mem_unitaryGroup (E : Finset (Sym2 V)) (γ : Sym2 V → ℝ) :
    eprEdgeProd E γ ∈ unitaryGroup (V → Fin 2) ℂ := by
  classical
  induction E using Finset.induction_on with
  | empty => rw [eprEdgeProd_empty]; exact Submonoid.one_mem _
  | @insert e E' he ih =>
    rw [eprEdgeProd_insert he]
    exact Submonoid.mul_mem _ (eprEdgeGateSym2_mem_unitaryGroup e (γ e)) ih

/-- The all-zero computational basis state `|0⟩^{⊗ n}` on `V`. -/
noncomputable def zeroKet : EuclideanSpace ℂ (V → Fin 2) :=
  WithLp.toLp 2 (fun σ => if σ = fun _ => 0 then 1 else 0)

/-- `‖|0⟩^{⊗ n}‖ = 1`. -/
theorem norm_zeroKet : ‖(zeroKet : EuclideanSpace ℂ (V → Fin 2))‖ = 1 := by
  have hsq : ‖(zeroKet : EuclideanSpace ℂ (V → Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (fun _ : V => (0 : Fin 2))]
    · simp [zeroKet]
    · intro σ _ hσ; simp [zeroKet, hσ]
    · intro h; exact absurd (mem_univ _) h
  nlinarith [norm_nonneg (zeroKet : EuclideanSpace ℂ (V → Fin 2))]

/-- The Algorithm 1 / King (2023) commuting circuit unitary
`U = ∏_{(u,v) ∈ E} exp(i γ_{uv} P_u P_v)` (`eq:epr_chi`). -/
@[expose] noncomputable def eprCircuitUnitary (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : Sym2 V → ℝ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  eprEdgeProd G.edgeFinset γ

/-- Edge-product representation of `eprCircuitUnitary`. -/
theorem eprCircuitUnitary_eq_edgeProd (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : Sym2 V → ℝ) : eprCircuitUnitary G γ = eprEdgeProd G.edgeFinset γ := rfl

/-- The Algorithm 1 / King (2023) output state `|χ⟩ = U |0⟩^{⊗ n}` (`eq:epr_chi`). -/
@[expose] noncomputable def eprCircuitKet (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : Sym2 V → ℝ) : EuclideanSpace ℂ (V → Fin 2) :=
  WithLp.toLp 2 (eprCircuitUnitary G γ *ᵥ (zeroKet : EuclideanSpace ℂ (V → Fin 2)).ofLp)

/-- `‖|χ⟩‖ = 1` for every angle assignment `γ`. -/
theorem norm_eprCircuitKet (G : SimpleGraph V) [DecidableRel G.Adj] (γ : Sym2 V → ℝ) :
    ‖eprCircuitKet G γ‖ = 1 := by
  set U := eprCircuitUnitary G γ
  have hU : Uᴴ * U = 1 := by
    simpa [U, eprCircuitUnitary, star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (eprEdgeProd_mem_unitaryGroup G.edgeFinset γ)
  have hsq : ‖eprCircuitKet G γ‖ ^ 2 = 1 := by
    have hC : ((‖eprCircuitKet G γ‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      have h1 : ∑ σ : V → Fin 2, ((‖(eprCircuitKet G γ).ofLp σ‖ : ℂ) ^ 2) =
          star (U *ᵥ (zeroKet : EuclideanSpace ℂ (V → Fin 2)).ofLp) ⬝ᵥ
            (U *ᵥ (zeroKet : EuclideanSpace ℂ (V → Fin 2)).ofLp) := by
        simp only [dotProduct, Pi.star_apply, eprCircuitKet, WithLp.ofLp_toLp]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Complex.star_def, Complex.conj_mul']
      rw [h1, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one]
      simp only [dotProduct, Pi.star_apply, zeroKet, WithLp.ofLp_toLp]
      rw [Finset.sum_eq_single (fun _ : V => (0 : Fin 2))]
      · simp
      · intro σ _ hσ; simp [hσ]
      · intro h; exact absurd (mem_univ _) h
    exact_mod_cast hC
  nlinarith [norm_nonneg (eprCircuitKet G γ)]

/-- Expectation value `Tr(O |χ⟩⟨χ|) = (Uᴴ O U)_{0, 0}` on the all-zero basis state. -/
theorem trace_mul_pureState_eprCircuitKet (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : Sym2 V → ℝ) (O : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    (O * Cslib.Quantum.pureState (eprCircuitKet G γ)).trace =
      ((eprCircuitUnitary G γ)ᴴ * O * eprCircuitUnitary G γ) (fun _ => 0) (fun _ => 0) := by
  set U := eprCircuitUnitary G γ
  set z0 : V → Fin 2 := fun _ => 0
  have hket : ∀ σ, (eprCircuitKet G γ).ofLp σ = U σ z0 := fun σ => by
    simp only [eprCircuitKet, WithLp.ofLp_toLp, mulVec, dotProduct, zeroKet]
    rw [Finset.sum_eq_single z0]
    · simp [z0, U]
    · intro τ _ hτ
      have hne : τ ≠ fun _ => 0 := hτ
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
    hket, conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => by ring

end EPRCircuit

/-! ### Section 3: Proof of King (2023) Lemma 9 via Heisenberg Conjugation -/

section KingLemma9

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neighbor-cosine factor `A_{ij} = ∏_{k ∈ N(i) \ {j}} cos(2 γ_{ik})` (`main.tex` line 315). -/
@[expose] noncomputable def eprFactorA (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : Sym2 V → ℝ) (i j : V) : ℝ :=
  ∏ k ∈ (G.neighborFinset i).erase j, Real.cos (2 * γ s(i, k))

/-- Neighbor-product representation of `eprFactorA`. -/
theorem eprFactorA_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : Sym2 V → ℝ) (i j : V) :
    eprFactorA G γ i j = ∏ k ∈ (G.neighborFinset i).erase j, Real.cos (2 * γ s(i, k)) := rfl

/-- Shortcut notation for the all-zero computational basis expectation `M_{0,0}`. -/
abbrev zeroExp (M : Matrix (V → Fin 2) (V → Fin 2) ℂ) : ℂ :=
  M (fun _ => 0) (fun _ => 0)

omit [Fintype V] [DecidableEq V] in
/-- Matrix entry formula for `zeroExp`. -/
theorem zeroExp_eq_entry (M : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    zeroExp M = M (fun _ => 0) (fun _ => 0) := rfl

theorem zeroExp_mul_embed1_pauliZ (k : V) (M : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    zeroExp (M * embed1 k pauliZ) = zeroExp M := by
  simp only [zeroExp, Matrix.mul_apply, embed1_entry]
  rw [Finset.sum_eq_single (fun _ : V => (0 : Fin 2))]
  · simp [pauliZ_eq_tauCeti, TauCeti.pauli_apply]
  · intro σ _ hσ
    by_cases h : ∀ v, v ≠ k → σ v = (0 : Fin 2)
    · have hne : σ k ≠ 0 := fun hk => hσ (funext fun v => by
        by_cases hv : v = k
        · subst hv; exact hk
        · exact h v hv)
      rw [ite_eq_left h]
      have hsk : σ k = 1 := by omega
      have hZ : pauliZ (σ k) 0 = 0 := by rw [hsk]; simp [pauliZ_eq_tauCeti, TauCeti.pauli_apply]
      rw [hZ, mul_zero]
    · rw [ite_eq_right h, mul_zero]
  · intro h; exact absurd (mem_univ _) h

theorem zeroExp_embed1_pauliZ_mul (k : V) (M : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    zeroExp (embed1 k pauliZ * M) = zeroExp M := by
  simp only [zeroExp, Matrix.mul_apply, embed1_entry]
  rw [Finset.sum_eq_single (fun _ : V => (0 : Fin 2))]
  · simp [pauliZ_eq_tauCeti, TauCeti.pauli_apply]
  · intro σ _ hσ
    by_cases h : ∀ v, v ≠ k → (0 : Fin 2) = σ v
    · have hne : σ k ≠ 0 := fun hk => hσ (funext fun v => by
        by_cases hv : v = k
        · subst hv; exact hk
        · exact (h v hv).symm)
      rw [ite_eq_left h]
      have hsk : σ k = 1 := by omega
      have hZ : pauliZ 0 (σ k) = 0 := by rw [hsk]; simp [pauliZ_eq_tauCeti, TauCeti.pauli_apply]
      rw [hZ, zero_mul]
    · rw [ite_eq_right h, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- **Parity vanishing lemma**: if `M` commutes with `Z_k`, then `⟨0| P_k M |0⟩ = 0`. -/
theorem zeroExp_embed1_pauliP_mul_eq_zero {k : V}
    {M : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hcomm : Commute M (embed1 k pauliZ)) :
    zeroExp (embed1 k pauliP * M) = 0 := by
  have hanti : embed1 k pauliZ * embed1 k pauliP = -(embed1 k pauliP * embed1 k pauliZ) := by
    rw [← embed1_mul, ← embed1_mul, pauliZ_mul_pauliP, pauliP_mul_pauliZ, embed1_smul,
      embed1_smul, neg_smul, neg_neg]
  have heq : zeroExp (embed1 k pauliP * M) = -zeroExp (embed1 k pauliP * M) := by
    calc zeroExp (embed1 k pauliP * M)
        = zeroExp (embed1 k pauliZ * (embed1 k pauliP * M)) :=
          (zeroExp_embed1_pauliZ_mul k _).symm
      _ = zeroExp ((embed1 k pauliZ * embed1 k pauliP) * M) := by rw [Matrix.mul_assoc]
      _ = zeroExp (-(embed1 k pauliP * embed1 k pauliZ) * M) := by rw [hanti]
      _ = -zeroExp ((embed1 k pauliP * embed1 k pauliZ) * M) := by simp [zeroExp]
      _ = -zeroExp (embed1 k pauliP * (embed1 k pauliZ * M)) := by rw [Matrix.mul_assoc]
      _ = -zeroExp (embed1 k pauliP * (M * embed1 k pauliZ)) := by rw [hcomm.symm]
      _ = -zeroExp ((embed1 k pauliP * M) * embed1 k pauliZ) := by rw [Matrix.mul_assoc]
      _ = -zeroExp (embed1 k pauliP * M) := by rw [zeroExp_mul_embed1_pauliZ]
  have h2 : (2 : ℂ) * zeroExp (embed1 k pauliP * M) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Similarly, if `M` commutes with `Z_k`, then `⟨0| Q_k M |0⟩ = 0`. -/
theorem zeroExp_embed1_pauliQ_mul_eq_zero {k : V}
    {M : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hcomm : Commute M (embed1 k pauliZ)) :
    zeroExp (embed1 k pauliQ * M) = 0 := by
  have hanti : embed1 k pauliZ * embed1 k pauliQ = -(embed1 k pauliQ * embed1 k pauliZ) := by
    rw [← embed1_mul, ← embed1_mul, pauliZ_mul_pauliQ, pauliQ_mul_pauliZ, embed1_smul,
      embed1_smul, neg_smul]
  have heq : zeroExp (embed1 k pauliQ * M) = -zeroExp (embed1 k pauliQ * M) := by
    calc zeroExp (embed1 k pauliQ * M)
        = zeroExp (embed1 k pauliZ * (embed1 k pauliQ * M)) :=
          (zeroExp_embed1_pauliZ_mul k _).symm
      _ = zeroExp ((embed1 k pauliZ * embed1 k pauliQ) * M) := by rw [Matrix.mul_assoc]
      _ = zeroExp (-(embed1 k pauliQ * embed1 k pauliZ) * M) := by rw [hanti]
      _ = -zeroExp ((embed1 k pauliQ * embed1 k pauliZ) * M) := by simp [zeroExp]
      _ = -zeroExp (embed1 k pauliQ * (embed1 k pauliZ * M)) := by rw [Matrix.mul_assoc]
      _ = -zeroExp (embed1 k pauliQ * (M * embed1 k pauliZ)) := by rw [hcomm.symm]
      _ = -zeroExp ((embed1 k pauliQ * M) * embed1 k pauliZ) := by rw [Matrix.mul_assoc]
      _ = -zeroExp (embed1 k pauliQ * M) := by rw [zeroExp_mul_embed1_pauliZ]
  have h2 : (2 : ℂ) * zeroExp (embed1 k pauliQ * M) = 0 := by linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Single-gate Heisenberg conjugation of `Z_i` by `U_{ik}` (`i ≠ k`):
`U_{ik}ᴴ Z_i U_{ik} = cos(2 γ) Z_i - sin(2 γ) Q_i P_k`. -/
theorem conj_embed1_pauliZ_by_gate {i k : V} (hik : i ≠ k) (γ : ℝ) :
    (eprEdgeGate i k γ)ᴴ * embed1 i pauliZ * eprEdgeGate i k γ =
      (Real.cos (2 * γ) : ℂ) • embed1 i pauliZ -
        (Real.sin (2 * γ) : ℂ) • (embed1 i pauliQ * embed1 k pauliP) := by
  have hanti : (embed1 i pauliP * embed1 k pauliP) * embed1 i pauliZ =
      -(embed1 i pauliZ * (embed1 i pauliP * embed1 k pauliP)) := by
    calc (embed1 i pauliP * embed1 k pauliP) * embed1 i pauliZ
        = embed1 i pauliP * (embed1 k pauliP * embed1 i pauliZ) := by rw [Matrix.mul_assoc]
      _ = embed1 i pauliP * (embed1 i pauliZ * embed1 k pauliP) := by
          rw [commute_embed1 hik.symm pauliP pauliZ]
      _ = (embed1 i pauliP * embed1 i pauliZ) * embed1 k pauliP := by rw [← Matrix.mul_assoc]
      _ = (-(embed1 i pauliZ * embed1 i pauliP)) * embed1 k pauliP := by
          rw [← embed1_mul, ← embed1_mul, pauliP_mul_pauliZ, pauliZ_mul_pauliP, embed1_smul,
            embed1_smul, neg_smul]
      _ = -(embed1 i pauliZ * (embed1 i pauliP * embed1 k pauliP)) := by
          rw [neg_mul, Matrix.mul_assoc]
  have hswap : (eprEdgeGate i k γ)ᴴ * embed1 i pauliZ = embed1 i pauliZ * eprEdgeGate i k γ := by
    rw [eprEdgeGate_conjTranspose hik]
    unfold eprEdgeGate
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, hanti]
    ext σ τ; simp
  rw [hswap, Matrix.mul_assoc, eprEdgeGate_mul hik, ← two_mul]
  unfold eprEdgeGate
  rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, ← Matrix.mul_assoc, ← embed1_mul,
    pauliZ_mul_pauliP, embed1_smul, smul_mul_assoc, smul_smul]
  have hI2 : I * (Real.sin (2 * γ) : ℂ) * I = -(Real.sin (2 * γ) : ℂ) := by
    calc I * (Real.sin (2 * γ) : ℂ) * I = (I * I) * (Real.sin (2 * γ) : ℂ) := by ring
      _ = -(Real.sin (2 * γ) : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hI2, neg_smul, sub_eq_add_neg]

/-- Single-gate Heisenberg conjugation of `Q_i` by `U_{ik}` (`i ≠ k`):
`U_{ik}ᴴ Q_i U_{ik} = cos(2 γ) Q_i + sin(2 γ) Z_i P_k`. -/
theorem conj_embed1_pauliQ_by_gate {i k : V} (hik : i ≠ k) (γ : ℝ) :
    (eprEdgeGate i k γ)ᴴ * embed1 i pauliQ * eprEdgeGate i k γ =
      (Real.cos (2 * γ) : ℂ) • embed1 i pauliQ +
        (Real.sin (2 * γ) : ℂ) • (embed1 i pauliZ * embed1 k pauliP) := by
  have hanti : (embed1 i pauliP * embed1 k pauliP) * embed1 i pauliQ =
      -(embed1 i pauliQ * (embed1 i pauliP * embed1 k pauliP)) := by
    calc (embed1 i pauliP * embed1 k pauliP) * embed1 i pauliQ
        = embed1 i pauliP * (embed1 k pauliP * embed1 i pauliQ) := by rw [Matrix.mul_assoc]
      _ = embed1 i pauliP * (embed1 i pauliQ * embed1 k pauliP) := by
          rw [commute_embed1 hik.symm pauliP pauliQ]
      _ = (embed1 i pauliP * embed1 i pauliQ) * embed1 k pauliP := by rw [← Matrix.mul_assoc]
      _ = (-(embed1 i pauliQ * embed1 i pauliP)) * embed1 k pauliP := by
          rw [← embed1_mul, ← embed1_mul, pauliP_mul_pauliQ, pauliQ_mul_pauliP, embed1_smul,
            embed1_smul, neg_smul, neg_neg]
      _ = -(embed1 i pauliQ * (embed1 i pauliP * embed1 k pauliP)) := by
          rw [neg_mul, Matrix.mul_assoc]
  have hswap : (eprEdgeGate i k γ)ᴴ * embed1 i pauliQ = embed1 i pauliQ * eprEdgeGate i k γ := by
    rw [eprEdgeGate_conjTranspose hik]
    unfold eprEdgeGate
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, hanti]
    ext σ τ; simp
  rw [hswap, Matrix.mul_assoc, eprEdgeGate_mul hik, ← two_mul]
  unfold eprEdgeGate
  rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, ← Matrix.mul_assoc, ← embed1_mul,
    pauliQ_mul_pauliP, embed1_smul, smul_mul_assoc, smul_smul]
  have hI2 : I * (Real.sin (2 * γ) : ℂ) * (-I) = (Real.sin (2 * γ) : ℂ) := by
    calc I * (Real.sin (2 * γ) : ℂ) * (-I) = -(I * I) * (Real.sin (2 * γ) : ℂ) := by ring
      _ = (Real.sin (2 * γ) : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hI2]

/-- Single-gate Heisenberg conjugation of `P_i Q_j` by `U_{ij}` (`i ≠ j`):
`U_{ij}ᴴ (P_i Q_j) U_{ij} = cos(2 γ) P_i Q_j + sin(2 γ) Z_j`. -/
theorem conj_PQ_by_gate {i j : V} (hij : i ≠ j) (γ : ℝ) :
    (eprEdgeGate i j γ)ᴴ * (embed1 i pauliP * embed1 j pauliQ) * eprEdgeGate i j γ =
      (Real.cos (2 * γ) : ℂ) • (embed1 i pauliP * embed1 j pauliQ) +
        (Real.sin (2 * γ) : ℂ) • embed1 j pauliZ := by
  have hPcomm : Commute (eprEdgeGate i j γ)ᴴ (embed1 i pauliP) := by
    rw [eprEdgeGate_conjTranspose hij]
    unfold eprEdgeGate
    have h1 : Commute (embed1 i pauliP * embed1 j pauliP) (embed1 i pauliP) :=
      (Commute.refl _).mul_left (commute_embed1 hij.symm pauliP pauliP)
    exact ((Commute.one_left _).smul_left _).add_left (h1.smul_left _)
  calc (eprEdgeGate i j γ)ᴴ * (embed1 i pauliP * embed1 j pauliQ) * eprEdgeGate i j γ
      = embed1 i pauliP * ((eprEdgeGate j i γ)ᴴ * embed1 j pauliQ * eprEdgeGate j i γ) := by
        rw [← Matrix.mul_assoc, hPcomm.eq, Matrix.mul_assoc, Matrix.mul_assoc,
          eprEdgeGate_swap hij, ← Matrix.mul_assoc (eprEdgeGate j i γ)ᴴ]
    _ = embed1 i pauliP * ((Real.cos (2 * γ) : ℂ) • embed1 j pauliQ +
          (Real.sin (2 * γ) : ℂ) • (embed1 j pauliZ * embed1 i pauliP)) := by
        rw [conj_embed1_pauliQ_by_gate hij.symm γ]
    _ = (Real.cos (2 * γ) : ℂ) • (embed1 i pauliP * embed1 j pauliQ) +
          (Real.sin (2 * γ) : ℂ) • embed1 j pauliZ := by
        rw [mul_add, mul_smul_comm, mul_smul_comm]
        congr 2
        calc embed1 i pauliP * (embed1 j pauliZ * embed1 i pauliP)
            = (embed1 i pauliP * embed1 j pauliZ) * embed1 i pauliP := by rw [← Matrix.mul_assoc]
          _ = (embed1 j pauliZ * embed1 i pauliP) * embed1 i pauliP := by
              rw [commute_embed1 hij pauliP pauliZ]
          _ = embed1 j pauliZ * (embed1 i pauliP * embed1 i pauliP) := by rw [Matrix.mul_assoc]
          _ = embed1 j pauliZ := by rw [← embed1_mul, pauliP_mul_self, embed1_one, mul_one]

/-- `U_{ij}` commutes with `Z_i Z_j` (`i ≠ j`). -/
theorem commute_gate_ZZ {i j : V} (hij : i ≠ j) (γ : ℝ) :
    Commute (eprEdgeGate i j γ) (embed1 i pauliZ * embed1 j pauliZ) := by
  unfold eprEdgeGate
  have h1 : Commute (embed1 i pauliP * embed1 j pauliP) (embed1 i pauliZ * embed1 j pauliZ) := by
    rw [Commute, SemiconjBy]
    calc (embed1 i pauliP * embed1 j pauliP) * (embed1 i pauliZ * embed1 j pauliZ)
        = (embed1 i pauliP * embed1 i pauliZ) * (embed1 j pauliP * embed1 j pauliZ) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (embed1 j pauliP),
            commute_embed1 hij.symm pauliP pauliZ, Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = (embed1 i pauliZ * embed1 i pauliP) * (embed1 j pauliZ * embed1 j pauliP) := by
          rw [← embed1_mul, ← embed1_mul, ← embed1_mul, ← embed1_mul,
            pauliP_mul_pauliZ, pauliZ_mul_pauliP]
          simp only [embed1_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
          congr 1; ring
      _ = (embed1 i pauliZ * embed1 j pauliZ) * (embed1 i pauliP * embed1 j pauliP) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (embed1 i pauliP),
            commute_embed1 hij pauliP pauliZ, Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact ((Commute.one_left _).smul_left _).add_left (h1.smul_left _)

/-- `eprEdgeGateSym2 e γ` commutes with `embed1 v A` whenever `v ∉ e`. -/
theorem commute_eprEdgeGateSym2_embed1 {e : Sym2 V} {v : V} (hv : v ∉ e)
    (γ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (eprEdgeGateSym2 e γ) (embed1 v A) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mem_iff, not_or] at hv
    simp only [eprEdgeGateSym2, Sym2.lift_mk]
    split_ifs
    · unfold eprEdgeGate
      have h1 : Commute (embed1 a pauliP * embed1 b pauliP) (embed1 v A) :=
        (commute_embed1 (Ne.symm hv.1) pauliP A).mul_left (commute_embed1 (Ne.symm hv.2) pauliP A)
      exact ((Commute.one_left _).smul_left _).add_left (h1.smul_left _)
    · exact Commute.one_left _

/-- `eprEdgeProd E γ` commutes with `embed1 v A` whenever `∀ e ∈ E, v ∉ e`. -/
theorem commute_eprEdgeProd_embed1 {E : Finset (Sym2 V)} {v : V}
    (hv : ∀ e ∈ E, v ∉ e) (γ : Sym2 V → ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (eprEdgeProd E γ) (embed1 v A) :=
  commute_eprEdgeProd_of_forall fun e he => commute_eprEdgeGateSym2_embed1 (hv e he) (γ e) A

/-- Conjugation by a product of commuting unitaries splits across disjoint edge sets. -/
theorem eprEdgeProd_union {E₁ E₂ : Finset (Sym2 V)} (hdisj : Disjoint E₁ E₂)
    (γ : Sym2 V → ℝ) :
    eprEdgeProd (E₁ ∪ E₂) γ = eprEdgeProd E₁ γ * eprEdgeProd E₂ γ :=
  Finset.noncommProd_union_of_disjoint hdisj _ _

/-- Any edge product commutes with any other edge product. -/
theorem commute_eprEdgeProd (E₁ E₂ : Finset (Sym2 V)) (γ : Sym2 V → ℝ) :
    Commute (eprEdgeProd E₁ γ) (eprEdgeProd E₂ γ) :=
  commute_eprEdgeProd_of_forall fun e₁ _ =>
    (commute_eprEdgeProd_of_forall fun e₂ _ =>
      commute_eprEdgeGateSym2 e₂ e₁ (γ e₂) (γ e₁)).symm

/-- If `U ∈ unitaryGroup` commutes with `O`, then `Uᴴ O U = O`. -/
theorem conj_of_commute {U O : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (V → Fin 2) ℂ) (hcomm : Commute U O) :
    Uᴴ * O * U = O := by
  have hU' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc, hU', one_mul]

/-- Star conjugation of `Z_j`: for a finset `T` of neighbors of `j` (`j ∉ T`),
`⟨0| (∏_{k ∈ T} U_{jk}ᴴ) Z_j (∏_{k ∈ T} U_{jk}) |0⟩ = ∏_{k ∈ T} cos(2 γ_{jk})`. -/
theorem zeroExp_star_Z (j : V) (T : Finset V) (hj : j ∉ T) (γ : Sym2 V → ℝ) :
    zeroExp ((eprEdgeProd (T.image fun k => s(j, k)) γ)ᴴ * embed1 j pauliZ *
      eprEdgeProd (T.image fun k => s(j, k)) γ) =
      ((∏ k ∈ T, Real.cos (2 * γ s(j, k)) : ℝ) : ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.image_empty, eprEdgeProd_empty, conjTranspose_one, one_mul, mul_one]
    simp [zeroExp, embed1_entry, pauliZ_eq_tauCeti, TauCeti.pauli_apply]
  | @insert k T' hk ih =>
    have hjk : j ≠ k := fun h => hj (h ▸ mem_insert_self _ _)
    have hjT' : j ∉ T' := fun h => hj (mem_insert_of_mem h)
    have hnotimg : s(j, k) ∉ T'.image (fun x => s(j, x)) := by
      intro hmem
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmem
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
      · exact hk (h ▸ hx)
      · exact hjk h1
    have hprod : eprEdgeProd ((insert k T').image fun x => s(j, x)) γ =
        eprEdgeGate j k (γ s(j, k)) * eprEdgeProd (T'.image fun x => s(j, x)) γ := by
      rw [Finset.image_insert, eprEdgeProd_insert hnotimg, eprEdgeGateSym2_mk hjk]
    set W := eprEdgeProd (T'.image fun x => s(j, x)) γ
    have hW_comm_k : ∀ A, Commute W (embed1 k A) := fun A =>
      commute_eprEdgeProd_embed1 (fun e he => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        rw [Sym2.mem_iff, not_or]
        exact ⟨hjk.symm, fun h => hk (h ▸ hx)⟩) γ A
    have hWh_comm_k : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.IsHermitian →
        Commute Wᴴ (embed1 k A) := fun A hA => by
      have hc := hW_comm_k A
      have := congrArg Matrix.conjTranspose hc.eq
      rw [conjTranspose_mul, conjTranspose_mul, embed1_conjTranspose, hA.eq] at this
      exact this.symm
    have hstep : (eprEdgeGate j k (γ s(j, k)) * W)ᴴ * embed1 j pauliZ *
        (eprEdgeGate j k (γ s(j, k)) * W) =
        (Real.cos (2 * γ s(j, k)) : ℂ) • (Wᴴ * embed1 j pauliZ * W) -
        (Real.sin (2 * γ s(j, k)) : ℂ) • (embed1 k pauliP * (Wᴴ * embed1 j pauliQ * W)) := by
      calc (eprEdgeGate j k (γ s(j, k)) * W)ᴴ * embed1 j pauliZ * (eprEdgeGate j k (γ s(j, k)) * W)
          = Wᴴ * ((eprEdgeGate j k (γ s(j, k)))ᴴ * embed1 j pauliZ *
              eprEdgeGate j k (γ s(j, k))) * W := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = Wᴴ * ((Real.cos (2 * γ s(j, k)) : ℂ) • embed1 j pauliZ -
              (Real.sin (2 * γ s(j, k)) : ℂ) • (embed1 j pauliQ * embed1 k pauliP)) * W := by
            rw [conj_embed1_pauliZ_by_gate hjk]
        _ = (Real.cos (2 * γ s(j, k)) : ℂ) • (Wᴴ * embed1 j pauliZ * W) -
              (Real.sin (2 * γ s(j, k)) : ℂ) • (Wᴴ * (embed1 j pauliQ * embed1 k pauliP) * W) := by
            rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
        _ = _ := by
            congr 2
            calc Wᴴ * (embed1 j pauliQ * embed1 k pauliP) * W
                = Wᴴ * (embed1 k pauliP * embed1 j pauliQ) * W := by
                  rw [commute_embed1 hjk pauliQ pauliP]
              _ = (Wᴴ * embed1 k pauliP) * embed1 j pauliQ * W := by simp only [Matrix.mul_assoc]
              _ = (embed1 k pauliP * Wᴴ) * embed1 j pauliQ * W := by
                  rw [(hWh_comm_k pauliP isHermitian_pauliP).eq]
              _ = embed1 k pauliP * (Wᴴ * embed1 j pauliQ * W) := by simp only [Matrix.mul_assoc]
    rw [hprod, hstep]
    have hzero : zeroExp (embed1 k pauliP * (Wᴴ * embed1 j pauliQ * W)) = 0 := by
      refine zeroExp_embed1_pauliP_mul_eq_zero ?_
      exact ((hWh_comm_k pauliZ isHermitian_pauliZ).mul_left
        (commute_embed1 hjk pauliQ pauliZ)).mul_left (hW_comm_k pauliZ)
    have hsub : zeroExp ((Real.cos (2 * γ s(j, k)) : ℂ) • (Wᴴ * embed1 j pauliZ * W) -
        (Real.sin (2 * γ s(j, k)) : ℂ) • (embed1 k pauliP * (Wᴴ * embed1 j pauliQ * W))) =
        (Real.cos (2 * γ s(j, k)) : ℂ) * zeroExp (Wᴴ * embed1 j pauliZ * W) -
        (Real.sin (2 * γ s(j, k)) : ℂ) *
          zeroExp (embed1 k pauliP * (Wᴴ * embed1 j pauliQ * W)) := rfl
    rw [hsub, hzero, mul_zero, sub_zero, ih hjT', Finset.prod_insert hk, Complex.ofReal_mul]


end KingLemma9

end Papers.arxiv_2504_15276
