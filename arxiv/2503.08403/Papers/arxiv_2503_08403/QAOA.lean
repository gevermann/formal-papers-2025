module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Priestley, Petros Wallden, "A
   Practically Scalable Approach to the Closest Vector Problem for Sieving via QAOA with Fixed
   Angles", arXiv:2503.08403, https://arxiv.org/abs/2503.08403, DOI:
   https://doi.org/10.1088/2058-9565/ae4cc6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quantum Approximate Optimisation Algorithm (QAOA)

This module formalizes Section 2.3 (`sec:background-QAOA`, `main.tex:254-282`) of Priestley and
Wallden (`arXiv:2503.08403`) on `n`-qubit states `EuclideanSpace ℂ (Fin n → Bool)`, reusing
`CslibFrontier`'s canonical `Cslib.Quantum.{ket, measureProb, pauliXPow, pauliZPow}` and
`Cslib.BitString.{bitVal, signVal}` APIs:

* Single-qubit Pauli operators `sigmaX j`, `sigmaZ j`, and the binary-variable observable
  `bitOp j = (I - σ_j^z) / 2` (`main.tex:266, 437`).
* Problem Hamiltonian `costHamiltonian C` and phase-separation unitary
  `costUnitary γ H = exp(-i γ H)` (Eq. 5, `main.tex:260`).
* Mixer Hamiltonian `mixerHamiltonian n = -(1/2) ∑_j σ_j^x` and mixer unitary
  `mixerUnitary n β = exp(-i π β B) = ∏_j exp(i π β σ_j^x / 2)` (Eq. 6, `main.tex:264`),
  together with Euler's formula for involutions and the proof that the uniform superposition
  `|s⟩` is a ground state of `B`.
* Initial state `uniformState n = 2^{-n/2} ∑_z |z⟩` (`main.tex:268`, with a formalization note
  witness for the unnormalized factor `1 / √2` when `n ≠ 1`), `p`-layer QAOA ansatz
  `qaoaState H p γ β` (Eq. 7, `main.tex:270-275`), unitarity, norm preservation, expectation
  value formula, lower bound by `min_z C(z)`, and monotonicity in circuit depth `p`.

The asymptotic optimality limit `lim_{p → ∞} inf_{γ,β} ⟨γ, β | H_C | γ, β⟩ = min_z C(z)`
(Eq. 8, `main.tex:279`) is proved unconditionally in `Papers.arxiv_2503_08403.AdiabaticQAOA`.
-/

public section

namespace Papers.arxiv_2503_08403

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Matrix

/-! ### Single-qubit Pauli operators and binary observable `ẑ_j = (I - σ_j^z) / 2` -/

/-- Single-qubit Pauli-`X` operator `σ_j^x` acting on qubit `j` of an `n`-qubit system
(`main.tex:266`), defined directly via `Cslib.Quantum.pauliXPow`. -/
def sigmaX {n : ℕ} (j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliXPow (Pi.single j true)

/-- Single-qubit Pauli-`Z` operator `σ_j^z` acting on qubit `j` of an `n`-qubit system
(`main.tex:437`), defined directly via `Cslib.Quantum.pauliZPow`. -/
noncomputable def sigmaZ {n : ℕ} (j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZPow (Pi.single j true)

/-- Binary-variable observable `ẑ_j = (I - σ_j^z) / 2` (`main.tex:437`). -/
noncomputable def bitOp {n : ℕ} (j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((1 / 2 : ℂ)) • (1 - sigmaZ j)

theorem sigmaX_isHermitian {n : ℕ} (j : Fin n) : (sigmaX j).IsHermitian :=
  pauliXPow_isHermitian _

theorem sigmaZ_isHermitian {n : ℕ} (j : Fin n) : (sigmaZ j).IsHermitian :=
  pauliZPow_isHermitian _

theorem sigmaX_mul_self {n : ℕ} (j : Fin n) : sigmaX j * sigmaX j = 1 :=
  pauliXPow_mul_self _

theorem sigmaZ_mul_self {n : ℕ} (j : Fin n) : sigmaZ j * sigmaZ j = 1 :=
  pauliZPow_mul_self _

theorem sigmaX_commute {n : ℕ} (j k : Fin n) : Commute (sigmaX j) (sigmaX k) := by
  change pauliXPow (Pi.single j true) * pauliXPow (Pi.single k true) =
    pauliXPow (Pi.single k true) * pauliXPow (Pi.single j true)
  rw [pauliXPow_mul, pauliXPow_mul, add_comm]

theorem sigmaZ_commute {n : ℕ} (j k : Fin n) : Commute (sigmaZ j) (sigmaZ k) := by
  change pauliZPow (Pi.single j true) * pauliZPow (Pi.single k true) =
    pauliZPow (Pi.single k true) * pauliZPow (Pi.single j true)
  rw [pauliZPow_mul, pauliZPow_mul, add_comm]

/-- `σ_j^z` is diagonal with eigenvalue `(-1)^{z_j} = signVal (z j)` on `|z⟩`. -/
theorem sigmaZ_eq_diagonal {n : ℕ} (j : Fin n) :
    sigmaZ j = diagonal fun z : Fin n → Bool => (signVal (z j) : ℂ) := by
  ext y z
  rw [sigmaZ, pauliZPow_apply, diagonal_apply]
  split_ifs with h
  · subst h
    have hdot : Pi.single j true ⬝ᵥ y = y j := by
      rw [dotProduct, Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same]
        cases y j <;> rfl
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hdot]
  · rfl

/-- `ẑ_j = (I - σ_j^z) / 2` is diagonal with eigenvalue `bitVal ℂ (z j) ∈ {0, 1}` on `|z⟩`. -/
theorem bitOp_eq_diagonal {n : ℕ} (j : Fin n) :
    bitOp j = diagonal fun z : Fin n → Bool => bitVal ℂ (z j) := by
  ext y z
  rw [bitOp, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, sigmaZ_eq_diagonal,
    diagonal_apply, diagonal_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    have hs : (signVal (y j) : ℂ) = 1 - 2 * bitVal ℂ (y j) := by
      rw [signVal_eq_one_sub_two_mul_bitVal]
      cases y j <;> simp
    rw [hs]
    ring
  · simp

theorem bitOp_isHermitian {n : ℕ} (j : Fin n) : (bitOp j).IsHermitian := by
  rw [bitOp_eq_diagonal]
  refine isHermitian_diagonal_of_self_adjoint _ (funext fun z => ?_)
  cases h : z j <;> simp [h]

theorem bitOp_mul_self {n : ℕ} (j : Fin n) : bitOp j * bitOp j = bitOp j := by
  rw [bitOp_eq_diagonal, diagonal_mul_diagonal]
  congr 1
  funext z
  cases z j <;> simp

theorem bitOp_commute {n : ℕ} (j k : Fin n) : Commute (bitOp j) (bitOp k) := by
  change bitOp j * bitOp k = bitOp k * bitOp j
  rw [bitOp_eq_diagonal, bitOp_eq_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext z
  ring

/-- `ẑ_j |z⟩ = z_j |z⟩` on every computational basis state `|z⟩` (`main.tex:437`). -/
theorem toEuclideanCLM_bitOp_ket {n : ℕ} (j : Fin n) (z : Fin n → Bool) :
    toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (bitOp j) (ket z) =
      bitVal ℂ (z j) • ket z := by
  ext y
  rw [bitOp_eq_diagonal]
  change ((diagonal fun w => bitVal ℂ (w j)) *ᵥ (ket z).ofLp) y = _
  rw [mulVec_diagonal]
  by_cases h : y = z <;> simp [h]

/-- Coordinate action of `σ_j^x`: flipping bit `j` of a state vector. -/
theorem toEuclideanCLM_sigmaX_ofLp {n : ℕ} (j : Fin n)
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (z : Fin n → Bool) :
    (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (sigmaX j) ψ).ofLp z =
      ψ.ofLp (z + Pi.single j true) := by
  change (sigmaX j *ᵥ ψ.ofLp) z = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (z + Pi.single j true)]
  · simp [sigmaX, pauliXPow_apply]
  · intro w _ hne
    simp [sigmaX, pauliXPow_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix exponential intertwines with `Matrix.toEuclideanCLM`. -/
theorem toEuclideanCLM_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp A) =
      NormedSpace.exp (toEuclideanCLM (n := ι) (𝕜 := ℂ) A) := by
  set T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  have hT : HasSum (fun k : ℕ => (k.factorial : ℚ)⁻¹ • T ^ k) (NormedSpace.exp T) := by
    have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) T
    refine h0.congr_fun fun k => ?_
    rw [NormedSpace.expSeries_apply_eq, ← algebraMap_smul ℂ ((k.factorial : ℚ)⁻¹) (T ^ k)]
    congr 1
    simp
  let f : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →+ Matrix ι ι ℂ :=
    (toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.toRingEquiv.toAddMonoidHom
  have hcont : Continuous f := Matrix.continuous_toEuclideanCLM_symm (ι := ι) (𝕜 := ℂ)
  have hmap : HasSum (fun k : ℕ => (k.factorial : ℚ)⁻¹ • A ^ k)
      ((toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm (NormedSpace.exp T)) := by
    have hm := hT.map f hcont
    refine hm.congr_fun fun k => ?_
    symm
    change (toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm ((k.factorial : ℚ)⁻¹ • T ^ k) =
      (k.factorial : ℚ)⁻¹ • A ^ k
    rw [← algebraMap_smul ℂ ((k.factorial : ℚ)⁻¹) (T ^ k),
      ← algebraMap_smul ℂ ((k.factorial : ℚ)⁻¹) (A ^ k), map_smul, map_pow]
    simp [T]
  have heq : (toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm (NormedSpace.exp T) = NormedSpace.exp A := by
    conv_rhs => rw [NormedSpace.exp_eq_tsum_rat]
    exact hmap.tsum_eq.symm
  have happ := congrArg (toEuclideanCLM (n := ι) (𝕜 := ℂ)) heq
  simpa [T] using happ.symm

/-! ### Unitary evolution of Hermitian matrices and Euler's formula for involutions -/

/-- For any Hermitian matrix `H` and real time `t`, `exp(-i t H)` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ unitaryGroup ι ℂ := by
  set A : Matrix ι ι ℂ := (-Complex.I * (t : ℂ)) • H
  have hA_star : Aᴴ = -A := by
    simp only [A, conjTranspose_smul, hH.eq, star_mul', Complex.star_def, map_neg, Complex.conj_I,
      Complex.conj_ofReal]
    ext i j
    simp [mul_comm]
  have hstar_exp : (NormedSpace.exp A)ᴴ = (NormedSpace.exp A)⁻¹ := by
    rw [← Matrix.exp_conjTranspose, hA_star, Matrix.exp_neg]
  rw [mem_unitaryGroup_iff']
  change (NormedSpace.exp A)ᴴ * NormedSpace.exp A = 1
  rw [hstar_exp]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.isUnit_exp A))

/-- Exponential of a scalar multiple of an idempotent matrix `P^2 = P`:
`exp(c • P) = 1 + (exp c - 1) • P`. -/
private theorem exp_smul_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (c : ℂ) :
    NormedSpace.exp (c • P) = (1 : Matrix ι ι ℂ) + (Complex.exp c - 1) • P := by
  have hpow : ∀ k : ℕ, (c • P) ^ (k + 1) = c ^ (k + 1) • P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, smul_mul_smul_comm, hP, ← pow_succ]
  have hs : Summable fun k : ℕ => ((k.factorial : ℂ)⁻¹ * c ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq, smul_eq_mul] using
      NormedSpace.expSeries_summable' (𝕂 := ℂ) c
  have hscalar :
      HasSum (fun k : ℕ => ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1)) (Complex.exp c - 1) := by
    have hexp : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * c ^ k)) (Complex.exp c) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      simpa [smul_eq_mul] using hs.hasSum
    have htail := (hasSum_nat_add_iff' 1).mpr hexp
    simpa using htail
  have hhas_entry : ∀ i j : ι,
      HasSum (fun k : ℕ => (((k.factorial : ℚ)⁻¹ • (c • P) ^ k) i j))
        (((1 : Matrix ι ι ℂ) + (Complex.exp c - 1) • P) i j) := by
    intro i j
    rw [← hasSum_nat_add_iff' 1]
    have h0 : (((0 : ℕ).factorial : ℚ)⁻¹ • (c • P) ^ 0) i j = (1 : Matrix ι ι ℂ) i j := by simp
    have htail_eq :
        (fun k : ℕ => ((((k + 1).factorial : ℚ)⁻¹ • (c • P) ^ (k + 1)) i j)) =
          fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1)) * P i j := by
      funext k
      rw [hpow k, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def, smul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_range_one, h0, htail_eq]
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hscalar.mul_right (P i j)
  have hhas_mat :
      HasSum (fun k : ℕ => ((k.factorial : ℚ)⁻¹ • (c • P) ^ k))
        ((1 : Matrix ι ι ℂ) + (Complex.exp c - 1) • P) := by
    exact Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => hhas_entry i j
  simp only [NormedSpace.exp_eq_tsum_rat]
  exact hhas_mat.tsum_eq

/-- Euler's formula for a matrix involution `A * A = 1`:
`exp((i θ) • A) = cos(θ) • 1 + (i sin(θ)) • A`. -/
theorem exp_I_smul_of_mul_self_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A * A = 1) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • A) =
      Complex.cos θ • (1 : Matrix ι ι ℂ) + (Complex.I * Complex.sin θ) • A := by
  let P₁ : Matrix ι ι ℂ := ((1 / 2 : ℂ)) • (1 + A)
  let P₂ : Matrix ι ι ℂ := ((1 / 2 : ℂ)) • (1 - A)
  have hP₁ : P₁ * P₁ = P₁ := by
    simp only [P₁, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hA]
    ext i j; simp; ring
  have hP₂ : P₂ * P₂ = P₂ := by
    simp only [P₂, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hA]
    ext i j; simp; ring
  have hP₁₂ : P₁ * P₂ = 0 := by
    simp only [P₁, P₂, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hA]
    ext i j; simp; ring
  have hP₂₁ : P₂ * P₁ = 0 := by
    simp only [P₁, P₂, smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hA]
    ext i j; simp
  have hsplit : (Complex.I * (θ : ℂ)) • A =
      (Complex.I * (θ : ℂ)) • P₁ + (-(Complex.I * (θ : ℂ))) • P₂ := by
    ext i j
    simp only [P₁, P₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((Complex.I * (θ : ℂ)) • P₁) ((-(Complex.I * (θ : ℂ))) • P₂) := by
    change ((Complex.I * (θ : ℂ)) • P₁) * ((-(Complex.I * (θ : ℂ))) • P₂) =
      ((-(Complex.I * (θ : ℂ))) • P₂) * ((Complex.I * (θ : ℂ)) • P₁)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hP₁₂, smul_zero, smul_zero,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hP₂₁, smul_zero, smul_zero]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_idempotent hP₁,
    exp_smul_idempotent hP₂]
  have hprod :
      ((1 : Matrix ι ι ℂ) + (Complex.exp (Complex.I * θ) - 1) • P₁) *
        ((1 : Matrix ι ι ℂ) + (Complex.exp (-(Complex.I * θ)) - 1) • P₂) =
        1 + (Complex.exp (Complex.I * θ) - 1) • P₁ +
          (Complex.exp (-(Complex.I * θ)) - 1) • P₂ := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, hP₁₂, smul_zero, smul_zero, add_zero]
    abel
  rw [hprod]
  ext i j
  simp only [P₁, P₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Complex.cos, Complex.sin]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have he1 : Complex.exp (Complex.I * ↑θ) = Complex.exp (↑θ * Complex.I) := by rw [mul_comm]
  have he2 : Complex.exp (-(Complex.I * ↑θ)) = Complex.exp (-(↑θ * Complex.I)) := by rw [mul_comm]
  rw [he1, he2]
  field_simp [Complex.I_ne_zero]
  linear_combination (Complex.exp (↑θ * Complex.I) - Complex.exp (-(↑θ * Complex.I))) * A i j * hI2

/-! ### Section 2.3: Problem Hamiltonian, Mixer Hamiltonian, Initial State, and QAOA Ansatz -/

/-- The diagonal problem Hamiltonian `H_C` encoding a binary objective `C : (Fin n → Bool) → ℝ`
(`main.tex:258`). -/
noncomputable def costHamiltonian {n : ℕ} (C : (Fin n → Bool) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  diagonal fun z => (C z : ℂ)

/-- Entrywise formula for the diagonal problem Hamiltonian `costHamiltonian C`. -/
theorem costHamiltonian_apply {n : ℕ} (C : (Fin n → Bool) → ℝ) (y z : Fin n → Bool) :
    costHamiltonian C y z = if y = z then (C y : ℂ) else 0 := by
  simp [costHamiltonian, diagonal_apply]

/-- Coordinate action of `costHamiltonian C` on any `n`-qubit state vector. -/
theorem toEuclideanCLM_costHamiltonian_ofLp {n : ℕ} (C : (Fin n → Bool) → ℝ)
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (z : Fin n → Bool) :
    (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C) ψ).ofLp z =
      (C z : ℂ) * ψ.ofLp z := by
  change (costHamiltonian C *ᵥ ψ.ofLp) z = _
  rw [costHamiltonian, mulVec_diagonal]

/-- Every computational basis state `|z⟩` is an eigenstate of `costHamiltonian C` with
eigenvalue `C z`. -/
theorem toEuclideanCLM_costHamiltonian_ket {n : ℕ} (C : (Fin n → Bool) → ℝ) (z : Fin n → Bool) :
    toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C) (ket z) =
      (C z : ℂ) • ket z := by
  ext y
  rw [toEuclideanCLM_costHamiltonian_ofLp]
  by_cases h : y = z <;> simp [h]

theorem costHamiltonian_isHermitian {n : ℕ} (C : (Fin n → Bool) → ℝ) :
    (costHamiltonian C).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun z => by simp [Complex.conj_ofReal])

/-- Phase-separation unitary `U(γ, H) = exp(-i γ H)` (Eq. 5, `main.tex:260`). -/
noncomputable def costUnitary {n : ℕ} (γ : ℝ)
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * (γ : ℂ)) • H)

/-- Explicit diagonal form of `U(γ, H_C)` for any classical objective `C`. -/
theorem costUnitary_costHamiltonian {n : ℕ} (γ : ℝ) (C : (Fin n → Bool) → ℝ) :
    costUnitary γ (costHamiltonian C) =
      diagonal fun z => Complex.exp (-Complex.I * (γ : ℂ) * (C z : ℂ)) := by
  rw [costUnitary, costHamiltonian, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  have hhas :
      HasSum (fun k : ℕ =>
          ((k.factorial : ℚ)⁻¹ • ((-Complex.I * (γ : ℂ)) • fun w : Fin n → Bool => (C w : ℂ)) ^ k))
        (fun w : Fin n → Bool => Complex.exp (-Complex.I * (γ : ℂ) * (C w : ℂ))) := by
    rw [Pi.hasSum]
    intro w
    have hs := NormedSpace.expSeries_summable' (𝕂 := ℂ) ((-Complex.I * (γ : ℂ)) * (C w : ℂ))
    have hexp :
        HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * ((-Complex.I * (γ : ℂ)) * (C w : ℂ)) ^ k))
          (Complex.exp (-Complex.I * (γ : ℂ) * (C w : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ), mul_assoc]
      simpa [NormedSpace.expSeries_apply_eq, smul_eq_mul, mul_assoc] using hs.hasSum
    have heq :
        (fun k : ℕ =>
          (((k.factorial : ℚ)⁻¹ • ((-Complex.I * (γ : ℂ)) • fun u : Fin n → Bool => (C u : ℂ)) ^ k)
            w)) =
        fun k : ℕ => ((k.factorial : ℂ)⁻¹ * ((-Complex.I * (γ : ℂ)) * (C w : ℂ)) ^ k) := by
      funext k
      simp [Rat.smul_def, smul_eq_mul]
    rw [heq]
    exact hexp
  simp only [NormedSpace.exp_eq_tsum_rat]
  exact hhas.tsum_eq

theorem costUnitary_mem_unitaryGroup {n : ℕ} (γ : ℝ)
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) :
    costUnitary γ H ∈ unitaryGroup (Fin n → Bool) ℂ :=
  exp_neg_I_smul_mem_unitaryGroup hH γ

/-- Operator exponential form of `costUnitary γ H` on `EuclideanSpace ℂ (Fin n → Bool)`. -/
theorem toEuclideanCLM_costUnitary {n : ℕ} (γ : ℝ)
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costUnitary γ H) =
      NormedSpace.exp ((-Complex.I * (γ : ℂ)) •
        toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) H) := by
  rw [costUnitary, toEuclideanCLM_exp, map_smul]

/-- The QAOA mixer Hamiltonian `B = -(1/2) ∑_{j=1}^n σ_j^x` (`main.tex:262-265`), whose unique
ground state is the uniform superposition `|s⟩` and whose evolution satisfies Eq. (6). -/
noncomputable def mixerHamiltonian (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  -((1 / 2 : ℂ)) • ∑ j : Fin n, sigmaX j

theorem mixerHamiltonian_isHermitian (n : ℕ) : (mixerHamiltonian n).IsHermitian := by
  rw [mixerHamiltonian]
  change (-((1 / 2 : ℂ)) • ∑ j : Fin n, sigmaX j)ᴴ = -((1 / 2 : ℂ)) • ∑ j : Fin n, sigmaX j
  rw [conjTranspose_smul, conjTranspose_sum]
  have hc : star (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by simp
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun j _ => (sigmaX_isHermitian j).eq

/-- Coordinate action of `mixerHamiltonian n` on any `n`-qubit state vector. -/
theorem toEuclideanCLM_mixerHamiltonian_ofLp (n : ℕ)
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (z : Fin n → Bool) :
    (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n) ψ).ofLp z =
      -(1 / 2 : ℂ) * ∑ j : Fin n, ψ.ofLp (z + Pi.single j true) := by
  rw [mixerHamiltonian, map_smul, map_sum, smul_apply, sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => toEuclideanCLM_sigmaX_ofLp j ψ z

/-- The QAOA mixer unitary `U(β, B) = exp(-i π β B)` (Eq. 6, `main.tex:264`). -/
noncomputable def mixerUnitary (n : ℕ) (β : ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * (Real.pi : ℂ) * (β : ℂ)) • mixerHamiltonian n)

/-- Operator exponential form of `mixerUnitary n β` on `EuclideanSpace ℂ (Fin n → Bool)`. -/
theorem toEuclideanCLM_mixerUnitary (n : ℕ) (β : ℝ) :
    toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerUnitary n β) =
      NormedSpace.exp ((-Complex.I * (Real.pi : ℂ) * (β : ℂ)) •
        toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)) := by
  rw [mixerUnitary, toEuclideanCLM_exp, map_smul]

theorem mixerUnitary_mem_unitaryGroup (n : ℕ) (β : ℝ) :
    mixerUnitary n β ∈ unitaryGroup (Fin n → Bool) ℂ := by
  have heq : (-Complex.I * (Real.pi : ℂ) * (β : ℂ)) = (-Complex.I * ((Real.pi * β : ℝ) : ℂ)) := by
    push_cast; ring
  rw [mixerUnitary, heq]
  exact exp_neg_I_smul_mem_unitaryGroup (mixerHamiltonian_isHermitian n) (Real.pi * β)

/-- Equation (6) (`main.tex:264`): factorization of the mixer unitary into commuting single-qubit
Pauli-`X` rotations `U(β, B) = ∏_j exp(i π β σ_j^x / 2)`. -/
theorem mixerUnitary_eq_prod (n : ℕ) (β : ℝ) :
    mixerUnitary n β =
      Finset.univ.noncommProd
        (fun j : Fin n => NormedSpace.exp ((Complex.I * (Real.pi * β / 2 : ℝ)) • sigmaX j))
        (fun j _ k _ _ => by
          have hcomm : Commute ((Complex.I * (Real.pi * β / 2 : ℝ)) • sigmaX j)
              ((Complex.I * (Real.pi * β / 2 : ℝ)) • sigmaX k) :=
            (sigmaX_commute j k).smul_left _ |>.smul_right _
          exact hcomm.exp) := by
  rw [mixerUnitary, mixerHamiltonian]
  have hsmul :
      (-Complex.I * (Real.pi : ℂ) * (β : ℂ)) • (-((1 / 2 : ℂ)) • ∑ j : Fin n, sigmaX j) =
        ∑ j : Fin n, (Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)) • sigmaX j := by
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring
  rw [hsmul]
  refine Matrix.exp_sum_of_commute Finset.univ _ fun j _ k _ _ => ?_
  exact (sigmaX_commute j k).smul_left _ |>.smul_right _

/-- The normalized `n`-qubit uniform superposition `|s⟩ = 2^{-n/2} ∑_z |z⟩` (`main.tex:268`,
using the normalized amplitude `2^{-n/2}` in place of the literal `2^{-1/2}` typo). -/
noncomputable def uniformState (n : ℕ) : EuclideanSpace ℂ (Fin n → Bool) :=
  (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) • ∑ z : Fin n → Bool, ket z

@[simp]
theorem uniformState_ofLp (n : ℕ) (z : Fin n → Bool) :
    (uniformState n).ofLp z = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
  simp [uniformState, Finset.sum_apply]

/-- `|s⟩` is a unit quantum state: `‖uniformState n‖ = 1`. -/
theorem norm_uniformState (n : ℕ) : ‖uniformState n‖ = 1 := by
  have hsq : ‖uniformState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    simp only [uniformState_ofLp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)), inv_pow, Real.sq_sqrt hpos.le,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (uniformState n)]

/-- Measuring `|s⟩` in the computational basis yields the uniform distribution on `{0, 1}^n`. -/
theorem measureProb_uniformState (n : ℕ) (S : Finset (Fin n → Bool)) :
    measureProb (uniformState n) S = (S.card : ℝ) / (2 : ℝ) ^ n := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp only [measureProb, uniformState_ofLp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)), inv_pow, Real.sq_sqrt hpos.le,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Formalization note witness (`main.tex:268`): the literal formula `(1 / √2) ∑_z |z⟩` for `n = 2`
qubits has squared norm `2 ≠ 1` and is therefore not a unit state. -/
theorem unnormalized_initial_state_norm_ne_one :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ∑ z : Fin 2 → Bool, ket z‖ ≠ 1 := by
  intro h
  have hsq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ∑ z : Fin 2 → Bool, ket z‖ ^ 2 = 1 := by
    rw [h, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2nonneg : (0 : ℝ) ≤ 2 := by norm_num
  have hcalc : ∑ y : Fin 2 → Bool,
      ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ∑ z : Fin 2 → Bool, ket z).ofLp y‖ ^ 2 = 2 := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      ket_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_pow, Real.sq_sqrt h2nonneg,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  linarith

/-- `σ_j^x |s⟩ = |s⟩` for every qubit `j`. -/
theorem toEuclideanCLM_sigmaX_uniformState {n : ℕ} (j : Fin n) :
    toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (sigmaX j) (uniformState n) = uniformState n := by
  ext y
  change (sigmaX j *ᵥ (uniformState n).ofLp) y = (uniformState n).ofLp y
  rw [Matrix.mulVec, dotProduct]
  have hsingle :
      ∑ z : Fin n → Bool, sigmaX j y z * (uniformState n).ofLp z =
        (uniformState n).ofLp (y + Pi.single j true) := by
    rw [Finset.sum_eq_single (y + Pi.single j true)]
    · simp [sigmaX, pauliXPow_apply]
    · intro z _ hne
      simp [sigmaX, pauliXPow_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsingle, uniformState_ofLp, uniformState_ofLp]

/-- `|s⟩` is an eigenstate of the mixer Hamiltonian `B` with ground-state eigenvalue `-n / 2`
(`main.tex:262`). -/
theorem toEuclideanCLM_mixerHamiltonian_uniformState (n : ℕ) :
    toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n) (uniformState n) =
      (-(n : ℂ) / 2) • uniformState n := by
  rw [mixerHamiltonian, map_smul, map_sum, smul_apply, sum_apply]
  have hsum : ∑ j : Fin n,
      toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (sigmaX j) (uniformState n) =
      (n : ℂ) • uniformState n := by
    simp only [toEuclideanCLM_sigmaX_uniformState, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hsum, smul_smul]
  congr 1
  ring

/-- Equation (7) (`main.tex:270-275`): the `p`-layer QAOA circuit unitary
`U(β_p, B) U(γ_p, H) ⋯ U(β_1, B) U(γ_1, H)`. -/
noncomputable def qaoaUnitary {n : ℕ} (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | 0, _, _ => 1
  | p + 1, γ, β =>
      mixerUnitary n (β (Fin.last p)) * costUnitary (γ (Fin.last p)) H *
        qaoaUnitary H p (Fin.init γ) (Fin.init β)

@[simp]
theorem qaoaUnitary_zero {n : ℕ} (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (γ β : Fin 0 → ℝ) : qaoaUnitary H 0 γ β = 1 := by
  rfl

theorem qaoaUnitary_succ {n : ℕ} (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : ℕ) (γ β : Fin (p + 1) → ℝ) :
    qaoaUnitary H (p + 1) γ β =
      mixerUnitary n (β (Fin.last p)) * costUnitary (γ (Fin.last p)) H *
        qaoaUnitary H p (Fin.init γ) (Fin.init β) := by
  rfl

/-- Equation (7) (`main.tex:270-275`): the `p`-layer QAOA ansatz state `|γ, β⟩`. -/
noncomputable def qaoaState {n : ℕ} (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : ℕ) (γ β : Fin p → ℝ) : EuclideanSpace ℂ (Fin n → Bool) :=
  toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (qaoaUnitary H p γ β) (uniformState n)

/-- Expressing `qaoaState` as the action of `qaoaUnitary` on `uniformState n`. -/
theorem qaoaState_eq_toEuclideanCLM {n : ℕ} (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaState H p γ β =
      toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (qaoaUnitary H p γ β) (uniformState n) := by
  rfl

/-- The `p`-layer QAOA circuit unitary is unitary whenever `H` is Hermitian. -/
theorem qaoaUnitary_mem_unitaryGroup {n : ℕ} {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : H.IsHermitian) :
    ∀ (p : ℕ) (γ β : Fin p → ℝ), qaoaUnitary H p γ β ∈ unitaryGroup (Fin n → Bool) ℂ
  | 0, _, _ => (unitaryGroup (Fin n → Bool) ℂ).one_mem
  | p + 1, γ, β => by
      rw [qaoaUnitary]
      exact (unitaryGroup _ _).mul_mem
        ((unitaryGroup _ _).mul_mem (mixerUnitary_mem_unitaryGroup n _)
          (costUnitary_mem_unitaryGroup _ hH))
        (qaoaUnitary_mem_unitaryGroup hH p _ _)

/-- Every QAOA ansatz state `|γ, β⟩` is a unit vector: `‖qaoaState H p γ β‖ = 1`. -/
theorem norm_qaoaState {n : ℕ} {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : H.IsHermitian) (p : ℕ) (γ β : Fin p → ℝ) :
    ‖qaoaState H p γ β‖ = 1 := by
  rw [qaoaState, (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp
    (qaoaUnitary_mem_unitaryGroup hH p γ β), norm_uniformState]

/-- Measurement probabilities of any QAOA ansatz state sum to `1`. -/
theorem measureProb_qaoaState_univ {n : ℕ} {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : H.IsHermitian) (p : ℕ) (γ β : Fin p → ℝ) :
    measureProb (qaoaState H p γ β) Finset.univ = 1 := by
  rw [measureProb_univ, norm_qaoaState hH p γ β, one_pow]

/-- Zero angles leave the initial uniform superposition invariant: `|0, 0⟩ = |s⟩`. -/
theorem qaoaState_zero_angles {n : ℕ} (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (p : ℕ) :
    qaoaState H p 0 0 = uniformState n := by
  have hu : ∀ k : ℕ, qaoaUnitary H k 0 0 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [qaoaUnitary]
      have h0 : Fin.init (0 : Fin (k + 1) → ℝ) = 0 := by ext i; rfl
      rw [h0, ih, mul_one]
      have hm : mixerUnitary n 0 = 1 := by simp [mixerUnitary]
      have hc : costUnitary 0 H = 1 := by simp [costUnitary]
      change mixerUnitary n 0 * costUnitary 0 H = 1
      rw [hm, hc, mul_one]
  rw [qaoaState, hu p, map_one, one_apply_eq_self]

/-- Expected energy `⟨γ, β | H | γ, β⟩` (real part of inner product; exact for Hermitian `H`). -/
noncomputable def qaoaExpect {n : ℕ} (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : ℕ) (γ β : Fin p → ℝ) : ℝ :=
  (inner ℂ (qaoaState H p γ β)
    (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) H (qaoaState H p γ β))).re

/-- Inner-product expression for `qaoaExpect`. -/
theorem qaoaExpect_eq_inner {n : ℕ} (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaExpect H p γ β =
      (inner ℂ (qaoaState H p γ β)
        (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) H (qaoaState H p γ β))).re := by
  rfl

/-- Expected energy of any state `ψ` for a diagonal objective Hamiltonian `H_C` equals the
probability-weighted average `∑_z C(z) |ψ_z|²`. -/
theorem inner_costHamiltonian_re {n : ℕ} (C : (Fin n → Bool) → ℝ)
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) :
    (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C) ψ)).re =
      ∑ z : Fin n → Bool, C z * ‖ψ.ofLp z‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hmul :
      (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C) ψ).ofLp z =
        (C z : ℂ) * ψ.ofLp z := by
    change (costHamiltonian C *ᵥ ψ.ofLp) z = _
    rw [costHamiltonian, mulVec_diagonal]
  rw [hmul, RCLike.inner_apply, mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  simp only [Complex.re_ofReal_mul, Complex.ofReal_re]

/-- Expected energy of a QAOA state `|γ, β⟩` on `H_C` equals `∑_z C(z) |⟨z | γ, β⟩|²`. -/
theorem qaoaExpect_eq_sum {n : ℕ} (C : (Fin n → Bool) → ℝ) (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaExpect (costHamiltonian C) p γ β =
      ∑ z : Fin n → Bool, C z * ‖(qaoaState (costHamiltonian C) p γ β).ofLp z‖ ^ 2 :=
  inner_costHamiltonian_re C _

/-- The minimum value `min_z C(z)` over all `n`-bit strings `z ∈ {0, 1}^n`. -/
noncomputable def minCost {n : ℕ} (C : (Fin n → Bool) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty C

/-- Every bitstring objective value is at least `minCost C`. -/
theorem minCost_le {n : ℕ} (C : (Fin n → Bool) → ℝ) (z : Fin n → Bool) :
    minCost C ≤ C z :=
  Finset.inf'_le C (Finset.mem_univ z)

/-- Some bitstring `z ∈ {0, 1}^n` attains `minCost C`. -/
theorem exists_eq_minCost {n : ℕ} (C : (Fin n → Bool) → ℝ) :
    ∃ z : Fin n → Bool, C z = minCost C := by
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty C
  exact ⟨z, hz.symm⟩

/-- Every QAOA expectation value is bounded below by `min_z C(z)`. -/
theorem minCost_le_qaoaExpect {n : ℕ} (C : (Fin n → Bool) → ℝ) (p : ℕ) (γ β : Fin p → ℝ) :
    minCost C ≤ qaoaExpect (costHamiltonian C) p γ β := by
  rw [qaoaExpect_eq_sum]
  have hsum_prob :
      ∑ z : Fin n → Bool, ‖(qaoaState (costHamiltonian C) p γ β).ofLp z‖ ^ 2 = 1 := by
    simpa [measureProb] using measureProb_qaoaState_univ (costHamiltonian_isHermitian C) p γ β
  calc
    minCost C = ∑ z : Fin n → Bool,
        minCost C * ‖(qaoaState (costHamiltonian C) p γ β).ofLp z‖ ^ 2 := by
      rw [← Finset.mul_sum, hsum_prob, mul_one]
    _ ≤ ∑ z : Fin n → Bool,
        C z * ‖(qaoaState (costHamiltonian C) p γ β).ofLp z‖ ^ 2 := by
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
        (Finset.inf'_le C (Finset.mem_univ z)) (sq_nonneg _)

/-- Optimal achievable `p`-layer QAOA energy over the parameter box `γ ∈ [0, 2π]^p`,
`β ∈ [0, π]^p` (`main.tex:266, 279`). -/
noncomputable def qaoaInfExpect {n : ℕ} (C : (Fin n → Bool) → ℝ) (p : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ γ β : Fin p → ℝ,
    (∀ k, 0 ≤ γ k ∧ γ k ≤ 2 * Real.pi) ∧
    (∀ k, 0 ≤ β k ∧ β k ≤ Real.pi) ∧
    r = qaoaExpect (costHamiltonian C) p γ β }

/-- The `p`-layer infimum is bounded below by `min_z C(z)`. -/
theorem minCost_le_qaoaInfExpect {n : ℕ} (C : (Fin n → Bool) → ℝ) (p : ℕ) :
    minCost C ≤ qaoaInfExpect C p := by
  have hne : { r : ℝ | ∃ γ β : Fin p → ℝ,
      (∀ k, 0 ≤ γ k ∧ γ k ≤ 2 * Real.pi) ∧
      (∀ k, 0 ≤ β k ∧ β k ≤ Real.pi) ∧
      r = qaoaExpect (costHamiltonian C) p γ β }.Nonempty :=
    ⟨qaoaExpect (costHamiltonian C) p 0 0, 0, 0,
      fun _ => ⟨le_rfl, by positivity⟩, fun _ => ⟨le_rfl, Real.pi_pos.le⟩, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨γ, β, -, -, rfl⟩
  exact minCost_le_qaoaExpect C p γ β

/-- Any feasible parameter choice in `[0, 2π]^p × [0, π]^p` upper-bounds `qaoaInfExpect C p`. -/
theorem qaoaInfExpect_le {n : ℕ} (C : (Fin n → Bool) → ℝ) (p : ℕ) (γ β : Fin p → ℝ)
    (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 2 * Real.pi) (hβ : ∀ k, 0 ≤ β k ∧ β k ≤ Real.pi) :
    qaoaInfExpect C p ≤ qaoaExpect (costHamiltonian C) p γ β := by
  have hbdd : BddBelow { r : ℝ | ∃ γ' β' : Fin p → ℝ,
      (∀ k, 0 ≤ γ' k ∧ γ' k ≤ 2 * Real.pi) ∧
      (∀ k, 0 ≤ β' k ∧ β' k ≤ Real.pi) ∧
      r = qaoaExpect (costHamiltonian C) p γ' β' } := by
    refine ⟨minCost C, ?_⟩
    rintro r ⟨γ', β', -, -, rfl⟩
    exact minCost_le_qaoaExpect C p γ' β'
  exact csInf_le hbdd ⟨γ, β, hγ, hβ, rfl⟩

/-- Adding a QAOA layer never increases the infimal achievable energy (`qaoaInfExpect C` is
antitone in depth `p`), by setting the extra layer's angles to `0`. -/
theorem qaoaInfExpect_antitone {n : ℕ} (C : (Fin n → Bool) → ℝ) :
    Antitone (qaoaInfExpect C) := by
  refine antitone_nat_of_succ_le fun p => ?_
  have hbdd : BddBelow { r : ℝ | ∃ γ β : Fin (p + 1) → ℝ,
      (∀ k, 0 ≤ γ k ∧ γ k ≤ 2 * Real.pi) ∧
      (∀ k, 0 ≤ β k ∧ β k ≤ Real.pi) ∧
      r = qaoaExpect (costHamiltonian C) (p + 1) γ β } := by
    refine ⟨minCost C, ?_⟩
    rintro r ⟨γ, β, -, -, rfl⟩
    exact minCost_le_qaoaExpect C (p + 1) γ β
  have hne : { r : ℝ | ∃ γ β : Fin p → ℝ,
      (∀ k, 0 ≤ γ k ∧ γ k ≤ 2 * Real.pi) ∧
      (∀ k, 0 ≤ β k ∧ β k ≤ Real.pi) ∧
      r = qaoaExpect (costHamiltonian C) p γ β }.Nonempty :=
    ⟨qaoaExpect (costHamiltonian C) p 0 0, 0, 0,
      fun _ => ⟨le_rfl, by positivity⟩, fun _ => ⟨le_rfl, Real.pi_pos.le⟩, rfl⟩
  refine csInf_le_csInf hbdd hne ?_
  rintro r ⟨γ, β, hγ, hβ, rfl⟩
  refine ⟨Fin.snoc γ 0, Fin.snoc β 0, fun k => ?_, fun k => ?_, ?_⟩
  · refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.snoc_last]; exact ⟨le_rfl, by positivity⟩
    · intro i; simp only [Fin.snoc_castSucc]; exact hγ i
  · refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.snoc_last]; exact ⟨le_rfl, Real.pi_pos.le⟩
    · intro i; simp only [Fin.snoc_castSucc]; exact hβ i
  · have hu : qaoaUnitary (costHamiltonian C) (p + 1) (Fin.snoc γ 0) (Fin.snoc β 0) =
        qaoaUnitary (costHamiltonian C) p γ β := by
      rw [qaoaUnitary, Fin.snoc_last, Fin.snoc_last, Fin.init_snoc, Fin.init_snoc]
      have hm : mixerUnitary n 0 = 1 := by simp [mixerUnitary]
      have hc : costUnitary 0 (costHamiltonian C) = 1 := by simp [costUnitary]
      rw [hm, hc, one_mul, one_mul]
    simp only [qaoaExpect, qaoaState, hu]

end Papers.arxiv_2503_08403
