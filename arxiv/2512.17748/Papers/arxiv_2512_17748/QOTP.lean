module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurelia Kusumastuti, Nikolay Tcholtchev,
   Philipp Lämmel, Sebastian Bock, Manfred Hauswirth, "Methods and Tools for Secure Quantum
   Clouds with a specific Case Study on Homomorphic Encryption", arXiv:2512.17748,
   https://arxiv.org/abs/2512.17748. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Crypto.Protocols.Quantum.OneTimePad
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2512_17748.CarryAddition

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.FinCases

/-!
# Quantum One-Time Pad (QOTP) Homomorphic Encryption, CNOT Conjugation, and Toffoli Carry

This module formalizes Section 4.3 (lines 451–480) and Section 5.4 (lines 629–682) of
`arXiv:2512.17748`: the Fisher et al. Quantum One-Time Pad (QOTP) scheme for homomorphic
parity addition via CNOT and its extension to exact integer addition via Toffoli carry
precomputation, building directly on `CslibFrontier`'s quantum one-time pad, Pauli twirl,
density-matrix, and quantum circuit libraries.

## Main definitions

* `Papers.arxiv_2512_17748.qotpEncryptState` and `Papers.arxiv_2512_17748.qotpDecryptState`:
  pure-state QOTP encryption `X^a Z^b` and exact adjoint decryption `(X^a Z^b)ᴴ = Z^b X^a` on
  `Cslib.Quantum.Qubits n` (Equations (5)–(6)).
* `Papers.arxiv_2512_17748.bitwiseCnotMatrix` and `Papers.arxiv_2512_17748.bitwiseCnotCircuit`:
  transversal `n`-qubit CNOT operator on two `n`-qubit registers (both as a unitary matrix and as
  an explicit `Cslib.Quantum.Circuit` of `Cslib.Quantum.Gate.cnot` gates).
* `Papers.arxiv_2512_17748.carryCircuit`: explicit `3n`-qubit `Cslib.Quantum.Circuit` of `n`
  `Cslib.Quantum.Gate.toffoli` gates computing the bitwise carry `m₁ ∧ m₂` (Equation (8)).

## Main results

* `Papers.arxiv_2512_17748.qotpEncryptState_ket`: exact action of `X^a Z^b` on computational
  basis kets `|m⟩` (Equations (5)–(6)).
* `Papers.arxiv_2512_17748.qotp_decrypt_encrypt`, `.qotp_perfect_secrecy`,
  `.qotp_indistinguishable`, and `.qotp_perfect_secrecy_with_reference`: direct recalls of
  `Cslib.Crypto.Protocols.Quantum.OneTimePad` proving exact QOTP decryption and that QOTP yields
  the maximally mixed state independently of the plaintext.
* `Papers.arxiv_2512_17748.bitwiseCnotMatrix_mul_pauliString_kronecker`: exact Clifford-Pauli
  conjugation `CNOT⊗n (X^a Z^b ⊗ X^c Z^d) = (X^a Z^(b+d) ⊗ X^(a+c) Z^d) CNOT⊗n`.
* `Papers.arxiv_2512_17748.qotp_homomorphic_cnot_density` and `.qotp_homomorphic_cnot_ket`:
  exact homomorphic CNOT decryption on arbitrary density matrices and computational basis states,
  together with `qotp_homomorphic_cnot_literal_eq7_density` and
  `qotp_literal_eq7_global_phase_witness` clarifying the operator order in Equation (7) (line 470)
  vs Section 5.4 (lines 661–664).
* `Papers.arxiv_2512_17748.toffoli_eval_ket_zero` and `.carryCircuit_eval_ket`: exact action
  of the single-qubit Toffoli gate (Equation (8), line 476) and `n`-qubit carry circuit.
* `Papers.arxiv_2512_17748.qotp_homomorphic_arithmetic_add`: complete end-to-end correctness
  of QOTP homomorphic arithmetic addition combining decrypted CNOT parity sum and left-shifted
  Toffoli carry, plus concrete 4-qubit witness `qotp_arithmetic_add_nonvacuity` (`13 + 11 = 24`).
-/

public section

namespace Papers.arxiv_2512_17748

open Matrix Finset Cslib Cslib.BitString Cslib.Quantum
open Cslib.Crypto.Protocols.Quantum
open scoped Kronecker

/-! ### Pure-State QOTP Encryption, Decryption, and Perfect Secrecy (Eqs. (5)–(6)) -/

/-- Pure-state QOTP encryption `|ψ⟩ ↦ X^a Z^b |ψ⟩` on `n` qubits
(Section 4.3, Equations (5)–(6), `eq:otp_enc_1`, `eq:otp_enc_2`, lines 458–463). -/
noncomputable def qotpEncryptState {n : ℕ} (a b : BitString n) :
    Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  unitaryEquiv ⟨pauliString a b, pauliString_mem_unitaryGroup a b⟩

/-- Pure-state QOTP adjoint decryption `|ψ⟩ ↦ (X^a Z^b)ᴴ |ψ⟩ = Z^b X^a |ψ⟩` on `n` qubits
(matching the gate sequence `x` then `z` in Section 5.4, lines 661–664). -/
noncomputable def qotpDecryptState {n : ℕ} (a b : BitString n) :
    Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  (qotpEncryptState a b).symm

/-- Exact adjoint decryption recovers any pure `n`-qubit state without global phase. -/
theorem qotpDecryptState_qotpEncryptState {n : ℕ} (a b : BitString n) (ψ : Qubits n) :
    qotpDecryptState a b (qotpEncryptState a b ψ) = ψ :=
  (qotpEncryptState a b).symm_apply_apply ψ

/-- Action of `X^a Z^b` on a computational basis ket `|m⟩` (Equations (5)–(6)):
`X^a Z^b |m⟩ = (-1)^(b · m) |m + a⟩`. -/
theorem qotpEncryptState_ket {n : ℕ} (a b m : BitString n) :
    qotpEncryptState a b (ket m) = (signVal (b ⬝ᵥ m) : ℂ) • ket (m + a) := by
  ext y
  rw [qotpEncryptState, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hsum :
      ∑ z : BitString n, pauliString a b y z * (ket m).ofLp z = pauliString a b y m := by
    rw [Finset.sum_eq_single m]
    · simp [ket_apply]
    · intro z _ hz
      simp [ket_apply, hz]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  rw [hsum, pauliString_apply]
  have hiff : m = y + a ↔ y = m + a := by
    constructor <;> rintro rfl
    · exact (BitString.add_cancel_right y a).symm
    · exact (BitString.add_cancel_right m a).symm
  by_cases hy : y = m + a
  · have hm : m = y + a := hiff.mpr hy
    rw [ite_eq_left hm, PiLp.smul_apply, ket_apply, ite_eq_left hy, smul_eq_mul, mul_one]
  · have hm : m ≠ y + a := fun h ↦ hy (hiff.mp h)
    rw [ite_eq_right hm, PiLp.smul_apply, ket_apply, ite_eq_right hy, smul_eq_mul, mul_zero]

/-- Product identity for applying `X^a Z^b` twice: `(X^a Z^b)(X^a Z^b) = (-1)^(a · b) • 1`. -/
theorem pauliString_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → Bool) :
    pauliString a b * pauliString a b =
      (signVal (a ⬝ᵥ b) : ℂ) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  calc
    pauliString a b * pauliString a b
      = pauliXPow a * (pauliZPow b * pauliXPow a) * pauliZPow b := by
        simp only [pauliString, Matrix.mul_assoc]
    _ = pauliXPow a * ((signVal (a ⬝ᵥ b) : ℂ) • (pauliXPow a * pauliZPow b)) * pauliZPow b := by
        rw [pauliZPow_mul_pauliXPow]
    _ = (signVal (a ⬝ᵥ b) : ℂ) • ((pauliXPow a * pauliXPow a) * (pauliZPow b * pauliZPow b)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (signVal (a ⬝ᵥ b) : ℂ) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
        rw [pauliXPow_mul_self, pauliZPow_mul_self, Matrix.one_mul]

/-- Applying `X^a Z^b` twice to a pure state yields the original state up to the global sign
`(-1)^(a · b)`. -/
theorem qotpEncryptState_qotpEncryptState {n : ℕ} (a b : BitString n) (ψ : Qubits n) :
    qotpEncryptState a b (qotpEncryptState a b ψ) = (signVal (a ⬝ᵥ b) : ℂ) • ψ := by
  ext y
  simp only [qotpEncryptState, unitaryEquiv_apply, PiLp.smul_apply, smul_eq_mul]
  have hmv :
      (pauliString a b *ᵥ (pauliString a b *ᵥ ψ.ofLp)) y =
        ((pauliString a b * pauliString a b) *ᵥ ψ.ofLp) y := by
    rw [Matrix.mulVec_mulVec]
  rw [hmv, pauliString_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

/-- Pure-state QOTP encryption corresponds directly to density-matrix encryption in
`Cslib.Crypto.Protocols.Quantum.OneTimePad`. -/
theorem pureState_qotpEncryptState {n : ℕ} (a b : BitString n) (ψ : Qubits n) :
    pureState (qotpEncryptState a b ψ) = OneTimePad.encrypt (a, b) (pureState ψ) := by
  ext y y'
  rw [OneTimePad.encrypt_def, pureState_apply, qotpEncryptState, unitaryEquiv_apply]
  simp only [Matrix.mul_apply, pureState_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
  ring

/-- On density matrices, applying `X^a Z^b` twice cancels the global phase `(-1)^(a · b)`
identically: `encrypt (a, b) (encrypt (a, b) ρ) = ρ`. -/
theorem qotp_encrypt_encrypt_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) (ρ : OneTimePad.Op ι) :
    OneTimePad.encrypt (a, b) (OneTimePad.encrypt (a, b) ρ) = ρ := by
  rw [OneTimePad.encrypt_def, OneTimePad.encrypt_def]
  have h1 :
      pauliString a b * (pauliString a b * ρ * (pauliString a b)ᴴ) * (pauliString a b)ᴴ =
        (pauliString a b * pauliString a b) * ρ *
          (pauliString a b * pauliString a b)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, pauliString_mul_self, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  have hstar : star (signVal (a ⬝ᵥ b) : ℂ) = (signVal (a ⬝ᵥ b) : ℂ) := by
    simp
  have hsq : (signVal (a ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (a ⬝ᵥ b)
  rw [hstar, hsq, one_smul]

/-- Direct recall of QOTP density-matrix decryption correctness
(`Cslib.Crypto.Protocols.Quantum.OneTimePad.decrypt_encrypt`). -/
theorem qotp_decrypt_encrypt {n : ℕ} (k : BitString n × BitString n)
    (ρ : OneTimePad.Op (Fin n)) :
    OneTimePad.decrypt k (OneTimePad.encrypt k ρ) = ρ :=
  OneTimePad.decrypt_encrypt k ρ

/-- Direct recall of QOTP **perfect secrecy** (Section 4.3, lines 452–454): averaging over a
uniformly random `2n`-bit key yields the maximally mixed state `(1 / 2^n) • 1`. -/
theorem qotp_perfect_secrecy {n : ℕ} {ρ : OneTimePad.Op (Fin n)} (hρ : IsDensityMatrix ρ) :
    OneTimePad.averageCiphertext ρ = (2 ^ n : ℂ)⁻¹ • (1 : OneTimePad.Op (Fin n)) := by
  simpa only [Fintype.card_fin] using OneTimePad.averageCiphertext_eq hρ

/-- Direct recall of QOTP ciphertext indistinguishability: any two plaintext density matrices
produce the exact same key-averaged ciphertext. -/
theorem qotp_indistinguishable {n : ℕ} {ρ ρ' : OneTimePad.Op (Fin n)}
    (hρ : IsDensityMatrix ρ) (hρ' : IsDensityMatrix ρ') :
    OneTimePad.averageCiphertext ρ = OneTimePad.averageCiphertext ρ' :=
  OneTimePad.averageCiphertext_eq_averageCiphertext hρ hρ'

/-- Direct recall of QOTP perfect secrecy with an entangled reference system `κ`: the averaged
joint state decouples into the maximally mixed state tensored with `Tr_A ρ`. -/
theorem qotp_perfect_secrecy_with_reference {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (BitString n × κ) (BitString n × κ) ℂ) :
    OneTimePad.averageCiphertextWith ρ =
      ((2 ^ n : ℂ)⁻¹ • (1 : OneTimePad.Op (Fin n))) ⊗ₖ partialTraceLeft ρ := by
  simpa only [Fintype.card_fin] using OneTimePad.averageCiphertextWith_eq ρ

/-! ### Transversal Bitwise CNOT and Exact QOTP Homomorphism (Section 4.3, Eq. (7)) -/

/-- Transversal `n`-qubit CNOT matrix acting on two `n`-qubit registers
`(BitString n × BitString n)` by `|x, y⟩ ↦ |x, y + x⟩` (Section 4.3, line 467). -/
def bitwiseCnotMatrix (n : ℕ) :
    Matrix (BitString n × BitString n) (BitString n × BitString n) ℂ :=
  fun p q ↦ if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0

/-- Entry formula for `bitwiseCnotMatrix`. -/
theorem bitwiseCnotMatrix_apply (n : ℕ) (p q : BitString n × BitString n) :
    bitwiseCnotMatrix n p q = if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0 := by
  rfl

/-- `bitwiseCnotMatrix n` is Hermitian. -/
theorem bitwiseCnotMatrix_isHermitian (n : ℕ) : (bitwiseCnotMatrix n).IsHermitian := by
  ext ⟨u, v⟩ ⟨x, y⟩
  rw [Matrix.conjTranspose_apply, bitwiseCnotMatrix_apply, bitwiseCnotMatrix_apply]
  have hiff : (x = u ∧ y = v + u) ↔ (u = x ∧ v = y + x) := by
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, (BitString.add_cancel_right v x).symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, (BitString.add_cancel_right y u).symm⟩
  by_cases h : u = x ∧ v = y + x
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_one]
  · rw [ite_eq_right (fun hx ↦ h (hiff.mp hx)), ite_eq_right h, star_zero]

/-- `bitwiseCnotMatrix n` is involutive: `CNOT⊗n * CNOT⊗n = 1`. -/
theorem bitwiseCnotMatrix_mul_self (n : ℕ) :
    bitwiseCnotMatrix n * bitwiseCnotMatrix n = 1 := by
  ext ⟨u, v⟩ ⟨x, y⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (u, v + u)]
  · rw [bitwiseCnotMatrix_apply, bitwiseCnotMatrix_apply]
    have h1 : u = u ∧ v = (v + u) + u := ⟨rfl, (BitString.add_cancel_right v u).symm⟩
    have h2 : (u = x ∧ v + u = y + x) ↔ (u, v) = (x, y) := by
      constructor
      · rintro ⟨rfl, hv⟩
        have hvy : v = y := by
          have := congrArg (· + u) hv
          simpa only [BitString.add_cancel_right] using this
        rw [hvy]
      · intro h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    by_cases heq : (u, v) = (x, y)
    · rw [ite_eq_left h1, ite_eq_left (h2.mpr heq), ite_eq_left heq, mul_one]
    · rw [ite_eq_left h1, ite_eq_right (fun h' ↦ heq (h2.mp h')), ite_eq_right heq, mul_zero]
  · intro ⟨w₁, w₂⟩ _ hne
    rw [bitwiseCnotMatrix_apply]
    have hfalse : ¬ (u = w₁ ∧ v = w₂ + w₁) := by
      rintro ⟨rfl, rfl⟩
      exact hne (by rw [BitString.add_cancel_right])
    rw [ite_eq_right hfalse, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `bitwiseCnotMatrix n` is unitary. -/
theorem bitwiseCnotMatrix_mem_unitaryGroup (n : ℕ) :
    bitwiseCnotMatrix n ∈ unitaryGroup (BitString n × BitString n) ℂ :=
  (bitwiseCnotMatrix_isHermitian n).mem_unitaryGroup_of_mul_self (bitwiseCnotMatrix_mul_self n)

/-- **Upstream bridge**: for `n = 1`, `bitwiseCnotMatrix 1` agrees with
`Cslib.Quantum.Gate.cnotMatrix` via `Equiv.funUnique (Fin 1) Bool`. -/
theorem bitwiseCnotMatrix_one_eq_cnotMatrix :
    bitwiseCnotMatrix 1 =
      Gate.cnotMatrix.submatrix
        (Equiv.prodCongr (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool))
        (Equiv.prodCongr (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)) := by
  ext ⟨u, v⟩ ⟨x, y⟩
  rw [bitwiseCnotMatrix_apply, Matrix.submatrix_apply, Gate.cnotMatrix_apply]
  have h1 : u = x ↔ u 0 = x 0 := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; fin_cases i; exact h
  have h2 : v = y + x ↔ v 0 = (y 0 ^^ x 0) := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; funext i; fin_cases i; exact h
  simp [h1, h2]

private theorem bool_xor_cnot_iff (y v u a c : Bool) :
    y = ((v ^^ u) ^^ c) ↔ (y ^^ (u ^^ a)) = (v ^^ (a ^^ c)) := by
  cases y <;> cases v <;> cases u <;> cases a <;> cases c <;> decide

/-- **Exact QOTP–CNOT Clifford conjugation theorem** (Section 4.3, lines 467–471):
commuting transversal `n`-qubit CNOT past QOTP Pauli strings `(a, b)` on the control register
and `(c, d)` on the target register updates the keys to `(a, b + d)` and `(a + c, d)` with
zero global phase:
`CNOT⊗n * (X^a Z^b ⊗ X^c Z^d) = (X^a Z^(b+d) ⊗ X^(a+c) Z^d) * CNOT⊗n`. -/
theorem bitwiseCnotMatrix_mul_pauliString_kronecker {n : ℕ}
    (a b c d : BitString n) :
    bitwiseCnotMatrix n * (pauliString a b ⊗ₖ pauliString c d) =
      (pauliString a (b + d) ⊗ₖ pauliString (a + c) d) * bitwiseCnotMatrix n := by
  ext ⟨u, v⟩ ⟨x, y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (u, v + u)]
  · rw [Finset.sum_eq_single (x, y + x)]
    · rw [bitwiseCnotMatrix_apply, bitwiseCnotMatrix_apply, kroneckerMap_apply,
        kroneckerMap_apply, pauliString_apply, pauliString_apply, pauliString_apply,
        pauliString_apply]
      have hL1 : u = u ∧ v = (v + u) + u := ⟨rfl, (BitString.add_cancel_right v u).symm⟩
      have hR1 : x = x ∧ y + x = y + x := ⟨rfl, rfl⟩
      rw [ite_eq_left hL1, ite_eq_left hR1, one_mul, mul_one]
      by_cases hx : x = u + a
      · subst hx
        have hcond : y = v + u + c ↔ y + (u + a) = v + (a + c) := by
          simp only [funext_iff]
          refine forall_congr' fun i ↦ ?_
          exact bool_xor_cnot_iff (y i) (v i) (u i) (a i) (c i)
        by_cases hy : y = v + u + c
        · rw [ite_eq_left rfl, ite_eq_left hy, ite_eq_left rfl, ite_eq_left (hcond.mp hy)]
          have hdot :
              ((b + d) ⬝ᵥ (u + a) ^^ d ⬝ᵥ (y + (u + a))) = (b ⬝ᵥ (u + a) ^^ d ⬝ᵥ y) := by
            rw [add_dotProduct b d (u + a), dotProduct_add d y (u + a)]
            change ((b ⬝ᵥ (u + a) ^^ d ⬝ᵥ (u + a)) ^^ (d ⬝ᵥ y ^^ d ⬝ᵥ (u + a))) =
              (b ⬝ᵥ (u + a) ^^ d ⬝ᵥ y)
            cases (b ⬝ᵥ (u + a)) <;> cases (d ⬝ᵥ (u + a)) <;> cases (d ⬝ᵥ y) <;> rfl
          calc
            (signVal (b ⬝ᵥ (u + a)) : ℂ) * (signVal (d ⬝ᵥ y) : ℂ)
              = (signVal (b ⬝ᵥ (u + a) ^^ d ⬝ᵥ y) : ℂ) := by
                exact_mod_cast (signVal_xor _ _).symm
            _ = (signVal ((b + d) ⬝ᵥ (u + a) ^^ d ⬝ᵥ (y + (u + a))) : ℂ) := by
                rw [hdot]
            _ = (signVal ((b + d) ⬝ᵥ (u + a)) : ℂ) *
                  (signVal (d ⬝ᵥ (y + (u + a))) : ℂ) := by
                exact_mod_cast signVal_xor _ _
        · rw [ite_eq_left rfl, ite_eq_right hy, ite_eq_left rfl,
            ite_eq_right (fun h ↦ hy (hcond.mpr h)), mul_zero, mul_zero]
      · rw [ite_eq_right hx, ite_eq_right hx, zero_mul, zero_mul]
    · intro ⟨w₁, w₂⟩ _ hne
      rw [bitwiseCnotMatrix_apply]
      have hf : ¬ (w₁ = x ∧ w₂ = y + x) := by
        rintro ⟨rfl, rfl⟩; exact hne rfl
      rw [ite_eq_right hf, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro ⟨w₁, w₂⟩ _ hne
    rw [bitwiseCnotMatrix_apply]
    have hf : ¬ (u = w₁ ∧ v = w₂ + w₁) := by
      rintro ⟨rfl, rfl⟩; exact hne (by rw [BitString.add_cancel_right])
    rw [ite_eq_right hf, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact density-matrix QOTP homomorphic CNOT** (adjoint decryption order, Section 5.4):
applying `CNOT⊗n` to a QOTP-encrypted two-register state `ρ` and decrypting with the updated keys
`(a, b + d)` and `(a + c, d)` recovers `CNOT⊗n ρ (CNOT⊗n)ᴴ` identically. -/
theorem qotp_homomorphic_cnot_density {n : ℕ} (a b c d : BitString n)
    (ρ : Matrix (BitString n × BitString n) (BitString n × BitString n) ℂ) :
    let encOp := pauliString a b ⊗ₖ pauliString c d
    let decOp := (pauliString a (b + d))ᴴ ⊗ₖ (pauliString (a + c) d)ᴴ
    let U := bitwiseCnotMatrix n
    decOp * (U * (encOp * ρ * encOpᴴ) * Uᴴ) * decOpᴴ = U * ρ * Uᴴ := by
  intro encOp decOp U
  let updOp := pauliString a (b + d) ⊗ₖ pauliString (a + c) d
  have hdec : decOp = updOpᴴ := by
    simp [decOp, updOp, Matrix.conjTranspose_kronecker]
  have hconj : U * encOp = updOp * U := bitwiseCnotMatrix_mul_pauliString_kronecker a b c d
  have hconjH : encOpᴴ * Uᴴ = Uᴴ * updOpᴴ := by
    calc
      encOpᴴ * Uᴴ = (U * encOp)ᴴ := (Matrix.conjTranspose_mul U encOp).symm
      _ = (updOp * U)ᴴ := by rw [hconj]
      _ = Uᴴ * updOpᴴ := Matrix.conjTranspose_mul updOp U
  have hU1 : (pauliString a (b + d))ᴴ * pauliString a (b + d) = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp (pauliString_mem_unitaryGroup a (b + d))
  have hU2 : (pauliString (a + c) d)ᴴ * pauliString (a + c) d = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp (pauliString_mem_unitaryGroup (a + c) d)
  have hupd_unit : updOpᴴ * updOp = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU1, hU2,
      Matrix.one_kronecker_one]
  have hupd_unit2 : updOp * updOpᴴ = 1 := by
    have h1' : pauliString a (b + d) * (pauliString a (b + d))ᴴ = 1 := by
      rw [← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff.mp (pauliString_mem_unitaryGroup a (b + d))
    have h2' : pauliString (a + c) d * (pauliString (a + c) d)ᴴ = 1 := by
      rw [← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff.mp (pauliString_mem_unitaryGroup (a + c) d)
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h1', h2',
      Matrix.one_kronecker_one]
  calc
    decOp * (U * (encOp * ρ * encOpᴴ) * Uᴴ) * decOpᴴ
      = updOpᴴ * ((U * encOp) * ρ * (encOpᴴ * Uᴴ)) * updOp := by
        simp only [hdec, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (updOpᴴ * updOp) * (U * ρ * Uᴴ) * (updOpᴴ * updOp) := by
        rw [hconj, hconjH]
        simp only [Matrix.mul_assoc]
    _ = U * ρ * Uᴴ := by
        rw [hupd_unit, Matrix.one_mul, Matrix.mul_one]

/-- **Literal Equation (7) density-matrix invariance** (Section 4.3, line 470): conjugating by
`X^a Z^(b+d) ⊗ X^(a+c) Z^d` directly (without reversing `X` and `Z`) also recovers
`CNOT⊗n ρ (CNOT⊗n)ᴴ` identically on density matrices, because the sign `(-1)^((a+c)·d)` squares
to `1`. -/
theorem qotp_homomorphic_cnot_literal_eq7_density {n : ℕ} (a b c d : BitString n)
    (ρ : Matrix (BitString n × BitString n) (BitString n × BitString n) ℂ) :
    let encOp := pauliString a b ⊗ₖ pauliString c d
    let updOp := pauliString a (b + d) ⊗ₖ pauliString (a + c) d
    let U := bitwiseCnotMatrix n
    updOp * (U * (encOp * ρ * encOpᴴ) * Uᴴ) * updOpᴴ = U * ρ * Uᴴ := by
  intro encOp updOp U
  have hconj : U * encOp = updOp * U := bitwiseCnotMatrix_mul_pauliString_kronecker a b c d
  have hconjH : encOpᴴ * Uᴴ = Uᴴ * updOpᴴ := by
    calc
      encOpᴴ * Uᴴ = (U * encOp)ᴴ := (Matrix.conjTranspose_mul U encOp).symm
      _ = (updOp * U)ᴴ := by rw [hconj]
      _ = Uᴴ * updOpᴴ := Matrix.conjTranspose_mul updOp U
  have hsq : updOp * updOp =
      ((signVal (a ⬝ᵥ (b + d)) : ℂ) * (signVal ((a + c) ⬝ᵥ d) : ℂ)) •
        (1 : Matrix (BitString n × BitString n) (BitString n × BitString n) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, pauliString_mul_self, pauliString_mul_self,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.one_kronecker_one]
  set s : ℂ := (signVal (a ⬝ᵥ (b + d)) : ℂ) * (signVal ((a + c) ⬝ᵥ d) : ℂ)
  have hs_star : star s = s := by
    simp [s, mul_comm]
  have hs_sq : s * s = 1 := by
    have h1 : (signVal (a ⬝ᵥ (b + d)) : ℂ) * (signVal (a ⬝ᵥ (b + d)) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self (a ⬝ᵥ (b + d))
    have h2 : (signVal ((a + c) ⬝ᵥ d) : ℂ) * (signVal ((a + c) ⬝ᵥ d) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self ((a + c) ⬝ᵥ d)
    calc
      s * s = ((signVal (a ⬝ᵥ (b + d)) : ℂ) * (signVal (a ⬝ᵥ (b + d)) : ℂ)) *
          ((signVal ((a + c) ⬝ᵥ d) : ℂ) * (signVal ((a + c) ⬝ᵥ d) : ℂ)) := by
        simp only [s]; ring
      _ = 1 := by rw [h1, h2, mul_one]
  calc
    updOp * (U * (encOp * ρ * encOpᴴ) * Uᴴ) * updOpᴴ
      = (updOp * updOp) * (U * ρ * Uᴴ) * (updOp * updOp)ᴴ := by
        rw [show U * (encOp * ρ * encOpᴴ) * Uᴴ = (U * encOp) * ρ * (encOpᴴ * Uᴴ) by
          simp only [Matrix.mul_assoc]]
        rw [hconj, hconjH]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (s • (1 : Matrix _ _ ℂ)) * (U * ρ * Uᴴ) * (star s • (1 : Matrix _ _ ℂ)) := by
        rw [hsq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    _ = (s * star s) • (U * ρ * Uᴴ) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, mul_comm]
    _ = U * ρ * Uᴴ := by
        rw [hs_star, hs_sq, one_smul]

/-- **Pure-state QOTP homomorphic CNOT** on arbitrary two-register states (and in particular
computational basis kets `|m₁, m₂⟩`): adjoint decryption `(X^a Z^(b+d))ᴴ ⊗ (X^(a+c) Z^d)ᴴ`
recovers `CNOT⊗n |m₁, m₂⟩ = |m₁, m₁ + m₂⟩` with zero global phase. -/
theorem qotp_homomorphic_cnot_ket {n : ℕ} (a b c d m₁ m₂ : BitString n) :
    let encOp := pauliString a b ⊗ₖ pauliString c d
    let decOp := (pauliString a (b + d))ᴴ ⊗ₖ (pauliString (a + c) d)ᴴ
    let U := bitwiseCnotMatrix n
    toEuclideanCLM (n := BitString n × BitString n) (𝕜 := ℂ) (decOp * U * encOp) (ket (m₁, m₂)) =
      ket (m₁, m₁ + m₂) := by
  intro encOp decOp U
  have hconj : U * encOp = (pauliString a (b + d) ⊗ₖ pauliString (a + c) d) * U :=
    bitwiseCnotMatrix_mul_pauliString_kronecker a b c d
  have hU1 : (pauliString a (b + d))ᴴ * pauliString a (b + d) = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp (pauliString_mem_unitaryGroup a (b + d))
  have hU2 : (pauliString (a + c) d)ᴴ * pauliString (a + c) d = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp (pauliString_mem_unitaryGroup (a + c) d)
  have hprod : decOp * U * encOp = U := by
    rw [Matrix.mul_assoc, hconj, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hU1, hU2,
      Matrix.one_kronecker_one, Matrix.one_mul]
  rw [hprod]
  ext ⟨u, v⟩
  rw [toEuclideanCLM_ket, ket_apply]
  change bitwiseCnotMatrix n (u, v) (m₁, m₂) = if (u, v) = (m₁, m₁ + m₂) then 1 else 0
  rw [bitwiseCnotMatrix_apply]
  have hiff : (u = m₁ ∧ v = m₂ + m₁) ↔ (u, v) = (m₁, m₁ + m₂) := by
    constructor
    · rintro ⟨hu, hv⟩
      rw [hu, hv, add_comm]
    · intro h
      rcases Prod.mk.inj h with ⟨hu, hv⟩
      exact ⟨hu, hv.trans (add_comm m₁ m₂)⟩
  by_cases h : (u, v) = (m₁, m₁ + m₂)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hx ↦ h (hiff.mp hx)), ite_eq_right h]

/-- Formalization-note witness for Equation (7) (Section 4.3, line 470): applying `X^(a⊕c) Z^d`
twice to a pure ket introduces the nontrivial global sign `(-1)^((a⊕c) · d) = -1` when
`a = 1, c = 0, d = 1`, whereas the adjoint order `Z^d X^(a⊕c)` (used in Section 5.4,
lines 661–664) has zero global phase. -/
theorem qotp_literal_eq7_global_phase_witness :
    let a : BitString 1 := fun _ ↦ true
    let c : BitString 1 := fun _ ↦ false
    let d : BitString 1 := fun _ ↦ true
    let m : BitString 1 := fun _ ↦ false
    qotpEncryptState (a + c) d (qotpEncryptState (a + c) d (ket m)) = -ket m ∧
      qotpEncryptState (a + c) d (qotpEncryptState (a + c) d (ket m)) ≠ ket m := by
  intro a c d m
  have hdot : (a + c) ⬝ᵥ d = true := by decide
  have hphase : qotpEncryptState (a + c) d (qotpEncryptState (a + c) d (ket m)) = -ket m := by
    rw [qotpEncryptState_qotpEncryptState, hdot, signVal_true]
    simp
  refine ⟨hphase, ?_⟩
  rw [hphase]
  intro hneg
  have h0 := congrFun (congrArg WithLp.ofLp hneg) m
  simp only [PiLp.neg_apply, ket_apply, ↓reduceIte] at h0
  norm_num at h0

/-! ### Explicit `Cslib.Quantum.Circuit` Realizations: Bitwise CNOT & Toffoli Carry (Eq. (8)) -/

/-- Concatenate three `n`-bit registers into a single `3 * n`-bit register. -/
def append3 {n : ℕ} (x y z : BitString n) : BitString (3 * n) :=
  fun i ↦
    if h1 : i.val < n then x ⟨i.val, h1⟩
    else if h2 : i.val < 2 * n then y ⟨i.val - n, by omega⟩
    else z ⟨i.val - 2 * n, by omega⟩

/-- **Single-qubit Toffoli carry identity** (Section 4.3, Equation (8), line 476):
`Toffoli |m₁, m₂, 0⟩ = |m₁, m₂, m₁ ∧ m₂⟩`. -/
theorem toffoli_eval_ket_zero (m₁ m₂ : Bool) :
    (PlacedGate.mk 3 Gate.toffoli (Function.Embedding.refl (Fin 3))).eval
        (ket ![m₁, m₂, false]) =
      ket ![m₁, m₂, m₁ && m₂] := by
  let f : (Fin 3 → Bool) → (Fin 3 → Bool) :=
    fun x ↦ Function.update x 2 (x 2 ^^ (x 0 && x 1))
  have hf : Function.Involutive f := fun x ↦ by
    funext i; fin_cases i <;> simp [f, Function.update]
  have heval :=
    PlacedGate.eval_ofPerm_ket (hf.toPerm f) (Function.Embedding.refl (Fin 3)) ![m₁, m₂, false]
  change (PlacedGate.mk 3 (Gate.ofPerm (hf.toPerm f)) (Function.Embedding.refl (Fin 3))).eval
      (ket ![m₁, m₂, false]) = _
  rw [heval]
  congr 1
  funext i
  change (splitEquiv (Function.Embedding.refl (Fin 3))).symm
      ((hf.toPerm f) (![m₁, m₂, false] ∘ Function.Embedding.refl (Fin 3)),
        (splitEquiv (Function.Embedding.refl (Fin 3)) ![m₁, m₂, false]).2)
      ((Function.Embedding.refl (Fin 3)) i) = ![m₁, m₂, m₁ && m₂] i
  rw [splitEquiv_symm_apply_wire]
  fin_cases i <;> simp [f, Function.update]

/-- Wire embedding placing a 2-qubit CNOT gate on control `i` and target `n + i` inside a
`2 * n`-qubit register. -/
def cnotWire {n : ℕ} (i : Fin n) : Fin 2 ↪ Fin (2 * n) where
  toFun k :=
    if k.val = 0 then ⟨i.val, by have := i.isLt; omega⟩
    else ⟨n + i.val, by have := i.isLt; omega⟩
  inj' := by
    intro a b hab
    have hi := i.isLt
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [↓reduceIte, one_ne_zero, Fin.mk.injEq] at hab
      omega
    · simp only [↓reduceIte, one_ne_zero, Fin.mk.injEq] at hab
      omega
    · rfl

/-- Control wire of `cnotWire i` is `i`. -/
@[simp]
theorem cnotWire_zero {n : ℕ} (i : Fin n) :
    cnotWire i 0 = ⟨i.val, by have := i.isLt; omega⟩ := by
  simp [cnotWire]

/-- Target wire of `cnotWire i` is `n + i`. -/
@[simp]
theorem cnotWire_one {n : ℕ} (i : Fin n) :
    cnotWire i 1 = ⟨n + i.val, by have := i.isLt; omega⟩ := by
  simp [cnotWire]

/-- Wire embedding placing a 3-qubit Toffoli gate on inputs `i`, `n + i` and carry ancilla
`2 * n + i` inside a `3 * n`-qubit register. -/
def toffoliWire {n : ℕ} (i : Fin n) : Fin 3 ↪ Fin (3 * n) where
  toFun k :=
    if k.val = 0 then ⟨i.val, by have := i.isLt; omega⟩
    else if k.val = 1 then ⟨n + i.val, by have := i.isLt; omega⟩
    else ⟨2 * n + i.val, by have := i.isLt; omega⟩
  inj' := by
    intro a b hab
    have hi := i.isLt
    fin_cases a <;> fin_cases b <;> simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, Fin.mk.injEq] at hab ⊢ <;> omega

/-- First control wire of `toffoliWire i` is `i`. -/
@[simp]
theorem toffoliWire_zero {n : ℕ} (i : Fin n) :
    toffoliWire i 0 = ⟨i.val, by have := i.isLt; omega⟩ := by
  simp [toffoliWire]

/-- Second control wire of `toffoliWire i` is `n + i`. -/
@[simp]
theorem toffoliWire_one {n : ℕ} (i : Fin n) :
    toffoliWire i 1 = ⟨n + i.val, by have := i.isLt; omega⟩ := by
  simp [toffoliWire]

/-- Target carry ancilla wire of `toffoliWire i` is `2 * n + i`. -/
@[simp]
theorem toffoliWire_two {n : ℕ} (i : Fin n) :
    toffoliWire i 2 = ⟨2 * n + i.val, by have := i.isLt; omega⟩ := by
  simp [toffoliWire]

/-- Explicit `2 * n`-qubit `Cslib.Quantum.Circuit` performing transversal bitwise CNOT across
two `n`-qubit registers using `n` `Cslib.Quantum.Gate.cnot` gates. -/
noncomputable def bitwiseCnotCircuit (n : ℕ) : Circuit (2 * n) :=
  (List.finRange n).map fun i ↦ PlacedGate.mk 2 Gate.cnot (cnotWire i)

/-- Explicit `3 * n`-qubit `Cslib.Quantum.Circuit` computing the bitwise carry `m₁ ∧ m₂` into the
third `n`-qubit register using `n` `Cslib.Quantum.Gate.toffoli` gates
(Section 4.3, lines 473–479; Section 5.4, line 676). -/
noncomputable def carryCircuit (n : ℕ) : Circuit (3 * n) :=
  (List.finRange n).map fun i ↦ PlacedGate.mk 3 Gate.toffoli (toffoliWire i)

private theorem cnotGate_eval_ket {n : ℕ} (i : Fin n) (x : BitString (2 * n)) :
    (PlacedGate.mk 2 Gate.cnot (cnotWire i)).eval (ket x) =
      ket (Function.update x ⟨n + i.val, by omega⟩
        (x ⟨n + i.val, by omega⟩ ^^ x ⟨i.val, by omega⟩)) := by
  have hi := i.isLt
  let f : (Fin 2 → Bool) → (Fin 2 → Bool) :=
    fun v ↦ Function.update v 1 (v 1 ^^ v 0)
  have hf : Function.Involutive f := fun v ↦ by
    funext j; fin_cases j <;> simp [f, Function.update]
  have heval := PlacedGate.eval_ofPerm_ket (hf.toPerm f) (cnotWire i) x
  change (PlacedGate.mk 2 (Gate.ofPerm (hf.toPerm f)) (cnotWire i)).eval (ket x) = _
  rw [heval]
  congr 1
  funext j
  by_cases hj : ∃ k : Fin 2, cnotWire i k = j
  · rcases hj with ⟨k, rfl⟩
    rw [splitEquiv_symm_apply_wire]
    fin_cases k
    · have hne : (⟨i.val, by omega⟩ : Fin (2 * n)) ≠ ⟨n + i.val, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp [f, Function.update, hne]
    · simp [f, Function.update]
  · rw [splitEquiv_symm_apply_of_not _ _ _ j hj, splitEquiv_apply_snd]
    have hne : j ≠ ⟨n + i.val, by omega⟩ := by
      intro h; exact hj ⟨1, by rw [cnotWire_one, h]⟩
    simp [Function.update, hne]

private theorem toffoliGate_eval_ket {n : ℕ} (i : Fin n) (x : BitString (3 * n)) :
    (PlacedGate.mk 3 Gate.toffoli (toffoliWire i)).eval (ket x) =
      ket (Function.update x ⟨2 * n + i.val, by omega⟩
        (x ⟨2 * n + i.val, by omega⟩ ^^ (x ⟨i.val, by omega⟩ && x ⟨n + i.val, by omega⟩))) := by
  have hi := i.isLt
  let f : (Fin 3 → Bool) → (Fin 3 → Bool) :=
    fun v ↦ Function.update v 2 (v 2 ^^ (v 0 && v 1))
  have hf : Function.Involutive f := fun v ↦ by
    funext j; fin_cases j <;> simp [f, Function.update]
  have heval := PlacedGate.eval_ofPerm_ket (hf.toPerm f) (toffoliWire i) x
  change (PlacedGate.mk 3 (Gate.ofPerm (hf.toPerm f)) (toffoliWire i)).eval (ket x) = _
  rw [heval]
  congr 1
  funext j
  by_cases hj : ∃ k : Fin 3, toffoliWire i k = j
  · rcases hj with ⟨k, rfl⟩
    rw [splitEquiv_symm_apply_wire]
    fin_cases k
    · have hne : (⟨i.val, by omega⟩ : Fin (3 * n)) ≠ ⟨2 * n + i.val, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp [f, Function.update, hne]
    · have hne : (⟨n + i.val, by omega⟩ : Fin (3 * n)) ≠ ⟨2 * n + i.val, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp [f, Function.update, hne]
    · simp [f, Function.update]
  · rw [splitEquiv_symm_apply_of_not _ _ _ j hj, splitEquiv_apply_snd]
    have hne : j ≠ ⟨2 * n + i.val, by omega⟩ := by
      intro h; exact hj ⟨2, by rw [toffoliWire_two, h]⟩
    simp [Function.update, hne]

private theorem bitwiseCnotCircuit_aux {n : ℕ} (is : List (Fin n)) (hnodup : is.Nodup)
    (x : BitString (2 * n)) :
    Circuit.eval (is.map fun i ↦ PlacedGate.mk 2 Gate.cnot (cnotWire i)) (ket x) =
      ket (fun j : Fin (2 * n) ↦
        if h : ∃ i ∈ is, j.val = n + i.val then
          x j ^^ x ⟨j.val - n, by rcases h with ⟨i, _, hi⟩; omega⟩
        else x j) := by
  induction is generalizing x with
  | nil =>
    simp [Circuit.eval_nil]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_not, hrest⟩
    rw [List.map_cons, Circuit.eval_cons, cnotGate_eval_ket, ih hrest]
    congr 1
    funext j
    have ha_lt : a.val < n := a.isLt
    by_cases hja : j.val = n + a.val
    · have hnotin : ¬ ∃ i ∈ rest, j.val = n + i.val := by
        rintro ⟨i, hi, heq⟩
        have hia : i = a := Fin.ext (by omega)
        exact ha_not (hia ▸ hi)
      have hj_eq : j = ⟨n + a.val, by omega⟩ := Fin.ext hja
      have hmem : ∃ i ∈ a :: rest, j.val = n + i.val := ⟨a, List.mem_cons_self, hja⟩
      rw [dite_eq_right hnotin, dite_eq_left hmem]
      have hupd :
          Function.update x ⟨n + a.val, by omega⟩
              (x ⟨n + a.val, by omega⟩ ^^ x ⟨a.val, by omega⟩) j =
            (x ⟨n + a.val, by omega⟩ ^^ x ⟨a.val, by omega⟩) :=
        (congrArg (Function.update x ⟨n + a.val, by omega⟩
          (x ⟨n + a.val, by omega⟩ ^^ x ⟨a.val, by omega⟩)) hj_eq).trans
          (Function.update_self _ _ x)
      have hsub : (⟨j.val - n, by omega⟩ : Fin (2 * n)) = ⟨a.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hupd, ← hj_eq, hsub]
    · have hne : j ≠ ⟨n + a.val, by omega⟩ := fun h ↦ hja (by simpa using congrArg Fin.val h)
      by_cases hrest_mem : ∃ i ∈ rest, j.val = n + i.val
      · have hmem : ∃ i ∈ a :: rest, j.val = n + i.val := by
          rcases hrest_mem with ⟨i, hi, heq⟩
          exact ⟨i, List.mem_cons_of_mem a hi, heq⟩
        have hne2 : (⟨j.val - n, by rcases hrest_mem with ⟨i, _, hi⟩; omega⟩ : Fin (2 * n)) ≠
            ⟨n + a.val, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          rcases hrest_mem with ⟨i, _, hi⟩
          have hi_lt := i.isLt
          omega
        rw [dite_eq_left hrest_mem, dite_eq_left hmem, Function.update_of_ne hne,
          Function.update_of_ne hne2]
      · have hnotmem : ¬ ∃ i ∈ a :: rest, j.val = n + i.val := by
          rintro ⟨i, hi, heq⟩
          rcases List.mem_cons.mp hi with rfl | hir
          · exact hja heq
          · exact hrest_mem ⟨i, hir, heq⟩
        rw [dite_eq_right hrest_mem, dite_eq_right hnotmem, Function.update_of_ne hne]

/-- Evaluating the explicit `n`-CNOT circuit `bitwiseCnotCircuit n` on two concatenated `n`-qubit
registers `|m₁, m₂⟩` yields `|m₁, m₁ + m₂⟩`. -/
theorem bitwiseCnotCircuit_eval_ket {n : ℕ} (m₁ m₂ : BitString n) :
    (bitwiseCnotCircuit n).eval
        (ket (fun j : Fin (2 * n) ↦
          if h : j.val < n then m₁ ⟨j.val, h⟩ else m₂ ⟨j.val - n, by omega⟩)) =
      ket (fun j : Fin (2 * n) ↦
        if h : j.val < n then m₁ ⟨j.val, h⟩ else (m₁ + m₂) ⟨j.val - n, by omega⟩) := by
  unfold bitwiseCnotCircuit
  rw [bitwiseCnotCircuit_aux (List.finRange n) (List.nodup_finRange n)]
  congr 1
  funext j
  have hj_lt := j.isLt
  by_cases hj : j.val < n
  · have hnot : ¬ ∃ i ∈ List.finRange n, j.val = n + i.val := by
      rintro ⟨i, _, hi⟩; omega
    rw [dite_eq_right hnot, dite_eq_left hj, dite_eq_left hj]
  · have hmem : ∃ i ∈ List.finRange n, j.val = n + i.val :=
      ⟨⟨j.val - n, by omega⟩, List.mem_finRange _, by dsimp only; omega⟩
    have hlt : j.val - n < n := by omega
    rw [dite_eq_left hmem, dite_eq_right hj, dite_eq_right hj, dite_eq_left hlt]
    exact Bool.xor_comm _ _

private theorem carryCircuit_aux {n : ℕ} (is : List (Fin n)) (hnodup : is.Nodup)
    (x : BitString (3 * n)) :
    Circuit.eval (is.map fun i ↦ PlacedGate.mk 3 Gate.toffoli (toffoliWire i)) (ket x) =
      ket (fun j : Fin (3 * n) ↦
        if h : ∃ i ∈ is, j.val = 2 * n + i.val then
          x j ^^ (x ⟨j.val - 2 * n, by rcases h with ⟨i, _, hi⟩; omega⟩ &&
            x ⟨j.val - n, by rcases h with ⟨i, _, hi⟩; omega⟩)
        else x j) := by
  induction is generalizing x with
  | nil =>
    simp [Circuit.eval_nil]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_not, hrest⟩
    rw [List.map_cons, Circuit.eval_cons, toffoliGate_eval_ket, ih hrest]
    congr 1
    funext j
    have ha_lt : a.val < n := a.isLt
    by_cases hja : j.val = 2 * n + a.val
    · have hnotin : ¬ ∃ i ∈ rest, j.val = 2 * n + i.val := by
        rintro ⟨i, hi, heq⟩
        have hia : i = a := Fin.ext (by omega)
        exact ha_not (hia ▸ hi)
      have hj_eq : j = ⟨2 * n + a.val, by omega⟩ := Fin.ext hja
      have hmem : ∃ i ∈ a :: rest, j.val = 2 * n + i.val := ⟨a, List.mem_cons_self, hja⟩
      rw [dite_eq_right hnotin, dite_eq_left hmem]
      have hupd :
          Function.update x ⟨2 * n + a.val, by omega⟩
              (x ⟨2 * n + a.val, by omega⟩ ^^ (x ⟨a.val, by omega⟩ && x ⟨n + a.val, by omega⟩)) j =
            (x ⟨2 * n + a.val, by omega⟩ ^^ (x ⟨a.val, by omega⟩ && x ⟨n + a.val, by omega⟩)) :=
        (congrArg (Function.update x ⟨2 * n + a.val, by omega⟩
          (x ⟨2 * n + a.val, by omega⟩ ^^ (x ⟨a.val, by omega⟩ && x ⟨n + a.val, by omega⟩)))
          hj_eq).trans (Function.update_self _ _ x)
      have hsub1 : (⟨j.val - 2 * n, by omega⟩ : Fin (3 * n)) = ⟨a.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hsub2 : (⟨j.val - n, by omega⟩ : Fin (3 * n)) = ⟨n + a.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hupd, ← hj_eq, hsub1, hsub2]
    · have hne : j ≠ ⟨2 * n + a.val, by omega⟩ := fun h ↦ hja (by simpa using congrArg Fin.val h)
      by_cases hrest_mem : ∃ i ∈ rest, j.val = 2 * n + i.val
      · have hmem : ∃ i ∈ a :: rest, j.val = 2 * n + i.val := by
          rcases hrest_mem with ⟨i, hi, heq⟩
          exact ⟨i, List.mem_cons_of_mem a hi, heq⟩
        have hne1 : (⟨j.val - 2 * n, by rcases hrest_mem with ⟨i, _, hi⟩; omega⟩ : Fin (3 * n)) ≠
            ⟨2 * n + a.val, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          rcases hrest_mem with ⟨i, _, hi⟩
          have hi_lt := i.isLt
          omega
        have hne2 : (⟨j.val - n, by rcases hrest_mem with ⟨i, _, hi⟩; omega⟩ : Fin (3 * n)) ≠
            ⟨2 * n + a.val, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          rcases hrest_mem with ⟨i, _, hi⟩
          have hi_lt := i.isLt
          omega
        rw [dite_eq_left hrest_mem, dite_eq_left hmem, Function.update_of_ne hne,
          Function.update_of_ne hne1, Function.update_of_ne hne2]
      · have hnotmem : ¬ ∃ i ∈ a :: rest, j.val = 2 * n + i.val := by
          rintro ⟨i, hi, heq⟩
          rcases List.mem_cons.mp hi with rfl | hir
          · exact hja heq
          · exact hrest_mem ⟨i, hir, heq⟩
        rw [dite_eq_right hrest_mem, dite_eq_right hnotmem, Function.update_of_ne hne]

/-- **Multi-qubit Toffoli carry circuit correctness** (Section 4.3, Equation (8), lines 473–479):
starting from `|m₁, m₂, 0⟩`, `carryCircuit n` produces `|m₁, m₂, m₁ ∧ m₂⟩`. -/
theorem carryCircuit_eval_ket {n : ℕ} (m₁ m₂ : BitString n) :
    (carryCircuit n).eval (ket (append3 m₁ m₂ (fun _ ↦ false))) =
      ket (append3 m₁ m₂ (bitAnd m₁ m₂)) := by
  unfold carryCircuit
  rw [carryCircuit_aux (List.finRange n) (List.nodup_finRange n)]
  congr 1
  funext j
  have hj_lt := j.isLt
  by_cases hj1 : j.val < n
  · have hnot : ¬ ∃ i ∈ List.finRange n, j.val = 2 * n + i.val := by
      rintro ⟨i, _, hi⟩; omega
    rw [dite_eq_right hnot, append3, append3, dite_eq_left hj1, dite_eq_left hj1]
  · by_cases hj2 : j.val < 2 * n
    · have hnot : ¬ ∃ i ∈ List.finRange n, j.val = 2 * n + i.val := by
        rintro ⟨i, _, hi⟩; omega
      rw [dite_eq_right hnot, append3, append3, dite_eq_right hj1, dite_eq_right hj1,
        dite_eq_left hj2, dite_eq_left hj2]
    · have hmem : ∃ i ∈ List.finRange n, j.val = 2 * n + i.val :=
        ⟨⟨j.val - 2 * n, by omega⟩, List.mem_finRange _, by dsimp only; omega⟩
      have h1 : j.val - 2 * n < n := by omega
      have h2a : ¬ (j.val - n < n) := by omega
      have h2b : j.val - n < 2 * n := by omega
      have hidx : (⟨j.val - n - n, by omega⟩ : Fin n) = ⟨j.val - 2 * n, h1⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [dite_eq_left hmem]
      simp only [append3, hj1, hj2, h1, h2a, h2b, ↓reduceDIte, Bool.false_xor, bitAnd_apply, hidx]

/-- **End-to-end QOTP homomorphic arithmetic addition correctness** (Section 4.3, lines 451–480;
Section 5.4, lines 652–682): for any `n`-bit integers `m₁, m₂` and QOTP keys `(a, b, c, d)`:
1. The Toffoli carry circuit prepares `|m₁, m₂, m₁ ∧ m₂⟩` with measurement probability 1.
2. Homomorphic CNOT on the QOTP-encrypted registers followed by key-updated decryption recovers
   `|m₁, m₁ ⊕ m₂⟩` with measurement probability 1 (and preserves exact density-matrix evolution).
3. Adding the left-shifted carry to the decrypted parity register recovers the exact integer sum
   `equivFin n m₁ + equivFin n m₂`. -/
theorem qotp_homomorphic_arithmetic_add {n : ℕ} (a b c d m₁ m₂ : BitString n) :
    let encOp := pauliString a b ⊗ₖ pauliString c d
    let decOp := (pauliString a (b + d))ᴴ ⊗ₖ (pauliString (a + c) d)ᴴ
    let U := bitwiseCnotMatrix n
    let decryptedState :=
      toEuclideanCLM (n := BitString n × BitString n) (𝕜 := ℂ) (decOp * U * encOp) (ket (m₁, m₂))
    measureProb ((carryCircuit n).eval (ket (append3 m₁ m₂ (fun _ ↦ false))))
        {append3 m₁ m₂ (bitAnd m₁ m₂)} = 1 ∧
      measureProb decryptedState {(m₁, m₁ + m₂)} = 1 ∧
      (BitString.equivFin n (m₁ + m₂) : ℕ) +
          (BitString.equivFin (n + 1) (shiftLeftOne (bitAnd m₁ m₂)) : ℕ) =
        (BitString.equivFin n m₁ : ℕ) + (BitString.equivFin n m₂ : ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [carryCircuit_eval_ket, measureProb_ket]
    simp
  · rw [qotp_homomorphic_cnot_ket, measureProb_ket]
    simp
  · exact (val_equivFin_add_eq_xor_add_shiftLeftOne_and m₁ m₂).symm

/-- Non-degenerate 4-qubit witness for QOTP homomorphic arithmetic addition: `13 + 11 = 24`
with non-zero Pauli keys `a, b, c, d` and overlapping 1-bits generating nontrivial carries. -/
theorem qotp_arithmetic_add_nonvacuity :
    let m₁ : BitString 4 := (BitString.equivFin 4).symm ⟨13, by decide⟩
    let m₂ : BitString 4 := (BitString.equivFin 4).symm ⟨11, by decide⟩
    let a : BitString 4 := ![true, false, true, true]
    let b : BitString 4 := ![false, true, true, false]
    let c : BitString 4 := ![true, true, false, true]
    let d : BitString 4 := ![true, false, false, true]
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      (BitString.equivFin 4 (m₁ + m₂) : ℕ) +
        (BitString.equivFin 5 (shiftLeftOne (bitAnd m₁ m₂)) : ℕ) = 24 ∧
      measureProb
        (toEuclideanCLM (n := BitString 4 × BitString 4) (𝕜 := ℂ)
          (((pauliString a (b + d))ᴴ ⊗ₖ (pauliString (a + c) d)ᴴ) *
            bitwiseCnotMatrix 4 * (pauliString a b ⊗ₖ pauliString c d))
          (ket (m₁, m₂)))
        {(m₁, m₁ + m₂)} = 1 := by
  intro m₁ m₂ a b c d
  have ha : a ≠ 0 := by intro h; exact absurd (congrFun h 0) (by decide)
  have hb : b ≠ 0 := by intro h; exact absurd (congrFun h 1) (by decide)
  have hc : c ≠ 0 := by intro h; exact absurd (congrFun h 0) (by decide)
  have hd : d ≠ 0 := by intro h; exact absurd (congrFun h 0) (by decide)
  have hmain := qotp_homomorphic_arithmetic_add a b c d m₁ m₂
  have hm₁ : (BitString.equivFin 4 m₁ : ℕ) = 13 := by simp [m₁]
  have hm₂ : (BitString.equivFin 4 m₂ : ℕ) = 11 := by simp [m₂]
  refine ⟨ha, hb, hc, hd, ?_, hmain.2.1⟩
  rw [hmain.2.2, hm₁, hm₂]

end Papers.arxiv_2512_17748
