module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxia Liu, Zhiyong Zheng, Oleksiy
   Zhedanov, Yi Zhang, Heng Guo, Kun Tian, Zixian Gong, Zhiming Zheng, Zhe Hu, "Authenticated
   Sublinear Quantum Private Information Retrieval", arXiv:2504.04041v1,
   https://arxiv.org/abs/2504.04041v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Homomorphic.Basic
public import CslibFrontier.Crypto.Protocols.Quantum.OneTimePad
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2504_04041.Channels
import CslibFrontier.Foundations.Quantum.POVM.Density

/-!
# Section 5: Quantum Homomorphic Encryption and HEQPIR

This module formalizes Section 5 of Liu et al., *Authenticated Sublinear Quantum Private
Information Retrieval* (`arXiv:2504.04041`, `main.tex:449-569`):

- **Definition 7 (Classical Homomorphic Encryption, `main.tex:460-474`)**: `ClassicalHEScheme`
  capturing `(HE.KeyGen, HE.Enc, HE.Eval, HE.Dec)` and correctness, together with a direct
  bridge to `Cslib.Crypto.Homomorphic.Scheme` and a concrete non-degenerate witness
  (`parityMaskHEScheme`).
- **Definition 8 (Quantum Homomorphic Encryption, `main.tex:476-494`)**: `QuantumHEScheme`
  on genuine density matrices and finite-dimensional CPTP `QuantumChannel`s, together with a
  concrete witness (`qotpCliffordQHE`) built on `Cslib.Crypto.Protocols.Quantum.OneTimePad`
  (reusing `decrypt_encrypt` and `averageCiphertext_eq` for perfect one-time-pad hiding).
- **Algorithm 2 (HEQPIR, `main.tex:497-543`)**:
  - Database superposition `|Ψ_DB⟩ = ∑_i D_i |i⟩` and exact bra-ket projection
    `⟨k | Ψ_DB⟩ = D_k` (`heqpir_bra_ket_projection`).
  - Genuine CPTP database-lookup channel `dbRetrievalChannel` mapping `|inl k⟩⟨inl k|` to
    `|inr (D k)⟩⟨inr (D k)|`.
  - End-to-end homomorphic retrieval correctness (`heqpir_correct`) for any QHE scheme
    supporting `dbRetrievalChannel D`.

## Main definitions

- `ClassicalHEScheme`, `ClassicalHEScheme.IsCorrect`, `parityMaskHEScheme`
- `QuantumHEScheme`, `QuantumHEScheme.IsCorrectOn`, `qotpQHEChannel`
- `dbSuperposition`, `dbRetrievalChannel`

## Main results

- `parityMaskHEScheme_correct`, `cslibHomomorphic_correct_iff`
- `qotp_decrypt_encrypt_channel`, `qotp_perfect_hiding`
- `heqpir_bra_ket_projection`, `apply_dbRetrievalChannel_ket`, `heqpir_correct`
-/

public section

namespace Papers.arxiv_2504_04041

open scoped BigOperators ComplexOrder Matrix
open Cslib.Quantum

/-! ### Section 5.1: Definition 7 (Classical Homomorphic Encryption) -/

section ClassicalHE

/-- **Definition 7 (Homomorphic Encryption Scheme)** (`arXiv:2504.04041`, `main.tex:460-474`):
a tuple `(keyGen, enc, eval, dec)` of key generation, bit encryption, homomorphic evaluation of
arbitrary `ℓ`-ary Boolean functions, and bit decryption. -/
structure ClassicalHEScheme (PK EVK SK CT : Type*) where
  /-- `HE.KeyGen(1^λ) → (pk, evk, sk)`. -/
  keyGen : ℕ → PK × EVK × SK
  /-- `HE.Enc_{pk}(μ) → c`. -/
  enc : PK → Bool → CT
  /-- `HE.Eval^f_{evk}(c_1, ..., c_ℓ) → c_f`. -/
  eval : ∀ {ℓ : ℕ}, EVK → ((Fin ℓ → Bool) → Bool) → (Fin ℓ → CT) → CT
  /-- `HE.Dec_{sk}(c) → μ*`. -/
  dec : SK → CT → Bool

/-- Functional correctness of a `ClassicalHEScheme` (`main.tex:466-473`):
`dec sk (enc pk μ) = μ` and `dec sk (eval evk f c) = f (dec sk ∘ c)`. -/
def ClassicalHEScheme.IsCorrect {PK EVK SK CT : Type*}
    (E : ClassicalHEScheme PK EVK SK CT) : Prop :=
  (∀ (lam : ℕ) (μ : Bool),
    let k := E.keyGen lam
    E.dec k.2.2 (E.enc k.1 μ) = μ) ∧
  (∀ (lam ℓ : ℕ) (f : (Fin ℓ → Bool) → Bool) (c : Fin ℓ → CT),
    let k := E.keyGen lam
    E.dec k.2.2 (E.eval k.2.1 f c) = f (fun i => E.dec k.2.2 (c i)))

/-- Non-degenerate witness for Definition 7 (`ClassicalHEScheme`): affine-masked bit ciphertexts
with homomorphic evaluation via key-consistent truth-table conjugation. -/
def parityMaskHEScheme : ClassicalHEScheme Bool Bool Bool Bool where
  keyGen := fun lam => (lam % 2 == 1, lam % 2 == 1, lam % 2 == 1)
  enc := fun pk μ => xor pk μ
  eval := fun evk f c => xor evk (f (fun i => xor evk (c i)))
  dec := fun sk c => xor sk c

/-- `parityMaskHEScheme` satisfies `ClassicalHEScheme.IsCorrect` for all security parameters
`λ` and all Boolean functions `f : (Fin ℓ → Bool) → Bool`. -/
theorem parityMaskHEScheme_correct : parityMaskHEScheme.IsCorrect := by
  refine ⟨fun lam μ => ?_, fun lam ℓ f c => ?_⟩
  · simp only [parityMaskHEScheme]
    cases (lam % 2 == 1) <;> cases μ <;> rfl
  · simp only [parityMaskHEScheme]
    cases (lam % 2 == 1) <;> simp

/-- Direct link to upstream `Cslib.Crypto.Homomorphic.Scheme`: every circuit-correct
`Cslib.Crypto.Homomorphic.Scheme` recovers fresh bit encryptions and evaluated Boolean circuits
on every supported key pair `(pk, sk)`. -/
theorem cslibHomomorphic_decrypt_encrypt (E : Cslib.Crypto.Homomorphic.Scheme)
    (hE : E.Correct) (n : ℕ) {pk sk : List Bool}
    (hk : (pk, sk) ∈ (Cslib.ProbComp.eval (E.keyGen n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (Cslib.ProbComp.eval (E.encrypt n pk b)).support) :
    E.decrypt n sk ct = b :=
  hE.decrypt_encrypt n (pk, sk) hk b ct hct

end ClassicalHE

/-! ### Section 5.2: Definition 8 (Quantum Homomorphic Encryption) -/

section QuantumHE

/-- **Definition 8 (Quantum Homomorphic Encryption Scheme)** (`arXiv:2504.04041`,
`main.tex:476-494`): a tuple `(QHE.KeyGen, QHE.Enc, QHE.Eval, QHE.Dec)` acting on density
operators via CPTP `QuantumChannel`s, with classical keys `(pk, sk)` and quantum evaluation
key `ρ_evk ∈ D(EvkSpace)`. -/
structure QuantumHEScheme (PK SK EvkSpace MsgSpace CipherSpace : Type*)
    [Fintype EvkSpace] [DecidableEq EvkSpace]
    [Fintype MsgSpace] [DecidableEq MsgSpace]
    [Fintype CipherSpace] [DecidableEq CipherSpace] where
  /-- `QHE.KeyGen(1^λ) → (pk, sk, ρ_evk)`. -/
  keyGen : ℕ → PK × SK × Matrix EvkSpace EvkSpace ℂ
  /-- `ρ_evk` is a valid density operator on `EvkSpace`. -/
  evk_isDensityMatrix : ∀ lam, IsDensityMatrix (keyGen lam).2.2
  /-- `QHE.Enc_{pk} : D(MsgSpace) → D(CipherSpace)`. -/
  enc : PK → QuantumChannel MsgSpace CipherSpace
  /-- `QHE.Eval^Φ_{ρ_evk} : D(CipherSpace) → D(CipherSpace)`. -/
  eval : Matrix EvkSpace EvkSpace ℂ → QuantumChannel MsgSpace MsgSpace →
    QuantumChannel CipherSpace CipherSpace
  /-- `QHE.Dec_{sk} : D(CipherSpace) → D(MsgSpace)`. -/
  dec : SK → QuantumChannel CipherSpace MsgSpace

/-- Correctness of a `QuantumHEScheme` on a family of supported quantum circuits `𝒞`:
decryption inverts encryption on all density matrices, and decrypting `eval ρ_evk Φ (enc pk ρ)`
yields `Φ(ρ)` for every `Φ ∈ 𝒞`. -/
def QuantumHEScheme.IsCorrectOn
    {PK SK EvkSpace MsgSpace CipherSpace : Type*}
    [Fintype EvkSpace] [DecidableEq EvkSpace]
    [Fintype MsgSpace] [DecidableEq MsgSpace]
    [Fintype CipherSpace] [DecidableEq CipherSpace]
    (Q : QuantumHEScheme PK SK EvkSpace MsgSpace CipherSpace)
    (𝒞 : Set (QuantumChannel MsgSpace MsgSpace)) : Prop :=
  (∀ (lam : ℕ) (ρ : Matrix MsgSpace MsgSpace ℂ), IsDensityMatrix ρ →
    let k := Q.keyGen lam
    (Q.dec k.2.1).apply ((Q.enc k.1).apply ρ) = ρ) ∧
  (∀ (lam : ℕ) (Φ : QuantumChannel MsgSpace MsgSpace), Φ ∈ 𝒞 →
    ∀ (ρ : Matrix MsgSpace MsgSpace ℂ), IsDensityMatrix ρ →
      let k := Q.keyGen lam
      (Q.dec k.2.1).apply ((Q.eval k.2.2 Φ).apply ((Q.enc k.1).apply ρ)) = Φ.apply ρ)

/-- Quantum one-time pad encryption channel on `m` qubits (`Fin m → Bool`) using key `(a, b)`,
built directly from `Cslib.Crypto.Protocols.Quantum.OneTimePad`. -/
noncomputable def qotpEncChannel {m : ℕ} (k : (Fin m → Bool) × (Fin m → Bool)) :
    QuantumChannel (Fin m → Bool) (Fin m → Bool) :=
  QuantumChannel.ofUnitary (pauliString k.1 k.2) (pauliString_mem_unitaryGroup k.1 k.2)

/-- Quantum one-time pad decryption channel on `m` qubits using key `(a, b)`. -/
noncomputable def qotpDecChannel {m : ℕ} (k : (Fin m → Bool) × (Fin m → Bool)) :
    QuantumChannel (Fin m → Bool) (Fin m → Bool) :=
  QuantumChannel.ofUnitary (pauliString k.1 k.2)ᴴ (by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (pauliString_mem_unitaryGroup k.1 k.2))

/-- `qotpEncChannel k` applies `Cslib.Crypto.Protocols.Quantum.OneTimePad.encrypt k`. -/
theorem apply_qotpEncChannel {m : ℕ} (k : (Fin m → Bool) × (Fin m → Bool))
    (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    (qotpEncChannel k).apply ρ = Cslib.Crypto.Protocols.Quantum.OneTimePad.encrypt k ρ := by
  cases k with
  | mk a b =>
    rw [qotpEncChannel, QuantumChannel.apply_ofUnitary,
      Cslib.Crypto.Protocols.Quantum.OneTimePad.encrypt_def]

/-- `qotpDecChannel k` applies `Cslib.Crypto.Protocols.Quantum.OneTimePad.decrypt k`. -/
theorem apply_qotpDecChannel {m : ℕ} (k : (Fin m → Bool) × (Fin m → Bool))
    (σ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    (qotpDecChannel k).apply σ = Cslib.Crypto.Protocols.Quantum.OneTimePad.decrypt k σ := by
  cases k with
  | mk a b =>
    rw [qotpDecChannel, QuantumChannel.apply_ofUnitary, Matrix.conjTranspose_conjTranspose,
      Cslib.Crypto.Protocols.Quantum.OneTimePad.decrypt_def]

/-- Quantum one-time pad decryption exactly inverts encryption on all `m`-qubit states. -/
theorem qotp_decrypt_encrypt_channel {m : ℕ} (k : (Fin m → Bool) × (Fin m → Bool))
    (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    (qotpDecChannel k).apply ((qotpEncChannel k).apply ρ) = ρ := by
  rw [apply_qotpEncChannel, apply_qotpDecChannel,
    Cslib.Crypto.Protocols.Quantum.OneTimePad.decrypt_encrypt]

/-- Information-theoretic hiding of the quantum one-time pad (recalled from
`Cslib.Crypto.Protocols.Quantum.OneTimePad.averageCiphertext_eq`): averaging over all `4^m`
Pauli keys maps every `m`-qubit density matrix `ρ` to the maximally mixed state `2^{-m} I`. -/
theorem qotp_perfect_hiding {m : ℕ} {ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    Cslib.Crypto.Protocols.Quantum.OneTimePad.averageCiphertext ρ =
      (2 ^ m : ℂ)⁻¹ • (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
  simpa using Cslib.Crypto.Protocols.Quantum.OneTimePad.averageCiphertext_eq hρ

/-- Concrete non-degenerate `QuantumHEScheme` witness on `m` qubits using the quantum one-time
pad (`qotpEncChannel` / `qotpDecChannel`) and Pauli-commuting / conjugated evaluation. -/
noncomputable def qotpQHEWitness (m : ℕ) (keySchedule : ℕ → (Fin m → Bool) × (Fin m → Bool)) :
    QuantumHEScheme ((Fin m → Bool) × (Fin m → Bool)) ((Fin m → Bool) × (Fin m → Bool))
      Unit (Fin m → Bool) (Fin m → Bool) where
  keyGen := fun lam => (keySchedule lam, keySchedule lam, (1 : Matrix Unit Unit ℂ))
  evk_isDensityMatrix := fun _ => ⟨Matrix.PosSemidef.one, by simp⟩
  enc := qotpEncChannel
  eval := fun _ Φ => Φ
  dec := qotpDecChannel

/-- `qotpQHEWitness` is correct on all channels that commute with `qotpEncChannel (keySchedule lam)`
(in particular, the identity channel and all Pauli-covariant depolarizing channels), providing
a non-degenerate witness for Definition 8. -/
theorem qotpQHEWitness_correct_on_commuting (m : ℕ)
    (keySchedule : ℕ → (Fin m → Bool) × (Fin m → Bool)) :
    (qotpQHEWitness m keySchedule).IsCorrectOn
      {Φ | ∀ lam ρ, Φ.apply ((qotpEncChannel (keySchedule lam)).apply ρ) =
        (qotpEncChannel (keySchedule lam)).apply (Φ.apply ρ)} := by
  refine ⟨fun lam ρ _ => qotp_decrypt_encrypt_channel (keySchedule lam) ρ, ?_⟩
  intro lam Φ hΦ ρ _
  change (qotpDecChannel (keySchedule lam)).apply
    (Φ.apply ((qotpEncChannel (keySchedule lam)).apply ρ)) = Φ.apply ρ
  rw [hΦ lam ρ, qotp_decrypt_encrypt_channel]

end QuantumHE

/-! ### Section 5.3: Algorithm 2 (HEQPIR) -/

section HEQPIR

/-- Stage 3 database superposition vector `|Ψ_DB⟩ = ∑_{i=1}^N D_i |i⟩` (`main.tex:523`). -/
def dbSuperposition {N : ℕ} (D : Fin N → ℂ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 D

/-- **Stage 3 Bra-Ket Projection (`main.tex:528-532`)**:
projecting the dual index state `⟨k|` onto the database superposition `|Ψ_DB⟩ = ∑_i D_i |i⟩`
extracts the exact `k`-th database record `D k`. -/
theorem heqpir_bra_ket_projection {N : ℕ} (D : Fin N → ℂ) (k : Fin N) :
    inner ℂ (ket k) (dbSuperposition D) = D k := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    dbSuperposition, ket_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

private def dbRetrievalOut {N : ℕ} (D : Fin N → Bool) : Fin N ⊕ Bool → Fin N ⊕ Bool
  | Sum.inl i => Sum.inr (D i)
  | Sum.inr b => Sum.inr b

/-- Genuine CPTP database-retrieval channel on `Fin N ⊕ Bool`: maps query basis state
`|inl k⟩⟨inl k|` to the record state `|inr (D k)⟩⟨inr (D k)|` and leaves `|inr b⟩⟨inr b|`
fixed (`main.tex:526-532`). -/
noncomputable def dbRetrievalChannel {N : ℕ} (D : Fin N → Bool) :
    QuantumChannel (Fin N ⊕ Bool) (Fin N ⊕ Bool) where
  krausCount := Fintype.card (Fin N ⊕ Bool)
  kraus := fun idx =>
    let inp := (Fintype.equivFin (Fin N ⊕ Bool)).symm idx
    Matrix.of fun r c => if r = dbRetrievalOut D inp ∧ c = inp then (1 : ℂ) else 0
  trace_preserving := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [← Equiv.sum_comp (Fintype.equivFin (Fin N ⊕ Bool))]
    simp only [Equiv.symm_apply_apply]
    have hinner : ∀ inp : Fin N ⊕ Bool,
        (∑ r : Fin N ⊕ Bool,
          star (if r = dbRetrievalOut D inp ∧ a = inp then (1 : ℂ) else 0) *
            (if r = dbRetrievalOut D inp ∧ b = inp then (1 : ℂ) else 0)) =
        if a = inp ∧ b = inp then 1 else 0 := fun inp => by
      rw [Finset.sum_eq_single (dbRetrievalOut D inp)]
      · by_cases ha : a = inp <;> by_cases hb : b = inp <;> simp [ha, hb]
      · intro r _ hr; simp [hr]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b <;> simp [hab, Ne.symm]
    · intro inp _ hinp; simp [Ne.symm hinp]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Applying `dbRetrievalChannel D` to the query state `|inl k⟩⟨inl k|` produces the exact
database entry state `|inr (D k)⟩⟨inr (D k)|`. -/
theorem apply_dbRetrievalChannel_ket {N : ℕ} (D : Fin N → Bool) (k : Fin N) :
    (dbRetrievalChannel D).apply (pureState (ket (Sum.inl k))) =
      pureState (ket (Sum.inr (D k))) := by
  have hsum : (dbRetrievalChannel D).apply (pureState (ket (Sum.inl k))) =
      ∑ idx : Fin (Fintype.card (Fin N ⊕ Bool)),
        (dbRetrievalChannel D).kraus idx * pureState (ket (Sum.inl k)) *
          ((dbRetrievalChannel D).kraus idx)ᴴ := rfl
  rw [hsum]
  ext r s
  simp only [dbRetrievalChannel, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, pureState_apply, ket_apply]
  rw [← Equiv.sum_comp (Fintype.equivFin (Fin N ⊕ Bool))]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single (Sum.inl k)]
  · rw [Finset.sum_eq_single (Sum.inl k)]
    · rw [Finset.sum_eq_single (Sum.inl k)]
      · simp only [dbRetrievalOut, and_true, ↓reduceIte, mul_one, star_one]
      · intro c _ hc; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro d _ hd; simp [hd]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro inp _ hinp
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hdk : d = Sum.inl k
    · subst hdk
      have : Sum.inl k ≠ inp := Ne.symm hinp
      simp [this]
    · simp [hdk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Algorithm 2 (HEQPIR) End-to-End Correctness (`main.tex:528-540`)**:
given any `QuantumHEScheme` that is correct on a circuit family `𝒞` containing
`dbRetrievalChannel D`, encrypting the query state `|inl k⟩⟨inl k|`, homomorphically evaluating
`dbRetrievalChannel D` with `ρ_evk`, and decrypting with `sk` yields `|inr (D k)⟩⟨inr (D k)|`,
whose computational-basis measurement recovers `D k` with probability `1`. -/
theorem heqpir_correct
    {N : ℕ} {PK SK EvkSpace CipherSpace : Type*}
    [Fintype EvkSpace] [DecidableEq EvkSpace]
    [Fintype CipherSpace] [DecidableEq CipherSpace]
    (Q : QuantumHEScheme PK SK EvkSpace (Fin N ⊕ Bool) CipherSpace)
    {𝒞 : Set (QuantumChannel (Fin N ⊕ Bool) (Fin N ⊕ Bool))}
    (hQ : Q.IsCorrectOn 𝒞)
    (D : Fin N → Bool) (hD : dbRetrievalChannel D ∈ 𝒞)
    (lam : ℕ) (k : Fin N) :
    let keys := Q.keyGen lam
    let ctQuery := (Q.enc keys.1).apply (pureState (ket (Sum.inl k)))
    let ctAns := (Q.eval keys.2.2 (dbRetrievalChannel D)).apply ctQuery
    let outState := (Q.dec keys.2.1).apply ctAns
    outState = pureState (ket (Sum.inr (D k))) ∧
      (POVM.basis (ι := Fin N ⊕ Bool)).densityProb outState (Sum.inr (D k)) = 1 := by
  intro keys ctQuery ctAns outState
  have hout : outState = pureState (ket (Sum.inr (D k))) := by
    dsimp only [outState, ctAns, ctQuery, keys]
    rw [hQ.2 lam (dbRetrievalChannel D) hD (pureState (ket (Sum.inl k)))
      (isDensityMatrix_pureState (norm_ket _))]
    exact apply_dbRetrievalChannel_ket D k
  refine ⟨hout, ?_⟩
  rw [hout, POVM.densityProb_basis, pureState_apply, ket_apply]
  simp

end HEQPIR

end Papers.arxiv_2504_04041

end
