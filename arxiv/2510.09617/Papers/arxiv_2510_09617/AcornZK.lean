module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii A. Gerasimov, "ChipmunkRing: A
   Practical Post-Quantum Ring Signature Scheme for Blockchain Applications", arXiv:2510.09617,
   https://arxiv.org/abs/2510.09617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2510_09617.Correctness
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Acorn Verification: Zero-Knowledge, Acorn-Layer Hiding, and Soundness Refutation

This module formalizes Section 4.4 (`main.tex:377-426`) of `arXiv:2510.09617`:

- **Theorem 4 (Acorn Zero-Knowledge, `main.tex:399-410`)** is **proved**: because `acornProof`
  (Equation (5), `main.tex:279-283`) uses only public inputs `(pk, M, r)` and never touches any
  secret key, a witness-free simulator running the same public procedure reproduces the real
  distribution with statistical distance `0 ≤ 2^{-768}`. In the random oracle model, a fresh
  768-bit output is uniform with point probability `2^{-768}` (Equation (8)).
- **Theorem 5, Acorn-layer clause (`main.tex:412-425`)** is **proved**: the Acorn proof vector
  generated in Algorithm 2 (`main.tex:208-212`) is identically distributed for all ring signers
  `π₁, π₂`, so any adversary seeing only the Acorn layer has distinguishing advantage `0` and
  guessing probability `1 / |ℛ|`. (The overall ring-anonymity clause of Theorem 5 is refuted in
  `SecurityRefutations.lean` because Algorithm 2 exposes the raw HOTS signature `σ_chip`.)
- **Equation (6) (`main.tex:389`)** is **refuted and sharply repaired**: `C(1000, 2) = 499,500 >
  2^18 = 262,144`, so `C(1000, 2) · 2^{-768} > 2^{-750}`, while `< 2^{-749}` holds sharply.
- **Theorem 3 (Acorn Soundness, `main.tex:379-398`)** is **formally refuted** under
  standard Lean axioms: since neither `acornProof` nor `acornVerify` (Algorithm 4) involves any
  secret key, a deterministic witness-free cheating prover `acornForge` passes verification with
  probability `1` even on invalid public keys `pk` admitting **no** secret key at all (`pk ∉ L_R`),
  violating both the claimed bound `2^{-149} + 2^{-750}` and asymptotic negligibility.

## Main definitions

- `acornZKSystem`: packages Acorn proof generation and Algorithm 4 verification as a
  `ZKProofSystem` for the valid-HOTS-keypair relation.
- `acornSimulator`: witness-free simulator for Theorem 4.
- `acornForge`: deterministic witness-free cheating prover refuting Theorem 3.
- `acornLayerDistribution`: distribution of the full ring Acorn proof array from Algorithm 2.

## Main results

- `acornZKSystem_complete`: perfect completeness (Definition 4, `main.tex:57`).
- `acorn_zero_knowledge_exact`, `acorn_rom_uniform_proof_prob`: Theorem 4 (`main.tex:399-410`).
- `acorn_layer_perfect_signer_hiding`, `acorn_layer_guessing_prob_eq_inv_card`: Acorn-layer
  clause of Theorem 5 (`main.tex:412-425`).
- `not_acorn_collision_bound_750`, `acorn_collision_bound_749`: refutation and sharp repair of
  Equation (6) (`main.tex:389`).
- `acorn_forge_accepts`, `not_acorn_soundWith`, `not_acorn_asymptotic_sound`,
  `acorn_soundness_refutation_concrete`: formal refutation of Theorem 3 (`main.tex:379-398`) with
  an unconditional non-degenerate concrete witness on `n = 512, q = 3,168,257`.
-/

public section

namespace Papers.arxiv_2510_09617

open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Acorn Verification as a `ZKProofSystem` -/

/-- Packages Acorn proof generation (Equation (5), `main.tex:279-283`) and Algorithm 4 verification
(`main.tex:356-367`) as a `ZKProofSystem` for the relation `IsValidHotsKeyPair deriveA pk sk`
(knowing a valid HOTS secret key for public key `pk` on message `msg`). -/
noncomputable def acornZKSystem
    {Seed Transcript Msg Rand Proof Digest : Type*} {n q : ℕ} [DecidableEq Proof]
    (deriveA : Seed → ChipmunkRingPoly n q)
    (acorn : AcornSystem (HotsPublicKey Seed n q) Msg Rand Proof Digest)
    (randDist : PMF Rand) :
    ZKProofSystem (HotsPublicKey Seed n q × Msg) (HotsSecretKey Seed Transcript n q)
      (Rand × Proof) where
  rel stmt wit := IsValidHotsKeyPair deriveA stmt.1 wit
  prover stmt _ := randDist.map fun r => (r, acornProof acorn stmt.1 stmt.2 r)
  verify stmt pf := acornVerify acorn stmt.1 stmt.2 pf.1 pf.2

/-- Witness-free simulator for Acorn proofs (Theorem 4, `main.tex:399-410`): runs the exact public
Acorn proof computation on freshly sampled randomness without needing any secret key. -/
noncomputable def acornSimulator
    {Seed Msg Rand Proof Digest : Type*} {n q : ℕ}
    (acorn : AcornSystem (HotsPublicKey Seed n q) Msg Rand Proof Digest)
    (randDist : PMF Rand)
    (stmt : HotsPublicKey Seed n q × Msg) : PMF (Rand × Proof) :=
  randDist.map fun r => (r, acornProof acorn stmt.1 stmt.2 r)

private theorem succProbability_pure_true :
    Cslib.Crypto.Game.succProbability (PMF.pure true) = 1 := by
  simp [Cslib.Crypto.Game.succProbability]

private theorem map_const_true {α : Type*} (p : PMF α) (f : α → Bool)
    (hf : ∀ a, f a = true) : p.map f = PMF.pure true := by
  have hfeq : f = Function.const α true := funext hf
  rw [hfeq, PMF.map_const]

/-- Perfect completeness of Acorn Verification as a `ZKProofSystem` (Section 1.1, Definition 4,
`main.tex:57`; Algorithm 4, `main.tex:356-367`). -/
theorem acornZKSystem_complete
    {Seed Transcript Msg Rand Proof Digest : Type*} {n q : ℕ} [DecidableEq Proof]
    (deriveA : Seed → ChipmunkRingPoly n q)
    (acorn : AcornSystem (HotsPublicKey Seed n q) Msg Rand Proof Digest)
    (randDist : PMF Rand) :
    (acornZKSystem (Transcript := Transcript) deriveA acorn randDist).Complete := by
  rw [ZKProofSystem.complete_iff]
  intro stmt wit _
  have hmap :
      ((acornZKSystem (Transcript := Transcript) deriveA acorn randDist).prover stmt wit).map
        ((acornZKSystem (Transcript := Transcript) deriveA acorn randDist).verify stmt) =
      PMF.pure true := by
    simp only [acornZKSystem, PMF.map_comp]
    refine map_const_true randDist _ fun r => ?_
    exact acorn_verify_proof acorn stmt.1 stmt.2 r
  rw [hmap]
  exact succProbability_pure_true

/-! ### Theorem 4: Acorn Zero-Knowledge (`main.tex:399-410`) -/

/-- **Theorem 4 (Acorn Zero-Knowledge, `main.tex:399-410`)**: Acorn proofs are statistically
zero-knowledge with distinguishing advantage `0 ≤ ε` for every `ε : ℝ≥0`, and in particular for
`ε = 2^{-768} = 2^{-96 × 8}`. Because `acornProof` does not depend on any secret key, the
witness-free simulator `acornSimulator` achieves statistical distance `0`. -/
theorem acorn_zero_knowledge_exact
    {Seed Transcript Msg Rand Proof Digest : Type*} {n q : ℕ}
    [DecidableEq Proof] [Fintype Rand] [Fintype Proof]
    (deriveA : Seed → ChipmunkRingPoly n q)
    (acorn : AcornSystem (HotsPublicKey Seed n q) Msg Rand Proof Digest)
    (randDist : PMF Rand) (ε : ℝ≥0) :
    (acornZKSystem (Transcript := Transcript) deriveA acorn randDist).StatisticallyZeroKnowledge
      ε := by
  rw [ZKProofSystem.statisticallyZeroKnowledge_iff]
  refine ⟨acornSimulator acorn randDist, fun stmt _ _ => ?_⟩
  exact (Cslib.Probability.PMF.StatisticallyClose.refl _).mono (bot_le)

/-- Specialized bound matching Equation (7) (`main.tex:399, 407`): statistical distance between
real and simulated Acorn proofs is at most `2^{-768}` (`768 = 96 * 8`). -/
theorem acorn_zero_knowledge_bound_768
    {Seed Transcript Msg Rand Proof Digest : Type*} {n q : ℕ}
    [DecidableEq Proof] [Fintype Rand] [Fintype Proof]
    (deriveA : Seed → ChipmunkRingPoly n q)
    (acorn : AcornSystem (HotsPublicKey Seed n q) Msg Rand Proof Digest)
    (randDist : PMF Rand) :
    (acornZKSystem (Transcript := Transcript) deriveA acorn randDist).StatisticallyZeroKnowledge
      ((2 : ℝ≥0)⁻¹ ^ acornEnterpriseProofBits) :=
  acorn_zero_knowledge_exact deriveA acorn randDist _

/-- Random-oracle point-mass identity (Equation (8), `main.tex:422`): a uniformly sampled 768-bit
Acorn proof in `{0, 1}^{768}` takes every value `x` with probability exactly `2^{-768}`. -/
theorem acorn_rom_uniform_proof_prob (x : Fin acornEnterpriseProofBits → Bool) :
    Cslib.Probability.PMF.uniformOfFintype (Fin acornEnterpriseProofBits → Bool) x =
      (2 : ℝ≥0∞)⁻¹ ^ acornEnterpriseProofBits := by
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

/-! ### Theorem 5 (Acorn-Layer Clause): Perfect Signer Hiding of the Acorn Array -/

/-- Distribution of the Acorn proof array `fun i => (r i, acornProof acorn (ring i) msg (r i))`
produced by lines 208--212 of Algorithm 2 (`main.tex:208-212`). -/
noncomputable def acornLayerDistribution
    {Seed Msg Rand Proof Digest : Type*} {n q k : ℕ}
    (acorn : AcornSystem (HotsPublicKey Seed n q) Msg Rand Proof Digest)
    (randDist : PMF (Fin k → Rand))
    (ring : Fin k → HotsPublicKey Seed n q)
    (_signer : Fin k) (msg : Msg) : PMF (Fin k → Rand × Proof) :=
  randDist.map fun rand i => (rand i, acornProof acorn (ring i) msg (rand i))

/-- **Theorem 5, Acorn-layer clause (`main.tex:412-425`)**: the distribution of the Acorn proof
array produced by Algorithm 2 is identical for any two signers `π₁, π₂ : Fin k` in the ring, so
any distinguisher observing only the Acorn layer has distinguishing advantage `0`. (The overall
ChipmunkRing anonymity clause of Theorem 5 is refuted in `SecurityRefutations.lean`.) -/
theorem acorn_layer_perfect_signer_hiding
    {Seed Msg Rand Proof Digest : Type*} {n q k : ℕ}
    (acorn : AcornSystem (HotsPublicKey Seed n q) Msg Rand Proof Digest)
    (randDist : PMF (Fin k → Rand))
    (ring : Fin k → HotsPublicKey Seed n q)
    (π₁ π₂ : Fin k) (msg : Msg)
    (D : (Fin k → Rand × Proof) → Bool) :
    acornLayerDistribution acorn randDist ring π₁ msg =
      acornLayerDistribution acorn randDist ring π₂ msg ∧
    Cslib.Crypto.Game.advantage
      ((acornLayerDistribution acorn randDist ring π₁ msg).map D)
      ((acornLayerDistribution acorn randDist ring π₂ msg).map D) = 0 := by
  have hEq : acornLayerDistribution acorn randDist ring π₁ msg =
      acornLayerDistribution acorn randDist ring π₂ msg := rfl
  exact ⟨hEq, by rw [hEq]; exact nndist_self _⟩

/-- When the signer index `π` is drawn uniformly from `Fin k` (`0 < k`), any deterministic
predictor `guess` seeing only the Acorn proof array succeeds with probability exactly `1 / k`
(`main.tex:425`). -/
theorem acorn_layer_guessing_prob_eq_inv_card
    {Seed Msg Rand Proof Digest : Type*} {n q k : ℕ} [NeZero k]
    (acorn : AcornSystem (HotsPublicKey Seed n q) Msg Rand Proof Digest)
    (randDist : PMF (Fin k → Rand))
    (ring : Fin k → HotsPublicKey Seed n q) (msg : Msg)
    (guess : (Fin k → Rand × Proof) → Fin k) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin k)).bind fun π =>
        (acornLayerDistribution acorn randDist ring π msg).map fun arr =>
          decide (guess arr = π)) true = (k : ℝ≥0∞)⁻¹ := by
  let arrDist := randDist.map fun rand i => (rand i, acornProof acorn (ring i) msg (rand i))
  have hbind :
      (Cslib.Probability.PMF.uniformOfFintype (Fin k)).bind (fun π =>
        (acornLayerDistribution acorn randDist ring π msg).map fun arr =>
          decide (guess arr = π)) =
      arrDist.bind fun arr =>
        (Cslib.Probability.PMF.uniformOfFintype (Fin k)).map fun π => decide (guess arr = π) := by
    simp only [acornLayerDistribution, ← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    rfl
  rw [hbind, PMF.bind_apply]
  have hinner : ∀ arr : Fin k → Rand × Proof,
      ((Cslib.Probability.PMF.uniformOfFintype (Fin k)).map fun π => decide (guess arr = π)) true =
        (k : ℝ≥0∞)⁻¹ := by
    intro arr
    rw [PMF.map_apply]
    rw [tsum_eq_single (guess arr)]
    · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    · intro π hne
      have hfalse : decide (guess arr = π) = false := decide_eq_false (Ne.symm hne)
      simp [hfalse]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right, arrDist.tsum_coe, one_mul]

/-! ### Equation (6) (`main.tex:389`): Arithmetic Refutation and Sharp Repair -/

private theorem two_inv_pow_750_eq :
    (2 : ℚ)⁻¹ ^ acornClaimedCollisionBits =
      (2 : ℚ) ^ 18 * (2 : ℚ)⁻¹ ^ acornEnterpriseProofBits := by
  have hmul : (2 : ℚ) ^ 18 * (2 : ℚ)⁻¹ ^ 18 = 1 := by
    rw [← mul_pow]
    norm_num
  calc (2 : ℚ)⁻¹ ^ acornClaimedCollisionBits
      = 1 * (2 : ℚ)⁻¹ ^ acornClaimedCollisionBits := (one_mul _).symm
    _ = ((2 : ℚ) ^ 18 * (2 : ℚ)⁻¹ ^ 18) * (2 : ℚ)⁻¹ ^ acornClaimedCollisionBits := by rw [hmul]
    _ = (2 : ℚ) ^ 18 * ((2 : ℚ)⁻¹ ^ 18 * (2 : ℚ)⁻¹ ^ acornClaimedCollisionBits) := by rw [mul_assoc]
    _ = (2 : ℚ) ^ 18 * (2 : ℚ)⁻¹ ^ acornEnterpriseProofBits := by
        rw [← pow_add]
        congr 1
        rw [acornClaimedCollisionBits_eq, acornEnterpriseProofBits_eq]

private theorem two_inv_pow_749_eq :
    (2 : ℚ)⁻¹ ^ acornSharpCollisionBits =
      (2 : ℚ) ^ 19 * (2 : ℚ)⁻¹ ^ acornEnterpriseProofBits := by
  have hmul : (2 : ℚ) ^ 19 * (2 : ℚ)⁻¹ ^ 19 = 1 := by
    rw [← mul_pow]
    norm_num
  calc (2 : ℚ)⁻¹ ^ acornSharpCollisionBits
      = 1 * (2 : ℚ)⁻¹ ^ acornSharpCollisionBits := (one_mul _).symm
    _ = ((2 : ℚ) ^ 19 * (2 : ℚ)⁻¹ ^ 19) * (2 : ℚ)⁻¹ ^ acornSharpCollisionBits := by rw [hmul]
    _ = (2 : ℚ) ^ 19 * ((2 : ℚ)⁻¹ ^ 19 * (2 : ℚ)⁻¹ ^ acornSharpCollisionBits) := by rw [mul_assoc]
    _ = (2 : ℚ) ^ 19 * (2 : ℚ)⁻¹ ^ acornEnterpriseProofBits := by
        rw [← pow_add]
        congr 1
        rw [acornSharpCollisionBits_eq, acornEnterpriseProofBits_eq]

/-- **Refutation of Equation (6) (`main.tex:389`)**: since `C(1000, 2) = 499,500 > 262,144 = 2^18`,
the claimed strict inequality `C(1000, 2) · 2^{-768} < 2^{-750}` is false; in fact the reverse
strict inequality holds. -/
theorem acorn_collision_bound_gt_750 :
    (2 : ℚ)⁻¹ ^ acornClaimedCollisionBits <
      (Nat.choose acornDefaultIterations 2 : ℚ) * (2 : ℚ)⁻¹ ^ acornEnterpriseProofBits := by
  rw [two_inv_pow_750_eq]
  have hpos : (0 : ℚ) < (2 : ℚ)⁻¹ ^ acornEnterpriseProofBits := by positivity
  have hchoose : Nat.choose acornDefaultIterations 2 = 499500 := by
    rw [acornDefaultIterations_eq, Nat.choose_two_right]
  have hlt : (2 : ℚ) ^ 18 < (Nat.choose acornDefaultIterations 2 : ℚ) := by
    rw [hchoose]
    norm_num
  exact mul_lt_mul_of_pos_right hlt hpos

/-- Direct negation of Equation (6) (`main.tex:389`). -/
theorem not_acorn_collision_bound_750 :
    ¬ ((Nat.choose acornDefaultIterations 2 : ℚ) * (2 : ℚ)⁻¹ ^ acornEnterpriseProofBits <
      (2 : ℚ)⁻¹ ^ acornClaimedCollisionBits) :=
  not_lt_of_gt acorn_collision_bound_gt_750

/-- **Sharp repair of Equation (6) (`main.tex:389`)**: since `C(1000, 2) = 499,500 < 524,288 =
2^19`, the tight power-of-two upper bound is `2^{-749}`. -/
theorem acorn_collision_bound_749 :
    (Nat.choose acornDefaultIterations 2 : ℚ) * (2 : ℚ)⁻¹ ^ acornEnterpriseProofBits <
      (2 : ℚ)⁻¹ ^ acornSharpCollisionBits := by
  rw [two_inv_pow_749_eq]
  have hpos : (0 : ℚ) < (2 : ℚ)⁻¹ ^ acornEnterpriseProofBits := by positivity
  have hchoose : Nat.choose acornDefaultIterations 2 = 499500 := by
    rw [acornDefaultIterations_eq, Nat.choose_two_right]
  have hlt : (Nat.choose acornDefaultIterations 2 : ℚ) < (2 : ℚ) ^ 19 := by
    rw [hchoose]
    norm_num
  exact mul_lt_mul_of_pos_right hlt hpos

/-! ### Refutation of Theorem 3 (Acorn Soundness, `main.tex:379-398`) -/

/-- Deterministic witness-free cheating prover for Acorn Verification: given only the public
statement `(pk, msg)` and any fixed randomness value `r₀`, outputs `(r₀, acornProof acorn pk msg
r₀)` without knowing any secret key. -/
noncomputable def acornForge
    {Seed Msg Rand Proof Digest : Type*} {n q : ℕ}
    (acorn : AcornSystem (HotsPublicKey Seed n q) Msg Rand Proof Digest)
    (r₀ : Rand) (stmt : HotsPublicKey Seed n q × Msg) : PMF (Rand × Proof) :=
  PMF.pure (r₀, acornProof acorn stmt.1 stmt.2 r₀)

/-- `acornForge` is accepted by Algorithm 4 (`acornVerify`) with probability `1` for every
statement `(pk, msg)`, regardless of whether `pk` possesses any valid secret key. -/
theorem acorn_forge_accepts
    {Seed Transcript Msg Rand Proof Digest : Type*} {n q : ℕ} [DecidableEq Proof]
    (deriveA : Seed → ChipmunkRingPoly n q)
    (acorn : AcornSystem (HotsPublicKey Seed n q) Msg Rand Proof Digest)
    (randDist : PMF Rand) (r₀ : Rand) (stmt : HotsPublicKey Seed n q × Msg) :
    Cslib.Crypto.Game.succProbability
      ((acornForge acorn r₀ stmt).map
        ((acornZKSystem (Transcript := Transcript) deriveA acorn randDist).verify stmt)) = 1 := by
  have hmap :
      (acornForge acorn r₀ stmt).map
        ((acornZKSystem (Transcript := Transcript) deriveA acorn randDist).verify stmt) =
      PMF.pure true := by
    simp only [acornForge, acornZKSystem, PMF.pure_map, acorn_verify_proof]
  rw [hmap]
  exact succProbability_pure_true

/-- **Refutation of Theorem 3 (finite soundness bound, `main.tex:379-398`)**: for ANY Acorn
configuration `acorn` (regardless of Ring-LWE hardness or collision resistance of `acorn.hash`),
whenever there exists an invalid public key `pk` admitting no valid HOTS secret key (`pk ∉ L_R`),
Acorn Verification fails `SoundWith ε` for every bound `ε < 1` (in particular for the paper's
claimed bound `2^{-149} + 2^{-750}`, `main.tex:397`). -/
theorem not_acorn_soundWith
    {Seed Transcript Msg Rand Proof Digest : Type*} {n q : ℕ} [DecidableEq Proof]
    (deriveA : Seed → ChipmunkRingPoly n q)
    (acorn : AcornSystem (HotsPublicKey Seed n q) Msg Rand Proof Digest)
    (randDist : PMF Rand) (r₀ : Rand)
    (pk : HotsPublicKey Seed n q)
    (hNoKey : ¬ ∃ sk : HotsSecretKey Seed Transcript n q, IsValidHotsKeyPair deriveA pk sk)
    (msg : Msg) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ (acornZKSystem (Transcript := Transcript) deriveA acorn randDist).SoundWith ε := by
  rw [ZKProofSystem.soundWith_iff]
  intro hSound
  have hle := hSound (pk, msg) hNoKey (acornForge acorn r₀)
  rw [acorn_forge_accepts deriveA acorn randDist r₀ (pk, msg)] at hle
  exact not_le_of_gt hε hle

/-- Constant function `1 : ℕ → ℝ≥0` is not negligible (`Cslib.Crypto.Negligible`). -/
theorem not_negligible_const_one : ¬ Cslib.Crypto.Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
  rw [Cslib.Crypto.negligible_iff]
  intro h
  obtain ⟨m, hm⟩ := h 0 1 zero_lt_one
  have h1 := hm m le_rfl
  simp at h1

/-- **Refutation of Theorem 3 (asymptotic soundness, `main.tex:379, 58`)**: across any family
of Acorn Verification systems indexed by security parameter `λ` with non-language public keys
`invalidPk lam`, the witness-free prover `acornForge` succeeds with constant probability `1`,
which is not `Cslib.Crypto.Negligible`. -/
theorem not_acorn_asymptotic_sound
    {Seed Transcript Msg Rand Proof Digest : ℕ → Type*} {n q : ℕ → ℕ}
    [∀ lam, DecidableEq (Proof lam)]
    (deriveA : ∀ lam, Seed lam → ChipmunkRingPoly (n lam) (q lam))
    (acorn : ∀ lam, AcornSystem (HotsPublicKey (Seed lam) (n lam) (q lam))
      (Msg lam) (Rand lam) (Proof lam) (Digest lam))
    (randDist : ∀ lam, PMF (Rand lam))
    (r₀ : ∀ lam, Rand lam)
    (invalidPk : ∀ lam, HotsPublicKey (Seed lam) (n lam) (q lam))
    (msg : ∀ lam, Msg lam)
    (hNoKey : ∀ lam, ¬ ∃ sk : HotsSecretKey (Seed lam) (Transcript lam) (n lam) (q lam),
      IsValidHotsKeyPair (deriveA lam) (invalidPk lam) sk) :
    ¬ AsymptoticSound
      (fun lam => acornZKSystem (Transcript := Transcript lam)
        (deriveA lam) (acorn lam) (randDist lam))
      (fun lam => acornForge (acorn lam) (r₀ lam))
      (fun lam => (invalidPk lam, msg lam)) := by
  rw [asymptoticSound_iff]
  intro hSound
  have hneg := hSound hNoKey
  have heq :
      (fun lam => Cslib.Crypto.Game.succProbability
        ((acornForge (acorn lam) (r₀ lam) (invalidPk lam, msg lam)).map
          ((acornZKSystem (Transcript := Transcript lam)
            (deriveA lam) (acorn lam) (randDist lam)).verify (invalidPk lam, msg lam)))) =
      (fun _ => (1 : ℝ≥0)) := by
    funext lam
    exact acorn_forge_accepts (deriveA lam) (acorn lam) (randDist lam) (r₀ lam) _
  rw [heq] at hneg
  exact not_negligible_const_one hneg

/-- Any sum `2^{-a} + 2^{-b}` with `1 ≤ a` and `2 ≤ b` (in particular, the paper's claimed Acorn
soundness advantage bound `2^{-149} + 2^{-750}`, `main.tex:397`) is strictly less than `1`. -/
theorem paper_acorn_soundness_bound_lt_one {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    ((2 : ℝ≥0)⁻¹ ^ a + (2 : ℝ≥0)⁻¹ ^ b : ℝ≥0) < 1 := by
  have ha' : ((2 : ℝ≥0)⁻¹ ^ a : ℝ≥0) ≤ (2 : ℝ≥0)⁻¹ := by
    calc (2 : ℝ≥0)⁻¹ ^ a ≤ (2 : ℝ≥0)⁻¹ ^ 1 := pow_le_pow_of_le_one zero_le (by norm_num) ha
      _ = (2 : ℝ≥0)⁻¹ := pow_one _
  have hb' : ((2 : ℝ≥0)⁻¹ ^ b : ℝ≥0) ≤ (2 : ℝ≥0)⁻¹ ^ 2 :=
    pow_le_pow_of_le_one zero_le (by norm_num) hb
  have hsum : ((2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ ^ 2 : ℝ≥0) < 1 := by norm_num
  exact lt_of_le_of_lt (add_le_add ha' hb') hsum

/-- **Unconditional non-degenerate witness for the refutation of Theorem 3** on the exact Chipmunk
parameters (`n = 512`, `q = 3,168,257`, `iter = 1000`): exhibits a nonzero non-unit `A : ChipmunkRq`
and an invalid public key `pk = (0, 1, 1)` admitting **no** valid HOTS secret key, yet refuted
against the paper's exact claimed soundness bound `2^{-149} + 2^{-750}`. -/
theorem acorn_soundness_refutation_concrete
    {Msg Rand Proof Digest : Type*} [DecidableEq Proof]
    (msg : Msg) (r₀ : Rand)
    (acorn : AcornSystem (HotsPublicKey Unit chipmunkN chipmunkQ) Msg Rand Proof Digest)
    (randDist : PMF Rand) :
    ∃ (deriveA : Unit → ChipmunkRq) (pk : HotsPublicKey Unit chipmunkN chipmunkQ),
      deriveA () ≠ 0 ∧
      (¬ ∃ sk : HotsSecretKey Unit Unit chipmunkN chipmunkQ,
        IsValidHotsKeyPair deriveA pk sk) ∧
      ¬ (acornZKSystem (Transcript := Unit) deriveA acorn randDist).SoundWith
        ((2 : ℝ≥0)⁻¹ ^ acornClaimedLweBits + (2 : ℝ≥0)⁻¹ ^ acornClaimedCollisionBits) := by
  obtain ⟨A, hAne, hNoInv⟩ := exists_nonzero_nonunit_chipmunkRq
  let deriveA : Unit → ChipmunkRq := fun _ => A
  let pk : HotsPublicKey Unit chipmunkN chipmunkQ := ⟨(), 1, 1⟩
  have hNoKey : ¬ ∃ sk : HotsSecretKey Unit Unit chipmunkN chipmunkQ,
      IsValidHotsKeyPair deriveA pk sk := by
    rintro ⟨sk, hValid⟩
    exact hNoInv sk.s0 hValid.v0_eq.symm
  refine ⟨deriveA, pk, hAne, hNoKey, ?_⟩
  exact not_acorn_soundWith deriveA acorn randDist r₀ pk hNoKey msg
    (paper_acorn_soundness_bound_lt_one (a := acornClaimedLweBits) (b := acornClaimedCollisionBits)
      (by rw [acornClaimedLweBits_eq]; decide)
      (by rw [acornClaimedCollisionBits_eq]; decide))

end Papers.arxiv_2510_09617
