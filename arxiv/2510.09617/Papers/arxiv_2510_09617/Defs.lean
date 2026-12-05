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

public import Cslib.Crypto.Negligible
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum

/-!
# ChipmunkRing: Core Definitions, Parameters, and Scheme Specification

This module formalizes the foundational definitions, concrete lattice parameters, and algorithms
of Dmitrii A. Gerasimov's *ChipmunkRing: A Practical Post-Quantum Ring Signature Scheme for
Blockchain Applications* (`arXiv:2510.09617`, `main.tex` Sections 1.1, 3, 4.2--4.3, and 6.1).

The negacyclic polynomial ring `R_q = ℤ_q[X] / (X^n + 1)` is modeled directly via
`Cslib.Negacyclic (ZMod q) n`, Ring-LWE samples reuse `Cslib.Crypto.ModuleLWE` at module rank
`d = 1`, statistical closeness reuses `Cslib.Probability.PMF.StatisticallyClose`, and security
games and negligible functions reuse `Cslib.Crypto.Game` and `Cslib.Crypto.Negligible`.

## Main definitions

- `chipmunkN`, `chipmunkQ`, `chipmunkSigma`: concrete Chipmunk HOTS parameters (`n = 512`,
  `q = 3,168,257`, `σ = 2 / √(2π)`, Section 3.1.1, Definition 2, `main.tex:138-145`).
- `ChipmunkRingPoly`, `ChipmunkRq`: the negacyclic ring `ℤ_q[X] / (X^n + 1)`.
- `ringLWESample`, `ringLWEAdvantage`: Ring-LWE specialized from `Cslib.Crypto.ModuleLWE`
  (Section 3.1.1, Definition 1, `main.tex:132-136`).
- `HotsPublicKey`, `HotsSecretKey`, `IsValidHotsKeyPair`, `hotsKeyGen`, `hotsSign`, `hotsVerify`:
  Chipmunk HOTS keys, signing (`σ = s₀ · H(M) + s₁`, Eq. (4)), and verification
  (Sections 3.1.1--3.2, `main.tex:138-199`).
- `AcornSystem`, `acornProof`, `acornVerify`, `linkabilityTag`: iterative hash-based Acorn
  commitments, Algorithm 4 verification, and SHA3-256 linkability tags
  (Section 4.2--4.3, Eq. (5), `main.tex:275-367`).
- `ChipmunkRingSystem`, `ChipmunkRingSignature`, `chipmunkRingSign`, `chipmunkRingVerify`:
  Algorithms 2 and 3 for single-signer ChipmunkRing signatures (`main.tex:202-247`).
- `RingSignatureScheme`, `ZKProofSystem`, `anonymitySet`, `HasStrongAnonymity`: formal security
  notions from Sections 1.1 and 6.1 (`main.tex:44-63, 634-640`).

## Main results

- `prime_chipmunkQ`: `3,168,257` is prime (proved via Lucas's primality test with witness `3`).
- `chipmunkQ_mod_two_mul_n`: `chipmunkQ ≡ 1 [MOD 2 * chipmunkN]`, enabling the NTT splitting
  of `X^512 + 1` over `ZMod chipmunkQ`.
- `chipmunkQ_bounds`: `2 ^ 21 < chipmunkQ < 2 ^ 22` (bit-length `22`, Section 7.2).
-/

public section

namespace Papers.arxiv_2510_09617

open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Section 3.1.1: Concrete Chipmunk Parameters and Negacyclic Ring -/

/-- Ring dimension `n = 512` in Chipmunk HOTS (Section 3.1.1, Definition 2, `main.tex:142`). -/
def chipmunkN : ℕ := 512

/-- Numerical value of `chipmunkN`. -/
theorem chipmunkN_eq : chipmunkN = 512 := by rfl

/-- `chipmunkN` is positive (`0 < 512`). -/
theorem chipmunkN_pos : 0 < chipmunkN := by rw [chipmunkN_eq]; decide

/-- `chipmunkN` is nonzero. -/
theorem chipmunkN_ne_zero : chipmunkN ≠ 0 := by rw [chipmunkN_eq]; decide

/-- `1 < chipmunkN`. -/
theorem one_lt_chipmunkN : 1 < chipmunkN := by rw [chipmunkN_eq]; decide

/-- `4 < chipmunkN`. -/
theorem four_lt_chipmunkN : 4 < chipmunkN := by rw [chipmunkN_eq]; decide

/-- Prime modulus `q = 3,168,257` in Chipmunk HOTS
(Section 3.1.1, Definition 2, `main.tex:143`). -/
abbrev chipmunkQ : ℕ := 3168257

/-- Numerical value of `chipmunkQ`. -/
theorem chipmunkQ_eq : chipmunkQ = 3168257 := rfl

/-- Discrete Gaussian parameter `σ = 2 / √(2π)` in Chipmunk HOTS
(Section 3.1.1, Definition 2, `main.tex:144`). -/
noncomputable def chipmunkSigma : ℝ := 2 / Real.sqrt (2 * Real.pi)

/-- Default single-signer Acorn proof size in bytes (`64`, Table 4, `main.tex:890`). -/
def acornSingleProofBytes : ℕ := 64

/-- Enterprise / multi-signer Acorn proof size in bytes (`96`, `main.tex:297, 891`). -/
def acornEnterpriseProofBytes : ℕ := 96

/-- Bit length of a 96-byte Acorn proof (`96 * 8 = 768`, Theorem 4, `main.tex:391, 399`). -/
def acornEnterpriseProofBits : ℕ := 768

/-- Numerical value of `acornEnterpriseProofBits`. -/
theorem acornEnterpriseProofBits_eq : acornEnterpriseProofBits = 768 := by rfl

/-- Claimed Ring-LWE security exponent `149` in Theorem 3 (`main.tex:395, 397`). -/
def acornClaimedLweBits : ℕ := 149

/-- Numerical value of `acornClaimedLweBits`. -/
theorem acornClaimedLweBits_eq : acornClaimedLweBits = 149 := by rfl

/-- Claimed collision-bound exponent `750` in Equation (6) (`main.tex:389, 397`). -/
def acornClaimedCollisionBits : ℕ := 750

/-- Numerical value of `acornClaimedCollisionBits`. -/
theorem acornClaimedCollisionBits_eq : acornClaimedCollisionBits = 750 := by rfl

/-- Sharp power-of-two collision-bound exponent `749` repairing Equation (6) (`main.tex:389`). -/
def acornSharpCollisionBits : ℕ := 749

/-- Numerical value of `acornSharpCollisionBits`. -/
theorem acornSharpCollisionBits_eq : acornSharpCollisionBits = 749 := by rfl

/-- Standard Acorn hash iteration count (`1000`, `main.tex:287, 387`). -/
def acornDefaultIterations : ℕ := 1000

/-- Numerical value of `acornDefaultIterations`. -/
theorem acornDefaultIterations_eq : acornDefaultIterations = 1000 := by rfl

/-- Single-signer default Acorn hash iteration count (`100`, Table 4, `main.tex:890`). -/
def acornSingleIterations : ℕ := 100

/-- The negacyclic polynomial ring `R_q = ℤ_q[X] / (X^n + 1)` represented via
`Cslib.Negacyclic (ZMod q) n` (Section 3.1.1, Definitions 1--2, `main.tex:132-140`). -/
abbrev ChipmunkRingPoly (n q : ℕ) := Cslib.Negacyclic (ZMod q) n

/-- The concrete Chipmunk polynomial ring `ℤ_{3168257}[X] / (X^{512} + 1)`. -/
abbrev ChipmunkRq := ChipmunkRingPoly chipmunkN chipmunkQ

private theorem chipmunkQ_pred_factor : chipmunkQ - 1 = 2 ^ 11 * 7 * 13 * 17 := by
  norm_num [chipmunkQ]

private theorem zmod3_pow_1024 : (3 : ZMod chipmunkQ) ^ 1024 = 2914120 := by
  have h1 : (3 : ZMod chipmunkQ) ^ 16 = 1859380 := by decide
  have h2 : (3 : ZMod chipmunkQ) ^ 32 = 66547 := by
    calc (3 : ZMod chipmunkQ) ^ 32 = ((3 : ZMod chipmunkQ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ = 1859380 ^ 2 := by rw [h1]
      _ = 66547 := by decide
  have h3 : (3 : ZMod chipmunkQ) ^ 64 = 2448180 := by
    calc (3 : ZMod chipmunkQ) ^ 64 = ((3 : ZMod chipmunkQ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ = 66547 ^ 2 := by rw [h2]
      _ = 2448180 := by decide
  have h4 : (3 : ZMod chipmunkQ) ^ 128 = 281823 := by
    calc (3 : ZMod chipmunkQ) ^ 128 = ((3 : ZMod chipmunkQ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ = 2448180 ^ 2 := by rw [h3]
      _ = 281823 := by decide
  have h5 : (3 : ZMod chipmunkQ) ^ 256 = 2336853 := by
    calc (3 : ZMod chipmunkQ) ^ 256 = ((3 : ZMod chipmunkQ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ = 281823 ^ 2 := by rw [h4]
      _ = 2336853 := by decide
  have h6 : (3 : ZMod chipmunkQ) ^ 512 = 1308498 := by
    calc (3 : ZMod chipmunkQ) ^ 512 = ((3 : ZMod chipmunkQ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ = 2336853 ^ 2 := by rw [h5]
      _ = 1308498 := by decide
  calc (3 : ZMod chipmunkQ) ^ 1024 = ((3 : ZMod chipmunkQ) ^ 512) ^ 2 := by rw [← pow_mul]
    _ = 1308498 ^ 2 := by rw [h6]
    _ = 2914120 := by decide

private theorem zmod3_pow_2048 : (3 : ZMod chipmunkQ) ^ 2048 = 695824 := by
  calc (3 : ZMod chipmunkQ) ^ 2048 = ((3 : ZMod chipmunkQ) ^ 1024) ^ 2 := by rw [← pow_mul]
    _ = 2914120 ^ 2 := by rw [zmod3_pow_1024]
    _ = 695824 := by decide

/-- The Chipmunk modulus `q = 3,168,257` is prime (proved via Lucas's primality test using
primitive root `3` and the factorization `q - 1 = 2^11 · 7 · 13 · 17`). -/
theorem prime_chipmunkQ : Nat.Prime chipmunkQ := by
  refine lucas_primality chipmunkQ (3 : ZMod chipmunkQ) ?_ ?_
  · have hpow : (3 : ZMod chipmunkQ) ^ (chipmunkQ - 1) =
        (((((3 : ZMod chipmunkQ) ^ 2048) ^ 7) ^ 13) ^ 17) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      norm_num [chipmunkQ]
    rw [hpow, zmod3_pow_2048]
    have h7 : (695824 : ZMod chipmunkQ) ^ 7 = 1545144 := by decide
    rw [h7]
    have h13 : (1545144 : ZMod chipmunkQ) ^ 13 = 1797616 := by decide
    rw [h13]
    decide
  · intro p hp hdiv
    have hdiv' : p ∣ 2 ^ 11 * 7 * 13 * 17 := by
      rwa [← chipmunkQ_pred_factor]
    have hp_cases : p = 2 ∨ p = 7 ∨ p = 13 ∨ p = 17 := by
      rcases hp.dvd_mul.mp hdiv' with h123 | h17
      · rcases hp.dvd_mul.mp h123 with h12 | h13
        · rcases hp.dvd_mul.mp h12 with h2pow | h7
          · left
            exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2pow)
          · right; left
            exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
        · right; right; left
          exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h13
      · right; right; right
        exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h17
    rcases hp_cases with rfl | rfl | rfl | rfl
    · have hpow : (3 : ZMod chipmunkQ) ^ ((chipmunkQ - 1) / 2) =
          (((((3 : ZMod chipmunkQ) ^ 1024) ^ 7) ^ 13) ^ 17) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        norm_num [chipmunkQ]
      rw [hpow, zmod3_pow_1024]
      have h7 : (2914120 : ZMod chipmunkQ) ^ 7 = 3114607 := by decide
      rw [h7]
      have h13 : (3114607 : ZMod chipmunkQ) ^ 13 = 2656369 := by decide
      rw [h13]
      decide
    · have hpow : (3 : ZMod chipmunkQ) ^ ((chipmunkQ - 1) / 7) =
          ((((3 : ZMod chipmunkQ) ^ 2048) ^ 13) ^ 17) := by
        rw [← pow_mul, ← pow_mul]
        norm_num [chipmunkQ]
      rw [hpow, zmod3_pow_2048]
      have h13 : (695824 : ZMod chipmunkQ) ^ 13 = 2416022 := by decide
      rw [h13]
      decide
    · have hpow : (3 : ZMod chipmunkQ) ^ ((chipmunkQ - 1) / 13) =
          ((((3 : ZMod chipmunkQ) ^ 2048) ^ 7) ^ 17) := by
        rw [← pow_mul, ← pow_mul]
        norm_num [chipmunkQ]
      rw [hpow, zmod3_pow_2048]
      have h7 : (695824 : ZMod chipmunkQ) ^ 7 = 1545144 := by decide
      rw [h7]
      decide
    · have hpow : (3 : ZMod chipmunkQ) ^ ((chipmunkQ - 1) / 17) =
          ((((3 : ZMod chipmunkQ) ^ 2048) ^ 7) ^ 13) := by
        rw [← pow_mul, ← pow_mul]
        norm_num [chipmunkQ]
      rw [hpow, zmod3_pow_2048]
      have h7 : (695824 : ZMod chipmunkQ) ^ 7 = 1545144 := by decide
      rw [h7]
      decide

/-- `chipmunkQ` is nonzero. -/
theorem chipmunkQ_ne_zero : chipmunkQ ≠ 0 := prime_chipmunkQ.ne_zero

/-- `chipmunkQ ≡ 1 (mod 2 * chipmunkN)`, so `X^512 + 1` splits into linear factors over
`ZMod chipmunkQ`. -/
theorem chipmunkQ_mod_two_mul_n : chipmunkQ % (2 * chipmunkN) = 1 := by
  norm_num [chipmunkQ, chipmunkN]

/-- `chipmunkQ` has exact bit-length `22`: `2^21 < 3,168,257 < 2^22` (Section 7.2,
`main.tex:721`). -/
theorem chipmunkQ_bounds : 2 ^ 21 < chipmunkQ ∧ chipmunkQ < 2 ^ 22 := by
  norm_num [chipmunkQ]

/-- Primitive `1024`-th root of unity `ζ = 1,271,614` in `ZMod chipmunkQ` satisfying
`ζ ^ 512 = -1`. -/
@[expose] def chipmunkZeta : ZMod chipmunkQ := 1271614

/-- Verification that `chipmunkZeta ^ 512 = -1` in `ZMod chipmunkQ`. -/
theorem chipmunkZeta_pow_n : chipmunkZeta ^ chipmunkN = -1 := by
  change (1271614 : ZMod chipmunkQ) ^ 512 = -1
  have h1 : (1271614 : ZMod chipmunkQ) ^ 2 = 2998621 := by decide
  have h2 : (1271614 : ZMod chipmunkQ) ^ 4 = 2262422 := by
    calc (1271614 : ZMod chipmunkQ) ^ 4 = ((1271614 : ZMod chipmunkQ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ = 2998621 ^ 2 := by rw [h1]
      _ = 2262422 := by decide
  have h3 : (1271614 : ZMod chipmunkQ) ^ 8 = 2839823 := by
    calc (1271614 : ZMod chipmunkQ) ^ 8 = ((1271614 : ZMod chipmunkQ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ = 2262422 ^ 2 := by rw [h2]
      _ = 2839823 := by decide
  have h4 : (1271614 : ZMod chipmunkQ) ^ 16 = 2414534 := by
    calc (1271614 : ZMod chipmunkQ) ^ 16 = ((1271614 : ZMod chipmunkQ) ^ 8) ^ 2 := by
          rw [← pow_mul]
      _ = 2839823 ^ 2 := by rw [h3]
      _ = 2414534 := by decide
  have h5 : (1271614 : ZMod chipmunkQ) ^ 32 = 1366316 := by
    calc (1271614 : ZMod chipmunkQ) ^ 32 = ((1271614 : ZMod chipmunkQ) ^ 16) ^ 2 := by
          rw [← pow_mul]
      _ = 2414534 ^ 2 := by rw [h4]
      _ = 1366316 := by decide
  have h6 : (1271614 : ZMod chipmunkQ) ^ 64 = 12774 := by
    calc (1271614 : ZMod chipmunkQ) ^ 64 = ((1271614 : ZMod chipmunkQ) ^ 32) ^ 2 := by
          rw [← pow_mul]
      _ = 1366316 ^ 2 := by rw [h5]
      _ = 12774 := by decide
  have h7 : (1271614 : ZMod chipmunkQ) ^ 128 = 1593969 := by
    calc (1271614 : ZMod chipmunkQ) ^ 128 = ((1271614 : ZMod chipmunkQ) ^ 64) ^ 2 := by
          rw [← pow_mul]
      _ = 12774 ^ 2 := by rw [h6]
      _ = 1593969 := by decide
  have h8 : (1271614 : ZMod chipmunkQ) ^ 256 = 995666 := by
    calc (1271614 : ZMod chipmunkQ) ^ 256 = ((1271614 : ZMod chipmunkQ) ^ 128) ^ 2 := by
          rw [← pow_mul]
      _ = 1593969 ^ 2 := by rw [h7]
      _ = 995666 := by decide
  calc (1271614 : ZMod chipmunkQ) ^ 512 = ((1271614 : ZMod chipmunkQ) ^ 256) ^ 2 := by
        rw [← pow_mul]
    _ = 995666 ^ 2 := by rw [h8]
    _ = -1 := by decide

/-! ### Section 3.1.1 Definition 1: Ring-LWE Problem via `Cslib.Crypto.ModuleLWE` -/

/-- Ring-LWE sample computation `b_i = a_i · s + e_i` in `R_q = ℤ_q[X] / (X^n + 1)`, specialized
from `Cslib.Crypto.ModuleLWE.sample` at module rank `d = 1`
(Section 3.1.1, Definition 1, `main.tex:132-136`). -/
@[expose] def ringLWESample {m n q : ℕ} (a : Fin m → Fin n → ZMod q)
    (s : Fin n → ZMod q) (e : Fin m → Fin n → ZMod q) : Fin m → Fin n → ZMod q :=
  Cslib.Crypto.ModuleLWE.sample
    (Matrix.of fun (i : Fin m) (_ : Fin 1) => a i) (fun _ => s) e

/-- Equation characterizing `ringLWESample` as rank-`1` `Cslib.Crypto.ModuleLWE.sample`. -/
theorem ringLWESample_eq {m n q : ℕ} (a : Fin m → Fin n → ZMod q)
    (s : Fin n → ZMod q) (e : Fin m → Fin n → ZMod q) :
    ringLWESample a s e =
      Cslib.Crypto.ModuleLWE.sample
        (Matrix.of fun (i : Fin m) (_ : Fin 1) => a i) (fun _ => s) e :=
  rfl

/-- Ring-LWE distinguishing advantage specialized from `Cslib.Crypto.ModuleLWE.advantage` at
module rank `d = 1` (Section 3.1.1, Definition 1, `main.tex:132-136`). -/
noncomputable def ringLWEAdvantage {m n q : ℕ} [NeZero q]
    (secretLaw : PMF (Fin n → ZMod q))
    (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (distinguisher :
      (Fin m → Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → Cslib.ProbComp Bool) :
    ℝ≥0 :=
  Cslib.Crypto.ModuleLWE.advantage
    (secretLaw.map fun s (_ : Fin 1) => s)
    errorLaw
    (fun A b => distinguisher (fun i => A i 0) b)

/-! ### Sections 3.1.1--3.2: Chipmunk HOTS Specification -/

/-- Public key `pk = (ρ_seed, v₀, v₁)` for Chipmunk HOTS
(Section 3.1.2, `main.tex:162`, Algorithm 1, `main.tex:195`). -/
@[ext]
structure HotsPublicKey (Seed : Type*) (n q : ℕ) where
  /-- Public seed `ρ_seed` from which the ring element/matrix `A` is derived. -/
  rhoSeed : Seed
  /-- First public commitment `v₀ = A · s₀`. -/
  v0 : ChipmunkRingPoly n q
  /-- Second public commitment `v₁ = A · s₁`. -/
  v1 : ChipmunkRingPoly n q

/-- Private key `sk = (s_seed, tr, pk, s₀, s₁)` for Chipmunk HOTS, recording the seed, public-key
transcript hash `tr`, public key `pk`, and secret polynomials `s₀, s₁ ∈ R_q`
(Section 3.1.2, `main.tex:163`, Algorithm 1, `main.tex:193-196`). -/
@[ext]
structure HotsSecretKey (Seed Transcript : Type*) (n q : ℕ) where
  /-- Master secret seed `s`. -/
  seed : Seed
  /-- Public-key transcript hash `tr = SHA3-384(pk)`. -/
  transcript : Transcript
  /-- Associated public key `pk`. -/
  pk : HotsPublicKey Seed n q
  /-- Secret polynomial `s₀ ∈ R_q`. -/
  s0 : ChipmunkRingPoly n q
  /-- Secret polynomial `s₁ ∈ R_q`. -/
  s1 : ChipmunkRingPoly n q

/-- Consistency predicate for a Chipmunk HOTS key pair under matrix derivation `deriveA`:
`sk.pk = pk`, `pk.v0 = deriveA pk.rhoSeed * sk.s0`, and `pk.v1 = deriveA pk.rhoSeed * sk.s1`
(Section 3.1.2, `main.tex:162`, Algorithm 1, `main.tex:194-195`). -/
def IsValidHotsKeyPair {Seed Transcript : Type*} {n q : ℕ}
    (deriveA : Seed → ChipmunkRingPoly n q)
    (pk : HotsPublicKey Seed n q) (sk : HotsSecretKey Seed Transcript n q) : Prop :=
  sk.pk = pk ∧
    pk.v0 = deriveA pk.rhoSeed * sk.s0 ∧
    pk.v1 = deriveA pk.rhoSeed * sk.s1

/-- Characterization of `IsValidHotsKeyPair` in terms of key-pair equations. -/
theorem isValidHotsKeyPair_iff {Seed Transcript : Type*} {n q : ℕ}
    (deriveA : Seed → ChipmunkRingPoly n q)
    (pk : HotsPublicKey Seed n q) (sk : HotsSecretKey Seed Transcript n q) :
    IsValidHotsKeyPair deriveA pk sk ↔
      sk.pk = pk ∧ pk.v0 = deriveA pk.rhoSeed * sk.s0 ∧ pk.v1 = deriveA pk.rhoSeed * sk.s1 :=
  Iff.rfl

/-- Constructor for `IsValidHotsKeyPair`. -/
theorem IsValidHotsKeyPair.mk {Seed Transcript : Type*} {n q : ℕ}
    {deriveA : Seed → ChipmunkRingPoly n q}
    {pk : HotsPublicKey Seed n q} {sk : HotsSecretKey Seed Transcript n q}
    (hpk : sk.pk = pk) (hv0 : pk.v0 = deriveA pk.rhoSeed * sk.s0)
    (hv1 : pk.v1 = deriveA pk.rhoSeed * sk.s1) :
    IsValidHotsKeyPair deriveA pk sk :=
  ⟨hpk, hv0, hv1⟩

/-- Public-key equality projection from `IsValidHotsKeyPair`. -/
theorem IsValidHotsKeyPair.pk_eq {Seed Transcript : Type*} {n q : ℕ}
    {deriveA : Seed → ChipmunkRingPoly n q}
    {pk : HotsPublicKey Seed n q} {sk : HotsSecretKey Seed Transcript n q}
    (h : IsValidHotsKeyPair deriveA pk sk) : sk.pk = pk := h.1

/-- First commitment equation `v₀ = A · s₀` from `IsValidHotsKeyPair`. -/
theorem IsValidHotsKeyPair.v0_eq {Seed Transcript : Type*} {n q : ℕ}
    {deriveA : Seed → ChipmunkRingPoly n q}
    {pk : HotsPublicKey Seed n q} {sk : HotsSecretKey Seed Transcript n q}
    (h : IsValidHotsKeyPair deriveA pk sk) : pk.v0 = deriveA pk.rhoSeed * sk.s0 := h.2.1

/-- Second commitment equation `v₁ = A · s₁` from `IsValidHotsKeyPair`. -/
theorem IsValidHotsKeyPair.v1_eq {Seed Transcript : Type*} {n q : ℕ}
    {deriveA : Seed → ChipmunkRingPoly n q}
    {pk : HotsPublicKey Seed n q} {sk : HotsSecretKey Seed Transcript n q}
    (h : IsValidHotsKeyPair deriveA pk sk) : pk.v1 = deriveA pk.rhoSeed * sk.s1 := h.2.2

/-- A polynomial in `ℤ_q[X] / (X^n + 1)` has `B`-small centered coefficients if every coefficient
arises from an integer of absolute value at most `B` (Section 3.1.2, `main.tex:163`). -/
def HasSmallCoeffs {n q : ℕ} (B : ℕ) (p : ChipmunkRingPoly n q) : Prop :=
  ∃ z : Fin n → ℤ, (∀ i, |z i| ≤ B) ∧ ∀ i, p.coeffs i = (z i : ZMod q)

/-- Characterization of `HasSmallCoeffs`. -/
theorem hasSmallCoeffs_iff {n q : ℕ} (B : ℕ) (p : ChipmunkRingPoly n q) :
    HasSmallCoeffs B p ↔
      ∃ z : Fin n → ℤ, (∀ i, |z i| ≤ B) ∧ ∀ i, p.coeffs i = (z i : ZMod q) :=
  Iff.rfl

/-- ChipmunkRing Key Generation (Algorithm 1, `main.tex:187-199`): deterministically derives
`ρ_seed`, `A`, `v₀ = A · s₀`, `v₁ = A · s₁`, `pk = (ρ_seed, v₀, v₁)`, and `tr = hashTr(pk)`
from the seed and sampled secret polynomials `(s₀, s₁)`. -/
@[expose] def hotsKeyGen {Seed Transcript : Type*} {n q : ℕ}
    (deriveRho : Seed → Seed)
    (deriveA : Seed → ChipmunkRingPoly n q)
    (hashTr : HotsPublicKey Seed n q → Transcript)
    (seed : Seed) (s0 s1 : ChipmunkRingPoly n q) :
    HotsPublicKey Seed n q × HotsSecretKey Seed Transcript n q :=
  let rho := deriveRho seed
  let a := deriveA rho
  let pk : HotsPublicKey Seed n q := ⟨rho, a * s0, a * s1⟩
  let sk : HotsSecretKey Seed Transcript n q := ⟨seed, hashTr pk, pk, s0, s1⟩
  (pk, sk)

/-- Chipmunk HOTS signature on message `M`: `σ = s₀ · H(M) + s₁`
(Section 3.1.2, Equation (4), `main.tex:168`). -/
@[expose] def hotsSign {Seed Transcript Msg : Type*} {n q : ℕ}
    (hashToPoly : Msg → ChipmunkRingPoly n q)
    (sk : HotsSecretKey Seed Transcript n q) (msg : Msg) : ChipmunkRingPoly n q :=
  sk.s0 * hashToPoly msg + sk.s1

/-- Expansion equation for `hotsSign` (`σ = s₀ · H(M) + s₁`, Equation (4)). -/
theorem hotsSign_eq {Seed Transcript Msg : Type*} {n q : ℕ}
    (hashToPoly : Msg → ChipmunkRingPoly n q)
    (sk : HotsSecretKey Seed Transcript n q) (msg : Msg) :
    hotsSign hashToPoly sk msg = sk.s0 * hashToPoly msg + sk.s1 :=
  rfl

/-- Chipmunk HOTS algebraic verification check: `A · σ = v₀ · H(M) + v₁` where `A = deriveA ρ_seed`
(Section 3.1.2, `main.tex:162-170`). -/
@[expose] def hotsVerify {Seed Msg : Type*} {n q : ℕ} [DecidableEq (ZMod q)]
    (deriveA : Seed → ChipmunkRingPoly n q)
    (hashToPoly : Msg → ChipmunkRingPoly n q)
    (pk : HotsPublicKey Seed n q) (msg : Msg) (sig : ChipmunkRingPoly n q) : Bool :=
  decide (deriveA pk.rhoSeed * sig = pk.v0 * hashToPoly msg + pk.v1)

/-- Characterization of `hotsVerify` acceptance as the algebraic HOTS equation. -/
theorem hotsVerify_eq_true_iff {Seed Msg : Type*} {n q : ℕ} [DecidableEq (ZMod q)]
    (deriveA : Seed → ChipmunkRingPoly n q)
    (hashToPoly : Msg → ChipmunkRingPoly n q)
    (pk : HotsPublicKey Seed n q) (msg : Msg) (sig : ChipmunkRingPoly n q) :
    hotsVerify deriveA hashToPoly pk msg sig = true ↔
      deriveA pk.rhoSeed * sig = pk.v0 * hashToPoly msg + pk.v1 := by
  simp [hotsVerify]

/-! ### Section 4.2--4.3: Acorn Verification Specification -/

/-- Domain separators employed by Acorn Verification (Section 4.2.2, `main.tex:303-325`). -/
inductive AcornDomain where
  | randomness
  | commitment
  | linkability
  | signatureZK
  | coordination
  | verification
  | multiSigner
  | singleSigner
  | threshold
  | secretSharing
  | zkCommitment
  | zkResponse
  | enterprise
  | zkCoordination
  | aggregation
  deriving DecidableEq, Repr

/-- Parameterization of the iterative hash-based Acorn commitment and verification layer
(Section 4.2.1, Eq. (5), `main.tex:279-298`; Section 4.3, Algorithm 4, `main.tex:356-367`). -/
structure AcornSystem (PK Msg Rand Proof Digest : Type*) where
  /-- Deterministic input serialization `SerializedInput(pk_i, M, r_i)` (`main.tex:288-295`). -/
  serializeInput : PK → Msg → Rand → Digest
  /-- Single step of the iterated hash function (SHAKE256 with domain separation). -/
  hash : Digest → Digest
  /-- Truncation `[0..proof_size]` to the fixed proof width (64 or 96 bytes). -/
  truncate : Digest → Proof
  /-- Number of hash iterations (`iter`, typically 100 or 1000). -/
  iterations : ℕ

/-- Acorn proof generation (Equation (5), `main.tex:279-283`):
`AcornProof_i(M, R) = SHAKE256^{iter}(SerializedInput(pk_i, M, r_i))[0..proof_size]`.
Notice that, as specified in `main.tex:279-298`, no secret key enters this computation. -/
@[expose] def acornProof {PK Msg Rand Proof Digest : Type*}
    (acorn : AcornSystem PK Msg Rand Proof Digest) (pk : PK) (msg : Msg) (r : Rand) : Proof :=
  acorn.truncate (acorn.hash^[acorn.iterations] (acorn.serializeInput pk msg r))

/-- Acorn verification (Algorithm 4, `main.tex:356-367`, and Algorithm 3 lines 233--239):
reconstructs `expected = SHAKE256^{iter}(SerializedInput(pk_i, M, r_i))[0..proof_size]` and
accepts iff `proof = expected`. -/
@[expose] def acornVerify {PK Msg Rand Proof Digest : Type*} [DecidableEq Proof]
    (acorn : AcornSystem PK Msg Rand Proof Digest)
    (pk : PK) (msg : Msg) (r : Rand) (proof : Proof) : Bool :=
  decide (proof = acornProof acorn pk msg r)

/-- Characterization of `acornVerify` acceptance as equality with the iterated hash output. -/
theorem acornVerify_eq_true_iff {PK Msg Rand Proof Digest : Type*} [DecidableEq Proof]
    (acorn : AcornSystem PK Msg Rand Proof Digest)
    (pk : PK) (msg : Msg) (r : Rand) (proof : Proof) :
    acornVerify acorn pk msg r proof = true ↔ proof = acornProof acorn pk msg r := by
  simp [acornVerify]

/-- Optional SHA3-256 linkability tag `I = SHA3-256(Serialize(ring_hash, M, c))`
(Section 4.2.3, `main.tex:331-348`). -/
@[expose] def linkabilityTag {RingHash Msg Challenge TagInput Tag : Type*}
    (serializeLink : RingHash → Msg → Challenge → TagInput)
    (hashLink : TagInput → Tag)
    (ringHash : RingHash) (msg : Msg) (challenge : Challenge) : Tag :=
  hashLink (serializeLink ringHash msg challenge)

/-! ### Section 3.2: ChipmunkRing Algorithms 2 and 3 -/

/-- Complete specification of a single-signer ChipmunkRing instantiation of ring size `k`
(Section 3.2, Algorithms 1--3, `main.tex:187-247`). -/
structure ChipmunkRingSystem (Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*)
    (n q k : ℕ) where
  /-- Deterministic matrix/polynomial derivation `A` from `ρ_seed` (Algorithm 1, L192). -/
  deriveA : Seed → ChipmunkRingPoly n q
  /-- Hash-to-polynomial function `H : Challenge → R_q` for core Chipmunk HOTS (Eq. (4), L168). -/
  hashToPoly : Challenge → ChipmunkRingPoly n q
  /-- Underlying Acorn iterative-hash proof layer (Section 4.2). -/
  acorn : AcornSystem (HotsPublicKey Seed n q) Msg Rand Proof Digest
  /-- Ring public-key hash `ring_hash` (Algorithm 2, L213; Algorithm 3, L226). -/
  hashRing : (Fin k → HotsPublicKey Seed n q) → RingHash
  /-- Challenge hash `c = SHA3-256(Serialize(M, ring_hash, {acorn_proofs}))` (L213--214). -/
  hashChallenge : Msg → RingHash → (Fin k → Proof) → Challenge

/-- Output signature `σ = (ring_size = k, required_signers = t, c, {acorn_proofs}, σ_chip)`
of ChipmunkRing (Algorithm 2, `main.tex:216`, together with the per-member Acorn randomness
required by Algorithm 3, `main.tex:234`). -/
@[ext]
structure ChipmunkRingSignature (Rand Proof Challenge : Type*) (n q k : ℕ) where
  /-- Required number of signers `t` (`1` in single-signer mode). -/
  requiredSigners : ℕ
  /-- Challenge digest `c = SHA3-256(Serialize(M, ring_hash, acornProofs))`. -/
  challenge : Challenge
  /-- Per-participant Acorn randomness `r_i` (`main.tex:209, 234`). -/
  randomness : Fin k → Rand
  /-- Per-participant Acorn proofs `acorn_proof_i` (`main.tex:207-212`). -/
  acornProofs : Fin k → Proof
  /-- Core Chipmunk HOTS signature `σ_chip = chipmunk_sign(sk_π, c)` (`main.tex:215`). -/
  coreSig : ChipmunkRingPoly n q

/-- Single-signer ChipmunkRing signature generation (Algorithm 2, `main.tex:202-218`, with `t = 1`).
Computes Acorn proofs for every ring member, hashes them with `M` and `ring_hash` into `c`, and
signs `c` using the signer's core Chipmunk HOTS secret key `sk`. -/
@[expose] def chipmunkRingSign {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ}
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q)
    (sk : HotsSecretKey Seed Transcript n q)
    (msg : Msg)
    (rand : Fin k → Rand) :
    ChipmunkRingSignature Rand Proof Challenge n q k :=
  let proofs : Fin k → Proof := fun i => acornProof sys.acorn (ring i) msg (rand i)
  let c : Challenge := sys.hashChallenge msg (sys.hashRing ring) proofs
  let core : ChipmunkRingPoly n q := hotsSign sys.hashToPoly sk c
  ⟨1, c, rand, proofs, core⟩

/-- `requiredSigners` projection of `chipmunkRingSign`. -/
@[simp]
theorem chipmunkRingSign_requiredSigners
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*} {n q k : ℕ}
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (sk : HotsSecretKey Seed Transcript n q)
    (msg : Msg) (rand : Fin k → Rand) :
    (chipmunkRingSign sys ring sk msg rand).requiredSigners = 1 :=
  rfl

/-- `randomness` projection of `chipmunkRingSign`. -/
@[simp]
theorem chipmunkRingSign_randomness
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*} {n q k : ℕ}
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (sk : HotsSecretKey Seed Transcript n q)
    (msg : Msg) (rand : Fin k → Rand) :
    (chipmunkRingSign sys ring sk msg rand).randomness = rand :=
  rfl

/-- `acornProofs` projection of `chipmunkRingSign`. -/
@[simp]
theorem chipmunkRingSign_acornProofs
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*} {n q k : ℕ}
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (sk : HotsSecretKey Seed Transcript n q)
    (msg : Msg) (rand : Fin k → Rand) :
    (chipmunkRingSign sys ring sk msg rand).acornProofs =
      fun i => acornProof sys.acorn (ring i) msg (rand i) :=
  rfl

/-- `challenge` projection of `chipmunkRingSign`. -/
@[simp]
theorem chipmunkRingSign_challenge
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*} {n q k : ℕ}
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (sk : HotsSecretKey Seed Transcript n q)
    (msg : Msg) (rand : Fin k → Rand) :
    (chipmunkRingSign sys ring sk msg rand).challenge =
      sys.hashChallenge msg (sys.hashRing ring)
        (fun i => acornProof sys.acorn (ring i) msg (rand i)) :=
  rfl

/-- `coreSig` projection of `chipmunkRingSign`. -/
@[simp]
theorem chipmunkRingSign_coreSig
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*} {n q k : ℕ}
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (sk : HotsSecretKey Seed Transcript n q)
    (msg : Msg) (rand : Fin k → Rand) :
    (chipmunkRingSign sys ring sk msg rand).coreSig =
      hotsSign sys.hashToPoly sk (chipmunkRingSign sys ring sk msg rand).challenge :=
  rfl

/-- Number of ring indices whose Acorn proof passes Algorithm 4 verification
(Algorithm 3, lines 232--239, `main.tex:232-239`). -/
@[expose] def acornValidCount {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq Proof]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (msg : Msg)
    (sig : ChipmunkRingSignature Rand Proof Challenge n q k) : ℕ :=
  (Finset.univ.filter fun i : Fin k =>
    acornVerify sys.acorn (ring i) msg (sig.randomness i) (sig.acornProofs i) = true).card

/-- Formula for `acornValidCount` as the cardinality of accepting ring indices. -/
theorem acornValidCount_eq_card
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq Proof]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (msg : Msg)
    (sig : ChipmunkRingSignature Rand Proof Challenge n q k) :
    acornValidCount sys ring msg sig =
      (Finset.univ.filter fun i : Fin k =>
        acornVerify sys.acorn (ring i) msg (sig.randomness i) (sig.acornProofs i) = true).card :=
  rfl

/-- Single-signer ChipmunkRing verification (Algorithm 3, `main.tex:221-247`, for `t = 1`).
Checks:
1. `sig.requiredSigners = 1`;
2. challenge recomputation `c' = sig.challenge` (L227--230);
3. traditional ring OR semantics `acornValidCount ≥ 1` (L231--240);
4. core Chipmunk HOTS signature `sig.coreSig` verifies on `sig.challenge` under at least one
   ring public key `ring i` (L245). -/
@[expose] def chipmunkRingVerify {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq Proof] [DecidableEq Challenge] [DecidableEq (ZMod q)]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (msg : Msg)
    (sig : ChipmunkRingSignature Rand Proof Challenge n q k) : Bool :=
  decide (sig.requiredSigners = 1) &&
  decide (sys.hashChallenge msg (sys.hashRing ring) sig.acornProofs = sig.challenge) &&
  decide (1 ≤ acornValidCount sys ring msg sig) &&
  decide (∃ i : Fin k, hotsVerify sys.deriveA sys.hashToPoly (ring i) sig.challenge sig.coreSig)

/-- Characterization of `chipmunkRingVerify` acceptance as the four Algorithm 3 conditions. -/
theorem chipmunkRingVerify_eq_true_iff
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq Proof] [DecidableEq Challenge] [DecidableEq (ZMod q)]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (msg : Msg)
    (sig : ChipmunkRingSignature Rand Proof Challenge n q k) :
    chipmunkRingVerify sys ring msg sig = true ↔
      sig.requiredSigners = 1 ∧
      sys.hashChallenge msg (sys.hashRing ring) sig.acornProofs = sig.challenge ∧
      1 ≤ acornValidCount sys ring msg sig ∧
      ∃ i : Fin k, hotsVerify sys.deriveA sys.hashToPoly (ring i) sig.challenge sig.coreSig =
        true := by
  simp only [chipmunkRingVerify, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-! ### Sections 1.1 & 6.1: Formal Cryptographic Security Definitions -/

/-- Abstract ring signature scheme `(KeyGen, Sign, Verify)` (Section 1.1, Definition 1,
`main.tex:44-49`; Section 3.1.2, Definition 3, `main.tex:172-177`). -/
structure RingSignatureScheme (PK SK Msg Sig : Type*) (k : ℕ) where
  /-- Randomized key generation `(pk, sk) ← KeyGen`. -/
  keyGen : PMF (PK × SK)
  /-- Randomized ring signing `σ ← Sign(sk_π, M, R)`. -/
  sign : (Fin k → PK) → Fin k → SK → Msg → PMF Sig
  /-- Deterministic verification `Verify(σ, M, R) ∈ {0, 1}`. -/
  verify : (Fin k → PK) → Msg → Sig → Bool

/-- Correctness of a ring signature scheme (Section 3.1.2, Definition 3, `main.tex:174`): every
honestly generated signature on a valid ring is accepted with probability `1`. -/
def RingSignatureScheme.Correct {PK SK Msg Sig : Type*} {k : ℕ}
    (S : RingSignatureScheme PK SK Msg Sig k) : Prop :=
  ∀ (ring : Fin k → PK) (π : Fin k) (sk : SK) (msg : Msg),
    (ring π, sk) ∈ S.keyGen.support →
    ∀ sig ∈ (S.sign ring π sk msg).support, S.verify ring msg sig = true

/-- Characterization of `RingSignatureScheme.Correct`. -/
theorem RingSignatureScheme.correct_iff {PK SK Msg Sig : Type*} {k : ℕ}
    (S : RingSignatureScheme PK SK Msg Sig k) :
    S.Correct ↔
      ∀ (ring : Fin k → PK) (π : Fin k) (sk : SK) (msg : Msg),
        (ring π, sk) ∈ S.keyGen.support →
        ∀ sig ∈ (S.sign ring π sk msg).support, S.verify ring msg sig = true :=
  Iff.rfl

/-- Anonymity set `𝒜` of a ring signature relative to a per-member consistency predicate
`consistent` (Section 1.1, Definition 5, `main.tex:63`): the set of ring indices that could have
produced the signature. -/
@[expose] def anonymitySet {k : ℕ} (consistent : Fin k → Bool) : Finset (Fin k) :=
  Finset.univ.filter fun i => consistent i = true

/-- Membership characterization for `anonymitySet`. -/
@[simp]
theorem mem_anonymitySet_iff {k : ℕ} (consistent : Fin k → Bool) (i : Fin k) :
    i ∈ anonymitySet consistent ↔ consistent i = true := by
  simp [anonymitySet]

/-- Strong anonymity requires `|𝒜| = |ℛ|` (Section 1.1, Definition 5, `main.tex:63`). -/
def HasStrongAnonymity {k : ℕ} (consistent : Fin k → Bool) : Prop :=
  (anonymitySet consistent).card = k

/-- Characterization of `HasStrongAnonymity`. -/
theorem hasStrongAnonymity_iff {k : ℕ} (consistent : Fin k → Bool) :
    HasStrongAnonymity consistent ↔ (anonymitySet consistent).card = k :=
  Iff.rfl

/-- Threshold ring signature parameter validity `1 ≤ t ≤ n`
(Section 1.1, Definition 3, `main.tex:53`). -/
def IsValidThreshold (t n : ℕ) : Prop := 1 ≤ t ∧ t ≤ n

/-- Characterization of `IsValidThreshold`. -/
theorem isValidThreshold_iff (t n : ℕ) : IsValidThreshold t n ↔ 1 ≤ t ∧ t ≤ n :=
  Iff.rfl

/-- Abstract non-interactive / single-round zero-knowledge proof system for relation `R`
(Section 1.1, Definition 4, `main.tex:55-61`). -/
structure ZKProofSystem (Stmt Wit Proof : Type*) where
  /-- Underlying NP relation `R(x, w)`. -/
  rel : Stmt → Wit → Prop
  /-- Honest randomized prover `P(x, w)`. -/
  prover : Stmt → Wit → PMF Proof
  /-- Deterministic verifier `V(x, π) ∈ {0, 1}`. -/
  verify : Stmt → Proof → Bool

/-- Perfect completeness of a zero-knowledge proof system: for `(x, w) ∈ R`,
`Pr[V(x, P(x, w)) = 1] = 1` (Section 1.1, Definition 4, `main.tex:57`). -/
def ZKProofSystem.Complete {Stmt Wit Proof : Type*}
    (zk : ZKProofSystem Stmt Wit Proof) : Prop :=
  ∀ x w, zk.rel x w →
    Cslib.Crypto.Game.succProbability ((zk.prover x w).map (zk.verify x)) = 1

/-- Characterization of `ZKProofSystem.Complete`. -/
theorem ZKProofSystem.complete_iff {Stmt Wit Proof : Type*}
    (zk : ZKProofSystem Stmt Wit Proof) :
    zk.Complete ↔
      ∀ x w, zk.rel x w →
        Cslib.Crypto.Game.succProbability ((zk.prover x w).map (zk.verify x)) = 1 :=
  Iff.rfl

/-- Computational/statistical soundness with error bound `ε`: for every `x ∉ L_R` and every
cheating prover `P*`, `Pr[V(x, P*(x)) = 1] ≤ ε` (Section 1.1, Definition 4, `main.tex:58`). -/
def ZKProofSystem.SoundWith {Stmt Wit Proof : Type*}
    (zk : ZKProofSystem Stmt Wit Proof) (ε : ℝ≥0) : Prop :=
  ∀ x, (¬ ∃ w, zk.rel x w) →
    ∀ (cheater : Stmt → PMF Proof),
      Cslib.Crypto.Game.succProbability ((cheater x).map (zk.verify x)) ≤ ε

/-- Characterization of `ZKProofSystem.SoundWith`. -/
theorem ZKProofSystem.soundWith_iff {Stmt Wit Proof : Type*}
    (zk : ZKProofSystem Stmt Wit Proof) (ε : ℝ≥0) :
    zk.SoundWith ε ↔
      ∀ x, (¬ ∃ w, zk.rel x w) →
        ∀ (cheater : Stmt → PMF Proof),
          Cslib.Crypto.Game.succProbability ((cheater x).map (zk.verify x)) ≤ ε :=
  Iff.rfl

/-- Asymptotic soundness for a family of proof systems indexed by security parameter `λ`:
the worst-case cheating probability on non-language instances is `Cslib.Crypto.Negligible`
(Section 1.1, Definition 4, `main.tex:58`). -/
def AsymptoticSound {Stmt Wit Proof : ℕ → Type*}
    (zk : ∀ lam, ZKProofSystem (Stmt lam) (Wit lam) (Proof lam))
    (cheater : ∀ lam, Stmt lam → PMF (Proof lam))
    (nonMember : ∀ lam, Stmt lam) : Prop :=
  (∀ lam, ¬ ∃ w, (zk lam).rel (nonMember lam) w) →
    Cslib.Crypto.Negligible fun lam =>
      Cslib.Crypto.Game.succProbability
        (((cheater lam) (nonMember lam)).map ((zk lam).verify (nonMember lam)))

/-- Characterization of `AsymptoticSound`. -/
theorem asymptoticSound_iff {Stmt Wit Proof : ℕ → Type*}
    (zk : ∀ lam, ZKProofSystem (Stmt lam) (Wit lam) (Proof lam))
    (cheater : ∀ lam, Stmt lam → PMF (Proof lam))
    (nonMember : ∀ lam, Stmt lam) :
    AsymptoticSound zk cheater nonMember ↔
      ((∀ lam, ¬ ∃ w, (zk lam).rel (nonMember lam) w) →
        Cslib.Crypto.Negligible fun lam =>
          Cslib.Crypto.Game.succProbability
            (((cheater lam) (nonMember lam)).map ((zk lam).verify (nonMember lam)))) :=
  Iff.rfl

/-- Statistical zero-knowledge with error bound `ε`: there exists a witness-free simulator `S`
such that for every `(x, w) ∈ R`, `S(x)` is `ε`-statistically close to `P(x, w)`
(Section 1.1, Definition 4, `main.tex:59-60`; Theorem 4, `main.tex:399-408`). -/
def ZKProofSystem.StatisticallyZeroKnowledge {Stmt Wit Proof : Type*} [Fintype Proof]
    (zk : ZKProofSystem Stmt Wit Proof) (ε : ℝ≥0) : Prop :=
  ∃ sim : Stmt → PMF Proof, ∀ x w, zk.rel x w →
    Cslib.Probability.PMF.StatisticallyClose (zk.prover x w) (sim x) ε

/-- Characterization of `ZKProofSystem.StatisticallyZeroKnowledge`. -/
theorem ZKProofSystem.statisticallyZeroKnowledge_iff {Stmt Wit Proof : Type*} [Fintype Proof]
    (zk : ZKProofSystem Stmt Wit Proof) (ε : ℝ≥0) :
    zk.StatisticallyZeroKnowledge ε ↔
      ∃ sim : Stmt → PMF Proof, ∀ x w, zk.rel x w →
        Cslib.Probability.PMF.StatisticallyClose (zk.prover x w) (sim x) ε :=
  Iff.rfl

/-- Post-quantum security level `λ` (Section 1.1, Definition 2, `main.tex:51`): every quantum
attack in the considered class requires at least `2 ^ λ` quantum operations. -/
def PostQuantumSecurityLevel (lam : ℕ) (attackOps : ℝ) : Prop :=
  (2 : ℝ) ^ lam ≤ attackOps

/-- Characterization of `PostQuantumSecurityLevel`. -/
theorem postQuantumSecurityLevel_iff (lam : ℕ) (attackOps : ℝ) :
    PostQuantumSecurityLevel lam attackOps ↔ (2 : ℝ) ^ lam ≤ attackOps :=
  Iff.rfl

/-- Single-instance anonymity distinguishing advantage between two ring signers `i` and `j`
under distinguisher `D` (Section 6.1, Definition 5, `main.tex:640`). -/
@[expose] noncomputable def anonymityDistinguishingAdvantage {PK SK Msg Sig : Type*} {k : ℕ}
    (S : RingSignatureScheme PK SK Msg Sig k)
    (ring : Fin k → PK) (i j : Fin k) (sk_i sk_j : SK) (msg : Msg)
    (D : Sig → Bool) : ℝ≥0 :=
  Cslib.Crypto.Game.advantage
    ((S.sign ring i sk_i msg).map D)
    ((S.sign ring j sk_j msg).map D)

/-- Expansion of `anonymityDistinguishingAdvantage` as a `Cslib.Crypto.Game.advantage`. -/
theorem anonymityDistinguishingAdvantage_eq {PK SK Msg Sig : Type*} {k : ℕ}
    (S : RingSignatureScheme PK SK Msg Sig k)
    (ring : Fin k → PK) (i j : Fin k) (sk_i sk_j : SK) (msg : Msg)
    (D : Sig → Bool) :
    anonymityDistinguishingAdvantage S ring i j sk_i sk_j msg D =
      Cslib.Crypto.Game.advantage
        ((S.sign ring i sk_i msg).map D)
        ((S.sign ring j sk_j msg).map D) :=
  rfl

end Papers.arxiv_2510_09617
