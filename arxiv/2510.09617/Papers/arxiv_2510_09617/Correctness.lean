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

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Papers.arxiv_2510_09617.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ChipmunkRing: Algebraic Correctness, NTT Ring Structure, and Grover Bound

This module establishes the mathematically sound algebraic, correctness, and parameter-structure
theorems of `arXiv:2510.09617` (`main.tex` Sections 3.1--3.2, 4.3, and 7):

## Main definitions

- `chipmunkRingScheme`: packages Algorithm 2 (`chipmunkRingSign`) and Algorithm 3
  (`chipmunkRingVerify`) into a `RingSignatureScheme`.
- `negacyclicEvalHom`, `negacyclicNttEquiv`, `chipmunkNttEquiv`: the Number Theoretic Transform
  (Chinese Remainder Theorem) ring isomorphism `R_q ≃+* (Fin n → F)` whenever `F` contains an
  element `ζ` with `ζ ^ n = -1` and distinct odd powers `ζ ^ (2 * j + 1)`, specialized to
  `ChipmunkRq ≃+* (Fin 512 → ZMod 3168257)`.

## Main results

- `ringLWESample_eq_negacyclic`: connects `ringLWESample` to negacyclic multiplication
  `a_i · s + e_i` via `Cslib.Crypto.ModuleLWE.ofCoeffs_comp_sample` (Section 3.1.1, Def. 1).
- `hotsKeyGen_isValid`, `hots_verify_sign`: Algorithm 1 produces valid keys and Chipmunk HOTS
  signing (`σ = s₀ · H(M) + s₁`, Eq. (4)) satisfies verification (Sections 3.1.2--3.2).
- `acorn_verify_proof`, `chipmunkRing_single_correctness`, `chipmunkRingScheme_correct`:
  completeness of Acorn Verification (Algorithm 4) and correctness of single-signer ChipmunkRing
  (Algorithms 2--3, Section 3.1.2 Def. 3).
- `isUnit_iff_ntt_ne_zero`, `card_isUnit_negacyclic`, `chipmunkRq_unit_fraction_gt`: exact unit
  count `(q - 1) ^ n` in `Negacyclic (ZMod q) n` and `((q - 1) / q) ^ 512 > 9998 / 10000` for
  `ChipmunkRq`.
- `exists_nonzero_nonunit_chipmunkRq`: exhibits a non-degenerate nonzero non-unit `A : ChipmunkRq`
  such that `A * s = 1` has no solution.
- `grover_ring_identification_bound`: recalls `Cslib.Quantum.grover_success` for the `O(√k)`
  Grover search bound on ring identification (Section 7.3.2, `main.tex:742-754`).
-/

public section

namespace Papers.arxiv_2510_09617

/-! ### Section 3.1.1: Ring-LWE Algebraic Characterization -/

/-- Each component of `ringLWESample a s e` corresponds in `R_q = ℤ_q[X] / (X^n + 1)` to
`a_i · s + e_i` (Section 3.1.1, Definition 1, `main.tex:135`). -/
theorem ringLWESample_eq_negacyclic {m n q : ℕ} (a : Fin m → Fin n → ZMod q)
    (s : Fin n → ZMod q) (e : Fin m → Fin n → ZMod q) (i : Fin m) :
    Cslib.Negacyclic.ofCoeffs (ringLWESample a s e i) =
      Cslib.Negacyclic.ofCoeffs (a i) * Cslib.Negacyclic.ofCoeffs s +
        Cslib.Negacyclic.ofCoeffs (e i) := by
  have h := congr_fun
    (Cslib.Crypto.ModuleLWE.ofCoeffs_comp_sample
      (Matrix.of fun (r : Fin m) (_ : Fin 1) => a r) (fun _ => s) e) i
  rw [ringLWESample_eq]
  simpa [Matrix.mulVec, dotProduct] using h

/-! ### Sections 3.1.2--3.2: Key Generation, HOTS, Acorn, and Ring Correctness -/

/-- Algorithm 1 (`hotsKeyGen`) always outputs a valid Chipmunk HOTS key pair
(`main.tex:187-199`). -/
theorem hotsKeyGen_isValid {Seed Transcript : Type*} {n q : ℕ}
    (deriveRho : Seed → Seed)
    (deriveA : Seed → ChipmunkRingPoly n q)
    (hashTr : HotsPublicKey Seed n q → Transcript)
    (seed : Seed) (s0 s1 : ChipmunkRingPoly n q) :
    let pair := hotsKeyGen deriveRho deriveA hashTr seed s0 s1
    IsValidHotsKeyPair deriveA pair.1 pair.2 :=
  IsValidHotsKeyPair.mk rfl rfl rfl

/-- Algebraic correctness of Chipmunk HOTS (Section 3.1.2, Eq. (4), `main.tex:162-170`):
for any valid key pair `(pk, sk)` and message `msg`, `A · (s₀ · H(msg) + s₁) = v₀ · H(msg) + v₁`.
-/
theorem hots_verify_sign {Seed Transcript Msg : Type*} {n q : ℕ} [DecidableEq (ZMod q)]
    (deriveA : Seed → ChipmunkRingPoly n q)
    (hashToPoly : Msg → ChipmunkRingPoly n q)
    {pk : HotsPublicKey Seed n q} {sk : HotsSecretKey Seed Transcript n q}
    (hValid : IsValidHotsKeyPair deriveA pk sk) (msg : Msg) :
    hotsVerify deriveA hashToPoly pk msg (hotsSign hashToPoly sk msg) = true := by
  rw [hotsVerify_eq_true_iff, hotsSign_eq, hValid.v0_eq, hValid.v1_eq]
  ring

/-- Completeness of Acorn Verification (Algorithm 4, `main.tex:356-367`; Definition 4, L57):
an honestly computed Acorn proof always passes verification. -/
theorem acorn_verify_proof {PK Msg Rand Proof Digest : Type*} [DecidableEq Proof]
    (acorn : AcornSystem PK Msg Rand Proof Digest) (pk : PK) (msg : Msg) (r : Rand) :
    acornVerify acorn pk msg r (acornProof acorn pk msg r) = true := by
  rw [acornVerify_eq_true_iff]

/-- Every participant's Acorn proof in an honestly generated single-signer ChipmunkRing signature
passes Algorithm 4 verification, so `acornValidCount = k` (Algorithm 3, `main.tex:232-240`). -/
theorem acornValidCount_chipmunkRingSign
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq Proof]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q)
    (sk : HotsSecretKey Seed Transcript n q) (msg : Msg) (rand : Fin k → Rand) :
    acornValidCount sys ring msg (chipmunkRingSign sys ring sk msg rand) = k := by
  rw [acornValidCount_eq_card]
  simp [acorn_verify_proof]

/-- Single-signer correctness of ChipmunkRing (Algorithms 2--3, `main.tex:202-247`;
Section 3.1.2, Definition 3, `main.tex:174`): for any ring `ring` with valid key pair
`(ring π, sk)` at signer index `π : Fin k`, every honestly produced signature is accepted. -/
theorem chipmunkRing_single_correctness
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq Proof] [DecidableEq Challenge] [DecidableEq (ZMod q)]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (ring : Fin k → HotsPublicKey Seed n q) (π : Fin k)
    (sk : HotsSecretKey Seed Transcript n q)
    (hValid : IsValidHotsKeyPair sys.deriveA (ring π) sk)
    (msg : Msg) (rand : Fin k → Rand) :
    chipmunkRingVerify sys ring msg (chipmunkRingSign sys ring sk msg rand) = true := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) π.isLt)
  have hCount : acornValidCount sys ring msg (chipmunkRingSign sys ring sk msg rand) = k :=
    acornValidCount_chipmunkRingSign sys ring sk msg rand
  have hCore : hotsVerify sys.deriveA sys.hashToPoly (ring π)
      (chipmunkRingSign sys ring sk msg rand).challenge
      (chipmunkRingSign sys ring sk msg rand).coreSig = true := by
    rw [chipmunkRingSign_coreSig]
    exact hots_verify_sign sys.deriveA sys.hashToPoly hValid
      (chipmunkRingSign sys ring sk msg rand).challenge
  rw [chipmunkRingVerify_eq_true_iff]
  refine ⟨chipmunkRingSign_requiredSigners .., ?_, by omega, ⟨π, hCore⟩⟩
  rw [chipmunkRingSign_acornProofs, chipmunkRingSign_challenge]

/-- Packages ChipmunkRing (Algorithms 2--3) with a given key-generation distribution and
per-signing randomness distribution into a `RingSignatureScheme` (Section 1.1, Definition 1). -/
noncomputable def chipmunkRingScheme
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq Proof] [DecidableEq Challenge] [DecidableEq (ZMod q)]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (keyGen : PMF (HotsPublicKey Seed n q × HotsSecretKey Seed Transcript n q))
    (randDist : PMF (Fin k → Rand)) :
    RingSignatureScheme (HotsPublicKey Seed n q) (HotsSecretKey Seed Transcript n q)
      Msg (ChipmunkRingSignature Rand Proof Challenge n q k) k where
  keyGen := keyGen
  sign ring _ sk msg := randDist.map fun rand => chipmunkRingSign sys ring sk msg rand
  verify ring msg sig := chipmunkRingVerify sys ring msg sig

/-- Signing distribution of `chipmunkRingScheme`. -/
@[simp]
theorem chipmunkRingScheme_sign
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq Proof] [DecidableEq Challenge] [DecidableEq (ZMod q)]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (keyGen : PMF (HotsPublicKey Seed n q × HotsSecretKey Seed Transcript n q))
    (randDist : PMF (Fin k → Rand))
    (ring : Fin k → HotsPublicKey Seed n q) (π : Fin k)
    (sk : HotsSecretKey Seed Transcript n q) (msg : Msg) :
    (chipmunkRingScheme sys keyGen randDist).sign ring π sk msg =
      randDist.map fun rand => chipmunkRingSign sys ring sk msg rand := by
  rfl

/-- The packaged `chipmunkRingScheme` satisfies `RingSignatureScheme.Correct` whenever `keyGen`
outputs valid HOTS key pairs (Section 3.1.2, Definition 3, `main.tex:174`). -/
theorem chipmunkRingScheme_correct
    {Seed Transcript Msg Rand Proof Digest RingHash Challenge : Type*}
    {n q k : ℕ} [DecidableEq Proof] [DecidableEq Challenge] [DecidableEq (ZMod q)]
    (sys : ChipmunkRingSystem Seed Transcript Msg Rand Proof Digest RingHash Challenge n q k)
    (keyGen : PMF (HotsPublicKey Seed n q × HotsSecretKey Seed Transcript n q))
    (randDist : PMF (Fin k → Rand))
    (hKeyGen : ∀ pair ∈ keyGen.support, IsValidHotsKeyPair sys.deriveA pair.1 pair.2) :
    (chipmunkRingScheme sys keyGen randDist).Correct := by
  rw [RingSignatureScheme.correct_iff]
  intro ring π sk msg hMem sig hSig
  simp only [chipmunkRingScheme, PMF.mem_support_map_iff] at hSig
  rcases hSig with ⟨rand, _, rfl⟩
  exact chipmunkRing_single_correctness sys ring π sk (hKeyGen (ring π, sk) hMem) msg rand

/-! ### Negacyclic NTT / CRT Ring Isomorphism and Exact Unit Density -/

private def finShiftMod (n : ℕ) (j : Fin n) : Fin n ≃ Fin n where
  toFun k :=
    if h : k.val + j.val < n then ⟨k.val + j.val, h⟩
    else ⟨k.val + j.val - n, by omega⟩
  invFun i :=
    if h : j.val ≤ i.val then ⟨i.val - j.val, by omega⟩
    else ⟨n + i.val - j.val, by omega⟩
  left_inv k := by
    ext
    by_cases h : k.val + j.val < n
    · simp only [h, ↓reduceDIte]
      have hle : j.val ≤ k.val + j.val := Nat.le_add_left _ _
      simp only [hle, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have hlt : ¬ j.val ≤ k.val + j.val - n := by omega
      simp only [hlt, ↓reduceDIte]
      omega
  right_inv i := by
    ext
    by_cases h : j.val ≤ i.val
    · simp only [h, ↓reduceDIte]
      have hlt : i.val - j.val + j.val < n := by omega
      simp only [hlt, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have hge : ¬ n + i.val - j.val + j.val < n := by omega
      simp only [hge, ↓reduceDIte]
      omega

private theorem sum_rotMatrix_mul_pow {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (r : R) (hr : r ^ n = -1) (j : Fin n) :
    ∑ i : Fin n, Cslib.rotMatrix a i j * r ^ (i : ℕ) =
      (∑ k : Fin n, a k * r ^ (k : ℕ)) * r ^ (j : ℕ) := by
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (finShiftMod n j).symm _ _ fun i => ?_
  simp only [finShiftMod, Equiv.coe_fn_symm_mk, Cslib.rotMatrix, Matrix.of_apply]
  by_cases h : j.val ≤ i.val
  · simp only [h, ↓reduceDIte]
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  · simp only [h, ↓reduceDIte]
    have hexp : n + i.val - j.val + j.val = n + i.val := by omega
    rw [mul_assoc, ← pow_add, hexp, pow_add, hr]
    ring

/-- Evaluation ring homomorphism `R[X] / (X^n + 1) →+* R` at any root `r` of `X^n + 1 = 0`. -/
def negacyclicEvalHom {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (r : R) (hr : r ^ n = -1) : Cslib.Negacyclic R n →+* R where
  toFun a := ∑ k : Fin n, a.coeffs k * r ^ (k : ℕ)
  map_one' := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro k _ hk
      have hk0 : (k : ℕ) ≠ 0 := fun h0 => hk (Fin.ext h0)
      simp [hk0]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  map_mul' a b := by
    simp only [Cslib.Negacyclic.coeffs_mul, Cslib.negacyclicMul, Matrix.mulVec, dotProduct]
    calc ∑ i : Fin n, (∑ j : Fin n, Cslib.rotMatrix a.coeffs i j * b.coeffs j) * r ^ (i : ℕ)
        = ∑ i : Fin n, ∑ j : Fin n,
            (Cslib.rotMatrix a.coeffs i j * r ^ (i : ℕ)) * b.coeffs j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, ∑ i : Fin n,
            (Cslib.rotMatrix a.coeffs i j * r ^ (i : ℕ)) * b.coeffs j :=
          Finset.sum_comm
      _ = ∑ j : Fin n,
            (∑ i : Fin n, Cslib.rotMatrix a.coeffs i j * r ^ (i : ℕ)) * b.coeffs j := by
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = ∑ j : Fin n,
            ((∑ k : Fin n, a.coeffs k * r ^ (k : ℕ)) * r ^ (j : ℕ)) * b.coeffs j := by
          refine Finset.sum_congr rfl fun j _ => by rw [sum_rotMatrix_mul_pow a.coeffs r hr j]
      _ = (∑ k : Fin n, a.coeffs k * r ^ (k : ℕ)) * ∑ j : Fin n, b.coeffs j * r ^ (j : ℕ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  map_zero' := by simp
  map_add' a b := by
    simp only [Cslib.Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Multi-point NTT evaluation homomorphism `R[X] / (X^n + 1) →+* (Fin n → R)` at the `n` odd
powers `ζ ^ (2 * j + 1)` of a root `ζ` satisfying `ζ ^ n = -1`. -/
def negacyclicNttHom {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (ζ : R) (hζ : ζ ^ n = -1) : Cslib.Negacyclic R n →+* (Fin n → R) :=
  RingHom.pi fun j : Fin n =>
    negacyclicEvalHom hn (ζ ^ (2 * (j : ℕ) + 1)) (by
      rw [← pow_mul, mul_comm, pow_mul, hζ]
      exact Odd.neg_one_pow ⟨(j : ℕ), rfl⟩)

private theorem negacyclicNttHom_injective {n : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    (hn : 0 < n) (ζ : F) (hζ : ζ ^ n = -1)
    (hInj : Function.Injective fun j : Fin n => ζ ^ (2 * (j : ℕ) + 1)) :
    Function.Injective (negacyclicNttHom hn ζ hζ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a ha
  let p : Polynomial F := ∑ k : Fin n, Polynomial.C (a.coeffs k) * Polynomial.X ^ (k : ℕ)
  have hp_eval : ∀ x : F, p.eval x = ∑ k : Fin n, a.coeffs k * x ^ (k : ℕ) := by
    intro x
    simp [p, Polynomial.eval_finsetSum]
  have hp_zero : p = 0 := by
    by_contra hne
    have hdeg_le : p.natDegree ≤ n - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      calc (Polynomial.C (a.coeffs k) * Polynomial.X ^ (k : ℕ)).natDegree
          ≤ (Polynomial.C (a.coeffs k)).natDegree + (Polynomial.X ^ (k : ℕ)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (k : ℕ) := by
            simp [Polynomial.natDegree_C]
        _ ≤ n - 1 := by omega
    let rootsSet : Finset F := Finset.univ.image fun j : Fin n => ζ ^ (2 * (j : ℕ) + 1)
    have hCard : rootsSet.card = n := by
      rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
    have hSub : rootsSet.val ⊆ p.roots := by
      intro x hx
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨j, _, rfl⟩
      rw [hp_eval]
      exact congr_fun ha j
    have hLe : rootsSet.card ≤ p.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset rootsSet.nodup).mpr hSub)
    have hRootsLe : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
    omega
  ext k
  have hk : p.coeff (k : ℕ) = 0 := by rw [hp_zero, Polynomial.coeff_zero]
  have hcoeff : p.coeff (k : ℕ) = a.coeffs k := by
    rw [show p = ∑ j : Fin n, Polynomial.C (a.coeffs j) * Polynomial.X ^ (j : ℕ) from rfl,
      Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hjk
      have hne : (k : ℕ) ≠ (j : ℕ) := fun h => hjk (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hmem
      exact (hmem (Finset.mem_univ k)).elim
  rw [← hcoeff, hk, Cslib.Negacyclic.coeffs_zero, Pi.zero_apply]

/-- Number Theoretic Transform (Chinese Remainder Theorem) ring isomorphism
`F[X] / (X^n + 1) ≃+* (Fin n → F)` over a finite integral domain `F` containing a root `ζ` of
`X^n + 1 = 0` with distinct odd powers `ζ ^ (2 * j + 1)`. -/
noncomputable def negacyclicNttEquiv {n : ℕ} {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    (hn : 0 < n) (ζ : F) (hζ : ζ ^ n = -1)
    (hInj : Function.Injective fun j : Fin n => ζ ^ (2 * (j : ℕ) + 1)) :
    Cslib.Negacyclic F n ≃+* (Fin n → F) :=
  RingEquiv.ofBijective (negacyclicNttHom hn ζ hζ) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨negacyclicNttHom_injective hn ζ hζ hInj, ?_⟩
    exact Fintype.card_congr Cslib.Negacyclic.coeffsEquiv

/-- An element of `F[X] / (X^n + 1)` is a unit iff every NTT coordinate is nonzero. -/
theorem isUnit_iff_ntt_ne_zero {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 0 < n) (ζ : F) (hζ : ζ ^ n = -1)
    (hInj : Function.Injective fun j : Fin n => ζ ^ (2 * (j : ℕ) + 1))
    (a : Cslib.Negacyclic F n) :
    IsUnit a ↔ ∀ j : Fin n, negacyclicNttEquiv hn ζ hζ hInj a j ≠ 0 := by
  let e := negacyclicNttEquiv hn ζ hζ hInj
  have he : IsUnit a ↔ IsUnit (e a) :=
    ⟨fun h => h.map e, fun h => by simpa [e] using h.map e.symm⟩
  rw [he, Pi.isUnit_iff]
  simp only [isUnit_iff_ne_zero, e]

/-- Exact cardinality of the unit group in `F[X] / (X^n + 1)` when `X^n + 1` splits into `n`
distinct linear factors over a finite field `F`: `|(F[X] / (X^n + 1))ˣ| = (|F| - 1) ^ n`. -/
theorem card_isUnit_negacyclic {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 0 < n) (ζ : F) (hζ : ζ ^ n = -1)
    (hInj : Function.Injective fun j : Fin n => ζ ^ (2 * (j : ℕ) + 1)) :
    (Finset.univ.filter fun a : Cslib.Negacyclic F n =>
      @decide (IsUnit a) (Classical.propDecidable _)).card =
      (Fintype.card F - 1) ^ n := by
  classical
  let e := negacyclicNttEquiv hn ζ hζ hInj
  have hEq :
      (Finset.univ.filter fun a : Cslib.Negacyclic F n =>
        @decide (IsUnit a) (Classical.propDecidable _)).card =
        (Finset.univ.filter fun v : Fin n → F => ∀ j : Fin n, v j ≠ 0).card := by
    refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, (isUnit_iff_ntt_ne_zero hn ζ hζ hInj a).mp ?_⟩
      simpa using ha.2
    · intro a _ b _ hab
      exact e.injective hab
    · intro v hv
      rw [Finset.mem_filter] at hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hu : IsUnit (e.symm v) :=
        (isUnit_iff_ntt_ne_zero hn ζ hζ hInj _).mpr (by simpa [e] using hv.2)
      simpa using hu
  rw [hEq]
  let nonZero : Finset F := Finset.univ.erase 0
  have hPi :
      (Finset.univ.filter fun v : Fin n → F => ∀ j : Fin n, v j ≠ 0) =
        Fintype.piFinset (fun _ : Fin n => nonZero) := by
    ext v
    simp [nonZero, Fintype.mem_piFinset]
  rw [hPi, Fintype.card_piFinset]
  simp [nonZero, Finset.card_erase_of_mem (Finset.mem_univ (0 : F))]

/-- The `512` odd powers `chipmunkZeta ^ (2 * j + 1)` are pairwise distinct in
`ZMod chipmunkQ`, because `chipmunkZeta` has multiplicative order `1024`. -/
theorem chipmunkZeta_odd_powers_injective :
    Function.Injective fun j : Fin chipmunkN => chipmunkZeta ^ (2 * (j : ℕ) + 1) := by
  have hneg1_ne1 : (-1 : ZMod chipmunkQ) ≠ 1 := by decide
  have h0_ne_neg1 : (0 : ZMod chipmunkQ) ≠ -1 := by decide
  have hPrime : Fact (Nat.Prime chipmunkQ) := ⟨prime_chipmunkQ⟩
  have h1024 : chipmunkZeta ^ (2 * chipmunkN) = 1 := by
    rw [mul_comm, pow_mul, chipmunkZeta_pow_n]
    norm_num
  have hne_one : chipmunkZeta ^ chipmunkN ≠ 1 := by
    rw [chipmunkZeta_pow_n]
    exact hneg1_ne1
  have hOrd : orderOf chipmunkZeta = 2 * chipmunkN := by
    have hdvd : orderOf chipmunkZeta ∣ 2 ^ 10 := by
      have h1024' : 2 * chipmunkN = 2 ^ 10 := by rw [chipmunkN_eq]; norm_num
      rw [← h1024']
      exact orderOf_dvd_of_pow_eq_one h1024
    rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
    rcases hdvd with ⟨k, hk, hEq⟩
    by_cases hk10 : k = 10
    · rw [hEq, hk10, chipmunkN_eq]; norm_num
    · have hk9 : k ≤ 9 := by omega
      have hdvd9 : orderOf chipmunkZeta ∣ chipmunkN := by
        rw [hEq, chipmunkN_eq]
        change 2 ^ k ∣ 2 ^ 9
        exact Nat.pow_dvd_pow 2 hk9
      exact absurd (orderOf_dvd_iff_pow_eq_one.mp hdvd9) hne_one
  have hZetaNe : chipmunkZeta ≠ 0 := by
    intro h0
    have hpow := chipmunkZeta_pow_n
    rw [h0, zero_pow chipmunkN_ne_zero] at hpow
    exact absurd hpow h0_ne_neg1
  intro i j hij
  wlog hle : (i : ℕ) ≤ (j : ℕ) generalizing i j with H
  · exact (H hij.symm (Nat.le_of_not_ge hle)).symm
  by_contra hne
  have hlt : (i : ℕ) < (j : ℕ) := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
  have hpowEq : chipmunkZeta ^ (2 * (j : ℕ) + 1) =
      chipmunkZeta ^ (2 * (i : ℕ) + 1) * chipmunkZeta ^ (2 * ((j : ℕ) - (i : ℕ))) := by
    rw [← pow_add]
    congr 1
    omega
  have hunit : chipmunkZeta ^ (2 * (i : ℕ) + 1) ≠ 0 := pow_ne_zero _ hZetaNe
  have hdiffOne : chipmunkZeta ^ (2 * ((j : ℕ) - (i : ℕ))) = 1 := by
    dsimp only at hij
    apply mul_left_cancel₀ hunit
    rw [mul_one, ← hpowEq, hij.symm]
  have hdvd : 2 * chipmunkN ∣ 2 * ((j : ℕ) - (i : ℕ)) := by
    rw [← hOrd]
    exact orderOf_dvd_of_pow_eq_one hdiffOne
  have hpos : 0 < 2 * ((j : ℕ) - (i : ℕ)) := by omega
  have hle_div : 2 * chipmunkN ≤ 2 * ((j : ℕ) - (i : ℕ)) := Nat.le_of_dvd hpos hdvd
  have hjLt : (j : ℕ) < chipmunkN := j.isLt
  omega

/-- Concrete NTT ring isomorphism `ChipmunkRq ≃+* (Fin 512 → ZMod 3168257)`. -/
noncomputable def chipmunkNttEquiv : ChipmunkRq ≃+* (Fin chipmunkN → ZMod chipmunkQ) :=
  let _ : Fact (Nat.Prime chipmunkQ) := ⟨prime_chipmunkQ⟩
  negacyclicNttEquiv chipmunkN_pos chipmunkZeta
    chipmunkZeta_pow_n chipmunkZeta_odd_powers_injective

/-- Exact unit count in `ChipmunkRq`: `|ChipmunkRqˣ| = 3,168,256 ^ 512`. -/
theorem card_isUnit_chipmunkRq :
    (Finset.univ.filter fun a : ChipmunkRq =>
      @decide (IsUnit a) (Classical.propDecidable _)).card =
      (chipmunkQ - 1) ^ chipmunkN := by
  have _ : Fact (Nat.Prime chipmunkQ) := ⟨prime_chipmunkQ⟩
  have hcard := card_isUnit_negacyclic chipmunkN_pos
    chipmunkZeta chipmunkZeta_pow_n chipmunkZeta_odd_powers_injective
  rwa [ZMod.card] at hcard

/-- The fraction of units in `ChipmunkRq` exceeds `0.9998` (via Bernoulli's inequality
`(1 - 1/q)^n ≥ 1 - n/q`). -/
theorem chipmunkRq_unit_fraction_gt :
    (9998 : ℚ) / 10000 < ((chipmunkQ - 1 : ℚ) / (chipmunkQ : ℚ)) ^ chipmunkN := by
  have hbase : (chipmunkQ - 1 : ℚ) / (chipmunkQ : ℚ) = 1 - 1 / (chipmunkQ : ℚ) := by
    have hq : (chipmunkQ : ℚ) ≠ 0 := by rw [chipmunkQ_eq]; norm_num
    field_simp
  rw [hbase]
  have hbern : 1 - (chipmunkN : ℚ) * (1 / (chipmunkQ : ℚ)) ≤
      (1 - 1 / (chipmunkQ : ℚ)) ^ chipmunkN := by
    have hle : (-2 : ℚ) ≤ -(1 / (chipmunkQ : ℚ)) := by rw [chipmunkQ_eq]; norm_num
    have h := one_add_mul_le_pow hle chipmunkN
    have hsub : (1 : ℚ) + -(1 / (chipmunkQ : ℚ)) = 1 - 1 / (chipmunkQ : ℚ) := by ring
    have hlin : (1 : ℚ) + (chipmunkN : ℚ) * -(1 / (chipmunkQ : ℚ)) =
        1 - (chipmunkN : ℚ) * (1 / (chipmunkQ : ℚ)) := by ring
    rw [hsub, hlin] at h
    exact h
  have hnum : (9998 : ℚ) / 10000 < 1 - (chipmunkN : ℚ) * (1 / (chipmunkQ : ℚ)) := by
    rw [chipmunkN_eq, chipmunkQ_eq]
    norm_num
  exact lt_of_lt_of_le hnum hbern

/-- Non-degenerate existence of a nonzero non-unit `A : ChipmunkRq` such that `A * s = 1` has no
solution in `ChipmunkRq` (used for the non-degenerate invalid-key witness in Acorn soundness
refutation). -/
theorem exists_nonzero_nonunit_chipmunkRq :
    ∃ A : ChipmunkRq, A ≠ 0 ∧ ∀ s : ChipmunkRq, A * s ≠ 1 := by
  have : Fact (Nat.Prime chipmunkQ) := ⟨prime_chipmunkQ⟩
  let v : Fin chipmunkN → ZMod chipmunkQ := fun j => if (j : ℕ) = 0 then 0 else 1
  refine ⟨chipmunkNttEquiv.symm v, ?_, ?_⟩
  · intro h0
    have hv : v = 0 := by
      have := congr_arg chipmunkNttEquiv h0
      simpa using this
    have hv1 : v ⟨1, one_lt_chipmunkN⟩ = 0 := congr_fun hv ⟨1, one_lt_chipmunkN⟩
    simp only [v, one_ne_zero, ↓reduceIte] at hv1
  · intro s hs
    have h0 := congr_fun (congr_arg chipmunkNttEquiv hs) ⟨0, chipmunkN_pos⟩
    simp only [map_mul, map_one, Pi.mul_apply, Pi.one_apply,
      RingEquiv.apply_symm_apply, v, ↓reduceIte, zero_mul] at h0
    exact zero_ne_one h0

/-! ### Section 7: Quantum Resistance Parameter Estimates & Grover Bound -/

/-- Grover's quantum search bound on identifying a marked signer in a ring of size `k ≥ 2`
(Section 7.3.2, `main.tex:742-754`), directly recalling `Cslib.Quantum.grover_success`:
Grover succeeds with probability at least `1 - 1/k` in at most `(π / 4) · √k` quantum queries. -/
theorem grover_ring_identification_bound {k : ℕ} (hk : 2 ≤ k) (signer : Fin k) :
    1 - (k : ℝ)⁻¹ ≤
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.grover k) (Cslib.Quantum.uniform k)
            (Cslib.Quantum.marked signer)
            ⌊Real.pi / (4 * Cslib.Quantum.groverAngle k)⌋₊) signer ∧
      (⌊Real.pi / (4 * Cslib.Quantum.groverAngle k)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt k / 4 :=
  Cslib.Quantum.grover_success hk signer

/-- Verification of the Section 7.2 quantum-sieve exponent estimate `0.292 * 512 = 149.504`
and logical-qubit estimate `4 * 512 * 22 = 45,056` (`main.tex:720-721`). -/
theorem chipmunk_quantum_sieve_parameters :
    (0.292 : ℝ) * (chipmunkN : ℝ) = 149.504 ∧ 4 * chipmunkN * 22 = 45056 := by
  rw [chipmunkN_eq]
  norm_num

end Papers.arxiv_2510_09617
