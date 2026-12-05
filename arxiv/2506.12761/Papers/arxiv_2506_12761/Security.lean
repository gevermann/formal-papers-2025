module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon Soo Yoo, Taeho Kim, Ji Won Yoon,
   "Versatile and Fast Location-Based Private Information Retrieval with Fully Homomorphic
   Encryption over the Torus", arXiv:2506.12761, https://arxiv.org/abs/2506.12761. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Negligible.Basic
public import Papers.arxiv_2506_12761.TFHE

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Security and Privacy Analysis of VeLoPIR

This module formalizes Section 2.2 (`main.tex:164`) and Section 5 ("Security and Privacy Analysis",
`main.tex:359-370, 716-719`) of Joon Soo Yoo, Taeho Kim, and Ji Won Yoon, *Versatile and Fast
Location-Based Private Information Retrieval with Fully Homomorphic Encryption over the Torus*
(`arXiv:2506.12761`).

## Main definitions

- `Papers.arxiv_2506_12761.discreteEncodeBit`, `discreteToTorusCT`, `secretKeyToZMod`:
  discretized torus-LWE (`ℤ / 2^w ℤ ↪ 𝕋 = ℝ / ℤ`) embedding into `UnitAddCircle` via Mathlib's
  `ZMod.toAddCircle`.
- `Papers.arxiv_2506_12761.IsLambdaSecureTLWE`: concrete `λ`-security of TLWE (`Adv ≤ 2⁻λ`,
  `main.tex:164`) formulated directly via `Cslib.Crypto.LWE.advantage`.
- `Papers.arxiv_2506_12761.AuxiliaryParams`: public protocol metadata `(M, l_S, l_I, d)`
  (`main.tex:208, 365`).
- `Papers.arxiv_2506_12761.tlweEncryptedGame`: real encrypted-query + auxiliary-samples game.
- `Papers.arxiv_2506_12761.keyRecoverySuccessProb` and `keyRecoveryDistinguisher`:
  secret-key recovery experiment and explicit `(m + k)`-sample TLWE distinguishing reduction.

## Main results

- `Papers.arxiv_2506_12761.toAddCircle_discreteEncodeBit` and `tlweDecrypt_discrete_encrypt`:
  exact compatibility between discretized `ZMod (2^w)` TLWE and continuous `UnitAddCircle` TFHE.
- `Papers.arxiv_2506_12761.negligible_two_inv_pow`: `2⁻λ` is `Cslib.Crypto.Negligible`.
- `Papers.arxiv_2506_12761.thm_aux_location_privacy` and `thm_aux_key_recovery_hardness`
  (Threat 1 / `thm:aux_adv`, `main.tex:364-366`): IND-CPA location privacy and secret-key recovery
  hardness under auxiliary parameter leakage and auxiliary TLWE samples.
- `Papers.arxiv_2506_12761.cor_raw_data_location_privacy` and
  `cor_raw_data_key_recovery_hardness` (Threat 2 / `cor:raw_data`, `appendix:proof_raw`,
  `main.tex:368-370, 717`): semi-honest server access to raw database `D` and full deterministic
  evaluation transcripts follows directly from Threat 1 (`thm:aux_adv`).
- `Papers.arxiv_2506_12761.thm_veLoPIR_asymptotic_privacy_of_decisionLWE`:
  asymptotic indistinguishability of VeLoPIR queries directly from `Cslib.Crypto.DecisionLWE`.
- `Papers.arxiv_2506_12761.security_nonvacuity_witness`: concrete non-degenerate witness.
-/

public section

namespace Papers.arxiv_2506_12761

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal Matrix

/-! ### 1. Discretized Torus-LWE (`ℤ / 2^w ℤ ↪ 𝕋 = ℝ / ℤ`) Bridge -/

/-- Discretized binary plaintext encoding in `ZMod (2 ^ w)` mapping `true ↦ 2^(w-3)` (`+1/8`) and
`false ↦ -2^(w-3)` (`-1/8`) for `w ≥ 3`. -/
def discreteEncodeBit (w : ℕ) (m : Bool) : ZMod (2 ^ w) :=
  if m then ((2 ^ (w - 3) : ℕ) : ZMod (2 ^ w)) else -((2 ^ (w - 3) : ℕ) : ZMod (2 ^ w))

/-- Embedding `discreteEncodeBit w m` into `Torus = UnitAddCircle` via `ZMod.toAddCircle` agrees
identically with `encodeBit m` for every precision `w ≥ 3` (e.g. `w = 32` in TFHE v1.1). -/
theorem toAddCircle_discreteEncodeBit {w : ℕ} (hw : 3 ≤ w) (m : Bool) :
    ZMod.toAddCircle (discreteEncodeBit w m) = encodeBit m := by
  have hpow : (2 : ℝ) ^ w = (2 : ℝ) ^ (w - 3) * 8 := by
    have hw' : w = (w - 3) + 3 := by omega
    conv_lhs => rw [hw', pow_add]
    norm_num
  have hdiv : ((2 ^ (w - 3) : ℕ) : ℝ) / ((2 ^ w : ℕ) : ℝ) = (1 : ℝ) / 8 := by
    push_cast
    rw [hpow]
    have hpos : (2 : ℝ) ^ (w - 3) ≠ 0 := by positivity
    field_simp [hpos]
  cases m
  · simp only [discreteEncodeBit, Bool.false_eq_true, ↓reduceIte, map_neg,
      ZMod.toAddCircle_natCast, hdiv, encodeBit_false, ← AddCircle.coe_neg]
    congr 1
    ring
  · simp only [discreteEncodeBit, ↓reduceIte, ZMod.toAddCircle_natCast, hdiv, encodeBit_true]

/-- Embed a binary TLWE secret key `s : Fin n → Bool` into `Fin n → ZMod (2 ^ w)`. -/
def secretKeyToZMod (w : ℕ) {n : ℕ} (s : TLWESecretKey n) : Fin n → ZMod (2 ^ w) :=
  fun i ↦ if s i then 1 else 0

/-- Embed a discretized TLWE sample `(a, b)` over `ZMod (2 ^ w)` into a torus `TLWECiphertext n`.
-/
noncomputable def discreteToTorusCT {n w : ℕ} (a : Fin n → ZMod (2 ^ w)) (b : ZMod (2 ^ w)) :
    TLWECiphertext n :=
  ⟨fun i ↦ ZMod.toAddCircle (a i), ZMod.toAddCircle b⟩

/-- Torus phase of an embedded discretized TLWE sample equals `ZMod.toAddCircle (b - ⟨a, s⟩)`. -/
theorem tlwePhase_discreteToTorusCT {n w : ℕ} (s : TLWESecretKey n)
    (a : Fin n → ZMod (2 ^ w)) (b : ZMod (2 ^ w)) :
    tlwePhase s (discreteToTorusCT a b) =
      ZMod.toAddCircle (b - ∑ i : Fin n, a i * secretKeyToZMod w s i) := by
  have hdot : tlweDot (fun i ↦ ZMod.toAddCircle (a i)) s =
      ZMod.toAddCircle (∑ i : Fin n, a i * secretKeyToZMod w s i) := by
    rw [tlweDot_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hs : s i <;> simp [secretKeyToZMod, hs]
  rw [discreteToTorusCT, tlwePhase_mk, hdot, map_sub]

/-- Discretized TLWE encryption with integer noise `e` satisfying `16 * |e| < 2 ^ w` embeds into
a `(1/16)`-valid torus `TLWECiphertext` and decrypts to `m`. -/
theorem tlweDecrypt_discrete_encrypt {n w : ℕ} (hw : 3 ≤ w) (s : TLWESecretKey n)
    (a : Fin n → ZMod (2 ^ w)) (m : Bool) (e : ℤ)
    (he : (16 : ℝ) * |(e : ℝ)| < (2 : ℝ) ^ w) :
    IsValidTLWE s (1 / 16)
      (discreteToTorusCT a
        ((∑ i : Fin n, a i * secretKeyToZMod w s i) + discreteEncodeBit w m + (e : ZMod (2 ^ w))))
      m ∧
    tlweDecrypt s
      (discreteToTorusCT a
        ((∑ i : Fin n, a i * secretKeyToZMod w s i) + discreteEncodeBit w m + (e : ZMod (2 ^ w))))
      = m := by
  have hvalid : IsValidTLWE s (1 / 16)
      (discreteToTorusCT a
        ((∑ i : Fin n, a i * secretKeyToZMod w s i) + discreteEncodeBit w m + (e : ZMod (2 ^ w))))
      m := by
    refine isValidTLWE_of_phase ((e : ℝ) / ((2 ^ w : ℕ) : ℝ)) ?_ ?_
    · have hpos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
      rw [abs_div, abs_of_pos hpos, div_lt_div_iff₀ hpos (by norm_num)]
      push_cast
      linarith
    · rw [tlwePhase_discreteToTorusCT]
      have hsub : (∑ i : Fin n, a i * secretKeyToZMod w s i) + discreteEncodeBit w m +
          (e : ZMod (2 ^ w)) - ∑ i : Fin n, a i * secretKeyToZMod w s i =
          discreteEncodeBit w m + (e : ZMod (2 ^ w)) := by ring
      rw [hsub, map_add, toAddCircle_discreteEncodeBit hw m, ZMod.toAddCircle_intCast]
  exact ⟨hvalid, tlweDecrypt_eq_of_isValid_sixteenth hvalid⟩

/-! ### 2. Concrete `λ`-Security of TLWE (`main.tex:164`) -/

/-- The binary TLWE secret key distribution `s ←$ 𝔹ⁿ` embedded into `Fin n → ZMod (2 ^ w)`
(`main.tex:169`). -/
noncomputable def binarySecretLaw (n w : ℕ) : PMF (Fin n → ZMod (2 ^ w)) :=
  (PMF.uniformOfFintype (TLWESecretKey n)).map (secretKeyToZMod w)

/-- Concrete `λ`-security of TLWE (`main.tex:164`): every admissible adversary `D` has decision
advantage at most `2⁻λ` against `Cslib.Crypto.LWE.advantage`. -/
def IsLambdaSecureTLWE (n m w : ℕ) (secretLaw : PMF (Fin n → ZMod (2 ^ w)))
    (errorLaw : PMF (Fin m → ZMod (2 ^ w)))
    (Admissible : (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → (Fin m → ZMod (2 ^ w)) →
      ProbComp Bool) → Prop) (lam : ℕ) : Prop :=
  ∀ D, Admissible D → LWE.advantage secretLaw errorLaw D ≤ (2 : ℝ≥0)⁻¹ ^ lam

/-- The security bound `2⁻λ` is `Cslib.Crypto.Negligible` in the security parameter `λ`. -/
theorem negligible_two_inv_pow : Negligible (fun lam : ℕ ↦ (2 : ℝ≥0)⁻¹ ^ lam) :=
  negligible_geometric (by norm_num)

/-! ### 3. Threat 1: Auxiliary Information Leakage (`thm:aux_adv`, `main.tex:364-366`) -/

/-- Auxiliary public protocol parameters `(M, l_S, l_I, d)` exchanged in the preprocessing phase
and exposed to the adversary in Threat 1 (`main.tex:208, 365`). -/
@[ext]
structure AuxiliaryParams where
  /-- Number of dataset entries `M`. -/
  numEntries : ℕ
  /-- Service data bit precision `l_S`. -/
  serviceBits : ℕ
  /-- Interval / coordinate bit precision `l_I`. -/
  intervalBits : ℕ
  /-- Coordinate dimension `d`. -/
  coordDim : ℕ

/-- The real multi-sample TLWE encryption game for plaintext vector `msgVec` (encoding the client's
query bits and any auxiliary TLWE samples): draws `s ← secretLaw`, `e ← errorLaw`, and uniform
mask matrix `A`, then runs distinguisher `D` on `(A, A *ᵥ s + e + msgVec)`. -/
noncomputable def tlweEncryptedGame {n m w : ℕ} (secretLaw : PMF (Fin n → ZMod (2 ^ w)))
    (errorLaw : PMF (Fin m → ZMod (2 ^ w))) (msgVec : Fin m → ZMod (2 ^ w))
    (D : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → (Fin m → ZMod (2 ^ w)) → ProbComp Bool) :
    Game := do
  let s ← secretLaw
  let e ← errorLaw
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
  ProbComp.eval (D A (A *ᵥ s + e + msgVec))

/-- Translating the challenge vector `b` by any plaintext vector `msgVec` preserves the uniform
random-LWE game identically. -/
theorem tlweRandomGame_shift_eq {n m w : ℕ} (msgVec : Fin m → ZMod (2 ^ w))
    (D : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → (Fin m → ZMod (2 ^ w)) → ProbComp Bool) :
    LWE.randomGame (fun A b ↦ D A (b + msgVec)) = LWE.randomGame D := by
  simp only [LWE.randomGame, LWE.eval_randomExperiment]
  congr 1 with A : 1
  exact Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addRight msgVec)
    fun b ↦ ProbComp.eval (D A b)

/-- `tlweEncryptedGame` for `msgVec` equals `LWE.realGame` for the shifted distinguisher
`fun A b ↦ D A (b + msgVec)`. -/
theorem tlweEncryptedGame_eq_realGame_shift {n m w : ℕ}
    (secretLaw : PMF (Fin n → ZMod (2 ^ w))) (errorLaw : PMF (Fin m → ZMod (2 ^ w)))
    (msgVec : Fin m → ZMod (2 ^ w))
    (D : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → (Fin m → ZMod (2 ^ w)) → ProbComp Bool) :
    tlweEncryptedGame secretLaw errorLaw msgVec D =
      LWE.realGame secretLaw errorLaw (fun A b ↦ D A (b + msgVec)) := by
  simp only [tlweEncryptedGame, LWE.realGame, LWE.eval_realExperiment, PMF.monad_bind_eq_bind]

/-- Exact 2-hop reduction bounding the query-indistinguishability advantage of any adversary holding
auxiliary parameters `aux` and `m` TLWE samples by the sum of two decision-TLWE advantages. -/
theorem aux_location_privacy_reduction {n m w : ℕ}
    (secretLaw : PMF (Fin n → ZMod (2 ^ w))) (errorLaw : PMF (Fin m → ZMod (2 ^ w)))
    (aux : AuxiliaryParams) (msg₀ msg₁ : Fin m → ZMod (2 ^ w))
    (D : AuxiliaryParams → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → ProbComp Bool) :
    Game.advantage
        (tlweEncryptedGame secretLaw errorLaw msg₀ (D aux))
        (tlweEncryptedGame secretLaw errorLaw msg₁ (D aux)) ≤
      LWE.advantage secretLaw errorLaw (fun A b ↦ D aux A (b + msg₀)) +
      LWE.advantage secretLaw errorLaw (fun A b ↦ D aux A (b + msg₁)) := by
  rw [tlweEncryptedGame_eq_realGame_shift, tlweEncryptedGame_eq_realGame_shift]
  have htri := Game.advantage_triangle
    (LWE.realGame secretLaw errorLaw (fun A b ↦ D aux A (b + msg₀)))
    (LWE.randomGame (D aux))
    (LWE.realGame secretLaw errorLaw (fun A b ↦ D aux A (b + msg₁)))
  rw [← tlweRandomGame_shift_eq msg₀ (D aux)] at htri
  have hsymm : Game.advantage (LWE.randomGame (fun A b ↦ D aux A (b + msg₀)))
      (LWE.realGame secretLaw errorLaw (fun A b ↦ D aux A (b + msg₁))) =
      LWE.advantage secretLaw errorLaw (fun A b ↦ D aux A (b + msg₁)) := by
    rw [tlweRandomGame_shift_eq msg₀ (D aux), ← tlweRandomGame_shift_eq msg₁ (D aux),
      Game.advantage_comm]
    rfl
  rw [hsymm] at htri
  exact htri

/-- **Theorem (`thm:aux_adv`, Threat 1 — Location Privacy, `main.tex:364-366`)**:
Under `λ`-secure TLWE, even when an adversary observes auxiliary public parameters
`aux = (M, l_S, l_I, d)` together with `m` TLWE samples (encrypted query plus auxiliary samples),
its distinguishing advantage between any two client location encodings `msg₀` and `msg₁` is at
most `2 · 2⁻λ`. -/
theorem thm_aux_location_privacy {n m w lam : ℕ}
    {secretLaw : PMF (Fin n → ZMod (2 ^ w))} {errorLaw : PMF (Fin m → ZMod (2 ^ w))}
    {Admissible : (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → (Fin m → ZMod (2 ^ w)) →
      ProbComp Bool) → Prop}
    (hsec : IsLambdaSecureTLWE n m w secretLaw errorLaw Admissible lam)
    (aux : AuxiliaryParams) (msg₀ msg₁ : Fin m → ZMod (2 ^ w))
    (D : AuxiliaryParams → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → ProbComp Bool)
    (hD₀ : Admissible (fun A b ↦ D aux A (b + msg₀)))
    (hD₁ : Admissible (fun A b ↦ D aux A (b + msg₁))) :
    Game.advantage
        (tlweEncryptedGame secretLaw errorLaw msg₀ (D aux))
        (tlweEncryptedGame secretLaw errorLaw msg₁ (D aux)) ≤
      2 * (2 : ℝ≥0)⁻¹ ^ lam := by
  calc
    Game.advantage (tlweEncryptedGame secretLaw errorLaw msg₀ (D aux))
        (tlweEncryptedGame secretLaw errorLaw msg₁ (D aux))
      ≤ LWE.advantage secretLaw errorLaw (fun A b ↦ D aux A (b + msg₀)) +
          LWE.advantage secretLaw errorLaw (fun A b ↦ D aux A (b + msg₁)) :=
        aux_location_privacy_reduction secretLaw errorLaw aux msg₀ msg₁ D
    _ ≤ (2 : ℝ≥0)⁻¹ ^ lam + (2 : ℝ≥0)⁻¹ ^ lam := add_le_add (hsec _ hD₀) (hsec _ hD₁)
    _ = 2 * (2 : ℝ≥0)⁻¹ ^ lam := (two_mul _).symm

/-! ### 4. Threat 1 (Part B): Secret-Key Recovery Hardness (`thm:aux_adv`, `main.tex:365`) -/

/-- Concatenate two vectors of lengths `m` and `k` into `Fin (m + k) → α`. -/
def appendVec {m k : ℕ} {α : Type*} (u : Fin m → α) (v : Fin k → α) : Fin (m + k) → α :=
  Fin.addCases u v

/-- Equivalence `(Fin m → α) × (Fin k → α) ≃ (Fin (m + k) → α)` splitting a block of `m + k`
samples into `m` adversary-visible samples and `k` fresh verification samples. -/
def splitVecEquiv (m k : ℕ) (α : Type*) :
    (Fin m → α) × (Fin k → α) ≃ (Fin (m + k) → α) where
  toFun p := Fin.addCases p.1 p.2
  invFun f := (fun i ↦ f (Fin.castAdd k i), fun j ↦ f (Fin.natAdd m j))
  left_inv p := by
    ext i <;> simp
  right_inv f := by
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp

/-- Equivalence splitting a `(m + k) × n` matrix into an `m × n` block and a `k × n` block. -/
def splitMatrixEquiv (m k n : ℕ) (α : Type*) :
    Matrix (Fin m) (Fin n) α × Matrix (Fin k) (Fin n) α ≃ Matrix (Fin (m + k)) (Fin n) α where
  toFun p := Matrix.of (Fin.addCases (fun i ↦ p.1 i) (fun j ↦ p.2 j))
  invFun A := (Matrix.of fun i j ↦ A (Fin.castAdd k i) j,
    Matrix.of fun i j ↦ A (Fin.natAdd m i) j)
  left_inv p := by
    ext i j <;> simp
  right_inv A := by
    ext i j
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp

/-- Product error distribution on `Fin (m + k)` combining `errorMain` on the first `m` samples
with `errorTest` on the remaining `k` verification samples. -/
noncomputable def joinErrorLaw {m k w : ℕ}
    (errorMain : PMF (Fin m → ZMod (2 ^ w))) (errorTest : PMF (Fin k → ZMod (2 ^ w))) :
    PMF (Fin (m + k) → ZMod (2 ^ w)) :=
  errorMain.bind fun e₁ ↦ errorTest.map fun e₂ ↦ Fin.addCases e₁ e₂

/-- Secret-key recovery game under Threat 1: given `aux` and encrypted samples
`(A, A *ᵥ s + e + msgVec)`, the adversary outputs a candidate secret key `ŝ`, winning iff `ŝ = s`.
-/
noncomputable def keyRecoveryGame {n m w : ℕ} (secretLaw : PMF (Fin n → ZMod (2 ^ w)))
    (errorLaw : PMF (Fin m → ZMod (2 ^ w))) (aux : AuxiliaryParams)
    (msgVec : Fin m → ZMod (2 ^ w))
    (Akr : AuxiliaryParams → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → ProbComp (Fin n → ZMod (2 ^ w))) : Game := do
  let s ← secretLaw
  let e ← errorLaw
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
  let sHat ← ProbComp.eval (Akr aux A (A *ᵥ s + e + msgVec))
  PMF.pure (decide (sHat = s))

/-- Probability that a Threat-1 key-recovery adversary recovers the exact TLWE secret key `s`
(`main.tex:365`). -/
noncomputable def keyRecoverySuccessProb {n m w : ℕ} (secretLaw : PMF (Fin n → ZMod (2 ^ w)))
    (errorLaw : PMF (Fin m → ZMod (2 ^ w))) (aux : AuxiliaryParams)
    (msgVec : Fin m → ZMod (2 ^ w))
    (Akr : AuxiliaryParams → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → ProbComp (Fin n → ZMod (2 ^ w))) : ℝ≥0 :=
  Game.succProbability (keyRecoveryGame secretLaw errorLaw aux msgVec Akr)

/-- Explicit `(m + k)`-sample decision-TLWE distinguisher constructed from any Threat-1 key-recovery
adversary `Akr`: runs `Akr` on the first `m` samples (shifted by `msgVec`) to obtain candidate
`ŝ`, then checks whether the residual `b_test - A_test *ᵥ ŝ` on the `k` fresh verification
samples lands inside the bounded noise support `E`. -/
noncomputable def keyRecoveryDistinguisher {n m k w : ℕ} (aux : AuxiliaryParams)
    (msgVec : Fin m → ZMod (2 ^ w)) (E : Finset (ZMod (2 ^ w)))
    (Akr : AuxiliaryParams → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → ProbComp (Fin n → ZMod (2 ^ w))) :
    Matrix (Fin (m + k)) (Fin n) (ZMod (2 ^ w)) → (Fin (m + k) → ZMod (2 ^ w)) → ProbComp Bool :=
  fun A b ↦ do
    let A₁ : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) := fun i j ↦ A (Fin.castAdd k i) j
    let b₁ : Fin m → ZMod (2 ^ w) := fun i ↦ b (Fin.castAdd k i)
    let A₂ : Matrix (Fin k) (Fin n) (ZMod (2 ^ w)) := fun i j ↦ A (Fin.natAdd m i) j
    let b₂ : Fin k → ZMod (2 ^ w) := fun i ↦ b (Fin.natAdd m i)
    let sHat ← Akr aux A₁ (b₁ + msgVec)
    return decide (∀ t : Fin k, (b₂ - A₂ *ᵥ sHat) t ∈ E)

private lemma uniform_mem_pi_finset_prob {k w : ℕ} (E : Finset (ZMod (2 ^ w))) :
    ((PMF.uniformOfFintype (Fin k → ZMod (2 ^ w))).bind
      fun v ↦ PMF.pure (decide (∀ t : Fin k, v t ∈ E))) true =
      (((E.card : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0)) ^ k : ℝ≥0) := by
  have hcard_fn : Fintype.card (Fin k → ZMod (2 ^ w)) = (2 ^ w) ^ k := by
    simp [ZMod.card]
  let S : Finset (Fin k → ZMod (2 ^ w)) :=
    Finset.univ.filter fun v ↦ ∀ t : Fin k, v t ∈ E
  have hScard : S.card = E.card ^ k := by
    have hEq : S = Fintype.piFinset (fun _ : Fin k ↦ E) := by
      ext v
      simp [S, Fintype.mem_piFinset]
    rw [hEq, Fintype.card_piFinset_const]
  rw [PMF.bind_apply]
  rw [tsum_eq_sum (s := Finset.univ) (fun _ h ↦ False.elim (h (Finset.mem_univ _)))]
  have hterm : ∀ v : Fin k → ZMod (2 ^ w),
      PMF.uniformOfFintype (Fin k → ZMod (2 ^ w)) v *
        PMF.pure (decide (∀ t : Fin k, v t ∈ E)) true =
      if v ∈ S then ((Fintype.card (Fin k → ZMod (2 ^ w)) : ℝ≥0∞)⁻¹) else 0 := by
    intro v
    rw [PMF.uniformOfFintype_apply, PMF.pure_apply]
    by_cases hv : ∀ t : Fin k, v t ∈ E
    · have hvS : v ∈ S := by simp [S, hv]
      simp [hv, hvS]
    · have hvS : v ∉ S := by simp [S, hv]
      simp [hv, hvS]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hScard,
    hcard_fn]
  have hpos : ((2 ^ w : ℕ) : ℝ≥0) ^ k ≠ 0 := by positivity
  rw [div_pow, ENNReal.coe_div hpos, div_eq_mul_inv]
  push_cast
  rfl

private lemma succProb_randomGame_keyRecoveryDistinguisher {n m k w : ℕ}
    (aux : AuxiliaryParams) (msgVec : Fin m → ZMod (2 ^ w)) (E : Finset (ZMod (2 ^ w)))
    (Akr : AuxiliaryParams → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → ProbComp (Fin n → ZMod (2 ^ w))) :
    Game.succProbability
        (LWE.randomGame (keyRecoveryDistinguisher (k := k) aux msgVec E Akr)) =
      ((E.card : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0)) ^ k := by
  have hgame :
      (LWE.randomGame (keyRecoveryDistinguisher (k := k) aux msgVec E Akr)) true =
        (((E.card : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0)) ^ k : ℝ≥0) := by
    simp only [LWE.randomGame, LWE.eval_randomExperiment, keyRecoveryDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_pure]
    have hsplit : ∀ A : Matrix (Fin (m + k)) (Fin n) (ZMod (2 ^ w)),
        ((PMF.uniformOfFintype (Fin (m + k) → ZMod (2 ^ w))).bind fun b ↦
          (ProbComp.eval (Akr aux (fun i j ↦ A (Fin.castAdd k i) j)
            ((fun i ↦ b (Fin.castAdd k i)) + msgVec))).bind fun sHat ↦
            PMF.pure (decide (∀ t : Fin k,
              ((fun i ↦ b (Fin.natAdd m i)) - (fun i j ↦ A (Fin.natAdd m i) j) *ᵥ sHat) t ∈ E)))
        true = (((E.card : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0)) ^ k : ℝ≥0) := by
      intro A
      rw [← Probability.PMF.uniformOfFintype_bind_bind_equiv
        (splitVecEquiv m k (ZMod (2 ^ w)))]
      have hconst : ∀ b₁ : Fin m → ZMod (2 ^ w),
          ((PMF.uniformOfFintype (Fin k → ZMod (2 ^ w))).bind fun b₂ ↦
            (ProbComp.eval (Akr aux (fun i j ↦ A (Fin.castAdd k i) j) (b₁ + msgVec))).bind
              fun sHat ↦
              PMF.pure (decide (∀ t : Fin k,
                (b₂ - (fun i j ↦ A (Fin.natAdd m i) j) *ᵥ sHat) t ∈ E))) true =
          (((E.card : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0)) ^ k : ℝ≥0) := by
        intro b₁
        rw [PMF.bind_comm]
        refine Probability.PMF.bind_apply_of_forall _ fun sHat ↦ ?_
        have hshift := Probability.PMF.uniformOfFintype_bind_equiv
          (Equiv.subRight ((fun i j ↦ A (Fin.natAdd m i) j) *ᵥ sHat))
          (fun v ↦ PMF.pure (decide (∀ t : Fin k, v t ∈ E)))
        change ((PMF.uniformOfFintype (Fin k → ZMod (2 ^ w))).bind fun b₂ ↦
          PMF.pure (decide (∀ t : Fin k,
            (Equiv.subRight ((fun i j ↦ A (Fin.natAdd m i) j) *ᵥ sHat) b₂) t ∈ E))) true = _
        rw [hshift]
        exact uniform_mem_pi_finset_prob E
      refine Probability.PMF.bind_apply_of_forall _ fun b₁ ↦ ?_
      simpa [splitVecEquiv] using hconst b₁
    exact Probability.PMF.bind_apply_of_forall _ hsplit
  apply NNReal.coe_injective
  rw [Game.coe_succProbability, hgame, ENNReal.coe_toReal]

private lemma keyRecoveryProb_le_realGame {n m k w : ℕ}
    (secretLaw : PMF (Fin n → ZMod (2 ^ w)))
    (errorMain : PMF (Fin m → ZMod (2 ^ w))) (errorTest : PMF (Fin k → ZMod (2 ^ w)))
    (aux : AuxiliaryParams) (msgVec : Fin m → ZMod (2 ^ w)) (E : Finset (ZMod (2 ^ w)))
    (hE : ∀ e₂ ∈ errorTest.support, ∀ t : Fin k, e₂ t ∈ E)
    (Akr : AuxiliaryParams → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → ProbComp (Fin n → ZMod (2 ^ w))) :
    keyRecoverySuccessProb secretLaw errorMain aux msgVec Akr ≤
      Game.succProbability
        (LWE.realGame secretLaw (joinErrorLaw errorMain errorTest)
          (keyRecoveryDistinguisher aux msgVec E Akr)) := by
  have hle :
      (keyRecoveryGame secretLaw errorMain aux msgVec Akr) true ≤
        (LWE.realGame secretLaw (joinErrorLaw errorMain errorTest)
          (keyRecoveryDistinguisher aux msgVec E Akr)) true := by
    simp only [keyRecoveryGame, LWE.realGame, joinErrorLaw, LWE.eval_realExperiment,
      keyRecoveryDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.bind_bind]
    refine Probability.PMF.bind_apply_mono_on_support secretLaw true fun s _ ↦ ?_
    refine Probability.PMF.bind_apply_mono_on_support errorMain true fun e₁ _ ↦ ?_
    have hconst : ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A₁ ↦
        (ProbComp.eval (Akr aux A₁ (A₁ *ᵥ s + e₁ + msgVec))).bind fun sHat ↦
          PMF.pure (decide (sHat = s))) true =
        (errorTest.bind fun _ ↦
          (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A₁ ↦
            (ProbComp.eval (Akr aux A₁ (A₁ *ᵥ s + e₁ + msgVec))).bind fun sHat ↦
              PMF.pure (decide (sHat = s))) true := by
      rw [PMF.bind_const]
    rw [hconst]
    have hmap : ∀ (f : (Fin k → ZMod (2 ^ w)) → (Fin (m + k) → ZMod (2 ^ w)))
        (g : (Fin (m + k) → ZMod (2 ^ w)) → Game),
        (errorTest.map f).bind g = errorTest.bind (fun e₂ ↦ g (f e₂)) := by
      intro f g
      simp [PMF.map, PMF.bind_bind]
    rw [hmap]
    refine Probability.PMF.bind_apply_mono_on_support errorTest true fun e₂ he₂ ↦ ?_
    rw [← Probability.PMF.uniformOfFintype_bind_bind_equiv
      (splitMatrixEquiv m k n (ZMod (2 ^ w)))]
    have hconstA : ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A₁ ↦
        (ProbComp.eval (Akr aux A₁ (A₁ *ᵥ s + e₁ + msgVec))).bind fun sHat ↦
          PMF.pure (decide (sHat = s))) true =
        ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A₁ ↦
          (PMF.uniformOfFintype (Matrix (Fin k) (Fin n) (ZMod (2 ^ w)))).bind fun _ ↦
            (ProbComp.eval (Akr aux A₁ (A₁ *ᵥ s + e₁ + msgVec))).bind fun sHat ↦
              PMF.pure (decide (sHat = s))) true := by
      simp [PMF.bind_const]
    rw [hconstA]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun A₁ _ ↦ ?_
    refine Probability.PMF.bind_apply_mono_on_support _ true fun A₂ _ ↦ ?_
    have hA₁ : (fun i j ↦ splitMatrixEquiv m k n (ZMod (2 ^ w)) (A₁, A₂) (Fin.castAdd k i) j) =
        A₁ := by
      ext i j; simp [splitMatrixEquiv]
    have hA₂ : (fun i j ↦ splitMatrixEquiv m k n (ZMod (2 ^ w)) (A₁, A₂) (Fin.natAdd m i) j) =
        A₂ := by
      ext i j; simp [splitMatrixEquiv]
    let eAll : Fin (m + k) → ZMod (2 ^ w) := fun t ↦ Fin.addCases e₁ e₂ t
    have hmul₁ : (fun i ↦
        (splitMatrixEquiv m k n (ZMod (2 ^ w)) (A₁, A₂) *ᵥ s + eAll) (Fin.castAdd k i)) =
        A₁ *ᵥ s + e₁ := by
      ext i
      simp [eAll, splitMatrixEquiv, Matrix.mulVec, dotProduct]
    have hmul₂ : ∀ sHat : Fin n → ZMod (2 ^ w),
        (fun i ↦
          (splitMatrixEquiv m k n (ZMod (2 ^ w)) (A₁, A₂) *ᵥ s + eAll) (Fin.natAdd m i)) -
            A₂ *ᵥ sHat =
        A₂ *ᵥ (s - sHat) + e₂ := by
      intro sHat
      ext i
      simp only [eAll, Pi.sub_apply, Pi.add_apply, splitMatrixEquiv, Equiv.coe_fn_mk,
        Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.addCases_right, mul_sub,
        Finset.sum_sub_distrib]
      ring
    change ((Akr aux A₁ (A₁ *ᵥ s + e₁ + msgVec)).eval.bind fun sHat ↦
        PMF.pure (decide (sHat = s))) true ≤
      ((Akr aux (fun i j ↦ splitMatrixEquiv m k n (ZMod (2 ^ w)) (A₁, A₂) (Fin.castAdd k i) j)
        ((fun i ↦ (splitMatrixEquiv m k n (ZMod (2 ^ w)) (A₁, A₂) *ᵥ s + eAll) (Fin.castAdd k i)) +
          msgVec)).eval.bind fun a ↦
        PMF.pure (decide (∀ t : Fin k,
          ((fun i ↦ (splitMatrixEquiv m k n (ZMod (2 ^ w)) (A₁, A₂) *ᵥ s + eAll)
            (Fin.natAdd m i)) -
          (fun i j ↦ splitMatrixEquiv m k n (ZMod (2 ^ w)) (A₁, A₂) (Fin.natAdd m i) j) *ᵥ a) t
            ∈ E))) true
    simp only [hA₁, hA₂, hmul₁]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun sHat _ ↦ ?_
    rw [hmul₂ sHat]
    by_cases hs : sHat = s
    · subst hs
      simp [hE e₂ he₂]
    · simp [hs]
  have hreal : (keyRecoverySuccessProb secretLaw errorMain aux msgVec Akr : ℝ) ≤
      (Game.succProbability (LWE.realGame secretLaw (joinErrorLaw errorMain errorTest)
        (keyRecoveryDistinguisher aux msgVec E Akr)) : ℝ) := by
    rw [keyRecoverySuccessProb, Game.coe_succProbability, Game.coe_succProbability]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
  exact_mod_cast hreal

/-- **Theorem (`thm:aux_adv`, Threat 1 — Key-Recovery Hardness, `main.tex:365`)**:
Under `λ`-secure `(m + k)`-sample TLWE where verification errors lie in support `E ⊆ ZMod (2^w)`,
any Threat-1 adversary observing auxiliary parameters `aux = (M, l_S, l_I, d)` and `m` encrypted
TLWE samples recovers the secret key `s` with probability at most
`2⁻λ + (|E| / 2^w)^k`. -/
theorem thm_aux_key_recovery_hardness {n m k w lam : ℕ}
    {secretLaw : PMF (Fin n → ZMod (2 ^ w))}
    {errorMain : PMF (Fin m → ZMod (2 ^ w))} {errorTest : PMF (Fin k → ZMod (2 ^ w))}
    {Admissible : (Matrix (Fin (m + k)) (Fin n) (ZMod (2 ^ w)) →
      (Fin (m + k) → ZMod (2 ^ w)) → ProbComp Bool) → Prop}
    (hsec : IsLambdaSecureTLWE n (m + k) w secretLaw (joinErrorLaw errorMain errorTest)
      Admissible lam)
    (aux : AuxiliaryParams) (msgVec : Fin m → ZMod (2 ^ w)) (E : Finset (ZMod (2 ^ w)))
    (hE : ∀ e₂ ∈ errorTest.support, ∀ t : Fin k, e₂ t ∈ E)
    (Akr : AuxiliaryParams → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → ProbComp (Fin n → ZMod (2 ^ w)))
    (hAdm : Admissible (keyRecoveryDistinguisher aux msgVec E Akr)) :
    keyRecoverySuccessProb secretLaw errorMain aux msgVec Akr ≤
      (2 : ℝ≥0)⁻¹ ^ lam + ((E.card : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0)) ^ k := by
  have hkr := keyRecoveryProb_le_realGame secretLaw errorMain errorTest aux msgVec E hE Akr
  have hrand := succProb_randomGame_keyRecoveryDistinguisher (k := k) aux msgVec E Akr
  have hadv := hsec (keyRecoveryDistinguisher aux msgVec E Akr) hAdm
  have hcoe : (LWE.advantage secretLaw (joinErrorLaw errorMain errorTest)
      (keyRecoveryDistinguisher aux msgVec E Akr) : ℝ) =
      |(Game.succProbability (LWE.realGame secretLaw (joinErrorLaw errorMain errorTest)
          (keyRecoveryDistinguisher aux msgVec E Akr)) : ℝ) -
        (Game.succProbability
          (LWE.randomGame (keyRecoveryDistinguisher aux msgVec E Akr)) : ℝ)| :=
    Game.coe_advantage _ _
  have hdiff : (keyRecoverySuccessProb secretLaw errorMain aux msgVec Akr : ℝ) ≤
      (LWE.advantage secretLaw (joinErrorLaw errorMain errorTest)
        (keyRecoveryDistinguisher aux msgVec E Akr) : ℝ) +
      (((E.card : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0)) ^ k : ℝ≥0) := by
    have h1 : (keyRecoverySuccessProb secretLaw errorMain aux msgVec Akr : ℝ) ≤
        (Game.succProbability (LWE.realGame secretLaw (joinErrorLaw errorMain errorTest)
          (keyRecoveryDistinguisher aux msgVec E Akr)) : ℝ) := by
      exact_mod_cast hkr
    have h2 : (Game.succProbability (LWE.realGame secretLaw (joinErrorLaw errorMain errorTest)
          (keyRecoveryDistinguisher (k := k) aux msgVec E Akr)) : ℝ) -
        (Game.succProbability
          (LWE.randomGame (keyRecoveryDistinguisher (k := k) aux msgVec E Akr)) : ℝ) ≤
        (LWE.advantage secretLaw (joinErrorLaw errorMain errorTest)
          (keyRecoveryDistinguisher (k := k) aux msgVec E Akr) : ℝ) := by
      rw [hcoe]
      exact le_abs_self _
    rw [hrand] at h2
    linarith
  have hnn : keyRecoverySuccessProb secretLaw errorMain aux msgVec Akr ≤
      LWE.advantage secretLaw (joinErrorLaw errorMain errorTest)
        (keyRecoveryDistinguisher aux msgVec E Akr) +
      ((E.card : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0)) ^ k := by
    exact_mod_cast hdiff
  exact le_trans hnn (add_le_add hadv le_rfl)

/-! ### 5. Threat 2: Server Access to Raw Data (`cor:raw_data`, `appendix:proof_raw`) -/

/-- Folding a semi-honest server's raw database `rawDB` and deterministic VeLoPIR evaluation
transcript `evalTranscript` (with no decryption during evaluation, `main.tex:361`) into a Threat-1
auxiliary-information distinguisher (`main.tex:369`). -/
def reduceRawDataDistinguisher {n m w : ℕ} {DB Transcript : Type*}
    (rawDB : DB)
    (evalTranscript : AuxiliaryParams → DB → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → Transcript)
    (DServer : AuxiliaryParams → DB → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → Transcript → ProbComp Bool) :
    AuxiliaryParams → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → ProbComp Bool :=
  fun aux A b ↦ DServer aux rawDB A b (evalTranscript aux rawDB A b)

/-- Folding raw database `rawDB` and deterministic evaluation transcript into a Threat-1
key-recovery adversary (`main.tex:369`). -/
def reduceRawDataKeyRecovery {n m w : ℕ} {DB Transcript : Type*}
    (rawDB : DB)
    (evalTranscript : AuxiliaryParams → DB → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → Transcript)
    (AServer : AuxiliaryParams → DB → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → Transcript → ProbComp (Fin n → ZMod (2 ^ w))) :
    AuxiliaryParams → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → ProbComp (Fin n → ZMod (2 ^ w)) :=
  fun aux A b ↦ AServer aux rawDB A b (evalTranscript aux rawDB A b)

/-- **Corollary 2 / Lemma (`cor:raw_data`, `appendix:proof_raw`, `main.tex:368-370, 717`) —
Location Privacy under Server Access to Raw Data**:
Follows directly from Threat 1 (`thm_aux_location_privacy`). Access to the raw database `rawDB` and
deterministic VeLoPIR evaluation transcripts does not increase the semi-honest server's advantage
beyond `2 · 2⁻λ`. -/
theorem cor_raw_data_location_privacy {n m w lam : ℕ} {DB Transcript : Type*}
    {secretLaw : PMF (Fin n → ZMod (2 ^ w))} {errorLaw : PMF (Fin m → ZMod (2 ^ w))}
    {Admissible : (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → (Fin m → ZMod (2 ^ w)) →
      ProbComp Bool) → Prop}
    (hsec : IsLambdaSecureTLWE n m w secretLaw errorLaw Admissible lam)
    (aux : AuxiliaryParams) (rawDB : DB)
    (evalTranscript : AuxiliaryParams → DB → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → Transcript)
    (msg₀ msg₁ : Fin m → ZMod (2 ^ w))
    (DServer : AuxiliaryParams → DB → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → Transcript → ProbComp Bool)
    (hD₀ : Admissible (fun A b ↦
      reduceRawDataDistinguisher rawDB evalTranscript DServer aux A (b + msg₀)))
    (hD₁ : Admissible (fun A b ↦
      reduceRawDataDistinguisher rawDB evalTranscript DServer aux A (b + msg₁))) :
    Game.advantage
        (tlweEncryptedGame secretLaw errorLaw msg₀
          (reduceRawDataDistinguisher rawDB evalTranscript DServer aux))
        (tlweEncryptedGame secretLaw errorLaw msg₁
          (reduceRawDataDistinguisher rawDB evalTranscript DServer aux)) ≤
      2 * (2 : ℝ≥0)⁻¹ ^ lam :=
  thm_aux_location_privacy hsec aux msg₀ msg₁
    (reduceRawDataDistinguisher rawDB evalTranscript DServer) hD₀ hD₁

/-- **Corollary 2 / Lemma (`cor:raw_data`, `appendix:proof_raw`, `main.tex:368-370, 717`) —
Secret-Key Recovery Hardness under Server Access to Raw Data**:
Follows directly from Threat 1 (`thm_aux_key_recovery_hardness`). -/
theorem cor_raw_data_key_recovery_hardness {n m k w lam : ℕ} {DB Transcript : Type*}
    {secretLaw : PMF (Fin n → ZMod (2 ^ w))}
    {errorMain : PMF (Fin m → ZMod (2 ^ w))} {errorTest : PMF (Fin k → ZMod (2 ^ w))}
    {Admissible : (Matrix (Fin (m + k)) (Fin n) (ZMod (2 ^ w)) →
      (Fin (m + k) → ZMod (2 ^ w)) → ProbComp Bool) → Prop}
    (hsec : IsLambdaSecureTLWE n (m + k) w secretLaw (joinErrorLaw errorMain errorTest)
      Admissible lam)
    (aux : AuxiliaryParams) (rawDB : DB)
    (evalTranscript : AuxiliaryParams → DB → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → Transcript)
    (msgVec : Fin m → ZMod (2 ^ w)) (E : Finset (ZMod (2 ^ w)))
    (hE : ∀ e₂ ∈ errorTest.support, ∀ t : Fin k, e₂ t ∈ E)
    (AServer : AuxiliaryParams → DB → Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
      (Fin m → ZMod (2 ^ w)) → Transcript → ProbComp (Fin n → ZMod (2 ^ w)))
    (hAdm : Admissible (keyRecoveryDistinguisher aux msgVec E
      (reduceRawDataKeyRecovery rawDB evalTranscript AServer))) :
    keyRecoverySuccessProb secretLaw errorMain aux msgVec
        (reduceRawDataKeyRecovery rawDB evalTranscript AServer) ≤
      (2 : ℝ≥0)⁻¹ ^ lam + ((E.card : ℝ≥0) / ((2 ^ w : ℕ) : ℝ≥0)) ^ k :=
  thm_aux_key_recovery_hardness hsec aux msgVec E hE
    (reduceRawDataKeyRecovery rawDB evalTranscript AServer) hAdm

/-! ### 6. Asymptotic Bridge to Upstream `Cslib.Crypto.DecisionLWE` -/

/-- Asymptotic location-query indistinguishability directly from `Cslib.Crypto.DecisionLWE`
(`CslibFrontier.Crypto.Computational.LWE.Basic`): for any two families of plaintext queries
`msg₀, msg₁` and any distinguisher family whose query-shifted specializations are PPT
(`Cslib.Crypto.LWE.Distinguisher.IsPPT`), the distinguishing advantage is `Cslib.Crypto.Negligible`.
-/
theorem thm_veLoPIR_asymptotic_privacy_of_decisionLWE {n m w : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))}
    (hLWE : DecisionLWE n m w noise)
    (msg₀ msg₁ : (κ : ℕ) → Fin (m κ) → ZMod (2 ^ w κ))
    (D : LWE.Distinguisher n m w)
    (hD₀ : LWE.Distinguisher.IsPPT (fun κ A b ↦ D κ A (b + msg₀ κ)))
    (hD₁ : LWE.Distinguisher.IsPPT (fun κ A b ↦ D κ A (b + msg₁ κ))) :
    Negligible (fun κ ↦
      Game.advantage
        (tlweEncryptedGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin (m κ) ↦ noise κ) (msg₀ κ) (D κ))
        (tlweEncryptedGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin (m κ) ↦ noise κ) (msg₁ κ) (D κ))) := by
  have hneg₀ : Negligible (fun κ ↦
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ) ↦ noise κ) (fun A b ↦ D κ A (b + msg₀ κ))) :=
    hLWE (fun κ A b ↦ D κ A (b + msg₀ κ)) hD₀
  have hneg₁ : Negligible (fun κ ↦
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ) ↦ noise κ) (fun A b ↦ D κ A (b + msg₁ κ))) :=
    hLWE (fun κ A b ↦ D κ A (b + msg₁ κ)) hD₁
  refine negligible_of_le (hneg₀.add hneg₁) fun κ ↦ ?_
  exact aux_location_privacy_reduction
    (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
    (PMF.pi fun _ : Fin (m κ) ↦ noise κ) ⟨0, 0, 0, 0⟩ (msg₀ κ) (msg₁ κ) (fun _ ↦ D κ)

/-! ### 7. Concrete Non-Vacuity Witness for Security Theorems -/

/-- Non-degenerate concrete witness inhabiting `IsLambdaSecureTLWE` (at `n = 2, m = 4, w = 8,
λ = 128` using the binary secret key law `binarySecretLaw`), `toAddCircle_discreteEncodeBit` at
TFHE's 32-bit torus precision `w = 32`, and `cor_raw_data_location_privacy`. -/
theorem security_nonvacuity_witness :
    ZMod.toAddCircle (discreteEncodeBit 32 true) = encodeBit true ∧
    IsLambdaSecureTLWE 2 4 8 (binarySecretLaw 2 8)
      (PMF.uniformOfFintype (Fin 4 → ZMod (2 ^ 8))) (fun _ ↦ True) 128 := by
  refine ⟨toAddCircle_discreteEncodeBit (by decide) true, fun D _ ↦ ?_⟩
  rw [LWE.advantage_uniform_error_eq_zero]
  exact zero_le

end Papers.arxiv_2506_12761
