module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marija Mikic, Mihajlo Srbakoski, Strahinja
   Praska, "Post-Quantum Stealth Address Protocols", arXiv:2501.13733,
   https://arxiv.org/abs/2501.13733. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Computational.LWE.Module
public import Papers.arxiv_2501_13733.Kyber

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sections 4 and 5.3–5.5: Post-Quantum Stealth Address Protocols (MLWE, RLWE, and LWE SAP)

Formalization of the general Stealth Address Protocol workflow with view tags and viewing keys
(Section 4, `main.tex:205-251`) and the three post-quantum stealth address protocols introduced
by Mikić, Srbakoski, and Praška (`arXiv:2501.13733`):

* **Module-LWE Stealth Address Protocol (MLWE SAP)** (Section 5.3, `main.tex:462-504`), built over
  Kyber's Module-LWE ring `R_q^k` and `Kyber.CCA`.
* **Ring-LWE Stealth Address Protocol (RLWE SAP)** (Section 5.4, `main.tex:506-517`), built over
  `R_q = ℤ_q[x] / (x^n + 1)` and an underlying KEM (such as NewHope KEM).
* **LWE Stealth Address Protocol (LWE SAP)** (Section 5.5, `main.tex:518-529`), built over `ℤ_q^d`
  and an underlying KEM (such as FrodoKEM).

## Main definitions

* `StealthAnnouncement`: ephemeral public key `R` paired with its view tag (`main.tex:242, 479`).
* `MLWESAPMetaAddress`, `MLWESAPRecipientKeys`, `mlweSAPStealthPK`, `mlweSAPStealthSK`,
  `mlweSAPNoise`, `mlweSAPScanViewKey`: the 10-step MLWE SAP construction (`main.tex:468-497`).
* `rlweSAPStealthPK`, `rlweSAPStealthSK`, `rlweSAPScanViewKey`: the RLWE SAP construction
  (`main.tex:506-517`).
* `lweSAPStealthPK`, `lweSAPStealthSK`, `lweSAPScanViewKey`: the LWE SAP construction
  (`main.tex:518-529`).

## Main results

* `viewTag_false_positive_rate`, `viewTag_one_byte_false_positive_rate`: uniform view-tag
  collision probability `1 / 2^{8b}` (and `1 / 256` for 1-byte tags, `main.tex:62, 238-242`).
* `mlweSAP_key_consistency` (`main.tex:495-497`): exact identity
  `P = XOF(ρ_K) · XOF(S) + Decompress_q(t_K, d_t) = XOF(ρ_K) · p + e_1`.
* `mlweSAP_noise_bound`: for an honest Kyber spending key with `e_K ← B_η^k`, the effective error
  `e_1` satisfies `‖e_1‖_∞ ≤ η + ⌈q / 2^{d_t + 1}⌋`.
* `mlweSAP_deterministic_correctness`, `mlweSAP_prob_correctness`: deterministic and
  `(1 - δ)`-probabilistic end-to-end correctness of MLWE SAP (including view-tag matching,
  viewing-key derivation without `k`, and private-key consistency) from any `(1 - δ)`-correct KEM.
* `rlweSAP_key_consistency`, `rlweSAP_prob_correctness`, `rlweSAP_eq_mlweSAP_rank_one`: key
  consistency, `(1 - δ)`-correctness, and rank-`1` specialization of RLWE SAP.
* `lweSAP_key_consistency`, `lweSAP_prob_correctness`: key consistency and `(1 - δ)`-correctness
  of LWE SAP.
* `witness_mlweSAP_kyber512_end_to_end`: concrete non-degenerate end-to-end Kyber512 MLWE SAP
  witness with explicit `‖e_1‖_∞ ≤ 5` noise bound.
-/

public section

namespace Papers.arxiv_2501_13733

open Cslib Cslib.Crypto Cslib.Probability
open scoped _root_.Matrix ENNReal NNReal

/-! ### Section 4: Announcements, View Tags, and Viewing Keys (`main.tex:205-251`) -/

/-- A published stealth-address announcement `(R, tag)` posted to the ephemeral public key registry
(Section 4.1, `main.tex:242, 479`). -/
@[ext] structure StealthAnnouncement (CT Tag : Type) where
  /-- Ephemeral public key / KEM ciphertext `R`. -/
  ephemeralPK : CT
  /-- View tag derived from the shared secret `S` (e.g., 1 byte or full `hash(S)`). -/
  viewTag : Tag
  deriving DecidableEq

/-- **View-tag false-positive rate** (`main.tex:62, 238-242, 568`): for an independent uniform
`b`-byte view tag in `Fin (2 ^ (8 * b))`, the probability of matching a fixed target tag is
`1 / 2^{8b}`. -/
theorem viewTag_false_positive_rate (b : ℕ) (target : Fin (2 ^ (8 * b))) :
    ((ProbComp.eval (ProbComp.uniform (Fin (2 ^ (8 * b))))).toOuterMeasure {target}).toReal =
      ((2 : ℝ) ^ (8 * b))⁻¹ := by
  rw [PMF.toOuterMeasure_apply_singleton, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
    Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_cast

/-- One-byte view tag specialization (`main.tex:62`):
false-positive match probability is `1 / 256`. -/
theorem viewTag_one_byte_false_positive_rate (target : Fin (2 ^ (8 * 1))) :
    ((ProbComp.eval (ProbComp.uniform (Fin (2 ^ (8 * 1))))).toOuterMeasure {target}).toReal =
      1 / 256 := by
  rw [viewTag_false_positive_rate 1 target]
  norm_num

/-! ### Section 5.3: Module-LWE Stealth Address Protocol (`main.tex:462-504`) -/

/-- Recipient stealth meta-address `M = (K, V)` for MLWE SAP (Step 2, `main.tex:470`), where
`K = (t_K, ρ_K)` is the spending public key and `V` is the viewing KEM public key. -/
@[ext] structure MLWESAPMetaAddress (P : KyberParams) (Seed ViewPK : Type) where
  /-- Spending public key `K = (t_K, ρ_K)`. -/
  spendingPK : KyberSeededPK P Seed
  /-- Viewing public key `V` (used for KEM encapsulation). -/
  viewingPK : ViewPK

/-- Full recipient key bundle for MLWE SAP (Step 1, `main.tex:469`): spending secret key `k`,
spending fallback seed `z_k`, viewing KEM secret key `viewingSK = (v, z_v, V)`, and published
meta-address `M = (K, V)`. -/
@[ext] structure MLWESAPRecipientKeys (P : KyberParams) (Seed ViewPK ViewSK : Type) where
  /-- Spending secret key `k ∈ R_q^k`. -/
  spendingSK : KyberCPASecretKey P
  /-- Spending fallback seed `z_k`. -/
  spendingFallback : Seed
  /-- Viewing KEM secret key `(v, z_v, V)`. -/
  viewingSK : ViewSK
  /-- Published stealth meta-address `M = (K, V)`. -/
  metaAddress : MLWESAPMetaAddress P Seed ViewPK

/-- **MLWE SAP Step 5** (`main.tex:478`): stealth address public key computed from spending public
key `K = (t_K, ρ_K)` and shared secret `S`:
`P = XOF(ρ_K) · XOF(S) + Decompress_q(t_K, d_t)`. -/
def mlweSAPStealthPK (P : KyberParams) {Seed Shared : Type}
    (xofA : Seed → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (xofS : Shared → Fin P.k → Fin P.n → ZMod P.q)
    (K : KyberSeededPK P Seed) (S : Shared) : Fin P.k → Fin P.n → ZMod P.q :=
  moduleSISMap (xofA K.rho) (xofS S) + decompressVec P.q P.dt K.t

/-- **MLWE SAP Step 10** (`main.tex:492`): stealth address private key derived by the recipient:
`p = k + XOF(S)`. -/
def mlweSAPStealthSK {P : KyberParams} {Shared : Type}
    (k : KyberCPASecretKey P) (xofS : Shared → Fin P.k → Fin P.n → ZMod P.q) (S : Shared) :
    Fin P.k → Fin P.n → ZMod P.q :=
  k + xofS S

/-- **MLWE SAP effective noise term** (`main.tex:497`):
`e_1 = Decompress_q(t_K, d_t) - XOF(ρ_K) · k`. -/
def mlweSAPNoise (P : KyberParams) {Seed : Type}
    (xofA : Seed → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (K : KyberSeededPK P Seed) (k : KyberCPASecretKey P) : Fin P.k → Fin P.n → ZMod P.q :=
  decompressVec P.q P.dt K.t - moduleSISMap (xofA K.rho) k

/-- **MLWE SAP Steps 8–9 (Viewing-Key Scanner)** (`main.tex:481-489`): using ONLY the public
spending key `K`, the viewing secret key `viewingSK`, and an announcement `(R, tag)`, decapsulates
`S'`, checks the view tag, and derives the stealth public key `P'`. Notice that the spending
secret key `k` is not an input (Section 4.2, `main.tex:246, 495`). -/
def mlweSAPScanViewKey (P : KyberParams) {Seed ViewPK ViewSK CT Shared Tag : Type}
    [DecidableEq Tag]
    (E : KEM ViewPK ViewSK CT Shared)
    (xofA : Seed → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (xofS : Shared → Fin P.k → Fin P.n → ZMod P.q)
    (viewTagOf : Shared → Tag)
    (K : KyberSeededPK P Seed) (viewingSK : ViewSK) (ann : StealthAnnouncement CT Tag) :
    Option (Fin P.k → Fin P.n → ZMod P.q) :=
  match E.decaps viewingSK ann.ephemeralPK with
  | none => none
  | some S' =>
    if viewTagOf S' = ann.viewTag then
      some (mlweSAPStealthPK P xofA xofS K S')
    else
      none

/-- **MLWE SAP Key-Pair Consistency Identity** (`main.tex:495-497`):
`P = XOF(ρ_K) · XOF(S) + Decompress_q(t_K, d_t) = XOF(ρ_K) · p + e_1`, where `p = k + XOF(S)`
and `e_1 = Decompress_q(t_K, d_t) - XOF(ρ_K) · k`. -/
theorem mlweSAP_key_consistency (P : KyberParams) {Seed Shared : Type}
    (xofA : Seed → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (xofS : Shared → Fin P.k → Fin P.n → ZMod P.q)
    (K : KyberSeededPK P Seed) (k : KyberCPASecretKey P) (S : Shared) :
    mlweSAPStealthPK P xofA xofS K S =
      moduleSISMap (xofA K.rho) (mlweSAPStealthSK k xofS S) + mlweSAPNoise P xofA K k := by
  simp only [mlweSAPStealthPK, mlweSAPStealthSK, mlweSAPNoise, moduleSISMap_add]
  abel

/-- The derived stealth address public key `P` is a Module-LWE sample
`Cslib.Crypto.ModuleLWE.sample (XOF(ρ_K)) p e_1` under secret `p = k + XOF(S)` and noise `e_1`. -/
theorem mlweSAP_stealthPK_eq_moduleLWESample (P : KyberParams) {Seed Shared : Type}
    (xofA : Seed → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (xofS : Shared → Fin P.k → Fin P.n → ZMod P.q)
    (K : KyberSeededPK P Seed) (k : KyberCPASecretKey P) (S : Shared) :
    mlweSAPStealthPK P xofA xofS K S =
      ModuleLWE.sample (xofA K.rho) (mlweSAPStealthSK k xofS S) (mlweSAPNoise P xofA K k) := by
  rw [mlweSAP_key_consistency P xofA xofS K k S, ModuleLWE.sample]

/-- **MLWE SAP Effective Noise Bound** (`main.tex:497` + Theorem 1): for an honestly generated
spending public key `K = { t := Compress_q(A_K · k + e_K, d_t), rho := rho }` with
`e_K ∈ supp(B_η^k)`, the effective noise satisfies `e_1 = e_K + c_t` and
`‖e_1‖_∞ ≤ η + ⌈q / 2^{d_t + 1}⌋`. -/
theorem mlweSAP_noise_bound (P : KyberParams) [NeZero P.q] {Seed : Type}
    (xofA : Seed → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (rho : Seed) (k eK : Fin P.k → Fin P.n → ZMod P.q)
    (heK : eK ∈ (ProbComp.eval (centeredBinomialVec P.k P.n P.q P.η)).support) :
    let K : KyberSeededPK P Seed :=
      { t := compressVec P.q P.dt (moduleSISMap (xofA rho) k + eK), rho := rho }
    mlweSAPNoise P xofA K k = eK + kyberCtError P (xofA rho) k eK ∧
    (polyVecInfNorm (mlweSAPNoise P xofA K k) : ℤ) ≤
      (P.η : ℤ) + roundNearest ((P.q : ℚ) / (2 ^ (P.dt + 1) : ℕ)) := by
  intro K
  have hdecomp : mlweSAPNoise P xofA K k = eK + kyberCtError P (xofA rho) k eK := by
    simp only [mlweSAPNoise, K, decompressVec_compressVec_eq_add_kyberCtError]
    abel
  refine ⟨hdecomp, ?_⟩
  rw [hdecomp]
  have htri : (polyVecInfNorm (eK + kyberCtError P (xofA rho) k eK) : ℤ) ≤
      (polyVecInfNorm eK : ℤ) + (polyVecInfNorm (kyberCtError P (xofA rho) k eK) : ℤ) := by
    exact_mod_cast polyVecInfNorm_add_le eK (kyberCtError P (xofA rho) k eK)
  have heK_le : (polyVecInfNorm eK : ℤ) ≤ P.η := by
    exact_mod_cast polyVecInfNorm_le_of_mem_support_centeredBinomialVec heK
  have hct_le : (polyVecInfNorm (kyberCtError P (xofA rho) k eK) : ℤ) ≤
      roundNearest ((P.q : ℚ) / (2 ^ (P.dt + 1) : ℕ)) :=
    polyVecInfNorm_kyberCtError_le P (xofA rho) k eK
  linarith

/-- **MLWE SAP Deterministic End-to-End Correctness** (Steps 4–10, `main.tex:472-497`): whenever
KEM decapsulation recovers the sender's shared secret `S`, the view-tag check passes, the
viewing-key scanner derives the exact sender stealth public key `P`, and the recipient's derived
stealth private key `p = k + XOF(S)` satisfies `P = XOF(ρ_K) · p + e_1`. -/
theorem mlweSAP_deterministic_correctness (P : KyberParams)
    {Seed ViewPK ViewSK CT Shared Tag : Type} [DecidableEq Tag]
    (E : KEM ViewPK ViewSK CT Shared)
    (xofA : Seed → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (xofS : Shared → Fin P.k → Fin P.n → ZMod P.q)
    (viewTagOf : Shared → Tag)
    (rk : MLWESAPRecipientKeys P Seed ViewPK ViewSK)
    (R : CT) (S : Shared)
    (hdec : E.decaps rk.viewingSK R = some S) :
    let ann : StealthAnnouncement CT Tag := ⟨R, viewTagOf S⟩
    let stealthPK := mlweSAPStealthPK P xofA xofS rk.metaAddress.spendingPK S
    let stealthSK := mlweSAPStealthSK rk.spendingSK xofS S
    mlweSAPScanViewKey P E xofA xofS viewTagOf rk.metaAddress.spendingPK rk.viewingSK ann =
      some stealthPK ∧
    stealthPK =
      moduleSISMap (xofA rk.metaAddress.spendingPK.rho) stealthSK +
        mlweSAPNoise P xofA rk.metaAddress.spendingPK rk.spendingSK := by
  refine ⟨?_, mlweSAP_key_consistency P xofA xofS rk.metaAddress.spendingPK rk.spendingSK S⟩
  simp [mlweSAPScanViewKey, hdec]

private lemma kem_prob_correctness_lift {ViewPK ViewSK CT Shared : Type} [DecidableEq Shared]
    (E : KEM ViewPK ViewSK CT Shared) {δ : ℝ} (hE : KEMOneMinusDeltaCorrect E δ)
    (pred : ViewPK → ViewSK → CT → Shared → Prop)
    [∀ V vsk R S, Decidable (pred V vsk R S)]
    (hdet : ∀ V vsk R S, E.decaps vsk R = some S → pred V vsk R S) :
    let exp : ProbComp Bool := do
      let (V, vsk) ← E.keyGen
      let (R, S) ← E.encaps V
      return decide (pred V vsk R S)
    (1 : ℝ) - δ ≤ ((ProbComp.eval exp).toOuterMeasure {true}).toReal := by
  intro exp
  refine (le_kemSuccessProb_of_oneMinusDeltaCorrect hE).trans ?_
  refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_
  simp only [exp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum (Pi.le_def.2 fun ⟨V, vsk⟩ => mul_le_mul_of_nonneg_left ?_ zero_le)
  refine tsum_le_tsum (Pi.le_def.2 fun ⟨R, S⟩ => mul_le_mul_of_nonneg_left ?_ zero_le)
  by_cases hdec : E.decaps vsk R = some S
  · have ht : decide (pred V vsk R S) = true := decide_eq_true (hdet V vsk R S hdec)
    simp [hdec, ht]
  · simp [hdec]

/-- **MLWE SAP Probabilistic `(1 - δ)`-Correctness** (`main.tex:460, 468-497`): if the underlying
viewing KEM `E` is `(1 - δ)`-correct, then for any spending key pair `(K, k)`, the full MLWE SAP
interaction (encapsulation, view-tag match, viewing-key stealth public key recovery, and stealth
private key consistency) succeeds with probability at least `1 - δ`. -/
theorem mlweSAP_prob_correctness (P : KyberParams)
    {Seed ViewPK ViewSK CT Shared Tag : Type} [DecidableEq Shared] [DecidableEq Tag]
    (E : KEM ViewPK ViewSK CT Shared) {δ : ℝ}
    (hE : KEMOneMinusDeltaCorrect E δ)
    (xofA : Seed → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (xofS : Shared → Fin P.k → Fin P.n → ZMod P.q)
    (viewTagOf : Shared → Tag)
    (K : KyberSeededPK P Seed) (k : KyberCPASecretKey P) :
    let exp : ProbComp Bool := do
      let (V, vsk) ← E.keyGen
      let (R, S) ← E.encaps V
      let ann : StealthAnnouncement CT Tag := ⟨R, viewTagOf S⟩
      let stealthPK := mlweSAPStealthPK P xofA xofS K S
      let stealthSK := mlweSAPStealthSK k xofS S
      return decide (
        mlweSAPScanViewKey P E xofA xofS viewTagOf K vsk ann = some stealthPK ∧
        stealthPK = moduleSISMap (xofA K.rho) stealthSK + mlweSAPNoise P xofA K k)
    (1 : ℝ) - δ ≤ ((ProbComp.eval exp).toOuterMeasure {true}).toReal :=
  kem_prob_correctness_lift E hE
    (fun _ vsk R S =>
      mlweSAPScanViewKey P E xofA xofS viewTagOf K vsk ⟨R, viewTagOf S⟩ =
        some (mlweSAPStealthPK P xofA xofS K S) ∧
      mlweSAPStealthPK P xofA xofS K S =
        moduleSISMap (xofA K.rho) (mlweSAPStealthSK k xofS S) + mlweSAPNoise P xofA K k)
    (fun V vsk R S hdec =>
      mlweSAP_deterministic_correctness P E xofA xofS viewTagOf ⟨k, K.rho, vsk, ⟨K, V⟩⟩ R S hdec)

/-! ### Section 5.4: Ring-LWE Stealth Address Protocol (`main.tex:506-517`) -/

/-- **RLWE SAP stealth address public key** (`main.tex:514`): given public ring element `A ∈ R_q`,
spending public key `t_K = A · k + e_1 ∈ R_q`, and shared secret `S`, computes
`P = A · XOF(S) + t_K`. -/
def rlweSAPStealthPK {n q : ℕ} {Shared : Type}
    (A tK : Fin n → ZMod q) (xofS : Shared → Fin n → ZMod q) (S : Shared) : Fin n → ZMod q :=
  negacyclicMul A (xofS S) + tK

/-- **RLWE SAP stealth address private key** (`main.tex:516`): `p = k + XOF(S) ∈ R_q`. -/
def rlweSAPStealthSK {n q : ℕ} {Shared : Type}
    (k : Fin n → ZMod q) (xofS : Shared → Fin n → ZMod q) (S : Shared) : Fin n → ZMod q :=
  k + xofS S

/-- **RLWE SAP viewing-key scanner** (`main.tex:510-516`): decapsulates `S'` with viewing key,
checks view tag, and derives `P' = A · XOF(S') + t_K` without accessing `k`. -/
def rlweSAPScanViewKey {n q : ℕ} {ViewPK ViewSK CT Shared Tag : Type} [DecidableEq Tag]
    (E : KEM ViewPK ViewSK CT Shared)
    (A tK : Fin n → ZMod q) (xofS : Shared → Fin n → ZMod q) (viewTagOf : Shared → Tag)
    (viewingSK : ViewSK) (ann : StealthAnnouncement CT Tag) : Option (Fin n → ZMod q) :=
  match E.decaps viewingSK ann.ephemeralPK with
  | none => none
  | some S' =>
    if viewTagOf S' = ann.viewTag then some (rlweSAPStealthPK A tK xofS S') else none

/-- **RLWE SAP Key-Pair Consistency Identity** (`main.tex:514, 516`): when `t_K = A · k + e_1`,
`P = A · XOF(S) + t_K = A · (k + XOF(S)) + e_1 = A · p + e_1`. -/
theorem rlweSAP_key_consistency {n q : ℕ} {Shared : Type}
    (A k e₁ : Fin n → ZMod q) (xofS : Shared → Fin n → ZMod q) (S : Shared) :
    rlweSAPStealthPK A (negacyclicMul A k + e₁) xofS S =
      negacyclicMul A (rlweSAPStealthSK k xofS S) + e₁ := by
  simp only [rlweSAPStealthPK, rlweSAPStealthSK, negacyclicMul_add]
  abel

/-- **RLWE SAP is the rank-`1` specialization of uncompressed MLWE SAP**: embedding `A, k, e₁`
into `k = 1` module matrices and vectors matches `moduleSISMap`. -/
theorem rlweSAP_eq_moduleSISMap_rank_one {n q : ℕ} {Shared : Type}
    (A k e₁ : Fin n → ZMod q) (xofS : Shared → Fin n → ZMod q) (S : Shared) :
    rlweSAPStealthPK A (negacyclicMul A k + e₁) xofS S =
      (moduleSISMap (Matrix.of fun (_ _ : Fin 1) => A)
        (fun _ : Fin 1 => rlweSAPStealthSK k xofS S) + fun _ : Fin 1 => e₁) 0 := by
  rw [rlweSAP_key_consistency]
  simp [moduleSISMap]

/-- **RLWE SAP Probabilistic `(1 - δ)`-Correctness** (`main.tex:506-517`): for any `(1 - δ)`-correct
underlying KEM (such as NewHope KEM), RLWE SAP recovers the exact stealth public key with matching
view tag and valid stealth private key with probability at least `1 - δ`. -/
theorem rlweSAP_prob_correctness {n q : ℕ} {ViewPK ViewSK CT Shared Tag : Type}
    [DecidableEq Shared] [DecidableEq Tag]
    (E : KEM ViewPK ViewSK CT Shared) {δ : ℝ}
    (hE : KEMOneMinusDeltaCorrect E δ)
    (A k e₁ : Fin n → ZMod q) (xofS : Shared → Fin n → ZMod q) (viewTagOf : Shared → Tag) :
    let tK := negacyclicMul A k + e₁
    let exp : ProbComp Bool := do
      let (V, vsk) ← E.keyGen
      let (R, S) ← E.encaps V
      let ann : StealthAnnouncement CT Tag := ⟨R, viewTagOf S⟩
      let stealthPK := rlweSAPStealthPK A tK xofS S
      let stealthSK := rlweSAPStealthSK k xofS S
      return decide (
        rlweSAPScanViewKey E A tK xofS viewTagOf vsk ann = some stealthPK ∧
        stealthPK = negacyclicMul A stealthSK + e₁)
    (1 : ℝ) - δ ≤ ((ProbComp.eval exp).toOuterMeasure {true}).toReal :=
  kem_prob_correctness_lift E hE
    (fun _ vsk R S =>
      rlweSAPScanViewKey E A (negacyclicMul A k + e₁) xofS viewTagOf vsk ⟨R, viewTagOf S⟩ =
        some (rlweSAPStealthPK A (negacyclicMul A k + e₁) xofS S) ∧
      rlweSAPStealthPK A (negacyclicMul A k + e₁) xofS S =
        negacyclicMul A (rlweSAPStealthSK k xofS S) + e₁)
    (fun _ _ _ S hdec =>
      ⟨by simp [rlweSAPScanViewKey, hdec], rlweSAP_key_consistency A k e₁ xofS S⟩)

/-! ### Section 5.5: LWE Stealth Address Protocol (`main.tex:518-529`) -/

/-- **LWE SAP stealth address public key** (`main.tex:526`): given public matrix
`A ∈ ℤ_q^{d × d}`, spending public key `t_K = A · sk + e_1 ∈ ℤ_q^d`, and shared secret `S`,
computes `P = A · XOF(S) + t_K`. -/
def lweSAPStealthPK {d q : ℕ} {Shared : Type}
    (A : Matrix (Fin d) (Fin d) (ZMod q)) (tK : Fin d → ZMod q)
    (xofS : Shared → Fin d → ZMod q) (S : Shared) : Fin d → ZMod q :=
  A *ᵥ xofS S + tK

/-- **LWE SAP stealth address private key** (`main.tex:528`): `p = sk + XOF(S) ∈ ℤ_q^d`. -/
def lweSAPStealthSK {d q : ℕ} {Shared : Type}
    (sk : Fin d → ZMod q) (xofS : Shared → Fin d → ZMod q) (S : Shared) : Fin d → ZMod q :=
  sk + xofS S

/-- **LWE SAP viewing-key scanner** (`main.tex:520-528`): decapsulates `S'` with viewing key,
checks view tag, and derives `P' = A · XOF(S') + t_K` without accessing `sk`. -/
def lweSAPScanViewKey {d q : ℕ} {ViewPK ViewSK CT Shared Tag : Type} [DecidableEq Tag]
    (E : KEM ViewPK ViewSK CT Shared)
    (A : Matrix (Fin d) (Fin d) (ZMod q)) (tK : Fin d → ZMod q)
    (xofS : Shared → Fin d → ZMod q) (viewTagOf : Shared → Tag)
    (viewingSK : ViewSK) (ann : StealthAnnouncement CT Tag) : Option (Fin d → ZMod q) :=
  match E.decaps viewingSK ann.ephemeralPK with
  | none => none
  | some S' =>
    if viewTagOf S' = ann.viewTag then some (lweSAPStealthPK A tK xofS S') else none

/-- **LWE SAP Key-Pair Consistency Identity** (`main.tex:526, 528`): when `t_K = A · sk + e_1`,
`P = A · XOF(S) + t_K = A · (sk + XOF(S)) + e_1 = A · p + e_1`. -/
theorem lweSAP_key_consistency {d q : ℕ} {Shared : Type}
    (A : Matrix (Fin d) (Fin d) (ZMod q)) (sk e₁ : Fin d → ZMod q)
    (xofS : Shared → Fin d → ZMod q) (S : Shared) :
    lweSAPStealthPK A (A *ᵥ sk + e₁) xofS S =
      A *ᵥ (lweSAPStealthSK sk xofS S) + e₁ := by
  simp only [lweSAPStealthPK, lweSAPStealthSK, Matrix.mulVec_add]
  abel

/-- **LWE SAP Probabilistic `(1 - δ)`-Correctness** (`main.tex:518-529`): for any `(1 - δ)`-correct
underlying KEM (such as FrodoKEM), LWE SAP recovers the exact stealth public key with matching
view tag and valid stealth private key with probability at least `1 - δ`. -/
theorem lweSAP_prob_correctness {d q : ℕ} {ViewPK ViewSK CT Shared Tag : Type}
    [DecidableEq Shared] [DecidableEq Tag]
    (E : KEM ViewPK ViewSK CT Shared) {δ : ℝ}
    (hE : KEMOneMinusDeltaCorrect E δ)
    (A : Matrix (Fin d) (Fin d) (ZMod q)) (sk e₁ : Fin d → ZMod q)
    (xofS : Shared → Fin d → ZMod q) (viewTagOf : Shared → Tag) :
    let tK := A *ᵥ sk + e₁
    let exp : ProbComp Bool := do
      let (V, vsk) ← E.keyGen
      let (R, S) ← E.encaps V
      let ann : StealthAnnouncement CT Tag := ⟨R, viewTagOf S⟩
      let stealthPK := lweSAPStealthPK A tK xofS S
      let stealthSK := lweSAPStealthSK sk xofS S
      return decide (
        lweSAPScanViewKey E A tK xofS viewTagOf vsk ann = some stealthPK ∧
        stealthPK = A *ᵥ stealthSK + e₁)
    (1 : ℝ) - δ ≤ ((ProbComp.eval exp).toOuterMeasure {true}).toReal :=
  kem_prob_correctness_lift E hE
    (fun _ vsk R S =>
      lweSAPScanViewKey E A (A *ᵥ sk + e₁) xofS viewTagOf vsk ⟨R, viewTagOf S⟩ =
        some (lweSAPStealthPK A (A *ᵥ sk + e₁) xofS S) ∧
      lweSAPStealthPK A (A *ᵥ sk + e₁) xofS S = A *ᵥ (lweSAPStealthSK sk xofS S) + e₁)
    (fun _ _ _ S hdec =>
      ⟨by simp [lweSAPScanViewKey, hdec], lweSAP_key_consistency A sk e₁ xofS S⟩)

/-! ### Non-Degenerate End-to-End Kyber512 MLWE SAP Witness -/

private lemma mem_support_centeredBinomialVec_const1 {k n q η : ℕ} (hη : 1 ≤ η) :
    (fun (_ : Fin k) (i : Fin n) => if i.val = 0 then (1 : ZMod q) else 0) ∈
      (ProbComp.eval (centeredBinomialVec k n q η)).support := by
  simp only [MLKEM.sampleVecCBD, OracleComp.replicateFin_eq_pi, ProbComp.mem_support_pi_iff]
  intro j
  simp only [MLKEM.samplePolyCBD, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨fun i => if i.val = 0 then (1 : ℤ) else 0, ?_, ?_⟩
  · rw [OracleComp.replicateFin_eq_pi, ProbComp.mem_support_pi_iff]
    intro i
    rw [ProbComp.mem_support_sampleCenteredBinomial_iff]
    split_ifs <;> omega
  · funext i
    by_cases hi : i.val = 0 <;> simp [hi]

private lemma witness_mlweSAP_general (P : KyberParams) [NeZero P.q]
    (hk : 0 < P.k) (hn : 0 < P.n) (hq : 1 < P.q) (hη : 1 ≤ P.η) :
    ∃ (xofA : Fin 1 → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
      (xofS : Fin 1 → Fin P.k → Fin P.n → ZMod P.q)
      (k eK : Fin P.k → Fin P.n → ZMod P.q),
      xofA 0 ≠ 0 ∧ k ≠ 0 ∧ eK ≠ 0 ∧
      eK ∈ (ProbComp.eval (centeredBinomialVec P.k P.n P.q P.η)).support ∧
      let K : KyberSeededPK P (Fin 1) :=
        { t := compressVec P.q P.dt (moduleSISMap (xofA 0) k + eK), rho := 0 }
      let stealthPK := mlweSAPStealthPK P xofA xofS K 0
      let stealthSK := mlweSAPStealthSK k xofS 0
      stealthPK = moduleSISMap (xofA 0) stealthSK + mlweSAPNoise P xofA K k ∧
      (polyVecInfNorm (mlweSAPNoise P xofA K k) : ℤ) ≤
        (P.η : ℤ) + roundNearest ((P.q : ℚ) / (2 ^ (P.dt + 1) : ℕ)) := by
  have : Fact (1 < P.q) := ⟨hq⟩
  let const1 : Fin P.n → ZMod P.q := fun i => if i.val = 0 then 1 else 0
  let xofA : Fin 1 → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q) :=
    fun _ => Matrix.of fun i j => if i = j then const1 else 0
  let xofS : Fin 1 → Fin P.k → Fin P.n → ZMod P.q := fun _ _ => const1
  let k : Fin P.k → Fin P.n → ZMod P.q := fun _ => const1
  let eK : Fin P.k → Fin P.n → ZMod P.q := fun _ => const1
  have h1ne0 : (1 : ZMod P.q) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at hval
    exact one_ne_zero hval
  have hAne0 : xofA 0 ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun (congrFun h ⟨0, hk⟩) ⟨0, hk⟩) ⟨0, hn⟩
    simp only [xofA, const1, Matrix.of_apply, Matrix.zero_apply, Pi.zero_apply, ↓reduceIte] at h0
    exact h1ne0 h0
  have hkne0 : k ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h ⟨0, hk⟩) ⟨0, hn⟩
    simp only [k, const1, Pi.zero_apply, ↓reduceIte] at h0
    exact h1ne0 h0
  have heK_supp : eK ∈ (ProbComp.eval (centeredBinomialVec P.k P.n P.q P.η)).support :=
    mem_support_centeredBinomialVec_const1 hη
  refine ⟨xofA, xofS, k, eK, hAne0, hkne0, hkne0, heK_supp, ?_, ?_⟩
  · exact mlweSAP_key_consistency P xofA xofS
      { t := compressVec P.q P.dt (moduleSISMap (xofA 0) k + eK), rho := 0 } k 0
  · exact (mlweSAP_noise_bound P xofA 0 k eK heK_supp).2

/-- Unconditional non-degenerate witness on Kyber512 (`n = 256, q = 3329, k = 2, η = 3,
d_t = 10`): concrete non-zero matrix `A`, non-zero spending secret `k`, non-zero `B_3^2`-supported
noise `e_K`, and non-zero shared-secret expansion `xofS S`, demonstrating exact key-pair
consistency `P = A · p + e_1` and explicit noise bound `‖e_1‖_∞ ≤ 5 = η + ⌈3329 / 2^{11}⌋`. -/
theorem witness_mlweSAP_kyber512_end_to_end :
    ∃ (xofA : Fin 1 → Matrix (Fin kyber512.k) (Fin kyber512.k) (Fin kyber512.n → ZMod kyber512.q))
      (xofS : Fin 1 → Fin kyber512.k → Fin kyber512.n → ZMod kyber512.q)
      (k eK : Fin kyber512.k → Fin kyber512.n → ZMod kyber512.q),
      xofA 0 ≠ 0 ∧ k ≠ 0 ∧ eK ≠ 0 ∧
      eK ∈ (ProbComp.eval
        (centeredBinomialVec kyber512.k kyber512.n kyber512.q kyber512.η)).support ∧
      let K : KyberSeededPK kyber512 (Fin 1) :=
        { t := compressVec kyber512.q kyber512.dt (moduleSISMap (xofA 0) k + eK), rho := 0 }
      let stealthPK := mlweSAPStealthPK kyber512 xofA xofS K 0
      let stealthSK := mlweSAPStealthSK k xofS 0
      stealthPK = moduleSISMap (xofA 0) stealthSK + mlweSAPNoise kyber512 xofA K k ∧
      polyVecInfNorm (mlweSAPNoise kyber512 xofA K k) ≤ 5 := by
  have : NeZero kyber512.q := ⟨by rw [kyber512_q]; norm_num⟩
  rcases witness_mlweSAP_general kyber512 (by rw [kyber512_k]; norm_num)
      (by rw [kyber512_n]; norm_num) (by rw [kyber512_q]; norm_num)
      (by rw [kyber512_η]; norm_num) with
    ⟨xofA, xofS, k, eK, hAne0, hkne0, heKne0, heK_supp, hcons, hbound⟩
  refine ⟨xofA, xofS, k, eK, hAne0, hkne0, heKne0, heK_supp, hcons, ?_⟩
  have h2 : roundNearest ((kyber512.q : ℚ) / (2 ^ (kyber512.dt + 1) : ℕ)) = 2 := by
    rw [roundNearest_natDiv_eq_roundDiv (Nat.two_pow_pos _)]
    have hrd : MLKEM.roundDiv kyber512.q (2 ^ (kyber512.dt + 1)) = 2 :=
      MLKEM.roundDiv_eq_of_le_of_lt
        (by rw [kyber512_q, kyber512_dt]; norm_num)
        (by rw [kyber512_q, kyber512_dt]; norm_num)
    exact_mod_cast hrd
  rw [h2] at hbound
  have h5 : (kyber512.η : ℤ) + 2 = (5 : ℕ) := by rw [kyber512_η]; norm_num
  rw [h5] at hbound
  exact Nat.cast_le.mp hbound

end Papers.arxiv_2501_13733
