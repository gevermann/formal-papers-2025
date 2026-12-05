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
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto
public import CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin
public import Papers.arxiv_2501_13733.Compression

import CslibFrontier.Languages.Probabilistic.Expect
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5.2: Kyber IND-CPA PKE, Theorem 2, CCA-Secure KEM, and FO Correctness Transfer

Formalization of Section 5.2 (`main.tex:336-461`, Algorithms 1–5, Definitions 22–23, Theorem 2,
and the Fujisaki–Okamoto correctness transfer on `main.tex:460`) of *Post-Quantum Stealth Address
Protocols* (`arXiv:2501.13733`).

## Main definitions

* `KyberParams`, `kyber512`, `kyber768`, `kyber1024`: Kyber parameter sets including public-key
  compression width `d_t` (`main.tex:305, 349`).
* `kyberCPAKeyGenDet`, `kyberCPAEncDet`, `kyberCPADec`, `kyberCPAKeyGenSeeded`,
  `kyberCPAEncSeeded`, `kyberCPAPKE`: Algorithms 1–3 (`main.tex:355-392`) with public-key
  compression `d_t`, packaged as an `ExplicitCoinPKE`.
* `PKEOneMinusDeltaCorrect`: Definition 22 (`main.tex:398-402`) with corrected threshold `≥ 1 - δ`.
* `psiScalarDist`, `psiPolyDist`, `psiVecDist`, `kyberIdealNoiseSample`, `kyberIdealDelta`,
  `kyberIdealAdditivePKE`: the uniform compression-error distribution `ψ_d^k`, noise tail
  probability `δ`, and idealized additive-noise model of Theorem 2 (`main.tex:406-416`).
* `kyberCCAEncapsDet`, `kyberCCADecaps`, `KEMOneMinusDeltaCorrect`: Algorithms 4–5 and
  Definition 23 (`main.tex:420-458`).

## Main results

* `pkeOneMinusDeltaCorrect_iff_deltaCorrect`: equivalence between `(1 - δ)`-correctness and
  `Cslib.Crypto.Protocols.ExplicitCoinPKE.DeltaCorrect`.
* `kyberCPA_decrypt_encrypt_phase`, `kyberCPA_decrypt_encrypt_eq_of_noise_lt`,
  `theorem_2_kyberCPA_actual_correctness`: exact algebraic decryption phase identity, `⌊q / 4⌋`
  noise threshold, and exact `(1 - δ_actual)`-correctness of `Kyber.CPA` with coupled compression
  errors.
* `theorem_2_idealized_additive_model`: exact `(1 - δ)`-correctness in the idealized independent
  `ψ_d` additive compression-noise model, with sign-invariance proved via `B_η` symmetry.
* `fo_oneMinusDeltaCorrect_of_pke_deltaCorrect`, `kyberCCA_oneMinusDeltaCorrect_of_cpa`:
  unconditional random-oracle Fujisaki–Okamoto correctness transfer (`main.tex:460`).
* `pkeCorrectness_literal_ge_delta_discrepancy`, `kemCorrectness_literal_ge_delta_discrepancy`:
  witnesses documenting the `≥ δ` vs `≥ 1 - δ` sign discrepancy in Definitions 22–23.

The concrete counterexample to literal Theorem 2 on actual `Kyber.CPA` lives in
`Papers.arxiv_2501_13733.KyberCounterexample`.
-/

public section

namespace Papers.arxiv_2501_13733

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped ENNReal NNReal

/-! ### Kyber Parameters (`main.tex:305, 349`) -/

/-- Parameter set for Kyber with compressed public key (`d_t`) and ciphertexts (`d_u, d_v`),
following `main.tex:305, 349, 355-392`. -/
@[ext] structure KyberParams where
  /-- Ring degree `n` (256 for standard Kyber). -/
  n : ℕ := 256
  /-- Modulus `q` (3329 for standard Kyber). -/
  q : ℕ := 3329
  /-- Module rank `k`. -/
  k : ℕ
  /-- Centered binomial parameter `η`. -/
  η : ℕ
  /-- Public-key compression width `d_t`. -/
  dt : ℕ
  /-- Ciphertext vector compression width `d_u`. -/
  du : ℕ
  /-- Ciphertext scalar compression width `d_v`. -/
  dv : ℕ
  deriving DecidableEq

/-- Kyber512 parameters (`main.tex:305, 349`): `n = 256, q = 3329, k = 2, η = 3, d_t = d_u = 10,
d_v = 4`. -/
@[expose] def kyber512 : KyberParams :=
  { n := 256, q := 3329, k := 2, η := 3, dt := 10, du := 10, dv := 4 }

/-- Ring degree of `kyber512`. -/
theorem kyber512_n : kyber512.n = 256 := by rfl

/-- Modulus of `kyber512`. -/
theorem kyber512_q : kyber512.q = 3329 := by rfl

/-- Module rank of `kyber512`. -/
theorem kyber512_k : kyber512.k = 2 := by rfl

/-- Centered binomial parameter of `kyber512`. -/
theorem kyber512_η : kyber512.η = 3 := by rfl

/-- Public-key compression width of `kyber512`. -/
theorem kyber512_dt : kyber512.dt = 10 := by rfl

/-- Kyber768 parameters (`main.tex:305, 349`): `n = 256, q = 3329, k = 3, η = 2, d_t = d_u = 10,
d_v = 4`. -/
@[expose] def kyber768 : KyberParams :=
  { n := 256, q := 3329, k := 3, η := 2, dt := 10, du := 10, dv := 4 }

/-- Kyber1024 parameters (`main.tex:305, 349`): `n = 256, q = 3329, k = 4, η = 2, d_t = d_u = 11,
d_v = 5`. -/
@[expose] def kyber1024 : KyberParams :=
  { n := 256, q := 3329, k := 4, η := 2, dt := 11, du := 11, dv := 5 }

/-- Projection to `Cslib.Crypto.MLKEM.Params` (which omits `d_t` compression). -/
def KyberParams.toMLKEMParams (P : KyberParams) : MLKEM.Params :=
  { n := P.n, q := P.q, k := P.k, η₁ := P.η, η₂ := P.η, du := P.du, dv := P.dv }

/-! ### Algorithms 1–3: `Kyber.CPA` (`main.tex:355-392`) -/

/-- Expanded `Kyber.CPA` public key `(t, A)` where `t = Compress_q(A s + e, d_t)`. -/
abbrev KyberCPAPublicKey (P : KyberParams) : Type :=
  (Fin P.k → Fin P.n → ZMod (2 ^ P.dt)) ×
    Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)

/-- Seeded `Kyber.CPA` public key `pk = (t, ρ)` from Algorithm 1 (`main.tex:362`). -/
@[ext] structure KyberSeededPK (P : KyberParams) (Seed : Type) where
  /-- Compressed public vector `t = Compress_q(A s + e, d_t)`. -/
  t : Fin P.k → Fin P.n → ZMod (2 ^ P.dt)
  /-- Matrix expansion seed `ρ`. -/
  rho : Seed
  deriving DecidableEq

/-- Expand a seeded public key `(t, ρ)` via `A := XOF(ρ)`. -/
def KyberSeededPK.expand {P : KyberParams} {Seed : Type}
    (xofA : Seed → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (pk : KyberSeededPK P Seed) : KyberCPAPublicKey P :=
  (pk.t, xofA pk.rho)

/-- `Kyber.CPA` secret key `s ∈ R_q^k`. -/
abbrev KyberCPASecretKey (P : KyberParams) : Type :=
  Fin P.k → Fin P.n → ZMod P.q

/-- `Kyber.CPA` message space `M = {0, 1}^n` (`main.tex:349`). -/
abbrev KyberCPAMsg (P : KyberParams) : Type :=
  Fin P.n → Bool

/-- `Kyber.CPA` encryption coins `(r, e₁, e₂) ∈ R_q^k × R_q^k × R_q`. -/
abbrev KyberCPACoins (P : KyberParams) : Type :=
  (Fin P.k → Fin P.n → ZMod P.q) × (Fin P.k → Fin P.n → ZMod P.q) × (Fin P.n → ZMod P.q)

/-- `Kyber.CPA` ciphertext `(u, v)` compressed to widths `(d_u, d_v)` (`main.tex:366, 379`). -/
abbrev KyberCPACiphertext (P : KyberParams) : Type :=
  (Fin P.k → Fin P.n → ZMod (2 ^ P.du)) × (Fin P.n → ZMod (2 ^ P.dv))

/-- Message encoding polynomial `⌈q / 2⌋ · m = Decompress_q(m, 1)` (`main.tex:378`). -/
def kyberMessagePoly (P : KyberParams) (m : KyberCPAMsg P) : Fin P.n → ZMod P.q :=
  decompressPoly P.q 1 fun i => if m i then 1 else 0

/-- Each coefficient of `kyberMessagePoly P m` is `⌈q / 2⌋` for `true` and `0` for `false`
(`main.tex:378`). -/
theorem kyberMessagePoly_apply (P : KyberParams) (m : KyberCPAMsg P) (i : Fin P.n) :
    kyberMessagePoly P m i =
      if m i then ((roundNearest ((P.q : ℚ) / 2) : ℤ) : ZMod P.q) else 0 := by
  simp only [kyberMessagePoly, MLKEM.decompressPoly_apply, roundNearest_half_eq]
  cases h : m i
  · simp [MLKEM.decompress_one_eq]
  · have hv : (1 : ZMod (2 ^ 1)).val = 1 := by decide
    simp only [↓reduceIte, MLKEM.decompress_one_eq, hv, mul_one, Int.cast_natCast]

/-- **Algorithm 1 (`Kyber.CPA.KeyGen`, deterministic core)** (`main.tex:355-364`): given `A, s, e`,
computes `t := Compress_q(A s + e, d_t)` and returns `((t, A), s)`. -/
def kyberCPAKeyGenDet (P : KyberParams)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e : Fin P.k → Fin P.n → ZMod P.q) : KyberCPAPublicKey P × KyberCPASecretKey P :=
  ((compressVec P.q P.dt (moduleSISMap A s + e), A), s)

/-- **Algorithm 1 (`Kyber.CPA.KeyGen`, XOF-seeded)** (`main.tex:355-364`): expands `A := XOF(ρ)`
and `(s, e) := XOF(σ)` and returns `((t, ρ), s)`. -/
def kyberCPAKeyGenSeeded {Seed : Type} (P : KyberParams)
    (xofA : Seed → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (xofSE : Seed → (Fin P.k → Fin P.n → ZMod P.q) × (Fin P.k → Fin P.n → ZMod P.q))
    (rho sigma : Seed) : KyberSeededPK P Seed × KyberCPASecretKey P :=
  let A := xofA rho
  let (s, e) := xofSE sigma
  ({ t := compressVec P.q P.dt (moduleSISMap A s + e), rho := rho }, s)

/-- **Algorithm 2 (`Kyber.CPA.Enc`, explicit coins)** (`main.tex:368-381`): decompresses `t`,
computes `u := Compress_q(Aᵀ r + e₁, d_u)` and `v := Compress_q(t'ᵀ r + e₂ + ⌈q/2⌋ · m, d_v)`. -/
def kyberCPAEncDet (P : KyberParams) (pk : KyberCPAPublicKey P) (m : KyberCPAMsg P)
    (coins : KyberCPACoins P) : KyberCPACiphertext P :=
  match coins with
  | (r, e₁, e₂) =>
    let t' := decompressVec P.q P.dt pk.1
    let u := compressVec P.q P.du (moduleSISMap pk.2.transpose r + e₁)
    let v := compressPoly P.q P.dv (innerPoly t' r + e₂ + kyberMessagePoly P m)
    (u, v)

/-- **Algorithm 2 (`Kyber.CPA.Enc`, XOF-seeded)** (`main.tex:368-381`). -/
def kyberCPAEncSeeded {Seed : Type} (P : KyberParams)
    (xofA : Seed → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (xofCoins : Seed → KyberCPACoins P)
    (pk : KyberSeededPK P Seed) (m : KyberCPAMsg P) (l : Seed) : KyberCPACiphertext P :=
  kyberCPAEncDet P (pk.expand xofA) m (xofCoins l)

/-- **Algorithm 3 (`Kyber.CPA.Dec`)** (`main.tex:385-392`): decompresses `(u, v)` and returns
`Compress_q(v' - sᵀ u', 1)`. -/
def kyberCPADec (P : KyberParams) (s : KyberCPASecretKey P) (ct : KyberCPACiphertext P) :
    KyberCPAMsg P :=
  let u' := decompressVec P.q P.du ct.1
  let v' := decompressPoly P.q P.dv ct.2
  fun i => decide (compress P.q 1 ((v' - innerPoly u' s) i) = 1)

/-- Probabilistic `Kyber.CPA.KeyGen` with uniform `A ∈ R_q^{k × k}` and `s, e ← B_η^k`. -/
noncomputable def kyberCPAKeyGenProb (P : KyberParams) [NeZero P.q] :
    ProbComp (KyberCPAPublicKey P × KyberCPASecretKey P) := do
  let A ← ProbComp.uniform (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
  let s ← centeredBinomialVec P.k P.n P.q P.η
  let e ← centeredBinomialVec P.k P.n P.q P.η
  return kyberCPAKeyGenDet P A s e

/-- Probabilistic `Kyber.CPA` encryption coin sampler `(r, e₁, e₂) ← B_η^k × B_η^k × B_η`. -/
noncomputable def kyberCPASampleCoins (P : KyberParams) : ProbComp (KyberCPACoins P) := do
  let r ← centeredBinomialVec P.k P.n P.q P.η
  let e₁ ← centeredBinomialVec P.k P.n P.q P.η
  let e₂ ← centeredBinomialPoly P.n P.q P.η
  return (r, e₁, e₂)

/-- `Kyber.CPA` (Algorithms 1–3) packaged as an `ExplicitCoinPKE`. -/
noncomputable def kyberCPAPKE (P : KyberParams) [NeZero P.q] :
    ExplicitCoinPKE (KyberCPAPublicKey P) (KyberCPASecretKey P) (KyberCPAMsg P)
      (KyberCPACoins P) (KyberCPACiphertext P) where
  keyGen := kyberCPAKeyGenProb P
  sampleCoins := kyberCPASampleCoins P
  encDet := kyberCPAEncDet P
  dec s ct := some (kyberCPADec P s ct)

/-- Projection lemma for `(kyberCPAPKE P).keyGen`. -/
@[simp] theorem kyberCPAPKE_keyGen (P : KyberParams) [NeZero P.q] :
    (kyberCPAPKE P).keyGen = kyberCPAKeyGenProb P := by
  rfl

/-- Projection lemma for `(kyberCPAPKE P).sampleCoins`. -/
@[simp] theorem kyberCPAPKE_sampleCoins (P : KyberParams) [NeZero P.q] :
    (kyberCPAPKE P).sampleCoins = kyberCPASampleCoins P := by
  rfl

/-- Projection lemma for `(kyberCPAPKE P).encDet`. -/
@[simp] theorem kyberCPAPKE_encDet (P : KyberParams) [NeZero P.q] :
    (kyberCPAPKE P).encDet = kyberCPAEncDet P := by
  rfl

/-- Projection lemma for `(kyberCPAPKE P).dec`. -/
@[simp] theorem kyberCPAPKE_dec (P : KyberParams) [NeZero P.q] (s : KyberCPASecretKey P)
    (ct : KyberCPACiphertext P) :
    (kyberCPAPKE P).dec s ct = some (kyberCPADec P s ct) := by
  rfl

/-- Evaluation of `kyberCPAKeyGenDet` into its components. -/
theorem kyberCPAKeyGenDet_eq (P : KyberParams)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e : Fin P.k → Fin P.n → ZMod P.q) :
    kyberCPAKeyGenDet P A s e = ((compressVec P.q P.dt (moduleSISMap A s + e), A), s) := by
  rfl

/-- Evaluation of `kyberCPAEncDet` on explicit coins. -/
theorem kyberCPAEncDet_eq (P : KyberParams) (pk : KyberCPAPublicKey P) (m : KyberCPAMsg P)
    (r e₁ : Fin P.k → Fin P.n → ZMod P.q) (e₂ : Fin P.n → ZMod P.q) :
    kyberCPAEncDet P pk m (r, e₁, e₂) =
      (compressVec P.q P.du (moduleSISMap pk.2.transpose r + e₁),
        compressPoly P.q P.dv
          (innerPoly (decompressVec P.q P.dt pk.1) r + e₂ + kyberMessagePoly P m)) := by
  rfl

/-- Evaluation of `kyberCPADec` at coordinate `i`. -/
theorem kyberCPADec_apply (P : KyberParams) (s : KyberCPASecretKey P)
    (ct : KyberCPACiphertext P) (i : Fin P.n) :
    kyberCPADec P s ct i =
      decide (compress P.q 1
        ((decompressPoly P.q P.dv ct.2 - innerPoly (decompressVec P.q P.du ct.1) s) i) = 1) := by
  rfl

/-- Equation lemma for `kyberCPAKeyGenProb`. -/
theorem kyberCPAKeyGenProb_eq (P : KyberParams) [NeZero P.q] :
    kyberCPAKeyGenProb P = (do
      let A ← ProbComp.uniform (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
      let s ← centeredBinomialVec P.k P.n P.q P.η
      let e ← centeredBinomialVec P.k P.n P.q P.η
      return kyberCPAKeyGenDet P A s e) := by
  rfl

/-- Equation lemma for `kyberCPASampleCoins`. -/
theorem kyberCPASampleCoins_eq (P : KyberParams) :
    kyberCPASampleCoins P = (do
      let r ← centeredBinomialVec P.k P.n P.q P.η
      let e₁ ← centeredBinomialVec P.k P.n P.q P.η
      let e₂ ← centeredBinomialPoly P.n P.q P.η
      return (r, e₁, e₂)) := by
  rfl

/-! ### Definition 22: PKE Correctness (`main.tex:398-402`) -/

/-- Per-message decryption success probability `Pr_{r ← sampleCoins}[Dec(sk, Enc(pk, m; r)) = m]`
for a fixed key pair `(pk, sk)`. -/
noncomputable def pkeMsgSuccProb {PK SK M R CT : Type}
    (P : ExplicitCoinPKE PK SK M R CT) (pk : PK) (sk : SK) (m : M) : ℝ :=
  ((ProbComp.eval P.sampleCoins).toOuterMeasure
    {r | P.dec sk (P.encDet pk m r) = some m}).toReal

/-- `pkeMsgSuccProb + P.msgFailProb = 1`. -/
theorem pkeMsgSuccProb_add_msgFailProb {PK SK M R CT : Type}
    (P : ExplicitCoinPKE PK SK M R CT) (pk : PK) (sk : SK) (m : M) :
    pkeMsgSuccProb P pk sk m + P.msgFailProb pk sk m = 1 := by
  simpa [pkeMsgSuccProb, ExplicitCoinPKE.msgFailProb, Set.compl_def] using
    Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (ProbComp.eval P.sampleCoins)
      {r | P.dec sk (P.encDet pk m r) = some m}

/-- Minimum over messages `min_{m ∈ M} Pr[Dec(sk, Enc(pk, m)) = m]` for a fixed key pair. -/
noncomputable def pkeKeyPairMinSuccProb {PK SK M R CT : Type} [Fintype M] [Nonempty M]
    (P : ExplicitCoinPKE PK SK M R CT) (pk : PK) (sk : SK) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun m => pkeMsgSuccProb P pk sk m

/-- `min_m Pr[Dec = m] + max_m Pr[Dec ≠ m] = 1`. -/
theorem pkeKeyPairMinSuccProb_add_maxFailProb {PK SK M R CT : Type} [Fintype M] [Nonempty M]
    (P : ExplicitCoinPKE PK SK M R CT) (pk : PK) (sk : SK) :
    pkeKeyPairMinSuccProb P pk sk + P.keyPairMaxFailProb pk sk = 1 := by
  have h1 : ∀ m : M, pkeMsgSuccProb P pk sk m = 1 - P.msgFailProb pk sk m := fun m => by
    linarith [pkeMsgSuccProb_add_msgFailProb P pk sk m]
  apply le_antisymm
  · obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun m => P.msgFailProb pk sk m)
    have hmin : pkeKeyPairMinSuccProb P pk sk ≤ pkeMsgSuccProb P pk sk m :=
      Finset.inf'_le (f := fun m => pkeMsgSuccProb P pk sk m) (Finset.mem_univ m)
    rw [ExplicitCoinPKE.keyPairMaxFailProb, hm]
    linarith [h1 m]
  · have hle : 1 - P.keyPairMaxFailProb pk sk ≤ pkeKeyPairMinSuccProb P pk sk := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun m _ => ?_
      have hsup : P.msgFailProb pk sk m ≤ P.keyPairMaxFailProb pk sk :=
        P.msgFailProb_le_keyPairMaxFailProb pk sk m
      linarith [h1 m]
    linarith

/-- **Definition 22 (PKE Correctness)** (`main.tex:398-402`, with corrected threshold `≥ 1 - δ`):
`E_{(pk, sk) ← KeyGen}[min_{m ∈ M} Pr[Dec(sk, Enc(pk, m)) = m]] ≥ 1 - δ`. -/
def PKEOneMinusDeltaCorrect {PK SK M R CT : Type} [Fintype M] [Nonempty M]
    (P : ExplicitCoinPKE PK SK M R CT) (δ : ℝ) : Prop :=
  (1 : ℝ) - δ ≤
    (P.keyGen.expect fun p => ENNReal.ofReal (pkeKeyPairMinSuccProb P p.1 p.2)).toReal

/-- Exact equivalence between `PKEOneMinusDeltaCorrect P δ` (Definition 22) and
`Cslib.Crypto.Protocols.ExplicitCoinPKE.DeltaCorrect P δ`. -/
theorem pkeOneMinusDeltaCorrect_iff_deltaCorrect {PK SK M R CT : Type} [Fintype M] [Nonempty M]
    (P : ExplicitCoinPKE PK SK M R CT) (δ : ℝ) :
    PKEOneMinusDeltaCorrect P δ ↔ P.DeltaCorrect δ := by
  have hsum :
      (P.keyGen.expect fun p => ENNReal.ofReal (pkeKeyPairMinSuccProb P p.1 p.2)) +
      (P.keyGen.expect fun p => ENNReal.ofReal (P.keyPairMaxFailProb p.1 p.2)) = 1 := by
    rw [← ProbComp.expect_add]
    have hpt :
        (fun p : PK × SK =>
          ENNReal.ofReal (pkeKeyPairMinSuccProb P p.1 p.2) +
            ENNReal.ofReal (P.keyPairMaxFailProb p.1 p.2)) = fun _ => (1 : ℝ≥0∞) := by
      funext ⟨pk, sk⟩
      have hadd := pkeKeyPairMinSuccProb_add_maxFailProb P pk sk
      have hf0 : 0 ≤ P.keyPairMaxFailProb pk sk := P.keyPairMaxFailProb_nonneg pk sk
      have hf1 : P.keyPairMaxFailProb pk sk ≤ 1 := P.keyPairMaxFailProb_le_one pk sk
      have hs0 : 0 ≤ pkeKeyPairMinSuccProb P pk sk := by linarith
      rw [← ENNReal.ofReal_add hs0 hf0, hadd, ENNReal.ofReal_one]
    rw [hpt, ProbComp.expect_const]
  have hne1 :
      (P.keyGen.expect fun p => ENNReal.ofReal (pkeKeyPairMinSuccProb P p.1 p.2)) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hsum
    exact ENNReal.top_ne_one hsum
  have hne2 :
      (P.keyGen.expect fun p => ENNReal.ofReal (P.keyPairMaxFailProb p.1 p.2)) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hsum
    exact ENNReal.top_ne_one hsum
  have hreal :
      (P.keyGen.expect fun p => ENNReal.ofReal (pkeKeyPairMinSuccProb P p.1 p.2)).toReal +
      (P.keyGen.expect fun p => ENNReal.ofReal (P.keyPairMaxFailProb p.1 p.2)).toReal = 1 := by
    rw [← ENNReal.toReal_add hne1 hne2, hsum, ENNReal.toReal_one]
  rw [PKEOneMinusDeltaCorrect, ExplicitCoinPKE.DeltaCorrect]
  constructor <;> intro h <;> linarith

/-- Formalization note witness (`main.tex:400`): under the literal `≥ δ` wording on `main.tex:400`,
an always-failing scheme (which is `(1 - 1)`-correct, i.e., `DeltaCorrect 1`) has expected minimum
success probability `0 < 1`, violating `≥ δ` at `δ = 1`. -/
theorem pkeCorrectness_literal_ge_delta_discrepancy :
    let P : ExplicitCoinPKE Unit Unit Bool Unit Unit :=
      { keyGen := pure ((), ())
        sampleCoins := pure ()
        encDet := fun _ _ _ => ()
        dec := fun _ _ => none }
    PKEOneMinusDeltaCorrect P 1 ∧
      (P.keyGen.expect fun p => ENNReal.ofReal (pkeKeyPairMinSuccProb P p.1 p.2)).toReal < 1 := by
  intro P
  have h0 : pkeKeyPairMinSuccProb P () () = 0 := by
    have hmsg : ∀ m : Bool, pkeMsgSuccProb P () () m = 0 := fun m => by
      simp [pkeMsgSuccProb, P]
    simp [pkeKeyPairMinSuccProb, hmsg]
  have hexp :
      (P.keyGen.expect fun p => ENNReal.ofReal (pkeKeyPairMinSuccProb P p.1 p.2)).toReal = 0 := by
    simp [P, h0]
  rw [PKEOneMinusDeltaCorrect, hexp]
  norm_num

/-! ### Theorem 2, Part A: Exact Algebraic Phase Identity & Coupled-Error Correctness -/

/-- Actual public-key compression error
`c_t = Decompress_q(Compress_q(A s + e, d_t), d_t) - (A s + e)`. -/
def kyberCtError (P : KyberParams)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e : Fin P.k → Fin P.n → ZMod P.q) : Fin P.k → Fin P.n → ZMod P.q :=
  let raw := moduleSISMap A s + e
  decompressVec P.q P.dt (compressVec P.q P.dt raw) - raw

/-- Actual ciphertext-vector compression error
`c_u = Decompress_q(Compress_q(Aᵀ r + e₁, d_u), d_u) - (Aᵀ r + e₁)`. -/
def kyberCuError (P : KyberParams)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (r e₁ : Fin P.k → Fin P.n → ZMod P.q) : Fin P.k → Fin P.n → ZMod P.q :=
  let raw := moduleSISMap A.transpose r + e₁
  decompressVec P.q P.du (compressVec P.q P.du raw) - raw

/-- Actual ciphertext-scalar compression error
`c_v = Decompress_q(Compress_q(t'ᵀ r + e₂ + ⌈q/2⌋ m, d_v), d_v) - (t'ᵀ r + e₂ + ⌈q/2⌋ m)`. -/
def kyberCvError (P : KyberParams)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e r : Fin P.k → Fin P.n → ZMod P.q) (e₂ : Fin P.n → ZMod P.q) (m : KyberCPAMsg P) :
    Fin P.n → ZMod P.q :=
  let t' := decompressVec P.q P.dt (compressVec P.q P.dt (moduleSISMap A s + e))
  let raw := innerPoly t' r + e₂ + kyberMessagePoly P m
  decompressPoly P.q P.dv (compressPoly P.q P.dv raw) - raw

/-- Semantic decomposition of `decompressVec (compressVec (A s + e))` via `kyberCtError`. -/
theorem decompressVec_compressVec_eq_add_kyberCtError (P : KyberParams)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e : Fin P.k → Fin P.n → ZMod P.q) :
    decompressVec P.q P.dt (compressVec P.q P.dt (moduleSISMap A s + e)) =
      moduleSISMap A s + e + kyberCtError P A s e := by
  simp only [kyberCtError]
  abel

/-- Infinity-norm bound on `kyberCtError` via Theorem 1 (`main.tex:333`). -/
theorem polyVecInfNorm_kyberCtError_le (P : KyberParams) [NeZero P.q]
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e : Fin P.k → Fin P.n → ZMod P.q) :
    (polyVecInfNorm (kyberCtError P A s e) : ℤ) ≤
      roundNearest ((P.q : ℚ) / (2 ^ (P.dt + 1) : ℕ)) :=
  polyVecInfNorm_decompressVec_compressVec_sub_le P.dt (moduleSISMap A s + e)

/-- Total actual decryption noise of `Kyber.CPA` (`main.tex:414`):
`eᵀ r + e₂ + c_v - sᵀ e₁ + c_tᵀ r - sᵀ c_u`. -/
def kyberCPAActualNoise (P : KyberParams)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e r e₁ : Fin P.k → Fin P.n → ZMod P.q) (e₂ : Fin P.n → ZMod P.q) (m : KyberCPAMsg P) :
    Fin P.n → ZMod P.q :=
  innerPoly e r + e₂ + kyberCvError P A s e r e₂ m - innerPoly s e₁ +
    innerPoly (kyberCtError P A s e) r - innerPoly s (kyberCuError P A r e₁)

private theorem innerPoly_comm_local {k n q : ℕ} (a b : Fin k → Fin n → ZMod q) :
    innerPoly a b = innerPoly b a := by
  simp only [innerPoly]
  exact Finset.sum_congr rfl fun j _ => negacyclicMul_comm (a j) (b j)

private theorem innerPoly_add_left_local {k n q : ℕ} (a b c : Fin k → Fin n → ZMod q) :
    innerPoly (a + b) c = innerPoly a c + innerPoly b c := by
  simp only [innerPoly, Pi.add_apply, add_negacyclicMul, Finset.sum_add_distrib]

/-- **Exact algebraic decryption phase identity for `Kyber.CPA`** (Algorithms 1–3 with compressed
public key `d_t`, `main.tex:355-392, 414`):
`v' - sᵀ u' = ⌈q/2⌋ · m + (eᵀ r + e₂ + c_v - sᵀ e₁ + c_tᵀ r - sᵀ c_u)`. -/
theorem kyberCPA_decrypt_encrypt_phase (P : KyberParams)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e r e₁ : Fin P.k → Fin P.n → ZMod P.q) (e₂ : Fin P.n → ZMod P.q) (m : KyberCPAMsg P) :
    let ct := kyberCPAEncDet P (kyberCPAKeyGenDet P A s e).1 m (r, e₁, e₂)
    decompressPoly P.q P.dv ct.2 - innerPoly (decompressVec P.q P.du ct.1) s =
      kyberMessagePoly P m + kyberCPAActualNoise P A s e r e₁ e₂ m := by
  intro ct
  set rawT := moduleSISMap A s + e
  set t' := decompressVec P.q P.dt (compressVec P.q P.dt rawT)
  set rawU := moduleSISMap A.transpose r + e₁
  set u' := decompressVec P.q P.du (compressVec P.q P.du rawU)
  set rawV := innerPoly t' r + e₂ + kyberMessagePoly P m
  set v' := decompressPoly P.q P.dv (compressPoly P.q P.dv rawV)
  have ht' : t' = rawT + kyberCtError P A s e := by
    simp [kyberCtError, t', rawT]
  have hu' : u' = rawU + kyberCuError P A r e₁ := by
    simp [kyberCuError, u', rawU]
  have hv' : v' = rawV + kyberCvError P A s e r e₂ m := by
    simp [kyberCvError, v', rawV, t', rawT]
  have hA : innerPoly (moduleSISMap A s) r = innerPoly (moduleSISMap A.transpose r) s :=
    innerPoly_moduleSISMap_eq A s r
  change v' - innerPoly u' s = kyberMessagePoly P m + kyberCPAActualNoise P A s e r e₁ e₂ m
  rw [hv', hu', innerPoly_add_left_local, kyberCPAActualNoise]
  simp only [rawV, ht', rawT, rawU, innerPoly_add_left_local]
  rw [hA, innerPoly_comm_local s e₁, innerPoly_comm_local s (kyberCuError P A r e₁)]
  abel

/-- **Deterministic `⌊q / 4⌋` decryption threshold for `Kyber.CPA`** (`main.tex:414`):
whenever `‖kyberCPAActualNoise‖_∞ < ⌊q / 4⌋`, `Kyber.CPA.Dec` recovers `m` exactly. -/
theorem kyberCPA_decrypt_encrypt_eq_of_noise_lt (P : KyberParams)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e r e₁ : Fin P.k → Fin P.n → ZMod P.q) (e₂ : Fin P.n → ZMod P.q) (m : KyberCPAMsg P)
    (hnoise : polyInfNorm (kyberCPAActualNoise P A s e r e₁ e₂ m) < P.q / 4) :
    kyberCPADec P s (kyberCPAEncDet P (kyberCPAKeyGenDet P A s e).1 m (r, e₁, e₂)) = m := by
  have hq4 : 0 < P.q / 4 := Nat.lt_of_le_of_lt (Nat.zero_le _) hnoise
  have hcoord := (polyInfNorm_lt_iff hq4 _).1 hnoise
  funext i
  have hphase := congrFun (kyberCPA_decrypt_encrypt_phase P A s e r e₁ e₂ m) i
  simp only [Pi.add_apply] at hphase
  simp only [kyberCPADec, hphase, kyberMessagePoly, MLKEM.decompressPoly_apply,
    compress_one_decompress_one_add_of_lt_div_four _ (hcoord i)]
  cases m i <;> decide

/-- Exact worst-case-over-messages noise-exceedance probability bound for `Kyber.CPA` with actual
coupled compression errors. -/
noncomputable def kyberCPAActualNoiseBound (P : KyberParams) [NeZero P.q] : ℝ :=
  ((do
    let A ← ProbComp.uniform (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    let s ← centeredBinomialVec P.k P.n P.q P.η
    let e ← centeredBinomialVec P.k P.n P.q P.η
    return (A, s, e)).expect fun ⟨A, s, e⟩ =>
      ENNReal.ofReal <| Finset.univ.sup' Finset.univ_nonempty fun m : KyberCPAMsg P =>
        ((ProbComp.eval (kyberCPASampleCoins P)).toOuterMeasure
          {c | P.q / 4 ≤ polyInfNorm (kyberCPAActualNoise P A s e c.1 c.2.1 c.2.2 m)}).toReal
    ).toReal

/-- **Theorem 2 (exact coupled-error form)** (`main.tex:406-416`): `Kyber.CPA` is
`(1 - δ_actual)`-correct (both `DeltaCorrect` and `PKEOneMinusDeltaCorrect`), where `δ_actual` is
the expected worst-message probability that the coupled decryption noise
`‖eᵀ r + e₂ + c_v - sᵀ e₁ + c_tᵀ r - sᵀ c_u‖_∞` is at least `⌊q / 4⌋`. -/
theorem theorem_2_kyberCPA_actual_correctness (P : KyberParams) [NeZero P.q] :
    (kyberCPAPKE P).DeltaCorrect (kyberCPAActualNoiseBound P) ∧
    PKEOneMinusDeltaCorrect (kyberCPAPKE P) (kyberCPAActualNoiseBound P) := by
  have hdelta : (kyberCPAPKE P).DeltaCorrect (kyberCPAActualNoiseBound P) := by
    rw [ExplicitCoinPKE.DeltaCorrect, kyberCPAActualNoiseBound]
    have hkey :
        (kyberCPAPKE P).keyGen = (do
          let t ← (do
            let A ← ProbComp.uniform (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
            let s ← centeredBinomialVec P.k P.n P.q P.η
            let e ← centeredBinomialVec P.k P.n P.q P.η
            return (A, s, e))
          return kyberCPAKeyGenDet P t.1 t.2.1 t.2.2) := by
      simp [kyberCPAPKE, kyberCPAKeyGenProb]
    rw [hkey, ProbComp.expect_bind]
    have hmono :
        ((do
          let A ← ProbComp.uniform (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
          let s ← centeredBinomialVec P.k P.n P.q P.η
          let e ← centeredBinomialVec P.k P.n P.q P.η
          return (A, s, e)).expect fun t =>
            (pure (kyberCPAKeyGenDet P t.1 t.2.1 t.2.2) : ProbComp _).expect fun p =>
              ENNReal.ofReal ((kyberCPAPKE P).keyPairMaxFailProb p.1 p.2)) ≤
        ((do
          let A ← ProbComp.uniform (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
          let s ← centeredBinomialVec P.k P.n P.q P.η
          let e ← centeredBinomialVec P.k P.n P.q P.η
          return (A, s, e)).expect fun ⟨A, s, e⟩ =>
            ENNReal.ofReal <| Finset.univ.sup' Finset.univ_nonempty fun m : KyberCPAMsg P =>
              ((ProbComp.eval (kyberCPASampleCoins P)).toOuterMeasure
                {c | P.q / 4 ≤
                  polyInfNorm (kyberCPAActualNoise P A s e c.1 c.2.1 c.2.2 m)}).toReal) := by
      refine ProbComp.expect_mono fun ⟨A, s, e⟩ => ?_
      rw [ProbComp.expect_pure]
      refine ENNReal.ofReal_le_ofReal ?_
      refine Finset.sup'_le Finset.univ_nonempty _ fun m _ => ?_
      refine le_trans ?_ (Finset.le_sup' (f := fun m : KyberCPAMsg P =>
        ((ProbComp.eval (kyberCPASampleCoins P)).toOuterMeasure
          {c | P.q / 4 ≤ polyInfNorm (kyberCPAActualNoise P A s e c.1 c.2.1 c.2.2 m)}).toReal)
        (Finset.mem_univ m))
      refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_
      refine ((ProbComp.eval (kyberCPASampleCoins P)).toOuterMeasure).mono fun c hc => ?_
      rcases c with ⟨r, e₁, e₂⟩
      by_contra hlt
      simp only [Set.mem_ofPred_eq, not_le] at hlt
      exact hc (congrArg some (kyberCPA_decrypt_encrypt_eq_of_noise_lt P A s e r e₁ e₂ m hlt))
    have hne :
        ((do
          let A ← ProbComp.uniform (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
          let s ← centeredBinomialVec P.k P.n P.q P.η
          let e ← centeredBinomialVec P.k P.n P.q P.η
          return (A, s, e)).expect fun ⟨A, s, e⟩ =>
            ENNReal.ofReal <| Finset.univ.sup' Finset.univ_nonempty fun m : KyberCPAMsg P =>
              ((ProbComp.eval (kyberCPASampleCoins P)).toOuterMeasure
                {c | P.q / 4 ≤
                  polyInfNorm (kyberCPAActualNoise P A s e c.1 c.2.1 c.2.2 m)}).toReal) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
      refine ProbComp.expect_le_of_forall_support fun ⟨A, s, e⟩ _ => ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Finset.sup'_le _ _ fun m _ => ?_)
      exact PMF.toOuterMeasure_toReal_le_one _ _
    exact ENNReal.toReal_mono hne hmono
  exact ⟨hdelta, (pkeOneMinusDeltaCorrect_iff_deltaCorrect (kyberCPAPKE P) _).2 hdelta⟩

/-! ### Theorem 2, Part B: Idealized Independent-`ψ_d` Model (`main.tex:406-416`) -/

/-- The scalar compression-error distribution `ψ_d` on `ℤ_q` (`main.tex:409-411`): sample
`y ∈ ℤ_q` uniformly and return `y - Decompress_q(Compress_q(y, d), d)`. -/
noncomputable def psiScalarDist (q d : ℕ) [NeZero q] : ProbComp (ZMod q) := do
  let y ← ProbComp.uniform (ZMod q)
  return y - decompress q d (compress q d y)

/-- Equation lemma for `psiScalarDist`. -/
theorem psiScalarDist_eq (q d : ℕ) [NeZero q] :
    psiScalarDist q d = (do
      let y ← ProbComp.uniform (ZMod q)
      return y - decompress q d (compress q d y)) := by
  rfl

/-- Polynomial compression-error distribution `ψ_d` on `R_q`. -/
noncomputable def psiPolyDist (n q d : ℕ) [NeZero q] : ProbComp (Fin n → ZMod q) :=
  OracleComp.replicateFin n (psiScalarDist q d)

/-- Equation lemma for `psiPolyDist`. -/
theorem psiPolyDist_eq (n q d : ℕ) [NeZero q] :
    psiPolyDist n q d = OracleComp.replicateFin n (psiScalarDist q d) := by
  rfl

/-- Module-vector compression-error distribution `ψ_d^k` on `R_q^k` (`main.tex:409-411`). -/
noncomputable def psiVecDist (k n q d : ℕ) [NeZero q] : ProbComp (Fin k → Fin n → ZMod q) :=
  OracleComp.replicateFin k (psiPolyDist n q d)

/-- Equation lemma for `psiVecDist`. -/
theorem psiVecDist_eq (k n q d : ℕ) [NeZero q] :
    psiVecDist k n q d = OracleComp.replicateFin k (psiPolyDist n q d) := by
  rfl

/-- Idealized independent noise expression of Theorem 2 (`main.tex:414`):
`eᵀ r + e₂ + c_v - sᵀ e₁ + c_tᵀ r - sᵀ c_u` with independent `s, e, r, e₁ ← B_η^k`, `e₂ ← B_η`,
`c_t ← ψ_{d_t}^k`, `c_u ← ψ_{d_u}^k`, `c_v ← ψ_{d_v}`. -/
noncomputable def kyberIdealNoiseSample (P : KyberParams) [NeZero P.q] :
    ProbComp (Fin P.n → ZMod P.q) := do
  let s ← centeredBinomialVec P.k P.n P.q P.η
  let e ← centeredBinomialVec P.k P.n P.q P.η
  let r ← centeredBinomialVec P.k P.n P.q P.η
  let e₁ ← centeredBinomialVec P.k P.n P.q P.η
  let e₂ ← centeredBinomialPoly P.n P.q P.η
  let ct ← psiVecDist P.k P.n P.q P.dt
  let cu ← psiVecDist P.k P.n P.q P.du
  let cv ← psiPolyDist P.n P.q P.dv
  return innerPoly e r + e₂ + cv - innerPoly s e₁ + innerPoly ct r - innerPoly s cu

/-- Equation lemma for `kyberIdealNoiseSample`. -/
theorem kyberIdealNoiseSample_eq (P : KyberParams) [NeZero P.q] :
    kyberIdealNoiseSample P = (do
      let s ← centeredBinomialVec P.k P.n P.q P.η
      let e ← centeredBinomialVec P.k P.n P.q P.η
      let r ← centeredBinomialVec P.k P.n P.q P.η
      let e₁ ← centeredBinomialVec P.k P.n P.q P.η
      let e₂ ← centeredBinomialPoly P.n P.q P.η
      let ct ← psiVecDist P.k P.n P.q P.dt
      let cu ← psiVecDist P.k P.n P.q P.du
      let cv ← psiPolyDist P.n P.q P.dv
      return innerPoly e r + e₂ + cv - innerPoly s e₁ + innerPoly ct r - innerPoly s cu) := by
  rfl

/-- The idealized failure probability `δ` of Theorem 2 (`main.tex:413-415`). -/
noncomputable def kyberIdealDelta (P : KyberParams) [NeZero P.q] : ℝ :=
  ((ProbComp.eval (kyberIdealNoiseSample P)).toOuterMeasure
    {w | P.q / 4 ≤ polyInfNorm w}).toReal

/-- Equation lemma for `kyberIdealDelta`. -/
theorem kyberIdealDelta_eq (P : KyberParams) [NeZero P.q] :
    kyberIdealDelta P =
      ((ProbComp.eval (kyberIdealNoiseSample P)).toOuterMeasure
        {w | P.q / 4 ≤ polyInfNorm w}).toReal := by
  rfl

/-- Sign symmetry of `centeredBinomialPoly`: negating every coefficient preserves its law. -/
theorem map_neg_eval_centeredBinomialPoly (n q η : ℕ) :
    (ProbComp.eval (centeredBinomialPoly n q η)).map Neg.neg =
      ProbComp.eval (centeredBinomialPoly n q η) := by
  have hcast :
      (ProbComp.eval (centeredBinomialPoly n q η)) =
        (ProbComp.eval (OracleComp.replicateFin n (ProbComp.sampleCenteredBinomial η))).map
          (fun f i => (f i : ZMod q)) := by
    simp [MLKEM.samplePolyCBD, PMF.map, Function.comp_def]
  rw [hcast, PMF.map_comp]
  have hneg :
      (ProbComp.eval (OracleComp.replicateFin n (ProbComp.sampleCenteredBinomial η))).map
        (fun f i => -(f i)) =
        ProbComp.eval (OracleComp.replicateFin n (ProbComp.sampleCenteredBinomial η)) := by
    rw [OracleComp.replicateFin_eq_pi, ← ProbComp.eval_pi_map]
    refine ProbComp.eval_pi_congr fun _ => ?_
    rw [ProbComp.eval_map]
    exact ProbComp.map_neg_eval_sampleCenteredBinomial η
  conv_rhs => rw [← hneg]
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun f => funext fun i => ?_)
  simp

/-- Sign symmetry of `centeredBinomialVec`: negating every entry preserves its law. -/
theorem map_neg_eval_centeredBinomialVec (k n q η : ℕ) :
    (ProbComp.eval (centeredBinomialVec k n q η)).map Neg.neg =
      ProbComp.eval (centeredBinomialVec k n q η) := by
  simp only [MLKEM.sampleVecCBD, OracleComp.replicateFin_eq_pi]
  have h :
      (ProbComp.eval (OracleComp.pi fun _ : Fin k => MLKEM.samplePolyCBD n q η)).map
        (fun v j => -(v j)) =
      ProbComp.eval (OracleComp.pi fun _ : Fin k => MLKEM.samplePolyCBD n q η) := by
    rw [← ProbComp.eval_pi_map]
    refine ProbComp.eval_pi_congr fun _ => ?_
    rw [ProbComp.eval_map]
    exact map_neg_eval_centeredBinomialPoly n q η
  exact h

/-- Idealized additive-`ψ_d` PKE model corresponding to the independent rounding-noise assumption
of Theorem 2 (`main.tex:406-416`): public key adds independent `c_t ← ψ_{d_t}^k`, ciphertext adds
independent `c_u ← ψ_{d_u}^k` and `c_v ← ψ_{d_v}`. -/
noncomputable def kyberIdealAdditivePKE (P : KyberParams) [NeZero P.q] :
    ExplicitCoinPKE
      (ModuleLWEPublicKey P.k P.n P.q)
      (KyberCPASecretKey P)
      (KyberCPAMsg P)
      (KyberCPACoins P × (Fin P.k → Fin P.n → ZMod P.q) × (Fin P.n → ZMod P.q))
      (ModuleLWECiphertext P.k P.n P.q) where
  keyGen := do
    let A ← ProbComp.uniform (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    let s ← centeredBinomialVec P.k P.n P.q P.η
    let e ← centeredBinomialVec P.k P.n P.q P.η
    let ct ← psiVecDist P.k P.n P.q P.dt
    return ((A, moduleSISMap A s + e + ct), s)
  sampleCoins := do
    let c ← kyberCPASampleCoins P
    let cu ← psiVecDist P.k P.n P.q P.du
    let cv ← psiPolyDist P.n P.q P.dv
    return (c, cu, cv)
  encDet pk m coins :=
    match coins with
    | ((r, e₁, e₂), cu, cv) =>
      (moduleSISMap pk.1.transpose r + e₁ + cu,
        innerPoly pk.2 r + e₂ + kyberMessagePoly P m + cv)
  dec s ct :=
    some fun i => decide (compress P.q 1 ((ct.2 - innerPoly ct.1 s) i) = 1)

/-- **Theorem 2 (idealized independent-`ψ_d` model)** (`main.tex:406-416`): in the idealized
additive-`ψ_d` model where compression rounding errors are independent draws from `ψ_{d_t}^k`,
`ψ_{d_u}^k`, and `ψ_{d_v}`, decryption noise is message-independent and the scheme is
`(1 - kyberIdealDelta P)`-correct (`DeltaCorrect` and `PKEOneMinusDeltaCorrect`). -/
theorem theorem_2_idealized_additive_model (P : KyberParams) [NeZero P.q] :
    (kyberIdealAdditivePKE P).DeltaCorrect (kyberIdealDelta P) ∧
    PKEOneMinusDeltaCorrect (kyberIdealAdditivePKE P) (kyberIdealDelta P) := by
  have hphase : ∀ (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
      (s e ct r e₁ cu : Fin P.k → Fin P.n → ZMod P.q) (e₂ cv : Fin P.n → ZMod P.q)
      (m : KyberCPAMsg P),
      let pk : ModuleLWEPublicKey P.k P.n P.q := (A, moduleSISMap A s + e + ct)
      let c := (kyberIdealAdditivePKE P).encDet pk m ((r, e₁, e₂), cu, cv)
      c.2 - innerPoly c.1 s =
        kyberMessagePoly P m +
          (innerPoly e r + e₂ + cv - innerPoly s e₁ + innerPoly ct r - innerPoly s cu) := by
    intro A s e ct r e₁ cu e₂ cv m
    dsimp only [kyberIdealAdditivePKE]
    simp only [innerPoly_add_left_local]
    rw [innerPoly_moduleSISMap_eq A s r, innerPoly_comm_local s e₁, innerPoly_comm_local s cu]
    abel
  have hdec_ok : ∀ (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
      (s e ct r e₁ cu : Fin P.k → Fin P.n → ZMod P.q) (e₂ cv : Fin P.n → ZMod P.q)
      (m : KyberCPAMsg P),
      polyInfNorm (innerPoly e r + e₂ + cv - innerPoly s e₁ + innerPoly ct r - innerPoly s cu) <
        P.q / 4 →
      (kyberIdealAdditivePKE P).dec s
        ((kyberIdealAdditivePKE P).encDet (A, moduleSISMap A s + e + ct) m ((r, e₁, e₂), cu, cv)) =
        some m := by
    intro A s e ct r e₁ cu e₂ cv m hlt
    have hq4 : 0 < P.q / 4 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    have hcoord := (polyInfNorm_lt_iff hq4 _).1 hlt
    dsimp only [kyberIdealAdditivePKE]
    congr 1
    funext i
    have hp := congrFun (hphase A s e ct r e₁ cu e₂ cv m) i
    dsimp only [kyberIdealAdditivePKE] at hp
    simp only [Pi.add_apply] at hp
    change decide (compress P.q 1 _ = 1) = m i
    rw [hp, kyberMessagePoly]
    simp only [MLKEM.decompressPoly_apply,
      compress_one_decompress_one_add_of_lt_div_four _ (hcoord i)]
    cases m i <;> decide
  have hdelta : (kyberIdealAdditivePKE P).DeltaCorrect (kyberIdealDelta P) := by
    rw [ExplicitCoinPKE.DeltaCorrect, kyberIdealDelta]
    let failEvent (s e ct : Fin P.k → Fin P.n → ZMod P.q) :
        Set (KyberCPACoins P × (Fin P.k → Fin P.n → ZMod P.q) × (Fin P.n → ZMod P.q)) :=
      {c | P.q / 4 ≤ polyInfNorm (innerPoly e c.1.1 + c.1.2.2 + c.2.2 -
        innerPoly s c.1.2.1 + innerPoly ct c.1.1 - innerPoly s c.2.1)}
    let coinProb (s e ct : Fin P.k → Fin P.n → ZMod P.q) : ℝ≥0∞ :=
      (ProbComp.eval (kyberIdealAdditivePKE P).sampleCoins).toOuterMeasure (failEvent s e ct)
    have hstep1 :
        ((kyberIdealAdditivePKE P).keyGen.expect fun p =>
          ENNReal.ofReal ((kyberIdealAdditivePKE P).keyPairMaxFailProb p.1 p.2)) ≤
        ((do
          let s ← centeredBinomialVec P.k P.n P.q P.η
          let e ← centeredBinomialVec P.k P.n P.q P.η
          let ct ← psiVecDist P.k P.n P.q P.dt
          return (s, e, ct)).expect fun ⟨s, e, ct⟩ => coinProb s e ct) := by
      have hkg : (kyberIdealAdditivePKE P).keyGen = (do
          let A ← ProbComp.uniform (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
          let s ← centeredBinomialVec P.k P.n P.q P.η
          let e ← centeredBinomialVec P.k P.n P.q P.η
          let ct ← psiVecDist P.k P.n P.q P.dt
          return ((A, moduleSISMap A s + e + ct), s)) := rfl
      rw [hkg]
      simp only [ProbComp.expect_bind, ProbComp.expect_pure]
      have hconst :
          ((ProbComp.uniform (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))).expect fun _ =>
            (centeredBinomialVec P.k P.n P.q P.η).expect fun s =>
              (centeredBinomialVec P.k P.n P.q P.η).expect fun e =>
                (psiVecDist P.k P.n P.q P.dt).expect fun ct => coinProb s e ct) =
          (centeredBinomialVec P.k P.n P.q P.η).expect fun s =>
            (centeredBinomialVec P.k P.n P.q P.η).expect fun e =>
              (psiVecDist P.k P.n P.q P.dt).expect fun ct => coinProb s e ct :=
        ProbComp.expect_const _ _
      rw [← hconst]
      refine ProbComp.expect_mono fun A => ProbComp.expect_mono fun s =>
        ProbComp.expect_mono fun e => ProbComp.expect_mono fun ct => ?_
      dsimp only [coinProb]
      rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal (Finset.sup'_le _ _ fun m _ => ?_)
      refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_
      refine ((ProbComp.eval (kyberIdealAdditivePKE P).sampleCoins).toOuterMeasure).mono
        fun c hc => ?_
      rcases c with ⟨⟨r, e₁, e₂⟩, cu, cv⟩
      by_contra hlt
      simp only [failEvent, Set.mem_ofPred_eq, not_le] at hlt
      exact hc (hdec_ok A s e ct r e₁ cu e₂ cv m hlt)
    have hstep2 :
        ((do
          let s ← centeredBinomialVec P.k P.n P.q P.η
          let e ← centeredBinomialVec P.k P.n P.q P.η
          let ct ← psiVecDist P.k P.n P.q P.dt
          return (s, e, ct)).expect fun ⟨s, e, ct⟩ => coinProb s e ct) =
        (ProbComp.eval (kyberIdealNoiseSample P)).toOuterMeasure
          {w | P.q / 4 ≤ polyInfNorm w} := by
      have hmeas_eq_expect : ∀ {α : Type} (p : ProbComp α) (E : Set α),
          (ProbComp.eval p).toOuterMeasure E = p.expect (fun a => E.indicator 1 a) := fun p E =>
        PMF.toOuterMeasure_eq_tsum_mul_indicator (ProbComp.eval p) E
      have hlaw :
          ProbComp.eval (do
            let t ← (do
              let s ← centeredBinomialVec P.k P.n P.q P.η
              let e ← centeredBinomialVec P.k P.n P.q P.η
              let ct ← psiVecDist P.k P.n P.q P.dt
              return (s, e, ct))
            let c ← (kyberIdealAdditivePKE P).sampleCoins
            return innerPoly t.2.1 c.1.1 + c.1.2.2 + c.2.2 - innerPoly t.1 c.1.2.1 +
              innerPoly t.2.2 c.1.1 - innerPoly t.1 c.2.1) =
          ProbComp.eval (kyberIdealNoiseSample P) := by
        simp only [kyberIdealAdditivePKE, kyberCPASampleCoins, kyberIdealNoiseSample,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        refine congrArg _ (funext fun s => congrArg _ (funext fun e => ?_))
        pmf_swap
      have h1 :
          ((do
            let s ← centeredBinomialVec P.k P.n P.q P.η
            let e ← centeredBinomialVec P.k P.n P.q P.η
            let ct ← psiVecDist P.k P.n P.q P.dt
            return (s, e, ct)).expect fun ⟨s, e, ct⟩ => coinProb s e ct) =
          (ProbComp.eval (do
            let t ← (do
              let s ← centeredBinomialVec P.k P.n P.q P.η
              let e ← centeredBinomialVec P.k P.n P.q P.η
              let ct ← psiVecDist P.k P.n P.q P.dt
              return (s, e, ct))
            let c ← (kyberIdealAdditivePKE P).sampleCoins
            return innerPoly t.2.1 c.1.1 + c.1.2.2 + c.2.2 - innerPoly t.1 c.1.2.1 +
              innerPoly t.2.2 c.1.1 - innerPoly t.1 c.2.1)).toOuterMeasure
            {w | P.q / 4 ≤ polyInfNorm w} := by
        rw [hmeas_eq_expect]
        simp only [ProbComp.expect_bind, ProbComp.expect_pure]
        refine congrArg _ (funext fun s => congrArg _ (funext fun e =>
          congrArg _ (funext fun ct => ?_)))
        dsimp only [coinProb]
        rw [hmeas_eq_expect]
        rfl
      rw [h1, hlaw]
    exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (hstep1.trans_eq hstep2)
  exact ⟨hdelta, (pkeOneMinusDeltaCorrect_iff_deltaCorrect (kyberIdealAdditivePKE P) _).2 hdelta⟩

/-! ### Algorithms 4–5 (`Kyber.CCA`), Definition 23, and FO Correctness (`main.tex:420-461`) -/

/-- Extended `Kyber.CCA` secret key `(s, z, pk)` from Algorithm 5 (`main.tex:422, 440`). -/
@[ext] structure KyberCCASecretKey (P : KyberParams) (Seed : Type) where
  /-- Underlying `Kyber.CPA` secret key `s`. -/
  s : KyberCPASecretKey P
  /-- Implicit-rejection secret fallback seed `z`. -/
  z : Seed
  /-- Public key `pk = (t, A)` stored for re-encryption check. -/
  pk : KyberCPAPublicKey P

/-- **Algorithm 4 (`Kyber.CCA.Encaps`, deterministic core for chosen `m`)** (`main.tex:426-435`):
computes `(kHat, l) := G(H(pk), m)`, `c := Kyber.CPA.Enc(pk, m; l)`, `K := H(kHat, H(c))`. -/
def kyberCCAEncapsDet {P : KyberParams} {HOut KHat K : Type}
    (Hpk : KyberCPAPublicKey P → HOut)
    (Hc : KyberCPACiphertext P → HOut)
    (Hk : KHat → HOut → K)
    (G : HOut → KyberCPAMsg P → KHat × KyberCPACoins P)
    (pk : KyberCPAPublicKey P) (m : KyberCPAMsg P) : KyberCPACiphertext P × K :=
  let (kHat, l) := G (Hpk pk) m
  let c := kyberCPAEncDet P pk m l
  (c, Hk kHat (Hc c))

/-- **Algorithm 5 (`Kyber.CCA.Decaps`)** (`main.tex:439-452`): decrypts `m' := Kyber.CPA.Dec(s, c)`,
derives `(kHat', l') := G(H(pk), m')`, re-encrypts `c' := Kyber.CPA.Enc(pk, m'; l')`, and returns
`H(kHat', H(c))` if `c' = c`, else `H(z, H(c))`. -/
def kyberCCADecaps {P : KyberParams} {Seed HOut KHat K : Type}
    (Hpk : KyberCPAPublicKey P → HOut)
    (Hc : KyberCPACiphertext P → HOut)
    (Hk : KHat → HOut → K)
    (Hz : Seed → HOut → K)
    (G : HOut → KyberCPAMsg P → KHat × KyberCPACoins P)
    (sk : KyberCCASecretKey P Seed) (c : KyberCPACiphertext P) : K :=
  let m' := kyberCPADec P sk.s c
  let (kHat', l') := G (Hpk sk.pk) m'
  let c' := kyberCPAEncDet P sk.pk m' l'
  if c' = c then Hk kHat' (Hc c) else Hz sk.z (Hc c)

/-- Honest recovery for `Kyber.CCA` (Algorithms 4–5): whenever `Kyber.CPA.Dec` recovers `m`,
the re-encryption check passes and `Kyber.CCA.Decaps` outputs the exact shared secret `K`. -/
theorem kyberCCADecaps_encapsDet_eq {P : KyberParams} {Seed HOut KHat K : Type}
    (Hpk : KyberCPAPublicKey P → HOut)
    (Hc : KyberCPACiphertext P → HOut)
    (Hk : KHat → HOut → K)
    (Hz : Seed → HOut → K)
    (G : HOut → KyberCPAMsg P → KHat × KyberCPACoins P)
    (sk : KyberCCASecretKey P Seed) (m : KyberCPAMsg P)
    (hdec : kyberCPADec P sk.s (kyberCCAEncapsDet Hpk Hc Hk G sk.pk m).1 = m) :
    kyberCCADecaps Hpk Hc Hk Hz G sk (kyberCCAEncapsDet Hpk Hc Hk G sk.pk m).1 =
      (kyberCCAEncapsDet Hpk Hc Hk G sk.pk m).2 := by
  simp only [kyberCCADecaps, kyberCCAEncapsDet] at hdec ⊢
  simp only [hdec, ↓reduceIte]

/-- Implicit pseudorandom rejection for `Kyber.CCA` (Algorithm 5): whenever re-encryption does
not reproduce `c`, `Kyber.CCA.Decaps` outputs the fallback key `H(z, H(c))`. -/
theorem kyberCCADecaps_of_reencrypt_ne {P : KyberParams} {Seed HOut KHat K : Type}
    (Hpk : KyberCPAPublicKey P → HOut)
    (Hc : KyberCPACiphertext P → HOut)
    (Hk : KHat → HOut → K)
    (Hz : Seed → HOut → K)
    (G : HOut → KyberCPAMsg P → KHat × KyberCPACoins P)
    (sk : KyberCCASecretKey P Seed) (c : KyberCPACiphertext P)
    (hbad : kyberCPAEncDet P sk.pk (kyberCPADec P sk.s c)
      (G (Hpk sk.pk) (kyberCPADec P sk.s c)).2 ≠ c) :
    kyberCCADecaps Hpk Hc Hk Hz G sk c = Hz sk.z (Hc c) := by
  simp only [kyberCCADecaps]
  exact ite_eq_right hbad

/-- **Definition 23 (KEM Correctness)** (`main.tex:456-458`, with corrected threshold `≥ 1 - δ`):
`Pr[Decaps(sk, c) = K | (pk, sk) ← KeyGen(); (c, K) ← Encaps(pk)] ≥ 1 - δ`. -/
def KEMOneMinusDeltaCorrect {PK SK CT K : Type} [DecidableEq K]
    (E : KEM PK SK CT K) (δ : ℝ) : Prop :=
  (1 : ℝ) - δ ≤
    ((ProbComp.eval (do
      let (pk, sk) ← E.keyGen
      let (c, key) ← E.encaps pk
      return decide (E.decaps sk c = some key))).toOuterMeasure {true}).toReal

/-- Lower-bound projection of `KEMOneMinusDeltaCorrect`. -/
theorem le_kemSuccessProb_of_oneMinusDeltaCorrect {PK SK CT K : Type} [DecidableEq K]
    {E : KEM PK SK CT K} {δ : ℝ} (h : KEMOneMinusDeltaCorrect E δ) :
    (1 : ℝ) - δ ≤
      ((ProbComp.eval (do
        let (pk, sk) ← E.keyGen
        let (c, key) ← E.encaps pk
        return decide (E.decaps sk c = some key))).toOuterMeasure {true}).toReal :=
  h

/-- Failure-probability characterization of `KEMOneMinusDeltaCorrect`. -/
theorem kemOneMinusDeltaCorrect_iff_fail_le {PK SK CT K : Type} [DecidableEq K]
    (E : KEM PK SK CT K) (δ : ℝ) :
    KEMOneMinusDeltaCorrect E δ ↔
      ((ProbComp.eval (do
        let (pk, sk) ← E.keyGen
        let (c, key) ← E.encaps pk
        return decide (E.decaps sk c = some key))).toOuterMeasure {false}).toReal ≤ δ := by
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by
    ext b; cases b <;> simp
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (ProbComp.eval (do
      let (pk, sk) ← E.keyGen
      let (c, key) ← E.encaps pk
      return decide (E.decaps sk c = some key))) {true}
  rw [hcompl] at hadd
  rw [KEMOneMinusDeltaCorrect]
  constructor <;> intro h <;> linarith

/-- Perfect KEM correctness (`Cslib.Crypto.KEM.Correct E`) implies `1`-correctness (`δ = 0`). -/
theorem kemOneMinusDeltaCorrect_zero_of_correct {PK SK CT K : Type} [DecidableEq K]
    {E : KEM PK SK CT K} (h : E.Correct) : KEMOneMinusDeltaCorrect E 0 := by
  rw [kemOneMinusDeltaCorrect_iff_fail_le]
  have hzero :
      (ProbComp.eval (do
        let (pk, sk) ← E.keyGen
        let (c, key) ← E.encaps pk
        return decide (E.decaps sk c = some key))).toOuterMeasure {false} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_singleton_right]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, not_exists, not_and]
    rintro ⟨pk, sk⟩ hkey ⟨c, key⟩ henc hfalse
    have hok := h (pk, sk) hkey (c, key) henc
    simp [hok] at hfalse
  rw [hzero, ENNReal.toReal_zero]

/-- Formalization note witness (`main.tex:457`): under the literal `≥ δ` wording on `main.tex:457`,
an always-failing KEM is `(1 - 1)`-correct (`KEMOneMinusDeltaCorrect E 1`) yet has success
probability `0 < 1`, violating `≥ δ` at `δ = 1`. -/
theorem kemCorrectness_literal_ge_delta_discrepancy :
    let E : KEM Unit Unit Unit Unit :=
      { keyGen := pure ((), ())
        encaps := fun _ => pure ((), ())
        decaps := fun _ _ => none }
    KEMOneMinusDeltaCorrect E 1 ∧
      ((ProbComp.eval (do
        let (pk, sk) ← E.keyGen
        let (c, key) ← E.encaps pk
        return decide (E.decaps sk c = some key))).toOuterMeasure {true}).toReal < 1 := by
  intro E
  have h0 :
      ((ProbComp.eval (do
        let (pk, sk) ← E.keyGen
        let (c, key) ← E.encaps pk
        return decide (E.decaps sk c = some key))).toOuterMeasure {true}).toReal = 0 := by
    simp [E]
  rw [KEMOneMinusDeltaCorrect, h0]
  norm_num

/-- **Fujisaki–Okamoto `(1 - δ)`-correctness transfer in the random-oracle model** (`main.tex:460`):
for any `ExplicitCoinPKE` that is `(1 - δ)`-correct (`P.DeltaCorrect δ`), any message distribution
`sampleMsg`, and any random-oracle distribution `sampleG` on `G : M → KHat × R` whose coin marginal
at every `m` equals `P.sampleCoins`, the FO implicit-rejection KEM satisfies
`Pr[Decaps(pk, sk, z, c) = K] ≥ 1 - δ`. -/
theorem fo_oneMinusDeltaCorrect_of_pke_deltaCorrect
    {PK SK M R CT Seed KHat K : Type} [Fintype M] [Nonempty M] [DecidableEq CT] [DecidableEq K]
    (P : ExplicitCoinPKE PK SK M R CT) {δ : ℝ}
    (hP : P.DeltaCorrect δ)
    (sampleMsg : ProbComp M)
    (sampleSeed : ProbComp Seed)
    (sampleG : PK → ProbComp (M → KHat × R))
    (hG : ∀ pk m, (ProbComp.eval (sampleG pk)).map (fun G => (G m).2) =
      ProbComp.eval P.sampleCoins)
    (Hk : KHat → CT → K)
    (Hz : Seed → CT → K) :
    let decaps (G : M → KHat × R) (pk : PK) (sk : SK) (z : Seed) (c : CT) : K :=
      match P.dec sk c with
      | none => Hz z c
      | some m' =>
        let (kHat', r') := G m'
        if P.encDet pk m' r' = c then Hk kHat' c else Hz z c
    let exp : ProbComp Bool := do
      let (pk, sk) ← P.keyGen
      let z ← sampleSeed
      let G ← sampleG pk
      let m ← sampleMsg
      let (kHat, r) := G m
      let c := P.encDet pk m r
      let key := Hk kHat c
      return decide (decaps G pk sk z c = key)
    (1 : ℝ) - δ ≤ ((ProbComp.eval exp).toOuterMeasure {true}).toReal := by
  intro decaps exp
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by
    ext b; cases b <;> simp
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (ProbComp.eval exp) {true}
  rw [hcompl] at hadd
  suffices hfail : ((ProbComp.eval exp).toOuterMeasure {false}).toReal ≤ δ by linarith
  have hpure_false : ∀ b : Bool, (PMF.pure b).toOuterMeasure {false} =
      if b = false then 1 else 0 := by
    intro b
    rw [PMF.toOuterMeasure_eq_tsum_mul_indicator, tsum_eq_single b]
    · cases b <;> simp
    · intro x hx; simp [PMF.pure_apply, hx]
  have hle_enn :
      (ProbComp.eval exp).toOuterMeasure {false} ≤
      P.keyGen.expect fun p => ENNReal.ofReal (P.keyPairMaxFailProb p.1 p.2) := by
    change (ProbComp.eval exp).toOuterMeasure {false} ≤
      ∑' p : PK × SK, (ProbComp.eval P.keyGen) p * ENNReal.ofReal (P.keyPairMaxFailProb p.1 p.2)
    simp only [exp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.toOuterMeasure_bind_apply,
      hpure_false]
    refine tsum_le_tsum (Pi.le_def.2 fun ⟨pk, sk⟩ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    calc (∑' z : Seed, (ProbComp.eval sampleSeed) z *
            ∑' G : M → KHat × R, (ProbComp.eval (sampleG pk)) G *
              ∑' m : M, (ProbComp.eval sampleMsg) m *
                if decide (decaps G pk sk z (P.encDet pk m (G m).2) =
                  Hk (G m).1 (P.encDet pk m (G m).2)) = false
                then 1 else 0)
        ≤ ∑' z : Seed, (ProbComp.eval sampleSeed) z *
            ENNReal.ofReal (P.keyPairMaxFailProb pk sk) := by
          refine tsum_le_tsum (Pi.le_def.2 fun z => mul_le_mul_of_nonneg_left ?_ zero_le)
          have hswap :
              (∑' G : M → KHat × R, (ProbComp.eval (sampleG pk)) G *
                ∑' m : M, (ProbComp.eval sampleMsg) m *
                  if decide (decaps G pk sk z (P.encDet pk m (G m).2) =
                    Hk (G m).1 (P.encDet pk m (G m).2)) = false
                  then 1 else 0) =
              ∑' m : M, (ProbComp.eval sampleMsg) m *
                ∑' G : M → KHat × R, (ProbComp.eval (sampleG pk)) G *
                  if decide (decaps G pk sk z (P.encDet pk m (G m).2) =
                    Hk (G m).1 (P.encDet pk m (G m).2)) = false
                  then 1 else 0 := by
            simp only [← ENNReal.tsum_mul_left]
            rw [tsum_comm]
            refine tsum_congr fun m => tsum_congr fun G => by ring
          rw [hswap]
          calc (∑' m : M, (ProbComp.eval sampleMsg) m *
                  ∑' G : M → KHat × R, (ProbComp.eval (sampleG pk)) G *
                    if decide (decaps G pk sk z (P.encDet pk m (G m).2) =
                      Hk (G m).1 (P.encDet pk m (G m).2)) = false
                    then 1 else 0)
              ≤ ∑' m : M, (ProbComp.eval sampleMsg) m *
                  ENNReal.ofReal (P.keyPairMaxFailProb pk sk) := by
                refine tsum_le_tsum (Pi.le_def.2 fun m => mul_le_mul_of_nonneg_left ?_ zero_le)
                have hGbound :
                    (∑' G : M → KHat × R, (ProbComp.eval (sampleG pk)) G *
                      if decide (decaps G pk sk z (P.encDet pk m (G m).2) =
                        Hk (G m).1 (P.encDet pk m (G m).2)) = false
                      then 1 else 0) ≤
                    (ProbComp.eval P.sampleCoins).toOuterMeasure
                      {r | P.dec sk (P.encDet pk m r) ≠ some m} := by
                  rw [← hG pk m, PMF.toOuterMeasure_map_apply,
                    PMF.toOuterMeasure_eq_tsum_mul_indicator]
                  refine tsum_le_tsum (Pi.le_def.2 fun G => mul_le_mul_of_nonneg_left ?_ zero_le)
                  by_cases hdec : P.dec sk (P.encDet pk m (G m).2) = some m
                  · have hok : decaps G pk sk z (P.encDet pk m (G m).2) =
                        Hk (G m).1 (P.encDet pk m (G m).2) := by
                      simp [decaps, hdec]
                    simp [hok]
                  · have hmem : G ∈ (fun G : M → KHat × R => (G m).2) ⁻¹'
                        {r | P.dec sk (P.encDet pk m r) ≠ some m} := hdec
                    simp only [Set.indicator_of_mem hmem, Pi.one_apply]
                    split_ifs <;> simp
                refine hGbound.trans ?_
                rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
                exact ENNReal.ofReal_le_ofReal (P.msgFailProb_le_keyPairMaxFailProb pk sk m)
            _ = ENNReal.ofReal (P.keyPairMaxFailProb pk sk) := by
                rw [ENNReal.tsum_mul_right, (ProbComp.eval sampleMsg).tsum_coe, one_mul]
      _ = ENNReal.ofReal (P.keyPairMaxFailProb pk sk) := by
          rw [ENNReal.tsum_mul_right, (ProbComp.eval sampleSeed).tsum_coe, one_mul]
  have hne :
      (P.keyGen.expect fun p => ENNReal.ofReal (P.keyPairMaxFailProb p.1 p.2)) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    refine ProbComp.expect_le_of_forall_support fun p _ => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (P.keyPairMaxFailProb_le_one p.1 p.2)
  exact (ENNReal.toReal_mono hne hle_enn).trans hP

/-- **Kyber.CCA `(1 - δ)`-correctness transfer** (`main.tex:460`): if `Kyber.CPA` is
`(1 - δ)`-correct and `G` is a random oracle (generating encryption coins distributed according to
`kyberCPASampleCoins P`), then `Kyber.CCA` (Algorithms 4–5) is also `(1 - δ)`-correct. -/
theorem kyberCCA_oneMinusDeltaCorrect_of_cpa (P : KyberParams) [NeZero P.q]
    {Seed HOut KHat K : Type} [DecidableEq K] {δ : ℝ}
    (hCPA : PKEOneMinusDeltaCorrect (kyberCPAPKE P) δ)
    (Hpk : KyberCPAPublicKey P → HOut)
    (Hc : KyberCPACiphertext P → HOut)
    (Hk : KHat → HOut → K)
    (Hz : Seed → HOut → K)
    (sampleMsg : ProbComp (KyberCPAMsg P))
    (sampleSeed : ProbComp Seed)
    (sampleG : ProbComp (HOut → KyberCPAMsg P → KHat × KyberCPACoins P))
    (hG : ∀ pk m, (ProbComp.eval sampleG).map (fun G => (G (Hpk pk) m).2) =
      ProbComp.eval (kyberCPASampleCoins P)) :
    let exp : ProbComp Bool := do
      let (pk, s) ← kyberCPAKeyGenProb P
      let z ← sampleSeed
      let G ← sampleG
      let m ← sampleMsg
      let (c, key) := kyberCCAEncapsDet Hpk Hc Hk G pk m
      return decide (kyberCCADecaps Hpk Hc Hk Hz G ⟨s, z, pk⟩ c = key)
    (1 : ℝ) - δ ≤ ((ProbComp.eval exp).toOuterMeasure {true}).toReal := by
  have hdelta : (kyberCPAPKE P).DeltaCorrect δ :=
    (pkeOneMinusDeltaCorrect_iff_deltaCorrect (kyberCPAPKE P) δ).1 hCPA
  have hfo := fo_oneMinusDeltaCorrect_of_pke_deltaCorrect (kyberCPAPKE P) hdelta sampleMsg
    sampleSeed (fun pk => (fun G => G (Hpk pk)) <$> sampleG)
    (fun pk m => by
      rw [ProbComp.eval_map, PMF.map_comp]
      exact hG pk m)
    (fun kHat c => Hk kHat (Hc c))
    (fun z c => Hz z (Hc c))
  refine le_trans hfo (le_of_eq ?_)
  congr 2
  simp only [kyberCPAPKE, kyberCCAEncapsDet, kyberCCADecaps, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  refine congrArg PMF.toOuterMeasure (congrArg _ (funext fun a =>
    congrArg _ (funext fun a₁ => congrArg _ (funext fun a₂ =>
      congrArg _ (funext fun a₃ => congrArg PMF.pure ?_)))))
  by_cases h : kyberCPAEncDet P a.1
      (kyberCPADec P a.2 (kyberCPAEncDet P a.1 a₃ (a₂ (Hpk a.1) a₃).2))
      (a₂ (Hpk a.1) (kyberCPADec P a.2 (kyberCPAEncDet P a.1 a₃ (a₂ (Hpk a.1) a₃).2))).2 =
      kyberCPAEncDet P a.1 a₃ (a₂ (Hpk a.1) a₃).2
  · simp [h]
  · simp [h]

/-- Non-degenerate witness on Kyber512 parameters (`n = 256, q = 3329, k = 2, d_t = d_u = 10,
d_v = 4`): concrete `Kyber.CPA` recovery for a non-zero message and non-zero secret under bounded
noise. -/
theorem witness_kyber512_cpa_and_cca_recovery :
    ∃ (A : Matrix (Fin kyber512.k) (Fin kyber512.k) (Fin kyber512.n → ZMod kyber512.q))
      (s e r e₁ : Fin kyber512.k → Fin kyber512.n → ZMod kyber512.q)
      (e₂ : Fin kyber512.n → ZMod kyber512.q)
      (m : KyberCPAMsg kyber512),
      m ≠ (fun _ => false) ∧ s ≠ 0 ∧
      kyberCPADec kyber512 s
        (kyberCPAEncDet kyber512 (kyberCPAKeyGenDet kyber512 A s e).1 m (r, e₁, e₂)) = m := by
  have : NeZero kyber512.q := ⟨by decide⟩
  let A : Matrix (Fin kyber512.k) (Fin kyber512.k) (Fin kyber512.n → ZMod kyber512.q) := 0
  let s : Fin kyber512.k → Fin kyber512.n → ZMod kyber512.q :=
    fun _ i => if i.val = 0 then 1 else 0
  let e : Fin kyber512.k → Fin kyber512.n → ZMod kyber512.q := 0
  let r : Fin kyber512.k → Fin kyber512.n → ZMod kyber512.q := 0
  let e₁ : Fin kyber512.k → Fin kyber512.n → ZMod kyber512.q := 0
  let e₂ : Fin kyber512.n → ZMod kyber512.q := 0
  let m : KyberCPAMsg kyber512 := fun i => decide (i.val % 2 = 0)
  refine ⟨A, s, e, r, e₁, e₂, m, ?_, ?_, ?_⟩
  · intro hm
    have h0 := congrFun hm ⟨0, by decide⟩
    simp [m] at h0
  · intro hs
    have h0 := congrFun (congrFun hs ⟨0, by decide⟩) ⟨0, by decide⟩
    simp only [s, Pi.zero_apply, ↓reduceIte] at h0
    have h1 : (1 : ZMod kyber512.q) ≠ 0 := by decide
    exact h1 h0
  · refine kyberCPA_decrypt_encrypt_eq_of_noise_lt kyber512 A s e r e₁ e₂ m ?_
    have hnoise_le : polyInfNorm (kyberCPAActualNoise kyber512 A s e r e₁ e₂ m) ≤ 104 := by
      have hcomp0 : ∀ d : ℕ,
          MLKEM.decompress kyber512.q d (MLKEM.compress kyber512.q d 0) = 0 := fun d => by
        simp only [MLKEM.compress, MLKEM.decompress, MLKEM.roundDiv,
          ZMod.val_zero, mul_zero, zero_add]
        have hq0 : kyber512.q / (2 * kyber512.q) = 0 := by decide
        have hd0 : 2 ^ d / (2 * 2 ^ d) = 0 := Nat.div_eq_of_lt (by
          have := Nat.two_pow_pos d; omega)
        simp [hq0, hd0]
      have hct : kyberCtError kyber512 A s e = 0 := by
        funext j i
        simp only [kyberCtError, Pi.sub_apply, decompressVec_apply, compressVec_apply,
          MLKEM.decompressPoly_apply, MLKEM.compressPoly_apply, Pi.zero_apply]
        have hzero : (moduleSISMap A s + e) j i = 0 := by
          simp only [A, e, moduleSISMap, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.zero_apply,
            zero_negacyclicMul, Finset.sum_const_zero]
        rw [hzero, hcomp0, sub_zero]
      have hcu : kyberCuError kyber512 A r e₁ = 0 := by
        funext j i
        simp only [kyberCuError, Pi.sub_apply, decompressVec_apply, compressVec_apply,
          MLKEM.decompressPoly_apply, MLKEM.compressPoly_apply, Pi.zero_apply]
        have hzero : (moduleSISMap A.transpose r + e₁) j i = 0 := by
          simp only [A, r, e₁, moduleSISMap, Matrix.transpose_zero, Pi.add_apply, Pi.zero_apply,
            add_zero, Matrix.zero_apply, zero_negacyclicMul, Finset.sum_const_zero]
        rw [hzero, hcomp0, sub_zero]
      have hnoise_eq :
          kyberCPAActualNoise kyber512 A s e r e₁ e₂ m = kyberCvError kyber512 A s e r e₂ m := by
        simp [kyberCPAActualNoise, e, r, e₁, e₂, hct, hcu, innerPoly]
      rw [hnoise_eq, kyberCvError]
      have hthm1 := polyInfNorm_decompressPoly_compressPoly_sub_le (q := kyber512.q) kyber512.dv
        (innerPoly (decompressVec kyber512.q kyber512.dt
          (compressVec kyber512.q kyber512.dt (moduleSISMap A s + e))) r + e₂ +
          kyberMessagePoly kyber512 m)
      have h104 : roundNearest ((kyber512.q : ℚ) / (2 ^ (kyber512.dv + 1) : ℕ)) = 104 := by
        rw [roundNearest_natDiv_eq_roundDiv (by decide)]
        decide
      exact_mod_cast hthm1.trans_eq h104
    exact lt_of_le_of_lt hnoise_le (by decide)

end Papers.arxiv_2501_13733
