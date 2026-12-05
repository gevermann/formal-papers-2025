module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilu Dong, Rouzbeh Behnia, Attila A. Yavuz,
   Syed Rafiul Hussain, "Securing 5G Bootstrapping: A Two-Layer IBS Authentication Protocol",
   arXiv:2502.04915, https://arxiv.org/abs/2502.04915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Identification
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrIdentification
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Definitions for the Two-Layer IBS Authentication Protocol (`E2IBS`)

Core cryptographic definitions from Yilu Dong, Rouzbeh Behnia, Attila A. Yavuz, and
Syed Rafiul Hussain, *"Securing 5G Bootstrapping: A Two-Layer IBS Authentication Protocol"*
(`arXiv:2502.04915`):

- **Definition 1** (`def:ibs`, `main.tex:197-208`): Identity-based signature scheme (`IBSScheme`)
  and completeness (`IBSScheme.Correct`) in the two-random-oracle model.
- **Definition 2** (`def:eucma`, `main.tex:210-217`): Existential unforgeability under chosen
  message attack (`IBSForger`, `IBSForger.CallBounded`, `ibsEufCmaGame`).
- **Definition 3** (`def:ecdl`, `main.tex:219-221`): The Elliptic Curve Discrete Logarithm problem
  (`ecdlGame`).
- **Algorithm 1** (`alg:IBS`, `main.tex:356-402`): The two-layer identity-based signature scheme
  `E2IBS` (`E2IBSParams`, `e2ibsExtract`, `e2ibsSign`, `e2ibsVerify`, `e2ibsScheme`, and its
  ideal-PRF random-oracle EU-CMA game `e2ibsIdealEufCmaGame`).
- **Algorithm 2** (`alg:IBS_lawful`, `main.tex:410-448`): Key generation for robust security and
  fine-grained lawful interception (`userKeyGen`, `lawfulExtract`, `arisPartialKeyVerify`,
  `cmpKey`, `lawfulExtractWithSeq`, `CompromisedPKGForger`, `compromisedPkgGame`).
-/

public section

namespace Papers.arxiv_2502_04915

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature Cslib.Crypto.Protocols.SigmaProtocol

/-! ## Two-Oracle Random Oracle Model -/

/-- Disjoint-sum oracle specification for two independent random oracles `H₁ : Q₁ → D₁` and
`H₂ : Q₂ → D₂`. -/
abbrev TwoOracleSpec (Q₁ D₁ Q₂ D₂ : Type) : OracleSpec (Q₁ ⊕ Q₂) :=
  (fun _ : Q₁ => D₁) ⊕ₒ (fun _ : Q₂ => D₂)

/-- Lazy stateful handler for two independent uniform random oracles `H₁ : Q₁ → D₁` and
`H₂ : Q₂ → D₂`, maintaining separate association-list caches. -/
@[expose] noncomputable def twoOracle {Q₁ Q₂ : Type} (D₁ D₂ : Type)
    [DecidableEq Q₁] [DecidableEq Q₂] [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂] :
    (q : Q₁ ⊕ Q₂) → StateT (List (Q₁ × D₁) × List (Q₂ × D₂)) PMF (TwoOracleSpec Q₁ D₁ Q₂ D₂ q)
  | .inl q₁ => fun (c₁, c₂) => (ROMSignature.oracle D₁ q₁ c₁).map fun (d, c₁') => (d, (c₁', c₂))
  | .inr q₂ => fun (c₁, c₂) => (ROMSignature.oracle D₂ q₂ c₂).map fun (d, c₂') => (d, (c₁, c₂'))

/-! ## Definition 1: Identity-Based Signature Scheme (`def:ibs`) -/

/-- **Definition 1 (`def:ibs`, `main.tex:197-208`)**: An identity-based signature scheme
`IBS = (Setup, KeyGen/Extract, Sign, Verify)` in the two-random-oracle model (`H₁, H₂`). -/
structure IBSScheme (MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type) where
  /-- `(msk, mpk) ← Setup(1^κ)`: draws the master secret key and master public key. -/
  setup : PMF (MSK × MPK)
  /-- Random coins used by key extraction. -/
  ExtractCoins : Type
  /-- Draws the key-extraction coins for an identity `U`. -/
  extractCoins : MSK → ID → PMF ExtractCoins
  /-- `(sk_U, C_U) ← Extract(msk, U)`: extracts a user secret key and commitment using `H₁, H₂`. -/
  extract : MSK → ID → ExtractCoins → OracleComp (TwoOracleSpec Q₁ D₁ Q₂ D₂) (SK × Comm)
  /-- Random coins used by signing. -/
  SignCoins : Type
  /-- Draws signing coins for a secret key and message. -/
  signCoins : SK → Msg → PMF SignCoins
  /-- `σ ← Sign(m, sk_U)`: signs message `m` with `sk_U`, querying `H₁, H₂`. -/
  sign : SK → Msg → SignCoins → OracleComp (TwoOracleSpec Q₁ D₁ Q₂ D₂) Sig
  /-- `Verify(m, σ, U, C_U, mpk)`: verifies a signature against identity `U`, commitment `C_U`,
  and master public key `mpk`. -/
  verify : MPK → ID → Comm → Msg → Sig → OracleComp (TwoOracleSpec Q₁ D₁ Q₂ D₂) Bool

/-- **Completeness of an IBS scheme**: for every setup key pair, every user identity `u`, every
message `m`, and every initial state of the two random oracles, honestly extracting `(sk_u, C_u)`,
signing `m` with `sk_u`, and verifying against `(u, C_u, mpk)` under the shared oracles outputs
`true`. -/
@[expose] def IBSScheme.Correct {MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type}
    [DecidableEq Q₁] [DecidableEq Q₂] [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (scheme : IBSScheme MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) : Prop :=
  ∀ keys ∈ scheme.setup.support, ∀ u ecoins, ecoins ∈ (scheme.extractCoins keys.1 u).support →
    ∀ caches,
      ∀ ext ∈ ((interpret (twoOracle D₁ D₂) (scheme.extract keys.1 u ecoins)).run caches).support,
      ∀ m scoins, scoins ∈ (scheme.signCoins ext.1.1 m).support →
      ∀ signed ∈ ((interpret (twoOracle D₁ D₂) (scheme.sign ext.1.1 m scoins)).run ext.2).support,
      ∀ verified ∈ ((interpret (twoOracle D₁ D₂)
        (scheme.verify keys.2 u ext.1.2 m signed.1)).run signed.2).support,
      verified.1 = true

/-! ## Definition 2: EU-CMA Security Experiment for IBS (`def:eucma`) -/

/-- Oracle queries available to an EU-CMA adversary in Definition 2 (`def:eucma`,
`main.tex:210-217`) in the two-random-oracle model: corruption `O_Corrupt(U)`, signing
`O_Sign(m, U)`, and hash queries to `H₁` and `H₂`. -/
inductive IBSOracleQuery (ID Msg Q₁ Q₂ : Type) where
  /-- Corruption query `O_Corrupt(U)` returning `(sk_U, C_U)`. -/
  | corrupt (user : ID)
  /-- Signing query `O_Sign(m, U)` returning `(σ_{m, U}, C_U)`. -/
  | sign (msg : Msg) (user : ID)
  /-- Random-oracle query to `H₁`. -/
  | hash1 (query : Q₁)
  /-- Random-oracle query to `H₂`. -/
  | hash2 (query : Q₂)

/-- Oracle response specification for an IBS EU-CMA adversary. -/
abbrev IBSOracleSpec (ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type) :
    OracleSpec (IBSOracleQuery ID Msg Q₁ Q₂) :=
  IBSOracleQuery.rec
    (fun _ => SK × Comm) (fun _ _ => Sig × Comm) (fun _ => D₁) (fun _ => D₂)

/-- An EU-CMA adversary against an IBS scheme (`def:eucma`, `main.tex:210-217`): draws explicit
coins, receives `mpk`, queries `O_Corrupt`, `O_Sign`, `H₁`, `H₂`, and outputs a candidate forgery
`(U*, m*, σ*)`. -/
structure IBSForger (MPK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type) where
  /-- Type of the adversary's random coins. -/
  Coins : Type
  /-- Distribution of the adversary's random coins. -/
  coins : PMF Coins
  /-- Adaptive oracle computation returning `(U*, m*, σ*)`. -/
  forge : MPK → Coins →
    OracleComp (IBSOracleSpec ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) (ID × Msg × Sig)

/-- Query cost indicator for `O_Corrupt` calls. -/
@[expose] def corruptCost {ID Msg Q₁ Q₂ : Type} : IBSOracleQuery ID Msg Q₁ Q₂ → ℕ
  | .corrupt _ => 1
  | _ => 0

/-- Query cost indicator for `O_Sign` calls. -/
@[expose] def ibsSignCost {ID Msg Q₁ Q₂ : Type} : IBSOracleQuery ID Msg Q₁ Q₂ → ℕ
  | .sign _ _ => 1
  | _ => 0

/-- Query cost indicator for `H₁` calls. -/
@[expose] def hash1Cost {ID Msg Q₁ Q₂ : Type} : IBSOracleQuery ID Msg Q₁ Q₂ → ℕ
  | .hash1 _ => 1
  | _ => 0

/-- Query cost indicator for `H₂` calls. -/
@[expose] def hash2Cost {ID Msg Q₁ Q₂ : Type} : IBSOracleQuery ID Msg Q₁ Q₂ → ℕ
  | .hash2 _ => 1
  | _ => 0

/-- Query budget on an IBS forger: at most `Qc` corruption queries, `Qs` signing queries,
`Qh1` queries to `H₁`, and `Qh2` queries to `H₂` on every execution path. -/
@[expose] def IBSForger.CallBounded {MPK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type}
    (A : IBSForger MPK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) (Qc Qs Qh1 Qh2 : ℕ) : Prop :=
  ∀ mpk coins,
    IsCostBounded corruptCost (A.forge mpk coins) Qc ∧
    IsCostBounded ibsSignCost (A.forge mpk coins) Qs ∧
    IsCostBounded hash1Cost (A.forge mpk coins) Qh1 ∧
    IsCostBounded hash2Cost (A.forge mpk coins) Qh2

/-- Challenger state during the general IBS EU-CMA experiment `ibsEufCmaGame`: cached per-user
keys `(U, sk_U, C_U)`, the two random-oracle caches, the list of corrupted identities, and the
list of signed `(U, m)` pairs. -/
@[ext] structure IBSGameState (ID SK Comm Msg Q₁ D₁ Q₂ D₂ : Type) where
  /-- Extracted key pairs `(U, sk_U, C_U)` cached per identity. -/
  users : List (ID × SK × Comm)
  /-- Lazy cache for random oracle `H₁`. -/
  h1Cache : List (Q₁ × D₁)
  /-- Lazy cache for random oracle `H₂`. -/
  h2Cache : List (Q₂ × D₂)
  /-- Identities queried to `O_Corrupt`. -/
  corrupted : List ID
  /-- `(U, m)` pairs queried to `O_Sign`. -/
  signed : List (ID × Msg)

/-- Extract `(sk_U, C_U)` for identity `u` using the cached entry if `u` was already extracted,
or running `scheme.extract` and caching the result otherwise. -/
@[expose] noncomputable def ibsExtractCached {MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type}
    [DecidableEq ID] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (scheme : IBSScheme MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) (msk : MSK) (u : ID)
    (st : IBSGameState ID SK Comm Msg Q₁ D₁ Q₂ D₂) :
    PMF ((SK × Comm) × IBSGameState ID SK Comm Msg Q₁ D₁ Q₂ D₂) :=
  match st.users.lookup u with
  | some pair => PMF.pure (pair, st)
  | none => do
    let ecoins ← scheme.extractCoins msk u
    let res ← (interpret (twoOracle D₁ D₂) (scheme.extract msk u ecoins)).run
      (st.h1Cache, st.h2Cache)
    return (res.1, { st with
      users := (u, res.1) :: st.users
      h1Cache := res.2.1
      h2Cache := res.2.2 })

/-- Challenger oracle handler for the general IBS EU-CMA experiment (`def:eucma`). -/
@[expose] noncomputable def ibsHandler {MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type}
    [DecidableEq ID] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (scheme : IBSScheme MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) (msk : MSK) :
    (q : IBSOracleQuery ID Msg Q₁ Q₂) →
      StateT (IBSGameState ID SK Comm Msg Q₁ D₁ Q₂ D₂) PMF
        (IBSOracleSpec ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ q)
  | .corrupt u => fun st => do
    let (pair, st') ← ibsExtractCached scheme msk u st
    return (pair, { st' with corrupted := u :: st'.corrupted })
  | .sign m u => fun st => do
    let (pair, st') ← ibsExtractCached scheme msk u st
    let scoins ← scheme.signCoins pair.1 m
    let res ← (interpret (twoOracle D₁ D₂) (scheme.sign pair.1 m scoins)).run
      (st'.h1Cache, st'.h2Cache)
    return ((res.1, pair.2), { st' with
      h1Cache := res.2.1
      h2Cache := res.2.2
      signed := (u, m) :: st'.signed })
  | .hash1 q₁ => fun st =>
    (ROMSignature.oracle D₁ q₁ st.h1Cache).map fun (d, c₁') => (d, { st with h1Cache := c₁' })
  | .hash2 q₂ => fun st =>
    (ROMSignature.oracle D₂ q₂ st.h2Cache).map fun (d, c₂') => (d, { st with h2Cache := c₂' })

/-- **Definition 2 (`def:eucma`, `main.tex:210-217`)**: The EU-CMA experiment `Expt^{EU-CMA}_IBS`
in the two-random-oracle model. The adversary wins if it outputs `(U*, m*, σ*)` that verifies
under `U*`'s commitment `C_{U*}` and `mpk`, with `U*` never corrupted and `(U*, m*)` never signed
by `O_Sign`. -/
@[expose] noncomputable def ibsEufCmaGame {MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type}
    [DecidableEq ID] [DecidableEq Msg] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (scheme : IBSScheme MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂)
    (A : IBSForger MPK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) : Game := do
  let (msk, mpk) ← scheme.setup
  let coins ← A.coins
  let ((uStar, mStar, sigStar), st) ←
    (interpret (ibsHandler scheme msk) (A.forge mpk coins)).run ⟨[], [], [], [], []⟩
  let (pairStar, st') ← ibsExtractCached scheme msk uStar st
  let (ok, _) ← (interpret (twoOracle D₁ D₂)
    (scheme.verify mpk uStar pairStar.2 mStar sigStar)).run (st'.h1Cache, st'.h2Cache)
  return (ok && !st'.corrupted.contains uStar && !st'.signed.contains (uStar, mStar))

/-! ## Definition 3: Elliptic Curve Discrete Logarithm Problem (`def:ecdl`) -/

/-- **Definition 3 (`def:ecdl`, `main.tex:219-221`)**: The discrete logarithm experiment in an
additive prime-order group `(G, +, 0)` with generator `P` (such as a prime-order subgroup of an
elliptic curve `E(𝔽_q)`): sample uniform `a ∈ ZMod p`, give `Q = a • P` to `solver`, and accept
iff the solver's output `a'` satisfies `a' • P = Q`. Directly wraps `Cslib`'s `oneWayGame` and
`schnorrKeyGen`. -/
@[expose] noncomputable def ecdlGame {p : ℕ} [NeZero p] {G : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    (P : G) (solver : G → PMF (ZMod p)) : Game :=
  oneWayGame (schnorrKeyGen P) (fun a Q => a • P = Q) solver

/-! ## Algorithm 1: The Two-Layer IBS Scheme `E2IBS` (`alg:IBS`) -/

/-- Combinatorial parameters `(t, k, κ)` for `E2IBS` (`alg:IBS`, `main.tex:351, 362`): `t` master
public-key elements, `k` subset indices per extraction, and `C(t, k) ≥ 2^κ`. -/
@[ext] structure E2IBSParams where
  /-- Number `t` of master public-key components `Z_1, ..., Z_t`. -/
  t : ℕ
  /-- Number `k` of indices output by `H₁`. -/
  k : ℕ
  /-- Security parameter `κ`. -/
  kappa : ℕ
  /-- `t > 0` so `Fin t` is nonempty. -/
  t_pos : 0 < t
  /-- `k > 0` so `Fin k` is nonempty. -/
  k_pos : 0 < k
  /-- The `k`-combinatorial bound `C(t, k) ≥ 2^κ` (`main.tex:351, 362`). -/
  comb_bound : 2 ^ kappa ≤ t.choose k

/-- Public-key aggregate `∑_{i=1}^k Z[j_i]` in `E2IBS` (`alg:IBS`, `main.tex:397`). -/
@[expose] def e2ibsPubKeySum {G : Type*} [AddCommMonoid G] {t k : ℕ}
    (mpk : Fin t → G) (idx : Fin k → Fin t) : G :=
  ∑ i : Fin k, mpk (idx i)

/-- Secret-key aggregate `∑_{i=1}^k z_{j_i}` in `E2IBS` (`alg:IBS`, `main.tex:377`). -/
@[expose] def e2ibsSecKeySum {p t k : ℕ}
    (z : Fin t → ZMod p) (idx : Fin k → Fin t) : ZMod p :=
  ∑ i : Fin k, z (idx i)

/-- Effective public key `PK_U = ∑_{i=1}^k Z[j_i] + C_U` of user `U` for index tuple `idx` and
commitment `C_U` (`alg:IBS`, `main.tex:397`). -/
@[expose] def e2ibsEffectivePK {G : Type*} [AddCommMonoid G] {t k : ℕ}
    (mpk : Fin t → G) (idx : Fin k → Fin t) (comm : G) : G :=
  e2ibsPubKeySum mpk idx + comm

/-- **Algorithm 1 (`alg:IBS`, `main.tex:369-379`), `Extract`**: given master PRF `prf`, basepoint
`P`, and user identity `u`, computes `u_s = prf (.inr u)`, `C_U = u_s • P`, queries
`idx ← H₁(u, C_U)`, and outputs `(∑_{i=1}^k prf (.inl (idx i)) + u_s, C_U)`. -/
@[expose] def e2ibsExtract {p t k : ℕ} {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (prf : Fin t ⊕ ID → ZMod p) (u : ID) :
    OracleComp (TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch) (ZMod p × G) :=
  let uScalar := prf (.inr u)
  let comm := uScalar • P
  (fun idx => (e2ibsSecKeySum (fun i => prf (.inl i)) idx + uScalar, comm)) <$>
    OracleComp.query (spec := TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch) (.inl (u, comm))

/-- **Algorithm 1 (`alg:IBS`, `main.tex:382-389`), `Sign`**: given basepoint `P`, challenge
embedding `ι : Ch ↪ ZMod p`, user secret key `sk`, message `m`, and nonce `r : ZMod p`, queries
`h ← H₂(m, r • P)` and outputs `(r - ι h * sk, h)`. -/
@[expose] def e2ibsSign {p t k : ℕ} {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (ι : Ch ↪ ZMod p) (sk : ZMod p) (m : Msg) (r : ZMod p) :
    OracleComp (TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch) (ZMod p × Ch) :=
  (fun h => (r - ι h * sk, h)) <$>
    OracleComp.query (spec := TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch)
      (.inr (m, r • P))

/-- **Algorithm 1 (`alg:IBS`, `main.tex:392-400`), `Verify`**: given `mpk`, identity `u`,
commitment `comm`, message `m`, and signature `(s, h)`, queries `idx ← H₁(u, comm)`, computes
`R' = s • P + ι h • (∑_i mpk (idx i) + comm)`, queries `h' ← H₂(m, R')`, and returns
`decide (h = h')`. -/
@[expose] def e2ibsVerify {p t k : ℕ} {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (mpk : Fin t → G) (u : ID) (comm : G) (m : Msg)
    (sig : ZMod p × Ch) :
    OracleComp (TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch) Bool := do
  let idx ← OracleComp.query (spec := TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch)
    (.inl (u, comm))
  let R' := sig.1 • P + ι sig.2 • e2ibsEffectivePK mpk idx comm
  let h' ← OracleComp.query (spec := TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch)
    (.inr (m, R'))
  return decide (sig.2 = h')

/-- **Algorithm 1 (`alg:IBS`, `main.tex:356-402`), full PRF-instantiated `E2IBS` scheme**:
instantiates `IBSScheme` with master key space `Key` and pseudorandom function
`F : Key → (Fin t ⊕ ID) → ZMod p`. -/
@[expose] noncomputable def e2ibsScheme {p t k : ℕ} [NeZero p] {Key G ID Msg Ch : Type}
    [Fintype Key] [Nonempty Key] [AddCommGroup G] [Module (ZMod p) G] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (F : Key → (Fin t ⊕ ID) → ZMod p) :
    IBSScheme (Fin t → G) Key ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch where
  setup := (PMF.uniformOfFintype Key).map fun msk => (msk, fun i => F msk (.inl i) • P)
  ExtractCoins := Unit
  extractCoins _ _ := PMF.pure ()
  extract msk u _ := e2ibsExtract (k := k) (Msg := Msg) (Ch := Ch) P (F msk) u
  SignCoins := ZMod p
  signCoins _ _ := PMF.uniformOfFintype (ZMod p)
  sign sk m r := e2ibsSign (t := t) (k := k) (ID := ID) P ι sk m r
  verify mpk u comm m sig := e2ibsVerify P ι mpk u comm m sig

/-! ### Ideal-PRF Random-Oracle EU-CMA Game for `E2IBS` -/

/-- State of the ideal-PRF random-oracle EU-CMA challenger for `E2IBS` (`main.tex:459-476`),
where master secrets `z : Fin t → ZMod p` and per-user secrets `u_U : ZMod p` are drawn
independently and uniformly at random. -/
@[ext] structure E2IBSIdealState (p t k : ℕ) (G ID Msg Ch : Type) where
  /-- Lazily sampled per-user secret scalars `u_U ∈ ZMod p` (with `C_U = u_U • P`). -/
  uTable : List (ID × ZMod p)
  /-- Lazy cache for `H₁ : ID × G → (Fin k → Fin t)`. -/
  h1Cache : List ((ID × G) × (Fin k → Fin t))
  /-- Lazy cache for `H₂ : Msg × G → Ch`. -/
  h2Cache : List ((Msg × G) × Ch)
  /-- Identities queried to `O_Corrupt`. -/
  corrupted : List ID
  /-- `(U, m)` pairs queried to `O_Sign`. -/
  signed : List (ID × Msg)

/-- Lazily retrieve or sample `u_U ∈ ZMod p` for identity `u` in `E2IBSIdealState`. -/
@[expose] noncomputable def idealGetUserScalar {p t k : ℕ} [NeZero p] {G ID Msg Ch : Type}
    [DecidableEq ID] (u : ID) (st : E2IBSIdealState p t k G ID Msg Ch) :
    PMF (ZMod p × E2IBSIdealState p t k G ID Msg Ch) :=
  (ROMSignature.oracle (ZMod p) u st.uTable).map fun (uVal, uTable') =>
    (uVal, { st with uTable := uTable' })

/-- Oracle handler for the ideal-PRF EU-CMA game of `E2IBS` (`main.tex:466-476`). -/
@[expose] noncomputable def e2ibsIdealHandler {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (z : Fin t → ZMod p) :
    (q : IBSOracleQuery ID Msg (ID × G) (Msg × G)) →
      StateT (E2IBSIdealState p t k G ID Msg Ch) PMF
        (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
          (ID × G) (Fin k → Fin t) (Msg × G) Ch q)
  | .corrupt u => fun st => do
    let (uVal, st₁) ← idealGetUserScalar u st
    let comm := uVal • P
    let (idx, c₁') ← ROMSignature.oracle (Fin k → Fin t) (u, comm) st₁.h1Cache
    let sk := e2ibsSecKeySum z idx + uVal
    return ((sk, comm), { st₁ with h1Cache := c₁', corrupted := u :: st₁.corrupted })
  | .sign m u => fun st => do
    let (uVal, st₁) ← idealGetUserScalar u st
    let comm := uVal • P
    let (idx, c₁') ← ROMSignature.oracle (Fin k → Fin t) (u, comm) st₁.h1Cache
    let sk := e2ibsSecKeySum z idx + uVal
    let r ← PMF.uniformOfFintype (ZMod p)
    let (h, c₂') ← ROMSignature.oracle Ch (m, r • P) st₁.h2Cache
    let s := r - ι h * sk
    return (((s, h), comm), { st₁ with
      h1Cache := c₁'
      h2Cache := c₂'
      signed := (u, m) :: st₁.signed })
  | .hash1 q₁ => fun st =>
    (ROMSignature.oracle (Fin k → Fin t) q₁ st.h1Cache).map fun (d, c₁') =>
      (d, { st with h1Cache := c₁' })
  | .hash2 q₂ => fun st =>
    (ROMSignature.oracle Ch q₂ st.h2Cache).map fun (d, c₂') =>
      (d, { st with h2Cache := c₂' })

/-- Ideal-PRF EU-CMA security experiment for `E2IBS` (Algorithm 1, `main.tex:356-402, 451-480`):
master secrets `z : Fin t → ZMod p` and user secrets `u_U : ZMod p` are independent uniform
scalars (matching the proof setup on `main.tex:466, 472`), and `H₁, H₂` are lazy random
oracles. -/
@[expose] noncomputable def e2ibsIdealEufCmaGame {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p)
    (A : IBSForger (Fin t → G) ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch) : Game := do
  let z ← PMF.uniformOfFintype (Fin t → ZMod p)
  let mpk : Fin t → G := fun i => z i • P
  let coins ← A.coins
  let ((uStar, mStar, sigStar), st) ←
    (interpret (e2ibsIdealHandler P ι z) (A.forge mpk coins)).run ⟨[], [], [], [], []⟩
  let (uVal, st₁) ← idealGetUserScalar uStar st
  let commStar := uVal • P
  let (idxStar, c₁') ← ROMSignature.oracle (Fin k → Fin t) (uStar, commStar) st₁.h1Cache
  let R' := sigStar.1 • P + ι sigStar.2 • e2ibsEffectivePK mpk idxStar commStar
  let (h', _) ← ROMSignature.oracle Ch (mStar, R') st₁.h2Cache
  let _ := c₁'
  return (decide (sigStar.2 = h') &&
    !st₁.corrupted.contains uStar && !st₁.signed.contains (uStar, mStar))

/-! ## Algorithm 2: Robust Key Generation & Fine-Grained Lawful Interception (`alg:IBS_lawful`) -/

/-- **Algorithm 2 (`alg:IBS_lawful`, `main.tex:412-421`), `UserKG`**: user selects uniform
`u₁ ∈ ZMod p` and computes commitment `Q_U = u₁ • P`. -/
@[expose] noncomputable def userKeyGen {p : ℕ} [NeZero p] {G : Type}
    [AddCommGroup G] [Module (ZMod p) G] (P : G) : PMF (ZMod p × G) :=
  schnorrKeyGen P

/-- Output triple `(z_U, B_U, C_U)` returned by the PKG in Algorithm 2 (`main.tex:434`). -/
@[ext] structure LawfulExtractOutput (p : ℕ) (G : Type) where
  /-- PKG's partial secret key `z_U = ∑_{i=1}^k z_{j_i} + u_2`. -/
  partialSecret : ZMod p
  /-- PKG's commitment `B_U = u_2 • P`. -/
  pkgComm : G
  /-- Combined user commitment `C_U = Q_U + B_U`. -/
  combinedComm : G

/-- **Algorithm 2 (`alg:IBS_lawful`, `main.tex:424-435`), `Extract`**: given PKG secrets `prf`,
user identity `u`, and user commitment `Q_U`, computes `u₂ = prf (.inr u)`, `B_U = u₂ • P`,
`C_U = Q_U + B_U`, queries `idx ← H₁(u, C_U)`, and outputs `(∑ z_{j_i} + u₂, B_U, C_U)`. -/
@[expose] def lawfulExtract {p t k : ℕ} {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (prf : Fin t ⊕ ID → ZMod p) (u : ID) (userComm : G) :
    OracleComp (TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch)
      (LawfulExtractOutput p G) :=
  let u2 := prf (.inr u)
  let pkgComm := u2 • P
  let combinedComm := userComm + pkgComm
  (fun idx =>
    ⟨e2ibsSecKeySum (fun i => prf (.inl i)) idx + u2, pkgComm, combinedComm⟩) <$>
    OracleComp.query (spec := TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch)
      (.inl (u, combinedComm))

/-- **Algorithm 2 with sequence number (`main.tex:408, 527`)**: embeds a user-supplied sequence
number `seq : ℕ` into the input `((u, seq), C_U)` of `H₁` for fine-grained lawful interception
and key reissuance. -/
@[expose] def lawfulExtractWithSeq {p t k : ℕ} {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (prf : Fin t ⊕ (ID × ℕ) → ZMod p) (u : ID) (seq : ℕ) (userComm : G) :
    OracleComp (TwoOracleSpec ((ID × ℕ) × G) (Fin k → Fin t) (Msg × G) Ch)
      (LawfulExtractOutput p G) :=
  lawfulExtract P prf (u, seq) userComm

/-- **ARIS partial-key verification (`main.tex:487`)**: verifies that the PKG's partial key
`(z_U, B_U, C_U)` satisfies `z_U • P = ∑_{i=1}^k mpk(idx_i) + B_U` and `C_U = Q_U + B_U`. -/
@[expose] def arisPartialKeyVerify {p t k : ℕ} {G : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    (P : G) (mpk : Fin t → G) (userComm : G) (idx : Fin k → Fin t)
    (out : LawfulExtractOutput p G) : Bool :=
  decide (out.partialSecret • P = e2ibsPubKeySum mpk idx + out.pkgComm ∧
    out.combinedComm = userComm + out.pkgComm)

/-- **Algorithm 2 (`alg:IBS_lawful`, `main.tex:438-446`), `CmpKey`**: combines the user's secret
`u₁` with the PKG's partial secret `z_U` into the final signing key `x_U = u₁ + z_U`. -/
@[expose] def cmpKey {p : ℕ} (u₁ zU : ZMod p) : ZMod p :=
  u₁ + zU

/-- An adaptive compromised-PKG adversary against Algorithm 2 (`main.tex:482-488`). Given the
honest user's commitment `Q_U = u₁ • P`, the compromised PKG (which knows `msk` and all PKG
secrets) chooses `(mpk, U, idx, B_U, z_U)` in Stage 1, and in Stage 2 queries the user's signing
oracle under `x_U = u₁ + z_U` and random oracle `H₂`, aiming to forge a valid signature on a
fresh message `m*`. -/
structure CompromisedPKGForger (p t k : ℕ) (G ID Msg Ch : Type) where
  /-- Type of the compromised PKG's random coins. -/
  Coins : Type
  /-- Distribution of the compromised PKG's random coins. -/
  coins : PMF Coins
  /-- Internal state passed from key-issuance (Stage 1) to forgery (Stage 2). -/
  State : Type
  /-- Stage 1: given user commitment `Q_U` and coins, the compromised PKG produces
  `(mpk, idx, pkgOut, state)` where `pkgOut = (z_U, B_U, C_U)` and `idx` is the `H₁` index tuple
  for `(U, C_U)`. -/
  issue : G → Coins → (Fin t → G) × (Fin k → Fin t) × LawfulExtractOutput p G × State
  /-- Stage 2: interacting with the user's `E2IBS` signing oracle `Msg → ZMod p × Ch` and
  random oracle `H₂ : Msg × G → Ch`, outputs a candidate forgery `(m*, (s*, h*))`. -/
  forge : State → OracleComp (ForgerSpec Msg (Msg × G) (ZMod p × Ch) Ch) (Msg × (ZMod p × Ch))

/-- Query budget for Stage 2 of a compromised-PKG adversary: at most `Qs` signing queries and
`Qh2` queries to `H₂`. -/
@[expose] def CompromisedPKGForger.CallBounded {p t k : ℕ} {G ID Msg Ch : Type}
    (A : CompromisedPKGForger p t k G ID Msg Ch) (Qs Qh2 : ℕ) : Prop :=
  ∀ Q coins,
    let st := (A.issue Q coins).2.2.2
    IsCostBounded signingCost (A.forge st) Qs ∧
    IsCostBounded hashCost (A.forge st) Qh2

/-- Signing and `H₂` oracle handler for Stage 2 of the compromised-PKG game under the user's
combined signing key `x_U = cmpKey u₁ z_U`. -/
@[expose] noncomputable def compromisedPkgHandler {p : ℕ} [NeZero p] {G Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G] [DecidableEq Msg]
    [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (sk : ZMod p) :
    (q : Msg ⊕ (Msg × G)) →
      StateT (List ((Msg × G) × Ch) × List Msg) PMF
        (ForgerSpec Msg (Msg × G) (ZMod p × Ch) Ch q)
  | .inl m => fun (cache, signed) => do
    let r ← PMF.uniformOfFintype (ZMod p)
    let (h, cache') ← ROMSignature.oracle Ch (m, r • P) cache
    return ((r - ι h * sk, h), (cache', m :: signed))
  | .inr q₂ => fun (cache, signed) =>
    (ROMSignature.oracle Ch q₂ cache).map fun (h, cache') => (h, (cache', signed))

/-- Compromised-PKG security experiment for Algorithm 2 (`main.tex:482-488`):
1. The honest user runs `(u₁, Q_U) ← UserKG(P)`.
2. The compromised PKG runs Stage 1 on `Q_U` to supply `(mpk, idx, out, st)`.
3. The user verifies the PKG's partial key via `arisPartialKeyVerify` (`main.tex:487`) and
   computes `x_U = cmpKey u₁ out.partialSecret`.
4. The compromised PKG runs Stage 2 with signing oracle access under `x_U` and random oracle
   `H₂`, winning iff ARIS verification passed, its forgery `(m*, (s*, h*))` verifies under
   `(mpk, idx, out.combinedComm)`, and `m*` was never signed. -/
@[expose] noncomputable def compromisedPkgGame {p t k : ℕ} [NeZero p] {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G] [DecidableEq Msg]
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (A : CompromisedPKGForger p t k G ID Msg Ch) : Game := do
  let (u₁, userComm) ← userKeyGen P
  let coins ← A.coins
  let (mpk, idx, out, st) := A.issue userComm coins
  let arisOk := arisPartialKeyVerify P mpk userComm idx out
  let sk := cmpKey u₁ out.partialSecret
  let ((mStar, sigStar), (cache, signed)) ←
    (interpret (compromisedPkgHandler P ι sk) (A.forge st)).run ([], [])
  let R' := sigStar.1 • P + ι sigStar.2 • e2ibsEffectivePK mpk idx out.combinedComm
  let (h', _) ← ROMSignature.oracle Ch (mStar, R') cache
  return (arisOk && decide (sigStar.2 = h') && !signed.contains mStar)

/-! ## Semantic API Lemmas -/

/-- Left-branch evaluation of `twoOracle` updates only the first random-oracle cache. -/
theorem twoOracle_inl {Q₁ Q₂ D₁ D₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (q₁ : Q₁) (c₁ : List (Q₁ × D₁)) (c₂ : List (Q₂ × D₂)) :
    twoOracle D₁ D₂ (Sum.inl q₁) (c₁, c₂) =
      (ROMSignature.oracle D₁ q₁ c₁).map fun p => (p.1, (p.2, c₂)) := rfl

/-- Right-branch evaluation of `twoOracle` updates only the second random-oracle cache. -/
theorem twoOracle_inr {Q₁ Q₂ D₁ D₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (q₂ : Q₂) (c₁ : List (Q₁ × D₁)) (c₂ : List (Q₂ × D₂)) :
    twoOracle D₁ D₂ (Sum.inr q₂) (c₁, c₂) =
      (ROMSignature.oracle D₂ q₂ c₂).map fun p => (p.1, (c₁, p.2)) := rfl

/-- `corruptCost` equals `1` on a corruption query. -/
@[simp] theorem corruptCost_corrupt {ID Msg Q₁ Q₂ : Type} (u : ID) :
    corruptCost (Msg := Msg) (Q₁ := Q₁) (Q₂ := Q₂) (.corrupt u) = 1 := rfl

/-- `corruptCost` equals `0` on a signing query. -/
@[simp] theorem corruptCost_sign {ID Msg Q₁ Q₂ : Type} (m : Msg) (u : ID) :
    corruptCost (Q₁ := Q₁) (Q₂ := Q₂) (.sign m u) = 0 := rfl

/-- `corruptCost` equals `0` on an `H₁` query. -/
@[simp] theorem corruptCost_hash1 {ID Msg Q₁ Q₂ : Type} (q₁ : Q₁) :
    corruptCost (ID := ID) (Msg := Msg) (Q₂ := Q₂) (.hash1 q₁) = 0 := rfl

/-- `corruptCost` equals `0` on an `H₂` query. -/
@[simp] theorem corruptCost_hash2 {ID Msg Q₁ Q₂ : Type} (q₂ : Q₂) :
    corruptCost (ID := ID) (Msg := Msg) (Q₁ := Q₁) (.hash2 q₂) = 0 := rfl

/-- `ibsSignCost` equals `0` on a corruption query. -/
@[simp] theorem ibsSignCost_corrupt {ID Msg Q₁ Q₂ : Type} (u : ID) :
    ibsSignCost (Msg := Msg) (Q₁ := Q₁) (Q₂ := Q₂) (.corrupt u) = 0 := rfl

/-- `ibsSignCost` equals `1` on a signing query. -/
@[simp] theorem ibsSignCost_sign {ID Msg Q₁ Q₂ : Type} (m : Msg) (u : ID) :
    ibsSignCost (Q₁ := Q₁) (Q₂ := Q₂) (.sign m u) = 1 := rfl

/-- `ibsSignCost` equals `0` on an `H₁` query. -/
@[simp] theorem ibsSignCost_hash1 {ID Msg Q₁ Q₂ : Type} (q₁ : Q₁) :
    ibsSignCost (ID := ID) (Msg := Msg) (Q₂ := Q₂) (.hash1 q₁) = 0 := rfl

/-- `ibsSignCost` equals `0` on an `H₂` query. -/
@[simp] theorem ibsSignCost_hash2 {ID Msg Q₁ Q₂ : Type} (q₂ : Q₂) :
    ibsSignCost (ID := ID) (Msg := Msg) (Q₁ := Q₁) (.hash2 q₂) = 0 := rfl

/-- `hash1Cost` equals `0` on a corruption query. -/
@[simp] theorem hash1Cost_corrupt {ID Msg Q₁ Q₂ : Type} (u : ID) :
    hash1Cost (Msg := Msg) (Q₁ := Q₁) (Q₂ := Q₂) (.corrupt u) = 0 := rfl

/-- `hash1Cost` equals `0` on a signing query. -/
@[simp] theorem hash1Cost_sign {ID Msg Q₁ Q₂ : Type} (m : Msg) (u : ID) :
    hash1Cost (Q₁ := Q₁) (Q₂ := Q₂) (.sign m u) = 0 := rfl

/-- `hash1Cost` equals `1` on an `H₁` query. -/
@[simp] theorem hash1Cost_hash1 {ID Msg Q₁ Q₂ : Type} (q₁ : Q₁) :
    hash1Cost (ID := ID) (Msg := Msg) (Q₂ := Q₂) (.hash1 q₁) = 1 := rfl

/-- `hash1Cost` equals `0` on an `H₂` query. -/
@[simp] theorem hash1Cost_hash2 {ID Msg Q₁ Q₂ : Type} (q₂ : Q₂) :
    hash1Cost (ID := ID) (Msg := Msg) (Q₁ := Q₁) (.hash2 q₂) = 0 := rfl

/-- `hash2Cost` equals `0` on a corruption query. -/
@[simp] theorem hash2Cost_corrupt {ID Msg Q₁ Q₂ : Type} (u : ID) :
    hash2Cost (Msg := Msg) (Q₁ := Q₁) (Q₂ := Q₂) (.corrupt u) = 0 := rfl

/-- `hash2Cost` equals `0` on a signing query. -/
@[simp] theorem hash2Cost_sign {ID Msg Q₁ Q₂ : Type} (m : Msg) (u : ID) :
    hash2Cost (Q₁ := Q₁) (Q₂ := Q₂) (.sign m u) = 0 := rfl

/-- `hash2Cost` equals `0` on an `H₁` query. -/
@[simp] theorem hash2Cost_hash1 {ID Msg Q₁ Q₂ : Type} (q₁ : Q₁) :
    hash2Cost (ID := ID) (Msg := Msg) (Q₂ := Q₂) (.hash1 q₁) = 0 := rfl

/-- `hash2Cost` equals `1` on an `H₂` query. -/
@[simp] theorem hash2Cost_hash2 {ID Msg Q₁ Q₂ : Type} (q₂ : Q₂) :
    hash2Cost (ID := ID) (Msg := Msg) (Q₁ := Q₁) (.hash2 q₂) = 1 := rfl

/-- Cached hit branch of `ibsExtractCached`. -/
theorem ibsExtractCached_of_lookup_some {MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type}
    [DecidableEq ID] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (scheme : IBSScheme MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) (msk : MSK) (u : ID)
    (st : IBSGameState ID SK Comm Msg Q₁ D₁ Q₂ D₂) {pair : SK × Comm}
    (hl : st.users.lookup u = some pair) :
    ibsExtractCached scheme msk u st = PMF.pure (pair, st) := by
  unfold ibsExtractCached; rw [hl]

/-- Cache miss branch of `ibsExtractCached`. -/
theorem ibsExtractCached_of_lookup_none {MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type}
    [DecidableEq ID] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (scheme : IBSScheme MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) (msk : MSK) (u : ID)
    (st : IBSGameState ID SK Comm Msg Q₁ D₁ Q₂ D₂)
    (hl : st.users.lookup u = none) :
    ibsExtractCached scheme msk u st =
      (scheme.extractCoins msk u).bind fun ecoins =>
        ((interpret (twoOracle D₁ D₂) (scheme.extract msk u ecoins)).run
          (st.h1Cache, st.h2Cache)).bind fun res =>
        PMF.pure (res.1, { st with
          users := (u, res.1) :: st.users
          h1Cache := res.2.1
          h2Cache := res.2.2 }) := by
  unfold ibsExtractCached; rw [hl]; rfl

/-- Corruption query behavior of `ibsHandler`. -/
theorem ibsHandler_corrupt {MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type}
    [DecidableEq ID] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (scheme : IBSScheme MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) (msk : MSK) (u : ID)
    (st : IBSGameState ID SK Comm Msg Q₁ D₁ Q₂ D₂) :
    ibsHandler scheme msk (.corrupt u) st =
      (ibsExtractCached scheme msk u st).bind fun (pair, st') =>
        PMF.pure (pair, { st' with corrupted := u :: st'.corrupted }) := rfl

/-- Signing query behavior of `ibsHandler`. -/
theorem ibsHandler_sign {MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type}
    [DecidableEq ID] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (scheme : IBSScheme MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) (msk : MSK) (m : Msg) (u : ID)
    (st : IBSGameState ID SK Comm Msg Q₁ D₁ Q₂ D₂) :
    ibsHandler scheme msk (.sign m u) st =
      (ibsExtractCached scheme msk u st).bind fun (pair, st') =>
        (scheme.signCoins pair.1 m).bind fun scoins =>
          ((interpret (twoOracle D₁ D₂) (scheme.sign pair.1 m scoins)).run
            (st'.h1Cache, st'.h2Cache)).bind fun res =>
          PMF.pure ((res.1, pair.2), { st' with
            h1Cache := res.2.1
            h2Cache := res.2.2
            signed := (u, m) :: st'.signed }) := rfl

/-- `H₁` query behavior of `ibsHandler`. -/
theorem ibsHandler_hash1 {MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type}
    [DecidableEq ID] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (scheme : IBSScheme MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) (msk : MSK) (q₁ : Q₁)
    (st : IBSGameState ID SK Comm Msg Q₁ D₁ Q₂ D₂) :
    ibsHandler scheme msk (.hash1 q₁) st =
      (ROMSignature.oracle D₁ q₁ st.h1Cache).map fun p => (p.1, { st with h1Cache := p.2 }) := rfl

/-- `H₂` query behavior of `ibsHandler`. -/
theorem ibsHandler_hash2 {MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type}
    [DecidableEq ID] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (scheme : IBSScheme MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) (msk : MSK) (q₂ : Q₂)
    (st : IBSGameState ID SK Comm Msg Q₁ D₁ Q₂ D₂) :
    ibsHandler scheme msk (.hash2 q₂) st =
      (ROMSignature.oracle D₂ q₂ st.h2Cache).map fun p => (p.1, { st with h2Cache := p.2 }) := rfl

/-- Bind characterization of `ibsEufCmaGame`. -/
theorem ibsEufCmaGame_eq_bind {MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂ : Type}
    [DecidableEq ID] [DecidableEq Msg] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]
    (scheme : IBSScheme MPK MSK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂)
    (A : IBSForger MPK ID SK Comm Msg Sig Q₁ D₁ Q₂ D₂) :
    ibsEufCmaGame scheme A =
      scheme.setup.bind fun (msk, mpk) =>
        A.coins.bind fun coins =>
          ((interpret (ibsHandler scheme msk) (A.forge mpk coins)).run
            ⟨[], [], [], [], []⟩).bind fun ((uStar, mStar, sigStar), st) =>
            (ibsExtractCached scheme msk uStar st).bind fun (pairStar, st') =>
              ((interpret (twoOracle D₁ D₂)
                (scheme.verify mpk uStar pairStar.2 mStar sigStar)).run
                (st'.h1Cache, st'.h2Cache)).bind fun (ok, _) =>
                PMF.pure (ok && !st'.corrupted.contains uStar &&
                  !st'.signed.contains (uStar, mStar)) := rfl

/-- Characterization of `ecdlGame` as `oneWayGame` on `schnorrKeyGen`. -/
theorem ecdlGame_eq_oneWayGame {p : ℕ} [NeZero p] {G : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    (P : G) (solver : G → PMF (ZMod p)) :
    ecdlGame P solver = oneWayGame (schnorrKeyGen P) (fun a Q => a • P = Q) solver := rfl

/-- Summation formula for `e2ibsPubKeySum`. -/
theorem e2ibsPubKeySum_eq_sum {G : Type*} [AddCommMonoid G] {t k : ℕ}
    (mpk : Fin t → G) (idx : Fin k → Fin t) :
    e2ibsPubKeySum mpk idx = ∑ i : Fin k, mpk (idx i) := rfl

/-- Summation formula for `e2ibsSecKeySum`. -/
theorem e2ibsSecKeySum_eq_sum {p t k : ℕ} (z : Fin t → ZMod p) (idx : Fin k → Fin t) :
    e2ibsSecKeySum z idx = ∑ i : Fin k, z (idx i) := rfl

/-- Additive formula for `e2ibsEffectivePK`. -/
theorem e2ibsEffectivePK_eq_add {G : Type*} [AddCommMonoid G] {t k : ℕ}
    (mpk : Fin t → G) (idx : Fin k → Fin t) (comm : G) :
    e2ibsEffectivePK mpk idx comm = e2ibsPubKeySum mpk idx + comm := rfl

/-- Oracle-program characterization of `e2ibsExtract`. -/
theorem e2ibsExtract_eq_map_query {p t k : ℕ} {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (prf : Fin t ⊕ ID → ZMod p) (u : ID) :
    e2ibsExtract (k := k) (Msg := Msg) (Ch := Ch) P prf u =
      (fun idx => (e2ibsSecKeySum (fun i => prf (.inl i)) idx + prf (.inr u), prf (.inr u) • P)) <$>
        OracleComp.query (spec := TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch)
          (.inl (u, prf (.inr u) • P)) := rfl

/-- Oracle-program characterization of `e2ibsSign`. -/
theorem e2ibsSign_eq_map_query {p t k : ℕ} {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (ι : Ch ↪ ZMod p) (sk : ZMod p) (m : Msg) (r : ZMod p) :
    e2ibsSign (t := t) (k := k) (ID := ID) P ι sk m r =
      (fun h => (r - ι h * sk, h)) <$>
        OracleComp.query (spec := TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch)
          (.inr (m, r • P)) := rfl

/-- Oracle-program characterization of `e2ibsVerify`. -/
theorem e2ibsVerify_eq_bind {p t k : ℕ} {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (mpk : Fin t → G) (u : ID) (comm : G) (m : Msg) (sig : ZMod p × Ch) :
    e2ibsVerify P ι mpk u comm m sig =
      (OracleComp.query (spec := TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch)
        (.inl (u, comm)) >>= fun idx =>
        OracleComp.query (spec := TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch)
          (.inr (m, sig.1 • P + ι sig.2 • e2ibsEffectivePK mpk idx comm)) >>= fun h' =>
          pure (decide (sig.2 = h'))) := rfl

/-- `setup` distribution of `e2ibsScheme`. -/
theorem e2ibsScheme_setup {p t k : ℕ} [NeZero p] {Key G ID Msg Ch : Type}
    [Fintype Key] [Nonempty Key] [AddCommGroup G] [Module (ZMod p) G] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (F : Key → (Fin t ⊕ ID) → ZMod p) :
    (e2ibsScheme (k := k) (Msg := Msg) P ι F).setup =
      (PMF.uniformOfFintype Key).map fun msk => (msk, fun i => F msk (.inl i) • P) := rfl

/-- `extractCoins` distribution of `e2ibsScheme`. -/
theorem e2ibsScheme_extractCoins {p t k : ℕ} [NeZero p] {Key G ID Msg Ch : Type}
    [Fintype Key] [Nonempty Key] [AddCommGroup G] [Module (ZMod p) G] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (F : Key → (Fin t ⊕ ID) → ZMod p) (msk : Key) (u : ID) :
    (e2ibsScheme (k := k) (Msg := Msg) P ι F).extractCoins msk u = PMF.pure () := rfl

/-- `extract` program of `e2ibsScheme`. -/
theorem e2ibsScheme_extract {p t k : ℕ} [NeZero p] {Key G ID Msg Ch : Type}
    [Fintype Key] [Nonempty Key] [AddCommGroup G] [Module (ZMod p) G] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (F : Key → (Fin t ⊕ ID) → ZMod p) (msk : Key) (u : ID)
    (c : (e2ibsScheme (k := k) (Msg := Msg) P ι F).ExtractCoins) :
    (e2ibsScheme (k := k) (Msg := Msg) P ι F).extract msk u c =
      e2ibsExtract (k := k) (Msg := Msg) (Ch := Ch) P (F msk) u := rfl

/-- `signCoins` distribution of `e2ibsScheme`. -/
theorem e2ibsScheme_signCoins {p t k : ℕ} [NeZero p] {Key G ID Msg Ch : Type}
    [Fintype Key] [Nonempty Key] [AddCommGroup G] [Module (ZMod p) G] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (F : Key → (Fin t ⊕ ID) → ZMod p) (sk : ZMod p) (m : Msg) :
    (e2ibsScheme (k := k) (Msg := Msg) P ι F).signCoins sk m =
      PMF.uniformOfFintype (ZMod p) := rfl

/-- `sign` program of `e2ibsScheme`. -/
theorem e2ibsScheme_sign {p t k : ℕ} [NeZero p] {Key G ID Msg Ch : Type}
    [Fintype Key] [Nonempty Key] [AddCommGroup G] [Module (ZMod p) G] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (F : Key → (Fin t ⊕ ID) → ZMod p)
    (sk : ZMod p) (m : Msg) (r : ZMod p) :
    (e2ibsScheme (k := k) (Msg := Msg) P ι F).sign sk m r =
      e2ibsSign (t := t) (k := k) (ID := ID) P ι sk m r := rfl

/-- `verify` program of `e2ibsScheme`. -/
theorem e2ibsScheme_verify {p t k : ℕ} [NeZero p] {Key G ID Msg Ch : Type}
    [Fintype Key] [Nonempty Key] [AddCommGroup G] [Module (ZMod p) G] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (F : Key → (Fin t ⊕ ID) → ZMod p)
    (mpk : Fin t → G) (u : ID) (comm : G) (m : Msg) (sig : ZMod p × Ch) :
    (e2ibsScheme (k := k) P ι F).verify mpk u comm m sig =
      e2ibsVerify P ι mpk u comm m sig := rfl

/-- Cache-miss extraction step for `e2ibsScheme` in terms of `ROMSignature.oracle`. -/
theorem ibsExtractCached_e2ibs_none {p t k : ℕ} [NeZero p] [NeZero t]
    {Key G ID Msg Ch : Type} [Fintype Key] [Nonempty Key]
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (F : Key → Fin t ⊕ ID → ZMod p) (msk : Key) (u : ID)
    (st : IBSGameState ID (ZMod p) G Msg (ID × G) (Fin k → Fin t) (Msg × G) Ch)
    (hl : st.users.lookup u = none) :
    ibsExtractCached (e2ibsScheme P ι F) msk u st =
      (ROMSignature.oracle (Fin k → Fin t) (u, F msk (.inr u) • P) st.h1Cache).map fun c1 =>
        let pair := (e2ibsSecKeySum (fun i => F msk (.inl i)) c1.1 + F msk (.inr u),
          F msk (.inr u) • P)
        (pair, { st with users := (u, pair) :: st.users, h1Cache := c1.2 }) := by
  unfold ibsExtractCached e2ibsScheme e2ibsExtract
  rw [hl]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    interpret_map, interpret_query, StateT.run_map, twoOracle, PMF.monad_map_eq_map,
    PMF.bind_map]
  dsimp only [StateT.run]
  rw [PMF.bind_map, ← PMF.bind_pure_comp]
  rfl

/-- Signing step for `e2ibsScheme` in terms of uniform nonce draw and `ROMSignature.oracle`. -/
theorem e2ibsScheme_sign_bind {p t k : ℕ} [NeZero p] [NeZero t]
    {Key G ID Msg Ch α : Type} [Fintype Key] [Nonempty Key]
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (F : Key → Fin t ⊕ ID → ZMod p) (sk : ZMod p) (m : Msg)
    (c1 : List ((ID × G) × (Fin k → Fin t))) (c2 : List ((Msg × G) × Ch))
    (f : (ZMod p × Ch) × (List ((ID × G) × (Fin k → Fin t)) × List ((Msg × G) × Ch)) → PMF α) :
    ((e2ibsScheme P ι F).signCoins sk m).bind (fun r =>
      ((OracleComp.interpret (twoOracle (Fin k → Fin t) Ch)
        ((e2ibsScheme P ι F).sign sk m r)).run (c1, c2)).bind f) =
    (PMF.uniformOfFintype (ZMod p)).bind fun r =>
      (ROMSignature.oracle Ch (m, r • P) c2).bind fun res =>
        f ((r - ι res.1 * sk, res.1), (c1, res.2)) := by
  unfold e2ibsScheme e2ibsSign
  simp only [interpret_map, interpret_query, StateT.run_map, twoOracle, PMF.monad_map_eq_map,
    PMF.bind_map]
  dsimp only [StateT.run]
  simp only [PMF.bind_map]
  rfl

/-- Map characterization of `idealGetUserScalar`. -/
theorem idealGetUserScalar_eq_map {p t k : ℕ} [NeZero p] {G ID Msg Ch : Type}
    [DecidableEq ID] (u : ID) (st : E2IBSIdealState p t k G ID Msg Ch) :
    idealGetUserScalar u st =
      (ROMSignature.oracle (ZMod p) u st.uTable).map fun p =>
        (p.1, { st with uTable := p.2 }) := rfl

/-- Corruption query behavior of `e2ibsIdealHandler`. -/
theorem e2ibsIdealHandler_corrupt {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (z : Fin t → ZMod p) (u : ID)
    (st : E2IBSIdealState p t k G ID Msg Ch) :
    e2ibsIdealHandler P ι z (.corrupt u) st =
      (idealGetUserScalar u st).bind fun (uVal, st₁) =>
        (ROMSignature.oracle (Fin k → Fin t) (u, uVal • P) st₁.h1Cache).bind fun (idx, c₁') =>
          PMF.pure ((e2ibsSecKeySum z idx + uVal, uVal • P),
            { st₁ with h1Cache := c₁', corrupted := u :: st₁.corrupted }) := rfl

/-- Signing query behavior of `e2ibsIdealHandler`. -/
theorem e2ibsIdealHandler_sign {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (z : Fin t → ZMod p) (m : Msg) (u : ID)
    (st : E2IBSIdealState p t k G ID Msg Ch) :
    e2ibsIdealHandler P ι z (.sign m u) st =
      (idealGetUserScalar u st).bind fun (uVal, st₁) =>
        (ROMSignature.oracle (Fin k → Fin t) (u, uVal • P) st₁.h1Cache).bind fun (idx, c₁') =>
          (PMF.uniformOfFintype (ZMod p)).bind fun r =>
            (ROMSignature.oracle Ch (m, r • P) st₁.h2Cache).bind fun (h, c₂') =>
              PMF.pure (((r - ι h * (e2ibsSecKeySum z idx + uVal), h), uVal • P),
                { st₁ with h1Cache := c₁', h2Cache := c₂', signed := (u, m) :: st₁.signed }) := rfl

/-- `H₁` query behavior of `e2ibsIdealHandler`. -/
theorem e2ibsIdealHandler_hash1 {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (z : Fin t → ZMod p) (q₁ : ID × G)
    (st : E2IBSIdealState p t k G ID Msg Ch) :
    e2ibsIdealHandler P ι z (.hash1 q₁) st =
      (ROMSignature.oracle (Fin k → Fin t) q₁ st.h1Cache).map fun p =>
        (p.1, { st with h1Cache := p.2 }) := rfl

/-- `H₂` query behavior of `e2ibsIdealHandler`. -/
theorem e2ibsIdealHandler_hash2 {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (z : Fin t → ZMod p) (q₂ : Msg × G)
    (st : E2IBSIdealState p t k G ID Msg Ch) :
    e2ibsIdealHandler P ι z (.hash2 q₂) st =
      (ROMSignature.oracle Ch q₂ st.h2Cache).map fun p =>
        (p.1, { st with h2Cache := p.2 }) := rfl

/-- Bind characterization of `e2ibsIdealEufCmaGame`. -/
theorem e2ibsIdealEufCmaGame_eq_bind {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p)
    (A : IBSForger (Fin t → G) ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch) :
    e2ibsIdealEufCmaGame P ι A =
      (PMF.uniformOfFintype (Fin t → ZMod p)).bind fun z =>
        A.coins.bind fun coins =>
          ((interpret (e2ibsIdealHandler P ι z) (A.forge (fun i => z i • P) coins)).run
            ⟨[], [], [], [], []⟩).bind fun ((uStar, mStar, sigStar), st) =>
            (idealGetUserScalar uStar st).bind fun (uVal, st₁) =>
              (ROMSignature.oracle (Fin k → Fin t) (uStar, uVal • P) st₁.h1Cache).bind
                fun (idxStar, _) =>
                (ROMSignature.oracle Ch (mStar, sigStar.1 • P +
                  ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxStar (uVal • P))
                  st₁.h2Cache).bind fun (h', _) =>
                  PMF.pure (decide (sigStar.2 = h') &&
                    !st₁.corrupted.contains uStar && !st₁.signed.contains (uStar, mStar)) := rfl

/-- Characterization of `userKeyGen` as `schnorrKeyGen`. -/
theorem userKeyGen_eq_schnorrKeyGen {p : ℕ} [NeZero p] {G : Type}
    [AddCommGroup G] [Module (ZMod p) G] (P : G) :
    userKeyGen (p := p) P = schnorrKeyGen P := rfl

/-- Oracle-program characterization of `lawfulExtract`. -/
theorem lawfulExtract_eq_map_query {p t k : ℕ} {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (prf : Fin t ⊕ ID → ZMod p) (u : ID) (userComm : G) :
    lawfulExtract (k := k) (Msg := Msg) (Ch := Ch) P prf u userComm =
      (fun idx => ⟨e2ibsSecKeySum (fun i => prf (.inl i)) idx + prf (.inr u),
        prf (.inr u) • P, userComm + prf (.inr u) • P⟩) <$>
        OracleComp.query (spec := TwoOracleSpec (ID × G) (Fin k → Fin t) (Msg × G) Ch)
          (.inl (u, userComm + prf (.inr u) • P)) := rfl

/-- Boolean equation characterizing `arisPartialKeyVerify`. -/
theorem arisPartialKeyVerify_eq_decide {p t k : ℕ} {G : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    (P : G) (mpk : Fin t → G) (userComm : G) (idx : Fin k → Fin t)
    (out : LawfulExtractOutput p G) :
    arisPartialKeyVerify P mpk userComm idx out =
      decide (out.partialSecret • P = e2ibsPubKeySum mpk idx + out.pkgComm ∧
        out.combinedComm = userComm + out.pkgComm) := rfl

/-- Additive formula for `cmpKey`. -/
theorem cmpKey_eq_add {p : ℕ} (u₁ zU : ZMod p) :
    cmpKey u₁ zU = u₁ + zU := rfl

/-- Signing query behavior of `compromisedPkgHandler`. -/
theorem compromisedPkgHandler_inl {p : ℕ} [NeZero p] {G Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G] [DecidableEq Msg]
    [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (sk : ZMod p) (m : Msg)
    (cache : List ((Msg × G) × Ch)) (signed : List Msg) :
    compromisedPkgHandler P ι sk (.inl m) (cache, signed) =
      (PMF.uniformOfFintype (ZMod p)).bind fun r =>
        (ROMSignature.oracle Ch (m, r • P) cache).bind fun (h, cache') =>
          PMF.pure ((r - ι h * sk, h), (cache', m :: signed)) := rfl

/-- `H₂` query behavior of `compromisedPkgHandler`. -/
theorem compromisedPkgHandler_inr {p : ℕ} [NeZero p] {G Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G] [DecidableEq Msg]
    [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (sk : ZMod p) (q₂ : Msg × G)
    (cache : List ((Msg × G) × Ch)) (signed : List Msg) :
    compromisedPkgHandler P ι sk (.inr q₂) (cache, signed) =
      (ROMSignature.oracle Ch q₂ cache).map fun p => (p.1, (p.2, signed)) := rfl

/-- Bind characterization of `compromisedPkgGame`. -/
theorem compromisedPkgGame_eq_bind {p t k : ℕ} [NeZero p] {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G] [DecidableEq Msg]
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (A : CompromisedPKGForger p t k G ID Msg Ch) :
    compromisedPkgGame P ι A =
      (userKeyGen P).bind fun (u₁, userComm) =>
        A.coins.bind fun coins =>
          let (mpk, idx, out, st) := A.issue userComm coins
          let arisOk := arisPartialKeyVerify P mpk userComm idx out
          let sk := cmpKey u₁ out.partialSecret
          ((interpret (compromisedPkgHandler P ι sk) (A.forge st)).run ([], [])).bind
            fun ((mStar, sigStar), (cache, signed)) =>
            (ROMSignature.oracle Ch
              (mStar, sigStar.1 • P + ι sigStar.2 • e2ibsEffectivePK mpk idx out.combinedComm)
              cache).bind fun (h', _) =>
              PMF.pure (arisOk && decide (sigStar.2 = h') && !signed.contains mStar) := rfl

end Papers.arxiv_2502_04915
