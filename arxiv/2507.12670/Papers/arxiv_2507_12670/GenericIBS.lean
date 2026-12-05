module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shogo Murasaki, Kazumasa Omote, Keita
   Emura, "On the Consideration of Vanity Address Generation via Identity-Based Signatures",
   arXiv:2507.12670, https://arxiv.org/abs/2507.12670. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Generic Certificate-Based Construction of Identity-Based Signatures

Formalization of Section 3 (first half) of *On the Consideration of Vanity Address Generation via
Identity-Based Signatures* (`arXiv:2507.12670`, `main.tex:274-294`), following the generic
certificate-based IBS construction from any digital signature scheme (Bellare–Namprempre–Neven
2004, Dodis–Katz–Xu–Yung 2003, Gentry–Silverberg 2002) built directly on
`Cslib.Crypto.Signature.Scheme`.

## Main definitions

* `Papers.arxiv_2507_12670.IBSScheme`, `IBSScheme.Correct`: identity-based signature scheme
  `(IBS.Setup, IBS.KeyDer, IBS.Sign, IBS.Verify)` and correctness.
* `Papers.arxiv_2507_12670.CertIBSUserKey`, `CertIBSSig`, `certIBS`: generic certificate-based
  IBS construction from `Cslib.Crypto.Signature.Scheme` (`main.tex:279-290`).
* `Papers.arxiv_2507_12670.IBSQuery`, `IBSAdversary`, `ufIdCmaExperiment`: adaptive chosen-ID
  and chosen-message existential unforgeability (UF-ID-CMA) experiment (`main.tex:293`).
* `Papers.arxiv_2507_12670.type1Forger`, `type2Forger`: concrete EUF-CMA forger reductions for
  Type I (uncertified `(vk*, ID*)`) and Type II (certified uncorrupted `ID*`) forgeries.

## Main results

* `Papers.arxiv_2507_12670.certIBS_correct`: correctness of `certIBS` from `S.Correct`.
* `Papers.arxiv_2507_12670.certIBS_ufIdCma_le_eufCma`: concrete security reduction showing that
  for any injective certificate encoding `pair` and any `Q`-query UF-ID-CMA adversary `A`,
  `Adv_UF-ID-CMA(A) ≤ Adv_EUF-CMA(type1Forger A) + Q · Adv_EUF-CMA(type2Forger Q A)`
  (`main.tex:293`).
* `Papers.arxiv_2507_12670.certIBS_ufIdCma_negligible`: asymptotic corollary establishing
  negligible UF-ID-CMA advantage whenever the underlying signature family is EUF-CMA secure and
  the adversary's query count is polynomially bounded (`main.tex:293`).
* `Papers.arxiv_2507_12670.certIBS_nonvacuity`: unconditional non-degenerate inhabitation of
  the generic certificate-based IBS correctness and security hypotheses.
-/

public section

namespace Papers.arxiv_2507_12670

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### General Identity-Based Signature Schemes and Certificate-Based Construction -/

/-- An identity-based signature scheme `IBS = (IBS.Setup, IBS.KeyDer, IBS.Sign, IBS.Verify)`
(`main.tex:276-290`). -/
structure IBSScheme (MPK MSK ID USK M IBSSig : Type) where
  /-- Master key generation `(mpk, msk) ← IBS.Setup`. -/
  setup : ProbComp (MPK × MSK)
  /-- User key derivation `sigk_ibs ← IBS.KeyDer(msk, ID)`. -/
  keyDer : MSK → ID → ProbComp USK
  /-- Signing `σ_ibs ← IBS.Sign(sigk_ibs, M)`. -/
  sign : USK → M → ProbComp IBSSig
  /-- Deterministic verification `IBS.Verify(mpk, ID, σ_ibs, M)`. -/
  verify : MPK → ID → IBSSig → M → Bool

/-- An IBS scheme is correct when every honest signature produced under an honestly derived key for
identity `id` verifies under `(mpk, id)`. -/
def IBSScheme.Correct {MPK MSK ID USK M IBSSig : Type}
    (I : IBSScheme MPK MSK ID USK M IBSSig) : Prop :=
  ∀ keys ∈ (ProbComp.eval I.setup).support,
    ∀ id, ∀ usk ∈ (ProbComp.eval (I.keyDer keys.2 id)).support,
      ∀ m, ∀ σ ∈ (ProbComp.eval (I.sign usk m)).support,
        I.verify keys.1 id σ m = true

/-- User secret signing key `sigk_ibs = (cert, vk_sig, sigk_sig)` in the certificate-based IBS
construction (`main.tex:283`). -/
@[ext]
structure CertIBSUserKey (PK SK Sig : Type) where
  /-- Certificate `cert ← Sig.Sign(msk, vk_sig || ID)` issued by the KGC. -/
  cert : Sig
  /-- User verification key `vk_sig`. -/
  vk : PK
  /-- User signing key `sigk_sig`. -/
  sk : SK
deriving DecidableEq

/-- Signature `σ_ibs = (σ, vk_sig, cert)` in the certificate-based IBS construction
(`main.tex:286`). -/
@[ext]
structure CertIBSSig (PK Sig : Type) where
  /-- Standard signature `σ ← Sig.Sign(sigk_sig, M)` on the message `M`. -/
  sig : Sig
  /-- User verification key `vk_sig`. -/
  vk : PK
  /-- Certificate `cert` binding `vk_sig` to `ID` under `mpk`. -/
  cert : Sig
deriving DecidableEq

/-- Generic certificate-based construction of an IBS scheme from a standard signature scheme
`S : Cslib.Crypto.Signature.Scheme PK SK M Sig` and a message pairing `pair : PK → ID → M`
representing `vk_sig || ID` (`main.tex:279-290`). -/
def certIBS {PK SK ID M Sig : Type} (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M) :
    IBSScheme PK SK ID (CertIBSUserKey PK SK Sig) M (CertIBSSig PK Sig) where
  setup := S.keyGen
  keyDer msk id := do
    let (vk, sk) ← S.keyGen
    let cert ← S.sign msk (pair vk id)
    return ⟨cert, vk, sk⟩
  sign usk m := do
    let σ ← S.sign usk.sk m
    return ⟨σ, usk.vk, usk.cert⟩
  verify mpk id σ_ibs m :=
    S.verify mpk (pair σ_ibs.vk id) σ_ibs.cert && S.verify σ_ibs.vk m σ_ibs.sig

/-- Verification of `certIBS` accepts if and only if both the certificate and message signature
verify under `S` (`main.tex:289`). -/
theorem certIBS_verify_eq_true_iff {PK SK ID M Sig : Type}
    (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M)
    (mpk : PK) (id : ID) (σ_ibs : CertIBSSig PK Sig) (m : M) :
    (certIBS S pair).verify mpk id σ_ibs m = true ↔
      S.verify mpk (pair σ_ibs.vk id) σ_ibs.cert = true ∧
        S.verify σ_ibs.vk m σ_ibs.sig = true := by
  simp [certIBS, Bool.and_eq_true]

/-- Correctness of the generic certificate-based IBS construction: if the underlying signature
scheme `S` is correct, then `certIBS S pair` is correct (`main.tex:279-290`). -/
theorem certIBS_correct {PK SK ID M Sig : Type}
    {S : Signature.Scheme PK SK M Sig} (hS : S.Correct) (pair : PK → ID → M) :
    (certIBS S pair).Correct := by
  intro ⟨mpk, msk⟩ hmpk id usk husk m σ_ibs hσ
  simp only [certIBS, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at husk hσ
  obtain ⟨⟨vk, sk⟩, hvk, cert, hcert, rfl⟩ := husk
  obtain ⟨σ, hsig, rfl⟩ := hσ
  rw [certIBS_verify_eq_true_iff]
  exact ⟨hS (mpk, msk) hmpk (pair vk id) cert hcert, hS (vk, sk) hvk m σ hsig⟩

/-! ### UF-ID-CMA Security Model (`main.tex:293`) -/

/-- Queries available to an adaptive UF-ID-CMA adversary: key derivation (corruption) of an identity
or signing of a message under an identity. -/
inductive IBSQuery (ID M : Type) where
  /-- Request the user secret signing key for identity `id` (corrupting `id`). -/
  | keyDer (id : ID)
  /-- Request an IBS signature on message `m` under identity `id`. -/
  | sign (id : ID) (m : M)

/-- Reply type of an `IBSQuery`. -/
@[expose] def ibsQuerySpec {ID M : Type} (USK IBSSig : Type) : IBSQuery ID M → Type
  | .keyDer _ => USK
  | .sign _ _ => IBSSig

/-- An adaptive UF-ID-CMA adversary receiving `mpk`, querying `IBS.KeyDer` and `IBS.Sign`, and
outputting a candidate forgery `(ID*, M*, σ_ibs*)`. -/
abbrev IBSAdversary (MPK ID USK M IBSSig : Type) :=
  MPK → ProbOracleComp (ibsQuerySpec (ID := ID) (M := M) USK IBSSig) (ID × M × IBSSig)

/-- Look up the first entry associated with identity `id` in an association list. -/
def findUser {ID α : Type} [DecidableEq ID] (id : ID) : List (ID × α) → Option α
  | [] => none
  | (id', a) :: rest => if id' = id then some a else findUser id rest

/-- `findUser id xs = some a` implies `(id, a) ∈ xs`. -/
theorem mem_of_findUser_eq_some {ID α : Type} [DecidableEq ID] {id : ID} {a : α}
    {xs : List (ID × α)} (h : findUser id xs = some a) : (id, a) ∈ xs := by
  induction xs with
  | nil => simp [findUser] at h
  | cons hd tl ih =>
    rcases hd with ⟨id', a'⟩
    simp only [findUser] at h
    split_ifs at h with heq
    · injection h with ha
      subst heq; subst ha
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- If `(id, a) ∈ xs`, then `findUser id xs` returns `some b` for some `b`. -/
theorem findUser_ne_none_of_mem {ID α : Type} [DecidableEq ID] {id : ID} {a : α}
    {xs : List (ID × α)} (h : (id, a) ∈ xs) : findUser id xs ≠ none := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨id', a'⟩
    simp only [findUser]
    split_ifs with heq
    · simp
    · rcases List.mem_cons.mp h with hhd | htl
      · cases hhd; exact absurd rfl heq
      · exact ih htl

/-- When the keys of `xs` are duplicate-free, `(id, a) ∈ xs` determines `findUser id xs = some a`.
-/
theorem findUser_eq_some_of_mem_of_nodup {ID α : Type} [DecidableEq ID] {id : ID} {a : α}
    {xs : List (ID × α)} (hnodup : (xs.map Prod.fst).Nodup) (hmem : (id, a) ∈ xs) :
    findUser id xs = some a := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨id', a'⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [findUser]
    rcases List.mem_cons.mp hmem with hhd | htl
    · cases hhd; simp
    · have hne : id' ≠ id := fun heq => by
        subst heq
        exact hnodup.1 (List.mem_map.mpr ⟨(id', a), htl, rfl⟩)
      simp [hne, ih hnodup.2 htl]

/-- Challenger state for the adaptive UF-ID-CMA experiment. -/
structure IBSGameState (ID USK M : Type) where
  /-- Cached `(id, usk)` user keys in order of first query (never reordered). -/
  users : List (ID × USK)
  /-- Identities queried to the key-derivation oracle. -/
  corrupted : List ID
  /-- `(id, m)` pairs queried to the signing oracle. -/
  signed : List (ID × M)

/-- Retrieve the cached key for `id` or derive and append a fresh one. -/
def getOrCreateUser {MPK MSK ID USK M IBSSig : Type} [DecidableEq ID]
    (I : IBSScheme MPK MSK ID USK M IBSSig) (msk : MSK) (id : ID)
    (users : List (ID × USK)) : ProbComp (USK × List (ID × USK)) :=
  match findUser id users with
  | some usk => pure (usk, users)
  | none => do
    let usk ← I.keyDer msk id
    return (usk, users ++ [(id, usk)])

/-- Stateful UF-ID-CMA oracle answering `keyDer` and `sign` queries while logging corrupted
identities and signed `(id, m)` pairs. -/
def ibsOracle {MPK MSK ID USK M IBSSig : Type} [DecidableEq ID]
    (I : IBSScheme MPK MSK ID USK M IBSSig) (msk : MSK) :
    (q : IBSQuery ID M) → StateT (IBSGameState ID USK M) ProbComp (ibsQuerySpec USK IBSSig q)
  | .keyDer id => fun st => do
    let (usk, users') ← getOrCreateUser I msk id st.users
    return (usk, ⟨users', id :: st.corrupted, st.signed⟩)
  | .sign id m => fun st => do
    let (usk, users') ← getOrCreateUser I msk id st.users
    let σ ← I.sign usk m
    return (σ, ⟨users', st.corrupted, (id, m) :: st.signed⟩)

/-- Winning condition of the UF-ID-CMA experiment: `σ` verifies under `(mpk, id, m)`, `id` was
never corrupted via `keyDer`, and `(id, m)` was never signed via `sign`. -/
def ufIdCmaWin {MPK MSK ID USK M IBSSig : Type} [DecidableEq ID] [DecidableEq M]
    (I : IBSScheme MPK MSK ID USK M IBSSig) (mpk : MPK)
    (out : ID × M × IBSSig) (st : IBSGameState ID USK M) : Bool :=
  I.verify mpk out.1 out.2.2 out.2.1 &&
    !st.corrupted.contains out.1 &&
    !st.signed.contains (out.1, out.2.1)

/-- The adaptive UF-ID-CMA security experiment (`main.tex:293`). -/
def ufIdCmaExperiment {MPK MSK ID USK M IBSSig : Type} [DecidableEq ID] [DecidableEq M]
    (I : IBSScheme MPK MSK ID USK M IBSSig)
    (A : IBSAdversary MPK ID USK M IBSSig) : Experiment := do
  let (mpk, msk) ← I.setup
  let (out, st) ← ((A mpk).runState (ibsOracle I msk)).run ⟨[], [], []⟩
  return ufIdCmaWin I mpk out st

/-! ### Reductions from UF-ID-CMA of `certIBS` to EUF-CMA of `S` (`main.tex:293`) -/

/-- Run an inner `ProbOracleComp` against a stateful handler making calls to an outer oracle. -/
abbrev runStateOracle {Query Query' Hidden α : Type} {spec : Query → Type} {spec' : Query' → Type}
    (A : ProbOracleComp spec α)
    (inner : (q : Query) → StateT Hidden (ProbOracleComp spec') (spec q)) :
    StateT Hidden (ProbOracleComp spec') α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      inner) A

/-- Type I handler: simulates the certificate-based IBS oracles using the outer EUF-CMA signing
oracle to issue KGC certificates `cert ← O_Sign(pair vk id)` while generating user keys locally.
-/
def type1Handler {PK SK ID M Sig : Type} [DecidableEq ID]
    (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M) :
    (q : IBSQuery ID M) →
      StateT (IBSGameState ID (CertIBSUserKey PK SK Sig) M)
        (ProbOracleComp (fun _ : M => Sig))
        (ibsQuerySpec (CertIBSUserKey PK SK Sig) (CertIBSSig PK Sig) q)
  | .keyDer id => fun st =>
    match findUser id st.users with
    | some usk => pure (usk, ⟨st.users, id :: st.corrupted, st.signed⟩)
    | none => do
      let (vk, sk) ← ProbOracleComp.sample S.keyGen
      let cert ← ProbOracleComp.query (pair vk id)
      let usk : CertIBSUserKey PK SK Sig := ⟨cert, vk, sk⟩
      return (usk, ⟨st.users ++ [(id, usk)], id :: st.corrupted, st.signed⟩)
  | .sign id m => fun st =>
    match findUser id st.users with
    | some usk => do
      let σ ← ProbOracleComp.sample (S.sign usk.sk m)
      return (⟨σ, usk.vk, usk.cert⟩, ⟨st.users, st.corrupted, (id, m) :: st.signed⟩)
    | none => do
      let (vk, sk) ← ProbOracleComp.sample S.keyGen
      let cert ← ProbOracleComp.query (pair vk id)
      let usk : CertIBSUserKey PK SK Sig := ⟨cert, vk, sk⟩
      let σ ← ProbOracleComp.sample (S.sign sk m)
      return (⟨σ, vk, cert⟩, ⟨st.users ++ [(id, usk)], st.corrupted, (id, m) :: st.signed⟩)

/-- **Type I EUF-CMA Forger**: given challenge master public key `mpk` and signing oracle for `msk`,
simulates the IBS game and outputs `(pair σ_ibs.vk id*, σ_ibs.cert)`. -/
def type1Forger {PK SK ID M Sig : Type} [DecidableEq ID]
    (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M)
    (A : IBSAdversary PK ID (CertIBSUserKey PK SK Sig) M (CertIBSSig PK Sig)) :
    Signature.Forger PK M Sig := fun mpk => do
  let ((id, _, σ_ibs), _) ←
    (runStateOracle (A mpk) (type1Handler S pair)).run ⟨[], [], []⟩
  return (pair σ_ibs.vk id, σ_ibs.cert)

/-- User entry stored by the Type II reduction: slot `j` holds `none` for the secret key because
the challenge key `pk*` is planted there without its secret key. -/
structure Type2UserEntry (PK SK Sig : Type) where
  /-- Certificate `cert` issued by the locally generated KGC master key `msk`. -/
  cert : Sig
  /-- User verification key `vk` (`pk*` at slot `j`). -/
  vk : PK
  /-- User secret key (`none` at the planted challenge slot `j`). -/
  optSk : Option SK

/-- Type II handler: plants challenge verification key `pk*` at newly created user slot `j`,
certifies all users using locally generated `msk`, and forwards `sign` queries for slot `j` to the
outer EUF-CMA signing oracle. -/
def type2Handler {PK SK ID M Sig : Type} [DecidableEq ID] [Inhabited SK]
    (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M)
    (msk : SK) (j : ℕ) (pkStar : PK) :
    (q : IBSQuery ID M) →
      StateT (IBSGameState ID (Type2UserEntry PK SK Sig) M)
        (ProbOracleComp (fun _ : M => Sig))
        (ibsQuerySpec (CertIBSUserKey PK SK Sig) (CertIBSSig PK Sig) q)
  | .keyDer id => fun st =>
    match findUser id st.users with
    | some entry =>
      pure (⟨entry.cert, entry.vk, entry.optSk.getD default⟩,
        ⟨st.users, id :: st.corrupted, st.signed⟩)
    | none =>
      if st.users.length = j then do
        let cert ← ProbOracleComp.sample (S.sign msk (pair pkStar id))
        let entry : Type2UserEntry PK SK Sig := ⟨cert, pkStar, none⟩
        return (⟨cert, pkStar, default⟩,
          ⟨st.users ++ [(id, entry)], id :: st.corrupted, st.signed⟩)
      else do
        let (vk, sk) ← ProbOracleComp.sample S.keyGen
        let cert ← ProbOracleComp.sample (S.sign msk (pair vk id))
        let entry : Type2UserEntry PK SK Sig := ⟨cert, vk, some sk⟩
        return (⟨cert, vk, sk⟩,
          ⟨st.users ++ [(id, entry)], id :: st.corrupted, st.signed⟩)
  | .sign id m => fun st =>
    match findUser id st.users with
    | some entry =>
      match entry.optSk with
      | some sk => do
        let σ ← ProbOracleComp.sample (S.sign sk m)
        return (⟨σ, entry.vk, entry.cert⟩, ⟨st.users, st.corrupted, (id, m) :: st.signed⟩)
      | none => do
        let σ ← ProbOracleComp.query m
        return (⟨σ, entry.vk, entry.cert⟩, ⟨st.users, st.corrupted, (id, m) :: st.signed⟩)
    | none =>
      if st.users.length = j then do
        let cert ← ProbOracleComp.sample (S.sign msk (pair pkStar id))
        let entry : Type2UserEntry PK SK Sig := ⟨cert, pkStar, none⟩
        let σ ← ProbOracleComp.query m
        return (⟨σ, pkStar, cert⟩,
          ⟨st.users ++ [(id, entry)], st.corrupted, (id, m) :: st.signed⟩)
      else do
        let (vk, sk) ← ProbOracleComp.sample S.keyGen
        let cert ← ProbOracleComp.sample (S.sign msk (pair vk id))
        let entry : Type2UserEntry PK SK Sig := ⟨cert, vk, some sk⟩
        let σ ← ProbOracleComp.sample (S.sign sk m)
        return (⟨σ, vk, cert⟩,
          ⟨st.users ++ [(id, entry)], st.corrupted, (id, m) :: st.signed⟩)

/-- **Type II EUF-CMA Forger** for query bound `Q = Q' + 1`: generates `(mpk, msk)` locally, picks
a uniform slot `j ∈ Fin (Q' + 1)`, plants challenge public key `pk*` at slot `j`, simulates the
IBS game, and outputs `(m*, σ_ibs.sig)`. -/
def type2Forger {PK SK ID M Sig : Type} [DecidableEq ID] [Inhabited SK]
    (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M) (Q' : ℕ)
    (A : IBSAdversary PK ID (CertIBSUserKey PK SK Sig) M (CertIBSSig PK Sig)) :
    Signature.Forger PK M Sig := fun pkStar => do
  let (mpk, msk) ← ProbOracleComp.sample S.keyGen
  let j ← ProbOracleComp.sample (ProbComp.unifFin Q')
  let ((_, m, σ_ibs), _) ←
    (runStateOracle (A mpk) (type2Handler S pair msk j.val pkStar)).run ⟨[], [], []⟩
  return (m, σ_ibs.sig)

/-! ### Internal Proof Helpers for the UF-ID-CMA Reduction -/

section ReductionProof

private lemma tsum_finset_sum_ennreal {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, ih, ← tsum_add]

private lemma nodup_append_of_findUser_none {ID α : Type} [DecidableEq ID]
    {xs : List (ID × α)} (hnd : (xs.map Prod.fst).Nodup) {id : ID}
    (hf : findUser id xs = none) (a : α) :
    ((xs ++ [(id, a)]).map Prod.fst).Nodup := by
  have hnotmem : id ∉ xs.map Prod.fst := by
    intro hmem
    obtain ⟨⟨id', a'⟩, hp, rfl⟩ := List.mem_map.mp hmem
    exact findUser_ne_none_of_mem hp hf
  simp only [List.map_append, List.map_cons, List.map_nil]
  refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun x hx y hy => ?_⟩
  simp only [List.mem_singleton] at hy
  subst hy
  exact fun hxy => hnotmem (hxy ▸ hx)

private noncomputable def signLogStep {PK SK M Sig : Type} [Inhabited Sig]
    (S : Signature.Scheme PK SK M Sig) (sk : SK)
    (m : M) (log : List (M × Sig)) : PMF (Sig × List (M × Sig)) :=
  ProbComp.eval ((ProbOracleComp.logOracle (Signer.ofSign S.sign sk) m).run log)

private lemma signLogStep_eq {PK SK M Sig : Type} [Inhabited Sig]
    (S : Signature.Scheme PK SK M Sig) (sk : SK) (m : M) (log : List (M × Sig)) :
    signLogStep S sk m log =
      (ProbComp.eval (S.sign sk m)).map (fun r => (r, log ++ [(m, r)])) := by
  simp [signLogStep, ProbOracleComp.logOracle_run, Signer.ofSign_apply, ProbComp.eval_map]

private lemma getOrCreateUser_support {MPK MSK ID USK M IBSSig : Type} [DecidableEq ID]
    {I : IBSScheme MPK MSK ID USK M IBSSig} {msk : MSK} {id : ID}
    {users users' : List (ID × USK)} {usk : USK}
    (h : (usk, users') ∈ (ProbComp.eval (getOrCreateUser I msk id users)).support) :
    (users' = users) ∨ (findUser id users = none ∧ users' = users ++ [(id, usk)]) := by
  unfold getOrCreateUser at h
  cases hf : findUser id users with
  | some usk0 =>
    simp only [hf, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    exact Or.inl h.2
  | none =>
    simp only [hf, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨usk0, _, rfl, rfl⟩ := h
    exact Or.inr ⟨rfl, rfl⟩

private lemma ibsOracle_users_step {MPK MSK ID USK M IBSSig : Type} [DecidableEq ID]
    (I : IBSScheme MPK MSK ID USK M IBSSig) (msk : MSK)
    (q : IBSQuery ID M) (st : IBSGameState ID USK M)
    (a : ibsQuerySpec USK IBSSig q) (st' : IBSGameState ID USK M)
    (hsupp : (a, st') ∈ (ProbComp.eval ((ibsOracle I msk q).run st)).support) :
    st'.users = st.users ∨
      ∃ id usk, findUser id st.users = none ∧ st'.users = st.users ++ [(id, usk)] := by
  cases q with
  | keyDer id =>
    simp only [ibsOracle, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
    obtain ⟨⟨usk, users'⟩, hget, _, rfl⟩ := hsupp
    rcases getOrCreateUser_support hget with rfl | ⟨hf, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨id, usk, hf, rfl⟩
  | sign id m =>
    simp only [ibsOracle, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
    obtain ⟨⟨usk, users'⟩, hget, _, _, _, rfl⟩ := hsupp
    rcases getOrCreateUser_support hget with rfl | ⟨hf, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨id, usk, hf, rfl⟩

private lemma ibsOracle_users_nodup {MPK MSK ID USK M IBSSig : Type} [DecidableEq ID]
    (I : IBSScheme MPK MSK ID USK M IBSSig) (msk : MSK)
    (q : IBSQuery ID M) (st : IBSGameState ID USK M) (hnodup : (st.users.map Prod.fst).Nodup)
    (a : ibsQuerySpec USK IBSSig q) (st' : IBSGameState ID USK M)
    (hsupp : (a, st') ∈ (ProbComp.eval ((ibsOracle I msk q).run st)).support) :
    (st'.users.map Prod.fst).Nodup := by
  rcases ibsOracle_users_step I msk q st a st' hsupp with h | ⟨id, usk, hf, h⟩
  · rw [h]; exact hnodup
  · rw [h]; exact nodup_append_of_findUser_none hnodup hf usk

private lemma ibsOracle_users_length_step {MPK MSK ID USK M IBSSig : Type} [DecidableEq ID]
    (I : IBSScheme MPK MSK ID USK M IBSSig) (msk : MSK)
    (q : IBSQuery ID M) (st : IBSGameState ID USK M)
    (z : ibsQuerySpec USK IBSSig q × IBSGameState ID USK M)
    (hz : z ∈ (ProbComp.eval ((ibsOracle I msk q).run st)).support) :
    z.2.users.length ≤ st.users.length + 1 := by
  rcases ibsOracle_users_step I msk q st z.1 z.2 hz with h | ⟨_, _, _, h⟩
  · rw [h]; omega
  · rw [h]; simp

private noncomputable def type1Event {PK SK ID M Sig : Type} [DecidableEq ID] [DecidableEq M]
    (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M)
    (mpk : PK) (out : ID × M × CertIBSSig PK Sig)
    (st : IBSGameState ID (CertIBSUserKey PK SK Sig) M) : Bool := by
  classical
  exact ufIdCmaWin (certIBS S pair) mpk out st &&
    match findUser out.1 st.users with
    | some usk => decide (usk.vk ≠ out.2.2.vk)
    | none => true

private noncomputable def type2AtSlot {PK SK ID M Sig : Type} [DecidableEq ID] [DecidableEq M]
    (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M)
    (mpk : PK) (j : ℕ) (out : ID × M × CertIBSSig PK Sig)
    (st : IBSGameState ID (CertIBSUserKey PK SK Sig) M) : Bool := by
  classical
  exact ufIdCmaWin (certIBS S pair) mpk out st &&
    match st.users[j]? with
    | some (id', usk) => decide (id' = out.1 ∧ usk.vk = out.2.2.vk)
    | none => false

/-- Type I bound: `Pr[Type I] ≤ Pr[S.eufCmaExperiment (type1Forger S pair A)]`. -/
private lemma type1_bound {PK SK ID M Sig : Type} [DecidableEq ID] [DecidableEq M]
    [Inhabited Sig] (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M)
    (hpair : Function.Injective (Function.uncurry pair))
    (A : IBSAdversary PK ID (CertIBSUserKey PK SK Sig) M (CertIBSSig PK Sig))
    (mpk : PK) (msk : SK) :
    ((ProbOracleComp.runWith (fun q st => ProbComp.eval ((ibsOracle (certIBS S pair) msk q).run st))
        (A mpk) ⟨[], [], []⟩).map
        (fun p => type1Event S pair mpk p.1 p.2)) true ≤
      ((ProbComp.eval (((type1Forger S pair A) mpk).runLogWith (Signer.ofSign S.sign msk))).map
        (fun p => S.verify mpk p.1.1 p.1.2 && freshMessage p.1.1 p.1.2 p.2)) true := by
  classical
  let O_log := signLogStep S msk
  let O_real := fun q st => ProbComp.eval ((ibsOracle (certIBS S pair) msk q).run st)
  let O_joint := fun q (s : IBSGameState ID (CertIBSUserKey PK SK Sig) M × List (M × Sig)) =>
    (ProbOracleComp.runWith O_log ((type1Handler S pair q).run s.1) s.2).map
      (fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
  have hrhs_eval :
      ProbComp.eval (((type1Forger S pair A) mpk).runLogWith (Signer.ofSign S.sign msk)) =
        (ProbOracleComp.runWith O_joint (A mpk) (⟨[], [], []⟩, [])).map
          (fun ⟨out, _, log⟩ => ((pair out.2.2.vk out.1, out.2.2.cert), log)) := by
    rw [ProbOracleComp.runLogWith, ProbOracleComp.eval_runState]
    change ProbOracleComp.runWith O_log
      ((runStateOracle (A mpk) (type1Handler S pair)).run ⟨[], [], []⟩ >>=
        fun ⟨⟨id, _, σ_ibs⟩, _⟩ => pure (pair σ_ibs.vk id, σ_ibs.cert)) [] = _
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret, PMF.bind_map]
    simp only [O_joint, Function.comp_def, ProbOracleComp.runWith_pure, PMF.map]
  have hproj : ∀ q (s : IBSGameState ID (CertIBSUserKey PK SK Sig) M × List (M × Sig)),
      (O_joint q s).map (fun (a, s') => (a, s'.1)) = O_real q s.1 := by
    intro q ⟨st, log⟩
    cases q with
    | keyDer id =>
      simp only [O_joint, O_real, O_log, type1Handler, ibsOracle, getOrCreateUser, certIBS,
        StateT.run]
      cases hf : findUser id st.users with
      | some usk => simp [ProbOracleComp.runWith_pure]
      | none =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, signLogStep_eq,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, PMF.bind_bind,
          PMF.pure_bind, PMF.pure_map, Function.comp_def]
    | sign id m =>
      simp only [O_joint, O_real, O_log, type1Handler, ibsOracle, getOrCreateUser, certIBS,
        StateT.run]
      cases hf : findUser id st.users with
      | some usk =>
        simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
          ProbComp.eval_bind, ProbComp.eval_pure, pure_bind,
          PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
      | none =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, signLogStep_eq,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, PMF.bind_bind,
          PMF.pure_bind, PMF.pure_map, Function.comp_def]
  let Inv : IBSGameState ID (CertIBSUserKey PK SK Sig) M × List (M × Sig) → Prop :=
    fun ⟨st, log⟩ =>
      (st.users.map Prod.fst).Nodup ∧
        ∀ m ∈ log.map Prod.fst, ∃ p ∈ st.users, m = pair p.2.vk p.1
  have hinv_step : ∀ q s, Inv s → ∀ a s', (a, s') ∈ (O_joint q s).support → Inv s' := by
    intro q ⟨st, log⟩ ⟨hnodup, hlog⟩ a ⟨st', log'⟩ hsupp
    have hproj_supp : (a, st') ∈ (O_real q st).support := by
      rw [← hproj q ⟨st, log⟩]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(a, (st', log')), hsupp, rfl⟩
    refine ⟨ibsOracle_users_nodup (certIBS S pair) msk q st hnodup a st' hproj_supp, ?_⟩
    have hlog_add : ∀ (id : ID) (vk : PK) (sk : SK) (cert : Sig),
        ∀ m ∈ (log ++ [(pair vk id, cert)]).map Prod.fst,
          ∃ p ∈ st.users ++ [(id, CertIBSUserKey.mk cert vk sk)], m = pair p.2.vk p.1 := by
      intro id vk sk cert m hm
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hm
      rcases hm with hm_old | rfl
      · obtain ⟨p, hp, rfl⟩ := hlog m hm_old
        exact ⟨p, List.mem_append_left _ hp, rfl⟩
      · exact ⟨(id, ⟨cert, vk, sk⟩), List.mem_append_right _ List.mem_cons_self, rfl⟩
    cases q with
    | keyDer id =>
      simp only [O_joint, O_log, type1Handler, StateT.run] at hsupp
      cases hf : findUser id st.users with
      | some usk =>
        simp only [hf, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hsupp
        rcases hsupp with ⟨_, rfl, rfl⟩
        exact hlog
      | none =>
        simp only [hf, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, signLogStep_eq,
          PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
        obtain ⟨⟨vk, sk⟩, _, cert, _, _, rfl, rfl⟩ := hsupp
        exact hlog_add id vk sk cert
    | sign id m0 =>
      simp only [O_joint, O_log, type1Handler, StateT.run] at hsupp
      cases hf : findUser id st.users with
      | some usk =>
        simp only [hf, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
          PMF.map_bind, PMF.pure_map, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
        obtain ⟨_, _, _, rfl, rfl⟩ := hsupp
        exact hlog
      | none =>
        simp only [hf, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, signLogStep_eq,
          PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
        obtain ⟨⟨vk, sk⟩, _, cert, _, σ, _, _, rfl, rfl⟩ := hsupp
        exact hlog_add id vk sk cert
  have hreal_eq :
      ProbOracleComp.runWith O_real (A mpk) ⟨[], [], []⟩ =
        (ProbOracleComp.runWith O_joint (A mpk) (⟨[], [], []⟩, [])).map
          (fun (a, s) => (a, s.1)) :=
    (ProbOracleComp.runWith_map_state O_joint O_real Prod.fst hproj (A mpk)
      (⟨[], [], []⟩, [])).symm
  rw [hreal_eq, hrhs_eval, PMF.map_comp, PMF.map_comp]
  simp only [PMF.map, Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨out, st, log⟩ hsupp => ?_
  have hinv := ProbOracleComp.runWith_invariant O_joint Inv hinv_step (A mpk)
    (⟨[], [], []⟩, []) ⟨List.nodup_nil, by simp⟩ out (st, log) hsupp
  by_cases ht1 : type1Event S pair mpk out st = true
  · have hwin : ufIdCmaWin (certIBS S pair) mpk out st = true := by
      simp only [type1Event, Bool.and_eq_true] at ht1
      exact ht1.1
    have hver : S.verify mpk (pair out.2.2.vk out.1) out.2.2.cert = true := by
      simp only [ufIdCmaWin, Bool.and_eq_true, certIBS_verify_eq_true_iff] at hwin
      exact hwin.1.1.1
    have hfresh : freshMessage (pair out.2.2.vk out.1) out.2.2.cert log = true := by
      simp only [freshMessage, decide_eq_true_eq]
      intro hmem
      obtain ⟨⟨id', usk'⟩, hmem_u, heq_pair⟩ := hinv.2 _ hmem
      have hpair_eq := @hpair (out.2.2.vk, out.1) (usk'.vk, id') heq_pair
      simp only [Prod.mk.injEq] at hpair_eq
      rcases hpair_eq with ⟨hvk_eq, hid_eq⟩
      subst hid_eq
      have hfind := findUser_eq_some_of_mem_of_nodup hinv.1 hmem_u
      simp only [type1Event, hfind, Bool.and_eq_true, decide_eq_true_eq] at ht1
      exact ht1.2 hvk_eq.symm
    simp [ht1, hver, hfresh]
  · simp [ht1]

/-- Planted real IBS oracle: identical to `ibsOracle (certIBS S pair) msk`, except that the
`j`-th newly created user uses pre-sampled keypair `(pkStar, skStar)`. -/
private def plantedIbsOracle {PK SK ID M Sig : Type} [DecidableEq ID]
    (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M)
    (msk : SK) (j : ℕ) (pkStar : PK) (skStar : SK) :
    (q : IBSQuery ID M) →
      StateT (IBSGameState ID (CertIBSUserKey PK SK Sig) M) ProbComp
        (ibsQuerySpec (CertIBSUserKey PK SK Sig) (CertIBSSig PK Sig) q)
  | .keyDer id => fun st =>
    match findUser id st.users with
    | some usk => pure (usk, ⟨st.users, id :: st.corrupted, st.signed⟩)
    | none =>
      if st.users.length = j then do
        let cert ← S.sign msk (pair pkStar id)
        let usk : CertIBSUserKey PK SK Sig := ⟨cert, pkStar, skStar⟩
        return (usk, ⟨st.users ++ [(id, usk)], id :: st.corrupted, st.signed⟩)
      else do
        let (vk, sk) ← S.keyGen
        let cert ← S.sign msk (pair vk id)
        let usk : CertIBSUserKey PK SK Sig := ⟨cert, vk, sk⟩
        return (usk, ⟨st.users ++ [(id, usk)], id :: st.corrupted, st.signed⟩)
  | .sign id m => fun st =>
    match findUser id st.users with
    | some usk => do
      let σ ← S.sign usk.sk m
      return (⟨σ, usk.vk, usk.cert⟩, ⟨st.users, st.corrupted, (id, m) :: st.signed⟩)
    | none =>
      if st.users.length = j then do
        let cert ← S.sign msk (pair pkStar id)
        let usk : CertIBSUserKey PK SK Sig := ⟨cert, pkStar, skStar⟩
        let σ ← S.sign skStar m
        return (⟨σ, pkStar, cert⟩, ⟨st.users ++ [(id, usk)], st.corrupted, (id, m) :: st.signed⟩)
      else do
        let (vk, sk) ← S.keyGen
        let cert ← S.sign msk (pair vk id)
        let usk : CertIBSUserKey PK SK Sig := ⟨cert, vk, sk⟩
        let σ ← S.sign sk m
        return (⟨σ, vk, cert⟩, ⟨st.users ++ [(id, usk)], st.corrupted, (id, m) :: st.signed⟩)

/-- Pre-sampling equivalence: sampling `(pk*, sk*) ← S.keyGen` ahead of time and using it for the
`j`-th newly created user preserves the exact distribution of the IBS run. -/
private lemma eval_real_eq_bind_planted {PK SK ID M Sig : Type} [DecidableEq ID]
    (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M)
    (mpk : PK) (msk : SK) (j : ℕ)
    (A : IBSAdversary PK ID (CertIBSUserKey PK SK Sig) M (CertIBSSig PK Sig)) :
    ProbOracleComp.runWith (fun q st => ProbComp.eval ((ibsOracle (certIBS S pair) msk q).run st))
        (A mpk) ⟨[], [], []⟩ =
      (ProbComp.eval S.keyGen).bind fun kp =>
        ProbOracleComp.runWith
          (fun q st => ProbComp.eval ((plantedIbsOracle S pair msk j kp.1 kp.2 q).run st))
          (A mpk) ⟨[], [], []⟩ := by
  let O_real := fun q st => ProbComp.eval ((ibsOracle (certIBS S pair) msk q).run st)
  let O_plant := fun q (s : IBSGameState ID (CertIBSUserKey PK SK Sig) M × (PK × SK)) =>
    (ProbComp.eval ((plantedIbsOracle S pair msk j s.2.1 s.2.2 q).run s.1)).map
      (fun (a, st') => (a, (st', s.2)))
  let relate : IBSGameState ID (CertIBSUserKey PK SK Sig) M →
      PMF (IBSGameState ID (CertIBSUserKey PK SK Sig) M × (PK × SK)) :=
    fun st =>
      if h : j < st.users.length then
        let usk := (st.users[j]'h).2
        PMF.pure (st, (usk.vk, usk.sk))
      else
        (ProbComp.eval S.keyGen).map (fun kp => (st, kp))
  have hstep : ∀ q st,
      (O_real q st).bind (fun (a, st') => (relate st').map (a, ·)) =
        (relate st).bind (O_plant q) := by
    intro q st
    by_cases hlt : j < st.users.length
    · have hrel_st : relate st = PMF.pure (st, ((st.users[j]'hlt).2.vk, (st.users[j]'hlt).2.sk)) :=
        dite_eq_left hlt
      rw [hrel_st, PMF.pure_bind]
      have hne_len : st.users.length ≠ j := Nat.ne_of_gt hlt
      cases q with
      | keyDer id =>
        simp only [O_real, O_plant, ibsOracle, plantedIbsOracle, getOrCreateUser, certIBS,
          StateT.run]
        cases hf : findUser id st.users with
        | some usk =>
          simp only [pure_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
          simp [relate, hlt]
        | none =>
          simp only [hne_len, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
          congr 1; funext ⟨vk, sk⟩; congr 1; funext cert
          simp [relate, Nat.le_of_lt hlt, List.getElem_append_left hlt]
      | sign id m =>
        simp only [O_real, O_plant, ibsOracle, plantedIbsOracle, getOrCreateUser, certIBS,
          StateT.run]
        cases hf : findUser id st.users with
        | some usk =>
          simp only [pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
          congr 1; funext σ
          simp [relate, hlt]
        | none =>
          simp only [hne_len, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
          congr 1; funext ⟨vk, sk⟩; congr 1; funext cert; congr 1; funext σ
          simp [relate, Nat.le_of_lt hlt, List.getElem_append_left hlt]
    · have hrel_st : relate st = (ProbComp.eval S.keyGen).map (fun kp => (st, kp)) :=
        dite_eq_right hlt
      rw [hrel_st, PMF.bind_map]
      by_cases heq_len : st.users.length = j
      · cases q with
        | keyDer id =>
          simp only [O_real, O_plant, ibsOracle, plantedIbsOracle, getOrCreateUser, certIBS,
            StateT.run]
          cases hf : findUser id st.users with
          | some usk =>
            simp only [hf, pure_bind, ProbComp.eval_pure, PMF.pure_bind, Function.comp_def]
            simp [relate, hlt, PMF.map, Function.comp_def]
          | none =>
            simp only [hf, heq_len, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, Function.comp_def]
            congr 1; funext ⟨vk, sk⟩; congr 1; funext cert
            simp [relate, heq_len, List.getElem_append_right (le_of_eq heq_len)]
        | sign id m =>
          simp only [O_real, O_plant, ibsOracle, plantedIbsOracle, getOrCreateUser, certIBS,
            StateT.run]
          cases hf : findUser id st.users with
          | some usk =>
            simp only [hf, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, Function.comp_def]
            simp only [relate, hlt, ↓reduceDIte, PMF.map, Function.comp_def, PMF.bind_bind,
              PMF.pure_bind]
            exact PMF.bind_comm _ _ _
          | none =>
            simp only [hf, heq_len, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, Function.comp_def]
            congr 1; funext ⟨vk, sk⟩; congr 1; funext cert; congr 1; funext σ
            simp [relate, heq_len, List.getElem_append_right (le_of_eq heq_len)]
      · have hstep_eq : ∀ kp : PK × SK,
            O_plant q (st, kp) = (O_real q st).map (fun (a, st') => (a, (st', kp))) := by
          intro kp
          cases q with
          | keyDer id =>
            simp only [O_real, O_plant, ibsOracle, plantedIbsOracle, getOrCreateUser, certIBS,
              StateT.run]
            cases hf : findUser id st.users <;> simp [heq_len]
          | sign id m =>
            simp only [O_real, O_plant, ibsOracle, plantedIbsOracle, getOrCreateUser, certIBS,
              StateT.run]
            cases hf : findUser id st.users <;> simp [heq_len]
        have hrel_post : ∀ p ∈ (O_real q st).support,
            (relate p.2).map (p.1, ·) =
              (ProbComp.eval S.keyGen).map (fun kp => (p.1, (p.2, kp))) := by
          intro ⟨a, st'⟩ hp
          have hlen := ibsOracle_users_length_step (certIBS S pair) msk q st (a, st') hp
          dsimp only at hlen
          have hnotlt : ¬(j < st'.users.length) := by omega
          simp [relate, hnotlt, PMF.map_comp, Function.comp_def]
        rw [PMF.bind_congr_on_support _ _ _ hrel_post]
        simp only [Function.comp_def, hstep_eq, PMF.map]
        exact PMF.bind_comm _ _ _
  have hsim := ProbOracleComp.runWith_simulation O_real O_plant relate hstep (A mpk) ⟨[], [], []⟩
  have hinit : relate ⟨[], [], []⟩ =
      (ProbComp.eval S.keyGen).map (fun kp => (⟨[], [], []⟩, kp)) := by
    simp [relate]
  rw [hinit, PMF.bind_map] at hsim
  have hmap := congrArg (PMF.map (fun (p : (ID × M × CertIBSSig PK Sig) ×
      IBSGameState ID (CertIBSUserKey PK SK Sig) M × PK × SK) => (p.1, p.2.1))) hsim
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hmap
  have hlhs :
      (ProbOracleComp.runWith O_real (A mpk) ⟨[], [], []⟩).bind
        (fun x => (relate x.2).map (fun y => (x.1, y.1))) =
      ProbOracleComp.runWith O_real (A mpk) ⟨[], [], []⟩ := by
    have hconst : ∀ x : (ID × M × CertIBSSig PK Sig) ×
        IBSGameState ID (CertIBSUserKey PK SK Sig) M,
        (relate x.2).map (fun y => (x.1, y.1)) = PMF.pure x := by
      intro ⟨out, st⟩
      by_cases hlt : j < st.users.length
      · simp [relate, hlt]
      · simp only [relate, hlt, ↓reduceDIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
          Function.comp_def]
        exact PMF.bind_const _ _
    simp [hconst]
  rw [hlhs] at hmap
  rw [hmap]
  congr 1; funext kp
  have hproj_plant : ∀ q (st : IBSGameState ID (CertIBSUserKey PK SK Sig) M),
      (ProbComp.eval ((plantedIbsOracle S pair msk j kp.1 kp.2 q).run st)).map
        (fun (a, st') => (a, (st', kp))) = O_plant q (st, kp) := fun _ _ => rfl
  have hmap_plant := ProbOracleComp.runWith_map_state
    (fun q st => ProbComp.eval ((plantedIbsOracle S pair msk j kp.1 kp.2 q).run st))
    O_plant (fun st => (st, kp)) hproj_plant (A mpk) ⟨[], [], []⟩
  rw [← hmap_plant, PMF.map_comp]
  exact PMF.map_id _

private def eraseSlot {PK SK ID M Sig : Type} (j : ℕ)
    (st : IBSGameState ID (CertIBSUserKey PK SK Sig) M) :
    IBSGameState ID (Type2UserEntry PK SK Sig) M where
  users := st.users.mapIdx fun idx (id, usk) =>
    (id, ⟨usk.cert, usk.vk, if idx = j then none else some usk.sk⟩)
  corrupted := st.corrupted
  signed := st.signed

private lemma mapIdx_append_singleton {α β : Type} (f : ℕ → α → β) (xs : List α) (x : α) :
    (xs ++ [x]).mapIdx f = xs.mapIdx f ++ [f xs.length x] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_mapIdx]
    by_cases hi : i < xs.length
    · have hi' : i < (xs.mapIdx f).length := by simpa using hi
      rw [List.getElem_append_left hi, List.getElem_append_left hi']
      simp
    · have heq : i = xs.length := by simp at h1; omega
      subst heq
      have hge : (xs.mapIdx f).length ≤ xs.length := by simp
      rw [List.getElem_append_right le_rfl, List.getElem_append_right hge]
      simp

private lemma findUser_mapIdx_users {PK SK ID Sig : Type} [DecidableEq ID] (j : ℕ)
    (xs : List (ID × CertIBSUserKey PK SK Sig)) (hnodup : (xs.map Prod.fst).Nodup) (id : ID) :
    findUser id (xs.mapIdx fun idx (id', usk) =>
      (id', Type2UserEntry.mk usk.cert usk.vk (if idx = j then none else some usk.sk))) =
    match findUser id xs with
    | none => none
    | some usk =>
      some ⟨usk.cert, usk.vk,
        if ∃ h : j < xs.length, (xs[j]'h).1 = id then none else some usk.sk⟩ := by
  have hgen : ∀ (k : ℕ) (ys : List (ID × CertIBSUserKey PK SK Sig)),
      (ys.map Prod.fst).Nodup →
      findUser id (ys.mapIdx fun idx (id', usk) =>
        (id', Type2UserEntry.mk usk.cert usk.vk (if k + idx = j then none else some usk.sk))) =
      match findUser id ys with
      | none => none
      | some usk =>
        some ⟨usk.cert, usk.vk,
          if ∃ h : j - k < ys.length, k ≤ j ∧ (ys[j - k]'h).1 = id then none else some usk.sk⟩ := by
    intro k ys
    induction ys generalizing k with
    | nil => intro _; simp [findUser]
    | cons hd tl ih =>
      intro hnd
      rcases hd with ⟨id', usk'⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hmap_cons :
          ((id', usk') :: tl).mapIdx (fun idx (id'', usk'') =>
            (id'', Type2UserEntry.mk usk''.cert usk''.vk
              (if k + idx = j then none else some usk''.sk))) =
          (id', ⟨usk'.cert, usk'.vk, if k = j then none else some usk'.sk⟩) ::
            tl.mapIdx (fun idx (id'', usk'') =>
              (id'', Type2UserEntry.mk usk''.cert usk''.vk
                (if (k + 1) + idx = j then none else some usk''.sk))) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          cases i with
          | zero => simp
          | succ i =>
            simp only [List.getElem_mapIdx, List.getElem_cons_succ]
            congr 2; congr 1
            have harith : k + (i + 1) = k + 1 + i := by omega
            simp [harith]
      rw [hmap_cons]
      simp only [findUser]
      by_cases heq : id' = id
      · subst heq
        simp only [↓reduceIte]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hnot : ¬∃ h : j - k < ((id', usk') :: tl).length, k ≤ j ∧
              (((id', usk') :: tl)[j - k]'h).1 = id' := by
            rintro ⟨hlt, hle, hget⟩
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - k ≠ 0)
            have hm_lt : m < tl.length := by simp at hlt; omega
            exact hnd.1 (List.mem_map.mpr ⟨tl[m]'hm_lt, List.getElem_mem hm_lt, by
              simpa [hm] using hget⟩)
          simp only [hkj, ↓reduceIte, hnot]
      · simp only [heq, ↓reduceIte]
        rw [ih (k + 1) hnd.2]
        cases hf : findUser id tl with
        | none => rfl
        | some usk =>
          have hiff :
              (∃ h : j - (k + 1) < tl.length, k + 1 ≤ j ∧ (tl[j - (k + 1)]'h).1 = id) ↔
              (∃ h : j - k < ((id', usk') :: tl).length, k ≤ j ∧
                (((id', usk') :: tl)[j - k]'h).1 = id) := by
            constructor
            · rintro ⟨hlt, hle, hget⟩
              refine ⟨by simp; omega, by omega, ?_⟩
              have hsub : j - k = (j - (k + 1)) + 1 := by omega
              simpa [hsub] using hget
            · rintro ⟨hlt, hle, hget⟩
              by_cases hkj : k = j
              · subst hkj; simp only [Nat.sub_self, List.getElem_cons_zero] at hget
                exact absurd hget heq
              · have hsub : j - k = (j - (k + 1)) + 1 := by omega
                refine ⟨by simp at hlt; omega, by omega, ?_⟩
                simpa [hsub] using hget
          simp only [hiff]
  simpa using hgen 0 xs hnodup

private def slotCorrupted {ID USK M : Type} (j : ℕ) (st : IBSGameState ID USK M) : Prop :=
  ∃ h : j < st.users.length, (st.users[j]'h).1 ∈ st.corrupted

/-- Type II bound for a fixed planted slot `j` and fixed `(mpk, msk)`, `(pkStar, skStar)`. -/
private lemma type2_bound_at_slot {PK SK ID M Sig : Type} [DecidableEq ID] [DecidableEq M]
    [Inhabited Sig] [Inhabited SK]
    (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M)
    (mpk : PK) (msk : SK) (j : ℕ) (pkStar : PK) (skStar : SK)
    (A : IBSAdversary PK ID (CertIBSUserKey PK SK Sig) M (CertIBSSig PK Sig)) :
    ((ProbOracleComp.runWith
        (fun q st => ProbComp.eval ((plantedIbsOracle S pair msk j pkStar skStar q).run st))
        (A mpk) ⟨[], [], []⟩).map
        (fun p => type2AtSlot S pair mpk j p.1 p.2)) true ≤
      ((ProbOracleComp.runWith (signLogStep S skStar)
        ((runStateOracle (A mpk) (type2Handler S pair msk j pkStar)).run ⟨[], [], []⟩) []).map
        (fun p => S.verify pkStar p.1.1.2.1 p.1.1.2.2.sig &&
          freshMessage p.1.1.2.1 p.1.1.2.2.sig p.2)) true := by
  classical
  let O_log := signLogStep S skStar
  let O₁ := fun q st => ProbComp.eval ((plantedIbsOracle S pair msk j pkStar skStar q).run st)
  let O₂ := fun q (s : IBSGameState ID (Type2UserEntry PK SK Sig) M × List (M × Sig)) =>
    (ProbOracleComp.runWith O_log ((type2Handler S pair msk j pkStar q).run s.1) s.2).map
      (fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
  rw [ProbOracleComp.runWith_run_interpret, PMF.map_comp]
  let R : IBSGameState ID (CertIBSUserKey PK SK Sig) M →
      IBSGameState ID (Type2UserEntry PK SK Sig) M × List (M × Sig) → Prop :=
    fun st ⟨st₂, log⟩ =>
      (st.users.map Prod.fst).Nodup ∧
      st₂ = eraseSlot j st ∧
      (∀ h : j < st.users.length, (st.users[j]'h).2.vk = pkStar ∧ (st.users[j]'h).2.sk = skStar) ∧
      (∀ m ∈ log.map Prod.fst, ∃ h : j < st.users.length, ((st.users[j]'h).1, m) ∈ st.signed)
  let step₂ : (q : IBSQuery ID M) →
      ibsQuerySpec (CertIBSUserKey PK SK Sig) (CertIBSSig PK Sig) q →
      IBSGameState ID (CertIBSUserKey PK SK Sig) M →
      IBSGameState ID (Type2UserEntry PK SK Sig) M × List (M × Sig) →
      IBSGameState ID (Type2UserEntry PK SK Sig) M × List (M × Sig) :=
    fun q a st' ⟨_, log⟩ =>
      match q, a with
      | .keyDer _, _ => (eraseSlot j st', log)
      | .sign id m, σ_ibs =>
        let log' :=
          if ∃ h : j < st'.users.length, (st'.users[j]'h).1 = id then
            log ++ [(m, σ_ibs.sig)]
          else log
        (eraseSlot j st', log')
  -- Helper: single-step invariants of `O₁`
  have hO₁_inv : ∀ q st a st', (a, st') ∈ (O₁ q st).support →
      ((st.users.map Prod.fst).Nodup → (st'.users.map Prod.fst).Nodup) ∧
      ((∀ h : j < st.users.length,
          (st.users[j]'h).2.vk = pkStar ∧ (st.users[j]'h).2.sk = skStar) →
        ∀ h : j < st'.users.length,
          (st'.users[j]'h).2.vk = pkStar ∧ (st'.users[j]'h).2.sk = skStar) ∧
      (∀ h : j < st.users.length, ∃ h' : j < st'.users.length, st'.users[j]'h' = st.users[j]'h) ∧
      (∀ x ∈ st.corrupted, x ∈ st'.corrupted) ∧
      (∀ x ∈ st.signed, x ∈ st'.signed) ∧
      (∀ id m, q = .sign id m → (id, m) ∈ st'.signed) := by
    intro q st a st' hsupp
    cases q with
    | keyDer id =>
      simp only [O₁, plantedIbsOracle, StateT.run] at hsupp
      cases hf : findUser id st.users with
      | some usk =>
        simp only [hf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsupp
        rcases hsupp with ⟨_, rfl⟩
        exact ⟨fun h => h, fun h => h, fun h => ⟨h, rfl⟩, fun _ hx => List.mem_cons_of_mem _ hx,
          fun _ hx => hx, fun _ _ h => nomatch h⟩
      | none =>
        by_cases hlen : st.users.length = j
        · simp only [hf, hlen, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
          obtain ⟨cert, _, _, rfl⟩ := hsupp
          refine ⟨fun hnd => nodup_append_of_findUser_none hnd hf _, fun _ h' => ?_,
            fun h => absurd h (by omega), fun _ hx => List.mem_cons_of_mem _ hx,
            fun _ hx => hx, fun _ _ h => nomatch h⟩
          rw [List.getElem_append_right (by omega)]; simp [hlen]
        · simp only [hf, hlen, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
          obtain ⟨⟨vk, sk⟩, _, cert, _, _, rfl⟩ := hsupp
          refine ⟨fun hnd => nodup_append_of_findUser_none hnd hf _, fun hslot h' => ?_,
            fun h => ⟨by simp; omega, List.getElem_append_left h⟩,
            fun _ hx => List.mem_cons_of_mem _ hx, fun _ hx => hx, fun _ _ h => nomatch h⟩
          have hlt : j < st.users.length := by simp at h'; omega
          rw [List.getElem_append_left hlt]; exact hslot hlt
    | sign id m0 =>
      simp only [O₁, plantedIbsOracle, StateT.run] at hsupp
      cases hf : findUser id st.users with
      | some usk =>
        simp only [hf, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hsupp
        obtain ⟨_, _, _, rfl⟩ := hsupp
        refine ⟨fun h => h, fun h => h, fun h => ⟨h, rfl⟩, fun _ hx => hx,
          fun _ hx => List.mem_cons_of_mem _ hx, fun _ _ h => ?_⟩
        cases h; exact List.mem_cons_self
      | none =>
        by_cases hlen : st.users.length = j
        · simp only [hf, hlen, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
          obtain ⟨cert, _, σ, _, _, rfl⟩ := hsupp
          refine ⟨fun hnd => nodup_append_of_findUser_none hnd hf _, fun _ h' => ?_,
            fun h => absurd h (by omega), fun _ hx => hx, fun _ hx => List.mem_cons_of_mem _ hx,
            fun _ _ h => ?_⟩
          · rw [List.getElem_append_right (by omega)]; simp [hlen]
          · cases h; exact List.mem_cons_self
        · simp only [hf, hlen, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
          obtain ⟨⟨vk, sk⟩, _, cert, _, σ, _, _, rfl⟩ := hsupp
          refine ⟨fun hnd => nodup_append_of_findUser_none hnd hf _, fun hslot h' => ?_,
            fun h => ⟨by simp; omega, List.getElem_append_left h⟩, fun _ hx => hx,
            fun _ hx => List.mem_cons_of_mem _ hx, fun _ _ h => ?_⟩
          · have hlt : j < st.users.length := by simp at h'; omega
            rw [List.getElem_append_left hlt]; exact hslot hlt
          · cases h; exact List.mem_cons_self
  have hbad_mono : ∀ q st, slotCorrupted j st → ∀ a st', (a, st') ∈ (O₁ q st).support →
      slotCorrupted j st' := by
    intro q st ⟨hlt, hcorr⟩ a st' hsupp
    obtain ⟨_, _, hpres_j, hpres_corr, _, _⟩ := hO₁_inv q st a st' hsupp
    obtain ⟨hlt', hget'⟩ := hpres_j hlt
    exact ⟨hlt', hget'.symm ▸ hpres_corr _ hcorr⟩
  have hmain : ∀ (prog : ProbOracleComp (ibsQuerySpec (ID := ID) (M := M)
        (CertIBSUserKey PK SK Sig) (CertIBSSig PK Sig)) (ID × M × CertIBSSig PK Sig))
      (st : IBSGameState ID (CertIBSUserKey PK SK Sig) M)
      (s₂ : IBSGameState ID (Type2UserEntry PK SK Sig) M × List (M × Sig)),
      R st s₂ →
      ((ProbOracleComp.runWith O₁ prog st).map (fun p => type2AtSlot S pair mpk j p.1 p.2)) true ≤
        ((ProbOracleComp.runWith O₂ prog s₂).map
          (fun p => S.verify pkStar p.1.2.1 p.1.2.2.sig &&
            freshMessage p.1.2.1 p.1.2.2.sig p.2.2)) true := by
    intro prog
    induction prog using ProbOracleComp.induction with
    | pure out =>
      intro st ⟨st₂, log⟩ ⟨_, hst₂, hslot, hlog⟩
      subst hst₂
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      cases ht2 : type2AtSlot S pair mpk j out st
      · simp
      · simp only [type2AtSlot, Bool.and_eq_true] at ht2
        rcases ht2 with ⟨hwin, hmatch⟩
        cases hget : st.users[j]? with
        | none => simp [hget] at hmatch
        | some entry =>
          rcases entry with ⟨id', usk'⟩
          simp only [hget, decide_eq_true_eq] at hmatch
          rcases hmatch with ⟨rfl, hvk_eq⟩
          have hlt : j < st.users.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          have hget' : st.users[j]'hlt = (out.1, usk') := by
            rw [List.getElem?_eq_getElem hlt] at hget
            exact Option.some.inj hget
          have hpk : usk'.vk = pkStar := by
            have := (hslot hlt).1; simpa [hget'] using this
          have hvk_star : out.2.2.vk = pkStar := hvk_eq.symm.trans hpk
          simp only [ufIdCmaWin, Bool.and_eq_true, Bool.not_eq_true',
            certIBS_verify_eq_true_iff] at hwin
          have hver : S.verify pkStar out.2.1 out.2.2.sig = true := hvk_star ▸ hwin.1.1.2
          have hfresh : freshMessage out.2.1 out.2.2.sig log = true := by
            simp only [freshMessage, decide_eq_true_eq]
            intro hmem
            obtain ⟨hlt2, hsigned⟩ := hlog out.2.1 hmem
            have hget2 : (st.users[j]'hlt2).1 = out.1 := by
              have : st.users[j]'hlt2 = (out.1, usk') := hget'; simp [this]
            rw [hget2] at hsigned
            exact absurd ((List.contains_iff_mem.mpr hsigned).symm.trans hwin.2) (by decide)
          simp [hver, hfresh]
    | sample_bind n cont ih =>
      intro st s₂ hR
      simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      exact PMF.bind_apply_mono_on_support _ true fun i _ => ih i st s₂ hR
    | query_bind q cont ih =>
      intro st ⟨st₂, log⟩ hR
      have hbad_kills : ∀ a st', slotCorrupted j st' →
          ((ProbOracleComp.runWith O₁ (cont a) st').map
            (fun p => type2AtSlot S pair mpk j p.1 p.2)) true = 0 := by
        intro a st' hb'
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun ⟨out, st''⟩ => ?_
        by_cases hsupp : (out, st'') ∈ (ProbOracleComp.runWith O₁ (cont a) st').support
        · have hb'' : slotCorrupted j st'' := ProbOracleComp.runWith_invariant O₁ (slotCorrupted j)
            hbad_mono (cont a) st' hb' out st'' hsupp
          have hf : type2AtSlot S pair mpk j out st'' = false := by
            rcases hb'' with ⟨hlt'', hcorr''⟩
            simp only [type2AtSlot, List.getElem?_eq_getElem hlt'', ufIdCmaWin,
              Bool.and_eq_false_iff, Bool.not_eq_false', List.contains_iff_mem,
              decide_eq_false_iff_not]
            by_cases hid : (st''.users[j]'hlt'').1 = out.1
            · left; left; right; exact hid ▸ hcorr''
            · right; intro h; exact hid h.1
          simp [hf]
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp]; simp
      by_cases hall_bad : ∀ a st', (a, st') ∈ (O₁ q st).support → slotCorrupted j st'
      · have hzero :
            ((ProbOracleComp.runWith O₁ (ProbOracleComp.query q >>= cont) st).map
              (fun p => type2AtSlot S pair mpk j p.1 p.2)) true = 0 := by
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
            PMF.bind_apply]
          refine tsum_eq_zero_iff.mpr fun ⟨a, st'⟩ => ?_
          by_cases hsupp : (a, st') ∈ (O₁ q st).support
          · rw [hbad_kills a st' (hall_bad a st' hsupp), mul_zero]
          · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, zero_mul]
        rw [hzero]
        exact bot_le
      · rcases hR with ⟨hnd, hst₂, hslot, hlog⟩
        subst hst₂
        have hstep_match :
            (O₁ q st).map (fun (a, st') => (a, step₂ q a st' (eraseSlot j st, log))) =
              O₂ q (eraseSlot j st, log) := by
          cases q with
          | keyDer id =>
            have hfind_er := findUser_mapIdx_users j st.users hnd id
            simp only [O₁, O₂, O_log, plantedIbsOracle, type2Handler, eraseSlot, StateT.run,
              hfind_er]
            cases hf : findUser id st.users with
            | some usk =>
              have hnot_at_j : ¬∃ h : j < st.users.length, (st.users[j]'h).1 = id := by
                rintro ⟨hlt, hid_eq⟩
                apply hall_bad; intro a st' hsupp
                simp only [O₁, plantedIbsOracle, StateT.run, hf, ProbComp.eval_pure,
                  PMF.mem_support_pure_iff] at hsupp
                rcases hsupp with ⟨_, rfl⟩
                exact ⟨hlt, hid_eq.symm ▸ List.mem_cons_self⟩
              simp [hnot_at_j, ProbOracleComp.runWith_pure, step₂, eraseSlot]
            | none =>
              have hne_len : st.users.length ≠ j := by
                intro hlen; apply hall_bad; intro a st' hsupp
                simp only [O₁, plantedIbsOracle, StateT.run, hf, hlen, ↓reduceIte,
                  ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff] at hsupp
                obtain ⟨cert, _, _, rfl⟩ := hsupp
                refine ⟨by simp; omega, ?_⟩
                rw [List.getElem_append_right (by omega)]; simp [hlen]
              have hlen_er : (eraseSlot j st).users.length ≠ j := by simpa [eraseSlot] using hne_len
              simp only [eraseSlot] at hlen_er
              simp only [hne_len, hlen_er, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
                ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
                PMF.map_bind, PMF.pure_map]
              congr 1; funext ⟨vk, sk⟩; congr 1; funext cert
              simp only [step₂, eraseSlot, mapIdx_append_singleton, hne_len, ↓reduceIte]
          | sign id m =>
            have hfind_er := findUser_mapIdx_users j st.users hnd id
            simp only [O₁, O₂, O_log, plantedIbsOracle, type2Handler, eraseSlot, StateT.run,
              hfind_er]
            cases hf : findUser id st.users with
            | some usk =>
              by_cases hat_j : ∃ h : j < st.users.length, (st.users[j]'h).1 = id
              · rcases hat_j with ⟨hlt, hid_eq⟩
                have huskeq : (st.users[j]'hlt).2 = usk := by
                  have hmem : (id, (st.users[j]'hlt).2) ∈ st.users := by
                    rw [← hid_eq]; exact List.getElem_mem hlt
                  have hf2 := findUser_eq_some_of_mem_of_nodup hnd hmem
                  rw [hf] at hf2; exact Option.some.inj hf2.symm
                have hsk_eq : usk.sk = skStar := by rw [← huskeq]; exact (hslot hlt).2
                simp only [show ∃ h : j < st.users.length, (st.users[j]'h).1 = id from
                  ⟨hlt, hid_eq⟩, ↓reduceIte, hsk_eq, ProbComp.eval_bind, ProbComp.eval_pure,
                  ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
                  ProbOracleComp.runWith_pure, signLogStep_eq, PMF.map_bind, PMF.bind_map,
                  PMF.pure_map, Function.comp_def]
                congr 1; funext σ
                simp [step₂, eraseSlot, show ∃ h : j < st.users.length, (st.users[j]'h).1 = id from
                  ⟨hlt, hid_eq⟩]
              · simp only [hat_j, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
                  ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
                  PMF.map_bind, PMF.pure_map]
                congr 1; funext σ
                simp [step₂, eraseSlot, hat_j]
            | none =>
              by_cases hlen : st.users.length = j
              · have hlen_er : (eraseSlot j st).users.length = j := by simpa [eraseSlot] using hlen
                simp only [eraseSlot] at hlen_er
                simp only [hlen, hlen_er, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
                  ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                  ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, signLogStep_eq,
                  PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
                congr 1; funext cert; congr 1; funext σ
                have hat_j' : ∃ h : j < (st.users ++
                      [(id, CertIBSUserKey.mk cert pkStar skStar)]).length,
                    ((st.users ++ [(id, CertIBSUserKey.mk cert pkStar skStar)])[j]'h).1 = id := by
                  refine ⟨by simp; omega, ?_⟩
                  rw [List.getElem_append_right (by omega)]; simp [hlen]
                simp only [step₂, hat_j', ↓reduceIte, eraseSlot, mapIdx_append_singleton, hlen]
              · have hlen_er : (eraseSlot j st).users.length ≠ j := by simpa [eraseSlot] using hlen
                simp only [eraseSlot] at hlen_er
                simp only [hlen, hlen_er, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
                  ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
                  PMF.map_bind, PMF.pure_map]
                congr 1; funext ⟨vk, sk⟩; congr 1; funext cert; congr 1; funext σ
                have hnot_at_j' : ¬∃ h : j < (st.users ++
                      [(id, CertIBSUserKey.mk cert vk sk)]).length,
                    ((st.users ++ [(id, CertIBSUserKey.mk cert vk sk)])[j]'h).1 = id := by
                  rintro ⟨hlt', hid_eq⟩
                  have hlt : j < st.users.length := by simp at hlt'; omega
                  rw [List.getElem_append_left hlt] at hid_eq
                  exact findUser_ne_none_of_mem
                    (hid_eq ▸ List.getElem_mem hlt : (id, (st.users[j]'hlt).2) ∈ st.users) hf
                simp only [step₂, hnot_at_j', ↓reduceIte, eraseSlot, mapIdx_append_singleton, hlen]
        have hstep_R : ∀ a st', (a, st') ∈ (O₁ q st).support →
            R st' (step₂ q a st' (eraseSlot j st, log)) := by
          intro a st' hsupp
          obtain ⟨hnd_step, hslot_step, hpres_j, _, hpres_sig, hadd_sig⟩ := hO₁_inv q st a st' hsupp
          refine ⟨hnd_step hnd, ?_, hslot_step hslot, ?_⟩
          · cases q <;> rfl
          · have hlog_old : ∀ m ∈ log.map Prod.fst,
                ∃ h : j < st'.users.length, ((st'.users[j]'h).1, m) ∈ st'.signed := by
              intro m hm
              obtain ⟨hlt, hsig⟩ := hlog m hm
              obtain ⟨hlt', hget'⟩ := hpres_j hlt
              exact ⟨hlt', hget'.symm ▸ hpres_sig _ hsig⟩
            cases q with
            | keyDer id => exact hlog_old
            | sign id m0 =>
              intro m hm
              dsimp only [step₂] at hm
              split_ifs at hm with hat_j'
              · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
                  List.mem_singleton] at hm
                rcases hm with hm_old | rfl
                · exact hlog_old m hm_old
                · rcases hat_j' with ⟨hlt', hid_eq⟩
                  exact ⟨hlt', hid_eq.symm ▸ hadd_sig id m rfl⟩
              · exact hlog_old m hm
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
        rw [← hstep_match, PMF.bind_map]
        exact PMF.bind_apply_mono_on_support _ true fun ⟨a, st'⟩ hsupp =>
          ih a st' (step₂ q a st' (eraseSlot j st, log)) (hstep_R a st' hsupp)
  have hinit : R ⟨[], [], []⟩ (⟨[], [], []⟩, []) :=
    ⟨List.nodup_nil, rfl, fun h => by simp at h, by simp⟩
  exact hmain (A mpk) ⟨[], [], []⟩ (⟨[], [], []⟩, []) hinit

end ReductionProof

/-! ### Main Concrete and Asymptotic Security Theorems (`main.tex:293`) -/

/-- **Concrete Security of Certificate-Based IBS (`main.tex:293`, Bellare–Namprempre–Neven 2004,
Dodis–Katz–Xu–Yung 2003, Gentry–Silverberg 2002)**:
for any signature scheme `S`, injective certificate pairing `pair : PK → ID → M`, and UF-ID-CMA
adversary `A` making at most `Q' + 1` oracle queries,
`Adv_UF-ID-CMA(A) ≤ Adv_EUF-CMA(type1Forger A) + (Q' + 1) · Adv_EUF-CMA(type2Forger Q' A)`. -/
theorem certIBS_ufIdCma_le_eufCma {PK SK ID M Sig : Type}
    [DecidableEq ID] [DecidableEq M] [Inhabited Sig] [Inhabited SK]
    (S : Signature.Scheme PK SK M Sig) (pair : PK → ID → M)
    (hpair : Function.Injective (Function.uncurry pair))
    (Q' : ℕ)
    (A : IBSAdversary PK ID (CertIBSUserKey PK SK Sig) M (CertIBSSig PK Sig))
    (hQ : ∀ mpk, (A mpk).IsQueryBounded (Q' + 1)) :
    (ufIdCmaExperiment (certIBS S pair) A).succProbability ≤
      (S.eufCmaExperiment (type1Forger S pair A)).succProbability +
        ((Q' + 1 : ℕ) : ℝ≥0) * (S.eufCmaExperiment (type2Forger S pair Q' A)).succProbability := by
  classical
  suffices h_enn :
      ProbComp.eval (ufIdCmaExperiment (certIBS S pair) A) true ≤
        ProbComp.eval (S.eufCmaExperiment (type1Forger S pair A)) true +
          ((Q' + 1 : ℕ) : ℝ≥0∞) *
            ProbComp.eval (S.eufCmaExperiment (type2Forger S pair Q' A)) true by
    have h1 : ProbComp.eval (S.eufCmaExperiment (type1Forger S pair A)) true ≠ ⊤ :=
      PMF.apply_ne_top _ _
    have h2 : ((Q' + 1 : ℕ) : ℝ≥0∞) *
        ProbComp.eval (S.eufCmaExperiment (type2Forger S pair Q' A)) true ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)
    have hmono := ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) h_enn
    simpa only [Experiment.succProbability, Game.succProbability,
      ENNReal.toNNReal_add h1 h2, ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast] using hmono
  let type2Run : Fin (Q' + 1) → PK → SK → PK → SK → PMF Bool :=
    fun j mpk msk pkStar skStar =>
      (ProbOracleComp.runWith (signLogStep S skStar)
        ((runStateOracle (A mpk) (type2Handler S pair msk j.val pkStar)).run ⟨[], [], []⟩) []).map
        (fun p => S.verify pkStar p.1.1.2.1 p.1.1.2.2.sig &&
          freshMessage p.1.1.2.1 p.1.1.2.2.sig p.2)
  have hlhs_expand :
      ProbComp.eval (ufIdCmaExperiment (certIBS S pair) A) true =
        ((ProbComp.eval S.keyGen).bind fun ⟨mpk, msk⟩ =>
          (ProbOracleComp.runWith
            (fun q st => ProbComp.eval ((ibsOracle (certIBS S pair) msk q).run st))
            (A mpk) ⟨[], [], []⟩).map
            (fun p => ufIdCmaWin (certIBS S pair) mpk p.1 p.2)) true := by
    simp only [ufIdCmaExperiment, certIBS, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_runState, PMF.map]
    rfl
  have ht1_expand :
      ProbComp.eval (S.eufCmaExperiment (type1Forger S pair A)) true =
        ((ProbComp.eval S.keyGen).bind fun ⟨mpk, msk⟩ =>
          (ProbComp.eval (((type1Forger S pair A) mpk).runLogWith (Signer.ofSign S.sign msk))).map
            (fun p => S.verify mpk p.1.1 p.1.2 && freshMessage p.1.1 p.1.2 p.2)) true := by
    rw [Signature.Scheme.eufCmaExperiment, eval_forgeExperiment_eq]
  have ht2_expand :
      ((Q' + 1 : ℕ) : ℝ≥0∞) *
          ProbComp.eval (S.eufCmaExperiment (type2Forger S pair Q' A)) true =
        ∑ j : Fin (Q' + 1),
          ((ProbComp.eval S.keyGen).bind fun ⟨mpk, msk⟩ =>
            (ProbComp.eval S.keyGen).bind fun ⟨pkStar, skStar⟩ =>
              type2Run j mpk msk pkStar skStar) true := by
    rw [Signature.Scheme.eufCmaExperiment, eval_forgeExperiment_eq]
    have hinner : ∀ pkStar skStar,
        (ProbComp.eval (((type2Forger S pair Q' A) pkStar).runLogWith
            (Signer.ofSign S.sign skStar))).map
          (fun p => S.verify pkStar p.1.1 p.1.2 && freshMessage p.1.1 p.1.2 p.2) =
        (ProbComp.eval S.keyGen).bind fun ⟨mpk, msk⟩ =>
          (ProbComp.eval (ProbComp.unifFin Q')).bind fun j =>
            type2Run j mpk msk pkStar skStar := by
      intro pkStar skStar
      rw [ProbOracleComp.runLogWith, ProbOracleComp.eval_runState]
      simp only [type2Forger, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map,
        Function.comp_def, type2Run]
      rfl
    simp only [hinner]
    have hcomm :
        ((ProbComp.eval S.keyGen).bind fun ⟨pkStar, skStar⟩ =>
          (ProbComp.eval S.keyGen).bind fun ⟨mpk, msk⟩ =>
            (ProbComp.eval (ProbComp.unifFin Q')).bind fun j =>
              type2Run j mpk msk pkStar skStar) =
        (ProbComp.eval (ProbComp.unifFin Q')).bind fun j =>
          (ProbComp.eval S.keyGen).bind fun ⟨mpk, msk⟩ =>
            (ProbComp.eval S.keyGen).bind fun ⟨pkStar, skStar⟩ =>
              type2Run j mpk msk pkStar skStar := by
      rw [PMF.bind_comm (ProbComp.eval S.keyGen) (ProbComp.eval S.keyGen)]
      symm
      rw [PMF.bind_comm (ProbComp.eval (ProbComp.unifFin Q')) (ProbComp.eval S.keyGen)]
      congr 1; funext ⟨mpk, msk⟩
      exact PMF.bind_comm _ _ _
    rw [hcomm, ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero Q'))
      (ENNReal.natCast_ne_top _), one_mul]
  rw [hlhs_expand, ht1_expand, ht2_expand]
  have hsum_bind :
      (∑ j : Fin (Q' + 1),
        ((ProbComp.eval S.keyGen).bind fun ⟨mpk, msk⟩ =>
          (ProbComp.eval S.keyGen).bind fun ⟨pkStar, skStar⟩ =>
            type2Run j mpk msk pkStar skStar) true) =
      ∑' kp : PK × SK, ProbComp.eval S.keyGen kp *
        ∑ j : Fin (Q' + 1),
          ((ProbComp.eval S.keyGen).bind fun ⟨pkStar, skStar⟩ =>
            type2Run j kp.1 kp.2 pkStar skStar) true := by
    simp_rw [PMF.bind_apply]
    rw [tsum_finset_sum_ennreal]
    congr 1; funext kp
    rw [Finset.mul_sum]
  rw [hsum_bind, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun ⟨mpk, msk⟩ => ?_
  rw [← mul_add]
  gcongr
  let μ := ProbOracleComp.runWith
    (fun q st => ProbComp.eval ((ibsOracle (certIBS S pair) msk q).run st))
    (A mpk) ⟨[], [], []⟩
  have hsplit :
      (μ.map (fun p => ufIdCmaWin (certIBS S pair) mpk p.1 p.2)) true ≤
        (μ.map (fun p => type1Event S pair mpk p.1 p.2)) true +
          ∑ j : Fin (Q' + 1), (μ.map (fun p => type2AtSlot S pair mpk j.val p.1 p.2)) true := by
    simp only [PMF.map_apply]
    rw [tsum_finset_sum_ennreal, ← tsum_add]
    refine tsum_le_tsum fun ⟨out, st⟩ => ?_
    by_cases hsupp : (out, st) ∈ μ.support
    · by_cases hwin : ufIdCmaWin (certIBS S pair) mpk out st = true
      · simp only [hwin, ↓reduceIte]
        cases hf : findUser out.1 st.users with
        | none =>
          have ht1 : type1Event S pair mpk out st = true := by simp [type1Event, hwin, hf]
          simp only [ht1, ↓reduceIte]; exact le_self_add
        | some usk =>
          by_cases hvk : usk.vk = out.2.2.vk
          · have hmem : (out.1, usk) ∈ st.users := mem_of_findUser_eq_some hf
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
            have hlen_le : st.users.length ≤ Q' + 1 := by
              have hmeas := ProbOracleComp.measure_runState_le (hQ mpk)
                (ibsOracle (certIBS S pair) msk) (fun s => s.users.length)
                (ibsOracle_users_length_step (certIBS S pair) msk) ⟨[], [], []⟩ (out, st)
                (by rw [ProbOracleComp.eval_runState]; exact hsupp)
              simpa using hmeas
            let j0 : Fin (Q' + 1) := ⟨idx, Nat.lt_of_lt_of_le hidx_lt hlen_le⟩
            have ht2 : type2AtSlot S pair mpk j0.val out st = true := by
              simp [type2AtSlot, hwin, j0, List.getElem?_eq_getElem hidx_lt, hidx_eq, hvk]
            refine le_trans ?_ (le_self_add.trans_eq (add_comm _ _))
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j0))
            simp [ht2]
          · have ht1 : type1Event S pair mpk out st = true := by simp [type1Event, hwin, hf, hvk]
            simp only [ht1, ↓reduceIte]; exact le_self_add
      · simp [hwin]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp]; simp
  refine le_trans hsplit (add_le_add ?_ ?_)
  · exact type1_bound S pair hpair A mpk msk
  · refine Finset.sum_le_sum fun j _ => ?_
    change (μ.map (fun p => type2AtSlot S pair mpk j.val p.1 p.2)) true ≤ _
    rw [show μ = (ProbComp.eval S.keyGen).bind fun kp =>
        ProbOracleComp.runWith
          (fun q st => ProbComp.eval ((plantedIbsOracle S pair msk j.val kp.1 kp.2 q).run st))
          (A mpk) ⟨[], [], []⟩ from
      eval_real_eq_bind_planted S pair mpk msk j.val A]
    rw [PMF.map_bind]
    exact PMF.bind_apply_mono_on_support _ true fun ⟨pkStar, skStar⟩ _ =>
      type2_bound_at_slot S pair mpk msk j.val pkStar skStar A

/-- **Asymptotic EUF-CMA → UF-ID-CMA Security of Certificate-Based IBS (`main.tex:293`)**:
for any security-parameter-indexed family of signature schemes `S n`, injective pairings `pair n`,
and adversaries `A n` with polynomially bounded query counts `Q' n + 1`, if both induced EUF-CMA
forgers have negligible advantage against `S`, then `A` has negligible UF-ID-CMA advantage against
`certIBS (S n) (pair n)`. -/
theorem certIBS_ufIdCma_negligible {PK SK ID M Sig : ℕ → Type}
    [∀ n, DecidableEq (ID n)] [∀ n, DecidableEq (M n)]
    [∀ n, Inhabited (Sig n)] [∀ n, Inhabited (SK n)]
    (S : (n : ℕ) → Signature.Scheme (PK n) (SK n) (M n) (Sig n))
    (pair : (n : ℕ) → PK n → ID n → M n)
    (hpair : ∀ n, Function.Injective (Function.uncurry (pair n)))
    (Q' : ℕ → ℕ)
    (hQpoly : PolynomiallyBounded (fun n => Q' n + 1))
    (A : (n : ℕ) → IBSAdversary (PK n) (ID n) (CertIBSUserKey (PK n) (SK n) (Sig n))
      (M n) (CertIBSSig (PK n) (Sig n)))
    (hQ : ∀ n mpk, (A n mpk).IsQueryBounded (Q' n + 1))
    (h1 : Negligible (fun n =>
      ((S n).eufCmaExperiment (type1Forger (S n) (pair n) (A n))).succProbability))
    (h2 : Negligible (fun n =>
      ((S n).eufCmaExperiment (type2Forger (S n) (pair n) (Q' n) (A n))).succProbability)) :
    Negligible (fun n => (ufIdCmaExperiment (certIBS (S n) (pair n)) (A n)).succProbability) :=
  negligible_of_le (h1.add (h2.polynomiallyBounded_mul hQpoly)) fun n =>
    certIBS_ufIdCma_le_eufCma (S n) (pair n) (hpair n) (Q' n) (A n) (hQ n)

/-! ### Non-Vacuity Witness for Generic Certificate-Based IBS -/

/-- Unconditional non-degenerate inhabitation of `certIBS_correct` and `certIBS_ufIdCma_le_eufCma`:
there exists a non-trivial correct signature scheme on multi-element types (`Bool` keys,
`Bool × ℕ` messages, `Bool × (Bool × ℕ)` signatures), an injective pairing `pair`, and a
query-bounded adversary making 1 query for which both theorems apply non-vacuously. -/
theorem certIBS_nonvacuity :
    ∃ (S : Signature.Scheme Bool Bool (Bool × ℕ) (Bool × (Bool × ℕ)))
      (pair : Bool → ℕ → Bool × ℕ)
      (A : IBSAdversary Bool ℕ (CertIBSUserKey Bool Bool (Bool × (Bool × ℕ)))
        (Bool × ℕ) (CertIBSSig Bool (Bool × (Bool × ℕ)))),
      S.Correct ∧
      Function.Injective (Function.uncurry pair) ∧
      (∀ mpk, (A mpk).IsQueryBounded 1) ∧
      (certIBS S pair).Correct := by
  let S : Signature.Scheme Bool Bool (Bool × ℕ) (Bool × (Bool × ℕ)) :=
    { keyGen := ProbComp.unifFin 1 >>= fun b => pure (b.val == 1, b.val == 1)
      sign := fun sk m => pure (sk, m)
      verify := fun pk m σ => decide (σ = (pk, m)) }
  let pair : Bool → ℕ → Bool × ℕ := fun vk id => (vk, id)
  let A : IBSAdversary Bool ℕ (CertIBSUserKey Bool Bool (Bool × (Bool × ℕ)))
      (Bool × ℕ) (CertIBSSig Bool (Bool × (Bool × ℕ))) := fun _ =>
    ProbOracleComp.query (IBSQuery.sign 0 (false, 42)) >>= fun σ => pure (1, (true, 7), σ)
  have hS : S.Correct := by
    intro ⟨pk, sk⟩ hkeys m σ hσ
    simp only [S, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys hσ
    obtain ⟨b, _, rfl, rfl⟩ := hkeys; subst hσ; simp [S]
  have hpair : Function.Injective (Function.uncurry pair) := fun ⟨_, _⟩ ⟨_, _⟩ h => h
  have hQ : ∀ mpk, (A mpk).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  exact ⟨S, pair, A, hS, hpair, hQ, certIBS_correct hS pair⟩

end Papers.arxiv_2507_12670
