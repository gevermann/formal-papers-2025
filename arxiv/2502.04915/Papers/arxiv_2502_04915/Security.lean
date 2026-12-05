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

public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrSignature
public import Papers.arxiv_2502_04915.LawfulInterception
public import Papers.arxiv_2502_04915.SlotHybrid

import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 1: EU-CMA Security of `E2IBS` in the Random Oracle Model

Formalizes Theorem 1 (`main.tex:451-480`) of Yilu Dong, Rouzbeh Behnia, Attila A. Yavuz, and
Syed Rafiul Hussain, *"Securing 5G Bootstrapping: A Two-Layer IBS Authentication Protocol"*
(`arXiv:2502.04915`):

- **Black-box reduction (`e2ibsToSchnorrForger`, `e2ibsEcdlSolver`)**: given any
  `(Qc, Qs, Qh1, Qh2)`-bounded EU-CMA adversary `A` against `E2IBS` (Algorithm 1), constructs an
  explicit `ROMSignature.Forger` against `schnorrROMScheme ι P` making at most `Qs` signing calls
  and `Qs + Qh2` hash calls, and composes it with `FiatShamir.reduction` (Bellare–Neven general
  forking lemma) to obtain an explicit ECDL solver `e2ibsEcdlSolver`.
- **Concrete EU-CMA security bound (`e2ibs_eufCma_security`)**:
  `Pr[EU-CMA(A)] ≤ (Qs + 1) * (Qs * (2 * Qs + Qh2) / p + (Qs + Qh2 + 1) / |Ch|`
  `  + √((Qs + Qh2 + 1) * Pr[ECDL(C)]))`.
- **Asymptotic `Negligible` security (`e2ibs_eufCma_negligible`)**: whenever `Qs, Qh2` are
  polynomially bounded, `1 / p` and `1 / |Ch|` are negligible, and `e2ibsEcdlSolver` succeeds
  with negligible probability, `A` succeeds in `e2ibsIdealEufCmaGame` with negligible probability.
-/

public section

namespace Papers.arxiv_2502_04915

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal ENNReal

/-! ## Step 1: Deterministic Presampled Reduction & Schnorr Forger -/

/-- Deterministic local state carried by the Schnorr-reduction forger `e2ibsToSchnorrForger`
while simulating `O_Corrupt`, `O_Sign`, `H₁`, and `H₂` for `A`. -/
@[ext] structure E2IBSRedState (p t k : ℕ) (G ID Msg : Type) where
  /-- Non-target user secret scalars `u_U ∈ ZMod p`. -/
  uTable : List (ID × ZMod p)
  /-- Distinct uncorrupted users first seen in `O_Sign`, in order of first appearance. -/
  signUsers : List ID
  /-- The unique user assigned to the guessed target slot `idxStar`, once encountered. -/
  targetUser : Option ID
  /-- Deterministic memoization cache for `H₁`. -/
  h1Cache : List ((ID × G) × (Fin k → Fin t))
  /-- Identities queried to `O_Corrupt`. -/
  corrupted : List ID
  /-- `(U, m)` pairs queried to `O_Sign`. -/
  signed : List (ID × Msg)
  /-- Latched `true` if `A` attempts to corrupt `targetUser`. -/
  hitTarget : Bool
  /-- Remaining presampled `(uVal, h1Val, rVal)` triples. -/
  samples : List (StepSample p t k)

/-- Deterministic handler translating one query of the IBS adversary `A` into at most one Schnorr
signing call and at most one `H₂` hash call, given the Schnorr public key `Y` (representing
`-C_{target}`), master secrets `z`, and guessed target slot `idxStar : Fin (Qs + 1)`. -/
@[expose] def e2ibsRedHandler {p t k : ℕ} [NeZero t] {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G] [DecidableEq ID]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (Y : G) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1)) :
    (q : IBSOracleQuery ID Msg (ID × G) (Msg × G)) →
      StateT (E2IBSRedState p t k G ID Msg)
        (OracleComp (ForgerSpec Msg (Msg × G) (G × ZMod p) Ch))
        (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
          (ID × G) (Fin k → Fin t) (Msg × G) Ch q)
  | .corrupt u => fun st =>
    let (uVal, h1Val, _) := st.samples.headD defaultStepSample
    let rest := st.samples.tail
    if st.targetUser = some u then
      pure ((0, -Y), { st with
        corrupted := u :: st.corrupted
        hitTarget := true
        samples := rest })
    else
      let (uScalar, uTable') := match st.uTable.lookup u with
        | some v => (v, st.uTable)
        | none => (uVal, (u, uVal) :: st.uTable)
      let comm := uScalar • P
      let (idx, h1Cache') := detLookupH1 (u, comm) h1Val st.h1Cache
      let sk := e2ibsSecKeySum z idx + uScalar
      pure ((sk, comm), { st with
        uTable := uTable'
        h1Cache := h1Cache'
        corrupted := u :: st.corrupted
        samples := rest })
  | .sign m u => fun st =>
    let (uVal, h1Val, rVal) := st.samples.headD defaultStepSample
    let rest := st.samples.tail
    if st.targetUser = some u then
      let comm := -Y
      let (idx, h1Cache') := detLookupH1 (u, comm) h1Val st.h1Cache
      let aVal := e2ibsSecKeySum z idx
      do
        let sig ← OracleComp.query (spec := ForgerSpec Msg (Msg × G) (G × ZMod p) Ch) (.inl m)
        let h ← OracleComp.query (spec := ForgerSpec Msg (Msg × G) (G × ZMod p) Ch)
          (.inr (m, sig.1))
        return (((sig.2 - ι h * aVal, h), comm), { st with
          h1Cache := h1Cache'
          signed := (u, m) :: st.signed
          samples := rest })
    else
      match st.uTable.lookup u with
      | some uScalar =>
        let comm := uScalar • P
        let (idx, h1Cache') := detLookupH1 (u, comm) h1Val st.h1Cache
        let sk := e2ibsSecKeySum z idx + uScalar
        do
          let h ← OracleComp.query (spec := ForgerSpec Msg (Msg × G) (G × ZMod p) Ch)
            (.inr (m, rVal • P))
          return (((rVal - ι h * sk, h), comm), { st with
            h1Cache := h1Cache'
            signed := (u, m) :: st.signed
            samples := rest })
      | none =>
        let slotNow := st.signUsers.length
        let signUsers' := st.signUsers ++ [u]
        if slotNow = idxStar.val then
          let comm := -Y
          let (idx, h1Cache') := detLookupH1 (u, comm) h1Val st.h1Cache
          let aVal := e2ibsSecKeySum z idx
          do
            let sig ← OracleComp.query (spec := ForgerSpec Msg (Msg × G) (G × ZMod p) Ch) (.inl m)
            let h ← OracleComp.query (spec := ForgerSpec Msg (Msg × G) (G × ZMod p) Ch)
              (.inr (m, sig.1))
            return (((sig.2 - ι h * aVal, h), comm), { st with
              signUsers := signUsers'
              targetUser := some u
              h1Cache := h1Cache'
              signed := (u, m) :: st.signed
              samples := rest })
        else
          let uTable' := (u, uVal) :: st.uTable
          let comm := uVal • P
          let (idx, h1Cache') := detLookupH1 (u, comm) h1Val st.h1Cache
          let sk := e2ibsSecKeySum z idx + uVal
          do
            let h ← OracleComp.query (spec := ForgerSpec Msg (Msg × G) (G × ZMod p) Ch)
              (.inr (m, rVal • P))
            return (((rVal - ι h * sk, h), comm), { st with
              uTable := uTable'
              signUsers := signUsers'
              h1Cache := h1Cache'
              signed := (u, m) :: st.signed
              samples := rest })
  | .hash1 q₁ => fun st =>
    let (_, h1Val, _) := st.samples.headD defaultStepSample
    let (idx, h1Cache') := detLookupH1 q₁ h1Val st.h1Cache
    pure (idx, { st with h1Cache := h1Cache', samples := st.samples.tail })
  | .hash2 q₂ => fun st =>
    do
      let h ← OracleComp.query (spec := ForgerSpec Msg (Msg × G) (G × ZMod p) Ch) (.inr q₂)
      return (h, { st with samples := st.samples.tail })

/-- Coins of the Schnorr reduction forger `e2ibsToSchnorrForger`: master secrets `z`, guessed slot
`idxStar`, adversary coins, presampled step tape of length `Q`, and final `H₁` fallback digest. -/
abbrev E2IBSRedCoins (p t k Qs : ℕ) (ACoins : Type) : Type :=
  (Fin t → ZMod p) × Fin (Qs + 1) × ACoins × List (StepSample p t k) × (Fin k → Fin t)

/-- Distribution of `E2IBSRedCoins`: all components drawn independently and uniformly. -/
@[expose] noncomputable def e2ibsRedCoinsPMF {p t k : ℕ} [NeZero p] [NeZero t]
    {ACoins : Type} (Qs Qtotal : ℕ) (acoins : PMF ACoins) :
    PMF (E2IBSRedCoins p t k Qs ACoins) := do
  let z ← PMF.uniformOfFintype (Fin t → ZMod p)
  let idxStar ← PMF.uniformOfFintype (Fin (Qs + 1))
  let c ← acoins
  let tape ← (PMF.iid (PMF.uniformOfFintype (StepSample p t k)) Qtotal).map List.ofFn
  let h1Final ← PMF.uniformOfFintype (Fin k → Fin t)
  return (z, idxStar, c, tape, h1Final)

/-- **Black-box reduction from `E2IBS` EU-CMA to `schnorrROMScheme` EUF-CMA**: converts any
`IBSForger` `A` with query budget `(Qc, Qs, Qh1, Qh2)` into a `ROMSignature.Forger` against
`schnorrROMScheme ι P` making at most `Qs` signing calls and `Qs + Qh2` hash calls. -/
@[expose] noncomputable def e2ibsToSchnorrForger {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G] [DecidableEq ID]
    (P : G) (ι : Ch ↪ ZMod p)
    (A : IBSForger (Fin t → G) ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch)
    (Qc Qs Qh1 Qh2 : ℕ) :
    ROMSignature.Forger G Msg (G × ZMod p) (Msg × G) Ch where
  Coins := E2IBSRedCoins p t k Qs A.Coins
  coins := e2ibsRedCoinsPMF Qs (Qc + Qs + Qh1 + Qh2) A.coins
  forge Y rcoins := do
    let (z, idxStar, c, tape, h1Final) := rcoins
    let mpk : Fin t → G := fun i => z i • P
    let initSt : E2IBSRedState p t k G ID Msg := ⟨[], [], none, [], [], [], false, tape⟩
    let ((uStar, mStar, sigStar), st) ←
      (interpret (e2ibsRedHandler P ι Qs Y z idxStar) (A.forge mpk c)).run initSt
    let commStar := -Y
    let (idxH1, _) := detLookupH1 (uStar, commStar) h1Final st.h1Cache
    let aStar := e2ibsSecKeySum z idxH1
    let R' := sigStar.1 • P + ι sigStar.2 • e2ibsEffectivePK mpk idxH1 commStar
    return (mStar, (R', sigStar.1 + ι sigStar.2 * aStar))

/-- **Explicit ECDL solver (`main.tex:451-480`)**: runs Bellare–Neven forking
(`FiatShamir.reduction`) on `e2ibsToSchnorrForger` and negates the challenge/exponent via
`negEcdlSolver`. -/
@[expose] noncomputable def e2ibsEcdlSolver {p t k : ℕ} [Fact p.Prime] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p)
    (A : IBSForger (Fin t → G) ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch)
    (Qc Qs Qh1 Qh2 : ℕ) : G → PMF (ZMod p) :=
  negEcdlSolver <|
    FiatShamir.reduction (Function.Embedding.refl _) (schnorr ι P)
      (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod p) G P) id ι)
      (linearExtract ι) 0 (e2ibsToSchnorrForger P ι A Qc Qs Qh1 Qh2) Qs (Qs + Qh2)

/-! ## Step 2: Query-Budget Preservation for `e2ibsToSchnorrForger` -/

private theorem isCostBounded_e2ibsRed_signing {p t k : ℕ} [NeZero t]
    {G ID Msg Ch α : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G] [DecidableEq ID]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (Y : G) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    {prog : OracleComp (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch) α} {n : ℕ}
    (h : IsCostBounded ibsSignCost prog n) (st : E2IBSRedState p t k G ID Msg) :
    IsCostBounded signingCost
      ((interpret (e2ibsRedHandler P ι Qs Y z idxStar) prog).run st) n := by
  induction h generalizing st with
  | pure a m => exact .pure (a, st) m
  | liftBind q cont m _ ih =>
    change IsCostBounded signingCost
      ((e2ibsRedHandler P ι Qs Y z idxStar q st) >>= fun res =>
        (interpret (e2ibsRedHandler P ι Qs Y z idxStar) (cont res.1)).run res.2)
      (m + ibsSignCost q)
    cases q with
    | corrupt u =>
      simp only [e2ibsRedHandler, ibsSignCost_corrupt, Nat.add_zero]
      split_ifs <;> simpa only [pure_bind] using ih _ _
    | sign msg u =>
      simp only [e2ibsRedHandler, ibsSignCost_sign]
      by_cases h1 : st.targetUser = some u
      · simp only [h1, ↓reduceIte, bind_assoc, pure_bind]
        refine .liftBind (Sum.inl msg) _ m fun sig => ?_
        simpa only [signingCost, Nat.add_zero] using
          (IsCostBounded.liftBind (Sum.inr (msg, sig.1)) _ m fun h => ih _ _)
      · simp only [h1, ↓reduceIte]
        cases st.uTable.lookup u with
        | some v =>
          simp only [bind_assoc, pure_bind]
          refine (IsCostBounded.liftBind (Sum.inr (msg, _)) _ m fun h => ih _ _).mono
            (by simp [signingCost])
        | none =>
          by_cases h2 : st.signUsers.length = idxStar.val
          · simp only [h2, ↓reduceIte, bind_assoc, pure_bind]
            refine .liftBind (Sum.inl msg) _ m fun sig => ?_
            simpa only [signingCost, Nat.add_zero] using
              (IsCostBounded.liftBind (Sum.inr (msg, sig.1)) _ m fun h => ih _ _)
          · simp only [h2, ↓reduceIte, bind_assoc, pure_bind]
            refine (IsCostBounded.liftBind (Sum.inr (msg, _)) _ m fun h => ih _ _).mono
              (by simp [signingCost])
    | hash1 q₁ =>
      simp only [e2ibsRedHandler, ibsSignCost_hash1, Nat.add_zero, pure_bind]
      exact ih _ _
    | hash2 q₂ =>
      simp only [e2ibsRedHandler, ibsSignCost_hash2, Nat.add_zero, bind_assoc, pure_bind]
      exact .liftBind (Sum.inr q₂) _ m fun h => ih _ _

private theorem isCostBounded_e2ibsRed_hash {p t k : ℕ} [NeZero t]
    {G ID Msg Ch α : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G] [DecidableEq ID]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (Y : G) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    {prog : OracleComp (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch) α} {n : ℕ}
    (h : IsCostBounded (fun q => ibsSignCost q + hash2Cost q) prog n)
    (st : E2IBSRedState p t k G ID Msg) :
    IsCostBounded hashCost
      ((interpret (e2ibsRedHandler P ι Qs Y z idxStar) prog).run st) n := by
  induction h generalizing st with
  | pure a m => exact .pure (a, st) m
  | liftBind q cont m _ ih =>
    change IsCostBounded hashCost
      ((e2ibsRedHandler P ι Qs Y z idxStar q st) >>= fun res =>
        (interpret (e2ibsRedHandler P ι Qs Y z idxStar) (cont res.1)).run res.2)
      (m + (ibsSignCost q + hash2Cost q))
    cases q with
    | corrupt u =>
      simp only [e2ibsRedHandler, ibsSignCost_corrupt, hash2Cost_corrupt, Nat.add_zero]
      split_ifs <;> simpa only [pure_bind] using ih _ _
    | sign msg u =>
      simp only [e2ibsRedHandler, ibsSignCost_sign, hash2Cost_sign, Nat.add_zero]
      by_cases h1 : st.targetUser = some u
      · simp only [h1, ↓reduceIte, bind_assoc, pure_bind]
        refine .liftBind (Sum.inl msg) _ (m + 1) fun sig => ?_
        simpa only [hashCost] using
          (IsCostBounded.liftBind (Sum.inr (msg, sig.1)) _ m fun h => ih _ _)
      · simp only [h1, ↓reduceIte]
        cases st.uTable.lookup u with
        | some v =>
          simp only [bind_assoc, pure_bind]
          simpa only [hashCost] using
            (IsCostBounded.liftBind (Sum.inr (msg, _)) _ m fun h => ih _ _)
        | none =>
          by_cases h2 : st.signUsers.length = idxStar.val
          · simp only [h2, ↓reduceIte, bind_assoc, pure_bind]
            refine .liftBind (Sum.inl msg) _ (m + 1) fun sig => ?_
            simpa only [hashCost] using
              (IsCostBounded.liftBind (Sum.inr (msg, sig.1)) _ m fun h => ih _ _)
          · simp only [h2, ↓reduceIte, bind_assoc, pure_bind]
            simpa only [hashCost] using
              (IsCostBounded.liftBind (Sum.inr (msg, _)) _ m fun h => ih _ _)
    | hash1 q₁ =>
      simp only [e2ibsRedHandler, ibsSignCost_hash1, hash2Cost_hash1, Nat.add_zero, pure_bind]
      exact ih _ _
    | hash2 q₂ =>
      simp only [e2ibsRedHandler, ibsSignCost_hash2, hash2Cost_hash2, Nat.zero_add, bind_assoc,
        pure_bind]
      exact .liftBind (Sum.inr q₂) _ m fun h => ih _ _

/-- **Query-budget preservation**: if `A` is `(Qc, Qs, Qh1, Qh2)`-bounded, then
`e2ibsToSchnorrForger` is `(Qs, Qs + Qh2)`-bounded as a `ROMSignature.Forger`. -/
theorem e2ibsToSchnorrForger_callBounded {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G] [DecidableEq ID]
    (P : G) (ι : Ch ↪ ZMod p)
    (A : IBSForger (Fin t → G) ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch)
    {Qc Qs Qh1 Qh2 : ℕ} (hA : A.CallBounded Qc Qs Qh1 Qh2) :
    (e2ibsToSchnorrForger P ι A Qc Qs Qh1 Qh2).CallBounded Qs (Qs + Qh2) := by
  intro Y ⟨z, idxStar, c, tape, h1Final⟩
  have ⟨_, hs, _, hh2⟩ := hA (fun i => z i • P) c
  constructor
  · exact (isCostBounded_e2ibsRed_signing P ι Qs Y z idxStar hs _).bind fun _ => .pure _ 0
  · exact (isCostBounded_e2ibsRed_hash P ι Qs Y z idxStar (hs.add hh2) _).bind fun _ => .pure _ 0

/-! ## Step 3: Target-Abort Handler, Online Equivalence & Presampling -/

/-- One-step handler consuming a presampled `StepSample p t k` triple `(uVal, h1Val, rVal)` for
non-target queries and aborting (`hitTarget := true`) without answering `uStar` if `A` corrupts
`targetUser`. -/
private noncomputable def targetAbortStepHandler {p t k : ℕ} [NeZero p]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p) (sample : StepSample p t k) :
    (q : IBSOracleQuery ID Msg (ID × G) (Msg × G)) →
      StateT (SlottedState p t k G ID Msg Ch) PMF
        (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
          (ID × G) (Fin k → Fin t) (Msg × G) Ch q)
  | .corrupt u => fun st =>
    if st.targetUser = some u then
      PMF.pure ((0, uStar • P), { st with
        corrupted := u :: st.corrupted
        hitTarget := true })
    else
      let (uScalar, uTable') := match st.uTable.lookup u with
        | some v => (v, st.uTable)
        | none => (sample.1, (u, sample.1) :: st.uTable)
      let comm := uScalar • P
      let (idx, c₁') := detLookupH1 (u, comm) sample.2.1 st.h1Cache
      let sk := e2ibsSecKeySum z idx + uScalar
      PMF.pure ((sk, comm), { st with
        uTable := uTable'
        h1Cache := c₁'
        corrupted := u :: st.corrupted })
  | .sign m u => fun st =>
    if st.targetUser = some u then
      let comm := uStar • P
      let (idx, c₁') := detLookupH1 (u, comm) sample.2.1 st.h1Cache
      let sk := e2ibsSecKeySum z idx + uStar
      do
        let r ← PMF.uniformOfFintype (ZMod p)
        let (h, c₂') ← ROMSignature.oracle Ch (m, r • P) st.h2Cache
        return (((r - ι h * sk, h), comm), { st with
          h1Cache := c₁'
          h2Cache := c₂'
          signed := (u, m) :: st.signed })
    else
      match st.uTable.lookup u with
      | some uScalar =>
        let comm := uScalar • P
        let (idx, c₁') := detLookupH1 (u, comm) sample.2.1 st.h1Cache
        let sk := e2ibsSecKeySum z idx + uScalar
        do
          let (h, c₂') ← ROMSignature.oracle Ch (m, sample.2.2 • P) st.h2Cache
          return (((sample.2.2 - ι h * sk, h), comm), { st with
            h1Cache := c₁'
            h2Cache := c₂'
            signed := (u, m) :: st.signed })
      | none =>
        let signUsers' := st.signUsers ++ [u]
        if st.signUsers.length = idxStar.val then
          let comm := uStar • P
          let (idx, c₁') := detLookupH1 (u, comm) sample.2.1 st.h1Cache
          let sk := e2ibsSecKeySum z idx + uStar
          do
            let r ← PMF.uniformOfFintype (ZMod p)
            let (h, c₂') ← ROMSignature.oracle Ch (m, r • P) st.h2Cache
            return (((r - ι h * sk, h), comm), { st with
              signUsers := signUsers'
              targetUser := some u
              h1Cache := c₁'
              h2Cache := c₂'
              signed := (u, m) :: st.signed })
        else
          let uTable' := (u, sample.1) :: st.uTable
          let comm := sample.1 • P
          let (idx, c₁') := detLookupH1 (u, comm) sample.2.1 st.h1Cache
          let sk := e2ibsSecKeySum z idx + sample.1
          do
            let (h, c₂') ← ROMSignature.oracle Ch (m, sample.2.2 • P) st.h2Cache
            return (((sample.2.2 - ι h * sk, h), comm), { st with
              uTable := uTable'
              signUsers := signUsers'
              h1Cache := c₁'
              h2Cache := c₂'
              signed := (u, m) :: st.signed })
  | .hash1 q₁ => fun st =>
    let (idx, c₁') := detLookupH1 q₁ sample.2.1 st.h1Cache
    PMF.pure (idx, { st with h1Cache := c₁' })
  | .hash2 q₂ => fun st =>
    (ROMSignature.oracle Ch q₂ st.h2Cache).map fun (d, c₂') =>
      (d, { st with h2Cache := c₂' })

/-- Online version of `targetAbortStepHandler` drawing a fresh uniform `StepSample` per query. -/
private noncomputable def targetAbortOnlineHandler {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p) :
    (q : IBSOracleQuery ID Msg (ID × G) (Msg × G)) →
      StateT (SlottedState p t k G ID Msg Ch) PMF
        (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
          (ID × G) (Fin k → Fin t) (Msg × G) Ch q) :=
  fun q st => (PMF.uniformOfFintype (StepSample p t k)).bind fun s =>
    targetAbortStepHandler P ι Qs z idxStar uStar s q st

private theorem uniformOfFintype_stepSample_bind {p t k : ℕ} [NeZero p] [NeZero t]
    {α : Type} (f : StepSample p t k → PMF α) :
    (PMF.uniformOfFintype (StepSample p t k)).bind f =
      (PMF.uniformOfFintype (ZMod p)).bind fun uVal =>
      (PMF.uniformOfFintype (Fin k → Fin t)).bind fun h1Val =>
      (PMF.uniformOfFintype (ZMod p)).bind fun rVal => f (uVal, h1Val, rVal) := by
  ext x
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_prod,
    Nat.cast_mul, Fintype.sum_prod_type]
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
  simp only [Finset.mul_sum, mul_assoc]

private theorem bind_uniform_detLookupH1 {t k : ℕ} [NeZero t] {G ID α : Type}
    [DecidableEq G] [DecidableEq ID]
    (q₁ : ID × G) (cache : List ((ID × G) × (Fin k → Fin t)))
    (f : (Fin k → Fin t) × List ((ID × G) × (Fin k → Fin t)) → PMF α) :
    (PMF.uniformOfFintype (Fin k → Fin t)).bind (fun h1Val => f (detLookupH1 q₁ h1Val cache)) =
      (oracle (Fin k → Fin t) q₁ cache).bind f := by
  cases hl : cache.lookup q₁ with
  | none =>
    have hrun : oracle (Fin k → Fin t) q₁ cache =
        (PMF.uniformOfFintype (Fin k → Fin t)).bind fun d => PMF.pure (d, (q₁, d) :: cache) :=
      run_oracle_of_lookup_eq_none hl
    simp only [detLookupH1_of_lookup_none hl, hrun, PMF.bind_bind, PMF.pure_bind]
  | some d =>
    have hrun : oracle (Fin k → Fin t) q₁ cache = PMF.pure (d, cache) :=
      run_oracle_of_lookup_eq_some hl
    simp only [detLookupH1_of_lookup_some hl, hrun, PMF.bind_const, PMF.pure_bind]

/-- On every query other than corrupting the already-assigned `targetUser`,
`targetAbortOnlineHandler` and `targetFullHandler` have identical single-step transitions. -/
private theorem targetAbortOnline_eq_targetFull {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p) (q : IBSOracleQuery ID Msg (ID × G) (Msg × G))
    (st : SlottedState p t k G ID Msg Ch)
    (hnot : ∀ u, q = .corrupt u → st.targetUser ≠ some u) :
    targetAbortOnlineHandler P ι Qs z idxStar uStar q st =
      targetFullHandler P ι Qs z idxStar uStar q st := by
  unfold targetAbortOnlineHandler
  rw [uniformOfFintype_stepSample_bind]
  cases q with
  | corrupt u =>
    have hne : st.targetUser ≠ some u := hnot u rfl
    simp only [targetAbortStepHandler, targetFullHandler_corrupt, hne, ↓reduceIte]
    cases hl : st.uTable.lookup u with
    | some v =>
      have hrun : oracle (ZMod p) u st.uTable = PMF.pure (v, st.uTable) :=
        run_oracle_of_lookup_eq_some hl
      simp only [hrun, PMF.bind_const, PMF.pure_bind]
      exact bind_uniform_detLookupH1 (u, v • P) st.h1Cache fun c1 =>
        PMF.pure ((e2ibsSecKeySum z c1.1 + v, v • P),
          { st with h1Cache := c1.2, corrupted := u :: st.corrupted })
    | none =>
      have hrun : oracle (ZMod p) u st.uTable =
          (PMF.uniformOfFintype (ZMod p)).bind fun v => PMF.pure (v, (u, v) :: st.uTable) :=
        run_oracle_of_lookup_eq_none hl
      simp only [hrun, PMF.bind_const, PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun uVal => ?_)
      exact bind_uniform_detLookupH1 (u, uVal • P) st.h1Cache fun c1 =>
        PMF.pure ((e2ibsSecKeySum z c1.1 + uVal, uVal • P),
          { st with
            uTable := (u, uVal) :: st.uTable
            h1Cache := c1.2
            corrupted := u :: st.corrupted })
  | sign m u =>
    simp only [targetAbortStepHandler, targetFullHandler_sign, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure]
    by_cases htu : st.targetUser = some u
    · simp only [htu, ↓reduceIte, PMF.bind_const]
      exact bind_uniform_detLookupH1 (u, uStar • P) st.h1Cache fun c1 =>
        (PMF.uniformOfFintype (ZMod p)).bind fun r =>
        (oracle Ch (m, r • P) st.h2Cache).bind fun c2 =>
        PMF.pure (((r - ι c2.1 * (e2ibsSecKeySum z c1.1 + uStar), c2.1), uStar • P),
          { st with
            targetUser := some u
            h1Cache := c1.2
            h2Cache := c2.2
            signed := (u, m) :: st.signed })
    · simp only [htu, ↓reduceIte]
      cases hl : st.uTable.lookup u with
      | some v =>
        simp only [PMF.bind_const]
        exact bind_uniform_detLookupH1 (u, v • P) st.h1Cache fun c1 =>
          (PMF.uniformOfFintype (ZMod p)).bind fun r =>
          (oracle Ch (m, r • P) st.h2Cache).bind fun c2 =>
          PMF.pure (((r - ι c2.1 * (e2ibsSecKeySum z c1.1 + v), c2.1), v • P),
            { st with h1Cache := c1.2, h2Cache := c2.2, signed := (u, m) :: st.signed })
      | none =>
        by_cases hlen : st.signUsers.length = idxStar.val
        · simp only [hlen, ↓reduceIte, PMF.bind_const]
          exact bind_uniform_detLookupH1 (u, uStar • P) st.h1Cache fun c1 =>
            (PMF.uniformOfFintype (ZMod p)).bind fun r =>
            (oracle Ch (m, r • P) st.h2Cache).bind fun c2 =>
            PMF.pure (((r - ι c2.1 * (e2ibsSecKeySum z c1.1 + uStar), c2.1), uStar • P),
              { st with
                signUsers := st.signUsers ++ [u]
                targetUser := some u
                h1Cache := c1.2
                h2Cache := c2.2
                signed := (u, m) :: st.signed })
        · simp only [hlen, ↓reduceIte]
          refine congrArg (PMF.bind _) (funext fun uVal => ?_)
          exact bind_uniform_detLookupH1 (u, uVal • P) st.h1Cache fun c1 =>
            (PMF.uniformOfFintype (ZMod p)).bind fun r =>
            (oracle Ch (m, r • P) st.h2Cache).bind fun c2 =>
            PMF.pure (((r - ι c2.1 * (e2ibsSecKeySum z c1.1 + uVal), c2.1), uVal • P),
              { st with
                uTable := (u, uVal) :: st.uTable
                signUsers := st.signUsers ++ [u]
                h1Cache := c1.2
                h2Cache := c2.2
                signed := (u, m) :: st.signed })
  | hash1 q₁ =>
    simp only [targetAbortStepHandler, targetFullHandler_hash1, PMF.bind_const]
    rw [← PMF.bind_pure_comp]
    exact bind_uniform_detLookupH1 q₁ st.h1Cache fun c1 =>
      PMF.pure (c1.1, { st with h1Cache := c1.2 })
  | hash2 q₂ =>
    simp only [targetAbortStepHandler, targetFullHandler_hash2, PMF.bind_const]

/-- Once `targetUser = some uT` and `uT ∈ st.corrupted`, `targetFullHandler` has probability `0`
of winning `finishTarget ... false`. -/
private theorem targetFull_zero_of_target_corrupted {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p) (uT : ID)
    {prog : OracleComp (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch) (ID × Msg × (ZMod p × Ch))}
    {n : ℕ} (hbound : IsCostBounded ibsSignCost prog n)
    (st : SlottedState p t k G ID Msg Ch) (hinv : SlottedInv Qs idxStar st)
    (hlen : st.signUsers.length + n ≤ Qs) (htgt : st.targetUser = some uT)
    (hmem : uT ∈ st.corrupted) :
    (((interpret (targetFullHandler P ι Qs z idxStar uStar) prog).run st).bind
      (finishTarget P ι Qs z idxStar uStar false)) true = 0 := by
  induction hbound generalizing st with
  | pure res m =>
    rcases res with ⟨uStarId, mStar, sigStar⟩
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      finishTarget_eq_bind, Bool.not_false, Bool.true_or, Bool.and_true]
    have ⟨huT_mem, huT_idx, huT_lt⟩ := hinv.2.2.2.2.2.1 uT htgt
    have hfalse : ∀ b1 b2 : Bool,
        (b1 && !st.corrupted.contains uStarId && b2 &&
          decide (userSlot st.signUsers Qs uStarId = idxStar)) = false := by
      intro b1 b2
      by_cases hslot : userSlot st.signUsers Qs uStarId = idxStar
      · have hu_eq : uStarId = uT := by
          rw [userSlot_eq_dite] at hslot
          split_ifs at hslot with h
          · have hidx_eq : st.signUsers.idxOf uStarId = st.signUsers.idxOf uT := by
              rw [huT_idx]; exact congrArg Fin.val hslot
            have h1 : st.signUsers[st.signUsers.idxOf uStarId]'(List.idxOf_lt_length_iff.mpr h.1) =
                uStarId := List.getElem_idxOf _
            have h2 : st.signUsers[st.signUsers.idxOf uT]'(List.idxOf_lt_length_iff.mpr huT_mem) =
                uT := List.getElem_idxOf _
            rw [← h1, ← h2]
            congr 1
          · have hQ : Qs = idxStar.val := congrArg Fin.val hslot
            omega
        subst hu_eq
        have hc : st.corrupted.contains uStarId = true := by
          simpa [List.contains_eq_mem] using hmem
        simp only [hc, Bool.not_true, Bool.and_false, Bool.false_and]
      · simp [hslot]
    simp only [hfalse, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
  | liftBind q cont m _ ih =>
    change ((((targetFullHandler P ι Qs z idxStar uStar q st).bind fun r =>
      (interpret (targetFullHandler P ι Qs z idxStar uStar) (cont r.1)).run r.2)).bind
      (finishTarget P ι Qs z idxStar uStar false)) true = 0
    rw [PMF.bind_bind, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun r => ?_
    by_cases hr : r ∈ (targetFullHandler P ι Qs z idxStar uStar q st).support
    · have ⟨hi', hl'⟩ := slottedInv_step_targetFull P ι Qs z idxStar uStar q st hinv hr
      have hlt_idx : idxStar.val < st.signUsers.length := (hinv.2.2.2.2.2.1 uT htgt).2.2
      have hstep_pres : r.2.targetUser = some uT ∧ uT ∈ r.2.corrupted := by
        cases q with
        | corrupt u =>
          rw [targetFullHandler_corrupt] at hr
          by_cases h1 : st.targetUser = some u
          · simp only [h1, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
            obtain ⟨_, -, rfl⟩ := hr
            exact ⟨by simpa [h1] using htgt, List.mem_cons_of_mem _ hmem⟩
          · simp only [h1, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
            obtain ⟨_, -, _, -, rfl⟩ := hr
            exact ⟨htgt, List.mem_cons_of_mem _ hmem⟩
        | sign msg u =>
          rw [targetFullHandler_sign] at hr
          by_cases h1 : st.targetUser = some u
          · simp only [h1, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
            obtain ⟨_, -, _, -, _, -, rfl⟩ := hr
            exact ⟨by simpa [h1] using htgt, hmem⟩
          · simp only [h1, ↓reduceIte] at hr
            cases hl : st.uTable.lookup u with
            | some v =>
              simp only [hl, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
              obtain ⟨_, -, _, -, _, -, rfl⟩ := hr
              exact ⟨htgt, hmem⟩
            | none =>
              have hne : st.signUsers.length ≠ idxStar.val := by omega
              simp only [hl, hne, ↓reduceIte, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff] at hr
              obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hr
              exact ⟨htgt, hmem⟩
        | hash1 q₁ =>
          simp only [targetFullHandler_hash1, PMF.mem_support_map_iff] at hr
          obtain ⟨_, -, rfl⟩ := hr
          exact ⟨htgt, hmem⟩
        | hash2 q₂ =>
          simp only [targetFullHandler_hash2, PMF.mem_support_map_iff] at hr
          obtain ⟨_, -, rfl⟩ := hr
          exact ⟨htgt, hmem⟩
      rw [ih r.1 r.2 hi' (by omega) hstep_pres.1 hstep_pres.2, mul_zero]
    · rw [PMF.mem_support_iff, not_not] at hr
      rw [hr, zero_mul]

/-- Replacing `targetFullHandler` (no abort) with `targetAbortOnlineHandler` (aborting on target
corruption) never decreases the winning probability when starting from `hitTarget = false`. -/
private theorem targetFull_le_targetAbortOnline {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p)
    {prog : OracleComp (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch) (ID × Msg × (ZMod p × Ch))}
    {n : ℕ} (hbound : IsCostBounded ibsSignCost prog n)
    (st : SlottedState p t k G ID Msg Ch) (hinv : SlottedInv Qs idxStar st)
    (hlen : st.signUsers.length + n ≤ Qs) (hhit : st.hitTarget = false) :
    (((interpret (targetFullHandler P ι Qs z idxStar uStar) prog).run st).bind
      (finishTarget P ι Qs z idxStar uStar false)) true ≤
    (((interpret (targetAbortOnlineHandler P ι Qs z idxStar uStar) prog).run st).bind
      (finishTarget P ι Qs z idxStar uStar true)) true := by
  induction hbound generalizing st with
  | pure res m =>
    rcases res with ⟨uStarId, mStar, sigStar⟩
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      finishTarget_eq_bind, hhit, Bool.not_false, Bool.or_true]
    exact le_rfl
  | liftBind q cont m hcont ih =>
    change ((((targetFullHandler P ι Qs z idxStar uStar q st).bind fun r =>
      (interpret (targetFullHandler P ι Qs z idxStar uStar) (cont r.1)).run r.2)).bind
      (finishTarget P ι Qs z idxStar uStar false)) true ≤
      ((((targetAbortOnlineHandler P ι Qs z idxStar uStar q st).bind fun r =>
        (interpret (targetAbortOnlineHandler P ι Qs z idxStar uStar) (cont r.1)).run r.2)).bind
        (finishTarget P ι Qs z idxStar uStar true)) true
    rw [PMF.bind_bind, PMF.bind_bind]
    by_cases hbad : ∃ u, q = .corrupt u ∧ st.targetUser = some u
    · obtain ⟨u, rfl, htu⟩ := hbad
      have hzero : ((targetFullHandler P ι Qs z idxStar uStar (.corrupt u) st).bind fun r =>
          ((interpret (targetFullHandler P ι Qs z idxStar uStar) (cont r.1)).run r.2).bind
            (finishTarget P ι Qs z idxStar uStar false)) true = 0 := by
        rw [PMF.bind_apply]
        refine tsum_eq_zero_iff.mpr fun r => ?_
        by_cases hr : r ∈ (targetFullHandler P ι Qs z idxStar uStar (.corrupt u) st).support
        · have ⟨hi', hl'⟩ :=
            slottedInv_step_targetFull P ι Qs z idxStar uStar (.corrupt u) st hinv hr
          have hr' := hr
          simp only [targetFullHandler_corrupt, htu, ↓reduceIte, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hr'
          obtain ⟨_, -, rfl⟩ := hr'
          rw [targetFull_zero_of_target_corrupted P ι Qs z idxStar uStar u (hcont _) _ hi'
            (by omega) rfl List.mem_cons_self, mul_zero]
        · rw [PMF.mem_support_iff, not_not] at hr
          rw [hr, zero_mul]
      rw [hzero]
      exact zero_le
    · have hnot : ∀ u, q = .corrupt u → st.targetUser ≠ some u := fun u hq htu =>
        hbad ⟨u, hq, htu⟩
      rw [targetAbortOnline_eq_targetFull P ι Qs z idxStar uStar q st hnot]
      refine Probability.PMF.bind_apply_mono_on_support _ _ fun r hr => ?_
      have ⟨hi', hl'⟩ := slottedInv_step_targetFull P ι Qs z idxStar uStar q st hinv hr
      have hhit' : r.2.hitTarget = false := by
        cases q with
        | corrupt u =>
          have hne := hnot u rfl
          simp only [targetFullHandler_corrupt, hne, ↓reduceIte, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hr
          obtain ⟨_, -, _, -, rfl⟩ := hr
          exact hhit
        | sign msg u =>
          rw [targetFullHandler_sign] at hr
          by_cases h1 : st.targetUser = some u
          · simp only [h1, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
            obtain ⟨_, -, _, -, _, -, rfl⟩ := hr
            exact hhit
          · simp only [h1, ↓reduceIte] at hr
            cases hl : st.uTable.lookup u with
            | some v =>
              simp only [hl, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
              obtain ⟨_, -, _, -, _, -, rfl⟩ := hr
              exact hhit
            | none =>
              simp only [hl] at hr
              by_cases h2 : st.signUsers.length = idxStar.val
              · simp only [h2, ↓reduceIte, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff] at hr
                obtain ⟨_, -, _, -, _, -, rfl⟩ := hr
                exact hhit
              · simp only [h2, ↓reduceIte, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff] at hr
                obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hr
                exact hhit
        | hash1 q₁ =>
          simp only [targetFullHandler_hash1, PMF.mem_support_map_iff] at hr
          obtain ⟨_, -, rfl⟩ := hr
          exact hhit
        | hash2 q₂ =>
          simp only [targetFullHandler_hash2, PMF.mem_support_map_iff] at hr
          obtain ⟨_, -, rfl⟩ := hr
          exact hhit
      exact ih r.1 r.2 hi' (by omega) hhit'

/-! ## Step 4: Exact Coupling of Presampled Target-Abort Game to `e2ibsToSchnorrForger` -/

/-- Minimal invariant linking the presampled `SlottedState` and the Schnorr signing log. -/
private def RedStepInv {p t k : ℕ} {G ID Msg Ch : Type} [DecidableEq ID]
    (Qs : ℕ) (idxStar : Fin (Qs + 1)) (st : SlottedState p t k G ID Msg Ch)
    (schSigned : List Msg) : Prop :=
  (∀ v ∈ st.signUsers, v ∈ st.uTable.map Prod.fst ∨ st.targetUser = some v) ∧
  (∀ uT, st.targetUser = some uT →
    uT ∈ st.signUsers ∧ st.signUsers.idxOf uT = idxStar.val ∧ idxStar.val < st.signUsers.length) ∧
  (∀ m ∈ schSigned, ∃ uT, st.targetUser = some uT ∧ (uT, m) ∈ st.signed)

private theorem redStepInv_init {p t k : ℕ} {G ID Msg Ch : Type} [DecidableEq ID]
    (Qs : ℕ) (idxStar : Fin (Qs + 1)) :
    RedStepInv (p := p) (t := t) (k := k) (G := G) (ID := ID) (Msg := Msg) (Ch := Ch)
      Qs idxStar ⟨[], [], none, [], [], [], [], false⟩ [] := by
  refine ⟨by simp, by simp, by simp⟩

/-- Pack a `SlottedState` and remaining tape into the corresponding `E2IBSRedState`. -/
private def toRedState {p t k : ℕ} {G ID Msg Ch : Type}
    (st : SlottedState p t k G ID Msg Ch) (tape : List (StepSample p t k)) :
    E2IBSRedState p t k G ID Msg :=
  ⟨st.uTable, st.signUsers, st.targetUser, st.h1Cache, st.corrupted, st.signed, st.hitTarget, tape⟩

/-- Pointwise coupling between the presampled target-abort game at `uStar = -a` and the Schnorr
EUF-CMA game running `e2ibsToSchnorrForger` at secret key `a` (public key `a • P`). -/
private theorem presampled_le_schnorr {p t k : ℕ} [Fact p.Prime] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (a : ZMod p) (h1Final : Fin k → Fin t)
    {prog : OracleComp (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch) (ID × Msg × (ZMod p × Ch))}
    {n : ℕ} (hbound : IsCostBounded ibsSignCost prog n)
    (st : SlottedState p t k G ID Msg Ch) (tape : List (StepSample p t k))
    (schSigned : List Msg) (hinv : RedStepInv Qs idxStar st schSigned)
    (hlen : st.signUsers.length + n ≤ Qs) :
    (((interpret (withSampleList defaultStepSample
        (targetAbortStepHandler P ι Qs z idxStar (-a))) prog).run (st, tape)).bind
      fun ⟨⟨uStarId, mStar, sigStar⟩, st', _⟩ =>
        let commStar := (-a) • P
        let (idxH1, _) := detLookupH1 (uStarId, commStar) h1Final st'.h1Cache
        let R' := sigStar.1 • P +
          ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 commStar
        (oracle Ch (mStar, R') st'.h2Cache).bind fun (h', _) =>
        PMF.pure (decide (sigStar.2 = h') &&
          !st'.corrupted.contains uStarId && !st'.signed.contains (uStarId, mStar) &&
          decide (userSlot st'.signUsers Qs uStarId = idxStar) && !st'.hitTarget)) true ≤
    (((interpret (ROMSignature.handler (schnorrROMScheme ι P) (a, a • P))
        ((interpret (e2ibsRedHandler P ι Qs (a • P) z idxStar) prog).run
          (toRedState st tape))).run (st.h2Cache, schSigned)).bind
      fun ⟨⟨⟨uStarId, mStar, sigStar⟩, rst'⟩, h2', schSigned'⟩ =>
        let commStar := -(a • P)
        let (idxH1, _) := detLookupH1 (uStarId, commStar) h1Final rst'.h1Cache
        let aStar := e2ibsSecKeySum z idxH1
        let R' := sigStar.1 • P +
          ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 commStar
        ((interpret (oracle Ch)
          ((schnorrROMScheme ι P).verify (a • P) mStar (R', sigStar.1 + ι sigStar.2 * aStar))).run
          h2').bind fun (ver, _) =>
        PMF.pure (ver && !schSigned'.contains mStar)) true := by
  induction hbound generalizing st tape schSigned with
  | pure res m =>
    rcases res with ⟨uStarId, mStar, sigStar⟩
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      schnorrROMScheme, fiatShamir, interpret_map, interpret_query, StateT.run_map,
      PMF.monad_map_eq_map, PMF.bind_map, Function.Embedding.refl_apply, toRedState, neg_smul]
    dsimp only [StateT.run]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun vh _ => ?_
    obtain ⟨_, htgt, hschLog⟩ := hinv
    set idxH1 := (detLookupH1 (uStarId, -(a • P)) h1Final st.h1Cache).1
    set aStar := e2ibsSecKeySum z idxH1
    set mpk : Fin t → G := fun i => z i • P
    set R' := sigStar.1 • P + ι sigStar.2 • e2ibsEffectivePK mpk idxH1 (-(a • P))
    by_cases hwin : (decide (sigStar.2 = vh.1) &&
        !st.corrupted.contains uStarId && !st.signed.contains (uStarId, mStar) &&
        decide (userSlot st.signUsers Qs uStarId = idxStar) && !st.hitTarget) = true
    · have hwin' := hwin
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hwin'
      obtain ⟨⟨⟨⟨hch, _⟩, hnot_s⟩, hslot⟩, _⟩ := hwin'
      have hsch : (sigStar.1 + ι sigStar.2 * aStar) • P = R' + ι vh.1 • (a • P) := by
        have hpk : e2ibsEffectivePK mpk idxH1 (-(a • P)) = (aStar + -a) • P := by
          rw [← neg_smul]
          exact (e2ibs_key_relation P z idxH1 (-a)).symm
        dsimp only [R']
        rw [← hch, hpk, smul_smul, smul_smul, ← add_smul, ← add_smul]
        congr 1
        ring
      have hver : (schnorr ι P).verify (a • P) R' vh.1
          (sigStar.1 + ι sigStar.2 * aStar) = true := by
        simp only [schnorr, linear, LinearMap.toSpanSingleton_apply, id, decide_eq_true_eq]
        exact hsch
      have hnot_sch : schSigned.contains mStar = false := by
        rw [List.contains_eq_mem, decide_eq_false_iff_not]
        intro hmem_sch
        obtain ⟨uT, htu, hsigned_uT⟩ := hschLog mStar hmem_sch
        have ⟨huT_mem, huT_idx, huT_lt⟩ := htgt uT htu
        have hu_eq : uStarId = uT := by
          rw [userSlot_eq_dite] at hslot
          split_ifs at hslot with h
          · have hidx_eq : st.signUsers.idxOf uStarId = st.signUsers.idxOf uT := by
              rw [huT_idx]; exact congrArg Fin.val hslot
            have h1 : st.signUsers[st.signUsers.idxOf uStarId]'(List.idxOf_lt_length_iff.mpr h.1) =
                uStarId := List.getElem_idxOf _
            have h2 : st.signUsers[st.signUsers.idxOf uT]'(List.idxOf_lt_length_iff.mpr huT_mem) =
                uT := List.getElem_idxOf _
            rw [← h1, ← h2]
            congr 1
          · have hQ : Qs = idxStar.val := congrArg Fin.val hslot
            omega
        subst hu_eq
        have : st.signed.contains (uStarId, mStar) = true := by
          simpa [List.contains_eq_mem] using hsigned_uT
        exact Bool.false_ne_true (hnot_s.symm.trans this)
      rw [hwin, hnot_sch]
      simp only [Function.comp_apply, hver, Bool.not_false, Bool.and_true, le_rfl]
    · have hfalse : (decide (sigStar.2 = vh.1) &&
          !st.corrupted.contains uStarId && !st.signed.contains (uStarId, mStar) &&
          decide (userSlot st.signUsers Qs uStarId = idxStar) && !st.hitTarget) = false :=
        Bool.eq_false_iff.mpr hwin
      rw [hfalse, PMF.pure_apply]
      simp
  | liftBind q cont m _ ih =>
    obtain ⟨hsign, htgt, hschLog⟩ := hinv
    simp only [interpret_bind, interpret_query, StateT.run_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind]
    change (((withSampleList defaultStepSample
        (targetAbortStepHandler P ι Qs z idxStar (-a)) q (st, tape)).bind fun r =>
      ((interpret (withSampleList defaultStepSample
        (targetAbortStepHandler P ι Qs z idxStar (-a))) (cont r.1)).run r.2).bind _) true) ≤
      ((((interpret (ROMSignature.handler (schnorrROMScheme ι P) (a, a • P))
        (e2ibsRedHandler P ι Qs (a • P) z idxStar q (toRedState st tape))).run
        (st.h2Cache, schSigned)).bind fun r =>
      ((interpret (ROMSignature.handler (schnorrROMScheme ι P) (a, a • P))
        ((interpret (e2ibsRedHandler P ι Qs (a • P) z idxStar) (cont r.1.1)).run r.1.2)).run
        r.2).bind _) true)
    set s0 := tape.headD defaultStepSample
    cases q with
    | corrupt u =>
      simp only [withSampleList, targetAbortStepHandler, e2ibsRedHandler, toRedState,
        PMF.monad_map_eq_map]
      by_cases htu : st.targetUser = some u
      · simp only [htu, ↓reduceIte, interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
          PMF.pure_map, PMF.pure_bind]
        simpa only [toRedState, neg_smul] using
          ih _ { st with targetUser := some u, corrupted := u :: st.corrupted, hitTarget := true }
            tape.tail schSigned
            ⟨by simpa [htu] using hsign, by simpa [htu] using htgt, by simpa [htu] using hschLog⟩
            (by simp at hlen ⊢; omega)
      · simp only [htu, ↓reduceIte, interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
          PMF.pure_map, PMF.pure_bind]
        cases hl : st.uTable.lookup u with
        | some v =>
          exact ih _ { st with
              h1Cache := (detLookupH1 (u, v • P) s0.2.1 st.h1Cache).2
              corrupted := u :: st.corrupted }
            tape.tail schSigned ⟨hsign, htgt, hschLog⟩ (by simp at hlen ⊢; omega)
        | none =>
          have hsign' : ∀ v ∈ st.signUsers,
              v ∈ ((u, s0.1) :: st.uTable).map Prod.fst ∨ st.targetUser = some v :=
            fun v hv => (hsign v hv).imp (List.mem_cons_of_mem _) id
          exact ih _ { st with
              uTable := (u, s0.1) :: st.uTable
              h1Cache := (detLookupH1 (u, s0.1 • P) s0.2.1 st.h1Cache).2
              corrupted := u :: st.corrupted }
            tape.tail schSigned ⟨hsign', htgt, hschLog⟩ (by simp at hlen ⊢; omega)
    | sign msg u =>
      simp only [withSampleList, targetAbortStepHandler, e2ibsRedHandler, toRedState,
        PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      by_cases htu : st.targetUser = some u
      · simp only [htu, ↓reduceIte, interpret_bind, interpret_query, interpret_pure,
          StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, neg_smul]
        conv_rhs =>
          arg 1; arg 1
          simp only [ROMSignature.handler, schnorrROMScheme, fiatShamir, schnorr, linear,
            LinearMap.toSpanSingleton_apply, interpret_map, interpret_query, StateT.run_map,
            PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
            Function.Embedding.refl_apply, Function.comp_apply]
        simp only [StateT.run, ROMSignature.handler, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_bind, PMF.pure_bind]
        refine Probability.PMF.bind_apply_mono_on_support _ _ fun r _ => ?_
        simp only [Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
        refine Probability.PMF.bind_apply_mono_on_support _ _ fun hc hhc => ?_
        have hlook : hc.2.lookup (msg, r • P) = some hc.1 := lookup_of_mem_support_oracle hhc
        have hrun : oracle Ch (msg, r • P) hc.2 = PMF.pure (hc.1, hc.2) :=
          run_oracle_of_lookup_eq_some hlook
        rw [hrun, PMF.pure_bind]
        have hscalar : r + ι hc.1 * a - ι hc.1 *
            e2ibsSecKeySum z
              (detLookupH1 (u, -(a • P)) (tape.headD defaultStepSample).2.1 st.h1Cache).1 =
            r - ι hc.1 * (e2ibsSecKeySum z
              (detLookupH1 (u, -(a • P)) (tape.headD defaultStepSample).2.1 st.h1Cache).1 +
              -a) := by
          ring
        have hschLog' : ∀ m' ∈ msg :: schSigned,
            ∃ uT, some u = some uT ∧ (uT, m') ∈ (u, msg) :: st.signed := by
          intro m' hm'
          rcases List.mem_cons.mp hm' with rfl | hm''
          · exact ⟨u, rfl, List.mem_cons_self⟩
          · obtain ⟨uT, htu', hs'⟩ := hschLog m' hm''
            exact ⟨uT, htu.symm.trans htu', List.mem_cons_of_mem _ hs'⟩
        simpa only [toRedState, StateT.run, smul_eq_mul, hscalar, neg_smul] using
          ih _ { st with
              targetUser := some u
              h1Cache := (detLookupH1 (u, -(a • P)) (tape.headD defaultStepSample).2.1 st.h1Cache).2
              h2Cache := hc.2
              signed := (u, msg) :: st.signed }
            tape.tail (msg :: schSigned)
            ⟨by simpa [htu] using hsign, by simpa [htu] using htgt, hschLog'⟩
            (by simp at hlen ⊢; omega)
      · simp only [htu, ↓reduceIte]
        cases hl : st.uTable.lookup u with
        | some v =>
          simp only [interpret_bind, interpret_query, interpret_pure, StateT.run_bind,
            StateT.run_pure, ROMSignature.handler, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
          dsimp only [StateT.run]
          simp only [PMF.bind_bind, PMF.pure_bind]
          refine Probability.PMF.bind_apply_mono_on_support _ _ fun hc _ => ?_
          have hschLog' : ∀ m' ∈ schSigned,
              ∃ uT, st.targetUser = some uT ∧ (uT, m') ∈ (u, msg) :: st.signed := fun m' hm' =>
            let ⟨uT, h1, h2⟩ := hschLog m' hm'; ⟨uT, h1, List.mem_cons_of_mem _ h2⟩
          exact ih _ { st with
              h1Cache := (detLookupH1 (u, v • P) s0.2.1 st.h1Cache).2
              h2Cache := hc.2
              signed := (u, msg) :: st.signed }
            tape.tail schSigned ⟨hsign, htgt, hschLog'⟩ (by simp at hlen ⊢; omega)
        | none =>
          by_cases hlenEq : st.signUsers.length = idxStar.val
          · have htgt_none : st.targetUser = none := by
              cases h : st.targetUser with
              | none => rfl
              | some uT =>
                have := (htgt uT h).2.2
                omega
            have hnot_uTable : u ∉ st.uTable.map Prod.fst := by
              intro hm
              have : (st.uTable.lookup u).isSome := by
                generalize st.uTable = tab at hm
                induction tab with
                | nil => simp at hm
                | cons hd tl iht =>
                  rcases hd with ⟨k, v⟩
                  by_cases h : u = k
                  · subst h; simp
                  · simp only [List.map_cons, List.mem_cons] at hm
                    simp [List.lookup, beq_false_of_ne h, iht (hm.resolve_left h)]
              simp [hl] at this
            have hnot_sign : u ∉ st.signUsers := fun hm =>
              (hsign u hm).elim hnot_uTable (by rw [htgt_none]; simp)
            simp only [hlenEq, ↓reduceIte, interpret_bind, interpret_query, interpret_pure,
              StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
              PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, neg_smul]
            conv_rhs =>
              arg 1; arg 1
              simp only [ROMSignature.handler, schnorrROMScheme, fiatShamir, schnorr, linear,
                LinearMap.toSpanSingleton_apply, interpret_map, interpret_query, StateT.run_map,
                PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
                Function.Embedding.refl_apply, Function.comp_apply]
            simp only [StateT.run, ROMSignature.handler, PMF.monad_bind_eq_bind,
              PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
            refine Probability.PMF.bind_apply_mono_on_support _ _ fun r _ => ?_
            simp only [Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
            refine Probability.PMF.bind_apply_mono_on_support _ _ fun hc hhc => ?_
            have hlook : hc.2.lookup (msg, r • P) = some hc.1 := lookup_of_mem_support_oracle hhc
            have hrun : oracle Ch (msg, r • P) hc.2 = PMF.pure (hc.1, hc.2) :=
              run_oracle_of_lookup_eq_some hlook
            rw [hrun, PMF.pure_bind]
            have hscalar : r + ι hc.1 * a - ι hc.1 *
                e2ibsSecKeySum z
                  (detLookupH1 (u, -(a • P)) (tape.headD defaultStepSample).2.1 st.h1Cache).1 =
                r - ι hc.1 * (e2ibsSecKeySum z
                  (detLookupH1 (u, -(a • P)) (tape.headD defaultStepSample).2.1 st.h1Cache).1 +
                  -a) := by
              ring
            have hsign' : ∀ v ∈ st.signUsers ++ [u],
                v ∈ st.uTable.map Prod.fst ∨ some u = some v := by
              intro v hv
              rcases List.mem_append.mp hv with hv' | hv'
              · exact Or.inl ((hsign v hv').resolve_right (by rw [htgt_none]; simp))
              · exact Or.inr (congrArg some (List.mem_singleton.mp hv').symm)
            have htgt' : ∀ uT, some u = some uT →
                uT ∈ st.signUsers ++ [u] ∧ (st.signUsers ++ [u]).idxOf uT = idxStar.val ∧
                idxStar.val < (st.signUsers ++ [u]).length := by
              intro uT hEq
              cases hEq
              refine ⟨by simp, ?_, by simp [hlenEq]⟩
              rw [List.idxOf_append_of_notMem hnot_sign, List.idxOf_cons_self, Nat.add_zero, hlenEq]
            have hschLog' : ∀ m' ∈ msg :: schSigned,
                ∃ uT, some u = some uT ∧ (uT, m') ∈ (u, msg) :: st.signed := by
              intro m' hm'
              rcases List.mem_cons.mp hm' with rfl | hm''
              · exact ⟨u, rfl, List.mem_cons_self⟩
              · obtain ⟨uT, htu', _⟩ := hschLog m' hm''
                rw [htgt_none] at htu'
                cases htu'
            simpa only [toRedState, StateT.run, smul_eq_mul, hscalar, neg_smul] using
              ih _ { st with
                  signUsers := st.signUsers ++ [u]
                  targetUser := some u
                  h1Cache :=
                    (detLookupH1 (u, -(a • P)) (tape.headD defaultStepSample).2.1 st.h1Cache).2
                  h2Cache := hc.2
                  signed := (u, msg) :: st.signed }
                tape.tail (msg :: schSigned) ⟨hsign', htgt', hschLog'⟩
                (by simp at hlen ⊢; omega)
          · simp only [hlenEq, ↓reduceIte, interpret_bind, interpret_query, interpret_pure,
              StateT.run_bind, StateT.run_pure, ROMSignature.handler, PMF.monad_bind_eq_bind,
              PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
            dsimp only [StateT.run]
            simp only [PMF.bind_bind, PMF.pure_bind]
            refine Probability.PMF.bind_apply_mono_on_support _ _ fun hc _ => ?_
            have hsign' : ∀ v ∈ st.signUsers ++ [u],
                v ∈ ((u, s0.1) :: st.uTable).map Prod.fst ∨ st.targetUser = some v := by
              intro v hv
              rcases List.mem_append.mp hv with hv' | hv'
              · exact (hsign v hv').imp (List.mem_cons_of_mem _) id
              · rw [List.mem_singleton.mp hv']; exact Or.inl List.mem_cons_self
            have htgt' : ∀ uT, st.targetUser = some uT →
                uT ∈ st.signUsers ++ [u] ∧ (st.signUsers ++ [u]).idxOf uT = idxStar.val ∧
                idxStar.val < (st.signUsers ++ [u]).length := by
              intro uT htu'
              have ⟨hm', hi', hl'⟩ := htgt uT htu'
              exact ⟨List.mem_append_left _ hm',
                by rw [List.idxOf_append_of_mem hm', hi'], by simp; omega⟩
            have hschLog' : ∀ m' ∈ schSigned,
                ∃ uT, st.targetUser = some uT ∧ (uT, m') ∈ (u, msg) :: st.signed := fun m' hm' =>
              let ⟨uT, h1, h2⟩ := hschLog m' hm'; ⟨uT, h1, List.mem_cons_of_mem _ h2⟩
            exact ih _ { st with
                uTable := (u, s0.1) :: st.uTable
                signUsers := st.signUsers ++ [u]
                h1Cache := (detLookupH1 (u, s0.1 • P) s0.2.1 st.h1Cache).2
                h2Cache := hc.2
                signed := (u, msg) :: st.signed }
              tape.tail schSigned ⟨hsign', htgt', hschLog'⟩
              (by simp at hlen ⊢; omega)
    | hash1 q₁ =>
      simp only [withSampleList, targetAbortStepHandler, e2ibsRedHandler, toRedState,
        interpret_pure, StateT.run_pure, PMF.monad_map_eq_map, PMF.monad_pure_eq_pure,
        PMF.pure_map, PMF.pure_bind]
      exact ih _ { st with h1Cache := (detLookupH1 q₁ s0.2.1 st.h1Cache).2 }
        tape.tail schSigned ⟨hsign, htgt, hschLog⟩ (by simp at hlen ⊢; omega)
    | hash2 q₂ =>
      simp only [withSampleList, targetAbortStepHandler, e2ibsRedHandler, toRedState,
        interpret_bind, interpret_query, interpret_pure, StateT.run_bind, StateT.run_pure,
        ROMSignature.handler, PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.map_comp, PMF.bind_map, PMF.bind_bind, PMF.pure_bind]
      dsimp only [StateT.run]
      simp only [PMF.bind_bind, PMF.pure_bind]
      refine Probability.PMF.bind_apply_mono_on_support _ _ fun hc _ => ?_
      exact ih _ { st with h2Cache := hc.2 }
        tape.tail schSigned ⟨hsign, htgt, hschLog⟩ (by simp at hlen ⊢; omega)

/-! ## Step 5: Main Reduction Bound & Theorem 1 -/

/-- **Main reduction inequality**: the `E2IBS` ideal-PRF EU-CMA success probability is at most
`(Qs + 1)` times the Schnorr EUF-CMA success probability of `e2ibsToSchnorrForger`. -/
theorem succProbability_e2ibsIdealEufCmaGame_le_mul_schnorr {p t k : ℕ} [Fact p.Prime] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p)
    (A : IBSForger (Fin t → G) ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch)
    {Qc Qs Qh1 Qh2 : ℕ} (hA : A.CallBounded Qc Qs Qh1 Qh2) :
    (Game.succProbability (e2ibsIdealEufCmaGame P ι A) : ℝ) ≤
      ((Qs + 1 : ℕ) : ℝ) *
        (Game.succProbability (eufCmaGame (schnorrROMScheme ι P)
          (e2ibsToSchnorrForger P ι A Qc Qs Qh1 Qh2)) : ℝ) := by
  have hmain : e2ibsIdealEufCmaGame P ι A true ≤
      ((Qs + 1 : ℕ) : ℝ≥0∞) *
        eufCmaGame (schnorrROMScheme ι P) (e2ibsToSchnorrForger P ι A Qc Qs Qh1 Qh2) true := by
    rw [e2ibsIdealEufCmaGame_eq_mul_targetFull P ι A hA]
    gcongr
    have hstep1 :
        ((PMF.uniformOfFintype (Fin t → ZMod p)).bind fun z =>
          (PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
          (PMF.uniformOfFintype (ZMod p)).bind fun uStar =>
          A.coins.bind fun c =>
            ((interpret (targetFullHandler P ι Qs z idxStar uStar)
              (A.forge (fun i => z i • P) c)).run ⟨[], [], none, [], [], [], [], false⟩).bind
              (finishTarget P ι Qs z idxStar uStar false)) true ≤
        ((PMF.uniformOfFintype (Fin t → ZMod p)).bind fun z =>
          (PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
          (PMF.uniformOfFintype (ZMod p)).bind fun uStar =>
          A.coins.bind fun c =>
            ((interpret (targetAbortOnlineHandler P ι Qs z idxStar uStar)
              (A.forge (fun i => z i • P) c)).run ⟨[], [], none, [], [], [], [], false⟩).bind
              (finishTarget P ι Qs z idxStar uStar true)) true := by
      refine Probability.PMF.bind_apply_mono_on_support _ _ fun z _ => ?_
      refine Probability.PMF.bind_apply_mono_on_support _ _ fun idxStar _ => ?_
      refine Probability.PMF.bind_apply_mono_on_support _ _ fun uStar _ => ?_
      refine Probability.PMF.bind_apply_mono_on_support _ _ fun c _ => ?_
      exact targetFull_le_targetAbortOnline P ι Qs z idxStar uStar
        (hA (fun i => z i • P) c).2.1 _ (slottedInv_init Qs idxStar) (by simp) rfl
    refine hstep1.trans ?_
    have hpres : ∀ (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1)) (uStar : ZMod p) (c : A.Coins),
        (((interpret (targetAbortOnlineHandler P ι Qs z idxStar uStar)
            (A.forge (fun i => z i • P) c)).run ⟨[], [], none, [], [], [], [], false⟩).bind
            (finishTarget P ι Qs z idxStar uStar true)) =
        (((PMF.iid (PMF.uniformOfFintype (StepSample p t k)) (Qc + Qs + Qh1 + Qh2)).map
            List.ofFn).bind fun tape =>
          (PMF.uniformOfFintype (Fin k → Fin t)).bind fun h1Final =>
          ((interpret (withSampleList defaultStepSample
            (targetAbortStepHandler P ι Qs z idxStar uStar))
            (A.forge (fun i => z i • P) c)).run
            (⟨[], [], none, [], [], [], [], false⟩, tape)).bind
            fun ⟨⟨uStarId, mStar, sigStar⟩, st', _⟩ =>
              let commStar := uStar • P
              let (idxH1, _) := detLookupH1 (uStarId, commStar) h1Final st'.h1Cache
              let R' := sigStar.1 • P +
                ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 commStar
              (oracle Ch (mStar, R') st'.h2Cache).bind fun (h', _) =>
              PMF.pure (decide (sigStar.2 = h') &&
                !st'.corrupted.contains uStarId && !st'.signed.contains (uStarId, mStar) &&
                decide (userSlot st'.signUsers Qs uStarId = idxStar) && !st'.hitTarget)) := by
      intro z idxStar uStar c
      have ⟨hc, hs, hh1, hh2⟩ := hA (fun i => z i • P) c
      have hqb : (A.forge (fun i => z i • P) c).IsQueryBounded (Qc + Qs + Qh1 + Qh2) :=
        (((hc.add hs).add hh1).add hh2).of_le fun q => by
          cases q <;> simp
      have hp := hqb.run_interpret_presample (PMF.uniformOfFintype (StepSample p t k))
        defaultStepSample (targetAbortStepHandler P ι Qs z idxStar uStar)
        ⟨[], [], none, [], [], [], [], false⟩
      unfold targetAbortOnlineHandler
      rw [← hp, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun tape => ?_)
      rw [PMF.bind_map]
      have hfin : ∀ x : (ID × Msg × (ZMod p × Ch)) × SlottedState p t k G ID Msg Ch ×
            List (StepSample p t k),
          finishTarget P ι Qs z idxStar uStar true (x.1, x.2.1) =
          (PMF.uniformOfFintype (Fin k → Fin t)).bind fun h1Final =>
            let (uStarId, mStar, sigStar) := x.1
            let st' := x.2.1
            let commStar := uStar • P
            let (idxH1, _) := detLookupH1 (uStarId, commStar) h1Final st'.h1Cache
            let R' := sigStar.1 • P +
              ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 commStar
            (oracle Ch (mStar, R') st'.h2Cache).bind fun (h', _) =>
            PMF.pure (decide (sigStar.2 = h') &&
              !st'.corrupted.contains uStarId && !st'.signed.contains (uStarId, mStar) &&
              decide (userSlot st'.signUsers Qs uStarId = idxStar) && !st'.hitTarget) := by
        intro ⟨⟨uStarId, mStar, sigStar⟩, st', _⟩
        rw [finishTarget_eq_bind]
        simp only [Bool.not_true, Bool.false_or]
        exact (bind_uniform_detLookupH1 (uStarId, uStar • P) st'.h1Cache _).symm
      have hcomp :
          (finishTarget P ι Qs z idxStar uStar true ∘ fun (x : (ID × Msg × (ZMod p × Ch)) ×
            SlottedState p t k G ID Msg Ch × List (StepSample p t k)) => (x.1, x.2.1)) =
          fun x => (PMF.uniformOfFintype (Fin k → Fin t)).bind fun h1Final =>
            let (uStarId, mStar, sigStar) := x.1
            let st' := x.2.1
            let commStar := uStar • P
            let (idxH1, _) := detLookupH1 (uStarId, commStar) h1Final st'.h1Cache
            let R' := sigStar.1 • P +
              ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 commStar
            (oracle Ch (mStar, R') st'.h2Cache).bind fun (h', _) =>
            PMF.pure (decide (sigStar.2 = h') &&
              !st'.corrupted.contains uStarId && !st'.signed.contains (uStarId, mStar) &&
              decide (userSlot st'.signUsers Qs uStarId = idxStar) && !st'.hitTarget) :=
        funext hfin
      rw [hcomp]
      exact (PMF.bind_comm _ _ _).symm
    simp_rw [hpres]
    have hreidx :
        ((PMF.uniformOfFintype (Fin t → ZMod p)).bind fun z =>
          (PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
          (PMF.uniformOfFintype (ZMod p)).bind fun uStar =>
          A.coins.bind fun c =>
          ((PMF.iid (PMF.uniformOfFintype (StepSample p t k)) (Qc + Qs + Qh1 + Qh2)).map
            List.ofFn).bind fun tape =>
          (PMF.uniformOfFintype (Fin k → Fin t)).bind fun h1Final =>
          ((interpret (withSampleList defaultStepSample
            (targetAbortStepHandler P ι Qs z idxStar uStar))
            (A.forge (fun i => z i • P) c)).run
            (⟨[], [], none, [], [], [], [], false⟩, tape)).bind
            fun ⟨⟨uStarId, mStar, sigStar⟩, st', _⟩ =>
              let commStar := uStar • P
              let (idxH1, _) := detLookupH1 (uStarId, commStar) h1Final st'.h1Cache
              let R' := sigStar.1 • P +
                ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 commStar
              (oracle Ch (mStar, R') st'.h2Cache).bind fun (h', _) =>
              PMF.pure (decide (sigStar.2 = h') &&
                !st'.corrupted.contains uStarId && !st'.signed.contains (uStarId, mStar) &&
                decide (userSlot st'.signUsers Qs uStarId = idxStar) && !st'.hitTarget)) =
        ((PMF.uniformOfFintype (ZMod p)).bind fun a =>
          (PMF.uniformOfFintype (Fin t → ZMod p)).bind fun z =>
          (PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
          A.coins.bind fun c =>
          ((PMF.iid (PMF.uniformOfFintype (StepSample p t k)) (Qc + Qs + Qh1 + Qh2)).map
            List.ofFn).bind fun tape =>
          (PMF.uniformOfFintype (Fin k → Fin t)).bind fun h1Final =>
          ((interpret (withSampleList defaultStepSample
            (targetAbortStepHandler P ι Qs z idxStar (-a)))
            (A.forge (fun i => z i • P) c)).run
            (⟨[], [], none, [], [], [], [], false⟩, tape)).bind
            fun ⟨⟨uStarId, mStar, sigStar⟩, st', _⟩ =>
              let commStar := (-a) • P
              let (idxH1, _) := detLookupH1 (uStarId, commStar) h1Final st'.h1Cache
              let R' := sigStar.1 • P +
                ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 commStar
              (oracle Ch (mStar, R') st'.h2Cache).bind fun (h', _) =>
              PMF.pure (decide (sigStar.2 = h') &&
                !st'.corrupted.contains uStarId && !st'.signed.contains (uStarId, mStar) &&
                decide (userSlot st'.signUsers Qs uStarId = idxStar) && !st'.hitTarget)) := by
      have h1 : ∀ z : Fin t → ZMod p,
          ((PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
            (PMF.uniformOfFintype (ZMod p)).bind fun uStar =>
            A.coins.bind fun c =>
            ((PMF.iid (PMF.uniformOfFintype (StepSample p t k)) (Qc + Qs + Qh1 + Qh2)).map
              List.ofFn).bind fun tape =>
            (PMF.uniformOfFintype (Fin k → Fin t)).bind fun h1Final =>
            ((interpret (withSampleList defaultStepSample
              (targetAbortStepHandler P ι Qs z idxStar uStar))
              (A.forge (fun i => z i • P) c)).run
              (⟨[], [], none, [], [], [], [], false⟩, tape)).bind
              fun ⟨⟨uStarId, mStar, sigStar⟩, st', _⟩ =>
                let commStar := uStar • P
                let (idxH1, _) := detLookupH1 (uStarId, commStar) h1Final st'.h1Cache
                let R' := sigStar.1 • P +
                  ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 commStar
                (oracle Ch (mStar, R') st'.h2Cache).bind fun (h', _) =>
                PMF.pure (decide (sigStar.2 = h') &&
                  !st'.corrupted.contains uStarId && !st'.signed.contains (uStarId, mStar) &&
                  decide (userSlot st'.signUsers Qs uStarId = idxStar) && !st'.hitTarget)) =
          ((PMF.uniformOfFintype (ZMod p)).bind fun a =>
            (PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
            A.coins.bind fun c =>
            ((PMF.iid (PMF.uniformOfFintype (StepSample p t k)) (Qc + Qs + Qh1 + Qh2)).map
              List.ofFn).bind fun tape =>
            (PMF.uniformOfFintype (Fin k → Fin t)).bind fun h1Final =>
            ((interpret (withSampleList defaultStepSample
              (targetAbortStepHandler P ι Qs z idxStar (-a)))
              (A.forge (fun i => z i • P) c)).run
              (⟨[], [], none, [], [], [], [], false⟩, tape)).bind
              fun ⟨⟨uStarId, mStar, sigStar⟩, st', _⟩ =>
                let commStar := (-a) • P
                let (idxH1, _) := detLookupH1 (uStarId, commStar) h1Final st'.h1Cache
                let R' := sigStar.1 • P +
                  ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 commStar
                (oracle Ch (mStar, R') st'.h2Cache).bind fun (h', _) =>
                PMF.pure (decide (sigStar.2 = h') &&
                  !st'.corrupted.contains uStarId && !st'.signed.contains (uStarId, mStar) &&
                  decide (userSlot st'.signUsers Qs uStarId = idxStar) && !st'.hitTarget)) := by
        intro z
        rw [PMF.bind_comm]
        exact (PMF.uniformOfFintype_bind_equiv (Equiv.neg (ZMod p)) _).symm
      simp_rw [h1]
      exact PMF.bind_comm _ _ _
    rw [hreidx]
    unfold eufCmaGame e2ibsToSchnorrForger e2ibsRedCoinsPMF
    rw [show (schnorrROMScheme (M := Msg) ι P).keyGen =
        (PMF.uniformOfFintype (ZMod p)).map fun a => (a • P, (a, a • P)) by
      simp [schnorrROMScheme, fiatShamir, schnorrKeyGen, PMF.map_comp, Function.comp_def]]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, PMF.bind_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun a _ => ?_
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun z _ => ?_
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun idxStar _ => ?_
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun c _ => ?_
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun tape _ => ?_
    simp only [Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun h1Final _ => ?_
    simp only [interpret_bind, interpret_pure, StateT.run_bind, StateT.run_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    exact presampled_le_schnorr P ι Qs z idxStar a h1Final (hA (fun i => z i • P) c).2.1
      ⟨[], [], none, [], [], [], [], false⟩ (List.ofFn tape) [] (redStepInv_init Qs idxStar)
      (by simp)
  have hnn : Game.succProbability (e2ibsIdealEufCmaGame P ι A) ≤
      ((Qs + 1 : ℕ) : ℝ≥0) *
        Game.succProbability (eufCmaGame (schnorrROMScheme ι P)
          (e2ibsToSchnorrForger P ι A Qc Qs Qh1 Qh2)) := by
    change (e2ibsIdealEufCmaGame P ι A true).toNNReal ≤
      ((Qs + 1 : ℕ) : ℝ≥0) *
        (eufCmaGame (schnorrROMScheme ι P)
          (e2ibsToSchnorrForger P ι A Qc Qs Qh1 Qh2) true).toNNReal
    rw [← ENNReal.toNNReal_natCast (Qs + 1), ← ENNReal.toNNReal_mul]
    exact ENNReal.toNNReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (PMF.apply_ne_top _ _)) hmain
  exact_mod_cast hnn

/-- **Theorem 1 (`main.tex:451-480`) — Concrete EU-CMA security of `E2IBS` (Algorithm 1) in the
Random Oracle Model**: for any prime-order group `(G, P)` with `P ≠ 0` and any
`(Qc, Qs, Qh1, Qh2)`-bounded EU-CMA adversary `A`, the ideal-PRF `E2IBS` forgery probability is
bounded in terms of the explicit ECDL solver `e2ibsEcdlSolver` by:
`(Qs + 1) * (Qs * (2 * Qs + Qh2) / p + (Qs + Qh2 + 1) / |Ch| + √((Qs + Qh2 + 1) * Pr[ECDL(C)]))`. -/
theorem e2ibs_eufCma_security {p t k : ℕ} [Fact p.Prime] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    {P : G} (hP : P ≠ 0) (ι : Ch ↪ ZMod p)
    (A : IBSForger (Fin t → G) ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch)
    {Qc Qs Qh1 Qh2 : ℕ} (hA : A.CallBounded Qc Qs Qh1 Qh2) :
    (Game.succProbability (e2ibsIdealEufCmaGame P ι A) : ℝ) ≤
      ((Qs + 1 : ℕ) : ℝ) *
        ((Qs : ℝ) * (Qs + (Qs + Qh2)) / p +
          ((Qs + Qh2 : ℕ) + 1) / Fintype.card Ch +
          √(((Qs + Qh2 : ℕ) + 1) *
            Game.succProbability (ecdlGame P (e2ibsEcdlSolver P ι A Qc Qs Qh1 Qh2)))) := by
  have hred := succProbability_e2ibsIdealEufCmaGame_le_mul_schnorr P ι A hA
  have hsch := schnorr_succProbability_eufCmaGame_le_ideal (ι := ι) hP
    (e2ibsToSchnorrForger P ι A Qc Qs Qh1 Qh2)
    (e2ibsToSchnorrForger_callBounded P ι A hA)
  have hecdl : Game.succProbability (ecdlGame P (e2ibsEcdlSolver P ι A Qc Qs Qh1 Qh2)) =
      Game.succProbability (oneWayGame (schnorrKeyGen P) (fun α u => α • P = u)
        (FiatShamir.reduction (Function.Embedding.refl _) (schnorr ι P)
          (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod p) G P) id ι)
          (linearExtract ι) 0 (e2ibsToSchnorrForger P ι A Qc Qs Qh1 Qh2) Qs (Qs + Qh2))) := by
    unfold e2ibsEcdlSolver
    exact congrArg Game.succProbability (ecdlGame_negSolver P _)
  rw [hecdl]
  calc (Game.succProbability (e2ibsIdealEufCmaGame P ι A) : ℝ)
      ≤ ((Qs + 1 : ℕ) : ℝ) *
          (Game.succProbability (eufCmaGame (schnorrROMScheme ι P)
            (e2ibsToSchnorrForger P ι A Qc Qs Qh1 Qh2)) : ℝ) := hred
    _ ≤ ((Qs + 1 : ℕ) : ℝ) *
          ((Qs : ℝ) * (Qs + (Qs + Qh2)) / p +
            ((Qs + Qh2 : ℕ) + 1) / Fintype.card Ch +
            √(((Qs + Qh2 : ℕ) + 1) *
              Game.succProbability (oneWayGame (schnorrKeyGen P) (fun α u => α • P = u)
                (FiatShamir.reduction (Function.Embedding.refl _) (schnorr ι P)
                  (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod p) G P) id ι)
                  (linearExtract ι) 0 (e2ibsToSchnorrForger P ι A Qc Qs Qh1 Qh2)
                  Qs (Qs + Qh2))))) := by
        gcongr
        simpa [Nat.cast_add] using hsch

/-- **Theorem 1 (asymptotic corollary)**: over any security-parameterized family of prime-order
groups `(G κ, P κ)` with `P κ ≠ 0`, if `Qs, Qh2` are polynomially bounded, `1 / p(κ)` and
`1 / |Ch(κ)|` are negligible, and `e2ibsEcdlSolver` solves ECDL with negligible probability, then
the `E2IBS` EU-CMA advantage of `A` is negligible. -/
theorem e2ibs_eufCma_negligible
    {p t k : ℕ → ℕ} [∀ κ, Fact (p κ).Prime] [∀ κ, NeZero (t κ)]
    {G ID Msg Ch : ℕ → Type}
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (p κ)) (G κ)] [∀ κ, DecidableEq (G κ)]
    [∀ κ, DecidableEq (ID κ)] [∀ κ, DecidableEq (Msg κ)]
    [∀ κ, Fintype (Ch κ)] [∀ κ, Nonempty (Ch κ)] [∀ κ, DecidableEq (Ch κ)]
    {P : ∀ κ, G κ} (hP : ∀ κ, P κ ≠ 0) (ι : ∀ κ, Ch κ ↪ ZMod (p κ))
    (A : ∀ κ, IBSForger (Fin (t κ) → G κ) (ID κ) (ZMod (p κ)) (G κ) (Msg κ)
      (ZMod (p κ) × Ch κ) (ID κ × G κ) (Fin (k κ) → Fin (t κ)) (Msg κ × G κ) (Ch κ))
    {Qc Qs Qh1 Qh2 : ℕ → ℕ} (hA : ∀ κ, (A κ).CallBounded (Qc κ) (Qs κ) (Qh1 κ) (Qh2 κ))
    (hQs : PolynomiallyBounded Qs) (hQh2 : PolynomiallyBounded Qh2)
    (hpNeg : Negligible (fun κ => ((p κ : ℝ≥0)⁻¹)))
    (hChNeg : Negligible (fun κ => ((Fintype.card (Ch κ) : ℝ≥0)⁻¹)))
    (hEcdl : Negligible (fun κ =>
      Game.succProbability (ecdlGame (P κ)
        (e2ibsEcdlSolver (P κ) (ι κ) (A κ) (Qc κ) (Qs κ) (Qh1 κ) (Qh2 κ))))) :
    Negligible (fun κ => Game.succProbability (e2ibsIdealEufCmaGame (P κ) (ι κ) (A κ))) := by
  have hQro : PolynomiallyBounded (fun κ => Qs κ + Qh2 κ) := hQs.add hQh2
  have hQro1 : PolynomiallyBounded (fun κ => Qs κ + Qh2 κ + 1) := hQro.add (.const 1)
  have hQs1 : PolynomiallyBounded (fun κ => Qs κ + 1) := hQs.add (.const 1)
  have hterm1 : Negligible (fun κ => ((Qs κ * (Qs κ + (Qs κ + Qh2 κ)) : ℕ) : ℝ≥0) *
      ((p κ : ℝ≥0)⁻¹)) :=
    hpNeg.polynomiallyBounded_mul (hQs.mul (hQs.add hQro))
  have hterm2 : Negligible (fun κ => ((Qs κ + Qh2 κ + 1 : ℕ) : ℝ≥0) *
      ((Fintype.card (Ch κ) : ℝ≥0)⁻¹)) :=
    hChNeg.polynomiallyBounded_mul hQro1
  have hterm3 : Negligible (fun κ => NNReal.sqrt (((Qs κ + Qh2 κ + 1 : ℕ) : ℝ≥0) *
      Game.succProbability (ecdlGame (P κ)
        (e2ibsEcdlSolver (P κ) (ι κ) (A κ) (Qc κ) (Qs κ) (Qh1 κ) (Qh2 κ))))) :=
    (hEcdl.polynomiallyBounded_mul hQro1).sqrt
  have hsum : Negligible (fun κ => ((Qs κ + 1 : ℕ) : ℝ≥0) *
      (((Qs κ * (Qs κ + (Qs κ + Qh2 κ)) : ℕ) : ℝ≥0) * ((p κ : ℝ≥0)⁻¹) +
        ((Qs κ + Qh2 κ + 1 : ℕ) : ℝ≥0) * ((Fintype.card (Ch κ) : ℝ≥0)⁻¹) +
        NNReal.sqrt (((Qs κ + Qh2 κ + 1 : ℕ) : ℝ≥0) *
          Game.succProbability (ecdlGame (P κ)
            (e2ibsEcdlSolver (P κ) (ι κ) (A κ) (Qc κ) (Qs κ) (Qh1 κ) (Qh2 κ)))))) :=
    ((hterm1.add_fun hterm2).add_fun hterm3).polynomiallyBounded_mul hQs1
  refine negligible_of_le hsum fun κ => ?_
  rw [← NNReal.coe_le_coe]
  have hκ := e2ibs_eufCma_security (hP κ) (ι κ) (A κ) (hA κ)
  refine hκ.trans_eq ?_
  push_cast
  ring

end Papers.arxiv_2502_04915
