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

public import Papers.arxiv_2502_04915.LawfulInterception

import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith

/-!
# Target-Slot Guessing and Pre-Drawn Scalar Hybrid for Theorem 1

Implements the exact game-hopping bridge between `e2ibsIdealEufCmaGame` and the target-slot
experiment used in `Papers.arxiv_2502_04915.Security` to prove Theorem 1 (`main.tex:451-480`):

- **`userSlot`**: assigns each identity a deterministic slot in `Fin (Qs + 1)` based on its
  order of first uncorrupted appearance in `O_Sign` (or `Qs` if never signed).
- **`slottedHandler` & `targetFullHandler`**: augments `e2ibsIdealHandler` with `signUsers`
  tracking and pre-draws a single uniform scalar `uStar : ZMod p` for the guessed slot `idxStar`.
- **`e2ibsIdealEufCmaGame_eq_mul_targetFull`**: exact probability identity proving that
  `e2ibsIdealEufCmaGame P ι A true = (Qs + 1) * targetFullGame true`.
-/

public section

namespace Papers.arxiv_2502_04915

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature
open scoped ENNReal

/-! ## Step Samples, Slot Indexing, and Deterministic `H₁` Lookup -/

/-- One presampled step triple `(uVal, h1Val, rVal)` consumed per adversary query in the
black-box reduction: a fresh non-target user scalar, a fresh `H₁` digest, and a fresh non-target
signing nonce. -/
abbrev StepSample (p t k : ℕ) : Type := ZMod p × (Fin k → Fin t) × ZMod p

/-- Default fallback `StepSample` (never used when the tape length covers the query budget). -/
@[expose] def defaultStepSample {p t k : ℕ} [NeZero t] : StepSample p t k :=
  (0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne t)⟩, 0)

/-- Slot index in `Fin (Qs + 1)` of identity `u`: its index in `signUsers` if `< Qs`, or the
overflow slot `Qs` if `u` was never seen in `O_Sign`. -/
@[expose] def userSlot {ID : Type} [DecidableEq ID] (signUsers : List ID) (Qs : ℕ) (u : ID) :
    Fin (Qs + 1) :=
  if h : u ∈ signUsers ∧ signUsers.idxOf u < Qs then
    ⟨signUsers.idxOf u, Nat.lt_succ_of_lt h.2⟩
  else
    ⟨Qs, Nat.lt_succ_self Qs⟩

/-- Deterministic `H₁` lookup-or-insert using a supplied fresh digest `h1Val`. -/
@[expose] def detLookupH1 {t k : ℕ} {G ID : Type} [DecidableEq G] [DecidableEq ID]
    (q₁ : ID × G) (h1Val : Fin k → Fin t)
    (cache : List ((ID × G) × (Fin k → Fin t))) :
    (Fin k → Fin t) × List ((ID × G) × (Fin k → Fin t)) :=
  match cache.lookup q₁ with
  | some d => (d, cache)
  | none => (h1Val, (q₁, h1Val) :: cache)

/-! ## Slotted and Target-Slot Challenger States & Handlers -/

/-- Challenger state augmenting `E2IBSIdealState` with the `signUsers` slot list, optional
`targetUser`, and `hitTarget` flag. -/
@[ext] structure SlottedState (p t k : ℕ) (G ID Msg Ch : Type) where
  /-- Non-target user secret scalars `u_U ∈ ZMod p`. -/
  uTable : List (ID × ZMod p)
  /-- Distinct uncorrupted users first seen at `O_Sign`, in order of first appearance. -/
  signUsers : List ID
  /-- The unique identity assigned to slot `idxStar`, once encountered. -/
  targetUser : Option ID
  /-- Lazy cache for `H₁`. -/
  h1Cache : List ((ID × G) × (Fin k → Fin t))
  /-- Lazy cache for `H₂`. -/
  h2Cache : List ((Msg × G) × Ch)
  /-- Identities queried to `O_Corrupt`. -/
  corrupted : List ID
  /-- `(U, m)` pairs queried to `O_Sign`. -/
  signed : List (ID × Msg)
  /-- Latched `true` when `O_Corrupt` is queried on `targetUser`. -/
  hitTarget : Bool

/-- Forget the slot-tracking fields to recover `E2IBSIdealState`. -/
@[expose] def SlottedState.toIdeal {p t k : ℕ} {G ID Msg Ch : Type}
    (st : SlottedState p t k G ID Msg Ch) : E2IBSIdealState p t k G ID Msg Ch :=
  ⟨st.uTable, st.h1Cache, st.h2Cache, st.corrupted, st.signed⟩

/-- Structural invariant relating `signUsers`, `uTable`, `corrupted`, and `targetUser`. -/
@[expose] def SlottedInv {p t k : ℕ} {G ID Msg Ch : Type} [DecidableEq ID]
    (Qs : ℕ) (idxStar : Fin (Qs + 1)) (st : SlottedState p t k G ID Msg Ch) : Prop :=
  st.signUsers.Nodup ∧
  (∀ u ∈ st.corrupted, u ∈ st.uTable.map Prod.fst ∨ st.targetUser = some u) ∧
  (∀ u ∈ st.signUsers, u ∈ st.uTable.map Prod.fst ∨ st.targetUser = some u) ∧
  (∀ u ∈ st.uTable.map Prod.fst, u ∈ st.corrupted ∨ u ∈ st.signUsers) ∧
  (∀ u, u ∈ st.uTable.map Prod.fst → st.targetUser ≠ some u) ∧
  (∀ u, st.targetUser = some u →
    u ∈ st.signUsers ∧ st.signUsers.idxOf u = idxStar.val ∧ idxStar.val < st.signUsers.length) ∧
  (st.targetUser = none → st.signUsers.length ≤ idxStar.val) ∧
  (st.hitTarget = false → ∀ u, st.targetUser = some u → u ∉ st.corrupted)

/-- The initial empty `SlottedState` satisfies `SlottedInv`. -/
theorem slottedInv_init {p t k : ℕ} {G ID Msg Ch : Type} [DecidableEq ID]
    (Qs : ℕ) (idxStar : Fin (Qs + 1)) :
    SlottedInv (p := p) (t := t) (k := k) (G := G) (ID := ID) (Msg := Msg) (Ch := Ch)
      Qs idxStar ⟨[], [], none, [], [], [], [], false⟩ := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

private theorem mem_map_fst_iff_lookup_isSome {α β : Type} [DecidableEq α]
    (l : List (α × β)) (a : α) :
    a ∈ l.map Prod.fst ↔ (l.lookup a).isSome := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases h : a = k
    · subst h; simp
    · simp [List.lookup, beq_false_of_ne h, h, ih]

private theorem lookup_eq_none_iff_not_mem_map_fst {α β : Type} [DecidableEq α]
    (l : List (α × β)) (a : α) :
    l.lookup a = none ↔ a ∉ l.map Prod.fst := by
  rw [mem_map_fst_iff_lookup_isSome]
  cases l.lookup a <;> simp

private theorem idxOf_append_of_mem {α : Type} [DecidableEq α]
    {l : List α} {a b : α} (ha : a ∈ l) :
    (l ++ [b]).idxOf a = l.idxOf a := by
  induction l with
  | nil => simp at ha
  | cons hd tl ih =>
    by_cases h : hd = a
    · subst h; simp
    · simp only [List.cons_append, List.idxOf_cons_ne _ h]
      exact congrArg Nat.succ (ih (List.mem_of_ne_of_mem (Ne.symm h) ha))

private theorem idxOf_append_self_of_not_mem {α : Type} [DecidableEq α]
    {l : List α} {a : α} (ha : a ∉ l) :
    (l ++ [a]).idxOf a = l.length := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    have hne : hd ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have htl : a ∉ tl := fun h => ha (List.mem_cons_of_mem _ h)
    simp [List.idxOf_cons_ne _ hne, ih htl]

/-- Honest slotted handler: identical to `e2ibsIdealHandler` while recording `signUsers`. -/
@[expose] noncomputable def slottedHandler {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (z : Fin t → ZMod p) :
    (q : IBSOracleQuery ID Msg (ID × G) (Msg × G)) →
      StateT (SlottedState p t k G ID Msg Ch) PMF
        (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
          (ID × G) (Fin k → Fin t) (Msg × G) Ch q)
  | .corrupt u => fun st => do
    let (uVal, uTable') ← ROMSignature.oracle (ZMod p) u st.uTable
    let comm := uVal • P
    let (idx, c₁') ← ROMSignature.oracle (Fin k → Fin t) (u, comm) st.h1Cache
    let sk := e2ibsSecKeySum z idx + uVal
    return ((sk, comm), { st with
      uTable := uTable'
      h1Cache := c₁'
      corrupted := u :: st.corrupted })
  | .sign m u => fun st => do
    let signUsers' := match st.uTable.lookup u with
      | some _ => st.signUsers
      | none => st.signUsers ++ [u]
    let (uVal, uTable') ← ROMSignature.oracle (ZMod p) u st.uTable
    let comm := uVal • P
    let (idx, c₁') ← ROMSignature.oracle (Fin k → Fin t) (u, comm) st.h1Cache
    let sk := e2ibsSecKeySum z idx + uVal
    let r ← PMF.uniformOfFintype (ZMod p)
    let (h, c₂') ← ROMSignature.oracle Ch (m, r • P) st.h2Cache
    let s := r - ι h * sk
    return (((s, h), comm), { st with
      uTable := uTable'
      signUsers := signUsers'
      h1Cache := c₁'
      h2Cache := c₂'
      signed := (u, m) :: st.signed })
  | .hash1 q₁ => fun st =>
    (ROMSignature.oracle (Fin k → Fin t) q₁ st.h1Cache).map fun (d, c₁') =>
      (d, { st with h1Cache := c₁' })
  | .hash2 q₂ => fun st =>
    (ROMSignature.oracle Ch q₂ st.h2Cache).map fun (d, c₂') =>
      (d, { st with h2Cache := c₂' })

/-- Target-slot handler with pre-drawn `uStar` (non-aborting): identical to `slottedHandler`
except slot `idxStar` uses pre-drawn `uStar` instead of sampling fresh from `ZMod p`. -/
@[expose] noncomputable def targetFullHandler {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p) :
    (q : IBSOracleQuery ID Msg (ID × G) (Msg × G)) →
      StateT (SlottedState p t k G ID Msg Ch) PMF
        (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
          (ID × G) (Fin k → Fin t) (Msg × G) Ch q)
  | .corrupt u => fun st =>
    if st.targetUser = some u then do
      let comm := uStar • P
      let (idx, c₁') ← ROMSignature.oracle (Fin k → Fin t) (u, comm) st.h1Cache
      let sk := e2ibsSecKeySum z idx + uStar
      return ((sk, comm), { st with
        h1Cache := c₁'
        corrupted := u :: st.corrupted
        hitTarget := true })
    else do
      let (uVal, uTable') ← ROMSignature.oracle (ZMod p) u st.uTable
      let comm := uVal • P
      let (idx, c₁') ← ROMSignature.oracle (Fin k → Fin t) (u, comm) st.h1Cache
      let sk := e2ibsSecKeySum z idx + uVal
      return ((sk, comm), { st with
        uTable := uTable'
        h1Cache := c₁'
        corrupted := u :: st.corrupted })
  | .sign m u => fun st =>
    if st.targetUser = some u then do
      let comm := uStar • P
      let (idx, c₁') ← ROMSignature.oracle (Fin k → Fin t) (u, comm) st.h1Cache
      let sk := e2ibsSecKeySum z idx + uStar
      let r ← PMF.uniformOfFintype (ZMod p)
      let (h, c₂') ← ROMSignature.oracle Ch (m, r • P) st.h2Cache
      let s := r - ι h * sk
      return (((s, h), comm), { st with
        h1Cache := c₁'
        h2Cache := c₂'
        signed := (u, m) :: st.signed })
    else
      match st.uTable.lookup u with
      | some uVal => do
        let comm := uVal • P
        let (idx, c₁') ← ROMSignature.oracle (Fin k → Fin t) (u, comm) st.h1Cache
        let sk := e2ibsSecKeySum z idx + uVal
        let r ← PMF.uniformOfFintype (ZMod p)
        let (h, c₂') ← ROMSignature.oracle Ch (m, r • P) st.h2Cache
        let s := r - ι h * sk
        return (((s, h), comm), { st with
          h1Cache := c₁'
          h2Cache := c₂'
          signed := (u, m) :: st.signed })
      | none =>
        let signUsers' := st.signUsers ++ [u]
        if st.signUsers.length = idxStar.val then do
          let comm := uStar • P
          let (idx, c₁') ← ROMSignature.oracle (Fin k → Fin t) (u, comm) st.h1Cache
          let sk := e2ibsSecKeySum z idx + uStar
          let r ← PMF.uniformOfFintype (ZMod p)
          let (h, c₂') ← ROMSignature.oracle Ch (m, r • P) st.h2Cache
          let s := r - ι h * sk
          return (((s, h), comm), { st with
            signUsers := signUsers'
            targetUser := some u
            h1Cache := c₁'
            h2Cache := c₂'
            signed := (u, m) :: st.signed })
        else do
          let uVal ← PMF.uniformOfFintype (ZMod p)
          let uTable' := (u, uVal) :: st.uTable
          let comm := uVal • P
          let (idx, c₁') ← ROMSignature.oracle (Fin k → Fin t) (u, comm) st.h1Cache
          let sk := e2ibsSecKeySum z idx + uVal
          let r ← PMF.uniformOfFintype (ZMod p)
          let (h, c₂') ← ROMSignature.oracle Ch (m, r • P) st.h2Cache
          let s := r - ι h * sk
          return (((s, h), comm), { st with
            uTable := uTable'
            signUsers := signUsers'
            h1Cache := c₁'
            h2Cache := c₂'
            signed := (u, m) :: st.signed })
  | .hash1 q₁ => fun st =>
    (ROMSignature.oracle (Fin k → Fin t) q₁ st.h1Cache).map fun (d, c₁') =>
      (d, { st with h1Cache := c₁' })
  | .hash2 q₂ => fun st =>
    (ROMSignature.oracle Ch q₂ st.h2Cache).map fun (d, c₂') =>
      (d, { st with h2Cache := c₂' })

/-- Final verdict in the slotted game for a fixed slot `idxStar`. -/
@[expose] noncomputable def finishSlotted {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (res : (ID × Msg × (ZMod p × Ch)) × SlottedState p t k G ID Msg Ch) : PMF Bool := do
  let ((uStarId, mStar, sigStar), st) := res
  let mpk : Fin t → G := fun i => z i • P
  let (uVal, _) ← ROMSignature.oracle (ZMod p) uStarId st.uTable
  let commStar := uVal • P
  let (idxH1, _) ← ROMSignature.oracle (Fin k → Fin t) (uStarId, commStar) st.h1Cache
  let R' := sigStar.1 • P + ι sigStar.2 • e2ibsEffectivePK mpk idxH1 commStar
  let (h', _) ← ROMSignature.oracle Ch (mStar, R') st.h2Cache
  return (decide (sigStar.2 = h') &&
    !st.corrupted.contains uStarId && !st.signed.contains (uStarId, mStar) &&
    decide (userSlot st.signUsers Qs uStarId = idxStar))

/-- Final verdict in the target-slot game (using `commStar = uStar • P` when the slot matches
`idxStar`). -/
@[expose] noncomputable def finishTarget {p t k : ℕ} [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p) (checkNoHit : Bool)
    (res : (ID × Msg × (ZMod p × Ch)) × SlottedState p t k G ID Msg Ch) : PMF Bool := do
  let ((uStarId, mStar, sigStar), st) := res
  let mpk : Fin t → G := fun i => z i • P
  let commStar := uStar • P
  let (idxH1, _) ← ROMSignature.oracle (Fin k → Fin t) (uStarId, commStar) st.h1Cache
  let R' := sigStar.1 • P + ι sigStar.2 • e2ibsEffectivePK mpk idxH1 commStar
  let (h', _) ← ROMSignature.oracle Ch (mStar, R') st.h2Cache
  return (decide (sigStar.2 = h') &&
    !st.corrupted.contains uStarId && !st.signed.contains (uStarId, mStar) &&
    decide (userSlot st.signUsers Qs uStarId = idxStar) &&
    (!checkNoHit || !st.hitTarget))

private theorem mem_support_bind_intro {α β : Type} {p : PMF α} {f : α → PMF β}
    {a : α} {b : β} (ha : a ∈ p.support) (hb : b ∈ (f a).support) :
    b ∈ (p.bind f).support :=
  (PMF.mem_support_bind_iff p f b).mpr ⟨a, ha, hb⟩

private theorem mem_support_map_intro {α β : Type} {p : PMF α} {f : α → β}
    {a : α} (ha : a ∈ p.support) :
    f a ∈ (p.map f).support :=
  (PMF.mem_support_map_iff f p (f a)).mpr ⟨a, ha, rfl⟩

/-! ## Invariant Preservation & Pre-Drawn Scalar Equivalence -/

/-- `targetFullHandler` preserves `SlottedInv` and grows `signUsers` by at most `ibsSignCost q`. -/
theorem slottedInv_step_targetFull {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p) (q : IBSOracleQuery ID Msg (ID × G) (Msg × G))
    (st : SlottedState p t k G ID Msg Ch) (hinv : SlottedInv Qs idxStar st)
    {res : IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch q × SlottedState p t k G ID Msg Ch}
    (hres : res ∈ (targetFullHandler P ι Qs z idxStar uStar q st).support) :
    SlottedInv Qs idxStar res.2 ∧
      res.2.signUsers.length ≤ st.signUsers.length + ibsSignCost q := by
  obtain ⟨hnodup, hcorr, hsign, huSub, hdisj, htgt, hnone, hnohit⟩ := hinv
  cases q with
  | corrupt u =>
    simp only [targetFullHandler, ibsSignCost_corrupt, Nat.add_zero] at hres ⊢
    by_cases htu : st.targetUser = some u
    · simp only [htu, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
      obtain ⟨_, -, rfl⟩ := hres
      refine ⟨⟨hnodup, fun v hv => ?_, ?_, fun v hv => ?_, ?_, ?_, ?_, by simp⟩, le_rfl⟩
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact Or.inr rfl
        · simpa [htu] using hcorr v hv'
      · simpa [htu] using hsign
      · exact (huSub v hv).imp (List.mem_cons_of_mem _) id
      · simpa [htu] using hdisj
      · simpa [htu] using htgt
      · simp
    · simp only [htu, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
      obtain ⟨⟨uVal, uTable'⟩, hu, _, -, rfl⟩ := hres
      have hlook : uTable'.lookup u = some uVal := lookup_of_mem_support_oracle hu
      have hmem_u : u ∈ uTable'.map Prod.fst :=
        (mem_map_fst_iff_lookup_isSome uTable' u).mpr (by simp [hlook])
      have hsub : ∀ v, v ∈ st.uTable.map Prod.fst → v ∈ uTable'.map Prod.fst := by
        cases hl : st.uTable.lookup u with
        | some v0 =>
          have hrun : oracle (ZMod p) u st.uTable = PMF.pure (v0, st.uTable) :=
            run_oracle_of_lookup_eq_some hl
          rw [hrun, PMF.mem_support_pure_iff] at hu
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
          exact fun _ hv => hv
        | none =>
          have hrun := run_oracle_of_lookup_eq_none (Digest := ZMod p) hl
          rw [show oracle (ZMod p) u st.uTable = (oracle (ZMod p) u).run st.uTable from rfl,
            hrun, PMF.mem_support_bind_iff] at hu
          obtain ⟨v0, -, hv0⟩ := hu
          rw [PMF.mem_support_pure_iff] at hv0
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv0
          exact fun _ hv => List.mem_cons_of_mem _ hv
      have huSub' : ∀ v ∈ uTable'.map Prod.fst, v ∈ u :: st.corrupted ∨ v ∈ st.signUsers := by
        cases hl : st.uTable.lookup u with
        | some v0 =>
          have hrun : oracle (ZMod p) u st.uTable = PMF.pure (v0, st.uTable) :=
            run_oracle_of_lookup_eq_some hl
          rw [hrun, PMF.mem_support_pure_iff] at hu
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
          exact fun v hv => (huSub v hv).imp (List.mem_cons_of_mem _) id
        | none =>
          have hrun := run_oracle_of_lookup_eq_none (Digest := ZMod p) hl
          rw [show oracle (ZMod p) u st.uTable = (oracle (ZMod p) u).run st.uTable from rfl,
            hrun, PMF.mem_support_bind_iff] at hu
          obtain ⟨v0, -, hv0⟩ := hu
          rw [PMF.mem_support_pure_iff] at hv0
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv0
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact Or.inl List.mem_cons_self
          · exact (huSub v hv').imp (List.mem_cons_of_mem _) id
      have hdisj' : ∀ v, v ∈ uTable'.map Prod.fst → st.targetUser ≠ some v := by
        cases hl : st.uTable.lookup u with
        | some v0 =>
          have hrun : oracle (ZMod p) u st.uTable = PMF.pure (v0, st.uTable) :=
            run_oracle_of_lookup_eq_some hl
          rw [hrun, PMF.mem_support_pure_iff] at hu
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
          exact hdisj
        | none =>
          have hrun := run_oracle_of_lookup_eq_none (Digest := ZMod p) hl
          rw [show oracle (ZMod p) u st.uTable = (oracle (ZMod p) u).run st.uTable from rfl,
            hrun, PMF.mem_support_bind_iff] at hu
          obtain ⟨v0, -, hv0⟩ := hu
          rw [PMF.mem_support_pure_iff] at hv0
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv0
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact htu
          · exact hdisj v hv'
      refine ⟨⟨hnodup, fun v hv => ?_, fun v hv => ?_, huSub', hdisj', htgt, hnone,
        fun hh v hv => ?_⟩, le_rfl⟩
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact Or.inl hmem_u
        · exact (hcorr v hv').imp (hsub v) id
      · exact (hsign v hv).imp (hsub v) id
      · intro hmv
        rcases List.mem_cons.mp hmv with rfl | hmv'
        · exact htu hv
        · exact hnohit hh v hv hmv'
  | sign m u =>
    simp only [targetFullHandler, ibsSignCost_sign] at hres ⊢
    by_cases htu : st.targetUser = some u
    · simp only [htu, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
      obtain ⟨_, -, _, -, _, -, rfl⟩ := hres
      exact ⟨⟨hnodup, by simpa [htu] using hcorr, by simpa [htu] using hsign, huSub,
        by simpa [htu] using hdisj, by simpa [htu] using htgt, by simp,
        by simpa [htu] using hnohit⟩, Nat.le_succ _⟩
    · simp only [htu, ↓reduceIte] at hres
      cases hl : st.uTable.lookup u with
      | some uVal =>
        simp only [hl, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
        obtain ⟨_, -, _, -, _, -, rfl⟩ := hres
        exact ⟨⟨hnodup, hcorr, hsign, huSub, hdisj, htgt, hnone, hnohit⟩, Nat.le_succ _⟩
      | none =>
        have hnot_uTable : u ∉ st.uTable.map Prod.fst :=
          (lookup_eq_none_iff_not_mem_map_fst _ _).mp hl
        have hnot_sign : u ∉ st.signUsers := fun hm =>
          (hsign u hm).elim hnot_uTable htu
        have hnot_corr : u ∉ st.corrupted := fun hm =>
          (hcorr u hm).elim hnot_uTable htu
        have hnodup' : (st.signUsers ++ [u]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnodup, List.nodup_singleton u, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]
          exact fun heq => hnot_sign (heq ▸ ha)
        simp only [hl] at hres
        by_cases hlen : st.signUsers.length = idxStar.val
        · simp only [hlen, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
          obtain ⟨_, -, _, -, _, -, rfl⟩ := hres
          refine ⟨⟨hnodup', ?_, ?_, fun v hv => ?_, ?_, ?_, by simp, ?_⟩, by simp⟩
          · intro v hv
            have hv' := hcorr v hv
            cases hst : st.targetUser with
            | none => exact Or.inl (hv'.resolve_right (by simp [hst]))
            | some u0 =>
              have hlt := (htgt u0 hst).2.2
              omega
          · intro v hv
            rcases List.mem_append.mp hv with hv1 | hv2
            · cases hst : st.targetUser with
              | none => exact Or.inl ((hsign v hv1).resolve_right (by simp [hst]))
              | some u0 =>
                have hlt := (htgt u0 hst).2.2
                omega
            · rw [List.mem_singleton.mp hv2]
              exact Or.inr rfl
          · exact (huSub v hv).imp id (List.mem_append_left _)
          · intro v hv hveq
            have hvu : v = u := Option.some.inj hveq.symm
            exact hnot_uTable (hvu ▸ hv)
          · intro v hv
            have hvu : v = u := Option.some.inj hv.symm
            subst hvu
            refine ⟨by simp, ?_, by simp [hlen]⟩
            rw [idxOf_append_self_of_not_mem hnot_sign, hlen]
          · intro _ v hv
            have hvu : v = u := Option.some.inj hv.symm
            subst hvu
            exact hnot_corr
        · simp only [hlen, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
          obtain ⟨uVal, -, _, -, _, -, _, -, rfl⟩ := hres
          refine ⟨⟨hnodup', fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
            fun v hv => ?_, fun hst => ?_, hnohit⟩, by simp⟩
          · exact (hcorr v hv).imp (List.mem_cons_of_mem _) id
          · rcases List.mem_append.mp hv with hv1 | hv2
            · exact (hsign v hv1).imp (List.mem_cons_of_mem _) id
            · rw [List.mem_singleton.mp hv2]
              exact Or.inl List.mem_cons_self
          · rcases List.mem_cons.mp hv with rfl | hv'
            · exact Or.inr (by simp)
            · exact (huSub v hv').imp id (List.mem_append_left _)
          · rcases List.mem_cons.mp hv with rfl | hv'
            · exact htu
            · exact hdisj v hv'
          · obtain ⟨hm, hi, hlt⟩ := htgt v hv
            refine ⟨List.mem_append_left _ hm, ?_, by simp; omega⟩
            rw [idxOf_append_of_mem hm, hi]
          · have hle := hnone hst
            simp only [List.length_append, List.length_singleton]
            omega
  | hash1 q₁ =>
    simp only [targetFullHandler, ibsSignCost_hash1, Nat.add_zero,
      PMF.mem_support_map_iff] at hres ⊢
    obtain ⟨_, -, rfl⟩ := hres
    exact ⟨⟨hnodup, hcorr, hsign, huSub, hdisj, htgt, hnone, hnohit⟩, le_rfl⟩
  | hash2 q₂ =>
    simp only [targetFullHandler, ibsSignCost_hash2, Nat.add_zero,
      PMF.mem_support_map_iff] at hres ⊢
    obtain ⟨_, -, rfl⟩ := hres
    exact ⟨⟨hnodup, hcorr, hsign, huSub, hdisj, htgt, hnone, hnohit⟩, le_rfl⟩

/-- Branch 1 of pre-drawing: once `st.targetUser = some uT`, `targetFullHandler` agrees with
`slottedHandler` on any state `st₂` with matching fields and lookup-equivalent `uTable`. -/
private theorem targetFull_eq_slotted_of_some {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p)
    {prog : OracleComp (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch) (ID × Msg × (ZMod p × Ch))}
    {n : ℕ} (hbound : IsCostBounded ibsSignCost prog n)
    (st st₂ : SlottedState p t k G ID Msg Ch) (hinv : SlottedInv Qs idxStar st)
    (hlen : st.signUsers.length + n ≤ Qs) {uT : ID} (htgt : st.targetUser = some uT)
    (hsignEq : st₂.signUsers = st.signUsers)
    (hh1Eq : st₂.h1Cache = st.h1Cache)
    (hh2Eq : st₂.h2Cache = st.h2Cache)
    (hcorrEq : st₂.corrupted = st.corrupted)
    (hsignedEq : st₂.signed = st.signed)
    (hU : ∀ v, st₂.uTable.lookup v = if v = uT then some uStar else st.uTable.lookup v) :
    ((interpret (targetFullHandler P ι Qs z idxStar uStar) prog).run st).bind
      (finishTarget P ι Qs z idxStar uStar false) =
    ((interpret (slottedHandler P ι z) prog).run st₂).bind
      (finishSlotted P ι Qs z idxStar) := by
  induction hbound generalizing st st₂ with
  | pure res m =>
    rcases res with ⟨uStarId, mStar, sigStar⟩
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      finishTarget, finishSlotted, hsignEq, hh1Eq, hh2Eq, hcorrEq, hsignedEq, Bool.not_false,
      Bool.true_or, Bool.and_true]
    obtain ⟨_, -, -, -, -, htgtInv, -, -⟩ := hinv
    obtain ⟨huT_mem, huT_idx, huT_lt⟩ := htgtInv uT htgt
    by_cases hslot : userSlot st.signUsers Qs uStarId = idxStar
    · have hu_eq : uStarId = uT := by
        unfold userSlot at hslot
        split_ifs at hslot with h
        · have hidx : st.signUsers.idxOf uStarId = st.signUsers.idxOf uT := by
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
      have hlook : st₂.uTable.lookup uStarId = some uStar := by simpa using hU uStarId
      have hrun : oracle (ZMod p) uStarId st₂.uTable = PMF.pure (uStar, st₂.uTable) :=
        run_oracle_of_lookup_eq_some hlook
      simp only [hrun, PMF.monad_bind_eq_bind, PMF.pure_bind]
    · simp only [decide_eq_false_iff_not.mpr hslot, Bool.and_false, PMF.monad_bind_eq_bind,
        PMF.bind_const]
  | liftBind q cont m _ ih =>
    change (((targetFullHandler P ι Qs z idxStar uStar q st).bind fun r =>
        (interpret (targetFullHandler P ι Qs z idxStar uStar) (cont r.1)).run r.2)).bind
        (finishTarget P ι Qs z idxStar uStar false) =
      (((slottedHandler P ι z q st₂).bind fun r =>
        (interpret (slottedHandler P ι z) (cont r.1)).run r.2)).bind
        (finishSlotted P ι Qs z idxStar)
    rw [PMF.bind_bind, PMF.bind_bind]
    have hstep_inv : ∀ (r : _ × SlottedState p t k G ID Msg Ch),
        r ∈ (targetFullHandler P ι Qs z idxStar uStar q st).support →
        SlottedInv Qs idxStar r.2 ∧
          r.2.signUsers.length ≤ st.signUsers.length + ibsSignCost q :=
      fun _ hr => slottedInv_step_targetFull P ι Qs z idxStar uStar q st hinv hr
    have hlt_idx : idxStar.val < st.signUsers.length := (hinv.2.2.2.2.2.1 uT htgt).2.2
    cases q with
    | corrupt u =>
      simp only [targetFullHandler, slottedHandler, hh1Eq]
      by_cases hu : u = uT
      · subst hu
        simp only [htgt, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
          PMF.pure_bind]
        have hlook : st₂.uTable.lookup u = some uStar := by simpa using hU u
        have hrun : oracle (ZMod p) u st₂.uTable = PMF.pure (uStar, st₂.uTable) :=
          run_oracle_of_lookup_eq_some hlook
        rw [hrun, PMF.pure_bind]
        refine PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
        have hr : ((e2ibsSecKeySum z c1.1 + uStar, uStar • P),
            { st with h1Cache := c1.2, corrupted := u :: st.corrupted, hitTarget := true }) ∈
            (targetFullHandler P ι Qs z idxStar uStar (.corrupt u) st).support := by
          simp only [targetFullHandler, htgt, ↓reduceIte, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure]
          exact mem_support_bind_intro hc1 ((PMF.mem_support_pure_iff _ _).mpr rfl)
        have ⟨hi', _⟩ := hstep_inv _ hr
        exact ih _ _ _ (by simpa [htgt] using hi') (by simp at hlen ⊢; omega)
          rfl hsignEq rfl hh2Eq (by simp [hcorrEq]) hsignedEq hU
      · have hne : st.targetUser ≠ some u := by
          rw [htgt]; exact fun h => hu (Option.some.inj h).symm
        simp only [hne, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
          PMF.pure_bind]
        have hlook_eq : st₂.uTable.lookup u = st.uTable.lookup u := by simpa [hu] using hU u
        cases hl : st.uTable.lookup u with
        | some v =>
          have hrun1 : oracle (ZMod p) u st.uTable = PMF.pure (v, st.uTable) :=
            run_oracle_of_lookup_eq_some hl
          have hrun2 : oracle (ZMod p) u st₂.uTable = PMF.pure (v, st₂.uTable) :=
            run_oracle_of_lookup_eq_some (hlook_eq.trans hl)
          rw [hrun1, hrun2, PMF.pure_bind, PMF.pure_bind]
          refine PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
          have hr : ((e2ibsSecKeySum z c1.1 + v, v • P),
              { st with h1Cache := c1.2, corrupted := u :: st.corrupted }) ∈
              (targetFullHandler P ι Qs z idxStar uStar (.corrupt u) st).support := by
            simp only [targetFullHandler, hne, ↓reduceIte, hrun1, PMF.monad_bind_eq_bind,
              PMF.monad_pure_eq_pure, PMF.pure_bind]
            exact mem_support_bind_intro hc1 ((PMF.mem_support_pure_iff _ _).mpr rfl)
          have ⟨hi', _⟩ := hstep_inv _ hr
          exact ih _ _ _ hi' (by simp at hlen ⊢; omega) htgt hsignEq rfl hh2Eq
            (by simp [hcorrEq]) hsignedEq hU
        | none =>
          have hrun1 : oracle (ZMod p) u st.uTable =
              (PMF.uniformOfFintype (ZMod p)).bind fun v => PMF.pure (v, (u, v) :: st.uTable) :=
            run_oracle_of_lookup_eq_none hl
          have hrun2 : oracle (ZMod p) u st₂.uTable =
              (PMF.uniformOfFintype (ZMod p)).bind fun v => PMF.pure (v, (u, v) :: st₂.uTable) :=
            run_oracle_of_lookup_eq_none (hlook_eq.trans hl)
          rw [hrun1, hrun2, PMF.bind_bind, PMF.bind_bind]
          refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
          rw [PMF.pure_bind, PMF.pure_bind]
          refine PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
          have hr : ((e2ibsSecKeySum z c1.1 + v, v • P),
              { st with
                uTable := (u, v) :: st.uTable
                h1Cache := c1.2
                corrupted := u :: st.corrupted }) ∈
              (targetFullHandler P ι Qs z idxStar uStar (.corrupt u) st).support := by
            simp only [targetFullHandler, hne, ↓reduceIte, hrun1, PMF.monad_bind_eq_bind,
              PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
            exact mem_support_bind_intro hv
              (mem_support_bind_intro hc1 ((PMF.mem_support_pure_iff _ _).mpr rfl))
          have ⟨hi', _⟩ := hstep_inv _ hr
          refine ih _ _ _ hi' (by simp at hlen ⊢; omega) htgt hsignEq rfl hh2Eq
            (by simp [hcorrEq]) hsignedEq fun w => ?_
          by_cases hwu : w = u
          · subst hwu; simp [List.lookup, hu]
          · simp [List.lookup, beq_false_of_ne hwu, hU w]
    | sign msg u =>
      simp only [targetFullHandler, slottedHandler, hh1Eq, hh2Eq]
      by_cases hu : u = uT
      · subst hu
        have hlook : st₂.uTable.lookup u = some uStar := by simpa using hU u
        have hrun : oracle (ZMod p) u st₂.uTable = PMF.pure (uStar, st₂.uTable) :=
          run_oracle_of_lookup_eq_some hlook
        simp only [htgt, ↓reduceIte, hlook, hrun, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_bind, PMF.pure_bind]
        refine PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
        refine PMF.bind_congr_on_support _ _ _ fun r hr0 => ?_
        refine PMF.bind_congr_on_support _ _ _ fun c2 hc2 => ?_
        have hr : (((r - ι c2.1 * (e2ibsSecKeySum z c1.1 + uStar), c2.1), uStar • P),
            { st with h1Cache := c1.2, h2Cache := c2.2, signed := (u, msg) :: st.signed }) ∈
            (targetFullHandler P ι Qs z idxStar uStar (.sign msg u) st).support := by
          simp only [targetFullHandler, htgt, ↓reduceIte, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure]
          exact mem_support_bind_intro hc1 (mem_support_bind_intro hr0
            (mem_support_bind_intro hc2 ((PMF.mem_support_pure_iff _ _).mpr rfl)))
        have ⟨hi', hl'⟩ := hstep_inv _ hr
        exact ih _ _ _ (by simpa [htgt] using hi') (by simp at hlen hl' ⊢; omega)
          rfl hsignEq rfl rfl hcorrEq (by simp [hsignedEq]) hU
      · have hne : st.targetUser ≠ some u := by
          rw [htgt]; exact fun h => hu (Option.some.inj h).symm
        have hlook_eq : st₂.uTable.lookup u = st.uTable.lookup u := by simpa [hu] using hU u
        have hlen_ne : st.signUsers.length ≠ idxStar.val := by omega
        simp only [hne, ↓reduceIte, hlook_eq]
        cases hl : st.uTable.lookup u with
        | some v =>
          have hrun : oracle (ZMod p) u st₂.uTable = PMF.pure (v, st₂.uTable) :=
            run_oracle_of_lookup_eq_some (hlook_eq.trans hl)
          simp only [hrun, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
            PMF.pure_bind]
          refine PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
          refine PMF.bind_congr_on_support _ _ _ fun r hr0 => ?_
          refine PMF.bind_congr_on_support _ _ _ fun c2 hc2 => ?_
          have hr : (((r - ι c2.1 * (e2ibsSecKeySum z c1.1 + v), c2.1), v • P),
              { st with h1Cache := c1.2, h2Cache := c2.2, signed := (u, msg) :: st.signed }) ∈
              (targetFullHandler P ι Qs z idxStar uStar (.sign msg u) st).support := by
            simp only [targetFullHandler, hne, ↓reduceIte, hl, PMF.monad_bind_eq_bind,
              PMF.monad_pure_eq_pure]
            exact mem_support_bind_intro hc1 (mem_support_bind_intro hr0
              (mem_support_bind_intro hc2 ((PMF.mem_support_pure_iff _ _).mpr rfl)))
          have ⟨hi', hl'⟩ := hstep_inv _ hr
          exact ih _ _ _ hi' (by simp at hlen hl' ⊢; omega) htgt hsignEq rfl rfl
            hcorrEq (by simp [hsignedEq]) hU
        | none =>
          have hrun : oracle (ZMod p) u st₂.uTable =
              (PMF.uniformOfFintype (ZMod p)).bind fun v => PMF.pure (v, (u, v) :: st₂.uTable) :=
            run_oracle_of_lookup_eq_none (hlook_eq.trans hl)
          simp only [hlen_ne, ↓reduceIte, hrun, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.bind_bind, PMF.pure_bind]
          refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
          refine PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
          refine PMF.bind_congr_on_support _ _ _ fun r hr0 => ?_
          refine PMF.bind_congr_on_support _ _ _ fun c2 hc2 => ?_
          have hr : (((r - ι c2.1 * (e2ibsSecKeySum z c1.1 + v), c2.1), v • P),
              { st with
                uTable := (u, v) :: st.uTable
                signUsers := st.signUsers ++ [u]
                h1Cache := c1.2
                h2Cache := c2.2
                signed := (u, msg) :: st.signed }) ∈
              (targetFullHandler P ι Qs z idxStar uStar (.sign msg u) st).support := by
            simp only [targetFullHandler, hne, ↓reduceIte, hl, hlen_ne, PMF.monad_bind_eq_bind,
              PMF.monad_pure_eq_pure]
            exact mem_support_bind_intro hv (mem_support_bind_intro hc1
              (mem_support_bind_intro hr0
                (mem_support_bind_intro hc2 ((PMF.mem_support_pure_iff _ _).mpr rfl))))
          have ⟨hi', hl'⟩ := hstep_inv _ hr
          refine ih _ _ _ hi' (by simp at hlen hl' ⊢; omega) htgt
            (by simp [hsignEq]) rfl rfl hcorrEq (by simp [hsignedEq]) fun w => ?_
          by_cases hwu : w = u
          · subst hwu; simp [List.lookup, hu]
          · simp [List.lookup, beq_false_of_ne hwu, hU w]
    | hash1 q₁ =>
      simp only [targetFullHandler, slottedHandler, hh1Eq, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
      have hr : (c1.1, { st with h1Cache := c1.2 }) ∈
          (targetFullHandler P ι Qs z idxStar uStar (.hash1 q₁) st).support := by
        simp only [targetFullHandler]
        exact mem_support_map_intro hc1
      have ⟨hi', _⟩ := hstep_inv _ hr
      exact ih _ _ _ hi' (by simp at hlen ⊢; omega) htgt hsignEq rfl hh2Eq
        hcorrEq hsignedEq hU
    | hash2 q₂ =>
      simp only [targetFullHandler, slottedHandler, hh2Eq, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun c2 hc2 => ?_
      have hr : (c2.1, { st with h2Cache := c2.2 }) ∈
          (targetFullHandler P ι Qs z idxStar uStar (.hash2 q₂) st).support := by
        simp only [targetFullHandler]
        exact mem_support_map_intro hc2
      have ⟨hi', _⟩ := hstep_inv _ hr
      exact ih _ _ _ hi' (by simp at hlen ⊢; omega) htgt hsignEq hh1Eq rfl
        hcorrEq hsignedEq hU

/-- Branch 2 of pre-drawing: while `st.targetUser = none`, binding `uStar` outside
`targetFullHandler` has the exact same law as `slottedHandler`. -/
theorem targetFull_eq_slotted_of_none {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    {prog : OracleComp (IBSOracleSpec ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch) (ID × Msg × (ZMod p × Ch))}
    {n : ℕ} (hbound : IsCostBounded ibsSignCost prog n)
    (st : SlottedState p t k G ID Msg Ch) (hinv : SlottedInv Qs idxStar st)
    (hlen : st.signUsers.length + n ≤ Qs) (htgt : st.targetUser = none) :
    (PMF.uniformOfFintype (ZMod p)).bind (fun uStar =>
      ((interpret (targetFullHandler P ι Qs z idxStar uStar) prog).run st).bind
        (finishTarget P ι Qs z idxStar uStar false)) =
    ((interpret (slottedHandler P ι z) prog).run st).bind (finishSlotted P ι Qs z idxStar) := by
  induction hbound generalizing st with
  | pure res m =>
    rcases res with ⟨uStarId, mStar, sigStar⟩
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      finishTarget, finishSlotted, Bool.not_false, Bool.true_or, Bool.and_true]
    obtain ⟨_, hcorr, hsign, huSub, -, -, hnone, -⟩ := hinv
    have hle_idx : st.signUsers.length ≤ idxStar.val := hnone htgt
    by_cases hwin : (!st.corrupted.contains uStarId) = true ∧
        userSlot st.signUsers Qs uStarId = idxStar
    · obtain ⟨hnot_c, hslot⟩ := hwin
      have hnc : uStarId ∉ st.corrupted := by simpa [List.contains_eq_mem] using hnot_c
      have hnot_s : uStarId ∉ st.signUsers := by
        intro hm
        have hlt_len : st.signUsers.idxOf uStarId < st.signUsers.length :=
          List.idxOf_lt_length_iff.mpr hm
        have hlt_Q : st.signUsers.idxOf uStarId < Qs := by omega
        have hval : (userSlot st.signUsers Qs uStarId).val = st.signUsers.idxOf uStarId := by
          simp [userSlot, hm, hlt_Q]
        have heq := congrArg Fin.val hslot
        omega
      have hnot_u : uStarId ∉ st.uTable.map Prod.fst := fun hm =>
        (huSub uStarId hm).elim hnc hnot_s
      have hlook : st.uTable.lookup uStarId = none :=
        (lookup_eq_none_iff_not_mem_map_fst _ _).mpr hnot_u
      have hrun : oracle (ZMod p) uStarId st.uTable =
          (PMF.uniformOfFintype (ZMod p)).bind fun v => PMF.pure (v, (uStarId, v) :: st.uTable) :=
        run_oracle_of_lookup_eq_none hlook
      simp only [hrun, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind]
    · have hfalse : ∀ b1 b2 : Bool,
          (b1 && !st.corrupted.contains uStarId && b2 &&
            decide (userSlot st.signUsers Qs uStarId = idxStar)) = false := by
        intro b1 b2
        by_cases h1 : (!st.corrupted.contains uStarId) = true
        · have h2 : userSlot st.signUsers Qs uStarId ≠ idxStar := fun hs => hwin ⟨h1, hs⟩
          simp [h2]
        · simp only [Bool.eq_false_iff.mpr h1, Bool.and_false, Bool.false_and]
      simp only [hfalse, PMF.monad_bind_eq_bind, PMF.bind_const]
  | liftBind q cont m hcont ih =>
    change (PMF.uniformOfFintype (ZMod p)).bind (fun uStar =>
        (((targetFullHandler P ι Qs z idxStar uStar q st).bind fun r =>
          (interpret (targetFullHandler P ι Qs z idxStar uStar) (cont r.1)).run r.2)).bind
          (finishTarget P ι Qs z idxStar uStar false)) =
      (((slottedHandler P ι z q st).bind fun r =>
        (interpret (slottedHandler P ι z) (cont r.1)).run r.2)).bind
        (finishSlotted P ι Qs z idxStar)
    simp only [PMF.bind_bind]
    cases q with
    | corrupt u =>
      have hne : st.targetUser ≠ some u := by rw [htgt]; simp
      simp only [targetFullHandler, slottedHandler, hne, ↓reduceIte, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun uRes huRes => ?_
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
      have hr : ((e2ibsSecKeySum z c1.1 + uRes.1, uRes.1 • P),
          { st with uTable := uRes.2, h1Cache := c1.2, corrupted := u :: st.corrupted }) ∈
          (targetFullHandler P ι Qs z idxStar 0 (.corrupt u) st).support := by
        simp only [targetFullHandler, hne, ↓reduceIte, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure]
        exact mem_support_bind_intro huRes
          (mem_support_bind_intro hc1 ((PMF.mem_support_pure_iff _ _).mpr rfl))
      have ⟨hi', _⟩ := slottedInv_step_targetFull P ι Qs z idxStar 0 (.corrupt u) st hinv hr
      exact ih _ _ hi' (by simp at hlen ⊢; omega) htgt
    | sign msg u =>
      have hne : st.targetUser ≠ some u := by rw [htgt]; simp
      simp only [targetFullHandler, slottedHandler, hne, ↓reduceIte]
      cases hl : st.uTable.lookup u with
      | some v =>
        have hrun : oracle (ZMod p) u st.uTable = PMF.pure (v, st.uTable) :=
          run_oracle_of_lookup_eq_some hl
        simp only [hrun, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
          PMF.pure_bind]
        rw [PMF.bind_comm]
        refine PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
        rw [PMF.bind_comm]
        refine PMF.bind_congr_on_support _ _ _ fun r hr0 => ?_
        rw [PMF.bind_comm]
        refine PMF.bind_congr_on_support _ _ _ fun c2 hc2 => ?_
        have hr : (((r - ι c2.1 * (e2ibsSecKeySum z c1.1 + v), c2.1), v • P),
            { st with h1Cache := c1.2, h2Cache := c2.2, signed := (u, msg) :: st.signed }) ∈
            (targetFullHandler P ι Qs z idxStar 0 (.sign msg u) st).support := by
          simp only [targetFullHandler, hne, ↓reduceIte, hl, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure]
          exact mem_support_bind_intro hc1 (mem_support_bind_intro hr0
            (mem_support_bind_intro hc2 ((PMF.mem_support_pure_iff _ _).mpr rfl)))
        have ⟨hi', hl'⟩ := slottedInv_step_targetFull P ι Qs z idxStar 0 (.sign msg u) st hinv hr
        exact ih _ _ hi' (by simp at hlen hl' ⊢; omega) htgt
      | none =>
        have hrun : oracle (ZMod p) u st.uTable =
            (PMF.uniformOfFintype (ZMod p)).bind fun v => PMF.pure (v, (u, v) :: st.uTable) :=
          run_oracle_of_lookup_eq_none hl
        by_cases hlenEq : st.signUsers.length = idxStar.val
        · simp only [hlenEq, ↓reduceIte, hrun, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.bind_bind, PMF.pure_bind]
          refine PMF.bind_congr_on_support _ _ _ fun uStar _ => ?_
          refine PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
          refine PMF.bind_congr_on_support _ _ _ fun r hr0 => ?_
          refine PMF.bind_congr_on_support _ _ _ fun c2 hc2 => ?_
          have hr : (((r - ι c2.1 * (e2ibsSecKeySum z c1.1 + uStar), c2.1), uStar • P),
              { st with
                signUsers := st.signUsers ++ [u]
                targetUser := some u
                h1Cache := c1.2
                h2Cache := c2.2
                signed := (u, msg) :: st.signed }) ∈
              (targetFullHandler P ι Qs z idxStar uStar (.sign msg u) st).support := by
            simp only [targetFullHandler, hne, ↓reduceIte, hl, hlenEq, PMF.monad_bind_eq_bind,
              PMF.monad_pure_eq_pure]
            exact mem_support_bind_intro hc1 (mem_support_bind_intro hr0
              (mem_support_bind_intro hc2 ((PMF.mem_support_pure_iff _ _).mpr rfl)))
          have ⟨hi', hl'⟩ :=
            slottedInv_step_targetFull P ι Qs z idxStar uStar (.sign msg u) st hinv hr
          refine targetFull_eq_slotted_of_some P ι Qs z idxStar uStar (hcont _) _ _ hi'
            (by simp at hlen hl' ⊢; omega) rfl rfl rfl rfl rfl rfl fun w => ?_
          by_cases hwu : w = u
          · subst hwu; simp [List.lookup]
          · simp [List.lookup, beq_false_of_ne hwu, hwu]
        · simp only [hlenEq, ↓reduceIte, hrun, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.bind_bind, PMF.pure_bind]
          rw [PMF.bind_comm]
          refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
          rw [PMF.bind_comm]
          refine PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
          rw [PMF.bind_comm]
          refine PMF.bind_congr_on_support _ _ _ fun r hr0 => ?_
          rw [PMF.bind_comm]
          refine PMF.bind_congr_on_support _ _ _ fun c2 hc2 => ?_
          have hr : (((r - ι c2.1 * (e2ibsSecKeySum z c1.1 + v), c2.1), v • P),
              { st with
                uTable := (u, v) :: st.uTable
                signUsers := st.signUsers ++ [u]
                h1Cache := c1.2
                h2Cache := c2.2
                signed := (u, msg) :: st.signed }) ∈
              (targetFullHandler P ι Qs z idxStar 0 (.sign msg u) st).support := by
            simp only [targetFullHandler, hne, ↓reduceIte, hl, hlenEq, PMF.monad_bind_eq_bind,
              PMF.monad_pure_eq_pure]
            exact mem_support_bind_intro hv (mem_support_bind_intro hc1
              (mem_support_bind_intro hr0
                (mem_support_bind_intro hc2 ((PMF.mem_support_pure_iff _ _).mpr rfl))))
          have ⟨hi', hl'⟩ :=
            slottedInv_step_targetFull P ι Qs z idxStar 0 (.sign msg u) st hinv hr
          exact ih _ _ hi' (by simp at hlen hl' ⊢; omega) htgt
    | hash1 q₁ =>
      simp only [targetFullHandler, slottedHandler, PMF.bind_map]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun c1 hc1 => ?_
      have hr : (c1.1, { st with h1Cache := c1.2 }) ∈
          (targetFullHandler P ι Qs z idxStar 0 (.hash1 q₁) st).support := by
        simp only [targetFullHandler]
        exact mem_support_map_intro hc1
      have ⟨hi', _⟩ := slottedInv_step_targetFull P ι Qs z idxStar 0 (.hash1 q₁) st hinv hr
      exact ih _ _ hi' (by simp at hlen ⊢; omega) htgt
    | hash2 q₂ =>
      simp only [targetFullHandler, slottedHandler, PMF.bind_map]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun c2 hc2 => ?_
      have hr : (c2.1, { st with h2Cache := c2.2 }) ∈
          (targetFullHandler P ι Qs z idxStar 0 (.hash2 q₂) st).support := by
        simp only [targetFullHandler]
        exact mem_support_map_intro hc2
      have ⟨hi', _⟩ := slottedInv_step_targetFull P ι Qs z idxStar 0 (.hash2 q₂) st hinv hr
      exact ih _ _ hi' (by simp at hlen ⊢; omega) htgt

/-- Projecting `SlottedState` to `E2IBSIdealState` recovers `e2ibsIdealHandler` step-by-step. -/
private theorem slottedHandler_map_toIdeal {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (z : Fin t → ZMod p)
    (q : IBSOracleQuery ID Msg (ID × G) (Msg × G)) (st : SlottedState p t k G ID Msg Ch) :
    (slottedHandler P ι z q st).map (fun (a, s') => (a, s'.toIdeal)) =
      e2ibsIdealHandler P ι z q st.toIdeal := by
  cases q with
  | corrupt u =>
    simp only [slottedHandler, e2ibsIdealHandler_corrupt, idealGetUserScalar_eq_map,
      SlottedState.toIdeal, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
      PMF.bind_map, PMF.pure_map]
    rfl
  | sign m u =>
    simp only [slottedHandler, e2ibsIdealHandler_sign, idealGetUserScalar_eq_map,
      SlottedState.toIdeal, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
      PMF.bind_map, PMF.pure_map]
    rfl
  | hash1 q₁ =>
    simp only [slottedHandler, e2ibsIdealHandler_hash1, SlottedState.toIdeal, PMF.map_comp]
    rfl
  | hash2 q₂ =>
    simp only [slottedHandler, e2ibsIdealHandler_hash2, SlottedState.toIdeal, PMF.map_comp]
    rfl

/-- **Exact slot-guessing & pre-drawing identity**: `e2ibsIdealEufCmaGame` wins with probability
exactly `Qs + 1` times the pre-drawn target-slot winning probability. -/
theorem e2ibsIdealEufCmaGame_eq_mul_targetFull {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p)
    (A : IBSForger (Fin t → G) ID (ZMod p) G Msg (ZMod p × Ch)
      (ID × G) (Fin k → Fin t) (Msg × G) Ch)
    {Qc Qs Qh1 Qh2 : ℕ} (hA : A.CallBounded Qc Qs Qh1 Qh2) :
    e2ibsIdealEufCmaGame P ι A true =
      ((Qs + 1 : ℕ) : ℝ≥0∞) *
        ((PMF.uniformOfFintype (Fin t → ZMod p)).bind fun z =>
          (PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
          (PMF.uniformOfFintype (ZMod p)).bind fun uStar =>
          A.coins.bind fun c =>
            ((interpret (targetFullHandler P ι Qs z idxStar uStar)
              (A.forge (fun i => z i • P) c)).run ⟨[], [], none, [], [], [], [], false⟩).bind
              (finishTarget P ι Qs z idxStar uStar false)) true := by
  have hinner : ∀ (z : Fin t → ZMod p) (c : A.Coins),
      ((PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
        (PMF.uniformOfFintype (ZMod p)).bind fun uStar =>
          ((interpret (targetFullHandler P ι Qs z idxStar uStar)
            (A.forge (fun i => z i • P) c)).run ⟨[], [], none, [], [], [], [], false⟩).bind
            (finishTarget P ι Qs z idxStar uStar false)) true =
      (((Qs + 1 : ℕ) : ℝ≥0∞)⁻¹) *
        (((interpret (e2ibsIdealHandler P ι z)
          (A.forge (fun i => z i • P) c)).run ⟨[], [], [], [], []⟩).bind fun res =>
            let ((uStarId, mStar, sigStar), st) := res
            (idealGetUserScalar uStarId st).bind fun (uVal, st₁) =>
            (oracle (Fin k → Fin t) (uStarId, uVal • P) st₁.h1Cache).bind fun (idxH1, _) =>
            (oracle Ch (mStar, sigStar.1 • P +
              ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 (uVal • P))
              st₁.h2Cache).bind fun (h', _) =>
            PMF.pure (decide (sigStar.2 = h') &&
              !st₁.corrupted.contains uStarId && !st₁.signed.contains (uStarId, mStar))) true := by
    intro z c
    have hpre : ∀ idxStar : Fin (Qs + 1),
        ((PMF.uniformOfFintype (ZMod p)).bind fun uStar =>
          ((interpret (targetFullHandler P ι Qs z idxStar uStar)
            (A.forge (fun i => z i • P) c)).run ⟨[], [], none, [], [], [], [], false⟩).bind
            (finishTarget P ι Qs z idxStar uStar false)) =
        ((interpret (slottedHandler P ι z)
          (A.forge (fun i => z i • P) c)).run ⟨[], [], none, [], [], [], [], false⟩).bind
          (finishSlotted P ι Qs z idxStar) := fun idxStar =>
      targetFull_eq_slotted_of_none P ι Qs z idxStar (hA (fun i => z i • P) c).2.1
        _ (slottedInv_init Qs idxStar) (by simp) rfl
    simp_rw [hpre]
    rw [PMF.bind_comm]
    have hslot_avg : ∀ res : (ID × Msg × (ZMod p × Ch)) × SlottedState p t k G ID Msg Ch,
        ((PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
          finishSlotted P ι Qs z idxStar res) true =
        (((Qs + 1 : ℕ) : ℝ≥0∞)⁻¹) *
          ((oracle (ZMod p) res.1.1 res.2.uTable).bind fun (uVal, _) =>
            (oracle (Fin k → Fin t) (res.1.1, uVal • P) res.2.h1Cache).bind fun (idxH1, _) =>
            (oracle Ch (res.1.2.1, res.1.2.2.1 • P +
              ι res.1.2.2.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 (uVal • P))
              res.2.h2Cache).bind fun (h', _) =>
            PMF.pure (decide (res.1.2.2.2 = h') &&
              !res.2.corrupted.contains res.1.1 && !res.2.signed.contains (res.1.1, res.1.2.1)))
            true := by
      intro ⟨⟨uStarId, mStar, sigStar⟩, st⟩
      unfold finishSlotted
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      rw [PMF.bind_comm]
      have hpush :
          ((oracle (ZMod p) uStarId st.uTable).bind fun (uVal, _) =>
            (PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
            (oracle (Fin k → Fin t) (uStarId, uVal • P) st.h1Cache).bind fun (idxH1, _) =>
            (oracle Ch (mStar, sigStar.1 • P +
              ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 (uVal • P))
              st.h2Cache).bind fun (h', _) =>
            PMF.pure (decide (sigStar.2 = h') &&
              !st.corrupted.contains uStarId && !st.signed.contains (uStarId, mStar) &&
              decide (userSlot st.signUsers Qs uStarId = idxStar))) =
          ((oracle (ZMod p) uStarId st.uTable).bind fun (uVal, _) =>
            (oracle (Fin k → Fin t) (uStarId, uVal • P) st.h1Cache).bind fun (idxH1, _) =>
            (oracle Ch (mStar, sigStar.1 • P +
              ι sigStar.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 (uVal • P))
              st.h2Cache).bind fun (h', _) =>
            (PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
            PMF.pure (decide (sigStar.2 = h') &&
              !st.corrupted.contains uStarId && !st.signed.contains (uStarId, mStar) &&
              decide (userSlot st.signUsers Qs uStarId = idxStar))) := by
        refine congrArg (PMF.bind _) (funext fun ⟨uVal, _⟩ => ?_)
        dsimp only
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun ⟨idxH1, _⟩ => ?_)
        dsimp only
        exact PMF.bind_comm _ _ _
      rw [hpush]
      rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun uRes => ?_
      rw [← mul_assoc, mul_comm (((Qs + 1 : ℕ) : ℝ≥0∞)⁻¹), mul_assoc]
      congr 1
      rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun h1Res => ?_
      rw [← mul_assoc, mul_comm (((Qs + 1 : ℕ) : ℝ≥0∞)⁻¹), mul_assoc]
      congr 1
      rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun h2Res => ?_
      rw [← mul_assoc, mul_comm (((Qs + 1 : ℕ) : ℝ≥0∞)⁻¹), mul_assoc]
      congr 1
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (userSlot st.signUsers Qs uStarId)]
      · simp [PMF.uniformOfFintype_apply]
      · intro idx _ hne
        simp [Ne.symm hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [PMF.bind_apply]
    simp_rw [hslot_avg, ← mul_assoc, mul_comm _ (((Qs + 1 : ℕ) : ℝ≥0∞)⁻¹), mul_assoc]
    rw [ENNReal.tsum_mul_left]
    congr 1
    have hmap := OracleComp.run_interpret_map_state (slottedHandler P ι z)
      (e2ibsIdealHandler P ι z) SlottedState.toIdeal (slottedHandler_map_toIdeal P ι z)
      (A.forge (fun i => z i • P) c) ⟨[], [], none, [], [], [], [], false⟩
    dsimp only [SlottedState.toIdeal] at hmap
    rw [← hmap, PMF.bind_map]
    simp only [idealGetUserScalar_eq_map, PMF.bind_map]
    rfl
  rw [e2ibsIdealEufCmaGame_eq_bind]
  have hswap :
      ((PMF.uniformOfFintype (Fin t → ZMod p)).bind fun z =>
        (PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
        (PMF.uniformOfFintype (ZMod p)).bind fun uStar =>
        A.coins.bind fun c =>
          ((interpret (targetFullHandler P ι Qs z idxStar uStar)
            (A.forge (fun i => z i • P) c)).run ⟨[], [], none, [], [], [], [], false⟩).bind
            (finishTarget P ι Qs z idxStar uStar false)) true =
      ((PMF.uniformOfFintype (Fin t → ZMod p)).bind fun z =>
        A.coins.bind fun c =>
          (PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
          (PMF.uniformOfFintype (ZMod p)).bind fun uStar =>
            ((interpret (targetFullHandler P ι Qs z idxStar uStar)
              (A.forge (fun i => z i • P) c)).run ⟨[], [], none, [], [], [], [], false⟩).bind
              (finishTarget P ι Qs z idxStar uStar false)) true := by
    congr 1
    refine congrArg (PMF.bind _) (funext fun z => ?_)
    have h1 :
        ((PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
          (PMF.uniformOfFintype (ZMod p)).bind fun uStar =>
          A.coins.bind fun c =>
            ((interpret (targetFullHandler P ι Qs z idxStar uStar)
              (A.forge (fun i => z i • P) c)).run ⟨[], [], none, [], [], [], [], false⟩).bind
              (finishTarget P ι Qs z idxStar uStar false)) =
        ((PMF.uniformOfFintype (Fin (Qs + 1))).bind fun idxStar =>
          A.coins.bind fun c =>
          (PMF.uniformOfFintype (ZMod p)).bind fun uStar =>
            ((interpret (targetFullHandler P ι Qs z idxStar uStar)
              (A.forge (fun i => z i • P) c)).run ⟨[], [], none, [], [], [], [], false⟩).bind
              (finishTarget P ι Qs z idxStar uStar false)) :=
      congrArg (PMF.bind _) (funext fun idxStar => PMF.bind_comm _ _ _)
    rw [h1, PMF.bind_comm]
  rw [hswap]
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [← mul_assoc, mul_comm (((Qs + 1 : ℕ) : ℝ≥0∞)), mul_assoc]
  congr 1
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c => ?_
  rw [← mul_assoc, mul_comm (((Qs + 1 : ℕ) : ℝ≥0∞)), mul_assoc]
  congr 1
  rw [hinner z c, ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero Qs))
    (ENNReal.natCast_ne_top _), one_mul]

/-! ## Semantic API Lemmas -/

/-- Formula for `userSlot` in terms of `List.idxOf`. -/
theorem userSlot_eq_dite {ID : Type} [DecidableEq ID]
    (signUsers : List ID) (Qs : ℕ) (u : ID) :
    userSlot signUsers Qs u =
      if h : u ∈ signUsers ∧ signUsers.idxOf u < Qs then
        ⟨signUsers.idxOf u, Nat.lt_succ_of_lt h.2⟩
      else
        ⟨Qs, Nat.lt_succ_self Qs⟩ := rfl

/-- Cache-hit equation for `detLookupH1`. -/
theorem detLookupH1_of_lookup_some {t k : ℕ} {G ID : Type} [DecidableEq G] [DecidableEq ID]
    {q₁ : ID × G} {h1Val d : Fin k → Fin t} {cache : List ((ID × G) × (Fin k → Fin t))}
    (hl : cache.lookup q₁ = some d) :
    detLookupH1 q₁ h1Val cache = (d, cache) := by
  unfold detLookupH1; rw [hl]

/-- Cache-miss equation for `detLookupH1`. -/
theorem detLookupH1_of_lookup_none {t k : ℕ} {G ID : Type} [DecidableEq G] [DecidableEq ID]
    {q₁ : ID × G} {h1Val : Fin k → Fin t} {cache : List ((ID × G) × (Fin k → Fin t))}
    (hl : cache.lookup q₁ = none) :
    detLookupH1 q₁ h1Val cache = (h1Val, (q₁, h1Val) :: cache) := by
  unfold detLookupH1; rw [hl]

/-- Match characterization of `detLookupH1`. -/
theorem detLookupH1_eq_match {t k : ℕ} {G ID : Type} [DecidableEq G] [DecidableEq ID]
    (q₁ : ID × G) (h1Val : Fin k → Fin t) (cache : List ((ID × G) × (Fin k → Fin t))) :
    detLookupH1 q₁ h1Val cache =
      match cache.lookup q₁ with
      | some d => (d, cache)
      | none => (h1Val, (q₁, h1Val) :: cache) := rfl

/-- Corruption query behavior of `targetFullHandler`. -/
theorem targetFullHandler_corrupt {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p) (u : ID) (st : SlottedState p t k G ID Msg Ch) :
    targetFullHandler P ι Qs z idxStar uStar (.corrupt u) st =
      if st.targetUser = some u then
        (ROMSignature.oracle (Fin k → Fin t) (u, uStar • P) st.h1Cache).bind fun (idx, c₁') =>
          PMF.pure ((e2ibsSecKeySum z idx + uStar, uStar • P),
            { st with h1Cache := c₁', corrupted := u :: st.corrupted, hitTarget := true })
      else
        (ROMSignature.oracle (ZMod p) u st.uTable).bind fun (uVal, uTable') =>
          (ROMSignature.oracle (Fin k → Fin t) (u, uVal • P) st.h1Cache).bind fun (idx, c₁') =>
            PMF.pure ((e2ibsSecKeySum z idx + uVal, uVal • P),
              { st with uTable := uTable', h1Cache := c₁', corrupted := u :: st.corrupted }) := rfl

/-- Signing query behavior of `targetFullHandler`. -/
theorem targetFullHandler_sign {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p) (m : Msg) (u : ID) (st : SlottedState p t k G ID Msg Ch) :
    targetFullHandler P ι Qs z idxStar uStar (.sign m u) st =
      if st.targetUser = some u then
        (ROMSignature.oracle (Fin k → Fin t) (u, uStar • P) st.h1Cache).bind fun (idx, c₁') =>
          (PMF.uniformOfFintype (ZMod p)).bind fun r =>
            (ROMSignature.oracle Ch (m, r • P) st.h2Cache).bind fun (h, c₂') =>
              PMF.pure (((r - ι h * (e2ibsSecKeySum z idx + uStar), h), uStar • P),
                { st with h1Cache := c₁', h2Cache := c₂', signed := (u, m) :: st.signed })
      else
        match st.uTable.lookup u with
        | some uVal =>
          (ROMSignature.oracle (Fin k → Fin t) (u, uVal • P) st.h1Cache).bind fun (idx, c₁') =>
            (PMF.uniformOfFintype (ZMod p)).bind fun r =>
              (ROMSignature.oracle Ch (m, r • P) st.h2Cache).bind fun (h, c₂') =>
                PMF.pure (((r - ι h * (e2ibsSecKeySum z idx + uVal), h), uVal • P),
                  { st with h1Cache := c₁', h2Cache := c₂', signed := (u, m) :: st.signed })
        | none =>
          if st.signUsers.length = idxStar.val then
            (ROMSignature.oracle (Fin k → Fin t) (u, uStar • P) st.h1Cache).bind fun (idx, c₁') =>
              (PMF.uniformOfFintype (ZMod p)).bind fun r =>
                (ROMSignature.oracle Ch (m, r • P) st.h2Cache).bind fun (h, c₂') =>
                  PMF.pure (((r - ι h * (e2ibsSecKeySum z idx + uStar), h), uStar • P),
                    { st with
                      signUsers := st.signUsers ++ [u]
                      targetUser := some u
                      h1Cache := c₁'
                      h2Cache := c₂'
                      signed := (u, m) :: st.signed })
          else
            (PMF.uniformOfFintype (ZMod p)).bind fun uVal =>
              (ROMSignature.oracle (Fin k → Fin t) (u, uVal • P) st.h1Cache).bind fun (idx, c₁') =>
                (PMF.uniformOfFintype (ZMod p)).bind fun r =>
                  (ROMSignature.oracle Ch (m, r • P) st.h2Cache).bind fun (h, c₂') =>
                    PMF.pure (((r - ι h * (e2ibsSecKeySum z idx + uVal), h), uVal • P),
                      { st with
                        uTable := (u, uVal) :: st.uTable
                        signUsers := st.signUsers ++ [u]
                        h1Cache := c₁'
                        h2Cache := c₂'
                        signed := (u, m) :: st.signed }) := rfl

/-- `H₁` query behavior of `targetFullHandler`. -/
theorem targetFullHandler_hash1 {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p) (q₁ : ID × G) (st : SlottedState p t k G ID Msg Ch) :
    targetFullHandler P ι Qs z idxStar uStar (.hash1 q₁) st =
      (ROMSignature.oracle (Fin k → Fin t) q₁ st.h1Cache).map fun p =>
        (p.1, { st with h1Cache := p.2 }) := rfl

/-- `H₂` query behavior of `targetFullHandler`. -/
theorem targetFullHandler_hash2 {p t k : ℕ} [NeZero p] [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p) (q₂ : Msg × G) (st : SlottedState p t k G ID Msg Ch) :
    targetFullHandler P ι Qs z idxStar uStar (.hash2 q₂) st =
      (ROMSignature.oracle Ch q₂ st.h2Cache).map fun p =>
        (p.1, { st with h2Cache := p.2 }) := rfl

/-- Bind characterization of `finishTarget`. -/
theorem finishTarget_eq_bind {p t k : ℕ} [NeZero t]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq ID] [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (Qs : ℕ) (z : Fin t → ZMod p) (idxStar : Fin (Qs + 1))
    (uStar : ZMod p) (checkNoHit : Bool)
    (res : (ID × Msg × (ZMod p × Ch)) × SlottedState p t k G ID Msg Ch) :
    finishTarget P ι Qs z idxStar uStar checkNoHit res =
      (ROMSignature.oracle (Fin k → Fin t) (res.1.1, uStar • P) res.2.h1Cache).bind
        fun (idxH1, _) =>
        (ROMSignature.oracle Ch (res.1.2.1, res.1.2.2.1 • P +
          ι res.1.2.2.2 • e2ibsEffectivePK (fun i => z i • P) idxH1 (uStar • P))
          res.2.h2Cache).bind fun (h', _) =>
          PMF.pure (decide (res.1.2.2.2 = h') &&
            !res.2.corrupted.contains res.1.1 && !res.2.signed.contains (res.1.1, res.1.2.1) &&
            decide (userSlot res.2.signUsers Qs res.1.1 = idxStar) &&
            (!checkNoHit || !res.2.hitTarget)) := rfl

end Papers.arxiv_2502_04915
