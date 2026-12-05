module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07650.MarkedCountingHelpers
public import Papers.arxiv_2511_07650.PointProcessQueue

import Mathlib.MeasureTheory.Function.Floor

/-!
# Finite-Buffer FIFO Loss Queue Discrete-Event Simulator and Invariants

Constructs the pathwise discrete-event FIFO dynamics for the finite-buffer
$M_t/G/\text{cap}/(\text{cap}+\text{buf})$ loss queue with general initial occupancy
(`arXiv:2511.07650v2`, Section 4.2 and Proposition 4.2):

- Customer identifiers `BufCust`, provenance `ActiveKind`, departure records `FBDepRec`, and
  simulator state `FBState`.
- Step function `fbStepUntil`, horizon-bounded simulator `fbRunSteps`, right-continuous state
  `fbStateAt`, and left-limit state `fbStateLt`.
- Pathwise capacity invariants (`0 ≤ S_t ≤ cap`, `0 ≤ Q_t ≤ buf`, `Q_t * (cap - S_t) = 0`) and
  step-machine preservation (`fbStepUntil_inv`, `fbRunSteps_inv`, `fbState_capacity_inv`).

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_07650

section DiscreteEventTypes

/-- Identifier of a customer who may enter the finite-buffer queue before entering service:
either an initial buffer customer `.init r` or an external arrival `.arr i`. -/
inductive BufCust : Type
  | init (r : ℕ)
  | arr (i : ℕ)
  deriving DecidableEq, Repr

instance : Countable BufCust := by
  let f : BufCust → ℕ ⊕ ℕ
    | .init r => Sum.inl r
    | .arr i => Sum.inr i
  refine Function.Injective.countable (f := f) fun a b h ↦ by
    cases a <;> cases b <;> simp_all [f]

/-- Service requirement lookup for a `BufCust`. -/
def custSvc (V0buf V : ℕ → ℝ) : BufCust → ℝ
  | .init r => V0buf r
  | .arr i => V i

theorem custSvc_init (V0buf V : ℕ → ℝ) (r : ℕ) : custSvc V0buf V (.init r) = V0buf r := rfl

theorem custSvc_arr (V0buf V : ℕ → ℝ) (i : ℕ) : custSvc V0buf V (.arr i) = V i := rfl

theorem custSvc_def (V0buf V : ℕ → ℝ) (c : BufCust) :
    custSvc V0buf V c = match c with | .init r => V0buf r | .arr i => V i := by
  cases c <;> rfl

/-- Provenance of a customer currently occupying a server. -/
inductive ActiveKind : Type
  | init
  | direct
  | promoted
  deriving DecidableEq, Repr

/-- Log record of a single departure event from service. -/
structure FBDepRec where
  /-- Departure time. -/
  time : ℝ
  /-- Provenance of the departing customer. -/
  kind : ActiveKind
  /-- Whether a waiting buffer customer was promoted upon this departure. -/
  prom : Bool
  /-- Identifier of the promoted customer, if `prom = true`. -/
  promCust : Option BufCust
  /-- Service requirement of the promoted customer (`0` if `prom = false`). -/
  promSvc : ℝ
  deriving DecidableEq

/-- State of the finite-buffer discrete-event FIFO queue simulator. -/
structure FBState where
  /-- Scheduled departure times and provenances of customers currently in service. -/
  active : List (ℝ × ActiveKind)
  /-- FIFO list of customers currently waiting in the buffer. -/
  waiting : List BufCust
  /-- Index of the next external arrival to consider. -/
  nextArr : ℕ
  /-- Cumulative departures of initially-in-service customers. -/
  initDep : ℕ
  /-- Cumulative departures of directly-admitted customers. -/
  directDep : ℕ
  /-- Cumulative departures of buffer-promoted customers. -/
  promDep : ℕ
  /-- Arrival indices and times of directly admitted arrivals. -/
  directAdm : List (ℕ × ℝ)
  /-- Arrival indices and times of buffer-admitted arrivals. -/
  bufAdm : List (ℕ × ℝ)
  /-- Arrival indices and times of blocked arrivals. -/
  blocked : List (ℕ × ℝ)
  /-- Reverse-chronological log of departure events. -/
  depLog : List FBDepRec

/-- Initial state at time `0` for `cap` servers and `N0` initial customers with remaining
in-service times `V0srv`. -/
def fbInitState (cap N0 : ℕ) (V0srv : ℕ → ℝ) : FBState where
  active := (List.range (min N0 cap)).map fun k ↦ (V0srv k, .init)
  waiting := (List.range (N0 - cap)).map BufCust.init
  nextArr := 0
  initDep := 0
  directDep := 0
  promDep := 0
  directAdm := []
  bufAdm := []
  blocked := []
  depLog := []

theorem fbInitState_def (cap N0 : ℕ) (V0srv : ℕ → ℝ) :
    fbInitState cap N0 V0srv =
      { active := (List.range (min N0 cap)).map fun k ↦ (V0srv k, .init)
        waiting := (List.range (N0 - cap)).map BufCust.init
        nextArr := 0, initDep := 0, directDep := 0, promDep := 0
        directAdm := [], bufAdm := [], blocked := [], depLog := [] } := rfl

end DiscreteEventTypes

section StepSimulator

/-- Structurally recursive extraction of the earliest-departing entry from `active`. -/
def extractMinEntry {α : Type*} : List (ℝ × α) → Option ((ℝ × α) × List (ℝ × α))
  | [] => none
  | [x] => some (x, [])
  | x :: xs =>
    match extractMinEntry xs with
    | none => some (x, [])
    | some (m, rest) => if x.1 ≤ m.1 then some (x, m :: rest) else some (m, x :: rest)

@[simp]
theorem extractMinEntry_nil {α : Type*} : extractMinEntry ([] : List (ℝ × α)) = none := rfl

@[simp]
theorem extractMinEntry_singleton {α : Type*} (x : ℝ × α) :
    extractMinEntry [x] = some (x, []) := rfl

@[simp]
theorem extractMinEntry_cons_cons {α : Type*} (x y : ℝ × α) (ys : List (ℝ × α)) :
    extractMinEntry (x :: y :: ys) =
      match extractMinEntry (y :: ys) with
      | none => some (x, [])
      | some (m, rest) => if x.1 ≤ m.1 then some (x, m :: rest) else some (m, x :: rest) := by
  simp only [extractMinEntry]

theorem extractMinEntry_none_iff {α : Type*} (l : List (ℝ × α)) :
    extractMinEntry l = none ↔ l = [] := by
  cases l with
  | nil => simp [extractMinEntry]
  | cons x xs =>
    cases xs with
    | nil => simp [extractMinEntry]
    | cons y ys =>
      simp only [extractMinEntry]
      cases h : extractMinEntry (y :: ys) with
      | none => simp
      | some p =>
        rcases p with ⟨m, rest⟩
        dsimp only
        split_ifs <;> simp

theorem extractMinEntry_perm {α : Type*} :
    ∀ {l : List (ℝ × α)} {m : ℝ × α} {rest : List (ℝ × α)},
      extractMinEntry l = some (m, rest) → l.Perm (m :: rest)
  | [], _, _, h => by simp [extractMinEntry] at h
  | [x], m, rest, h => by
    simp only [extractMinEntry, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact .refl _
  | x :: y :: ys, m, rest, h => by
    simp only [extractMinEntry] at h
    cases hrec : extractMinEntry (y :: ys) with
    | none =>
      have hnil := (extractMinEntry_none_iff (y :: ys)).mp hrec
      simp at hnil
    | some p =>
      rcases p with ⟨m', rest'⟩
      rw [hrec] at h
      dsimp only at h
      have ih := extractMinEntry_perm hrec
      split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl⟩
      · exact .cons _ ih
      · exact (List.Perm.cons _ ih).trans (List.Perm.swap _ _ _)

theorem extractMinEntry_min {α : Type*} :
    ∀ {l : List (ℝ × α)} {m : ℝ × α} {rest : List (ℝ × α)},
      extractMinEntry l = some (m, rest) → ∀ z ∈ l, m.1 ≤ z.1
  | [], _, _, h => by simp [extractMinEntry] at h
  | [x], m, rest, h => by
    simp only [extractMinEntry, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    intro z hz; simp only [List.mem_singleton] at hz; rw [hz]
  | x :: y :: ys, m, rest, h => by
    simp only [extractMinEntry] at h
    cases hrec : extractMinEntry (y :: ys) with
    | none =>
      have hnil := (extractMinEntry_none_iff (y :: ys)).mp hrec
      simp at hnil
    | some p =>
      rcases p with ⟨m', rest'⟩
      rw [hrec] at h
      dsimp only at h
      have ih := extractMinEntry_min hrec
      split_ifs at h with hle <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl⟩ <;> intro z hz <;> rcases List.mem_cons.mp hz with rfl | hzs
      · exact le_rfl
      · exact hle.trans (ih z hzs)
      · exact le_of_not_ge hle
      · exact ih z hzs

/-- Cutoff comparison predicate: `x < b` when `strict = true` and `x ≤ b` when `strict = false`. -/
def fbCmp (strict : Bool) (x b : ℝ) : Bool :=
  if strict then decide (x < b) else decide (x ≤ b)

theorem fbCmp_def (strict : Bool) (x b : ℝ) :
    fbCmp strict x b = if strict then decide (x < b) else decide (x ≤ b) := rfl

theorem fbCmp_false (x b : ℝ) : fbCmp false x b = decide (x ≤ b) := rfl

theorem fbCmp_true (x b : ℝ) : fbCmp true x b = decide (x < b) := rfl

/-- Process a single departure step `(d, kind)`. -/
def fbDoDeparture (V0buf V : ℕ → ℝ) (st : FBState) (d : ℝ) (kind : ActiveKind)
    (rest : List (ℝ × ActiveKind)) : FBState :=
  let initDep' := st.initDep + if kind = .init then 1 else 0
  let directDep' := st.directDep + if kind = .direct then 1 else 0
  let promDep' := st.promDep + if kind = .promoted then 1 else 0
  match st.waiting with
  | [] =>
    { st with
      active := rest, initDep := initDep', directDep := directDep', promDep := promDep',
      depLog := ⟨d, kind, false, none, 0⟩ :: st.depLog }
  | c :: cs =>
    let v := custSvc V0buf V c
    { st with
      active := (d + v, .promoted) :: rest, waiting := cs, initDep := initDep',
      directDep := directDep', promDep := promDep',
      depLog := ⟨d, kind, true, some c, v⟩ :: st.depLog }

theorem fbDoDeparture_def (V0buf V : ℕ → ℝ) (st : FBState) (d : ℝ) (kind : ActiveKind)
    (rest : List (ℝ × ActiveKind)) :
    fbDoDeparture V0buf V st d kind rest =
      let initDep' := st.initDep + if kind = .init then 1 else 0
      let directDep' := st.directDep + if kind = .direct then 1 else 0
      let promDep' := st.promDep + if kind = .promoted then 1 else 0
      match st.waiting with
      | [] =>
        { st with
          active := rest, initDep := initDep', directDep := directDep', promDep := promDep',
          depLog := ⟨d, kind, false, none, 0⟩ :: st.depLog }
      | c :: cs =>
        let v := custSvc V0buf V c
        { st with
          active := (d + v, .promoted) :: rest, waiting := cs, initDep := initDep',
          directDep := directDep', promDep := promDep',
          depLog := ⟨d, kind, true, some c, v⟩ :: st.depLog } := rfl

theorem fbDoDeparture_nil (V0buf V : ℕ → ℝ) (st : FBState) (d : ℝ) (kind : ActiveKind)
    (rest : List (ℝ × ActiveKind)) (hw : st.waiting = []) :
    fbDoDeparture V0buf V st d kind rest =
      { st with
        active := rest
        initDep := st.initDep + if kind = .init then 1 else 0
        directDep := st.directDep + if kind = .direct then 1 else 0
        promDep := st.promDep + if kind = .promoted then 1 else 0
        depLog := ⟨d, kind, false, none, 0⟩ :: st.depLog } := by
  rcases st with ⟨a, w, na, idp, ddp, pdp, da, ba, bl, dl⟩
  simp only at hw; subst hw; rfl

theorem fbDoDeparture_cons (V0buf V : ℕ → ℝ) (st : FBState) (d : ℝ) (kind : ActiveKind)
    (rest : List (ℝ × ActiveKind)) (c : BufCust) (cs : List BufCust) (hw : st.waiting = c :: cs) :
    fbDoDeparture V0buf V st d kind rest =
      { st with
        active := (d + custSvc V0buf V c, .promoted) :: rest
        waiting := cs
        initDep := st.initDep + if kind = .init then 1 else 0
        directDep := st.directDep + if kind = .direct then 1 else 0
        promDep := st.promDep + if kind = .promoted then 1 else 0
        depLog := ⟨d, kind, true, some c, custSvc V0buf V c⟩ :: st.depLog } := by
  rcases st with ⟨a, w, na, idp, ddp, pdp, da, ba, bl, dl⟩
  simp only at hw; subst hw; rfl

/-- Process a single arrival `i = st.nextArr` at time `ta`. -/
def fbDoArrival (cap buf : ℕ) (V : ℕ → ℝ) (st : FBState) (ta : ℝ) : FBState :=
  let i := st.nextArr
  if st.active.length < cap then
    { st with
      active := (ta + V i, .direct) :: st.active, nextArr := i + 1,
      directAdm := (i, ta) :: st.directAdm }
  else if st.waiting.length < buf then
    { st with
      waiting := st.waiting ++ [.arr i], nextArr := i + 1,
      bufAdm := (i, ta) :: st.bufAdm }
  else
    { st with nextArr := i + 1, blocked := (i, ta) :: st.blocked }

theorem fbDoArrival_def (cap buf : ℕ) (V : ℕ → ℝ) (st : FBState) (ta : ℝ) :
    fbDoArrival cap buf V st ta =
      if st.active.length < cap then
        { st with
          active := (ta + V st.nextArr, .direct) :: st.active, nextArr := st.nextArr + 1,
          directAdm := (st.nextArr, ta) :: st.directAdm }
      else if st.waiting.length < buf then
        { st with
          waiting := st.waiting ++ [.arr st.nextArr], nextArr := st.nextArr + 1,
          bufAdm := (st.nextArr, ta) :: st.bufAdm }
      else
        { st with nextArr := st.nextArr + 1, blocked := (st.nextArr, ta) :: st.blocked } := rfl

theorem fbDoArrival_nextArr (cap buf : ℕ) (V : ℕ → ℝ) (st : FBState) (ta : ℝ) :
    (fbDoArrival cap buf V st ta).nextArr = st.nextArr + 1 := by
  simp only [fbDoArrival]; split_ifs <;> rfl

theorem fbDoArrival_depLog (cap buf : ℕ) (V : ℕ → ℝ) (st : FBState) (ta : ℝ) :
    (fbDoArrival cap buf V st ta).depLog = st.depLog := by
  simp only [fbDoArrival]; split_ifs <;> rfl

/-- Execute one discrete-event step if the next event satisfies `fbCmp strict eventTime bound`.
Arrivals take precedence over simultaneous departures (`d < ta`) so `S_{T_i-}` precedes a
tied departure. -/
def fbStepUntil (cap buf : ℕ) (V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (strict : Bool) (bound : ℝ) (st : FBState) : FBState :=
  let depOpt := extractMinEntry st.active
  let arrOpt := if countingJumpTime μ st.nextArr = ∞ then none
    else some (countingJumpTime μ st.nextArr).toReal
  match depOpt, arrOpt with
  | none, none => st
  | some (m, rest), none =>
    if fbCmp strict m.1 bound then fbDoDeparture V0buf V st m.1 m.2 rest else st
  | none, some ta =>
    if fbCmp strict ta bound then fbDoArrival cap buf V st ta else st
  | some (m, rest), some ta =>
    if m.1 < ta then
      if fbCmp strict m.1 bound then fbDoDeparture V0buf V st m.1 m.2 rest else st
    else
      if fbCmp strict ta bound then fbDoArrival cap buf V st ta else st

theorem fbStepUntil_def (cap buf : ℕ) (V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (strict : Bool) (bound : ℝ) (st : FBState) :
    fbStepUntil cap buf V0buf μ V strict bound st =
      let depOpt := extractMinEntry st.active
      let arrOpt := if countingJumpTime μ st.nextArr = ∞ then none
        else some (countingJumpTime μ st.nextArr).toReal
      match depOpt, arrOpt with
      | none, none => st
      | some (m, rest), none =>
        if fbCmp strict m.1 bound then fbDoDeparture V0buf V st m.1 m.2 rest else st
      | none, some ta =>
        if fbCmp strict ta bound then fbDoArrival cap buf V st ta else st
      | some (m, rest), some ta =>
        if m.1 < ta then
          if fbCmp strict m.1 bound then fbDoDeparture V0buf V st m.1 m.2 rest else st
        else
          if fbCmp strict ta bound then fbDoArrival cap buf V st ta else st := rfl

/-- True iff `fbStepUntil` makes no transition because no pending event satisfies `fbCmp`. -/
def fbStepIsDone (μ : Measure ℝ) (strict : Bool) (bound : ℝ) (st : FBState) : Bool :=
  let depOpt := extractMinEntry st.active
  let arrOpt := if countingJumpTime μ st.nextArr = ∞ then none
    else some (countingJumpTime μ st.nextArr).toReal
  match depOpt, arrOpt with
  | none, none => true
  | some (m, _), none => !fbCmp strict m.1 bound
  | none, some ta => !fbCmp strict ta bound
  | some (m, _), some ta =>
    if m.1 < ta then !fbCmp strict m.1 bound else !fbCmp strict ta bound

theorem fbStepIsDone_def (μ : Measure ℝ) (strict : Bool) (bound : ℝ) (st : FBState) :
    fbStepIsDone μ strict bound st =
      let depOpt := extractMinEntry st.active
      let arrOpt := if countingJumpTime μ st.nextArr = ∞ then none
        else some (countingJumpTime μ st.nextArr).toReal
      match depOpt, arrOpt with
      | none, none => true
      | some (m, _), none => !fbCmp strict m.1 bound
      | none, some ta => !fbCmp strict ta bound
      | some (m, _), some ta =>
        if m.1 < ta then !fbCmp strict m.1 bound else !fbCmp strict ta bound := rfl

/-- Iterate `fbStepUntil` for `steps` steps starting from `fbInitState`. -/
def fbRunSteps (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (strict : Bool) (bound : ℝ) : ℕ → FBState
  | 0 => fbInitState cap N0 V0srv
  | k + 1 => fbStepUntil cap buf V0buf μ V strict bound
      (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k)

theorem fbRunSteps_zero (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (strict : Bool) (bound : ℝ) :
    fbRunSteps cap buf N0 V0srv V0buf μ V strict bound 0 = fbInitState cap N0 V0srv := rfl

theorem fbRunSteps_succ (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (strict : Bool) (bound : ℝ) (k : ℕ) :
    fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (k + 1) =
      fbStepUntil cap buf V0buf μ V strict bound
        (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) := rfl

/-- Step fuel guaranteed to exhaust all events up to time `max t 0`. -/
def fbFuel (N0 : ℕ) (μ : Measure ℝ) (t : ℝ) : ℕ :=
  2 * ⌊μ.real (Ioc 0 (max t 0))⌋₊ + N0

theorem fbFuel_def (N0 : ℕ) (μ : Measure ℝ) (t : ℝ) :
    fbFuel N0 μ t = 2 * ⌊μ.real (Ioc 0 (max t 0))⌋₊ + N0 := rfl

/-- Right-continuous discrete-event state at time `t` (`events ≤ t`). -/
def fbStateAt (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : FBState :=
  fbRunSteps cap buf N0 V0srv V0buf μ V false t (fbFuel N0 μ t)

theorem fbStateAt_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) :
    fbStateAt cap buf N0 V0srv V0buf μ V t =
      fbRunSteps cap buf N0 V0srv V0buf μ V false t (fbFuel N0 μ t) := rfl

/-- Left-limit discrete-event state at time `t` (`events < t`). -/
def fbStateLt (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : FBState :=
  fbRunSteps cap buf N0 V0srv V0buf μ V true t (fbFuel N0 μ t)

theorem fbStateLt_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) :
    fbStateLt cap buf N0 V0srv V0buf μ V t =
      fbRunSteps cap buf N0 V0srv V0buf μ V true t (fbFuel N0 μ t) := rfl

/-- Number of customers in service `S_t`. -/
def fbSrvCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  (fbStateAt cap buf N0 V0srv V0buf μ V t).active.length

theorem fbSrvCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) :
    fbSrvCount cap buf N0 V0srv V0buf μ V t =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).active.length := rfl

/-- Number of customers waiting in buffer `Q_t`. -/
def fbBufCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  (fbStateAt cap buf N0 V0srv V0buf μ V t).waiting.length

theorem fbBufCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) :
    fbBufCount cap buf N0 V0srv V0buf μ V t =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).waiting.length := rfl

/-- Left-limit number of customers in service `S_{t-}`. -/
def fbSrvLeftCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  (fbStateLt cap buf N0 V0srv V0buf μ V t).active.length

theorem fbSrvLeftCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) :
    fbSrvLeftCount cap buf N0 V0srv V0buf μ V t =
      (fbStateLt cap buf N0 V0srv V0buf μ V t).active.length := rfl

/-- Left-limit number of customers waiting in buffer `Q_{t-}`. -/
def fbBufLeftCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  (fbStateLt cap buf N0 V0srv V0buf μ V t).waiting.length

theorem fbBufLeftCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) :
    fbBufLeftCount cap buf N0 V0srv V0buf μ V t =
      (fbStateLt cap buf N0 V0srv V0buf μ V t).waiting.length := rfl

/-- Cumulative departures `D_t` by time `t`. -/
def fbDepCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  (fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.length

theorem fbDepCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) :
    fbDepCount cap buf N0 V0srv V0buf μ V t =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.length := rfl

/-- Cumulative buffer-to-service promotions `\widehat{D}_t` by time `t`. -/
def fbPromCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  ((fbStateAt cap buf N0 V0srv V0buf μ V t).depLog).countP (·.prom)

theorem fbPromCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) :
    fbPromCount cap buf N0 V0srv V0buf μ V t =
      ((fbStateAt cap buf N0 V0srv V0buf μ V t).depLog).countP (·.prom) := rfl

/-- Cumulative arrivals directly admitted to service in `(0, t]`. -/
def fbDirectAdmCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  (fbStateAt cap buf N0 V0srv V0buf μ V t).directAdm.length

theorem fbDirectAdmCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) :
    fbDirectAdmCount cap buf N0 V0srv V0buf μ V t =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).directAdm.length := rfl

/-- Cumulative arrivals admitted to the buffer in `(0, t]`. -/
def fbBufAdmCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  (fbStateAt cap buf N0 V0srv V0buf μ V t).bufAdm.length

theorem fbBufAdmCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) :
    fbBufAdmCount cap buf N0 V0srv V0buf μ V t =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).bufAdm.length := rfl

/-- Cumulative blocked arrivals in `(0, t]`. -/
def fbBlockedCount (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  (fbStateAt cap buf N0 V0srv V0buf μ V t).blocked.length

theorem fbBlockedCount_def (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) :
    fbBlockedCount cap buf N0 V0srv V0buf μ V t =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).blocked.length := rfl

end StepSimulator

section StepSpecAndInvariants

/-- Monotonicity of `fbCmp` in its left argument. -/
theorem fbCmp_mono_left {strict : Bool} {b x y : ℝ} (hxy : x ≤ y) :
    fbCmp strict y b = true → fbCmp strict x b = true := by
  cases strict <;> simp only [fbCmp, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  · exact le_trans hxy
  · exact lt_of_le_of_lt hxy

/-- Equivalent characterization of `fbStepIsDone`. -/
theorem fbStepIsDone_iff {μ : Measure ℝ} {strict : Bool} {bound : ℝ} {st : FBState} :
    fbStepIsDone μ strict bound st = true ↔
      (∀ p ∈ st.active, fbCmp strict p.1 bound = false) ∧
        (countingJumpTime μ st.nextArr ≠ ∞ →
          fbCmp strict (countingJumpTime μ st.nextArr).toReal bound = false) := by
  simp only [fbStepIsDone]
  cases hdep : extractMinEntry st.active with
  | none =>
    have hnil : st.active = [] := (extractMinEntry_none_iff _).mp hdep
    cases harr : countingJumpTime μ st.nextArr with
    | top => simp [hnil]
    | coe x => simp [hnil]
  | some p =>
    rcases p with ⟨m, rest⟩
    have hm_min := extractMinEntry_min hdep
    have hm_mem : m ∈ st.active := (extractMinEntry_perm hdep).symm.subset (by simp)
    cases harr : countingJumpTime μ st.nextArr with
    | top =>
      simp only [↓reduceIte, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
      cases hcm : fbCmp strict m.1 bound
      · simp only [Bool.not_false, true_iff]
        intro q hq; by_contra hq_tr; simp only [Bool.not_eq_false] at hq_tr
        exact Bool.false_ne_true (hcm ▸ fbCmp_mono_left (hm_min q hq) hq_tr)
      · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
        intro h; exact Bool.false_ne_true ((h m hm_mem).symm.trans hcm)
    | coe x =>
      simp only [ENNReal.coe_ne_top, ↓reduceIte, ne_eq, not_false_eq_true, ENNReal.coe_toReal,
        forall_true_left]
      split_ifs with hlt
      · cases hcm : fbCmp strict m.1 bound
        · simp only [Bool.not_false, true_iff]
          refine ⟨fun q hq ↦ ?_, ?_⟩ <;> by_contra htr <;>
            simp only [Bool.not_eq_false] at htr
          · exact Bool.false_ne_true (hcm ▸ fbCmp_mono_left (hm_min q hq) htr)
          · exact Bool.false_ne_true (hcm ▸ fbCmp_mono_left hlt.le htr)
        · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
          intro h; exact Bool.false_ne_true ((h.1 m hm_mem).symm.trans hcm)
      · cases hcx : fbCmp strict (x : ℝ) bound
        · simp only [Bool.not_false, true_iff]
          refine ⟨fun q hq ↦ ?_, trivial⟩
          by_contra htr; simp only [Bool.not_eq_false] at htr
          exact Bool.false_ne_true (hcx ▸ fbCmp_mono_left ((not_lt.mp hlt).trans (hm_min q hq)) htr)
        · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
          intro h; exact Bool.false_ne_true h.2.symm

/-- Three-way structural decomposition of `fbStepUntil` (idle, departure, or arrival). -/
theorem fbStepUntil_cases {cap buf : ℕ} {V0buf : ℕ → ℝ} {μ : Measure ℝ} {V : ℕ → ℝ}
    {strict : Bool} {bound : ℝ} {st : FBState} :
    (fbStepIsDone μ strict bound st = true ∧
        fbStepUntil cap buf V0buf μ V strict bound st = st) ∨
      (∃ m rest, extractMinEntry st.active = some (m, rest) ∧
        fbCmp strict m.1 bound = true ∧
        (countingJumpTime μ st.nextArr ≠ ∞ →
          m.1 < (countingJumpTime μ st.nextArr).toReal) ∧
        fbStepUntil cap buf V0buf μ V strict bound st =
          fbDoDeparture V0buf V st m.1 m.2 rest) ∨
      (∃ ta, countingJumpTime μ st.nextArr ≠ ∞ ∧
        (countingJumpTime μ st.nextArr).toReal = ta ∧
        fbCmp strict ta bound = true ∧
        (∀ m rest, extractMinEntry st.active = some (m, rest) → ta ≤ m.1) ∧
        fbStepUntil cap buf V0buf μ V strict bound st = fbDoArrival cap buf V st ta) := by
  simp only [fbStepUntil, fbStepIsDone]
  cases hdep : extractMinEntry st.active with
  | none =>
    cases harr : countingJumpTime μ st.nextArr with
    | top => exact Or.inl ⟨rfl, rfl⟩
    | coe x =>
      by_cases hc : fbCmp strict (x : ℝ) bound = true
      · exact Or.inr (Or.inr ⟨(x : ℝ), by simp, by simp, hc,
          fun _ _ h ↦ by simp at h, by simp [hc]⟩)
      · have hcf : fbCmp strict (x : ℝ) bound = false := Bool.eq_false_iff.mpr hc
        exact Or.inl ⟨by simp [hcf], by simp [hcf]⟩
  | some p =>
    rcases p with ⟨m, rest⟩
    cases harr : countingJumpTime μ st.nextArr with
    | top =>
      by_cases hc : fbCmp strict m.1 bound = true
      · exact Or.inr (Or.inl ⟨m, rest, rfl, hc, fun h ↦ absurd rfl h, by simp [hc]⟩)
      · have hcf : fbCmp strict m.1 bound = false := Bool.eq_false_iff.mpr hc
        exact Or.inl ⟨by simp [hcf], by simp [hcf]⟩
    | coe x =>
      simp only [ENNReal.coe_ne_top, ↓reduceIte]
      by_cases hlt : m.1 < (x : ℝ)
      · by_cases hc : fbCmp strict m.1 bound = true
        · exact Or.inr (Or.inl ⟨m, rest, rfl, hc, fun _ ↦ by simpa using hlt,
            by simp [hlt, hc]⟩)
        · have hcf : fbCmp strict m.1 bound = false := Bool.eq_false_iff.mpr hc
          exact Or.inl ⟨by simp [hlt, hcf], by simp [hlt, hcf]⟩
      · by_cases hc : fbCmp strict (x : ℝ) bound = true
        · refine Or.inr (Or.inr ⟨(x : ℝ), by simp, by simp, hc, fun m' rest' h' ↦ ?_,
            by simp [hlt, hc]⟩)
          simp only [Option.some.injEq, Prod.mk.injEq] at h'
          rw [← h'.1]; exact le_of_not_gt hlt
        · have hcf : fbCmp strict (x : ℝ) bound = false := Bool.eq_false_iff.mpr hc
          exact Or.inl ⟨by simp [hlt, hcf], by simp [hlt, hcf]⟩

/-- Pathwise structural invariant satisfied along every simulation step. -/
structure FBInv (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (st : FBState) : Prop where
  active_le : st.active.length ≤ cap
  waiting_le : st.waiting.length ≤ buf
  full_if_waiting : 0 < st.waiting.length → st.active.length = cap
  init_bal : st.active.countP (fun p ↦ p.2 == .init) + st.initDep = min N0 cap
  direct_bal : st.active.countP (fun p ↦ p.2 == .direct) + st.directDep = st.directAdm.length
  prom_bal :
    st.active.countP (fun p ↦ p.2 == .promoted) + st.promDep = st.depLog.countP (·.prom)
  wait_bal : st.waiting.length + st.depLog.countP (·.prom) = (N0 - cap) + st.bufAdm.length
  dep_bal : st.depLog.length = st.initDep + st.directDep + st.promDep
  arr_bal : st.nextArr = st.directAdm.length + st.bufAdm.length + st.blocked.length
  cust_lt : ∀ c ∈ st.waiting, match c with
    | .init r => r < N0 - cap
    | .arr i => i < st.nextArr
  arr_time_sound : (∀ p ∈ st.directAdm,
      p.1 < st.nextArr ∧ countingJumpTime μ p.1 ≠ ∞ ∧ (countingJumpTime μ p.1).toReal = p.2) ∧
    (∀ p ∈ st.bufAdm,
      p.1 < st.nextArr ∧ countingJumpTime μ p.1 ≠ ∞ ∧ (countingJumpTime μ p.1).toReal = p.2) ∧
    (∀ p ∈ st.blocked,
      p.1 < st.nextArr ∧ countingJumpTime μ p.1 ≠ ∞ ∧ (countingJumpTime μ p.1).toReal = p.2)
  prom_sound : ∀ e ∈ st.depLog,
    (e.prom = true → ∃ c, e.promCust = some c ∧ e.promSvc = custSvc V0buf V c) ∧
      (e.prom = false → e.promCust = none ∧ e.promSvc = 0)

private lemma fbInitState_inv {cap buf N0 : ℕ} (hN0 : N0 ≤ cap + buf)
    (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) :
    FBInv cap buf N0 V0srv V0buf μ V (fbInitState cap N0 V0srv) := by
  refine ⟨by simp [fbInitState], by simp [fbInitState]; omega, fun h ↦ by
    simp only [fbInitState, List.length_map, List.length_range] at h ⊢; omega,
    by simp [fbInitState, List.countP_map, Function.comp_def],
    by simp [fbInitState, List.countP_map, Function.comp_def],
    by simp [fbInitState, List.countP_map, Function.comp_def],
    by simp [fbInitState], by simp [fbInitState], by simp [fbInitState],
    fun c hc ↦ by
      simp only [fbInitState, List.mem_map, List.mem_range] at hc
      rcases hc with ⟨r, hr, rfl⟩; exact hr,
    ⟨fun p hp ↦ by simp [fbInitState] at hp, fun p hp ↦ by simp [fbInitState] at hp,
      fun p hp ↦ by simp [fbInitState] at hp⟩,
    fun e he ↦ by simp [fbInitState] at he⟩

private lemma fbDoDeparture_inv {cap buf N0 : ℕ} {V0srv V0buf : ℕ → ℝ} {μ : Measure ℝ}
    {V : ℕ → ℝ} {st : FBState} (hst : FBInv cap buf N0 V0srv V0buf μ V st)
    {d : ℝ} {kind : ActiveKind} {rest : List (ℝ × ActiveKind)}
    (hmin : extractMinEntry st.active = some ((d, kind), rest)) :
    FBInv cap buf N0 V0srv V0buf μ V (fbDoDeparture V0buf V st d kind rest) := by
  have hperm : st.active.Perm ((d, kind) :: rest) := extractMinEntry_perm hmin
  have hlen : rest.length + 1 = st.active.length := by
    simpa [List.length_cons] using hperm.length_eq.symm
  have hcnt (k : ActiveKind) :
      rest.countP (fun p ↦ p.2 == k) + (if kind = k then 1 else 0) =
        st.active.countP (fun p ↦ p.2 == k) := by
    have h1 := hperm.countP_eq (fun p ↦ p.2 == k)
    rw [List.countP_cons] at h1
    cases hkind : (kind == k) <;> simp_all [Nat.add_comm]
  cases hwait : st.waiting with
  | nil =>
    refine ⟨by simp only [fbDoDeparture, hwait]; have := hst.active_le; omega,
      by simp [fbDoDeparture, hwait], by simp [fbDoDeparture, hwait],
      by simp only [fbDoDeparture, hwait]; have := hst.init_bal; have := hcnt .init; omega,
      by simp only [fbDoDeparture, hwait]; have := hst.direct_bal; have := hcnt .direct; omega,
      by
        simp only [fbDoDeparture, hwait, List.countP_cons, Bool.false_eq_true, ↓reduceIte]
        have := hst.prom_bal; have := hcnt .promoted; omega,
      by simp only [fbDoDeparture, hwait]; have := hst.wait_bal; simp_all,
      by
        simp only [fbDoDeparture, hwait, List.length_cons]
        have := hst.dep_bal; cases kind <;> simp <;> omega,
      by simpa [fbDoDeparture, hwait] using hst.arr_bal,
      fun c hc ↦ by simp [fbDoDeparture, hwait] at hc,
      by simpa [fbDoDeparture, hwait] using hst.arr_time_sound,
      fun e he ↦ by
        simp only [fbDoDeparture, hwait, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨fun h ↦ by simp at h, fun _ ↦ ⟨rfl, rfl⟩⟩
        · exact hst.prom_sound e he⟩
  | cons c cs =>
    have hfull : st.active.length = cap := hst.full_if_waiting (by rw [hwait]; simp)
    refine ⟨by simp only [fbDoDeparture, hwait, List.length_cons]; omega,
      by
        simp only [fbDoDeparture, hwait]
        have := hst.waiting_le; rw [hwait, List.length_cons] at this; omega,
      fun _ ↦ by simp only [fbDoDeparture, hwait, List.length_cons]; omega,
      by
        simp only [fbDoDeparture, hwait, List.countP_cons,
          show (ActiveKind.promoted == .init) = false by decide, Bool.false_eq_true, ↓reduceIte]
        have := hst.init_bal; have := hcnt .init; omega,
      by
        simp only [fbDoDeparture, hwait, List.countP_cons,
          show (ActiveKind.promoted == .direct) = false by decide, Bool.false_eq_true, ↓reduceIte]
        have := hst.direct_bal; have := hcnt .direct; omega,
      by
        simp only [fbDoDeparture, hwait, List.countP_cons, beq_self_eq_true, ↓reduceIte]
        have := hst.prom_bal; have := hcnt .promoted; omega,
      by
        simp only [fbDoDeparture, hwait, List.countP_cons, ↓reduceIte]
        have := hst.wait_bal; rw [hwait, List.length_cons] at this; omega,
      by
        simp only [fbDoDeparture, hwait, List.length_cons]
        have := hst.dep_bal; cases kind <;> simp <;> omega,
      by simpa [fbDoDeparture, hwait] using hst.arr_bal,
      fun c' hc' ↦ by
        simp only [fbDoDeparture, hwait] at hc' ⊢
        exact hst.cust_lt c' (by rw [hwait]; exact List.mem_cons_of_mem c hc'),
      by simpa [fbDoDeparture, hwait] using hst.arr_time_sound,
      fun e he ↦ by
        simp only [fbDoDeparture, hwait, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨fun _ ↦ ⟨c, rfl, rfl⟩, fun h ↦ by simp at h⟩
        · exact hst.prom_sound e he⟩

private lemma fbDoArrival_inv {cap buf N0 : ℕ} {V0srv V0buf : ℕ → ℝ} {μ : Measure ℝ}
    {V : ℕ → ℝ} {st : FBState} (hst : FBInv cap buf N0 V0srv V0buf μ V st)
    {ta : ℝ} (hta_fin : countingJumpTime μ st.nextArr ≠ ∞)
    (hta_eq : (countingJumpTime μ st.nextArr).toReal = ta) :
    FBInv cap buf N0 V0srv V0buf μ V (fbDoArrival cap buf V st ta) := by
  have hlift {l : List (ℕ × ℝ)} (hl : ∀ p ∈ l, p.1 < st.nextArr ∧
      countingJumpTime μ p.1 ≠ ∞ ∧ (countingJumpTime μ p.1).toReal = p.2) :
      ∀ p ∈ l, p.1 < st.nextArr + 1 ∧
        countingJumpTime μ p.1 ≠ ∞ ∧ (countingJumpTime μ p.1).toReal = p.2 :=
    fun p hp ↦ ⟨Nat.lt_succ_of_lt (hl p hp).1, (hl p hp).2⟩
  have hcust_lift : ∀ c ∈ st.waiting, match c with
      | .init r => r < N0 - cap
      | .arr i => i < st.nextArr + 1 := fun c hc ↦ by
    have := hst.cust_lt c hc
    cases c with | init r => exact this | arr i => exact Nat.lt_succ_of_lt this
  by_cases hcap : st.active.length < cap
  · have hwait0 : st.waiting.length = 0 := by
      by_contra hne; exact absurd (hst.full_if_waiting (Nat.pos_of_ne_zero hne)) hcap.ne
    refine ⟨by simp only [fbDoArrival, hcap, ↓reduceIte, List.length_cons]; omega,
      by simp only [fbDoArrival, hcap, ↓reduceIte]; exact hst.waiting_le,
      fun hpos ↦ by simp only [fbDoArrival, hcap, ↓reduceIte] at hpos; omega,
      by
        simp only [fbDoArrival, hcap, ↓reduceIte, List.countP_cons,
          show (ActiveKind.direct == .init) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact hst.init_bal,
      by
        simp only [fbDoArrival, hcap, ↓reduceIte, List.countP_cons, List.length_cons,
          beq_self_eq_true, ↓reduceIte]
        have := hst.direct_bal; omega,
      by
        simp only [fbDoArrival, hcap, ↓reduceIte, List.countP_cons,
          show (ActiveKind.direct == .promoted) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact hst.prom_bal,
      by simp only [fbDoArrival, hcap, ↓reduceIte]; exact hst.wait_bal,
      by simp only [fbDoArrival, hcap, ↓reduceIte]; exact hst.dep_bal,
      by simp only [fbDoArrival, hcap, ↓reduceIte, List.length_cons]; have := hst.arr_bal; omega,
      by simp only [fbDoArrival, hcap, ↓reduceIte]; exact hcust_lift,
      ⟨fun p hp ↦ by
        simp only [fbDoArrival, hcap, ↓reduceIte, List.mem_cons] at hp ⊢
        rcases hp with rfl | hp
        · exact ⟨Nat.lt_succ_self _, hta_fin, hta_eq⟩
        · exact hlift hst.arr_time_sound.1 p hp,
       fun p hp ↦ by
        simp only [fbDoArrival, hcap, ↓reduceIte] at hp ⊢
        exact hlift hst.arr_time_sound.2.1 p hp,
       fun p hp ↦ by
        simp only [fbDoArrival, hcap, ↓reduceIte] at hp ⊢
        exact hlift hst.arr_time_sound.2.2 p hp⟩,
      fun e he ↦ hst.prom_sound e (by simpa [fbDoArrival, hcap] using he)⟩
  · have hact_eq : st.active.length = cap := le_antisymm hst.active_le (not_lt.mp hcap)
    by_cases hbuf : st.waiting.length < buf
    · refine ⟨by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hst.active_le,
        by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf, List.length_append,
          List.length_cons, List.length_nil]; omega,
        fun _ ↦ by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hact_eq,
        by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hst.init_bal,
        by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hst.direct_bal,
        by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hst.prom_bal,
        by
          simp only [fbDoArrival, hcap, ↓reduceIte, hbuf, List.length_append, List.length_cons,
            List.length_nil]
          have := hst.wait_bal; omega,
        by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hst.dep_bal,
        by
          simp only [fbDoArrival, hcap, ↓reduceIte, hbuf, List.length_cons]
          have := hst.arr_bal; omega,
        fun c hc ↦ by
          simp only [fbDoArrival, hcap, ↓reduceIte, hbuf, List.mem_append,
            List.mem_singleton] at hc ⊢
          rcases hc with hc | rfl
          · exact hcust_lift c hc
          · exact Nat.lt_succ_self _,
        ⟨fun p hp ↦ by
          simp only [fbDoArrival, hcap, ↓reduceIte, hbuf] at hp ⊢
          exact hlift hst.arr_time_sound.1 p hp,
         fun p hp ↦ by
          simp only [fbDoArrival, hcap, ↓reduceIte, hbuf, List.mem_cons] at hp ⊢
          rcases hp with rfl | hp
          · exact ⟨Nat.lt_succ_self _, hta_fin, hta_eq⟩
          · exact hlift hst.arr_time_sound.2.1 p hp,
         fun p hp ↦ by
          simp only [fbDoArrival, hcap, ↓reduceIte, hbuf] at hp ⊢
          exact hlift hst.arr_time_sound.2.2 p hp⟩,
        fun e he ↦ hst.prom_sound e (by simpa [fbDoArrival, hcap, hbuf] using he)⟩
    · refine ⟨by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hst.active_le,
        by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hst.waiting_le,
        fun _ ↦ by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hact_eq,
        by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hst.init_bal,
        by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hst.direct_bal,
        by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hst.prom_bal,
        by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hst.wait_bal,
        by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hst.dep_bal,
        by
          simp only [fbDoArrival, hcap, ↓reduceIte, hbuf, List.length_cons]
          have := hst.arr_bal; omega,
        by simp only [fbDoArrival, hcap, ↓reduceIte, hbuf]; exact hcust_lift,
        ⟨fun p hp ↦ by
          simp only [fbDoArrival, hcap, ↓reduceIte, hbuf] at hp ⊢
          exact hlift hst.arr_time_sound.1 p hp,
         fun p hp ↦ by
          simp only [fbDoArrival, hcap, ↓reduceIte, hbuf] at hp ⊢
          exact hlift hst.arr_time_sound.2.1 p hp,
         fun p hp ↦ by
          simp only [fbDoArrival, hcap, ↓reduceIte, hbuf, List.mem_cons] at hp ⊢
          rcases hp with rfl | hp
          · exact ⟨Nat.lt_succ_self _, hta_fin, hta_eq⟩
          · exact hlift hst.arr_time_sound.2.2 p hp⟩,
        fun e he ↦ hst.prom_sound e (by simpa [fbDoArrival, hcap, hbuf] using he)⟩

theorem fbStepUntil_inv {cap buf N0 : ℕ} {V0srv V0buf : ℕ → ℝ} {μ : Measure ℝ}
    {V : ℕ → ℝ} (strict : Bool) (bound : ℝ) {st : FBState}
    (hst : FBInv cap buf N0 V0srv V0buf μ V st) :
    FBInv cap buf N0 V0srv V0buf μ V (fbStepUntil cap buf V0buf μ V strict bound st) := by
  rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
    (strict := strict) (bound := bound) (st := st) with
    ⟨_, heq⟩ | ⟨m, rest, hmin, _, _, heq⟩ | ⟨ta, hfin, hta, _, _, heq⟩
  · rwa [heq]
  · rw [heq]; exact fbDoDeparture_inv hst hmin
  · rw [heq]; exact fbDoArrival_inv hst hfin hta

theorem fbRunSteps_inv {cap buf N0 : ℕ} (hN0 : N0 ≤ cap + buf)
    (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (strict : Bool) (bound : ℝ) (k : ℕ) :
    FBInv cap buf N0 V0srv V0buf μ V (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k) := by
  induction k with
  | zero => exact fbInitState_inv hN0 V0srv V0buf μ V
  | succ k ih => exact fbStepUntil_inv strict bound ih

/-- Pathwise server capacity, buffer capacity, complementarity `Q * (cap - S) = 0`, and
balance invariants at any time `t`. -/
theorem fbState_capacity_inv {cap buf N0 : ℕ} (hN0 : N0 ≤ cap + buf)
    (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (t : ℝ) :
    fbSrvCount cap buf N0 V0srv V0buf μ V t ≤ cap ∧
      fbBufCount cap buf N0 V0srv V0buf μ V t ≤ buf ∧
      fbBufCount cap buf N0 V0srv V0buf μ V t *
        (cap - fbSrvCount cap buf N0 V0srv V0buf μ V t) = 0 ∧
      fbSrvLeftCount cap buf N0 V0srv V0buf μ V t ≤ cap ∧
      fbBufLeftCount cap buf N0 V0srv V0buf μ V t ≤ buf ∧
      fbBufLeftCount cap buf N0 V0srv V0buf μ V t *
        (cap - fbSrvLeftCount cap buf N0 V0srv V0buf μ V t) = 0 ∧
      fbPromCount cap buf N0 V0srv V0buf μ V t ≤ fbDepCount cap buf N0 V0srv V0buf μ V t := by
  have h1 : FBInv cap buf N0 V0srv V0buf μ V (fbStateAt cap buf N0 V0srv V0buf μ V t) :=
    fbRunSteps_inv (cap := cap) (buf := buf) hN0 V0srv V0buf μ V false t (fbFuel N0 μ t)
  have h2 : FBInv cap buf N0 V0srv V0buf μ V (fbStateLt cap buf N0 V0srv V0buf μ V t) :=
    fbRunSteps_inv (cap := cap) (buf := buf) hN0 V0srv V0buf μ V true t (fbFuel N0 μ t)
  refine ⟨h1.active_le, h1.waiting_le, ?_, h2.active_le, h2.waiting_le, ?_, List.countP_le_length⟩
  · by_cases hq : (fbStateAt cap buf N0 V0srv V0buf μ V t).waiting.length = 0
    · simp [fbBufCount, hq]
    · simp [fbSrvCount, h1.full_if_waiting (Nat.pos_of_ne_zero hq)]
  · by_cases hq : (fbStateLt cap buf N0 V0srv V0buf μ V t).waiting.length = 0
    · simp [fbBufLeftCount, hq]
    · simp [fbSrvLeftCount, h2.full_if_waiting (Nat.pos_of_ne_zero hq)]

end StepSpecAndInvariants

end Papers.arxiv_2511_07650
